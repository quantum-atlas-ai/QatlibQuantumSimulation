/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Qatlib.Concepts.Operator.Norms.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
public import Qatlib.Concepts.Circuit.Synthesis.RandCompile.ChannelBudget.FiniteDiamondQdriftCore
public import QatlibQuantumSimulation.Papers.RandCompiler19.DiamondTools.ObservableTransfer

@[expose] public section

/-!
# Fixed-reference diamond norm, Liouvillian expansion, and fresh-run statistics

This module completes the mathematical foundations of E. Campbell, *A random compiler for
fast Hamiltonian simulation* (arXiv:1811.08017v2), Appendices A and B and Eq. (12):

* **Appendix A (Eqs. A1–A4)**: defines the fixed-reference diamond norm `fixedDiamondNorm`
  (reference space `Fin D` of the same size as the input Hilbert space) and proves Watrous's
  stabilization theorem `fixedDiamondNorm_eq_finiteDiamondNorm` showing that `r = D` achieves
  the full supremum over all finite reference dimensions `r : ℕ`. Deduces the triangle
  inequality, sub-multiplicativity and power bound `‖A^n‖_◇ ≤ ‖A‖_◇^n`, trace-distance
  contraction (A3), and observable expectation bound (A4).
* **Appendix B (Eqs. B1–B13)**: formalizes the Liouvillian `L(ρ) = i (H ρ - ρ H)` (B2),
  the exact exponential series `e^{itH} ρ e^{-itH} = ∑_{n=0}^∞ (t^n/n!) L^n(ρ)` (B1),
  the diamond-norm bounds `‖L‖_◇ ≤ 2‖H‖ ≤ 2λ` and `‖L_j‖_◇ ≤ 2‖H_j‖ ≤ 2` (B3–B5),
  first-order cancellation of the qDRIFT channel `E` against `U_N` at `τ = λt/N` (B6–B9),
  the series bound `d_◇(U_N, E) ≤ ∑_{n≥2} (2λt/N)^n / n!` (B10), the universal factorial
  tail bound `∑_{n≥2} x^n / n! ≤ (x²/2) e^x` for all `x ≥ 0` (B11), the single-step bound
  `d_◇(U_N, E) ≤ (2λ²t²/N²) e^{2λt/N}` (B12 / Eq. 10), and composition subadditivity
  `d_◇(U^N, E^N) ≤ N d_◇(U, E)` giving Eq. (11) / (B13).
* **Eq. (12) fresh-run statistics**: connects `E^N(|ψ⟩⟨ψ|)` to the trace-norm and observable
  bounds and proves the mean-squared error and Chebyshev concentration bound for averaging
  `S` independent fresh random-unitary runs, showing precision governed by `ε` rather than
  `√ε`.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 400000

open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.RandCompile.ReferenceModel
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MixedFidelity.FidelityMetric

namespace Qatlib.Papers.RandCompiler19.DiamondTools

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ENNReal ComplexOrder

/-! ## Elementary L2 operator-norm helpers -/

private lemma opNorm_le_of_mulVec_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : 0 ≤ c) (A : Matrix m n ℂ)
    (h : ∀ x : n → ℂ, ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ ≤
      c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖) :
    ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 : ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap) A x =
      (WithLp.toLp 2 (A *ᵥ (WithLp.ofLp x)) : EuclideanSpace ℂ m) := by
    rw [LinearEquiv.trans_apply]
    exact Matrix.toLpLin_apply 2 2 A x
  rw [h1]
  calc ‖(WithLp.toLp 2 (A *ᵥ (WithLp.ofLp x)) : EuclideanSpace ℂ m)‖
      ≤ c * ‖(WithLp.toLp 2 (WithLp.ofLp x) : EuclideanSpace ℂ n)‖ := h (WithLp.ofLp x)
    _ = c * ‖x‖ := by rw [WithLp.toLp_ofLp]

private lemma norm_toLp_mulVec_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (v : n → ℂ) :
    ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ m)‖ ≤
      ‖M‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ := by
  have hF : ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap) M (WithLp.toLp 2 v : EuclideanSpace ℂ n) =
      (WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ m) := by
    rw [LinearEquiv.trans_apply]
    exact Matrix.toLpLin_toLp 2 2 M v
  have h2 := ContinuousLinearMap.le_opNorm
    (((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap) M) (WithLp.toLp 2 v : EuclideanSpace ℂ n)
  rwa [hF, ← Matrix.l2_opNorm_def] at h2

private lemma opNorm_le_traceNorm {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    ‖M‖ ≤ Matrix.traceNorm M := by
  have hhs := hilbertSchmidt_le_traceNorm_sq M
  have htr_re : ((Mᴴ * M).trace).re = ∑ p, ∑ q, ‖M p q‖ ^ 2 := by
    have h1 : (Mᴴ * M).trace = ∑ q, ∑ p, star (M p q) * M p q := by
      simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, Finset.sum_comm, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hns : star (M p q) * M p q = ((‖M p q‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    rw [hns, Complex.ofReal_re]
  have hop : ‖M‖ ≤ Real.sqrt (∑ p, ∑ q, ‖M p q‖ ^ 2) := by
    refine opNorm_le_of_mulVec_le (Real.sqrt_nonneg _) M fun x => ?_
    have hsq : ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ n)‖ ^ 2 ≤
        (∑ p, ∑ q, ‖M p q‖ ^ 2) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q => ‖M p q‖) (fun q => ‖x q‖)
      have hrow : ‖(M *ᵥ x) p‖ ≤ ∑ q, ‖M p q‖ * ‖x q‖ := by
        simp only [Matrix.mulVec, dotProduct]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => le_of_eq (norm_mul _ _))
      have hrow_sq : ‖(M *ᵥ x) p‖ ^ 2 ≤ (∑ q, ‖M p q‖ * ‖x q‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hrow 2
      exact hrow_sq.trans hcs
    have hS : 0 ≤ ∑ p, ∑ q, ‖M p q‖ ^ 2 := by positivity
    have hsq' : ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ n)‖ ^ 2 ≤
        (Real.sqrt (∑ p, ∑ q, ‖M p q‖ ^ 2) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS]; exact hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ n),
      mul_nonneg (Real.sqrt_nonneg (∑ p, ∑ q, ‖M p q‖ ^ 2))
        (norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℂ n))]
  have hS_le : ∑ p, ∑ q, ‖M p q‖ ^ 2 ≤ Matrix.traceNorm M ^ 2 := by rwa [← htr_re]
  exact hop.trans ((Real.sqrt_le_sqrt hS_le).trans_eq (Real.sqrt_sq (Matrix.traceNorm_nonneg M)))

private lemma norm_entry_le_opNorm {D : ℕ} (M : Operator D) (i j : Fin D) :
    ‖M i j‖ ≤ ‖M‖ := by
  let ej : Fin D → ℂ := fun k => if k = j then 1 else 0
  have hej : ‖(WithLp.toLp 2 ej : EuclideanSpace ℂ (Fin D))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ej : EuclideanSpace ℂ (Fin D))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hne; simp [ej, hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    nlinarith [norm_nonneg (WithLp.toLp 2 ej : EuclideanSpace ℂ (Fin D))]
  have hmul := norm_toLp_mulVec_le M ej
  rw [hej, mul_one] at hmul
  have hcoord : (M *ᵥ ej) i = M i j := by
    simp only [Matrix.mulVec, dotProduct, ej]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hle : ‖(M *ᵥ ej) i‖ ≤ ‖(WithLp.toLp 2 (M *ᵥ ej) : EuclideanSpace ℂ (Fin D))‖ :=
    PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ ej) : EuclideanSpace ℂ (Fin D)) i
  rw [hcoord] at hle
  exact hle.trans hmul

private lemma unitary_opNorm_le_one {n : Type} [Fintype n] [DecidableEq n]
    {dec : DecidableEq n} (U : @Matrix.unitaryGroup n dec _ ℂ _ _) : ‖U.val‖ ≤ 1 := by
  have hUu : U.valᴴ * U.val = 1 := by
    have h := (@Matrix.mem_unitaryGroup_iff' n dec _ ℂ _ _).mp U.prop
    rw [Matrix.star_eq_conjTranspose] at h
    convert h
  refine opNorm_le_of_mulVec_le zero_le_one U.val fun v => ?_
  rw [one_mul]
  have hsq : ‖(WithLp.toLp 2 (U.val *ᵥ v) : EuclideanSpace ℂ n)‖ ^ 2 =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hC : ((∑ p, ‖(U.val *ᵥ v) p‖ ^ 2 : ℝ) : ℂ) = ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ∀ w : n → ℂ, ((∑ p, ‖w p‖ ^ 2 : ℝ) : ℂ) = ∑ p, star (w p) * w p := fun w => by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun p _ => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
      rw [h1, h1]
      have hdot : ∑ p, star ((U.val *ᵥ v) p) * (U.val *ᵥ v) p =
          ∑ a, ∑ b, star (v a) * (U.valᴴ * U.val) a b * v b := by
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
        trans (∑ p, ∑ a, ∑ b, (star (U.val p a) * star (v a)) * (U.val p b * v b))
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hdot, hUu]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    exact_mod_cast hC
  nlinarith [norm_nonneg (WithLp.toLp 2 (U.val *ᵥ v) : EuclideanSpace ℂ n),
    norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ n)]

private lemma linearMap_finset_sum_apply {D : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Operator D →ₗ[ℂ] Operator D)) (ρ : Operator D) :
    (∑ k ∈ s, f k) ρ = ∑ k ∈ s, f k ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply, ih]

/-! ## Appendix A: Fixed-reference diamond norm and Watrous stabilization -/

/-- Source Eq. (A2): the diamond norm with a fixed reference Hilbert space of the same
dimension `D` as the input space. -/
noncomputable def fixedDiamondNorm {D E : ℕ} (T : Operator D →ₗ[ℂ] Operator E) : ℝ≥0∞ :=
  ⨆ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
    if Matrix.traceNorm X ≤ 1 then ENNReal.ofReal (Matrix.traceNorm (tensorLeft T X)) else 0

/-- Source Eq. (A1): the diamond distance `d_◇(E, N) = (1/2) ‖E - N‖_◇` using the
fixed-reference diamond norm. -/
noncomputable def fixedDiamondDistance {D E : ℕ}
    (T S : Operator D →ₗ[ℂ] Operator E) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * fixedDiamondNorm (T - S)

private lemma fixedDiamondDistance_self_of_eq {D E : ℕ}
    (T : Operator D →ₗ[ℂ] Operator E)
    (h : fixedDiamondNorm (0 : Operator D →ₗ[ℂ] Operator E) = 0) :
    fixedDiamondDistance T T = 0 := by
  rw [fixedDiamondDistance, sub_self, h, mul_zero]

/-- Given a vector `u : Fin D × Fin r → ℂ`, construct a right-register contraction
`W : Matrix (Fin r) (Fin D) ℂ` and a compressed vector `u' : Fin D × Fin D → ℂ` such that
`W` and `Wᴴ` are `ℓ²`-contractions, `u` is recovered by multiplying on the right register
by `W`, and `∑ p, normSq (u' p) ≤ ∑ p, normSq (u p)`. -/
private lemma exists_ref_compression {D r : ℕ} (u : Fin D × Fin r → ℂ) :
    ∃ (W : Matrix (Fin r) (Fin D) ℂ) (u' : Fin D × Fin D → ℂ),
      (∀ (y : Fin D → ℂ), (∑ α : Fin r, ‖(W *ᵥ y) α‖ ^ 2) ≤ ∑ a : Fin D, ‖y a‖ ^ 2) ∧
      (∀ (z : Fin r → ℂ), (∑ a : Fin D, ‖(Wᴴ *ᵥ z) a‖ ^ 2) ≤ ∑ α : Fin r, ‖z α‖ ^ 2) ∧
      (∀ (i : Fin D) (α : Fin r), u (i, α) = ∑ a : Fin D, W α a * u' (i, a)) ∧
      (∑ p : Fin D × Fin D, Complex.normSq (u' p)) ≤
        ∑ p : Fin D × Fin r, Complex.normSq (u p) := by
  classical
  let rowVec : Fin D → EuclideanSpace ℂ (Fin r) := fun i =>
    WithLp.toLp 2 (fun α : Fin r => u (i, α))
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin r)) :=
    Submodule.span ℂ (Set.range rowVec)
  let k : ℕ := Module.finrank ℂ S
  have hkD : k ≤ D := by
    have hfin := finrank_span_le_card (R := ℂ) (Set.range rowVec)
    have hcard : (Set.range rowVec).toFinset.card ≤ Fintype.card (Fin D) := by
      have hsub : (Set.range rowVec).toFinset = Finset.univ.image rowVec := by
        ext x; simp
      rw [hsub]
      exact Finset.card_image_le
    simpa [k, Fintype.card_fin] using hfin.trans hcard
  let b : OrthonormalBasis (Fin k) ℂ S := stdOrthonormalBasis ℂ S
  let W : Matrix (Fin r) (Fin D) ℂ := fun α a =>
    if h : a.val < k then ((b ⟨a.val, h⟩ : S) : EuclideanSpace ℂ (Fin r)).ofLp α else 0
  let u' : Fin D × Fin D → ℂ := fun p =>
    ∑ α : Fin r, star (W α p.2) * u (p.1, α)
  have hWW : ∀ a₁ a₂ : Fin D,
      (∑ α : Fin r, star (W α a₁) * W α a₂) =
        if a₁ = a₂ ∧ a₁.val < k then 1 else 0 := by
    intro a₁ a₂
    by_cases h₁ : a₁.val < k <;> by_cases h₂ : a₂.val < k
    · have horth := b.orthonormal
      have hinner :
          inner ℂ ((b ⟨a₁.val, h₁⟩ : S) : EuclideanSpace ℂ (Fin r))
            ((b ⟨a₂.val, h₂⟩ : S) : EuclideanSpace ℂ (Fin r)) =
          if (⟨a₁.val, h₁⟩ : Fin k) = ⟨a₂.val, h₂⟩ then (1 : ℂ) else 0 := by
        have h1 := orthonormal_iff_ite.mp horth ⟨a₁.val, h₁⟩ ⟨a₂.val, h₂⟩
        simpa [Submodule.coe_inner] using h1
      have hpi :
          inner ℂ ((b ⟨a₁.val, h₁⟩ : S) : EuclideanSpace ℂ (Fin r))
            ((b ⟨a₂.val, h₂⟩ : S) : EuclideanSpace ℂ (Fin r)) =
          ∑ α : Fin r, star (W α a₁) * W α a₂ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp [W, h₁, h₂, RCLike.inner_apply, mul_comm]
      rw [← hpi, hinner]
      by_cases heq : a₁ = a₂
      · subst heq; simp [h₁]
      · have hne : (⟨a₁.val, h₁⟩ : Fin k) ≠ ⟨a₂.val, h₂⟩ := fun h =>
          heq (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        simp [heq, hne]
    · simp only [W, h₁, h₂, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      have hne : a₁ ≠ a₂ := fun heq => h₂ (heq ▸ h₁)
      simp [hne]
    · simp only [W, h₁, ↓reduceDIte, star_zero, zero_mul, Finset.sum_const_zero]
      simp
    · simp only [W, h₁, ↓reduceDIte, star_zero, zero_mul, Finset.sum_const_zero]
      simp
  have hW_norm : ∀ y : Fin D → ℂ,
      (∑ α : Fin r, ‖(W *ᵥ y) α‖ ^ 2) ≤ ∑ a : Fin D, ‖y a‖ ^ 2 := by
    intro y
    have hre : (∑ α : Fin r, ‖(W *ᵥ y) α‖ ^ 2 : ℝ) =
        (∑ a : Fin D, if a.val < k then ‖y a‖ ^ 2 else 0) := by
      have hC : ((∑ α : Fin r, ‖(W *ᵥ y) α‖ ^ 2 : ℝ) : ℂ) =
          ∑ a : Fin D, if a.val < k then ((‖y a‖ ^ 2 : ℝ) : ℂ) else 0 := by
        have h1 : ∀ α : Fin r, ((‖(W *ᵥ y) α‖ ^ 2 : ℝ) : ℂ) =
            star ((W *ᵥ y) α) * (W *ᵥ y) α := fun α => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
        rw [Complex.ofReal_sum]
        simp_rw [h1, Matrix.mulVec, dotProduct, star_sum, star_mul']
        trans (∑ α : Fin r, ∑ a₁ : Fin D, ∑ a₂ : Fin D,
          (star (W α a₁) * star (y a₁)) * (W α a₂ * y a₂))
        · refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        trans (∑ a₂ : Fin D, (star (y a₁) * y a₂) * ∑ α : Fin r, star (W α a₁) * W α a₂)
        · refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
        simp_rw [hWW]
        by_cases h₁ : a₁.val < k
        · rw [Finset.sum_eq_single a₁]
          · simp only [h₁, and_self, ↓reduceIte, mul_one]
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
          · intro a₂ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ a₁) h
        · simp [h₁]
      have hre' := congrArg Complex.re hC
      simpa only [Complex.ofReal_re, Complex.re_sum, apply_ite Complex.re, Complex.zero_re] using hre'
    rw [hre]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hWH_norm : ∀ z : Fin r → ℂ,
      (∑ a : Fin D, ‖(Wᴴ *ᵥ z) a‖ ^ 2) ≤ ∑ α : Fin r, ‖z α‖ ^ 2 := by
    intro z
    let zE : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 z
    have hcoeff : ∀ a : Fin D,
        (Wᴴ *ᵥ z) a = if h : a.val < k then
          inner ℂ ((b ⟨a.val, h⟩ : S) : EuclideanSpace ℂ (Fin r)) zE else 0 := by
      intro a
      by_cases h : a.val < k
      · simp only [h, ↓reduceDIte, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          W, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, zE]
        refine Finset.sum_congr rfl fun α _ => by ring
      · simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, W, h]
    have hsum_k : (∑ a : Fin D, ‖(Wᴴ *ᵥ z) a‖ ^ 2) =
        ∑ j : Fin k, ‖inner ℂ ((b j : S) : EuclideanSpace ℂ (Fin r)) zE‖ ^ 2 := by
      have hL : (∑ a : Fin D, ‖(Wᴴ *ᵥ z) a‖ ^ 2) =
          ∑ m ∈ Finset.range D, if h : m < D then ‖(Wᴴ *ᵥ z) ⟨m, h⟩‖ ^ 2 else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun m =>
          if h : m < D then ‖(Wᴴ *ᵥ z) ⟨m, h⟩‖ ^ 2 else 0) D]
        refine Finset.sum_congr rfl fun a _ => by simp [a.isLt]
      have hR : (∑ j : Fin k, ‖inner ℂ ((b j : S) : EuclideanSpace ℂ (Fin r)) zE‖ ^ 2) =
          ∑ m ∈ Finset.range k,
            if h : m < k then ‖inner ℂ ((b ⟨m, h⟩ : S) : EuclideanSpace ℂ (Fin r)) zE‖ ^ 2 else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun m =>
          if h : m < k then ‖inner ℂ ((b ⟨m, h⟩ : S) : EuclideanSpace ℂ (Fin r)) zE‖ ^ 2 else 0) k]
        refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      rw [hL, hR]
      have hrange : ∀ m ∈ Finset.range D,
          (if h : m < D then ‖(Wᴴ *ᵥ z) ⟨m, h⟩‖ ^ 2 else 0) =
          if h : m < k then ‖inner ℂ ((b ⟨m, h⟩ : S) : EuclideanSpace ℂ (Fin r)) zE‖ ^ 2
          else 0 := by
        intro m hm
        have hmD : m < D := Finset.mem_range.mp hm
        simp only [hmD, ↓reduceDIte, hcoeff ⟨m, hmD⟩]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hrange]
      exact (Finset.sum_subset (Finset.range_mono hkD) (fun m _ hm => by
        have hmk : ¬ m < k := by simpa [Finset.mem_range] using hm
        simp [hmk])).symm
    rw [hsum_k]
    have hbessel : ∑ j : Fin k, ‖inner ℂ ((b j : S) : EuclideanSpace ℂ (Fin r)) zE‖ ^ 2 ≤
        ‖zE‖ ^ 2 := by
      have horth : Orthonormal ℂ (fun j : Fin k => ((b j : S) : EuclideanSpace ℂ (Fin r))) := by
        rw [orthonormal_iff_ite]
        intro i j
        have := orthonormal_iff_ite.mp b.orthonormal i j
        simpa [Submodule.coe_inner] using this
      exact horth.sum_inner_products_le zE
    calc ∑ j : Fin k, ‖inner ℂ ((b j : S) : EuclideanSpace ℂ (Fin r)) zE‖ ^ 2
        ≤ ‖zE‖ ^ 2 := hbessel
      _ = ∑ α : Fin r, ‖z α‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hrec : ∀ (i : Fin D) (α : Fin r), u (i, α) = ∑ a : Fin D, W α a * u' (i, a) := by
    intro i α
    have hmem : rowVec i ∈ S := Submodule.subset_span (Set.mem_range_self i)
    have hrepr := b.sum_repr ⟨rowVec i, hmem⟩
    have hcoe : (∑ j : Fin k, (b.repr ⟨rowVec i, hmem⟩ j) • ((b j : S) : EuclideanSpace ℂ (Fin r))) =
        rowVec i := by
      have := congrArg (Subtype.val : S → EuclideanSpace ℂ (Fin r)) hrepr
      simpa using this
    have heval := congrArg (fun v : EuclideanSpace ℂ (Fin r) => v.ofLp α) hcoe
    have hlhs_eval : (∑ j : Fin k, (b.repr ⟨rowVec i, hmem⟩ j) • ((b j : S) : EuclideanSpace ℂ (Fin r))).ofLp α =
        ∑ j : Fin k, b.repr ⟨rowVec i, hmem⟩ j * ((b j : S) : EuclideanSpace ℂ (Fin r)).ofLp α := by
      have h1 : ∀ s : Finset (Fin k),
          (∑ j ∈ s, (b.repr ⟨rowVec i, hmem⟩ j) • ((b j : S) : EuclideanSpace ℂ (Fin r))).ofLp α =
          ∑ j ∈ s, b.repr ⟨rowVec i, hmem⟩ j * ((b j : S) : EuclideanSpace ℂ (Fin r)).ofLp α := fun s =>
        Finset.induction_on s (by simp) fun x s hx ih => by
          rw [Finset.sum_insert hx, Finset.sum_insert hx]
          change ((b.repr ⟨rowVec i, hmem⟩ x) * ((b x : S) : EuclideanSpace ℂ (Fin r)).ofLp α) +
            (∑ j ∈ s, (b.repr ⟨rowVec i, hmem⟩ j) • ((b j : S) : EuclideanSpace ℂ (Fin r))).ofLp α = _
          rw [ih]
      exact h1 Finset.univ
    rw [hlhs_eval] at heval
    change (∑ j : Fin k, b.repr ⟨rowVec i, hmem⟩ j * ((b j : S) : EuclideanSpace ℂ (Fin r)).ofLp α) = u (i, α) at heval
    rw [← heval]
    have hrepr_eq : ∀ j : Fin k,
        b.repr ⟨rowVec i, hmem⟩ j = u' (i, ⟨j.val, lt_of_lt_of_le j.isLt hkD⟩) := fun j => by
      rw [OrthonormalBasis.repr_apply_apply]
      change inner ℂ ((b j : S) : EuclideanSpace ℂ (Fin r)) (rowVec i) = _
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp [W, j.isLt, rowVec, RCLike.inner_apply, mul_comm]
    symm
    have hL : (∑ a : Fin D, W α a * u' (i, a)) =
        ∑ m ∈ Finset.range D, if h : m < D then W α ⟨m, h⟩ * u' (i, ⟨m, h⟩) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun m =>
        if h : m < D then W α ⟨m, h⟩ * u' (i, ⟨m, h⟩) else 0) D]
      refine Finset.sum_congr rfl fun a _ => by simp [a.isLt]
    have hR : (∑ j : Fin k, b.repr ⟨rowVec i, hmem⟩ j *
          ((b j : S) : EuclideanSpace ℂ (Fin r)).ofLp α) =
        ∑ m ∈ Finset.range k,
          if h : m < k then b.repr ⟨rowVec i, hmem⟩ ⟨m, h⟩ *
            ((b ⟨m, h⟩ : S) : EuclideanSpace ℂ (Fin r)).ofLp α else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun m =>
        if h : m < k then b.repr ⟨rowVec i, hmem⟩ ⟨m, h⟩ *
          ((b ⟨m, h⟩ : S) : EuclideanSpace ℂ (Fin r)).ofLp α else 0) k]
      refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    rw [hL, hR]
    have hzero : ∀ m ∈ Finset.range D,
        (if h : m < D then W α ⟨m, h⟩ * u' (i, ⟨m, h⟩) else 0) =
        if h : m < k then W α ⟨m, lt_of_lt_of_le h hkD⟩ * u' (i, ⟨m, lt_of_lt_of_le h hkD⟩)
        else 0 := by
      intro m hm
      have hmD : m < D := Finset.mem_range.mp hm
      simp only [hmD, ↓reduceDIte]
      by_cases hmk : m < k
      · simp [hmk]
      · simp [hmk, W]
    rw [Finset.sum_congr rfl hzero]
    rw [← Finset.sum_subset (Finset.range_mono hkD) (fun m _ hm => by
      have hmk : ¬ m < k := by simpa [Finset.mem_range] using hm
      simp [hmk])]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk : m < k := Finset.mem_range.mp hm
    simp only [hmk, ↓reduceDIte, hrepr_eq ⟨m, hmk⟩, W]
    ring
  have hnorm_u' : (∑ p : Fin D × Fin D, Complex.normSq (u' p)) ≤
      ∑ p : Fin D × Fin r, Complex.normSq (u p) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    have hrow := hWH_norm (fun α => u (i, α))
    have hlhs : (∑ a : Fin D, ‖(Wᴴ *ᵥ fun α => u (i, α)) a‖ ^ 2) =
        ∑ a : Fin D, Complex.normSq (u' (i, a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.normSq_eq_norm_sq]
      rfl
    have hrhs : (∑ α : Fin r, ‖u (i, α)‖ ^ 2) = ∑ α : Fin r, Complex.normSq (u (i, α)) := by
      refine Finset.sum_congr rfl fun α _ => (Complex.normSq_eq_norm_sq _).symm
    linarith
  exact ⟨W, u', hW_norm, hWH_norm, hrec, hnorm_u'⟩

/-- Rectangular trace-norm contraction when left- and right-multiplying by right-register
contractions `I_E ⊗ W₁` and `(I_E ⊗ W₂)ᴴ`. -/
private lemma traceNorm_right_register_sandwich_le {E D r : ℕ}
    (W₁ W₂ : Matrix (Fin r) (Fin D) ℂ)
    (hW₁ : ∀ y : Fin D → ℂ, (∑ α : Fin r, ‖(W₁ *ᵥ y) α‖ ^ 2) ≤ ∑ a : Fin D, ‖y a‖ ^ 2)
    (hW₂H : ∀ z : Fin r → ℂ, (∑ a : Fin D, ‖(W₂ᴴ *ᵥ z) a‖ ^ 2) ≤ ∑ α : Fin r, ‖z α‖ ^ 2)
    (M : Matrix (Fin E × Fin D) (Fin E × Fin D) ℂ) :
    let A : Matrix (Fin E × Fin r) (Fin E × Fin D) ℂ :=
      fun p q => if p.1 = q.1 then W₁ p.2 q.2 else 0
    let B : Matrix (Fin E × Fin r) (Fin E × Fin D) ℂ :=
      fun p q => if p.1 = q.1 then W₂ p.2 q.2 else 0
    Matrix.traceNorm (A * M * Bᴴ) ≤ Matrix.traceNorm M := by
  intro A B
  obtain ⟨U, hU⟩ := (Matrix.traceNorm_eq_max_re_tr_U (A * M * Bᴴ)).1
  have hUn : ‖U.val‖ ≤ 1 := unitary_opNorm_le_one U
  have hcyc : (U.val * (A * M * Bᴴ)).trace = ((Bᴴ * U.val * A) * M).trace := by
    rw [← Matrix.mul_assoc U.val (A * M) Bᴴ, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hKnorm : ‖Bᴴ * U.val * A‖ ≤ 1 := by
    refine opNorm_le_of_mulVec_le zero_le_one (Bᴴ * U.val * A) fun x => ?_
    rw [one_mul]
    have h1 : ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ (Fin E × Fin r))‖ ^ 2 ≤
        ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin E × Fin D))‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun e _ => ?_
      have hrow : ∀ α : Fin r, (A *ᵥ x) (e, α) = (W₁ *ᵥ (fun a => x (e, a))) α := fun α => by
        simp only [Matrix.mulVec, dotProduct, A, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ e) h
      simp_rw [hrow]
      exact hW₁ (fun a => x (e, a))
    have h2 : ‖(WithLp.toLp 2 (U.val *ᵥ (A *ᵥ x)) : EuclideanSpace ℂ (Fin E × Fin r))‖ ≤
        ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ (Fin E × Fin r))‖ := by
      exact (norm_toLp_mulVec_le U.val (A *ᵥ x)).trans
        ((mul_le_mul_of_nonneg_right hUn (norm_nonneg _)).trans_eq (one_mul _))
    have h3 : ‖(WithLp.toLp 2 (Bᴴ *ᵥ (U.val *ᵥ (A *ᵥ x))) : EuclideanSpace ℂ (Fin E × Fin D))‖ ^ 2 ≤
        ‖(WithLp.toLp 2 (U.val *ᵥ (A *ᵥ x)) : EuclideanSpace ℂ (Fin E × Fin r))‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun e _ => ?_
      set y := U.val *ᵥ (A *ᵥ x)
      have hrow : ∀ a : Fin D, (Bᴴ *ᵥ y) (e, a) = (W₂ᴴ *ᵥ (fun α => y (e, α))) a := fun a => by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, B, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ e) h
      simp_rw [hrow]
      exact hW₂H (fun α => y (e, α))
    have hcomp : (Bᴴ * U.val * A) *ᵥ x = Bᴴ *ᵥ (U.val *ᵥ (A *ᵥ x)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hcomp]
    have h2sq : ‖(WithLp.toLp 2 (U.val *ᵥ (A *ᵥ x)) : EuclideanSpace ℂ (Fin E × Fin r))‖ ^ 2 ≤
        ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ (Fin E × Fin r))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have htot := h3.trans (h2sq.trans h1)
    nlinarith [norm_nonneg (WithLp.toLp 2 (Bᴴ *ᵥ (U.val *ᵥ (A *ᵥ x))) : EuclideanSpace ℂ (Fin E × Fin D)),
      norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin E × Fin D))]
  calc Matrix.traceNorm (A * M * Bᴴ)
      = ((U.val * (A * M * Bᴴ)).trace).re := hU.symm
    _ = (((Bᴴ * U.val * A) * M).trace).re := by rw [hcyc]
    _ ≤ ‖((Bᴴ * U.val * A) * M).trace‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ Matrix.traceNorm ((Bᴴ * U.val * A) * M) := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖Bᴴ * U.val * A‖ * Matrix.traceNorm M :=
        Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ 1 * Matrix.traceNorm M :=
        mul_le_mul_of_nonneg_right hKnorm (Matrix.traceNorm_nonneg M)
    _ = Matrix.traceNorm M := one_mul _

/-- Rank-one reduction: for any vectors `u, v : Fin D × Fin r → ℂ` with
`∑ p, |u p|² ≤ 1` and `∑ p, |v p|² ≤ 1`, `‖(T ⊗ I_r)(u vᴴ)‖₁ ≤ fixedDiamondNorm T`. -/
private lemma rankOne_tensorLeft_le_fixedDiamondNorm {D E r : ℕ}
    (T : Operator D →ₗ[ℂ] Operator E) (u v : Fin D × Fin r → ℂ)
    (hu : (∑ p, Complex.normSq (u p)) ≤ 1) (hv : (∑ p, Complex.normSq (v p)) ≤ 1) :
    ENNReal.ofReal (Matrix.traceNorm (tensorLeft T (Matrix.vecMulVec u (star v)))) ≤
      fixedDiamondNorm T := by
  obtain ⟨W₁, u', hW₁, _, hrec₁, hu'⟩ := exists_ref_compression u
  obtain ⟨W₂, v', _, hW₂H, hrec₂, hv'⟩ := exists_ref_compression v
  let Y : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := Matrix.vecMulVec u' (star v')
  let A : Matrix (Fin E × Fin r) (Fin E × Fin D) ℂ :=
    fun p q => if p.1 = q.1 then W₁ p.2 q.2 else 0
  let B : Matrix (Fin E × Fin r) (Fin E × Fin D) ℂ :=
    fun p q => if p.1 = q.1 then W₂ p.2 q.2 else 0
  have hY_norm : Matrix.traceNorm Y ≤ 1 := by
    rw [traceNorm_rankOne_eq]
    have hprod : (∑ p, Complex.normSq (u' p)) * (∑ p, Complex.normSq (v' p)) ≤ 1 := by
      have h1 : 0 ≤ ∑ p, Complex.normSq (u' p) :=
        Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
      have h2 : 0 ≤ ∑ p, Complex.normSq (v' p) :=
        Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
      nlinarith [hu'.trans hu, hv'.trans hv]
    exact (Real.sqrt_le_sqrt hprod).trans_eq Real.sqrt_one
  have htensor : tensorLeft T (Matrix.vecMulVec u (star v)) = A * tensorLeft T Y * Bᴴ := by
    ext ⟨e₁, α⟩ ⟨e₂, β⟩
    have hblock : ((fun i j : Fin D => Matrix.vecMulVec u (star v) (i, α) (j, β)) : Operator D) =
        ∑ a : Fin D, ∑ b : Fin D,
          (W₁ α a * star (W₂ β b)) • ((fun i j : Fin D => Y (i, a) (j, b)) : Operator D) := by
      ext i j
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Y]
      rw [hrec₁ i α, hrec₂ j β, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [star_mul']
      ring
    have hL : tensorLeft T (Matrix.vecMulVec u (star v)) (e₁, α) (e₂, β) =
        ∑ a : Fin D, ∑ b : Fin D,
          (W₁ α a * star (W₂ β b)) * tensorLeft T Y (e₁, a) (e₂, b) := by
      change T ((fun i j : Fin D => Matrix.vecMulVec u (star v) (i, α) (j, β)) : Operator D) e₁ e₂ = _
      rw [hblock, map_sum]
      simp only [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
      rfl
    have hR : (A * tensorLeft T Y * Bᴴ) (e₁, α) (e₂, β) =
        ∑ a : Fin D, ∑ b : Fin D,
          (W₁ α a * star (W₂ β b)) * tensorLeft T Y (e₁, a) (e₂, b) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, B, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single e₂]
      · simp only [↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single e₁]
        · simp only [↓reduceIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        · intro e₁' _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ e₁) h
      · intro e₂' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ e₂) h
    rw [hL, hR]
  have hle : Matrix.traceNorm (tensorLeft T (Matrix.vecMulVec u (star v))) ≤
      Matrix.traceNorm (tensorLeft T Y) := by
    rw [htensor]
    exact traceNorm_right_register_sandwich_le W₁ W₂ hW₁ hW₂H (tensorLeft T Y)
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  unfold fixedDiamondNorm
  exact le_iSup_of_le Y (by simp [hY_norm])

/-- Linearity of `tensorLeft T` over finite sums of matrices. -/
private lemma tensorLeft_finset_sum {D E r : ℕ} {ι : Type*} (s : Finset ι)
    (T : Operator D →ₗ[ℂ] Operator E)
    (f : ι → Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    tensorLeft T (∑ k ∈ s, f k) = ∑ k ∈ s, tensorLeft T (f k) := by
  ext a b
  have hblk : (fun i j : Fin D => (∑ k ∈ s, f k) (i, a.2) (j, b.2)) =
      ∑ k ∈ s, (fun i j : Fin D => f k (i, a.2) (j, b.2)) := by
    ext i j; simp [Matrix.sum_apply]
  change T ((fun i j : Fin D => (∑ k ∈ s, f k) (i, a.2) (j, b.2)) : Operator D) a.1 b.1 = _
  rw [hblk, map_sum, Matrix.sum_apply, Matrix.sum_apply]
  rfl

/-- **Watrous's stabilization theorem (Appendix A, Eq. A2)**: the diamond norm with a fixed
reference space of dimension `D` equals the supremum over all finite reference dimensions
`r : ℕ`. -/
theorem fixedDiamondNorm_eq_finiteDiamondNorm {D E : ℕ}
    (T : Operator D →ₗ[ℂ] Operator E) :
    fixedDiamondNorm T = finiteDiamondNorm T := by
  apply le_antisymm
  · unfold fixedDiamondNorm finiteDiamondNorm
    exact le_iSup_of_le D le_rfl
  · unfold finiteDiamondNorm
    refine iSup_le fun r => iSup_le fun X => ?_
    split_ifs with hX
    · let hH : (Xᴴ * X).IsHermitian := by
        simpa using (Matrix.isHermitian_mul_conjTranspose_self X.conjTranspose)
      obtain ⟨V, W, hX_svd⟩ := Matrix.exists_svd_sqrt_eigenvalues X
      let σ : (Fin D × Fin r) → ℝ := fun k => Real.sqrt (hH.eigenvalues k)
      let u : (Fin D × Fin r) → (Fin D × Fin r) → ℂ := fun k p => V.val p k
      let v : (Fin D × Fin r) → (Fin D × Fin r) → ℂ := fun k p => W.val p k
      have hσ_nn : ∀ k, 0 ≤ σ k := fun k => Real.sqrt_nonneg _
      have hσ_sum : ∑ k, σ k = Matrix.traceNorm X := by
        rw [Matrix.traceNorm_eq_sum_singularValues]
        refine Finset.sum_congr rfl fun k _ => by simp [σ, singularValues]
      have hunit_col : ∀ (U : Matrix.unitaryGroup (Fin D × Fin r) ℂ) (k : Fin D × Fin r),
          ∑ p, Complex.normSq (U.val p k) = 1 := fun U k => by
        have hUu : U.valᴴ * U.val = 1 := by
          have h := (@Matrix.mem_unitaryGroup_iff' (Fin D × Fin r) _ _ ℂ _ _).mp U.prop
          rw [Matrix.star_eq_conjTranspose] at h
          convert h
        have hk := congrFun (congrFun hUu k) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hk
        have hC : ((∑ p, Complex.normSq (U.val p k) : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_sum]
          convert hk using 1
          refine Finset.sum_congr rfl fun p _ => ?_
          simpa [Complex.star_def] using (Complex.normSq_eq_conj_mul_self (z := U.val p k))
        exact_mod_cast hC
      have hX_decomp : X = ∑ k, (σ k : ℂ) • Matrix.vecMulVec (u k) (star (v k)) := by
        ext p q
        conv_lhs => rw [hX_svd]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
          u, v, σ]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte]; ring
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ k) h
      have htensor : tensorLeft T X =
          ∑ k, (σ k : ℂ) • tensorLeft T (Matrix.vecMulVec (u k) (star (v k))) := by
        conv_lhs => rw [hX_decomp]
        rw [tensorLeft_finset_sum]
        refine Finset.sum_congr rfl fun k _ => diamond_tensorLeft_input_smul T (σ k : ℂ) _
      have htr : Matrix.traceNorm (tensorLeft T X) ≤
          ∑ k, σ k * Matrix.traceNorm (tensorLeft T (Matrix.vecMulVec (u k) (star (v k)))) := by
        rw [htensor]
        exact traceNorm_weighted_sum_le σ hσ_nn _
      calc ENNReal.ofReal (Matrix.traceNorm (tensorLeft T X))
          ≤ ENNReal.ofReal
              (∑ k, σ k * Matrix.traceNorm (tensorLeft T (Matrix.vecMulVec (u k) (star (v k))))) :=
            ENNReal.ofReal_le_ofReal htr
        _ = ∑ k, ENNReal.ofReal (σ k) *
              ENNReal.ofReal (Matrix.traceNorm (tensorLeft T (Matrix.vecMulVec (u k) (star (v k))))) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hσ_nn k) (Matrix.traceNorm_nonneg _))]
            refine Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (hσ_nn k)
        _ ≤ ∑ k, ENNReal.ofReal (σ k) * fixedDiamondNorm T := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_right ?_ _
            exact rankOne_tensorLeft_le_fixedDiamondNorm T (u k) (v k)
              (le_of_eq (hunit_col V k)) (le_of_eq (hunit_col W k))
        _ = (∑ k, ENNReal.ofReal (σ k)) * fixedDiamondNorm T := by rw [← Finset.sum_mul]
        _ = ENNReal.ofReal (Matrix.traceNorm X) * fixedDiamondNorm T := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hσ_nn k), hσ_sum]
        _ ≤ 1 * fixedDiamondNorm T := by
            refine mul_le_mul_left ?_ _
            exact (ENNReal.ofReal_le_ofReal hX).trans_eq ENNReal.ofReal_one
        _ = fixedDiamondNorm T := one_mul _
    · exact bot_le

/-- **Source Eq. (A1)**: the fixed-reference diamond distance equals `finiteDiamondDistance`. -/
theorem fixedDiamondDistance_eq_finiteDiamondDistance {D E : ℕ}
    (T S : Operator D →ₗ[ℂ] Operator E) :
    fixedDiamondDistance T S = finiteDiamondDistance T S := by
  unfold fixedDiamondDistance finiteDiamondDistance
  rw [fixedDiamondNorm_eq_finiteDiamondNorm]

/-- **Source Appendix A, Properties 1 & 2**: triangle inequality (for both `A + B` and
`A - B`), sub-multiplicativity `‖A ∘ B‖_◇ ≤ ‖A‖_◇ ‖B‖_◇`, and power bound
`‖A^n‖_◇ ≤ ‖A‖_◇^n` for `fixedDiamondNorm`. -/
theorem fixedDiamondNorm_triangle_and_submul_pow {D : ℕ}
    (A B : Operator D →ₗ[ℂ] Operator D) (n : ℕ) :
    fixedDiamondNorm (A + B) ≤ fixedDiamondNorm A + fixedDiamondNorm B ∧
    fixedDiamondNorm (A - B) ≤ fixedDiamondNorm A + fixedDiamondNorm B ∧
    fixedDiamondNorm (A.comp B) ≤ fixedDiamondNorm A * fixedDiamondNorm B ∧
    fixedDiamondNorm (A ^ n) ≤ fixedDiamondNorm A ^ n := by
  have halg := finiteDiamondNorm_algebra D D D A B A
  have hneg : fixedDiamondNorm (-B) = fixedDiamondNorm B := by
    rw [fixedDiamondNorm_eq_finiteDiamondNorm, fixedDiamondNorm_eq_finiteDiamondNorm]
    unfold finiteDiamondNorm
    refine iSup_congr fun r => iSup_congr fun X => ?_
    split_ifs
    · have h1 : tensorLeft (-B) X = (-1 : ℂ) • tensorLeft B X := by
        ext a b
        change (-B) (fun i j => X (i, a.2) (j, b.2)) a.1 b.1 = _
        simp [tensorLeft]
      rw [h1, Matrix.traceNorm_smul]; simp
    · rfl
  have htri_add : fixedDiamondNorm (A + B) ≤ fixedDiamondNorm A + fixedDiamondNorm B := by
    simpa only [fixedDiamondNorm_eq_finiteDiamondNorm] using halg.1
  have htri_sub : fixedDiamondNorm (A - B) ≤ fixedDiamondNorm A + fixedDiamondNorm B := by
    rw [sub_eq_add_neg]
    have h := finiteDiamondNorm_algebra D D D A (-B) A
    have h' : fixedDiamondNorm (A + -B) ≤ fixedDiamondNorm A + fixedDiamondNorm (-B) := by
      simpa only [fixedDiamondNorm_eq_finiteDiamondNorm] using h.1
    rwa [hneg] at h'
  have hsubmul : fixedDiamondNorm (A.comp B) ≤ fixedDiamondNorm A * fixedDiamondNorm B := by
    have h := finiteDiamondNorm_algebra D D D B B A
    simpa only [fixedDiamondNorm_eq_finiteDiamondNorm] using h.2.1
  have hpow : fixedDiamondNorm (A ^ n) ≤ fixedDiamondNorm A ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, Module.End.one_eq_id, fixedDiamondNorm_eq_finiteDiamondNorm]
      have h1 : finiteDiamondNorm (LinearMap.id : Operator D →ₗ[ℂ] Operator D) ≤ ENNReal.ofReal 1 := by
        rw [finiteDiamondNorm_le_iff_uniform D D LinearMap.id 1 zero_le_one]
        intro r X
        have hid : tensorLeft (LinearMap.id : Operator D →ₗ[ℂ] Operator D) X = X := by
          ext a b; rfl
        rw [hid, one_mul]
      simpa only [ENNReal.ofReal_one] using h1
    | succ k ih =>
      have hsucc : A ^ (k + 1) = A.comp (A ^ k) := pow_succ' A k
      rw [hsucc, pow_succ']
      have hstep : fixedDiamondNorm (A.comp (A ^ k)) ≤ fixedDiamondNorm A * fixedDiamondNorm (A ^ k) := by
        have h := finiteDiamondNorm_algebra D D D (A ^ k) (A ^ k) A
        simpa only [fixedDiamondNorm_eq_finiteDiamondNorm] using h.2.1
      exact hstep.trans (mul_le_mul_right ih _)
  exact ⟨htri_add, htri_sub, hsubmul, hpow⟩

/-- **Source Eqs. (A3) & (A4)**: for any `σ` with `‖σ‖₁ ≤ 1` and any operator `M`,
`(1/2) ‖E(σ) - N(σ)‖₁ ≤ d_◇(E, N)` and `‖Tr[M E(σ)] - Tr[M N(σ)]‖ ≤ 2 ‖M‖ d_tr ≤ 2 ‖M‖ d_◇`. -/
theorem fixedDiamondDistance_trace_and_observable {D : ℕ}
    (E N : Operator D →ₗ[ℂ] Operator D) (σ M : Operator D) (hσ : Matrix.traceNorm σ ≤ 1) :
    ENNReal.ofReal ((1 / 2 : ℝ) * Matrix.traceNorm (E σ - N σ)) ≤ fixedDiamondDistance E N ∧
    ‖Matrix.trace (M * E σ) - Matrix.trace (M * N σ)‖ ≤
      2 * ‖M‖ * ((1 / 2 : ℝ) * Matrix.traceNorm (E σ - N σ)) ∧
    ENNReal.ofReal ‖Matrix.trace (M * E σ) - Matrix.trace (M * N σ)‖ ≤
      ENNReal.ofReal (2 * ‖M‖) * fixedDiamondDistance E N := by
  have htr_le : ENNReal.ofReal (Matrix.traceNorm (E σ - N σ)) ≤ fixedDiamondNorm (E - N) := by
    rw [fixedDiamondNorm_eq_finiteDiamondNorm]
    let e : Fin D × Fin 1 ≃ Fin D := Equiv.prodUnique (Fin D) (Fin 1)
    let X : Matrix (Fin D × Fin 1) (Fin D × Fin 1) ℂ := Matrix.reindex e.symm e.symm σ
    have hX : Matrix.traceNorm X ≤ 1 := by
      dsimp only [X]; rwa [diamond_traceNorm_reindex e.symm]
    have ht : tensorLeft (E - N) X = Matrix.reindex e.symm e.symm (E σ - N σ) := by
      ext p q; rfl
    have heq : Matrix.traceNorm (E σ - N σ) = Matrix.traceNorm (tensorLeft (E - N) X) := by
      rw [ht, diamond_traceNorm_reindex e.symm]
    rw [heq]
    unfold finiteDiamondNorm
    exact le_iSup_of_le 1 (le_iSup_of_le X (by simp [hX]))
  have hA3 : ENNReal.ofReal ((1 / 2 : ℝ) * Matrix.traceNorm (E σ - N σ)) ≤ fixedDiamondDistance E N := by
    unfold fixedDiamondDistance
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat, one_div]
    rw [hhalf]
    exact mul_le_mul_right htr_le _
  have hA4_tr : ‖Matrix.trace (M * E σ) - Matrix.trace (M * N σ)‖ ≤
      2 * ‖M‖ * ((1 / 2 : ℝ) * Matrix.traceNorm (E σ - N σ)) := by
    rw [← Matrix.trace_sub, ← Matrix.mul_sub]
    calc ‖Matrix.trace (M * (E σ - N σ))‖
        ≤ Matrix.traceNorm (M * (E σ - N σ)) := Matrix.abs_trace_le_traceNorm _
      _ ≤ ‖M‖ * Matrix.traceNorm (E σ - N σ) := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
      _ = 2 * ‖M‖ * ((1 / 2 : ℝ) * Matrix.traceNorm (E σ - N σ)) := by ring
  have hA4_diam : ENNReal.ofReal ‖Matrix.trace (M * E σ) - Matrix.trace (M * N σ)‖ ≤
      ENNReal.ofReal (2 * ‖M‖) * fixedDiamondDistance E N := by
    calc ENNReal.ofReal ‖Matrix.trace (M * E σ) - Matrix.trace (M * N σ)‖
        ≤ ENNReal.ofReal (2 * ‖M‖ * ((1 / 2 : ℝ) * Matrix.traceNorm (E σ - N σ))) :=
          ENNReal.ofReal_le_ofReal hA4_tr
      _ = ENNReal.ofReal (2 * ‖M‖) * ENNReal.ofReal ((1 / 2 : ℝ) * Matrix.traceNorm (E σ - N σ)) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (2 * ‖M‖) * fixedDiamondDistance E N := mul_le_mul_right hA3 _
  exact ⟨hA3, hA4_tr, hA4_diam⟩

/-! ## Appendix B (B13): Diamond-distance subadditivity under composition -/

/-- Subadditivity of `fixedDiamondDistance` under composition of diamond-contractive maps
(`‖U₁‖_◇ ≤ 1`, `‖E₂‖_◇ ≤ 1`). -/
theorem fixedDiamondDistance_comp_le {D : ℕ}
    (U₁ U₂ E₁ E₂ : Operator D →ₗ[ℂ] Operator D)
    (hU₁ : fixedDiamondNorm U₁ ≤ 1) (hE₂ : fixedDiamondNorm E₂ ≤ 1) :
    fixedDiamondDistance (U₁.comp U₂) (E₁.comp E₂) ≤
      fixedDiamondDistance U₁ E₁ + fixedDiamondDistance U₂ E₂ := by
  unfold fixedDiamondDistance
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  have hsplit : U₁.comp U₂ - E₁.comp E₂ = U₁.comp (U₂ - E₂) + (U₁ - E₁).comp E₂ := by
    ext X i j
    simp [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_sub]
  rw [hsplit]
  have htri := (fixedDiamondNorm_triangle_and_submul_pow (U₁.comp (U₂ - E₂)) ((U₁ - E₁).comp E₂) 1).1
  have h1 := (fixedDiamondNorm_triangle_and_submul_pow U₁ (U₂ - E₂) 1).2.2.1
  have h2 := (fixedDiamondNorm_triangle_and_submul_pow (U₁ - E₁) E₂ 1).2.2.1
  calc fixedDiamondNorm (U₁.comp (U₂ - E₂) + (U₁ - E₁).comp E₂)
      ≤ fixedDiamondNorm (U₁.comp (U₂ - E₂)) + fixedDiamondNorm ((U₁ - E₁).comp E₂) := htri
    _ ≤ fixedDiamondNorm U₁ * fixedDiamondNorm (U₂ - E₂) +
          fixedDiamondNorm (U₁ - E₁) * fixedDiamondNorm E₂ := add_le_add h1 h2
    _ ≤ 1 * fixedDiamondNorm (U₂ - E₂) + fixedDiamondNorm (U₁ - E₁) * 1 :=
        add_le_add (mul_le_mul_left hU₁ _) (mul_le_mul_right hE₂ _)
    _ = fixedDiamondNorm (U₁ - E₁) + fixedDiamondNorm (U₂ - E₂) := by rw [one_mul, mul_one, add_comm]

/-- **Source Eq. (B13)**: `d_◇(U^N, E^N) ≤ N · d_◇(U, E)` for diamond-contractive maps. -/
theorem fixedDiamondDistance_pow_le {D : ℕ}
    (U E : Operator D →ₗ[ℂ] Operator D)
    (hU : fixedDiamondNorm U ≤ 1) (hE : fixedDiamondNorm E ≤ 1) (N : ℕ) :
    fixedDiamondDistance (U ^ N) (E ^ N) ≤ (N : ℝ≥0∞) * fixedDiamondDistance U E := by
  induction N with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]
    rw [fixedDiamondDistance, sub_self, fixedDiamondNorm_eq_finiteDiamondNorm,
      finiteDiamondNorm_zero, mul_zero]
  | succ k ih =>
    have hEk : fixedDiamondNorm (E ^ k) ≤ 1 := by
      calc fixedDiamondNorm (E ^ k)
          ≤ fixedDiamondNorm E ^ k := (fixedDiamondNorm_triangle_and_submul_pow E E k).2.2.2
        _ ≤ 1 ^ k := pow_le_pow_left' hE k
        _ = 1 := one_pow k
    have hstep := fixedDiamondDistance_comp_le U (U ^ k) E (E ^ k) hU hEk
    have hpow_succ : U ^ (k + 1) = U.comp (U ^ k) := pow_succ' U k
    have hE_succ : E ^ (k + 1) = E.comp (E ^ k) := pow_succ' E k
    rw [hpow_succ, hE_succ]
    calc fixedDiamondDistance (U.comp (U ^ k)) (E.comp (E ^ k))
        ≤ fixedDiamondDistance U E + fixedDiamondDistance (U ^ k) (E ^ k) := hstep
      _ ≤ fixedDiamondDistance U E + (k : ℝ≥0∞) * fixedDiamondDistance U E :=
          add_le_add le_rfl ih
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * fixedDiamondDistance U E := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Compose a list of linear maps from left to right (outermost first). -/
noncomputable def compList {D : ℕ} : List (Operator D →ₗ[ℂ] Operator D) → (Operator D →ₗ[ℂ] Operator D)
  | [] => LinearMap.id
  | f :: fs => f.comp (compList fs)

/-- Diamond norm of a list composition of contractive maps is at most `1`. -/
theorem fixedDiamondNorm_compList_le_one {D : ℕ} :
    ∀ fs : List (Operator D →ₗ[ℂ] Operator D),
      (∀ f ∈ fs, fixedDiamondNorm f ≤ 1) → fixedDiamondNorm (compList fs) ≤ 1
  | [], _ => by
    have h0 := (fixedDiamondNorm_triangle_and_submul_pow
      (LinearMap.id : Operator D →ₗ[ℂ] Operator D) LinearMap.id 0).2.2.2
    simpa only [compList, pow_zero, Module.End.one_eq_id] using h0
  | f :: fs, hfs => by
    have hf : fixedDiamondNorm f ≤ 1 := hfs f (List.mem_cons_self ..)
    have hrest : fixedDiamondNorm (compList fs) ≤ 1 :=
      fixedDiamondNorm_compList_le_one fs (fun g hg => hfs g (List.mem_cons_of_mem f hg))
    have hsub := (fixedDiamondNorm_triangle_and_submul_pow f (compList fs) 1).2.2.1
    exact hsub.trans ((mul_le_mul' hf hrest).trans_eq (one_mul 1))

/-- General chain subadditivity of `fixedDiamondDistance` across `m` stages. -/
theorem fixedDiamondDistance_fin_comp_le {D m : ℕ}
    (U E : Fin m → (Operator D →ₗ[ℂ] Operator D))
    (hU : ∀ k, fixedDiamondNorm (U k) ≤ 1) (hE : ∀ k, fixedDiamondNorm (E k) ≤ 1) :
    fixedDiamondDistance (compList (List.ofFn U)) (compList (List.ofFn E)) ≤
      ∑ k : Fin m, fixedDiamondDistance (U k) (E k) := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, compList, Finset.univ_eq_empty, Finset.sum_empty]
    rw [fixedDiamondDistance, sub_self, fixedDiamondNorm_eq_finiteDiamondNorm,
      finiteDiamondNorm_zero, mul_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, compList, compList, Fin.sum_univ_succ]
    have hEtail : fixedDiamondNorm (compList (List.ofFn fun i : Fin n => E i.succ)) ≤ 1 := by
      refine fixedDiamondNorm_compList_le_one _ ?_
      intro f hf
      rw [List.mem_ofFn] at hf
      rcases hf with ⟨i, rfl⟩
      exact hE i.succ
    have hstep := fixedDiamondDistance_comp_le (U 0) (compList (List.ofFn fun i : Fin n => U i.succ))
      (E 0) (compList (List.ofFn fun i : Fin n => E i.succ)) (hU 0) hEtail
    exact hstep.trans (add_le_add le_rfl (ih (fun i => U i.succ) (fun i => E i.succ)
      (fun i => hU i.succ) (fun i => hE i.succ)))

/-! ## Appendix B (B1–B12): Liouvillian representation, series expansion, and factorial tail -/

/-- Source Eq. (B2): the Liouvillian superoperator `L(ρ) = i (H ρ - ρ H)`. -/
noncomputable def liouvillian {D : ℕ} (H : Operator D) : Operator D →ₗ[ℂ] Operator D where
  toFun ρ := Complex.I • (H * ρ - ρ * H)
  map_add' ρ σ := by
    rw [Matrix.mul_add, Matrix.add_mul, ← smul_add]
    congr 1; abel
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, RingHom.id_apply]
    rw [smul_comm]

/-- Source Eq. (B1) LHS: unitary conjugation channel `U(ρ) = e^{itH} ρ e^{-itH}`. -/
noncomputable def unitaryChannel {D : ℕ} (H : Operator D) (t : ℝ) : Operator D →ₗ[ℂ] Operator D where
  toFun ρ :=
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * ρ *
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)
  map_add' ρ σ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The unitary channel of a Hermitian operator has diamond norm at most `1`. -/
theorem fixedDiamondNorm_unitaryChannel_le_one {D : ℕ} (H : Operator D)
    (hH : H.IsHermitian) (t : ℝ) :
    fixedDiamondNorm (unitaryChannel H t) ≤ 1 := by
  have hU : NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    have h := hamiltonianEvolution_unitary hH (-t)
    have heq : HamiltonianEvolution H (-t) = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
      unfold HamiltonianEvolution; congr 1; push_cast; ring_nf
    rwa [heq] at h
  have hU_adj : (NormedSpace.exp ((Complex.I * (t : ℂ)) • H))ᴴ =
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 1; simp [RCLike.star_def]
  rw [fixedDiamondNorm_eq_finiteDiamondNorm]
  have h1 : finiteDiamondNorm (unitaryChannel H t) ≤ ENNReal.ofReal 1 := by
    rw [finiteDiamondNorm_le_iff_uniform D D (unitaryChannel H t) 1 zero_le_one]
    intro r X
    rw [one_mul]
    have hten : tensorLeft (unitaryChannel H t) X =
        TensorGate (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) (1 : Operator r) * X *
          (TensorGate (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) (1 : Operator r))ᴴ := by
      have heq_cb : unitaryChannel H t = conjBranch (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) := by
        ext ρ i j
        simp [unitaryChannel, conjBranch, hU_adj]
      rw [heq_cb, tensorLeft_conjBranch]
    rw [hten, finite_reference_unitary_traceNorm _ r X hU]
  simpa only [ENNReal.ofReal_one] using h1

/-- Binomial formula for iterated Liouvillian:
`L^n(ρ) = ∑_{k=0}^n C(n, k) (i H)^k ρ (-i H)^{n - k}`. -/
private lemma liouvillian_pow_eq_binomial {D : ℕ} (H ρ : Operator D) (n : ℕ) :
    ((liouvillian H) ^ n) ρ =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) • ((Complex.I • H) ^ k * ρ * (-(Complex.I • H)) ^ (n - k)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep : ((liouvillian H) ^ (m + 1)) ρ = liouvillian H (((liouvillian H) ^ m) ρ) := by
      rw [pow_succ']; rfl
    rw [hstep, ih]
    have hL : ∀ X : Operator D, liouvillian H X = (Complex.I • H) * X + X * (-(Complex.I • H)) := fun X => by
      change Complex.I • (H * X - X * H) = _
      rw [smul_sub, sub_eq_add_neg, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul]
    rw [hL, Matrix.mul_sum, Matrix.sum_mul]
    have hA : ∑ k ∈ Finset.range (m + 1),
        (Complex.I • H) * ((Nat.choose m k : ℂ) • ((Complex.I • H) ^ k * ρ * (-(Complex.I • H)) ^ (m - k))) =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℂ) • ((Complex.I • H) ^ (k + 1) * ρ * (-(Complex.I • H)) ^ (m - k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ']
    have hB : ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose m k : ℂ) • ((Complex.I • H) ^ k * ρ * (-(Complex.I • H)) ^ (m - k))) * (-(Complex.I • H)) =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℂ) • ((Complex.I • H) ^ k * ρ * (-(Complex.I • H)) ^ (m - k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← pow_succ]
    rw [hA, hB]
    rw [Finset.sum_range_succ' (fun j =>
      (Nat.choose (m + 1) j : ℂ) • ((Complex.I • H) ^ j * ρ * (-(Complex.I • H)) ^ (m + 1 - j)))]
    rw [Finset.sum_range_succ' (fun k =>
      (Nat.choose m k : ℂ) • ((Complex.I • H) ^ k * ρ * (-(Complex.I • H)) ^ (m - k + 1)))]
    rw [Finset.sum_range_succ (fun k =>
      (Nat.choose m k : ℂ) • ((Complex.I • H) ^ (k + 1) * ρ * (-(Complex.I • H)) ^ (m - k)))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      pow_zero, one_mul, mul_one, Nat.cast_one, one_smul]
    rw [Finset.sum_range_succ (fun j =>
      (Nat.choose (m + 1) (j + 1) : ℂ) • ((Complex.I • H) ^ (j + 1) * ρ * (-(Complex.I • H)) ^ (m + 1 - (j + 1))))]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_smul]
    have hmid : (∑ k ∈ Finset.range m,
        (Nat.choose m k : ℂ) • ((Complex.I • H) ^ (k + 1) * ρ * (-(Complex.I • H)) ^ (m - k))) +
      (∑ k ∈ Finset.range m,
        (Nat.choose m (k + 1) : ℂ) • ((Complex.I • H) ^ (k + 1) * ρ * (-(Complex.I • H)) ^ (m - (k + 1) + 1))) =
      ∑ j ∈ Finset.range m,
        (Nat.choose (m + 1) (j + 1) : ℂ) • ((Complex.I • H) ^ (j + 1) * ρ * (-(Complex.I • H)) ^ (m + 1 - (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hexp1 : m - (j + 1) + 1 = m - j := by omega
      have hexp2 : m + 1 - (j + 1) = m - j := by omega
      rw [hexp1, hexp2, ← add_smul]
      congr 1
      exact_mod_cast (Nat.choose_succ_succ m j).symm
    rw [← hmid]
    abel

private lemma opNorm_pow_le {D : ℕ} (M : Operator D) (k : ℕ) : ‖M ^ k‖ ≤ ‖M‖ ^ k := by
  induction k with
  | zero => simpa using (l2_norm_one_le (I := Fin D))
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))

/-- **Source Eq. (B1)**: exact Liouvillian exponential series
`e^{itH} ρ e^{-itH} = ∑_{n=0}^∞ (t^n / n!) L^n(ρ)`. -/
theorem unitaryChannel_eq_exp_liouvillian {D : ℕ} (H : Operator D) (t : ℝ) (ρ : Operator D) :
    unitaryChannel H t ρ =
      ∑' n : ℕ, (((t : ℂ) ^ n / (n.factorial : ℂ)) • ((liouvillian H) ^ n) ρ) := by
  let A : Matrix (Fin D) (Fin D) ℂ := (Complex.I * (t : ℂ)) • H
  let f : ℕ → Matrix (Fin D) (Fin D) ℂ := fun k => (((k.factorial : ℂ)⁻¹) • (A ^ k)) * ρ
  let g : ℕ → Matrix (Fin D) (Fin D) ℂ := fun m => ((m.factorial : ℂ)⁻¹) • ((-A) ^ m)
  have hf_sum : Summable (fun k => ‖f k‖) := by
    have hbase : Summable (fun k : ℕ => ‖A‖ ^ k / (k.factorial : ℝ)) := by
      simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial ‖A‖
    have h1 : Summable (fun k : ℕ => (‖A‖ ^ k / (k.factorial : ℝ)) * ‖ρ‖) :=
      hbase.mul_right ‖ρ‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) h1
    dsimp only [f]
    calc ‖((k.factorial : ℂ)⁻¹ • A ^ k) * ρ‖
        ≤ ‖(k.factorial : ℂ)⁻¹ • A ^ k‖ * ‖ρ‖ := norm_mul_le _ _
      _ ≤ (‖A‖ ^ k / (k.factorial : ℝ)) * ‖ρ‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg ρ)
          rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (opNorm_pow_le A k) (by positivity)
  have hg_sum : Summable (fun m => ‖g m‖) := by
    have h1 : Summable (fun m : ℕ => ‖-A‖ ^ m / (m.factorial : ℝ)) := by
      simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial ‖-A‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) h1
    dsimp only [g]
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (opNorm_pow_le (-A) m) (by positivity)
  have hL : (∑' k, f k) * (∑' m, g m) = unitaryChannel H t ρ := by
    have hA : ∑' k, f k = NormedSpace.exp A * ρ := by
      have hexp : ∑' k, ((k.factorial : ℂ)⁻¹) • A ^ k = NormedSpace.exp A := by
        rw [NormedSpace.exp_eq_tsum ℂ]
      have hbase_sum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
        refine NormedSpace.expSeries_summable_of_mem_ball' (𝕂 := ℂ) A ?_
        rw [NormedSpace.expSeries_radius_eq_top]
        exact edist_lt_top A 0
      let mulR : Operator D →L[ℂ] Operator D :=
        { toLinearMap :=
            { toFun := fun M => M * ρ
              map_add' := fun X Y => Matrix.add_mul X Y ρ
              map_smul' := fun c X => Matrix.smul_mul c X ρ }
          cont := continuous_id.mul continuous_const }
      have hmap := mulR.map_tsum hbase_sum
      rw [hexp] at hmap
      exact hmap.symm
    have hnegA : ∑' m, g m = NormedSpace.exp (-A) := by
      dsimp only [g]
      rw [NormedSpace.exp_eq_tsum ℂ]
    rw [hA, hnegA]
    simp only [unitaryChannel, A, neg_smul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hL, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_sum hg_sum]
  refine tsum_congr fun n => ?_
  rw [liouvillian_pow_eq_binomial, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m => f k * g m)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : ((Nat.choose n k : ℂ) * (k.factorial : ℂ)) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hAk : A ^ k = (t : ℂ) ^ k • (Complex.I • H) ^ k := by
    have hA' : A = (t : ℂ) • (Complex.I • H) := by simp [A, smul_smul, mul_comm]
    rw [hA', smul_pow]
  have hnegAk : (-A) ^ (n - k) = (t : ℂ) ^ (n - k) • (-(Complex.I • H)) ^ (n - k) := by
    have hA' : -A = (t : ℂ) • (-(Complex.I • H)) := by simp [A, smul_smul, mul_comm, smul_neg]
    rw [hA', smul_pow]
  dsimp only [f, g]
  rw [hAk, hnegAk, smul_smul, smul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  congr 1
  have htpow : (t : ℂ) ^ k * (t : ℂ) ^ (n - k) = (t : ℂ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  calc (k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k * (((n - k).factorial : ℂ)⁻¹ * (t : ℂ) ^ (n - k))
      = ((t : ℂ) ^ k * (t : ℂ) ^ (n - k)) / ((k.factorial : ℂ) * ((n - k).factorial : ℂ)) := by
        field_simp
    _ = (t : ℂ) ^ n / ((k.factorial : ℂ) * ((n - k).factorial : ℂ)) := by rw [htpow]
    _ = (t : ℂ) ^ n / (n.factorial : ℂ) * (Nat.choose n k : ℂ) := by
        field_simp [hfn, hfk, hfnk]
        rw [← hchoose]; ring

/-- **Source Eqs. (B3) & (B5)**: `‖L‖_◇ ≤ 2 ‖H‖`. -/
theorem fixedDiamondNorm_liouvillian_le {D : ℕ} (H : Operator D) :
    fixedDiamondNorm (liouvillian H) ≤ ENNReal.ofReal (2 * ‖H‖) := by
  rw [fixedDiamondNorm_eq_finiteDiamondNorm,
    finiteDiamondNorm_le_iff_uniform D D (liouvillian H) (2 * ‖H‖) (by positivity)]
  intro r X
  have hten : tensorLeft (liouvillian H) X =
      Complex.I • (TensorGate H (1 : Operator r) * X - X * TensorGate H (1 : Operator r)) := by
    ext ⟨i, α⟩ ⟨j, β⟩
    let blk : Operator D := fun a b => X (a, α) (b, β)
    change Complex.I * ((H * blk) i j - (blk * H) i j) = _
    simp only [blk, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, TensorGate,
      Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
    congr 1; congr 1
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single α]
      · simp
      · intro γ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ α) h
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ β) h
  rw [hten, Matrix.traceNorm_smul, Complex.norm_I, one_mul]
  have hH1 : ‖TensorGate H (1 : Operator r)‖ ≤ ‖H‖ := by
    rw [l2_norm_tensorGate]
    exact (mul_le_mul_of_nonneg_left l2_norm_one_le (norm_nonneg H)).trans_eq (mul_one _)
  calc Matrix.traceNorm (TensorGate H (1 : Operator r) * X - X * TensorGate H (1 : Operator r))
      ≤ Matrix.traceNorm (TensorGate H (1 : Operator r) * X) +
          Matrix.traceNorm (-(X * TensorGate H (1 : Operator r))) := by
        rw [sub_eq_add_neg]; exact Matrix.traceNorm_add_le _ _
    _ = Matrix.traceNorm (TensorGate H (1 : Operator r) * X) +
          Matrix.traceNorm (X * TensorGate H (1 : Operator r)) := by
        rw [show -(X * TensorGate H (1 : Operator r)) = (-1 : ℂ) • (X * TensorGate H (1 : Operator r)) by simp,
          Matrix.traceNorm_smul]; simp
    _ ≤ ‖TensorGate H (1 : Operator r)‖ * Matrix.traceNorm X +
          Matrix.traceNorm X * ‖TensorGate H (1 : Operator r)‖ :=
        add_le_add (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _) (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _)
    _ ≤ ‖H‖ * Matrix.traceNorm X + Matrix.traceNorm X * ‖H‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hH1 (Matrix.traceNorm_nonneg X))
          (mul_le_mul_of_nonneg_left hH1 (Matrix.traceNorm_nonneg X))
    _ = 2 * ‖H‖ * Matrix.traceNorm X := by ring

/-- **Source Eq. (B4)**: linearity of the Liouvillian, `L(∑_j h_j H_j) = ∑_j h_j L_j`. -/
theorem liouvillian_sum {L D : ℕ} (h : Fin L → ℝ) (H : Fin L → Operator D) :
    liouvillian (∑ j, (h j : ℂ) • H j) = ∑ j, (h j : ℂ) • liouvillian (H j) := by
  ext ρ i j
  rw [linearMap_finset_sum_apply]
  have hM : liouvillian (∑ k, (h k : ℂ) • H k) ρ = ∑ k, ((h k : ℂ) • liouvillian (H k)) ρ := by
    change Complex.I • ((∑ k, (h k : ℂ) • H k) * ρ - ρ * (∑ k, (h k : ℂ) • H k)) = _
    rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply]
    change Complex.I • ((h k : ℂ) • H k * ρ - ρ * ((h k : ℂ) • H k)) =
      (h k : ℂ) • (Complex.I • (H k * ρ - ρ * H k))
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm]
  exact congrFun (congrFun hM i) j

/-- Source Eq. (B6): one-step qDRIFT channel `E = ∑_j p_j e^{τ L_j}` with `p_j = h_j / λ`. -/
noncomputable def qdriftChannel {L D : ℕ} (h : Fin L → ℝ) (H : Fin L → Operator D)
    (lam τ : ℝ) : Operator D →ₗ[ℂ] Operator D :=
  ∑ j, ((h j / lam : ℝ) : ℂ) • unitaryChannel (H j) τ

/-- **Source Eq. (B11) (Childs–Maslov–Nam–Ross–Su Lemma F.2)**: for ALL `x ≥ 0`,
`∑_{n=2}^∞ x^n / n! ≤ (x² / 2) e^x`. -/
theorem exp_tail_bound_from_two (x : ℝ) (hx : 0 ≤ x) :
    (∑' n : ℕ, if 2 ≤ n then x ^ n / (n.factorial : ℝ) else 0) ≤
      x ^ 2 / 2 * Real.exp x := by
  have hsum_exp : Summable (fun m : ℕ => x ^ m / (m.factorial : ℝ)) := by
    simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial x
  have hsum_rhs : Summable (fun m : ℕ => (x ^ 2 / 2) * (x ^ m / (m.factorial : ℝ))) :=
    hsum_exp.mul_left (x ^ 2 / 2)
  have hshift : (∑' n : ℕ, if 2 ≤ n then x ^ n / (n.factorial : ℝ) else 0) =
      ∑' m : ℕ, x ^ (m + 2) / ((m + 2).factorial : ℝ) := by
    have hsum_ite : Summable (fun n : ℕ => if 2 ≤ n then x ^ n / (n.factorial : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs; exact le_rfl; positivity) hsum_exp
    rw [hsum_ite.tsum_eq_zero_add]
    simp only [show ¬ (2 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add]
    have hsum1 : Summable (fun n : ℕ => if 2 ≤ n + 1 then x ^ (n + 1) / ((n + 1).factorial : ℝ) else 0) :=
      (summable_nat_add_iff 1).mpr hsum_ite
    rw [hsum1.tsum_eq_zero_add]
    simp only [show ¬ (2 ≤ (0 : ℕ) + 1) by omega, ↓reduceIte, zero_add]
    refine tsum_congr fun m => by simp [show 2 ≤ m + 1 + 1 by omega]
  rw [hshift]
  have hsum_lhs : Summable (fun m : ℕ => x ^ (m + 2) / ((m + 2).factorial : ℝ)) :=
    (summable_nat_add_iff 2).mpr hsum_exp
  have hterm_le : ∀ m : ℕ,
      x ^ (m + 2) / ((m + 2).factorial : ℝ) ≤ (x ^ 2 / 2) * (x ^ m / (m.factorial : ℝ)) := by
    intro m
    have hfac : (2 : ℝ) * (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
      have hnat : 2 * m.factorial ≤ (m + 2).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
        exact Nat.mul_le_mul_right m.factorial (by nlinarith)
      exact_mod_cast hnat
    have hpow : x ^ (m + 2) = x ^ 2 * x ^ m := by rw [pow_add]; ring
    rw [hpow, show (x ^ 2 / 2) * (x ^ m / (m.factorial : ℝ)) =
      (x ^ 2 * x ^ m) / (2 * (m.factorial : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  calc ∑' m : ℕ, x ^ (m + 2) / ((m + 2).factorial : ℝ)
      ≤ ∑' m : ℕ, (x ^ 2 / 2) * (x ^ m / (m.factorial : ℝ)) :=
        hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
    _ = (x ^ 2 / 2) * ∑' m : ℕ, x ^ m / (m.factorial : ℝ) := tsum_mul_left
    _ = x ^ 2 / 2 * Real.exp x := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma norm_liouvillian_pow_le {D : ℕ} (H ρ : Operator D) (k : ℕ) :
    ‖((liouvillian H) ^ k) ρ‖ ≤ (2 * ‖H‖) ^ k * ‖ρ‖ := by
  induction k with
  | zero => simp
  | succ m ihm =>
    have hstep : ((liouvillian H) ^ (m + 1)) ρ = liouvillian H (((liouvillian H) ^ m) ρ) := by
      rw [pow_succ']; rfl
    rw [hstep, pow_succ']
    have h1 : ∀ Y : Operator D, ‖liouvillian H Y‖ ≤ 2 * ‖H‖ * ‖Y‖ := fun Y => by
      change ‖Complex.I • (H * Y - Y * H)‖ ≤ _
      rw [norm_smul, Complex.norm_I, one_mul]
      calc ‖H * Y - Y * H‖
          ≤ ‖H * Y‖ + ‖Y * H‖ := norm_sub_le _ _
        _ ≤ ‖H‖ * ‖Y‖ + ‖Y‖ * ‖H‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖H‖ * ‖Y‖ := by ring
    calc ‖liouvillian H (((liouvillian H) ^ m) ρ)‖
        ≤ 2 * ‖H‖ * ‖((liouvillian H) ^ m) ρ‖ := h1 _
      _ ≤ 2 * ‖H‖ * ((2 * ‖H‖) ^ m * ‖ρ‖) := mul_le_mul_of_nonneg_left ihm (by positivity)
      _ = 2 * ‖H‖ * (2 * ‖H‖) ^ m * ‖ρ‖ := by ring

private lemma summable_liouvillian_series {D : ℕ} (H ρ : Operator D) (s : ℝ) (hs : 0 ≤ s) :
    Summable (fun n : ℕ => (((s : ℂ) ^ n / (n.factorial : ℂ)) • ((liouvillian H) ^ n) ρ)) := by
  have hbase : Summable (fun n : ℕ => (2 * ‖H‖ * s) ^ n / (n.factorial : ℝ)) := by
    simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial (2 * ‖H‖ * s)
  refine Summable.of_norm_bounded (g := fun n =>
      ((2 * ‖H‖ * s) ^ n / (n.factorial : ℝ)) * ‖ρ‖) (hbase.mul_right _) fun n => ?_
  rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs, Complex.norm_natCast]
  calc s ^ n / (n.factorial : ℝ) * ‖((liouvillian H) ^ n) ρ‖
      ≤ s ^ n / (n.factorial : ℝ) * ((2 * ‖H‖) ^ n * ‖ρ‖) :=
        mul_le_mul_of_nonneg_left (norm_liouvillian_pow_le H ρ n) (by positivity)
    _ = ((2 * ‖H‖ * s) ^ n / (n.factorial : ℝ)) * ‖ρ‖ := by rw [mul_pow]; ring

/-- Trace norm of an absolutely convergent series of matrices is at most the series of trace norms. -/
private lemma traceNorm_tsum_le {n : Type} [Fintype n] [DecidableEq n]
    (f : ℕ → Matrix n n ℂ) (hf : Summable (fun k => Matrix.traceNorm (f k)))
    (hf_norm : Summable (fun k => ‖f k‖)) :
    Matrix.traceNorm (∑' k, f k) ≤ ∑' k, Matrix.traceNorm (f k) := by
  obtain ⟨U, hU⟩ := (Matrix.traceNorm_eq_max_re_tr_U (∑' k, f k)).1
  have hUn : ‖U.val‖ ≤ 1 := unitary_opNorm_le_one U
  have hterm_re : ∀ k, ((U.val * f k).trace).re ≤ Matrix.traceNorm (f k) := fun k => by
    calc ((U.val * f k).trace).re
        ≤ ‖(U.val * f k).trace‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ Matrix.traceNorm (U.val * f k) := Matrix.abs_trace_le_traceNorm _
      _ ≤ ‖U.val‖ * Matrix.traceNorm (f k) := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
      _ ≤ 1 * Matrix.traceNorm (f k) := mul_le_mul_of_nonneg_right hUn (Matrix.traceNorm_nonneg _)
      _ = Matrix.traceNorm (f k) := one_mul _
  have htr_cont : Continuous (fun M : Matrix n n ℂ => (M.trace).re) := by
    refine Complex.continuous_re.comp ?_
    change Continuous (fun M : Matrix n n ℂ => ∑ i : n, M i i)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  have hsum_eq : ((U.val * ∑' k, f k).trace).re = ∑' k, ((U.val * f k).trace).re := by
    let mulL : Matrix n n ℂ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun M => ((U.val * M).trace).re
            map_add' := fun A B => by simp [Matrix.mul_add, Matrix.trace_add]
            map_smul' := fun c A => by
              simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul] }
        cont := htr_cont.comp (continuous_const.mul continuous_id) }
    exact mulL.map_tsum hf_norm.of_norm
  rw [← hU, hsum_eq]
  have hsum_re : Summable (fun k => ((U.val * f k).trace).re) := by
    refine Summable.of_norm_bounded (g := fun k => Matrix.traceNorm (f k)) hf fun k => ?_
    rw [Real.norm_eq_abs]
    calc |((U.val * f k).trace).re|
        ≤ ‖(U.val * f k).trace‖ := Complex.abs_re_le_norm _
      _ ≤ Matrix.traceNorm (U.val * f k) := Matrix.abs_trace_le_traceNorm _
      _ ≤ ‖U.val‖ * Matrix.traceNorm (f k) := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
      _ ≤ Matrix.traceNorm (f k) := (mul_le_mul_of_nonneg_right hUn (Matrix.traceNorm_nonneg _)).trans_eq (one_mul _)
  exact hsum_re.tsum_le_tsum hterm_re hf

private lemma tsum_sub_eq_tsum_from_two {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (u v : ℕ → E) (hu : Summable (fun n => ‖u n‖)) (hv : Summable (fun n => ‖v n‖))
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    (∑' n, u n) - (∑' n, v n) = ∑' n : ℕ, if 2 ≤ n then u n - v n else 0 := by
  rw [← hu.of_norm.tsum_sub hv.of_norm]
  have hsum_diff : Summable (fun n => u n - v n) := hu.of_norm.sub hv.of_norm
  have hsum_ite : Summable (fun n => if 2 ≤ n then u n - v n else 0) :=
    Summable.of_norm_bounded (g := fun n => ‖u n‖ + ‖v n‖) (hu.add hv) fun n => by
      split_ifs
      · exact norm_sub_le _ _
      · rw [norm_zero]; positivity
  rw [hsum_diff.tsum_eq_zero_add, hsum_ite.tsum_eq_zero_add]
  simp only [h0, sub_self, show ¬ (2 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add]
  have hsum_diff1 : Summable (fun n => u (n + 1) - v (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_diff
  have hsum_ite1 : Summable (fun n => if 2 ≤ n + 1 then u (n + 1) - v (n + 1) else 0) :=
    (summable_nat_add_iff 1).mpr hsum_ite
  rw [hsum_diff1.tsum_eq_zero_add, hsum_ite1.tsum_eq_zero_add]
  simp only [h1, sub_self, show ¬ (2 ≤ (0 : ℕ) + 1) by omega, ↓reduceIte, zero_add]
  refine tsum_congr fun m => by simp [show 2 ≤ m + 1 + 1 by omega]

private lemma tensorLeft_unitaryChannel_eq_tsum {D r : ℕ} (H : Operator D) (s : ℝ) (hs : 0 ≤ s)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ)
    (hsum : Summable (fun n : ℕ =>
      ‖(((s : ℂ) ^ n / (n.factorial : ℂ)) • tensorLeft ((liouvillian H) ^ n) X)‖)) :
    tensorLeft (unitaryChannel H s) X =
      ∑' n : ℕ, (((s : ℂ) ^ n / (n.factorial : ℂ)) • tensorLeft ((liouvillian H) ^ n) X) := by
  ext a b
  let blk : Operator D := fun i j => X (i, a.2) (j, b.2)
  have hpt : tensorLeft (unitaryChannel H s) X a b =
      ∑' n : ℕ, (((s : ℂ) ^ n / (n.factorial : ℂ)) • tensorLeft ((liouvillian H) ^ n) X) a b := by
    change unitaryChannel H s blk a.1 b.1 = _
    rw [unitaryChannel_eq_exp_liouvillian]
    let eval_ab : Operator D →L[ℂ] ℂ :=
      { toLinearMap := { toFun := fun M => M a.1 b.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        cont := (continuous_apply b.1).comp (continuous_apply a.1) }
    exact eval_ab.map_tsum (summable_liouvillian_series H blk s hs)
  rw [hpt]
  let evalX : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ →L[ℂ] ℂ :=
    { toLinearMap := { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      cont := (continuous_apply b).comp (continuous_apply a) }
  exact (evalX.map_tsum hsum.of_norm).symm

private lemma tensorLeft_qdriftChannel_eq_tsum {L D r : ℕ}
    (h : Fin L → ℝ) (H : Fin L → Operator D) (lam s : ℝ) (hs : 0 ≤ s)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ)
    (hsum : Summable (fun n : ℕ =>
      ‖(∑ j : Fin L, ((h j / lam : ℝ) : ℂ) •
          ((((s : ℂ) ^ n / (n.factorial : ℂ)) • tensorLeft ((liouvillian (H j)) ^ n) X)))‖)) :
    tensorLeft (qdriftChannel h H lam s) X =
      ∑' n : ℕ, ∑ j : Fin L, ((h j / lam : ℝ) : ℂ) •
        ((((s : ℂ) ^ n / (n.factorial : ℂ)) • tensorLeft ((liouvillian (H j)) ^ n) X)) := by
  ext a b
  let blk : Operator D := fun i j => X (i, a.2) (j, b.2)
  have hpt : tensorLeft (qdriftChannel h H lam s) X a b =
      ∑' n : ℕ, (∑ j : Fin L, ((h j / lam : ℝ) : ℂ) •
        ((((s : ℂ) ^ n / (n.factorial : ℂ)) • tensorLeft ((liouvillian (H j)) ^ n) X))) a b := by
    change (qdriftChannel h H lam s blk) a.1 b.1 = _
    unfold qdriftChannel
    rw [linearMap_finset_sum_apply]
    simp only [Matrix.sum_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
    let eval_ab : Operator D →L[ℂ] ℂ :=
      { toLinearMap := { toFun := fun M => M a.1 b.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        cont := (continuous_apply b.1).comp (continuous_apply a.1) }
    have hsum_j : ∀ j : Fin L,
        Summable (fun n : ℕ => ((h j / lam : ℝ) : ℂ) *
          (((s : ℂ) ^ n / (n.factorial : ℂ)) * (((liouvillian (H j)) ^ n) blk) a.1 b.1)) := fun j =>
      (eval_ab.summable (summable_liouvillian_series (H j) blk s hs)).mul_left ((h j / lam : ℝ) : ℂ)
    have hstep_j : ∀ j : Fin L,
        ((h j / lam : ℝ) : ℂ) * unitaryChannel (H j) s blk a.1 b.1 =
        ∑' n : ℕ, ((h j / lam : ℝ) : ℂ) *
          (((s : ℂ) ^ n / (n.factorial : ℂ)) * (((liouvillian (H j)) ^ n) blk) a.1 b.1) := fun j => by
      have heval : (∑' n : ℕ, (((s : ℂ) ^ n / (n.factorial : ℂ)) • ((liouvillian (H j)) ^ n) blk)) a.1 b.1 =
          ∑' n : ℕ, (((s : ℂ) ^ n / (n.factorial : ℂ)) * (((liouvillian (H j)) ^ n) blk) a.1 b.1) :=
        eval_ab.map_tsum (summable_liouvillian_series (H j) blk s hs)
      rw [unitaryChannel_eq_exp_liouvillian, heval, ← tsum_mul_left]
    simp_rw [hstep_j]
    rw [← Summable.tsum_finsetSum (fun j _ => hsum_j j)]
    refine tsum_congr fun n => ?_
    simp only [tensorLeft, blk]
  rw [hpt]
  let evalX : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ →L[ℂ] ℂ :=
    { toLinearMap := { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      cont := (continuous_apply b).comp (continuous_apply a) }
  exact (evalX.map_tsum hsum.of_norm).symm

private lemma traceNorm_tsum_from_two_le {n : Type} [Fintype n] [DecidableEq n]
    (u v : ℕ → Matrix n n ℂ) (c : ℕ → ℝ) (M : ℝ)
    (hc_sum : Summable (fun k => if 2 ≤ k then c k else 0))
    (hu : ∀ k, Matrix.traceNorm (u k) ≤ c k * M)
    (hv : ∀ k, Matrix.traceNorm (v k) ≤ c k * M) :
    Matrix.traceNorm (∑' k : ℕ, if 2 ≤ k then u k - v k else 0) ≤
      (2 * ∑' k : ℕ, if 2 ≤ k then c k else 0) * M := by
  let w : ℕ → Matrix n n ℂ := fun k => if 2 ≤ k then u k - v k else 0
  have hterm : ∀ k : ℕ, Matrix.traceNorm (w k) ≤ (if 2 ≤ k then 2 * c k else 0) * M := by
    intro k
    dsimp only [w]
    by_cases hk : 2 ≤ k
    · simp only [hk, ↓reduceIte]
      have h1 : Matrix.traceNorm (u k - v k) ≤ Matrix.traceNorm (u k) + Matrix.traceNorm (v k) := by
        rw [sub_eq_add_neg]
        refine (Matrix.traceNorm_add_le _ _).trans_eq ?_
        rw [show -(v k) = (-1 : ℂ) • v k by simp, Matrix.traceNorm_smul]; simp
      linarith [hu k, hv k]
    · simp [hk]
  have hsum_rhs : Summable (fun k : ℕ => (if 2 ≤ k then 2 * c k else 0) * M) := by
    refine ((hc_sum.mul_left 2).mul_right M).congr fun k => ?_
    split_ifs <;> ring
  have hsum_tr : Summable (fun k => Matrix.traceNorm (w k)) :=
    Summable.of_nonneg_of_le (fun _ => Matrix.traceNorm_nonneg _) hterm hsum_rhs
  have hsum_norm : Summable (fun k => ‖w k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => opNorm_le_traceNorm _) hsum_tr
  calc Matrix.traceNorm (∑' k, w k)
      ≤ ∑' k, Matrix.traceNorm (w k) := traceNorm_tsum_le w hsum_tr hsum_norm
    _ ≤ ∑' k, (if 2 ≤ k then 2 * c k else 0) * M := hsum_tr.tsum_le_tsum hterm hsum_rhs
    _ = (∑' k, if 2 ≤ k then 2 * c k else 0) * M := tsum_mul_right
    _ = (2 * ∑' k, if 2 ≤ k then c k else 0) * M := by
        congr 1
        rw [← tsum_mul_left]
        refine tsum_congr fun k => by split_ifs <;> ring

/-- **Source Eqs. (7)–(10), (B7)–(B12)**: exact Liouvillian first-order matching and
single-step qDRIFT diamond-distance bounds:
1. `d_◇(U_N, E) ≤ ∑_{n ≥ 2} (2 λ t / N)^n / n!` (Eq. B10);
2. `d_◇(U_N, E) ≤ (2 λ² t² / N²) e^{2 λ t / N}` (Eqs. 10 & B12). -/
theorem qdrift_single_step_liouvillian_bounds {L D : ℕ}
    (h : Fin L → ℝ) (H : Fin L → Operator D) (lam t : ℝ) (N : ℕ)
    (hh : ∀ j, 0 ≤ h j) (hlam_eq : ∑ j, h j = lam) (hlam : 0 < lam)
    (ht : 0 ≤ t) (hN : 0 < N) (hH : ∀ j, ‖H j‖ ≤ 1) :
    let Htot : Operator D := ∑ j, (h j : ℂ) • H j
    let UN := unitaryChannel Htot (t / (N : ℝ))
    let E := qdriftChannel h H lam (lam * t / (N : ℝ))
    fixedDiamondDistance UN E ≤
      ENNReal.ofReal (∑' n : ℕ, if 2 ≤ n then (2 * lam * t / (N : ℝ)) ^ n / (n.factorial : ℝ) else 0) ∧
    fixedDiamondDistance UN E ≤
      ENNReal.ofReal ((2 * lam ^ 2 * t ^ 2 / (N : ℝ) ^ 2) * Real.exp (2 * lam * t / (N : ℝ))) := by
  intro Htot UN E
  set x : ℝ := 2 * lam * t / (N : ℝ)
  have hx : 0 ≤ x := by positivity
  have hHtot_norm : ‖Htot‖ ≤ lam := by
    calc ‖∑ j, (h j : ℂ) • H j‖
        ≤ ∑ j, ‖(h j : ℂ) • H j‖ := norm_sum_le _ _
      _ = ∑ j, h j * ‖H j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hh j)]
      _ ≤ ∑ j, h j * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hH j) (hh j)
      _ = lam := by simp [hlam_eq]
  have hL_bound : ∀ n : ℕ, fixedDiamondNorm ((liouvillian Htot) ^ n) ≤ ENNReal.ofReal ((2 * lam) ^ n) := by
    intro n
    have h1 := (fixedDiamondNorm_triangle_and_submul_pow (liouvillian Htot) (liouvillian Htot) n).2.2.2
    have h2 : fixedDiamondNorm (liouvillian Htot) ≤ ENNReal.ofReal (2 * lam) :=
      (fixedDiamondNorm_liouvillian_le Htot).trans (ENNReal.ofReal_le_ofReal (by linarith))
    calc fixedDiamondNorm ((liouvillian Htot) ^ n)
        ≤ fixedDiamondNorm (liouvillian Htot) ^ n := h1
      _ ≤ (ENNReal.ofReal (2 * lam)) ^ n := pow_le_pow_left' h2 n
      _ = ENNReal.ofReal ((2 * lam) ^ n) := (ENNReal.ofReal_pow (by positivity) n).symm
  have hLj_bound : ∀ (j : Fin L) (n : ℕ), fixedDiamondNorm ((liouvillian (H j)) ^ n) ≤ ENNReal.ofReal ((2 : ℝ) ^ n) := by
    intro j n
    have h1 := (fixedDiamondNorm_triangle_and_submul_pow (liouvillian (H j)) (liouvillian (H j)) n).2.2.2
    have h2 : fixedDiamondNorm (liouvillian (H j)) ≤ ENNReal.ofReal 2 :=
      (fixedDiamondNorm_liouvillian_le (H j)).trans (ENNReal.ofReal_le_ofReal (by linarith [hH j]))
    calc fixedDiamondNorm ((liouvillian (H j)) ^ n)
        ≤ fixedDiamondNorm (liouvillian (H j)) ^ n := h1
      _ ≤ (ENNReal.ofReal 2) ^ n := pow_le_pow_left' h2 n
      _ = ENNReal.ofReal ((2 : ℝ) ^ n) := (ENNReal.ofReal_pow (by positivity) n).symm
  have hB10 : fixedDiamondDistance UN E ≤
      ENNReal.ofReal (∑' n : ℕ, if 2 ≤ n then x ^ n / (n.factorial : ℝ) else 0) := by
    have hsum_x : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) := by
      simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial x
    have hsum_tail : Summable (fun n : ℕ => if 2 ≤ n then x ^ n / (n.factorial : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs; exact le_rfl; positivity) hsum_x
    have htail_nn : 0 ≤ ∑' n : ℕ, if 2 ≤ n then x ^ n / (n.factorial : ℝ) else 0 :=
      tsum_nonneg fun n => by split_ifs <;> positivity
    rw [fixedDiamondDistance_eq_finiteDiamondDistance]
    have hnorm : finiteDiamondNorm (UN - E) ≤
        ENNReal.ofReal (2 * ∑' n : ℕ, if 2 ≤ n then x ^ n / (n.factorial : ℝ) else 0) := by
      rw [finiteDiamondNorm_le_iff_uniform D D (UN - E) _ (by positivity)]
      intro r X
      let termU : ℕ → Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ := fun n =>
        (((t / (N : ℝ) : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) • tensorLeft ((liouvillian Htot) ^ n) X
      let termE : ℕ → Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ := fun n =>
        ∑ j : Fin L, ((h j / lam : ℝ) : ℂ) •
          ((((lam * t / (N : ℝ) : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) • tensorLeft ((liouvillian (H j)) ^ n) X)
      have htr_U : ∀ n : ℕ, Matrix.traceNorm (termU n) ≤ (x ^ n / (n.factorial : ℝ)) * Matrix.traceNorm X := by
        intro n
        dsimp only [termU]
        rw [Matrix.traceNorm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ t / (N : ℝ)), Complex.norm_natCast]
        have happly := (finiteDiamondNorm_le_iff_uniform D D ((liouvillian Htot) ^ n) ((2 * lam) ^ n)
          (by positivity)).mp (by rw [← fixedDiamondNorm_eq_finiteDiamondNorm]; exact hL_bound n) r X
        calc (t / (N : ℝ)) ^ n / (n.factorial : ℝ) * Matrix.traceNorm (tensorLeft ((liouvillian Htot) ^ n) X)
            ≤ (t / (N : ℝ)) ^ n / (n.factorial : ℝ) * ((2 * lam) ^ n * Matrix.traceNorm X) :=
              mul_le_mul_of_nonneg_left happly (by positivity)
          _ = (x ^ n / (n.factorial : ℝ)) * Matrix.traceNorm X := by
              have hxpow : x ^ n = (2 * lam) ^ n * (t / (N : ℝ)) ^ n := by
                rw [← mul_pow]; congr 1; dsimp [x]; ring
              rw [hxpow]; ring
      have htr_E : ∀ n : ℕ, Matrix.traceNorm (termE n) ≤ (x ^ n / (n.factorial : ℝ)) * Matrix.traceNorm X := by
        intro n
        dsimp only [termE]
        refine (traceNorm_weighted_sum_le (fun j => h j / lam) (fun j => div_nonneg (hh j) hlam.le) _).trans ?_
        have hj_le : ∀ j : Fin L,
            Matrix.traceNorm ((((lam * t / (N : ℝ) : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) •
              tensorLeft ((liouvillian (H j)) ^ n) X) ≤
            (x ^ n / (n.factorial : ℝ)) * Matrix.traceNorm X := fun j => by
          rw [Matrix.traceNorm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : 0 ≤ lam * t / (N : ℝ)), Complex.norm_natCast]
          have happly := (finiteDiamondNorm_le_iff_uniform D D ((liouvillian (H j)) ^ n) ((2 : ℝ) ^ n)
            (by positivity)).mp (by rw [← fixedDiamondNorm_eq_finiteDiamondNorm]; exact hLj_bound j n) r X
          calc (lam * t / (N : ℝ)) ^ n / (n.factorial : ℝ) *
                Matrix.traceNorm (tensorLeft ((liouvillian (H j)) ^ n) X)
              ≤ (lam * t / (N : ℝ)) ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ n * Matrix.traceNorm X) :=
                mul_le_mul_of_nonneg_left happly (by positivity)
            _ = (x ^ n / (n.factorial : ℝ)) * Matrix.traceNorm X := by
                have hxpow : x ^ n = (2 : ℝ) ^ n * (lam * t / (N : ℝ)) ^ n := by
                  rw [← mul_pow]; congr 1; dsimp [x]; ring
                rw [hxpow]; ring
        calc ∑ j : Fin L, (h j / lam) * Matrix.traceNorm _
            ≤ ∑ j : Fin L, (h j / lam) * ((x ^ n / (n.factorial : ℝ)) * Matrix.traceNorm X) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj_le j) (div_nonneg (hh j) hlam.le)
          _ = (∑ j : Fin L, h j / lam) * ((x ^ n / (n.factorial : ℝ)) * Matrix.traceNorm X) := by
              rw [← Finset.sum_mul]
          _ = (x ^ n / (n.factorial : ℝ)) * Matrix.traceNorm X := by
              rw [← Finset.sum_div, hlam_eq, div_self hlam.ne', one_mul]
      have hterm0 : termU 0 = termE 0 := by
        ext a b
        have hsum1 : ∑ j : Fin L, ((h j / lam : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_sum, ← Finset.sum_div, hlam_eq, div_self hlam.ne', Complex.ofReal_one]
        have hL0 : termU 0 a b = X a b := by
          simp [termU, tensorLeft]
        have hR0 : termE 0 a b = X a b := by
          simp only [termE, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorLeft,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
            Module.End.one_eq_id, LinearMap.id_apply]
          rw [← Finset.sum_mul, hsum1, one_mul]
        rw [hL0, hR0]
      have hterm1 : termU 1 = termE 1 := by
        ext a b
        have hL1 : termU 1 a b = ((t / (N : ℝ) : ℝ) : ℂ) *
            liouvillian Htot (fun i j => X (i, a.2) (j, b.2)) a.1 b.1 := by
          simp [termU, tensorLeft]
        have hR1 : termE 1 a b = ∑ j : Fin L, ((h j / lam : ℝ) : ℂ) *
            (((lam * t / (N : ℝ) : ℝ) : ℂ) *
              liouvillian (H j) (fun i j => X (i, a.2) (j, b.2)) a.1 b.1) := by
          simp only [termE, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorLeft,
            pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        rw [hL1, hR1]
        have hLsum : liouvillian Htot (fun i j => X (i, a.2) (j, b.2)) a.1 b.1 =
            ∑ j : Fin L, (h j : ℂ) * liouvillian (H j) (fun i j => X (i, a.2) (j, b.2)) a.1 b.1 := by
          dsimp only [Htot]
          rw [liouvillian_sum, linearMap_finset_sum_apply]
          simp [Matrix.sum_apply, LinearMap.smul_apply, Matrix.smul_apply]
        rw [hLsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
        push_cast
        field_simp [hlamC]
      have hsum_trU : Summable (fun n => Matrix.traceNorm (termU n)) :=
        Summable.of_nonneg_of_le (fun _ => Matrix.traceNorm_nonneg _) htr_U
          (hsum_x.mul_right (Matrix.traceNorm X))
      have hsum_trE : Summable (fun n => Matrix.traceNorm (termE n)) :=
        Summable.of_nonneg_of_le (fun _ => Matrix.traceNorm_nonneg _) htr_E
          (hsum_x.mul_right (Matrix.traceNorm X))
      have hsum_normU : Summable (fun n => ‖termU n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => opNorm_le_traceNorm _) hsum_trU
      have hsum_normE : Summable (fun n => ‖termE n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => opNorm_le_traceNorm _) hsum_trE
      have hU_eq : tensorLeft UN X = ∑' n, termU n :=
        tensorLeft_unitaryChannel_eq_tsum Htot (t / (N : ℝ)) (by positivity) X hsum_normU
      have hE_eq : tensorLeft E X = ∑' n, termE n :=
        tensorLeft_qdriftChannel_eq_tsum h H lam (lam * t / (N : ℝ)) (by positivity) X hsum_normE
      have hdiff_eq : tensorLeft (UN - E) X = ∑' n : ℕ, if 2 ≤ n then termU n - termE n else 0 := by
        have hsub : tensorLeft (UN - E) X = tensorLeft UN X - tensorLeft E X := by ext a b; rfl
        rw [hsub, hU_eq, hE_eq]
        exact tsum_sub_eq_tsum_from_two termU termE hsum_normU hsum_normE hterm0 hterm1
      rw [hdiff_eq]
      exact traceNorm_tsum_from_two_le termU termE (fun n => x ^ n / (n.factorial : ℝ))
        (Matrix.traceNorm X) hsum_tail htr_U htr_E
    unfold finiteDiamondDistance
    calc (1 / 2 : ℝ≥0∞) * finiteDiamondNorm (UN - E)
        ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * ∑' n : ℕ, if 2 ≤ n then x ^ n / (n.factorial : ℝ) else 0) :=
          mul_le_mul_right hnorm _
      _ = ENNReal.ofReal (∑' n : ℕ, if 2 ≤ n then x ^ n / (n.factorial : ℝ) else 0) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, ← mul_assoc]
          have hhalf2 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
            rw [one_div]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
          rw [hhalf2, one_mul]
  refine ⟨hB10, hB10.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have htail := exp_tail_bound_from_two x hx
  have hxsq : x ^ 2 / 2 = 2 * lam ^ 2 * t ^ 2 / (N : ℝ) ^ 2 := by dsimp [x]; ring
  rwa [hxsq] at htail

/-- **Source Eqs. (11) & (B13)**: composing `N` independent qDRIFT steps yields
`d_◇(U, E^N) ≤ N d_◇(U_N, E) ≤ (2 λ² t² / N) e^{2 λ t / N}`. -/
theorem qdrift_global_liouvillian_bound {L D : ℕ}
    (h : Fin L → ℝ) (H : Fin L → Operator D) (lam t : ℝ) (N : ℕ)
    (hh : ∀ j, 0 ≤ h j) (hlam_eq : ∑ j, h j = lam) (hlam : 0 < lam)
    (ht : 0 ≤ t) (hN : 0 < N) (hH : ∀ j, (H j).IsHermitian ∧ ‖H j‖ ≤ 1) :
    let Htot : Operator D := ∑ j, (h j : ℂ) • H j
    let U := unitaryChannel Htot t
    let E := qdriftChannel h H lam (lam * t / (N : ℝ))
    fixedDiamondDistance U (E ^ N) ≤
      (N : ℝ≥0∞) * fixedDiamondDistance (unitaryChannel Htot (t / (N : ℝ))) E ∧
    fixedDiamondDistance U (E ^ N) ≤
      ENNReal.ofReal ((2 * lam ^ 2 * t ^ 2 / (N : ℝ)) * Real.exp (2 * lam * t / (N : ℝ))) := by
  intro Htot U E
  have hHtot_herm : Htot.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, (hH j).1.eq]
    simp [RCLike.star_def]
  have hU_pow : unitaryChannel Htot (t / (N : ℝ)) ^ N = U := by
    have hpow : ∀ k : ℕ, unitaryChannel Htot (t / (N : ℝ)) ^ k =
        unitaryChannel Htot ((k : ℝ) * (t / (N : ℝ))) := by
      intro k
      induction k with
      | zero =>
        ext ρ i j
        simp [unitaryChannel, NormedSpace.exp_zero]
      | succ m ih =>
        have hsucc : unitaryChannel Htot (t / (N : ℝ)) ^ (m + 1) =
            (unitaryChannel Htot (t / (N : ℝ))).comp (unitaryChannel Htot (t / (N : ℝ)) ^ m) :=
          pow_succ' _ m
        rw [hsucc, ih]
        ext ρ i j
        change (NormedSpace.exp ((Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) • Htot) *
            (NormedSpace.exp ((Complex.I * (((m : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ)) • Htot) * ρ *
              NormedSpace.exp ((-(Complex.I * (((m : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ))) • Htot)) *
            NormedSpace.exp ((-(Complex.I * ((t / (N : ℝ) : ℝ) : ℂ))) • Htot)) i j =
          (NormedSpace.exp ((Complex.I * ((((m + 1 : ℕ) : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ)) • Htot) * ρ *
            NormedSpace.exp ((-(Complex.I * ((((m + 1 : ℕ) : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ))) • Htot)) i j
        have hadd1 : NormedSpace.exp ((Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) • Htot) *
            NormedSpace.exp ((Complex.I * (((m : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ)) • Htot) =
            NormedSpace.exp ((Complex.I * ((((m + 1 : ℕ) : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ)) • Htot) := by
          rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl Htot).smul_left _ |>.smul_right _), ← add_smul]
          congr 2; push_cast; ring
        have hadd2 : NormedSpace.exp ((-(Complex.I * (((m : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ))) • Htot) *
            NormedSpace.exp ((-(Complex.I * ((t / (N : ℝ) : ℝ) : ℂ))) • Htot) =
            NormedSpace.exp ((-(Complex.I * ((((m + 1 : ℕ) : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ))) • Htot) := by
          rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl Htot).smul_left _ |>.smul_right _), ← add_smul]
          congr 2; push_cast; ring
        have hassoc :
            NormedSpace.exp ((Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) • Htot) *
              (NormedSpace.exp ((Complex.I * (((m : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ)) • Htot) * ρ *
                NormedSpace.exp ((-(Complex.I * (((m : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ))) • Htot)) *
              NormedSpace.exp ((-(Complex.I * ((t / (N : ℝ) : ℝ) : ℂ))) • Htot) =
            (NormedSpace.exp ((Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) • Htot) *
              NormedSpace.exp ((Complex.I * (((m : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ)) • Htot)) * ρ *
            (NormedSpace.exp ((-(Complex.I * (((m : ℝ) * (t / (N : ℝ)) : ℝ) : ℂ))) • Htot) *
              NormedSpace.exp ((-(Complex.I * ((t / (N : ℝ) : ℝ) : ℂ))) • Htot)) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hadd1, hadd2]
    rw [hpow N]
    have hNt : (N : ℝ) * (t / (N : ℝ)) = t := mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hN.ne')
    rw [hNt]
  have hU_contr : fixedDiamondNorm (unitaryChannel Htot (t / (N : ℝ))) ≤ 1 :=
    fixedDiamondNorm_unitaryChannel_le_one Htot hHtot_herm (t / (N : ℝ))
  have hE_contr : fixedDiamondNorm E ≤ 1 := by
    rw [fixedDiamondNorm_eq_finiteDiamondNorm]
    have h1 : finiteDiamondNorm E ≤ ENNReal.ofReal 1 := by
      rw [finiteDiamondNorm_le_iff_uniform D D E 1 zero_le_one]
      intro r X
      rw [one_mul]
      have hten : tensorLeft E X =
          ∑ j : Fin L, ((h j / lam : ℝ) : ℂ) • tensorLeft (unitaryChannel (H j) (lam * t / (N : ℝ))) X := by
        dsimp only [E, qdriftChannel]
        ext a b
        change (∑ j : Fin L, ((h j / lam : ℝ) : ℂ) •
            unitaryChannel (H j) (lam * t / (N : ℝ))) (fun i j => X (i, a.2) (j, b.2)) a.1 b.1 = _
        rw [linearMap_finset_sum_apply]
        simp only [Matrix.sum_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, tensorLeft]
      rw [hten]
      refine (traceNorm_weighted_sum_le (fun j => h j / lam) (fun j => div_nonneg (hh j) hlam.le) _).trans ?_
      have hj : ∀ j : Fin L, Matrix.traceNorm (tensorLeft (unitaryChannel (H j) (lam * t / (N : ℝ))) X) ≤
          Matrix.traceNorm X := fun j => by
        have hle := (finiteDiamondNorm_le_iff_uniform D D (unitaryChannel (H j) (lam * t / (N : ℝ))) 1
          zero_le_one).mp (by
            rw [← fixedDiamondNorm_eq_finiteDiamondNorm]
            exact (fixedDiamondNorm_unitaryChannel_le_one (H j) (hH j).1 _).trans_eq ENNReal.ofReal_one.symm) r X
        rwa [one_mul] at hle
      calc ∑ j : Fin L, (h j / lam) * Matrix.traceNorm (tensorLeft (unitaryChannel (H j) (lam * t / (N : ℝ))) X)
          ≤ ∑ j : Fin L, (h j / lam) * Matrix.traceNorm X :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j) (div_nonneg (hh j) hlam.le)
        _ = (∑ j : Fin L, h j / lam) * Matrix.traceNorm X := by rw [← Finset.sum_mul]
        _ = Matrix.traceNorm X := by rw [← Finset.sum_div, hlam_eq, div_self hlam.ne', one_mul]
    simpa only [ENNReal.ofReal_one] using h1
  have hB13 : fixedDiamondDistance U (E ^ N) ≤
      (N : ℝ≥0∞) * fixedDiamondDistance (unitaryChannel Htot (t / (N : ℝ))) E := by
    rw [← hU_pow]
    exact fixedDiamondDistance_pow_le _ _ hU_contr hE_contr N
  have hstep := (qdrift_single_step_liouvillian_bounds h H lam t N hh hlam_eq hlam ht hN
    (fun j => (hH j).2)).2
  refine ⟨hB13, hB13.trans ?_⟩
  calc (N : ℝ≥0∞) * fixedDiamondDistance (unitaryChannel Htot (t / (N : ℝ))) E
      ≤ (N : ℝ≥0∞) * ENNReal.ofReal ((2 * lam ^ 2 * t ^ 2 / (N : ℝ) ^ 2) * Real.exp (2 * lam * t / (N : ℝ))) :=
        mul_le_mul_right hstep _
    _ = ENNReal.ofReal ((2 * lam ^ 2 * t ^ 2 / (N : ℝ)) * Real.exp (2 * lam * t / (N : ℝ))) := by
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        congr 1
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hN0]

/-! ## Eq. (12): Fresh-run average and independent-run statistical precision -/

/-- **Source Eq. (12) (fresh-run average & independent-run statistical precision)**:
Given a qDRIFT channel `E_N` within diamond distance `ε` of the ideal unitary channel `U`,
1. On any normalized pure state `|ψ⟩`, the forgotten fresh-run mixture `ρ = E_N(|ψ⟩⟨ψ|)`
   is within trace distance `ε` of `U(|ψ⟩⟨ψ|)` and within `2 ‖M‖ ε` on every observable `M`.
2. Averaging `S ≥ 1` independent fresh runs with per-shot outcome `Y : Ω → ℝ` bounded in
   `[-B, B]` whose single-shot mean equals `Re(Tr[M E_N(|ψ⟩⟨ψ|)])` gives total mean-squared
   error at most `(2 ‖M‖ ε)² + B² / S` relative to the ideal target `Re(Tr[M U(|ψ⟩⟨ψ|)])`,
   and by Chebyshev's inequality the probability that the sample mean deviates from the
   ideal expectation by at least `2 ‖M‖ ε + η` is at most `B² / (S η²)`. Thus fresh-run
   statistical precision is governed by `ε` (not `√ε`). -/
theorem qdrift_eq12_fresh_average_and_statistical_precision {D : ℕ}
    (E_N U : Operator D →ₗ[ℂ] Operator D) (ε : ℝ) (hε : 0 ≤ ε)
    (hdiam : fixedDiamondDistance E_N U ≤ ENNReal.ofReal ε)
    (ψ : QState (Fin D)) (hψ : Normalized ψ) (M : Operator D) :
    let ρ := E_N (outerProduct ψ)
    let σ := U (outerProduct ψ)
    (1 / 2 : ℝ) * Matrix.traceNorm (ρ - σ) ≤ ε ∧
    ‖Matrix.trace (M * ρ) - Matrix.trace (M * σ)‖ ≤ 2 * ‖M‖ * ε ∧
    ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P : FinDist Ω) (Y : Ω → ℝ) (B : ℝ),
      0 ≤ B →
      (∀ ω, |Y ω| ≤ B) →
      (∑ ω, P.prob ω * Y ω) = (Matrix.trace (M * ρ)).re →
      ∀ (S : ℕ), 0 < S →
        let μ_ideal := (Matrix.trace (M * σ)).re
        let μ_qdrift := (Matrix.trace (M * ρ)).re
        let varY := ∑ ω, P.prob ω * (Y ω - μ_qdrift) ^ 2
        varY ≤ B ^ 2 ∧
        (μ_qdrift - μ_ideal) ^ 2 + varY / (S : ℝ) ≤ (2 * ‖M‖ * ε) ^ 2 + B ^ 2 / (S : ℝ) ∧
        ∀ (η : ℝ), 0 < η →
          ∀ (Z : (Fin S → Ω) → ℝ),
            (∀ s, Z s = (S : ℝ)⁻¹ * ∑ k : Fin S, Y (s k)) →
            (∑ s : Fin S → Ω,
              (if 2 * ‖M‖ * ε + η ≤ |Z s - μ_ideal| then (∏ k : Fin S, P.prob (s k)) else 0)) ≤
              B ^ 2 / ((S : ℝ) * η ^ 2) := by
  intro ρ σ
  have hψ_tr : Matrix.traceNorm (outerProduct ψ) ≤ 1 :=
    le_of_eq (traceNorm_outerProduct_of_normalized ψ hψ)
  have hA := fixedDiamondDistance_trace_and_observable E_N U (outerProduct ψ) M hψ_tr
  have htr : (1 / 2 : ℝ) * Matrix.traceNorm (ρ - σ) ≤ ε := by
    have h1 := hA.1.trans hdiam
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp h1
  have hobs : ‖Matrix.trace (M * ρ) - Matrix.trace (M * σ)‖ ≤ 2 * ‖M‖ * ε := by
    calc ‖Matrix.trace (M * ρ) - Matrix.trace (M * σ)‖
        ≤ 2 * ‖M‖ * ((1 / 2 : ℝ) * Matrix.traceNorm (ρ - σ)) := hA.2.1
      _ ≤ 2 * ‖M‖ * ε := mul_le_mul_of_nonneg_left htr (by positivity)
  refine ⟨htr, hobs, ?_⟩
  intro Ω _ _ P Y B hB hY hmean S hS μ_ideal μ_qdrift varY
  have hbias : |μ_qdrift - μ_ideal| ≤ 2 * ‖M‖ * ε := by
    have hre : μ_qdrift - μ_ideal = (Matrix.trace (M * ρ) - Matrix.trace (M * σ)).re := by
      simp [μ_qdrift, μ_ideal]
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans hobs
  have hvar_eq : varY = (∑ ω, P.prob ω * Y ω ^ 2) - μ_qdrift ^ 2 := by
    have h1 : ∀ ω, P.prob ω * (Y ω - μ_qdrift) ^ 2 =
        P.prob ω * Y ω ^ 2 - 2 * μ_qdrift * (P.prob ω * Y ω) + μ_qdrift ^ 2 * P.prob ω := fun ω => by ring
    dsimp only [varY]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, P.sum_one]
    ring
  have hvar_le : varY ≤ B ^ 2 := by
    rw [hvar_eq]
    have h2 : ∑ ω, P.prob ω * Y ω ^ 2 ≤ B ^ 2 := by
      calc ∑ ω, P.prob ω * Y ω ^ 2
          ≤ ∑ ω, P.prob ω * B ^ 2 := Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (by nlinarith [abs_le.mp (hY ω)]) (P.nonneg ω)
        _ = (∑ ω, P.prob ω) * B ^ 2 := by rw [← Finset.sum_mul]
        _ = B ^ 2 := by rw [P.sum_one, one_mul]
    nlinarith [sq_nonneg μ_qdrift]
  have hmse : (μ_qdrift - μ_ideal) ^ 2 + varY / (S : ℝ) ≤ (2 * ‖M‖ * ε) ^ 2 + B ^ 2 / (S : ℝ) := by
    have hbias_sq : (μ_qdrift - μ_ideal) ^ 2 ≤ (2 * ‖M‖ * ε) ^ 2 := by
      rw [← sq_abs (μ_qdrift - μ_ideal)]
      exact pow_le_pow_left₀ (abs_nonneg _) hbias 2
    have hvar_div : varY / (S : ℝ) ≤ B ^ 2 / (S : ℝ) :=
      div_le_div_of_nonneg_right hvar_le (by positivity)
    linarith
  refine ⟨hvar_le, hmse, ?_⟩
  intro η hη Z hZ
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hvar_sample :
      (∑ s : Fin S → Ω, (∏ k : Fin S, P.prob (s k)) * (Z s - μ_qdrift) ^ 2) = varY / (S : ℝ) := by
    let δ : Ω → ℝ := fun ω => Y ω - μ_qdrift
    have hδ_mean : ∑ ω, P.prob ω * δ ω = 0 := by
      simp only [δ, μ_qdrift, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul, hmean, sub_self]
    have hZ_sub : ∀ s : Fin S → Ω, Z s - μ_qdrift = (S : ℝ)⁻¹ * ∑ k : Fin S, δ (s k) := fun s => by
      rw [hZ s]
      simp only [δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      field_simp [hSpos.ne']
    simp_rw [hZ_sub, mul_pow, ← mul_assoc]
    have hfactor : ∀ s : Fin S → Ω,
        (∏ k : Fin S, P.prob (s k)) * ((S : ℝ)⁻¹) ^ 2 * (∑ k : Fin S, δ (s k)) ^ 2 =
        ((S : ℝ)⁻¹) ^ 2 * ∑ i : Fin S, ∑ j : Fin S,
          (∏ k : Fin S, P.prob (s k)) * (δ (s i) * δ (s j)) := fun s => by
      rw [sq (∑ k : Fin S, δ (s k)), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hpair : ∀ i : Fin S,
        (∑ s : Fin S → Ω, ∑ j : Fin S, (∏ k : Fin S, P.prob (s k)) * (δ (s i) * δ (s j))) = varY := by
      intro i
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin S,
          (∑ s : Fin S → Ω, (∏ k : Fin S, P.prob (s k)) * (δ (s i) * δ (s j))) =
          if i = j then varY else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          let f : Fin S → Ω → ℝ := fun k ω =>
            if k = i then P.prob ω * (δ ω) ^ 2 else P.prob ω
          have hfac : ∀ s : Fin S → Ω,
              (∏ k : Fin S, P.prob (s k)) * (δ (s i) * δ (s i)) =
              ∏ k : Fin S, f k (s k) := fun s => by
            rw [← Finset.mul_prod_erase Finset.univ (fun k => P.prob (s k)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ (fun k => f k (s k)) (Finset.mem_univ i)]
            have hrest : (∏ k ∈ Finset.univ.erase i, f k (s k)) =
                ∏ k ∈ Finset.univ.erase i, P.prob (s k) :=
              Finset.prod_congr rfl fun k hk => by simp [f, (Finset.mem_erase.mp hk).1]
            simp only [f, ↓reduceIte]
            rw [hrest]; ring
          simp_rw [hfac]
          rw [← Fintype.prod_sum f]
          rw [Finset.prod_eq_single i]
          · simp [f, varY, δ]
          · intro k _ hki; simp [f, hki, P.sum_one]
          · intro h; exact absurd (Finset.mem_univ i) h
        · simp only [hij, ↓reduceIte]
          let f : Fin S → Ω → ℝ := fun k ω =>
            if k = i then P.prob ω * δ ω
            else if k = j then P.prob ω * δ ω else P.prob ω
          have hfac : ∀ s : Fin S → Ω,
              (∏ k : Fin S, P.prob (s k)) * (δ (s i) * δ (s j)) =
              ∏ k : Fin S, f k (s k) := fun s => by
            have heq : (∏ k : Fin S, P.prob (s k)) =
                P.prob (s i) * (P.prob (s j) * ∏ k ∈ (Finset.univ.erase i).erase j, P.prob (s k)) := by
              rw [← Finset.mul_prod_erase Finset.univ (fun k => P.prob (s k)) (Finset.mem_univ i)]
              congr 1
              rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => P.prob (s k))
                (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
            have hrhs : (∏ k : Fin S, f k (s k)) =
                (P.prob (s i) * δ (s i)) * ((P.prob (s j) * δ (s j)) *
                  ∏ k ∈ (Finset.univ.erase i).erase j, P.prob (s k)) := by
              rw [← Finset.mul_prod_erase Finset.univ (fun k => f k (s k)) (Finset.mem_univ i)]
              simp only [f, ↓reduceIte]
              congr 1
              rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => f k (s k))
                (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
              simp only [f, Ne.symm hij, ↓reduceIte]
              congr 1
              refine Finset.prod_congr rfl fun k hk => ?_
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [hki, hkj]
            rw [heq, hrhs]; ring
          simp_rw [hfac]
          rw [← Fintype.prod_sum f]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [f, hδ_mean]
      simp_rw [hterm]
      simp
    simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hSpos.ne']
  have hmarkov :
      η ^ 2 * (∑ s : Fin S → Ω,
        if 2 * ‖M‖ * ε + η ≤ |Z s - μ_ideal| then (∏ k : Fin S, P.prob (s k)) else 0) ≤
      ∑ s : Fin S → Ω, (∏ k : Fin S, P.prob (s k)) * (Z s - μ_qdrift) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hp_nn : 0 ≤ ∏ k : Fin S, P.prob (s k) := Finset.prod_nonneg fun k _ => P.nonneg (s k)
    split_ifs with hdev
    · have htri : |Z s - μ_ideal| ≤ |Z s - μ_qdrift| + |μ_qdrift - μ_ideal| := by
        simpa [sub_add_sub_cancel] using abs_add_le (Z s - μ_qdrift) (μ_qdrift - μ_ideal)
      have hη_le : η ≤ |Z s - μ_qdrift| := by linarith
      have hsq : η ^ 2 ≤ (Z s - μ_qdrift) ^ 2 := by
        rw [← sq_abs (Z s - μ_qdrift)]
        exact pow_le_pow_left₀ hη.le hη_le 2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsq hp_nn
    · rw [mul_zero]; exact mul_nonneg hp_nn (sq_nonneg _)
  rw [hvar_sample] at hmarkov
  have hdiv : (∑ s : Fin S → Ω,
      if 2 * ‖M‖ * ε + η ≤ |Z s - μ_ideal| then (∏ k : Fin S, P.prob (s k)) else 0) ≤
      varY / ((S : ℝ) * η ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : (varY / (S : ℝ)) * (S : ℝ) = varY := div_mul_cancel₀ varY hSpos.ne'
    have hmul := mul_le_mul_of_nonneg_left hmarkov hSpos.le
    nlinarith [this]
  exact hdiv.trans (div_le_div_of_nonneg_right hvar_le (by positivity))

end Qatlib.Papers.RandCompiler19.DiamondTools
