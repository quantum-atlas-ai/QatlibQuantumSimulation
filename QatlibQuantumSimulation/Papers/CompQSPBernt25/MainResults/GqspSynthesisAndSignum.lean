/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.MetricLossEquivalenceComp
public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.ZeroMarginCanonicalComplementComp
public import QatlibQuantumSimulation.Papers.CompQSPBernt25.MainResults.GQSPMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-!
# GQSP Phase-Factor Synthesis (Theorem 1) and Chebyshev Signum Approximation (Theorem 5)

Formalizes the remaining two stated theorems of
[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2):

* `gqsp_pair_synthesis` and `theorem1_gqsp_synthesis`:
  Section 1, Theorem 1 (Eqs. 1.1–1.2). Any complementary polynomial pair `(P, Q)` of degree
  at most `d` satisfying `|P(z)|² + |Q(z)|² = 1` on `𝕋` is realized as the first row of a
  degree-`d` GQSP matrix product `gqspMatrix lam φ θ d z` with all phase factors in `(-π, π]`.
  For any polynomial `P` bounded by `1` on `𝕋`, a complementary polynomial `Q` with `deg Q ≤ d`
  (and `deg Q = d` whenever `P` is not unimodular on `𝕋`) exists and is realized by Eq. (1.2).
* `theorem5_chebyshev_signum` and `theorem5_chebyshev_signum_printed_quotient`:
  Section 5.4, Theorem 5 (Eqs. 5.9–5.13). For `a ∈ (0, 1)`, `ε ∈ (0, 3 / √(8π log 2))`,
  `β ≥ W₀(18 / (πε²)) / (4 a²)`, and `M ∈ ℤ≥1` satisfying Eq. (5.11), the odd Chebyshev
  polynomial `h_M(x; β)` satisfies `|sgn(x) - h_M(x; β)| < ε` on `[-1, -a] ∪ [a, 1]` and
  `|h_M(x; β)| < 1 + (2/3) ε` on `[-1, 1]`.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Polynomial Complex Matrix MeasureTheory
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.CircleComplement
open scoped BigOperators

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-! ## Part 1: Generalized Quantum Signal Processing Synthesis (Theorem 1, Eqs. 1.1–1.2) -/

private lemma gqspPhase_neg (x : ℝ) : gqspPhase (-x) = (gqspPhase x)⁻¹ := by
  unfold gqspPhase
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]

private lemma gqspPhase_mul_neg (x : ℝ) : gqspPhase x * gqspPhase (-x) = 1 := by
  rw [gqspPhase_neg]
  unfold gqspPhase
  exact mul_inv_cancel₀ (Complex.exp_ne_zero _)

private lemma gqspMatrix_top_row_succ (lam : ℝ) (φ θ : ℕ → ℝ) (d : ℕ) (z : ℂ) :
    (gqspMatrix lam φ θ (d + 1) z) 0 0 =
      gqspPhase (φ (d + 1)) *
        ((Real.cos (θ (d + 1)) : ℂ) * (z * (gqspMatrix lam φ θ d z) 0 0) +
          (Real.sin (θ (d + 1)) : ℂ) * (gqspMatrix lam φ θ d z) 0 1) ∧
    (gqspMatrix lam φ θ (d + 1) z) 0 1 =
      (Real.sin (θ (d + 1)) : ℂ) * (z * (gqspMatrix lam φ θ d z) 0 0) -
        (Real.cos (θ (d + 1)) : ℂ) * (gqspMatrix lam φ θ d z) 0 1 := by
  have hmul : gqspMatrix lam φ θ (d + 1) z =
      gqspMatrix lam φ θ d z * gqspLayer (φ (d + 1)) (θ (d + 1)) z := by
    simp [gqspMatrix, gqspLayers, Matrix.mul_assoc]
  rw [hmul]
  constructor <;>
    simp [gqspLayer, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private lemma unit_pair_angles (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∃ lam ∈ Set.Ioc (-Real.pi) Real.pi,
      ∃ phi0 ∈ Set.Ioc (-Real.pi) Real.pi,
      ∃ theta0 ∈ Set.Ioc (-Real.pi) Real.pi,
      gqspPhase (lam + phi0) * (Real.cos theta0 : ℂ) = a ∧
      gqspPhase lam * (Real.sin theta0 : ℂ) = b := by
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, sq_nonneg ‖b‖]
  have hb_eq : Real.sqrt (1 - ‖a‖ ^ 2) = ‖b‖ := by
    rw [show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith]
    exact Real.sqrt_sq (norm_nonneg b)
  let theta0 : ℝ := Real.arccos ‖a‖
  have htheta0_mem : theta0 ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h0 : 0 ≤ theta0 := Real.arccos_nonneg ‖a‖
    have hpi : theta0 ≤ Real.pi := Real.arccos_le_pi ‖a‖
    exact ⟨by linarith [Real.pi_pos], hpi⟩
  have hcos : Real.cos theta0 = ‖a‖ := Real.cos_arccos (by linarith [norm_nonneg a]) ha_le
  have hsin : Real.sin theta0 = ‖b‖ := by
    rw [Real.sin_arccos, hb_eq]
  let lam : ℝ := b.arg
  have hlam_mem : lam ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc b
  let w : ℂ := Complex.exp (((a.arg - b.arg : ℝ) : ℂ) * Complex.I)
  let phi0 : ℝ := w.arg
  have hphi0_mem : phi0 ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc w
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hphase_phi0 : gqspPhase phi0 = w := by
    unfold gqspPhase
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at h
    exact h
  refine ⟨lam, hlam_mem, phi0, hphi0_mem, theta0, htheta0_mem, ?_, ?_⟩
  · rw [gqspPhase_add, hphase_phi0, hcos]
    have hcomb : gqspPhase lam * w = Complex.exp ((a.arg : ℂ) * Complex.I) := by
      unfold gqspPhase w lam
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hcomb, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I a
  · rw [hsin, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I b

/-- Eliminates the second component of `(a, b) : ℂ × ℂ` via `(a, b) ↦ (e^{-iφ} cos θ · a + sin θ · b,
e^{-iφ} sin θ · a - cos θ · b)` with `φ, θ ∈ (-π, π]`. -/
private lemma eliminate_second_component (a b : ℂ) :
    ∃ phi ∈ Set.Ioc (-Real.pi) Real.pi, ∃ theta ∈ Set.Ioc (-Real.pi) Real.pi,
      gqspPhase (-phi) * (Real.sin theta : ℂ) * a - (Real.cos theta : ℂ) * b = 0 := by
  by_cases hb : b = 0
  · subst hb
    refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
      0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ?_⟩
    simp
  · by_cases ha : a = 0
    · subst ha
      refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
        Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      simp [Real.cos_pi_div_two]
    · let r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hna_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hnb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have hratio_le : ‖a‖ / r ≤ 1 := (div_le_one hr_pos).mpr (by nlinarith [sq_nonneg ‖b‖])
      let theta : ℝ := Real.arccos (‖a‖ / r)
      have htheta_mem : theta ∈ Set.Ioc (-Real.pi) Real.pi :=
        ⟨by linarith [Real.arccos_nonneg (‖a‖ / r), Real.pi_pos], Real.arccos_le_pi _⟩
      have hcos : Real.cos theta = ‖a‖ / r :=
        Real.cos_arccos (by linarith [div_nonneg hna_pos.le hr_pos.le]) hratio_le
      have hsin : Real.sin theta = ‖b‖ / r := by
        rw [Real.sin_arccos]
        have hsub : 1 - (‖a‖ / r) ^ 2 = (‖b‖ / r) ^ 2 := by
          rw [div_pow, div_pow]
          field_simp [hr_pos.ne']
          linarith [hr_sq]
        rw [hsub, Real.sqrt_sq (div_nonneg hnb_pos.le hr_pos.le)]
      let w : ℂ := a * star b
      let phi : ℝ := w.arg
      have hphi_mem : phi ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc w
      have hw_norm : ‖w‖ = ‖a‖ * ‖b‖ := by simp [w]
      have hphase : gqspPhase phi * ((‖a‖ * ‖b‖ : ℝ) : ℂ) = a * star b := by
        unfold gqspPhase phi
        rw [mul_comm, ← hw_norm]
        exact Complex.norm_mul_exp_arg_mul_I w
      have hbb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      refine ⟨phi, hphi_mem, theta, htheta_mem, ?_⟩
      rw [hcos, hsin]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hbC : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnb_pos.ne'
      have hstarb : star b ≠ 0 := star_ne_zero.mpr hb
      have hphase_eq : gqspPhase (-phi) * a * ((‖b‖ : ℂ)) = ((‖a‖ : ℂ)) * b := by
        have h1 : gqspPhase (-phi) * (gqspPhase phi * ((‖a‖ * ‖b‖ : ℝ) : ℂ)) =
            gqspPhase (-phi) * (a * star b) := congrArg (gqspPhase (-phi) * ·) hphase
        rw [← mul_assoc, mul_comm (gqspPhase (-phi)), gqspPhase_mul_neg, one_mul] at h1
        -- Multiply both sides by `b` and cancel `star b`!
        have h2 : gqspPhase (-phi) * a * (b * star b) = ((‖a‖ * ‖b‖ : ℝ) : ℂ) * b := by
          calc
            gqspPhase (-phi) * a * (b * star b) = gqspPhase (-phi) * (a * star b) * b := by ring
            _ = ((‖a‖ * ‖b‖ : ℝ) : ℂ) * b := by rw [← h1]
        rw [hbb] at h2
        apply mul_right_cancel₀ hbC
        push_cast at h2 ⊢
        linear_combination h2
      push_cast
      field_simp [hrC]
      linear_combination hphase_eq

private lemma eliminate_first_component (a b : ℂ) :
    ∃ phi ∈ Set.Ioc (-Real.pi) Real.pi, ∃ theta ∈ Set.Ioc (-Real.pi) Real.pi,
      gqspPhase (-phi) * (Real.cos theta : ℂ) * a + (Real.sin theta : ℂ) * b = 0 := by
  obtain ⟨phi, hphi, theta', htheta', heq⟩ := eliminate_second_component (-a) b
  -- Use `eliminate_second_component (-a) b`: `e^{-iφ} sin θ' (-a) - cos θ' b = 0`,
  -- i.e. `e^{-iφ} sin θ' a + cos θ' b = 0`. Shift `θ = π/2 - θ'` when `θ' ∈ [0, π]`!
  -- Actually even simpler: directly pick `theta = arccos (‖b‖ / r)` when `(a, b) ≠ (0, 0)`.
  clear phi hphi theta' htheta' heq
  by_cases ha : a = 0
  · subst ha
    refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
      0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ?_⟩
    simp
  · by_cases hb : b = 0
    · subst hb
      refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
        Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      simp [Real.cos_pi_div_two]
    · let r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hna_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hnb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have hratio_le : ‖b‖ / r ≤ 1 := (div_le_one hr_pos).mpr (by nlinarith [sq_nonneg ‖a‖])
      let theta : ℝ := Real.arccos (‖b‖ / r)
      have htheta_mem : theta ∈ Set.Ioc (-Real.pi) Real.pi :=
        ⟨by linarith [Real.arccos_nonneg (‖b‖ / r), Real.pi_pos], Real.arccos_le_pi _⟩
      have hcos : Real.cos theta = ‖b‖ / r :=
        Real.cos_arccos (by linarith [div_nonneg hnb_pos.le hr_pos.le]) hratio_le
      have hsin : Real.sin theta = ‖a‖ / r := by
        rw [Real.sin_arccos]
        have hsub : 1 - (‖b‖ / r) ^ 2 = (‖a‖ / r) ^ 2 := by
          rw [div_pow, div_pow]
          field_simp [hr_pos.ne']
          linarith [hr_sq]
        rw [hsub, Real.sqrt_sq (div_nonneg hna_pos.le hr_pos.le)]
      let w : ℂ := (-a) * star b
      let phi : ℝ := w.arg
      have hphi_mem : phi ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc w
      have hw_norm : ‖w‖ = ‖a‖ * ‖b‖ := by simp [w]
      have hphase : gqspPhase phi * ((‖a‖ * ‖b‖ : ℝ) : ℂ) = (-a) * star b := by
        unfold gqspPhase phi
        rw [mul_comm, ← hw_norm]
        exact Complex.norm_mul_exp_arg_mul_I w
      have hbb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      refine ⟨phi, hphi_mem, theta, htheta_mem, ?_⟩
      rw [hcos, hsin]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hbC : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnb_pos.ne'
      have hphase_eq : gqspPhase (-phi) * a * ((‖b‖ : ℂ)) + ((‖a‖ : ℂ)) * b = 0 := by
        have h1 : gqspPhase (-phi) * (gqspPhase phi * ((‖a‖ * ‖b‖ : ℝ) : ℂ)) =
            gqspPhase (-phi) * ((-a) * star b) := congrArg (gqspPhase (-phi) * ·) hphase
        rw [← mul_assoc, mul_comm (gqspPhase (-phi)), gqspPhase_mul_neg, one_mul] at h1
        have h2 : gqspPhase (-phi) * (-a) * (b * star b) = ((‖a‖ * ‖b‖ : ℝ) : ℂ) * b := by
          calc
            gqspPhase (-phi) * (-a) * (b * star b) = gqspPhase (-phi) * ((-a) * star b) * b := by ring
            _ = ((‖a‖ * ‖b‖ : ℝ) : ℂ) * b := by rw [← h1]
        rw [hbb] at h2
        apply mul_right_cancel₀ hbC
        push_cast at h2 ⊢
        linear_combination -h2
      push_cast
      field_simp [hrC]
      linear_combination hphase_eq

private lemma circle_unitary_extreme_coeff_orthog (P Q : Polynomial ℂ) (d : ℕ) (hd : 1 ≤ d)
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hUnit : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) :
    P.coeff d * star (P.coeff 0) + Q.coeff d * star (Q.coeff 0) = 0 := by
  have hphi0 : sourcePhiUniform P Q = 0 := by
    obtain ⟨z₀, hz₀, hmax⟩ := sourcePhiUniform_attained P Q
    rw [← hmax, circleResidual, hUnit z₀ hz₀]
    norm_num
  have hdef := norm_sourceAutocorrDefect_le_sourcePhiUniform P Q d hP hQ (d : ℤ)
    (by rw [Finset.mem_Icc]; omega)
  rw [hphi0] at hdef
  have hzero : sourceAutocorrDefect P Q d (d : ℤ) = 0 := norm_le_zero_iff.mp hdef
  unfold sourceAutocorrDefect at hzero
  rw [ite_eq_right (by omega : (d : ℤ) ≠ 0), sub_zero] at hzero
  rw [Finset.sum_eq_single 0] at hzero
  · simpa [sourceCoeffAt] using hzero
  · intro m hm hm0
    have hgtP : P.natDegree < d + m := by omega
    have hgtQ : Q.natDegree < d + m := by omega
    have hcP : sourceCoeffAt P ((d : ℤ) + (m : ℤ)) = 0 := by
      unfold sourceCoeffAt
      rw [ite_eq_left (by omega)]
      have : ((d : ℤ) + (m : ℤ)).toNat = d + m := by omega
      rw [this]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hgtP
    have hcQ : sourceCoeffAt Q ((d : ℤ) + (m : ℤ)) = 0 := by
      unfold sourceCoeffAt
      rw [ite_eq_left (by omega)]
      have : ((d : ℤ) + (m : ℤ)).toNat = d + m := by omega
      rw [this]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hgtQ
    simp [hcP, hcQ]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))

/-- Exact GQSP phase-factor synthesis for any complementary polynomial pair `(P, Q)` of degree
at most `d`: Eq. (1.2) holds identically on `ℂ` with all parameters in `(-π, π]`. -/
theorem gqsp_pair_synthesis (d : ℕ) (P Q : Polynomial ℂ)
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hUnit : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) :
    ∃ lam ∈ Set.Ioc (-Real.pi) Real.pi,
      ∃ φ θ : ℕ → ℝ,
        (∀ j ≤ d, φ j ∈ Set.Ioc (-Real.pi) Real.pi ∧ θ j ∈ Set.Ioc (-Real.pi) Real.pi) ∧
        ∀ z : ℂ,
          (gqspMatrix lam φ θ d z) 0 0 = P.eval z ∧
          (gqspMatrix lam φ θ d z) 0 1 = Q.eval z := by
  induction d generalizing P Q with
  | zero =>
    obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hP)
    obtain ⟨b, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hQ)
    have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by simpa using hUnit 1 (by simp)
    obtain ⟨lam, hlam, phi0, hphi0, theta0, htheta0, ha, hb⟩ := unit_pair_angles a b hab
    refine ⟨lam, hlam, fun _ => phi0, fun _ => theta0, fun _ _ => ⟨hphi0, htheta0⟩, ?_⟩
    intro z
    simp only [gqspMatrix, gqspLayers, gqspInit, Matrix.mul_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb, eval_C, and_self]
  | succ d ih =>
    -- Choose `(phi, theta)` for layer `d + 1` so that `A = e^{-iφ} cos θ · P + sin θ · Q`
    -- vanishes at `0` and `B = e^{-iφ} sin θ · P - cos θ · Q` has degree `≤ d`.
    have hchoose : ∃ phi ∈ Set.Ioc (-Real.pi) Real.pi, ∃ theta ∈ Set.Ioc (-Real.pi) Real.pi,
        let A : Polynomial ℂ :=
          C (gqspPhase (-phi) * (Real.cos theta : ℂ)) * P + C (Real.sin theta : ℂ) * Q
        let B : Polynomial ℂ :=
          C (gqspPhase (-phi) * (Real.sin theta : ℂ)) * P - C (Real.cos theta : ℂ) * Q
        A.coeff 0 = 0 ∧ B.coeff (d + 1) = 0 := by
      by_cases htop : P.coeff (d + 1) = 0 ∧ Q.coeff (d + 1) = 0
      · obtain ⟨phi, hphi, theta, htheta, h0⟩ := eliminate_first_component (P.coeff 0) (Q.coeff 0)
        refine ⟨phi, hphi, theta, htheta, ?_, ?_⟩
        · simp only [coeff_add, coeff_C_mul]; exact h0
        · simp only [coeff_sub, coeff_C_mul, htop.1, htop.2, mul_zero, sub_self]
      · obtain ⟨phi, hphi, theta, htheta, htopB⟩ :=
          eliminate_second_component (P.coeff (d + 1)) (Q.coeff (d + 1))
        refine ⟨phi, hphi, theta, htheta, ?_, ?_⟩
        · let A : Polynomial ℂ :=
            C (gqspPhase (-phi) * (Real.cos theta : ℂ)) * P + C (Real.sin theta : ℂ) * Q
          let B : Polynomial ℂ :=
            C (gqspPhase (-phi) * (Real.sin theta : ℂ)) * P - C (Real.cos theta : ℂ) * Q
          have hAdeg : A.natDegree ≤ d + 1 :=
            (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hP)
              ((natDegree_C_mul_le _ _).trans hQ))
          have hBdeg : B.natDegree ≤ d + 1 :=
            (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hP)
              ((natDegree_C_mul_le _ _).trans hQ))
          have hsc : star (Real.cos theta : ℂ) = (Real.cos theta : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          have hss : star (Real.sin theta : ℂ) = (Real.sin theta : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          have hAB_unit : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ^ 2 + ‖B.eval z‖ ^ 2 = 1 := by
            intro z hz
            have hnorm_sum : ∀ u v : ℂ,
                ‖gqspPhase (-phi) * (Real.cos theta : ℂ) * u + (Real.sin theta : ℂ) * v‖ ^ 2 +
                ‖gqspPhase (-phi) * (Real.sin theta : ℂ) * u - (Real.cos theta : ℂ) * v‖ ^ 2 =
                ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
              intro u v
              have h1 : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := fun w => by
                rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
              rw [h1, h1, h1, h1, ← Complex.add_re, ← Complex.add_re]
              congr 1
              have hph : gqspPhase (-phi) * star (gqspPhase (-phi)) = 1 := gqspPhase_mul_star (-phi)
              have hcs : ((Real.cos theta : ℂ) ^ 2 + (Real.sin theta : ℂ) ^ 2) = 1 := by
                norm_cast; exact Real.cos_sq_add_sin_sq theta
              simp only [star_add, star_sub, star_mul', hsc, hss]
              linear_combination (u * star u * ((Real.cos theta : ℂ) ^ 2 + (Real.sin theta : ℂ) ^ 2)) * hph +
                (u * star u + v * star v) * hcs
            simpa [A, B, hUnit z hz] using hnorm_sum (P.eval z) (Q.eval z)
          have horth := circle_unitary_extreme_coeff_orthog A B (d + 1) (by omega) hAdeg hBdeg hAB_unit
          have hBtop : B.coeff (d + 1) = 0 := by simp only [B, coeff_sub, coeff_C_mul]; exact htopB
          rw [hBtop, zero_mul, add_zero] at horth
          have hAtop_ne : A.coeff (d + 1) ≠ 0 := by
            have hnorm_top : ‖A.coeff (d + 1)‖ ^ 2 + ‖B.coeff (d + 1)‖ ^ 2 =
                ‖P.coeff (d + 1)‖ ^ 2 + ‖Q.coeff (d + 1)‖ ^ 2 := by
              have h1 : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := fun w => by
                rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
              simp only [A, B, coeff_add, coeff_sub, coeff_C_mul]
              rw [h1, h1, h1, h1, ← Complex.add_re, ← Complex.add_re]
              congr 1
              have hph : gqspPhase (-phi) * star (gqspPhase (-phi)) = 1 := gqspPhase_mul_star (-phi)
              have hcs : ((Real.cos theta : ℂ) ^ 2 + (Real.sin theta : ℂ) ^ 2) = 1 := by
                norm_cast; exact Real.cos_sq_add_sin_sq theta
              simp only [star_add, star_sub, star_mul', hsc, hss]
              linear_combination
                (P.coeff (d + 1) * star (P.coeff (d + 1)) * ((Real.cos theta : ℂ) ^ 2 + (Real.sin theta : ℂ) ^ 2)) * hph +
                (P.coeff (d + 1) * star (P.coeff (d + 1)) + Q.coeff (d + 1) * star (Q.coeff (d + 1))) * hcs
            rw [hBtop, norm_zero, zero_pow (by norm_num), add_zero] at hnorm_top
            intro hA0
            rw [hA0, norm_zero, zero_pow (by norm_num)] at hnorm_top
            apply htop
            constructor
            · exact norm_eq_zero.mp (by nlinarith [norm_nonneg (P.coeff (d + 1)), sq_nonneg ‖Q.coeff (d + 1)‖])
            · exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Q.coeff (d + 1)), sq_nonneg ‖P.coeff (d + 1)‖])
          have hstar0 : star (A.coeff 0) = 0 := (mul_eq_zero.mp horth).resolve_left hAtop_ne
          exact star_eq_zero.mp hstar0
        · simp only [coeff_sub, coeff_C_mul]; exact htopB
    obtain ⟨phi1, hphi1, theta1, htheta1, hA0, hBtop⟩ := hchoose
    let A : Polynomial ℂ :=
      C (gqspPhase (-phi1) * (Real.cos theta1 : ℂ)) * P + C (Real.sin theta1 : ℂ) * Q
    let B : Polynomial ℂ :=
      C (gqspPhase (-phi1) * (Real.sin theta1 : ℂ)) * P - C (Real.cos theta1 : ℂ) * Q
    have hAdeg : A.natDegree ≤ d + 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hP)
        ((natDegree_C_mul_le _ _).trans hQ))
    have hBdeg1 : B.natDegree ≤ d + 1 :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hP)
        ((natDegree_C_mul_le _ _).trans hQ))
    have hBdeg : B.natDegree ≤ d := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rcases eq_or_lt_of_le (show d + 1 ≤ n by omega) with rfl | hgt
      · exact hBtop
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hBdeg1 hgt)
    -- Factor `A = X * P'` via `P' = A.divX`.
    let P' : Polynomial ℂ := A.divX
    have hXP' : X * P' = A := by
      have h := Polynomial.X_mul_divX_add A
      rw [hA0, map_zero, add_zero] at h
      exact h
    have hP'deg : P'.natDegree ≤ d := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [Polynomial.coeff_divX]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hP'B_unit : ∀ z : ℂ, ‖z‖ = 1 → ‖P'.eval z‖ ^ 2 + ‖B.eval z‖ ^ 2 = 1 := by
      intro z hz
      have hAz : ‖A.eval z‖ = ‖P'.eval z‖ := by
        rw [← hXP', eval_mul, eval_X, norm_mul, hz, one_mul]
      rw [← hAz]
      have h1 : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := fun w => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hnorm : ‖A.eval z‖ ^ 2 + ‖B.eval z‖ ^ 2 = ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 := by
        simp only [A, B, eval_add, eval_sub, eval_mul, eval_C]
        rw [h1, h1, h1, h1, ← Complex.add_re, ← Complex.add_re]
        congr 1
        have hph : gqspPhase (-phi1) * star (gqspPhase (-phi1)) = 1 := gqspPhase_mul_star (-phi1)
        have hcs : ((Real.cos theta1 : ℂ) ^ 2 + (Real.sin theta1 : ℂ) ^ 2) = 1 := by
          norm_cast; exact Real.cos_sq_add_sin_sq theta1
        have hsc1 : star (Real.cos theta1 : ℂ) = (Real.cos theta1 : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        have hss1 : star (Real.sin theta1 : ℂ) = (Real.sin theta1 : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        simp only [star_add, star_sub, star_mul', hsc1, hss1]
        linear_combination
          (P.eval z * star (P.eval z) * ((Real.cos theta1 : ℂ) ^ 2 + (Real.sin theta1 : ℂ) ^ 2)) * hph +
          (P.eval z * star (P.eval z) + Q.eval z * star (Q.eval z)) * hcs
      rw [hnorm, hUnit z hz]
    obtain ⟨lam, hlam, φ₀, θ₀, hmem₀, heval₀⟩ := ih P' B hP'deg hBdeg hP'B_unit
    let φ : ℕ → ℝ := fun j => if j = d + 1 then phi1 else φ₀ j
    let θ : ℕ → ℝ := fun j => if j = d + 1 then theta1 else θ₀ j
    have hlayers_eq : ∀ z : ℂ, gqspLayers φ θ d z = gqspLayers φ₀ θ₀ d z := by
      intro z
      suffices ∀ k ≤ d, gqspLayers φ θ k z = gqspLayers φ₀ θ₀ k z from this d le_rfl
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [gqspLayers, ihk (by omega)]
        congr 1
        dsimp [φ, θ]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hmat_d : ∀ z : ℂ, gqspMatrix lam φ θ d z = gqspMatrix lam φ₀ θ₀ d z := by
      intro z
      simp only [gqspMatrix, hlayers_eq z, φ, θ, show (0 : ℕ) ≠ d + 1 by omega, ite_false]
    refine ⟨lam, hlam, φ, θ, ?_, ?_⟩
    · intro j hj
      by_cases hjd : j = d + 1
      · subst hjd; simp [φ, θ, hphi1, htheta1]
      · simp [φ, θ, hjd, hmem₀ j (by omega)]
    · intro z
      obtain ⟨h00, h01⟩ := gqspMatrix_top_row_succ lam φ θ d z
      rw [hmat_d z, (heval₀ z).1, (heval₀ z).2] at h00 h01
      have hφ1 : φ (d + 1) = phi1 := by simp [φ]
      have hθ1 : θ (d + 1) = theta1 := by simp [θ]
      rw [hφ1, hθ1] at h00
      rw [hθ1] at h01
      have hzP' : z * P'.eval z = A.eval z := by
        rw [← hXP', eval_mul, eval_X]
      rw [hzP'] at h00 h01
      have hcs : ((Real.cos theta1 : ℂ) ^ 2 + (Real.sin theta1 : ℂ) ^ 2) = 1 := by
        norm_cast; exact Real.cos_sq_add_sin_sq theta1
      have hph : gqspPhase phi1 * gqspPhase (-phi1) = 1 := gqspPhase_mul_neg phi1
      constructor
      · rw [h00]
        simp only [A, B, eval_add, eval_sub, eval_mul, eval_C]
        linear_combination (P.eval z * ((Real.cos theta1 : ℂ) ^ 2 + (Real.sin theta1 : ℂ) ^ 2)) * hph +
          P.eval z * hcs
      · rw [h01]
        simp only [A, B, eval_add, eval_sub, eval_mul, eval_C]
        linear_combination Q.eval z * hcs

/-- Section 1, Theorem 1 (Generalized Quantum Signal Processing, Eqs. 1.1–1.2):
for any `P ∈ ℂ[z]` with `deg P ≤ d` (`d ≥ 1`) and `|P(z)| ≤ 1` on `𝕋`, there exists a
complementary polynomial `Q ∈ ℂ[z]` with `deg Q ≤ d` (and `deg Q = d` whenever `P` is not
identically unimodular on `𝕋`) and phase factors `λ, (φ_j)_{j=0}^d, (θ_j)_{j=0}^d ∈ (-π, π]`
realizing `(P(z), Q(z))` as the first row of Eq. (1.2). -/
theorem theorem1_gqsp_synthesis (P : Polynomial ℂ) (d : ℕ) (hP : P.natDegree ≤ d)
    (hPb : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) :
    ∃ Q : Polynomial ℂ,
      Q.natDegree ≤ d ∧
      ((∃ z : ℂ, ‖z‖ = 1 ∧ ‖P.eval z‖ < 1) → Q.natDegree = d) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) ∧
      ∃ lam ∈ Set.Ioc (-Real.pi) Real.pi,
        ∃ φ θ : ℕ → ℝ,
          (∀ j ≤ d, φ j ∈ Set.Ioc (-Real.pi) Real.pi ∧ θ j ∈ Set.Ioc (-Real.pi) Real.pi) ∧
          ∀ z : ℂ,
            (gqspMatrix lam φ θ d z) 0 0 = P.eval z ∧
            (gqspMatrix lam φ θ d z) 0 1 = Q.eval z := by
  obtain ⟨Q₀, ⟨hQ₀deg, hQ₀unit, _⟩, hQ₀zero⟩ := zeroMarginCanonicalComplement P d hP hPb
  let Q : Polynomial ℂ := if Q₀ = 0 then 0 else X ^ (d - Q₀.natDegree) * Q₀
  have hQdeg : Q.natDegree ≤ d := by
    dsimp [Q]
    split_ifs with h0
    · simp
    · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow]
      omega
  have hQeq_deg : (∃ z : ℂ, ‖z‖ = 1 ∧ ‖P.eval z‖ < 1) → Q.natDegree = d := by
    rintro ⟨z, hz, hlt⟩
    have hQ₀ne : Q₀ ≠ 0 := by
      intro h0
      have hall := hQ₀zero.mp h0 z hz
      linarith
    dsimp [Q]
    rw [ite_eq_right hQ₀ne, natDegree_mul (pow_ne_zero _ X_ne_zero) hQ₀ne, natDegree_X_pow]
    omega
  have hQunit : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1 := by
    intro z hz
    dsimp [Q]
    split_ifs with h0
    · simpa [h0] using hQ₀unit z hz
    · rw [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz, one_pow, one_mul]
      exact hQ₀unit z hz
  obtain ⟨lam, hlam, φ, θ, hmem, heval⟩ := gqsp_pair_synthesis d P Q hP hQdeg hQunit
  exact ⟨Q, hQdeg, hQeq_deg, hQunit, lam, hlam, φ, θ, hmem, heval⟩

/-! ## Part 2: Chebyshev Approximation of the Signum Function (Theorem 5, Eqs. 5.9–5.13) -/

/-- The signum function `sgn(x)` of Eq. (5.9). -/
def sourceSignum (x : ℝ) : ℝ :=
  if x < 0 then -1 else if x = 0 then 0 else 1

/-- The modified Bessel function of the first kind `I_n(β)` defined by its power series. -/
def modifiedBesselI (n : ℕ) (β : ℝ) : ℝ :=
  ∑' k : ℕ, (β / 2) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ))

/-- The Chebyshev polynomial approximation `h_M(x; β)` of Eq. (5.10). -/
def sourceSignumApprox (M : ℕ) (β x : ℝ) : ℝ :=
  2 * Real.exp (-β) * Real.sqrt (2 * β / Real.pi) *
    (modifiedBesselI 0 β * (Chebyshev.T ℝ (1 : ℤ)).eval x +
      ∑ n ∈ Finset.Icc 1 M, (-1 : ℝ) ^ n * modifiedBesselI n β *
        ((Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval x / (2 * (n : ℝ) + 1) -
          (Chebyshev.T ℝ ((2 * n - 1 : ℕ) : ℤ)).eval x / (2 * (n : ℝ) - 1)))

/-- The real error function `erf(y) = (2 / √π) ∫_0^y exp(-t²) dt`. -/
def realErf (y : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2))

private lemma modifiedBesselI_term_summable (n : ℕ) (β : ℝ) :
    Summable (fun k : ℕ => (β / 2) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ))) := by
  have h1 : Summable (fun k : ℕ => (|β / 2| ^ 2) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (|β / 2| ^ 2)
  refine (h1.mul_left (|β / 2| ^ n)).of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : 0 < (k.factorial : ℝ) * ((n + k).factorial : ℝ))]
  have hfac : (1 : ℝ) ≤ ((n + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + k)
  rw [pow_add, pow_mul, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul : (k.factorial : ℝ) ≤ (k.factorial : ℝ) * ((n + k).factorial : ℝ) :=
    le_mul_of_one_le_right (by positivity) hfac
  exact mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma modifiedBesselI_nonneg (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ modifiedBesselI n β :=
  tsum_nonneg fun _ => by positivity

/-- Elementary upper bound `|I_n(β)| ≤ (|β|/2)^n / n! * exp((|β|/2)^2)`. -/
private lemma abs_modifiedBesselI_le (n : ℕ) (β : ℝ) :
    |modifiedBesselI n β| ≤ (|β| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((|β| / 2) ^ 2) := by
  have hsum : Summable (fun k : ℕ =>
      ((|β| / 2) ^ n / (n.factorial : ℝ)) * (((|β| / 2) ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((|β| / 2) ^ 2)).mul_left _
  have hle : ∀ k : ℕ,
      |(β / 2) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ))| ≤
      ((|β| / 2) ^ n / (n.factorial : ℝ)) * (((|β| / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < (k.factorial : ℝ) * ((n + k).factorial : ℝ)),
      pow_add, pow_mul]
    have hfac : (n.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hmul : (k.factorial : ℝ) * (n.factorial : ℝ) ≤ (k.factorial : ℝ) * ((n + k).factorial : ℝ) := by gcongr
    have hdiv := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ (|β| / 2) ^ n * ((|β| / 2) ^ 2) ^ k) (by positivity) hmul
    exact hdiv.trans_eq (by ring)
  calc
    |modifiedBesselI n β| = ‖modifiedBesselI n β‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖(β / 2) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ))‖ :=
      norm_tsum_le_tsum_norm (modifiedBesselI_term_summable n β).norm
    _ ≤ ∑' k : ℕ, ((|β| / 2) ^ n / (n.factorial : ℝ)) * (((|β| / 2) ^ 2) ^ k / (k.factorial : ℝ)) :=
      (modifiedBesselI_term_summable n β).norm.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hle k) hsum
    _ = ((|β| / 2) ^ n / (n.factorial : ℝ)) * Real.exp ((|β| / 2) ^ 2) := by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma modifiedBesselI_summable_all (β : ℝ) :
    Summable (fun n : ℕ => modifiedBesselI n β) := by
  have hdom : Summable (fun n : ℕ => ((|β| / 2) ^ n / (n.factorial : ℝ)) * Real.exp ((|β| / 2) ^ 2)) :=
    (Real.summable_pow_div_factorial (|β| / 2)).mul_right _
  exact hdom.of_norm_bounded fun n => by simpa [Real.norm_eq_abs] using abs_modifiedBesselI_le n β

set_option maxHeartbeats 400000 in
/-- Reindexing `ℕ × ℕ` by `(a, b) ↦ (|a - b|, min a b)` yields the bilateral generating function
`exp((β / 2) * (z + z⁻¹)) = I_0(β) + ∑_{n ≥ 1} I_n(β) * (z^n + z^(-n))` for all `z ∈ ℂˣ`. -/
private lemma exp_bessel_generating (β : ℝ) (z : ℂ) (hz : z ≠ 0) :
    Complex.exp (((β / 2 : ℝ) : ℂ) * (z + z⁻¹)) =
      (modifiedBesselI 0 β : ℂ) +
        ∑' n : ℕ, (modifiedBesselI (n + 1) β : ℂ) * (z ^ (n + 1) + (z⁻¹) ^ (n + 1)) := by
  let f : ℕ × ℕ → ℂ := fun p =>
    ((((β / 2) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) : ℝ) : ℂ)) *
      (z ^ p.1 * (z⁻¹) ^ p.2)
  have hf_sum : Summable f := by
    have hs1 : Summable (fun a : ℕ => ((|β / 2| * ‖z‖) ^ a / (a.factorial : ℝ))) :=
      Real.summable_pow_div_factorial _
    have hs2 : Summable (fun b : ℕ => ((|β / 2| * ‖z⁻¹‖) ^ b / (b.factorial : ℝ))) :=
      Real.summable_pow_div_factorial _
    refine (hs1.mul_of_nonneg hs2 (fun _ => by positivity) (fun _ => by positivity)).of_norm_bounded fun ⟨a, b⟩ => ?_
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by positivity : 0 < (a.factorial : ℝ) * (b.factorial : ℝ)),
      norm_mul, norm_pow, norm_pow, pow_add, mul_pow, mul_pow]
    field_simp
    exact le_rfl
  have hexp_prod : Complex.exp (((β / 2 : ℝ) : ℂ) * (z + z⁻¹)) = ∑' p : ℕ × ℕ, f p := by
    rw [mul_add, Complex.exp_add, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    dsimp only
    have hs1 : Summable (fun a : ℕ => (((β / 2 : ℝ) : ℂ) * z) ^ a / (a.factorial : ℂ)) :=
      NormedSpace.expSeries_div_summable _
    have hs2 : Summable (fun b : ℕ => (((β / 2 : ℝ) : ℂ) * z⁻¹) ^ b / (b.factorial : ℂ)) :=
      NormedSpace.expSeries_div_summable _
    rw [tsum_mul_tsum_of_summable_norm hs1.norm hs2.norm]
    apply tsum_congr; rintro ⟨a, b⟩
    dsimp [f]
    rw [mul_pow, mul_pow]
    push_cast
    rw [pow_add]
    ring
  rw [hexp_prod]
  let e : ℤ × ℕ ≃ ℕ × ℕ :=
    { toFun := fun ⟨d, k⟩ => if 0 ≤ d then (k + d.toNat, k) else (k, k + (-d).toNat)
      invFun := fun ⟨a, b⟩ => ((a : ℤ) - (b : ℤ), min a b)
      left_inv := fun ⟨d, k⟩ => by
        dsimp
        split_ifs with hd
        · ext
          · simp; omega
          · simp
        · ext
          · simp; omega
          · simp
      right_inv := fun ⟨a, b⟩ => by
        dsimp
        split_ifs with h
        · ext <;> simp <;> omega
        · ext <;> simp <;> omega }
  rw [← Equiv.tsum_eq e f]
  have hcomp_sum : Summable (f ∘ e) := (e.summable_iff).mpr hf_sum
  have hinner_sum : ∀ d : ℤ, Summable (fun k : ℕ => f (e (d, k))) := fun d =>
    hcomp_sum.comp_injective fun _ _ h => by injection h
  change ∑' p : ℤ × ℕ, (f ∘ e) p = _
  rw [hcomp_sum.tsum_prod' hinner_sum]
  let g : ℤ → ℂ := fun d => ∑' k : ℕ, f (e (d, k))
  change ∑' d : ℤ, g d = _
  have hval_zero : g 0 = (modifiedBesselI 0 β : ℂ) := by
    dsimp [g]
    have hterm : ∀ k : ℕ, f (e (0, k)) =
        (((β / 2) ^ (0 + 2 * k) / ((k.factorial : ℝ) * ((0 + k).factorial : ℝ)) : ℝ) : ℂ) := fun k => by
      dsimp [f, e]
      have hzz : z ^ k * (z⁻¹) ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
      rw [hzz, mul_one, show k + k = 0 + 2 * k by omega]
      simp only [zero_add]
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum]; rfl
  have hval_pos : ∀ n : ℕ, g ((n : ℤ) + 1) =
      (modifiedBesselI (n + 1) β : ℂ) * z ^ (n + 1) := by
    intro n
    dsimp [g]
    have hterm : ∀ k : ℕ, f (e ((n : ℤ) + 1, k)) =
        (((β / 2) ^ ((n + 1) + 2 * k) / ((k.factorial : ℝ) * (((n + 1) + k).factorial : ℝ)) : ℝ) : ℂ) *
          z ^ (n + 1) := fun k => by
      dsimp [f, e]
      have hnn : (0 : ℤ) ≤ (n : ℤ) + 1 := by omega
      rw [ite_eq_left hnn]
      dsimp only
      have hpow : z ^ (k + (n + 1)) * (z⁻¹) ^ k = z ^ (n + 1) := by
        rw [pow_add, mul_comm (z ^ k), mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
      rw [hpow, show k + (n + 1) + k = n + 1 + 2 * k by omega, mul_comm ((k + (n + 1)).factorial : ℝ),
        add_comm k (n + 1)]
    simp_rw [hterm]
    rw [tsum_mul_right, ← Complex.ofReal_tsum]; rfl
  have hval_neg : ∀ n : ℕ, g (-((n : ℤ) + 1)) =
      (modifiedBesselI (n + 1) β : ℂ) * (z⁻¹) ^ (n + 1) := by
    intro n
    dsimp [g]
    have hterm : ∀ k : ℕ, f (e (-((n : ℤ) + 1), k)) =
        (((β / 2) ^ ((n + 1) + 2 * k) / ((k.factorial : ℝ) * (((n + 1) + k).factorial : ℝ)) : ℝ) : ℂ) *
          (z⁻¹) ^ (n + 1) := fun k => by
      dsimp [f, e]
      have hlt : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
      rw [ite_eq_right hlt, neg_neg, show ((n : ℤ) + 1).toNat = n + 1 by omega]
      dsimp only
      have hpow : z ^ k * (z⁻¹) ^ (k + (n + 1)) = (z⁻¹) ^ (n + 1) := by
        rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]
      rw [hpow, show k + (k + (n + 1)) = n + 1 + 2 * k by omega, add_comm k (n + 1)]
    simp_rw [hterm]
    rw [tsum_mul_right, ← Complex.ofReal_tsum]; rfl
  have hpos_s1 : Summable (fun n : ℕ => g ((n : ℤ) + 1)) := by
    have hdom : Summable (fun n : ℕ =>
        Real.exp ((|β| / 2) ^ 2) * ((|β| / 2 * ‖z‖) ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (|β| / 2 * ‖z‖))).mul_left _
    refine hdom.of_norm_bounded fun n => ?_
    rw [hval_pos n, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    calc
      |modifiedBesselI (n + 1) β| * ‖z‖ ^ (n + 1)
          ≤ ((|β| / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp ((|β| / 2) ^ 2)) * ‖z‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (abs_modifiedBesselI_le (n + 1) β) (by positivity)
      _ = Real.exp ((|β| / 2) ^ 2) * ((|β| / 2 * ‖z‖) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        rw [mul_pow]; ring
  have hneg_s1 : Summable (fun n : ℕ => g (-((n : ℤ) + 1))) := by
    have hdom : Summable (fun n : ℕ =>
        Real.exp ((|β| / 2) ^ 2) * ((|β| / 2 * ‖z⁻¹‖) ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (|β| / 2 * ‖z⁻¹‖))).mul_left _
    refine hdom.of_norm_bounded fun n => ?_
    rw [hval_neg n, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    calc
      |modifiedBesselI (n + 1) β| * ‖z⁻¹‖ ^ (n + 1)
          ≤ ((|β| / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp ((|β| / 2) ^ 2)) * ‖z⁻¹‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (abs_modifiedBesselI_le (n + 1) β) (by positivity)
      _ = Real.exp ((|β| / 2) ^ 2) * ((|β| / 2 * ‖z⁻¹‖) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        rw [mul_pow]; ring
  have hpos_s : Summable (fun n : ℕ => g (n : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.cast_add, Nat.cast_one] using hpos_s1
  rw [tsum_of_nat_of_neg_add_one hpos_s hneg_s1, hpos_s.tsum_eq_zero_add]
  have hshift : (∑' n : ℕ, g (((n + 1 : ℕ) : ℤ))) = ∑' n : ℕ, g ((n : ℤ) + 1) := by
    apply tsum_congr; intro n; rw [Nat.cast_add, Nat.cast_one]
  rw [Nat.cast_zero, hval_zero, hshift, add_assoc, ← hpos_s1.tsum_add hneg_s1]
  congr 1
  apply tsum_congr; intro n
  rw [hval_pos n, hval_neg n]; ring

/-- Exact Skellam generating function identity `exp(β cosh s) = I_0(β) + 2 ∑_{n ≥ 1} I_n(β) cosh(n s)`. -/
private lemma exp_beta_cosh_eq_bessel (β s : ℝ) (_hβ : 0 ≤ β) :
    Real.exp (β * Real.cosh s) =
      modifiedBesselI 0 β + 2 * ∑' n : ℕ, modifiedBesselI (n + 1) β * Real.cosh ((n + 1 : ℕ) * s) := by
  have hgen := exp_bessel_generating β (Complex.exp (s : ℂ)) (Complex.exp_ne_zero _)
  have hlhs : Complex.exp (((β / 2 : ℝ) : ℂ) * (Complex.exp (s : ℂ) + (Complex.exp (s : ℂ))⁻¹)) =
      ((Real.exp (β * Real.cosh s) : ℝ) : ℂ) := by
    rw [← Complex.exp_neg, Complex.ofReal_exp]
    congr 1
    rw [Real.cosh_eq]
    push_cast
    ring
  have hterm : ∀ n : ℕ,
      (modifiedBesselI (n + 1) β : ℂ) * ((Complex.exp (s : ℂ)) ^ (n + 1) + ((Complex.exp (s : ℂ))⁻¹) ^ (n + 1)) =
        (((2 * (modifiedBesselI (n + 1) β * Real.cosh ((n + 1 : ℕ) * s)) : ℝ) : ℂ)) := by
    intro n
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Real.cosh_eq]
    push_cast
    rw [mul_neg]
    ring
  rw [hlhs] at hgen
  simp_rw [hterm] at hgen
  have hre := congrArg Complex.re hgen
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  have htsum_re : (∑' n : ℕ, ((2 * (modifiedBesselI (n + 1) β * Real.cosh ((n + 1 : ℕ) * s)) : ℝ) : ℂ)).re =
      ∑' n : ℕ, (2 * (modifiedBesselI (n + 1) β * Real.cosh ((n + 1 : ℕ) * s))) := by
    rw [← Complex.ofReal_tsum]
    simp
  rw [htsum_re, tsum_mul_left] at hre
  exact hre

private lemma modifiedBesselI_cosh_summable (β s : ℝ) :
    Summable (fun n : ℕ => modifiedBesselI (n + 1) β * Real.cosh ((n + 1 : ℕ) * s)) := by
  have hdom : Summable (fun n : ℕ =>
      Real.exp ((|β| / 2) ^ 2) * ((|β| / 2 * Real.exp |s|) ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (|β| / 2 * Real.exp |s|))).mul_left _
  refine hdom.of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hcosh : |Real.cosh ((n + 1 : ℕ) * s)| ≤ Real.exp |s| ^ (n + 1) := by
    rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq, ← Real.exp_nat_mul]
    have h1 : Real.exp ((n + 1 : ℕ) * s) ≤ Real.exp ((n + 1 : ℕ) * |s|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self s) (Nat.cast_nonneg _))
    have h2 : Real.exp (-((n + 1 : ℕ) * s)) ≤ Real.exp ((n + 1 : ℕ) * |s|) :=
      Real.exp_le_exp.mpr (by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs s) (Nat.cast_nonneg _))
    linarith
  calc
    |modifiedBesselI (n + 1) β| * |Real.cosh ((n + 1 : ℕ) * s)|
        ≤ ((|β| / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp ((|β| / 2) ^ 2)) *
            Real.exp |s| ^ (n + 1) :=
      mul_le_mul (abs_modifiedBesselI_le (n + 1) β) hcosh (abs_nonneg _) (by positivity)
    _ = Real.exp ((|β| / 2) ^ 2) * ((|β| / 2 * Real.exp |s|) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      rw [mul_pow]; ring

/-- Skellam Chernoff tail bound: for `β ≥ 0`, `M : ℕ`, `s ≥ 0`,
`∑_{k ≥ 0} e^{-β} I_{M + 1 + k}(β) ≤ exp(β (cosh s - 1) - M s)`. -/
private lemma skellam_tail_chernoff (β s : ℝ) (M : ℕ) (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    ∑' k : ℕ, Real.exp (-β) * modifiedBesselI (M + 1 + k) β ≤
      Real.exp (β * (Real.cosh s - 1) - (M : ℝ) * s) := by
  have hsum_all : Summable (fun n : ℕ => modifiedBesselI (n + 1) β * Real.cosh ((n + 1 : ℕ) * s)) :=
    modifiedBesselI_cosh_summable β s
  have hsum_shift : Summable (fun k : ℕ => modifiedBesselI (M + 1 + k) β * Real.cosh ((M + 1 + k : ℕ) * s)) := by
    have h := (summable_nat_add_iff M).mpr hsum_all
    convert h using 1
    ext k
    rw [show M + 1 + k = k + M + 1 by omega]
  have hsum_tail : Summable (fun k : ℕ => modifiedBesselI (M + 1 + k) β) := by
    have h := (summable_nat_add_iff (M + 1)).mpr (modifiedBesselI_summable_all β)
    convert h using 1; ext k; congr 1; omega
  have htail_le : Real.exp ((M : ℝ) * s) * ∑' k : ℕ, modifiedBesselI (M + 1 + k) β ≤
      Real.exp (β * Real.cosh s) := by
    rw [exp_beta_cosh_eq_bessel β s hβ, ← tsum_mul_left]
    have hle1 : ∑' k : ℕ, Real.exp ((M : ℝ) * s) * modifiedBesselI (M + 1 + k) β ≤
        ∑' k : ℕ, 2 * (modifiedBesselI (M + 1 + k) β * Real.cosh ((M + 1 + k : ℕ) * s)) := by
      refine (hsum_tail.mul_left _).tsum_le_tsum (fun k => ?_) (hsum_shift.mul_left 2)
      have h2cosh : Real.exp ((M : ℝ) * s) ≤ 2 * Real.cosh ((M + 1 + k : ℕ) * s) := by
        rw [Real.cosh_eq]
        have h1 : Real.exp ((M : ℝ) * s) ≤ Real.exp (((M + 1 + k : ℕ) : ℝ) * s) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show M ≤ M + 1 + k by omega)) hs
        linarith [Real.exp_pos (-(((M + 1 + k : ℕ) : ℝ) * s))]
      have hI_nn : 0 ≤ modifiedBesselI (M + 1 + k) β := modifiedBesselI_nonneg _ hβ
      nlinarith
    have hle2 : ∑' k : ℕ, 2 * (modifiedBesselI (M + 1 + k) β * Real.cosh ((M + 1 + k : ℕ) * s)) ≤
        2 * ∑' n : ℕ, modifiedBesselI (n + 1) β * Real.cosh ((n + 1 : ℕ) * s) := by
      rw [tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hsplit := hsum_all.sum_add_tsum_nat_add M
      have hpre_nn : 0 ≤ ∑ n ∈ Finset.range M, modifiedBesselI (n + 1) β * Real.cosh ((n + 1 : ℕ) * s) :=
        Finset.sum_nonneg fun n _ => mul_nonneg (modifiedBesselI_nonneg _ hβ) (Real.cosh_pos _).le
      have heq_shift : ∑' k : ℕ, modifiedBesselI (M + 1 + k) β * Real.cosh ((M + 1 + k : ℕ) * s) =
          ∑' k : ℕ, modifiedBesselI (k + M + 1) β * Real.cosh ((k + M + 1 : ℕ) * s) := by
        apply tsum_congr; intro k; rw [show M + 1 + k = k + M + 1 by omega]
      rw [heq_shift]
      linarith
    linarith [modifiedBesselI_nonneg 0 hβ]
  rw [tsum_mul_left]
  have hmul := mul_le_mul_of_nonneg_left htail_le (Real.exp_pos (-β - (M : ℝ) * s)).le
  calc
    Real.exp (-β) * ∑' k : ℕ, modifiedBesselI (M + 1 + k) β
        = Real.exp (-β - (M : ℝ) * s) * (Real.exp ((M : ℝ) * s) * ∑' k : ℕ, modifiedBesselI (M + 1 + k) β) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-β - (M : ℝ) * s) * Real.exp (β * Real.cosh s) := hmul
    _ = Real.exp (β * (Real.cosh s - 1) - (M : ℝ) * s) := by
          rw [← Real.exp_add]; congr 1; ring

/-- Jacobi–Anger expansion `exp(-β (2 x² - 1)) = I_0(β) + 2 ∑_{n ≥ 1} (-1)^n I_n(β) T_{2n}(x)`
for all `x ∈ [-1, 1]`. -/
private lemma exp_neg_beta_cheb_eq_bessel (β x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp (-β * (2 * x ^ 2 - 1)) =
      modifiedBesselI 0 β +
        2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * modifiedBesselI (n + 1) β *
          (Chebyshev.T ℝ ((2 * (n + 1) : ℕ) : ℤ)).eval x := by
  let θ : ℝ := Real.arccos x
  have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  let z : ℂ := -Complex.exp ((2 * θ : ℝ) * I)
  have hz : z ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hgen := exp_bessel_generating β z hz
  have hzinv : z⁻¹ = -Complex.exp (-(2 * θ : ℝ) * I) := by
    dsimp [z]; rw [inv_neg, ← Complex.exp_neg, neg_mul]
  have hsum_z : z + z⁻¹ = ((-2 * Real.cos (2 * θ) : ℝ) : ℂ) := by
    rw [hzinv]
    dsimp [z]
    push_cast
    rw [Complex.cos]
    have h1 : -((2 : ℂ) * (θ : ℂ)) * I = -((2 : ℂ) * (θ : ℂ) * I) := by ring
    rw [h1]
    ring
  have hcos2 : Real.cos (2 * θ) = 2 * x ^ 2 - 1 := by
    rw [Real.cos_two_mul, hcosθ]
  have hlhs : Complex.exp (((β / 2 : ℝ) : ℂ) * (z + z⁻¹)) =
      ((Real.exp (-β * (2 * x ^ 2 - 1)) : ℝ) : ℂ) := by
    rw [hsum_z, hcos2, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hterm : ∀ n : ℕ,
      (modifiedBesselI (n + 1) β : ℂ) * (z ^ (n + 1) + (z⁻¹) ^ (n + 1)) =
        (((2 * ((-1 : ℝ) ^ (n + 1) * modifiedBesselI (n + 1) β *
          (Chebyshev.T ℝ ((2 * (n + 1) : ℕ) : ℤ)).eval x) : ℝ) : ℂ)) := by
    intro n
    have hT : (Chebyshev.T ℝ ((2 * (n + 1) : ℕ) : ℤ)).eval x = Real.cos ((2 * (n + 1) : ℕ) * θ) := by
      rw [← hcosθ, Chebyshev.T_real_cos]
      push_cast; rfl
    rw [hT, hzinv]
    dsimp [z]
    rw [neg_eq_neg_one_mul (Complex.exp _), mul_pow, neg_eq_neg_one_mul (Complex.exp _), mul_pow,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    rw [Complex.cos]
    have he1 : ((n : ℂ) + 1) * (2 * (θ : ℂ) * I) = 2 * ((n : ℂ) + 1) * (θ : ℂ) * I := by ring
    have he2 : ((n : ℂ) + 1) * (-(2 * (θ : ℂ)) * I) = -(2 * ((n : ℂ) + 1) * (θ : ℂ)) * I := by ring
    rw [he1, he2]
    ring
  rw [hlhs] at hgen
  simp_rw [hterm] at hgen
  have hre := congrArg Complex.re hgen
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  have htsum_re : (∑' n : ℕ,
      (((2 * ((-1 : ℝ) ^ (n + 1) * modifiedBesselI (n + 1) β *
        (Chebyshev.T ℝ ((2 * (n + 1) : ℕ) : ℤ)).eval x) : ℝ) : ℂ))).re =
      ∑' n : ℕ, (2 * ((-1 : ℝ) ^ (n + 1) * modifiedBesselI (n + 1) β *
        (Chebyshev.T ℝ ((2 * (n + 1) : ℕ) : ℤ)).eval x)) := by
    rw [← Complex.ofReal_tsum]
    simp
  rw [htsum_re, tsum_mul_left] at hre
  exact hre

/-- Antiderivative of `2 T_{2n}(x)` on `[-1, 1]` vanishing at `0` is `T_{2n+1}(x)/(2n+1) - T_{2n-1}(x)/(2n-1)`. -/
private lemma integral_two_chebyshev_even (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (_hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ u in (0 : ℝ)..x, 2 * (Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)).eval u =
      (Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval x / (2 * (n : ℝ) + 1) -
        (Chebyshev.T ℝ ((2 * n - 1 : ℕ) : ℤ)).eval x / (2 * (n : ℝ) - 1) := by
  -- Use polynomial identity `derivative (T_{2n+1}/(2n+1) - T_{2n-1}/(2n-1)) = 2 T_{2n}` via cos!
  let F : ℝ → ℝ := fun u =>
    (Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval u / (2 * (n : ℝ) + 1) -
      (Chebyshev.T ℝ ((2 * n - 1 : ℕ) : ℤ)).eval u / (2 * (n : ℝ) - 1)
  have hF0 : F 0 = 0 := by
    dsimp [F]
    have hcos_odd : ∀ k : ℕ, (Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval 0 = 0 := by
      intro k
      have h0 : (0 : ℝ) = Real.cos (Real.pi / 2) := Real.cos_pi_div_two.symm
      conv_lhs => rw [h0]
      rw [Chebyshev.T_real_cos]
      have harg : (((2 * k + 1 : ℕ) : ℤ) : ℝ) * (Real.pi / 2) =
          (k : ℝ) * Real.pi + Real.pi / 2 := by push_cast; ring
      rw [harg, Real.cos_add_pi_div_two]
      exact neg_eq_zero.mpr (Real.sin_nat_mul_pi k)
    have h1 : (Chebyshev.T ℝ (2 * (n : ℤ) + 1)).eval 0 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcos_odd n
    have h2 : (Chebyshev.T ℝ ((2 * n - 1 : ℕ) : ℤ)).eval 0 = 0 := by
      have heq : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
      rw [heq]; exact hcos_odd (n - 1)
    rw [h1, h2]; simp
  -- Check `HasDerivAt F (2 * (Chebyshev.T ℝ (2 * n)).eval u) u` for all `u ∈ ℝ` via `Polynomial.hasDerivAt`!
  let pF : Polynomial ℝ :=
    C ((2 * (n : ℝ) + 1)⁻¹) * Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ) -
      C ((2 * (n : ℝ) - 1)⁻¹) * Chebyshev.T ℝ ((2 * n - 1 : ℕ) : ℤ)
  have hpF_eval : ∀ u : ℝ, pF.eval u = F u := fun u => by
    dsimp [pF, F]; simp [div_eq_inv_mul]
  have hpF_deriv_eq : Polynomial.derivative pF = C 2 * Chebyshev.T ℝ ((2 * n : ℕ) : ℤ) := by
    -- Two real polynomials equal on `Ioo (-1) 1` (infinite set!) are identically equal.
    apply Polynomial.funext
    have hIoo : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
        (Polynomial.derivative pF).eval u = (C 2 * Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)).eval u := by
      intro u hu
      have hderiv_p : HasDerivAt (fun t => pF.eval t) ((Polynomial.derivative pF).eval u) u :=
        pF.hasDerivAt u
      -- Differentiate `F ∘ cos` at `θ = arccos u ∈ (0, π)`!
      let θ : ℝ := Real.arccos u
      have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
        ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi.mpr hu.1⟩
      have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 hθ_mem.2
      have hcosθ : Real.cos θ = u := Real.cos_arccos hu.1.le hu.2.le
      have hcomp1 : HasDerivAt (fun t => F (Real.cos t))
          ((Polynomial.derivative pF).eval u * (-Real.sin θ)) θ := by
        rw [← hcosθ] at hderiv_p
        have h := hderiv_p.comp θ (Real.hasDerivAt_cos θ)
        simpa only [Function.comp_def, hpF_eval, hcosθ] using h
      have hFcos : ∀ t : ℝ, F (Real.cos t) =
          Real.cos (((2 * n + 1 : ℕ) : ℝ) * t) / (2 * (n : ℝ) + 1) -
            Real.cos (((2 * n - 1 : ℕ) : ℝ) * t) / (2 * (n : ℝ) - 1) := by
        intro t
        dsimp [F]
        rw [Chebyshev.T_real_cos, Chebyshev.T_real_cos]
        push_cast; rfl
      have hcomp2 : HasDerivAt (fun t => F (Real.cos t))
          (2 * Real.cos (((2 * n : ℕ) : ℝ) * θ) * (-Real.sin θ)) θ := by
        have hd1 : HasDerivAt (fun t => Real.cos (((2 * n + 1 : ℕ) : ℝ) * t) / (2 * (n : ℝ) + 1))
            (-Real.sin (((2 * n + 1 : ℕ) : ℝ) * θ)) θ := by
          have h := ((hasDerivAt_id θ).const_mul ((2 * n + 1 : ℕ) : ℝ)).cos.div_const (2 * (n : ℝ) + 1)
          have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
          have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
          exact h.congr_deriv (by simp only [id_eq, mul_one]; rw [hcast, mul_div_cancel_right₀ _ hne])
        have hd2 : HasDerivAt (fun t => Real.cos (((2 * n - 1 : ℕ) : ℝ) * t) / (2 * (n : ℝ) - 1))
            (-Real.sin (((2 * n - 1 : ℕ) : ℝ) * θ)) θ := by
          have h := ((hasDerivAt_id θ).const_mul ((2 * n - 1 : ℕ) : ℝ)).cos.div_const (2 * (n : ℝ) - 1)
          have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl
          have hne : (2 * (n : ℝ) - 1) ≠ 0 := by
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact h.congr_deriv (by simp only [id_eq, mul_one]; rw [hcast, mul_div_cancel_right₀ _ hne])
        have hsub := hd1.sub hd2
        have heq_f : (fun t => F (Real.cos t)) =
            (fun t => Real.cos (((2 * n + 1 : ℕ) : ℝ) * t) / (2 * (n : ℝ) + 1) -
              Real.cos (((2 * n - 1 : ℕ) : ℝ) * t) / (2 * (n : ℝ) - 1)) := funext hFcos
        rw [heq_f]
        convert hsub using 1
        have hcast1 : ((2 * n + 1 : ℕ) : ℝ) * θ = ((2 * n : ℕ) : ℝ) * θ + θ := by push_cast; ring
        have hcast2 : ((2 * n - 1 : ℕ) : ℝ) * θ = ((2 * n : ℕ) : ℝ) * θ - θ := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
        rw [hcast1, hcast2, Real.sin_add, Real.sin_sub]
        ring
      have huniq := hcomp1.unique hcomp2
      have hneg_ne : -Real.sin θ ≠ 0 := neg_ne_zero.mpr hsinθ_pos.ne'
      have hval := mul_right_cancel₀ hneg_ne huniq
      rw [hval, eval_mul, eval_C, ← hcosθ, Chebyshev.T_real_cos]
      push_cast; rfl
    have hsub_zero : Polynomial.derivative pF - C 2 * Chebyshev.T ℝ ((2 * n : ℕ) : ℤ) = 0 := by
      by_contra hne
      have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
      have hfin : {u : ℝ | (Polynomial.derivative pF - C 2 * Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)).eval u = 0}.Finite :=
        (Polynomial.roots (Polynomial.derivative pF - C 2 * Chebyshev.T ℝ ((2 * n : ℕ) : ℤ))).toFinset.finite_toSet.subset
          fun u hu => by
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
              Polynomial.mem_roots hne, IsRoot.def] at hu ⊢
            exact hu
      exact hinf (hfin.subset fun u hu => by simp [hIoo u hu])
    intro u
    have h := congrArg (Polynomial.eval u) hsub_zero
    simp only [eval_sub, eval_zero, sub_eq_zero] at h
    exact h
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt F (2 * (Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)).eval u) u := by
    intro u _
    have h := pF.hasDerivAt u
    rw [hpF_deriv_eq, eval_mul, eval_C] at h
    simpa only [hpF_eval] using h
  have hint : IntervalIntegrable (fun u => 2 * (Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)).eval u) volume 0 x :=
    Continuous.intervalIntegrable (by fun_prop) 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hF0, sub_zero]

/-- Exact truncation error identity `erf(√(2β) x) - h_M(x; β)` on `[-1, 1]`. -/
private lemma realErf_sub_sourceSignumApprox_bound (M : ℕ) (hM : 1 ≤ M) (β x : ℝ) (hβ : 0 < β)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |realErf (Real.sqrt (2 * β) * x) - sourceSignumApprox M β x| ≤
      2 * Real.sqrt (2 * β / Real.pi) / (M : ℝ) *
        ∑' k : ℕ, Real.exp (-β) * modifiedBesselI (M + 1 + k) β := by
  -- Change of variable `t = √(2β) u` gives `realErf (√(2β) x) = 2 √(2β / π) e^{-β} ∫_0^x e^{-β(2u^2 - 1)} du`.
  have hchg : realErf (Real.sqrt (2 * β) * x) =
      2 * Real.exp (-β) * Real.sqrt (2 * β / Real.pi) *
        ∫ u in (0 : ℝ)..x, Real.exp (-β * (2 * u ^ 2 - 1)) := by
    unfold realErf
    let c : ℝ := Real.sqrt (2 * β)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hsub := intervalIntegral.integral_comp_mul_left (f := fun t => Real.exp (-(t ^ 2)))
      (a := 0) (b := x) (c := c) hc_pos.ne'
    simp only [mul_zero] at hsub
    have hInt : ∫ t in (0 : ℝ)..c * x, Real.exp (-(t ^ 2)) =
        c * ∫ u in (0 : ℝ)..x, Real.exp (-(c * u) ^ 2) := by
      have h1 := congrArg (c * ·) hsub
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at h1
      exact h1.symm
    rw [hInt]
    have hfac : ∀ u : ℝ, Real.exp (-(c * u) ^ 2) = Real.exp (-β) * Real.exp (-β * (2 * u ^ 2 - 1)) := by
      intro u
      rw [← Real.exp_add]
      congr 1
      have hc2 : c ^ 2 = 2 * β := Real.sq_sqrt (by positivity)
      rw [mul_pow, hc2]; ring
    simp_rw [hfac, intervalIntegral.integral_const_mul]
    rw [Real.sqrt_div (by positivity : 0 ≤ 2 * β)]
    dsimp [c]
    ring
  -- Substitute `exp(-β (2 u^2 - 1)) = I_0(β) + 2 ∑_{n ≥ 1} (-1)^n I_n(β) T_{2n}(u)` and split at `M`.
  have hT_bd : ∀ (k : ℤ) (u : ℝ), u ∈ Set.Icc (-1 : ℝ) 1 → |(Chebyshev.T ℝ k).eval u| ≤ 1 := by
    intro k u hu
    rw [← Real.cos_arccos hu.1 hu.2, Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  let rem : ℝ → ℝ := fun u =>
    2 * ∑' k : ℕ, (-1 : ℝ) ^ (M + 1 + k) * modifiedBesselI (M + 1 + k) β *
      (Chebyshev.T ℝ ((2 * (M + 1 + k) : ℕ) : ℤ)).eval u
  have hsplit_integrand : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      Real.exp (-β * (2 * u ^ 2 - 1)) =
        modifiedBesselI 0 β +
          (∑ n ∈ Finset.Icc 1 M,
            (-1 : ℝ) ^ n * modifiedBesselI n β * (2 * (Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)).eval u)) +
          rem u := by
    intro u hu
    have hu_Icc : u ∈ Set.Icc (-1 : ℝ) 1 := by
      have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Icc (-1 : ℝ) 1 :=
        Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hx
      exact hsub hu
    rw [exp_neg_beta_cheb_eq_bessel β u hu_Icc]
    have hsum_all : Summable (fun n : ℕ =>
        (-1 : ℝ) ^ (n + 1) * modifiedBesselI (n + 1) β * (Chebyshev.T ℝ ((2 * (n + 1) : ℕ) : ℤ)).eval u) := by
      refine ((summable_nat_add_iff 1).mpr (modifiedBesselI_summable_all β)).norm.of_norm_bounded fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hT_bd _ u hu_Icc) (abs_nonneg _)).trans_eq (mul_one _)
    rw [← hsum_all.sum_add_tsum_nat_add M, mul_add]
    have hfin : 2 * ∑ n ∈ Finset.range M,
        (-1 : ℝ) ^ (n + 1) * modifiedBesselI (n + 1) β * (Chebyshev.T ℝ ((2 * (n + 1) : ℕ) : ℤ)).eval u =
        ∑ n ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ n * modifiedBesselI n β * (2 * (Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)).eval u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
      · intro a _ b _ h; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, by simp; omega, by omega⟩
      · intro n _; ring
    have htail : 2 * ∑' k : ℕ,
        (-1 : ℝ) ^ (k + M + 1) * modifiedBesselI (k + M + 1) β *
          (Chebyshev.T ℝ ((2 * (k + M + 1) : ℕ) : ℤ)).eval u = rem u := by
      dsimp [rem]
      congr 1; apply tsum_congr; intro k; congr 3 <;> omega
    rw [hfin, htail]; ring
  -- Integrate `hsplit_integrand` from `0` to `x`!
  have hT1 : (Chebyshev.T ℝ (1 : ℤ)).eval x = x := by simp [Chebyshev.T_one]
  have hrem_int : IntervalIntegrable rem volume 0 x := by
    have hcont : ContinuousOn rem (Set.Icc (-1 : ℝ) 1) := by
      dsimp [rem]
      refine continuousOn_const.mul (continuousOn_tsum (fun k => by fun_prop)
        ((summable_nat_add_iff (M + 1)).mpr (modifiedBesselI_summable_all β).norm)
        fun k u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Real.norm_eq_abs]
      rw [show M + 1 + k = k + (M + 1) by omega]
      exact (mul_le_mul_of_nonneg_left (hT_bd _ u hu) (abs_nonneg _)).trans_eq (mul_one _)
    exact (hcont.mono (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hx)).intervalIntegrable
  have hInt_eq : ∫ u in (0 : ℝ)..x, Real.exp (-β * (2 * u ^ 2 - 1)) =
      modifiedBesselI 0 β * (Chebyshev.T ℝ (1 : ℤ)).eval x +
        (∑ n ∈ Finset.Icc 1 M, (-1 : ℝ) ^ n * modifiedBesselI n β *
          ((Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval x / (2 * (n : ℝ) + 1) -
            (Chebyshev.T ℝ ((2 * n - 1 : ℕ) : ℤ)).eval x / (2 * (n : ℝ) - 1))) +
        ∫ u in (0 : ℝ)..x, rem u := by
    rw [intervalIntegral.integral_congr hsplit_integrand]
    have hi_const : IntervalIntegrable (fun _ : ℝ => modifiedBesselI 0 β) volume 0 x := intervalIntegrable_const
    have hi_fin : IntervalIntegrable (fun u => ∑ n ∈ Finset.Icc 1 M,
        (-1 : ℝ) ^ n * modifiedBesselI n β * (2 * (Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)).eval u)) volume 0 x :=
      Continuous.intervalIntegrable (by fun_prop) 0 x
    rw [intervalIntegral.integral_add (hi_const.add hi_fin) hrem_int,
      intervalIntegral.integral_add hi_const hi_fin, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_comm x, hT1]
    congr 2
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      rw [intervalIntegral.integral_const_mul, integral_two_chebyshev_even n hn.1 x hx]
    · intro n _; exact Continuous.intervalIntegrable (by fun_prop) 0 x
  -- So `realErf (√(2β) x) - sourceSignumApprox M β x = 2 e^{-β} √(2β/π) * ∫_0^x rem u du`!
  -- Now swap `∫_0^x` and `∑'_k` in `rem` via uniform convergence on `uIcc 0 x ⊆ [-1, 1]`!
  have hrem_swap : ∫ u in (0 : ℝ)..x, rem u =
      ∑' k : ℕ, (-1 : ℝ) ^ (M + 1 + k) * modifiedBesselI (M + 1 + k) β *
        ((Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) -
          (Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1)) := by
    -- Prove by `Tendsto` of partial sums using uniform convergence on `uIcc 0 x`!
    let term : ℕ → ℝ → ℝ := fun k u =>
      2 * ((-1 : ℝ) ^ (M + 1 + k) * modifiedBesselI (M + 1 + k) β *
        (Chebyshev.T ℝ ((2 * (M + 1 + k) : ℕ) : ℤ)).eval u)
    let val : ℕ → ℝ := fun k =>
      (-1 : ℝ) ^ (M + 1 + k) * modifiedBesselI (M + 1 + k) β *
        ((Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) -
          (Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1))
    have hval_eq : ∀ k : ℕ, ∫ u in (0 : ℝ)..x, term k u = val k := fun k => by
      dsimp only [term, val]
      have hfac : ∀ u : ℝ, 2 * ((-1 : ℝ) ^ (M + 1 + k) * modifiedBesselI (M + 1 + k) β *
          (Chebyshev.T ℝ ((2 * (M + 1 + k) : ℕ) : ℤ)).eval u) =
          ((-1 : ℝ) ^ (M + 1 + k) * modifiedBesselI (M + 1 + k) β) *
            (2 * (Chebyshev.T ℝ ((2 * (M + 1 + k) : ℕ) : ℤ)).eval u) := fun _ => by ring
      rw [intervalIntegral.integral_congr (fun u _ => hfac u), intervalIntegral.integral_const_mul,
        integral_two_chebyshev_even (M + 1 + k) (by omega) x hx]
    have hsum_I : Summable (fun k : ℕ => modifiedBesselI (M + 1 + k) β) := by
      have h := (summable_nat_add_iff (M + 1)).mpr (modifiedBesselI_summable_all β)
      convert h using 1; ext k; rw [show M + 1 + k = k + (M + 1) by omega]
    have hsum_val : Summable val := by
      refine (hsum_I.mul_left ((M : ℝ)⁻¹)).of_norm_bounded fun k => ?_
      dsimp [val]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (modifiedBesselI_nonneg _ hβ.le)]
      have h1 : |(Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) -
          (Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1)| ≤
          1 / (M : ℝ) := by
        have htri := abs_sub ((Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1))
          ((Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1))
        have hpos1 : 0 < 2 * ((M + 1 + k : ℕ) : ℝ) + 1 := by positivity
        have hpos2 : 0 < 2 * ((M + 1 + k : ℕ) : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (M + 1 + k : ℕ) := by exact_mod_cast (show 2 ≤ M + 1 + k by omega)
          linarith
        have hbd1 : |(Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1)| ≤
            1 / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) := by
          rw [abs_div, abs_of_pos hpos1]; exact div_le_div_of_nonneg_right (hT_bd _ x hx) hpos1.le
        have hbd2 : |(Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1)| ≤
            1 / (2 * ((M + 1 + k : ℕ) : ℝ) - 1) := by
          rw [abs_div, abs_of_pos hpos2]; exact div_le_div_of_nonneg_right (hT_bd _ x hx) hpos2.le
        have hsum_frac : 1 / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) + 1 / (2 * ((M + 1 + k : ℕ) : ℝ) - 1) ≤
            1 / (M : ℝ) := by
          have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
          rw [div_add_div _ _ hpos1.ne' hpos2.ne', div_le_div_iff₀ (mul_pos hpos1 hpos2) hMpos]
          have hMk : (M : ℝ) + 1 ≤ (M + 1 + k : ℕ) := by exact_mod_cast (show M + 1 ≤ M + 1 + k by omega)
          nlinarith
        linarith
      calc
        modifiedBesselI (M + 1 + k) β *
            |(Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) -
              (Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1)|
            ≤ modifiedBesselI (M + 1 + k) β * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (modifiedBesselI_nonneg _ hβ.le)
        _ = (M : ℝ)⁻¹ * modifiedBesselI (M + 1 + k) β := by ring
    -- Show `|∫ rem - ∑_{k < N} val k| ≤ 2 * |x| * ∑_{k ≥ N} I_{M+1+k}(β) → 0`.
    have htend : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, val k) Filter.atTop
        (nhds (∫ u in (0 : ℝ)..x, rem u)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htail_tend : Filter.Tendsto (fun N : ℕ => ∑' k : ℕ, modifiedBesselI (M + 1 + (k + N)) β)
          Filter.atTop (nhds 0) := by
        have h1 := hsum_I.hasSum.tendsto_sum_nat
        have h2 : ∀ N : ℕ, ∑' k : ℕ, modifiedBesselI (M + 1 + (k + N)) β =
            (∑' k : ℕ, modifiedBesselI (M + 1 + k) β) - ∑ k ∈ Finset.range N, modifiedBesselI (M + 1 + k) β := by
          intro N
          have h := hsum_I.sum_add_tsum_nat_add N
          linarith
        simp_rw [h2]
        simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, modifiedBesselI (M + 1 + k) β)).sub h1
      rw [Metric.tendsto_atTop] at htail_tend
      obtain ⟨N₀, hN₀⟩ := htail_tend (ε / 3) (by positivity)
      refine ⟨N₀, fun N hN => ?_⟩
      have hsub_eq : (∑ k ∈ Finset.range N, val k) - (∫ u in (0 : ℝ)..x, rem u) =
          -(∫ u in (0 : ℝ)..x, rem u - ∑ k ∈ Finset.range N, term k u) := by
        have hfin_int : ∑ k ∈ Finset.range N, val k = ∫ u in (0 : ℝ)..x, ∑ k ∈ Finset.range N, term k u := by
          rw [intervalIntegral.integral_finsetSum]
          · exact Finset.sum_congr rfl fun k _ => (hval_eq k).symm
          · intro k _; exact Continuous.intervalIntegrable (by dsimp [term]; fun_prop) 0 x
        rw [hfin_int, intervalIntegral.integral_sub hrem_int
          (Continuous.intervalIntegrable (by dsimp [term]; fun_prop) 0 x)]
        ring
      rw [Real.dist_eq, hsub_eq, abs_neg]
      have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) x,
          ‖rem u - ∑ k ∈ Finset.range N, term k u‖ ≤ 2 * ∑' k : ℕ, modifiedBesselI (M + 1 + (k + N)) β := by
        intro u hu
        have hu_Icc : u ∈ Set.Icc (-1 : ℝ) 1 :=
          Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hx (Set.uIoc_subset_uIcc hu)
        have hsum_u : Summable (fun k : ℕ => term k u) := by
          refine (hsum_I.mul_left 2).of_norm_bounded fun k => ?_
          dsimp [term]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (modifiedBesselI_nonneg _ hβ.le),
            ← mul_assoc]
          exact (mul_le_mul_of_nonneg_left (hT_bd _ u hu_Icc)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (modifiedBesselI_nonneg _ hβ.le))).trans_eq (mul_one _)
        have hrem_eq : rem u = ∑' k : ℕ, term k u := by
          dsimp [rem, term]; rw [tsum_mul_left]
        rw [hrem_eq]
        have hdiff : (∑' k : ℕ, term k u) - ∑ k ∈ Finset.range N, term k u = ∑' k : ℕ, term (k + N) u := by
          have h := hsum_u.sum_add_tsum_nat_add N; linarith
        rw [hdiff]
        have hsum_uN : Summable (fun k : ℕ => term (k + N) u) := (summable_nat_add_iff N).mpr hsum_u
        have hsum_IN : Summable (fun k : ℕ => 2 * modifiedBesselI (M + 1 + (k + N)) β) :=
          ((summable_nat_add_iff N).mpr hsum_I).mul_left 2
        calc
          ‖∑' k : ℕ, term (k + N) u‖ ≤ ∑' k : ℕ, ‖term (k + N) u‖ := norm_tsum_le_tsum_norm hsum_uN.norm
          _ ≤ ∑' k : ℕ, 2 * modifiedBesselI (M + 1 + (k + N)) β := by
            refine hsum_uN.norm.tsum_le_tsum (fun k => ?_) hsum_IN
            dsimp [term]
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (modifiedBesselI_nonneg _ hβ.le),
              ← mul_assoc]
            exact (mul_le_mul_of_nonneg_left (hT_bd _ u hu_Icc)
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (modifiedBesselI_nonneg _ hβ.le))).trans_eq (mul_one _)
          _ = 2 * ∑' k : ℕ, modifiedBesselI (M + 1 + (k + N)) β := tsum_mul_left
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero] at hle
      have hx_le : |x| ≤ 1 := abs_le.mpr hx
      have hsmall := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => modifiedBesselI_nonneg _ hβ.le)] at hsmall
      have hnn : 0 ≤ ∑' k : ℕ, modifiedBesselI (M + 1 + (k + N)) β :=
        tsum_nonneg fun k => modifiedBesselI_nonneg _ hβ.le
      nlinarith
    exact tendsto_nhds_unique htend hsum_val.hasSum.tendsto_sum_nat
  -- Combine `hchg`, `hInt_eq`, and `hrem_swap`!
  have hdiff : realErf (Real.sqrt (2 * β) * x) - sourceSignumApprox M β x =
      2 * Real.exp (-β) * Real.sqrt (2 * β / Real.pi) * ∫ u in (0 : ℝ)..x, rem u := by
    rw [hchg, hInt_eq]
    unfold sourceSignumApprox
    ring
  rw [hdiff, hrem_swap, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp (-β) * Real.sqrt (2 * β / Real.pi))]
  have hsum_I : Summable (fun k : ℕ => modifiedBesselI (M + 1 + k) β) := by
    have h := (summable_nat_add_iff (M + 1)).mpr (modifiedBesselI_summable_all β)
    convert h using 1; ext k; congr 1; omega
  have hterm_bd : ∀ k : ℕ,
      |(-1 : ℝ) ^ (M + 1 + k) * modifiedBesselI (M + 1 + k) β *
        ((Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) -
          (Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1))| ≤
      (M : ℝ)⁻¹ * modifiedBesselI (M + 1 + k) β := by
    intro k
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (modifiedBesselI_nonneg _ hβ.le)]
    have h1 : |(Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) -
        (Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1)| ≤
        1 / (M : ℝ) := by
      have htri := abs_sub ((Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1))
        ((Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1))
      have hpos1 : 0 < 2 * ((M + 1 + k : ℕ) : ℝ) + 1 := by positivity
      have hpos2 : 0 < 2 * ((M + 1 + k : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (M + 1 + k : ℕ) := by exact_mod_cast (show 2 ≤ M + 1 + k by omega)
        linarith
      have hbd1 : |(Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1)| ≤
          1 / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) := by
        rw [abs_div, abs_of_pos hpos1]; exact div_le_div_of_nonneg_right (hT_bd _ x hx) hpos1.le
      have hbd2 : |(Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1)| ≤
          1 / (2 * ((M + 1 + k : ℕ) : ℝ) - 1) := by
        rw [abs_div, abs_of_pos hpos2]; exact div_le_div_of_nonneg_right (hT_bd _ x hx) hpos2.le
      have hsum_frac : 1 / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) + 1 / (2 * ((M + 1 + k : ℕ) : ℝ) - 1) ≤
          1 / (M : ℝ) := by
        have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
        rw [div_add_div _ _ hpos1.ne' hpos2.ne', div_le_div_iff₀ (mul_pos hpos1 hpos2) hMpos]
        have hMk : (M : ℝ) + 1 ≤ (M + 1 + k : ℕ) := by exact_mod_cast (show M + 1 ≤ M + 1 + k by omega)
        nlinarith
      linarith
    calc
      modifiedBesselI (M + 1 + k) β *
          |(Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) -
            (Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1)|
          ≤ modifiedBesselI (M + 1 + k) β * (1 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (modifiedBesselI_nonneg _ hβ.le)
      _ = (M : ℝ)⁻¹ * modifiedBesselI (M + 1 + k) β := by ring
  have hsum_val : Summable (fun k : ℕ =>
      (-1 : ℝ) ^ (M + 1 + k) * modifiedBesselI (M + 1 + k) β *
        ((Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) -
          (Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1))) :=
    (hsum_I.mul_left ((M : ℝ)⁻¹)).of_norm_bounded fun k => by simpa [Real.norm_eq_abs] using hterm_bd k
  have htsum_le : |∑' k : ℕ, (-1 : ℝ) ^ (M + 1 + k) * modifiedBesselI (M + 1 + k) β *
        ((Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) -
          (Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1))| ≤
      (M : ℝ)⁻¹ * ∑' k : ℕ, modifiedBesselI (M + 1 + k) β := by
    rw [← tsum_mul_left, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsum_val.norm).trans
      (hsum_val.norm.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using hterm_bd k) (hsum_I.mul_left _))
  calc
    2 * Real.exp (-β) * Real.sqrt (2 * β / Real.pi) *
        |∑' k : ℕ, (-1 : ℝ) ^ (M + 1 + k) * modifiedBesselI (M + 1 + k) β *
          ((Chebyshev.T ℝ ((2 * (M + 1 + k) + 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) + 1) -
            (Chebyshev.T ℝ ((2 * (M + 1 + k) - 1 : ℕ) : ℤ)).eval x / (2 * ((M + 1 + k : ℕ) : ℝ) - 1))|
        ≤ 2 * Real.exp (-β) * Real.sqrt (2 * β / Real.pi) *
            ((M : ℝ)⁻¹ * ∑' k : ℕ, modifiedBesselI (M + 1 + k) β) :=
      mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = 2 * Real.sqrt (2 * β / Real.pi) / (M : ℝ) *
          ∑' k : ℕ, Real.exp (-β) * modifiedBesselI (M + 1 + k) β := by
      rw [tsum_mul_left]; ring

/-- Elementary Gaussian tail bound: `0 ≤ 1 - erf(y) ≤ exp(-y²) / (y √π)` for `y > 0`,
and `|erf(y)| ≤ 1` for all `y ∈ ℝ`. -/
private lemma realErf_bounds :
    (∀ y : ℝ, |realErf y| ≤ 1) ∧
    (∀ y : ℝ, 0 < y → 0 ≤ 1 - realErf y ∧ 1 - realErf y ≤ Real.exp (-(y ^ 2)) / (y * Real.sqrt Real.pi)) := by
  have hhalf : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
    have h := integral_gaussian_Ioi (1 : ℝ)
    simpa [neg_mul, one_mul, div_one] using h
  have hint_Ioi : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi 0) volume := by
    have h := (integrableOn_Ioi_exp_neg_mul_sq_iff (b := (1 : ℝ))).mpr (by norm_num)
    simpa [neg_mul, one_mul] using h
  have hpos_bound : ∀ y : ℝ, 0 ≤ y → 0 ≤ realErf y ∧ realErf y ≤ 1 := by
    intro y hy
    unfold realErf
    constructor
    · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hy fun _ _ => (Real.exp_pos _).le)
    · have hle : ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2)) ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) := by
        rw [intervalIntegral.integral_of_le hy]
        exact setIntegral_mono_set hint_Ioi (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun t ht => ht.1)
      rw [hhalf] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 / Real.sqrt Real.pi)
      have h1 : 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = 1 := by
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [hpi]
      linarith
  have hodd : ∀ y : ℝ, realErf (-y) = -realErf y := by
    intro y
    unfold realErf
    have h := intervalIntegral.integral_comp_neg (f := fun t : ℝ => Real.exp (-(t ^ 2))) (a := 0) (b := y)
    simp only [neg_zero, neg_sq] at h
    rw [intervalIntegral.integral_symm 0 (-y)] at h
    rw [h]; ring
  constructor
  · intro y
    rcases le_total 0 y with hy | hy
    · obtain ⟨h0, h1⟩ := hpos_bound y hy
      rw [abs_of_nonneg h0]; exact h1
    · obtain ⟨h0, h1⟩ := hpos_bound (-y) (by linarith)
      rw [← neg_neg y, hodd (-y), abs_neg, abs_of_nonneg h0]; exact h1
  · intro y hy
    refine ⟨by linarith [(hpos_bound y hy.le).2], ?_⟩
    -- Compute `1 - realErf y = (2 / √π) * ∫_{t > y} exp(-t²) dt`.
    have hIoc_int : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioc 0 y) volume :=
      hint_Ioi.mono_set (fun t ht => ht.1)
    have hIoi_y : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi y) volume :=
      hint_Ioi.mono_set (fun t ht => lt_trans hy ht)
    have hsplit : (∫ t in Set.Ioc 0 y, Real.exp (-(t ^ 2))) +
        (∫ t in Set.Ioi y, Real.exp (-(t ^ 2))) = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) := by
      have hunion : Set.Ioc (0 : ℝ) y ∪ Set.Ioi y = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hy.le
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) y) (Set.Ioi y) := Set.Ioc_disjoint_Ioi_same
      rw [← setIntegral_union hdisj measurableSet_Ioi hIoc_int hIoi_y, hunion]
    have h1_sub : 1 - realErf y = (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi y, Real.exp (-(t ^ 2)) := by
      unfold realErf
      rw [intervalIntegral.integral_of_le hy.le]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h1 : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by field_simp [hpi]
      rw [← hhalf] at h1
      linarith [congrArg ((2 / Real.sqrt Real.pi) * ·) hsplit]
    -- Bound `∫_{t > y} exp(-t²) dt ≤ ∫_{t > y} (t / y) exp(-t²) dt = exp(-y²) / (2 y)`.
    have hdom_int : IntegrableOn (fun t : ℝ => (t / y) * Real.exp (-(t ^ 2))) (Set.Ioi y) volume := by
      -- Derivative of `-exp(-t²)/(2y)` is `(t/y) exp(-t²)`, integrable on `Ioi y`!
      have hderiv : ∀ t ∈ Set.Ici y,
          HasDerivAt (fun u => -Real.exp (-(u ^ 2)) / (2 * y)) ((t / y) * Real.exp (-(t ^ 2))) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2)) (-(2 * t)) t := by
          convert (hasDerivAt_pow 2 t).fun_neg using 1
          ring
        have h2 := h1.exp.neg.div_const (2 * y)
        convert h2 using 1
        field_simp [hy.ne']
      have htend : Filter.Tendsto (fun u : ℝ => -Real.exp (-(u ^ 2)) / (2 * y)) Filter.atTop (nhds 0) := by
        have hsq : Filter.Tendsto (fun u : ℝ => -(u ^ 2)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        simpa using ((Real.tendsto_exp_atBot.comp hsq).neg).div_const (2 * y)
      exact integrableOn_Ioi_deriv_of_nonneg
        (Continuous.continuousWithinAt (by fun_prop : Continuous fun u : ℝ => -Real.exp (-(u ^ 2)) / (2 * y)))
        (fun t ht => hderiv t ht.le)
        (fun t ht => mul_nonneg (div_nonneg (lt_trans hy ht).le hy.le) (Real.exp_pos _).le) htend
    have hdom_val : ∫ t in Set.Ioi y, (t / y) * Real.exp (-(t ^ 2)) = Real.exp (-(y ^ 2)) / (2 * y) := by
      have hderiv : ∀ t ∈ Set.Ioi y,
          HasDerivAt (fun u => -Real.exp (-(u ^ 2)) / (2 * y)) ((t / y) * Real.exp (-(t ^ 2))) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2)) (-(2 * t)) t := by
          convert (hasDerivAt_pow 2 t).fun_neg using 1
          ring
        have h2 := h1.exp.neg.div_const (2 * y)
        convert h2 using 1
        field_simp [hy.ne']
      have htend : Filter.Tendsto (fun u : ℝ => -Real.exp (-(u ^ 2)) / (2 * y)) Filter.atTop (nhds 0) := by
        have hsq : Filter.Tendsto (fun u : ℝ => -(u ^ 2)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        simpa using ((Real.tendsto_exp_atBot.comp hsq).neg).div_const (2 * y)
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (Continuous.continuousWithinAt (by fun_prop))
        hderiv hdom_int htend
      rw [hftc]; ring
    have hmono : ∫ t in Set.Ioi y, Real.exp (-(t ^ 2)) ≤
        ∫ t in Set.Ioi y, (t / y) * Real.exp (-(t ^ 2)) := by
      refine setIntegral_mono_on hIoi_y hdom_int measurableSet_Ioi fun t ht => ?_
      have h1 : 1 ≤ t / y := (one_le_div hy).mpr ht.le
      nlinarith [Real.exp_pos (-(t ^ 2))]
    rw [hdom_val] at hmono
    rw [h1_sub]
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 / Real.sqrt Real.pi)
    have hrhs : (2 / Real.sqrt Real.pi) * (Real.exp (-(y ^ 2)) / (2 * y)) =
        Real.exp (-(y ^ 2)) / (y * Real.sqrt Real.pi) := by
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hy.ne', hpi]
    linarith

private lemma hasDerivAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : Filter.Tendsto (fun t : ℝ => (Real.sqrt (x + t) + Real.sqrt x)⁻¹) (nhdsWithin 0 {0}ᶜ)
      (nhds (1 / (2 * Real.sqrt x))) := by
    have h1 : Filter.Tendsto (fun t : ℝ => Real.sqrt (x + t) + Real.sqrt x) (nhds 0)
        (nhds (Real.sqrt (x + 0) + Real.sqrt x)) :=
      ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).add continuous_const).tendsto 0
    rw [add_zero, show Real.sqrt x + Real.sqrt x = 2 * Real.sqrt x by ring] at h1
    simpa only [one_div] using (h1.inv₀ (by positivity)).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  have hmem : Set.Ioi (-x) ∈ nhds (0 : ℝ) := Ioi_mem_nhds (by linarith)
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht ht0
  have hxt : 0 < x + t := by simp only [Set.mem_Ioi] at ht; linarith
  have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
  have hden : Real.sqrt (x + t) + Real.sqrt x ≠ 0 := by positivity
  simp only [smul_eq_mul]
  field_simp [ht_ne, hden]
  nlinarith [Real.sq_sqrt hxt.le, Real.sq_sqrt hx.le]

/-- Elementary convexity inequality: for all `x ≥ 0`,
`x * log (x + √(1 + x²)) - (√(1 + x²) - 1) ≥ √(1 + x²) - 1`. -/
private lemma arsinh_legendre_ge_sqrt_sub_one (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (1 + x ^ 2) - 1 ≤
      x * Real.log (x + Real.sqrt (1 + x ^ 2)) - (Real.sqrt (1 + x ^ 2) - 1) := by
  let g : ℝ → ℝ := fun u => u * Real.log (u + Real.sqrt (1 + u ^ 2)) - 2 * (Real.sqrt (1 + u ^ 2) - 1)
  let g' : ℝ → ℝ := fun u => Real.log (u + Real.sqrt (1 + u ^ 2)) - u / Real.sqrt (1 + u ^ 2)
  let g'' : ℝ → ℝ := fun u => u ^ 2 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))
  have harg_pos : ∀ u : ℝ, 0 ≤ u → 0 < u + Real.sqrt (1 + u ^ 2) := fun u hu => by
    have : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hderiv_log : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt (fun t => Real.log (t + Real.sqrt (1 + t ^ 2))) (1 / Real.sqrt (1 + u ^ 2)) u := by
    intro u hu
    have hs_pos : 0 < 1 + u ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hs_pos
    have hd_sq : HasDerivAt (fun t => Real.sqrt (1 + t ^ 2)) (u / Real.sqrt (1 + u ^ 2)) u := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).const_add 1
      have h2 := (hasDerivAt_sqrt_of_pos hs_pos).comp u h1
      exact h2.congr_deriv (by field_simp [hsq_pos.ne'])
    have hd_sum : HasDerivAt (fun t => t + Real.sqrt (1 + t ^ 2)) (1 + u / Real.sqrt (1 + u ^ 2)) u :=
      (hasDerivAt_id u).add hd_sq
    have hd_log := hd_sum.log (harg_pos u hu).ne'
    exact hd_log.congr_deriv (by have hne := (harg_pos u hu).ne'; field_simp [hsq_pos.ne', hne]; ring)
  have hg'_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt g' (g'' u) u := by
    intro u hu
    have hs_pos : 0 < 1 + u ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hs_pos
    have hd_sq : HasDerivAt (fun t => Real.sqrt (1 + t ^ 2)) (u / Real.sqrt (1 + u ^ 2)) u := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).const_add 1
      have h2 := (hasDerivAt_sqrt_of_pos hs_pos).comp u h1
      exact h2.congr_deriv (by field_simp [hsq_pos.ne'])
    have hd_div := (hasDerivAt_id u).div hd_sq hsq_pos.ne'
    have hsub := (hderiv_log u hu).sub hd_div
    exact hsub.congr_deriv (by
      have hsq2 : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hs_pos.le
      dsimp [g'']
      field_simp [hsq_pos.ne', hs_pos.ne']
      nlinarith [hsq2])
  have hg_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt g (g' u) u := by
    intro u hu
    have hs_pos : 0 < 1 + u ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hs_pos
    have hd_sq : HasDerivAt (fun t => Real.sqrt (1 + t ^ 2)) (u / Real.sqrt (1 + u ^ 2)) u := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).const_add 1
      have h2 := (hasDerivAt_sqrt_of_pos hs_pos).comp u h1
      exact h2.congr_deriv (by field_simp [hsq_pos.ne'])
    have h1 := ((hasDerivAt_id u).mul (hderiv_log u hu)).sub ((hd_sq.sub_const 1).const_mul 2)
    exact h1.congr_deriv (by dsimp [g']; ring)
  have hg'_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ g' u := by
    intro u hu
    have hmono : MonotoneOn g' (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hg'_deriv t (interior_subset ht)).deriv]
          dsimp [g'']; positivity)
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]; exact hmono Set.self_mem_Ici hu hu
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg_deriv t (interior_subset ht)).deriv]
        exact hg'_nn t (interior_subset ht))
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : 0 ≤ g x := by rw [← hg0]; exact hg_mono Set.self_mem_Ici hx hx
  dsimp [g] at hgx
  linarith

set_option maxHeartbeats 800000 in
/-- Section 5.4, Theorem 5 (Chebyshev approximation of the signum function, Eqs. 5.10–5.13):
stated with the exact continuous extension `t = β e^{W_0(u) + 1}` of `(L - β) / W_0(u)`
(so it holds for ALL `β ≥ W_0(18/(πε²)) / (4 a²)`, including the removable `0/0` point `β = L`). -/
theorem theorem5_chebyshev_signum
    (a ε β w18 w72 wu : ℝ) (M : ℕ)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hε0 : 0 < ε) (hε_ub : ε < 3 / Real.sqrt (8 * Real.pi * Real.log 2))
    (hw18_pos : 0 < w18) (hw18 : w18 * Real.exp w18 = 18 / (Real.pi * ε ^ 2))
    (hw72_pos : 0 < w72) (hw72 : w72 * Real.exp w72 = 72 / (Real.pi * ε ^ 2))
    (hβ : w18 / (4 * a ^ 2) ≤ β)
    (hwu_gt : -1 < wu)
    (hwu : wu * Real.exp wu =
      (1 / Real.exp 1) *
        ((1 / β) * Real.log (3 / Real.sqrt (2 * Real.pi) * (1 / (ε * Real.sqrt w72))) - 1))
    (hM1 : 1 ≤ M)
    (hM : Real.sqrt (w72 * β * Real.exp (wu + 1)) ≤ (M : ℝ)) :
    (∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) (-a) ∪ Set.Icc a 1 →
      |sourceSignum x - sourceSignumApprox M β x| < ε) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |sourceSignumApprox M β x| < 1 + (2 / 3 : ℝ) * ε) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  -- Step 1: Identify `L = w72 / 2 - 2 * log 2 > 0` and `w18 > w72 - 2 * log 2`.
  have h72_gt : 64 * Real.log 2 < 72 / (Real.pi * ε ^ 2) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsq_lt : ε ^ 2 < (3 / Real.sqrt (8 * Real.pi * Real.log 2)) ^ 2 :=
      pow_lt_pow_left₀ hε_ub hε0.le (by norm_num)
    rw [div_pow, Real.sq_sqrt (by positivity)] at hsq_lt
    rw [lt_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hsq_lt (by positivity : 0 < Real.pi)
    have hcancel : Real.pi * (3 ^ 2 / (8 * Real.pi * Real.log 2)) = 9 / (8 * Real.log 2) := by
      field_simp [Real.pi_ne_zero]; norm_num
    rw [hcancel] at hmul
    have := (lt_div_iff₀ (by positivity : 0 < 8 * Real.log 2)).mp hmul
    linarith
  have hw72_gt : 4 * Real.log 2 < w72 := by
    have h4 : (4 * Real.log 2) * Real.exp (4 * Real.log 2) = 64 * Real.log 2 := by
      have hexp4 : Real.exp (4 * Real.log 2) = 16 := by
        rw [show 4 * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow,
          Real.exp_log (by norm_num : (0 : ℝ) < 2 ^ 4)]
        norm_num
      rw [hexp4]; ring
    by_contra hle
    push Not at hle
    have hprod : w72 * Real.exp w72 ≤ (4 * Real.log 2) * Real.exp (4 * Real.log 2) :=
      mul_le_mul hle (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le (by positivity)
    linarith
  let L : ℝ := Real.log (3 / Real.sqrt (2 * Real.pi) * (1 / (ε * Real.sqrt w72)))
  have hL_eq : L = w72 / 2 - 2 * Real.log 2 := by
    have harg_pos : 0 < 3 / Real.sqrt (2 * Real.pi) * (1 / (ε * Real.sqrt w72)) := by positivity
    have hsq : (3 / Real.sqrt (2 * Real.pi) * (1 / (ε * Real.sqrt w72))) ^ 2 =
        Real.exp (w72 - 4 * Real.log 2) := by
      rw [mul_pow, div_pow, one_div, inv_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hw72_pos.le, Real.exp_sub,
        show 4 * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow,
        Real.exp_log (by norm_num : (0 : ℝ) < 2 ^ 4)]
      have hexp72 : Real.exp w72 = 72 / (Real.pi * ε ^ 2 * w72) := by
        rw [eq_div_iff (by positivity)]
        have := (eq_div_iff (by positivity)).mp hw72
        linarith
      rw [hexp72]
      field_simp [Real.pi_ne_zero, hε0.ne', hw72_pos.ne']
      norm_num
    have h2L : 2 * L = w72 - 4 * Real.log 2 := by
      dsimp [L]
      rw [show (2 : ℝ) * Real.log (3 / Real.sqrt (2 * Real.pi) * (1 / (ε * Real.sqrt w72))) =
          Real.log ((3 / Real.sqrt (2 * Real.pi) * (1 / (ε * Real.sqrt w72))) ^ (2 : ℕ)) by
            rw [Real.log_pow]; norm_num,
        hsq, Real.log_exp]
    linarith
  have hL_pos : 0 < L := by linarith
  have hw18_gt : w72 - 2 * Real.log 2 < w18 := by
    have h2 : (w72 - 2 * Real.log 2) * Real.exp (w72 - 2 * Real.log 2) < w18 * Real.exp w18 := by
      have hexp2 : Real.exp (w72 - 2 * Real.log 2) = Real.exp w72 / 4 := by
        rw [Real.exp_sub, show 2 * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow,
          Real.exp_log (by norm_num : (0 : ℝ) < 2 ^ 2)]
        norm_num
      rw [hexp2, hw18]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hdiv : w72 * Real.exp w72 / 4 = 18 / (Real.pi * ε ^ 2) := by rw [hw72]; ring
      rw [← hdiv]
      have h1 : (w72 - 2 * Real.log 2) * Real.exp w72 < w72 * Real.exp w72 :=
        mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos w72)
      linarith [show (w72 - 2 * Real.log 2) * (Real.exp w72 / 4) = (w72 - 2 * Real.log 2) * Real.exp w72 / 4 by ring]
    by_contra hle
    push Not at hle
    have hprod : w18 * Real.exp w18 ≤ (w72 - 2 * Real.log 2) * Real.exp (w72 - 2 * Real.log 2) :=
      mul_le_mul hle (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    linarith
  have hβ_lb : (L + Real.log 2) / 2 < β := by
    have ha2 : a ^ 2 < 1 := by nlinarith
    have h1 : w18 / 4 < w18 / (4 * a ^ 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  -- Step 2: Set `r = exp(wu + 1) > 1`, `t = β * r`, and prove `β * φ(M/β) > w72 / 2 - log 2`.
  let r : ℝ := Real.exp (wu + 1)
  have hr_gt1 : 1 < r := Real.one_lt_exp_iff.mpr (by linarith)
  have hr_pos : 0 < r := by linarith
  let g_r : ℝ := r * Real.log r - r + 1
  have hgr_eq : g_r = L / β := by
    dsimp [g_r, r]
    rw [Real.log_exp]
    have hstep : (wu + 1) * Real.exp (wu + 1) - Real.exp (wu + 1) = wu * Real.exp wu * Real.exp 1 := by
      rw [Real.exp_add]; ring
    have hwu' : wu * Real.exp wu * Real.exp 1 = L / β - 1 := by
      rw [hwu]
      change (1 / Real.exp 1) * ((1 / β) * L - 1) * Real.exp 1 = L / β - 1
      field_simp [(Real.exp_pos 1).ne', hβ_pos.ne']
    linarith
  let y : ℝ := Real.log 2 / β
  have hy_pos : 0 < y := div_pos (Real.log_pos (by norm_num)) hβ_pos
  have hgy_lt2 : g_r + y < 2 := by
    rw [hgr_eq]
    dsimp [y]
    rw [← add_div, div_lt_iff₀ hβ_pos]
    linarith
  have hgr_pos : 0 < g_r := by rw [hgr_eq]; exact div_pos hL_pos hβ_pos
  have hr_lt_e2 : r < Real.exp 2 := by
    by_contra hge
    push Not at hge
    have hlogr : 2 ≤ Real.log r := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hge
    have he2 : 7 < Real.exp 2 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hgr_ge : 8 < g_r := by
      dsimp [g_r]
      nlinarith
    linarith
  -- Key 1-variable inequality: `3 (r - 1) - r log r ≥ 0` on `[1, exp 2]`, i.e. `2 r ≥ g_r + 2`.
  have h2r_ge : g_r + 2 ≤ 2 * r := by
    let q : ℝ → ℝ := fun u => 3 * (u - 1) - u * Real.log u
    have hq_deriv : ∀ u ∈ Set.Icc (1 : ℝ) (Real.exp 2), HasDerivAt q (2 - Real.log u) u := by
      intro u hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have h1 : HasDerivAt (fun t : ℝ => 3 * (t - 1)) 3 u := by
        simpa using ((hasDerivAt_id u).sub_const 1).const_mul 3
      have h2 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log u + 1) u := by
        have h := (hasDerivAt_id u).mul (Real.hasDerivAt_log hu0)
        exact h.congr_deriv (by simp only [id_eq, one_mul, mul_inv_cancel₀ hu0, add_comm])
      exact (h1.sub h2).congr_deriv (by ring)
    have hq_mono : MonotoneOn q (Set.Icc 1 (Real.exp 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 (Real.exp 2))
        (fun u hu => (hq_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hq_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          rw [(hq_deriv u hu').deriv]
          have hle : Real.log u ≤ 2 := by
            simpa [Real.log_exp] using Real.log_le_log (by linarith [hu'.1]) hu'.2
          linarith)
    have hq0 : q 1 = 0 := by simp [q]
    have hqr : 0 ≤ q r := by rw [← hq0]; exact hq_mono ⟨le_rfl, (Real.one_le_exp (by norm_num))⟩ ⟨hr_gt1.le, hr_lt_e2.le⟩ hr_gt1.le
    dsimp [q, g_r] at hqr ⊢
    linarith
  -- Step 3: Show `|realErf(√(2β) x) - sourceSignumApprox M β x| < (2/3) ε` for all `x ∈ [-1, 1]`.
  have htrunc : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |realErf (Real.sqrt (2 * β) * x) - sourceSignumApprox M β x| < (2 / 3 : ℝ) * ε := by
    intro x hx
    let xm : ℝ := (M : ℝ) / β
    have hxm_pos : 0 < xm := div_pos (by exact_mod_cast hM1) hβ_pos
    have hxm_sq : 2 * r * (g_r + 2 * y) ≤ xm ^ 2 := by
      have hM2 : w72 * β * r ≤ (M : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have h2r : 2 * r * (g_r + 2 * y) = w72 * r / β := by
        rw [hgr_eq]; dsimp [y]
        field_simp [hβ_pos.ne']
        linarith [hL_eq]
      rw [h2r]
      dsimp [xm]
      rw [div_pow, div_le_div_iff₀ hβ_pos (sq_pos_of_pos hβ_pos)]
      nlinarith
    have hquad_strict : (g_r + y) ^ 2 + 2 * (g_r + y) < xm ^ 2 := by
      -- `2 r (g_r + 2 y) - (g_r + y)(g_r + y + 2) = g_r (2 r - g_r - 2) + y (4 r - 2 g_r - 2 - y) > 0`!
      have h1 : 0 ≤ g_r * (2 * r - g_r - 2) := mul_nonneg hgr_pos.le (by linarith)
      have h2 : 0 < y * (4 * r - 2 * g_r - 2 - y) :=
        mul_pos hy_pos (by linarith)
      have hid : (g_r + y) ^ 2 + 2 * (g_r + y) +
          g_r * (2 * r - g_r - 2) + y * (4 * r - 2 * g_r - 2 - y) = 2 * r * (g_r + 2 * y) := by ring
      linarith only [hxm_sq, h1, h2, hid]
    have hsqrt_gt : g_r + y < Real.sqrt (1 + xm ^ 2) - 1 := by
      have h1 : (g_r + y + 1) ^ 2 < 1 + xm ^ 2 := by
        have hid : (g_r + y + 1) ^ 2 = (g_r + y) ^ 2 + 2 * (g_r + y) + 1 := by ring
        linarith only [hquad_strict, hid]
      have h2 : g_r + y + 1 < Real.sqrt (1 + xm ^ 2) := by
        rw [← Real.sqrt_sq (by linarith only [hgr_pos, hy_pos] : 0 ≤ g_r + y + 1)]
        exact Real.sqrt_lt_sqrt (by positivity) h1
      linarith only [h2]
    let s : ℝ := Real.log (xm + Real.sqrt (1 + xm ^ 2))
    have hs_pos : 0 < s := by
      apply Real.log_pos
      have : 1 ≤ Real.sqrt (1 + xm ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
      linarith
    have hcosh_s : Real.cosh s = Real.sqrt (1 + xm ^ 2) := by
      rw [Real.cosh_eq]
      have harg : 0 < xm + Real.sqrt (1 + xm ^ 2) := by positivity
      have hexp_s : Real.exp s = xm + Real.sqrt (1 + xm ^ 2) := Real.exp_log harg
      have hinv : (xm + Real.sqrt (1 + xm ^ 2))⁻¹ = Real.sqrt (1 + xm ^ 2) - xm := by
        apply inv_eq_of_mul_eq_one_right
        have hsq : Real.sqrt (1 + xm ^ 2) ^ 2 = 1 + xm ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      rw [Real.exp_neg, hexp_s, hinv]
      ring
    have hexp_lt : β * (Real.cosh s - 1) - (M : ℝ) * s < Real.log 2 - w72 / 2 := by
      have hphi := arsinh_legendre_ge_sqrt_sub_one xm hxm_pos.le
      have hphi_gt : g_r + y < xm * s - (Real.cosh s - 1) := by
        rw [hcosh_s]; linarith
      have hmul := mul_lt_mul_of_pos_left hphi_gt hβ_pos
      have hβgy : β * (g_r + y) = w72 / 2 - Real.log 2 := by
        rw [hgr_eq]; dsimp [y]; field_simp [hβ_pos.ne']; linarith [hL_eq]
      have hβxm : β * (xm * s - (Real.cosh s - 1)) = (M : ℝ) * s - β * (Real.cosh s - 1) := by
        dsimp [xm]; field_simp [hβ_pos.ne']
      linarith
    have htail_lt : ∑' k : ℕ, Real.exp (-β) * modifiedBesselI (M + 1 + k) β <
        2 * Real.exp (-(w72 / 2)) := by
      have hch := skellam_tail_chernoff β s M hβ_pos.le hs_pos.le
      have hlt : Real.exp (β * (Real.cosh s - 1) - (M : ℝ) * s) < Real.exp (Real.log 2 - w72 / 2) :=
        Real.exp_lt_exp.mpr hexp_lt
      have hrhs_eq : Real.exp (Real.log 2 - w72 / 2) = 2 * Real.exp (-(w72 / 2)) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, ← Real.exp_neg]
      rw [hrhs_eq] at hlt
      exact hch.trans_lt hlt
    have hpref_le : 2 * Real.sqrt (2 * β / Real.pi) / (M : ℝ) ≤
        2 * Real.sqrt (2 / (Real.pi * w72)) := by
      have hM_ge : Real.sqrt (w72 * β) ≤ (M : ℝ) := by
        have hle : w72 * β ≤ w72 * β * r := by nlinarith [mul_pos hw72_pos hβ_pos]
        exact (Real.sqrt_le_sqrt hle).trans hM
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
      calc
        2 * Real.sqrt (2 * β / Real.pi) / (M : ℝ)
            ≤ 2 * Real.sqrt (2 * β / Real.pi) / Real.sqrt (w72 * β) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hM_ge
        _ = 2 * Real.sqrt (2 / (Real.pi * w72)) := by
          rw [mul_div_assoc, ← Real.sqrt_div (by positivity)]
          congr 2; field_simp [hβ_pos.ne', Real.pi_ne_zero, hw72_pos.ne']
    have htarget : 2 * Real.sqrt (2 / (Real.pi * w72)) * (2 * Real.exp (-(w72 / 2))) = (2 / 3 : ℝ) * ε := by
      have hsq : (2 * Real.sqrt (2 / (Real.pi * w72)) * (2 * Real.exp (-(w72 / 2)))) ^ 2 =
          ((2 / 3 : ℝ) * ε) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        have h2 : (2 : ℕ) * -(w72 / 2) = -w72 := by push_cast; ring
        rw [h2, Real.exp_neg]
        have hexp72 : Real.exp w72 = 72 / (Real.pi * ε ^ 2 * w72) := by
          rw [eq_div_iff (by positivity)]
          have := (eq_div_iff (by positivity)).mp hw72; linarith
        rw [hexp72]
        field_simp [Real.pi_ne_zero, hε0.ne', hw72_pos.ne']
        norm_num
      have hlhs_pos : 0 ≤ 2 * Real.sqrt (2 / (Real.pi * w72)) * (2 * Real.exp (-(w72 / 2))) := by positivity
      have hrhs_pos : 0 ≤ (2 / 3 : ℝ) * ε := by positivity
      nlinarith
    calc
      |realErf (Real.sqrt (2 * β) * x) - sourceSignumApprox M β x|
          ≤ 2 * Real.sqrt (2 * β / Real.pi) / (M : ℝ) *
              ∑' k : ℕ, Real.exp (-β) * modifiedBesselI (M + 1 + k) β :=
        realErf_sub_sourceSignumApprox_bound M hM1 β x hβ_pos hx
      _ < 2 * Real.sqrt (2 * β / Real.pi) / (M : ℝ) * (2 * Real.exp (-(w72 / 2))) :=
        mul_lt_mul_of_pos_left htail_lt (by positivity)
      _ ≤ 2 * Real.sqrt (2 / (Real.pi * w72)) * (2 * Real.exp (-(w72 / 2))) :=
        mul_le_mul_of_nonneg_right hpref_le (by positivity)
      _ = (2 / 3 : ℝ) * ε := htarget
  -- Step 4: Combine with `erfc(√(2β) |x|) ≤ ε / 3` on `[-1, -a] ∪ [a, 1]` and `|erf| ≤ 1` on `[-1, 1]`.
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have herf_err : |sourceSignum x - realErf (Real.sqrt (2 * β) * x)| ≤ ε / 3 := by
      have ha_abs : a ≤ |x| := by
        rcases hx with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      let y0 : ℝ := Real.sqrt (2 * β) * |x|
      have hy0_pos : 0 < y0 := mul_pos (Real.sqrt_pos.mpr (by positivity)) (lt_of_lt_of_le ha0 ha_abs)
      have h2y0 : w18 ≤ 2 * y0 ^ 2 := by
        have hsq : y0 ^ 2 = 2 * β * x ^ 2 := by
          dsimp [y0]; rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
        have hx2 : a ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs x]; exact pow_le_pow_left₀ ha0.le ha_abs 2
        have hβa : w18 ≤ 4 * β * a ^ 2 := by
          have := (div_le_iff₀ (by positivity : 0 < 4 * a ^ 2)).mp hβ
          linarith
        nlinarith
      have htail := (realErf_bounds.2 y0 hy0_pos)
      have htail_le : Real.exp (-(y0 ^ 2)) / (y0 * Real.sqrt Real.pi) ≤ ε / 3 := by
        have hsq : (Real.exp (-(y0 ^ 2)) / (y0 * Real.sqrt Real.pi)) ^ 2 ≤ (ε / 3) ^ 2 := by
          have h1 : Real.exp (-(y0 ^ 2)) ^ 2 / (y0 ^ 2 * Real.pi) =
              2 / (Real.pi * ((2 * y0 ^ 2) * Real.exp (2 * y0 ^ 2))) := by
            rw [← Real.exp_nat_mul, show (2 : ℕ) * -(y0 ^ 2) = -(2 * y0 ^ 2) by push_cast; ring, Real.exp_neg]
            field_simp [Real.pi_ne_zero, hy0_pos.ne', (Real.exp_pos _).ne']
          rw [div_pow, mul_pow y0 (Real.sqrt Real.pi) 2, Real.sq_sqrt Real.pi_pos.le, h1]
          have hprod : w18 * Real.exp w18 ≤ (2 * y0 ^ 2) * Real.exp (2 * y0 ^ 2) :=
            mul_le_mul h2y0 (Real.exp_le_exp.mpr h2y0) (Real.exp_pos _).le (by positivity)
          rw [hw18] at hprod
          have h2le : 2 / (Real.pi * ((2 * y0 ^ 2) * Real.exp (2 * y0 ^ 2))) ≤
              2 / (Real.pi * (18 / (Real.pi * ε ^ 2))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hprod Real.pi_pos.le)
          have hrhs : 2 / (Real.pi * (18 / (Real.pi * ε ^ 2))) = (ε / 3) ^ 2 := by
            field_simp [Real.pi_ne_zero]; ring
          exact h2le.trans_eq hrhs
        have hlhs_nn : 0 ≤ Real.exp (-(y0 ^ 2)) / (y0 * Real.sqrt Real.pi) := by positivity
        nlinarith
      have heq_abs : |sourceSignum x - realErf (Real.sqrt (2 * β) * x)| = 1 - realErf y0 := by
        rcases hx with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hx_neg : x < 0 := by linarith
          have hsgn : sourceSignum x = -1 := by unfold sourceSignum; rw [ite_eq_left hx_neg]
          have hodd : realErf (Real.sqrt (2 * β) * x) = -realErf y0 := by
            dsimp [y0]
            rw [abs_of_neg hx_neg, mul_neg]
            unfold realErf
            have h := intervalIntegral.integral_comp_neg (f := fun t : ℝ => Real.exp (-(t ^ 2)))
              (a := 0) (b := -(Real.sqrt (2 * β) * x))
            simp only [neg_zero, neg_sq, neg_neg] at h
            rw [intervalIntegral.integral_symm 0 (Real.sqrt (2 * β) * x)] at h
            rw [h]; ring
          rw [hsgn, hodd, show -1 - -realErf y0 = -(1 - realErf y0) by ring, abs_neg,
            abs_of_nonneg htail.1]
        · have hx_pos : 0 < x := by linarith
          have hsgn : sourceSignum x = 1 := by
            unfold sourceSignum; rw [ite_eq_right (not_lt.mpr hx_pos.le), ite_eq_right hx_pos.ne']
          have hy_eq : Real.sqrt (2 * β) * x = y0 := by dsimp [y0]; rw [abs_of_pos hx_pos]
          rw [hsgn, hy_eq, abs_of_nonneg htail.1]
      rw [heq_abs]
      exact htail.2.trans htail_le
    have htri : |sourceSignum x - sourceSignumApprox M β x| ≤
        |sourceSignum x - realErf (Real.sqrt (2 * β) * x)| +
          |realErf (Real.sqrt (2 * β) * x) - sourceSignumApprox M β x| := by
      have := abs_add_le (sourceSignum x - realErf (Real.sqrt (2 * β) * x))
        (realErf (Real.sqrt (2 * β) * x) - sourceSignumApprox M β x)
      simpa [sub_add_sub_cancel] using this
    linarith [htrunc x hx_Icc]
  · intro x hx
    have h1 := realErf_bounds.1 (Real.sqrt (2 * β) * x)
    have h2 := htrunc x hx
    have htri : |sourceSignumApprox M β x| ≤
        |realErf (Real.sqrt (2 * β) * x)| +
          |realErf (Real.sqrt (2 * β) * x) - sourceSignumApprox M β x| := by
      have := abs_add_le (realErf (Real.sqrt (2 * β) * x))
        (sourceSignumApprox M β x - realErf (Real.sqrt (2 * β) * x))
      rw [abs_sub_comm] at this
      simpa [add_sub_cancel] using this
    linarith

/-- Literal printed Eq. (5.11) quotient form of Theorem 5: whenever `β ≠ L` (so `W_0(u) ≠ 0`),
the printed quotient `(L - β) / W_0(u)` equals `β e^{W_0(u) + 1}` and Eqs. (5.12)–(5.13) hold. -/
theorem theorem5_chebyshev_signum_printed_quotient
    (a ε β w18 w72 wu : ℝ) (M : ℕ)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hε0 : 0 < ε) (hε_ub : ε < 3 / Real.sqrt (8 * Real.pi * Real.log 2))
    (hw18_pos : 0 < w18) (hw18 : w18 * Real.exp w18 = 18 / (Real.pi * ε ^ 2))
    (hw72_pos : 0 < w72) (hw72 : w72 * Real.exp w72 = 72 / (Real.pi * ε ^ 2))
    (hβ : w18 / (4 * a ^ 2) ≤ β)
    (hwu_gt : -1 < wu) (hwu_ne : wu ≠ 0)
    (hwu : wu * Real.exp wu =
      (1 / Real.exp 1) *
        ((1 / β) * Real.log (3 / Real.sqrt (2 * Real.pi) * (1 / (ε * Real.sqrt w72))) - 1))
    (hM1 : 1 ≤ M)
    (hM : Real.sqrt (w72 *
      (Real.log (3 / Real.sqrt (2 * Real.pi) * (1 / (ε * Real.sqrt w72))) - β) / wu) ≤ (M : ℝ)) :
    (∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) (-a) ∪ Set.Icc a 1 →
      |sourceSignum x - sourceSignumApprox M β x| < ε) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |sourceSignumApprox M β x| < 1 + (2 / 3 : ℝ) * ε) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have heq : w72 * (Real.log (3 / Real.sqrt (2 * Real.pi) * (1 / (ε * Real.sqrt w72))) - β) / wu =
      w72 * β * Real.exp (wu + 1) := by
    have h1 : Real.log (3 / Real.sqrt (2 * Real.pi) * (1 / (ε * Real.sqrt w72))) - β =
        β * (wu * Real.exp (wu + 1)) := by
      have h := congrArg (β * Real.exp 1 * ·) hwu
      rw [Real.exp_add]
      field_simp [(Real.exp_pos 1).ne', hβ_pos.ne'] at h ⊢
      linarith
    rw [h1]
    field_simp [hwu_ne]
  rw [heq] at hM
  exact theorem5_chebyshev_signum a ε β w18 w72 wu M ha0 ha1 hε0 hε_ub
    hw18_pos hw18 hw72_pos hw72 hβ hwu_gt hwu hM1 hM

end Qatlib.Papers.CompQSPBernt25.MainResults
