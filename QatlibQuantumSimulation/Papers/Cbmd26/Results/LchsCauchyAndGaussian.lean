/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Qatlib.Foundations.Operator.Functions.CbmdAnalysis.Core.AuxSeriesIdentity
public import QatlibQuantumSimulation.Papers.Cbmd26.Results.AnalysisResults

@[expose] public section

/-!
# Appendix C (Parts 1 & 3): Cauchy and Gaussian LCHS kernel connections

Formalizes Parts 1 and 3 of Appendix C ("Connection to LCHS Methods", Eqs. C1–C2 and
C7–C14) of Wang et al., *Quantum algorithms for linear differential equations via
contour-based matrix decomposition* (arXiv:2511.10267v4, pp. 25–28):

1. **Cauchy kernel (Eqs. C1–C2)**: specializes Lemma 2 (`aux_kernel_series_identity_paper`)
   to `m = 1, p₁ = i`, proving the lattice identity `V = ∑_{k ∈ ℤ} w_k U(k/a) - e^{-2πa} U(i)`
   (C1), exact total real weight `∑_k w_k = 1 + e^{-2πa}`, truncation error
   `‖V - V_K‖ ≤ e^{ρ_L - 2πa} + 2 a / (π K)` (C2), and parameter choice
   `a = max 1 ((ρ_L + log(2/δ))/(2π))`, `K = ⌈4 a / (π δ)⌉` giving `‖V - V_K‖ ≤ δ` with
   `K / a = O(1 / δ)`.
2. **Rectangular residue calculus (`rectBoundaryIntegral_analytic_regulator`)**: proves
   the rectangular simple-pole residue theorem directly from Mathlib's Cauchy–Goursat
   theorem `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` and
   exact log-antiderivative evaluation of `∮_{∂R} (z - p)⁻¹ dz = 2 π i`.
3. **Gaussian kernel (Eqs. C7–C14)**: defines `h₂(z)` (C7), `w_k^{(G)}` (C8), `J(z)` (C9),
   proves the exact rectangular contour identity (C10), horizontal-edge and auxiliary-pole
   bounds `e^{c - c² g²}` and `e^{2c - b}` (C11–C13), total weight `≤ e^c (1 + e^{-2πa})`
   (C14), real-tail bound `≤ 2 e^c exp(-(K/a)² / (4 g²))`, and the printed `(g², a, K)`
   choice achieving operator error `≤ δ` with `K / a = O_c(log(1/δ))`.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 600000

open Complex Set Metric Filter MeasureTheory
open Qatlib.Foundations.CbmdAnalysis.Core.CBMD
open scoped Topology BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace Qatlib.Papers.Cbmd26.Results
namespace CBMD

/-! ## Part 1: Cauchy kernel (Appendix C.1, Eqs. C1–C2) -/

/-- Source Eq. (C1): Cauchy lattice weight `(1 - e^{-2πa}) / (a π (1 + (k/a)²))`. -/
noncomputable def cauchyWeight (a : ℝ) (k : ℤ) : ℝ :=
  (1 - Real.exp (-2 * Real.pi * a)) / (a * Real.pi * (1 + ((k : ℝ) / a) ^ 2))

/-- For `a > 0`, `auxWeight {i} a k` equals `cauchyWeight a k`. -/
lemma cauchy_auxWeight_eq {a : ℝ} (ha : 0 < a) (k : ℤ) :
    auxWeight ({Complex.I} : Finset ℂ) a k = (cauchyWeight a k : ℂ) := by
  unfold auxWeight auxRegulator cauchyWeight
  simp only [Finset.prod_singleton]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hden : (1 : ℂ) + (((k : ℝ) / a : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + ((k : ℝ) / a) ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hmul : ((((k : ℝ) / a : ℝ) : ℂ) + Complex.I) * ((((k : ℝ) / a : ℝ) : ℂ) - Complex.I) =
      1 + (((k : ℝ) / a : ℝ) : ℂ) ^ 2 := by
    ring_nf; rw [Complex.I_sq]; ring
  have h1 : -Complex.I - Complex.I = -(2 * Complex.I) := by ring
  rw [h1]
  push_cast
  field_simp [hpi, haC, Complex.I_ne_zero, hden]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Source Appendix C.1, Eq. (C1) (Banach-space form)**:
Specializing Lemma 2 to `m = 1, p₁ = i` yields the exact Cauchy lattice identity
`U(-i) = ∑_{k ∈ ℤ} cauchyWeight a k • U(k/a) - e^{-2πa} • U(i)`. -/
theorem cauchy_kernel_identity_C1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a ρ : ℝ} (ha : 0 < a) (hρ : ρ ≤ 2 * Real.pi * a)
    (U : ℂ → E) (hUanalytic : Differentiable ℂ U)
    (hU : ∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ)) :
    Summable (fun k : ℤ => ‖(cauchyWeight a k : ℂ) • U (((k : ℝ) / a : ℝ) : ℂ)‖) ∧
    U (-Complex.I) =
      (∑' k : ℤ, (cauchyWeight a k : ℂ) • U (((k : ℝ) / a : ℝ) : ℂ)) -
        ((Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I := by
  have hsne : ({Complex.I} : Finset ℂ).Nonempty := Finset.singleton_nonempty Complex.I
  have hsT : -Complex.I ∉ ({Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_singleton]
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  have hsLat : ∀ p ∈ ({Complex.I} : Finset ℂ), ∀ k : ℤ, p ≠ (((k : ℝ) / a : ℝ) : ℂ) := by
    intro p hp k hEq
    rw [Finset.mem_singleton.mp hp] at hEq
    have hi := congrArg Complex.im hEq
    norm_num at hi
  have hreal : ∀ x : ℝ, ‖U (x : ℂ)‖ ≤ 1 := fun x => by
    simpa using hU (x : ℂ)
  have hsum := auxWeight_smul_norm_summable {Complex.I} hsne ha U hreal
  have hsum' : Summable (fun k : ℤ => ‖(cauchyWeight a k : ℂ) • U (((k : ℝ) / a : ℝ) : ℂ)‖) := by
    refine hsum.congr fun k => ?_
    rw [cauchy_auxWeight_eq ha k]
  have hid := aux_kernel_series_identity_paper {Complex.I} hsne hsT ha hsLat hρ U hUanalytic hU
  have haux_coef :
      (((Real.exp (-2 * Real.pi * a) - 1 : ℝ) : ℂ) /
        ((Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * Complex.I) - 1) *
          auxDeletedPoleProduct {Complex.I} Complex.I)) =
      -((Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) := by
    have hdel : auxDeletedPoleProduct {Complex.I} Complex.I = 1 := by
      simp [auxDeletedPoleProduct]
    have hexpI : -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * Complex.I =
        ((2 * Real.pi * a : ℝ) : ℂ) := by
      push_cast
      calc -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * Complex.I
          = -2 * (Real.pi : ℂ) * (a : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -2 * (Real.pi : ℂ) * (a : ℂ) * (-1) := by rw [Complex.I_mul_I]
        _ = 2 * (Real.pi : ℂ) * (a : ℂ) := by ring
    rw [hdel, mul_one, hexpI, ← Complex.ofReal_exp]
    have hden_pos : 0 < Real.exp (2 * Real.pi * a) - 1 := by
      have : 1 < Real.exp (2 * Real.pi * a) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hden_ne : ((Real.exp (2 * Real.pi * a) - 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hnum : Real.exp (-2 * Real.pi * a) - 1 =
        -Real.exp (-2 * Real.pi * a) * (Real.exp (2 * Real.pi * a) - 1) := by
      have hprod : Real.exp (-2 * Real.pi * a) * Real.exp (2 * Real.pi * a) = 1 := by
        rw [← Real.exp_add, show -2 * Real.pi * a + 2 * Real.pi * a = 0 by ring, Real.exp_zero]
      linarith
    rw [show ((Real.exp (-2 * Real.pi * a) - 1 : ℝ) : ℂ) /
          (((Real.exp (2 * Real.pi * a) : ℝ) : ℂ) - 1) =
        (((Real.exp (-2 * Real.pi * a) - 1) / (Real.exp (2 * Real.pi * a) - 1) : ℝ) : ℂ) by
      push_cast; rfl, ← Complex.ofReal_neg]
    congr 1
    rw [hnum, mul_div_cancel_right₀ _ hden_pos.ne']
  simp only [Finset.sum_singleton, auxSample, cauchy_auxWeight_eq ha, haux_coef, neg_smul] at hid
  refine ⟨hsum', ?_⟩
  have h1 : U (-Complex.I) -
      (∑' k : ℤ, (cauchyWeight a k : ℂ) • U (((k : ℝ) / a : ℝ) : ℂ)) +
      ((Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I = 0 := by
    simpa [sub_neg_eq_add] using hid
  exact eq_sub_of_add_eq (sub_eq_zero.mp (by rw [← h1]; abel))

/-- Exact total real weight of the Cauchy kernel: setting `H = L = 0` (`U ≡ 1`) in Eq. (C1)
yields `∑_{k ∈ ℤ} cauchyWeight a k = 1 + e^{-2πa}`. -/
theorem cauchy_total_weight_eq {a : ℝ} (ha : 0 < a) :
    Summable (cauchyWeight a) ∧
    (∑' k : ℤ, cauchyWeight a k) = 1 + Real.exp (-2 * Real.pi * a) := by
  have hC1 := cauchy_kernel_identity_C1 (E := ℂ) ha (by positivity : (0 : ℝ) ≤ 2 * Real.pi * a)
    (fun _ => (1 : ℂ)) (differentiable_const 1) (fun _ => by simp)
  have hpos : ∀ k : ℤ, 0 < cauchyWeight a k := fun k => by
    unfold cauchyWeight
    have h1 : Real.exp (-2 * Real.pi * a) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    positivity
  have hsum : Summable (cauchyWeight a) := by
    refine hC1.1.congr fun k => ?_
    simp [abs_of_pos (hpos k)]
  have hEq := congrArg Complex.re hC1.2
  simp only [smul_eq_mul, mul_one, Complex.one_re, Complex.sub_re, Complex.ofReal_re] at hEq
  have hre_tsum : (∑' k : ℤ, (cauchyWeight a k : ℂ)).re = ∑' k : ℤ, cauchyWeight a k := by
    rw [← Complex.ofReal_tsum]; exact Complex.ofReal_re _
  rw [hre_tsum] at hEq
  exact ⟨hsum, by linarith⟩

/-- Telescoping bound `∑_{m=0}^∞ 1 / (K + 1 + m)² ≤ 1 / K` for `K ≥ 1`. -/
lemma tsum_inv_sq_tail_le (K : ℕ) (hK : 1 ≤ K) :
    (∑' m : ℕ, (1 : ℝ) / ((K + 1 + m : ℕ) : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  have hterm : ∀ m : ℕ,
      (1 : ℝ) / ((K + 1 + m : ℕ) : ℝ) ^ 2 ≤
        1 / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ) := by
    intro m
    have hkm : (0 : ℝ) < ((K + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + m)
    have hkm1 : (0 : ℝ) < ((K + m + 1 : ℕ) : ℝ) := by positivity
    have hsub : 1 / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ) =
        1 / (((K + m : ℕ) : ℝ) * ((K + m + 1 : ℕ) : ℝ)) := by
      field_simp [hkm.ne', hkm1.ne']
      push_cast; ring
    rw [hsub, show K + 1 + m = K + m + 1 by omega]
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos hkm hkm1)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K + m ≤ K + m + 1)) hkm1.le
  have hsum_sq : Summable (fun m : ℕ => (1 : ℝ) / ((K + 1 + m : ℕ) : ℝ) ^ 2) := by
    have h0 := Real.summable_one_div_nat_pow.mpr (by omega : 1 < (2 : ℕ))
    have hsh := (summable_nat_add_iff (K + 1)).mpr h0
    refine hsh.congr fun m => by rw [add_comm]
  have htele_partial : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, ((1 : ℝ) / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ)) =
        1 / (K : ℝ) - 1 / ((K + N : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have : K + (n + 1) = K + n + 1 := by omega
      rw [this]; ring
  have htele_lim : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N,
      ((1 : ℝ) / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ))) atTop (𝓝 (1 / (K : ℝ))) := by
    simp_rw [htele_partial]
    have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / ((K + N : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((K + N : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)).congr fun N => by
          simp [add_comm]
      exact tendsto_const_nhds.div_atTop h1
    simpa using tendsto_const_nhds.sub hzero
  have hsum_tele : HasSum (fun m : ℕ => (1 : ℝ) / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ))
      (1 / (K : ℝ)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun m => le_trans (by positivity) (hterm m)) (1 / (K : ℝ))).mpr htele_lim
  exact (hsum_sq.tsum_le_tsum hterm hsum_tele.summable).trans_eq hsum_tele.tsum_eq

/-- **Source Appendix C.1, Eq. (C2) & parameter choice**:
For `V_K = ∑_{|k| ≤ K} cauchyWeight a k • U(k/a)`:
1. For any `a > 0`, `ρ ≤ 2 π a`, `K ≥ 1`:
   `‖U(-i) - V_K‖ ≤ e^{ρ - 2πa} + 2 a / (π K)` (Eq. C2);
2. For any `ρ ≥ 0` and `0 < δ ≤ 1/2`, choosing
   `a = max 1 ((ρ + log(2/δ)) / (2 π))` and `K = ⌈4 a / (π δ)⌉₊`,
   each term is at most `δ / 2`, so `‖U(-i) - V_K‖ ≤ δ`, the total real weight is
   `1 + e^{-2πa}`, and `K / a ≤ (4 / π + 1) / δ = O(1 / δ)`. -/
theorem cauchy_kernel_truncation_C2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a ρ : ℝ} (ha : 0 < a) (hρ : ρ ≤ 2 * Real.pi * a)
    (U : ℂ → E) (hUanalytic : Differentiable ℂ U)
    (hU : ∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ)) (K : ℕ) (hK : 1 ≤ K) :
    let VK := ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
      (cauchyWeight a k : ℂ) • U (((k : ℝ) / a : ℝ) : ℂ)
    ‖U (-Complex.I) - VK‖ ≤ Real.exp (ρ - 2 * Real.pi * a) + 2 * a / (Real.pi * (K : ℝ)) := by
  intro VK
  have hC1 := cauchy_kernel_identity_C1 ha hρ U hUanalytic hU
  have hsum_term : Summable (fun k : ℤ => (cauchyWeight a k : ℂ) • U (((k : ℝ) / a : ℝ) : ℂ)) :=
    hC1.1.of_norm
  have hpos : ∀ k : ℤ, 0 < cauchyWeight a k := fun k => by
    unfold cauchyWeight
    have h1 : Real.exp (-2 * Real.pi * a) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    positivity
  have hreal : ∀ x : ℝ, ‖U (x : ℂ)‖ ≤ 1 := fun x => by simpa using hU (x : ℂ)
  have hpole : ‖((Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I‖ ≤
      Real.exp (ρ - 2 * Real.pi * a) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hUI : ‖U Complex.I‖ ≤ Real.exp ρ := by simpa using hU Complex.I
    calc Real.exp (-2 * Real.pi * a) * ‖U Complex.I‖
        ≤ Real.exp (-2 * Real.pi * a) * Real.exp ρ :=
          mul_le_mul_of_nonneg_left hUI (Real.exp_pos _).le
      _ = Real.exp (ρ - 2 * Real.pi * a) := by rw [← Real.exp_add]; congr 1; ring
  have htail_bound :
      ‖(∑' k : ℤ, (cauchyWeight a k : ℂ) • U (((k : ℝ) / a : ℝ) : ℂ)) - VK‖ ≤
        2 * a / (Real.pi * (K : ℝ)) := by
    let f : ℤ → E := fun k => (cauchyWeight a k : ℂ) • U (((k : ℝ) / a : ℝ) : ℂ)
    have hsplit : (∑' k : ℤ, f k) - VK =
        ∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : E) else f k := by
      have h1 : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) K then f k else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) K) fun k hk => by simp [hk]
      have hsum_eq : (∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then f k else 0) = VK := by
        rw [tsum_eq_sum (s := Finset.Icc (-(K : ℤ)) K) (fun k hk => by simp [hk])]
        exact Finset.sum_congr rfl fun k hk => by simp [hk, f]
      rw [← hsum_eq, ← hsum_term.tsum_sub h1]
      refine tsum_congr fun k => ?_
      by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
      · simp only [hk, ↓reduceIte, f, sub_self]
      · simp only [hk, ↓reduceIte, sub_zero, f]
    rw [hsplit]
    have hnorm_sum : Summable (fun k : ℤ => ‖if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : E) else f k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by
          by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
          · simp only [hk, ↓reduceIte, norm_zero, norm_nonneg]
          · simp only [hk, ↓reduceIte, f]; exact le_rfl) hC1.1
    have hnorm_le : ‖∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : E) else f k‖ ≤
        ∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : ℝ) else cauchyWeight a k := by
      have hcw_sum : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : ℝ) else cauchyWeight a k) :=
        Summable.of_nonneg_of_le
          (fun k => by
            by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
            · simp [hk]
            · simp [hk, (hpos k).le])
          (fun k => by
            by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
            · simp [hk, (hpos k).le]
            · simp [hk])
          (cauchy_total_weight_eq ha).1
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum (fun k => ?_) hcw_sum)
      by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
      · simp [hk]
      · simp only [hk, ↓reduceIte, f]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos k)]
        exact (mul_le_mul_of_nonneg_left (hreal _) (hpos k).le).trans_eq (mul_one _)
    refine hnorm_le.trans ?_
    have hcw_le : ∀ k : ℤ, k ≠ 0 → cauchyWeight a k ≤ a / (Real.pi * (k : ℝ) ^ 2) := by
      intro k hk
      unfold cauchyWeight
      have hnum_le : 1 - Real.exp (-2 * Real.pi * a) ≤ 1 := by linarith [Real.exp_pos (-2 * Real.pi * a)]
      have hden_ge : a * Real.pi * (((k : ℝ) / a) ^ 2) ≤ a * Real.pi * (1 + ((k : ℝ) / a) ^ 2) := by
        have : 0 ≤ a * Real.pi := by positivity
        nlinarith
      have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpos1 : 0 < a * Real.pi * (((k : ℝ) / a) ^ 2) := by positivity
      calc (1 - Real.exp (-2 * Real.pi * a)) / (a * Real.pi * (1 + ((k : ℝ) / a) ^ 2))
          ≤ 1 / (a * Real.pi * (((k : ℝ) / a) ^ 2)) :=
            div_le_div₀ zero_le_one hnum_le hpos1 hden_ge
        _ = a / (Real.pi * (k : ℝ) ^ 2) := by field_simp [ha.ne', Real.pi_ne_zero, hkr]
    have hsplit_int :
        (∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : ℝ) else cauchyWeight a k) =
        (∑' m : ℕ, cauchyWeight a ((K + 1 + m : ℕ) : ℤ)) +
        (∑' m : ℕ, cauchyWeight a (-((K + 1 + m : ℕ) : ℤ))) := by
      let g : ℤ → ℝ := fun k => if k ∈ Finset.Icc (-(K : ℤ)) K then 0 else cauchyWeight a k
      have hg_sum : Summable g :=
        Summable.of_nonneg_of_le
          (fun k => by
            dsimp [g]
            by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
            · simp [hk]
            · simp [hk, (hpos k).le])
          (fun k => by
            dsimp [g]
            by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
            · simp [hk, (hpos k).le]
            · simp [hk])
          (cauchy_total_weight_eq ha).1
      rw [tsum_int_eq_zero_add_tsum_pnat hg_sum]
      have h0 : g 0 = 0 := by simp [g]
      rw [h0, zero_add]
      have hpos_sum : Summable (fun n : ℕ => g ((n + 1 : ℕ) : ℤ)) :=
        hg_sum.comp_injective (fun a b h => by omega)
      have hneg_sum : Summable (fun n : ℕ => g (-((n + 1 : ℕ) : ℤ))) :=
        hg_sum.comp_injective (fun a b h => by omega)
      have hpos_part : (∑' n : ℕ+, g n) = ∑' m : ℕ, cauchyWeight a ((K + 1 + m : ℕ) : ℤ) := by
        have h1 : (∑' n : ℕ+, g n) = ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) := by
          rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun n : ℕ+ => g n)]
          refine tsum_congr fun n => ?_
          simp [Equiv.pnatEquivNat]
        rw [h1, ← hpos_sum.sum_add_tsum_nat_add K]
        have hzero_head : ∑ n ∈ Finset.range K, g ((n + 1 : ℕ) : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hlt : n < K := Finset.mem_range.mp hn
          have hmem : ((n + 1 : ℕ) : ℤ) ∈ Finset.Icc (-(K : ℤ)) K :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          simp only [g, hmem, ↓reduceIte]
        rw [hzero_head, zero_add]
        refine tsum_congr fun m => ?_
        have hnot : ((m + K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) K := by
          rw [Finset.mem_Icc]; omega
        simp only [g, hnot, ↓reduceIte]
        congr 1; omega
      have hneg_part : (∑' n : ℕ+, g (-n)) = ∑' m : ℕ, cauchyWeight a (-((K + 1 + m : ℕ) : ℤ)) := by
        have h1 : (∑' n : ℕ+, g (-n)) = ∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ)) := by
          rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun n : ℕ+ => g (-n))]
          refine tsum_congr fun n => ?_
          simp [Equiv.pnatEquivNat]
        rw [h1, ← hneg_sum.sum_add_tsum_nat_add K]
        have hzero_head : ∑ n ∈ Finset.range K, g (-((n + 1 : ℕ) : ℤ)) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hlt : n < K := Finset.mem_range.mp hn
          have hmem : -((n + 1 : ℕ) : ℤ) ∈ Finset.Icc (-(K : ℤ)) K :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          simp only [g, hmem, ↓reduceIte]
        rw [hzero_head, zero_add]
        refine tsum_congr fun m => ?_
        have hnot : -((m + K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) K := by
          rw [Finset.mem_Icc]; omega
        simp only [g, hnot, ↓reduceIte]
        congr 2; omega
      rw [hpos_part, hneg_part]
    rw [hsplit_int]
    have hsym : ∀ m : ℕ, cauchyWeight a (-((K + 1 + m : ℕ) : ℤ)) =
        cauchyWeight a ((K + 1 + m : ℕ) : ℤ) := fun m => by
      unfold cauchyWeight
      rw [Int.cast_neg, neg_div, neg_sq]
    simp_rw [hsym]
    have hsum_pos : Summable (fun m : ℕ => cauchyWeight a ((K + 1 + m : ℕ) : ℤ)) :=
      (cauchy_total_weight_eq ha).1.comp_injective (fun x y h => by omega)
    have hsum_bound : Summable (fun m : ℕ => (a / Real.pi) * (1 / ((K + 1 + m : ℕ) : ℝ) ^ 2)) := by
      have h0 := Real.summable_one_div_nat_pow.mpr (by omega : 1 < (2 : ℕ))
      exact (((summable_nat_add_iff (K + 1)).mpr h0).congr fun m => by rw [add_comm]).mul_left _
    have hone_side : (∑' m : ℕ, cauchyWeight a ((K + 1 + m : ℕ) : ℤ)) ≤ a / (Real.pi * (K : ℝ)) := by
      have hle : ∀ m : ℕ, cauchyWeight a ((K + 1 + m : ℕ) : ℤ) ≤
          (a / Real.pi) * (1 / ((K + 1 + m : ℕ) : ℝ) ^ 2) := fun m => by
        have h1 := hcw_le ((K + 1 + m : ℕ) : ℤ) (by omega)
        have hcast : (((K + 1 + m : ℕ) : ℤ) : ℝ) = ((K + 1 + m : ℕ) : ℝ) := by norm_cast
        rw [hcast] at h1
        exact h1.trans_eq (by ring)
      calc ∑' m : ℕ, cauchyWeight a ((K + 1 + m : ℕ) : ℤ)
          ≤ ∑' m : ℕ, (a / Real.pi) * (1 / ((K + 1 + m : ℕ) : ℝ) ^ 2) :=
            hsum_pos.tsum_le_tsum hle hsum_bound
        _ = (a / Real.pi) * ∑' m : ℕ, 1 / ((K + 1 + m : ℕ) : ℝ) ^ 2 := tsum_mul_left
        _ ≤ (a / Real.pi) * (1 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (tsum_inv_sq_tail_le K hK) (by positivity)
        _ = a / (Real.pi * (K : ℝ)) := by ring
    linarith [show 2 * (a / (Real.pi * (K : ℝ))) = 2 * a / (Real.pi * (K : ℝ)) by ring]
  rw [hC1.2]
  have hrearr : ((∑' k : ℤ, (cauchyWeight a k : ℂ) • U (((k : ℝ) / a : ℝ) : ℂ)) -
      ((Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I) - VK =
      ((∑' k : ℤ, (cauchyWeight a k : ℂ) • U (((k : ℝ) / a : ℝ) : ℂ)) - VK) -
        ((Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I := by abel
  rw [hrearr]
  exact (norm_sub_le _ _).trans (by linarith [htail_bound, hpole])

/-- **Source Appendix C.1 parameter choice**: choosing `a = max 1 ((ρ + log(2/δ)) / (2π))`
and `K = ⌈4 a / (π δ)⌉₊` for `0 < δ ≤ 1/2`, `ρ ≥ 0` achieves `‖U(-i) - V_K‖ ≤ δ` with
`K / a ≤ (4 / π + 1) / δ = O(1 / δ)`. -/
theorem cauchy_kernel_parameter_choice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ρ δ : ℝ} (_hρ : 0 ≤ ρ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (U : ℂ → E) (hUanalytic : Differentiable ℂ U)
    (hU : ∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ)) :
    let a := max (1 : ℝ) ((ρ + Real.log (2 / δ)) / (2 * Real.pi))
    let K := ⌈4 * a / (Real.pi * δ)⌉₊
    let VK := ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
      (cauchyWeight a k : ℂ) • U (((k : ℝ) / a : ℝ) : ℂ)
    1 ≤ a ∧ 1 ≤ K ∧
    Real.exp (ρ - 2 * Real.pi * a) ≤ δ / 2 ∧
    2 * a / (Real.pi * (K : ℝ)) ≤ δ / 2 ∧
    ‖U (-Complex.I) - VK‖ ≤ δ ∧
    (K : ℝ) / a ≤ (4 / Real.pi + 1) / δ := by
  intro a K VK
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ]; linarith)
  have ha_ge : (ρ + Real.log (2 / δ)) / (2 * Real.pi) ≤ a := le_max_right _ _
  have h2pia : ρ + Real.log (2 / δ) ≤ 2 * Real.pi * a := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp ha_ge; linarith
  have hρ_le : ρ ≤ 2 * Real.pi * a := by linarith
  have hexp_le : Real.exp (ρ - 2 * Real.pi * a) ≤ δ / 2 := by
    calc Real.exp (ρ - 2 * Real.pi * a)
        ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
      _ = (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := by field_simp
  have hK_pos : 1 ≤ K := Nat.ceil_pos.mpr (by positivity)
  have hK_ge : 4 * a / (Real.pi * δ) ≤ (K : ℝ) := Nat.le_ceil _
  have htail_le : 2 * a / (Real.pi * (K : ℝ)) ≤ δ / 2 := by
    have hK_rpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 := (div_le_iff₀ (by positivity : 0 < Real.pi * δ)).mp hK_ge
    nlinarith [Real.pi_pos]
  have herr := cauchy_kernel_truncation_C2 ha_pos hρ_le U hUanalytic hU K hK_pos
  have hK_lt : (K : ℝ) < 4 * a / (Real.pi * δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKa : (K : ℝ) / a ≤ (4 / Real.pi + 1) / δ := by
    rw [div_le_iff₀ ha_pos]
    have h1 : 4 * a / (Real.pi * δ) = (4 / Real.pi / δ) * a := by ring
    have h2 : (1 : ℝ) ≤ (1 / δ) * a := by
      have : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr (by linarith)
      nlinarith
    linarith [show (4 / Real.pi + 1) / δ * a = (4 / Real.pi / δ) * a + (1 / δ) * a by ring]
  exact ⟨ha1, hK_pos, hexp_le, htail_le, herr.trans (by linarith), hKa⟩

/-! ## Part 2: Rectangular Cauchy residue calculus for simple poles -/

/-- Counterclockwise contour integral of `f` around the rectangle `[a₁, a₂] × [b₁, b₂]`,
matching `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
noncomputable def rectBoundaryIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (a₁ a₂ b₁ b₂ : ℝ) : E :=
  (∫ x : ℝ in a₁..a₂, f (x + b₁ * Complex.I)) -
  (∫ x : ℝ in a₁..a₂, f (x + b₂ * Complex.I)) +
  Complex.I • (∫ y : ℝ in b₁..b₂, f (a₂ + y * Complex.I)) -
  Complex.I • (∫ y : ℝ in b₁..b₂, f (a₁ + y * Complex.I))

lemma rectBoundaryIntegral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → ℂ) (v : E) (a₁ a₂ b₁ b₂ : ℝ) :
    rectBoundaryIntegral (fun z => f z • v) a₁ a₂ b₁ b₂ =
      rectBoundaryIntegral f a₁ a₂ b₁ b₂ • v := by
  unfold rectBoundaryIntegral
  simp only [intervalIntegral.integral_smul_const, smul_assoc, sub_smul, add_smul]

/-- Exact contour integral `∮_{∂R} (z - p)⁻¹ dz = 2 π i` for any `p` strictly inside the
rectangle `(a₁, a₂) × (b₁, b₂)`, proved directly by FTC with `Complex.log`. -/
theorem rectBoundaryIntegral_inv_sub (a₁ a₂ b₁ b₂ : ℝ) (p : ℂ)
    (ha₁ : a₁ < p.re) (ha₂ : p.re < a₂) (hb₁ : b₁ < p.im) (hb₂ : p.im < b₂) :
    rectBoundaryIntegral (fun z => (z - p)⁻¹) a₁ a₂ b₁ b₂ = 2 * (Real.pi : ℂ) * Complex.I := by
  have hlog_comp : ∀ (g : ℝ → ℂ) (g' : ℂ) (t : ℝ),
      HasDerivAt g g' t → g t ∈ Complex.slitPlane →
      HasDerivAt (fun s : ℝ => Complex.log (g s)) (g' * (g t)⁻¹) t := fun g g' t hg hslit => by
    simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul] using
      ((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hg
  have hbot : (∫ x : ℝ in a₁..a₂, ((x : ℂ) + b₁ * Complex.I - p)⁻¹) =
      Complex.log ((a₂ : ℂ) + b₁ * Complex.I - p) - Complex.log ((a₁ : ℂ) + b₁ * Complex.I - p) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Complex.log ((x : ℂ) + b₁ * Complex.I - p)) ?_ ?_
    · intro x _
      have hslit : ((x : ℂ) + b₁ * Complex.I - p) ∈ Complex.slitPlane := Or.inr (by simp; linarith)
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + b₁ * Complex.I - p) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (b₁ * Complex.I - p)
      simpa using hlog_comp _ 1 x h1 hslit
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun x _ h0 => ?_)
      have hi := congrArg Complex.im h0; simp at hi; linarith
  have htop : (∫ x : ℝ in a₁..a₂, ((x : ℂ) + b₂ * Complex.I - p)⁻¹) =
      Complex.log ((a₂ : ℂ) + b₂ * Complex.I - p) - Complex.log ((a₁ : ℂ) + b₂ * Complex.I - p) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Complex.log ((x : ℂ) + b₂ * Complex.I - p)) ?_ ?_
    · intro x _
      have hslit : ((x : ℂ) + b₂ * Complex.I - p) ∈ Complex.slitPlane := Or.inr (by simp; linarith)
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + b₂ * Complex.I - p) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (b₂ * Complex.I - p)
      simpa using hlog_comp _ 1 x h1 hslit
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun x _ h0 => ?_)
      have hi := congrArg Complex.im h0; simp at hi; linarith
  have hright : Complex.I * (∫ y : ℝ in b₁..b₂, ((a₂ : ℂ) + y * Complex.I - p)⁻¹) =
      Complex.log ((a₂ : ℂ) + b₂ * Complex.I - p) - Complex.log ((a₂ : ℂ) + b₁ * Complex.I - p) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((a₂ : ℂ) + y * Complex.I - p)) ?_ ?_
    · intro y _
      have hslit : ((a₂ : ℂ) + y * Complex.I - p) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
      have h1 : HasDerivAt (fun t : ℝ => (a₂ : ℂ) + (t : ℂ) * Complex.I - p) Complex.I y := by
        have h0 := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
        simpa using (h0.const_add (a₂ : ℂ)).sub_const p
      exact hlog_comp _ Complex.I y h1 hslit
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
        (ContinuousOn.inv₀ (by fun_prop) fun y _ h0 => ?_))
      have hr := congrArg Complex.re h0; simp at hr; linarith
  have hleft : Complex.I * (∫ y : ℝ in b₁..b₂, ((a₁ : ℂ) + y * Complex.I - p)⁻¹) =
      Complex.log (-((a₁ : ℂ) + b₂ * Complex.I - p)) - Complex.log (-((a₁ : ℂ) + b₁ * Complex.I - p)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log (-((a₁ : ℂ) + y * Complex.I - p))) ?_ ?_
    · intro y _
      have hslit : -((a₁ : ℂ) + y * Complex.I - p) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
      have h1 : HasDerivAt (fun t : ℝ => -((a₁ : ℂ) + (t : ℂ) * Complex.I - p)) (-Complex.I) y := by
        have h0 := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (a₁ : ℂ) |>.sub_const p |>.neg
        simpa [Pi.neg_def] using h0
      have hc := hlog_comp _ (-Complex.I) y h1 hslit
      convert hc using 1
      rw [inv_neg, mul_neg, neg_mul, neg_neg]
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
        (ContinuousOn.inv₀ (by fun_prop) fun y _ h0 => ?_))
      have hr := congrArg Complex.re h0; simp at hr; linarith
  unfold rectBoundaryIntegral
  simp only [smul_eq_mul]
  rw [hbot, htop, hright, hleft]
  set u : ℂ := (a₁ : ℂ) + b₂ * Complex.I - p
  set v : ℂ := (a₁ : ℂ) + b₁ * Complex.I - p
  have hu_im : 0 < u.im := by simp [u]; linarith
  have hv_im : v.im < 0 := by simp [v]; linarith
  have hlog_u : Complex.log u - Complex.log (-u) = (Real.pi : ℂ) * Complex.I := by
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu_im]
    push_cast; ring
  have hlog_v : Complex.log (-v) - Complex.log v = (Real.pi : ℂ) * Complex.I := by
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hv_im]
    push_cast; ring
  calc (Complex.log ((a₂ : ℂ) + b₁ * Complex.I - p) - Complex.log v) -
        (Complex.log ((a₂ : ℂ) + b₂ * Complex.I - p) - Complex.log u) +
        (Complex.log ((a₂ : ℂ) + b₂ * Complex.I - p) - Complex.log ((a₂ : ℂ) + b₁ * Complex.I - p)) -
        (Complex.log (-u) - Complex.log (-v))
      = (Complex.log u - Complex.log (-u)) + (Complex.log (-v) - Complex.log v) := by ring
    _ = (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by rw [hlog_u, hlog_v]
    _ = 2 * (Real.pi : ℂ) * Complex.I := by ring

private lemma continuousAt_finset_sum' {ι α E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → α → E) (x : α) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Rectangular simple-pole residue theorem**:
Let `R = [a₁, a₂] × [b₁, b₂]` (`a₁ < a₂`, `b₁ < b₂`) lie inside an open set `U ⊆ ℂ` on which
`F : ℂ → E` and `h : ℂ → ℂ` are holomorphic, such that the zeros of `h` on `R` are precisely
a finite set `S` contained in the open interior `(a₁, a₂) × (b₁, b₂)`, all simple
(`deriv h p ≠ 0`). Then
`rectBoundaryIntegral (fun z => (h z)⁻¹ • F z) a₁ a₂ b₁ b₂ = (2 π i) • ∑ p ∈ S, (deriv h p)⁻¹ • F p`. -/
theorem rectBoundaryIntegral_analytic_regulator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁ < a₂) (hb : b₁ < b₂)
    (U : Set ℂ) (hU : IsOpen U) (hRU : (Icc a₁ a₂ ×ℂ Icc b₁ b₂) ⊆ U)
    (F : ℂ → E) (h : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F U) (hh : DifferentiableOn ℂ h U)
    (S : Finset ℂ)
    (hinside : ∀ p ∈ S, a₁ < p.re ∧ p.re < a₂ ∧ b₁ < p.im ∧ p.im < b₂)
    (hzeros : ∀ z ∈ (Icc a₁ a₂ ×ℂ Icc b₁ b₂), h z = 0 ↔ z ∈ S)
    (hsimple : ∀ p ∈ S, deriv h p ≠ 0) :
    rectBoundaryIntegral (fun z => (h z)⁻¹ • F z) a₁ a₂ b₁ b₂ =
      (2 * (Real.pi : ℂ) * Complex.I) • ∑ p ∈ S, (deriv h p)⁻¹ • F p := by
  classical
  let r : ℂ → E := fun p => (deriv h p)⁻¹ • F p
  let limAt : ℂ → E := fun p =>
    (deriv h p)⁻¹ • deriv F p -
      ((deriv h p) ^ 2)⁻¹ • deriv (dslope h p) p • F p -
      ∑ q ∈ S.erase p, (p - q)⁻¹ • r q
  let g : ℂ → E := fun z =>
    if z ∈ S then limAt z else (h z)⁻¹ • F z - ∑ p ∈ S, (z - p)⁻¹ • r p
  have hrect_eq : Set.uIcc ((a₁ : ℂ) + b₁ * Complex.I).re ((a₂ : ℂ) + b₂ * Complex.I).re ×ℂ
      Set.uIcc ((a₁ : ℂ) + b₁ * Complex.I).im ((a₂ : ℂ) + b₂ * Complex.I).im =
      Icc a₁ a₂ ×ℂ Icc b₁ b₂ := by
    simp [uIcc_of_le ha.le, uIcc_of_le hb.le]
  have hopen_eq : Ioo (min ((a₁ : ℂ) + b₁ * Complex.I).re ((a₂ : ℂ) + b₂ * Complex.I).re)
        (max ((a₁ : ℂ) + b₁ * Complex.I).re ((a₂ : ℂ) + b₂ * Complex.I).re) ×ℂ
      Ioo (min ((a₁ : ℂ) + b₁ * Complex.I).im ((a₂ : ℂ) + b₂ * Complex.I).im)
        (max ((a₁ : ℂ) + b₁ * Complex.I).im ((a₂ : ℂ) + b₂ * Complex.I).im) =
      Ioo a₁ a₂ ×ℂ Ioo b₁ b₂ := by
    simp [min_eq_left ha.le, max_eq_right ha.le, min_eq_left hb.le, max_eq_right hb.le]
  have hp_mem_U : ∀ p ∈ S, p ∈ U := fun p hp =>
    hRU ⟨⟨(hinside p hp).1.le, (hinside p hp).2.1.le⟩, ⟨(hinside p hp).2.2.1.le, (hinside p hp).2.2.2.le⟩⟩
  have hg_cont_at : ∀ z ∈ (Icc a₁ a₂ ×ℂ Icc b₁ b₂), ContinuousWithinAt g (Icc a₁ a₂ ×ℂ Icc b₁ b₂) z := by
    intro z hz
    by_cases hzS : z ∈ S
    · have hzU : z ∈ U := hp_mem_U z hzS
      have hU_nhds : U ∈ 𝓝 z := hU.mem_nhds hzU
      have hhz : h z = 0 := (hzeros z hz).mpr hzS
      have hdF_cont : ContinuousAt (dslope F z) z :=
        (Complex.differentiableOn_dslope hU_nhds |>.mpr hF |>.continuousOn).continuousAt hU_nhds
      have hdh_diff : DifferentiableOn ℂ (dslope h z) U :=
        (Complex.differentiableOn_dslope hU_nhds).mpr hh
      have hdh_cont : ContinuousAt (dslope h z) z := hdh_diff.continuousOn.continuousAt hU_nhds
      have hddh_cont : ContinuousAt (dslope (dslope h z) z) z :=
        ((Complex.differentiableOn_dslope hU_nhds).mpr hdh_diff).continuousOn.continuousAt hU_nhds
      have hdh_val : dslope h z z = deriv h z := dslope_same h z
      have hdh_ne : dslope h z z ≠ 0 := by rw [hdh_val]; exact hsimple z hzS
      -- Construct the continuous local representative of g near z
      let localG : ℂ → E := fun w =>
        (dslope h z w)⁻¹ • dslope F z w -
          (dslope h z w * deriv h z)⁻¹ • dslope (dslope h z) z w • F z -
          ∑ q ∈ S.erase z, (w - q)⁻¹ • r q
      have hloc_cont : ContinuousAt localG z := by
        have h1 : ContinuousAt (fun w => (dslope h z w)⁻¹ • dslope F z w) z :=
          (hdh_cont.inv₀ hdh_ne).smul hdF_cont
        have h2 : ContinuousAt (fun w => (dslope h z w * deriv h z)⁻¹ • dslope (dslope h z) z w • F z) z :=
          ((hdh_cont.mul continuousAt_const).inv₀ (mul_ne_zero hdh_ne (hsimple z hzS))).smul
            (hddh_cont.smul continuousAt_const)
        have h3 : ContinuousAt (fun w => ∑ q ∈ S.erase z, (w - q)⁻¹ • r q) z := by
          refine continuousAt_finset_sum' _ _ z fun q hq => ?_
          have hzq : z - q ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hq).1)
          exact ((continuousAt_id.sub continuousAt_const).inv₀ hzq).smul continuousAt_const
        exact (h1.sub h2).sub h3
      have hloc_val : localG z = g z := by
        simp only [g, hzS, ↓reduceIte, limAt, localG, dslope_same, sq]
      have heq_nhds : g =ᶠ[𝓝 z] localG := by
        have hS_avoid : ∀ q ∈ S.erase z, ∀ᶠ w in 𝓝 z, w ≠ q := fun q hq =>
          eventually_ne_nhds (Ne.symm (Finset.mem_erase.mp hq).1)
        have hS_not_mem : ∀ᶠ w in 𝓝 z, w = z ∨ w ∉ S := by
          have hall : ∀ᶠ w in 𝓝 z, ∀ q ∈ S.erase z, w ≠ q :=
            (Finset.eventually_all (S.erase z)).mpr hS_avoid
          filter_upwards [hall] with w hw
          by_cases hwz : w = z
          · exact Or.inl hwz
          · right; intro hwS
            exact hw w (Finset.mem_erase.mpr ⟨hwz, hwS⟩) rfl
        have hdh_ne_ev : ∀ᶠ w in 𝓝 z, dslope h z w ≠ 0 :=
          hdh_cont.eventually_ne hdh_ne
        filter_upwards [hS_not_mem, hdh_ne_ev] with w hw hdhw
        rcases hw with rfl | hwS
        · exact hloc_val.symm
        · have hwz : w ≠ z := fun heq => hwS (heq ▸ hzS)
          have hwz' : w - z ≠ 0 := sub_ne_zero.mpr hwz
          have hhw : h w = (w - z) * dslope h z w := by
            simpa [hhz, smul_eq_mul] using (sub_smul_dslope h z w).symm
          have hFw : F w = F z + (w - z) • dslope F z w := by
            rw [sub_smul_dslope]; abel
          have hdh_diff_w : dslope h z w - deriv h z = (w - z) * dslope (dslope h z) z w := by
            simpa [dslope_same, smul_eq_mul] using (sub_smul_dslope (dslope h z) z w).symm
          simp only [g, hwS, ↓reduceIte, localG]
          rw [← Finset.add_sum_erase S (fun p => (w - p)⁻¹ • r p) hzS, sub_add_eq_sub_sub]
          congr 1
          dsimp only [r]
          rw [hhw, hFw, mul_inv, smul_add, smul_smul, smul_smul]
          have hcancel : (w - z)⁻¹ * (dslope h z w)⁻¹ * (w - z) = (dslope h z w)⁻¹ := by
            field_simp [hwz', hdhw]
          rw [hcancel, add_comm (((w - z)⁻¹ * (dslope h z w)⁻¹) • F z), add_sub_assoc,
            sub_eq_add_neg ((dslope h z w)⁻¹ • dslope F z w)]
          congr 1
          rw [← sub_smul, smul_smul, ← neg_smul]
          congr 1
          have h1 : (dslope h z w)⁻¹ - (deriv h z)⁻¹ =
              -(dslope h z w - deriv h z) / (dslope h z w * deriv h z) := by
            field_simp [hdhw, hsimple z hzS]; ring
          calc (w - z)⁻¹ * (dslope h z w)⁻¹ - (w - z)⁻¹ * (deriv h z)⁻¹
              = (w - z)⁻¹ * ((dslope h z w)⁻¹ - (deriv h z)⁻¹) := by ring
            _ = (w - z)⁻¹ * (-(dslope h z w - deriv h z) / (dslope h z w * deriv h z)) := by rw [h1]
            _ = (w - z)⁻¹ * (-((w - z) * dslope (dslope h z) z w) / (dslope h z w * deriv h z)) := by rw [hdh_diff_w]
            _ = -((dslope h z w * deriv h z)⁻¹ * dslope (dslope h z) z w) := by
                field_simp [hwz', hdhw, hsimple z hzS]
      exact (hloc_cont.congr heq_nhds.symm).continuousWithinAt
    · have hzU : z ∈ U := hRU hz
      have hhz_ne : h z ≠ 0 := mt (hzeros z hz).mp hzS
      have hh_cont : ContinuousAt h z := (hh.continuousOn).continuousAt (hU.mem_nhds hzU)
      have hF_cont : ContinuousAt F z := (hF.continuousOn).continuousAt (hU.mem_nhds hzU)
      have hS_avoid : ∀ᶠ w in 𝓝 z, w ∉ S := by
        have hall : ∀ᶠ w in 𝓝 z, ∀ q ∈ S, w ≠ q :=
          (Finset.eventually_all S).mpr fun q hq => eventually_ne_nhds (fun heq => hzS (heq ▸ hq))
        filter_upwards [hall] with w hw hwS
        exact hw w hwS rfl
      have hloc : ContinuousAt (fun w => (h w)⁻¹ • F w - ∑ p ∈ S, (w - p)⁻¹ • r p) z := by
        refine ((hh_cont.inv₀ hhz_ne).smul hF_cont).sub (continuousAt_finset_sum' _ _ z fun p hp => ?_)
        have hzp : z - p ≠ 0 := sub_ne_zero.mpr (fun heq => hzS (heq ▸ hp))
        exact ((continuousAt_id.sub continuousAt_const).inv₀ hzp).smul continuousAt_const
      have hev : g =ᶠ[𝓝 z] (fun w => (h w)⁻¹ • F w - ∑ p ∈ S, (w - p)⁻¹ • r p) := by
        filter_upwards [hS_avoid] with w hw
        simp [g, hw]
      exact (hloc.congr hev.symm).continuousWithinAt
  have hg_diff : ∀ z ∈ (Ioo a₁ a₂ ×ℂ Ioo b₁ b₂) \ (S : Set ℂ), DifferentiableAt ℂ g z := by
    intro z ⟨hzO, hzS⟩
    have hzR : z ∈ Icc a₁ a₂ ×ℂ Icc b₁ b₂ :=
      ⟨Ioo_subset_Icc_self hzO.1, Ioo_subset_Icc_self hzO.2⟩
    have hzU : z ∈ U := hRU hzR
    have hhz_ne : h z ≠ 0 := mt (hzeros z hzR).mp hzS
    have hS_avoid : ∀ᶠ w in 𝓝 z, w ∉ S := by
      have hall : ∀ᶠ w in 𝓝 z, ∀ q ∈ S, w ≠ q :=
        (Finset.eventually_all S).mpr fun q hq => eventually_ne_nhds (fun heq => hzS (heq ▸ hq))
      filter_upwards [hall] with w hw hwS
      exact hw w hwS rfl
    have hev : g =ᶠ[𝓝 z] (fun w => (h w)⁻¹ • F w - ∑ p ∈ S, (w - p)⁻¹ • r p) := by
      filter_upwards [hS_avoid] with w hw; simp [g, hw]
    have hdiff_loc : DifferentiableAt ℂ (fun w => (h w)⁻¹ • F w - ∑ p ∈ S, (w - p)⁻¹ • r p) z := by
      refine (((hh.differentiableAt (hU.mem_nhds hzU)).inv hhz_ne).smul
        (hF.differentiableAt (hU.mem_nhds hzU))).sub ?_
      refine DifferentiableAt.fun_sum fun p hp => ?_
      have hzp : z - p ≠ 0 := sub_ne_zero.mpr (fun heq => hzS (heq ▸ hp))
      exact ((differentiableAt_id.sub_const p).inv hzp).smul_const (r p)
    exact hdiff_loc.congr_of_eventuallyEq hev
  have hg_zero : rectBoundaryIntegral g a₁ a₂ b₁ b₂ = 0 := by
    have hCG := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      g ((a₁ : ℂ) + b₁ * Complex.I) ((a₂ : ℂ) + b₂ * Complex.I) (S : Set ℂ)
      S.countable_toSet (by rwa [hrect_eq]) (by rwa [hopen_eq])
    simpa [rectBoundaryIntegral] using hCG
  -- On every edge of ∂R, z ∉ S so g z = (h z)⁻¹ • F z - ∑ p ∈ S, (z - p)⁻¹ • r p
  have hnotS_bot : ∀ x ∈ Set.uIcc a₁ a₂, ((x : ℂ) + b₁ * Complex.I) ∉ S := fun x _ hx =>
    lt_irrefl b₁ (by simpa using (hinside _ hx).2.2.1)
  have hnotS_top : ∀ x ∈ Set.uIcc a₁ a₂, ((x : ℂ) + b₂ * Complex.I) ∉ S := fun x _ hx =>
    lt_irrefl b₂ (by simpa using (hinside _ hx).2.2.2)
  have hnotS_right : ∀ y ∈ Set.uIcc b₁ b₂, ((a₂ : ℂ) + y * Complex.I) ∉ S := fun y _ hy =>
    lt_irrefl a₂ (by simpa using (hinside _ hy).2.1)
  have hnotS_left : ∀ y ∈ Set.uIcc b₁ b₂, ((a₁ : ℂ) + y * Complex.I) ∉ S := fun y _ hy =>
    lt_irrefl a₁ (by simpa using (hinside _ hy).1)
  have hedge_int : ∀ (γ : ℝ → ℂ) (u v : ℝ),
      ContinuousOn γ (Set.uIcc u v) →
      (∀ t ∈ Set.uIcc u v, γ t ∈ Icc a₁ a₂ ×ℂ Icc b₁ b₂ ∧ γ t ∉ S) →
      (∫ t in u..v, g (γ t)) =
        (∫ t in u..v, (h (γ t))⁻¹ • F (γ t)) -
        ∑ p ∈ S, (∫ t in u..v, (γ t - p)⁻¹ • r p) := by
    intro γ u v hγ_cont hγ_mem
    have hcongr : (∫ t in u..v, g (γ t)) =
        ∫ t in u..v, ((h (γ t))⁻¹ • F (γ t) - ∑ p ∈ S, (γ t - p)⁻¹ • r p) :=
      intervalIntegral.integral_congr fun t ht => by simp [g, (hγ_mem t ht).2]
    rw [hcongr]
    have hcont1 : ContinuousOn (fun t => (h (γ t))⁻¹ • F (γ t)) (Set.uIcc u v) := by
      refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ fun t ht => ?_) ?_
      · exact hh.continuousOn.comp hγ_cont fun t ht => hRU (hγ_mem t ht).1
      · exact mt (hzeros _ (hγ_mem t ht).1).mp (hγ_mem t ht).2
      · exact hF.continuousOn.comp hγ_cont fun t ht => hRU (hγ_mem t ht).1
    have hcont_p : ∀ p ∈ S, ContinuousOn (fun t => (γ t - p)⁻¹ • r p) (Set.uIcc u v) := fun p hp =>
      (ContinuousOn.inv₀ (hγ_cont.sub continuousOn_const) fun t ht h0 =>
        (hγ_mem t ht).2 (sub_eq_zero.mp h0 ▸ hp)).smul continuousOn_const
    rw [intervalIntegral.integral_sub hcont1.intervalIntegrable
      (continuousOn_finsetSum _ hcont_p).intervalIntegrable,
      intervalIntegral.integral_finsetSum fun p hp => (hcont_p p hp).intervalIntegrable]
  have h1 := hedge_int (fun x => (x : ℂ) + b₁ * Complex.I) a₁ a₂ (by fun_prop)
    (fun x hx => ⟨⟨by simpa [uIcc_of_le ha.le] using hx, by simp [hb.le]⟩, hnotS_bot x hx⟩)
  have h2 := hedge_int (fun x => (x : ℂ) + b₂ * Complex.I) a₁ a₂ (by fun_prop)
    (fun x hx => ⟨⟨by simpa [uIcc_of_le ha.le] using hx, by simp [hb.le]⟩, hnotS_top x hx⟩)
  have h3 := hedge_int (fun y => (a₂ : ℂ) + y * Complex.I) b₁ b₂ (by fun_prop)
    (fun y hy => ⟨⟨by simp [ha.le], by simpa [uIcc_of_le hb.le] using hy⟩, hnotS_right y hy⟩)
  have h4 := hedge_int (fun y => (a₁ : ℂ) + y * Complex.I) b₁ b₂ (by fun_prop)
    (fun y hy => ⟨⟨by simp [ha.le], by simpa [uIcc_of_le hb.le] using hy⟩, hnotS_left y hy⟩)
  have hsplit : rectBoundaryIntegral g a₁ a₂ b₁ b₂ =
      rectBoundaryIntegral (fun z => (h z)⁻¹ • F z) a₁ a₂ b₁ b₂ -
      ∑ p ∈ S, rectBoundaryIntegral (fun z => (z - p)⁻¹ • r p) a₁ a₂ b₁ b₂ := by
    unfold rectBoundaryIntegral
    rw [h1, h2, h3, h4, smul_sub, smul_sub, Finset.smul_sum, Finset.smul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel
  rw [hsplit] at hg_zero
  have hres := sub_eq_zero.mp hg_zero
  rw [hres, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [rectBoundaryIntegral_smul,
    rectBoundaryIntegral_inv_sub a₁ a₂ b₁ b₂ p (hinside p hp).1 (hinside p hp).2.1
      (hinside p hp).2.2.1 (hinside p hp).2.2.2]

/-! ## Part 3: Gaussian kernel (Appendix C.3, Eqs. C7–C14) -/

/-- Source Eq. (C7): Gaussian regulator `h₂(z) = ((z - i)/(-2 i)) exp((z² + 1)/(4 g²) - c(1 - i z))`. -/
noncomputable def gaussianRegulator (c g : ℝ) (z : ℂ) : ℂ :=
  ((z - Complex.I) / (-2 * Complex.I)) *
    Complex.exp ((z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) - (c : ℂ) * (1 - Complex.I * z))

/-- Source Eq. (C7) normalization: `h₂(-i) = 1`. -/
theorem gaussianRegulator_at_neg_I (c g : ℝ) : gaussianRegulator c g (-Complex.I) = 1 := by
  unfold gaussianRegulator
  have h1 : (-Complex.I - Complex.I) / (-2 * Complex.I) = 1 := by
    have : -Complex.I - Complex.I = -2 * Complex.I := by ring
    rw [this, div_self (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  have h2 : (-Complex.I) ^ 2 + 1 = 0 := by rw [neg_sq, Complex.I_sq]; ring
  have h3 : (1 : ℂ) - Complex.I * (-Complex.I) = 0 := by
    rw [mul_neg, Complex.I_mul_I]; ring
  rw [h1, h2, h3, zero_div, mul_zero, sub_zero, Complex.exp_zero, mul_one]

/-- Source Eq. (C8): Gaussian lattice weight
`w_k^{(G)} = ((1 - e^{-2πa}) / (a π (1 + (k/a)²))) exp(-((k/a)² + 1)/(4 g²) + c(1 - i k / a))`. -/
noncomputable def gaussianWeight (c g a : ℝ) (k : ℤ) : ℂ :=
  ((cauchyWeight a k : ℝ) : ℂ) *
    Complex.exp (-((((k : ℝ) / a : ℝ) : ℂ) ^ 2 + 1) / (4 * (g : ℂ) ^ 2) +
      (c : ℂ) * (1 - Complex.I * (((k : ℝ) / a : ℝ) : ℂ)))

/-- Source Eq. (C9): Gaussian contour integrand
`J(z) = ((1 - e^{-2πa}) U(z) / (π (z² + 1) (e^{-2πiaz} - 1))) exp(-(z² + 1)/(4g²) + c(1 - iz))`. -/
noncomputable def gaussianIntegrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c g a : ℝ) (U : ℂ → E) (z : ℂ) : E :=
  (((1 - Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) /
    ((Real.pi : ℂ) * (z ^ 2 + 1) *
      (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1)) *
    Complex.exp (-(z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) + (c : ℂ) * (1 - Complex.I * z))) • U z

private lemma gaussian_exp_norm (c g : ℝ) (_hg : 0 < g) (x y : ℝ) :
    ‖Complex.exp (-(((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + 1) / (4 * (g : ℂ) ^ 2) +
        (c : ℂ) * (1 - Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ =
      Real.exp (-(x ^ 2 - y ^ 2 + 1) / (4 * g ^ 2) + c * (1 + y)) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + 1) =
      (((x ^ 2 - y ^ 2 + 1 : ℝ) : ℂ) + ((2 * x * y : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [sq]
    · simp [sq]; ring
  have h2 : (1 : ℂ) - Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) =
      (((1 + y : ℝ) : ℂ) - ((x : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [h1, h2]
  have h4g : (4 * (g : ℂ) ^ 2) = ((4 * g ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h4g]
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.div_ofReal_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sub_re, mul_zero, sub_zero, mul_one, zero_mul, add_zero]

private lemma norm_sq_add_one_ge (x y : ℝ) (_hy : 1 ≤ |y|) :
    x ^ 2 + (|y| - 1) ^ 2 ≤ ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + 1‖ := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hfac : z ^ 2 + 1 = (z - Complex.I) * (z + Complex.I) := by ring_nf; rw [Complex.I_sq]; ring
  rw [hfac, norm_mul]
  have hz1 : ‖z - Complex.I‖ = Real.sqrt (x ^ 2 + (y - 1) ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [z]
  have hz2 : ‖z + Complex.I‖ = Real.sqrt (x ^ 2 + (y + 1) ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [z]
  rw [hz1, hz2, ← Real.sqrt_mul (by positivity)]
  have hle : (x ^ 2 + (|y| - 1) ^ 2) ^ 2 ≤ (x ^ 2 + (y - 1) ^ 2) * (x ^ 2 + (y + 1) ^ 2) := by
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0]
      nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
    · rw [abs_of_neg hy0]
      nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hle)

private lemma integral_inv_sq_add_const (s : ℝ) (hs : 0 < s) :
    (∫ x : ℝ, (x ^ 2 + s ^ 2)⁻¹) = Real.pi / s := by
  have hchange : (fun x : ℝ => (x ^ 2 + s ^ 2)⁻¹) =
      fun x : ℝ => s⁻¹ * (s⁻¹ * ((s⁻¹ * x) ^ 2 + 1)⁻¹) := by
    funext x; field_simp [hs.ne']
  rw [hchange, integral_const_mul]
  have hcomp := Measure.integral_comp_mul_left (fun u : ℝ => (u ^ 2 + 1)⁻¹) s⁻¹
  simp only [abs_of_pos hs, inv_inv] at hcomp
  have hstd : (∫ u : ℝ, (u ^ 2 + 1)⁻¹) = Real.pi := by
    simpa [add_comm] using integral_univ_inv_one_add_sq
  have hmul : (∫ x : ℝ, ((s⁻¹ * x) ^ 2 + 1)⁻¹) = s * Real.pi := by
    rw [hcomp, hstd, smul_eq_mul]
  rw [integral_const_mul, hmul]
  field_simp [hs.ne']

/-- **Source Appendix C.3, Eqs. (C11)–(C13)**:
For `a ≥ 1`, `c > 0`, `g > 0`, `y = 2 c g² ≥ 2`, and `b = 2 π a - ρ ≥ 2 c`:
1. `∫_{-∞}^∞ ‖J(x - i y)‖ dx ≤ e^{c - c² g²}` (Eq. C11);
2. `∫_{-∞}^∞ ‖J(x + i y)‖ dx ≤ e^{c + 3 c² g² - 2 b c g²} ≤ e^{c - c² g²}` (Eq. C12);
3. `‖e^{2 c - 2 π a} • U(i)‖ ≤ e^{2 c - b}` (Eq. C13);
4. Both horizontal-edge integrands `x ↦ J(x ± i y)` are Bochner integrable on `ℝ`. -/
theorem gaussian_edge_and_pole_bounds_C11_C13 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {c g a ρ : ℝ} (hc : 0 < c) (hg : 0 < g) (ha : 1 ≤ a)
    (hy_ge : 2 ≤ 2 * c * g ^ 2) (hb_ge : 2 * c ≤ 2 * Real.pi * a - ρ)
    (U : ℂ → E) (hUcont : Continuous U)
    (hU : ∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ)) :
    let y : ℝ := 2 * c * g ^ 2
    let b : ℝ := 2 * Real.pi * a - ρ
    Integrable (fun x : ℝ => gaussianIntegrand c g a U ((x : ℂ) - (y : ℂ) * Complex.I)) ∧
    Integrable (fun x : ℝ => gaussianIntegrand c g a U ((x : ℂ) + (y : ℂ) * Complex.I)) ∧
    ‖∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) - (y : ℂ) * Complex.I)‖ ≤
      Real.exp (c - c ^ 2 * g ^ 2) ∧
    ‖∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (c - c ^ 2 * g ^ 2) ∧
    ‖((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I‖ ≤
      Real.exp (2 * c - b) := by
  intro y b
  have hy_pos : 0 < y := by linarith
  have hy1_pos : 0 < y - 1 := by linarith
  have ha_pos : 0 < a := by linarith
  have h1_sub_pos : 0 < 1 - Real.exp (-2 * Real.pi * a) := by
    have : Real.exp (-2 * Real.pi * a) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hinv_int : Integrable (fun x : ℝ => (x ^ 2 + (y - 1) ^ 2)⁻¹) := by
    have hcomp := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hy1_pos.ne')).const_mul ((y - 1)⁻¹ ^ 2)
    refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
    have hy1 : y - 1 ≠ 0 := by linarith
    field_simp [hy1]
    ring
  have hinv_val : (∫ x : ℝ, (x ^ 2 + (y - 1) ^ 2)⁻¹) ≤ Real.pi := by
    rw [integral_inv_sq_add_const (y - 1) (by linarith)]
    exact div_le_self Real.pi_pos.le (by linarith)
  -- Pointwise norm bound on the bottom edge z = x - i y
  have hbot_pt : ∀ x : ℝ,
      ‖gaussianIntegrand c g a U ((x : ℂ) - (y : ℂ) * Complex.I)‖ ≤
        (Real.exp (c - c ^ 2 * g ^ 2) / Real.pi) * (x ^ 2 + (y - 1) ^ 2)⁻¹ := by
    intro x
    set z : ℂ := (x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I
    have hz_eq : ((x : ℂ) - (y : ℂ) * Complex.I) = z := by simp [z, sub_eq_add_neg]
    rw [hz_eq]
    unfold gaussianIntegrand
    rw [norm_smul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h1_sub_pos, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hUz : ‖U z‖ ≤ 1 := by
      have h1 := hU z
      have him : z.im = -y := by simp [z]
      rw [him, max_eq_right (by linarith), zero_mul, Real.exp_zero] at h1
      exact h1
    have hlat : 1 - Real.exp (-2 * Real.pi * a * y) ≤
        ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ := by
      have hre : (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z).re = -2 * Real.pi * a * y := by
        simp [z]
      have hn : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)‖ =
          Real.exp (-2 * Real.pi * a * y) := by rw [Complex.norm_exp, hre]
      have hrev := norm_sub_norm_le (1 : ℂ) (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z))
      rw [norm_sub_rev, norm_one, hn] at hrev
      exact hrev
    have hlat_ratio : (1 - Real.exp (-2 * Real.pi * a)) /
        ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ ≤ 1 := by
      have hpos_lat : 0 < 1 - Real.exp (-2 * Real.pi * a * y) := by
        have hneg : -2 * Real.pi * a * y < 0 := by
          have : 0 < 2 * Real.pi * a * y := by positivity
          linarith
        have : Real.exp (-2 * Real.pi * a * y) < 1 := Real.exp_lt_one_iff.mpr hneg
        linarith
      have hle_num : 1 - Real.exp (-2 * Real.pi * a) ≤ 1 - Real.exp (-2 * Real.pi * a * y) := by
        have : Real.exp (-2 * Real.pi * a * y) ≤ Real.exp (-2 * Real.pi * a) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_pos Real.pi_pos ha_pos])
        linarith
      exact (div_le_one (lt_of_lt_of_le hpos_lat hlat)).mpr (hle_num.trans hlat)
    have hden_ge : x ^ 2 + (y - 1) ^ 2 ≤ ‖z ^ 2 + 1‖ := by
      have h1 := norm_sq_add_one_ge x (-y) (by rw [abs_neg, abs_of_pos hy_pos]; linarith)
      simpa [z, abs_neg, abs_of_pos hy_pos] using h1
    have hexp_le : ‖Complex.exp (-(z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) + (c : ℂ) * (1 - Complex.I * z))‖ ≤
        Real.exp (c - c ^ 2 * g ^ 2) := by
      rw [gaussian_exp_norm c g hg x (-y)]
      apply Real.exp_le_exp.mpr
      have hcalc : -(x ^ 2 - (-y) ^ 2 + 1) / (4 * g ^ 2) + c * (1 + -y) =
          (c - c ^ 2 * g ^ 2) - (x ^ 2 + 1) / (4 * g ^ 2) := by
        dsimp only [y]; field_simp [hg.ne']; ring
      rw [hcalc]
      have : 0 ≤ (x ^ 2 + 1) / (4 * g ^ 2) := by positivity
      linarith
    have hpos_den : 0 < x ^ 2 + (y - 1) ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (pow_pos hy1_pos 2)
    have hpos_lat_norm : 0 < ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ := by
      have hneg : -2 * Real.pi * a * y < 0 := by
        have : 0 < 2 * Real.pi * a * y := by positivity
        linarith
      have : 0 < 1 - Real.exp (-2 * Real.pi * a * y) := by
        have := Real.exp_lt_one_iff.mpr hneg
        linarith
      linarith
    calc (1 - Real.exp (-2 * Real.pi * a)) /
          (Real.pi * ‖z ^ 2 + 1‖ * ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) *
          ‖Complex.exp (-(z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) + (c : ℂ) * (1 - Complex.I * z))‖ * ‖U z‖
        = ((1 - Real.exp (-2 * Real.pi * a)) /
            ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) *
          (Real.pi⁻¹ * ‖z ^ 2 + 1‖⁻¹) *
          ‖Complex.exp (-(z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) + (c : ℂ) * (1 - Complex.I * z))‖ * ‖U z‖ := by
            field_simp [Real.pi_ne_zero, (lt_of_lt_of_le hpos_den hden_ge).ne', hpos_lat_norm.ne']
      _ ≤ 1 * (Real.pi⁻¹ * (x ^ 2 + (y - 1) ^ 2)⁻¹) * Real.exp (c - c ^ 2 * g ^ 2) * 1 := by
          have hinv : ‖z ^ 2 + 1‖⁻¹ ≤ (x ^ 2 + (y - 1) ^ 2)⁻¹ :=
            inv_anti₀ hpos_den hden_ge
          have hA : ((1 - Real.exp (-2 * Real.pi * a)) /
              ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) *
              (Real.pi⁻¹ * ‖z ^ 2 + 1‖⁻¹) ≤ 1 * (Real.pi⁻¹ * (x ^ 2 + (y - 1) ^ 2)⁻¹) :=
            mul_le_mul hlat_ratio (mul_le_mul_of_nonneg_left hinv (by positivity))
              (by positivity) zero_le_one
          exact mul_le_mul (mul_le_mul hA hexp_le (norm_nonneg _) (by positivity)) hUz
            (norm_nonneg _) (by positivity)
      _ = (Real.exp (c - c ^ 2 * g ^ 2) / Real.pi) * (x ^ 2 + (y - 1) ^ 2)⁻¹ := by ring
  -- Pointwise norm bound on the top edge z = x + i y
  have htop_pt : ∀ x : ℝ,
      ‖gaussianIntegrand c g a U ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (Real.exp (c - c ^ 2 * g ^ 2) / Real.pi) * (x ^ 2 + (y - 1) ^ 2)⁻¹ := by
    intro x
    set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    unfold gaussianIntegrand
    rw [norm_smul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h1_sub_pos, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hUz : ‖U z‖ ≤ Real.exp (y * ρ) := by
      have h1 := hU z
      have him : z.im = y := by simp [z]
      rw [him, max_eq_left hy_pos.le] at h1
      exact h1
    have hlat : Real.exp (2 * Real.pi * a * y) - 1 ≤
        ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ := by
      have hre : (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z).re = 2 * Real.pi * a * y := by
        simp [z]
      have hn : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)‖ =
          Real.exp (2 * Real.pi * a * y) := by rw [Complex.norm_exp, hre]
      have hrev := norm_sub_norm_le (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)) (1 : ℂ)
      rw [norm_one, hn] at hrev
      exact hrev
    have hlat_ratio : (1 - Real.exp (-2 * Real.pi * a)) /
        ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ ≤
        Real.exp (-2 * Real.pi * a * y) := by
      have hpos_lat : 0 < Real.exp (2 * Real.pi * a * y) - 1 := by
        have : 1 < Real.exp (2 * Real.pi * a * y) :=
          Real.one_lt_exp_iff.mpr (by positivity)
        linarith
      have hpos_norm : 0 < ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ :=
        lt_of_lt_of_le hpos_lat hlat
      rw [div_le_iff₀ hpos_norm]
      have hle1 : 1 - Real.exp (-2 * Real.pi * a) ≤ 1 - Real.exp (-2 * Real.pi * a * y) := by
        have : Real.exp (-2 * Real.pi * a * y) ≤ Real.exp (-2 * Real.pi * a) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_pos Real.pi_pos ha_pos])
        linarith
      have hprod : Real.exp (-2 * Real.pi * a * y) * (Real.exp (2 * Real.pi * a * y) - 1) =
          1 - Real.exp (-2 * Real.pi * a * y) := by
        rw [mul_sub, mul_one, ← Real.exp_add,
          show -2 * Real.pi * a * y + 2 * Real.pi * a * y = 0 by ring, Real.exp_zero]
      calc 1 - Real.exp (-2 * Real.pi * a)
          ≤ 1 - Real.exp (-2 * Real.pi * a * y) := hle1
        _ = Real.exp (-2 * Real.pi * a * y) * (Real.exp (2 * Real.pi * a * y) - 1) := hprod.symm
        _ ≤ Real.exp (-2 * Real.pi * a * y) *
              ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ :=
            mul_le_mul_of_nonneg_left hlat (Real.exp_pos _).le
    have hden_ge : x ^ 2 + (y - 1) ^ 2 ≤ ‖z ^ 2 + 1‖ := by
      have h1 := norm_sq_add_one_ge x y (by rw [abs_of_pos hy_pos]; linarith)
      simpa [z, abs_of_pos hy_pos] using h1
    have hexp_le : ‖Complex.exp (-(z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) + (c : ℂ) * (1 - Complex.I * z))‖ ≤
        Real.exp (c + 3 * c ^ 2 * g ^ 2) := by
      rw [gaussian_exp_norm c g hg x y]
      apply Real.exp_le_exp.mpr
      have hcalc : -(x ^ 2 - y ^ 2 + 1) / (4 * g ^ 2) + c * (1 + y) =
          (c + 3 * c ^ 2 * g ^ 2) - (x ^ 2 + 1) / (4 * g ^ 2) := by
        dsimp only [y]; field_simp [hg.ne']; ring
      rw [hcalc]
      have : 0 ≤ (x ^ 2 + 1) / (4 * g ^ 2) := by positivity
      linarith
    have hcomb : Real.exp (-2 * Real.pi * a * y) * Real.exp (c + 3 * c ^ 2 * g ^ 2) * Real.exp (y * ρ) ≤
        Real.exp (c - c ^ 2 * g ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hby : -2 * Real.pi * a * y + (c + 3 * c ^ 2 * g ^ 2) + y * ρ =
          c + 3 * c ^ 2 * g ^ 2 - b * (2 * c * g ^ 2) := by dsimp [y, b]; ring
      rw [hby]
      have h2cg2 : 0 ≤ 2 * c * g ^ 2 := by positivity
      nlinarith [hb_ge]
    have hpos_den : 0 < x ^ 2 + (y - 1) ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (pow_pos hy1_pos 2)
    have hpos_lat_norm : 0 < ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ := by
      have : 0 < Real.exp (2 * Real.pi * a * y) - 1 := by
        have := Real.one_lt_exp_iff.mpr (show 0 < 2 * Real.pi * a * y by positivity)
        linarith
      linarith
    calc (1 - Real.exp (-2 * Real.pi * a)) /
          (Real.pi * ‖z ^ 2 + 1‖ * ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) *
          ‖Complex.exp (-(z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) + (c : ℂ) * (1 - Complex.I * z))‖ * ‖U z‖
        = (Real.pi⁻¹ * ‖z ^ 2 + 1‖⁻¹) *
          (((1 - Real.exp (-2 * Real.pi * a)) /
              ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) *
            ‖Complex.exp (-(z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) + (c : ℂ) * (1 - Complex.I * z))‖ * ‖U z‖) := by
            field_simp [Real.pi_ne_zero, (lt_of_lt_of_le hpos_den hden_ge).ne', hpos_lat_norm.ne']
      _ ≤ (Real.pi⁻¹ * (x ^ 2 + (y - 1) ^ 2)⁻¹) *
          (Real.exp (-2 * Real.pi * a * y) * Real.exp (c + 3 * c ^ 2 * g ^ 2) * Real.exp (y * ρ)) := by
          have hinv : ‖z ^ 2 + 1‖⁻¹ ≤ (x ^ 2 + (y - 1) ^ 2)⁻¹ := inv_anti₀ hpos_den hden_ge
          have hB : ((1 - Real.exp (-2 * Real.pi * a)) /
              ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) *
              ‖Complex.exp (-(z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) + (c : ℂ) * (1 - Complex.I * z))‖ ≤
              Real.exp (-2 * Real.pi * a * y) * Real.exp (c + 3 * c ^ 2 * g ^ 2) :=
            mul_le_mul hlat_ratio hexp_le (norm_nonneg _) (Real.exp_pos _).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity))
            (mul_le_mul hB hUz (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ ≤ (Real.pi⁻¹ * (x ^ 2 + (y - 1) ^ 2)⁻¹) * Real.exp (c - c ^ 2 * g ^ 2) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (Real.exp (c - c ^ 2 * g ^ 2) / Real.pi) * (x ^ 2 + (y - 1) ^ 2)⁻¹ := by ring
  -- Continuity & integrability of both edges
  have hbot_cont : Continuous (fun x : ℝ => gaussianIntegrand c g a U ((x : ℂ) - (y : ℂ) * Complex.I)) := by
    unfold gaussianIntegrand
    refine Continuous.smul (Continuous.mul (Continuous.div continuous_const ?_ fun x => ?_) ?_) (hUcont.comp (by fun_prop))
    · fun_prop
    · refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_) ?_
      · intro h0
        have h1 := norm_sq_add_one_ge x (-y) (by rw [abs_neg, abs_of_pos hy_pos]; linarith)
        have h2 : ((x : ℂ) - (y : ℂ) * Complex.I) ^ 2 + 1 = ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) ^ 2 + 1 := by
          simp [sub_eq_add_neg]
        rw [← h2, h0, norm_zero, abs_neg, abs_of_pos hy_pos] at h1
        nlinarith [sq_nonneg x, pow_pos hy1_pos 2]
      · intro h0
        have h1 := sub_eq_zero.mp h0
        have hnorm := congrArg norm h1
        rw [Complex.norm_exp, norm_one] at hnorm
        have hre : (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) - (y : ℂ) * Complex.I)).re =
            -2 * Real.pi * a * y := by simp
        rw [hre] at hnorm
        have hneg : -2 * Real.pi * a * y < 0 := by
          have : 0 < 2 * Real.pi * a * y := by positivity
          linarith
        have : Real.exp (-2 * Real.pi * a * y) < 1 := Real.exp_lt_one_iff.mpr hneg
        linarith
    · fun_prop
  have htop_cont : Continuous (fun x : ℝ => gaussianIntegrand c g a U ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    unfold gaussianIntegrand
    refine Continuous.smul (Continuous.mul (Continuous.div continuous_const ?_ fun x => ?_) ?_) (hUcont.comp (by fun_prop))
    · fun_prop
    · refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_) ?_
      · intro h0
        have h1 := norm_sq_add_one_ge x y (by rw [abs_of_pos hy_pos]; linarith)
        rw [h0, norm_zero, abs_of_pos hy_pos] at h1
        nlinarith [sq_nonneg x, pow_pos hy1_pos 2]
      · intro h0
        have h1 := sub_eq_zero.mp h0
        have hnorm := congrArg norm h1
        rw [Complex.norm_exp, norm_one] at hnorm
        have hre : (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)).re =
            2 * Real.pi * a * y := by simp
        rw [hre] at hnorm
        have : 1 < Real.exp (2 * Real.pi * a * y) :=
          Real.one_lt_exp_iff.mpr (by positivity)
        linarith
    · fun_prop
  have hbot_int : Integrable (fun x : ℝ => gaussianIntegrand c g a U ((x : ℂ) - (y : ℂ) * Complex.I)) :=
    (hinv_int.const_mul _).mono' hbot_cont.aestronglyMeasurable (Filter.Eventually.of_forall hbot_pt)
  have htop_int : Integrable (fun x : ℝ => gaussianIntegrand c g a U ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    (hinv_int.const_mul _).mono' htop_cont.aestronglyMeasurable (Filter.Eventually.of_forall htop_pt)
  have hbot_bound : ‖∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) - (y : ℂ) * Complex.I)‖ ≤
      Real.exp (c - c ^ 2 * g ^ 2) := by
    calc ‖∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) - (y : ℂ) * Complex.I)‖
        ≤ ∫ x : ℝ, ‖gaussianIntegrand c g a U ((x : ℂ) - (y : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (Real.exp (c - c ^ 2 * g ^ 2) / Real.pi) * (x ^ 2 + (y - 1) ^ 2)⁻¹ :=
          integral_mono hbot_int.norm (hinv_int.const_mul _) hbot_pt
      _ = (Real.exp (c - c ^ 2 * g ^ 2) / Real.pi) * ∫ x : ℝ, (x ^ 2 + (y - 1) ^ 2)⁻¹ :=
          integral_const_mul _ _
      _ ≤ (Real.exp (c - c ^ 2 * g ^ 2) / Real.pi) * Real.pi :=
          mul_le_mul_of_nonneg_left hinv_val (by positivity)
      _ = Real.exp (c - c ^ 2 * g ^ 2) := div_mul_cancel₀ _ Real.pi_ne_zero
  have htop_bound : ‖∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (c - c ^ 2 * g ^ 2) := by
    calc ‖∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ∫ x : ℝ, ‖gaussianIntegrand c g a U ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (Real.exp (c - c ^ 2 * g ^ 2) / Real.pi) * (x ^ 2 + (y - 1) ^ 2)⁻¹ :=
          integral_mono htop_int.norm (hinv_int.const_mul _) htop_pt
      _ = (Real.exp (c - c ^ 2 * g ^ 2) / Real.pi) * ∫ x : ℝ, (x ^ 2 + (y - 1) ^ 2)⁻¹ :=
          integral_const_mul _ _
      _ ≤ (Real.exp (c - c ^ 2 * g ^ 2) / Real.pi) * Real.pi :=
          mul_le_mul_of_nonneg_left hinv_val (by positivity)
      _ = Real.exp (c - c ^ 2 * g ^ 2) := div_mul_cancel₀ _ Real.pi_ne_zero
  have hpole_bound : ‖((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I‖ ≤
      Real.exp (2 * c - b) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hUI : ‖U Complex.I‖ ≤ Real.exp ρ := by simpa using hU Complex.I
    calc Real.exp (2 * c - 2 * Real.pi * a) * ‖U Complex.I‖
        ≤ Real.exp (2 * c - 2 * Real.pi * a) * Real.exp ρ :=
          mul_le_mul_of_nonneg_left hUI (Real.exp_pos _).le
      _ = Real.exp (2 * c - b) := by rw [← Real.exp_add]; congr 1; dsimp [b]; ring
  exact ⟨hbot_int, htop_int, hbot_bound, htop_bound, hpole_bound⟩

/-- **Source Appendix C.3, Eq. (C14) & real-tail bound**:
For `c > 0`, `g > 0`, `a > 0`:
1. `∑_{k ∈ ℤ} ‖w_k^{(G)}‖ ≤ e^c (1 + e^{-2πa})` (Eq. C14);
2. For any `K : ℕ` and bounded real samples `‖U(k/a)‖ ≤ 1`,
   `∑_{|k| > K} ‖w_k^{(G)} • U(k/a)‖ ≤ 2 e^c exp(-(K/a)² / (4 g²))`. -/
theorem gaussian_weight_and_tail_C14 {c g a : ℝ} (_hc : 0 < c) (hg : 0 < g) (ha : 0 < a) :
    Summable (fun k : ℤ => ‖gaussianWeight c g a k‖) ∧
    (∑' k : ℤ, ‖gaussianWeight c g a k‖) ≤ Real.exp c * (1 + Real.exp (-2 * Real.pi * a)) ∧
    ∀ (K : ℕ),
      (∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : ℝ) else ‖gaussianWeight c g a k‖) ≤
        2 * Real.exp c * Real.exp (-((K : ℝ) / a) ^ 2 / (4 * g ^ 2)) := by
  have hcw_pos : ∀ k : ℤ, 0 < cauchyWeight a k := fun k => by
    unfold cauchyWeight
    have : Real.exp (-2 * Real.pi * a) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    positivity
  have hnorm_eq : ∀ k : ℤ,
      ‖gaussianWeight c g a k‖ =
        cauchyWeight a k * Real.exp (-(((k : ℝ) / a) ^ 2 + 1) / (4 * g ^ 2) + c) := fun k => by
    unfold gaussianWeight
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hcw_pos k)]
    have h0 := gaussian_exp_norm c g hg ((k : ℝ) / a) 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, sq, zero_mul, sub_zero] at h0
    simpa [sq] using congrArg (cauchyWeight a k * ·) h0
  have hpt_le : ∀ k : ℤ, ‖gaussianWeight c g a k‖ ≤ Real.exp c * cauchyWeight a k := fun k => by
    rw [hnorm_eq k, mul_comm (Real.exp c)]
    refine mul_le_mul_of_nonneg_left ?_ (hcw_pos k).le
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ (((k : ℝ) / a) ^ 2 + 1) / (4 * g ^ 2) := by positivity
    rw [neg_div]; linarith
  have hcw := cauchy_total_weight_eq ha
  have hsum : Summable (fun k : ℤ => ‖gaussianWeight c g a k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le (hcw.1.mul_left _)
  have htot : (∑' k : ℤ, ‖gaussianWeight c g a k‖) ≤ Real.exp c * (1 + Real.exp (-2 * Real.pi * a)) := by
    calc ∑' k : ℤ, ‖gaussianWeight c g a k‖
        ≤ ∑' k : ℤ, Real.exp c * cauchyWeight a k := hsum.tsum_le_tsum hpt_le (hcw.1.mul_left _)
      _ = Real.exp c * ∑' k : ℤ, cauchyWeight a k := tsum_mul_left
      _ = Real.exp c * (1 + Real.exp (-2 * Real.pi * a)) := by rw [hcw.2]
  refine ⟨hsum, htot, ?_⟩
  intro K
  have htail_pt : ∀ k : ℤ,
      (if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : ℝ) else ‖gaussianWeight c g a k‖) ≤
        (Real.exp c * Real.exp (-((K : ℝ) / a) ^ 2 / (4 * g ^ 2))) * cauchyWeight a k := by
    intro k
    split_ifs with hk
    · exact mul_nonneg (by positivity) (hcw_pos k).le
    · rw [hnorm_eq k, mul_comm (_ * _)]
      refine mul_le_mul_of_nonneg_left ?_ (hcw_pos k).le
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hk_gt : (K : ℝ) < |(k : ℝ)| := by
        have h1 : (K : ℤ) < |k| := by
          by_contra hle; push Not at hle
          exact hk (Finset.mem_Icc.mpr (abs_le.mp hle))
        exact_mod_cast h1
      have hsq : ((K : ℝ) / a) ^ 2 ≤ ((k : ℝ) / a) ^ 2 := by
        rw [div_pow, div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg a)
        rw [← sq_abs (k : ℝ)]
        exact pow_le_pow_left₀ (Nat.cast_nonneg K) hk_gt.le 2
      have hdiv : ((K : ℝ) / a) ^ 2 / (4 * g ^ 2) ≤ (((k : ℝ) / a) ^ 2 + 1) / (4 * g ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [neg_div, neg_div]; linarith
  have hsum_ite : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : ℝ) else ‖gaussianWeight c g a k‖) :=
    Summable.of_nonneg_of_le
      (fun k => by
        by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
        · simp [hk]
        · simp [hk])
      (fun k => by
        by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
        · simp [hk]
        · simp [hk]) hsum
  calc ∑' k : ℤ, (if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : ℝ) else ‖gaussianWeight c g a k‖)
      ≤ ∑' k : ℤ, (Real.exp c * Real.exp (-((K : ℝ) / a) ^ 2 / (4 * g ^ 2))) * cauchyWeight a k :=
        hsum_ite.tsum_le_tsum htail_pt (hcw.1.mul_left _)
    _ = (Real.exp c * Real.exp (-((K : ℝ) / a) ^ 2 / (4 * g ^ 2))) * ∑' k : ℤ, cauchyWeight a k :=
        tsum_mul_left
    _ = (Real.exp c * Real.exp (-((K : ℝ) / a) ^ 2 / (4 * g ^ 2))) * (1 + Real.exp (-2 * Real.pi * a)) := by
        rw [hcw.2]
    _ ≤ (Real.exp c * Real.exp (-((K : ℝ) / a) ^ 2 / (4 * g ^ 2))) * 2 := by
        have hlt : Real.exp (-2 * Real.pi * a) < 1 :=
          Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * Real.exp c * Real.exp (-((K : ℝ) / a) ^ 2 / (4 * g ^ 2)) := by ring

/-- **Source Appendix C.3, Eq. (C10) (exact Gaussian rectangular contour identity)**:
For `c > 0`, `g > 0`, `a ≥ 1`, `y = 2 c g² ≥ 2`, `2 c ≤ 2 π a - ρ`, and holomorphic `U : ℂ → E`
satisfying `‖U z‖ ≤ exp(max z.im 0 * ρ)`:
`U(-i) - ∑_{k ∈ ℤ} w_k^{(G)} • U(k/a) + e^{2c - 2πa} • U(i) = ∫_{-∞}^∞ J(x - i y) dx - ∫_{-∞}^∞ J(x + i y) dx`. -/
theorem gaussian_contour_identity_C10 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {c g a ρ : ℝ} (hc : 0 < c) (hg : 0 < g) (ha : 1 ≤ a)
    (hy_ge : 2 ≤ 2 * c * g ^ 2) (hb_ge : 2 * c ≤ 2 * Real.pi * a - ρ)
    (U : ℂ → E) (hUanalytic : Differentiable ℂ U)
    (hU : ∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ)) :
    let y : ℝ := 2 * c * g ^ 2
    U (-Complex.I) -
      (∑' k : ℤ, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) +
      ((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I =
    (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) - (y : ℂ) * Complex.I)) -
      (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  intro y
  have ha_pos : 0 < a := by linarith
  have hy_pos : 0 < y := by linarith
  have hUreal : ∀ x : ℝ, ‖U (x : ℂ)‖ ≤ 1 := fun x => by simpa using hU (x : ℂ)
  -- Define denominator h(z) = (z² + 1) * (e^{-2πiaz} - 1) and holomorphic numerator F(z)
  let h : ℂ → ℂ := fun z =>
    (z ^ 2 + 1) * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1)
  let F : ℂ → E := fun z =>
    (((1 - Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) / (Real.pi : ℂ) *
      Complex.exp (-(z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) + (c : ℂ) * (1 - Complex.I * z))) • U z
  have hJ_eq : ∀ z, gaussianIntegrand c g a U z = (h z)⁻¹ • F z := fun z => by
    unfold gaussianIntegrand; dsimp only [h, F]
    rw [smul_smul]; congr 1
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hh_diff : Differentiable ℂ h := by fun_prop
  have hF_diff : Differentiable ℂ F :=
    (Differentiable.mul (differentiable_const _) (by fun_prop)).smul hUanalytic
  -- For each n ≥ 1, apply rectangular residue theorem on [-X_n, X_n] × [-y, y] with X_n = (n + 1/2)/a
  let X : ℕ → ℝ := fun n => ((n : ℝ) + 1 / 2) / a
  have hX_tendsto : Tendsto X atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1 / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact h1.atTop_div_const ha_pos
  have hrect_n : ∀ n : ℕ,
      rectBoundaryIntegral (gaussianIntegrand c g a U) (-X n) (X n) (-y) y =
        U (-Complex.I) -
          (∑ k ∈ Finset.Icc (-(n : ℤ)) n, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) +
          ((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I := by
    intro n
    have hX_pos : 0 < X n := by dsimp [X]; positivity
    let S : Finset ℂ := insert (-Complex.I) (insert Complex.I (integerRealPoleSet a n))
    have hinside : ∀ p ∈ S, -X n < p.re ∧ p.re < X n ∧ -y < p.im ∧ p.im < y := by
      intro p hp
      simp only [S, Finset.mem_insert, integerRealPoleSet, Finset.mem_image] at hp
      rcases hp with rfl | rfl | ⟨k, hk, rfl⟩
      · simp only [Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im, Complex.I_im]
        exact ⟨by linarith, hX_pos, by linarith, by linarith⟩
      · simp only [Complex.I_re, Complex.I_im]
        exact ⟨by linarith, hX_pos, by linarith, by linarith⟩
      · have hlt := lattice_norm_lt_halfgrid ha_pos n k hk
        simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real, Real.norm_eq_abs] at hlt ⊢
        exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2, by linarith, by linarith⟩
    have hzeros : ∀ z ∈ (Icc (-X n) (X n) ×ℂ Icc (-y) y), h z = 0 ↔ z ∈ S := by
      intro z hz
      simp only [h, mul_eq_zero, S, Finset.mem_insert, integerRealPoleSet, Finset.mem_image]
      constructor
      · rintro (hz2 | hlat)
        · have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by
            have : (z - Complex.I) * (z + Complex.I) = z ^ 2 + 1 := by ring_nf; rw [Complex.I_sq]; ring
            rwa [this]
          rcases mul_eq_zero.mp hfac with hI | hnegI
          · exact Or.inr (Or.inl (sub_eq_zero.mp hI))
          · exact Or.inl (eq_neg_of_add_eq_zero_left hnegI)
        · obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos z).mp hlat
          refine Or.inr (Or.inr ⟨k, ?_, hk.symm⟩)
          have hre : (k : ℝ) / a ∈ Icc (-X n) (X n) := by
            have := hz.1; rw [hk] at this; simpa using this
          have habs : |(k : ℝ) / a| ≤ X n := abs_le.mpr hre
          dsimp only [X] at habs
          exact (lattice_norm_le_halfgrid_iff ha_pos n k).mp
            (by simpa [Complex.norm_real, abs_div, abs_of_pos ha_pos] using habs)
      · rintro (rfl | rfl | ⟨k, _, rfl⟩)
        · left; rw [neg_sq, Complex.I_sq]; ring
        · left; rw [Complex.I_sq]; ring
        · right; exact (integerLatticeExponential_eq_zero_iff ha_pos _).mpr ⟨k, rfl⟩
    have hderiv_eq : ∀ z : ℂ,
        deriv h z =
          (2 * z) * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1) +
          (z ^ 2 + 1) * ((-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)) := fun z => by
      have hd1 : HasDerivAt (fun w : ℂ => w ^ 2 + 1) (2 * z) z := by
        simpa using ((hasDerivAt_pow 2 z).add_const (1 : ℂ))
      have hd2 : HasDerivAt (fun w : ℂ => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * w) - 1)
          ((-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)) z := by
        have hm : HasDerivAt (fun w : ℂ => -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * w)
            (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) z := by
          simpa using (hasDerivAt_id z).const_mul (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ))
        simpa [mul_comm] using (hm.cexp.sub_const (1 : ℂ))
      exact (hd1.mul hd2).deriv
    have hsimple : ∀ p ∈ S, deriv h p ≠ 0 := by
      intro p hp
      rw [hderiv_eq p]
      simp only [S, Finset.mem_insert, integerRealPoleSet, Finset.mem_image] at hp
      rcases hp with rfl | rfl | ⟨k, _, rfl⟩
      · have h1 : (-Complex.I) ^ 2 + 1 = 0 := by rw [neg_sq, Complex.I_sq]; ring
        have h2 : -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (-Complex.I) =
            ((-2 * Real.pi * a : ℝ) : ℂ) := by
          push_cast; calc _ = 2 * (Real.pi : ℂ) * (a : ℂ) * (Complex.I * Complex.I) := by ring
            _ = -2 * (Real.pi : ℂ) * (a : ℂ) := by rw [Complex.I_mul_I]; ring
        rw [h1, zero_mul, add_zero, h2, ← Complex.ofReal_exp]
        refine mul_ne_zero (mul_ne_zero (by norm_num) (neg_ne_zero.mpr Complex.I_ne_zero)) ?_
        have hlt : Real.exp (-2 * Real.pi * a) < 1 :=
          Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
        linarith
      · have h1 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
        have h2 : -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * Complex.I =
            ((2 * Real.pi * a : ℝ) : ℂ) := by
          push_cast; calc _ = -2 * (Real.pi : ℂ) * (a : ℂ) * (Complex.I * Complex.I) := by ring
            _ = 2 * (Real.pi : ℂ) * (a : ℂ) := by rw [Complex.I_mul_I]; ring
        rw [h1, zero_mul, add_zero, h2, ← Complex.ofReal_exp]
        refine mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
        have hgt : 1 < Real.exp (2 * Real.pi * a) :=
          Real.one_lt_exp_iff.mpr (by nlinarith [Real.pi_pos])
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
        linarith
      · have hzero_exp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (((k : ℝ) / a : ℝ) : ℂ)) = 1 := by
          have h1 := (integerLatticeExponential_eq_zero_iff ha_pos (((k : ℝ) / a : ℝ) : ℂ)).mpr ⟨k, rfl⟩
          exact sub_eq_zero.mp h1
        rw [hzero_exp, sub_self, mul_zero, zero_add, mul_one]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr ha_pos.ne'))
        have hcast : ((((k : ℝ) / a : ℝ) : ℂ) ^ 2 + 1) = ((((k : ℝ) / a) ^ 2 + 1 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hres := rectBoundaryIntegral_analytic_regulator (-X n) (X n) (-y) y
      (by linarith) (by linarith) Set.univ isOpen_univ (Set.subset_univ _) F h
      hF_diff.differentiableOn hh_diff.differentiableOn S hinside hzeros hsimple
    have hcongr : rectBoundaryIntegral (gaussianIntegrand c g a U) (-X n) (X n) (-y) y =
        rectBoundaryIntegral (fun z => (h z)⁻¹ • F z) (-X n) (X n) (-y) y :=
      congrArg (fun fn => rectBoundaryIntegral fn (-X n) (X n) (-y) y) (funext hJ_eq)
    rw [hcongr, hres]
    -- Split sum over S into -I, +I, and Finset.Icc (-n) n
    have hnot1 : -Complex.I ∉ insert Complex.I (integerRealPoleSet a n) := by
      simp only [Finset.mem_insert, integerRealPoleSet, Finset.mem_image]
      rintro (h0 | ⟨k, _, hk⟩)
      · have := congrArg Complex.im h0; norm_num at this
      · have := congrArg Complex.im hk; norm_num at this
    have hnot2 : Complex.I ∉ integerRealPoleSet a n := by
      simp only [integerRealPoleSet, Finset.mem_image]
      rintro ⟨k, _, hk⟩
      have := congrArg Complex.im hk; norm_num at this
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, smul_add, smul_add, Finset.smul_sum]
    have hterm_negI : (2 * (Real.pi : ℂ) * Complex.I) • ((deriv h (-Complex.I))⁻¹ • F (-Complex.I)) =
        U (-Complex.I) := by
      rw [smul_smul]; dsimp only [F]; rw [smul_smul]
      have hcoef : 2 * (Real.pi : ℂ) * Complex.I * (deriv h (-Complex.I))⁻¹ *
          (((1 - Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) / (Real.pi : ℂ) *
            Complex.exp (-((-Complex.I) ^ 2 + 1) / (4 * (g : ℂ) ^ 2) +
              (c : ℂ) * (1 - Complex.I * (-Complex.I)))) = 1 := by
        rw [hderiv_eq (-Complex.I)]
        have h1 : (-Complex.I) ^ 2 + 1 = 0 := by rw [neg_sq, Complex.I_sq]; ring
        have h2 : (1 : ℂ) - Complex.I * (-Complex.I) = 0 := by rw [mul_neg, Complex.I_mul_I]; ring
        have h3 : -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (-Complex.I) =
            ((-2 * Real.pi * a : ℝ) : ℂ) := by
          push_cast; calc _ = 2 * (Real.pi : ℂ) * (a : ℂ) * (Complex.I * Complex.I) := by ring
            _ = -2 * (Real.pi : ℂ) * (a : ℂ) := by rw [Complex.I_mul_I]; ring
        rw [h1, h2, h3, zero_mul, add_zero, neg_zero, zero_div, mul_zero, add_zero, Complex.exp_zero,
          mul_one, ← Complex.ofReal_exp]
        have hne : ((1 - Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) ≠ 0 := by
          have : Real.exp (-2 * Real.pi * a) < 1 :=
            Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
          exact Complex.ofReal_ne_zero.mpr (by linarith)
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hneg : (((Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) - 1) =
            -(((1 - Real.exp (-2 * Real.pi * a) : ℝ) : ℂ)) := by
          rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
        rw [hneg]
        field_simp [hpi, Complex.I_ne_zero, hne]
        exact div_self (by simpa [neg_mul] using hne)
      rw [hcoef, one_smul]
    have hterm_posI : (2 * (Real.pi : ℂ) * Complex.I) • ((deriv h Complex.I)⁻¹ • F Complex.I) =
        ((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I := by
      rw [smul_smul]; dsimp only [F]; rw [smul_smul]
      congr 1
      rw [hderiv_eq Complex.I]
      have h1 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
      have h2 : (1 : ℂ) - Complex.I * Complex.I = 2 := by rw [Complex.I_mul_I]; ring
      have h3 : -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * Complex.I =
          ((2 * Real.pi * a : ℝ) : ℂ) := by
        push_cast; calc _ = -2 * (Real.pi : ℂ) * (a : ℂ) * (Complex.I * Complex.I) := by ring
          _ = 2 * (Real.pi : ℂ) * (a : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [h1, h2, h3, zero_mul, add_zero, neg_zero, zero_div, zero_add, ← Complex.ofReal_exp]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hden_ne : ((Real.exp (2 * Real.pi * a) - 1 : ℝ) : ℂ) ≠ 0 := by
        have : 1 < Real.exp (2 * Real.pi * a) :=
          Real.one_lt_exp_iff.mpr (by nlinarith [Real.pi_pos])
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      have hratio : (1 - Real.exp (-2 * Real.pi * a)) =
          Real.exp (-2 * Real.pi * a) * (Real.exp (2 * Real.pi * a) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add,
          show -2 * Real.pi * a + 2 * Real.pi * a = 0 by ring, Real.exp_zero]
      have hexp_eq : Complex.exp ((c : ℂ) * 2) = ((Real.exp (2 * c) : ℝ) : ℂ) := by
        rw [show (c : ℂ) * 2 = ((2 * c : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
      have hden_eq : ((Real.exp (2 * Real.pi * a) : ℝ) : ℂ) - 1 =
          ((Real.exp (2 * Real.pi * a) - 1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]
      have hnum_eq : ((1 - Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) =
          ((Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) * ((Real.exp (2 * Real.pi * a) - 1 : ℝ) : ℂ) := by
        rw [hratio, Complex.ofReal_mul]
      rw [hexp_eq, hden_eq, hnum_eq]
      field_simp [hpi, Complex.I_ne_zero, hden_ne]
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    have hterm_lat : (∑ p ∈ integerRealPoleSet a n,
        (2 * (Real.pi : ℂ) * Complex.I) • ((deriv h p)⁻¹ • F p)) =
        -(∑ k ∈ Finset.Icc (-(n : ℤ)) n, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) := by
      unfold integerRealPoleSet
      rw [Finset.sum_image (fun k _ l _ heq => integerRealPole_injective ha_pos heq), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]; dsimp only [F]; rw [smul_smul, ← neg_smul]
      congr 1
      rw [hderiv_eq (((k : ℝ) / a : ℝ) : ℂ)]
      have hzero_exp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (((k : ℝ) / a : ℝ) : ℂ)) = 1 :=
        sub_eq_zero.mp ((integerLatticeExponential_eq_zero_iff ha_pos (((k : ℝ) / a : ℝ) : ℂ)).mpr ⟨k, rfl⟩)
      rw [hzero_exp, sub_self, mul_zero, zero_add, mul_one]
      unfold gaussianWeight cauchyWeight
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      have hden : ((((k : ℝ) / a : ℝ) : ℂ) ^ 2 + 1) ≠ 0 := by
        have : (0 : ℝ) < ((k : ℝ) / a) ^ 2 + 1 := by positivity
        exact_mod_cast this.ne'
      push_cast
      rw [show (1 : ℂ) + ((k : ℂ) / (a : ℂ)) ^ 2 = ((k : ℂ) / (a : ℂ)) ^ 2 + 1 by ring]
      field_simp [hpi, Complex.I_ne_zero, haC, hden]
    rw [hterm_negI, hterm_posI, hterm_lat]
    abel
  -- Take limit n → ∞:
  -- 1. RHS converges to V - ∑' k, w_k^{(G)} U(k/a) + e^{2c - 2πa} U(i)
  have hgw := gaussian_weight_and_tail_C14 hc hg ha_pos
  have hsum_gw : Summable (fun k : ℤ => gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded (g := fun k => ‖gaussianWeight c g a k‖) hgw.1 fun k => ?_
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hUreal _) (norm_nonneg _)).trans_eq (mul_one _)
  have hrhs_lim : Tendsto (fun n : ℕ =>
      U (-Complex.I) -
        (∑ k ∈ Finset.Icc (-(n : ℤ)) n, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) +
        ((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I)
      atTop (𝓝 (U (-Complex.I) -
        (∑' k : ℤ, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) +
        ((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I)) :=
    ((tendsto_const_nhds.sub (hsum_gw.hasSum.comp Finset.tendsto_Icc_neg)).add tendsto_const_nhds)
  -- 2. Horizontal edges converge to improper integrals over ℝ
  have hedges := gaussian_edge_and_pole_bounds_C11_C13 hc hg ha hy_ge hb_ge U hUanalytic.continuous hU
  have hbot_lim : Tendsto (fun n : ℕ =>
      ∫ x in (-X n)..(X n), gaussianIntegrand c g a U ((x : ℂ) + (-y : ℝ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) - (y : ℂ) * Complex.I))) := by
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral hedges.1
      (tendsto_neg_atBot_iff.mpr hX_tendsto) hX_tendsto
    refine hlim.congr fun n => intervalIntegral.integral_congr fun x _ => ?_
    congr 1; dsimp only [y]; push_cast; ring
  have htop_lim : Tendsto (fun n : ℕ =>
      ∫ x in (-X n)..(X n), gaussianIntegrand c g a U ((x : ℂ) + (y : ℝ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) + (y : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hedges.2.1
      (tendsto_neg_atBot_iff.mpr hX_tendsto) hX_tendsto
  -- 3. Vertical edges at ±X_n vanish by Gaussian decay exp(-X_n² / (4 g²))
  have hvert_lim : ∀ (sign : ℝ), sign = 1 ∨ sign = -1 →
      Tendsto (fun n : ℕ =>
        Complex.I • ∫ s in (-y)..y, gaussianIntegrand c g a U (((sign * X n : ℝ) : ℂ) + (s : ℂ) * Complex.I))
      atTop (𝓝 (0 : E)) := by
    intro sign hsign
    have hsign_sq : sign ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
    have hbound : ∀ᶠ n : ℕ in atTop,
        ‖Complex.I • ∫ s in (-y)..y,
          gaussianIntegrand c g a U (((sign * X n : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ ≤
          (2 * y * Real.exp (y ^ 2 / (4 * g ^ 2) + c * (1 + y) + y * max ρ 0) / Real.pi) *
            Real.exp (-(X n) ^ 2 / (4 * g ^ 2)) := by
      filter_upwards [hX_tendsto.eventually_gt_atTop (1 : ℝ)] with n hXn
      rw [norm_smul, Complex.norm_I, one_mul]
      have hpt : ∀ s ∈ Set.uIoc (-y) y,
          ‖gaussianIntegrand c g a U (((sign * X n : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ ≤
            (Real.exp (y ^ 2 / (4 * g ^ 2) + c * (1 + y) + y * max ρ 0) / Real.pi) *
              Real.exp (-(X n) ^ 2 / (4 * g ^ 2)) := by
        intro s hs
        rw [Set.uIoc_of_le (by linarith : -y ≤ y)] at hs
        have hs_abs : |s| ≤ y := abs_le.mpr ⟨hs.1.le, hs.2⟩
        set z : ℂ := ((sign * X n : ℝ) : ℂ) + (s : ℂ) * Complex.I
        unfold gaussianIntegrand
        rw [norm_smul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        have h1_sub : |1 - Real.exp (-2 * Real.pi * a)| ≤ 1 := by
          have hlt : Real.exp (-2 * Real.pi * a) < 1 :=
            Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
          rw [abs_of_pos (by linarith)]; linarith [Real.exp_pos (-2 * Real.pi * a)]
        -- At Re(z) = ±(n + 1/2)/a, e^{-2π i a Re(z)} = e^{∓ (2n+1) π i} = -1,
        -- so e^{-2π i a z} - 1 = -e^{2π a s} - 1, whose norm is e^{2π a s} + 1 ≥ 1!
        have hlat_ge1 : (1 : ℝ) ≤ ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ := by
          have harg : -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z =
              ((2 * Real.pi * a * s : ℝ) : ℂ) + (-(sign * (2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I := by
            have hXeq : a * X n = (n : ℝ) + 1 / 2 := mul_div_cancel₀ _ ha_pos.ne'
            dsimp only [z]
            apply Complex.ext
            · simp
            · simp
              calc 2 * Real.pi * a * (sign * X n)
                  = 2 * Real.pi * sign * (a * X n) := by ring
                _ = 2 * Real.pi * sign * ((n : ℝ) + 1 / 2) := by rw [hXeq]
                _ = sign * (2 * (n : ℝ) + 1) * Real.pi := by ring
          rw [harg, Complex.exp_add]
          have hneg1 : Complex.exp ((-(sign * (2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
            rw [Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            have hcs : Real.cos (-(sign * (2 * (n : ℝ) + 1) * Real.pi)) = -1 ∧
                Real.sin (-(sign * (2 * (n : ℝ) + 1) * Real.pi)) = 0 := by
              rw [Real.cos_neg, Real.sin_neg]
              have hodd : ∀ m : ℕ, Real.cos ((2 * (m : ℝ) + 1) * Real.pi) = -1 ∧
                  Real.sin ((2 * (m : ℝ) + 1) * Real.pi) = 0 := fun m => by
                rw [show (2 * (m : ℝ) + 1) * Real.pi = ((2 * m : ℕ) : ℝ) * Real.pi + Real.pi by
                    push_cast; ring,
                  Real.cos_add_pi, Real.sin_add_pi, Real.sin_nat_mul_pi]
                have hcos2 : Real.cos (((2 * m : ℕ) : ℝ) * Real.pi) = 1 := by
                  rw [show ((2 * m : ℕ) : ℝ) * Real.pi = (m : ℕ) * (2 * Real.pi) by push_cast; ring,
                    Real.cos_nat_mul_two_pi]
                rw [hcos2]; norm_num
              rcases hsign with rfl | rfl
              · simpa using hodd n
              · rw [show (-1 : ℝ) * (2 * (n : ℝ) + 1) * Real.pi = -((2 * (n : ℝ) + 1) * Real.pi) by ring,
                  Real.cos_neg, Real.sin_neg, (hodd n).1, (hodd n).2]
                norm_num
            rw [hcs.1, hcs.2]; simp
          rw [hneg1, mul_neg_one, ← Complex.ofReal_exp]
          have hsub : -((Real.exp (2 * Real.pi * a * s) : ℝ) : ℂ) - 1 =
              -((Real.exp (2 * Real.pi * a * s) + 1 : ℝ) : ℂ) := by push_cast; ring
          rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          linarith [Real.exp_pos (2 * Real.pi * a * s)]
        -- Also |z² + 1| = |z - i||z + i| ≥ |Re z|² = (X n)² ≥ 1!
        have hz2_ge1 : (1 : ℝ) ≤ ‖z ^ 2 + 1‖ := by
          have hfac : z ^ 2 + 1 = (z - Complex.I) * (z + Complex.I) := by ring_nf; rw [Complex.I_sq]; ring
          rw [hfac, norm_mul]
          have hre1 : X n ≤ ‖z - Complex.I‖ := by
            have h1 : |(z - Complex.I).re| ≤ ‖z - Complex.I‖ := Complex.abs_re_le_norm _
            have h2 : |(z - Complex.I).re| = X n := by
              simp only [z, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_zero,
                add_zero, abs_mul]
              rcases hsign with rfl | rfl <;> simp [abs_of_pos (lt_trans zero_lt_one hXn)]
            linarith
          have hre2 : X n ≤ ‖z + Complex.I‖ := by
            have h1 : |(z + Complex.I).re| ≤ ‖z + Complex.I‖ := Complex.abs_re_le_norm _
            have h2 : |(z + Complex.I).re| = X n := by
              simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_zero,
                add_zero, abs_mul]
              rcases hsign with rfl | rfl <;> simp [abs_of_pos (lt_trans zero_lt_one hXn)]
            linarith
          nlinarith
        have hU_le : ‖U z‖ ≤ Real.exp (y * max ρ 0) := by
          refine (hU z).trans (Real.exp_le_exp.mpr ?_)
          have him : z.im = s := by simp [z]
          rw [him]
          have hm1 : max s 0 ≤ y := max_le hs.2 hy_pos.le
          have hm2 : ρ ≤ max ρ 0 := le_max_left _ _
          nlinarith [le_max_right s (0 : ℝ), le_max_right ρ (0 : ℝ)]
        have hexp_z : ‖Complex.exp (-(z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) + (c : ℂ) * (1 - Complex.I * z))‖ ≤
            Real.exp (y ^ 2 / (4 * g ^ 2) + c * (1 + y)) * Real.exp (-(X n) ^ 2 / (4 * g ^ 2)) := by
          rw [gaussian_exp_norm c g hg (sign * X n) s, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [mul_pow, hsign_sq, one_mul]
          have hs2 : s ^ 2 ≤ y ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
          have hdiv : (s ^ 2 - 1) / (4 * g ^ 2) ≤ y ^ 2 / (4 * g ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hcs : c * (1 + s) ≤ c * (1 + y) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hc.le
          linarith [show -((X n) ^ 2 - s ^ 2 + 1) / (4 * g ^ 2) =
            (s ^ 2 - 1) / (4 * g ^ 2) + -(X n) ^ 2 / (4 * g ^ 2) by ring]
        have hfrac_le : |1 - Real.exp (-2 * Real.pi * a)| /
            (Real.pi * ‖z ^ 2 + 1‖ * ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) ≤
            Real.pi⁻¹ := by
          have hden_ge : Real.pi ≤ Real.pi * ‖z ^ 2 + 1‖ *
              ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ := by
            have hprod : 1 ≤ ‖z ^ 2 + 1‖ * ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ := by
              nlinarith
            nlinarith [Real.pi_pos]
          rw [← one_div]
          exact div_le_div₀ zero_le_one h1_sub Real.pi_pos hden_ge
        calc |1 - Real.exp (-2 * Real.pi * a)| /
              (Real.pi * ‖z ^ 2 + 1‖ * ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) *
              ‖Complex.exp (-(z ^ 2 + 1) / (4 * (g : ℂ) ^ 2) + (c : ℂ) * (1 - Complex.I * z))‖ * ‖U z‖
            ≤ Real.pi⁻¹ * (Real.exp (y ^ 2 / (4 * g ^ 2) + c * (1 + y)) * Real.exp (-(X n) ^ 2 / (4 * g ^ 2))) *
                Real.exp (y * max ρ 0) :=
              mul_le_mul (mul_le_mul hfrac_le hexp_z (norm_nonneg _) (by positivity)) hU_le
                (norm_nonneg _) (by positivity)
          _ = (Real.exp (y ^ 2 / (4 * g ^ 2) + c * (1 + y) + y * max ρ 0) / Real.pi) *
                Real.exp (-(X n) ^ 2 / (4 * g ^ 2)) := by
              rw [mul_assoc (Real.pi⁻¹), mul_right_comm _ (Real.exp (-(X n) ^ 2 / (4 * g ^ 2))),
                ← Real.exp_add]; ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen : |y - (-y)| = 2 * y := by
        rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < y + y)]; ring
      rw [hlen] at hint
      exact hint.trans_eq (by ring)
    have hdecay : Tendsto (fun n : ℕ =>
        (2 * y * Real.exp (y ^ 2 / (4 * g ^ 2) + c * (1 + y) + y * max ρ 0) / Real.pi) *
          Real.exp (-(X n) ^ 2 / (4 * g ^ 2))) atTop (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ => -(X n) ^ 2 / (4 * g ^ 2)) atTop atBot := by
        have hsq : Tendsto (fun n : ℕ => (X n) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hX_tendsto
        have hdiv : Tendsto (fun n : ℕ => (X n) ^ 2 / (4 * g ^ 2)) atTop atTop :=
          hsq.atTop_div_const (by positivity)
        exact (tendsto_neg_atTop_atBot.comp hdiv).congr fun n => by
          simp [Function.comp_apply, neg_div]
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul _
    exact squeeze_zero_norm' hbound hdecay
  have hlhs_lim : Tendsto (fun n : ℕ =>
      rectBoundaryIntegral (gaussianIntegrand c g a U) (-X n) (X n) (-y) y)
      atTop (𝓝 ((∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) - (y : ℂ) * Complex.I)) -
        (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) + (y : ℂ) * Complex.I)))) := by
    have hvr := hvert_lim 1 (Or.inl rfl)
    have hvl := hvert_lim (-1) (Or.inr rfl)
    have hcomb := ((hbot_lim.sub htop_lim).add hvr).sub hvl
    simp only [add_zero, sub_zero] at hcomb
    refine hcomb.congr fun n => ?_
    unfold rectBoundaryIntegral
    simp only [one_mul, neg_one_mul, Complex.ofReal_neg]
  exact tendsto_nhds_unique hrhs_lim (hlhs_lim.congr fun n => hrect_n n)

/-- **Source Appendix C.3 parameter choice & `K / a = O_c(log(1 / δ))`**:
For `c > 0`, `ρ ≥ 0`, `0 < δ ≤ 1/2`, choosing:
- `g² = max (1/c) ((c + log(8/δ)) / c²)` (so `g = √(g²) > 0`, `y = 2 c g² ≥ 2`),
- `a = max 1 ((ρ + 2 c + log(8/δ)) / (2 π))`,
- `K = ⌈2 a g √(log(8 e^c / δ))⌉₊`,
each horizontal-edge error and the auxiliary-pole error are at most `δ / 8`, the real tail is
at most `δ / 4`, the total operator error `‖U(-i) - ∑_{|k|≤K} w_k^{(G)} U(k/a)‖ ≤ δ`, the
total weight is at most `2 e^c`, and `K / a ≤ C_c * log(8 / δ)` (`O_c(log(1/δ))`). -/
theorem gaussian_kernel_parameter_choice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {c ρ δ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (U : ℂ → E) (hUanalytic : Differentiable ℂ U)
    (hU : ∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ)) :
    let gSq := max (1 / c) ((c + Real.log (8 / δ)) / c ^ 2)
    let g := Real.sqrt gSq
    let a := max (1 : ℝ) ((ρ + 2 * c + Real.log (8 / δ)) / (2 * Real.pi))
    let K := ⌈2 * a * g * Real.sqrt (Real.log (8 * Real.exp c / δ))⌉₊
    let VK := ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
      gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)
    ‖U (-Complex.I) - VK‖ ≤ δ ∧
    (∑' k : ℤ, ‖gaussianWeight c g a k‖) ≤ 2 * Real.exp c ∧
    (K : ℝ) / a ≤ (2 * Real.sqrt (max (1 / c) ((c + 1) / c ^ 2)) * Real.sqrt (1 + c) + 1) *
      Real.log (8 / δ) := by
  intro gSq g a K VK
  have hlog8_ge1 : (1 : ℝ) ≤ Real.log (8 / δ) := by
    have h1 : (16 : ℝ) ≤ 8 / δ := by rw [le_div_iff₀ hδ]; linarith
    have he : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 16 := Real.log_le_log (Real.exp_pos 1) he
      _ ≤ Real.log (8 / δ) := Real.log_le_log (by norm_num) h1
  have hgSq_ge1 : 1 / c ≤ gSq := le_max_left _ _
  have hgSq_ge2 : (c + Real.log (8 / δ)) / c ^ 2 ≤ gSq := le_max_right _ _
  have hgSq_pos : 0 < gSq := lt_of_lt_of_le (by positivity) hgSq_ge1
  have hg_pos : 0 < g := Real.sqrt_pos.mpr hgSq_pos
  have hg_sq : g ^ 2 = gSq := Real.sq_sqrt hgSq_pos.le
  have hy_ge : 2 ≤ 2 * c * g ^ 2 := by
    rw [hg_sq]
    have h1 := mul_le_mul_of_nonneg_left hgSq_ge1 (by positivity : (0 : ℝ) ≤ 2 * c)
    rw [show 2 * c * (1 / c) = 2 by field_simp [hc.ne']] at h1
    exact h1
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have ha_ge : (ρ + 2 * c + Real.log (8 / δ)) / (2 * Real.pi) ≤ a := le_max_right _ _
  have hb_ge_full : 2 * c + Real.log (8 / δ) ≤ 2 * Real.pi * a - ρ := by
    have h1 := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp ha_ge; linarith
  have hb_ge : 2 * c ≤ 2 * Real.pi * a - ρ := by linarith
  have hC10 := gaussian_contour_identity_C10 hc hg_pos ha1 hy_ge hb_ge U hUanalytic hU
  have hedges := gaussian_edge_and_pole_bounds_C11_C13 hc hg_pos ha1 hy_ge hb_ge U hUanalytic.continuous hU
  have hgw := gaussian_weight_and_tail_C14 hc hg_pos ha_pos
  have hedge_le : Real.exp (c - c ^ 2 * g ^ 2) ≤ δ / 8 := by
    have hc2g2 : c + Real.log (8 / δ) ≤ c ^ 2 * g ^ 2 := by
      rw [hg_sq]; exact ((div_le_iff₀ (pow_pos hc 2)).mp hgSq_ge2).trans_eq (mul_comm _ _)
    calc Real.exp (c - c ^ 2 * g ^ 2)
        ≤ Real.exp (-Real.log (8 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (8 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 8 := by field_simp
  have hpole_le : Real.exp (2 * c - (2 * Real.pi * a - ρ)) ≤ δ / 8 := by
    calc Real.exp (2 * c - (2 * Real.pi * a - ρ))
        ≤ Real.exp (-Real.log (8 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (8 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 8 := by field_simp
  have hlog_ec : Real.log (8 * Real.exp c / δ) = c + Real.log (8 / δ) := by
    rw [show 8 * Real.exp c / δ = Real.exp c * (8 / δ) by ring,
      Real.log_mul (Real.exp_ne_zero c) (by positivity), Real.log_exp]
  have hlog_ec_pos : 0 < Real.log (8 * Real.exp c / δ) := by rw [hlog_ec]; linarith
  have htail_le :
      ‖(∑' k : ℤ, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) - VK‖ ≤ δ / 4 := by
    have hUreal : ∀ x : ℝ, ‖U (x : ℂ)‖ ≤ 1 := fun x => by simpa using hU (x : ℂ)
    let f : ℤ → E := fun k => gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)
    have hf_norm : Summable (fun k : ℤ => ‖f k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by dsimp [f]; rw [norm_smul]; exact (mul_le_mul_of_nonneg_left (hUreal _) (norm_nonneg _)).trans_eq (mul_one _))
        hgw.1
    have hsplit : (∑' k : ℤ, f k) - VK =
        ∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : E) else f k := by
      have h1 : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) K then f k else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) K) fun k hk => by simp [hk]
      have hsum_eq : (∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then f k else 0) = VK := by
        rw [tsum_eq_sum (s := Finset.Icc (-(K : ℤ)) K) (fun k hk => by simp [hk])]
        exact Finset.sum_congr rfl fun k hk => by simp [hk, f]
      rw [← hsum_eq, ← hf_norm.of_norm.tsum_sub h1]
      refine tsum_congr fun k => by split_ifs <;> simp
    rw [hsplit]
    have hsum_ite : Summable (fun k : ℤ => ‖if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : E) else f k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by
          by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
          · simp only [hk, ↓reduceIte, norm_zero, norm_nonneg]
          · simp only [hk, ↓reduceIte]; exact le_rfl) hf_norm
    have hsum_wite : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : ℝ) else ‖gaussianWeight c g a k‖) :=
      Summable.of_nonneg_of_le
        (fun k => by
          by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
          · simp only [hk, ↓reduceIte, le_rfl]
          · simp only [hk, ↓reduceIte, norm_nonneg])
        (fun k => by
          by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
          · simp only [hk, ↓reduceIte, norm_nonneg]
          · simp only [hk, ↓reduceIte, le_rfl]) hgw.1
    have hnorm_le : ‖∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : E) else f k‖ ≤
        2 * Real.exp c * Real.exp (-((K : ℝ) / a) ^ 2 / (4 * g ^ 2)) := by
      refine ((norm_tsum_le_tsum_norm hsum_ite).trans (hsum_ite.tsum_le_tsum (fun k => ?_) hsum_wite)).trans (hgw.2.2 K)
      split_ifs
      · simp
      · dsimp [f]; rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (hUreal _) (norm_nonneg _)).trans_eq (mul_one _)
    refine hnorm_le.trans ?_
    have hK_ge : 2 * a * g * Real.sqrt (Real.log (8 * Real.exp c / δ)) ≤ (K : ℝ) := Nat.le_ceil _
    have hKa_ge : 2 * g * Real.sqrt (Real.log (8 * Real.exp c / δ)) ≤ (K : ℝ) / a := by
      rw [le_div_iff₀ ha_pos]; linarith
    have hsq_ge : 4 * g ^ 2 * Real.log (8 * Real.exp c / δ) ≤ ((K : ℝ) / a) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hKa_ge 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hlog_ec_pos.le] at h1
      linarith
    have hdiv_ge : Real.log (8 * Real.exp c / δ) ≤ ((K : ℝ) / a) ^ 2 / (4 * g ^ 2) :=
      (le_div_iff₀ (by positivity : 0 < 4 * g ^ 2)).mpr (by linarith)
    calc 2 * Real.exp c * Real.exp (-((K : ℝ) / a) ^ 2 / (4 * g ^ 2))
        ≤ 2 * Real.exp c * Real.exp (-Real.log (8 * Real.exp c / δ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [neg_div]; linarith
      _ = 2 * Real.exp c * (8 * Real.exp c / δ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 4 := by field_simp [Real.exp_ne_zero c]; ring
  have htot_err : ‖U (-Complex.I) - VK‖ ≤ δ := by
    have heq : U (-Complex.I) - VK =
        ((∑' k : ℤ, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) - VK) -
          ((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I +
          (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) - ((2 * c * g ^ 2 : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) + ((2 * c * g ^ 2 : ℝ) : ℂ) * Complex.I)) := by
      dsimp only at hC10
      rw [show ((∑' k : ℤ, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) - VK) -
          ((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I +
          (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) - ((2 * c * g ^ 2 : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) + ((2 * c * g ^ 2 : ℝ) : ℂ) * Complex.I)) =
          ((∑' k : ℤ, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) - VK) -
          ((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I +
          ((∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) - ((2 * c * g ^ 2 : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) + ((2 * c * g ^ 2 : ℝ) : ℂ) * Complex.I))) by abel,
        ← hC10]
      abel
    rw [heq]
    have h1 := norm_sub_le
      (((∑' k : ℤ, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) - VK) -
        ((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I +
        (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) - ((2 * c * g ^ 2 : ℝ) : ℂ) * Complex.I)))
      (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) + ((2 * c * g ^ 2 : ℝ) : ℂ) * Complex.I))
    have h2 := norm_add_le
      (((∑' k : ℤ, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) - VK) -
        ((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I)
      (∫ x : ℝ, gaussianIntegrand c g a U ((x : ℂ) - ((2 * c * g ^ 2 : ℝ) : ℂ) * Complex.I))
    have h3 := norm_sub_le
      ((∑' k : ℤ, gaussianWeight c g a k • U (((k : ℝ) / a : ℝ) : ℂ)) - VK)
      (((Real.exp (2 * c - 2 * Real.pi * a) : ℝ) : ℂ) • U Complex.I)
    linarith [htail_le, hedges.2.2.1, hedges.2.2.2.1, hedges.2.2.2.2, hedge_le, hpole_le]
  have hwt_le : (∑' k : ℤ, ‖gaussianWeight c g a k‖) ≤ 2 * Real.exp c := by
    have hlt : Real.exp (-2 * Real.pi * a) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    calc ∑' k : ℤ, ‖gaussianWeight c g a k‖
        ≤ Real.exp c * (1 + Real.exp (-2 * Real.pi * a)) := hgw.2.1
      _ ≤ Real.exp c * 2 := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos c).le
      _ = 2 * Real.exp c := by ring
  have hKa : (K : ℝ) / a ≤
      (2 * Real.sqrt (max (1 / c) ((c + 1) / c ^ 2)) * Real.sqrt (1 + c) + 1) * Real.log (8 / δ) := by
    have hK_lt : (K : ℝ) < 2 * a * g * Real.sqrt (Real.log (8 * Real.exp c / δ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hgSq_le : gSq ≤ max (1 / c) ((c + 1) / c ^ 2) * Real.log (8 / δ) := by
      refine max_le ?_ ?_
      · have : 1 / c ≤ max (1 / c) ((c + 1) / c ^ 2) := le_max_left _ _
        nlinarith [show (0 : ℝ) < 1 / c by positivity]
      · have h1 : (c + Real.log (8 / δ)) / c ^ 2 ≤ ((c + 1) / c ^ 2) * Real.log (8 / δ) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by nlinarith) (pow_pos hc 2).le
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
    have hg_le : g ≤ Real.sqrt (max (1 / c) ((c + 1) / c ^ 2)) * Real.sqrt (Real.log (8 / δ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hgSq_le
    have hlog_le : Real.sqrt (Real.log (8 * Real.exp c / δ)) ≤
        Real.sqrt (1 + c) * Real.sqrt (Real.log (8 / δ)) := by
      rw [← Real.sqrt_mul (by positivity), hlog_ec]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hprod : g * Real.sqrt (Real.log (8 * Real.exp c / δ)) ≤
        (Real.sqrt (max (1 / c) ((c + 1) / c ^ 2)) * Real.sqrt (1 + c)) * Real.log (8 / δ) := by
      calc g * Real.sqrt (Real.log (8 * Real.exp c / δ))
          ≤ (Real.sqrt (max (1 / c) ((c + 1) / c ^ 2)) * Real.sqrt (Real.log (8 / δ))) *
              (Real.sqrt (1 + c) * Real.sqrt (Real.log (8 / δ))) :=
            mul_le_mul hg_le hlog_le (Real.sqrt_nonneg _) (by positivity)
        _ = (Real.sqrt (max (1 / c) ((c + 1) / c ^ 2)) * Real.sqrt (1 + c)) *
              (Real.sqrt (Real.log (8 / δ)) ^ 2) := by ring
        _ = (Real.sqrt (max (1 / c) ((c + 1) / c ^ 2)) * Real.sqrt (1 + c)) * Real.log (8 / δ) := by
            rw [Real.sq_sqrt (by linarith)]
    rw [div_le_iff₀ ha_pos]
    have h1a : (1 : ℝ) ≤ a * Real.log (8 / δ) := by nlinarith
    nlinarith
  exact ⟨htot_err, hwt_le, hKa⟩

end CBMD
end Qatlib.Papers.Cbmd26.Results
