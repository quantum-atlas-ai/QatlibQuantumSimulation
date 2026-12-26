/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.MetricLossEquivalenceComp
public import Qatlib.Concepts.Math.Analysis.LaurentPolys.ProfileFftBound.CanonicalComplementFFTConsumers
public import QatlibQuantumSimulation.Papers.CompQSPBernt25.MainResults.FftGrid

@[expose] public section

/-!
# Uniform `O((d / δ)(1 + log(1/δ) + log(1/η)))` autocorrelation-loss scaling for Algorithm 1

Resolves the degree-uniformity question noted on p. 12 of
[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2):
for Algorithm 1 targeting the autocorrelation loss `Φ̃(P, Q̃_{2,N}) < η` (Eq. 4.2),
a power-of-two FFT dimension `N = 2^m` satisfies

`N = O((d / δ) · (1 + log(1/δ) + log(1/η)))`

uniformly in `d ≥ 1`, `δ ∈ (0, 1)`, and `η ∈ (0, 1)`, with **no** `log d` factor.

## Proof outline
1. **Annulus Parseval**: Cauchy deformation of the logarithmic residual
   `S(z) = log(1 - P(z)P*(1/z))` to `|z| = r` together with Bessel's inequality yields
   `∑_k |a_k|^2 r^{±2k} ≤ M^2` (`M = log(1/δ)`), eliminating the `1/(r - 1)` geometric-sum
   loss from pointwise `ℓ^1` tail bounds.
2. **Discrete `ℓ^2` log-projection error**: Grouping frequencies modulo `N = 2K` and applying
   weighted Cauchy–Schwarz across aliasing shifts gives
   `N⁻¹ ∑_j |E_j - L_j|^2 ≤ 16 M^2 r^{-2K}` whenever `r^K ≥ 2`.
3. **Uniform grid control of `Re(E_j)`**: Since `2 Re(E_j) = log(1 - |P(ω^j)|^2) + Re(A_K (-1)^j)`
   and `|A_K| ≤ (8/3) M r^{-K}`, choosing `r^K ≥ max(2, 2M)` forces `Re(E_j) ≤ 2/3 < 1`,
   giving `|e_j| ≤ 3 |E_j - L_j|` and `|e_j| ≤ 4` for `e_j = exp(E_j) - Q(ω^j)`.
4. **De la Vallée Poussin + elementary M. Riesz `L^4` inequality**: Interpolating `e_j` via
   Fejér kernels `K_K, K_{2K}` and applying the holomorphic identity `∫ (u + iv)^4 = 0` bounds
   `‖Q̃_{2,N} - Q‖_{L^4(𝕋)}^4 ≤ C · N⁻¹ ∑_j |e_j|^4`.
5. **Parseval for `Φ̃`**: Combining the `L^2` and `L^4` bounds on `Δ = Q̃_{2,N} - Q` yields
   `Φ̃(P, Q̃_{2,N}) ≤ 400000 · M r^{-K}`, from which the `log d`-free threshold follows.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Polynomial Complex MeasureTheory
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.ProfileFftBound
open scoped BigOperators

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-! ### Part 1: Elementary trigonometric integrals, Parseval, and Bessel -/

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * I) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [ite_eq_right hm]
    have hmi : (m : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) I_ne_zero
    let F : ℝ → ℂ := fun θ => Complex.exp ((m : ℂ) * (θ : ℂ) * I) / ((m : ℂ) * I)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp ((m : ℂ) * (θ : ℂ) * I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => ((m : ℂ) * I) * (x : ℂ)) (((m : ℂ) * I) * 1) θ :=
        h1.const_mul ((m : ℂ) * I)
      have h3 : HasDerivAt (fun x : ℝ => (m : ℂ) * (x : ℂ) * I) ((m : ℂ) * I) θ := by
        convert h2 using 1
        · ext x; ring
        · ring
      have h4 : HasDerivAt (fun x : ℝ => Complex.exp ((m : ℂ) * (x : ℂ) * I))
          (Complex.exp ((m : ℂ) * (θ : ℂ) * I) * ((m : ℂ) * I)) θ := h3.cexp
      have h5 := h4.div_const ((m : ℂ) * I)
      convert h5 using 1
      field_simp [hmi]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((m : ℂ) * (θ : ℂ) * I))
        volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have h2pi : Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ)) * I) = 1 := by
      have heq : (m : ℂ) * (2 * (Real.pi : ℂ)) * I = (m : ℂ) * (2 * Real.pi * I) := by ring
      rw [heq, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    push_cast
    rw [h2pi]
    simp

private lemma integral_exp_int_mul_I_shift (m : ℤ) (α : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((m : ℂ) * ((θ - α : ℝ) : ℂ) * I) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have hfac : ∀ θ : ℝ, Complex.exp ((m : ℂ) * ((θ - α : ℝ) : ℂ) * I) =
      Complex.exp (-((m : ℂ) * (α : ℂ) * I)) * Complex.exp ((m : ℂ) * (θ : ℂ) * I) := by
    intro θ
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hfac, intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
  split_ifs with hm
  · subst hm; simp
  · simp

private lemma trigPoly_l2_eq_sum_sq (s : Finset ℤ) (c : ℤ → ℂ) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖∑ k ∈ s, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * I)‖ ^ 2 =
      ∑ k ∈ s, ‖c k‖ ^ 2 := by
  let f : ℝ → ℂ := fun θ => ∑ k ∈ s, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * I)
  have hnorm_sq : ∀ θ : ℝ, ‖f θ‖ ^ 2 = (f θ * star (f θ)).re := by
    intro θ
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2 = _
  simp_rw [hnorm_sq]
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hprod_int : IntervalIntegrable (fun θ => f θ * star (f θ)) volume 0 (2 * Real.pi) :=
    (hf_cont.mul (continuous_star.comp hf_cont)).intervalIntegrable 0 (2 * Real.pi)
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.reCLM (f θ * star (f θ)) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm hprod_int]
  have hexpand : ∀ θ : ℝ, f θ * star (f θ) =
      ∑ k ∈ s, ∑ l ∈ s, (c k * star (c l)) * Complex.exp (((k - l : ℤ) : ℂ) * (θ : ℂ) * I) := by
    intro θ
    dsimp [f]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hstar_exp : star (Complex.exp ((l : ℂ) * (θ : ℂ) * I)) =
        Complex.exp (-((l : ℂ) * (θ : ℂ) * I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    rw [map_mul, ← Complex.star_def, hstar_exp]
    calc
      c k * Complex.exp ((k : ℂ) * (θ : ℂ) * I) * (star (c l) * Complex.exp (-((l : ℂ) * (θ : ℂ) * I)))
          = (c k * star (c l)) * (Complex.exp ((k : ℂ) * (θ : ℂ) * I) * Complex.exp (-((l : ℂ) * (θ : ℂ) * I))) := by
            ring
      _ = (c k * star (c l)) * Complex.exp (((k - l : ℤ) : ℂ) * (θ : ℂ) * I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hint_eq : ∫ θ in (0 : ℝ)..2 * Real.pi, f θ * star (f θ) =
      ∑ k ∈ s, (c k * star (c k)) * ((2 * Real.pi : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk
          rw [ite_eq_right (sub_ne_zero.mpr hlk.symm), mul_zero]
        · intro hk'; exact absurd hk hk'
      · intro l _; exact (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    · intro k _
      exact (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  change (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, f θ * star (f θ)).re = _
  rw [hint_eq, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  field_simp [h2pi]

private lemma trigPoly_bessel_inequality (g : ℝ → ℂ) (hg : Continuous g) (s : Finset ℤ) :
    let c := fun k : ℤ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, g θ * Complex.exp (-((k : ℂ) * (θ : ℂ) * I))
    ∑ k ∈ s, ‖c k‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g θ‖ ^ 2 := by
  intro c
  let p : ℝ → ℂ := fun θ => ∑ k ∈ s, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * I)
  have hp_cont : Continuous p := by dsimp [p]; fun_prop
  have hnn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g θ - p θ‖ ^ 2 := by
    refine mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) ?_
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le (fun _ _ => sq_nonneg _)
  have hexp : ∀ θ : ℝ, ‖g θ - p θ‖ ^ 2 =
      ‖g θ‖ ^ 2 + ‖p θ‖ ^ 2 - 2 * (g θ * star (p θ)).re := by
    intro θ
    have h1 : ‖g θ - p θ‖ ^ 2 = ((g θ - p θ) * star (g θ - p θ)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h2 : ‖g θ‖ ^ 2 = (g θ * star (g θ)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h3 : ‖p θ‖ ^ 2 = (p θ * star (p θ)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h4 : (p θ * star (g θ)).re = (g θ * star (p θ)).re := by
      have : p θ * star (g θ) = star (g θ * star (p θ)) := by
        rw [star_mul', star_star, mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    rw [h1, h2, h3, star_sub, sub_mul, mul_sub, mul_sub]
    simp only [Complex.sub_re]
    linarith [h4]
  have hcross : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (g θ * star (p θ)).re =
      ∑ k ∈ s, ‖c k‖ ^ 2 := by
    have hprod_int : IntervalIntegrable (fun θ => g θ * star (p θ)) volume 0 (2 * Real.pi) :=
      (hg.mul (continuous_star.comp hp_cont)).intervalIntegrable 0 (2 * Real.pi)
    change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.reCLM (g θ * star (p θ)) = _
    rw [Complex.reCLM.intervalIntegral_comp_comm hprod_int]
    have hterm : ∀ θ : ℝ, g θ * star (p θ) =
        ∑ k ∈ s, star (c k) * (g θ * Complex.exp (-((k : ℂ) * (θ : ℂ) * I))) := by
      intro θ
      dsimp [p]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hstar_exp : star (Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
          Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp [Complex.conj_ofReal]
      rw [map_mul, ← Complex.star_def, hstar_exp]; ring
    have hint_eq : ∫ θ in (0 : ℝ)..2 * Real.pi, g θ * star (p θ) =
        ∑ k ∈ s, star (c k) * (((2 * Real.pi : ℝ) : ℂ) * c k) := by
      simp_rw [hterm]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul]
        congr 1
        dsimp [c]
        have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
        rw [mul_inv_cancel_left₀ h2pi]
      · intro k _
        exact (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    change (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, g θ * star (p θ)).re = _
    rw [hint_eq, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : star (c k) * (((2 * Real.pi : ℝ) : ℂ) * c k) =
        ((2 * Real.pi * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      have : star (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        star (c k) * (((2 * Real.pi : ℝ) : ℂ) * c k) = ((2 * Real.pi : ℝ) : ℂ) * (star (c k) * c k) := by ring
        _ = ((2 * Real.pi : ℝ) : ℂ) * ((‖c k‖ ^ 2 : ℝ) : ℂ) := by rw [this]
        _ = ((2 * Real.pi * ‖c k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hmul, Complex.ofReal_re]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [h2pi]
  have hint_g : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  have hint_p : IntervalIntegrable (fun θ => ‖p θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  have hint_c : IntervalIntegrable (fun θ => 2 * (g θ * star (p θ)).re) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  have hsplit : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g θ - p θ‖ ^ 2 =
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g θ‖ ^ 2) +
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖p θ‖ ^ 2) -
      2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (g θ * star (p θ)).re) := by
    simp_rw [hexp]
    rw [intervalIntegral.integral_sub (hint_g.add hint_p) hint_c,
      intervalIntegral.integral_add hint_g hint_p, intervalIntegral.integral_const_mul,
      mul_sub, mul_add, mul_left_comm (2 * Real.pi)⁻¹ 2]
  have hp_l2 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖p θ‖ ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 :=
    trigPoly_l2_eq_sum_sq s c
  linarith [hnn, hsplit, hp_l2, hcross]

/-! ### Part 2: Annulus Parseval for the logarithmic residual -/

local instance uniformPeriodPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma fourierCoeff_logResidual_eq_circle_integral (P : Polynomial ℂ) (k : ℤ) :
    fourierCoeff (T := 2 * Real.pi)
      (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ)) k =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          canonicalComplementLogResidual P (Complex.exp ((θ : ℂ) * I)) *
            Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) := by
  have hc (θ : ℝ) : (AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) : ℂ) =
      Complex.exp ((θ : ℂ) * I) := by
    rw [← fourier_one, fourier_coe_apply]
    congr 1; push_cast; field_simp [Real.pi_ne_zero]
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, Complex.real_smul]
  simp only [zero_add, one_div, Complex.ofReal_inv]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [smul_eq_mul, fourier_coe_apply]
  rw [hc, mul_comm]
  congr 1
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

private lemma annulus_logResidual_fourier_scale (P : Polynomial ℂ) (d : ℕ) (δ r : ℝ)
    (hp : P.natDegree ≤ d) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : 1 ≤ r) (hrc : r ^ d * (1 - δ) ≤ 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ) (k : ℤ) :
    ((r : ℂ) ^ k) *
      fourierCoeff (T := 2 * Real.pi)
        (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ)) k =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          canonicalComplementLogResidual P ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) *
            Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) := by
  have hr0 : 0 < r := by linarith
  have hi1 : 1 / r ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hr
  let f : ℂ → ℂ := fun z => z ^ (-(k + 1)) * canonicalComplementLogResidual P z
  have hd (z : ℂ) (hz1 : 1 ≤ ‖z‖) (hzr : ‖z‖ ≤ r) : DifferentiableAt ℂ f z := by
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    exact (differentiableAt_zpow.mpr (Or.inl hz0)).mul
      (canonicalComplementLogResidual_differentiable P d δ r hp hδ hδ1 hr hrc hP z
        (hi1.trans hz1) hzr)
  have hc : ContinuousOn f (Metric.closedBall 0 r \ Metric.ball 0 1) := by
    intro z hz
    have hz' : ‖z‖ ≤ r ∧ 1 ≤ ‖z‖ := by
      simpa only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
        not_lt] using hz
    exact (hd z hz'.2 hz'.1).continuousAt.continuousWithinAt
  have hdeform : (∮ z in C(0, r), f z) = ∮ z in C(0, 1), f z := by
    apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      (by norm_num : (0 : ℝ) < 1) hr Set.countable_empty hc
    intro z hz
    have hz' : ‖z‖ < r ∧ 1 < ‖z‖ := by
      simpa only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
        Set.mem_empty_iff_false, not_false_eq_true, and_true, not_le] using hz
    exact hd z hz'.2.le hz'.1.le
  have h1 : (∮ z in C(0, 1), f z) =
      I * ∫ θ in (0 : ℝ)..2 * Real.pi,
        canonicalComplementLogResidual P (Complex.exp ((θ : ℂ) * I)) *
          Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [f, deriv_circleMap, circleMap_zero, Complex.ofReal_one, one_mul, smul_eq_mul]
    have hpow : Complex.exp ((θ : ℂ) * I) ^ (-(k + 1)) * Complex.exp ((θ : ℂ) * I) =
        Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) := by
      rw [← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      (Complex.exp ((θ : ℂ) * I) * I) *
          (Complex.exp ((θ : ℂ) * I) ^ (-(k + 1)) *
            canonicalComplementLogResidual P (Complex.exp ((θ : ℂ) * I)))
          = I * (canonicalComplementLogResidual P (Complex.exp ((θ : ℂ) * I)) *
              (Complex.exp ((θ : ℂ) * I) ^ (-(k + 1)) * Complex.exp ((θ : ℂ) * I))) := by ring
      _ = _ := by rw [hpow]
  have hr_int : (∮ z in C(0, r), f z) =
      I * ((r : ℂ) ^ (-k)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        canonicalComplementLogResidual P ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) *
          Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [f, deriv_circleMap, circleMap_zero, smul_eq_mul]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hexp_ne : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have hzpow_mul : ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ (-(k + 1)) =
        (r : ℂ) ^ (-(k + 1)) * Complex.exp ((θ : ℂ) * I) ^ (-(k + 1)) :=
      mul_zpow (r : ℂ) (Complex.exp ((θ : ℂ) * I)) (-(k + 1))
    have hrpow : (r : ℂ) ^ (-(k + 1)) * (r : ℂ) = (r : ℂ) ^ (-k) := by
      rw [← zpow_add_one₀ hrC]
      congr 1; ring
    have hepow : Complex.exp ((θ : ℂ) * I) ^ (-(k + 1)) * Complex.exp ((θ : ℂ) * I) =
        Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) := by
      rw [← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hzpow_mul]
    calc
      ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
          ((r : ℂ) ^ (-(k + 1)) * Complex.exp ((θ : ℂ) * I) ^ (-(k + 1)) *
            canonicalComplementLogResidual P ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))
          = I * ((r : ℂ) ^ (-(k + 1)) * (r : ℂ)) *
              (canonicalComplementLogResidual P ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) *
                (Complex.exp ((θ : ℂ) * I) ^ (-(k + 1)) * Complex.exp ((θ : ℂ) * I))) := by ring
      _ = _ := by rw [hrpow, hepow]
  rw [fourierCoeff_logResidual_eq_circle_integral]
  have hEq : I * ((r : ℂ) ^ (-k)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
      canonicalComplementLogResidual P ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) *
        Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) =
      I * ∫ θ in (0 : ℝ)..2 * Real.pi,
        canonicalComplementLogResidual P (Complex.exp ((θ : ℂ) * I)) *
          Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) := by
    rw [← hr_int, ← h1, hdeform]
  have hEq2 : ((r : ℂ) ^ (-k)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
      canonicalComplementLogResidual P ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) *
        Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        canonicalComplementLogResidual P (Complex.exp ((θ : ℂ) * I)) *
          Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    simpa [mul_assoc] using hEq
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  rw [← hEq2]
  have hcancel : (r : ℂ) ^ k * (r : ℂ) ^ (-k) = 1 := by
    rw [← zpow_add₀ hrC, add_neg_cancel, zpow_zero]
  calc
    (r : ℂ) ^ k * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((r : ℂ) ^ (-k) * ∫ θ in (0 : ℝ)..2 * Real.pi,
          canonicalComplementLogResidual P ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) *
            Complex.exp (-((k : ℂ) * (θ : ℂ) * I))))
        = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((r : ℂ) ^ k * (r : ℂ) ^ (-k)) *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              canonicalComplementLogResidual P ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) *
                Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) := by ring
    _ = _ := by rw [hcancel, mul_one]

private lemma annulus_logResidual_parseval_pos (P : Polynomial ℂ) (d : ℕ) (δ r : ℝ)
    (hp : P.natDegree ≤ d) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : 1 ≤ r) (hrc : r ^ d * (1 - δ) ≤ 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ) (s : Finset ℤ) :
    let a := fourierCoeff (T := 2 * Real.pi)
      (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ))
    ∑ k ∈ s, ‖a k‖ ^ 2 * (r ^ k) ^ 2 ≤ (Real.log (1 / δ)) ^ 2 := by
  intro a
  have hr0 : 0 < r := by linarith
  have hi1 : 1 / r ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hr
  let g : ℝ → ℂ := fun θ => canonicalComplementLogResidual P ((r : ℂ) * Complex.exp ((θ : ℂ) * I))
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hdiff := canonicalComplementLogResidual_differentiable P d δ r hp hδ hδ1 hr hrc hP
      ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) (by rw [hnorm]; exact hi1.trans hr) (by rw [hnorm])
    exact hdiff.continuousAt.comp
      (f := fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * I)) (by fun_prop)
  have hbessel := trigPoly_bessel_inequality g hg_cont s
  have hterm : ∀ k ∈ s, ‖a k‖ ^ 2 * (r ^ k) ^ 2 =
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, g θ * Complex.exp (-((k : ℂ) * (θ : ℂ) * I))‖ ^ 2 := by
    intro k _
    rw [← annulus_logResidual_fourier_scale P d δ r hp hδ hδ1 hr hrc hP k, norm_mul, norm_zpow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    ring
  rw [Finset.sum_congr rfl hterm]
  refine hbessel.trans ?_
  have hM0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
  have hg_bd : ∀ θ : ℝ, ‖g θ‖ ^ 2 ≤ (Real.log (1 / δ)) ^ 2 := by
    intro θ
    have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hle : ‖g θ‖ ≤ Real.log (1 / δ) := by
      dsimp [g]
      rw [canonicalComplementLogResidual_eq]
      exact canonicalComplement_annulus_log_bound P d δ r hp hδ hδ1 hr hrc hP _
        (by rw [hnorm]; exact hi1.trans hr) (by rw [hnorm])
    nlinarith [norm_nonneg (g θ)]
  have hint_le : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g θ‖ ^ 2 ≤
      ∫ _θ in (0 : ℝ)..2 * Real.pi, (Real.log (1 / δ)) ^ 2 :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
      intervalIntegrable_const (fun θ _ => hg_bd θ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
  have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi * (Real.log (1 / δ)) ^ 2) = (Real.log (1 / δ)) ^ 2 := by
    field_simp [Real.two_pi_pos.ne']
  exact hmul.trans_eq hcancel

private lemma fourierCoeff_logResidual_neg (P : Polynomial ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ) (k : ℤ) :
    fourierCoeff (T := 2 * Real.pi)
      (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ)) (-k) =
      star (fourierCoeff (T := 2 * Real.pi)
        (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ)) k) := by
  have hreal : ∀ x : AddCircle (2 * Real.pi),
      star (canonicalComplementLogResidual P (x.toCircle : ℂ)) =
        canonicalComplementLogResidual P (x.toCircle : ℂ) := by
    intro x
    rw [canonicalComplementLogResidual_circle P δ hδ hδ1 hP _ x.toCircle.norm_coe]
    simp
  unfold fourierCoeff
  rw [Complex.star_def, ← integral_conj]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [smul_eq_mul, map_mul, ← fourier_neg, neg_neg]
    rw [← Complex.star_def, hreal]

private lemma annulus_logResidual_parseval_neg (P : Polynomial ℂ) (d : ℕ) (δ r : ℝ)
    (hp : P.natDegree ≤ d) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : 1 ≤ r) (hrc : r ^ d * (1 - δ) ≤ 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ) (s : Finset ℤ) :
    let a := fourierCoeff (T := 2 * Real.pi)
      (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ))
    ∑ k ∈ s, ‖a k‖ ^ 2 * (r ^ (-k)) ^ 2 ≤ (Real.log (1 / δ)) ^ 2 := by
  intro a
  let s' : Finset ℤ := s.image (fun k => -k)
  have hsum : ∑ k ∈ s, ‖a k‖ ^ 2 * (r ^ (-k)) ^ 2 = ∑ m ∈ s', ‖a m‖ ^ 2 * (r ^ m) ^ 2 := by
    dsimp [s']
    rw [Finset.sum_image (fun x _ y _ hxy => neg_inj.mp hxy)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show a (-k) = star (a k) from fourierCoeff_logResidual_neg P δ hδ hδ1 hP k, norm_star]
  rw [hsum]
  exact annulus_logResidual_parseval_pos P d δ r hp hδ hδ1 hr hrc hP s'

/-! ### Part 3: Discrete Parseval, `ℓ^2` log-projection error, and uniform grid bound on `Re(E_j)` -/

private lemma root_orthogonality_fin (N : ℕ) (hN : 0 < N) (k : ℤ) :
    let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * I)
    (∑ j : Fin N, ω ^ (k * (j.val : ℤ))) = if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  intro ω
  have hω : IsPrimitiveRoot ω N := by
    convert Complex.isPrimitiveRoot_exp N hN.ne' using 1
    dsimp [ω]; congr 1; push_cast; ring
  have hpow : ∀ j : ℕ, ω ^ (k * (j : ℤ)) = (ω ^ k) ^ j := fun j => by
    rw [← zpow_natCast (ω ^ k), ← zpow_mul]
  simp_rw [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (ω ^ k) ^ j) N]
  by_cases hk : (N : ℤ) ∣ k
  · rw [ite_eq_left hk, (hω.zpow_eq_one_iff_dvd k).mpr hk]
    simp
  · rw [ite_eq_right hk, geom_sum_eq]
    · have he : (ω ^ k) ^ N = 1 := by
        rw [← zpow_natCast (ω ^ k), ← zpow_mul, mul_comm, zpow_mul, hω.zpow_eq_one]
        simp
      rw [he, sub_self, zero_div]
    · exact fun he => hk ((hω.zpow_eq_one_iff_dvd k).mp he)

private lemma discrete_parseval (N : ℕ) (hN : 0 < N) (c : Fin N → ℂ) :
    let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * I)
    (N : ℝ)⁻¹ * ∑ j : Fin N, ‖∑ q : Fin N, c q * ω ^ (q.val * j.val)‖ ^ 2 =
      ∑ q : Fin N, ‖c q‖ ^ 2 := by
  intro ω
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; norm_num)
  have hω_star : star ω = ω⁻¹ := by
    have hmul : ω * star ω = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  have hsumC : (∑ j : Fin N,
      (∑ q : Fin N, c q * ω ^ (q.val * j.val)) *
        star (∑ r : Fin N, c r * ω ^ (r.val * j.val))) =
      (N : ℂ) * ∑ q : Fin N, c q * star (c q) := by
    have hexpand : ∀ j : Fin N,
        (∑ q : Fin N, c q * ω ^ (q.val * j.val)) *
          star (∑ r : Fin N, c r * ω ^ (r.val * j.val)) =
        ∑ q : Fin N, ∑ r : Fin N,
          (c q * star (c r)) * ω ^ (((q.val : ℤ) - (r.val : ℤ)) * (j.val : ℤ)) := by
      intro j
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [star_mul', star_pow, hω_star, inv_pow, ← zpow_natCast ω (q.val * j.val),
        ← zpow_natCast ω (r.val * j.val), ← zpow_neg]
      calc
        c q * ω ^ ((q.val * j.val : ℕ) : ℤ) * (star (c r) * ω ^ (-((r.val * j.val : ℕ) : ℤ)))
            = (c q * star (c r)) * (ω ^ ((q.val * j.val : ℕ) : ℤ) * ω ^ (-((r.val * j.val : ℕ) : ℤ))) := by ring
        _ = (c q * star (c r)) * ω ^ (((q.val : ℤ) - (r.val : ℤ)) * (j.val : ℤ)) := by
            rw [← zpow_add₀ hω0]; congr 2; push_cast; ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single q]
    · simp only [sub_self, zero_mul, zpow_zero, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    · intro r _ hrq
      rw [← Finset.mul_sum, root_orthogonality_fin N hN ((q.val : ℤ) - (r.val : ℤ))]
      have hndvd : ¬ ((N : ℤ) ∣ (q.val : ℤ) - (r.val : ℤ)) := by
        intro hdvd
        obtain ⟨t, ht⟩ := hdvd
        have hq := q.isLt
        have hr := r.isLt
        have hne : q.val ≠ r.val := fun h => hrq (Fin.ext h).symm
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · nlinarith
        · omega
        · nlinarith
      rw [ite_eq_right hndvd, mul_zero]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hre : (∑ j : Fin N, ‖∑ q : Fin N, c q * ω ^ (q.val * j.val)‖ ^ 2) =
      (N : ℝ) * ∑ q : Fin N, ‖c q‖ ^ 2 := by
    have h1 := congrArg Complex.re hsumC
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) from (Complex.ofReal_natCast N).symm,
      Complex.re_ofReal_mul] at h1
    simp only [Complex.re_sum] at h1
    have hlhs : ∀ j : Fin N,
        ((∑ q : Fin N, c q * ω ^ (q.val * j.val)) *
          star (∑ r : Fin N, c r * ω ^ (r.val * j.val))).re =
        ‖∑ q : Fin N, c q * ω ^ (q.val * j.val)‖ ^ 2 := fun j => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hrhs : ∀ q : Fin N, (c q * star (c q)).re = ‖c q‖ ^ 2 := fun q => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [Finset.sum_congr rfl fun j _ => hlhs j, Finset.sum_congr rfl fun q _ => hrhs q] at h1
    exact h1
  rw [hre]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNR]

private lemma discrete_parseval_dft (N : ℕ) (hN : 0 < N) (f : Fin N → ℂ) :
    let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * I)
    let fhat := fun q : Fin N => (N : ℂ)⁻¹ * ∑ j : Fin N, f j * ω ^ (-((q.val : ℤ) * (j.val : ℤ)))
    ∑ q : Fin N, ‖fhat q‖ ^ 2 = (N : ℝ)⁻¹ * ∑ j : Fin N, ‖f j‖ ^ 2 := by
  intro ω fhat
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; norm_num)
  have hinv : ∀ j : Fin N, ∑ q : Fin N, fhat q * ω ^ (q.val * j.val) = f j := by
    intro j
    dsimp [fhat]
    have hinner : ∀ l : Fin N,
        ∑ q : Fin N, f l * (ω ^ (-((q.val : ℤ) * (l.val : ℤ))) * ω ^ (q.val * j.val)) =
        f l * (if l = j then (N : ℂ) else 0) := by
      intro l
      rw [← Finset.mul_sum]
      congr 1
      have hterm : ∀ q : Fin N,
          ω ^ (-((q.val : ℤ) * (l.val : ℤ))) * ω ^ (q.val * j.val) =
          ω ^ (((j.val : ℤ) - (l.val : ℤ)) * (q.val : ℤ)) := fun q => by
        rw [← zpow_natCast ω (q.val * j.val), ← zpow_add₀ hω0]
        congr 1; push_cast; ring
      simp_rw [hterm]
      rw [root_orthogonality_fin N hN ((j.val : ℤ) - (l.val : ℤ))]
      by_cases hlj : l = j
      · subst hlj; simp
      · rw [ite_eq_right hlj]
        have hndvd : ¬ ((N : ℤ) ∣ (j.val : ℤ) - (l.val : ℤ)) := by
          intro ⟨t, ht⟩
          have hj := j.isLt; have hl := l.isLt
          have hne : j.val ≠ l.val := fun h => hlj (Fin.ext h).symm
          rcases lt_trichotomy t 0 with hlt | rfl | hgt
          · nlinarith
          · omega
          · nlinarith
        rw [ite_eq_right hndvd]
    calc
      ∑ q : Fin N, ((N : ℂ)⁻¹ * ∑ l : Fin N, f l * ω ^ (-((q.val : ℤ) * (l.val : ℤ)))) *
          ω ^ (q.val * j.val)
          = ∑ q : Fin N, (N : ℂ)⁻¹ *
              ∑ l : Fin N, f l * (ω ^ (-((q.val : ℤ) * (l.val : ℤ))) * ω ^ (q.val * j.val)) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            exact Finset.sum_congr rfl fun l _ => by ring
      _ = (N : ℂ)⁻¹ * ∑ q : Fin N,
              ∑ l : Fin N, f l * (ω ^ (-((q.val : ℤ) * (l.val : ℤ))) * ω ^ (q.val * j.val)) :=
            (Finset.mul_sum ..).symm
      _ = (N : ℂ)⁻¹ * ∑ l : Fin N,
              ∑ q : Fin N, f l * (ω ^ (-((q.val : ℤ) * (l.val : ℤ))) * ω ^ (q.val * j.val)) := by
            congr 1; exact Finset.sum_comm
      _ = (N : ℂ)⁻¹ * ∑ l : Fin N, f l * (if l = j then (N : ℂ) else 0) := by
            congr 1; exact Finset.sum_congr rfl fun l _ => hinner l
      _ = (N : ℂ)⁻¹ * (f j * (N : ℂ)) := by
            congr 1
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj; simp [hlj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = f j := by
            have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
            field_simp [hNC]
  rw [← discrete_parseval N hN fhat]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hinv j]

/-- Elementary weighted Cauchy–Schwarz inequality for `ℤ`-indexed series:
if `α m > 0` with `∑' m, α m = 1` and `∑' m, x m ^ 2 / α m` converges, then
`(∑' m, x m) ^ 2 ≤ ∑' m, x m ^ 2 / α m` for `x m ≥ 0`. -/
private lemma tsum_sq_le_weighted_tsum (x α : ℤ → ℝ)
    (hx : ∀ m, 0 ≤ x m) (hα : ∀ m, 0 < α m)
    (hα_sum : Summable α) (hα_one : ∑' m : ℤ, α m = 1)
    (hx_sum : Summable x) (hsq_sum : Summable (fun m => x m ^ 2 / α m)) :
    (∑' m : ℤ, x m) ^ 2 ≤ ∑' m : ℤ, x m ^ 2 / α m := by
  set S : ℝ := ∑' m : ℤ, x m ^ 2 / α m
  have hS_nn : 0 ≤ S := tsum_nonneg fun m => div_nonneg (sq_nonneg _) (hα m).le
  by_cases hS0 : S = 0
  · have hx0 : ∀ m : ℤ, x m = 0 := by
      intro m
      have hle : x m ^ 2 / α m ≤ S := hsq_sum.le_tsum m (fun k _ => div_nonneg (sq_nonneg _) (hα k).le)
      rw [hS0] at hle
      have hsq0 : x m ^ 2 ≤ 0 := (div_le_iff₀ (hα m)).mp hle |> fun h => by linarith
      have : x m ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    simp [hx0, hS0]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    set t : ℝ := Real.sqrt S
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hS_pos
    have hpt : ∀ m : ℤ, x m ≤ (t / 2) * α m + (1 / (2 * t)) * (x m ^ 2 / α m) := by
      intro m
      have hαm := hα m
      have hsq : 0 ≤ (t * α m - x m) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (t * α m - x m) ^ 2 / (2 * t * α m) := div_nonneg hsq (by positivity)
      have hid : (t * α m - x m) ^ 2 / (2 * t * α m) =
          (t / 2) * α m + (1 / (2 * t)) * (x m ^ 2 / α m) - x m := by
        field_simp [ht_pos.ne', hαm.ne']
        ring
      linarith
    have hsum_le : ∑' m : ℤ, x m ≤
        ∑' m : ℤ, ((t / 2) * α m + (1 / (2 * t)) * (x m ^ 2 / α m)) :=
      hx_sum.tsum_le_tsum hpt ((hα_sum.mul_left _).add (hsq_sum.mul_left _))
    rw [(hα_sum.mul_left _).tsum_add (hsq_sum.mul_left _), tsum_mul_left, tsum_mul_left,
      hα_one, mul_one] at hsum_le
    have htsum_nn : 0 ≤ ∑' m : ℤ, x m := tsum_nonneg hx
    have hrhs : t / 2 + 1 / (2 * t) * S = t := by
      have ht2 : t ^ 2 = S := Real.sq_sqrt hS_nn
      field_simp [ht_pos.ne']
      linarith
    rw [hrhs] at hsum_le
    calc
      (∑' m : ℤ, x m) ^ 2 ≤ t ^ 2 := by nlinarith
      _ = S := Real.sq_sqrt hS_nn

private def aliasWeight (m : ℤ) : ℝ :=
  if m = 0 then (1 / 4 : ℝ)
  else if m = -1 then (1 / 4 : ℝ)
  else if 0 < m then (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m.toNat
  else (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((-m - 1).toNat)

private lemma aliasWeight_pos (m : ℤ) : 0 < aliasWeight m := by
  unfold aliasWeight
  split_ifs <;> positivity

private lemma aliasWeight_summable_and_tsum :
    Summable aliasWeight ∧ ∑' m : ℤ, aliasWeight m = 1 := by
  have hgeom : Summable (fun n : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (1 / 8 : ℝ)
    convert h using 1
    ext n; rw [pow_succ]; ring
  have hgeom_sum : ∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) := by
    have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    calc
      ∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
          = (1 / 8 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
            rw [← tsum_mul_left]; congr 1; ext n; rw [pow_succ]; ring
      _ = (1 / 8 : ℝ) * (1 - 1 / 2)⁻¹ := by rw [h]
      _ = 1 / 4 := by norm_num
  have hpos_eq : ∀ n : ℕ, aliasWeight ((n : ℤ) + 1) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    unfold aliasWeight
    have h1 : (n : ℤ) + 1 ≠ 0 := by omega
    have h2 : (n : ℤ) + 1 ≠ -1 := by omega
    have h3 : (0 : ℤ) < (n : ℤ) + 1 := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, show ((n : ℤ) + 1).toNat = n + 1 by omega]
  have hneg_eq : ∀ n : ℕ, aliasWeight (-((n : ℤ) + 2)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    unfold aliasWeight
    have h1 : -((n : ℤ) + 2) ≠ 0 := by omega
    have h2 : -((n : ℤ) + 2) ≠ -1 := by omega
    have h3 : ¬ (0 : ℤ) < -((n : ℤ) + 2) := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, show (- -((n : ℤ) + 2) - 1).toNat = n + 1 by omega]
  have hpos_sum : Summable (fun n : ℕ => aliasWeight (n : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.cast_add, Nat.cast_one, hpos_eq] using hgeom
  have hneg_sum : Summable (fun n : ℕ => aliasWeight (-(n : ℤ))) := by
    rw [← summable_nat_add_iff 2]
    simpa only [Nat.cast_add, Nat.cast_ofNat, hneg_eq] using hgeom
  have hsum : Summable aliasWeight := summable_int_iff_summable_nat_and_neg.mpr ⟨hpos_sum, hneg_sum⟩
  have hneg1_sum : Summable (fun n : ℕ => aliasWeight (-((n : ℤ) + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hneg_sum
  have htsum : ∑' m : ℤ, aliasWeight m = 1 := by
    rw [tsum_of_nat_of_neg_add_one hpos_sum hneg1_sum]
    rw [hpos_sum.tsum_eq_zero_add, hneg1_sum.tsum_eq_zero_add]
    have h0 : aliasWeight 0 = 1 / 4 := by simp [aliasWeight]
    have hm1 : aliasWeight (-1) = 1 / 4 := by simp [aliasWeight]
    have hpart1 : ∑' n : ℕ, aliasWeight (((n + 1 : ℕ) : ℤ)) = 1 / 4 := by
      simp_rw [Nat.cast_add, Nat.cast_one, hpos_eq]; exact hgeom_sum
    have hpart2 : ∑' n : ℕ, aliasWeight (-(((n + 1 : ℕ) : ℤ) + 1)) = 1 / 4 := by
      have : ∀ n : ℕ, -(((n + 1 : ℕ) : ℤ) + 1) = -((n : ℤ) + 2) := fun _ => by push_cast; ring
      simp_rw [this, hneg_eq]; exact hgeom_sum
    rw [Nat.cast_zero, zero_add, h0, hm1, hpart1, hpart2]
    norm_num
  exact ⟨hsum, htsum⟩

/-- Projection weight used in Algorithm 1 for `N = 2K`. -/
private def alg1ProjWeight (K : ℕ) (k : ℤ) : ℝ :=
  if k % (2 * K : ℕ) = 0 then 1 / 2 else if k % (2 * K : ℕ) ≤ K then 1 else 0

private def alg1OuterWeight (k : ℤ) : ℝ :=
  if k = 0 then 1 / 2 else if 0 < k then 1 else 0

private lemma alg1Weight_diff_bound (K : ℕ) (k : ℤ) :
    |alg1ProjWeight K k - alg1OuterWeight k| ≤ 1 := by
  unfold alg1ProjWeight alg1OuterWeight
  split_ifs <;> norm_num

private lemma alg1Weight_diff_low (K : ℕ) (hK : 0 < K) (k : ℤ) (hk : k.natAbs < K) :
    alg1ProjWeight K k - alg1OuterWeight k = 0 := by
  cases k with
  | ofNat n =>
    have hn : n < K := hk
    have he : (n : ℤ) % (2 * K : ℕ) = n := Int.emod_eq_of_lt (by omega) (by omega)
    change alg1ProjWeight K (n : ℤ) - alg1OuterWeight (n : ℤ) = 0
    unfold alg1ProjWeight alg1OuterWeight
    rw [he]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hne : (n : ℤ) ≠ 0 := by omega
      have hle : (n : ℤ) ≤ (K : ℤ) := by omega
      have hpos : (0 : ℤ) < (n : ℤ) := by omega
      rw [ite_eq_right hne, ite_eq_left hle, ite_eq_right hne, ite_eq_left hpos]; ring
  | negSucc n =>
    have hn : n + 1 < K := hk
    have he : (-(n + 1 : ℤ)) % (2 * K : ℕ) = (2 * K : ℕ) - (n + 1) := by
      push_cast
      rw [show -(n + 1 : ℤ) = (2 * (K : ℤ) - (n + 1)) - 2 * K by ring, Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    change alg1ProjWeight K (-(n + 1 : ℤ)) - alg1OuterWeight (-(n + 1 : ℤ)) = 0
    unfold alg1ProjWeight alg1OuterWeight
    rw [he]
    have h1 : ((2 * K : ℕ) : ℤ) - ((n : ℤ) + 1) ≠ 0 := by push_cast; omega
    have h2 : ¬ ((2 * K : ℕ) : ℤ) - ((n : ℤ) + 1) ≤ (K : ℤ) := by push_cast; omega
    have h3 : -((n : ℤ) + 1) ≠ 0 := by omega
    have h4 : ¬ (0 : ℤ) < -((n : ℤ) + 1) := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]; ring

private lemma alg1ProjWeight_filtered (K : ℕ) (hK : 0 < K) (k : ℤ) :
    (∑ l ∈ Finset.range (K + 1), if ((2 * K : ℕ) : ℤ) ∣ k - l then
      (if l = 0 then (1 / 2 : ℝ) else 1) else 0) = alg1ProjWeight K k := by
  have hN : (2 * K : ℤ) ≠ 0 := by omega
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hN)
  have hv' : k % ((2 * K : ℕ) : ℤ) = v := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hv
  have hfilter (l : ℕ) (hl : l ∈ Finset.range (K + 1)) :
      ((2 * K : ℕ) : ℤ) ∣ k - l ↔ v = l := by
    have hln : l < K + 1 := Finset.mem_range.mp hl
    have hlmod : (l : ℤ) % (2 * K : ℕ) = l := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, hv', hlmod]
    exact Nat.cast_inj
  calc
    _ = ∑ l ∈ Finset.range (K + 1), if v = l then (if l = 0 then (1 / 2 : ℝ) else 1) else 0 :=
      Finset.sum_congr rfl fun l hl => by simp only [hfilter l hl]
    _ = alg1ProjWeight K k := by
      unfold alg1ProjWeight
      rw [hv']
      simp only [Finset.sum_ite_eq, Finset.mem_range, Nat.cast_eq_zero, Nat.cast_le]
      split_ifs <;> first | rfl | omega

set_option maxHeartbeats 600000 in
/-- Discrete `L^2` bound on the log-projection error `E_j - L_j` with NO `1/(r - 1)` factor. -/
private lemma discrete_log_l2_bound
    (P : Polynomial ℂ) (d K : ℕ) (δ r : ℝ)
    (hp : P.natDegree ≤ d) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : 1 < r) (hrc : r ^ d * (1 - δ) ≤ 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ)
    (hK : 0 < K) (hrK : 2 ≤ r ^ K) :
    let N := 2 * K
    let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * I)
    let A := fun n : ℕ => (N : ℂ)⁻¹ * ∑ l : Fin N,
      ((Real.log (1 - ‖P.eval (ω ^ l.val)‖ ^ 2) : ℝ) : ℂ) * ω ^ (-(n * l.val : ℤ))
    let E := fun j : Fin N => (2 : ℂ)⁻¹ * A 0 +
      ∑ l ∈ Finset.range (K + 1), if l = 0 then 0 else A l * ω ^ (l * j.val)
    (N : ℝ)⁻¹ * ∑ j : Fin N, ‖E j - canonicalComplementLogSeries P (ω ^ j.val)‖ ^ 2 ≤
      16 * (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2 := by
  intro N ω A E
  have hN : 0 < N := by dsimp [N]; omega
  have hr0 : 0 < r := by linarith
  have hM0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
  have hω : IsPrimitiveRoot ω N := by
    convert Complex.isPrimitiveRoot_exp N hN.ne' using 1
    dsimp [ω]; congr 1; push_cast; ring
  have hωnorm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hωnorm]; norm_num)
  let a : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi)
    (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ))
  have ha_sum : Summable a :=
    canonicalComplement_fourierCoeff_summable P d δ r hp hδ hδ1 hr hrc hP
  have ha_bd : ∀ k : ℤ, ‖a k‖ ≤ Real.log (1 / δ) / r ^ k.natAbs :=
    canonicalComplement_fourierCoeff_int_bound P d δ r hp hδ hδ1 hr.le hrc hP
  let wdiff : ℤ → ℝ := fun k => alg1ProjWeight K k - alg1OuterWeight k
  let b : Fin N → ℤ → ℂ := fun q m => (wdiff (q.val + m * (N : ℤ)) : ℂ) * a (q.val + m * (N : ℤ))
  have hb_sum : ∀ q : Fin N, Summable (b q) := by
    intro q
    have hcomp : Summable (fun m : ℤ => a (q.val + m * (N : ℤ))) :=
      ha_sum.comp_injective fun m₁ m₂ h => by
        have hNne : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        exact mul_right_cancel₀ hNne (add_left_cancel h)
    refine hcomp.norm.of_norm_bounded fun m => ?_
    dsimp [b]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (alg1Weight_diff_bound K _) (norm_nonneg _)).trans_eq (one_mul _)
  let c : Fin N → ℂ := fun q => ∑' m : ℤ, b q m
  -- Step A: Show `E j - L j = ∑ q : Fin N, c q * ω ^ (q.val * j.val)`.
  have hdiff_eq : ∀ j : Fin N,
      E j - canonicalComplementLogSeries P (ω ^ j.val) =
        ∑ q : Fin N, c q * ω ^ (q.val * j.val) := by
    intro j
    have hA : ∀ l : ℕ, A l = ∑' k : ℤ, if (N : ℤ) ∣ k - l then a k else 0 := fun l => by
      simpa only [Nat.cast_mul] using
        canonicalComplement_actual_sample_alias P d N δ r hp hδ hδ1 hr hrc hP hN (l : ℤ)
    -- Rewrite E j as `∑' k : ℤ, (alg1ProjWeight K k : ℂ) * a k * ω ^ (k * j.val)`.
    have hEj : E j = ∑' k : ℤ, (alg1ProjWeight K k : ℂ) * a k * ω ^ (k * (j.val : ℤ)) := by
      have hfin : E j = ∑ l ∈ Finset.range (K + 1), (if l = 0 then (2 : ℂ)⁻¹ else 1) * A l * ω ^ (l * j.val) := by
        dsimp [E]
        have hterm (l : ℕ) : (if l = 0 then (2 : ℂ)⁻¹ else 1) * A l * ω ^ (l * j.val) =
            (if l = 0 then (2 : ℂ)⁻¹ * A 0 else 0) + (if l = 0 then 0 else A l * ω ^ (l * j.val)) := by
          by_cases hl : l = 0 <;> simp [hl]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        simp
      rw [hfin]
      simp_rw [hA]
      let αl : ℕ → ℂ := fun l => if l = 0 then (2 : ℂ)⁻¹ else 1
      have hts : ∀ l : ℕ, Summable (fun k : ℤ => αl l * (if (N : ℤ) ∣ k - l then a k else 0) * ω ^ (l * j.val)) := by
        intro l
        refine (ha_sum.norm.mul_left ‖αl l‖).of_norm_bounded fun k => ?_
        split_ifs
        · simp [norm_pow, hωnorm]
        · simp; positivity
      have hexp : ∀ l ∈ Finset.range (K + 1),
          αl l * (∑' k : ℤ, if (N : ℤ) ∣ k - l then a k else 0) * ω ^ (l * j.val) =
          ∑' k : ℤ, αl l * (if (N : ℤ) ∣ k - l then a k else 0) * ω ^ (l * j.val) := by
        intro l _
        have hs0 : Summable (fun k : ℤ => if (N : ℤ) ∣ k - l then a k else 0) :=
          ha_sum.norm.of_norm_bounded fun k => by split_ifs <;> simp
        rw [← hs0.tsum_mul_left, ← (hs0.mul_left (αl l)).tsum_mul_right]
      change (∑ l ∈ Finset.range (K + 1),
        αl l * (∑' k : ℤ, if (N : ℤ) ∣ k - l then a k else 0) * ω ^ (l * j.val)) = _
      rw [Finset.sum_congr rfl hexp, ← Summable.tsum_finsetSum (fun l _ => hts l)]
      apply tsum_congr
      intro k
      have hw : (∑ l ∈ Finset.range (K + 1), if (N : ℤ) ∣ k - l then αl l else 0) =
          (alg1ProjWeight K k : ℂ) := by
        dsimp [αl, N]
        have hh := congrArg (fun x : ℝ => (x : ℂ)) (alg1ProjWeight_filtered K hK k)
        norm_num only [Complex.ofReal_sum, apply_ite, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat, Complex.ofReal_zero, Complex.ofReal_inv, one_div] at hh ⊢
        exact hh
      rw [← hw, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hkl : (N : ℤ) ∣ k - l
      · rw [ite_eq_left hkl, ite_eq_left hkl]
        have hphase : ω ^ (l * j.val) = ω ^ (k * (j.val : ℤ)) := by
          have he := (hω.zpow_eq_one_iff_dvd (k - l)).mpr hkl
          rw [zpow_sub₀ hω0, zpow_natCast] at he
          have hp := congrArg (fun u : ℂ => u ^ j.val) (eq_of_div_eq_one he)
          simpa only [← zpow_natCast, ← zpow_mul, Nat.cast_mul] using hp.symm
        rw [hphase]
      · simp [hkl]
    -- Rewrite `canonicalComplementLogSeries P (ω ^ j.val)` as `∑' k : ℤ, (alg1OuterWeight k : ℂ) * a k * ω ^ (k * j.val)`.
    have hLj : canonicalComplementLogSeries P (ω ^ j.val) =
        ∑' k : ℤ, (alg1OuterWeight k : ℂ) * a k * ω ^ (k * (j.val : ℤ)) := by
      let g : ℤ → ℂ := fun k => (alg1OuterWeight k : ℂ) * a k * ω ^ (k * (j.val : ℤ))
      have hg : Summable g := by
        refine ha_sum.norm.of_norm_bounded fun k => ?_
        dsimp [g]
        have hw : ‖(alg1OuterWeight k : ℂ)‖ ≤ 1 := by
          unfold alg1OuterWeight; split_ifs <;> norm_num
        simp only [norm_mul, norm_zpow, hωnorm, one_zpow, mul_one]
        exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (one_mul _)
      have hgpos := (summable_int_iff_summable_nat_and_neg.mp hg).1
      have hgzero (n : ℕ) : g (-((n + 1 : ℕ) : ℤ)) = 0 := by
        dsimp [g, alg1OuterWeight]
        have h1 : -((n : ℤ) + 1) ≠ 0 := by omega
        have h2 : ¬ (0 : ℤ) < -((n : ℤ) + 1) := by omega
        rw [ite_eq_right h1, ite_eq_right h2]
        simp
      have hgn : Summable (fun n : ℕ => g (-((n + 1 : ℕ) : ℤ))) := by
        simp_rw [hgzero]; exact summable_zero
      have hnat : Summable (fun n : ℕ => a (n : ℤ) * (ω ^ j.val) ^ n) := by
        refine (summable_int_iff_summable_nat_and_neg.mp ha_sum).1.norm.of_norm_bounded fun n => ?_
        simp [norm_pow, hωnorm]
      change _ = ∑' k : ℤ, g k
      rw [tsum_of_nat_of_neg_add_one hgpos hgn]
      have hnzero : ∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ)) = 0 := by simp_rw [hgzero]; exact tsum_zero
      simp only [Nat.cast_add, Nat.cast_one] at hnzero
      rw [hnzero, add_zero, hgpos.tsum_eq_zero_add]
      unfold canonicalComplementLogSeries
      have hcoeff (n : ℕ) : canonicalComplementLogCoefficient P n = a (n : ℤ) :=
        canonicalComplementLogCoefficient_eq_fourierCoeff P n
      simp_rw [hcoeff]
      rw [hnat.tsum_eq_zero_add]
      have htail : ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) = ∑' n : ℕ, a ((n + 1 : ℕ) : ℤ) * (ω ^ j.val) ^ (n + 1) := by
        apply tsum_congr; intro n
        dsimp [g, alg1OuterWeight]
        have h1 : (n : ℤ) + 1 ≠ 0 := by omega
        have h2 : (0 : ℤ) < (n : ℤ) + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, Complex.ofReal_one, one_mul]
        congr 1
        rw [← pow_mul, mul_comm j.val, ← zpow_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [htail]
      simp [g, alg1OuterWeight]
      ring
    -- Subtract and group `k = q + m * N`.
    have hs1 : Summable (fun k : ℤ => (alg1ProjWeight K k : ℂ) * a k * ω ^ (k * (j.val : ℤ))) := by
      refine ha_sum.norm.of_norm_bounded fun k => ?_
      have hw : ‖(alg1ProjWeight K k : ℂ)‖ ≤ 1 := by unfold alg1ProjWeight; split_ifs <;> norm_num
      simp only [norm_mul, norm_zpow, hωnorm, one_zpow, mul_one]
      exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (one_mul _)
    have hs2 : Summable (fun k : ℤ => (alg1OuterWeight k : ℂ) * a k * ω ^ (k * (j.val : ℤ))) := by
      refine ha_sum.norm.of_norm_bounded fun k => ?_
      have hw : ‖(alg1OuterWeight k : ℂ)‖ ≤ 1 := by unfold alg1OuterWeight; split_ifs <;> norm_num
      simp only [norm_mul, norm_zpow, hωnorm, one_zpow, mul_one]
      exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (one_mul _)
    rw [hEj, hLj, ← hs1.tsum_sub hs2]
    let e : ℤ → ℂ := fun k => (wdiff k : ℂ) * a k * ω ^ (k * (j.val : ℤ))
    have he_eq : ∀ k : ℤ,
        (alg1ProjWeight K k : ℂ) * a k * ω ^ (k * (j.val : ℤ)) -
          (alg1OuterWeight k : ℂ) * a k * ω ^ (k * (j.val : ℤ)) = e k := fun k => by
      dsimp [e, wdiff]; push_cast; ring
    simp_rw [he_eq]
    have he_sum : Summable e := by
      refine ha_sum.norm.of_norm_bounded fun k => ?_
      dsimp [e]
      simp only [norm_mul, norm_zpow, hωnorm, one_zpow, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (alg1Weight_diff_bound K k) (norm_nonneg _)).trans_eq (one_mul _)
    -- Reindex `ℤ ≃ Fin N × ℤ` via `(q, m) ↦ q + m * N`.
    let equiv : Fin N × ℤ ≃ ℤ :=
      { toFun := fun p => (p.1.val : ℤ) + p.2 * (N : ℤ)
        invFun := fun k =>
          (⟨(k % (N : ℤ)).toNat, by
            have h1 := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hN.ne')
            have h2 := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hN)
            omega⟩, k / (N : ℤ))
        left_inv := fun ⟨q, m⟩ => by
          have hq := q.isLt
          have hmod : ((q.val : ℤ) + m * (N : ℤ)) % (N : ℤ) = (q.val : ℤ) := by
            rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          have hdiv : ((q.val : ℤ) + m * (N : ℤ)) / (N : ℤ) = m := by
            rw [Int.add_mul_ediv_right _ _ (Nat.cast_ne_zero.mpr hN.ne'),
              Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
          ext
          · simp [hmod]
          · exact hdiv
        right_inv := fun k => by
          have h1 := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hN.ne')
          dsimp
          rw [Int.toNat_of_nonneg h1, mul_comm]
          exact Int.emod_add_mul_ediv k (N : ℤ) }
    rw [← Equiv.tsum_eq equiv e]
    have hprod_sum : Summable (e ∘ equiv) := (equiv.summable_iff).mpr he_sum
    have hωN : ω ^ (N : ℤ) = 1 := by rw [zpow_natCast]; exact hω.pow_eq_one
    have hphase_eq : ∀ (q : Fin N) (m : ℤ),
        ω ^ (((q.val : ℤ) + m * (N : ℤ)) * (j.val : ℤ)) = ω ^ (q.val * j.val) := by
      intro q m
      rw [add_mul, zpow_add₀ hω0,
        show m * (N : ℤ) * (j.val : ℤ) = (N : ℤ) * (m * (j.val : ℤ)) by ring,
        zpow_mul ω (N : ℤ), hωN, one_zpow, mul_one, ← zpow_natCast, Nat.cast_mul]
    change ∑' p : Fin N × ℤ, (e ∘ equiv) p = _
    rw [hprod_sum.tsum_prod' (fun q => (hb_sum q).mul_right (ω ^ (q.val * j.val)) |> fun h => by
      refine h.congr fun m => ?_
      dsimp [Function.comp, e, equiv, b]
      rw [hphase_eq q m])]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp [c]
    rw [← (hb_sum q).tsum_mul_right]
    apply tsum_congr; intro m
    dsimp [Function.comp, e, equiv, b]
    rw [hphase_eq q m]
  -- Step B: Discrete Parseval!
  have hparseval : (N : ℝ)⁻¹ * ∑ j : Fin N, ‖E j - canonicalComplementLogSeries P (ω ^ j.val)‖ ^ 2 =
      ∑ q : Fin N, ‖c q‖ ^ 2 := by
    simp_rw [hdiff_eq]
    exact discrete_parseval N hN c
  rw [hparseval]
  -- Step C: Bound `∑ q, ‖b q m‖^2` for each shift `m : ℤ` using Annulus Parseval!
  have hslice_0 : ∑ q : Fin N, ‖b q 0‖ ^ 2 ≤ (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2 := by
    let s0 : Finset ℤ := Finset.univ.image (fun q : Fin N => (q.val : ℤ))
    have hle : ∑ q : Fin N, ‖b q 0‖ ^ 2 ≤
        (r ^ K)⁻¹ ^ 2 * ∑ q : Fin N, ‖a (q.val : ℤ)‖ ^ 2 * (r ^ (q.val : ℤ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      dsimp [b]
      simp only [zero_mul, add_zero]
      by_cases hqK : q.val < K
      · have hw0 : wdiff (q.val : ℤ) = 0 := alg1Weight_diff_low K hK (q.val : ℤ) (by simpa using hqK)
        rw [hw0]; simp; positivity
      · have hK_le : K ≤ q.val := by omega
        have hr_le : r ^ K ≤ r ^ q.val := pow_le_pow_right₀ hr.le hK_le
        have h1 : ‖(wdiff (q.val : ℤ) : ℂ) * a (q.val : ℤ)‖ ≤ ‖a (q.val : ℤ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (alg1Weight_diff_bound K _) (norm_nonneg _)).trans_eq (one_mul _)
        have h2 : ‖a (q.val : ℤ)‖ ^ 2 ≤ (r ^ K)⁻¹ ^ 2 * (‖a (q.val : ℤ)‖ ^ 2 * (r ^ (q.val : ℤ)) ^ 2) := by
          rw [zpow_natCast]
          have hpos : 0 < (r ^ K) ^ 2 := by positivity
          have hr2 : (r ^ K) ^ 2 ≤ (r ^ q.val) ^ 2 := by nlinarith [pow_nonneg hr0.le K]
          rw [inv_pow]
          calc
            ‖a (q.val : ℤ)‖ ^ 2 = (r ^ K) ^ 2 / (r ^ K) ^ 2 * ‖a (q.val : ℤ)‖ ^ 2 := by
              rw [div_self hpos.ne', one_mul]
            _ ≤ (r ^ q.val) ^ 2 / (r ^ K) ^ 2 * ‖a (q.val : ℤ)‖ ^ 2 := by
              gcongr
            _ = ((r ^ K) ^ 2)⁻¹ * (‖a (q.val : ℤ)‖ ^ 2 * (r ^ q.val) ^ 2) := by ring
        exact (sq_le_sq' (by linarith [norm_nonneg ((wdiff (q.val : ℤ) : ℂ) * a (q.val : ℤ))]) h1).trans h2
    have himg : ∑ q : Fin N, ‖a (q.val : ℤ)‖ ^ 2 * (r ^ (q.val : ℤ)) ^ 2 =
        ∑ k ∈ s0, ‖a k‖ ^ 2 * (r ^ k) ^ 2 := by
      dsimp [s0]
      symm
      rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext (Nat.cast_inj.mp hxy))]
    rw [himg] at hle
    calc
      ∑ q : Fin N, ‖b q 0‖ ^ 2 ≤ (r ^ K)⁻¹ ^ 2 * (Real.log (1 / δ)) ^ 2 :=
        hle.trans (mul_le_mul_of_nonneg_left
          (annulus_logResidual_parseval_pos P d δ r hp hδ hδ1 hr.le hrc hP s0) (by positivity))
      _ = (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2 := by rw [inv_pow]; ring
  have hslice_m1 : ∑ q : Fin N, ‖b q (-1)‖ ^ 2 ≤ (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2 := by
    let sm1 : Finset ℤ := Finset.univ.image (fun q : Fin N => (q.val : ℤ) + (-1) * (N : ℤ))
    have hle : ∑ q : Fin N, ‖b q (-1)‖ ^ 2 ≤
        (r ^ K)⁻¹ ^ 2 * ∑ q : Fin N, ‖a ((q.val : ℤ) + (-1) * (N : ℤ))‖ ^ 2 *
          (r ^ (-((q.val : ℤ) + (-1) * (N : ℤ)))) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      dsimp [b]
      set k : ℤ := (q.val : ℤ) + (-1) * (N : ℤ)
      by_cases hkK : k.natAbs < K
      · have hw0 : wdiff k = 0 := alg1Weight_diff_low K hK k hkK
        rw [hw0]; simp; positivity
      · have hk_neg : (K : ℤ) ≤ -k := by
          have hq := q.isLt
          dsimp [k, N] at hkK ⊢
          omega
        have hnat_eq : -k = ((-k).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        have hK_le : K ≤ (-k).toNat := by omega
        have hr_le : r ^ K ≤ r ^ (-k) := by
          rw [hnat_eq, zpow_natCast]
          exact pow_le_pow_right₀ hr.le hK_le
        have h1 : ‖(wdiff k : ℂ) * a k‖ ≤ ‖a k‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (alg1Weight_diff_bound K _) (norm_nonneg _)).trans_eq (one_mul _)
        have h2 : ‖a k‖ ^ 2 ≤ (r ^ K)⁻¹ ^ 2 * (‖a k‖ ^ 2 * (r ^ (-k)) ^ 2) := by
          have hpos : 0 < (r ^ K) ^ 2 := by positivity
          have hr2 : (r ^ K) ^ 2 ≤ (r ^ (-k)) ^ 2 := by nlinarith [pow_nonneg hr0.le K]
          rw [inv_pow]
          calc
            ‖a k‖ ^ 2 = (r ^ K) ^ 2 / (r ^ K) ^ 2 * ‖a k‖ ^ 2 := by rw [div_self hpos.ne', one_mul]
            _ ≤ (r ^ (-k)) ^ 2 / (r ^ K) ^ 2 * ‖a k‖ ^ 2 := by gcongr
            _ = ((r ^ K) ^ 2)⁻¹ * (‖a k‖ ^ 2 * (r ^ (-k)) ^ 2) := by ring
        exact (sq_le_sq' (by linarith [norm_nonneg ((wdiff k : ℂ) * a k)]) h1).trans h2
    have himg : ∑ q : Fin N, ‖a ((q.val : ℤ) + (-1) * (N : ℤ))‖ ^ 2 *
          (r ^ (-((q.val : ℤ) + (-1) * (N : ℤ)))) ^ 2 =
        ∑ k ∈ sm1, ‖a k‖ ^ 2 * (r ^ (-k)) ^ 2 := by
      dsimp [sm1]
      symm
      rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext (Nat.cast_inj.mp (add_right_cancel hxy)))]
    rw [himg] at hle
    calc
      ∑ q : Fin N, ‖b q (-1)‖ ^ 2 ≤ (r ^ K)⁻¹ ^ 2 * (Real.log (1 / δ)) ^ 2 :=
        hle.trans (mul_le_mul_of_nonneg_left
          (annulus_logResidual_parseval_neg P d δ r hp hδ hδ1 hr.le hrc hP sm1) (by positivity))
      _ = (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2 := by rw [inv_pow]; ring
  have hslice_pos : ∀ m : ℤ, 0 < m →
      ∑ q : Fin N, ‖b q m‖ ^ 2 ≤ (Real.log (1 / δ)) ^ 2 / ((r ^ K) ^ 2) ^ (2 * m.toNat) := by
    intro m hm
    let sm : Finset ℤ := Finset.univ.image (fun q : Fin N => (q.val : ℤ) + m * (N : ℤ))
    have hm_eq : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm.le).symm
    have hle : ∑ q : Fin N, ‖b q m‖ ^ 2 ≤
        ((r ^ K) ^ (2 * m.toNat))⁻¹ ^ 2 * ∑ q : Fin N, ‖a ((q.val : ℤ) + m * (N : ℤ))‖ ^ 2 *
          (r ^ ((q.val : ℤ) + m * (N : ℤ))) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      dsimp [b]
      set k : ℤ := (q.val : ℤ) + m * (N : ℤ)
      have hk_nn : 0 ≤ k := by dsimp [k, N]; nlinarith
      have hk_eq : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk_nn).symm
      set p : ℕ := m.toNat
      have hp_eq : (p : ℤ) = m := Int.toNat_of_nonneg hm.le
      have hk_ge : K * (2 * p) ≤ k.toNat := by
        have hk_ge_Z : ((K * (2 * p) : ℕ) : ℤ) ≤ (k.toNat : ℤ) := by
          rw [← hk_eq]
          dsimp [k, N]
          rw [← hp_eq]
          nlinarith [Int.natCast_nonneg q.val]
        exact_mod_cast hk_ge_Z
      have hr_le : (r ^ K) ^ (2 * m.toNat) ≤ r ^ k := by
        rw [← pow_mul, hk_eq, zpow_natCast]
        exact pow_le_pow_right₀ hr.le hk_ge
      have h1 : ‖(wdiff k : ℂ) * a k‖ ≤ ‖a k‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (alg1Weight_diff_bound K _) (norm_nonneg _)).trans_eq (one_mul _)
      have h2 : ‖a k‖ ^ 2 ≤ ((r ^ K) ^ (2 * m.toNat))⁻¹ ^ 2 * (‖a k‖ ^ 2 * (r ^ k) ^ 2) := by
        have hpos : 0 < ((r ^ K) ^ (2 * m.toNat)) ^ 2 := by positivity
        have hr2 : ((r ^ K) ^ (2 * m.toNat)) ^ 2 ≤ (r ^ k) ^ 2 := by gcongr
        rw [inv_pow]
        calc
          ‖a k‖ ^ 2 = ((r ^ K) ^ (2 * m.toNat)) ^ 2 / ((r ^ K) ^ (2 * m.toNat)) ^ 2 * ‖a k‖ ^ 2 := by
            rw [div_self hpos.ne', one_mul]
          _ ≤ (r ^ k) ^ 2 / ((r ^ K) ^ (2 * m.toNat)) ^ 2 * ‖a k‖ ^ 2 := by gcongr
          _ = (((r ^ K) ^ (2 * m.toNat)) ^ 2)⁻¹ * (‖a k‖ ^ 2 * (r ^ k) ^ 2) := by ring
      exact (sq_le_sq' (by linarith [norm_nonneg ((wdiff k : ℂ) * a k)]) h1).trans h2
    have himg : ∑ q : Fin N, ‖a ((q.val : ℤ) + m * (N : ℤ))‖ ^ 2 *
          (r ^ ((q.val : ℤ) + m * (N : ℤ))) ^ 2 =
        ∑ k ∈ sm, ‖a k‖ ^ 2 * (r ^ k) ^ 2 := by
      dsimp [sm]
      symm
      rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext (Nat.cast_inj.mp (add_right_cancel hxy)))]
    rw [himg] at hle
    calc
      ∑ q : Fin N, ‖b q m‖ ^ 2 ≤ ((r ^ K) ^ (2 * m.toNat))⁻¹ ^ 2 * (Real.log (1 / δ)) ^ 2 :=
        hle.trans (mul_le_mul_of_nonneg_left
          (annulus_logResidual_parseval_pos P d δ r hp hδ hδ1 hr.le hrc hP sm) (by positivity))
      _ = (Real.log (1 / δ)) ^ 2 / ((r ^ K) ^ 2) ^ (2 * m.toNat) := by
        rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm (2 * m.toNat) 2]; ring
  have hslice_neg : ∀ m : ℤ, m ≤ -2 →
      ∑ q : Fin N, ‖b q m‖ ^ 2 ≤ (Real.log (1 / δ)) ^ 2 / ((r ^ K) ^ 2) ^ (2 * (-m - 1).toNat) := by
    intro m hm
    let sm : Finset ℤ := Finset.univ.image (fun q : Fin N => (q.val : ℤ) + m * (N : ℤ))
    set p : ℕ := (-m - 1).toNat
    have hp_eq : (p : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
    have hle : ∑ q : Fin N, ‖b q m‖ ^ 2 ≤
        ((r ^ K) ^ (2 * p))⁻¹ ^ 2 * ∑ q : Fin N, ‖a ((q.val : ℤ) + m * (N : ℤ))‖ ^ 2 *
          (r ^ (-((q.val : ℤ) + m * (N : ℤ)))) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      dsimp [b]
      set k : ℤ := (q.val : ℤ) + m * (N : ℤ)
      have hq := q.isLt
      have hk_neg : (K * (2 * p) : ℤ) ≤ -k := by
        have hqZ : (q.val : ℤ) < 2 * (K : ℤ) := by exact_mod_cast q.isLt
        have hm_eq : -m = (p : ℤ) + 1 := by omega
        dsimp [k, N]
        nlinarith
      have hk_nn : 0 ≤ -k := le_trans (by positivity) hk_neg
      have hk_eq : -k = ((-k).toNat : ℤ) := (Int.toNat_of_nonneg hk_nn).symm
      have hk_ge : K * (2 * p) ≤ (-k).toNat := by
        have : ((K * (2 * p) : ℕ) : ℤ) ≤ ((-k).toNat : ℤ) := by
          rw [← hk_eq]; exact_mod_cast hk_neg
        exact_mod_cast this
      have hr_le : (r ^ K) ^ (2 * p) ≤ r ^ (-k) := by
        rw [← pow_mul, hk_eq, zpow_natCast]
        exact pow_le_pow_right₀ hr.le hk_ge
      have h1 : ‖(wdiff k : ℂ) * a k‖ ≤ ‖a k‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (alg1Weight_diff_bound K _) (norm_nonneg _)).trans_eq (one_mul _)
      have h2 : ‖a k‖ ^ 2 ≤ ((r ^ K) ^ (2 * p))⁻¹ ^ 2 * (‖a k‖ ^ 2 * (r ^ (-k)) ^ 2) := by
        have hpos : 0 < ((r ^ K) ^ (2 * p)) ^ 2 := by positivity
        have hr2 : ((r ^ K) ^ (2 * p)) ^ 2 ≤ (r ^ (-k)) ^ 2 := by gcongr
        rw [inv_pow]
        calc
          ‖a k‖ ^ 2 = ((r ^ K) ^ (2 * p)) ^ 2 / ((r ^ K) ^ (2 * p)) ^ 2 * ‖a k‖ ^ 2 := by
            rw [div_self hpos.ne', one_mul]
          _ ≤ (r ^ (-k)) ^ 2 / ((r ^ K) ^ (2 * p)) ^ 2 * ‖a k‖ ^ 2 := by gcongr
          _ = (((r ^ K) ^ (2 * p)) ^ 2)⁻¹ * (‖a k‖ ^ 2 * (r ^ (-k)) ^ 2) := by ring
      exact (sq_le_sq' (by linarith [norm_nonneg ((wdiff k : ℂ) * a k)]) h1).trans h2
    have himg : ∑ q : Fin N, ‖a ((q.val : ℤ) + m * (N : ℤ))‖ ^ 2 *
          (r ^ (-((q.val : ℤ) + m * (N : ℤ)))) ^ 2 =
        ∑ k ∈ sm, ‖a k‖ ^ 2 * (r ^ (-k)) ^ 2 := by
      dsimp [sm]
      symm
      rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext (Nat.cast_inj.mp (add_right_cancel hxy)))]
    rw [himg] at hle
    calc
      ∑ q : Fin N, ‖b q m‖ ^ 2 ≤ ((r ^ K) ^ (2 * p))⁻¹ ^ 2 * (Real.log (1 / δ)) ^ 2 :=
        hle.trans (mul_le_mul_of_nonneg_left
          (annulus_logResidual_parseval_neg P d δ r hp hδ hδ1 hr.le hrc hP sm) (by positivity))
      _ = (Real.log (1 / δ)) ^ 2 / ((r ^ K) ^ 2) ^ (2 * p) := by
        rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm (2 * p) 2]; ring
  -- Step D: Combine with weighted Cauchy–Schwarz (`aliasWeight`).
  -- Define a clean dominating sequence `B : ℤ → ℝ` for `∑ q, ‖b q m‖^2 / aliasWeight m`.
  let R : ℝ := (r ^ K) ^ 2
  have hR_ge : (4 : ℝ) ≤ R := by dsimp [R]; nlinarith
  have hR_pos : 0 < R := by linarith
  let B : ℤ → ℝ := fun m =>
    if m = 0 then 4 * (Real.log (1 / δ)) ^ 2 / R
    else if m = -1 then 4 * (Real.log (1 / δ)) ^ 2 / R
    else if 0 < m then 4 * (Real.log (1 / δ)) ^ 2 * (2 / R ^ 2) ^ m.toNat
    else 4 * (Real.log (1 / δ)) ^ 2 * (2 / R ^ 2) ^ ((-m - 1).toNat)
  have hslice_dom : ∀ m : ℤ, (∑ q : Fin N, ‖b q m‖ ^ 2 / aliasWeight m) ≤ B m := by
    intro m
    rw [← Finset.sum_div]
    by_cases hm0 : m = 0
    · subst hm0
      have hα : aliasWeight 0 = 1 / 4 := by simp [aliasWeight]
      rw [hα]
      simp only [B, ↓reduceIte]
      have h := hslice_0
      change (∑ q : Fin N, ‖b q 0‖ ^ 2) ≤ (Real.log (1 / δ)) ^ 2 / R at h
      have hdiv4 : (∑ q : Fin N, ‖b q 0‖ ^ 2) / (1 / 4 : ℝ) = 4 * ∑ q : Fin N, ‖b q 0‖ ^ 2 := by ring
      rw [hdiv4, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    · by_cases hm1 : m = -1
      · subst hm1
        have hα : aliasWeight (-1) = 1 / 4 := by simp [aliasWeight]
        rw [hα]
        simp only [B, hm0, ↓reduceIte]
        have h := hslice_m1
        change (∑ q : Fin N, ‖b q (-1)‖ ^ 2) ≤ (Real.log (1 / δ)) ^ 2 / R at h
        have hdiv4 : (∑ q : Fin N, ‖b q (-1)‖ ^ 2) / (1 / 4 : ℝ) = 4 * ∑ q : Fin N, ‖b q (-1)‖ ^ 2 := by ring
        rw [hdiv4, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h (by norm_num)
      · by_cases hmpos : 0 < m
        · have hα : aliasWeight m = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m.toNat := by
            unfold aliasWeight; simp [hm0, hm1, hmpos]
          rw [hα]
          simp only [B, hm0, hm1, hmpos, ↓reduceIte]
          have h := hslice_pos m hmpos
          change (∑ q : Fin N, ‖b q m‖ ^ 2) ≤ (Real.log (1 / δ)) ^ 2 / R ^ (2 * m.toNat) at h
          have hid : ((Real.log (1 / δ)) ^ 2 / R ^ (2 * m.toNat)) / ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m.toNat) =
              4 * (Real.log (1 / δ)) ^ 2 * (2 / R ^ 2) ^ m.toNat := by
            rw [pow_mul, div_pow, div_pow, one_pow]
            field_simp [hR_pos.ne']
          rw [← hid]
          exact div_le_div_of_nonneg_right h (by positivity)
        · have hmle : m ≤ -2 := by omega
          have hα : aliasWeight m = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((-m - 1).toNat) := by
            unfold aliasWeight; simp [hm0, hm1, hmpos]
          rw [hα]
          simp only [B, hm0, hm1, hmpos, ↓reduceIte]
          have h := hslice_neg m hmle
          change (∑ q : Fin N, ‖b q m‖ ^ 2) ≤ (Real.log (1 / δ)) ^ 2 / R ^ (2 * (-m - 1).toNat) at h
          have hid : ((Real.log (1 / δ)) ^ 2 / R ^ (2 * (-m - 1).toNat)) /
              ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((-m - 1).toNat)) =
              4 * (Real.log (1 / δ)) ^ 2 * (2 / R ^ 2) ^ ((-m - 1).toNat) := by
            rw [pow_mul, div_pow, div_pow, one_pow]
            field_simp [hR_pos.ne']
          rw [← hid]
          exact div_le_div_of_nonneg_right h (by positivity)
  -- Check summability and sum of `B`.
  have hratio_lt : 2 / R ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hB_geom : Summable (fun n : ℕ => 4 * (Real.log (1 / δ)) ^ 2 * (2 / R ^ 2) ^ (n + 1)) := by
    have h := (summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left
      (4 * (Real.log (1 / δ)) ^ 2 * (2 / R ^ 2))
    convert h using 1; ext n; rw [pow_succ]; ring
  have hB_geom_sum : ∑' n : ℕ, 4 * (Real.log (1 / δ)) ^ 2 * (2 / R ^ 2) ^ (n + 1) ≤
      4 * (Real.log (1 / δ)) ^ 2 / R := by
    have h := tsum_geometric_of_lt_one (by positivity : 0 ≤ 2 / R ^ 2) hratio_lt
    have heq : ∑' n : ℕ, 4 * (Real.log (1 / δ)) ^ 2 * (2 / R ^ 2) ^ (n + 1) =
        4 * (Real.log (1 / δ)) ^ 2 * ((2 / R ^ 2) * (1 - 2 / R ^ 2)⁻¹) := by
      rw [← h, ← tsum_mul_left, ← tsum_mul_left]
      congr 1; ext n; rw [pow_succ]; ring
    rw [heq]
    have hfrac : (2 / R ^ 2) * (1 - 2 / R ^ 2)⁻¹ ≤ 1 / R := by
      have hden : 0 < 1 - 2 / R ^ 2 := by linarith
      rw [mul_inv_le_iff₀ hden]
      have h1 : 2 / R ^ 2 = (2 / R) * (1 / R) := by ring
      have h2 : 2 / R ≤ 1 - 2 / R ^ 2 := by
        rw [le_sub_iff_add_le]
        have : 2 / R + 2 / R ^ 2 ≤ 2 / 4 + 2 / 4 ^ 2 := by gcongr
        linarith
      nlinarith [show 0 ≤ 1 / R by positivity]
    have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 4 * (Real.log (1 / δ)) ^ 2)
    simpa [div_eq_mul_inv] using hmul
  have hB_pos_eq : ∀ n : ℕ, B ((n : ℤ) + 1) = 4 * (Real.log (1 / δ)) ^ 2 * (2 / R ^ 2) ^ (n + 1) := by
    intro n; dsimp [B]
    have h1 : (n : ℤ) + 1 ≠ 0 := by omega
    have h2 : (n : ℤ) + 1 ≠ -1 := by omega
    have h3 : (0 : ℤ) < (n : ℤ) + 1 := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  have hB_neg_eq : ∀ n : ℕ, B (-((n : ℤ) + 2)) = 4 * (Real.log (1 / δ)) ^ 2 * (2 / R ^ 2) ^ (n + 1) := by
    intro n; dsimp [B]
    have h1 : -((n : ℤ) + 2) ≠ 0 := by omega
    have h2 : -((n : ℤ) + 2) ≠ -1 := by omega
    have h3 : ¬ (0 : ℤ) < -((n : ℤ) + 2) := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, show (- -((n : ℤ) + 2) - 1).toNat = n + 1 by omega]
  have hB_pos_sum : Summable (fun n : ℕ => B (n : ℤ)) := by
    rw [← summable_nat_add_iff 1]; simpa only [Nat.cast_add, Nat.cast_one, hB_pos_eq] using hB_geom
  have hB_neg_sum : Summable (fun n : ℕ => B (-(n : ℤ))) := by
    rw [← summable_nat_add_iff 2]; simpa only [Nat.cast_add, Nat.cast_ofNat, hB_neg_eq] using hB_geom
  have hB_sum : Summable B := summable_int_iff_summable_nat_and_neg.mpr ⟨hB_pos_sum, hB_neg_sum⟩
  have hB_neg1_sum : Summable (fun n : ℕ => B (-((n : ℤ) + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hB_neg_sum
  have hB_tsum : ∑' m : ℤ, B m ≤ 16 * (Real.log (1 / δ)) ^ 2 / R := by
    rw [tsum_of_nat_of_neg_add_one hB_pos_sum hB_neg1_sum,
      hB_pos_sum.tsum_eq_zero_add, hB_neg1_sum.tsum_eq_zero_add]
    have h0 : B 0 = 4 * (Real.log (1 / δ)) ^ 2 / R := by simp [B]
    have hm1 : B (-1) = 4 * (Real.log (1 / δ)) ^ 2 / R := by simp [B]
    have hp1 : ∑' n : ℕ, B (((n + 1 : ℕ) : ℤ)) ≤ 4 * (Real.log (1 / δ)) ^ 2 / R := by
      simpa only [Nat.cast_add, Nat.cast_one, hB_pos_eq] using hB_geom_sum
    have hp2 : ∑' n : ℕ, B (-(((n + 1 : ℕ) : ℤ) + 1)) ≤ 4 * (Real.log (1 / δ)) ^ 2 / R := by
      have : ∀ n : ℕ, -(((n + 1 : ℕ) : ℤ) + 1) = -((n : ℤ) + 2) := fun _ => by push_cast; ring
      simp_rw [this, hB_neg_eq]; exact hB_geom_sum
    rw [Nat.cast_zero, zero_add, h0, hm1]
    calc
      _ ≤ 4 * (Real.log (1 / δ)) ^ 2 / R + 4 * (Real.log (1 / δ)) ^ 2 / R +
          (4 * (Real.log (1 / δ)) ^ 2 / R + 4 * (Real.log (1 / δ)) ^ 2 / R) := by
        linarith [hp1, hp2]
      _ = 16 * (Real.log (1 / δ)) ^ 2 / R := by ring
  -- Now apply weighted Cauchy–Schwarz to each `q : Fin N` and sum over `q`.
  have hq_sq_sum : ∀ q : Fin N, Summable (fun m : ℤ => ‖b q m‖ ^ 2 / aliasWeight m) := by
    intro q
    refine Summable.of_nonneg_of_le (fun m => div_nonneg (sq_nonneg _) (aliasWeight_pos m).le)
      (fun m => ?_) hB_sum
    calc
      ‖b q m‖ ^ 2 / aliasWeight m ≤ ∑ q' : Fin N, ‖b q' m‖ ^ 2 / aliasWeight m :=
        Finset.single_le_sum (f := fun q' : Fin N => ‖b q' m‖ ^ 2 / aliasWeight m)
          (fun q' _ => div_nonneg (sq_nonneg _) (aliasWeight_pos m).le) (Finset.mem_univ q)
      _ ≤ B m := hslice_dom m
  have hq_cs : ∀ q : Fin N, ‖c q‖ ^ 2 ≤ ∑' m : ℤ, ‖b q m‖ ^ 2 / aliasWeight m := by
    intro q
    have hnorm_le : ‖c q‖ ≤ ∑' m : ℤ, ‖b q m‖ := norm_tsum_le_tsum_norm (hb_sum q).norm
    have hsq_le : ‖c q‖ ^ 2 ≤ (∑' m : ℤ, ‖b q m‖) ^ 2 := by
      nlinarith [norm_nonneg (c q)]
    exact hsq_le.trans (tsum_sq_le_weighted_tsum (fun m => ‖b q m‖) aliasWeight
      (fun m => norm_nonneg _) aliasWeight_pos aliasWeight_summable_and_tsum.1
      aliasWeight_summable_and_tsum.2 (hb_sum q).norm (hq_sq_sum q))
  calc
    ∑ q : Fin N, ‖c q‖ ^ 2 ≤ ∑ q : Fin N, ∑' m : ℤ, ‖b q m‖ ^ 2 / aliasWeight m :=
      Finset.sum_le_sum fun q _ => hq_cs q
    _ = ∑' m : ℤ, ∑ q : Fin N, ‖b q m‖ ^ 2 / aliasWeight m :=
      (Summable.tsum_finsetSum fun q _ => hq_sq_sum q).symm
    _ ≤ ∑' m : ℤ, B m :=
      (summable_sum fun q _ => hq_sq_sum q).tsum_le_tsum hslice_dom hB_sum
    _ ≤ 16 * (Real.log (1 / δ)) ^ 2 / R := hB_tsum

set_option maxHeartbeats 600000 in
/-- Uniform grid bound on `Re(E_j)` using `2 Re(E_j) = s_j + Re(A_K (-1)^j)` and `|A_K| ≤ (8/3) M / r^K`. -/
private lemma discrete_log_re_bound
    (P : Polynomial ℂ) (d K : ℕ) (δ r : ℝ)
    (hp : P.natDegree ≤ d) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : 1 < r) (hrc : r ^ d * (1 - δ) ≤ 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ)
    (hK : 0 < K) (hrK : 2 ≤ r ^ K) (hrKM : 2 * Real.log (1 / δ) ≤ r ^ K) :
    let N := 2 * K
    let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * I)
    let A := fun n : ℕ => (N : ℂ)⁻¹ * ∑ l : Fin N,
      ((Real.log (1 - ‖P.eval (ω ^ l.val)‖ ^ 2) : ℝ) : ℂ) * ω ^ (-(n * l.val : ℤ))
    let E := fun j : Fin N => (2 : ℂ)⁻¹ * A 0 +
      ∑ l ∈ Finset.range (K + 1), if l = 0 then 0 else A l * ω ^ (l * j.val)
    ∀ j : Fin N, (E j).re ≤ 1 := by
  intro N ω A E j
  have hN : 0 < N := by dsimp [N]; omega
  have hr0 : 0 < r := by linarith
  have hM0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
  have hω : IsPrimitiveRoot ω N := by
    convert Complex.isPrimitiveRoot_exp N hN.ne' using 1
    dsimp [ω]; congr 1; push_cast; ring
  have hωnorm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hωnorm]; norm_num)
  have hω_star : star ω = ω⁻¹ := by
    have hmul : ω * star ω = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hωnorm]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  have hωK : ω ^ K = -1 := by
    dsimp [ω, N]
    rw [← Complex.exp_nat_mul]
    have harg : (K : ℂ) * (((2 * Real.pi / ((2 * K : ℕ) : ℝ) : ℝ) : ℂ) * I) = (Real.pi : ℂ) * I := by
      have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      push_cast; field_simp [hKC]
    rw [harg, Complex.exp_pi_mul_I]
  have hωN : ω ^ (N : ℤ) = 1 := by rw [zpow_natCast]; exact hω.pow_eq_one
  -- Step 1: Real-valuedness of samples gives `star (A l) = A (N - l)` for `1 ≤ l ≤ K` and `star (A 0) = A 0`.
  let s : Fin N → ℂ := fun l => ((Real.log (1 - ‖P.eval (ω ^ l.val)‖ ^ 2) : ℝ) : ℂ)
  have hs_star : ∀ l : Fin N, star (s l) = s l := fun l => by simp [s]
  have hA_star : ∀ l : ℕ, l ≤ N → star (A l) = A (N - l) := by
    intro l hl
    dsimp [A]
    change star ((N : ℂ)⁻¹ * ∑ m : Fin N, s m * ω ^ (-(l * m.val : ℤ))) =
      (N : ℂ)⁻¹ * ∑ m : Fin N, s m * ω ^ (-(((N - l : ℕ) : ℤ) * m.val))
    rw [star_mul', star_sum, star_inv₀, Complex.star_def, Complex.conj_natCast]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Complex.star_def, star_mul', hs_star m, star_zpow₀, hω_star, inv_zpow', neg_neg]
    congr 1
    have hmod : ω ^ ((l : ℤ) * m.val) = ω ^ (-(((N - l : ℕ) : ℤ) * m.val)) := by
      have hdiff : ((l : ℤ) * m.val) - (-(((N - l : ℕ) : ℤ) * m.val)) = (N : ℤ) * m.val := by
        have : ((N - l : ℕ) : ℤ) = (N : ℤ) - l := Int.ofNat_sub hl
        rw [this]; ring
      have h1 : ω ^ (((l : ℤ) * m.val) - (-(((N - l : ℕ) : ℤ) * m.val))) = 1 := by
        rw [hdiff, zpow_mul ω (N : ℤ), hωN, one_zpow]
      rw [zpow_sub₀ hω0] at h1
      exact eq_of_div_eq_one h1
    exact hmod
  have hA0_star : star (A 0) = A 0 := by
    have h := hA_star 0 (Nat.zero_le N)
    rw [Nat.sub_zero] at h
    rw [h]
    dsimp [A]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp only [zero_mul, neg_zero, zpow_zero]
    rw [zpow_neg, zpow_mul ω (N : ℤ), hωN, one_zpow, inv_one]
  -- Step 2: `E j + star (E j) = s j + A K * ω ^ (K * j.val)`.
  have hinv_s : ∑ l : Fin N, A l.val * ω ^ (l.val * j.val) = s j := by
    dsimp [A]
    have hinner : ∀ m : Fin N,
        ∑ l : Fin N, s m * (ω ^ (-((l.val : ℤ) * m.val)) * ω ^ (l.val * j.val)) =
        s m * (if m = j then (N : ℂ) else 0) := by
      intro m
      rw [← Finset.mul_sum]
      congr 1
      have hterm : ∀ l : Fin N,
          ω ^ (-((l.val : ℤ) * m.val)) * ω ^ (l.val * j.val) =
          ω ^ (((j.val : ℤ) - (m.val : ℤ)) * (l.val : ℤ)) := fun l => by
        rw [← zpow_natCast ω (l.val * j.val), ← zpow_add₀ hω0]
        congr 1; push_cast; ring
      simp_rw [hterm]
      rw [root_orthogonality_fin N hN ((j.val : ℤ) - (m.val : ℤ))]
      by_cases hmj : m = j
      · subst hmj; simp
      · rw [ite_eq_right hmj]
        have hndvd : ¬ ((N : ℤ) ∣ (j.val : ℤ) - (m.val : ℤ)) := by
          intro ⟨t, ht⟩
          have hj := j.isLt; have hm := m.isLt
          have hne : j.val ≠ m.val := fun h => hmj (Fin.ext h).symm
          rcases lt_trichotomy t 0 with hlt | rfl | hgt
          · nlinarith
          · omega
          · nlinarith
        rw [ite_eq_right hndvd]
    calc
      ∑ l : Fin N, ((N : ℂ)⁻¹ * ∑ m : Fin N, s m * ω ^ (-((l.val : ℤ) * m.val))) * ω ^ (l.val * j.val)
          = ∑ l : Fin N, (N : ℂ)⁻¹ *
              ∑ m : Fin N, s m * (ω ^ (-((l.val : ℤ) * m.val)) * ω ^ (l.val * j.val)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            exact Finset.sum_congr rfl fun m _ => by ring
      _ = (N : ℂ)⁻¹ * ∑ l : Fin N,
              ∑ m : Fin N, s m * (ω ^ (-((l.val : ℤ) * m.val)) * ω ^ (l.val * j.val)) :=
            (Finset.mul_sum ..).symm
      _ = (N : ℂ)⁻¹ * ∑ m : Fin N,
              ∑ l : Fin N, s m * (ω ^ (-((l.val : ℤ) * m.val)) * ω ^ (l.val * j.val)) := by
            congr 1; exact Finset.sum_comm
      _ = (N : ℂ)⁻¹ * ∑ m : Fin N, s m * (if m = j then (N : ℂ) else 0) := by
            congr 1; exact Finset.sum_congr rfl fun m _ => hinner m
      _ = (N : ℂ)⁻¹ * (s j * (N : ℂ)) := by
            congr 1
            rw [Finset.sum_eq_single j]
            · simp
            · intro m _ hmj; simp [hmj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = s j := by
            have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
            field_simp [hNC]
  have hsum_add : E j + star (E j) = s j + A K * ω ^ (K * j.val) := by
    have hE_split : E j = (2 : ℂ)⁻¹ * A 0 +
        (∑ l ∈ Finset.Ico 1 K, A l * ω ^ (l * j.val)) + A K * ω ^ (K * j.val) := by
      dsimp [E]
      have h1 : Finset.range (K + 1) = insert 0 (insert K (Finset.Ico 1 K)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp; omega), ite_eq_left rfl, zero_add,
        Finset.sum_insert (by simp), ite_eq_right hK.ne']
      have hIco : ∑ l ∈ Finset.Ico 1 K, (if l = 0 then 0 else A l * ω ^ (l * j.val)) =
          ∑ l ∈ Finset.Ico 1 K, A l * ω ^ (l * j.val) :=
        Finset.sum_congr rfl fun l hl => ite_eq_right (by simp only [Finset.mem_Ico] at hl; omega)
      rw [hIco]; ring
    have hstar_E : star (E j) = (2 : ℂ)⁻¹ * A 0 +
        (∑ l ∈ Finset.Ico (K + 1) N, A l * ω ^ (l * j.val)) + A K * ω ^ (K * j.val) := by
      rw [hE_split, star_add, star_add, star_mul', hA0_star, star_inv₀,
        show star (2 : ℂ) = 2 by simp]
      have hAK : star (A K * ω ^ (K * j.val)) = A K * ω ^ (K * j.val) := by
        rw [star_mul', hA_star K (by dsimp [N]; omega),
          show N - K = K by dsimp [N]; omega, star_pow, hω_star]
        congr 1
        rw [pow_mul, pow_mul, inv_pow, hωK, inv_neg, inv_one]
      rw [hAK, star_sum]
      congr 2
      -- Reindex `l ∈ Ico 1 K` to `N - l ∈ Ico (K + 1) N`.
      refine Finset.sum_bij (fun l _ => N - l) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_Ico] at hl ⊢; dsimp [N]; omega
      · intro l₁ hl₁ l₂ hl₂ heq; simp only [Finset.mem_Ico] at hl₁ hl₂; dsimp [N] at heq; omega
      · intro m hm; simp only [Finset.mem_Ico] at hm
        refine ⟨N - m, ?_, by omega⟩
        simp only [Finset.mem_Ico]; dsimp [N]; omega
      · intro l hl
        simp only [Finset.mem_Ico] at hl
        rw [star_mul', hA_star l (by dsimp [N]; omega), star_pow, hω_star]
        congr 1
        rw [inv_pow, ← zpow_natCast ω (l * j.val), ← zpow_neg, ← zpow_natCast ω ((N - l) * j.val)]
        have hdiff : (((N - l) * j.val : ℕ) : ℤ) - (-((l * j.val : ℕ) : ℤ)) = (N : ℤ) * j.val := by
          rw [Nat.cast_mul, Nat.cast_sub (by dsimp [N]; omega)]; push_cast; ring
        have h1 : ω ^ ((((N - l) * j.val : ℕ) : ℤ) - (-((l * j.val : ℕ) : ℤ))) = 1 := by
          rw [hdiff, zpow_mul ω (N : ℤ), hωN, one_zpow]
        rw [zpow_sub₀ hω0] at h1
        exact (eq_of_div_eq_one h1).symm
    have hfull : A 0 + (∑ l ∈ Finset.Ico 1 K, A l * ω ^ (l * j.val)) +
        A K * ω ^ (K * j.val) + (∑ l ∈ Finset.Ico (K + 1) N, A l * ω ^ (l * j.val)) = s j := by
      rw [← hinv_s, Fin.sum_univ_eq_sum_range (fun l => A l * ω ^ (l * j.val)) N]
      have hsplit1 : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hsplit2 : Finset.Ico 1 N = insert K (Finset.Ico 1 K ∪ Finset.Ico (K + 1) N) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_union]; dsimp [N]; omega
      have hdisj : Disjoint (Finset.Ico 1 K) (Finset.Ico (K + 1) N) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => by
          simp only [Finset.mem_Ico] at hx1 hx2; omega
      rw [hsplit1, Finset.sum_insert (by simp), zero_mul, pow_zero, mul_one,
        hsplit2, Finset.sum_insert (by simp), Finset.sum_union hdisj]
      ring
    rw [hstar_E, hE_split]
    linear_combination hfull
  -- Step 3: Bound `‖A K‖ ≤ (8 / 3) * M / r ^ K`.
  have hAK_bd : ‖A K‖ ≤ (8 / 3 : ℝ) * Real.log (1 / δ) / r ^ K := by
    let a : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi)
      (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ))
    have ha_sum : Summable a :=
      canonicalComplement_fourierCoeff_summable P d δ r hp hδ hδ1 hr hrc hP
    have ha_bd : ∀ k : ℤ, ‖a k‖ ≤ Real.log (1 / δ) / r ^ k.natAbs :=
      canonicalComplement_fourierCoeff_int_bound P d δ r hp hδ hδ1 hr.le hrc hP
    have hAK_alias : A K = ∑' k : ℤ, if (N : ℤ) ∣ k - (K : ℤ) then a k else 0 := by
      simpa only [Nat.cast_mul] using
        canonicalComplement_actual_sample_alias P d N δ r hp hδ hδ1 hr hrc hP hN (K : ℤ)
    rw [hAK_alias]
    -- Reindex `k ≡ K (mod 2K)` as `k = (2 * m + 1) * K` for `m : ℤ`.
    have hsub_sum : Summable (fun k : ℤ => if (N : ℤ) ∣ k - (K : ℤ) then a k else 0) :=
      ha_sum.norm.of_norm_bounded fun k => by split_ifs <;> simp
    have hreidx : ∑' k : ℤ, (if (N : ℤ) ∣ k - (K : ℤ) then a k else 0) =
        ∑' m : ℤ, a ((2 * m + 1) * (K : ℤ)) := by
      have hinj : Function.Injective (fun m : ℤ => (2 * m + 1) * (K : ℤ)) := by
        intro m₁ m₂ h
        have hKC : (K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
        have := mul_right_cancel₀ hKC h
        omega
      have hsupp : ∀ k : ℤ, k ∉ Set.range (fun m : ℤ => (2 * m + 1) * (K : ℤ)) →
          (if (N : ℤ) ∣ k - (K : ℤ) then a k else 0) = 0 := by
        intro k hk
        rw [ite_eq_right]
        rintro ⟨m, hm⟩
        apply hk
        refine ⟨m, ?_⟩
        dsimp [N] at hm; linarith
      rw [← tsum_subtype_eq_of_support_subset
        (s := Set.range (fun m : ℤ => (2 * m + 1) * (K : ℤ)))
        (fun k hk => by
          by_contra hnot
          exact hk (hsupp k hnot)),
        tsum_range (fun k : ℤ => if (N : ℤ) ∣ k - (K : ℤ) then a k else 0) hinj]
      apply tsum_congr; intro m
      rw [ite_eq_left ⟨m, by dsimp [N]; ring⟩]
    rw [hreidx]
    have hodd_sum : Summable (fun m : ℤ => a ((2 * m + 1) * (K : ℤ))) :=
      ha_sum.comp_injective fun m₁ m₂ h => by
        have hKC : (K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
        have := mul_right_cancel₀ hKC h; omega
    have hgeom : Summable (fun p : ℕ => Real.log (1 / δ) / r ^ ((2 * p + 1) * K)) := by
      have h1 : (r ^ (2 * K))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
        have : 1 < r ^ K := by linarith
        rw [pow_mul']; nlinarith)
      have h := (summable_geometric_of_lt_one (by positivity : 0 ≤ (r ^ (2 * K))⁻¹) h1).mul_left
        (Real.log (1 / δ) / r ^ K)
      convert h using 1
      ext p
      have hrp : r ^ ((2 * p + 1) * K) = r ^ K * (r ^ (2 * K)) ^ p := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [hrp, div_mul_eq_div_div, div_eq_mul_inv, ← inv_pow]
    have hgeom_val : ∑' p : ℕ, Real.log (1 / δ) / r ^ ((2 * p + 1) * K) =
        (Real.log (1 / δ) / r ^ K) * (1 - (r ^ (2 * K))⁻¹)⁻¹ := by
      have h1 : (r ^ (2 * K))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
        have : 1 < r ^ K := by linarith
        rw [pow_mul']; nlinarith)
      rw [← tsum_geometric_of_lt_one (by positivity : 0 ≤ (r ^ (2 * K))⁻¹) h1, ← tsum_mul_left]
      apply tsum_congr; intro p
      have hrp : r ^ ((2 * p + 1) * K) = r ^ K * (r ^ (2 * K)) ^ p := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [hrp, div_mul_eq_div_div, div_eq_mul_inv, ← inv_pow]
    let f_odd : ℤ → ℝ := fun m => ‖a ((2 * m + 1) * (K : ℤ))‖
    have hf_odd : Summable f_odd := hodd_sum.norm
    have hnorm_le : ‖∑' m : ℤ, a ((2 * m + 1) * (K : ℤ))‖ ≤ ∑' m : ℤ, f_odd m :=
      norm_tsum_le_tsum_norm hf_odd
    have hpos_m : Summable (fun p : ℕ => f_odd (p : ℤ)) :=
      (summable_int_iff_summable_nat_and_neg.mp hf_odd).1
    have hneg_m : Summable (fun p : ℕ => f_odd (-((p : ℤ) + 1))) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hf_odd).2
    rw [tsum_of_nat_of_neg_add_one hpos_m hneg_m] at hnorm_le
    have hpart1 : ∑' p : ℕ, f_odd (p : ℤ) ≤
        ∑' p : ℕ, Real.log (1 / δ) / r ^ ((2 * p + 1) * K) := by
      refine hpos_m.tsum_le_tsum (fun p => ?_) hgeom
      dsimp [f_odd]
      have h := ha_bd ((2 * (p : ℤ) + 1) * (K : ℤ))
      have habs : ((2 * (p : ℤ) + 1) * (K : ℤ)).natAbs = (2 * p + 1) * K := by
        rw [show (2 * (p : ℤ) + 1) * (K : ℤ) = (((2 * p + 1) * K : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_natCast]
      rwa [habs] at h
    have hpart2 : ∑' p : ℕ, f_odd (-((p : ℤ) + 1)) ≤
        ∑' p : ℕ, Real.log (1 / δ) / r ^ ((2 * p + 1) * K) := by
      refine hneg_m.tsum_le_tsum (fun p => ?_) hgeom
      dsimp [f_odd]
      have h := ha_bd ((2 * (-((p : ℤ) + 1)) + 1) * (K : ℤ))
      have habs : ((2 * (-((p : ℤ) + 1)) + 1) * (K : ℤ)).natAbs = (2 * p + 1) * K := by
        rw [show (2 * (-((p : ℤ) + 1)) + 1) * (K : ℤ) = -(((2 * p + 1) * K : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_neg, Int.natAbs_natCast]
      rwa [habs] at h
    have hfrac : (1 - (r ^ (2 * K))⁻¹)⁻¹ ≤ (4 / 3 : ℝ) := by
      have hr2K : (4 : ℝ) ≤ r ^ (2 * K) := by rw [pow_mul']; nlinarith
      have hinv : (r ^ (2 * K))⁻¹ ≤ 1 / 4 := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 4) hr2K
      have hden : (3 / 4 : ℝ) ≤ 1 - (r ^ (2 * K))⁻¹ := by linarith
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hden
      linarith
    calc
      ‖∑' m : ℤ, a ((2 * m + 1) * (K : ℤ))‖
          ≤ 2 * ∑' p : ℕ, Real.log (1 / δ) / r ^ ((2 * p + 1) * K) := by linarith
      _ = 2 * ((Real.log (1 / δ) / r ^ K) * (1 - (r ^ (2 * K))⁻¹)⁻¹) := by rw [hgeom_val]
      _ ≤ 2 * ((Real.log (1 / δ) / r ^ K) * (4 / 3)) := by
          gcongr
      _ = (8 / 3 : ℝ) * Real.log (1 / δ) / r ^ K := by ring
  -- Step 4: Take `.re` of `E j + star (E j) = s j + A K * ω ^ (K * j.val)`.
  have hre_eq : 2 * (E j).re = Real.log (1 - ‖P.eval (ω ^ j.val)‖ ^ 2) + (A K * ω ^ (K * j.val)).re := by
    have h := congrArg Complex.re hsum_add
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, s, Complex.ofReal_re] at h
    linarith
  have hs_le : Real.log (1 - ‖P.eval (ω ^ j.val)‖ ^ 2) ≤ 0 := by
    apply Real.log_nonpos
    · have hPb := hP (ω ^ j.val) (by rw [norm_pow, hωnorm, one_pow])
      nlinarith [norm_nonneg (P.eval (ω ^ j.val))]
    · nlinarith [sq_nonneg ‖P.eval (ω ^ j.val)‖]
  have hterm_le : (A K * ω ^ (K * j.val)).re ≤ (8 / 3 : ℝ) * Real.log (1 / δ) / r ^ K := by
    calc
      (A K * ω ^ (K * j.val)).re ≤ ‖A K * ω ^ (K * j.val)‖ := Complex.re_le_norm _
      _ = ‖A K‖ := by rw [norm_mul, norm_pow, hωnorm, one_pow, mul_one]
      _ ≤ (8 / 3 : ℝ) * Real.log (1 / δ) / r ^ K := hAK_bd
  have hratio : Real.log (1 / δ) / r ^ K ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith : 0 < r ^ K)]
    linarith
  rw [mul_div_assoc] at hterm_le
  linarith

/-- Mean-value bound on complex exponential: `‖exp v - exp u‖ ≤ exp (max u.re v.re) * ‖v - u‖`. -/
private lemma norm_exp_sub_exp_le (u v : ℂ) :
    ‖Complex.exp v - Complex.exp u‖ ≤ Real.exp (max u.re v.re) * ‖v - u‖ := by
  let γ : ℝ → ℂ := fun t => Complex.exp (u + (t : ℂ) * (v - u))
  let γ' : ℝ → ℂ := fun t => (v - u) * Complex.exp (u + (t : ℂ) * (v - u))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => u + (x : ℂ) * (v - u)) (v - u) t := by
      have := (h1.mul_const (v - u)).const_add u
      simpa using this
    have h3 := h2.cexp
    simpa [γ, γ', mul_comm] using h3
  have hint : IntervalIntegrable γ' volume 0 1 :=
    (Continuous.intervalIntegrable (by dsimp [γ']; fun_prop) 0 1)
  have hftc : ∫ t in (0 : ℝ)..1, γ' t = γ 1 - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hend : γ 1 - γ 0 = Complex.exp v - Complex.exp u := by
    dsimp [γ]; simp
  rw [← hend, ← hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖γ' t‖ ≤ Real.exp (max u.re v.re) * ‖v - u‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    dsimp [γ']
    rw [norm_mul, Complex.norm_exp, mul_comm]
    have hre : (u + (t : ℂ) * (v - u)).re ≤ max u.re v.re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, zero_mul, sub_zero]
      have h1 : u.re ≤ max u.re v.re := le_max_left _ _
      have h2 : v.re ≤ max u.re v.re := le_max_right _ _
      nlinarith [ht.1, ht.2]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (norm_nonneg _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (max u.re v.re) * ‖v - u‖) hbd
  simpa using hle

/-! ### Part 4: Fejér interpolation, de la Vallée Poussin, and elementary M. Riesz `L^4` -/

private def fejerKernel (M : ℕ) (θ : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ‖∑ r ∈ Finset.range M, Complex.exp ((r : ℂ) * (θ : ℂ) * I)‖ ^ 2

private lemma fejerKernel_nonneg (M : ℕ) (θ : ℝ) : 0 ≤ fejerKernel M θ := by
  unfold fejerKernel; positivity

private lemma fejerKernel_eq_trigSum (M : ℕ) (hM : 0 < M) (θ : ℝ) :
    (fejerKernel M θ : ℂ) =
      ∑ n ∈ Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1),
        ((1 - (n.natAbs : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hnorm : ((‖∑ r ∈ Finset.range M, Complex.exp ((r : ℂ) * (θ : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
      (∑ r ∈ Finset.range M, Complex.exp ((r : ℂ) * (θ : ℂ) * I)) *
        star (∑ s ∈ Finset.range M, Complex.exp ((s : ℂ) * (θ : ℂ) * I)) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold fejerKernel
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hnorm, star_sum, Finset.sum_mul]
  have hpair : ∑ r ∈ Finset.range M,
      Complex.exp ((r : ℂ) * (θ : ℂ) * I) *
        ∑ s ∈ Finset.range M, star (Complex.exp ((s : ℂ) * (θ : ℂ) * I)) =
      ∑ p ∈ Finset.range M ×ˢ Finset.range M,
        Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hstar : star (Complex.exp ((s : ℂ) * (θ : ℂ) * I)) =
        Complex.exp (-((s : ℂ) * (θ : ℂ) * I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
    rw [hstar, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hpair]
  have hfiber : ∑ p ∈ Finset.range M ×ˢ Finset.range M,
        Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) =
      ∑ n ∈ Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1),
        (((M - n.natAbs : ℕ) : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * I)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (t := Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hconst : ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n),
          Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) =
          (((Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n)).card : ℂ) *
            Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun p hp => by
          rw [(Finset.mem_filter.mp hp).2]
      rw [hconst]
      congr 2
      -- Count pairs `(r, s) ∈ [0, M)^2` with `r - s = n`.
      have hcard : ((Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n)).card =
          M - n.natAbs := by
        rcases le_or_gt 0 n with hn0 | hn0
        · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
          have hk : k < M := by omega
          have hbij : (Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = (k : ℤ)) =
              (Finset.range (M - k)).image (fun s => (s + k, s)) := by
            ext ⟨r, s⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
            constructor
            · rintro ⟨⟨hr, hs⟩, hrs⟩; exact ⟨s, by omega, by ext <;> omega⟩
            · rintro ⟨s', hs', heq⟩; injection heq with h1 h2; subst h1; subst h2; exact ⟨⟨by omega, by omega⟩, by omega⟩
          rw [hbij, Finset.card_image_of_injective _ (fun a b h => by injection h), Finset.card_range, Int.natAbs_natCast]
        · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
          have hnk : n = -(k : ℤ) := by omega
          subst hnk
          have hkM : k < M := by omega
          have hbij : (Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = -(k : ℤ)) =
              (Finset.range (M - k)).image (fun r => (r, r + k)) := by
            ext ⟨r, s⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
            constructor
            · rintro ⟨⟨hr, hs⟩, hrs⟩; exact ⟨r, by omega, by ext <;> omega⟩
            · rintro ⟨r', hr', heq⟩; injection heq with h1 h2; subst h1; subst h2; exact ⟨⟨by omega, by omega⟩, by omega⟩
          rw [hbij, Finset.card_image_of_injective _ (fun a b h => by injection h), Finset.card_range,
            Int.natAbs_neg, Int.natAbs_natCast]
      exact hcard
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_Icc]; omega
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have hle : n.natAbs ≤ M := by omega
  rw [← mul_assoc]
  congr 1
  rw [Nat.cast_sub hle]
  push_cast
  field_simp [hM0]

private lemma fejerKernel_grid_avg_eq_one (M N : ℕ) (hM : 0 < M) (hMN : M ≤ N) (θ : ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, fejerKernel M (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) = 1 := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hC : ((N : ℝ)⁻¹ * ∑ j : Fin N, fejerKernel M (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) : ℂ) = 1 := by
    push_cast
    simp_rw [fejerKernel_eq_trigSum M hM]
    rw [Finset.sum_comm]
    let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * I)
    have hinner : ∀ n ∈ Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1),
        ∑ j : Fin N, ((1 - (n.natAbs : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            Complex.exp ((n : ℂ) * ((θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * I) =
        if n = 0 then (N : ℂ) else 0 := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hterm : ∀ j : Fin N,
          Complex.exp ((n : ℂ) * ((θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * I) =
          Complex.exp ((n : ℂ) * (θ : ℂ) * I) * ω ^ ((-n) * (j.val : ℤ)) := fun j => by
        dsimp [ω]
        rw [← Complex.exp_int_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hterm, ← mul_assoc, ← Finset.mul_sum]
      rw [root_orthogonality_fin N hN (-n)]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [ite_eq_right hn0]
        have hndvd : ¬ ((N : ℤ) ∣ -n) := by
          intro ⟨t, ht⟩
          rcases lt_trichotomy t 0 with hlt | rfl | hgt
          · nlinarith
          · omega
          · nlinarith
        rw [ite_eq_right hndvd, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    have h0 : (0 : ℤ) ∈ Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1) := by rw [Finset.mem_Icc]; omega
    rw [ite_eq_left h0]
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hNC]
  exact_mod_cast hC

private lemma fejerKernel_circle_avg_eq_one (M : ℕ) (hM : 0 < M) (α : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, fejerKernel M (θ - α) = 1 := by
  have hC : (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, fejerKernel M (θ - α) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv]
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      Complex.ofRealCLM (∫ θ in (0 : ℝ)..2 * Real.pi, fejerKernel M (θ - α)) = 1
    rw [← Complex.ofRealCLM.intervalIntegral_comp_comm
      (Continuous.intervalIntegrable (by unfold fejerKernel; fun_prop) 0 (2 * Real.pi))]
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (fejerKernel M (θ - α) : ℂ) = 1
    simp_rw [fejerKernel_eq_trigSum M hM]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I_shift]
      rw [Finset.sum_eq_single (0 : ℤ)]
      · have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
        simp only [ite_true, Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero, Complex.ofReal_one, one_mul]
        exact inv_mul_cancel₀ h2pi
      · intro n _ hn0; rw [ite_eq_right hn0, mul_zero]
      · intro h0; exfalso; apply h0; rw [Finset.mem_Icc]; omega
    · intro n _; exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  exact_mod_cast hC

private lemma fejer_interp_l4_bound (M N : ℕ) (hM : 0 < M) (hMN : M ≤ N) (e : Fin N → ℂ) :
    let g := fun θ : ℝ => (N : ℂ)⁻¹ * ∑ j : Fin N,
      e j * (fejerKernel M (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) : ℂ)
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g θ‖ ^ 4 ≤
      (N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 4 := by
  intro g
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Pointwise Jensen via Cauchy–Schwarz twice!
  have hpt : ∀ θ : ℝ, ‖g θ‖ ^ 4 ≤
      (N : ℝ)⁻¹ * ∑ j : Fin N, fejerKernel M (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) * ‖e j‖ ^ 4 := by
    intro θ
    let w : Fin N → ℝ := fun j => (N : ℝ)⁻¹ * fejerKernel M (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ))
    have hw_nn : ∀ j : Fin N, 0 ≤ w j := fun j => mul_nonneg (inv_nonneg.mpr hN0.le) (fejerKernel_nonneg _ _)
    have hw_sum : ∑ j : Fin N, w j = 1 := by
      dsimp [w]; rw [← Finset.mul_sum]; exact fejerKernel_grid_avg_eq_one M N hM hMN θ
    have hnorm : ‖g θ‖ ≤ ∑ j : Fin N, w j * ‖e j‖ := by
      dsimp [g, w]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc
        (N : ℝ)⁻¹ * ‖∑ j : Fin N, e j * (fejerKernel M (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) : ℂ)‖
            ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j * (fejerKernel M (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN0.le)
        _ = ∑ j : Fin N, (N : ℝ)⁻¹ * fejerKernel M (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) * ‖e j‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerKernel_nonneg _ _)]
          ring
    have hcs1 : (∑ j : Fin N, w j * ‖e j‖) ^ 2 ≤ ∑ j : Fin N, w j * ‖e j‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun j => Real.sqrt (w j)) (fun j => Real.sqrt (w j) * ‖e j‖)
      have hlhs : ∑ j : Fin N, Real.sqrt (w j) * (Real.sqrt (w j) * ‖e j‖) = ∑ j : Fin N, w j * ‖e j‖ :=
        Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn j)]
      have hr1 : ∑ j : Fin N, Real.sqrt (w j) ^ 2 = 1 := by
        simpa only [Real.sq_sqrt (hw_nn _)] using hw_sum
      have hr2 : ∑ j : Fin N, (Real.sqrt (w j) * ‖e j‖) ^ 2 = ∑ j : Fin N, w j * ‖e j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hw_nn j)]
      rw [hlhs, hr1, hr2, one_mul] at h
      exact h
    have hcs2 : (∑ j : Fin N, w j * ‖e j‖ ^ 2) ^ 2 ≤ ∑ j : Fin N, w j * ‖e j‖ ^ 4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun j => Real.sqrt (w j)) (fun j => Real.sqrt (w j) * ‖e j‖ ^ 2)
      have hlhs : ∑ j : Fin N, Real.sqrt (w j) * (Real.sqrt (w j) * ‖e j‖ ^ 2) = ∑ j : Fin N, w j * ‖e j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn j)]
      have hr1 : ∑ j : Fin N, Real.sqrt (w j) ^ 2 = 1 := by
        simpa only [Real.sq_sqrt (hw_nn _)] using hw_sum
      have hr2 : ∑ j : Fin N, (Real.sqrt (w j) * ‖e j‖ ^ 2) ^ 2 = ∑ j : Fin N, w j * ‖e j‖ ^ 4 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hw_nn j)]; ring
      rw [hlhs, hr1, hr2, one_mul] at h
      exact h
    have hsq : ‖g θ‖ ^ 2 ≤ ∑ j : Fin N, w j * ‖e j‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs1
    have h4 : ‖g θ‖ ^ 4 ≤ ∑ j : Fin N, w j * ‖e j‖ ^ 4 := by
      calc
        ‖g θ‖ ^ 4 = (‖g θ‖ ^ 2) ^ 2 := by ring
        _ ≤ (∑ j : Fin N, w j * ‖e j‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
        _ ≤ ∑ j : Fin N, w j * ‖e j‖ ^ 4 := hcs2
    simpa [w, Finset.mul_sum, mul_assoc] using h4
  have hint_g : IntervalIntegrable (fun θ => ‖g θ‖ ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [g]; unfold fejerKernel; fun_prop) 0 (2 * Real.pi)
  have hint_rhs : IntervalIntegrable (fun θ => (N : ℝ)⁻¹ * ∑ j : Fin N,
      fejerKernel M (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) * ‖e j‖ ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold fejerKernel; fun_prop) 0 (2 * Real.pi)
  have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_g hint_rhs (fun θ _ => hpt θ)
  have hrhs_eval : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      (N : ℝ)⁻¹ * ∑ j : Fin N, fejerKernel M (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) * ‖e j‖ ^ 4 =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 4 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_mul_const, ← mul_assoc, fejerKernel_circle_avg_eq_one M hM, one_mul]
    · intro j _
      exact Continuous.intervalIntegrable (by unfold fejerKernel; fun_prop) 0 (2 * Real.pi)
  exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq hrhs_eval

/-- Elementary M. Riesz `L^4` inequality for real mean-zero trigonometric polynomials:
from `∫_0^{2π} (u + iv)^4 = 0`, we immediately obtain `∫ v^4 ≤ 36 ∫ u^4`. -/
private lemma m_riesz_l4_real_zero_mean (L : ℕ) (c : ℤ → ℂ)
    (hreal : ∀ n : ℤ, c (-n) = star (c n)) (hc0 : c 0 = 0) :
    let T := fun θ : ℝ => ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    let Spos := fun θ : ℝ => ∑ n ∈ Finset.Icc (1 : ℤ) (L : ℤ), c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Spos θ‖ ^ 4 ≤
      5 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T θ‖ ^ 4) := by
  intro T Spos
  let F : ℝ → ℂ := fun θ => 2 * Spos θ
  -- Step 1: `T θ = ((F θ).re : ℂ)`.
  have hT_eq : ∀ θ : ℝ, T θ = (((F θ).re : ℝ) : ℂ) := by
    intro θ
    have hconj : star (Spos θ) = ∑ n ∈ Finset.Icc (-(L : ℤ)) (-1 : ℤ), c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
      dsimp [Spos]
      rw [map_sum]
      refine Finset.sum_bij (fun n _ => -n) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro a _ b _ h; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨-m, by simp; omega, by omega⟩
      · intro n _
        rw [map_mul, ← Complex.star_def, ← hreal n, Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
        congr 1; congr 1; push_cast; ring
    have hsplit : Finset.Icc (-(L : ℤ)) (L : ℤ) =
        insert 0 (Finset.Icc (-(L : ℤ)) (-1) ∪ Finset.Icc 1 (L : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(L : ℤ)) (-1 : ℤ)) (Finset.Icc 1 (L : ℤ)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have hsum : T θ = Spos θ + star (Spos θ) := by
      dsimp [T]
      rw [hsplit, Finset.sum_insert (by simp), hc0, zero_mul, zero_add,
        Finset.sum_union hdisj, ← hconj, add_comm]
      rfl
    rw [hsum]
    dsimp [F]
    apply Complex.ext
    · simp; ring
    · simp
  -- Step 2: `∫_0^{2π} (F θ)^4 dθ = 0` because every frequency in `F^4` is `≥ 4 > 0`.
  have hF4_zero : ∫ θ in (0 : ℝ)..2 * Real.pi, (F θ) ^ 4 = 0 := by
    let P : Finset ℤ := Finset.Icc 1 (L : ℤ)
    have hpow4 : ∀ θ : ℝ, (F θ) ^ 4 =
        ∑ a ∈ P, ∑ b ∈ P, ∑ d ∈ P, ∑ e ∈ P,
          (16 * c a * c b * c d * c e) * Complex.exp ((((a + b + d + e : ℤ) : ℂ) * (θ : ℂ) * I)) := by
      intro θ
      dsimp [F, Spos]
      rw [show (2 * ∑ n ∈ P, c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)) ^ 4 =
          16 * (∑ n ∈ P, c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)) *
            (∑ n ∈ P, c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)) *
            (∑ n ∈ P, c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)) *
            (∑ n ∈ P, c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)) by ring]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      have hexp : Complex.exp ((a : ℂ) * (θ : ℂ) * I) * Complex.exp ((b : ℂ) * (θ : ℂ) * I) *
          Complex.exp ((d : ℂ) * (θ : ℂ) * I) * Complex.exp ((e : ℂ) * (θ : ℂ) * I) =
          Complex.exp (((a + b + d + e : ℤ) : ℂ) * (θ : ℂ) * I) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [← hexp]; ring
    simp_rw [hpow4]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_eq_zero; intro a ha
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_eq_zero; intro b hb
        rw [intervalIntegral.integral_finsetSum]
        · apply Finset.sum_eq_zero; intro d hd
          rw [intervalIntegral.integral_finsetSum]
          · apply Finset.sum_eq_zero; intro e he
            rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
            have hpos : a + b + d + e ≠ 0 := by
              simp only [P, Finset.mem_Icc] at ha hb hd he; omega
            rw [ite_eq_right hpos, mul_zero]
          · intro e _; exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
        · intro d _; exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
      · intro b _; exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    · intro a _; exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  -- Step 3: Take real part of `F^4 = (u + iv)^4`: `∫ (u^4 - 6 u^2 v^2 + v^4) = 0`.
  let u : ℝ → ℝ := fun θ => (F θ).re
  let v : ℝ → ℝ := fun θ => (F θ).im
  have hF_re4 : ∀ θ : ℝ, ((F θ) ^ 4).re = u θ ^ 4 - 6 * u θ ^ 2 * v θ ^ 2 + v θ ^ 4 := by
    intro θ
    have hF : F θ = (u θ : ℂ) + (v θ : ℂ) * I := (Complex.re_add_im (F θ)).symm
    rw [hF]
    have hpow : ((u θ : ℂ) + (v θ : ℂ) * I) ^ 4 =
        (((u θ ^ 4 - 6 * u θ ^ 2 * v θ ^ 2 + v θ ^ 4 : ℝ) : ℂ)) +
        (((4 * u θ ^ 3 * v θ - 4 * u θ * v θ ^ 3 : ℝ) : ℂ)) * I := by
      push_cast
      ring_nf
      rw [show I ^ 4 = (I ^ 2) ^ 2 by ring, show I ^ 3 = I ^ 2 * I by ring, Complex.I_sq]
      ring
    rw [hpow]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hF4_int : IntervalIntegrable (fun θ => (F θ) ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [F, Spos]; fun_prop) 0 (2 * Real.pi)
  have hre_int : ∫ θ in (0 : ℝ)..2 * Real.pi, (u θ ^ 4 - 6 * u θ ^ 2 * v θ ^ 2 + v θ ^ 4) = 0 := by
    simp_rw [← hF_re4]
    have h := congrArg Complex.re hF4_zero
    change Complex.reCLM (∫ θ in (0 : ℝ)..2 * Real.pi, (F θ) ^ 4) = 0 at h
    rw [← Complex.reCLM.intervalIntegral_comp_comm hF4_int] at h
    exact h
  -- Pointwise: `v^4 - 36 u^4 ≤ 2 * (u^4 - 6 u^2 v^2 + v^4)` is FALSE! Check sign:
  -- We have `0 = u^4 - 6 u^2 v^2 + v^4`, and `6 u^2 v^2 ≤ 18 u^4 + (1/2) v^4` since `(6 u^2 - v^2)^2 ≥ 0`,
  -- so `(1/2) v^4 - 17 u^4 ≤ u^4 - 6 u^2 v^2 + v^4`!
  -- Wait: check algebra! `(u^4 - 6 u^2 v^2 + v^4) - ((1/2) v^4 - 17 u^4) = 18 u^4 - 6 u^2 v^2 + (1/2) v^4 = (1/2)*(6 u^2 - v^2)^2 ≥ 0`!!
  have hpt_amgm : ∀ θ : ℝ, (1 / 2 : ℝ) * v θ ^ 4 - 17 * u θ ^ 4 ≤
      u θ ^ 4 - 6 * u θ ^ 2 * v θ ^ 2 + v θ ^ 4 := fun θ => by
    nlinarith [sq_nonneg (6 * u θ ^ 2 - v θ ^ 2)]
  have hint_u4 : IntervalIntegrable (fun θ => u θ ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [u, F, Spos]; fun_prop) 0 (2 * Real.pi)
  have hint_v4 : IntervalIntegrable (fun θ => v θ ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [v, F, Spos]; fun_prop) 0 (2 * Real.pi)
  have hint_rhs : IntervalIntegrable (fun θ => u θ ^ 4 - 6 * u θ ^ 2 * v θ ^ 2 + v θ ^ 4)
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [u, v, F, Spos]; fun_prop) 0 (2 * Real.pi)
  have hle_int := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((hint_v4.const_mul (1 / 2 : ℝ)).sub (hint_u4.const_mul (17 : ℝ))) hint_rhs (fun θ _ => hpt_amgm θ)
  rw [hre_int, intervalIntegral.integral_sub (hint_v4.const_mul _) (hint_u4.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle_int
  -- So `∫ v^4 ≤ 34 ∫ u^4`, and `‖Spos θ‖^4 = (1/16)*(u^2 + v^2)^2 ≤ (1/8)*(u^4 + v^4)`!
  have hSpos_pt : ∀ θ : ℝ, ‖Spos θ‖ ^ 4 ≤ (1 / 8 : ℝ) * (u θ ^ 4 + v θ ^ 4) := by
    intro θ
    have hnorm2 : ‖F θ‖ ^ 2 = u θ ^ 2 + v θ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [u, v]; ring
    have hF_norm : ‖F θ‖ = 2 * ‖Spos θ‖ := by dsimp [F]; rw [norm_mul]; norm_num
    have h1 : (2 * ‖Spos θ‖) ^ 4 = (u θ ^ 2 + v θ ^ 2) ^ 2 := by
      calc
        (2 * ‖Spos θ‖) ^ 4 = (‖F θ‖ ^ 2) ^ 2 := by rw [hF_norm]; ring
        _ = (u θ ^ 2 + v θ ^ 2) ^ 2 := by rw [hnorm2]
    nlinarith [sq_nonneg (u θ ^ 2 - v θ ^ 2)]
  have hT_norm4 : ∀ θ : ℝ, ‖T θ‖ ^ 4 = u θ ^ 4 := by
    intro θ
    rw [hT_eq θ, Complex.norm_real, Real.norm_eq_abs]
    have : |u θ| ^ 4 = (|u θ| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  have hint_S4 : IntervalIntegrable (fun θ => ‖Spos θ‖ ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [Spos]; fun_prop) 0 (2 * Real.pi)
  have hS_le := intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_S4
    ((hint_u4.add hint_v4).const_mul (1 / 8 : ℝ)) (fun θ _ => hSpos_pt θ)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_u4 hint_v4] at hS_le
  simp_rw [hT_norm4]
  have hu4_nn : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, u θ ^ 4 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le (fun θ _ => by positivity)
  have hfinal : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Spos θ‖ ^ 4 ≤
      5 * ∫ θ in (0 : ℝ)..2 * Real.pi, u θ ^ 4 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr Real.two_pi_pos.le)
  linarith

private lemma complex_add_norm_pow_four_le (a b : ℂ) :
    ‖a + b‖ ^ 4 ≤ 8 * (‖a‖ ^ 4 + ‖b‖ ^ 4) := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h4 : ‖a + b‖ ^ 4 ≤ (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) ^ 2 := by
    calc
      ‖a + b‖ ^ 4 = (‖a + b‖ ^ 2) ^ 2 := by ring
      _ ≤ (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2)]

private lemma complex_sub_norm_pow_four_le (a b : ℂ) :
    ‖a - b‖ ^ 4 ≤ 8 * (‖a‖ ^ 4 + ‖b‖ ^ 4) := by
  simpa [sub_eq_add_neg] using complex_add_norm_pow_four_le a (-b)

/-- M. Riesz `L^4` bound for the nonnegative-frequency Szegő projection of any complex
trigonometric polynomial of degree `≤ L`. -/
private lemma m_riesz_l4_szego (L : ℕ) (c : ℤ → ℂ) :
    let T := fun θ : ℝ => ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    let Snonneg := fun θ : ℝ => ∑ n ∈ Finset.Icc (0 : ℤ) (L : ℤ), c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Snonneg θ‖ ^ 4 ≤
      10368 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T θ‖ ^ 4) := by
  intro T Snonneg
  -- Helper for real-valued trig polynomials (including the constant mode `n = 0`).
  have hreal_case : ∀ (d : ℤ → ℂ), (∀ n : ℤ, d (-n) = star (d n)) →
      let R := fun θ : ℝ => ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), d n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
      let SR := fun θ : ℝ => ∑ n ∈ Finset.Icc (0 : ℤ) (L : ℤ), d n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖SR θ‖ ^ 4 ≤
        648 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖R θ‖ ^ 4) := by
    intro d hd R SR
    let d0 : ℤ → ℂ := fun n => if n = 0 then 0 else d n
    have hd0_real : ∀ n : ℤ, d0 (-n) = star (d0 n) := fun n => by
      dsimp [d0]; by_cases hn : n = 0
      · subst hn; simp
      · rw [ite_eq_right (neg_ne_zero.mpr hn), ite_eq_right hn]; exact hd n
    have hd0_0 : d0 0 = 0 := by simp [d0]
    let R0 : ℝ → ℂ := fun θ => ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), d0 n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    let SR0 : ℝ → ℂ := fun θ => ∑ n ∈ Finset.Icc (1 : ℤ) (L : ℤ), d0 n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    have hR0_eq : ∀ θ : ℝ, R0 θ = R θ - d 0 := by
      intro θ
      dsimp [R0, R, d0]
      have h0 : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by rw [Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
      simp only [↓reduceIte, zero_mul, zero_add, Int.cast_zero, Complex.exp_zero, mul_one]
      have herase : ∑ x ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
          (if x = 0 then 0 else d x) * Complex.exp ((x : ℂ) * (θ : ℂ) * I) =
          ∑ x ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0, d x * Complex.exp ((x : ℂ) * (θ : ℂ) * I) :=
        Finset.sum_congr rfl fun x hx => by rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
      rw [herase]; ring
    have hSR_eq : ∀ θ : ℝ, SR θ = d 0 + SR0 θ := by
      intro θ
      dsimp [SR, SR0, d0]
      have hsplit : Finset.Icc (0 : ℤ) (L : ℤ) = insert 0 (Finset.Icc 1 (L : ℤ)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
      congr 1
      exact Finset.sum_congr rfl fun x hx => by
        rw [ite_eq_right (by simp only [Finset.mem_Icc] at hx; omega)]
    -- Mean bound: `‖d 0‖^4 ≤ (2π)⁻¹ ∫ ‖R θ‖^4` via Cauchy–Schwarz twice on `d 0 = (2π)⁻¹ ∫ R θ`.
    have hd0_int : d 0 = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, R θ := by
      dsimp [R]
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
        rw [Finset.sum_eq_single (0 : ℤ)]
        · have h2piC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
          simp only [ite_true]
          field_simp [h2piC]
        · intro n _ hn0; rw [ite_eq_right hn0, mul_zero]
        · intro h0; exfalso; apply h0; rw [Finset.mem_Icc]; omega
      · intro n _; exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    have hd0_le : ‖d 0‖ ^ 4 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖R θ‖ ^ 4 := by
      have hR_cont : Continuous R := by dsimp [R]; fun_prop
      have h1 : ‖d 0‖ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖R θ‖ := by
        rw [hd0_int, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.two_pi_pos]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
          (inv_nonneg.mpr Real.two_pi_pos.le)
      have hcs : ∀ (f : ℝ → ℝ), Continuous f → (∀ θ, 0 ≤ f θ) →
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f θ) ^ 2 ≤
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f θ ^ 2 := by
        intro f hf _
        let a : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f θ
        have hnn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (f θ - a) ^ 2 :=
          mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
            (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => sq_nonneg _)
        have hexp : ∀ θ : ℝ, (f θ - a) ^ 2 = f θ ^ 2 - 2 * a * f θ + a ^ 2 := fun _ => by ring
        simp_rw [hexp] at hnn
        have hi2 : IntervalIntegrable (fun θ => f θ ^ 2) volume 0 (2 * Real.pi) :=
          Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
        have hi1 : IntervalIntegrable (fun θ => 2 * a * f θ) volume 0 (2 * Real.pi) :=
          Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
        rw [intervalIntegral.integral_add (hi2.sub hi1) intervalIntegrable_const,
          intervalIntegral.integral_sub hi2 hi1, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnn
        have hmul : (2 * Real.pi)⁻¹ * (2 * Real.pi * a ^ 2) = a ^ 2 := by
          field_simp [Real.two_pi_pos.ne']
        have hlin : (2 * Real.pi)⁻¹ *
            ((∫ θ in (0 : ℝ)..2 * Real.pi, f θ ^ 2) - 2 * a * (∫ θ in (0 : ℝ)..2 * Real.pi, f θ) +
              2 * Real.pi * a ^ 2) =
            (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, f θ ^ 2) - a ^ 2 := by
          have : (2 * Real.pi)⁻¹ * (2 * a * ∫ θ in (0 : ℝ)..2 * Real.pi, f θ) = 2 * a ^ 2 := by
            dsimp [a]; ring
          linarith [hmul, mul_add (2 * Real.pi)⁻¹ ((∫ θ in (0 : ℝ)..2 * Real.pi, f θ ^ 2) -
              2 * a * ∫ θ in (0 : ℝ)..2 * Real.pi, f θ) (2 * Real.pi * a ^ 2),
            mul_sub (2 * Real.pi)⁻¹ (∫ θ in (0 : ℝ)..2 * Real.pi, f θ ^ 2)
              (2 * a * ∫ θ in (0 : ℝ)..2 * Real.pi, f θ)]
        linarith
      have hsq1 := hcs (fun θ => ‖R θ‖) hR_cont.norm (fun _ => norm_nonneg _)
      have hsq2 := hcs (fun θ => ‖R θ‖ ^ 2) (hR_cont.norm.pow 2) (fun _ => sq_nonneg _)
      have h2 : ‖d 0‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖R θ‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hsq1
      have h4 : ‖d 0‖ ^ 4 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (‖R θ‖ ^ 2) ^ 2 := by
        calc
          ‖d 0‖ ^ 4 = (‖d 0‖ ^ 2) ^ 2 := by ring
          _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖R θ‖ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h2 2
          _ ≤ _ := hsq2
      simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ => by ring] using h4
    have hR0_l4 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖R0 θ‖ ^ 4 ≤
        16 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖R θ‖ ^ 4) := by
      have hi1 : IntervalIntegrable (fun θ => ‖R0 θ‖ ^ 4) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by dsimp [R0]; fun_prop) 0 (2 * Real.pi)
      have hi2 : IntervalIntegrable (fun θ => 8 * (‖R θ‖ ^ 4 + ‖d 0‖ ^ 4)) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by dsimp [R]; fun_prop) 0 (2 * Real.pi)
      have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le hi1 hi2
        (fun θ _ => by rw [hR0_eq θ]; exact complex_sub_norm_pow_four_le _ _)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by dsimp [R]; fun_prop) 0 (2 * Real.pi))
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
      have hconst : (2 * Real.pi)⁻¹ * (2 * Real.pi * ‖d 0‖ ^ 4) = ‖d 0‖ ^ 4 := by
        field_simp [Real.two_pi_pos.ne']
      linarith [hd0_le, hmul, hconst]
    have hSR0_l4 := (m_riesz_l4_real_zero_mean L d0 hd0_real hd0_0).trans
      (mul_le_mul_of_nonneg_left hR0_l4 (by norm_num))
    have hiSR : IntervalIntegrable (fun θ => ‖SR θ‖ ^ 4) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by dsimp [SR]; fun_prop) 0 (2 * Real.pi)
    have hiSR_rhs : IntervalIntegrable (fun θ => 8 * (‖d 0‖ ^ 4 + ‖SR0 θ‖ ^ 4)) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by dsimp [SR0]; fun_prop) 0 (2 * Real.pi)
    have hmono2 := intervalIntegral.integral_mono_on Real.two_pi_pos.le hiSR hiSR_rhs
      (fun θ _ => by rw [hSR_eq θ]; exact complex_add_norm_pow_four_le _ _)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by dsimp [SR0]; fun_prop) 0 (2 * Real.pi)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono2
    have hmul2 := mul_le_mul_of_nonneg_left hmono2 (inv_nonneg.mpr Real.two_pi_pos.le)
    have hconst2 : (2 * Real.pi)⁻¹ * (2 * Real.pi * ‖d 0‖ ^ 4) = ‖d 0‖ ^ 4 := by
      field_simp [Real.two_pi_pos.ne']
    linarith [hd0_le, hSR0_l4, hmul2, hconst2]
  -- Now split `c` into Hermitian (real-valued) and skew-Hermitian (imaginary-valued) parts.
  let cR : ℤ → ℂ := fun n => (c n + star (c (-n))) / 2
  let cI : ℤ → ℂ := fun n => (c n - star (c (-n))) / (2 * I)
  have hcR_real : ∀ n : ℤ, cR (-n) = star (cR n) := fun n => by
    dsimp [cR]
    simp only [neg_neg, map_div₀, map_add, Complex.conj_conj, Complex.conj_ofNat]
    ring
  have hcI_real : ∀ n : ℤ, cI (-n) = star (cI n) := fun n => by
    dsimp [cI]
    simp only [neg_neg, map_div₀, map_sub, map_mul, Complex.conj_conj,
      Complex.conj_I, Complex.conj_ofNat]
    have h2I : (2 * I : ℂ) ≠ 0 := by simp
    field_simp [h2I]; ring
  let TR : ℝ → ℂ := fun θ => ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cR n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
  let TI : ℝ → ℂ := fun θ => ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cI n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
  let SR : ℝ → ℂ := fun θ => ∑ n ∈ Finset.Icc (0 : ℤ) (L : ℤ), cR n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
  let SI : ℝ → ℂ := fun θ => ∑ n ∈ Finset.Icc (0 : ℤ) (L : ℤ), cI n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
  have hstarT : ∀ θ : ℝ, star (T θ) =
      ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), star (c (-n)) * Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
    intro θ
    dsimp [T]; rw [map_sum]
    refine Finset.sum_bij (fun n _ => -n) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro a _ b _ h; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨-m, by simp; omega, by omega⟩
    · intro n _
      rw [neg_neg, map_mul, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      congr 1; congr 1; push_cast; ring
  have hTR_eq : ∀ θ : ℝ, TR θ = (T θ + star (T θ)) / 2 := by
    intro θ
    rw [hstarT θ]
    dsimp [TR, T, cR]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hTI_eq : ∀ θ : ℝ, TI θ = (T θ - star (T θ)) / (2 * I) := by
    intro θ
    rw [hstarT θ]
    dsimp [TI, T, cI]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hS_eq : ∀ θ : ℝ, Snonneg θ = SR θ + I * SI θ := by
    intro θ
    dsimp [Snonneg, SR, SI, cR, cI]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h2I : (2 * I : ℂ) ≠ 0 := by simp
    field_simp [h2I]; ring
  have hTR_le : ∀ θ : ℝ, ‖TR θ‖ ^ 4 ≤ ‖T θ‖ ^ 4 := fun θ => by
    have h1 : ‖TR θ‖ ≤ ‖T θ‖ := by
      rw [hTR_eq θ, norm_div, Complex.norm_ofNat]
      have hadd : ‖T θ + star (T θ)‖ ≤ 2 * ‖T θ‖ := by
        calc
          ‖T θ + star (T θ)‖ ≤ ‖T θ‖ + ‖star (T θ)‖ := norm_add_le _ _
          _ = 2 * ‖T θ‖ := by rw [norm_star]; ring
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) h1 4
  have hTI_le : ∀ θ : ℝ, ‖TI θ‖ ^ 4 ≤ ‖T θ‖ ^ 4 := fun θ => by
    have h1 : ‖TI θ‖ ≤ ‖T θ‖ := by
      rw [hTI_eq θ, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have hsub : ‖T θ - star (T θ)‖ ≤ 2 * ‖T θ‖ := by
        calc
          ‖T θ - star (T θ)‖ ≤ ‖T θ‖ + ‖star (T θ)‖ := norm_sub_le _ _
          _ = 2 * ‖T θ‖ := by rw [norm_star]; ring
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) h1 4
  have hSR_bd : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖SR θ‖ ^ 4 ≤
      648 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T θ‖ ^ 4) := by
    refine (hreal_case cR hcR_real).trans ?_
    gcongr
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (Continuous.intervalIntegrable (by dsimp [TR]; fun_prop) 0 (2 * Real.pi))
      (Continuous.intervalIntegrable (by dsimp [T]; fun_prop) 0 (2 * Real.pi))
      (fun θ _ => hTR_le θ)
  have hSI_bd : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖SI θ‖ ^ 4 ≤
      648 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T θ‖ ^ 4) := by
    refine (hreal_case cI hcI_real).trans ?_
    gcongr
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (Continuous.intervalIntegrable (by dsimp [TI]; fun_prop) 0 (2 * Real.pi))
      (Continuous.intervalIntegrable (by dsimp [T]; fun_prop) 0 (2 * Real.pi))
      (fun θ _ => hTI_le θ)
  have hpt : ∀ θ : ℝ, ‖Snonneg θ‖ ^ 4 ≤ 8 * (‖SR θ‖ ^ 4 + ‖SI θ‖ ^ 4) := fun θ => by
    rw [hS_eq θ]
    simpa [norm_mul, Complex.norm_I] using complex_add_norm_pow_four_le (SR θ) (I * SI θ)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    (Continuous.intervalIntegrable (by dsimp [Snonneg]; fun_prop) 0 (2 * Real.pi))
    (Continuous.intervalIntegrable (by dsimp [SR, SI]; fun_prop) 0 (2 * Real.pi))
    (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by dsimp [SR]; fun_prop) 0 (2 * Real.pi))
    (Continuous.intervalIntegrable (by dsimp [SI]; fun_prop) 0 (2 * Real.pi))] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [mul_left_comm (2 * Real.pi)⁻¹ 8, mul_add] at hmul
  linarith

/-- M. Riesz `L^4` bound for frequency projection onto `[0, d]` inside `[-L, L]`. -/
private lemma m_riesz_l4_interval (L d : ℕ) (hdL : d ≤ L) (c : ℤ → ℂ) :
    let T := fun θ : ℝ => ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    let P := fun θ : ℝ => ∑ n ∈ Finset.Icc (0 : ℤ) (d : ℤ), c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P θ‖ ^ 4 ≤
      165888 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T θ‖ ^ 4) := by
  intro T P
  let M : ℕ := L + d + 1
  let cPad : ℤ → ℂ := fun n => if -(L : ℤ) ≤ n ∧ n ≤ (L : ℤ) then c n else 0
  let cShift : ℤ → ℂ := fun m => cPad (m + ((d + 1 : ℕ) : ℤ))
  let S1 : ℝ → ℂ := fun θ => ∑ n ∈ Finset.Icc (0 : ℤ) (L : ℤ), c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
  let TShift : ℝ → ℂ := fun θ => ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    cShift m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)
  let S2 : ℝ → ℂ := fun θ => ∑ m ∈ Finset.Icc (0 : ℤ) (M : ℤ),
    cShift m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)
  have hTShift_eq : ∀ θ : ℝ, TShift θ = Complex.exp (-(((d + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) * T θ := by
    intro θ
    dsimp [TShift, T, cShift, cPad]
    rw [Finset.mul_sum]
    have hsub : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (if -(L : ℤ) ≤ m + ((d : ℤ) + 1) ∧ m + ((d : ℤ) + 1) ≤ (L : ℤ)
          then c (m + ((d : ℤ) + 1)) else 0) * Complex.exp ((m : ℂ) * (θ : ℂ) * I) =
        ∑ m ∈ Finset.Icc (-(L : ℤ) - ((d : ℤ) + 1)) ((L : ℤ) - ((d : ℤ) + 1)),
          c (m + ((d : ℤ) + 1)) * Complex.exp ((m : ℂ) * (θ : ℂ) * I) := by
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc (-(L : ℤ) - ((d : ℤ) + 1)) ((L : ℤ) - ((d : ℤ) + 1)))
        (s₂ := Finset.Icc (-(M : ℤ)) (M : ℤ))]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        rw [ite_eq_left ⟨by omega, by omega⟩]
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; dsimp [M]; omega
      · intro m _ hm
        simp only [Finset.mem_Icc] at hm
        rw [ite_eq_right (by omega), zero_mul]
    rw [hsub]
    refine Finset.sum_bij (fun m _ => m + ((d : ℤ) + 1)) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro a _ b _ h; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn
      exact ⟨n - ((d : ℤ) + 1), by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro m _
      symm
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hP_eq : ∀ θ : ℝ, P θ = S1 θ - Complex.exp (((d + 1 : ℕ) : ℂ) * (θ : ℂ) * I) * S2 θ := by
    intro θ
    have hS2_eq : Complex.exp (((d + 1 : ℕ) : ℂ) * (θ : ℂ) * I) * S2 θ =
        ∑ n ∈ Finset.Icc ((d : ℤ) + 1) (L : ℤ), c n * Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
      dsimp [S2, cShift, cPad]
      rw [Finset.mul_sum]
      have hsub : ∑ m ∈ Finset.Icc (0 : ℤ) (M : ℤ),
          Complex.exp (((d + 1 : ℕ) : ℂ) * (θ : ℂ) * I) *
            ((if -(L : ℤ) ≤ m + ((d : ℤ) + 1) ∧ m + ((d : ℤ) + 1) ≤ (L : ℤ)
              then c (m + ((d : ℤ) + 1)) else 0) * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) =
          ∑ m ∈ Finset.Icc (0 : ℤ) ((L : ℤ) - ((d : ℤ) + 1)),
            Complex.exp (((d + 1 : ℕ) : ℂ) * (θ : ℂ) * I) *
              (c (m + ((d : ℤ) + 1)) * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) := by
        symm
        rw [← Finset.sum_subset (s₁ := Finset.Icc (0 : ℤ) ((L : ℤ) - ((d : ℤ) + 1)))
          (s₂ := Finset.Icc (0 : ℤ) (M : ℤ))]
        · refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm; rw [ite_eq_left ⟨by omega, by omega⟩]
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; dsimp [M]; omega
        · intro m hm1 hm2
          simp only [Finset.mem_Icc] at hm1 hm2
          rw [ite_eq_right (by omega), zero_mul, mul_zero]
      rw [hsub]
      refine Finset.sum_bij (fun m _ => m + ((d : ℤ) + 1)) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro a _ b _ h; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn
        exact ⟨n - ((d : ℤ) + 1), by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro m _
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
    rw [hS2_eq]
    dsimp [P, S1]
    have hsplit : Finset.Icc (0 : ℤ) (L : ℤ) =
        Finset.Icc (0 : ℤ) (d : ℤ) ∪ Finset.Icc ((d : ℤ) + 1) (L : ℤ) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (0 : ℤ) (d : ℤ)) (Finset.Icc ((d : ℤ) + 1) (L : ℤ)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]; ring
  have hS1_bd := m_riesz_l4_szego L c
  have hS2_bd : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖S2 θ‖ ^ 4 ≤
      10368 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T θ‖ ^ 4) := by
    have h := m_riesz_l4_szego M cShift
    change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖S2 θ‖ ^ 4 ≤
      10368 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖TShift θ‖ ^ 4) at h
    have hnorm : ∀ θ : ℝ, ‖TShift θ‖ ^ 4 = ‖T θ‖ ^ 4 := fun θ => by
      rw [hTShift_eq θ, norm_mul]
      have h1 : ‖Complex.exp (-(((d + 1 : ℕ) : ℂ) * (θ : ℂ) * I))‖ = 1 := by
        have heq : -(((d + 1 : ℕ) : ℂ) * (θ : ℂ) * I) = (((-((d + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I) := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
    simpa only [hnorm] using h
  have hpt : ∀ θ : ℝ, ‖P θ‖ ^ 4 ≤ 8 * (‖S1 θ‖ ^ 4 + ‖S2 θ‖ ^ 4) := fun θ => by
    rw [hP_eq θ]
    have h1 : ‖Complex.exp (((d + 1 : ℕ) : ℂ) * (θ : ℂ) * I)‖ = 1 := by
      have heq : (((d + 1 : ℕ) : ℂ) * (θ : ℂ) * I) = ((((d + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    simpa only [norm_mul, h1, one_mul] using complex_sub_norm_pow_four_le (S1 θ)
      (Complex.exp (((d + 1 : ℕ) : ℂ) * (θ : ℂ) * I) * S2 θ)
  have hiS1 : IntervalIntegrable (fun θ => ‖S1 θ‖ ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [S1]; fun_prop) 0 (2 * Real.pi)
  have hiS2 : IntervalIntegrable (fun θ => ‖S2 θ‖ ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [S2]; fun_prop) 0 (2 * Real.pi)
  have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (Continuous.intervalIntegrable (by dsimp [P]; fun_prop) 0 (2 * Real.pi))
    ((hiS1.add hiS2).const_mul 8)
    (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hiS1 hiS2] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [mul_left_comm (2 * Real.pi)⁻¹ 8, mul_add] at hmul
  linarith

/-- For `N = 2 * K` and `d ≤ K`, the polynomial formed from the first `d + 1` DFT coefficients
of `e : Fin N → ℂ` satisfies `‖Δ‖_{L^4(𝕋)}^4 ≤ 22560768 · N⁻¹ ∑_j ‖e_j‖^4`. -/
private lemma dft_truncation_l4_bound (K d : ℕ) (hK : 0 < K) (hdK : d ≤ K) (e : Fin (2 * K) → ℂ) :
    let N := 2 * K
    let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * I)
    let ehat := fun n : ℕ => (N : ℂ)⁻¹ * ∑ j : Fin N, e j * ω ^ (-(n * j.val : ℤ))
    let Δ := fun θ : ℝ => ∑ n ∈ Finset.range (d + 1), ehat n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Δ θ‖ ^ 4 ≤
      22560768 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 4) := by
  intro N ω ehat Δ
  have hN : 0 < N := by dsimp [N]; omega
  let g1 : ℝ → ℂ := fun θ => (N : ℂ)⁻¹ * ∑ j : Fin N,
    e j * (fejerKernel K (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) : ℂ)
  let g2 : ℝ → ℂ := fun θ => (N : ℂ)⁻¹ * ∑ j : Fin N,
    e j * (fejerKernel (2 * K) (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) : ℂ)
  let h : ℝ → ℂ := fun θ => 2 * g2 θ - g1 θ
  -- Express `g1` and `g2` as trig polynomials of degree `≤ 2K - 1`.
  let ehatZ : ℤ → ℂ := fun n => (N : ℂ)⁻¹ * ∑ j : Fin N, e j * ω ^ ((-n) * (j.val : ℤ))
  have hg_trig : ∀ (M : ℕ) (hM : 0 < M) (hML : M ≤ 2 * K) (θ : ℝ),
      (N : ℂ)⁻¹ * ∑ j : Fin N,
        e j * (fejerKernel M (θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) : ℂ) =
      ∑ n ∈ Finset.Icc (-((2 * K - 1 : ℕ) : ℤ)) ((2 * K - 1 : ℕ) : ℤ),
        (if n.natAbs < M then ((1 - (n.natAbs : ℝ) / (M : ℝ) : ℝ) : ℂ) * ehatZ n else 0) *
          Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
    intro M hM hML θ
    simp_rw [fejerKernel_eq_trigSum M hM, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ n ∈ Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1),
        (N : ℂ)⁻¹ * ∑ j : Fin N,
          e j * (((1 - (n.natAbs : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            Complex.exp ((n : ℂ) * ((θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * I)) =
        (((1 - (n.natAbs : ℝ) / (M : ℝ) : ℝ) : ℂ) * ehatZ n) *
          Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
      intro n _
      dsimp [ehatZ]
      have hterm : ∀ j : Fin N,
          Complex.exp ((n : ℂ) * ((θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * I) =
          Complex.exp ((n : ℂ) * (θ : ℂ) * I) * ω ^ ((-n) * (j.val : ℤ)) := fun j => by
        dsimp [ω]
        rw [← Complex.exp_int_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hterm]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hstep : ∀ n ∈ Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1),
        ∑ j : Fin N, (N : ℂ)⁻¹ * (e j * (((1 - (n.natAbs : ℝ) / (M : ℝ) : ℝ) : ℂ) *
          Complex.exp ((n : ℂ) * ((θ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * I))) =
        (((1 - (n.natAbs : ℝ) / (M : ℝ) : ℝ) : ℂ) * ehatZ n) *
          Complex.exp ((n : ℂ) * (θ : ℂ) * I) := fun n hn => by
      rw [← Finset.mul_sum]; exact hinner n hn
    rw [Finset.sum_congr rfl hstep]
    refine (Finset.sum_congr rfl fun n hn => ?_).trans
      (Finset.sum_subset (s₁ := Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1))
        (s₂ := Finset.Icc (-((2 * K - 1 : ℕ) : ℤ)) ((2 * K - 1 : ℕ) : ℤ)) ?_ ?_)
    · rw [Finset.mem_Icc] at hn
      rw [ite_eq_left (by omega)]
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n _ hn; simp only [Finset.mem_Icc] at hn
      rw [ite_eq_right (by omega), zero_mul]
  let cH : ℤ → ℂ := fun n =>
    2 * (if n.natAbs < 2 * K then ((1 - (n.natAbs : ℝ) / ((2 * K : ℕ) : ℝ) : ℝ) : ℂ) * ehatZ n else 0) -
      (if n.natAbs < K then ((1 - (n.natAbs : ℝ) / (K : ℝ) : ℝ) : ℂ) * ehatZ n else 0)
  have hh_eq : ∀ θ : ℝ, h θ = ∑ n ∈ Finset.Icc (-((2 * K - 1 : ℕ) : ℤ)) ((2 * K - 1 : ℕ) : ℤ),
      cH n * Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
    intro θ
    dsimp [h, g1, g2]
    rw [hg_trig (2 * K) (by omega) le_rfl θ, hg_trig K hK (by omega) θ,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [cH]; ring
  have hcH_on_0_d : ∀ n : ℤ, 0 ≤ n → n ≤ (d : ℤ) → cH n = ehat n.toNat := by
    intro n hn0 hnd
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    have hmK : m ≤ K := by omega
    have hm2K : m < 2 * K := by omega
    have hehat_eq : ehatZ (m : ℤ) = ehat m := by
      dsimp [ehatZ, ehat]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      congr 2; ring
    dsimp [cH]
    simp only [hm2K, ↓reduceIte, hehat_eq]
    by_cases hm_lt : m < K
    · rw [ite_eq_left hm_lt]
      have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      push_cast; field_simp [hK0]; ring
    · have hm_eq : m = K := by omega
      rw [hm_eq, ite_eq_right (lt_irrefl K), sub_zero]
      have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      push_cast; field_simp [hK0]; ring
  have hΔ_eq : ∀ θ : ℝ, Δ θ = ∑ n ∈ Finset.Icc (0 : ℤ) (d : ℤ), cH n * Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
    intro θ
    dsimp [Δ]
    refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
    · intro a _ b _ h; exact Int.ofNat.inj h
    · intro m hm; simp only [Finset.mem_Icc] at hm
      exact ⟨m.toNat, by simp only [Finset.mem_range]; omega, Int.toNat_of_nonneg hm.1⟩
    · intro n hn
      simp only [Finset.mem_range] at hn
      rw [hcH_on_0_d n (Int.natCast_nonneg n) (by omega), Int.toNat_natCast]
      simp
  -- Apply M. Riesz `L^4` on `[0, d] ⊆ [-(2K-1), 2K-1]` and bound `‖h‖_{L^4}^4 ≤ 136 N⁻¹ ∑ ‖e_j‖^4`.
  have hriesz := m_riesz_l4_interval (2 * K - 1) d (by omega) cH
  simp_rw [← hh_eq, ← hΔ_eq] at hriesz
  have hg1_bd := fejer_interp_l4_bound K N hK (by dsimp [N]; omega) e
  have hg2_bd := fejer_interp_l4_bound (2 * K) N (by omega) le_rfl e
  have hh_pt : ∀ θ : ℝ, ‖h θ‖ ^ 4 ≤ 128 * ‖g2 θ‖ ^ 4 + 8 * ‖g1 θ‖ ^ 4 := fun θ => by
    have h1 := complex_sub_norm_pow_four_le (2 * g2 θ) (g1 θ)
    have h2 : ‖2 * g2 θ‖ ^ 4 = 16 * ‖g2 θ‖ ^ 4 := by
      rw [norm_mul, Complex.norm_ofNat]; ring
    dsimp [h]; linarith
  have hig2 : IntervalIntegrable (fun θ => 128 * ‖g2 θ‖ ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [g2]; unfold fejerKernel; fun_prop) 0 (2 * Real.pi)
  have hig1 : IntervalIntegrable (fun θ => 8 * ‖g1 θ‖ ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [g1]; unfold fejerKernel; fun_prop) 0 (2 * Real.pi)
  have hh_l4 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖h θ‖ ^ 4 ≤
      136 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 4) := by
    have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (Continuous.intervalIntegrable (by dsimp [h, g1, g2]; unfold fejerKernel; fun_prop) 0 (2 * Real.pi))
      (hig2.add hig1)
      (fun θ _ => hh_pt θ)
    rw [intervalIntegral.integral_add hig2 hig1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
    rw [mul_add, mul_left_comm (2 * Real.pi)⁻¹ 128, mul_left_comm (2 * Real.pi)⁻¹ 8] at hmul
    linarith [hg1_bd, hg2_bd]
  linarith

/-! ### Part 5: Parseval for `Φ̃` and the main `log d`-free uniformity theorem -/

private lemma phiTilde_sq_eq_circle_l2 (P Q : Polynomial ℂ) (d : ℕ)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    (sourcePhiTilde P Q d) ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (‖P.eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 + ‖Q.eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 - 1) ^ 2 := by
  unfold sourcePhiTilde
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [← trigPoly_l2_eq_sum_sq (Finset.Icc (-(d : ℤ)) (d : ℤ)) (sourceAutocorrDefect P Q d)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have hz : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hsum : ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
      sourceAutocorrDefect P Q d n * Complex.exp ((n : ℂ) * (θ : ℂ) * I) =
      ((‖P.eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 + ‖Q.eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 - 1 : ℝ) : ℂ) := by
    have h := sourceAutocorrDefect_laurent_circle P Q d hp hq (Complex.exp ((θ : ℂ) * I)) hz
    rw [← h]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_int_mul]
    congr 2; ring
  dsimp only
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

set_option maxHeartbeats 600000 in
/-- Core uniform autocorrelation-loss estimate for Algorithm 1:
for `N = 2^m = 2K` with `d ≤ K` and `max 2 (2 log(1/δ)) ≤ r^K`,
`Φ̃(P, Q̃_{2,N}) ≤ 350000 · log(1/δ) / r^K`, with **no** `1/(r - 1)` or `d` factor. -/
theorem source_algorithm_one_phiTilde_decay_bound
    (P Q : Polynomial ℂ) (d m : ℕ) (δ r : ℝ)
    (hPdeg : P.natDegree ≤ d) (hQdeg : Q.natDegree ≤ d)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 1 < r) (hrc : r ^ d * (1 - δ) ≤ 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ)
    (hQr : 0 < (Q.eval 0).re) (hQi : (Q.eval 0).im = 0)
    (hQn : ∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0)
    (hQc : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1)
    (hm : 1 ≤ m) (hdK : d ≤ 2 ^ (m - 1))
    (hrK : 2 ≤ r ^ (2 ^ (m - 1)))
    (hrKM : 2 * Real.log (1 / δ) ≤ r ^ (2 ^ (m - 1))) :
    sourcePhiTilde P (canonicalComplementFourierPolynomial P d m) d ≤
      350000 * Real.log (1 / δ) / r ^ (2 ^ (m - 1)) := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel] at hdK hrK hrKM ⊢
    let K : ℕ := 2 ^ k
    let N : ℕ := 2 * K
    have hK : 0 < K := by dsimp [K]; positivity
    have hN : 0 < N := by dsimp [N]; omega
    have hNpow : 2 ^ (k + 1) = N := by dsimp [N, K]; rw [pow_succ]; ring
    have hdN : d < N := by dsimp [N]; omega
    let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * I)
    have hω : IsPrimitiveRoot ω N := by
      convert Complex.isPrimitiveRoot_exp N hN.ne' using 1
      dsimp [ω]; congr 1; push_cast; ring
    have hωnorm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    let A := fun n : ℕ => (N : ℂ)⁻¹ * ∑ l : Fin N,
      ((Real.log (1 - ‖P.eval (ω ^ l.val)‖ ^ 2) : ℝ) : ℂ) * ω ^ (-(n * l.val : ℤ))
    let E := fun j : Fin N => (2 : ℂ)⁻¹ * A 0 +
      ∑ l ∈ Finset.range (K + 1), if l = 0 then 0 else A l * ω ^ (l * j.val)
    let L := fun j : Fin N => canonicalComplementLogSeries P (ω ^ j.val)
    let e := fun j : Fin N => Complex.exp (E j) - Q.eval (ω ^ j.val)
    let ehat := fun n : ℕ => (N : ℂ)⁻¹ * ∑ j : Fin N, e j * ω ^ (-(n * j.val : ℤ))
    let Qtilde := canonicalComplementFourierPolynomial P d (k + 1)
    -- Step 1: Match `(Qtilde - Q).coeff n = ehat n` for `n ≤ d`.
    have hcoeff_eq : ∀ n : ℕ, n ≤ d → Qtilde.coeff n - Q.coeff n = ehat n := by
      intro n hn
      have hnN : n < N := by omega
      have hQtilde_n : Qtilde.coeff n =
          (N : ℂ)⁻¹ * ∑ j : Fin N, Complex.exp (E j) * ω ^ (-(n * j.val : ℤ)) := by
        dsimp [Qtilde]
        rw [canonicalComplementFourierPolynomial_coeff P d (k + 1) n hn]
        have hrun := canonicalComplementFourierRun_coefficients P d (k + 1)
          ⟨n % 2 ^ (k + 1), Nat.mod_lt _ (by positivity)⟩
        dsimp only at hrun
        rw [hrun]
        have hmod : n % 2 ^ (k + 1) = n := Nat.mod_eq_of_lt (by omega)
        have hdiv : N / 2 = K := Nat.mul_div_cancel_left K (by norm_num)
        have hfin : ∀ (f : ℕ → ℂ), (∑ j : Fin (2 ^ (k + 1)), f j.val) = ∑ j : Fin N, f j.val :=
          fun f => by rw [Fin.sum_univ_eq_sum_range f (2 ^ (k + 1)), Fin.sum_univ_eq_sum_range f N, hNpow]
        have hA_eq : ∀ q : ℕ,
            ((2 ^ (k + 1) : ℕ) : ℂ)⁻¹ *
              ∑ l : Fin (2 ^ (k + 1)),
                ((Real.log (1 - ‖P.eval (Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ l.val)‖ ^ 2) : ℝ) : ℂ) *
                  Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ (-(q * l.val : ℤ)) =
            A q := by
          intro q
          dsimp only [A, ω]
          rw [hfin (fun lv => ((Real.log (1 - ‖P.eval (Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ lv)‖ ^ 2) : ℝ) : ℂ) *
            Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ (-(q * lv : ℤ)))]
          rw [hNpow]
        have hE_eq : ∀ jv : ℕ,
            (2 : ℂ)⁻¹ *
                (((2 ^ (k + 1) : ℕ) : ℂ)⁻¹ *
                  ∑ l : Fin (2 ^ (k + 1)),
                    ((Real.log (1 - ‖P.eval (Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ l.val)‖ ^ 2) : ℝ) : ℂ) *
                      Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ (-(((0 : ℕ) : ℤ) * (l.val : ℤ)))) +
              ∑ l ∈ Finset.range (2 ^ (k + 1) / 2 + 1),
                (if l = 0 then 0
                  else (((2 ^ (k + 1) : ℕ) : ℂ)⁻¹ *
                    ∑ j' : Fin (2 ^ (k + 1)),
                      ((Real.log (1 - ‖P.eval (Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ j'.val)‖ ^ 2) : ℝ) : ℂ) *
                        Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ (-(l * j'.val : ℤ))) *
                    Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ (l * jv)) =
            (2 : ℂ)⁻¹ * A 0 + ∑ l ∈ Finset.range (K + 1), if l = 0 then 0 else A l * ω ^ (l * jv) := by
          intro jv
          rw [hA_eq 0, hNpow, hdiv]
        rw [hfin (fun jv =>
          Complex.exp ((2 : ℂ)⁻¹ *
              (((2 ^ (k + 1) : ℕ) : ℂ)⁻¹ *
                ∑ l : Fin (2 ^ (k + 1)),
                  ((Real.log (1 - ‖P.eval (Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ l.val)‖ ^ 2) : ℝ) : ℂ) *
                    Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ (-(((0 : ℕ) : ℤ) * (l.val : ℤ)))) +
            ∑ l ∈ Finset.range (2 ^ (k + 1) / 2 + 1),
              if l = 0 then 0
              else (((2 ^ (k + 1) : ℕ) : ℂ)⁻¹ *
                ∑ j' : Fin (2 ^ (k + 1)),
                  ((Real.log (1 - ‖P.eval (Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ j'.val)‖ ^ 2) : ℝ) : ℂ) *
                    Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ (-(l * j'.val : ℤ))) *
                Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ (l * jv)) *
          Complex.exp ((2 * Real.pi / ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) * I) ^ (-((n % 2 ^ (k + 1) : ℕ) * jv : ℤ)))]
        simp_rw [hE_eq, hmod, hNpow]
        rfl
      have hQ_n : Q.coeff n = (N : ℂ)⁻¹ * ∑ j : Fin N, Q.eval (ω ^ j.val) * ω ^ (-(n * j.val : ℤ)) := by
        -- Exact DFT recovery for polynomials of degree `< N`.
        have hQlt : Q.natDegree < N := lt_of_le_of_lt hQdeg hdN
        have hsum_eval : ∑ j : Fin N, Q.eval (ω ^ j.val) * ω ^ (-(n * j.val : ℤ)) =
            ∑ m ∈ Finset.range N, Q.coeff m * ∑ j : Fin N, ω ^ (((m : ℤ) - (n : ℤ)) * (j.val : ℤ)) := by
          have hexp : ∀ j : Fin N,
              Q.eval (ω ^ j.val) * ω ^ (-(n * j.val : ℤ)) =
              ∑ m ∈ Finset.range N, Q.coeff m * ω ^ (((m : ℤ) - (n : ℤ)) * (j.val : ℤ)) := by
            intro j
            rw [Polynomial.eval_eq_sum_range' hQlt, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hωnorm]; norm_num)
            rw [mul_assoc, ← pow_mul, mul_comm j.val m, ← zpow_natCast ω (m * j.val), ← zpow_add₀ hω0]
            congr 2; push_cast; ring
          simp_rw [hexp]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum ..).symm
        rw [hsum_eval]
        have hinner : ∀ m ∈ Finset.range N,
            Q.coeff m * ∑ j : Fin N, ω ^ (((m : ℤ) - (n : ℤ)) * (j.val : ℤ)) =
            if m = n then Q.coeff n * (N : ℂ) else 0 := by
          intro m hm
          rw [Finset.mem_range] at hm
          rw [root_orthogonality_fin N hN ((m : ℤ) - (n : ℤ))]
          by_cases hmn : m = n
          · subst hmn; simp
          · rw [ite_eq_right hmn]
            have hndvd : ¬ ((N : ℤ) ∣ (m : ℤ) - (n : ℤ)) := by
              intro ⟨t, ht⟩
              rcases lt_trichotomy t 0 with hlt | rfl | hgt
              · nlinarith
              · omega
              · nlinarith
            rw [ite_eq_right hndvd, mul_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hnN)]
        have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hNC]
      rw [hQtilde_n, hQ_n, ← mul_sub, ← Finset.sum_sub_distrib]
      dsimp [ehat, e]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    -- Step 2: Bound `N⁻¹ ∑ ‖e j‖^2` and `N⁻¹ ∑ ‖e j‖^4`.
    have hE_re := discrete_log_re_bound P d K δ r hPdeg hδ hδ1 hr hrc hP hK hrK hrKM
    have hlog_l2 := discrete_log_l2_bound P d K δ r hPdeg hδ hδ1 hr hrc hP hK hrK
    have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he_le_log : ∀ j : Fin N, ‖e j‖ ≤ 3 * ‖E j - L j‖ := by
      intro j
      have hzj : ‖ω ^ j.val‖ = 1 := by rw [norm_pow, hωnorm, one_pow]
      have hQL : Complex.exp (L j) = Q.eval (ω ^ j.val) :=
        canonicalComplementLogSeries_exp P Q d δ r hPdeg hδ hδ1 hr hrc hP hQr hQi hQn hQc
          (ω ^ j.val) hzj.le
      have hL_re : (L j).re ≤ 0 := by
        have hQnorm : ‖Q.eval (ω ^ j.val)‖ ≤ 1 := by
          nlinarith [hQc (ω ^ j.val) hzj, norm_nonneg (Q.eval (ω ^ j.val)), sq_nonneg ‖P.eval (ω ^ j.val)‖]
        have hexp_le : Real.exp (L j).re ≤ 1 := by
          rwa [← Complex.norm_exp, hQL]
        exact Real.exp_le_one_iff.mp hexp_le
      have hmax : max (L j).re (E j).re ≤ 1 := max_le (by linarith) (hE_re j)
      have hmv := norm_exp_sub_exp_le (L j) (E j)
      rw [hQL] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hmax).trans hexp1) (norm_nonneg _))
    have he_le_4 : ∀ j : Fin N, ‖e j‖ ≤ 4 := by
      intro j
      have hzj : ‖ω ^ j.val‖ = 1 := by rw [norm_pow, hωnorm, one_pow]
      have hQnorm : ‖Q.eval (ω ^ j.val)‖ ≤ 1 := by
        nlinarith [hQc (ω ^ j.val) hzj, norm_nonneg (Q.eval (ω ^ j.val)), sq_nonneg ‖P.eval (ω ^ j.val)‖]
      have hEnorm : ‖Complex.exp (E j)‖ ≤ 3 := by
        rw [Complex.norm_exp]
        exact (Real.exp_le_exp.mpr (hE_re j)).trans hexp1
      have htri : ‖e j‖ ≤ ‖Complex.exp (E j)‖ + ‖Q.eval (ω ^ j.val)‖ := norm_sub_le _ _
      linarith
    have he_l2 : (N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 2 ≤ 144 * (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2 := by
      have hsum : ∑ j : Fin N, ‖e j‖ ^ 2 ≤ 9 * ∑ j : Fin N, ‖E j - L j‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := he_le_log j
        nlinarith [norm_nonneg (e j), norm_nonneg (E j - L j)]
      have h1 : (N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 2 ≤ 9 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖E j - L j‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
        linarith
      calc
        (N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 2
            ≤ 9 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖E j - L j‖ ^ 2) := h1
        _ ≤ 9 * (16 * (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog_l2 (by norm_num)
        _ = 144 * (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2 := by ring
    have he_l4 : (N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 4 ≤ 2304 * (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2 := by
      have hsum : ∑ j : Fin N, ‖e j‖ ^ 4 ≤ 16 * ∑ j : Fin N, ‖e j‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := he_le_4 j
        have h2 : ‖e j‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg (e j)]
        nlinarith [sq_nonneg ‖e j‖]
      have h1 : (N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 4 ≤ 16 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
        linarith
      calc
        (N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 4
            ≤ 16 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 2) := h1
        _ ≤ 16 * (144 * (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2) :=
            mul_le_mul_of_nonneg_left he_l2 (by norm_num)
        _ = 2304 * (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2 := by ring
    -- Step 3: Circle `L^2` and `L^4` norms of `Δ(θ) = Qtilde(e^{iθ}) - Q(e^{iθ})`.
    let Δ : ℝ → ℂ := fun θ => ∑ n ∈ Finset.range (d + 1), ehat n * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
    have hΔ_eval : ∀ θ : ℝ, Δ θ = Qtilde.eval (Complex.exp ((θ : ℂ) * I)) - Q.eval (Complex.exp ((θ : ℂ) * I)) := by
      intro θ
      have hQt_deg : Qtilde.natDegree ≤ d := canonicalComplementFourierPolynomial_natDegree P d (k + 1)
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQt_deg),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQdeg), ← Finset.sum_sub_distrib]
      dsimp [Δ]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_range] at hn
      rw [← sub_mul, hcoeff_eq n (by omega), ← Complex.exp_nat_mul]
      congr 2; ring
    have hΔ_l2 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Δ θ‖ ^ 2 ≤
        144 * (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2 := by
      have hparseval_Δ : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Δ θ‖ ^ 2 =
          ∑ n ∈ Finset.range (d + 1), ‖ehat n‖ ^ 2 := by
        let cΔ : ℤ → ℂ := fun n => if 0 ≤ n then ehat n.toNat else 0
        have hrew : ∀ θ : ℝ, Δ θ = ∑ n ∈ Finset.Icc (0 : ℤ) (d : ℤ), cΔ n * Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
          intro θ
          dsimp [Δ]
          refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
          · intro a _ b _ h; exact Int.ofNat.inj h
          · intro m hm; simp only [Finset.mem_Icc] at hm
            exact ⟨m.toNat, by simp only [Finset.mem_range]; omega, Int.toNat_of_nonneg hm.1⟩
          · intro n _; simp [cΔ]
        simp_rw [hrew]
        rw [trigPoly_l2_eq_sum_sq (Finset.Icc (0 : ℤ) (d : ℤ)) cΔ]
        symm
        refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
        · intro a _ b _ h; exact Int.ofNat.inj h
        · intro m hm; simp only [Finset.mem_Icc] at hm
          exact ⟨m.toNat, by simp only [Finset.mem_range]; omega, Int.toNat_of_nonneg hm.1⟩
        · intro n _; simp [cΔ]
      have hsub_fin : ∑ n ∈ Finset.range (d + 1), ‖ehat n‖ ^ 2 ≤ ∑ q : Fin N, ‖ehat q.val‖ ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun n => ‖ehat n‖ ^ 2) N]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
      have hdft_p : ∑ q : Fin N, ‖ehat q.val‖ ^ 2 = (N : ℝ)⁻¹ * ∑ j : Fin N, ‖e j‖ ^ 2 :=
        discrete_parseval_dft N hN e
      rw [hparseval_Δ]
      exact (hsub_fin.trans_eq hdft_p).trans he_l2
    have hΔ_l4 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Δ θ‖ ^ 4 ≤
        22560768 * (2304 * (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2) :=
      (dft_truncation_l4_bound K d hK hdK e).trans (mul_le_mul_of_nonneg_left he_l4 (by norm_num))
    -- Step 4: Bound `(sourcePhiTilde P Qtilde d)^2 ≤ 8 ‖Δ‖_{L^2}^2 + 2 ‖Δ‖_{L^4}^4`.
    have hpt_res : ∀ θ : ℝ,
        (‖P.eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 + ‖Qtilde.eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 - 1) ^ 2 ≤
        8 * ‖Δ θ‖ ^ 2 + 2 * ‖Δ θ‖ ^ 4 := by
      intro θ
      have hz : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      set z : ℂ := Complex.exp ((θ : ℂ) * I)
      have hunit : ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1 := hQc z hz
      have hQnorm : ‖Q.eval z‖ ≤ 1 := by nlinarith [norm_nonneg (Q.eval z), sq_nonneg ‖P.eval z‖]
      have hQt : Qtilde.eval z = Q.eval z + Δ θ := by rw [hΔ_eval θ]; ring
      have hdiff_abs : |‖Qtilde.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2| ≤ 2 * ‖Δ θ‖ + ‖Δ θ‖ ^ 2 := by
        have htri1 : ‖Qtilde.eval z‖ - ‖Q.eval z‖ ≤ ‖Δ θ‖ := by
          rw [hQt]; linarith [norm_add_le (Q.eval z) (Δ θ)]
        have htri2 : ‖Q.eval z‖ - ‖Qtilde.eval z‖ ≤ ‖Δ θ‖ := by
          have hsub_eq : Q.eval z = Qtilde.eval z - Δ θ := by rw [hQt]; ring
          rw [hsub_eq]; linarith [norm_sub_le (Qtilde.eval z) (Δ θ)]
        have hsum_bd : ‖Qtilde.eval z‖ + ‖Q.eval z‖ ≤ 2 + ‖Δ θ‖ := by linarith
        have hprod : |‖Qtilde.eval z‖ - ‖Q.eval z‖| ≤ ‖Δ θ‖ := abs_le.mpr ⟨by linarith, htri1⟩
        have hfac : |‖Qtilde.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2| =
            |‖Qtilde.eval z‖ - ‖Q.eval z‖| * (‖Qtilde.eval z‖ + ‖Q.eval z‖) := by
          rw [show ‖Qtilde.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2 =
            (‖Qtilde.eval z‖ - ‖Q.eval z‖) * (‖Qtilde.eval z‖ + ‖Q.eval z‖) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        rw [hfac]
        nlinarith [abs_nonneg (‖Qtilde.eval z‖ - ‖Q.eval z‖), norm_nonneg (Δ θ)]
      have hres_eq : ‖P.eval z‖ ^ 2 + ‖Qtilde.eval z‖ ^ 2 - 1 = ‖Qtilde.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2 := by
        linarith
      rw [hres_eq]
      have hsq1 : (‖Qtilde.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2) ^ 2 ≤ (2 * ‖Δ θ‖ + ‖Δ θ‖ ^ 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
      nlinarith [sq_nonneg (2 * ‖Δ θ‖ - ‖Δ θ‖ ^ 2)]
    have hphi_sq : (sourcePhiTilde P Qtilde d) ^ 2 ≤
        (350000 * Real.log (1 / δ) / r ^ K) ^ 2 := by
      rw [phiTilde_sq_eq_circle_l2 P Qtilde d hPdeg (canonicalComplementFourierPolynomial_natDegree P d (k + 1))]
      have hiΔ2 : IntervalIntegrable (fun θ => 8 * ‖Δ θ‖ ^ 2) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by dsimp [Δ]; fun_prop) 0 (2 * Real.pi)
      have hiΔ4 : IntervalIntegrable (fun θ => 2 * ‖Δ θ‖ ^ 4) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by dsimp [Δ]; fun_prop) 0 (2 * Real.pi)
      have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
        (hiΔ2.add hiΔ4)
        (fun θ _ => hpt_res θ)
      rw [intervalIntegral.integral_add hiΔ2 hiΔ4,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
      have hcomb : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          (‖P.eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 + ‖Qtilde.eval (Complex.exp ((θ : ℂ) * I))‖ ^ 2 - 1) ^ 2 ≤
          (8 * 144 + 2 * 22560768 * 2304) * ((Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2) := by
        rw [mul_add, mul_left_comm (2 * Real.pi)⁻¹ 8, mul_left_comm (2 * Real.pi)⁻¹ 2] at hmul
        calc
          _ ≤ 8 * (144 * (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2) +
                2 * (22560768 * (2304 * (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2)) := by
              linarith [hmul, hΔ_l2, hΔ_l4]
          _ = (8 * 144 + 2 * 22560768 * 2304) * ((Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2) := by ring
      have hcoef : (8 * 144 + 2 * 22560768 * 2304 : ℝ) ≤ 350000 ^ 2 := by norm_num
      have hnn : 0 ≤ (Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2 := by positivity
      calc
        _ ≤ (8 * 144 + 2 * 22560768 * 2304) * ((Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2) := hcomb
        _ ≤ 350000 ^ 2 * ((Real.log (1 / δ)) ^ 2 / (r ^ K) ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef hnn
        _ = (350000 * Real.log (1 / δ) / r ^ K) ^ 2 := by ring
    have hphi_nn : 0 ≤ sourcePhiTilde P Qtilde d := Real.sqrt_nonneg _
    have hrhs_nn : 0 ≤ 350000 * Real.log (1 / δ) / r ^ K := by
      have hM0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
      have hr0 : 0 < r := by linarith
      positivity
    nlinarith

/-- Uniform `O((d / δ)(1 + log(1/δ) + log(1/η)))` FFT grid bound for Algorithm 1 targeting the
autocorrelation loss `Φ̃(P, Q̃_{2,N}) < η` (Eq. 4.2), with **no** `log d` factor.

Resolves the degree-uniformity remark on p. 12 of arXiv:2406.04246v2 uniformly in all
`d ≥ 1`, `δ ∈ (0, 1)`, and `η ∈ (0, 1)`. -/
theorem source_algorithm_one_unitarity_uniform_degree_scale
    (P : Polynomial ℂ) (d : ℕ) (δ η : ℝ)
    (hd : 0 < d) (hPdeg : P.natDegree ≤ d)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) (hη1 : η < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ) :
    ∃ m : ℕ, 1 ≤ m ∧ d + 1 ≤ 2 ^ m ∧
      sourcePhiTilde P (canonicalComplementFourierPolynomial P d m) d < η ∧
      (2 ^ m : ℝ) ≤ 256 * ((d : ℝ) / δ) * (1 + Real.log (1 / δ) + Real.log (1 / η)) := by
  obtain ⟨Q, hQdeg, hQre, hQim, hQnz, hQc, _⟩ :=
    canonical_complement_schwarz_representation P d δ hPdeg hδ hδ1 hP
  let ρ : ℝ := (1 / (1 - δ)) ^ (1 / (d : ℝ))
  let r : ℝ := min 2 ρ
  let M : ℝ := Real.log (1 / δ)
  let D : ℝ := (d : ℝ) / δ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hD1 : 1 ≤ D := (one_le_div hδ).mpr (by linarith)
  have hdD : (d : ℝ) ≤ D := (le_div_iff₀ hδ).mpr (by nlinarith)
  have hD0 : 0 < D := by linarith
  have hM0 : 0 ≤ M := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
  have hlogη0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη).mpr hη1.le)
  have hcδ : 0 < 1 - δ := by linarith
  have hb : 1 < 1 / (1 - δ) := (one_lt_div hcδ).mpr (by linarith)
  have hρ : 1 < ρ := Real.one_lt_rpow hb (by positivity)
  have hr : 1 < r := lt_min (by norm_num) hρ
  have hr0 : 0 < r := by linarith
  have hρpow : ρ ^ d = 1 / (1 - δ) := by
    simpa only [ρ, one_div] using Real.rpow_inv_natCast_pow (by positivity : 0 ≤ (1 / (1 - δ) : ℝ)) hd.ne'
  have hrc : r ^ d * (1 - δ) ≤ 1 := by
    calc
      r ^ d * (1 - δ) ≤ ρ ^ d * (1 - δ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le (min_le_right 2 ρ) d) hcδ.le
      _ = 1 := by rw [hρpow]; field_simp [hcδ.ne']
  -- Lower bound `Real.log r ≥ 1 / (2 * D)`.
  have hlogb : δ ≤ Real.log (1 / (1 - δ)) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hcδ]
  have hlogρ : 1 / D ≤ Real.log ρ := by
    have h := mul_le_mul_of_nonneg_left hlogb (show 0 ≤ 1 / (d : ℝ) by positivity)
    rw [show Real.log ρ = (1 / (d : ℝ)) * Real.log (1 / (1 - δ)) from Real.log_rpow (by positivity) _]
    have hrecip : 1 / D = (1 / (d : ℝ)) * δ := by dsimp [D]; field_simp
    rwa [hrecip]
  have h2l : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h; exact h
  have hlogr : 1 / (2 * D) ≤ Real.log r := by
    rcases le_total (2 : ℝ) ρ with h | h
    · rw [show r = 2 from min_eq_left h]
      exact ((div_le_iff₀ (by positivity : 0 < 2 * D)).mpr (by linarith)).trans h2l
    · rw [show r = ρ from min_eq_right h]
      exact (div_le_div_of_nonneg_left zero_le_one hD0 (by linarith)).trans hlogρ
  have hlogr0 : 0 < Real.log r := lt_of_lt_of_le (by positivity) hlogr
  have hInvLogr : 1 / Real.log r ≤ 2 * D := by
    rw [div_le_iff₀ hlogr0]
    have := (div_le_iff₀ (by positivity : 0 < 2 * D)).mp hlogr
    linarith
  -- Target threshold `T := max 2 (max (2 * M) (350000 * M / η + 1))`.
  let T : ℝ := max 2 (max (2 * M) (350000 * M / η + 1))
  have hT_ge2 : 2 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  have hT_ub : T ≤ 350001 * max 1 M / η := by
    have h1 : (2 : ℝ) ≤ 350001 * max 1 M / η := by
      rw [le_div_iff₀ hη]
      have : 1 ≤ max 1 M := le_max_left _ _
      nlinarith
    have h2 : 2 * M ≤ 350001 * max 1 M / η := by
      rw [le_div_iff₀ hη]
      have : M ≤ max 1 M := le_max_right _ _
      nlinarith
    have h3 : 350000 * M / η + 1 ≤ 350001 * max 1 M / η := by
      rw [div_add_one hη.ne', div_le_div_iff_of_pos_right hη]
      have hMle : M ≤ max 1 M := le_max_right _ _
      have h1le : 1 ≤ max 1 M := le_max_left _ _
      nlinarith
    exact max_le h1 (max_le h2 h3)
  have hlogT : Real.log T ≤ 14 + M + Real.log (1 / η) := by
    have hmax_pos : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 := Real.log_le_log hT_pos hT_ub
    rw [show 350001 * max 1 M / η = 350001 * max 1 M * (1 / η) by ring,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hmax_pos.ne'] at h1
    have hlogC : Real.log 350001 ≤ 14 := by
      have h35 : (350001 : ℝ) ≤ 2 ^ 19 := by norm_num
      have hlog2 : Real.log 2 ≤ 0.7 := by
        linarith [Real.log_two_lt_d9]
      have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 350001) h35
      rw [Real.log_pow] at hle
      push_cast at hle
      linarith
    have hlogM : Real.log (max 1 M) ≤ M := by
      rcases le_total 1 M with h | h
      · rw [max_eq_right h]
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < M)]
      · rw [max_eq_left h, Real.log_one]; exact hM0
    linarith
  -- Choose `K0 := max d (Nat.ceil (Real.log T / Real.log r))` and `K = 2 ^ k ≥ K0` minimal.
  let U : ℝ := Real.log T / Real.log r
  have hU0 : 0 ≤ U := div_nonneg (Real.log_nonneg (by linarith)) hlogr0.le
  let K0 : ℕ := max d (Nat.ceil U)
  have hK0_pos : 0 < K0 := lt_of_lt_of_le hd (le_max_left _ _)
  have hex : ∃ k : ℕ, K0 ≤ 2 ^ k := ⟨K0, Nat.lt_two_pow_self.le⟩
  let k : ℕ := Nat.find hex
  have hk_ge : K0 ≤ 2 ^ k := Nat.find_spec hex
  have hk_upper : 2 ^ k ≤ 2 * K0 := by
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]; omega
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hsmall : ¬ K0 ≤ 2 ^ j := Nat.find_min hex (by omega)
      rw [hj, pow_succ]; omega
  refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
  · have h1 : d ≤ 2 ^ k := (le_max_left _ _).trans hk_ge
    rw [pow_succ]; omega
  · have hdK : d ≤ 2 ^ (k + 1 - 1) := by simpa using (le_max_left _ _).trans hk_ge
    have hUK : U ≤ (2 ^ k : ℝ) :=
      (Nat.le_ceil U).trans (by exact_mod_cast (le_max_right d (Nat.ceil U)).trans hk_ge)
    have hT_le_rK : T ≤ r ^ (2 ^ k) := by
      have hlog_le : Real.log T ≤ (2 ^ k : ℝ) * Real.log r := (div_le_iff₀ hlogr0).mp hUK
      rw [show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by push_cast; rfl, ← Real.log_pow] at hlog_le
      exact (Real.log_le_log_iff hT_pos (by positivity)).mp hlog_le
    have hrK : 2 ≤ r ^ (2 ^ (k + 1 - 1)) := by simpa using hT_ge2.trans hT_le_rK
    have hrKM : 2 * M ≤ r ^ (2 ^ (k + 1 - 1)) := by
      simpa using ((le_max_left (2 * M) _).trans (le_max_right 2 _)).trans hT_le_rK
    have hbound := source_algorithm_one_phiTilde_decay_bound P Q d (k + 1) δ r
      hPdeg hQdeg hδ hδ1 hr hrc hP hQre hQim hQnz hQc (by omega) hdK hrK hrKM
    have hstrict : 350000 * M / η < r ^ (2 ^ k) := by
      have h1 : 350000 * M / η + 1 ≤ T :=
        (le_max_right (2 * M) _).trans (le_max_right 2 _)
      linarith
    have hlt_η : 350000 * M / r ^ (2 ^ (k + 1 - 1)) < η := by
      simp only [Nat.add_sub_cancel]
      rw [div_lt_iff₀ (by positivity : 0 < r ^ (2 ^ k))]
      have := (div_lt_iff₀ hη).mp hstrict
      linarith
    exact hbound.trans_lt hlt_η
  · -- Upper bound `2^(k+1) ≤ 256 * D * (1 + M + log(1/η))`.
    have hU_ub : U ≤ 2 * D * (14 + M + Real.log (1 / η)) := by
      dsimp [U]
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul hInvLogr hlogT (Real.log_nonneg (by linarith)) (by positivity)
    have hK0_ub : (K0 : ℝ) ≤ (d : ℝ) + U + 1 := by
      have hceil := (Nat.ceil_lt_add_one hU0).le
      dsimp [K0]
      rcases le_total d (Nat.ceil U) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hpow_ub : (2 ^ (k + 1) : ℝ) ≤ 4 * (K0 : ℝ) := by
      have hnat : 2 ^ (k + 1) ≤ 4 * K0 := by rw [pow_succ]; omega
      exact_mod_cast hnat
    have h1 : (d : ℝ) + 1 ≤ 2 * D := by linarith
    have h2 : (K0 : ℝ) ≤ 2 * D + 2 * D * (14 + M + Real.log (1 / η)) := by linarith
    have h3 : (2 ^ (k + 1) : ℝ) ≤ 8 * D * (15 + M + Real.log (1 / η)) := by linarith
    have h4 : 15 + M + Real.log (1 / η) ≤ 15 * (1 + M + Real.log (1 / η)) := by linarith
    have h5 : 8 * D * (15 + M + Real.log (1 / η)) ≤ 120 * D * (1 + M + Real.log (1 / η)) := by
      nlinarith
    nlinarith [mul_nonneg hD0.le (show 0 ≤ 1 + M + Real.log (1 / η) by linarith)]

end Qatlib.Papers.CompQSPBernt25.MainResults
