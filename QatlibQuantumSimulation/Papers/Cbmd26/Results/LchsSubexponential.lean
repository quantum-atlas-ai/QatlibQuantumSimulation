/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import QatlibQuantumSimulation.Papers.Cbmd26.Results.LchsCauchyAndGaussian

@[expose] public section

/-!
# Appendix C (Part 2): Sub-exponential LCHS kernel connection (Eqs. C3–C6)

Formalizes Part 2 of Appendix C ("Connection to LCHS Methods — Sub-exponential kernel",
Eqs. C3–C6) of Wang et al., *Quantum algorithms for linear differential equations via
contour-based matrix decomposition* (arXiv:2511.10267v4, pp. 26–27):

* **Eq. (C3)**: principal-branch regulator `h_β(z) = exp((1 + i z)^β - 2^β)` and weights
  `w_k^{(β)} = ((1 - e^{-2πa}) / (2 π a (1 - i k/a))) exp(2^β - (1 + i k/a)^β)` for fixed
  `0 < β < 1`.
* **Eq. (C4)**: exact branch-cut contour identity
  `V - ∑_{k ∈ ℤ} w_k^{(β)} U(k/a) = ((e^{-2πa} - 1) e^{2^β} / π) ∫_0^∞ (U(i(1+s)) / ((s+2)(e^{2πa(1+s)} - 1))) e^{-s^β cos(πβ)} sin(s^β sin(πβ)) ds`
  for `b = 2 π a - ρ ≥ 1`, proved via the 3-rectangle slit decomposition around the vertical
  branch cut `z = i(1 + s)` (`s ≥ 0`) using `rectBoundaryIntegral_analytic_regulator`.
* **Eq. (C5)**: uniform branch-cut integral bound `≤ C_β' e^{-b}` for all `b = 2 π a - ρ ≥ 1`.
* **Eq. (C6)**: real-axis decay `Re((1 + i x)^β) ≥ cos(π β / 2) |x|^β`, constant total
  weight `∑_k ‖w_k^{(β)}‖ = O_β(1)`, real-tail bound `≤ C_β e^{-d_β B^β} / (β d_β B^β)`, and
  parameter choice `a = max 1 ((ρ + log(C_β / δ)) / (2 π))`,
  `K = ⌈a · max 1 ((log(C_β / δ) / d_β)^{1/β})⌉₊` achieving total operator error `≤ δ` with
  `K / a = O_β(log^{1/β}(1 / δ))`.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 800000

open Complex Set Metric Filter MeasureTheory
open Qatlib.Foundations.CbmdAnalysis.Core.CBMD
open Qatlib.Papers.Cbmd26.Results.CBMD
open scoped Topology BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace Qatlib.Papers.Cbmd26.Results
namespace CBMD

/-! ## Definitions (Eq. C3) -/

/-- Source Eq. (C3): principal-branch sub-exponential regulator
`h_β(z) = exp((1 + i z)^β - 2^β)`. -/
noncomputable def subexpRegulator (β : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((1 + Complex.I * z) ^ (β : ℂ) - (((2 : ℝ) ^ β : ℝ) : ℂ))

/-- Source Eq. (C3) normalization: `h_β(-i) = 1`. -/
theorem subexpRegulator_at_neg_I (β : ℝ) : subexpRegulator β (-Complex.I) = 1 := by
  unfold subexpRegulator
  have h1 : (1 : ℂ) + Complex.I * (-Complex.I) = (2 : ℝ) := by
    rw [mul_neg, Complex.I_mul_I]; push_cast; ring
  rw [h1, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), sub_self, Complex.exp_zero]

/-- Source Eq. (C3): sub-exponential lattice weight
`w_k^{(β)} = ((1 - e^{-2πa}) / (2 π a (1 - i k/a))) exp(2^β - (1 + i k/a)^β)`. -/
noncomputable def subexpWeight (β a : ℝ) (k : ℤ) : ℂ :=
  (((1 - Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) /
    (2 * (Real.pi : ℂ) * (a : ℂ) * (1 - Complex.I * (((k : ℝ) / a : ℝ) : ℂ)))) *
  Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * (((k : ℝ) / a : ℝ) : ℂ)) ^ (β : ℂ))

/-- Sub-exponential contour integrand (without the `(2 π i)⁻¹` prefactor):
`G_β(z) = ((e^{-2πa} - 1) / ((z + i)(e^{-2πiaz} - 1))) exp(2^β - (1 + i z)^β) • U(z)`. -/
noncomputable def subexpContourIntegrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β a : ℝ) (U : ℂ → E) (z : ℂ) : E :=
  (((Real.exp (-2 * Real.pi * a) - 1 : ℝ) : ℂ) /
    ((z + Complex.I) * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1)) *
    Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * z) ^ (β : ℂ))) • U z

/-- Branch-cut integrand in Eq. (C4) (inside `∫_0^∞ ... ds`). -/
noncomputable def subexpBranchIntegrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β a : ℝ) (U : ℂ → E) (s : ℝ) : E :=
  ((((Real.exp (-s ^ β * Real.cos (Real.pi * β)) * Real.sin (s ^ β * Real.sin (Real.pi * β))) /
      ((s + 2) * (Real.exp (2 * Real.pi * a * (1 + s)) - 1))) : ℝ) : ℂ) •
    U (((1 + s : ℝ) : ℂ) * Complex.I)

/-! ## Elementary complex-power and sublinear-growth helpers -/

/-- For `0 < β < 1` and `w ≠ 0`, `Re(w^β) = ‖w‖^β cos(β · arg w)`. -/
private lemma cpow_real_re (w : ℂ) (hw : w ≠ 0) (β : ℝ) :
    (w ^ (β : ℂ)).re = ‖w‖ ^ β * Real.cos (β * w.arg) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
  simp only [Complex.mul_re, Complex.log_re, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.mul_im, Real.exp_mul, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
  ring_nf

/-- Splitting `‖exp(2^β - w)‖ = exp(2^β) * ‖exp(-w)‖`. -/
private lemma norm_exp_sub_cpow (β : ℝ) (w : ℂ) :
    ‖Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - w)‖ = Real.exp ((2 : ℝ) ^ β) * ‖Complex.exp (-w)‖ := by
  rw [sub_eq_add_neg, Complex.exp_add, norm_mul, Complex.norm_exp, Complex.ofReal_re]

/-- For `0 < β < 1` and any `w : ℂ`, `‖w^β‖ = ‖w‖^β` and `‖exp(-(w^β))‖ = exp(-Re(w^β)) ≤ exp(‖w‖^β)`. -/
private lemma norm_exp_neg_cpow_le (w : ℂ) (β : ℝ) (hβ : 0 < β) :
    ‖Complex.exp (-(w ^ (β : ℂ)))‖ ≤ Real.exp (‖w‖ ^ β) := by
  rw [Complex.norm_exp, Complex.neg_re]
  apply Real.exp_le_exp.mpr
  by_cases hw : w = 0
  · subst hw; simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hβ.ne'), Real.zero_rpow hβ.ne']
  · rw [cpow_real_re w hw β]
    have h1 : -1 ≤ Real.cos (β * w.arg) := Real.neg_one_le_cos _
    have h2 : 0 ≤ ‖w‖ ^ β := Real.rpow_nonneg (norm_nonneg w) β
    nlinarith

/-- Real-axis lower bound (Appendix C.2): for `0 < β < 1` and `x : ℝ`,
`Re((1 + i x)^β) ≥ cos(π β / 2) * |x|^β`. -/
theorem subexp_real_axis_re_ge {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : ℝ) :
    Real.cos (Real.pi * β / 2) * |x| ^ β ≤ ((1 + Complex.I * (x : ℂ)) ^ (β : ℂ)).re := by
  set w : ℂ := 1 + Complex.I * (x : ℂ)
  have hw_re : w.re = 1 := by simp [w]
  have hw_ne : w ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [w] at this
  rw [cpow_real_re w hw_ne β]
  have harg_abs : |w.arg| ≤ Real.pi / 2 := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith : 0 < w.re))
    exact hlt.le
  have hcos_ge : Real.cos (Real.pi * β / 2) ≤ Real.cos (β * w.arg) := by
    rw [← Real.cos_abs (β * w.arg)]
    have habs : |β * w.arg| ≤ Real.pi * β / 2 := by
      rw [abs_mul, abs_of_pos hβ0]
      nlinarith
    exact Real.antitoneOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ habs
  have hcos_pos : 0 < Real.cos (Real.pi * β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hnorm_ge : |x| ≤ ‖w‖ := by
    have him : w.im = x := by simp [w]
    rw [← him]; exact Complex.abs_im_le_norm w
  have hrpow_ge : |x| ^ β ≤ ‖w‖ ^ β := Real.rpow_le_rpow (abs_nonneg x) hnorm_ge hβ0.le
  calc Real.cos (Real.pi * β / 2) * |x| ^ β
      ≤ Real.cos (Real.pi * β / 2) * ‖w‖ ^ β := mul_le_mul_of_nonneg_left hrpow_ge hcos_pos.le
    _ ≤ Real.cos (β * w.arg) * ‖w‖ ^ β := mul_le_mul_of_nonneg_right hcos_ge (Real.rpow_nonneg (norm_nonneg w) β)
    _ = ‖w‖ ^ β * Real.cos (β * w.arg) := mul_comm _ _

/-- Elementary sublinear domination: for `0 < β < 1`, `c > 0`, and all `s ≥ 0`,
`s^β ≤ c * s + c^{-β / (1 - β)}`. -/
lemma rpow_le_linear_add_const {β c : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    {s : ℝ} (hs : 0 ≤ s) :
    s ^ β ≤ c * s + c ^ (-(β / (1 - β))) := by
  have h1β : 0 < 1 - β := by linarith
  by_cases hsmall : s ≤ c ^ (-(1 / (1 - β)))
  · have h1 : s ^ β ≤ (c ^ (-(1 / (1 - β)))) ^ β :=
      Real.rpow_le_rpow hs hsmall hβ0.le
    rw [← Real.rpow_mul hc.le] at h1
    have hexp : -(1 / (1 - β)) * β = -(β / (1 - β)) := by ring
    rw [hexp] at h1
    linarith [mul_nonneg hc.le hs]
  · push Not at hsmall
    have hs_pos : 0 < s := lt_of_le_of_lt (Real.rpow_nonneg hc.le _) hsmall
    have hpow : (c ^ (-(1 / (1 - β)))) ^ (1 - β) < s ^ (1 - β) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hc.le _) hsmall h1β
    rw [← Real.rpow_mul hc.le,
      show -(1 / (1 - β)) * (1 - β) = -1 by field_simp [h1β.ne'],
      Real.rpow_neg_one] at hpow
    have hmul : c⁻¹ * s ^ β ≤ s ^ (1 - β) * s ^ β :=
      mul_le_mul_of_nonneg_right hpow.le (Real.rpow_nonneg hs β)
    rw [← Real.rpow_add hs_pos, show (1 - β) + β = 1 by ring, Real.rpow_one] at hmul
    have hle : s ^ β ≤ c * s := by
      have := mul_le_mul_of_nonneg_left hmul hc.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
    linarith [Real.rpow_nonneg hc.le (-(β / (1 - β)))]

/-- Branch-limit helper: for `s > 0`, as `ε → 0⁺`, `arg(-s + ε i) → π` and
`arg(-s - ε i) → -π`. -/
private lemma tendsto_arg_neg_add_eps_I {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε : ℝ => Complex.arg (-(s : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 Real.pi) ∧
    Tendsto (fun ε : ℝ => Complex.arg (-(s : ℂ) - (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (-Real.pi)) := by
  have hpos : Tendsto (fun ε : ℝ => Complex.arg (-(s : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 Real.pi) := by
    have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        Complex.arg (-(s : ℂ) + (ε : ℂ) * Complex.I) =
          Real.arccos (-s / Real.sqrt (s ^ 2 + ε ^ 2)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := hε
      have hre : (-(s : ℂ) + (ε : ℂ) * Complex.I).re = -s := by simp
      have him : (-(s : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp
      rw [Complex.arg_of_im_pos (by linarith : 0 < (-(s : ℂ) + (ε : ℂ) * Complex.I).im),
        Complex.norm_eq_sqrt_sq_add_sq, hre, him, neg_sq]
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have harg_lim : Tendsto (fun ε : ℝ => -s / Real.sqrt (s ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (-1 : ℝ)) := by
      have hcont : ContinuousAt (fun ε : ℝ => -s / Real.sqrt (s ^ 2 + ε ^ 2)) 0 := by
        refine ContinuousAt.div continuousAt_const (ContinuousAt.sqrt (by fun_prop)) ?_
        simp [Real.sqrt_sq hs.le, hs.ne']
      have hval : -s / Real.sqrt (s ^ 2 + (0 : ℝ) ^ 2) = -1 := by
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hs.le, neg_div, div_self hs.ne']
      have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hval] at hlim
    have hcomp : Tendsto (fun ε : ℝ => Real.arccos (-s / Real.sqrt (s ^ 2 + ε ^ 2))) (𝓝[>] 0)
        (𝓝 (Real.arccos (-1 : ℝ))) :=
      Real.continuous_arccos.continuousAt.tendsto.comp harg_lim
    rwa [Real.arccos_neg_one] at hcomp
  have hneg : Tendsto (fun ε : ℝ => Complex.arg (-(s : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (-Real.pi)) := by
    have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        Complex.arg (-(s : ℂ) - (ε : ℂ) * Complex.I) =
          -Complex.arg (-(s : ℂ) + (ε : ℂ) * Complex.I) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hconj : (-(s : ℂ) - (ε : ℂ) * Complex.I) = starRingEnd ℂ (-(s : ℂ) + (ε : ℂ) * Complex.I) := by
        simp [sub_eq_add_neg]
      rw [hconj, Complex.arg_conj]
      have hne : Complex.arg (-(s : ℂ) + (ε : ℂ) * Complex.I) ≠ Real.pi := by
        intro hpi
        have him := Complex.arg_eq_pi_iff.mp hpi
        have hε_pos : 0 < ε := hε
        simp at him
        linarith
      simp [hne]
    exact (hpos.neg).congr' (EventuallyEq.symm heq)
  exact ⟨hpos, hneg⟩

/-! ## Branch-cut integral bound (Eq. C5) -/

/-- **Source Appendix C.2, Eq. (C5)**:
For fixed `0 < β < 1`, there exists `C_β' > 0` depending only on `β` such that for all
`a ≥ 1`, `ρ : ℝ` with `b = 2 π a - ρ ≥ 1`, and continuous `U : ℂ → E` satisfying
`‖U z‖ ≤ exp(max z.im 0 * ρ)`, the Eq. (C4) branch-cut integrand is integrable on `Ioi 0` and
its integral (with the Eq. (C4) prefactor `((e^{-2πa} - 1) e^{2^β} / π)`) has norm at most
`C_β' * e^{-b}`. -/
theorem subexp_branch_integral_bound_C5 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C_branch : ℝ, 0 < C_branch ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        {a ρ : ℝ}, 1 ≤ a → 1 ≤ 2 * Real.pi * a - ρ →
        ∀ (U : ℂ → E), Continuous U → (∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ)) →
        let b := 2 * Real.pi * a - ρ
        IntegrableOn (subexpBranchIntegrand β a U) (Ioi (0 : ℝ)) ∧
        ‖((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
          ∫ s in Ioi (0 : ℝ), subexpBranchIntegrand β a U s)‖ ≤ C_branch * Real.exp (-b) := by
  let K_dom : ℝ := (1 / 2 : ℝ) ^ (-(β / (1 - β)))
  let C_branch : ℝ := (Real.exp ((2 : ℝ) ^ β) / (Real.pi * (1 - Real.exp (-1)))) * Real.exp K_dom
  have h1e : 0 < 1 - Real.exp (-1 : ℝ) := by
    have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  refine ⟨C_branch, by dsimp [C_branch]; positivity, ?_⟩
  intro E _ _ _ a ρ ha hb U hUcont hU b
  have ha_pos : 0 < a := by linarith
  have h2pia : 1 ≤ 2 * Real.pi * a := by nlinarith [Real.pi_gt_three]
  -- Pointwise norm bound on s > 0
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      ‖subexpBranchIntegrand β a U s‖ ≤
        (Real.exp (-b) / (2 * (1 - Real.exp (-1))) * Real.exp K_dom) * Real.exp (-(1 / 2 : ℝ) * s) := by
    intro s hs
    have hs_pos : 0 < s := hs
    unfold subexpBranchIntegrand
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul]
    have hden1 : 2 ≤ s + 2 := by linarith
    have hden2 : (1 - Real.exp (-1)) * Real.exp (2 * Real.pi * a * (1 + s)) ≤
        Real.exp (2 * Real.pi * a * (1 + s)) - 1 := by
      have hexp_ge : 1 ≤ 2 * Real.pi * a * (1 + s) := by nlinarith
      have hinv : Real.exp (-(2 * Real.pi * a * (1 + s))) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      have hprod : Real.exp (-(2 * Real.pi * a * (1 + s))) * Real.exp (2 * Real.pi * a * (1 + s)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (2 * Real.pi * a * (1 + s))]
    have hden_pos : 0 < (s + 2) * (Real.exp (2 * Real.pi * a * (1 + s)) - 1) :=
      mul_pos (by linarith) (lt_of_lt_of_le (by positivity) hden2)
    rw [abs_of_pos hden_pos, abs_of_pos (Real.exp_pos _)]
    have hsin_le : |Real.sin (s ^ β * Real.sin (Real.pi * β))| ≤ 1 := Real.abs_sin_le_one _
    have hexp_cos : Real.exp (-s ^ β * Real.cos (Real.pi * β)) ≤ Real.exp (s ^ β) := by
      apply Real.exp_le_exp.mpr
      have h1 : -1 ≤ Real.cos (Real.pi * β) := Real.neg_one_le_cos _
      have h2 : 0 ≤ s ^ β := Real.rpow_nonneg hs_pos.le β
      nlinarith
    have hU_le : ‖U (((1 + s : ℝ) : ℂ) * Complex.I)‖ ≤ Real.exp ((1 + s) * ρ) := by
      have h1 := hU (((1 + s : ℝ) : ℂ) * Complex.I)
      have him : (((1 + s : ℝ) : ℂ) * Complex.I).im = 1 + s := by simp
      rw [him, max_eq_left (by linarith)] at h1
      exact h1
    have hsublin : s ^ β ≤ (1 / 2 : ℝ) * s + K_dom :=
      rpow_le_linear_add_const hβ0 hβ1 (by norm_num) hs_pos.le
    have hnum_le : Real.exp (-s ^ β * Real.cos (Real.pi * β)) *
        |Real.sin (s ^ β * Real.sin (Real.pi * β))| * ‖U (((1 + s : ℝ) : ℂ) * Complex.I)‖ ≤
        Real.exp (s ^ β) * Real.exp ((1 + s) * ρ) := by
      have h1 : Real.exp (-s ^ β * Real.cos (Real.pi * β)) *
          |Real.sin (s ^ β * Real.sin (Real.pi * β))| ≤ Real.exp (s ^ β) :=
        (mul_le_mul_of_nonneg_left hsin_le (Real.exp_pos _).le).trans_eq (mul_one _) |>.trans hexp_cos
      exact mul_le_mul h1 hU_le (norm_nonneg _) (Real.exp_pos _).le
    have hden_ge : 2 * (1 - Real.exp (-1)) * Real.exp (2 * Real.pi * a * (1 + s)) ≤
        (s + 2) * (Real.exp (2 * Real.pi * a * (1 + s)) - 1) := by
      have := mul_le_mul hden1 hden2 (by positivity) (by linarith)
      linarith
    calc Real.exp (-s ^ β * Real.cos (Real.pi * β)) *
          |Real.sin (s ^ β * Real.sin (Real.pi * β))| /
          ((s + 2) * (Real.exp (2 * Real.pi * a * (1 + s)) - 1)) *
          ‖U (((1 + s : ℝ) : ℂ) * Complex.I)‖
        = (Real.exp (-s ^ β * Real.cos (Real.pi * β)) *
            |Real.sin (s ^ β * Real.sin (Real.pi * β))| *
            ‖U (((1 + s : ℝ) : ℂ) * Complex.I)‖) /
          ((s + 2) * (Real.exp (2 * Real.pi * a * (1 + s)) - 1)) := by ring
      _ ≤ (Real.exp (s ^ β) * Real.exp ((1 + s) * ρ)) /
          (2 * (1 - Real.exp (-1)) * Real.exp (2 * Real.pi * a * (1 + s))) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (1 / (2 * (1 - Real.exp (-1)))) *
          Real.exp (s ^ β + (1 + s) * ρ - 2 * Real.pi * a * (1 + s)) := by
          rw [← Real.exp_add, Real.exp_sub]
          field_simp [h1e.ne', (Real.exp_pos (2 * Real.pi * a * (1 + s))).ne']
      _ ≤ (1 / (2 * (1 - Real.exp (-1)))) * Real.exp (-b + K_dom + -(1 / 2 : ℝ) * s) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have h1 : s ^ β + (1 + s) * ρ - 2 * Real.pi * a * (1 + s) = s ^ β - b - b * s := by
            dsimp [b]; ring
          rw [h1]
          nlinarith [hb, hs_pos, hsublin]
      _ = (Real.exp (-b) / (2 * (1 - Real.exp (-1))) * Real.exp K_dom) *
          Real.exp (-(1 / 2 : ℝ) * s) := by
          rw [Real.exp_add, Real.exp_add]; ring
  have hexp_int : IntegrableOn (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s)) (Ioi (0 : ℝ)) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0
  have hcont_on : ContinuousOn (subexpBranchIntegrand β a U) (Ioi (0 : ℝ)) := by
    unfold subexpBranchIntegrand
    refine ContinuousOn.smul ?_ (hUcont.continuousOn.comp (by fun_prop) (Set.mapsTo_univ _ _))
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine ContinuousOn.div ?_ ?_ fun s hs => ?_
    · refine ContinuousOn.mul ?_ ?_
      · exact Real.continuous_exp.comp_continuousOn
          ((ContinuousOn.neg (ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr hβ0.le))).mul continuousOn_const)
      · exact Real.continuous_sin.comp_continuousOn
          ((ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr hβ0.le)).mul continuousOn_const)
    · exact (continuousOn_id.add continuousOn_const).mul
        ((Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (continuousOn_const.add continuousOn_id))).sub continuousOn_const)
    · have hs_pos : 0 < s := hs
      have hgt1 : 1 < Real.exp (2 * Real.pi * a * (1 + s)) :=
        Real.one_lt_exp_iff.mpr (by nlinarith [Real.pi_pos])
      exact mul_ne_zero (by linarith) (by linarith)
  have hint : IntegrableOn (subexpBranchIntegrand β a U) (Ioi (0 : ℝ)) := by
    refine (hexp_int.const_mul (Real.exp (-b) / (2 * (1 - Real.exp (-1))) * Real.exp K_dom)).mono'
      (hcont_on.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hpt s hs
  refine ⟨hint, ?_⟩
  have hint_exp_val : (∫ s in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * s)) = 2 := by
    have h := integral_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0
    simp only [mul_zero, Real.exp_zero] at h
    norm_num at h
    simpa only [neg_mul] using h
  have hnorm_int : ‖∫ s in Ioi (0 : ℝ), subexpBranchIntegrand β a U s‖ ≤
      (Real.exp (-b) / (1 - Real.exp (-1))) * Real.exp K_dom := by
    calc ‖∫ s in Ioi (0 : ℝ), subexpBranchIntegrand β a U s‖
        ≤ ∫ s in Ioi (0 : ℝ), ‖subexpBranchIntegrand β a U s‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi (0 : ℝ), (Real.exp (-b) / (2 * (1 - Real.exp (-1))) * Real.exp K_dom) *
            Real.exp (-(1 / 2 : ℝ) * s) :=
          setIntegral_mono_on hint.norm (hexp_int.const_mul _) measurableSet_Ioi hpt
      _ = (Real.exp (-b) / (2 * (1 - Real.exp (-1))) * Real.exp K_dom) *
            ∫ s in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * s) := integral_const_mul _ _
      _ = (Real.exp (-b) / (1 - Real.exp (-1))) * Real.exp K_dom := by
          rw [hint_exp_val]; field_simp [h1e.ne']
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos Real.pi_pos]
  have h1_sub : |Real.exp (-2 * Real.pi * a) - 1| ≤ 1 := by
    have hlt : Real.exp (-2 * Real.pi * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    rw [abs_of_neg (by linarith)]; linarith [Real.exp_pos (-2 * Real.pi * a)]
  calc |Real.exp (-2 * Real.pi * a) - 1| * Real.exp ((2 : ℝ) ^ β) / Real.pi *
        ‖∫ s in Ioi (0 : ℝ), subexpBranchIntegrand β a U s‖
      ≤ (1 * Real.exp ((2 : ℝ) ^ β) / Real.pi) *
          ((Real.exp (-b) / (1 - Real.exp (-1))) * Real.exp K_dom) :=
        mul_le_mul (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1_sub (Real.exp_pos _).le) Real.pi_pos.le)
          hnorm_int (norm_nonneg _) (by positivity)
    _ = C_branch * Real.exp (-b) := by dsimp [C_branch]; field_simp [Real.pi_ne_zero, h1e.ne']

/-! ## Real-axis weight sum, tail bound, and Eq. (C6) parameter choice -/

/-- Real-axis weight norm bound: for `0 < β < 1`, `a ≥ 1`, `k : ℤ`:
`‖w_k^{(β)}‖ ≤ (e^{2^β} / (2 π a)) * (1 + (k/a)²)^{-1/2} * exp(-cos(πβ/2) |k/a|^β)`. -/
lemma subexpWeight_norm_le {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (k : ℤ) :
    ‖subexpWeight β a k‖ ≤
      (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * a * Real.sqrt (1 + ((k : ℝ) / a) ^ 2))) *
        Real.exp (-(Real.cos (Real.pi * β / 2) * |(k : ℝ) / a| ^ β)) := by
  unfold subexpWeight
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.norm_exp]
  have h1_sub : |1 - Real.exp (-2 * Real.pi * a)| ≤ 1 := by
    have hlt : Real.exp (-2 * Real.pi * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    rw [abs_of_pos (by linarith)]; linarith [Real.exp_pos (-2 * Real.pi * a)]
  have hden_eq : ‖(1 : ℂ) - Complex.I * (((k : ℝ) / a : ℝ) : ℂ)‖ =
      Real.sqrt (1 + ((k : ℝ) / a) ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  rw [hden_eq]
  have hexp_le : Real.exp (((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * (((k : ℝ) / a : ℝ) : ℂ)) ^ (β : ℂ)).re) ≤
      Real.exp ((2 : ℝ) ^ β) * Real.exp (-(Real.cos (Real.pi * β / 2) * |(k : ℝ) / a| ^ β)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith [subexp_real_axis_re_ge hβ0 hβ1 ((k : ℝ) / a)]
  calc |1 - Real.exp (-2 * Real.pi * a)| / (2 * Real.pi * a * Real.sqrt (1 + ((k : ℝ) / a) ^ 2)) *
        Real.exp (((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * (((k : ℝ) / a : ℝ) : ℂ)) ^ (β : ℂ)).re)
      ≤ (1 / (2 * Real.pi * a * Real.sqrt (1 + ((k : ℝ) / a) ^ 2))) *
          (Real.exp ((2 : ℝ) ^ β) * Real.exp (-(Real.cos (Real.pi * β / 2) * |(k : ℝ) / a| ^ β))) :=
        mul_le_mul (div_le_div_of_nonneg_right h1_sub (by positivity)) hexp_le
          (Real.exp_pos _).le (by positivity)
    _ = (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * a * Real.sqrt (1 + ((k : ℝ) / a) ^ 2))) *
          Real.exp (-(Real.cos (Real.pi * β / 2) * |(k : ℝ) / a| ^ β)) := by ring

/-- Monotone integral comparison for the one-sided real tail: for `0 < β < 1`, `d > 0`,
`a ≥ 1`, `K : ℕ` with `B = K / a ≥ 1`:
`∑_{m=0}^∞ ‖w_{K + 1 + m}^{(β)}‖ ≤ (e^{2^β} / (2 π β d B^β)) * exp(-d B^β)`. -/
lemma subexp_one_sided_tail_le {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 1 ≤ a)
    (K : ℕ) (hKa : a ≤ (K : ℝ)) :
    let d := Real.cos (Real.pi * β / 2)
    let B := (K : ℝ) / a
    Summable (fun m : ℕ => ‖subexpWeight β a ((K + 1 + m : ℕ) : ℤ)‖) ∧
    (∑' m : ℕ, ‖subexpWeight β a ((K + 1 + m : ℕ) : ℤ)‖) ≤
      (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * β * d * B ^ β)) * Real.exp (-d * B ^ β) := by
  intro d B
  have ha_pos : 0 < a := by linarith
  have hd_pos : 0 < d :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hB_ge1 : 1 ≤ B := (one_le_div ha_pos).mpr hKa
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  -- For each m : ℕ, compare term at x_{m+1} = (K + 1 + m) / a with integral over [x_m, x_{m+1}]
  let f : ℝ → ℝ := fun x => x ^ (β - 1) * Real.exp (-d * x ^ β)
  have hf_int_interval : ∀ m : ℕ,
      (1 / a) * ((((K + 1 + m : ℕ) : ℝ) / a)⁻¹ * Real.exp (-d * (((K + 1 + m : ℕ) : ℝ) / a) ^ β)) ≤
      B ^ (-β) * ∫ x in (((K + m : ℕ) : ℝ) / a)..(((K + 1 + m : ℕ) : ℝ) / a), f x := by
    intro m
    set u : ℝ := ((K + m : ℕ) : ℝ) / a
    set v : ℝ := ((K + 1 + m : ℕ) : ℝ) / a
    have hu_ge_B : B ≤ u := by
      dsimp only [B, u]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : K ≤ K + m)) ha_pos.le
    have hu_pos : 0 < u := lt_of_lt_of_le hB_pos hu_ge_B
    have huv : u ≤ v := div_le_div_of_nonneg_right (by exact_mod_cast (by omega : K + m ≤ K + 1 + m)) ha_pos.le
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    have hlen : v - u = 1 / a := by dsimp [u, v]; push_cast; field_simp [ha_pos.ne']; ring
    have hpt_le : ∀ x ∈ Set.Icc u v,
        v⁻¹ * Real.exp (-d * v ^ β) ≤ B ^ (-β) * f x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hu_pos hx.1
      have h1 : v⁻¹ ≤ x⁻¹ := inv_anti₀ hx_pos hx.2
      have h2 : Real.exp (-d * v ^ β) ≤ Real.exp (-d * x ^ β) := by
        apply Real.exp_le_exp.mpr
        have : x ^ β ≤ v ^ β := Real.rpow_le_rpow hx_pos.le hx.2 hβ0.le
        nlinarith
      have h3 : x⁻¹ ≤ B ^ (-β) * x ^ (β - 1) := by
        have hBx : B ^ β ≤ x ^ β := Real.rpow_le_rpow hB_pos.le (hu_ge_B.trans hx.1) hβ0.le
        have hmul : B ^ (-β) * x ^ (β - 1) = (x ^ β / B ^ β) * x⁻¹ := by
          rw [Real.rpow_neg hB_pos.le, Real.rpow_sub hx_pos, Real.rpow_one]
          ring
        rw [hmul]
        have hge1 : 1 ≤ x ^ β / B ^ β := (one_le_div (Real.rpow_pos_of_pos hB_pos β)).mpr hBx
        nlinarith [inv_pos.mpr hx_pos]
      calc v⁻¹ * Real.exp (-d * v ^ β)
          ≤ x⁻¹ * Real.exp (-d * x ^ β) := mul_le_mul h1 h2 (Real.exp_pos _).le (inv_nonneg.mpr hx_pos.le)
        _ ≤ (B ^ (-β) * x ^ (β - 1)) * Real.exp (-d * x ^ β) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = B ^ (-β) * f x := by dsimp [f]; ring
    have hf_cont : ContinuousOn (fun x => B ^ (-β) * f x) (Set.uIcc u v) := by
      rw [Set.uIcc_of_le huv]
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
      · exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (lt_of_lt_of_le hu_pos hx.1).ne'
      · exact Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hβ0.le))
    have hconst := intervalIntegral.integral_mono_on huv (intervalIntegrable_const (μ := volume))
      (hf_cont.intervalIntegrable (μ := volume)) hpt_le
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen, intervalIntegral.integral_const_mul] at hconst
    exact hconst
  -- Exact antiderivative of f(x) = x^{β-1} exp(-d x^β) is -(β d)⁻¹ exp(-d x^β)
  have hf_antideriv : ∀ (u v : ℝ), 0 < u → u ≤ v →
      (∫ x in u..v, f x) = (Real.exp (-d * u ^ β) - Real.exp (-d * v ^ β)) / (β * d) := by
    intro u v hu huv
    have hderiv : ∀ x ∈ Set.uIcc u v,
        HasDerivAt (fun t : ℝ => -(β * d)⁻¹ * Real.exp (-d * t ^ β)) (f x) x := by
      intro x hx
      rw [Set.uIcc_of_le huv] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hu hx.1
      have h1 : HasDerivAt (fun t : ℝ => t ^ β) (β * x ^ (β - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
      have h2 : HasDerivAt (fun t : ℝ => -d * t ^ β) (-d * (β * x ^ (β - 1))) x :=
        h1.const_mul (-d)
      have h3 := (h2.exp).const_mul (-(β * d)⁻¹)
      convert h3 using 1
      dsimp only [f]
      field_simp [hβ0.ne', hd_pos.ne']
    have hf_cont : ContinuousOn f (Set.uIcc u v) := by
      rw [Set.uIcc_of_le huv]
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (lt_of_lt_of_le hu hx.1).ne'
      · exact Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hβ0.le))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_cont.intervalIntegrable]
    ring
  -- Bound each term by telescoping difference
  let g : ℕ → ℝ := fun m =>
    (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * β * d * B ^ β)) *
      (Real.exp (-d * (((K + m : ℕ) : ℝ) / a) ^ β) -
       Real.exp (-d * (((K + 1 + m : ℕ) : ℝ) / a) ^ β))
  have hterm_le : ∀ m : ℕ, ‖subexpWeight β a ((K + 1 + m : ℕ) : ℤ)‖ ≤ g m := by
    intro m
    set v : ℝ := ((K + 1 + m : ℕ) : ℝ) / a
    have hv_pos : 0 < v := by dsimp [v]; positivity
    have hnorm := subexpWeight_norm_le hβ0 hβ1 ha_pos ((K + 1 + m : ℕ) : ℤ)
    have habs_v : |(((K + 1 + m : ℕ) : ℤ) : ℝ) / a| = v := by
      simp only [Int.cast_natCast, v, abs_of_pos hv_pos]
    have hsqrt_ge : v ≤ Real.sqrt (1 + v ^ 2) := by
      rw [Real.le_sqrt hv_pos.le (by positivity)]; linarith
    have h1 : ‖subexpWeight β a ((K + 1 + m : ℕ) : ℤ)‖ ≤
        (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi)) * ((1 / a) * (v⁻¹ * Real.exp (-d * v ^ β))) := by
      rw [habs_v] at hnorm
      have hcast : (((K + 1 + m : ℕ) : ℤ) : ℝ) / a = v := by simp [v]
      rw [hcast] at hnorm
      have hinv : (2 * Real.pi * a * Real.sqrt (1 + v ^ 2))⁻¹ ≤ (2 * Real.pi * a * v)⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity))
      calc ‖subexpWeight β a ((K + 1 + m : ℕ) : ℤ)‖
          ≤ (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * a * Real.sqrt (1 + v ^ 2))) *
              Real.exp (-(d * v ^ β)) := hnorm
        _ ≤ (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * a * v)) * Real.exp (-(d * v ^ β)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
        _ = (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi)) * ((1 / a) * (v⁻¹ * Real.exp (-d * v ^ β))) := by
            rw [neg_mul]; ring
    have hint_m := hf_int_interval m
    have hu_pos : 0 < ((K + m : ℕ) : ℝ) / a := by
      have : 0 < K + m := by
        have hK1 : 1 ≤ K := by
          have : (1 : ℝ) ≤ (K : ℝ) := ha.trans hKa
          exact_mod_cast this
        omega
      positivity
    have huv : ((K + m : ℕ) : ℝ) / a ≤ v :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : K + m ≤ K + 1 + m)) ha_pos.le
    rw [hf_antideriv _ _ hu_pos huv] at hint_m
    calc ‖subexpWeight β a ((K + 1 + m : ℕ) : ℤ)‖
        ≤ (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi)) *
            (B ^ (-β) * ((Real.exp (-d * (((K + m : ℕ) : ℝ) / a) ^ β) - Real.exp (-d * v ^ β)) / (β * d))) :=
          h1.trans (mul_le_mul_of_nonneg_left hint_m (by positivity))
      _ = g m := by
          dsimp only [g, v]
          rw [Real.rpow_neg hB_pos.le]
          ring
  have hg_partial : ∀ N : ℕ, ∑ m ∈ Finset.range N, g m =
      (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * β * d * B ^ β)) *
        (Real.exp (-d * B ^ β) - Real.exp (-d * (((K + N : ℕ) : ℝ) / a) ^ β)) := by
    intro N
    induction N with
    | zero => simp [B]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [g]
      have hkn : K + (n + 1) = K + 1 + n := by omega
      rw [hkn]; ring
  have hg_hasSum : HasSum g
      ((Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * β * d * B ^ β)) * Real.exp (-d * B ^ β)) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun m => le_trans (norm_nonneg _) (hterm_le m)) _).mpr ?_
    simp_rw [hg_partial]
    have hzero : Tendsto (fun N : ℕ => Real.exp (-d * (((K + N : ℕ) : ℝ) / a) ^ β)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((K + N : ℕ) : ℝ) / a) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)).congr
          fun N => by simp [add_comm]).atTop_div_const ha_pos
      have h2 : Tendsto (fun N : ℕ => (((K + N : ℕ) : ℝ) / a) ^ β) atTop atTop :=
        (tendsto_rpow_atTop hβ0).comp h1
      have h3 : Tendsto (fun N : ℕ => -d * (((K + N : ℕ) : ℝ) / a) ^ β) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (h2.const_mul_atTop hd_pos)).congr fun _ => (neg_mul _ _).symm
      exact Real.tendsto_exp_atBot.comp h3
    simpa using (tendsto_const_nhds.sub hzero).const_mul _
  have hsum_w : Summable (fun m : ℕ => ‖subexpWeight β a ((K + 1 + m : ℕ) : ℤ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hg_hasSum.summable
  exact ⟨hsum_w, (hsum_w.tsum_le_tsum hterm_le hg_hasSum.summable).trans_eq hg_hasSum.tsum_eq⟩

/-- **Constant total weight `O_β(1)` and symmetric real tail bound (Appendix C.2)**:
For `0 < β < 1` and `a ≥ 1`:
1. `∑_{k ∈ ℤ} ‖w_k^{(β)}‖ ≤ C_w(β)` uniformly in `a ≥ 1`;
2. For any `K : ℕ` with `B = K / a ≥ 1`,
   `∑_{|k| > K} ‖w_k^{(β)}‖ ≤ (e^{2^β} / (π β d_β B^β)) * exp(-d_β B^β)`. -/
theorem subexp_total_weight_and_tail {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let d := Real.cos (Real.pi * β / 2)
    let C_wt := 5 * Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi) +
      Real.exp ((2 : ℝ) ^ β) / (Real.pi * β * d)
    0 < C_wt ∧
    ∀ {a : ℝ}, 1 ≤ a →
      Summable (fun k : ℤ => ‖subexpWeight β a k‖) ∧
      (∑' k : ℤ, ‖subexpWeight β a k‖) ≤ C_wt ∧
      ∀ (K : ℕ), a ≤ (K : ℝ) →
        let B := (K : ℝ) / a
        (∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : ℝ) else ‖subexpWeight β a k‖) ≤
          (Real.exp ((2 : ℝ) ^ β) / (Real.pi * β * d * B ^ β)) * Real.exp (-d * B ^ β) := by
  intro d C_wt
  have hd_pos : 0 < d :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  refine ⟨by dsimp [C_wt]; positivity, ?_⟩
  intro a ha
  have ha_pos : 0 < a := by linarith
  -- Symmetry ‖w_{-k}^{(β)}‖ = ‖w_k^{(β)}‖ (complex conjugate)
  have hsym : ∀ k : ℤ, ‖subexpWeight β a (-k)‖ = ‖subexpWeight β a k‖ := by
    intro k
    have hconj : subexpWeight β a (-k) = starRingEnd ℂ (subexpWeight β a k) := by
      unfold subexpWeight
      simp only [Int.cast_neg, neg_div, Complex.ofReal_neg, map_mul, map_div₀, Complex.conj_ofReal,
        map_sub, map_one, map_ofNat, Complex.conj_I, neg_mul, mul_neg]
      congr 1
      rw [← Complex.exp_conj]
      congr 1
      rw [map_sub, Complex.conj_ofReal]
      congr 1
      have harg : (1 + Complex.I * (((k : ℝ) / a : ℝ) : ℂ)).arg ≠ Real.pi :=
        mt Complex.arg_eq_pi_iff.mp (by simp)
      have hcp := Complex.conj_cpow (1 + Complex.I * (((k : ℝ) / a : ℝ) : ℂ)) (β : ℂ) harg
      rw [Complex.conj_ofReal] at hcp
      rw [← hcp]
      congr 1
      simp
    rw [hconj, Complex.norm_conj]
  -- Summability over ℤ from summability over k ≥ ⌈a⌉₊ + 1
  let K₀ : ℕ := ⌈a⌉₊
  have hK₀_ge : a ≤ (K₀ : ℝ) := Nat.le_ceil a
  have htail₀ := subexp_one_sided_tail_le hβ0 hβ1 ha K₀ hK₀_ge
  have hsum_pos : Summable (fun n : ℕ => ‖subexpWeight β a ((n : ℤ))‖) := by
    rw [← summable_nat_add_iff (K₀ + 1)]
    exact htail₀.1.congr fun m => by congr 2; omega
  have hsum_neg : Summable (fun n : ℕ => ‖subexpWeight β a (-(n : ℤ))‖) := by
    refine hsum_pos.congr fun n => (hsym n).symm
  have hsum_int : Summable (fun k : ℤ => ‖subexpWeight β a k‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hsum_pos, hsum_neg⟩
  -- Helper: symmetric tail for any K ≥ a
  have hsym_tail : ∀ (K : ℕ), a ≤ (K : ℝ) →
      (∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : ℝ) else ‖subexpWeight β a k‖) ≤
        (Real.exp ((2 : ℝ) ^ β) / (Real.pi * β * d * ((K : ℝ) / a) ^ β)) *
          Real.exp (-d * ((K : ℝ) / a) ^ β) := by
    intro K hKa
    let g : ℤ → ℝ := fun k => if k ∈ Finset.Icc (-(K : ℤ)) K then 0 else ‖subexpWeight β a k‖
    have hg_sum : Summable g :=
      Summable.of_nonneg_of_le
        (fun k => by
          dsimp [g]
          by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
          · simp only [hk, ↓reduceIte, le_rfl]
          · simp only [hk, ↓reduceIte, norm_nonneg])
        (fun k => by
          dsimp [g]
          by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
          · simp only [hk, ↓reduceIte, norm_nonneg]
          · simp only [hk, ↓reduceIte, le_rfl]) hsum_int
    have hsplit : (∑' k : ℤ, g k) =
        (∑' m : ℕ, ‖subexpWeight β a ((K + 1 + m : ℕ) : ℤ)‖) +
        (∑' m : ℕ, ‖subexpWeight β a (-((K + 1 + m : ℕ) : ℤ))‖) := by
      rw [tsum_int_eq_zero_add_tsum_pnat hg_sum]
      have h0 : g 0 = 0 := by simp [g]
      rw [h0, zero_add]
      have hpos_s : Summable (fun n : ℕ => g ((n + 1 : ℕ) : ℤ)) :=
        hg_sum.comp_injective (fun x y h => by omega)
      have hneg_s : Summable (fun n : ℕ => g (-((n + 1 : ℕ) : ℤ))) :=
        hg_sum.comp_injective (fun x y h => by omega)
      have hp : (∑' n : ℕ+, g n) = ∑' m : ℕ, ‖subexpWeight β a ((K + 1 + m : ℕ) : ℤ)‖ := by
        have h1 : (∑' n : ℕ+, g n) = ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) := by
          rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun n : ℕ+ => g n)]
          exact tsum_congr fun n => by simp [Equiv.pnatEquivNat]
        rw [h1, ← hpos_s.sum_add_tsum_nat_add K]
        have hz : ∑ n ∈ Finset.range K, g ((n + 1 : ℕ) : ℤ) = 0 :=
          Finset.sum_eq_zero fun n hn => by
            have := Finset.mem_range.mp hn
            have hmem : ((n + 1 : ℕ) : ℤ) ∈ Finset.Icc (-(K : ℤ)) K :=
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            simp only [g, hmem, ↓reduceIte]
        rw [hz, zero_add]
        refine tsum_congr fun m => by
          have hnot : ((m + K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) K := by
            rw [Finset.mem_Icc]; omega
          simp only [g, hnot, ↓reduceIte]; congr 2; omega
      have hn : (∑' n : ℕ+, g (-n)) = ∑' m : ℕ, ‖subexpWeight β a (-((K + 1 + m : ℕ) : ℤ))‖ := by
        have h1 : (∑' n : ℕ+, g (-n)) = ∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ)) := by
          rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun n : ℕ+ => g (-n))]
          exact tsum_congr fun n => by simp [Equiv.pnatEquivNat]
        rw [h1, ← hneg_s.sum_add_tsum_nat_add K]
        have hz : ∑ n ∈ Finset.range K, g (-((n + 1 : ℕ) : ℤ)) = 0 :=
          Finset.sum_eq_zero fun n hn => by
            have := Finset.mem_range.mp hn
            have hmem : -((n + 1 : ℕ) : ℤ) ∈ Finset.Icc (-(K : ℤ)) K :=
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            simp only [g, hmem, ↓reduceIte]
        rw [hz, zero_add]
        refine tsum_congr fun m => by
          have hnot : -((m + K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) K := by
            rw [Finset.mem_Icc]; omega
          simp only [g, hnot, ↓reduceIte]; congr 3; omega
      rw [hp, hn]
    rw [hsplit]
    simp_rw [hsym]
    have h1 : (∑' m : ℕ, ‖subexpWeight β a ((K + 1 + m : ℕ) : ℤ)‖) ≤
        (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * β * d * ((K : ℝ) / a) ^ β)) *
          Real.exp (-d * ((K : ℝ) / a) ^ β) := (subexp_one_sided_tail_le hβ0 hβ1 ha K hKa).2
    have h2 : (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * β * d * ((K : ℝ) / a) ^ β)) *
          Real.exp (-d * ((K : ℝ) / a) ^ β) +
        (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * β * d * ((K : ℝ) / a) ^ β)) *
          Real.exp (-d * ((K : ℝ) / a) ^ β) =
        (Real.exp ((2 : ℝ) ^ β) / (Real.pi * β * d * ((K : ℝ) / a) ^ β)) *
          Real.exp (-d * ((K : ℝ) / a) ^ β) := by ring
    linarith
  have htot_le : (∑' k : ℤ, ‖subexpWeight β a k‖) ≤ C_wt := by
    have h1 : (∑' k : ℤ, ‖subexpWeight β a k‖) =
        (∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, ‖subexpWeight β a k‖) +
        (∑' k : ℤ, if k ∈ Finset.Icc (-(K₀ : ℤ)) K₀ then (0 : ℝ) else ‖subexpWeight β a k‖) := by
      have hfin : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(K₀ : ℤ)) K₀ then ‖subexpWeight β a k‖ else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc (-(K₀ : ℤ)) K₀) fun k hk => by simp [hk]
      have hite : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(K₀ : ℤ)) K₀ then (0 : ℝ) else ‖subexpWeight β a k‖) :=
        Summable.of_nonneg_of_le
          (fun k => by
            by_cases hk : k ∈ Finset.Icc (-(K₀ : ℤ)) K₀
            · simp only [hk, ↓reduceIte, le_rfl]
            · simp only [hk, ↓reduceIte, norm_nonneg])
          (fun k => by
            by_cases hk : k ∈ Finset.Icc (-(K₀ : ℤ)) K₀
            · simp only [hk, ↓reduceIte, norm_nonneg]
            · simp only [hk, ↓reduceIte, le_rfl]) hsum_int
      have hsum_fin : (∑' k : ℤ, if k ∈ Finset.Icc (-(K₀ : ℤ)) K₀ then ‖subexpWeight β a k‖ else 0) =
          ∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, ‖subexpWeight β a k‖ := by
        rw [tsum_eq_sum (s := Finset.Icc (-(K₀ : ℤ)) K₀) (fun k hk => by simp [hk])]
        exact Finset.sum_congr rfl fun k hk => by simp [hk]
      rw [← hsum_fin, ← hfin.tsum_add hite]
      refine tsum_congr fun k => by split_ifs <;> ring
    rw [h1]
    have hhead_le : (∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, ‖subexpWeight β a k‖) ≤
        5 * Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi) := by
      have hterm : ∀ k : ℤ, ‖subexpWeight β a k‖ ≤ Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * a) := fun k => by
        refine (subexpWeight_norm_le hβ0 hβ1 ha_pos k).trans ?_
        have hsqrt1 : 1 ≤ Real.sqrt (1 + ((k : ℝ) / a) ^ 2) := by
          rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith
        have hexp1 : Real.exp (-(d * |(k : ℝ) / a| ^ β)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have hdiv : Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * a * Real.sqrt (1 + ((k : ℝ) / a) ^ 2)) ≤
            Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * a) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
            (by nlinarith [mul_pos Real.pi_pos ha_pos])
        exact (mul_le_mul hdiv hexp1 (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
      have hcard_le : ((Finset.Icc (-(K₀ : ℤ)) K₀).card : ℝ) ≤ 5 * a := by
        rw [Int.card_Icc]
        have hnat : (2 * K₀ + 1 : ℤ).toNat = 2 * K₀ + 1 := by omega
        have hsub : (K₀ : ℤ) + 1 - -(K₀ : ℤ) = (2 * K₀ + 1 : ℤ) := by ring
        rw [hsub, hnat]
        have hK₀_lt : (K₀ : ℝ) < a + 1 := Nat.ceil_lt_add_one ha_pos.le
        push_cast; linarith
      calc ∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, ‖subexpWeight β a k‖
          ≤ ∑ _k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * a)) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = ((Finset.Icc (-(K₀ : ℤ)) K₀).card : ℝ) * (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * a)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 * a) * (Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi * a)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 5 * Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi) := by field_simp [ha_pos.ne']
    have htail_le : (∑' k : ℤ, if k ∈ Finset.Icc (-(K₀ : ℤ)) K₀ then (0 : ℝ) else ‖subexpWeight β a k‖) ≤
        Real.exp ((2 : ℝ) ^ β) / (Real.pi * β * d) := by
      refine (hsym_tail K₀ hK₀_ge).trans ?_
      have hB_ge1 : 1 ≤ (K₀ : ℝ) / a := (one_le_div ha_pos).mpr hK₀_ge
      have hB_pow : 1 ≤ ((K₀ : ℝ) / a) ^ β := Real.one_le_rpow hB_ge1 hβ0.le
      have hexp_le1 : Real.exp (-d * ((K₀ : ℝ) / a) ^ β) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hdiv_le : Real.exp ((2 : ℝ) ^ β) / (Real.pi * β * d * ((K₀ : ℝ) / a) ^ β) ≤
          Real.exp ((2 : ℝ) ^ β) / (Real.pi * β * d) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by nlinarith [mul_pos (mul_pos Real.pi_pos hβ0) hd_pos])
      exact (mul_le_mul hdiv_le hexp_le1 (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
    dsimp only [C_wt]; linarith
  exact ⟨hsum_int, htot_le, hsym_tail⟩

/-! ## Branch-cut contour identity (Eq. C4) via 3-rectangle slit -/

/-- Branch jump identity along the cut `z = i (1 + s)` (`s > 0`):
as `ε → 0⁺`, `exp(2^β - (1 + i(-ε + i(1+s)))^β) - exp(2^β - (1 + i(ε + i(1+s)))^β)`
converges to `2 i e^{2^β - s^β cos(π β)} sin(s^β sin(π β))`. -/
private lemma subexp_branch_jump_tendsto {β s : ℝ} (_hβ0 : 0 < β) (hs : 0 < s) :
    Tendsto (fun ε : ℝ =>
      Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) ^ (β : ℂ)) -
      Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) ^ (β : ℂ)))
      (𝓝[>] 0)
      (𝓝 ((2 * Complex.I) * (((Real.exp ((2 : ℝ) ^ β - s ^ β * Real.cos (Real.pi * β)) *
        Real.sin (s ^ β * Real.sin (Real.pi * β)) : ℝ) : ℂ)))) := by
  have harg := tendsto_arg_neg_add_eps_I hs
  have hnorm_lim : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      Tendsto (fun ε : ℝ => ‖-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I‖) (𝓝[>] 0) (𝓝 s) := by
    intro sgn _
    have hcont : ContinuousAt (fun ε : ℝ => ‖-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I‖) 0 := by fun_prop
    have hval : ‖-(s : ℂ) + ((sgn * (0 : ℝ) : ℝ) : ℂ) * Complex.I‖ = s := by
      simp [abs_of_pos hs]
    have hlim : Tendsto (fun ε : ℝ => ‖-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I‖) (𝓝[>] 0)
        (𝓝 ‖-(s : ℂ) + ((sgn * (0 : ℝ) : ℝ) : ℂ) * Complex.I‖) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval] at hlim
  have hcpow_lim : ∀ (sgn : ℝ) (θ : ℝ), (sgn = 1 ∨ sgn = -1) →
      Tendsto (fun ε : ℝ => Complex.arg (-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 θ) →
      Tendsto (fun ε : ℝ => (-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) ^ (β : ℂ)) (𝓝[>] 0)
        (𝓝 (((s ^ β : ℝ) : ℂ) * Complex.exp ((β * θ : ℝ) * Complex.I))) := by
    intro sgn θ hsgn hθ
    have hne : ∀ᶠ ε : ℝ in 𝓝[>] 0, -(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε _ h0
      have hr := congrArg Complex.re h0; simp at hr; linarith
    have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) ^ (β : ℂ) =
          Complex.exp (((Real.log ‖-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I‖ * β : ℝ) : ℂ) +
            ((β * Complex.arg (-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) : ℝ) : ℂ) * Complex.I) := by
      filter_upwards [hne] with ε hε
      rw [Complex.cpow_def_of_ne_zero hε, Complex.log]
      congr 1; push_cast; ring
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have hre_lim : Tendsto (fun ε : ℝ => Real.log ‖-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I‖ * β)
        (𝓝[>] 0) (𝓝 (Real.log s * β)) :=
      ((Real.continuousAt_log hs.ne').tendsto.comp (hnorm_lim sgn hsgn)).mul_const β
    have him_lim : Tendsto (fun ε : ℝ => β * Complex.arg (-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (β * θ)) := hθ.const_mul β
    have hcomb : Tendsto (fun ε : ℝ =>
        ((Real.log ‖-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I‖ * β : ℝ) : ℂ) +
          ((β * Complex.arg (-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) : ℝ) : ℂ) * Complex.I)
        (𝓝[>] 0) (𝓝 (((Real.log s * β : ℝ) : ℂ) + ((β * θ : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hre_lim).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp him_lim).mul_const Complex.I)
    have hexp_lim : Tendsto (fun ε : ℝ =>
        Complex.exp (((Real.log ‖-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I‖ * β : ℝ) : ℂ) +
          ((β * Complex.arg (-(s : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) : ℝ) : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (Complex.exp (((Real.log s * β : ℝ) : ℂ) + ((β * θ : ℝ) : ℂ) * Complex.I))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp hcomb
    have hlim_eq : Complex.exp (((Real.log s * β : ℝ) : ℂ) + ((β * θ : ℝ) : ℂ) * Complex.I) =
        ((s ^ β : ℝ) : ℂ) * Complex.exp ((β * θ : ℝ) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hs]
    rwa [hlim_eq] at hexp_lim
  have hL_lim := hcpow_lim (-1) (-Real.pi) (Or.inr rfl) (by
    refine harg.2.congr fun ε => ?_; congr 1; push_cast; ring)
  have hR_lim := hcpow_lim 1 Real.pi (Or.inl rfl) (by
    refine harg.1.congr fun ε => ?_; congr 1; push_cast; ring)
  have hL_eq : ∀ ε : ℝ, (1 : ℂ) + Complex.I * (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) =
      -(s : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * Complex.I := fun ε => by
    apply Complex.ext <;> simp
  have hR_eq : ∀ ε : ℝ, (1 : ℂ) + Complex.I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) =
      -(s : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * Complex.I := fun ε => by
    apply Complex.ext <;> simp
  simp_rw [hL_eq, hR_eq]
  have hdiff : Tendsto (fun ε : ℝ =>
      Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (-(s : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * Complex.I) ^ (β : ℂ)) -
      Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (-(s : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * Complex.I) ^ (β : ℂ)))
      (𝓝[>] 0)
      (𝓝 (Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - ((s ^ β : ℝ) : ℂ) * Complex.exp ((β * -Real.pi : ℝ) * Complex.I)) -
        Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - ((s ^ β : ℝ) : ℂ) * Complex.exp ((β * Real.pi : ℝ) * Complex.I)))) :=
    (Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.sub hL_lim)).sub
      (Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.sub hR_lim))
  have hlim_eq :
      Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - ((s ^ β : ℝ) : ℂ) * Complex.exp ((β * -Real.pi : ℝ) * Complex.I)) -
      Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - ((s ^ β : ℝ) : ℂ) * Complex.exp ((β * Real.pi : ℝ) * Complex.I)) =
      (2 * Complex.I) * (((Real.exp ((2 : ℝ) ^ β - s ^ β * Real.cos (Real.pi * β)) *
        Real.sin (s ^ β * Real.sin (Real.pi * β)) : ℝ) : ℂ)) := by
    have htrigL : Complex.exp ((β * -Real.pi : ℝ) * Complex.I) =
        (Real.cos (Real.pi * β) : ℂ) - (Real.sin (Real.pi * β) : ℂ) * Complex.I := by
      rw [show ((β * -Real.pi : ℝ) : ℂ) * Complex.I = ((-(Real.pi * β) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have htrigR : Complex.exp ((β * Real.pi : ℝ) * Complex.I) =
        (Real.cos (Real.pi * β) : ℂ) + (Real.sin (Real.pi * β) : ℂ) * Complex.I := by
      rw [show ((β * Real.pi : ℝ) : ℂ) * Complex.I = ((Real.pi * β : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [htrigL, htrigR]
    have hsplitL : (((2 : ℝ) ^ β : ℝ) : ℂ) - ((s ^ β : ℝ) : ℂ) * ((Real.cos (Real.pi * β) : ℂ) - (Real.sin (Real.pi * β) : ℂ) * Complex.I) =
        (((2 : ℝ) ^ β - s ^ β * Real.cos (Real.pi * β) : ℝ) : ℂ) + ((s ^ β * Real.sin (Real.pi * β) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hsplitR : (((2 : ℝ) ^ β : ℝ) : ℂ) - ((s ^ β : ℝ) : ℂ) * ((Real.cos (Real.pi * β) : ℂ) + (Real.sin (Real.pi * β) : ℂ) * Complex.I) =
        (((2 : ℝ) ^ β - s ^ β * Real.cos (Real.pi * β) : ℝ) : ℂ) - ((s ^ β * Real.sin (Real.pi * β) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hdiv_exp : Complex.exp (((2 : ℝ) ^ β - s ^ β * Real.cos (Real.pi * β) : ℝ) : ℂ) /
        Complex.exp (((s ^ β * Real.sin (Real.pi * β) : ℝ) : ℂ) * Complex.I) =
        ((Real.exp ((2 : ℝ) ^ β - s ^ β * Real.cos (Real.pi * β)) : ℝ) : ℂ) *
          ((Real.cos (s ^ β * Real.sin (Real.pi * β)) : ℂ) -
            (Real.sin (s ^ β * Real.sin (Real.pi * β)) : ℂ) * Complex.I) := by
      rw [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.ofReal_exp]
      congr 1
      rw [show -(((s ^ β * Real.sin (Real.pi * β) : ℝ) : ℂ) * Complex.I) =
          ((-(s ^ β * Real.sin (Real.pi * β)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hsplitL, hsplitR, Complex.exp_add, Complex.exp_sub, hdiv_exp, Complex.exp_mul_I,
      ← Complex.ofReal_exp, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    push_cast; ring
  rwa [hlim_eq] at hdiff

private lemma subexp_C4_three_rect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {β a : ℝ} (ha : 1 ≤ a)
    (U : ℂ → E) (hUanalytic : Differentiable ℂ U)
    (n : ℕ) (hXn : 2 < ((n : ℝ) + 1 / 2) / a)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    let X : ℕ → ℝ := fun m => ((m : ℝ) + 1 / 2) / a
    let G := subexpContourIntegrand β a U
    (2 * (Real.pi : ℂ) * Complex.I) •
      (U (-Complex.I) - ∑ k ∈ Finset.Icc (-(n : ℤ)) n, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)) =
    (∫ x in (-X n)..(X n), G ((x : ℂ) - (X n : ℂ) * Complex.I)) -
    (∫ x in (-X n)..(-ε), G ((x : ℂ) + (X n : ℂ) * Complex.I)) -
    (∫ x in ε..(X n), G ((x : ℂ) + (X n : ℂ) * Complex.I)) +
    Complex.I • (∫ y in (-X n)..(X n), G ((X n : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y in (-X n)..(X n), G (-(X n : ℂ) + (y : ℂ) * Complex.I)) -
    (∫ x in (-ε)..ε, G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) +
    Complex.I • (∫ y in (1 - ε)..(X n),
      (G (-(ε : ℂ) + (y : ℂ) * Complex.I) - G ((ε : ℂ) + (y : ℂ) * Complex.I))) := by
  intro X G
  change 2 < X n at hXn
  have ha_pos : 0 < a := by linarith
  let h : ℂ → ℂ := fun z =>
    (z + Complex.I) * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1)
  let F : ℂ → E := fun z =>
    (((Real.exp (-2 * Real.pi * a) - 1 : ℝ) : ℂ) *
      Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * z) ^ (β : ℂ))) • U z
  have hG_eq : ∀ z, subexpContourIntegrand β a U z = (h z)⁻¹ • F z := fun z => by
    unfold subexpContourIntegrand; dsimp only [h, F]
    rw [smul_smul]; congr 1; ring
  have hh_diff : Differentiable ℂ h := by fun_prop
  have hF_diff_slit : ∀ z : ℂ, 1 + Complex.I * z ∈ Complex.slitPlane → DifferentiableAt ℂ F z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 + Complex.I * w) ^ (β : ℂ)) z :=
      DifferentiableAt.cpow_const (by fun_prop) hz
    have h2 : DifferentiableAt ℂ (fun w : ℂ =>
        (((Real.exp (-2 * Real.pi * a) - 1 : ℝ) : ℂ) *
          Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * w) ^ (β : ℂ)))) z :=
      (differentiableAt_const _).mul (Complex.differentiableAt_exp.comp z ((differentiableAt_const _).sub h1))
    exact h2.smul (hUanalytic z)
  have hderiv_h : ∀ z : ℂ,
      deriv h z =
        (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1) +
        (z + Complex.I) * ((-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)) := fun z => by
    have hd1 : HasDerivAt (fun w : ℂ => w + Complex.I) 1 z := by
      simpa using (hasDerivAt_id z).add_const Complex.I
    have hd2 : HasDerivAt (fun w : ℂ => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * w) - 1)
        ((-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)) z := by
      have hm : HasDerivAt (fun w : ℂ => -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * w)
          (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ))
      simpa [mul_comm] using (hm.cexp.sub_const (1 : ℂ))
    have hdm : HasDerivAt h
        (1 * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1) +
          (z + Complex.I) * ((-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z))) z :=
      hd1.mul hd2
    simpa [one_mul] using hdm.deriv
  -- R₀ = [-X n, X n] × [-X n, 1 - ε]
  let S : Finset ℂ := insert (-Complex.I) (integerRealPoleSet a n)
  have hR0_U : IsOpen {z : ℂ | z.im < 1 - ε / 2} :=
    isOpen_lt Complex.continuous_im continuous_const
  have hR0_sub : (Icc (-X n) (X n) ×ℂ Icc (-X n) (1 - ε)) ⊆ {z : ℂ | z.im < 1 - ε / 2} := by
    intro z hz; exact show z.im < 1 - ε / 2 by linarith [hz.2.2]
  have hR0_F : DifferentiableOn ℂ F {z : ℂ | z.im < 1 - ε / 2} := fun z hz =>
    (hF_diff_slit z (Or.inl (by simp; linarith [show z.im < 1 - ε / 2 from hz]))).differentiableWithinAt
  have hS_in : ∀ p ∈ S, -X n < p.re ∧ p.re < X n ∧ -X n < p.im ∧ p.im < 1 - ε := by
    intro p hp
    simp only [S, Finset.mem_insert, integerRealPoleSet, Finset.mem_image] at hp
    rcases hp with rfl | ⟨k, hk, rfl⟩
    · simp only [Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im, Complex.I_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have hlt := lattice_norm_lt_halfgrid ha_pos n k hk
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real, Real.norm_eq_abs] at hlt ⊢
      exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2, by linarith, by linarith⟩
  have hS_zeros : ∀ z ∈ (Icc (-X n) (X n) ×ℂ Icc (-X n) (1 - ε)), h z = 0 ↔ z ∈ S := by
    intro z hz
    simp only [h, mul_eq_zero, S, Finset.mem_insert, integerRealPoleSet, Finset.mem_image]
    constructor
    · rintro (hzI | hlat)
      · exact Or.inl (eq_neg_of_add_eq_zero_left hzI)
      · obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos z).mp hlat
        refine Or.inr ⟨k, ?_, hk.symm⟩
        have hre : (k : ℝ) / a ∈ Icc (-X n) (X n) := by
          have := hz.1; rw [hk] at this; simpa using this
        exact (lattice_norm_le_halfgrid_iff ha_pos n k).mp
          (by simpa [X, Complex.norm_real, abs_div, abs_of_pos ha_pos] using abs_le.mpr hre)
    · rintro (rfl | ⟨k, _, rfl⟩)
      · left; ring
      · right; exact (integerLatticeExponential_eq_zero_iff ha_pos _).mpr ⟨k, rfl⟩
  have hS_simple : ∀ p ∈ S, deriv h p ≠ 0 := by
    intro p hp
    rw [hderiv_h p]
    simp only [S, Finset.mem_insert, integerRealPoleSet, Finset.mem_image] at hp
    rcases hp with rfl | ⟨k, _, rfl⟩
    · have h1 : -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (-Complex.I) =
          ((-2 * Real.pi * a : ℝ) : ℂ) := by
        push_cast; calc _ = 2 * (Real.pi : ℂ) * (a : ℂ) * (Complex.I * Complex.I) := by ring
          _ = -2 * (Real.pi : ℂ) * (a : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [neg_add_cancel, zero_mul, add_zero, h1, ← Complex.ofReal_exp]
      have hlt : Real.exp (-2 * Real.pi * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      intro h0; have := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at this
      linarith
    · have hz := sub_eq_zero.mp ((integerLatticeExponential_eq_zero_iff ha_pos (((k : ℝ) / a : ℝ) : ℂ)).mpr ⟨k, rfl⟩)
      rw [hz, sub_self, zero_add, mul_one]
      refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr ha_pos.ne'))
      intro h0; have := congrArg Complex.im h0; simp at this
  have hR0 := rectBoundaryIntegral_analytic_regulator (-X n) (X n) (-X n) (1 - ε)
    (by linarith) (by linarith) _ hR0_U hR0_sub F h hR0_F hh_diff.differentiableOn S
    hS_in hS_zeros hS_simple
  -- Evaluate the residue sum on R₀
  have hR0_val : rectBoundaryIntegral G (-X n) (X n) (-X n) (1 - ε) =
      (2 * (Real.pi : ℂ) * Complex.I) •
        (U (-Complex.I) - ∑ k ∈ Finset.Icc (-(n : ℤ)) n, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)) := by
    have hcongr : rectBoundaryIntegral G (-X n) (X n) (-X n) (1 - ε) =
        rectBoundaryIntegral (fun z => (h z)⁻¹ • F z) (-X n) (X n) (-X n) (1 - ε) :=
      congrArg (fun fn => rectBoundaryIntegral fn (-X n) (X n) (-X n) (1 - ε)) (funext hG_eq)
    rw [hcongr, hR0]
    congr 1
    have hnot : -Complex.I ∉ integerRealPoleSet a n := by
      simp only [integerRealPoleSet, Finset.mem_image]
      rintro ⟨k, _, hk⟩; have := congrArg Complex.im hk; norm_num at this
    rw [Finset.sum_insert hnot]
    have hnegI : (deriv h (-Complex.I))⁻¹ • F (-Complex.I) = U (-Complex.I) := by
      dsimp only [F]; rw [smul_smul]
      have h1 : (1 : ℂ) + Complex.I * (-Complex.I) = (2 : ℝ) := by
        rw [mul_neg, Complex.I_mul_I]; push_cast; ring
      rw [h1, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), sub_self, Complex.exp_zero, mul_one]
      have hdh : deriv h (-Complex.I) = ((Real.exp (-2 * Real.pi * a) - 1 : ℝ) : ℂ) := by
        rw [hderiv_h (-Complex.I), neg_add_cancel, zero_mul, add_zero]
        have h2 : -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (-Complex.I) =
            ((-2 * Real.pi * a : ℝ) : ℂ) := by
          push_cast; calc _ = 2 * (Real.pi : ℂ) * (a : ℂ) * (Complex.I * Complex.I) := by ring
            _ = -2 * (Real.pi : ℂ) * (a : ℂ) := by rw [Complex.I_mul_I]; ring
        rw [h2, ← Complex.ofReal_exp]; push_cast; rfl
      rw [hdh, inv_mul_cancel₀]
      · exact one_smul _ _
      · have hlt : Real.exp (-2 * Real.pi * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
        exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hlat : (∑ p ∈ integerRealPoleSet a n, (deriv h p)⁻¹ • F p) =
        -(∑ k ∈ Finset.Icc (-(n : ℤ)) n, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)) := by
      unfold integerRealPoleSet
      rw [Finset.sum_image (fun k _ l _ heq => integerRealPole_injective ha_pos heq), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [F]; rw [smul_smul, ← neg_smul]
      congr 1
      rw [hderiv_h (((k : ℝ) / a : ℝ) : ℂ)]
      have hz := sub_eq_zero.mp ((integerLatticeExponential_eq_zero_iff ha_pos (((k : ℝ) / a : ℝ) : ℂ)).mpr ⟨k, rfl⟩)
      rw [hz, sub_self, zero_add, mul_one]
      unfold subexpWeight
      have hfac : ((((k : ℝ) / a : ℝ) : ℂ) + Complex.I) * (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) =
          2 * (Real.pi : ℂ) * (a : ℂ) * (1 - Complex.I * (((k : ℝ) / a : ℝ) : ℂ)) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hfac]
      have hden : 2 * (Real.pi : ℂ) * (a : ℂ) * (1 - Complex.I * (((k : ℝ) / a : ℝ) : ℂ)) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr ha_pos.ne')) ?_
        intro h0; have := congrArg Complex.re h0; simp at this
      push_cast
      field_simp [hden]
      ring
    rw [hnegI, hlat, sub_eq_add_neg]
  -- R_L = [-X n, -ε] × [1 - ε, X n] (zero poles, Re z ≤ -ε ⇒ Im(1+iz) < 0)
  have hRL_zero : rectBoundaryIntegral G (-X n) (-ε) (1 - ε) (X n) = 0 := by
    have hcongr : rectBoundaryIntegral G (-X n) (-ε) (1 - ε) (X n) =
        rectBoundaryIntegral (fun z => (h z)⁻¹ • F z) (-X n) (-ε) (1 - ε) (X n) :=
      congrArg (fun fn => rectBoundaryIntegral fn (-X n) (-ε) (1 - ε) (X n)) (funext hG_eq)
    rw [hcongr]
    have hUL : IsOpen {z : ℂ | z.re < -ε / 2 ∧ 0 < z.im} :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hsubL : (Icc (-X n) (-ε) ×ℂ Icc (1 - ε) (X n)) ⊆ {z : ℂ | z.re < -ε / 2 ∧ 0 < z.im} := by
      intro z hz; exact ⟨by linarith [hz.1.2], by linarith [hz.2.1]⟩
    have hFL : DifferentiableOn ℂ F {z : ℂ | z.re < -ε / 2 ∧ 0 < z.im} := fun z hz =>
      (hF_diff_slit z (Or.inr (by simp; linarith [hz.1]))).differentiableWithinAt
    have hzeroL : ∀ z ∈ (Icc (-X n) (-ε) ×ℂ Icc (1 - ε) (X n)), h z = 0 ↔ z ∈ (∅ : Finset ℂ) := by
      intro z hz; simp only [Finset.notMem_empty, iff_false, h, mul_eq_zero, not_or]
      constructor
      · intro h0; have := congrArg Complex.im h0; simp at this; linarith [hz.2.1]
      · intro h0
        obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos z).mp h0
        have := congrArg Complex.im hk; simp at this; linarith [hz.2.1]
    simpa using rectBoundaryIntegral_analytic_regulator (-X n) (-ε) (1 - ε) (X n)
      (by linarith) (by linarith) _ hUL hsubL F h hFL hh_diff.differentiableOn ∅
      (by simp) hzeroL (by simp)
  -- R_R = [ε, X n] × [1 - ε, X n] (zero poles, Re z ≥ ε ⇒ Im(1+iz) > 0)
  have hRR_zero : rectBoundaryIntegral G ε (X n) (1 - ε) (X n) = 0 := by
    have hcongr : rectBoundaryIntegral G ε (X n) (1 - ε) (X n) =
        rectBoundaryIntegral (fun z => (h z)⁻¹ • F z) ε (X n) (1 - ε) (X n) :=
      congrArg (fun fn => rectBoundaryIntegral fn ε (X n) (1 - ε) (X n)) (funext hG_eq)
    rw [hcongr]
    have hUR : IsOpen {z : ℂ | ε / 2 < z.re ∧ 0 < z.im} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hsubR : (Icc ε (X n) ×ℂ Icc (1 - ε) (X n)) ⊆ {z : ℂ | ε / 2 < z.re ∧ 0 < z.im} := by
      intro z hz; exact ⟨by linarith [hz.1.1], by linarith [hz.2.1]⟩
    have hFR : DifferentiableOn ℂ F {z : ℂ | ε / 2 < z.re ∧ 0 < z.im} := fun z hz =>
      (hF_diff_slit z (Or.inr (by simp; linarith [hz.1]))).differentiableWithinAt
    have hzeroR : ∀ z ∈ (Icc ε (X n) ×ℂ Icc (1 - ε) (X n)), h z = 0 ↔ z ∈ (∅ : Finset ℂ) := by
      intro z hz; simp only [Finset.notMem_empty, iff_false, h, mul_eq_zero, not_or]
      constructor
      · intro h0; have := congrArg Complex.im h0; simp at this; linarith [hz.2.1]
      · intro h0
        obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos z).mp h0
        have := congrArg Complex.im hk; simp at this; linarith [hz.2.1]
    simpa using rectBoundaryIntegral_analytic_regulator ε (X n) (1 - ε) (X n)
      (by linarith) (by linarith) _ hUR hsubR F h hFR hh_diff.differentiableOn ∅
      (by simp) hzeroR (by simp)
  -- Combine R₀ + R_L + R_R and cancel shared segments!
  have hG_cont_h1 : ContinuousOn (fun x : ℝ => G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I))
      (Icc (-X n) (X n)) := by
    intro x _
    have hslit : 1 + Complex.I * ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane :=
      Or.inl (by simp; linarith)
    have hne : h ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · have := congrArg Complex.im h1; simp at this; linarith
      · obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos _).mp h2
        have := congrArg Complex.im hk; simp at this; linarith
    have hd : DifferentiableAt ℂ (fun z => (h z)⁻¹ • F z) ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I) :=
      ((hh_diff _).inv hne).smul (hF_diff_slit _ hslit)
    have hcomp : ContinuousAt (fun t : ℝ => G ((t : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) x := by
      have : (fun t : ℝ => G ((t : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) =
          (fun z => (h z)⁻¹ • F z) ∘ (fun t : ℝ => (t : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I) := by
        funext t; exact hG_eq _
      rw [this]
      have hg : ContinuousAt (fun t : ℝ => (t : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I) x := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I) hd.continuousAt hg
    exact hcomp.continuousWithinAt
  have hG_cont_vert : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      ContinuousOn (fun y : ℝ => G (((sgn * X n : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        (Icc (-X n) (X n)) := by
    intro sgn hsgn y _
    have hslit : 1 + Complex.I * (((sgn * X n : ℝ) : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane := by
      refine Or.inr ?_
      have him : (1 + Complex.I * (((sgn * X n : ℝ) : ℂ) + (y : ℂ) * Complex.I)).im = sgn * X n := by simp
      rw [him]; rcases hsgn with rfl | rfl <;> linarith
    have hne : h (((sgn * X n : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · have := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
        rcases hsgn with rfl | rfl <;> linarith
      · obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos _).mp h2
        have hr := congrArg Complex.re hk; simp at hr
        have hXeq : a * X n = (n : ℝ) + 1 / 2 := mul_div_cancel₀ _ ha_pos.ne'
        have hmul : (k : ℝ) = sgn * ((n : ℝ) + 1 / 2) := by
          have h1 := congrArg (a * ·) hr
          rw [mul_div_cancel₀ _ ha_pos.ne'] at h1
          rcases hsgn with rfl | rfl <;> nlinarith [hXeq]
        rcases hsgn with rfl | rfl
        · have h2k : (2 * k : ℤ) = (2 * n + 1 : ℤ) := by
            exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 2 * (n : ℝ) + 1)
          omega
        · have h2k : (2 * k : ℤ) = -(2 * n + 1 : ℤ) := by
            exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = -(2 * (n : ℝ) + 1))
          omega
    have hd : DifferentiableAt ℂ (fun z => (h z)⁻¹ • F z) (((sgn * X n : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
      ((hh_diff _).inv hne).smul (hF_diff_slit _ hslit)
    have hcomp : ContinuousAt (fun t : ℝ => G (((sgn * X n : ℝ) : ℂ) + (t : ℂ) * Complex.I)) y := by
      have : (fun t : ℝ => G (((sgn * X n : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          (fun z => (h z)⁻¹ • F z) ∘ (fun t : ℝ => ((sgn * X n : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        funext t; exact hG_eq _
      rw [this]
      have hg : ContinuousAt (fun t : ℝ => ((sgn * X n : ℝ) : ℂ) + (t : ℂ) * Complex.I) y := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => ((sgn * X n : ℝ) : ℂ) + (t : ℂ) * Complex.I) hd.continuousAt hg
    exact hcomp.continuousWithinAt
  have hG_cont_slit : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      ContinuousOn (fun y : ℝ => G (((sgn * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        (Icc (1 - ε) (X n)) := by
    intro sgn hsgn y hy
    have hslit : 1 + Complex.I * (((sgn * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane := by
      refine Or.inr ?_
      have him : (1 + Complex.I * (((sgn * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)).im = sgn * ε := by simp
      rw [him]; rcases hsgn with rfl | rfl <;> linarith
    have hne : h (((sgn * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · have := congrArg Complex.im h1; simp at this; linarith [hy.1]
      · obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos _).mp h2
        have := congrArg Complex.im hk; simp at this; linarith [hy.1]
    have hd : DifferentiableAt ℂ (fun z => (h z)⁻¹ • F z) (((sgn * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
      ((hh_diff _).inv hne).smul (hF_diff_slit _ hslit)
    have hcomp : ContinuousAt (fun t : ℝ => G (((sgn * ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)) y := by
      have : (fun t : ℝ => G (((sgn * ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          (fun z => (h z)⁻¹ • F z) ∘ (fun t : ℝ => ((sgn * ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        funext t; exact hG_eq _
      rw [this]
      have hg : ContinuousAt (fun t : ℝ => ((sgn * ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) y := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => ((sgn * ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) hd.continuousAt hg
    exact hcomp.continuousWithinAt
  have hsplit_h1 :
      (∫ x in (-X n)..(X n), G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) =
      (∫ x in (-X n)..(-ε), G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) +
      (∫ x in (-ε)..ε, G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) +
      (∫ x in ε..(X n), G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) := by
    have hI1 : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) volume (-X n) (-ε) :=
      (hG_cont_h1.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hI2 : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) volume (-ε) ε :=
      (hG_cont_h1.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hI3 : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) volume ε (X n) :=
      (hG_cont_h1.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
    have hI12 : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) volume (-X n) ε :=
      (hG_cont_h1.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    rw [intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
      intervalIntegral.integral_add_adjacent_intervals hI12 hI3]
  have hsplit_R :
      (∫ y in (-X n)..(X n), G ((X n : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y in (-X n)..(1 - ε), G ((X n : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ y in (1 - ε)..(X n), G ((X n : ℂ) + (y : ℂ) * Complex.I)) := by
    have hc := hG_cont_vert 1 (Or.inl rfl)
    simp only [one_mul] at hc
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
      ((hc.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith))).symm
  have hsplit_L :
      (∫ y in (-X n)..(X n), G (-(X n : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y in (-X n)..(1 - ε), G (-(X n : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ y in (1 - ε)..(X n), G (-(X n : ℂ) + (y : ℂ) * Complex.I)) := by
    have hc := hG_cont_vert (-1) (Or.inr rfl)
    simp only [neg_one_mul, Complex.ofReal_neg] at hc
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
      ((hc.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith))).symm
  have hslit_sub :
      (∫ y in (1 - ε)..(X n), G (-(ε : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y in (1 - ε)..(X n), G ((ε : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y in (1 - ε)..(X n),
        (G (-(ε : ℂ) + (y : ℂ) * Complex.I) - G ((ε : ℂ) + (y : ℂ) * Complex.I)) := by
    have hcL := hG_cont_slit (-1) (Or.inr rfl)
    have hcR := hG_cont_slit 1 (Or.inl rfl)
    simp only [neg_one_mul, Complex.ofReal_neg] at hcL
    simp only [one_mul] at hcR
    exact (intervalIntegral.integral_sub (hcL.intervalIntegrable_of_Icc (by linarith))
      (hcR.intervalIntegrable_of_Icc (by linarith))).symm
  have hsum3 :
      (2 * (Real.pi : ℂ) * Complex.I) •
        (U (-Complex.I) - ∑ k ∈ Finset.Icc (-(n : ℤ)) n, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)) =
      rectBoundaryIntegral G (-X n) (X n) (-X n) (1 - ε) +
      rectBoundaryIntegral G (-X n) (-ε) (1 - ε) (X n) +
      rectBoundaryIntegral G ε (X n) (1 - ε) (X n) := by
    rw [hR0_val, hRL_zero, hRR_zero, add_zero, add_zero]
  rw [hsum3]
  unfold rectBoundaryIntegral
  simp only [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] at hsplit_h1 hsplit_R hsplit_L hslit_sub ⊢
  rw [hsplit_h1, hsplit_R, hsplit_L, smul_add, smul_add, ← hslit_sub, smul_add, smul_neg]
  abel

private lemma subexp_C4_finite_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {β a : ℝ} (hβ0 : 0 < β) (ha : 1 ≤ a)
    (U : ℂ → E) (hUanalytic : Differentiable ℂ U)
    (n : ℕ) (hXn : 2 < ((n : ℝ) + 1 / 2) / a) :
    let X : ℕ → ℝ := fun m => ((m : ℝ) + 1 / 2) / a
    (2 * (Real.pi : ℂ) * Complex.I) •
      (U (-Complex.I) - ∑ k ∈ Finset.Icc (-(n : ℤ)) n, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)) =
    (∫ x in (-X n)..(X n), subexpContourIntegrand β a U ((x : ℂ) - (X n : ℂ) * Complex.I)) -
    (∫ x in (-X n)..(0 : ℝ), subexpContourIntegrand β a U ((x : ℂ) + (X n : ℂ) * Complex.I)) -
    (∫ x in (0 : ℝ)..(X n), subexpContourIntegrand β a U ((x : ℂ) + (X n : ℂ) * Complex.I)) +
    Complex.I • (∫ y in (-X n)..(X n), subexpContourIntegrand β a U ((X n : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y in (-X n)..(X n), subexpContourIntegrand β a U (-(X n : ℂ) + (y : ℂ) * Complex.I)) +
    (2 * (Real.pi : ℂ) * Complex.I) •
      ((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
        ∫ s in (0 : ℝ)..(X n - 1), subexpBranchIntegrand β a U s) := by
  intro X
  change 2 < X n at hXn
  let G := subexpContourIntegrand β a U
  have ha_pos : 0 < a := by linarith
  let h : ℂ → ℂ := fun z =>
    (z + Complex.I) * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1)
  let F : ℂ → E := fun z =>
    (((Real.exp (-2 * Real.pi * a) - 1 : ℝ) : ℂ) *
      Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * z) ^ (β : ℂ))) • U z
  have hG_eq : ∀ z, subexpContourIntegrand β a U z = (h z)⁻¹ • F z := fun z => by
    unfold subexpContourIntegrand; dsimp only [h, F]
    rw [smul_smul]; congr 1; ring
  have hh_diff : Differentiable ℂ h := by fun_prop
  have hF_diff_slit : ∀ z : ℂ, 1 + Complex.I * z ∈ Complex.slitPlane → DifferentiableAt ℂ F z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 + Complex.I * w) ^ (β : ℂ)) z :=
      DifferentiableAt.cpow_const (by fun_prop) hz
    have h2 : DifferentiableAt ℂ (fun w : ℂ =>
        (((Real.exp (-2 * Real.pi * a) - 1 : ℝ) : ℂ) *
          Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * w) ^ (β : ℂ)))) z :=
      (differentiableAt_const _).mul (Complex.differentiableAt_exp.comp z ((differentiableAt_const _).sub h1))
    exact h2.smul (hUanalytic z)
  have h3rect : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      (2 * (Real.pi : ℂ) * Complex.I) •
        (U (-Complex.I) - ∑ k ∈ Finset.Icc (-(n : ℤ)) n, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)) =
      (∫ x in (-X n)..(X n), G ((x : ℂ) - (X n : ℂ) * Complex.I)) -
      (∫ x in (-X n)..(-ε), G ((x : ℂ) + (X n : ℂ) * Complex.I)) -
      (∫ x in ε..(X n), G ((x : ℂ) + (X n : ℂ) * Complex.I)) +
      Complex.I • (∫ y in (-X n)..(X n), G ((X n : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y in (-X n)..(X n), G (-(X n : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ x in (-ε)..ε, G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) +
      Complex.I • (∫ y in (1 - ε)..(X n),
        (G (-(ε : ℂ) + (y : ℂ) * Complex.I) - G ((ε : ℂ) + (y : ℂ) * Complex.I))) :=
    fun _ hε hε4 => subexp_C4_three_rect ha U hUanalytic n hXn hε hε4
  -- Now send ε → 0⁺ in h3rect!
  -- Compact uniform bound M_n on the slit & top box [-1/2, 1/2] × [1/2, X n]
  have hbox_cpt : IsCompact (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (1 / 2 : ℝ) (X n)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨MU, hMU_bound⟩ := hbox_cpt.exists_bound_of_continuousOn hUanalytic.continuous.continuousOn
  let M_n : ℝ := (Real.exp ((2 : ℝ) ^ β) * Real.exp ((X n + 2) ^ β) /
    ((3 / 2 : ℝ) * (Real.exp (Real.pi * a) - 1))) * max 0 MU
  have hM_bound : ∀ z ∈ (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (1 / 2 : ℝ) (X n)), ‖G z‖ ≤ M_n := by
    intro z hz
    unfold G subexpContourIntegrand
    rw [norm_smul, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_exp_sub_cpow]
    have h1_sub : |Real.exp (-2 * Real.pi * a) - 1| ≤ 1 := by
      have hlt : Real.exp (-2 * Real.pi * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      rw [abs_of_neg (by linarith)]; linarith [Real.exp_pos (-2 * Real.pi * a)]
    have hzI : (3 / 2 : ℝ) ≤ ‖z + Complex.I‖ := by
      have h1 : (z + Complex.I).im = z.im + 1 := by simp
      calc (3 / 2 : ℝ) ≤ z.im + 1 := by linarith [hz.2.1]
        _ = |(z + Complex.I).im| := by rw [h1, abs_of_pos (by linarith [hz.2.1])]
        _ ≤ ‖z + Complex.I‖ := Complex.abs_im_le_norm _
    have hlat : Real.exp (Real.pi * a) - 1 ≤
        ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ := by
      have hre : (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z).re = 2 * Real.pi * a * z.im := by
        simp
      have hnorm : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)‖ =
          Real.exp (2 * Real.pi * a * z.im) := by rw [Complex.norm_exp, hre]
      have hge : Real.exp (Real.pi * a) ≤ Real.exp (2 * Real.pi * a * z.im) := by
        apply Real.exp_le_exp.mpr
        have h2z : 1 ≤ 2 * z.im := by linarith [hz.2.1]
        nlinarith [mul_pos Real.pi_pos ha_pos]
      have hrev := norm_sub_norm_le (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)) (1 : ℂ)
      rw [norm_one, hnorm] at hrev
      linarith
    have hlat_pos : 0 < Real.exp (Real.pi * a) - 1 := by
      have : 1 < Real.exp (Real.pi * a) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hw_le : ‖1 + Complex.I * z‖ ≤ X n + 2 := by
      have hz_norm : ‖z‖ ≤ 1 / 2 + X n := by
        have h1 := Complex.norm_le_abs_re_add_abs_im z
        have hre : |z.re| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩
        have him : |z.im| ≤ X n := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
        linarith
      calc ‖1 + Complex.I * z‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * z‖ := norm_add_le _ _
        _ = 1 + ‖z‖ := by rw [norm_one, norm_mul, Complex.norm_I, one_mul]
        _ ≤ X n + 2 := by linarith
    have hexp_cpow : ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖ ≤ Real.exp ((X n + 2) ^ β) :=
      (norm_exp_neg_cpow_le _ β hβ0).trans
        (Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg _) hw_le hβ0.le))
    have hU_z : ‖U z‖ ≤ max 0 MU := (hMU_bound z hz).trans (le_max_right _ _)
    have hfrac : |Real.exp (-2 * Real.pi * a) - 1| /
        (‖z + Complex.I‖ * ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) ≤
        1 / ((3 / 2 : ℝ) * (Real.exp (Real.pi * a) - 1)) :=
      div_le_div₀ zero_le_one h1_sub (by positivity) (mul_le_mul hzI hlat hlat_pos.le (norm_nonneg _))
    calc |Real.exp (-2 * Real.pi * a) - 1| /
          (‖z + Complex.I‖ * ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) *
          (Real.exp ((2 : ℝ) ^ β) * ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖) * ‖U z‖
        ≤ (1 / ((3 / 2 : ℝ) * (Real.exp (Real.pi * a) - 1))) *
            (Real.exp ((2 : ℝ) ^ β) * Real.exp ((X n + 2) ^ β)) * max 0 MU :=
          mul_le_mul (mul_le_mul hfrac (mul_le_mul_of_nonneg_left hexp_cpow (Real.exp_pos _).le)
            (by positivity) (by positivity)) hU_z (norm_nonneg _) (by positivity)
      _ = M_n := by dsimp [M_n]; ring
  have hM_nn : 0 ≤ M_n := by
    have : 0 < Real.exp (Real.pi * a) - 1 := by
      have := Real.one_lt_exp_iff.mpr (show 0 < Real.pi * a by positivity); linarith
    dsimp [M_n]; positivity
  -- Show each ε-dependent term in h3rect converges as ε → 0⁺!
  -- (a) Bottom slit cap ∫_{-ε}^ε G(x + (1 - ε)i) dx → 0
  have hcap_lim : Tendsto (fun ε : ℝ => ∫ x in (-ε)..ε, G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (0 : E)) := by
    refine squeeze_zero_norm' (a := fun ε => 2 * ε * M_n) ?_ (by
      have h0 : Tendsto (fun ε : ℝ => 2 * ε * M_n) (𝓝[>] 0) (𝓝 (2 * 0 * M_n)) :=
        ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε ⟨hε0, hε4⟩
    have hpt : ∀ x ∈ Set.uIoc (-ε) ε, ‖G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)‖ ≤ M_n := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      exact hM_bound _ ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩,
        ⟨by simp; linarith, by simp; linarith⟩⟩
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |ε - (-ε)| = 2 * ε := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hle; linarith
  -- (b) Top edge gaps: ∫_{-X n}^{-ε} → ∫_{-X n}^0 and ∫_ε^{X n} → ∫_0^{X n}
  have htop_left_lim : Tendsto (fun ε : ℝ => ∫ x in (-X n)..(-ε), G ((x : ℂ) + (X n : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (∫ x in (-X n)..(0 : ℝ), G ((x : ℂ) + (X n : ℂ) * Complex.I))) := by
    have hintL : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (X n : ℂ) * Complex.I)) volume (-X n) 0 := by
      have hcont : ContinuousOn (fun x : ℝ => G ((x : ℂ) + (X n : ℂ) * Complex.I)) (Ico (-X n) 0) := by
        intro x hx
        have hslit : 1 + Complex.I * ((x : ℂ) + (X n : ℂ) * Complex.I) ∈ Complex.slitPlane :=
          Or.inr (by simp; linarith [hx.2])
        have hne : h ((x : ℂ) + (X n : ℂ) * Complex.I) ≠ 0 := by
          intro h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · have := congrArg Complex.im h1; simp at this; linarith
          · obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos _).mp h2
            have := congrArg Complex.im hk; simp at this; linarith
        have hd : DifferentiableAt ℂ (fun z => (h z)⁻¹ • F z) ((x : ℂ) + (X n : ℂ) * Complex.I) :=
          ((hh_diff _).inv hne).smul (hF_diff_slit _ hslit)
        have hcomp : ContinuousAt (fun t : ℝ => G ((t : ℂ) + (X n : ℂ) * Complex.I)) x := by
          have : (fun t : ℝ => G ((t : ℂ) + (X n : ℂ) * Complex.I)) =
              (fun z => (h z)⁻¹ • F z) ∘ (fun t : ℝ => (t : ℂ) + (X n : ℂ) * Complex.I) := by
            funext t; exact hG_eq _
          rw [this]
          have hg : ContinuousAt (fun t : ℝ => (t : ℂ) + (X n : ℂ) * Complex.I) x := by fun_prop
          exact ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (X n : ℂ) * Complex.I) hd.continuousAt hg
        exact hcomp.continuousWithinAt
      have hbox : IsCompact (Icc (-X n) (0 : ℝ) ×ℂ Icc (X n) (X n)) :=
        isCompact_Icc.reProdIm isCompact_Icc
      obtain ⟨M1, hM1⟩ := hbox.exists_bound_of_continuousOn hUanalytic.continuous.continuousOn
      -- Uniformly bounded on [-X n, 0) since Im = X n > 2
      have hmeas : AEStronglyMeasurable (fun x : ℝ => G ((x : ℂ) + (X n : ℂ) * Complex.I))
          (volume.restrict (Ioc (-X n) 0)) := by
        have hcont_ioo : ContinuousOn (fun x : ℝ => G ((x : ℂ) + (X n : ℂ) * Complex.I)) (Ioo (-X n) 0) :=
          hcont.mono Ioo_subset_Ico_self
        have h1 : AEStronglyMeasurable (fun x : ℝ => G ((x : ℂ) + (X n : ℂ) * Complex.I)) (volume.restrict (Ioo (-X n) 0)) := hcont_ioo.aestronglyMeasurable measurableSet_Ioo
        have heq_m : volume.restrict (Ioc (-X n) 0) = volume.restrict (Ioo (-X n) 0) :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
        rwa [heq_m]
      have hbd : ∃ C : ℝ, ∀ x ∈ Ioc (-X n) 0, ‖G ((x : ℂ) + (X n : ℂ) * Complex.I)‖ ≤ C := by
        refine ⟨(Real.exp ((2 : ℝ) ^ β) * Real.exp ((2 * X n + 1) ^ β) /
          ((X n + 1) * (Real.exp (2 * Real.pi * a * X n) - 1))) * max 0 M1, fun x hx => ?_⟩
        unfold G subexpContourIntegrand
        rw [norm_smul, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_exp_sub_cpow]
        have h1_sub : |Real.exp (-2 * Real.pi * a) - 1| ≤ 1 := by
          have hlt : Real.exp (-2 * Real.pi * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
          rw [abs_of_neg (by linarith)]; linarith [Real.exp_pos (-2 * Real.pi * a)]
        have hzI : X n + 1 ≤ ‖((x : ℂ) + (X n : ℂ) * Complex.I) + Complex.I‖ := by
          have h1 : (((x : ℂ) + (X n : ℂ) * Complex.I) + Complex.I).im = X n + 1 := by simp
          calc X n + 1 = |(((x : ℂ) + (X n : ℂ) * Complex.I) + Complex.I).im| := by
                rw [h1, abs_of_pos (by linarith)]
            _ ≤ _ := Complex.abs_im_le_norm _
        have hlat : Real.exp (2 * Real.pi * a * X n) - 1 ≤
            ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (X n : ℂ) * Complex.I)) - 1‖ := by
          have hre : (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (X n : ℂ) * Complex.I)).re =
              2 * Real.pi * a * X n := by simp
          have hnorm : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (X n : ℂ) * Complex.I))‖ =
              Real.exp (2 * Real.pi * a * X n) := by rw [Complex.norm_exp, hre]
          have hrev := norm_sub_norm_le (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (X n : ℂ) * Complex.I))) (1 : ℂ)
          rw [norm_one, hnorm] at hrev; exact hrev
        have hlat_pos : 0 < Real.exp (2 * Real.pi * a * X n) - 1 := by
          have : 1 < Real.exp (2 * Real.pi * a * X n) := Real.one_lt_exp_iff.mpr (by positivity)
          linarith
        have hw_le : ‖1 + Complex.I * ((x : ℂ) + (X n : ℂ) * Complex.I)‖ ≤ 2 * X n + 1 := by
          have h1 : ‖(x : ℂ) + (X n : ℂ) * Complex.I‖ ≤ |x| + |X n| := by
            simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
              mul_one, zero_add] using Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + (X n : ℂ) * Complex.I)
          have hre : |x| ≤ X n := abs_le.mpr ⟨hx.1.le, by linarith [hx.2]⟩
          calc ‖1 + Complex.I * ((x : ℂ) + (X n : ℂ) * Complex.I)‖
              ≤ 1 + ‖(x : ℂ) + (X n : ℂ) * Complex.I‖ := by
                simpa [norm_one, norm_mul, Complex.norm_I] using norm_add_le (1 : ℂ) (Complex.I * ((x : ℂ) + (X n : ℂ) * Complex.I))
            _ ≤ 1 + (|x| + |X n|) := by linarith [h1]
            _ ≤ 2 * X n + 1 := by rw [abs_of_pos (by linarith : 0 < X n)]; linarith
        have hexp_cpow : ‖Complex.exp (-((1 + Complex.I * ((x : ℂ) + (X n : ℂ) * Complex.I)) ^ (β : ℂ)))‖ ≤
            Real.exp ((2 * X n + 1) ^ β) :=
          (norm_exp_neg_cpow_le _ β hβ0).trans
            (Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg _) hw_le hβ0.le))
        have hU_z : ‖U ((x : ℂ) + (X n : ℂ) * Complex.I)‖ ≤ max 0 M1 :=
          (hM1 _ ⟨by simp; exact ⟨hx.1.le, hx.2⟩, by simp⟩).trans (le_max_right _ _)
        have hfrac : |Real.exp (-2 * Real.pi * a) - 1| /
            (‖((x : ℂ) + (X n : ℂ) * Complex.I) + Complex.I‖ *
              ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (X n : ℂ) * Complex.I)) - 1‖) ≤
            1 / ((X n + 1) * (Real.exp (2 * Real.pi * a * X n) - 1)) :=
          div_le_div₀ zero_le_one h1_sub (by positivity) (mul_le_mul hzI hlat hlat_pos.le (norm_nonneg _))
        calc _ ≤ (1 / ((X n + 1) * (Real.exp (2 * Real.pi * a * X n) - 1))) *
              (Real.exp ((2 : ℝ) ^ β) * Real.exp ((2 * X n + 1) ^ β)) * max 0 M1 :=
            mul_le_mul (mul_le_mul hfrac (mul_le_mul_of_nonneg_left hexp_cpow (Real.exp_pos _).le)
              (by positivity) (by positivity)) hU_z (norm_nonneg _) (by positivity)
          _ = _ := by ring
      rcases hbd with ⟨C, hC⟩
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr ?_
      exact (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' hmeas
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact hC x hx)
    have hintL_on : IntegrableOn (fun x : ℝ => G ((x : ℂ) + (X n : ℂ) * Complex.I))
        (Set.uIcc (-X n) 0) volume := by
      rw [Set.uIcc_of_le (by linarith)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hintL
    have hcont_int : ContinuousOn (fun t : ℝ => ∫ x in (-X n)..t, G ((x : ℂ) + (X n : ℂ) * Complex.I))
        (Icc (-X n) 0) := by
      simpa only [Set.uIcc_of_le (by linarith : -X n ≤ 0)] using
        intervalIntegral.continuousOn_primitive_interval hintL_on
    have hlim_neg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[Icc (-X n) 0] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa only [neg_zero] using
        (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))), ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < X n)] with ε ⟨hε0, hεX⟩
      exact ⟨by linarith, by linarith⟩
    exact (hcont_int 0 ⟨by linarith, le_rfl⟩).tendsto.comp hlim_neg
  have htop_right_lim : Tendsto (fun ε : ℝ => ∫ x in ε..(X n), G ((x : ℂ) + (X n : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..(X n), G ((x : ℂ) + (X n : ℂ) * Complex.I))) := by
    have hintR : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (X n : ℂ) * Complex.I)) volume 0 (X n) := by
      have hcont : ContinuousOn (fun x : ℝ => G ((x : ℂ) + (X n : ℂ) * Complex.I)) (Ioc 0 (X n)) := by
        intro x hx
        have hslit : 1 + Complex.I * ((x : ℂ) + (X n : ℂ) * Complex.I) ∈ Complex.slitPlane :=
          Or.inr (by simp; linarith [hx.1])
        have hne : h ((x : ℂ) + (X n : ℂ) * Complex.I) ≠ 0 := by
          intro h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · have := congrArg Complex.im h1; simp at this; linarith
          · obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos _).mp h2
            have := congrArg Complex.im hk; simp at this; linarith
        have hd : DifferentiableAt ℂ (fun z => (h z)⁻¹ • F z) ((x : ℂ) + (X n : ℂ) * Complex.I) :=
          ((hh_diff _).inv hne).smul (hF_diff_slit _ hslit)
        have hcomp : ContinuousAt (fun t : ℝ => G ((t : ℂ) + (X n : ℂ) * Complex.I)) x := by
          have : (fun t : ℝ => G ((t : ℂ) + (X n : ℂ) * Complex.I)) =
              (fun z => (h z)⁻¹ • F z) ∘ (fun t : ℝ => (t : ℂ) + (X n : ℂ) * Complex.I) := by
            funext t; exact hG_eq _
          rw [this]
          have hg : ContinuousAt (fun t : ℝ => (t : ℂ) + (X n : ℂ) * Complex.I) x := by fun_prop
          exact ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (X n : ℂ) * Complex.I) hd.continuousAt hg
        exact hcomp.continuousWithinAt
      have hbox : IsCompact (Icc (0 : ℝ) (X n) ×ℂ Icc (X n) (X n)) :=
        isCompact_Icc.reProdIm isCompact_Icc
      obtain ⟨M1, hM1⟩ := hbox.exists_bound_of_continuousOn hUanalytic.continuous.continuousOn
      have hbd : ∀ x ∈ Ioc (0 : ℝ) (X n), ‖G ((x : ℂ) + (X n : ℂ) * Complex.I)‖ ≤
          (Real.exp ((2 : ℝ) ^ β) * Real.exp ((2 * X n + 1) ^ β) /
            ((X n + 1) * (Real.exp (2 * Real.pi * a * X n) - 1))) * max 0 M1 := by
        intro x hx
        unfold G subexpContourIntegrand
        rw [norm_smul, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_exp_sub_cpow]
        have h1_sub : |Real.exp (-2 * Real.pi * a) - 1| ≤ 1 := by
          have hlt : Real.exp (-2 * Real.pi * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
          rw [abs_of_neg (by linarith)]; linarith [Real.exp_pos (-2 * Real.pi * a)]
        have hzI : X n + 1 ≤ ‖((x : ℂ) + (X n : ℂ) * Complex.I) + Complex.I‖ := by
          have h1 : (((x : ℂ) + (X n : ℂ) * Complex.I) + Complex.I).im = X n + 1 := by simp
          calc X n + 1 = |(((x : ℂ) + (X n : ℂ) * Complex.I) + Complex.I).im| := by
                rw [h1, abs_of_pos (by linarith)]
            _ ≤ _ := Complex.abs_im_le_norm _
        have hlat : Real.exp (2 * Real.pi * a * X n) - 1 ≤
            ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (X n : ℂ) * Complex.I)) - 1‖ := by
          have hre : (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (X n : ℂ) * Complex.I)).re =
              2 * Real.pi * a * X n := by simp
          have hnorm : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (X n : ℂ) * Complex.I))‖ =
              Real.exp (2 * Real.pi * a * X n) := by rw [Complex.norm_exp, hre]
          have hrev := norm_sub_norm_le (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (X n : ℂ) * Complex.I))) (1 : ℂ)
          rw [norm_one, hnorm] at hrev; exact hrev
        have hlat_pos : 0 < Real.exp (2 * Real.pi * a * X n) - 1 := by
          have : 1 < Real.exp (2 * Real.pi * a * X n) := Real.one_lt_exp_iff.mpr (by positivity)
          linarith
        have hw_le : ‖1 + Complex.I * ((x : ℂ) + (X n : ℂ) * Complex.I)‖ ≤ 2 * X n + 1 := by
          have h1 : ‖(x : ℂ) + (X n : ℂ) * Complex.I‖ ≤ |x| + |X n| := by
            simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
              mul_one, zero_add] using Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + (X n : ℂ) * Complex.I)
          have hre : |x| ≤ X n := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
          calc ‖1 + Complex.I * ((x : ℂ) + (X n : ℂ) * Complex.I)‖
              ≤ 1 + ‖(x : ℂ) + (X n : ℂ) * Complex.I‖ := by
                simpa [norm_one, norm_mul, Complex.norm_I] using norm_add_le (1 : ℂ) (Complex.I * ((x : ℂ) + (X n : ℂ) * Complex.I))
            _ ≤ 1 + (|x| + |X n|) := by linarith [h1]
            _ ≤ 2 * X n + 1 := by rw [abs_of_pos (by linarith : 0 < X n)]; linarith
        have hexp_cpow : ‖Complex.exp (-((1 + Complex.I * ((x : ℂ) + (X n : ℂ) * Complex.I)) ^ (β : ℂ)))‖ ≤
            Real.exp ((2 * X n + 1) ^ β) :=
          (norm_exp_neg_cpow_le _ β hβ0).trans
            (Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg _) hw_le hβ0.le))
        have hU_z : ‖U ((x : ℂ) + (X n : ℂ) * Complex.I)‖ ≤ max 0 M1 :=
          (hM1 _ ⟨by simp; exact ⟨hx.1.le, hx.2⟩, by simp⟩).trans (le_max_right _ _)
        have hfrac : |Real.exp (-2 * Real.pi * a) - 1| /
            (‖((x : ℂ) + (X n : ℂ) * Complex.I) + Complex.I‖ *
              ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (X n : ℂ) * Complex.I)) - 1‖) ≤
            1 / ((X n + 1) * (Real.exp (2 * Real.pi * a * X n) - 1)) :=
          div_le_div₀ zero_le_one h1_sub (by positivity) (mul_le_mul hzI hlat hlat_pos.le (norm_nonneg _))
        calc _ ≤ (1 / ((X n + 1) * (Real.exp (2 * Real.pi * a * X n) - 1))) *
              (Real.exp ((2 : ℝ) ^ β) * Real.exp ((2 * X n + 1) ^ β)) * max 0 M1 :=
            mul_le_mul (mul_le_mul hfrac (mul_le_mul_of_nonneg_left hexp_cpow (Real.exp_pos _).le)
              (by positivity) (by positivity)) hU_z (norm_nonneg _) (by positivity)
          _ = _ := by ring
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr ?_
      let C1 : ℝ := (Real.exp ((2 : ℝ) ^ β) * Real.exp ((2 * X n + 1) ^ β) /
        ((X n + 1) * (Real.exp (2 * Real.pi * a * X n) - 1))) * max 0 M1
      exact (integrableOn_const (C := C1) (hs := measure_Ioc_lt_top.ne)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioc)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact hbd x hx)
    have hintR_on : IntegrableOn (fun x : ℝ => G ((x : ℂ) + (X n : ℂ) * Complex.I))
        (Set.uIcc 0 (X n)) volume := by
      rw [Set.uIcc_of_le (by linarith)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hintR
    have hcont_int : ContinuousOn (fun t : ℝ => ∫ x in t..(X n), G ((x : ℂ) + (X n : ℂ) * Complex.I))
        (Icc 0 (X n)) := by
      simpa only [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ X n)] using
        intervalIntegral.continuousOn_primitive_interval_left hintR_on
    have hlim_pos : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝[Icc (0 : ℝ) (X n)] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < X n)] with ε ⟨hε0, hεX⟩
      exact ⟨hε0.le, hεX.le⟩
    exact (hcont_int 0 ⟨le_rfl, by linarith⟩).tendsto.comp hlim_pos
  -- (c) Slit integral I • ∫_{1-ε}^{X n} (G(-ε + yi) - G(ε + yi)) dy → (2πi) • prefactor • ∫_0^{X n - 1} branchIntegrand
  have hslit_lim : Tendsto (fun ε : ℝ =>
      Complex.I • ∫ y in (1 - ε)..(X n),
        (G (-(ε : ℂ) + (y : ℂ) * Complex.I) - G ((ε : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] 0)
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I) •
        ((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
          ∫ s in (0 : ℝ)..(X n - 1), subexpBranchIntegrand β a U s))) := by
    -- Split [1 - ε, X n] into [1 - ε, 1] (vanishes as 2 ε M_n) and [1, X n] (shift y = 1 + s, DCT!)
    have hsmall_lim : Tendsto (fun ε : ℝ =>
        Complex.I • ∫ y in (1 - ε)..(1 : ℝ),
          (G (-(ε : ℂ) + (y : ℂ) * Complex.I) - G ((ε : ℂ) + (y : ℂ) * Complex.I)))
        (𝓝[>] 0) (𝓝 (0 : E)) := by
      refine squeeze_zero_norm' (a := fun ε => 2 * M_n * ε) ?_ (by
        have h0 : Tendsto (fun ε : ℝ => 2 * M_n * ε) (𝓝[>] 0) (𝓝 (2 * M_n * 0)) :=
          (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0)
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε ⟨hε0, hε4⟩
      rw [norm_smul, Complex.norm_I, one_mul]
      have hpt : ∀ y ∈ Set.uIoc (1 - ε) 1,
          ‖G (-(ε : ℂ) + (y : ℂ) * Complex.I) - G ((ε : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * M_n := by
        intro y hy
        rw [Set.uIoc_of_le (by linarith)] at hy
        have h1 := hM_bound (-(ε : ℂ) + (y : ℂ) * Complex.I)
          ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩⟩
        have h2 := hM_bound ((ε : ℂ) + (y : ℂ) * Complex.I)
          ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩⟩
        exact (norm_sub_le _ _).trans (by linarith)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen : |(1 : ℝ) - (1 - ε)| = ε := by rw [sub_sub_cancel, abs_of_pos hε0]
      rw [hlen] at hle; linarith
    have hmain_lim : Tendsto (fun ε : ℝ =>
        Complex.I • ∫ s in (0 : ℝ)..(X n - 1),
          (G (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) - G ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)))
        (𝓝[>] 0)
        (𝓝 ((2 * (Real.pi : ℂ) * Complex.I) •
          ((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
            ∫ s in (0 : ℝ)..(X n - 1), subexpBranchIntegrand β a U s))) := by
      have htgt_eq : (2 * (Real.pi : ℂ) * Complex.I) •
          ((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
            ∫ s in (0 : ℝ)..(X n - 1), subexpBranchIntegrand β a U s) =
          Complex.I • ∫ s in (0 : ℝ)..(X n - 1),
            ((2 * (Real.pi : ℂ)) * (((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ)) •
              subexpBranchIntegrand β a U s := by
        rw [intervalIntegral.integral_smul, smul_smul, smul_smul]
        congr 1; ring
      rw [htgt_eq]
      refine Tendsto.const_smul (c := Complex.I) ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => 2 * M_n) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε ⟨hε0, hε4⟩
        have hcont : ContinuousOn (fun s : ℝ =>
            G (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) - G ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I))
            (Icc 0 (X n - 1)) := by
          have hne_s : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
              ContinuousOn (fun t : ℝ => G (((sgn * ε : ℝ) : ℂ) + ((1 + t : ℝ) : ℂ) * Complex.I))
                (Icc 0 (X n - 1)) := by
            intro sgn hsgn s hs
            have hne : h (((sgn * ε : ℝ) : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) ≠ 0 := by
              intro h0
              rcases mul_eq_zero.mp h0 with h1 | h2
              · have := congrArg Complex.im h1; simp at this; linarith [hs.1]
              · obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos _).mp h2
                have := congrArg Complex.im hk; simp at this; linarith [hs.1]
            have hslit : 1 + Complex.I * (((sgn * ε : ℝ) : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := by
              refine Or.inr ?_
              have him : (1 + Complex.I * (((sgn * ε : ℝ) : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)).im = sgn * ε := by simp
              rw [him]; rcases hsgn with rfl | rfl <;> linarith
            have hd : DifferentiableAt ℂ (fun z => (h z)⁻¹ • F z)
                (((sgn * ε : ℝ) : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) :=
              ((hh_diff _).inv hne).smul (hF_diff_slit _ hslit)
            have hcomp : ContinuousAt (fun t : ℝ => G (((sgn * ε : ℝ) : ℂ) + ((1 + t : ℝ) : ℂ) * Complex.I)) s := by
              have : (fun t : ℝ => G (((sgn * ε : ℝ) : ℂ) + ((1 + t : ℝ) : ℂ) * Complex.I)) =
                  (fun z => (h z)⁻¹ • F z) ∘ (fun t : ℝ => ((sgn * ε : ℝ) : ℂ) + ((1 + t : ℝ) : ℂ) * Complex.I) := by
                funext t; exact hG_eq _
              rw [this]
              have hg : ContinuousAt (fun t : ℝ => ((sgn * ε : ℝ) : ℂ) + ((1 + t : ℝ) : ℂ) * Complex.I) s := by fun_prop
              exact ContinuousAt.comp (f := fun t : ℝ => ((sgn * ε : ℝ) : ℂ) + ((1 + t : ℝ) : ℂ) * Complex.I) hd.continuousAt hg
            exact hcomp.continuousWithinAt
          have hcL : ContinuousOn (fun s : ℝ => G (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) (Icc 0 (X n - 1)) := by
            simpa only [neg_one_mul, Complex.ofReal_neg] using hne_s (-1) (Or.inr rfl)
          have hcR : ContinuousOn (fun s : ℝ => G ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) (Icc 0 (X n - 1)) := by
            simpa only [one_mul] using hne_s 1 (Or.inl rfl)
          exact hcL.sub hcR
        exact (hcont.mono (by rw [Set.uIoc_of_le (by linarith)]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε ⟨hε0, hε4⟩
        filter_upwards with s hs
        rw [Set.uIoc_of_le (by linarith)] at hs
        have h1 := hM_bound (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)
          ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩⟩
        have h2 := hM_bound ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)
          ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩⟩
        exact (norm_sub_le _ _).trans (by linarith)
      · filter_upwards with s hs
        rw [Set.uIoc_of_le (by linarith)] at hs
        have hs_pos : 0 < s := hs.1
        -- Split G(-ε + i(1+s)) - G(ε + i(1+s)) into common factor tending to prefactor * U(i(1+s))
        -- times branch jump + small difference from z_± → i(1+s)
        let base : ℂ → E := fun z =>
          (((Real.exp (-2 * Real.pi * a) - 1 : ℝ) : ℂ) /
            ((z + Complex.I) * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1))) • U z
        have hbase_cont : ContinuousAt base (((1 + s : ℝ) : ℂ) * Complex.I) := by
          have hne : ((((1 + s : ℝ) : ℂ) * Complex.I + Complex.I) *
              (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (((1 + s : ℝ) : ℂ) * Complex.I)) - 1)) ≠ 0 := by
            refine mul_ne_zero ?_ ?_
            · intro h0; have := congrArg Complex.im h0; simp at this; linarith
            · intro h0
              obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos _).mp h0
              have := congrArg Complex.im hk; simp at this; linarith
          have hden_cont : ContinuousAt (fun z : ℂ =>
              (z + Complex.I) * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1))
              (((1 + s : ℝ) : ℂ) * Complex.I) := by fun_prop
          exact (continuousAt_const.div hden_cont hne).smul (hUanalytic.continuous.continuousAt)
        have hzL_lim : Tendsto (fun ε : ℝ => -(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) (𝓝[>] 0)
            (𝓝 (((1 + s : ℝ) : ℂ) * Complex.I)) := by
          have hc : ContinuousAt (fun ε : ℝ => -(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) 0 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hzR_lim : Tendsto (fun ε : ℝ => (ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) (𝓝[>] 0)
            (𝓝 (((1 + s : ℝ) : ℂ) * Complex.I)) := by
          have hc : ContinuousAt (fun ε : ℝ => (ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) 0 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hbaseL := hbase_cont.tendsto.comp hzL_lim
        have hbaseR := hbase_cont.tendsto.comp hzR_lim
        have hjump := subexp_branch_jump_tendsto hβ0 hs_pos
        have hsplit_eq : ∀ ε : ℝ,
            G (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) - G ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) ^ (β : ℂ)) •
              (base (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) - base (((1 + s : ℝ) : ℂ) * Complex.I)) -
            Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) ^ (β : ℂ)) •
              (base ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) - base (((1 + s : ℝ) : ℂ) * Complex.I)) +
            (Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) ^ (β : ℂ)) -
             Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) ^ (β : ℂ))) •
              base (((1 + s : ℝ) : ℂ) * Complex.I) := fun ε => by
          have hGe : ∀ z, G z = Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * z) ^ (β : ℂ)) • base z := fun z => by
            unfold G subexpContourIntegrand; dsimp only [base]; rw [smul_smul, mul_comm]
          rw [hGe, hGe, smul_sub, smul_sub, sub_smul]
          abel
        simp_rw [hsplit_eq]
        have hzero1 : Tendsto (fun ε : ℝ =>
            Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) ^ (β : ℂ)) •
              (base (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) - base (((1 + s : ℝ) : ℂ) * Complex.I)))
            (𝓝[>] 0) (𝓝 (0 : E)) := by
          have hbd_c : ∀ᶠ ε : ℝ in 𝓝[>] 0,
              ‖Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) ^ (β : ℂ))‖ ≤
                Real.exp ((2 : ℝ) ^ β) * Real.exp ((X n + 2) ^ β) := by
            filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε ⟨hε0, hε4⟩
            rw [sub_eq_add_neg, Complex.exp_add, norm_mul, Complex.norm_exp]
            have hre2 : ((((2 : ℝ) ^ β : ℝ) : ℂ)).re = (2 : ℝ) ^ β := by simp
            rw [hre2]
            refine mul_le_mul_of_nonneg_left ((norm_exp_neg_cpow_le _ β hβ0).trans
              (Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg _) ?_ hβ0.le))) (Real.exp_pos _).le
            have h1 := Complex.norm_le_abs_re_add_abs_im (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)
            calc ‖1 + Complex.I * (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)‖
                ≤ 1 + ‖-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I‖ := by
                  simpa [norm_one, norm_mul, Complex.norm_I] using
                    norm_add_le (1 : ℂ) (Complex.I * (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I))
              _ ≤ 1 + (|(-ε)| + |1 + s|) := by simpa using add_le_add_left h1 1
              _ ≤ X n + 2 := by rw [abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith [hs.2]
          refine squeeze_zero_norm' (a := fun ε : ℝ => (Real.exp ((2 : ℝ) ^ β) * Real.exp ((X n + 2) ^ β)) *
              ‖base (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) - base (((1 + s : ℝ) : ℂ) * Complex.I)‖) ?_ ?_
          · filter_upwards [hbd_c] with ε hε
            rw [norm_smul]; exact mul_le_mul_of_nonneg_right hε (norm_nonneg _)
          · have hsub0 : Tendsto (fun ε : ℝ => ‖base (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) -
                base (((1 + s : ℝ) : ℂ) * Complex.I)‖) (𝓝[>] 0) (𝓝 0) := by
              simpa only [Function.comp_def, sub_self, norm_zero] using
                (hbaseL.sub (tendsto_const_nhds (x := base (((1 + s : ℝ) : ℂ) * Complex.I)))).norm
            simpa using hsub0.const_mul _
        have hzero2 : Tendsto (fun ε : ℝ =>
            Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) ^ (β : ℂ)) •
              (base ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) - base (((1 + s : ℝ) : ℂ) * Complex.I)))
            (𝓝[>] 0) (𝓝 (0 : E)) := by
          have hbd_c : ∀ᶠ ε : ℝ in 𝓝[>] 0,
              ‖Complex.exp ((((2 : ℝ) ^ β : ℝ) : ℂ) - (1 + Complex.I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)) ^ (β : ℂ))‖ ≤
                Real.exp ((2 : ℝ) ^ β) * Real.exp ((X n + 2) ^ β) := by
            filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε ⟨hε0, hε4⟩
            rw [sub_eq_add_neg, Complex.exp_add, norm_mul, Complex.norm_exp]
            have hre2 : ((((2 : ℝ) ^ β : ℝ) : ℂ)).re = (2 : ℝ) ^ β := by simp
            rw [hre2]
            refine mul_le_mul_of_nonneg_left ((norm_exp_neg_cpow_le _ β hβ0).trans
              (Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg _) ?_ hβ0.le))) (Real.exp_pos _).le
            have h1 := Complex.norm_le_abs_re_add_abs_im ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)
            calc ‖1 + Complex.I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I)‖
                ≤ 1 + ‖(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I‖ := by
                  simpa [norm_one, norm_mul, Complex.norm_I] using
                    norm_add_le (1 : ℂ) (Complex.I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I))
              _ ≤ 1 + (|ε| + |1 + s|) := by simpa using add_le_add_left h1 1
              _ ≤ X n + 2 := by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith [hs.2]
          refine squeeze_zero_norm' (a := fun ε : ℝ => (Real.exp ((2 : ℝ) ^ β) * Real.exp ((X n + 2) ^ β)) *
              ‖base ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) - base (((1 + s : ℝ) : ℂ) * Complex.I)‖) ?_ ?_
          · filter_upwards [hbd_c] with ε hε
            rw [norm_smul]; exact mul_le_mul_of_nonneg_right hε (norm_nonneg _)
          · have hsub0 : Tendsto (fun ε : ℝ => ‖base ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) -
                base (((1 + s : ℝ) : ℂ) * Complex.I)‖) (𝓝[>] 0) (𝓝 0) := by
              simpa only [Function.comp_def, sub_self, norm_zero] using
                (hbaseR.sub (tendsto_const_nhds (x := base (((1 + s : ℝ) : ℂ) * Complex.I)))).norm
            simpa using hsub0.const_mul _
        have h3 := hjump.smul_const (base (((1 + s : ℝ) : ℂ) * Complex.I))
        have htot := (hzero1.sub hzero2).add h3
        simp only [sub_zero, zero_add] at htot
        have hlim_eq :
            ((2 * Complex.I) * (((Real.exp ((2 : ℝ) ^ β - s ^ β * Real.cos (Real.pi * β)) *
              Real.sin (s ^ β * Real.sin (Real.pi * β)) : ℝ) : ℂ))) •
              base (((1 + s : ℝ) : ℂ) * Complex.I) =
            ((2 * (Real.pi : ℂ)) * (((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ)) •
              subexpBranchIntegrand β a U s := by
          dsimp only [base, subexpBranchIntegrand]
          rw [smul_smul, smul_smul]
          congr 1
          have hzI_eq : ((1 + s : ℝ) : ℂ) * Complex.I + Complex.I = ((s + 2 : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          have hexp_eq : -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (((1 + s : ℝ) : ℂ) * Complex.I) =
              ((2 * Real.pi * a * (1 + s) : ℝ) : ℂ) := by
            push_cast; calc _ = -2 * (Real.pi : ℂ) * (a : ℂ) * (1 + (s : ℂ)) * (Complex.I * Complex.I) := by ring
              _ = 2 * (Real.pi : ℂ) * (a : ℂ) * (1 + (s : ℂ)) := by rw [Complex.I_mul_I]; ring
          rw [hzI_eq, hexp_eq, ← Complex.ofReal_exp]
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hs2 : ((s + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          have hlat_ne : ((Real.exp (2 * Real.pi * a * (1 + s)) - 1 : ℝ) : ℂ) ≠ 0 := by
            have : 1 < Real.exp (2 * Real.pi * a * (1 + s)) :=
              Real.one_lt_exp_iff.mpr (by positivity)
            exact Complex.ofReal_ne_zero.mpr (by linarith)
          have hexp_split : Real.exp ((2 : ℝ) ^ β - s ^ β * Real.cos (Real.pi * β)) =
              Real.exp ((2 : ℝ) ^ β) * Real.exp (-s ^ β * Real.cos (Real.pi * β)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split]
          push_cast at hs2 hlat_ne ⊢
          field_simp [hpi, Complex.I_ne_zero, hs2, hlat_ne]
        rwa [hlim_eq] at htot
    have hcomb := hsmall_lim.add hmain_lim
    rw [zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε ⟨hε0, hε4⟩
    have hshift : (∫ s in (0 : ℝ)..(X n - 1),
        (G (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I) - G ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * Complex.I))) =
        ∫ y in (1 : ℝ)..(X n),
          (G (-(ε : ℂ) + (y : ℂ) * Complex.I) - G ((ε : ℂ) + (y : ℂ) * Complex.I)) := by
      have h1 := intervalIntegral.integral_comp_add_left
        (fun y : ℝ => G (-(ε : ℂ) + (y : ℂ) * Complex.I) - G ((ε : ℂ) + (y : ℂ) * Complex.I))
        (d := (1 : ℝ)) (a := (0 : ℝ)) (b := X n - 1)
      simpa only [add_zero, add_sub_cancel] using h1
    rw [hshift, ← smul_add]
    congr 1
    have hcont_slit : ContinuousOn (fun y : ℝ =>
        G (-(ε : ℂ) + (y : ℂ) * Complex.I) - G ((ε : ℂ) + (y : ℂ) * Complex.I)) (Icc (1 - ε) (X n)) := by
      have hside : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
          ContinuousOn (fun y : ℝ => G (((sgn * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (Icc (1 - ε) (X n)) := by
        intro sgn hsgn y hy
        have hne : h (((sgn * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
          intro h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · have := congrArg Complex.im h1; simp at this; linarith [hy.1]
          · obtain ⟨k, hk⟩ := (integerLatticeExponential_eq_zero_iff ha_pos _).mp h2
            have := congrArg Complex.im hk; simp at this; linarith [hy.1]
        have hslit : 1 + Complex.I * (((sgn * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane := by
          refine Or.inr ?_
          have him : (1 + Complex.I * (((sgn * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)).im = sgn * ε := by simp
          rw [him]; rcases hsgn with rfl | rfl <;> linarith
        have hd : DifferentiableAt ℂ (fun z => (h z)⁻¹ • F z) (((sgn * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
          ((hh_diff _).inv hne).smul (hF_diff_slit _ hslit)
        have hcomp : ContinuousAt (fun t : ℝ => G (((sgn * ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)) y := by
          have : (fun t : ℝ => G (((sgn * ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
              (fun z => (h z)⁻¹ • F z) ∘ (fun t : ℝ => ((sgn * ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
            funext t; exact hG_eq _
          rw [this]
          have hg : ContinuousAt (fun t : ℝ => ((sgn * ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) y := by fun_prop
          exact ContinuousAt.comp (f := fun t : ℝ => ((sgn * ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) hd.continuousAt hg
        exact hcomp.continuousWithinAt
      have hcL : ContinuousOn (fun y : ℝ => G (-(ε : ℂ) + (y : ℂ) * Complex.I)) (Icc (1 - ε) (X n)) := by
        simpa only [neg_one_mul, Complex.ofReal_neg] using hside (-1) (Or.inr rfl)
      have hcR : ContinuousOn (fun y : ℝ => G ((ε : ℂ) + (y : ℂ) * Complex.I)) (Icc (1 - ε) (X n)) := by
        simpa only [one_mul] using hside 1 (Or.inl rfl)
      exact hcL.sub hcR
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hcont_slit.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
      ((hcont_slit.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith))
  -- Combine all limits as ε → 0⁺!
  have hRHS_lim : Tendsto (fun ε : ℝ =>
      (∫ x in (-X n)..(X n), G ((x : ℂ) - (X n : ℂ) * Complex.I)) -
      (∫ x in (-X n)..(-ε), G ((x : ℂ) + (X n : ℂ) * Complex.I)) -
      (∫ x in ε..(X n), G ((x : ℂ) + (X n : ℂ) * Complex.I)) +
      Complex.I • (∫ y in (-X n)..(X n), G ((X n : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y in (-X n)..(X n), G (-(X n : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ x in (-ε)..ε, G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) +
      Complex.I • (∫ y in (1 - ε)..(X n),
        (G (-(ε : ℂ) + (y : ℂ) * Complex.I) - G ((ε : ℂ) + (y : ℂ) * Complex.I))))
      (𝓝[>] 0)
      (𝓝 ((∫ x in (-X n)..(X n), G ((x : ℂ) - (X n : ℂ) * Complex.I)) -
      (∫ x in (-X n)..(0 : ℝ), G ((x : ℂ) + (X n : ℂ) * Complex.I)) -
      (∫ x in (0 : ℝ)..(X n), G ((x : ℂ) + (X n : ℂ) * Complex.I)) +
      Complex.I • (∫ y in (-X n)..(X n), G ((X n : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y in (-X n)..(X n), G (-(X n : ℂ) + (y : ℂ) * Complex.I)) +
      (2 * (Real.pi : ℂ) * Complex.I) •
        ((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
          ∫ s in (0 : ℝ)..(X n - 1), subexpBranchIntegrand β a U s))) := by
    simpa only [sub_zero] using
      ((((((tendsto_const_nhds (x := ∫ x in (-X n)..(X n), G ((x : ℂ) - (X n : ℂ) * Complex.I))).sub
        htop_left_lim).sub htop_right_lim).add
        (tendsto_const_nhds (x := Complex.I • ∫ y in (-X n)..(X n), G ((X n : ℂ) + (y : ℂ) * Complex.I)))).sub
        (tendsto_const_nhds (x := Complex.I • ∫ y in (-X n)..(X n), G (-(X n : ℂ) + (y : ℂ) * Complex.I)))).sub
        hcap_lim).add hslit_lim
  have hconst_ev : (fun _ : ℝ =>
      (2 * (Real.pi : ℂ) * Complex.I) •
        (U (-Complex.I) - ∑ k ∈ Finset.Icc (-(n : ℤ)) n, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ))) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ =>
        (∫ x in (-X n)..(X n), G ((x : ℂ) - (X n : ℂ) * Complex.I)) -
        (∫ x in (-X n)..(-ε), G ((x : ℂ) + (X n : ℂ) * Complex.I)) -
        (∫ x in ε..(X n), G ((x : ℂ) + (X n : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (-X n)..(X n), G ((X n : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (-X n)..(X n), G (-(X n : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ x in (-ε)..ε, G ((x : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (1 - ε)..(X n),
          (G (-(ε : ℂ) + (y : ℂ) * Complex.I) - G ((ε : ℂ) + (y : ℂ) * Complex.I)))) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε ⟨hε0, hε4⟩
    exact h3rect ε hε0 hε4
  exact tendsto_nhds_unique tendsto_const_nhds (hRHS_lim.congr' hconst_ev.symm)

private lemma subexp_C4_bot_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β a ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 1 ≤ a)
    (U : ℂ → E) (hU : ∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ)) :
    let X : ℕ → ℝ := fun n => ((n : ℝ) + 1 / 2) / a
    Tendsto (fun n : ℕ =>
      ∫ x in (-X n)..(X n), subexpContourIntegrand β a U ((x : ℂ) - (X n : ℂ) * Complex.I))
      atTop (𝓝 (0 : E)) := by
  intro X
  have ha_pos : 0 < a := by linarith
  have hX_tendsto : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const ha_pos
  set d : ℝ := Real.cos (Real.pi * β / 2)
  have hd_pos : 0 < d := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  refine squeeze_zero_norm' (a := fun n =>
      (4 * Real.exp ((2 : ℝ) ^ β) / (1 - Real.exp (-2 * Real.pi * a))) * Real.exp (-d * (X n) ^ β)) ?_ ?_
  · filter_upwards [hX_tendsto.eventually_gt_atTop (2 : ℝ)] with n hXn
    have hpt : ∀ x ∈ Set.uIoc (-X n) (X n),
        ‖subexpContourIntegrand β a U ((x : ℂ) - (X n : ℂ) * Complex.I)‖ ≤
          (2 * Real.exp ((2 : ℝ) ^ β) / ((1 - Real.exp (-2 * Real.pi * a)) * X n)) *
            Real.exp (-d * (X n) ^ β) := by
      intro x _
      set z : ℂ := (x : ℂ) - (X n : ℂ) * Complex.I
      unfold subexpContourIntegrand
      rw [norm_smul, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_exp_sub_cpow]
      have h1_sub : |Real.exp (-2 * Real.pi * a) - 1| ≤ 1 := by
        have hlt : Real.exp (-2 * Real.pi * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
        rw [abs_of_neg (by linarith)]; linarith [Real.exp_pos (-2 * Real.pi * a)]
      have hzI : X n / 2 ≤ ‖z + Complex.I‖ := by
        have him : (z + Complex.I).im = 1 - X n := by simp [z]; ring
        calc X n / 2 ≤ X n - 1 := by linarith
          _ = |(z + Complex.I).im| := by rw [him, abs_of_neg (by linarith)]; ring
          _ ≤ ‖z + Complex.I‖ := Complex.abs_im_le_norm _
      have hlat : 1 - Real.exp (-2 * Real.pi * a) ≤
          ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ := by
        have hre : (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z).re = -2 * Real.pi * a * X n := by
          simp [z]
        have hn : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)‖ =
            Real.exp (-2 * Real.pi * a * X n) := by rw [Complex.norm_exp, hre]
        have hrev := norm_sub_norm_le (1 : ℂ) (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z))
        rw [norm_sub_rev, norm_one, hn] at hrev
        have hle : Real.exp (-2 * Real.pi * a * X n) ≤ Real.exp (-2 * Real.pi * a) := by
          apply Real.exp_le_exp.mpr
          have h2pi : 0 < 2 * Real.pi * a := by positivity
          nlinarith
        linarith
      have hlat_pos : 0 < 1 - Real.exp (-2 * Real.pi * a) := by
        have : Real.exp (-2 * Real.pi * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
        linarith
      have hUz : ‖U z‖ ≤ 1 := by
        have h1 := hU z; have him : z.im = -X n := by simp [z]
        rw [him, max_eq_right (by linarith), zero_mul, Real.exp_zero] at h1; exact h1
      have hcpow_re : d * (X n) ^ β ≤ ((1 + Complex.I * z) ^ (β : ℂ)).re := by
        set w : ℂ := 1 + Complex.I * z
        have hw_re : w.re = 1 + X n := by simp [w, z]
        have hw_ne : w ≠ 0 := fun h0 => by
          have := congrArg Complex.re h0; rw [hw_re, Complex.zero_re] at this; linarith
        rw [cpow_real_re w hw_ne β]
        have harg_abs : |w.arg| ≤ Real.pi / 2 :=
          (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith : 0 < w.re))).le
        have hcos_ge : d ≤ Real.cos (β * w.arg) := by
          rw [← Real.cos_abs (β * w.arg)]
          have habs : |β * w.arg| ≤ Real.pi * β / 2 := by rw [abs_mul, abs_of_pos hβ0]; nlinarith
          exact Real.antitoneOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
            ⟨by positivity, by nlinarith [Real.pi_pos]⟩ habs
        have hw_norm : X n ≤ ‖w‖ := by
          calc X n ≤ w.re := by linarith
            _ ≤ |w.re| := le_abs_self _
            _ ≤ ‖w‖ := Complex.abs_re_le_norm w
        have hrpow : (X n) ^ β ≤ ‖w‖ ^ β := Real.rpow_le_rpow (by linarith) hw_norm hβ0.le
        calc d * (X n) ^ β ≤ d * ‖w‖ ^ β := mul_le_mul_of_nonneg_left hrpow hd_pos.le
          _ ≤ Real.cos (β * w.arg) * ‖w‖ ^ β := mul_le_mul_of_nonneg_right hcos_ge (Real.rpow_nonneg (norm_nonneg w) β)
          _ = ‖w‖ ^ β * Real.cos (β * w.arg) := mul_comm _ _
      have hexp_le : ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖ ≤ Real.exp (-d * (X n) ^ β) := by
        rw [Complex.norm_exp, Complex.neg_re]; apply Real.exp_le_exp.mpr; linarith
      have hfrac : |Real.exp (-2 * Real.pi * a) - 1| /
          (‖z + Complex.I‖ * ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) ≤
          1 / ((X n / 2) * (1 - Real.exp (-2 * Real.pi * a))) :=
        div_le_div₀ zero_le_one h1_sub (by positivity) (mul_le_mul hzI hlat hlat_pos.le (norm_nonneg _))
      calc _ ≤ (1 / ((X n / 2) * (1 - Real.exp (-2 * Real.pi * a)))) *
            (Real.exp ((2 : ℝ) ^ β) * Real.exp (-d * (X n) ^ β)) * 1 :=
          mul_le_mul (mul_le_mul hfrac (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le)
            (by positivity) (by positivity)) hUz (norm_nonneg _) (by positivity)
        _ = (2 * Real.exp ((2 : ℝ) ^ β) / ((1 - Real.exp (-2 * Real.pi * a)) * X n)) *
            Real.exp (-d * (X n) ^ β) := by field_simp [(by linarith : X n ≠ 0), hlat_pos.ne']
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |X n - (-X n)| = 2 * X n := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hint
    have hsimp : (2 * Real.exp ((2 : ℝ) ^ β) / ((1 - Real.exp (-2 * Real.pi * a)) * X n)) *
        Real.exp (-d * (X n) ^ β) * (2 * X n) =
        (4 * Real.exp ((2 : ℝ) ^ β) / (1 - Real.exp (-2 * Real.pi * a))) * Real.exp (-d * (X n) ^ β) := by
      field_simp [(by linarith : X n ≠ 0)]; norm_num
    linarith
  · have harg : Tendsto (fun n : ℕ => -d * (X n) ^ β) atTop atBot := by
      have h1 := (tendsto_rpow_atTop hβ0).comp hX_tendsto
      exact (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hd_pos)).congr fun _ => (neg_mul _ _).symm
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul _

private lemma subexp_C4_top_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β a ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 1 ≤ a) (hb : 1 ≤ 2 * Real.pi * a - ρ)
    (U : ℂ → E) (hU : ∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ))
    (lo hi : ℕ → ℝ)
    (hbounds : ∀ (n : ℕ), 2 < ((n : ℝ) + 1 / 2) / a →
      lo n ≤ hi n ∧ -(((n : ℝ) + 1 / 2) / a) ≤ lo n ∧ hi n ≤ ((n : ℝ) + 1 / 2) / a) :
    let X : ℕ → ℝ := fun n => ((n : ℝ) + 1 / 2) / a
    Tendsto (fun n : ℕ =>
      ∫ x in (lo n)..(hi n), subexpContourIntegrand β a U ((x : ℂ) + (X n : ℂ) * Complex.I))
      atTop (𝓝 (0 : E)) := by
  intro X
  change ∀ n, 2 < X n → lo n ≤ hi n ∧ -X n ≤ lo n ∧ hi n ≤ X n at hbounds
  have ha_pos : 0 < a := by linarith
  set b : ℝ := 2 * Real.pi * a - ρ
  have hX_tendsto : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const ha_pos
  let K_top : ℝ := (1 / 4 : ℝ) ^ (-(β / (1 - β)))
  refine squeeze_zero_norm' (a := fun n =>
      (2 * Real.exp ((2 : ℝ) ^ β + K_top + 1 / 4) / (1 - Real.exp (-1))) * Real.exp (-(1 / 2 : ℝ) * X n)) ?_ ?_
  · filter_upwards [hX_tendsto.eventually_gt_atTop (2 : ℝ)] with n hXn
    have hb_n := hbounds n hXn
    have hpt : ∀ x ∈ Set.uIoc (lo n) (hi n),
        ‖subexpContourIntegrand β a U ((x : ℂ) + (X n : ℂ) * Complex.I)‖ ≤
          (Real.exp ((2 : ℝ) ^ β + K_top + 1 / 4) / ((1 - Real.exp (-1)) * X n)) *
            Real.exp (-(1 / 2 : ℝ) * X n) := by
      intro x hx
      rw [Set.uIoc_of_le hb_n.1] at hx
      set z : ℂ := (x : ℂ) + (X n : ℂ) * Complex.I
      unfold subexpContourIntegrand
      rw [norm_smul, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_exp_sub_cpow]
      have h1_sub : |Real.exp (-2 * Real.pi * a) - 1| ≤ 1 := by
        have hlt : Real.exp (-2 * Real.pi * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
        rw [abs_of_neg (by linarith)]; linarith [Real.exp_pos (-2 * Real.pi * a)]
      have hzI : X n ≤ ‖z + Complex.I‖ := by
        have him : (z + Complex.I).im = X n + 1 := by simp [z]
        calc X n ≤ |(z + Complex.I).im| := by rw [him, abs_of_pos (by linarith)]; linarith
          _ ≤ ‖z + Complex.I‖ := Complex.abs_im_le_norm _
      have hlat : (1 - Real.exp (-1)) * Real.exp (2 * Real.pi * a * X n) ≤
          ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ := by
        have hre : (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z).re = 2 * Real.pi * a * X n := by
          simp [z]
        have hn : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)‖ =
            Real.exp (2 * Real.pi * a * X n) := by rw [Complex.norm_exp, hre]
        have hrev := norm_sub_norm_le (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z)) (1 : ℂ)
        rw [norm_one, hn] at hrev
        have hinv : Real.exp (-(2 * Real.pi * a * X n)) ≤ Real.exp (-1) := by
          apply Real.exp_le_exp.mpr
          have h2pi : 1 ≤ 2 * Real.pi * a := by nlinarith [Real.pi_gt_three]
          nlinarith
        have hprod : Real.exp (-(2 * Real.pi * a * X n)) * Real.exp (2 * Real.pi * a * X n) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith [Real.exp_pos (2 * Real.pi * a * X n)]
      have h1e : 0 < 1 - Real.exp (-1 : ℝ) := by
        have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
      have hw_le : ‖1 + Complex.I * z‖ ≤ 2 * X n + 1 := by
        have h1 : ‖z‖ ≤ |x| + |X n| := by
          simpa only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
            mul_one, zero_add] using Complex.norm_le_abs_re_add_abs_im z
        have hre : |x| ≤ X n := abs_le.mpr ⟨by linarith [hx.1, hb_n.2.1], by linarith [hx.2, hb_n.2.2]⟩
        calc ‖1 + Complex.I * z‖ ≤ 1 + ‖z‖ := by
              simpa [norm_one, norm_mul, Complex.norm_I] using norm_add_le (1 : ℂ) (Complex.I * z)
          _ ≤ 1 + (|x| + |X n|) := by linarith [h1]
          _ ≤ 2 * X n + 1 := by rw [abs_of_pos (by linarith : 0 < X n)]; linarith
      have hexp_cpow : ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖ ≤
          Real.exp ((1 / 4 : ℝ) * (2 * X n + 1) + K_top) :=
        (norm_exp_neg_cpow_le _ β hβ0).trans
          (Real.exp_le_exp.mpr ((Real.rpow_le_rpow (norm_nonneg _) hw_le hβ0.le).trans
            (rpow_le_linear_add_const hβ0 hβ1 (by norm_num) (by linarith))))
      have hUz : ‖U z‖ ≤ Real.exp (X n * ρ) := by
        have h1 := hU z; have him : z.im = X n := by simp [z]
        rw [him, max_eq_left (by linarith)] at h1; exact h1
      have hfrac : |Real.exp (-2 * Real.pi * a) - 1| /
          (‖z + Complex.I‖ * ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖) ≤
          1 / (X n * ((1 - Real.exp (-1)) * Real.exp (2 * Real.pi * a * X n))) :=
        div_le_div₀ zero_le_one h1_sub (by positivity) (mul_le_mul hzI hlat (by positivity) (norm_nonneg _))
      calc _ ≤ (1 / (X n * ((1 - Real.exp (-1)) * Real.exp (2 * Real.pi * a * X n)))) *
            (Real.exp ((2 : ℝ) ^ β) * Real.exp ((1 / 4 : ℝ) * (2 * X n + 1) + K_top)) *
            Real.exp (X n * ρ) :=
          mul_le_mul (mul_le_mul hfrac (mul_le_mul_of_nonneg_left hexp_cpow (Real.exp_pos _).le)
            (by positivity) (by positivity)) hUz (norm_nonneg _) (by positivity)
        _ = (1 / ((1 - Real.exp (-1)) * X n)) *
            Real.exp ((2 : ℝ) ^ β + ((1 / 4 : ℝ) * (2 * X n + 1) + K_top) + X n * ρ - 2 * Real.pi * a * X n) := by
            rw [mul_assoc (1 / _), ← Real.exp_add, ← Real.exp_add, Real.exp_sub]
            field_simp [h1e.ne', (by linarith : X n ≠ 0), (Real.exp_pos (2 * Real.pi * a * X n)).ne']
        _ ≤ (1 / ((1 - Real.exp (-1)) * X n)) *
            Real.exp (((2 : ℝ) ^ β + K_top + 1 / 4) + -(1 / 2 : ℝ) * X n) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hbX : (2 : ℝ) ^ β + ((1 / 4 : ℝ) * (2 * X n + 1) + K_top) + X n * ρ - 2 * Real.pi * a * X n =
                ((2 : ℝ) ^ β + K_top + 1 / 4) + (1 / 2 - b) * X n := by dsimp [b]; ring
            rw [hbX]; nlinarith [hb]
        _ = (Real.exp ((2 : ℝ) ^ β + K_top + 1 / 4) / ((1 - Real.exp (-1)) * X n)) *
            Real.exp (-(1 / 2 : ℝ) * X n) := by rw [Real.exp_add]; ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |hi n - lo n| ≤ 2 * X n := by
      rw [abs_of_nonneg (by linarith [hb_n.1])]; linarith [hb_n.2.1, hb_n.2.2]
    have h1e : 0 < 1 - Real.exp (-1 : ℝ) := by
      have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
    calc ‖∫ x in (lo n)..(hi n), subexpContourIntegrand β a U ((x : ℂ) + (X n : ℂ) * Complex.I)‖
        ≤ (Real.exp ((2 : ℝ) ^ β + K_top + 1 / 4) / ((1 - Real.exp (-1)) * X n)) *
            Real.exp (-(1 / 2 : ℝ) * X n) * |hi n - lo n| := hint
      _ ≤ (Real.exp ((2 : ℝ) ^ β + K_top + 1 / 4) / ((1 - Real.exp (-1)) * X n)) *
            Real.exp (-(1 / 2 : ℝ) * X n) * (2 * X n) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = (2 * Real.exp ((2 : ℝ) ^ β + K_top + 1 / 4) / (1 - Real.exp (-1))) *
            Real.exp (-(1 / 2 : ℝ) * X n) := by field_simp [(by linarith : X n ≠ 0)]
  · have harg : Tendsto (fun n : ℕ => -(1 / 2 : ℝ) * X n) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (hX_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr
        fun _ => (neg_mul _ _).symm
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul _

private lemma subexp_C4_vert_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β a ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 1 ≤ a) (hb : 1 ≤ 2 * Real.pi * a - ρ)
    (U : ℂ → E) (hU : ∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ))
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let X : ℕ → ℝ := fun n => ((n : ℝ) + 1 / 2) / a
    Tendsto (fun n : ℕ =>
      Complex.I • ∫ y in (-X n)..(X n), subexpContourIntegrand β a U (((sgn * X n : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (0 : E)) := by
  intro X
  have ha_pos : 0 < a := by linarith
  set b : ℝ := 2 * Real.pi * a - ρ
  have hX_tendsto : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const ha_pos
  -- Choose angle α > 0 with β * (π / 2 + α) < π / 2 and α < π / 4
  let α : ℝ := min (Real.pi / 6) (Real.pi * (1 - β) / (4 * β))
  have hα_pos : 0 < α := lt_min (by positivity) (div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity))
  have hα_lt : α < Real.pi / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hβα_lt : β * (Real.pi / 2 + α) < Real.pi / 2 := by
    have h1 : α ≤ Real.pi * (1 - β) / (4 * β) := min_le_right _ _
    have h2 : β * α ≤ Real.pi * (1 - β) / 4 := by
      have := mul_le_mul_of_nonneg_left h1 hβ0.le
      rwa [show β * (Real.pi * (1 - β) / (4 * β)) = Real.pi * (1 - β) / 4 by field_simp [hβ0.ne']] at this
    nlinarith [Real.pi_pos]
  let c_ang : ℝ := Real.cos (β * (Real.pi / 2 + α))
  have hc_ang_pos : 0 < c_ang :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hβα_lt⟩
  let t₀ : ℝ := Real.tan α
  have ht₀_pos : 0 < t₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos (by linarith [Real.pi_pos])
  have ht₀_lt1 : t₀ < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα_lt
  -- For y ≤ t₀ * X n, Re(1 + i z) = 1 - y ≥ -t₀ * X n + 1 ≥ -t₀ * X n, while |Im(1 + i z)| = X n,
  -- so |arg(1 + i z)| ≤ π/2 + α, giving Re((1+iz)^β) ≥ c_ang * X_n^β!
  -- For y ≥ t₀ * X n, e^{ρ y} / (e^{2πa y} + 1) ≤ e^{-b t₀ X n}, dominating exp((2 X n + 1)^β)!
  let c_sub : ℝ := min (t₀ / 4) (1 / 4)
  have hc_sub_pos : 0 < c_sub := lt_min (by positivity) (by norm_num)
  let K_v : ℝ := c_sub ^ (-(β / (1 - β)))
  let dom : ℕ → ℝ := fun n =>
    (2 * Real.exp ((2 : ℝ) ^ β)) * Real.exp (-c_ang * (X n) ^ β) +
    (2 * Real.exp ((2 : ℝ) ^ β + K_v + c_sub)) * Real.exp (-(t₀ / 2) * X n)
  refine squeeze_zero_norm' (a := dom) ?_ ?_
  · filter_upwards [hX_tendsto.eventually_gt_atTop (2 : ℝ)] with n hXn
    rw [norm_smul, Complex.norm_I, one_mul]
    have hpt_all : ∀ y ∈ Set.uIoc (-X n) (X n),
        ‖subexpContourIntegrand β a U (((sgn * X n : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (Real.exp ((2 : ℝ) ^ β) / X n) * Real.exp (-c_ang * (X n) ^ β) +
          (Real.exp ((2 : ℝ) ^ β + K_v + c_sub) / X n) * Real.exp (-(t₀ / 2) * X n) := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      set z : ℂ := ((sgn * X n : ℝ) : ℂ) + (y : ℂ) * Complex.I
      unfold subexpContourIntegrand
      rw [norm_smul, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_exp_sub_cpow]
      have h1_sub : |Real.exp (-2 * Real.pi * a) - 1| ≤ 1 := by
        have hlt : Real.exp (-2 * Real.pi * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
        rw [abs_of_neg (by linarith)]; linarith [Real.exp_pos (-2 * Real.pi * a)]
      have hzI : X n ≤ ‖z + Complex.I‖ := by
        have hre : |(z + Complex.I).re| = X n := by
          simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
          rcases hsgn with rfl | rfl <;> simp [abs_of_pos (by linarith : 0 < X n)]
        rw [← hre]; exact Complex.abs_re_le_norm _
      -- At Re z = ±(n+1/2)/a, |e^{-2πiaz} - 1| = e^{2πay} + 1 ≥ max 1 (e^{2πay})!
      have hlat_eq : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z) - 1‖ =
          Real.exp (2 * Real.pi * a * y) + 1 := by
        have harg : -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * z =
            ((2 * Real.pi * a * y : ℝ) : ℂ) + (-(sgn * (2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I := by
          have hXeq : (a : ℂ) * (X n : ℂ) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) := by
            exact_mod_cast (mul_div_cancel₀ ((n : ℝ) + 1 / 2) ha_pos.ne')
          dsimp only [z]
          push_cast
          calc -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((sgn : ℂ) * (X n : ℂ) + (y : ℂ) * Complex.I)
              = -(2 * (Real.pi : ℂ) * (a : ℂ) * (y : ℂ) * (Complex.I * Complex.I)) -
                2 * (Real.pi : ℂ) * (sgn : ℂ) * ((a : ℂ) * (X n : ℂ)) * Complex.I := by ring
            _ = 2 * (Real.pi : ℂ) * (a : ℂ) * (y : ℂ) -
                2 * (Real.pi : ℂ) * (sgn : ℂ) * (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I := by
                rw [Complex.I_mul_I, hXeq]; ring
            _ = _ := by push_cast; ring
        rw [harg, Complex.exp_add]
        have hneg1 : Complex.exp ((-(sgn * (2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          have hodd : Real.cos ((2 * (n : ℝ) + 1) * Real.pi) = -1 ∧
              Real.sin ((2 * (n : ℝ) + 1) * Real.pi) = 0 := by
            rw [show (2 * (n : ℝ) + 1) * Real.pi = ((2 * n : ℕ) : ℝ) * Real.pi + Real.pi by
                push_cast; ring,
              Real.cos_add_pi, Real.sin_add_pi, Real.sin_nat_mul_pi]
            have hcos2 : Real.cos (((2 * n : ℕ) : ℝ) * Real.pi) = 1 := by
              rw [show ((2 * n : ℕ) : ℝ) * Real.pi = (n : ℕ) * (2 * Real.pi) by push_cast; ring,
                Real.cos_nat_mul_two_pi]
            rw [hcos2]; norm_num
          have hcs : Real.cos (-(sgn * (2 * (n : ℝ) + 1) * Real.pi)) = -1 ∧
              Real.sin (-(sgn * (2 * (n : ℝ) + 1) * Real.pi)) = 0 := by
            rw [Real.cos_neg, Real.sin_neg]
            rcases hsgn with rfl | rfl
            · simpa using hodd
            · rw [show (-1 : ℝ) * (2 * (n : ℝ) + 1) * Real.pi = -((2 * (n : ℝ) + 1) * Real.pi) by ring,
                Real.cos_neg, Real.sin_neg, hodd.1, hodd.2]
              norm_num
          rw [hcs.1, hcs.2]; simp
        rw [hneg1, mul_neg_one, ← Complex.ofReal_exp]
        have hsub : -((Real.exp (2 * Real.pi * a * y) : ℝ) : ℂ) - 1 =
            -((Real.exp (2 * Real.pi * a * y) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [hlat_eq]
      by_cases hy_low : y ≤ t₀ * X n
      · -- Case 1: y ≤ t₀ * X n ⇒ exponential decay from (1 + i z)^β, and ‖U z‖ / (e^{2πay} + 1) ≤ 1
        have hU_lat : ‖U z‖ / (Real.exp (2 * Real.pi * a * y) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have h1 := hU z; have him : z.im = y := by simp [z]
          rw [him] at h1
          refine h1.trans ?_
          rcases le_or_gt 0 y with hy0 | hy0
          · rw [max_eq_left hy0]
            have hρ_le : y * ρ ≤ 2 * Real.pi * a * y := by nlinarith [hb]
            linarith [Real.exp_le_exp.mpr hρ_le]
          · rw [max_eq_right hy0.le, zero_mul, Real.exp_zero]
            linarith [Real.exp_pos (2 * Real.pi * a * y)]
        have hcpow_re : c_ang * (X n) ^ β ≤ ((1 + Complex.I * z) ^ (β : ℂ)).re := by
          set w : ℂ := 1 + Complex.I * z
          have hw_re : w.re = 1 - y := by simp [w, z]; ring
          have hw_im : w.im = sgn * X n := by simp [w, z]
          have hw_abs_im : |w.im| = X n := by
            rw [hw_im]; rcases hsgn with rfl | rfl <;> simp [abs_of_pos (by linarith : 0 < X n)]
          have hw_ne : w ≠ 0 := fun h0 => by
            have := congrArg Complex.im h0; rw [hw_im, Complex.zero_im] at this
            rcases hsgn with rfl | rfl <;> linarith
          rw [cpow_real_re w hw_ne β]
          have harg_le : |w.arg| ≤ Real.pi / 2 + α := by
            by_cases hre_pos : 0 ≤ w.re
            · have h1 := Complex.abs_arg_le_pi_div_two_iff.mpr hre_pos
              linarith
            · push Not at hre_pos
              -- w.re < 0, so -w.re = y - 1 < y ≤ t₀ * X n = tan α * |w.im|
              -- Hence cos(|w.arg|) = w.re / ‖w‖ ≥ -sin α = cos(π/2 + α)!!
              have hcos_arg : Real.cos (Real.pi / 2 + α) ≤ Real.cos |w.arg| := by
                rw [Real.cos_abs, Complex.cos_arg hw_ne,
                  show Real.cos (Real.pi / 2 + α) = -Real.sin α by
                    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring]
                have hneg_re : -w.re ≤ t₀ * X n := by linarith
                have hcos_pos : 0 < Real.cos α :=
                  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                have hsin_eq : Real.sin α = t₀ * Real.cos α := by
                  dsimp only [t₀]; rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
                have hbd : -w.re ≤ Real.sin α * ‖w‖ := by
                  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + (X n) ^ 2 := by
                    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw_im]
                    rcases hsgn with rfl | rfl <;> ring
                  have h1 : (-w.re) ^ 2 ≤ Real.sin α ^ 2 * ‖w‖ ^ 2 := by
                    rw [hnorm_sq]
                    have h2 : (-w.re) ^ 2 ≤ t₀ ^ 2 * (X n) ^ 2 := by
                      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hneg_re 2
                    have hcos2 : 1 - Real.sin α ^ 2 = Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
                    have h3 : Real.cos α ^ 2 * (-w.re) ^ 2 ≤ Real.sin α ^ 2 * (X n) ^ 2 := by
                      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.cos α))
                      have h4 : Real.cos α ^ 2 * t₀ ^ 2 = Real.sin α ^ 2 := by
                        rw [← mul_pow, mul_comm, ← hsin_eq]
                      nlinarith
                    nlinarith [sq_nonneg w.re]
                  have h2 : (-w.re) ^ 2 ≤ (Real.sin α * ‖w‖) ^ 2 := by rw [mul_pow]; exact h1
                  have hsin_nn : 0 ≤ Real.sin α :=
                    Real.sin_nonneg_of_mem_Icc ⟨hα_pos.le, by linarith [Real.pi_pos]⟩
                  have hmul_nn : 0 ≤ Real.sin α * ‖w‖ := mul_nonneg hsin_nn (norm_nonneg w)
                  nlinarith
                rw [le_div_iff₀ (norm_pos_iff.mpr hw_ne)]; linarith
              exact (Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [Real.pi_pos]⟩
                ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩).mp hcos_arg
          have hcos_ge : c_ang ≤ Real.cos (β * w.arg) := by
            rw [← Real.cos_abs (β * w.arg)]
            have habs : |β * w.arg| ≤ β * (Real.pi / 2 + α) := by
              rw [abs_mul, abs_of_pos hβ0]; exact mul_le_mul_of_nonneg_left harg_le hβ0.le
            exact Real.antitoneOn_cos
              ⟨by positivity, habs.trans (hβα_lt.le.trans (by linarith [Real.pi_pos]))⟩
              ⟨by positivity, hβα_lt.le.trans (by linarith [Real.pi_pos])⟩ habs
          have hw_norm : X n ≤ ‖w‖ := by rw [← hw_abs_im]; exact Complex.abs_im_le_norm w
          have hrpow : (X n) ^ β ≤ ‖w‖ ^ β := Real.rpow_le_rpow (by linarith) hw_norm hβ0.le
          calc c_ang * (X n) ^ β ≤ c_ang * ‖w‖ ^ β := mul_le_mul_of_nonneg_left hrpow hc_ang_pos.le
            _ ≤ Real.cos (β * w.arg) * ‖w‖ ^ β := mul_le_mul_of_nonneg_right hcos_ge (Real.rpow_nonneg (norm_nonneg w) β)
            _ = ‖w‖ ^ β * Real.cos (β * w.arg) := mul_comm _ _
        have hexp_le : ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖ ≤ Real.exp (-c_ang * (X n) ^ β) := by
          rw [Complex.norm_exp, Complex.neg_re]; apply Real.exp_le_exp.mpr; linarith
        have hterm1 : |Real.exp (-2 * Real.pi * a) - 1| /
            (‖z + Complex.I‖ * (Real.exp (2 * Real.pi * a * y) + 1)) *
            (Real.exp ((2 : ℝ) ^ β) * ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖) * ‖U z‖ ≤
            (Real.exp ((2 : ℝ) ^ β) / X n) * Real.exp (-c_ang * (X n) ^ β) := by
          calc |Real.exp (-2 * Real.pi * a) - 1| /
                (‖z + Complex.I‖ * (Real.exp (2 * Real.pi * a * y) + 1)) *
                (Real.exp ((2 : ℝ) ^ β) * ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖) * ‖U z‖
              = (|Real.exp (-2 * Real.pi * a) - 1| / ‖z + Complex.I‖) *
                (‖U z‖ / (Real.exp (2 * Real.pi * a * y) + 1)) *
                (Real.exp ((2 : ℝ) ^ β) * ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖) := by
                rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
            _ ≤ (1 / X n) * 1 * (Real.exp ((2 : ℝ) ^ β) * Real.exp (-c_ang * (X n) ^ β)) := by
                have h1 : |Real.exp (-2 * Real.pi * a) - 1| / ‖z + Complex.I‖ ≤ 1 / X n :=
                  div_le_div₀ zero_le_one h1_sub (by linarith) hzI
                exact mul_le_mul (mul_le_mul h1 hU_lat (by positivity) (by positivity))
                  (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le) (by positivity) (by positivity)
            _ = (Real.exp ((2 : ℝ) ^ β) / X n) * Real.exp (-c_ang * (X n) ^ β) := by ring
        linarith [show 0 ≤ (Real.exp ((2 : ℝ) ^ β + K_v + c_sub) / X n) * Real.exp (-(t₀ / 2) * X n) by positivity]
      · -- Case 2: y > t₀ * X n ⇒ exponential decay e^{-b y} dominates exp((2 X n + 1)^β)
        push Not at hy_low
        have hy_pos : 0 < y := lt_trans (mul_pos ht₀_pos (by linarith)) hy_low
        have hw_le : ‖1 + Complex.I * z‖ ≤ 2 * X n + 1 := by
          have h1 := Complex.norm_le_abs_re_add_abs_im z
          have hre : |sgn * X n| = X n := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos (by linarith : 0 < X n)]
          calc ‖1 + Complex.I * z‖ ≤ 1 + ‖z‖ := by
                simpa [norm_one, norm_mul, Complex.norm_I] using norm_add_le (1 : ℂ) (Complex.I * z)
            _ ≤ 1 + (X n + y) := by
                have h2 : ‖z‖ ≤ X n + y := by
                  simpa [z, hre, abs_of_pos hy_pos] using h1
                linarith
            _ ≤ 2 * X n + 1 := by linarith [hy.2]
        have hexp_cpow : ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖ ≤
            Real.exp (c_sub * (2 * X n + 1) + K_v) :=
          (norm_exp_neg_cpow_le _ β hβ0).trans
            (Real.exp_le_exp.mpr ((Real.rpow_le_rpow (norm_nonneg _) hw_le hβ0.le).trans
              (rpow_le_linear_add_const hβ0 hβ1 hc_sub_pos (by linarith))))
        have hU_lat : ‖U z‖ / (Real.exp (2 * Real.pi * a * y) + 1) ≤ Real.exp (-b * y) := by
          have h1 := hU z; have him : z.im = y := by simp [z]
          rw [him, max_eq_left hy_pos.le] at h1
          have hden : Real.exp (2 * Real.pi * a * y) ≤ Real.exp (2 * Real.pi * a * y) + 1 := by linarith
          calc ‖U z‖ / (Real.exp (2 * Real.pi * a * y) + 1)
              ≤ Real.exp (y * ρ) / Real.exp (2 * Real.pi * a * y) :=
                div_le_div₀ (Real.exp_pos _).le h1 (Real.exp_pos _) hden
            _ = Real.exp (-b * y) := by rw [← Real.exp_sub]; congr 1; dsimp [b]; ring
        have hcomb : Real.exp (-b * y) * Real.exp (c_sub * (2 * X n + 1) + K_v) ≤
            Real.exp (K_v + c_sub) * Real.exp (-(t₀ / 2) * X n) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hc_le : 2 * c_sub ≤ t₀ / 2 := by have : c_sub ≤ t₀ / 4 := min_le_left _ _; linarith
          have hby : t₀ * X n ≤ b * y := by nlinarith [hb, hy_low]
          nlinarith
        have hterm2 : |Real.exp (-2 * Real.pi * a) - 1| /
            (‖z + Complex.I‖ * (Real.exp (2 * Real.pi * a * y) + 1)) *
            (Real.exp ((2 : ℝ) ^ β) * ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖) * ‖U z‖ ≤
            (Real.exp ((2 : ℝ) ^ β + K_v + c_sub) / X n) * Real.exp (-(t₀ / 2) * X n) := by
          calc |Real.exp (-2 * Real.pi * a) - 1| /
                (‖z + Complex.I‖ * (Real.exp (2 * Real.pi * a * y) + 1)) *
                (Real.exp ((2 : ℝ) ^ β) * ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖) * ‖U z‖
              = (|Real.exp (-2 * Real.pi * a) - 1| / ‖z + Complex.I‖) * Real.exp ((2 : ℝ) ^ β) *
                ((‖U z‖ / (Real.exp (2 * Real.pi * a * y) + 1)) *
                  ‖Complex.exp (-((1 + Complex.I * z) ^ (β : ℂ)))‖) := by
                rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
            _ ≤ (1 / X n) * Real.exp ((2 : ℝ) ^ β) *
                (Real.exp (-b * y) * Real.exp (c_sub * (2 * X n + 1) + K_v)) := by
                have h1 : |Real.exp (-2 * Real.pi * a) - 1| / ‖z + Complex.I‖ ≤ 1 / X n :=
                  div_le_div₀ zero_le_one h1_sub (by linarith) hzI
                exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
                  (mul_le_mul hU_lat hexp_cpow (norm_nonneg _) (Real.exp_pos _).le)
                  (by positivity) (by positivity)
            _ ≤ (1 / X n) * Real.exp ((2 : ℝ) ^ β) *
                (Real.exp (K_v + c_sub) * Real.exp (-(t₀ / 2) * X n)) :=
                mul_le_mul_of_nonneg_left hcomb (by positivity)
            _ = (Real.exp ((2 : ℝ) ^ β + K_v + c_sub) / X n) * Real.exp (-(t₀ / 2) * X n) := by
                rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
        linarith [show 0 ≤ (Real.exp ((2 : ℝ) ^ β) / X n) * Real.exp (-c_ang * (X n) ^ β) by positivity]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt_all
    have hlen : |X n - (-X n)| = 2 * X n := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hint
    have hsimp : ((Real.exp ((2 : ℝ) ^ β) / X n) * Real.exp (-c_ang * (X n) ^ β) +
        (Real.exp ((2 : ℝ) ^ β + K_v + c_sub) / X n) * Real.exp (-(t₀ / 2) * X n)) * (2 * X n) = dom n := by
      dsimp only [dom]; field_simp [(by linarith : X n ≠ 0)]
    linarith
  · have h1 : Tendsto (fun n : ℕ => (2 * Real.exp ((2 : ℝ) ^ β)) * Real.exp (-c_ang * (X n) ^ β)) atTop (𝓝 0) := by
      have ha1 : Tendsto (fun n : ℕ => -c_ang * (X n) ^ β) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (((tendsto_rpow_atTop hβ0).comp hX_tendsto).const_mul_atTop hc_ang_pos)).congr
          fun _ => (neg_mul _ _).symm
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp ha1).const_mul (2 * Real.exp ((2 : ℝ) ^ β))
    have h2 : Tendsto (fun n : ℕ => (2 * Real.exp ((2 : ℝ) ^ β + K_v + c_sub)) * Real.exp (-(t₀ / 2) * X n)) atTop (𝓝 0) := by
      have ha2 : Tendsto (fun n : ℕ => -(t₀ / 2) * X n) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (hX_tendsto.const_mul_atTop (by positivity : 0 < t₀ / 2))).congr
          fun _ => (neg_mul _ _).symm
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp ha2).const_mul (2 * Real.exp ((2 : ℝ) ^ β + K_v + c_sub))
    simpa only [add_zero] using h1.add h2

/-- **Source Appendix C.2, Eq. (C4) (exact branch-cut identity)**:
For `0 < β < 1`, `a ≥ 1`, `b = 2 π a - ρ ≥ 1`, and holomorphic `U : ℂ → E` satisfying
`‖U z‖ ≤ exp(max z.im 0 * ρ)`:
`U(-i) - ∑_{k ∈ ℤ} w_k^{(β)} • U(k/a) = ((e^{-2πa} - 1) e^{2^β} / π) • ∫ s in Ioi 0, subexpBranchIntegrand β a U s`. -/
theorem subexp_branch_cut_identity_C4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {β a ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 1 ≤ a) (hb : 1 ≤ 2 * Real.pi * a - ρ)
    (U : ℂ → E) (hUanalytic : Differentiable ℂ U)
    (hU : ∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ)) :
    U (-Complex.I) - (∑' k : ℤ, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)) =
      ((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
        ∫ s in Ioi (0 : ℝ), subexpBranchIntegrand β a U s) := by
  have ha_pos : 0 < a := by linarith
  have hUreal : ∀ x : ℝ, ‖U (x : ℂ)‖ ≤ 1 := fun x => by simpa using hU (x : ℂ)
  let X : ℕ → ℝ := fun n => ((n : ℝ) + 1 / 2) / a
  have hX_tendsto : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const ha_pos
  have hwt := (subexp_total_weight_and_tail hβ0 hβ1).2 ha
  have hsum_U : Summable (fun k : ℤ => subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)) :=
    Summable.of_norm_bounded (g := fun k => ‖subexpWeight β a k‖) hwt.1 fun k => by
      rw [norm_smul]; exact (mul_le_mul_of_nonneg_left (hUreal _) (norm_nonneg _)).trans_eq (mul_one _)
  have hLHS_lim : Tendsto (fun n : ℕ =>
      (2 * (Real.pi : ℂ) * Complex.I) •
        (U (-Complex.I) - ∑ k ∈ Finset.Icc (-(n : ℤ)) n, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)))
      atTop
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I) •
        (U (-Complex.I) - ∑' k : ℤ, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)))) :=
    (tendsto_const_nhds.sub (hsum_U.hasSum.comp Finset.tendsto_Icc_neg)).const_smul _
  obtain ⟨_, _, hC5⟩ := subexp_branch_integral_bound_C5 hβ0 hβ1
  have hbranch_int : IntegrableOn (subexpBranchIntegrand β a U) (Ioi (0 : ℝ)) :=
    (hC5 ha hb U hUanalytic.continuous hU).1
  have hbranch_lim : Tendsto (fun n : ℕ =>
      (2 * (Real.pi : ℂ) * Complex.I) •
        ((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
          ∫ s in (0 : ℝ)..(X n - 1), subexpBranchIntegrand β a U s))
      atTop
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I) •
        ((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
          ∫ s in Ioi (0 : ℝ), subexpBranchIntegrand β a U s))) := by
    have hX1 : Tendsto (fun n : ℕ => X n - 1) atTop atTop :=
      hX_tendsto.atTop_add tendsto_const_nhds
    exact ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hbranch_int hX1).const_smul _).const_smul _
  have hbot_zero := subexp_C4_bot_zero hβ0 hβ1 ha U hU
  have htopL := subexp_C4_top_zero hβ0 hβ1 ha hb U hU (fun n => -X n) (fun _ => 0)
    (fun n hXn => ⟨by dsimp [X]; linarith, le_rfl, by linarith⟩)
  have htopR := subexp_C4_top_zero hβ0 hβ1 ha hb U hU (fun _ => 0) (fun n => X n)
    (fun n hXn => ⟨by dsimp [X]; linarith, by linarith, le_rfl⟩)
  have hvertR := subexp_C4_vert_zero hβ0 hβ1 ha hb U hU 1 (Or.inl rfl)
  have hvertL := subexp_C4_vert_zero hβ0 hβ1 ha hb U hU (-1) (Or.inr rfl)
  have hRHS_lim : Tendsto (fun n : ℕ =>
      (∫ x in (-X n)..(X n), subexpContourIntegrand β a U ((x : ℂ) - (X n : ℂ) * Complex.I)) -
      (∫ x in (-X n)..(0 : ℝ), subexpContourIntegrand β a U ((x : ℂ) + (X n : ℂ) * Complex.I)) -
      (∫ x in (0 : ℝ)..(X n), subexpContourIntegrand β a U ((x : ℂ) + (X n : ℂ) * Complex.I)) +
      Complex.I • (∫ y in (-X n)..(X n), subexpContourIntegrand β a U ((X n : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y in (-X n)..(X n), subexpContourIntegrand β a U (-(X n : ℂ) + (y : ℂ) * Complex.I)) +
      (2 * (Real.pi : ℂ) * Complex.I) •
        ((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
          ∫ s in (0 : ℝ)..(X n - 1), subexpBranchIntegrand β a U s))
      atTop
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I) •
        ((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
          ∫ s in Ioi (0 : ℝ), subexpBranchIntegrand β a U s))) := by
    have h1 := (((((hbot_zero.sub htopL).sub htopR).add
      (by simpa only [one_mul] using hvertR)).sub
      (by simpa only [neg_one_mul, Complex.ofReal_neg] using hvertL)).add hbranch_lim)
    simpa only [sub_zero, add_zero, zero_add] using h1
  have hev : (fun n : ℕ =>
      (2 * (Real.pi : ℂ) * Complex.I) •
        (U (-Complex.I) - ∑ k ∈ Finset.Icc (-(n : ℤ)) n, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ))) =ᶠ[atTop]
      (fun n : ℕ =>
        (∫ x in (-X n)..(X n), subexpContourIntegrand β a U ((x : ℂ) - (X n : ℂ) * Complex.I)) -
        (∫ x in (-X n)..(0 : ℝ), subexpContourIntegrand β a U ((x : ℂ) + (X n : ℂ) * Complex.I)) -
        (∫ x in (0 : ℝ)..(X n), subexpContourIntegrand β a U ((x : ℂ) + (X n : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (-X n)..(X n), subexpContourIntegrand β a U ((X n : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (-X n)..(X n), subexpContourIntegrand β a U (-(X n : ℂ) + (y : ℂ) * Complex.I)) +
        (2 * (Real.pi : ℂ) * Complex.I) •
          ((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
            ∫ s in (0 : ℝ)..(X n - 1), subexpBranchIntegrand β a U s)) := by
    filter_upwards [hX_tendsto.eventually_gt_atTop (2 : ℝ)] with n hXn
    exact subexp_C4_finite_square hβ0 ha U hUanalytic n hXn
  have h2pi_eq := tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hev.symm)
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact smul_right_injective E h2pi_ne h2pi_eq

/-- **Source Appendix C.2, Eq. (C6) (parameter choice & `K / a = O_β(log^{1/β}(1 / δ))`)**:
For any fixed `0 < β < 1`, there exist constants `C_β ≥ 1`, `C_wt > 0`, and `C_Ka > 0`
depending only on `β` such that for all `ρ ≥ 0`, `0 < δ ≤ 1/2`, and holomorphic `U : ℂ → E`
satisfying `‖U z‖ ≤ exp(max z.im 0 * ρ)`, choosing Eq. (C6)'s parameters
- `a = max 1 ((ρ + log(C_β / δ)) / (2 π))`,
- `K = ⌈a · max 1 ((log(C_β / δ) / d_β)^{1 / β})⌉₊` (`d_β = cos(π β / 2)`),
the branch and real-tail errors sum to at most `δ`, the total weight is at most `C_wt`, and
`K / a ≤ C_Ka · (log(2 / δ))^{1 / β}` (`O_β(log^{1/β}(1/δ))`). -/
theorem subexp_parameter_choice_C6 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let d := Real.cos (Real.pi * β / 2)
    ∃ (C_β C_wt C_Ka : ℝ), 1 ≤ C_β ∧ 0 < C_wt ∧ 0 < C_Ka ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        {ρ δ : ℝ}, 0 ≤ ρ → 0 < δ → δ ≤ 1 / 2 →
        ∀ (U : ℂ → E), Differentiable ℂ U → (∀ z, ‖U z‖ ≤ Real.exp (max z.im 0 * ρ)) →
        let a := max (1 : ℝ) ((ρ + Real.log (C_β / δ)) / (2 * Real.pi))
        let K := ⌈a * max (1 : ℝ) ((Real.log (C_β / δ) / d) ^ (1 / β))⌉₊
        let VK := ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
          subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)
        ‖U (-Complex.I) - VK‖ ≤ δ ∧
        (∑' k : ℤ, ‖subexpWeight β a k‖) ≤ C_wt ∧
        (K : ℝ) / a ≤ C_Ka * (Real.log (2 / δ)) ^ (1 / β) := by
  intro d
  have hd_pos : 0 < d := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  obtain ⟨C_branch, hCb_pos, hC5⟩ := subexp_branch_integral_bound_C5 hβ0 hβ1
  have hwt_all := subexp_total_weight_and_tail hβ0 hβ1
  let C_tail : ℝ := Real.exp ((2 : ℝ) ^ β) / (Real.pi * β * d)
  let C_β : ℝ := max (Real.exp 1) (max (2 * C_branch) (2 * C_tail))
  let C_wt : ℝ := 5 * Real.exp ((2 : ℝ) ^ β) / (2 * Real.pi) + C_tail
  have hCβ_ge_e : Real.exp 1 ≤ C_β := le_max_left _ _
  have hCβ_ge1 : 1 ≤ C_β := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hCβ_ge_e
  have hCβ_ge_b : 2 * C_branch ≤ C_β := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCβ_ge_t : 2 * C_tail ≤ C_β := le_trans (le_max_right _ _) (le_max_right _ _)
  let C_Ka : ℝ := max 1 (((Real.log C_β + 1) / d) ^ (1 / β)) + 1
  refine ⟨C_β, C_wt, C_Ka, hCβ_ge1, hwt_all.1, by dsimp [C_Ka]; positivity, ?_⟩
  intro E _ _ _ ρ δ hρ hδ hδ1 U hUanalytic hU a K VK
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha_pos : 0 < a := by linarith
  have hlog_ge1 : 1 ≤ Real.log (C_β / δ) := by
    have h1 : Real.exp 1 ≤ C_β / δ := by
      rw [le_div_iff₀ hδ]; nlinarith [Real.exp_pos 1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (C_β / δ) := Real.log_le_log (Real.exp_pos 1) h1
  have ha_ge : (ρ + Real.log (C_β / δ)) / (2 * Real.pi) ≤ a := le_max_right _ _
  have hb_ge : Real.log (C_β / δ) ≤ 2 * Real.pi * a - ρ := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp ha_ge; linarith
  have hb1 : 1 ≤ 2 * Real.pi * a - ρ := hlog_ge1.trans hb_ge
  have hC4 := subexp_branch_cut_identity_C4 hβ0 hβ1 ha1 hb1 U hUanalytic hU
  have hbranch_err :
      ‖((((Real.exp (-2 * Real.pi * a) - 1) * Real.exp ((2 : ℝ) ^ β) / Real.pi : ℝ) : ℂ) •
        ∫ s in Ioi (0 : ℝ), subexpBranchIntegrand β a U s)‖ ≤ δ / 2 := by
    refine (hC5 ha1 hb1 U hUanalytic.continuous hU).2.trans ?_
    calc C_branch * Real.exp (-(2 * Real.pi * a - ρ))
        ≤ C_branch * Real.exp (-Real.log (C_β / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCb_pos.le
      _ = C_branch * (δ / C_β) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      _ ≤ δ / 2 := by
          rw [show C_branch * (δ / C_β) = (C_branch / C_β) * δ by ring]
          have hrat : C_branch / C_β ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          nlinarith
  have hKa_ge1 : a ≤ (K : ℝ) := by
    have h1 : a * max (1 : ℝ) ((Real.log (C_β / δ) / d) ^ (1 / β)) ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : a ≤ a * max (1 : ℝ) ((Real.log (C_β / δ) / d) ^ (1 / β)) :=
      le_mul_of_one_le_right ha_pos.le (le_max_left _ _)
    exact h2.trans h1
  have hB_ge : (Real.log (C_β / δ) / d) ^ (1 / β) ≤ (K : ℝ) / a := by
    rw [le_div_iff₀ ha_pos]
    have h1 : a * max (1 : ℝ) ((Real.log (C_β / δ) / d) ^ (1 / β)) ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : a * (Real.log (C_β / δ) / d) ^ (1 / β) ≤
        a * max (1 : ℝ) ((Real.log (C_β / δ) / d) ^ (1 / β)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) ha_pos.le
    linarith
  have hB_pow_ge : Real.log (C_β / δ) / d ≤ ((K : ℝ) / a) ^ β := by
    have h1 := Real.rpow_le_rpow (by positivity) hB_ge hβ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one] at h1
    exact h1
  have hwt_a := hwt_all.2 ha1
  have htail_err :
      ‖(∑' k : ℤ, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)) - VK‖ ≤ δ / 2 := by
    have hUreal : ∀ x : ℝ, ‖U (x : ℂ)‖ ≤ 1 := fun x => by simpa using hU (x : ℂ)
    let f : ℤ → E := fun k => subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)
    have hf_norm : Summable (fun k : ℤ => ‖f k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by dsimp [f]; rw [norm_smul]; exact (mul_le_mul_of_nonneg_left (hUreal _) (norm_nonneg _)).trans_eq (mul_one _))
        hwt_a.1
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
    have hsum_wite : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : ℝ) else ‖subexpWeight β a k‖) :=
      Summable.of_nonneg_of_le
        (fun k => by
          by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
          · simp only [hk, ↓reduceIte, le_rfl]
          · simp only [hk, ↓reduceIte, norm_nonneg])
        (fun k => by
          by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
          · simp only [hk, ↓reduceIte, norm_nonneg]
          · simp only [hk, ↓reduceIte, le_rfl]) hwt_a.1
    have hnorm_le : ‖∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) K then (0 : E) else f k‖ ≤
        (Real.exp ((2 : ℝ) ^ β) / (Real.pi * β * d * ((K : ℝ) / a) ^ β)) *
          Real.exp (-d * ((K : ℝ) / a) ^ β) := by
      refine ((norm_tsum_le_tsum_norm hsum_ite).trans (hsum_ite.tsum_le_tsum (fun k => ?_) hsum_wite)).trans
        (hwt_a.2.2 K hKa_ge1)
      split_ifs
      · simp
      · dsimp [f]; rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (hUreal _) (norm_nonneg _)).trans_eq (mul_one _)
    refine hnorm_le.trans ?_
    have hB_ge1 : 1 ≤ ((K : ℝ) / a) ^ β := Real.one_le_rpow ((one_le_div ha_pos).mpr hKa_ge1) hβ0.le
    have hcoef_le : Real.exp ((2 : ℝ) ^ β) / (Real.pi * β * d * ((K : ℝ) / a) ^ β) ≤ C_tail := by
      dsimp only [C_tail]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (by nlinarith [mul_pos (mul_pos Real.pi_pos hβ0) hd_pos])
    have hexp_le : Real.exp (-d * ((K : ℝ) / a) ^ β) ≤ δ / C_β := by
      have hdB : Real.log (C_β / δ) ≤ d * ((K : ℝ) / a) ^ β :=
        ((div_le_iff₀ hd_pos).mp hB_pow_ge).trans_eq (mul_comm _ _)
      calc Real.exp (-d * ((K : ℝ) / a) ^ β)
          ≤ Real.exp (-Real.log (C_β / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = δ / C_β := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc (Real.exp ((2 : ℝ) ^ β) / (Real.pi * β * d * ((K : ℝ) / a) ^ β)) * Real.exp (-d * ((K : ℝ) / a) ^ β)
        ≤ C_tail * (δ / C_β) := mul_le_mul hcoef_le hexp_le (Real.exp_pos _).le (by dsimp [C_tail]; positivity)
      _ ≤ δ / 2 := by
          rw [show C_tail * (δ / C_β) = (C_tail / C_β) * δ by ring]
          have hrat : C_tail / C_β ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          nlinarith
  have htot_err : ‖U (-Complex.I) - VK‖ ≤ δ := by
    have heq : U (-Complex.I) - VK =
        (U (-Complex.I) - ∑' k : ℤ, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)) +
        ((∑' k : ℤ, subexpWeight β a k • U (((k : ℝ) / a : ℝ) : ℂ)) - VK) := by abel
    rw [heq, hC4]
    exact (norm_add_le _ _).trans (by linarith [hbranch_err, htail_err])
  have hKa_bound : (K : ℝ) / a ≤ C_Ka * (Real.log (2 / δ)) ^ (1 / β) := by
    have hlog2_ge1 : (1 : ℝ) ≤ Real.log (2 / δ) := by
      have h1 : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
      have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he
        _ ≤ Real.log (2 / δ) := Real.log_le_log (by norm_num) h1
    have hpow_ge1 : (1 : ℝ) ≤ (Real.log (2 / δ)) ^ (1 / β) :=
      Real.one_le_rpow hlog2_ge1 (by positivity)
    have hlog_ratio : Real.log (C_β / δ) ≤ (Real.log C_β + 1) * Real.log (2 / δ) := by
      have hCβ_pos : 0 < C_β := by linarith
      have hlogC_nn : 0 ≤ Real.log C_β := Real.log_nonneg hCβ_ge1
      have h1 : Real.log (C_β / δ) ≤ Real.log C_β + Real.log (2 / δ) := by
        have hle : C_β / δ ≤ C_β * (2 / δ) := by
          rw [show C_β * (2 / δ) = (2 * C_β) / δ by ring]
          exact div_le_div_of_nonneg_right (by linarith) hδ.le
        calc Real.log (C_β / δ) ≤ Real.log (C_β * (2 / δ)) := Real.log_le_log (by positivity) hle
          _ = Real.log C_β + Real.log (2 / δ) := Real.log_mul hCβ_pos.ne' (by positivity)
      nlinarith
    have hmax_le : max (1 : ℝ) ((Real.log (C_β / δ) / d) ^ (1 / β)) ≤
        max 1 (((Real.log C_β + 1) / d) ^ (1 / β)) * (Real.log (2 / δ)) ^ (1 / β) := by
      refine max_le ?_ ?_
      · calc (1 : ℝ) ≤ 1 * (Real.log (2 / δ)) ^ (1 / β) := by linarith
          _ ≤ max 1 (((Real.log C_β + 1) / d) ^ (1 / β)) * (Real.log (2 / δ)) ^ (1 / β) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · have h1 : Real.log (C_β / δ) / d ≤ ((Real.log C_β + 1) / d) * Real.log (2 / δ) := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hlog_ratio hd_pos.le
        have hlogC_nn : 0 ≤ Real.log C_β := Real.log_nonneg hCβ_ge1
        have h2 : (Real.log (C_β / δ) / d) ^ (1 / β) ≤
            (((Real.log C_β + 1) / d) * Real.log (2 / δ)) ^ (1 / β) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
        rw [Real.mul_rpow (by positivity) (by linarith)] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hK_lt : (K : ℝ) < a * max (1 : ℝ) ((Real.log (C_β / δ) / d) ^ (1 / β)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [div_le_iff₀ ha_pos]
    dsimp only [C_Ka]
    have h1a : (1 : ℝ) ≤ a * (Real.log (2 / δ)) ^ (1 / β) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hmax_le ha_pos.le]
  exact ⟨htot_err, hwt_a.2.1, hKa_bound⟩

end CBMD
end Qatlib.Papers.Cbmd26.Results
