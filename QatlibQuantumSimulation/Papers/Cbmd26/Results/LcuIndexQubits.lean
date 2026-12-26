/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Log
public import QatlibQuantumSimulation.Papers.Cbmd26.Algorithms.StaticCBMDParameters
public import QatlibQuantumSimulation.Papers.Cbmd26.Results.AnalysisResults

@[expose] public section

/-!
# LCU index qubit bound (Appendix B.4)

Formalizes the Appendix B.4 space-complexity bound of Wang et al., *Quantum algorithms for
linear differential equations via contour-based matrix decomposition* (arXiv:2511.10267v4,
pp. 24–25):

> For positive `T`, with `r` the supplied constant-factor upper estimate of the
> input-to-output norm ratio and `ℓ = log(2r/ε)`, the LCU index uses
> `O(log(2 + (α_A T + ℓ) ℓ))` qubits in addition to the simulation registers.

We prove this directly for both the concrete Theorem 4 compiled index type
`StaticKernelIndex α T (staticAnalyticBudget ε (1 / r))` (constructing an explicit binary
register embedding into `Fin q → Bool`) and the Lemma 3 finite index set
`Finset.Icc (-(K : ℤ)) K` from `fast_lcu_original_input`.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Qatlib.Papers.Cbmd26.Algorithms.CBMD
open Qatlib.Foundations.CbmdAnalysis.Core.CBMD
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Qatlib.Papers.Cbmd26.Results
namespace CBMD

/-- Binary qubit count `⌈log₂ N⌉` required to address `N` LCU index labels. -/
def lcuIndexQubits (N : ℕ) : ℕ := Nat.clog 2 N

private lemma lcuIndexQubits_real_le (N : ℕ) (hN : 1 ≤ N) :
    (lcuIndexQubits N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 + 1 := by
  unfold lcuIndexQubits
  by_cases h1 : N = 1
  · subst h1; simp
  · have hgt : 1 < N := by omega
    have hq_pos : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) hgt
    have hpow : 2 ^ (Nat.clog 2 N - 1) < N := Nat.pow_pred_clog_lt_self (by norm_num) hgt
    have hpowR : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < (N : ℝ) := by exact_mod_cast hpow
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < Real.log (N : ℝ) :=
      Real.log_lt_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    have hsub : ((Nat.clog 2 N - 1 : ℕ) : ℝ) = (Nat.clog 2 N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 N), Nat.cast_one]
    rw [hsub] at hlog
    have hdiv : (Nat.clog 2 N : ℝ) - 1 < Real.log (N : ℝ) / Real.log 2 :=
      (lt_div_iff₀ hlog2).mpr hlog
    linarith

private lemma real_log_four_ge_one : (1 : ℝ) ≤ Real.log 4 := by
  have he : Real.exp 1 ≤ (4 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he

private lemma card_bound_from_kernel_log_formula
    (ρ α T r ε : ℝ) (N : ℕ)
    (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ α * T) (hα : 0 < α) (hT : 0 < T)
    (hr : 1 ≤ r) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hN_lt : let δ := staticAnalyticBudget ε (1 / r)
             let M := max 0 (Real.log (kernelTailConstant / (δ / 2)) / 2) + 2
             (N : ℝ) < 4 * (1 + (ρ + Real.log (kernelAuxiliaryConstant / (δ / 2)) + M) /
               (2 * Real.pi)) * M + 3) :
    let ℓ := Real.log (2 * r / ε)
    let K₀ := max 1 kernelTailConstant
    let K₁ := max 1 kernelAuxiliaryConstant
    let cM := (Real.log (8 * K₀) + 1) / 2 + 2
    let cA := Real.log (8 * K₁) + 1
    let D₀ := 4 * cM + 4 * cM + 4 * (cA + cM) * cM + 2
    (N : ℝ) ≤ D₀ * (2 + (α * T + ℓ) * ℓ) := by
  intro ℓ K₀ K₁ cM cA D₀
  have h2r_eps : (4 : ℝ) ≤ 2 * r / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  have hℓ_ge1 : 1 ≤ ℓ :=
    real_log_four_ge_one.trans (Real.log_le_log (by norm_num) h2r_eps)
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ_ge1
  have hK₀_ge1 : 1 ≤ K₀ := le_max_left _ _
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left _ _
  have hlogK₀_nn : 0 ≤ Real.log (8 * K₀) := Real.log_nonneg (by linarith)
  have hlogK₁_nn : 0 ≤ Real.log (8 * K₁) := Real.log_nonneg (by linarith)
  have hδ_eq : staticAnalyticBudget ε (1 / r) / 2 = ε / (16 * r) := by
    unfold staticAnalyticBudget; ring
  have hratio_eq : ∀ C : ℝ, C / (staticAnalyticBudget ε (1 / r) / 2) = (8 * C) * (2 * r / ε) := by
    intro C; rw [hδ_eq]
    have hr0 : r ≠ 0 := by linarith
    field_simp [hε.ne', hr0]
    ring
  have hlog_tail : Real.log (kernelTailConstant / (staticAnalyticBudget ε (1 / r) / 2)) ≤
      (Real.log (8 * K₀) + 1) * ℓ := by
    have hpos : 0 < kernelTailConstant / (staticAnalyticBudget ε (1 / r) / 2) := by
      have h1 := kernelTailConstant_pos
      rw [hδ_eq]; positivity
    have hle : kernelTailConstant / (staticAnalyticBudget ε (1 / r) / 2) ≤
        (8 * K₀) * (2 * r / ε) := by
      rw [hratio_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
        (by positivity)
    calc Real.log (kernelTailConstant / (staticAnalyticBudget ε (1 / r) / 2))
        ≤ Real.log ((8 * K₀) * (2 * r / ε)) := Real.log_le_log hpos hle
      _ = Real.log (8 * K₀) + ℓ := Real.log_mul (by positivity) (by positivity)
      _ ≤ Real.log (8 * K₀) * ℓ + ℓ := by nlinarith
      _ = (Real.log (8 * K₀) + 1) * ℓ := by ring
  have hlog_aux : Real.log (kernelAuxiliaryConstant / (staticAnalyticBudget ε (1 / r) / 2)) ≤
      cA * ℓ := by
    have hApos : 0 < kernelAuxiliaryConstant := lt_of_lt_of_le (by norm_num) kernelAuxiliaryConstant_ge_twelve
    have hpos : 0 < kernelAuxiliaryConstant / (staticAnalyticBudget ε (1 / r) / 2) := by
      rw [hδ_eq]; positivity
    have hle : kernelAuxiliaryConstant / (staticAnalyticBudget ε (1 / r) / 2) ≤
        (8 * K₁) * (2 * r / ε) := by
      rw [hratio_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
        (by positivity)
    calc Real.log (kernelAuxiliaryConstant / (staticAnalyticBudget ε (1 / r) / 2))
        ≤ Real.log ((8 * K₁) * (2 * r / ε)) := Real.log_le_log hpos hle
      _ = Real.log (8 * K₁) + ℓ := Real.log_mul (by positivity) (by positivity)
      _ ≤ Real.log (8 * K₁) * ℓ + ℓ := by nlinarith
      _ = cA * ℓ := by dsimp [cA]; ring
  set M := max 0 (Real.log (kernelTailConstant / (staticAnalyticBudget ε (1 / r) / 2)) / 2) + 2
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hcM_pos : 0 < cM := by dsimp [cM]; positivity
  have hcA_pos : 0 < cA := by dsimp [cA]; positivity
  have hM_le : M ≤ cM * ℓ := by
    have hmax : max 0 (Real.log (kernelTailConstant / (staticAnalyticBudget ε (1 / r) / 2)) / 2) ≤
        ((Real.log (8 * K₀) + 1) / 2) * ℓ :=
      max_le (by positivity) (by linarith)
    have h2 : (2 : ℝ) ≤ 2 * ℓ := by linarith
    dsimp only [M, cM]
    linarith
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hnum_le : ρ + Real.log (kernelAuxiliaryConstant / (staticAnalyticBudget ε (1 / r) / 2)) + M ≤
      α * T + (cA + cM) * ℓ := by linarith
  have hdiv_le : (ρ + Real.log (kernelAuxiliaryConstant / (staticAnalyticBudget ε (1 / r) / 2)) + M) /
      (2 * Real.pi) ≤ α * T + (cA + cM) * ℓ := by
    have h1 : (ρ + Real.log (kernelAuxiliaryConstant / (staticAnalyticBudget ε (1 / r) / 2)) + M) /
        (2 * Real.pi) ≤ (α * T + (cA + cM) * ℓ) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    exact h1.trans (div_le_self (by positivity) h2pi)
  have hN_le1 : (N : ℝ) ≤ 4 * (1 + (α * T + (cA + cM) * ℓ)) * (cM * ℓ) + 3 := by
    have hN_lt' : (N : ℝ) < 4 * (1 + (ρ + Real.log (kernelAuxiliaryConstant / (staticAnalyticBudget ε (1 / r) / 2)) + M) /
        (2 * Real.pi)) * M + 3 := hN_lt
    have h1 : 1 + (ρ + Real.log (kernelAuxiliaryConstant / (staticAnalyticBudget ε (1 / r) / 2)) + M) /
        (2 * Real.pi) ≤ 1 + (α * T + (cA + cM) * ℓ) := by linarith
    have h2 : 0 ≤ 1 + (α * T + (cA + cM) * ℓ) := by positivity
    have h3 : 4 * (1 + (ρ + Real.log (kernelAuxiliaryConstant / (staticAnalyticBudget ε (1 / r) / 2)) + M) /
        (2 * Real.pi)) * M ≤ 4 * (1 + (α * T + (cA + cM) * ℓ)) * (cM * ℓ) := by
      have hm := mul_le_mul h1 hM_le hM_nn h2
      linarith
    linarith [hN_lt']
  have hαT_pos : 0 < α * T := mul_pos hα hT
  have hℓ_le_prod : ℓ ≤ (α * T + ℓ) * ℓ := by nlinarith
  have hαTℓ_le : α * T * ℓ ≤ (α * T + ℓ) * ℓ := by nlinarith
  have hℓsq_le : ℓ * ℓ ≤ (α * T + ℓ) * ℓ := by nlinarith
  have hX_ge2 : (2 : ℝ) ≤ 2 + (α * T + ℓ) * ℓ := by nlinarith
  have hℓ_le_X : ℓ ≤ 2 + (α * T + ℓ) * ℓ := by linarith
  have hαTℓ_le_X : α * T * ℓ ≤ 2 + (α * T + ℓ) * ℓ := by linarith
  have hℓsq_le_X : ℓ * ℓ ≤ 2 + (α * T + ℓ) * ℓ := by linarith
  have hmain : 4 * (1 + (α * T + (cA + cM) * ℓ)) * (cM * ℓ) + 3 ≤
      D₀ * (2 + (α * T + ℓ) * ℓ) := by
    have hA1 : 4 * cM * ℓ ≤ 4 * cM * (2 + (α * T + ℓ) * ℓ) :=
      mul_le_mul_of_nonneg_left hℓ_le_X (by positivity)
    have hA2 : 4 * (α * T) * (cM * ℓ) ≤ 4 * cM * (2 + (α * T + ℓ) * ℓ) := by
      calc 4 * (α * T) * (cM * ℓ) = 4 * cM * (α * T * ℓ) := by ring
        _ ≤ 4 * cM * (2 + (α * T + ℓ) * ℓ) := mul_le_mul_of_nonneg_left hαTℓ_le_X (by positivity)
    have hA3 : 4 * ((cA + cM) * ℓ) * (cM * ℓ) ≤ 4 * (cA + cM) * cM * (2 + (α * T + ℓ) * ℓ) := by
      calc 4 * ((cA + cM) * ℓ) * (cM * ℓ) = 4 * (cA + cM) * cM * (ℓ * ℓ) := by ring
        _ ≤ 4 * (cA + cM) * cM * (2 + (α * T + ℓ) * ℓ) :=
            mul_le_mul_of_nonneg_left hℓsq_le_X (by positivity)
    have hA4 : (3 : ℝ) ≤ 2 * (2 + (α * T + ℓ) * ℓ) := by linarith
    calc 4 * (1 + (α * T + (cA + cM) * ℓ)) * (cM * ℓ) + 3
        = 4 * cM * ℓ + 4 * (α * T) * (cM * ℓ) + 4 * ((cA + cM) * ℓ) * (cM * ℓ) + 3 := by ring
      _ ≤ 4 * cM * (2 + (α * T + ℓ) * ℓ) + 4 * cM * (2 + (α * T + ℓ) * ℓ) +
            4 * (cA + cM) * cM * (2 + (α * T + ℓ) * ℓ) + 2 * (2 + (α * T + ℓ) * ℓ) := by linarith
      _ = D₀ * (2 + (α * T + ℓ) * ℓ) := by dsimp only [D₀]; ring
  exact hN_le1.trans hmain

/-- **Source Appendix B.4 (LCU index qubit bound for Theorem 4)**:
There exists a universal constant `C > 0` such that for every `α > 0`, `T > 0`, norm-ratio
estimate `r ≥ 1`, and target precision `0 < ε ≤ 1 / 2`, letting `ℓ = log(2r/ε)` and
`δ = staticAnalyticBudget ε (1/r) = ε/(8r)`, the compiled Theorem 4 LCU index type
`StaticKernelIndex α T δ` embeds into a binary qubit register `Fin q → Bool` of width
`q = lcuIndexQubits (Fintype.card (StaticKernelIndex α T δ))` satisfying
`q ≤ C · log(2 + (α T + ℓ) ℓ)`. -/
theorem theorem4_lcu_index_qubits_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (α T r ε : ℝ), 0 < α → 0 < T → 1 ≤ r → 0 < ε → ε ≤ 1 / 2 →
        let ℓ := Real.log (2 * r / ε)
        let δ := staticAnalyticBudget ε (1 / r)
        let q := lcuIndexQubits (Fintype.card (StaticKernelIndex α T δ))
        Nonempty (StaticKernelIndex α T δ ↪ (Fin q → Bool)) ∧
        (q : ℝ) ≤ C * Real.log (2 + (α * T + ℓ) * ℓ) := by
  let K₀ := max 1 kernelTailConstant
  let K₁ := max 1 kernelAuxiliaryConstant
  let cM := (Real.log (8 * K₀) + 1) / 2 + 2
  let cA := Real.log (8 * K₁) + 1
  let D₀ := 4 * cM + 4 * cM + 4 * (cA + cM) * cM + 2
  have hlogK₀_nn : 0 ≤ Real.log (8 * K₀) := Real.log_nonneg (by dsimp [K₀]; linarith [le_max_left (1 : ℝ) kernelTailConstant])
  have hlogK₁_nn : 0 ≤ Real.log (8 * K₁) := Real.log_nonneg (by dsimp [K₁]; linarith [le_max_left (1 : ℝ) kernelAuxiliaryConstant])
  have hcM_pos : 0 < cM := by dsimp [cM]; positivity
  have hcA_pos : 0 < cA := by dsimp [cA]; positivity
  have hD₀_ge1 : 1 ≤ D₀ := by dsimp [D₀]; nlinarith
  have hlogD_nn : 0 ≤ Real.log D₀ := Real.log_nonneg hD₀_ge1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (Real.log D₀ + 1) / (Real.log 2) ^ 2 + 1 / Real.log 2 + 1 / Real.log 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro α T r ε hα hT hr hε hε1 ℓ δ q
  have hη : 0 < 1 / r := by positivity
  have hη1 : 1 / r ≤ 1 := div_le_one_of_le₀ hr (by linarith)
  have hδ : 0 < δ := (static_chosen_error_budgets ε (1 / r) hε (by linarith) hη hη1).1
  have hδ1 : δ ≤ 1 := (static_chosen_error_budgets ε (1 / r) hε (by linarith) hη hη1).2.1
  have hcard_pos : 1 ≤ Fintype.card (StaticKernelIndex α T δ) := by
    rw [staticKernel_card]; omega
  have hemb : Nonempty (StaticKernelIndex α T δ ↪ (Fin q → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog (by norm_num) _
  refine ⟨hemb, ?_⟩
  have hcard_lt := staticKernel_card_log_bound hα hT.le hδ hδ1
  have hcard_lt' :
      let M := max 0 (Real.log (kernelTailConstant / (δ / 2)) / 2) + 2
      (Fintype.card (StaticKernelIndex α T δ) : ℝ) <
        4 * (1 + (α * T + Real.log (kernelAuxiliaryConstant / (δ / 2)) + M) /
          (2 * Real.pi)) * M + 3 := by
    simpa [mul_comm T α] using hcard_lt
  have hcard_le : (Fintype.card (StaticKernelIndex α T δ) : ℝ) ≤
      D₀ * (2 + (α * T + ℓ) * ℓ) :=
    card_bound_from_kernel_log_formula (α * T) α T r ε
      (Fintype.card (StaticKernelIndex α T δ)) (by positivity) le_rfl hα hT hr hε hε1 hcard_lt'
  have h2r_eps : (4 : ℝ) ≤ 2 * r / ε := by rw [le_div_iff₀ hε]; nlinarith
  have hℓ_ge1 : 1 ≤ ℓ := real_log_four_ge_one.trans (Real.log_le_log (by norm_num) h2r_eps)
  have hX_ge2 : (2 : ℝ) ≤ 2 + (α * T + ℓ) * ℓ := by nlinarith [mul_pos hα hT]
  have hlogX_ge : Real.log 2 ≤ Real.log (2 + (α * T + ℓ) * ℓ) :=
    Real.log_le_log (by norm_num) hX_ge2
  have hq_le := lcuIndexQubits_real_le (Fintype.card (StaticKernelIndex α T δ)) hcard_pos
  have hlog_card : Real.log (Fintype.card (StaticKernelIndex α T δ) : ℝ) ≤
      Real.log D₀ + Real.log (2 + (α * T + ℓ) * ℓ) := by
    have hNpos : (0 : ℝ) < (Fintype.card (StaticKernelIndex α T δ) : ℝ) := by exact_mod_cast hcard_pos
    calc Real.log (Fintype.card (StaticKernelIndex α T δ) : ℝ)
        ≤ Real.log (D₀ * (2 + (α * T + ℓ) * ℓ)) := Real.log_le_log hNpos hcard_le
      _ = Real.log D₀ + Real.log (2 + (α * T + ℓ) * ℓ) := Real.log_mul (by linarith) (by linarith)
  have h1 : Real.log D₀ / Real.log 2 ≤
      (Real.log D₀ / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogX_ge (show 0 ≤ Real.log D₀ / (Real.log 2) ^ 2 by positivity)
    calc Real.log D₀ / Real.log 2
        = (Real.log D₀ / (Real.log 2) ^ 2) * Real.log 2 := by field_simp [hlog2.ne']
      _ ≤ (Real.log D₀ / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) := hmul
  have h2 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogX_ge (show 0 ≤ 1 / Real.log 2 by positivity)
    calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
      _ ≤ (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) := hmul
  have h3 : (0 : ℝ) ≤ (1 / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) := by
    have : 0 ≤ Real.log (2 + (α * T + ℓ) * ℓ) := le_trans hlog2.le hlogX_ge
    positivity
  calc (q : ℝ)
      ≤ Real.log (Fintype.card (StaticKernelIndex α T δ) : ℝ) / Real.log 2 + 1 := hq_le
    _ ≤ (Real.log D₀ + Real.log (2 + (α * T + ℓ) * ℓ)) / Real.log 2 + 1 := by
        linarith [div_le_div_of_nonneg_right hlog_card hlog2.le]
    _ = Real.log D₀ / Real.log 2 + (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) + 1 := by ring
    _ ≤ (Real.log D₀ / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) +
          (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) +
          (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) := by linarith
    _ ≤ C * Real.log (2 + (α * T + ℓ) * ℓ) := by
        have hCeq : C * Real.log (2 + (α * T + ℓ) * ℓ) =
            (Real.log D₀ / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) +
            (1 / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) +
            (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) +
            (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) := by
          dsimp only [C]; ring
        linarith

/-- **Source Appendix B.4 (piecewise-continuous input version via Lemma 3)**:
For any piecewise-continuous dissipative evolution `(H, L)` on `[0, T]` with `‖L(t)‖ ≤ α`
(so `ρ = ∫₀ᵀ ‖L(t)‖ dt ≤ α T`), the Lemma 3 finite LCU index set `Finset.Icc (-(K:ℤ)) K`
at analytic budget `δ = ε / (8 r)` requires at most `C · log(2 + (α T + ℓ) ℓ)` qubits. -/
theorem fast_lcu_index_qubits_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I]
        {H L : ℝ → Matrix I I ℂ} {α T r ε : ℝ},
        FinitePiecewiseContinuousOn (fun t => (H t, L t)) 0 T →
        0 < α → 0 < T → 1 ≤ r → 0 < ε → ε ≤ 1 / 2 →
        (∀ t ∈ Set.Icc 0 T, (H t).IsHermitian) →
        (∀ t ∈ Set.Icc 0 T, (L t).PosSemidef) →
        (∫ t in (0 : ℝ)..T, ‖L t‖) ≤ α * T →
        let δ := staticAnalyticBudget ε (1 / r)
        let ρ := ∫ t in (0 : ℝ)..T, ‖L t‖
        let K := kernelCutoff (kernelSpacing ρ (δ / 2) (kernelOrder (δ / 2))) (δ / 2)
        let ℓ := Real.log (2 * r / ε)
        (lcuIndexQubits (Finset.Icc (-(K : ℤ)) K).card : ℝ) ≤
          C * Real.log (2 + (α * T + ℓ) * ℓ) := by
  let K₀ := max 1 kernelTailConstant
  let K₁ := max 1 kernelAuxiliaryConstant
  let cM := (Real.log (8 * K₀) + 1) / 2 + 2
  let cA := Real.log (8 * K₁) + 1
  let D₀ := 4 * cM + 4 * cM + 4 * (cA + cM) * cM + 2
  have hlogK₀_nn : 0 ≤ Real.log (8 * K₀) := Real.log_nonneg (by dsimp [K₀]; linarith [le_max_left (1 : ℝ) kernelTailConstant])
  have hlogK₁_nn : 0 ≤ Real.log (8 * K₁) := Real.log_nonneg (by dsimp [K₁]; linarith [le_max_left (1 : ℝ) kernelAuxiliaryConstant])
  have hcM_pos : 0 < cM := by dsimp [cM]; positivity
  have hcA_pos : 0 < cA := by dsimp [cA]; positivity
  have hD₀_ge1 : 1 ≤ D₀ := by dsimp [D₀]; nlinarith
  have hlogD_nn : 0 ≤ Real.log D₀ := Real.log_nonneg hD₀_ge1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (Real.log D₀ + 1) / (Real.log 2) ^ 2 + 1 / Real.log 2 + 1 / Real.log 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro I _ _ H L α T r ε P hα hT hr hε hε1 hH hL hρ_le δ ρ K ℓ
  have hη : 0 < 1 / r := by positivity
  have hη1 : 1 / r ≤ 1 := div_le_one_of_le₀ hr (by linarith)
  have hδ : 0 < δ := (static_chosen_error_budgets ε (1 / r) hε (by linarith) hη hη1).1
  have hδ1 : δ ≤ 1 := (static_chosen_error_budgets ε (1 / r) hε (by linarith) hη hη1).2.1
  have hfast := fast_lcu_original_input P hH hL hδ hδ1
  have hρ_nn : 0 ≤ ρ :=
    intervalIntegral.integral_nonneg hT.le (fun _ _ => norm_nonneg _)
  have hcard_pos : 1 ≤ (Finset.Icc (-(K : ℤ)) K).card := by
    rw [hfast.2.2.2.2.1]; omega
  have hcard_le : ((Finset.Icc (-(K : ℤ)) K).card : ℝ) ≤ D₀ * (2 + (α * T + ℓ) * ℓ) :=
    card_bound_from_kernel_log_formula ρ α T r ε (Finset.Icc (-(K : ℤ)) K).card
      hρ_nn hρ_le hα hT hr hε hε1 hfast.2.2.2.2.2
  have h2r_eps : (4 : ℝ) ≤ 2 * r / ε := by rw [le_div_iff₀ hε]; nlinarith
  have hℓ_ge1 : 1 ≤ ℓ := real_log_four_ge_one.trans (Real.log_le_log (by norm_num) h2r_eps)
  have hX_ge2 : (2 : ℝ) ≤ 2 + (α * T + ℓ) * ℓ := by nlinarith [mul_pos hα hT]
  have hlogX_ge : Real.log 2 ≤ Real.log (2 + (α * T + ℓ) * ℓ) :=
    Real.log_le_log (by norm_num) hX_ge2
  have hq_le := lcuIndexQubits_real_le (Finset.Icc (-(K : ℤ)) K).card hcard_pos
  have hlog_card : Real.log ((Finset.Icc (-(K : ℤ)) K).card : ℝ) ≤
      Real.log D₀ + Real.log (2 + (α * T + ℓ) * ℓ) := by
    have hNpos : (0 : ℝ) < ((Finset.Icc (-(K : ℤ)) K).card : ℝ) := by exact_mod_cast hcard_pos
    calc Real.log ((Finset.Icc (-(K : ℤ)) K).card : ℝ)
        ≤ Real.log (D₀ * (2 + (α * T + ℓ) * ℓ)) := Real.log_le_log hNpos hcard_le
      _ = Real.log D₀ + Real.log (2 + (α * T + ℓ) * ℓ) := Real.log_mul (by linarith) (by linarith)
  have h1 : Real.log D₀ / Real.log 2 ≤
      (Real.log D₀ / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogX_ge (show 0 ≤ Real.log D₀ / (Real.log 2) ^ 2 by positivity)
    calc Real.log D₀ / Real.log 2
        = (Real.log D₀ / (Real.log 2) ^ 2) * Real.log 2 := by field_simp [hlog2.ne']
      _ ≤ (Real.log D₀ / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) := hmul
  have h2 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogX_ge (show 0 ≤ 1 / Real.log 2 by positivity)
    calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
      _ ≤ (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) := hmul
  have h3 : (0 : ℝ) ≤ (1 / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) := by
    have : 0 ≤ Real.log (2 + (α * T + ℓ) * ℓ) := le_trans hlog2.le hlogX_ge
    positivity
  calc (lcuIndexQubits (Finset.Icc (-(K : ℤ)) K).card : ℝ)
      ≤ Real.log ((Finset.Icc (-(K : ℤ)) K).card : ℝ) / Real.log 2 + 1 := hq_le
    _ ≤ (Real.log D₀ + Real.log (2 + (α * T + ℓ) * ℓ)) / Real.log 2 + 1 := by
        linarith [div_le_div_of_nonneg_right hlog_card hlog2.le]
    _ = Real.log D₀ / Real.log 2 + (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) + 1 := by ring
    _ ≤ (Real.log D₀ / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) +
          (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) +
          (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) := by linarith
    _ ≤ C * Real.log (2 + (α * T + ℓ) * ℓ) := by
        have hCeq : C * Real.log (2 + (α * T + ℓ) * ℓ) =
            (Real.log D₀ / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) +
            (1 / (Real.log 2) ^ 2) * Real.log (2 + (α * T + ℓ) * ℓ) +
            (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) +
            (1 / Real.log 2) * Real.log (2 + (α * T + ℓ) * ℓ) := by
          dsimp only [C]; ring
        linarith

end CBMD
end Qatlib.Papers.Cbmd26.Results
