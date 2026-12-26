/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Basic
public import QatlibQuantumSimulation.Papers.RandCompiler19.SimCompare.DeterministicCost
public import QatlibQuantumSimulation.Papers.RandCompiler19.PhaseCosts.QdriftPhaseCost
public import QatlibQuantumSimulation.Papers.RandCompiler19.SimCompare.RandomTrotterPeCost
import Mathlib.Tactic

@[expose] public section

/-!
# Asymptotic crossover, `Ω(L²)` barrier, and small-`P_f` phase-estimation limits

This module completes the asymptotic comparisons in E. Campbell, *A random compiler for
fast Hamiltonian simulation* (arXiv:1811.08017v2), Table I, pp. 2–4, Appendix C, and
Appendix E:

* **Critical-time crossover (`qdrift_vs_suzuki_crossover`)**: for every order `k ≥ 1` and
  fixed Hamiltonian parameters `(L, Λ, λ, ε, B)`, proves the existence of the exact critical
  time `t* > 0` below which qDRIFT uses strictly fewer gates than `2k`-order Suzuki and
  above which `2k`-order Suzuki wins (p. 4).
* **Vanishing deterministic/random ratio (`det_vs_random_ratio_tendsto_one`,
  `suzuki_time_exponent_tendsto_one`)**: proves `L^{1/(2k)} → 1` and `1 + 1/(2k) → 1` as
  `k → ∞` (p. 2 and Appendix C).
* **`Ω(L²)` barrier and unified `λ = Λ√L` comparison (`product_formula_L_sq_barrier`,
  `qdrift_sqrt_beats_suzuki_for_large_L`)**: proves every prior Trotter/Suzuki row in
  Table I has `L`-exponent at least `2`, whereas qDRIFT at `λ = Λ√L` achieves ratio
  `O(1/L) → 0` against any fixed `2k`-order random or deterministic Suzuki formula.
* **Small-`P_f` phase-estimation limits (`qdrift_peX_sq_smallPf_tendsto`,
  `qdrift_pe_E14_smallPf_limit`, `trotter_peY_smallPf_tendsto`,
  `trotter_pe_E28_smallPf_limit`)**: proves the exact `P_f → 0⁺` asymptotic limits behind
  Eqs. (E14) (`27π²/2 ≈ 133`) and (E28) (`√(512/27) ≈ 4.35`, self-consistent `97` vs
  printed `69`).
-/

set_option autoImplicit false

open Filter Topology
open Qatlib.Papers.RandCompiler19.SimCompare.DeterministicCost
open Qatlib.Papers.RandCompiler19.PhaseCosts.QdriftPhaseCost
open Qatlib.Papers.RandCompiler19.SimCompare.RandomTrotterPeCost

namespace Qatlib.Papers.RandCompiler19.SimCompare.AsymptoticCrossover

/-! ## Critical-time crossover between qDRIFT and `2k`-order Suzuki (p. 4) -/

/-- Exact critical time `t*` at which the qDRIFT gate count `2(λt)²/ε` equals the
`2k`-order Suzuki gate count `C_k L² (Λt)^{1+1/(2k)} / ε^{1/(2k)}`. -/
noncomputable def criticalCrossoverTime (k L : ℕ) (Lam lam eps B : ℝ) : ℝ :=
  eps *
    ((suzukiConstant k B / 2) * (L : ℝ) ^ 2 * Lam ^ (1 + (1 : ℝ) / (2 * k)) / lam ^ 2) ^
      ((2 * (k : ℝ)) / (2 * (k : ℝ) - 1))

/-- **p. 4 critical-time crossover**: for every Suzuki order `k ≥ 1` and positive
parameters `(L, Λ, λ, ε, B)`, `t* = criticalCrossoverTime k L Lam lam eps B` is positive
and satisfies:
* `qdriftGateCount lam t eps < suzukiCount k L Lam t eps B` for `0 < t < t*`;
* `qdriftGateCount lam t* eps = suzukiCount k L Lam t* eps B`;
* `suzukiCount k L Lam t eps B < qdriftGateCount lam t eps` for `t* < t`. -/
theorem qdrift_vs_suzuki_crossover {k L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L)
    {Lam lam eps B : ℝ} (hLam : 0 < Lam) (hlam : 0 < lam) (heps : 0 < eps) (hB : 0 < B) :
    let tStar := criticalCrossoverTime k L Lam lam eps B
    0 < tStar ∧
    (∀ t : ℝ, 0 < t → t < tStar →
      qdriftGateCount lam t eps < suzukiCount k L Lam t eps B) ∧
    qdriftGateCount lam tStar eps = suzukiCount k L Lam tStar eps B ∧
    (∀ t : ℝ, tStar < t →
      suzukiCount k L Lam t eps B < qdriftGateCount lam t eps) := by
  intro tStar
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hL
  have hCk : 0 < suzukiConstant k B := by
    unfold suzukiConstant
    have : 0 < B ^ ((1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos hB _
    positivity
  set α : ℝ := 1 - (1 : ℝ) / (2 * (k : ℝ))
  have hα : 0 < α := by
    dsimp [α]
    have h2k : (1 : ℝ) < 2 * (k : ℝ) := by linarith
    have : (1 : ℝ) / (2 * (k : ℝ)) < 1 := (div_lt_one (by linarith)).mpr h2k
    linarith
  have hα_inv : α⁻¹ = (2 * (k : ℝ)) / (2 * (k : ℝ) - 1) := by
    dsimp [α]
    have h2k : (2 * (k : ℝ)) ≠ 0 := by linarith
    have h2k1 : (2 * (k : ℝ) - 1) ≠ 0 := by linarith
    field_simp [h2k, h2k1]
  set K : ℝ := (suzukiConstant k B / 2) * (L : ℝ) ^ 2 * Lam ^ (1 + (1 : ℝ) / (2 * k)) / lam ^ 2
  have hK : 0 < K := by
    have : 0 < Lam ^ (1 + (1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos hLam _
    positivity
  have htStar_eq : tStar = eps * K ^ α⁻¹ := by
    dsimp [tStar, criticalCrossoverTime, K]
    rw [hα_inv]
  have htStar_pos : 0 < tStar := by
    rw [htStar_eq]
    exact mul_pos heps (Real.rpow_pos_of_pos hK _)
  -- Ratio `qdrift / suzuki = (t / tStar)^α` for every `t > 0`
  have hratio : ∀ t : ℝ, 0 < t →
      qdriftGateCount lam t eps / suzukiCount k L Lam t eps B = (t / tStar) ^ α := by
    intro t ht
    have hLt : 0 < Lam * t := mul_pos hLam ht
    rw [suzukiCount_eq_scaling hLt hB.le heps, qdriftGateCount]
    have hLam_t : (Lam * t) ^ (1 + (1 : ℝ) / (2 * k)) =
        Lam ^ (1 + (1 : ℝ) / (2 * k)) * t ^ (1 + (1 : ℝ) / (2 * k)) :=
      Real.mul_rpow hLam.le ht.le
    rw [hLam_t]
    have ht_pow : t ^ 2 / t ^ (1 + (1 : ℝ) / (2 * k)) = t ^ α := by
      have h2 : t ^ 2 = t ^ (2 : ℝ) := (Real.rpow_two t).symm
      rw [h2, ← Real.rpow_sub ht]
      congr 1; dsimp [α]; ring
    have htStar_pow : tStar ^ α = eps ^ α * K := by
      rw [htStar_eq, Real.mul_rpow heps.le (Real.rpow_pos_of_pos hK _).le,
        ← Real.rpow_mul hK.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    have hsuz_ne : suzukiConstant k B * (L : ℝ) ^ 2 *
        (Lam ^ (1 + (1 : ℝ) / (2 * k)) * t ^ (1 + (1 : ℝ) / (2 * k))) /
        eps ^ ((1 : ℝ) / (2 * k)) ≠ 0 := by
      have : 0 < Lam ^ (1 + (1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos hLam _
      have : 0 < t ^ (1 + (1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos ht _
      have : 0 < eps ^ ((1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos heps _
      positivity
    rw [Real.div_rpow ht.le htStar_pos.le, htStar_pow, ← ht_pow]
    have hK_eq : K = suzukiConstant k B * (L : ℝ) ^ 2 * Lam ^ (1 + (1 : ℝ) / (2 * k)) / (2 * lam ^ 2) := by
      dsimp [K]; ring
    have heps_a : eps ^ α = eps / eps ^ ((1 : ℝ) / (2 * k)) := by
      have h1 : eps = eps ^ (1 : ℝ) := (Real.rpow_one eps).symm
      dsimp [α]
      rw [Real.rpow_sub heps, Real.rpow_one]
    rw [hK_eq, heps_a]
    have h1 : (0 : ℝ) < Lam ^ (1 + (1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos hLam _
    have h2 : (0 : ℝ) < t ^ (1 + (1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos ht _
    have h3 : (0 : ℝ) < eps ^ ((1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos heps _
    field_simp [hCk.ne', hLpos.ne', hlam.ne', heps.ne', h1.ne', h2.ne', h3.ne']
  have hsuz_pos : ∀ t : ℝ, 0 < t → 0 < suzukiCount k L Lam t eps B := fun t ht => by
    rw [suzukiCount_eq_scaling (mul_pos hLam ht) hB.le heps]
    have : 0 < (Lam * t) ^ (1 + (1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos (mul_pos hLam ht) _
    have : 0 < eps ^ ((1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos heps _
    positivity
  refine ⟨htStar_pos, ?_, ?_, ?_⟩
  · intro t ht hlt
    have hr := hratio t ht
    have h1 : (t / tStar) ^ α < 1 := by
      have hdiv : t / tStar < 1 := (div_lt_one htStar_pos).mpr hlt
      exact Real.rpow_lt_one (div_nonneg ht.le htStar_pos.le) hdiv hα
    rw [← hr, div_lt_one (hsuz_pos t ht)] at h1
    exact h1
  · have hr := hratio tStar htStar_pos
    rw [div_self htStar_pos.ne', Real.one_rpow] at hr
    exact (div_eq_one_iff_eq (hsuz_pos tStar htStar_pos).ne').mp hr
  · intro t hgt
    have ht : 0 < t := htStar_pos.trans hgt
    have hr := hratio t ht
    have h1 : 1 < (t / tStar) ^ α := by
      have hdiv : 1 < t / tStar := (one_lt_div htStar_pos).mpr hgt
      exact Real.one_lt_rpow hdiv hα
    rw [← hr, one_lt_div (hsuz_pos t ht)] at h1
    exact h1

/-! ## Vanishing `k → ∞` deterministic/random advantage and linear time limit -/

/-- **Appendix C**: the deterministic-to-random `2k`-order Suzuki ratio `L^{1/(2k)}`
converges to `1` as `k → ∞`, formalizing why the randomized advantage vanishes at high order. -/
theorem det_vs_random_ratio_tendsto_one {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun k : ℕ => (L : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) atTop (nhds 1) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hL
  have hexp : Tendsto (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => (2 : ℝ) * (k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
    have h2 := tendsto_inv_atTop_zero.comp h1
    simpa [Function.comp_def, one_div] using h2
  have hcont : ContinuousAt (fun x : ℝ => (L : ℝ) ^ x) 0 :=
    (Real.continuousAt_const_rpow hLpos.ne')
  have h3 := hcont.tendsto.comp hexp
  simpa [Function.comp_def, Real.rpow_zero] using h3

/-- **p. 2**: the time exponent `1 + 1/(2k)` of `2k`-order Suzuki converges to `1` as `k → ∞`. -/
theorem suzuki_time_exponent_tendsto_one :
    Tendsto (fun k : ℕ => 1 + (1 : ℝ) / (2 * (k : ℝ))) atTop (nhds 1) := by
  have h1 : Tendsto (fun k : ℕ => (2 : ℝ) * (k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ))) atTop (nhds 0) := by
    have h2 := tendsto_inv_atTop_zero.comp h1
    simpa [Function.comp_def, one_div] using h2
  simpa using tendsto_const_nhds.add h0

/-! ## Table I: `Ω(L²)` barrier and unified `λ = Λ√L` comparison -/

/-- **Table I & p. 2 `Ω(L²)` barrier**: every prior Trotter/Suzuki row in Table I carries
at least an `L²` factor:
* `1st order Trotter DET` scales as `L³ ≥ L²`;
* `(2k)th order Trotter DET` scales as `L^{2 + 1/(2k)} ≥ L²`;
* `(2k)th order Trotter RANDOM` scales as `L²`. -/
theorem product_formula_L_sq_barrier {k L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L)
    {Lam t eps : ℝ} (hLam : 0 < Lam) (ht : 0 < t) (heps : 0 < eps) :
    (L : ℝ) ^ 2 * ((Lam * t) ^ 2 / (2 * eps)) ≤ firstOrderDetCount L Lam t eps ∧
    randomSuzukiGateCount k L Lam t eps ≤ detSuzukiGateCount k L Lam t eps ∧
    randomSuzukiGateCount k L Lam t eps =
      (L : ℝ) ^ 2 * ((Lam * t) ^ (1 + (1 : ℝ) / (2 * k)) / eps ^ ((1 : ℝ) / (2 * k))) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold firstOrderDetCount
    have hL3 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := by nlinarith
    have hnn : 0 ≤ (Lam * t) ^ 2 / (2 * eps) := by positivity
    calc (L : ℝ) ^ 2 * ((Lam * t) ^ 2 / (2 * eps))
        ≤ (L : ℝ) ^ 3 * ((Lam * t) ^ 2 / (2 * eps)) := mul_le_mul_of_nonneg_right hL3 hnn
      _ = (L : ℝ) ^ 3 * (Lam * t) ^ 2 / (2 * eps) := by ring
  · rw [tableI_det_vs_random hLpos]
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) :=
      Real.one_le_rpow hL1 (by positivity)
    have hnn : 0 ≤ randomSuzukiGateCount k L Lam t eps := by
      unfold randomSuzukiGateCount
      have : 0 < (Lam * t) ^ (1 + (1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos (mul_pos hLam ht) _
      have : 0 < eps ^ ((1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos heps _
      positivity
    simpa using mul_le_mul_of_nonneg_right h1 hnn
  · unfold randomSuzukiGateCount; ring

/-- **Table I unified `λ = Λ√L` vs `2k`-order Suzuki theorem**: when `λ = Λ√L`, the ratio
of qDRIFT to `(2k)`-order random Suzuki equals `(2 / L) · (Λt / ε)^{1 - 1/(2k)}`, so for
any fixed `(k, Λ, t, ε)` qDRIFT strictly beats both random and deterministic `(2k)`-order
Suzuki once `L > 2 (Λt / ε)^{1 - 1/(2k)}`, and the ratio tends to `0` as `L → ∞`. -/
theorem qdrift_sqrt_beats_suzuki_for_large_L {k : ℕ} (hk : 1 ≤ k)
    {Lam t eps : ℝ} (hLam : 0 < Lam) (ht : 0 < t) (heps : 0 < eps) :
    (∀ L : ℕ, 1 ≤ L →
      qdriftGateCount (Lam * Real.sqrt (L : ℝ)) t eps / randomSuzukiGateCount k L Lam t eps =
        (2 / (L : ℝ)) * (Lam * t / eps) ^ (1 - (1 : ℝ) / (2 * (k : ℝ)))) ∧
    (∀ L : ℕ, 1 ≤ L →
      2 * (Lam * t / eps) ^ (1 - (1 : ℝ) / (2 * (k : ℝ))) < (L : ℝ) →
      qdriftGateCount (Lam * Real.sqrt (L : ℝ)) t eps < randomSuzukiGateCount k L Lam t eps ∧
      qdriftGateCount (Lam * Real.sqrt (L : ℝ)) t eps < detSuzukiGateCount k L Lam t eps) ∧
    Tendsto (fun L : ℕ =>
      qdriftGateCount (Lam * Real.sqrt (L : ℝ)) t eps / randomSuzukiGateCount k L Lam t eps)
      atTop (nhds 0) := by
  have hratio : ∀ L : ℕ, 1 ≤ L →
      qdriftGateCount (Lam * Real.sqrt (L : ℝ)) t eps / randomSuzukiGateCount k L Lam t eps =
        (2 / (L : ℝ)) * (Lam * t / eps) ^ (1 - (1 : ℝ) / (2 * (k : ℝ))) := by
    intro L hL
    have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hL
    rw [qdriftGateCount_lamLambdaSqrtL hLpos.le, randomSuzukiGateCount]
    have hLt : 0 < Lam * t := mul_pos hLam ht
    have hpow_num : (Lam * t) ^ 2 / (Lam * t) ^ (1 + (1 : ℝ) / (2 * k)) =
        (Lam * t) ^ (1 - (1 : ℝ) / (2 * k)) := by
      have h2 : (Lam * t) ^ 2 = (Lam * t) ^ (2 : ℝ) := (Real.rpow_two _).symm
      rw [h2, ← Real.rpow_sub hLt]; congr 1; ring
    rw [Real.div_rpow hLt.le heps.le, ← hpow_num]
    have h1 : 0 < (Lam * t) ^ (1 + (1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos hLt _
    have h2 : 0 < eps ^ ((1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos heps _
    have heps_sub : eps ^ (1 - (1 : ℝ) / (2 * k)) = eps / eps ^ ((1 : ℝ) / (2 * k)) := by
      rw [Real.rpow_sub heps, Real.rpow_one]
    rw [heps_sub]
    field_simp [hLpos.ne', heps.ne', h1.ne', h2.ne']
  refine ⟨hratio, ?_, ?_⟩
  · intro L hL hbig
    have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hL
    have hsuz_pos : 0 < randomSuzukiGateCount k L Lam t eps := by
      unfold randomSuzukiGateCount
      have : 0 < (Lam * t) ^ (1 + (1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos (mul_pos hLam ht) _
      have : 0 < eps ^ ((1 : ℝ) / (2 * k)) := Real.rpow_pos_of_pos heps _
      positivity
    have hlt1 : qdriftGateCount (Lam * Real.sqrt (L : ℝ)) t eps /
        randomSuzukiGateCount k L Lam t eps < 1 := by
      rw [hratio L hL]
      have : (2 / (L : ℝ)) * (Lam * t / eps) ^ (1 - (1 : ℝ) / (2 * (k : ℝ))) =
          (2 * (Lam * t / eps) ^ (1 - (1 : ℝ) / (2 * (k : ℝ)))) / (L : ℝ) := by ring
      rw [this, div_lt_one hLpos]
      exact hbig
    have hrand : qdriftGateCount (Lam * Real.sqrt (L : ℝ)) t eps < randomSuzukiGateCount k L Lam t eps :=
      (div_lt_one hsuz_pos).mp hlt1
    have hdet := (product_formula_L_sq_barrier hk hL hLam ht heps).2.1
    exact ⟨hrand, hrand.trans_le hdet⟩
  · set C : ℝ := 2 * (Lam * t / eps) ^ (1 - (1 : ℝ) / (2 * (k : ℝ)))
    have hlim : Tendsto (fun L : ℕ => C / (L : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with L hL
    rw [hratio L hL]
    dsimp [C]; ring

/-! ## Appendix E: Exact small-`P_f` limits for Eqs. (E14) and (E28) -/

/-- **Appendix E, Eq. (E13)–(E14) small-`P_f` limit**:
`P_f³ · X(2 P_f / 3, P_f / 6)² → 27 / 2` as `P_f → 0⁺`. -/
theorem qdrift_peX_sq_smallPf_tendsto :
    Tendsto (fun Pf : ℝ => Pf ^ 3 * peX (2 * Pf / 3) (Pf / 6) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (27 / 2)) := by
  have hcont : Tendsto (fun Pf : ℝ => (27 / 2 : ℝ) * (1 + 2 * Pf / 3) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (27 / 2)) := by
    have h : Continuous (fun Pf : ℝ => (27 / 2 : ℝ) * (1 + 2 * Pf / 3) ^ 2) := by fun_prop
    have h0 := (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h0
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Pf hPf
  have hPf' : (0 : ℝ) < Pf := hPf
  rw [peX_sq_at_two_thirds hPf']
  field_simp [hPf'.ne']

/-- **Appendix E, Eq. (E14) small-`P_f` coefficient limit**: the normalized E14 upper bound
converges to `27 π² / 2 ≈ 133.24` as `P_f → 0⁺`. -/
theorem qdrift_pe_E14_smallPf_limit {lam deltaE : ℝ} (hlam : 0 < lam) (hdelta : 0 < deltaE) :
    Tendsto (fun Pf : ℝ =>
        (deltaE ^ 2 * Pf ^ 3 / lam ^ 2) *
          ((Real.pi ^ 2 * lam ^ 2 / deltaE ^ 2) * peX (2 * Pf / 3) (Pf / 6) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (27 * Real.pi ^ 2 / 2)) := by
  have h := qdrift_peX_sq_smallPf_tendsto.const_mul (Real.pi ^ 2)
  have htarget : Real.pi ^ 2 * (27 / 2) = 27 * Real.pi ^ 2 / 2 := by ring
  rw [htarget] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Pf _
  field_simp [hlam.ne', hdelta.ne']

/-- **Appendix E, Eq. (E25) small-`P_f` limit**:
`P_f² · √(trotterYBracket (3 P_f / 4) P_f) → √(512 / 27) ≈ 4.35` as `P_f → 0⁺`. -/
theorem trotter_peY_smallPf_tendsto :
    Tendsto (fun Pf : ℝ => Pf ^ 2 * Real.sqrt (trotterYBracket (3 * Pf / 4) Pf))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (512 / 27))) := by
  have hcont : Tendsto (fun Pf : ℝ =>
      Real.sqrt (512 / 27) * ((1 + 3 * Pf / 4) * Real.sqrt (1 + 3 * Pf / 4)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (512 / 27))) := by
    have h : Continuous (fun Pf : ℝ =>
        Real.sqrt (512 / 27) * ((1 + 3 * Pf / 4) * Real.sqrt (1 + 3 * Pf / 4))) := by fun_prop
    have h0 := (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h0
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Pf hPf
  have hPf' : (0 : ℝ) < Pf := hPf
  rw [trotterY_sqrt_at_three_quarters hPf']
  field_simp [hPf'.ne']

/-- **Appendix E, Eq. (E28) small-`P_f` coefficient limit**: the normalized E28 upper bound
converges to the self-consistent constant `4 √(512/27) π^{3/2} ≈ 97` (which is `√2` times
the printed `69` of Eq. (E28), cf. `e002`). -/
theorem trotter_pe_E28_smallPf_limit {L : ℕ} (hL : 1 ≤ L) {Lam deltaE : ℝ}
    (hLam : 0 < Lam) (hdelta : 0 < deltaE) :
    Tendsto (fun Pf : ℝ =>
        (deltaE * Real.sqrt deltaE * Pf ^ 2 / ((L : ℝ) ^ 2 * (Lam * Real.sqrt Lam))) *
          (4 * Real.sqrt (512 / 27) * ((1 + 3 * Pf / 4) * Real.sqrt (1 + 3 * Pf / 4)) *
            (L : ℝ) ^ 2 * (Real.pi * Real.sqrt Real.pi) *
              (Lam * Real.sqrt Lam) / (deltaE * Real.sqrt deltaE * Pf ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 * Real.sqrt (512 / 27) * (Real.pi * Real.sqrt Real.pi))) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hL
  have hcont : Tendsto (fun Pf : ℝ =>
      4 * Real.sqrt (512 / 27) * (Real.pi * Real.sqrt Real.pi) *
        ((1 + 3 * Pf / 4) * Real.sqrt (1 + 3 * Pf / 4)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 * Real.sqrt (512 / 27) * (Real.pi * Real.sqrt Real.pi))) := by
    have h : Continuous (fun Pf : ℝ =>
        4 * Real.sqrt (512 / 27) * (Real.pi * Real.sqrt Real.pi) *
          ((1 + 3 * Pf / 4) * Real.sqrt (1 + 3 * Pf / 4))) := by fun_prop
    have h0 := (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h0
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Pf hPf
  have hPf' : (0 : ℝ) < Pf := hPf
  have hsd : 0 < Real.sqrt deltaE := Real.sqrt_pos.mpr hdelta
  have hsL : 0 < Real.sqrt Lam := Real.sqrt_pos.mpr hLam
  field_simp [hLpos.ne', hLam.ne', hdelta.ne', hPf'.ne', hsd.ne', hsL.ne']

end Qatlib.Papers.RandCompiler19.SimCompare.AsymptoticCrossover
