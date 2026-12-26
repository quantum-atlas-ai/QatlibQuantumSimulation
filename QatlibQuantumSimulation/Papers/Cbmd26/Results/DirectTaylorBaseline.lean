/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QatlibQuantumSimulation.Papers.Cbmd26.Algorithms.SeparateOracleBridge
public import QatlibQuantumSimulation.Papers.Cbmd26.Algorithms.CosineQueryBudget
public import QatlibQuantumSimulation.Papers.Cbmd26.Results.CosineSecondOrderPaper

@[expose] public section

/-!
# Cost of the direct Taylor–LCU baseline (Appendix D.7, Eqs. D30–D33)

Formalizes Appendix D.7 of Wang et al., *Quantum algorithms for linear differential equations
via contour-based matrix decomposition* (arXiv:2511.10267v4, pp. 35–36, Eqs. D30–D33):

1. **Two-term LCU block-encoding of `A / (‖L‖ + ‖H‖)`**: builds a prepared circuit word
   `directTaylorABlockWord` from the two supplied exact block-encodings of `L / βL` and
   `H / βH` using `1` query to `controlOracle UH`, `1` query to `controlOracle UL`, and `5`
   fixed gates (`O(1)` oracle calls), realizing an exact block-encoding of `A = L + i H`
   with normalization `βL + βH`.
2. **Full scalar absolute-coefficient sums & Pochhammer comparisons (Eq. D30)**: establishes
   the exact scalar absolute-coefficient sums `cosh(t √(‖L‖+‖H‖))`, `I₀(t √(‖L‖+‖H‖))`, and
   `₀F₁(; 2/3; (‖L‖+‖H‖) t³ / 9)` for wave, Bessel, and normalized Airy, and proves the
   exact Pochhammer ratios `(1/2)_n / (1)_n ≤ 1` and `(1/2)_n / (2/3)_n ≤ 1` against
   `x^{2n} / (2n)!` in the variable `x = τ √(‖L‖ + ‖H‖)`.
3. **Stirling tail bound, monomial degree (Eq. D31), retained sum, and wave matrix-query
   upper bound (Eqs. D32–D33)**: proves `x^{2n} / (2n)! ≤ e^{-2n}` for `2n ≥ e² x`, derives
   the truncation degree `M = O(1 + τ √(‖L‖+‖H‖) + log(2 + 1/(εη)))` achieving omitted
   absolute-coefficient tail and operator error `≤ ε η / 8`, proves `full_sum ≥ ‖G(A)|ψ₀⟩‖ ≥ η`,
   `retained_sum ≥ (1 - ε/8) * full_sum`, and the wave matrix-query upper bound
   `O((‖u₀‖/‖u(t)‖) · cosh(t √(‖L‖+‖H‖)) · (1 + t √(‖L‖+‖H‖) + log(2 + ‖u₀‖/(ε ‖u(t)‖))))`.
4. **Explicit `2×2` exponential separation instance**: for `t = 1`, `H = I`,
   `L_n = diag((2πn)², ((2n+1)π)²)`, `|u₀⟩ = (1, 1)ᵀ / √2`, proves `κ ≤ 9/4 = O(1)`,
   `‖L_n‖ = ((2n+1)π)² = Θ(n²)`, `‖u(1)‖ / ‖u₀‖ → 1` as `n → ∞`, the CBMD wave matrix-query
   bound grows as `Õ(n)`, while the direct Taylor retained sum grows as `exp(Θ(n))`, the
   unamplified success probability decays as `exp(-Θ(n))`, and ordinary amplitude
   amplification (`success prob ≤ (2j + 1)² p`) requires `exp(Θ(n))` calls for constant
   success probability.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 600000

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.SignalPrimitive.HermitianQSVT
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing
open Qatlib.Foundations.CbmdAnalysis.Core.CBMD
open Qatlib.Papers.Cbmd26.Algorithms.CBMD
open Qatlib.Papers.Cbmd26.Results.CBMD

namespace Qatlib.Papers.Cbmd26.Results
namespace CBMD

open Matrix Complex
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

/-! ## Part 1: Two-term LCU block-encoding of `A / (‖L‖ + ‖H‖)` in `O(1)` queries -/

/-- Two-term LCU coefficients for `A = L + i H`: `1` on `false`, `i` on `true`. -/
def directTaylorACoefficients : Bool → ℂ := fun b => if b then Complex.I else 1

/-- Two-term LCU unitary encoding `A = L + i H` with normalization `βL + βH` from separate
block-encodings `UL` of `L` and `UH` of `H`. -/
noncomputable def directTaylorABlockUnitary {W : Type} [Fintype W] [DecidableEq W]
    (UL UH : Matrix W W ℂ) (βL βH : ℝ) : Matrix (Bool × W) (Bool × W) ℂ :=
  coefficientLCUUnitary
    (scaledLCUCoefficients directTaylorACoefficients (separateSampleScales βL βH))
    (separateOraclePair UL UH) false

/-- Prepared circuit word realizing `directTaylorABlockUnitary` using 1 query to `UH`,
1 query to `UL`, and 5 fixed gates. -/
noncomputable def directTaylorABlockWord {W : Type} [Fintype W] [DecidableEq W]
    (βL βH : ℝ) : List (PreparedStep (Bool × W)) :=
  let d := scaledLCUCoefficients directTaylorACoefficients (separateSampleScales βL βH)
  [.gate (prepareRegister (I := W) (coefficientPrepare d false))ᴴ,
   .gate (coefficientLabelPhase d), .dataForward, .gate controlFlip,
   .prepareForward, .gate controlFlip,
   .gate (prepareRegister (coefficientPrepare d false))]

/-- **Appendix D.7 (two-term LCU block-encoding of `A / (βL + βH)`)**:
Given exact separate block-encodings of `L` (scale `βL`) and `H` (scale `βH`),
`directTaylorABlockWord` builds an exact block-encoding of `A = L + i H` with scale `βL + βH`
(hence a projected unitary encoding of `A / (βL + βH)`) using exactly `1` query to each
supplied oracle and `5` fixed gates. -/
theorem direct_taylor_A_blockEncoding {W I : Type} [Fintype W] [DecidableEq W]
    [Fintype I] [DecidableEq I]
    (L H : Matrix I I ℂ) (UL UH : Matrix W W ℂ) (F : Matrix W I ℂ) (βL βH : ℝ)
    (hL : BlockEncoding L UL F F βL 0) (hH : BlockEncoding H UH F F βH 0) :
    BlockEncoding (L + Complex.I • H) (directTaylorABlockUnitary UL UH βL βH)
      (tagFrame false F) (tagFrame false F) (βL + βH) 0 ∧
    ProjectedUnitaryEncoding ((βL + βH)⁻¹ • (L + Complex.I • H))
      (directTaylorABlockUnitary UL UH βL βH) (tagFrame false F) (tagFrame false F) ∧
    evaluatePrepared (controlOracle UH) (controlOracle UL) (directTaylorABlockWord βL βH) =
      directTaylorABlockUnitary UL UH βL βH ∧
    preparedDataQueries (directTaylorABlockWord (W := W) βL βH) = 1 ∧
    preparedInputQueries (directTaylorABlockWord (W := W) βL βH) = 1 ∧
    preparedFixedGates (directTaylorABlockWord (W := W) βL βH) = 5 := by
  have hβL : 0 < βL := hL.normalization_pos
  have hβH : 0 < βH := hH.normalization_pos
  have hmass_eq : coefficientMass
      (scaledLCUCoefficients directTaylorACoefficients (separateSampleScales βL βH)) =
      βL + βH := by
    rw [(scaled_lcu_coefficient_mass directTaylorACoefficients
      (separateSampleScales βL βH) (by intro b; cases b <;> assumption)).1]
    simp [directTaylorACoefficients, separateSampleScales, Complex.norm_I, add_comm]
  have hmass : 0 < coefficientMass
      (scaledLCUCoefficients directTaylorACoefficients (separateSampleScales βL βH)) := by
    rw [hmass_eq]; positivity
  have hpair : ∀ b : Bool, BlockEncoding (if b then H else L)
      (separateOraclePair UL UH b) F F (separateSampleScales βL βH b) 0 := by
    intro b; cases b
    · exact hL
    · exact hH
  have hBE : BlockEncoding (L + Complex.I • H) (directTaylorABlockUnitary UL UH βL βH)
      (tagFrame false F) (tagFrame false F) (βL + βH) 0 := by
    have hh := scaled_approximate_lcu_encoding false (fun b : Bool => if b then H else L)
      (separateOraclePair UL UH) F F directTaylorACoefficients
      (separateSampleScales βL βH) (fun _ => 0) hpair hmass
    simpa [Fintype.sum_bool, directTaylorACoefficients, separateSampleScales,
      Complex.norm_I, directTaylorABlockUnitary, add_comm] using hh
  have heval : evaluatePrepared (controlOracle UH) (controlOracle UL)
      (directTaylorABlockWord βL βH) = directTaylorABlockUnitary UL UH βL βH := by
    let d := scaledLCUCoefficients directTaylorACoefficients (separateSampleScales βL βH)
    have hphase : coefficientLabelPhase d * select (separateOraclePair UL UH) =
        select (phaseAbsorbed d (separateOraclePair UL UH)) := by
      rw [coefficientLabelPhase, parallel_select_mul]
      congr 1; funext b; simp [phaseAbsorbed]
    have hselect : controlOracle UH * controlFlip * controlOracle UL * controlFlip =
        select (separateOraclePair UL UH) := by
      calc _ = controlOracle UH * (controlFlip * controlOracle UL * controlFlip) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            simp only [controlOracle]
            rw [controlFlip_select, parallel_select_mul]
            congr 1; funext b; cases b <;> simp [separateOraclePair]
    change (prepareRegister (coefficientPrepare d false))ᴴ *
      (coefficientLabelPhase d * (controlOracle UH * (controlFlip *
        (controlOracle UL * (controlFlip * (prepareRegister (coefficientPrepare d false) * 1)))))) = _
    simp only [Matrix.mul_one]
    rw [← Matrix.mul_assoc (controlOracle UH), ← Matrix.mul_assoc
      (controlOracle UH * controlFlip), ← Matrix.mul_assoc
      (controlOracle UH * controlFlip * controlOracle UL), hselect,
      ← Matrix.mul_assoc (coefficientLabelPhase d), hphase]
    exact (Matrix.mul_assoc _ _ _).symm
  exact ⟨hBE, exact_blockEncoding_normalized hBE, heval, rfl, rfl, rfl⟩

/-! ## Part 2: Eq. (D30) scalar absolute-coefficient sums and Pochhammer comparisons -/

/-- The `n`-th nonnegative real scalar Taylor coefficient `c_n(t)` of the wave, Bessel `J₀`,
or normalized Airy propagator in powers of `(-A)^n`. -/
noncomputable def taylorAbsCoeff (kind : SecondOrderFamily) (t : ℝ) (n : ℕ) : ℝ :=
  match kind with
  | .wave => t ^ (2 * n) / ((2 * n).factorial : ℝ)
  | .bessel => (t ^ 2 / 4) ^ n / ((n.factorial : ℝ) ^ 2)
  | .airy => airySeriesCoefficient n * t ^ (3 * n)

/-- Full scalar absolute-coefficient sum `∑_{n=0}^∞ c_n(t) β^n` (Eq. D30). -/
noncomputable def taylorFullAbsSum (kind : SecondOrderFamily) (β t : ℝ) : ℝ :=
  ∑' n : ℕ, taylorAbsCoeff kind t n * β ^ n

/-- Retained partial scalar absolute-coefficient sum `∑_{n < M} c_n(t) β^n`. -/
noncomputable def taylorRetainedAbsSum (kind : SecondOrderFamily) (β t : ℝ) (M : ℕ) : ℝ :=
  ∑ n ∈ Finset.range M, taylorAbsCoeff kind t n * β ^ n

/-- Omitted scalar absolute-coefficient tail `∑_{n ≥ M} c_n(t) β^n`. -/
noncomputable def taylorTailAbsSum (kind : SecondOrderFamily) (β t : ℝ) (M : ℕ) : ℝ :=
  ∑' n : ℕ, taylorAbsCoeff kind t (n + M) * β ^ (n + M)

/-- Degree-`< M` direct Taylor polynomial `G_M(A) = ∑_{n < M} c_n(t) (-A)^n`. -/
noncomputable def taylorPartialPropagator {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    (kind : SecondOrderFamily) (A : E) (t : ℝ) (M : ℕ) : E :=
  match kind with
  | .wave => ∑ n ∈ Finset.range M, (((2 * n).factorial : ℂ)⁻¹) • (-((t : ℂ) ^ 2) • A) ^ n
  | .bessel => ∑ n ∈ Finset.range M, (((n.factorial : ℂ)⁻¹) ^ 2) • ((-((t : ℂ) ^ 2) / 4) • A) ^ n
  | .airy => ∑ n ∈ Finset.range M, (airySeriesCoefficient n : ℂ) • (-((t : ℂ) ^ 3) • A) ^ n

/-- Factorial–Pochhammer identity `(2 n)! = 4^n · n! · (1/2)_n`. -/
private lemma two_mul_factorial_eq_pochhammer (n : ℕ) :
    ((2 * n).factorial : ℝ) = (4 : ℝ) ^ n * (n.factorial : ℝ) * (ascPochhammer ℝ n).eval (1 / 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul, ih, pow_succ, Nat.factorial_succ, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma ascPochhammer_nonneg_of_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ihm (by positivity)

private lemma ascPochhammer_mono_nonneg (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity)
      (le_trans (ascPochhammer_nonneg_of_nonneg k ha) ih)

private lemma ascPochhammer_eval_one (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

/-- **Source Appendix D.7, Eq. (D30) & Pochhammer comparisons**:
For `β ≥ 0` and `t ≥ 0`, setting `x = secondOrderTimeScale kind t * √β`:
1. Wave full sum equals `cosh(t √β)`;
2. Bessel full sum equals `I₀(t √β) = ∑_n ((t √β / 2)^n / n!)²`;
3. Normalized Airy full sum equals `₀F₁(; 2/3; β t³ / 9) = ∑_n (β t³ / 9)^n / (n! (2/3)_n)`;
4. For every `n`, the Bessel and Airy terms equal `(1/2)_n / (1)_n` and `(1/2)_n / (2/3)_n`
   times `x^{2n} / (2n)!`, with both Pochhammer ratios `≤ 1`;
5. Hence for all three families, `taylorAbsCoeff kind t n * β^n ≤ x^{2n} / (2n)!` and
   `taylorFullAbsSum kind β t ≤ cosh x`. -/
theorem direct_taylor_eq_D30_and_pochhammer_ratios (β t : ℝ) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    taylorFullAbsSum .wave β t = Real.cosh (t * Real.sqrt β) ∧
    taylorFullAbsSum .bessel β t =
      ∑' n : ℕ, ((t * Real.sqrt β / 2) ^ n / (n.factorial : ℝ)) ^ 2 ∧
    taylorFullAbsSum .airy β t =
      ∑' n : ℕ, (β * t ^ 3 / 9) ^ n / ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (2 / 3)) ∧
    (∀ n : ℕ,
      let x := secondOrderTimeScale .bessel t * Real.sqrt β
      taylorAbsCoeff .bessel t n * β ^ n =
        ((ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval 1) *
          (x ^ (2 * n) / ((2 * n).factorial : ℝ)) ∧
      (ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval 1 ≤ 1) ∧
    (∀ n : ℕ,
      let x := secondOrderTimeScale .airy t * Real.sqrt β
      taylorAbsCoeff .airy t n * β ^ n =
        ((ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval (2 / 3)) *
          (x ^ (2 * n) / ((2 * n).factorial : ℝ)) ∧
      (ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval (2 / 3) ≤ 1) ∧
    (∀ (kind : SecondOrderFamily) (n : ℕ),
      let x := secondOrderTimeScale kind t * Real.sqrt β
      taylorAbsCoeff kind t n * β ^ n ≤ x ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
  have hwave : taylorFullAbsSum .wave β t = Real.cosh (t * Real.sqrt β) := by
    unfold taylorFullAbsSum taylorAbsCoeff
    rw [← (Real.hasSum_cosh (t * Real.sqrt β)).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [mul_pow, pow_mul (Real.sqrt β), Real.sq_sqrt hβ, div_mul_eq_mul_div]
  have hbessel : taylorFullAbsSum .bessel β t =
      ∑' n : ℕ, ((t * Real.sqrt β / 2) ^ n / (n.factorial : ℝ)) ^ 2 := by
    unfold taylorFullAbsSum
    refine tsum_congr fun n => ?_
    dsimp only [taylorAbsCoeff]
    rw [div_pow ((t * Real.sqrt β / 2) ^ n), ← pow_mul _ n 2, mul_comm n 2, pow_mul _ 2 n,
      div_pow (t * Real.sqrt β) 2 2, mul_pow t (Real.sqrt β) 2, Real.sq_sqrt hβ,
      show (2 : ℝ) ^ 2 = 4 by norm_num, div_pow (t ^ 2 * β) 4 n, mul_pow (t ^ 2) β n,
      div_pow (t ^ 2) 4 n]
    ring
  have hairy : taylorFullAbsSum .airy β t =
      ∑' n : ℕ, (β * t ^ 3 / 9) ^ n / ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (2 / 3)) := by
    unfold taylorFullAbsSum
    refine tsum_congr fun n => ?_
    dsimp only [taylorAbsCoeff, airySeriesCoefficient]
    rw [pow_mul t 3 n, div_pow, mul_pow, mul_inv, mul_inv]
    ring
  have hbessel_ratio : ∀ n : ℕ,
      let x := secondOrderTimeScale .bessel t * Real.sqrt β
      taylorAbsCoeff .bessel t n * β ^ n =
        ((ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval 1) *
          (x ^ (2 * n) / ((2 * n).factorial : ℝ)) ∧
      (ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval 1 ≤ 1 := by
    intro n x
    have hfac := two_mul_factorial_eq_pochhammer n
    have hp1 : 0 < (ascPochhammer ℝ n).eval (1 : ℝ) := by
      rw [ascPochhammer_eval_one]; exact_mod_cast Nat.factorial_pos n
    have hp12 : 0 < (ascPochhammer ℝ n).eval (1 / 2 : ℝ) :=
      ascPochhammer_pos n (1 / 2) (by norm_num)
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    refine ⟨?_, ?_⟩
    · dsimp only [taylorAbsCoeff, x, secondOrderTimeScale]
      rw [hfac, ascPochhammer_eval_one, mul_pow, pow_mul (Real.sqrt β), Real.sq_sqrt hβ,
        pow_mul t 2 n, div_pow]
      field_simp [hfn, hp12.ne']
    · exact (div_le_one hp1).mpr (ascPochhammer_mono_nonneg n (by norm_num) (by norm_num))
  have hairy_ratio : ∀ n : ℕ,
      let x := secondOrderTimeScale .airy t * Real.sqrt β
      taylorAbsCoeff .airy t n * β ^ n =
        ((ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval (2 / 3)) *
          (x ^ (2 * n) / ((2 * n).factorial : ℝ)) ∧
      (ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval (2 / 3) ≤ 1 := by
    intro n x
    have hfac := two_mul_factorial_eq_pochhammer n
    have hp23 : 0 < (ascPochhammer ℝ n).eval (2 / 3 : ℝ) :=
      ascPochhammer_pos n (2 / 3) (by norm_num)
    have hp12 : 0 < (ascPochhammer ℝ n).eval (1 / 2 : ℝ) :=
      ascPochhammer_pos n (1 / 2) (by norm_num)
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hxsq : x ^ 2 = (4 / 9 : ℝ) * t ^ 3 * β := by
      dsimp only [x, secondOrderTimeScale, airyTimeScale]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hβ]
      ring
    refine ⟨?_, ?_⟩
    · dsimp only [taylorAbsCoeff, airySeriesCoefficient]
      rw [hfac, pow_mul x 2 n, hxsq, mul_pow, mul_pow, div_pow, pow_mul t 3 n]
      field_simp [hfn, hp12.ne', hp23.ne']
    · exact (div_le_one hp23).mpr (ascPochhammer_mono_nonneg n (by norm_num) (by norm_num))
  have hall : ∀ (kind : SecondOrderFamily) (n : ℕ),
      let x := secondOrderTimeScale kind t * Real.sqrt β
      taylorAbsCoeff kind t n * β ^ n ≤ x ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    intro kind n x
    cases kind with
    | wave =>
      dsimp only [taylorAbsCoeff, x, secondOrderTimeScale]
      rw [mul_pow, pow_mul (Real.sqrt β), Real.sq_sqrt hβ, div_mul_eq_mul_div]
    | bessel =>
      have hr := hbessel_ratio n
      have hnn : 0 ≤ x ^ (2 * n) / ((2 * n).factorial : ℝ) :=
        div_nonneg (by rw [pow_mul]; positivity) (by positivity)
      rw [hr.1]
      exact (mul_le_mul_of_nonneg_right hr.2 hnn).trans_eq (one_mul _)
    | airy =>
      have hr := hairy_ratio n
      have hnn : 0 ≤ x ^ (2 * n) / ((2 * n).factorial : ℝ) :=
        div_nonneg (by rw [pow_mul]; positivity) (by positivity)
      rw [hr.1]
      exact (mul_le_mul_of_nonneg_right hr.2 hnn).trans_eq (one_mul _)
  exact ⟨hwave, hbessel, hairy, hbessel_ratio, hairy_ratio, hall⟩

/-! ## Part 3: Stirling bound, monomial degree (D31), retained sum, and wave queries (D32–D33) -/

/-- Elementary Stirling factorial lower bound `k! ≥ (k / e)^k`, yielding
`x^k / k! ≤ e^{-k}` whenever `k ≥ e² x` (`x ≥ 0`). -/
theorem stirling_monomial_tail_le_exp (x : ℝ) (hx : 0 ≤ x) (k : ℕ)
    (hk : Real.exp 2 * x ≤ (k : ℝ)) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp (-(k : ℝ)) := by
  cases k with
  | zero => simp
  | succ m =>
    have hk_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hterm_le_exp : ((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
        Real.exp ((m + 1 : ℕ) : ℝ) :=
      Real.pow_div_factorial_le_exp ((m + 1 : ℕ) : ℝ) hk_pos.le (m + 1)
    have hfac_ge : (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) ≤ ((m + 1).factorial : ℝ) := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))).mp hterm_le_exp
      linarith
    have hratio : x / (((m + 1 : ℕ) : ℝ) / Real.exp 1) ≤ Real.exp (-1) := by
      rw [div_div_eq_mul_div, div_le_iff₀ hk_pos, Real.exp_neg]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h1 : Real.exp 1 * x ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1)⁻¹ := by
        rw [le_mul_inv_iff₀ (Real.exp_pos 1), mul_comm, ← mul_assoc, ← he2]
        exact hk
      linarith
    have hbase_pos : 0 < (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
    calc x ^ (m + 1) / ((m + 1).factorial : ℝ)
        ≤ x ^ (m + 1) / (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) :=
          div_le_div_of_nonneg_left (by positivity) hbase_pos hfac_ge
      _ = (x / (((m + 1 : ℕ) : ℝ) / Real.exp 1)) ^ (m + 1) := (div_pow _ _ _).symm
      _ ≤ (Real.exp (-1)) ^ (m + 1) := pow_le_pow_left₀ (by positivity) hratio (m + 1)
      _ = Real.exp (-((m + 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Concrete monomial truncation degree for Eq. (D31):
`M = ⌈(e² x + log(16 / (ε η))) / 2⌉₊` with `x = τ √β`. -/
noncomputable def directTaylorDegree (kind : SecondOrderFamily) (β t ε η : ℝ) : ℕ :=
  ⌈(Real.exp 2 * (secondOrderTimeScale kind t * Real.sqrt β) +
      max 0 (Real.log (16 / (ε * η)))) / 2⌉₊

private lemma summable_taylor_abs (kind : SecondOrderFamily) (β t : ℝ) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    Summable (fun n : ℕ => taylorAbsCoeff kind t n * β ^ n) := by
  have hall := (direct_taylor_eq_D30_and_pochhammer_ratios β t hβ ht).2.2.2.2.2 kind
  have hnn : ∀ n : ℕ, 0 ≤ taylorAbsCoeff kind t n * β ^ n := fun n => by
    cases kind
    · dsimp [taylorAbsCoeff]; positivity
    · dsimp [taylorAbsCoeff]; positivity
    · dsimp [taylorAbsCoeff]; exact mul_nonneg (mul_nonneg (airySeriesCoefficient_pos n).le (by positivity)) (by positivity)
  exact Summable.of_nonneg_of_le hnn hall
    (Real.hasSum_cosh (secondOrderTimeScale kind t * Real.sqrt β)).summable

/-- **Source Appendix D.7, Eqs. (D31)–(D33)**:
For any `kind : SecondOrderFamily`, `t > 0`, matrices `L, H` with `β = ‖L‖ + ‖H‖`,
normalized input `|ψ₀⟩`, `0 < ε ≤ 1`, and `0 < η ≤ ‖G(L + i H) |ψ₀⟩‖`, setting
`M = directTaylorDegree kind β t ε η`:
1. `M` satisfies the Eq. (D31) linear-plus-log bound
   `M ≤ (e² / 2) τ √(‖L‖ + ‖H‖) + (1/2) log(16 / (ε η)) + 1`;
2. The omitted scalar absolute-coefficient sum `taylorTailAbsSum kind β t M` is at most
   `ε η / 8`, and hence the operator error `‖G(A) - G_M(A)‖ ≤ ε η / 8`;
3. `taylorFullAbsSum kind β t ≥ ‖G(A) |ψ₀⟩‖ ≥ η` and
   `taylorRetainedAbsSum kind β t M ≥ (1 - ε / 8) * taylorFullAbsSum kind β t`;
4. Unamplified output-norm error: `|‖G_M(A) |ψ₀⟩‖ - ‖G(A) |ψ₀⟩‖| ≤ ε η / 8`;
5. Wave matrix-query upper bound (Eqs. D32–D33): for `kind = .wave`,
   `(taylorRetainedAbsSum .wave β t M / η) * (M + 1) ≤
      (cosh(t √β) / η) * (e² t √β + log(16 / (ε η)) + 2)`. -/
theorem direct_taylor_baseline_eqs_D31_to_D33 {I : Type} [Fintype I] [DecidableEq I]
    (kind : SecondOrderFamily) (L H : Matrix I I ℂ) (t ε η : ℝ)
    (ht : 0 < t) (hε : 0 < ε) (_hε1 : ε ≤ 1) (hη : 0 < η)
    (ψ₀ : QState I) (hψ₀ : Normalized ψ₀)
    (hη_le : η ≤ ‖stateVector (secondOrderPropagator kind (L + Complex.I • H) t *ᵥ ψ₀)‖) :
    let A := L + Complex.I • H
    let β := ‖L‖ + ‖H‖
    let τ := secondOrderTimeScale kind t
    let M := directTaylorDegree kind β t ε η
    (M : ℝ) ≤ (Real.exp 2 / 2) * (τ * Real.sqrt β) +
        (1 / 2) * max 0 (Real.log (16 / (ε * η))) + 1 ∧
    taylorTailAbsSum kind β t M ≤ ε * η / 8 ∧
    ‖secondOrderPropagator kind A t - taylorPartialPropagator kind A t M‖ ≤ ε * η / 8 ∧
    η ≤ taylorFullAbsSum kind β t ∧
    (1 - ε / 8) * taylorFullAbsSum kind β t ≤ taylorRetainedAbsSum kind β t M ∧
    |‖stateVector (taylorPartialPropagator kind A t M *ᵥ ψ₀)‖ -
        ‖stateVector (secondOrderPropagator kind A t *ᵥ ψ₀)‖| ≤ ε * η / 8 ∧
    (kind = .wave →
      (taylorRetainedAbsSum .wave β t M / η) * ((M : ℝ) + 1) ≤
        (Real.cosh (t * Real.sqrt β) / η) *
          (Real.exp 2 * (t * Real.sqrt β) + max 0 (Real.log (16 / (ε * η))) + 2)) := by
  intro A β τ M
  have hβ_nn : 0 ≤ β := add_nonneg (norm_nonneg L) (norm_nonneg H)
  have hA_le_β : ‖A‖ ≤ β := by
    calc ‖L + Complex.I • H‖
        ≤ ‖L‖ + ‖Complex.I • H‖ := norm_add_le _ _
      _ = ‖L‖ + ‖H‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hτ_nn : 0 ≤ τ := secondOrderTimeScale_nonneg kind ht.le
  set x : ℝ := τ * Real.sqrt β
  have hx_nn : 0 ≤ x := mul_nonneg hτ_nn (Real.sqrt_nonneg β)
  have harg_nn : 0 ≤ (Real.exp 2 * x + max 0 (Real.log (16 / (ε * η)))) / 2 := by positivity
  have hM_le : (M : ℝ) ≤ (Real.exp 2 / 2) * x + (1 / 2) * max 0 (Real.log (16 / (ε * η))) + 1 := by
    have hc := (Nat.ceil_lt_add_one harg_nn).le
    dsimp only [M, directTaylorDegree]
    linarith
  have h2M_ge : Real.exp 2 * x + max 0 (Real.log (16 / (ε * η))) ≤ 2 * (M : ℝ) := by
    have hc := Nat.le_ceil ((Real.exp 2 * x + max 0 (Real.log (16 / (ε * η)))) / 2)
    dsimp only [M, directTaylorDegree]
    linarith
  have hsum_abs := summable_taylor_abs kind β t hβ_nn ht.le
  have htail_le : taylorTailAbsSum kind β t M ≤ ε * η / 8 := by
    have hterm : ∀ k : ℕ,
        taylorAbsCoeff kind t (k + M) * β ^ (k + M) ≤
          Real.exp (-(2 * (M : ℝ))) * (Real.exp (-2)) ^ k := by
      intro k
      have h1 := (direct_taylor_eq_D30_and_pochhammer_ratios β t hβ_nn ht.le).2.2.2.2.2 kind (k + M)
      have hge : Real.exp 2 * x ≤ ((2 * (k + M) : ℕ) : ℝ) := by
        push_cast
        have : 0 ≤ max 0 (Real.log (16 / (ε * η))) := le_max_left _ _
        linarith
      have h2 := stirling_monomial_tail_le_exp x hx_nn (2 * (k + M)) hge
      calc taylorAbsCoeff kind t (k + M) * β ^ (k + M)
          ≤ x ^ (2 * (k + M)) / ((2 * (k + M)).factorial : ℝ) := h1
        _ ≤ Real.exp (-((2 * (k + M) : ℕ) : ℝ)) := h2
        _ = Real.exp (-(2 * (M : ℝ))) * (Real.exp (-2)) ^ k := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; push_cast; ring
    have hgeom_lt : Real.exp (-2 : ℝ) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    have hsum_geom : Summable (fun k : ℕ => Real.exp (-(2 * (M : ℝ))) * (Real.exp (-2)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt).mul_left _
    have hsum_shift : Summable (fun k : ℕ => taylorAbsCoeff kind t (k + M) * β ^ (k + M)) :=
      (summable_nat_add_iff M).mpr hsum_abs
    have htsum_geom : (∑' k : ℕ, Real.exp (-(2 * (M : ℝ))) * (Real.exp (-2)) ^ k) =
        Real.exp (-(2 * (M : ℝ))) * (1 - Real.exp (-2))⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt]
    have hinv_le : (1 - Real.exp (-2 : ℝ))⁻¹ ≤ 2 := by
      have he2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hexp_le : Real.exp (-(2 * (M : ℝ))) ≤ ε * η / 16 := by
      have hneg : -(2 * (M : ℝ)) ≤ -Real.log (16 / (ε * η)) := by
        have h1 : Real.log (16 / (ε * η)) ≤ max 0 (Real.log (16 / (ε * η))) := le_max_right _ _
        have h2 : 0 ≤ Real.exp 2 * x := by positivity
        linarith
      calc Real.exp (-(2 * (M : ℝ)))
          ≤ Real.exp (-Real.log (16 / (ε * η))) := Real.exp_le_exp.mpr hneg
        _ = (Real.exp (Real.log (16 / (ε * η))))⁻¹ := Real.exp_neg _
        _ = (16 / (ε * η))⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε * η / 16 := by field_simp
    calc taylorTailAbsSum kind β t M
        ≤ ∑' k : ℕ, Real.exp (-(2 * (M : ℝ))) * (Real.exp (-2)) ^ k :=
          hsum_shift.tsum_le_tsum hterm hsum_geom
      _ = Real.exp (-(2 * (M : ℝ))) * (1 - Real.exp (-2))⁻¹ := htsum_geom
      _ ≤ (ε * η / 16) * 2 := mul_le_mul hexp_le hinv_le (by positivity) (by positivity)
      _ = ε * η / 8 := by ring
  -- Helper: termwise norm bound for the matrix series
  have hop_err : ‖secondOrderPropagator kind A t - taylorPartialPropagator kind A t M‖ ≤
      ε * η / 8 := by
    have hsplit_and_bound : ∀ (f : ℕ → Matrix I I ℂ),
        (∀ n, ‖f n‖ ≤ taylorAbsCoeff kind t n * β ^ n) →
        ‖(∑' n : ℕ, f n) - ∑ n ∈ Finset.range M, f n‖ ≤ taylorTailAbsSum kind β t M := by
      intro f hf
      have hf_norm : Summable (fun n => ‖f n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf hsum_abs
      have hf_sum : Summable f := hf_norm.of_norm
      rw [← hf_sum.sum_add_tsum_nat_add M, add_sub_cancel_left]
      have hshift_norm : Summable (fun k => ‖f (k + M)‖) := (summable_nat_add_iff M).mpr hf_norm
      have hshift_abs : Summable (fun k => taylorAbsCoeff kind t (k + M) * β ^ (k + M)) :=
        (summable_nat_add_iff M).mpr hsum_abs
      exact (norm_tsum_le_tsum_norm hshift_norm).trans
        (hshift_norm.tsum_le_tsum (fun k => hf (k + M)) hshift_abs)
    have hpow_le : ∀ n : ℕ, ‖A ^ n‖ ≤ β ^ n := fun n => by
      induction n with
      | zero => simpa using (l2_norm_one_le (I := I))
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul ih hA_le_β (norm_nonneg A) (by positivity))
    refine (?_ : ‖secondOrderPropagator kind A t - taylorPartialPropagator kind A t M‖ ≤
      taylorTailAbsSum kind β t M).trans htail_le
    cases kind with
    | wave =>
      apply hsplit_and_bound
      intro n
      rw [norm_smul, norm_inv, Complex.norm_natCast, smul_pow, norm_smul, norm_pow, norm_neg,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ← pow_mul]
      calc (((2 * n).factorial : ℝ)⁻¹) * (t ^ (2 * n) * ‖A ^ n‖)
          ≤ (((2 * n).factorial : ℝ)⁻¹) * (t ^ (2 * n) * β ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow_le n) (by positivity)) (by positivity)
        _ = taylorAbsCoeff .wave t n * β ^ n := by dsimp [taylorAbsCoeff]; ring
    | bessel =>
      apply hsplit_and_bound
      intro n
      rw [norm_smul, norm_pow, norm_inv, Complex.norm_natCast, smul_pow, norm_smul, norm_pow,
        norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
        Complex.norm_ofNat]
      calc (((n.factorial : ℝ)⁻¹) ^ 2) * ((t ^ 2 / 4) ^ n * ‖A ^ n‖)
          ≤ (((n.factorial : ℝ)⁻¹) ^ 2) * ((t ^ 2 / 4) ^ n * β ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow_le n) (by positivity)) (by positivity)
        _ = taylorAbsCoeff .bessel t n * β ^ n := by dsimp [taylorAbsCoeff]; ring
    | airy =>
      apply hsplit_and_bound
      intro n
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (airySeriesCoefficient_pos n), smul_pow, norm_smul, norm_pow, norm_neg,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ← pow_mul]
      calc airySeriesCoefficient n * (t ^ (3 * n) * ‖A ^ n‖)
          ≤ airySeriesCoefficient n * (t ^ (3 * n) * β ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow_le n) (by positivity))
              (airySeriesCoefficient_pos n).le
        _ = taylorAbsCoeff .airy t n * β ^ n := by dsimp [taylorAbsCoeff]; ring
  have hnorm_G_le_full : ‖secondOrderPropagator kind A t‖ ≤ taylorFullAbsSum kind β t := by
    have hpow_le : ∀ n : ℕ, ‖A ^ n‖ ≤ β ^ n := fun n => by
      induction n with
      | zero => simpa using (l2_norm_one_le (I := I))
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul ih hA_le_β (norm_nonneg A) (by positivity))
    have hgen : ∀ (f : ℕ → Matrix I I ℂ),
        (∀ n, ‖f n‖ ≤ taylorAbsCoeff kind t n * β ^ n) →
        ‖∑' n : ℕ, f n‖ ≤ taylorFullAbsSum kind β t := fun f hf => by
      have hf_norm : Summable (fun n => ‖f n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf hsum_abs
      exact (norm_tsum_le_tsum_norm hf_norm).trans (hf_norm.tsum_le_tsum hf hsum_abs)
    cases kind with
    | wave =>
      apply hgen; intro n
      rw [norm_smul, norm_inv, Complex.norm_natCast, smul_pow, norm_smul, norm_pow, norm_neg,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ← pow_mul]
      calc (((2 * n).factorial : ℝ)⁻¹) * (t ^ (2 * n) * ‖A ^ n‖)
          ≤ (((2 * n).factorial : ℝ)⁻¹) * (t ^ (2 * n) * β ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow_le n) (by positivity)) (by positivity)
        _ = taylorAbsCoeff .wave t n * β ^ n := by dsimp [taylorAbsCoeff]; ring
    | bessel =>
      apply hgen; intro n
      rw [norm_smul, norm_pow, norm_inv, Complex.norm_natCast, smul_pow, norm_smul, norm_pow,
        norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
        Complex.norm_ofNat]
      calc (((n.factorial : ℝ)⁻¹) ^ 2) * ((t ^ 2 / 4) ^ n * ‖A ^ n‖)
          ≤ (((n.factorial : ℝ)⁻¹) ^ 2) * ((t ^ 2 / 4) ^ n * β ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow_le n) (by positivity)) (by positivity)
        _ = taylorAbsCoeff .bessel t n * β ^ n := by dsimp [taylorAbsCoeff]; ring
    | airy =>
      apply hgen; intro n
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (airySeriesCoefficient_pos n), smul_pow, norm_smul, norm_pow, norm_neg,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ← pow_mul]
      calc airySeriesCoefficient n * (t ^ (3 * n) * ‖A ^ n‖)
          ≤ airySeriesCoefficient n * (t ^ (3 * n) * β ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow_le n) (by positivity))
              (airySeriesCoefficient_pos n).le
        _ = taylorAbsCoeff .airy t n * β ^ n := by dsimp [taylorAbsCoeff]; ring
  have hψ_norm : ‖stateVector ψ₀‖ = 1 := by
    have hsq : ‖stateVector ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; exact hψ₀
    nlinarith [norm_nonneg (stateVector ψ₀)]
  have hvec_le : ∀ B : Matrix I I ℂ, ‖stateVector (B *ᵥ ψ₀)‖ ≤ ‖B‖ := fun B => by
    calc ‖stateVector (B *ᵥ ψ₀)‖
        ≤ ‖B‖ * ‖stateVector ψ₀‖ := stateVector_mulVec_norm_le B ψ₀
      _ = ‖B‖ := by rw [hψ_norm, mul_one]
  have hη_le_full : η ≤ taylorFullAbsSum kind β t :=
    hη_le.trans ((hvec_le _).trans hnorm_G_le_full)
  have hsplit_abs : taylorRetainedAbsSum kind β t M + taylorTailAbsSum kind β t M =
      taylorFullAbsSum kind β t :=
    hsum_abs.sum_add_tsum_nat_add M
  have hret_ge : (1 - ε / 8) * taylorFullAbsSum kind β t ≤ taylorRetainedAbsSum kind β t M := by
    have h1 : ε * η / 8 ≤ (ε / 8) * taylorFullAbsSum kind β t := by nlinarith
    linarith
  have hout_diff : |‖stateVector (taylorPartialPropagator kind A t M *ᵥ ψ₀)‖ -
      ‖stateVector (secondOrderPropagator kind A t *ᵥ ψ₀)‖| ≤ ε * η / 8 := by
    have hsub_vec : stateVector (taylorPartialPropagator kind A t M *ᵥ ψ₀) -
        stateVector (secondOrderPropagator kind A t *ᵥ ψ₀) =
        -stateVector ((secondOrderPropagator kind A t - taylorPartialPropagator kind A t M) *ᵥ ψ₀) := by
      ext i; simp [stateVector, Matrix.sub_mulVec]
    calc |‖stateVector (taylorPartialPropagator kind A t M *ᵥ ψ₀)‖ -
            ‖stateVector (secondOrderPropagator kind A t *ᵥ ψ₀)‖|
        ≤ ‖stateVector (taylorPartialPropagator kind A t M *ᵥ ψ₀) -
            stateVector (secondOrderPropagator kind A t *ᵥ ψ₀)‖ := abs_norm_sub_norm_le _ _
      _ = ‖stateVector ((secondOrderPropagator kind A t - taylorPartialPropagator kind A t M) *ᵥ ψ₀)‖ := by
            rw [hsub_vec, norm_neg]
      _ ≤ ‖secondOrderPropagator kind A t - taylorPartialPropagator kind A t M‖ := hvec_le _
      _ ≤ ε * η / 8 := hop_err
  refine ⟨hM_le, htail_le, hop_err, hη_le_full, hret_ge, hout_diff, ?_⟩
  intro hkind
  subst hkind
  have hret_le_full : taylorRetainedAbsSum .wave β t M ≤ taylorFullAbsSum .wave β t := by
    have htail_nn : 0 ≤ taylorTailAbsSum .wave β t M :=
      tsum_nonneg fun k => by dsimp [taylorAbsCoeff]; positivity
    linarith
  have hfull_cosh : taylorFullAbsSum .wave β t = Real.cosh (t * Real.sqrt β) :=
    (direct_taylor_eq_D30_and_pochhammer_ratios β t hβ_nn ht.le).1
  rw [hfull_cosh] at hret_le_full
  have hM1 : (M : ℝ) + 1 ≤ Real.exp 2 * (t * Real.sqrt β) + max 0 (Real.log (16 / (ε * η))) + 2 := by
    dsimp only [x, τ, secondOrderTimeScale] at hM_le
    have h1 : 0 ≤ Real.exp 2 * (t * Real.sqrt β) := by positivity
    have h2 : 0 ≤ max 0 (Real.log (16 / (ε * η))) := le_max_left _ _
    linarith
  have hret_nn : 0 ≤ taylorRetainedAbsSum .wave β t M :=
    Finset.sum_nonneg fun k _ => by dsimp [taylorAbsCoeff]; positivity
  exact mul_le_mul (div_le_div_of_nonneg_right hret_le_full hη.le) hM1 (by positivity) (by positivity)

/-! ## Part 4: Explicit `2×2` exponential separation instance (Appendix D.7, p. 36) -/

/-- The `2×2` Hermitian matrix `H = I` of the Appendix D.7 separation instance. -/
def sepH : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- The `2×2` positive-definite diagonal matrix `L_n = diag((2πn)², ((2n+1)π)²)`. -/
noncomputable def sepL (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(((2 * (n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ),
    ((((2 * (n : ℝ) + 1) * Real.pi) ^ 2 : ℝ) : ℂ)]

/-- Normalized initial state `|u₀⟩ = (1/√2, 1/√2)ᵀ`. -/
noncomputable def sepU0 : QState (Fin 2) :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]

/-- Explicit principal square root `w(a)` of `a² + i` for real `a > 0`:
`w(a) = √((√(a⁴ + 1) + a²)/2) + i √((√(a⁴ + 1) - a²)/2)`. -/
noncomputable def sqrtSqAddI (a : ℝ) : ℂ :=
  ⟨Real.sqrt ((Real.sqrt (a ^ 4 + 1) + a ^ 2) / 2),
   Real.sqrt ((Real.sqrt (a ^ 4 + 1) - a ^ 2) / 2)⟩

private lemma sqrtSqAddI_sq (a : ℝ) : sqrtSqAddI a ^ 2 = (a ^ 2 : ℂ) + Complex.I := by
  have hge : a ^ 2 ≤ Real.sqrt (a ^ 4 + 1) := by
    rw [Real.le_sqrt (sq_nonneg a) (by positivity)]; nlinarith
  have hre_nn : 0 ≤ (Real.sqrt (a ^ 4 + 1) + a ^ 2) / 2 := by positivity
  have him_nn : 0 ≤ (Real.sqrt (a ^ 4 + 1) - a ^ 2) / 2 := by linarith
  have hprod : Real.sqrt ((Real.sqrt (a ^ 4 + 1) + a ^ 2) / 2) *
      Real.sqrt ((Real.sqrt (a ^ 4 + 1) - a ^ 2) / 2) = 1 / 2 := by
    rw [← Real.sqrt_mul hre_nn]
    have hmul : ((Real.sqrt (a ^ 4 + 1) + a ^ 2) / 2) * ((Real.sqrt (a ^ 4 + 1) - a ^ 2) / 2) = 1 / 4 := by
      have hsq : Real.sqrt (a ^ 4 + 1) ^ 2 = a ^ 4 + 1 := Real.sq_sqrt (by positivity)
      nlinarith
    rw [hmul, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [sq (sqrtSqAddI a), sq (a : ℂ)]
  apply Complex.ext
  · simp only [sqrtSqAddI, Complex.mul_re, Complex.add_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [Real.mul_self_sqrt hre_nn, Real.mul_self_sqrt him_nn]
    ring
  · simp only [sqrtSqAddI, Complex.mul_im, Complex.add_im, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linarith [hprod]

private lemma norm_sqrtSqAddI_sub_le (a : ℝ) (ha : 1 ≤ a) :
    ‖sqrtSqAddI a - (a : ℂ)‖ ≤ 1 / a := by
  have hsq := sqrtSqAddI_sq a
  have hfac : (sqrtSqAddI a - (a : ℂ)) * (sqrtSqAddI a + (a : ℂ)) = Complex.I := by
    have : (sqrtSqAddI a - (a : ℂ)) * (sqrtSqAddI a + (a : ℂ)) = sqrtSqAddI a ^ 2 - (a : ℂ) ^ 2 := by ring
    rw [this, hsq]; ring
  have hre_ge : a ≤ (sqrtSqAddI a).re := by
    have hge : a ^ 2 ≤ Real.sqrt (a ^ 4 + 1) := by
      rw [Real.le_sqrt (sq_nonneg a) (by positivity)]; nlinarith
    have h1 : a ^ 2 ≤ (Real.sqrt (a ^ 4 + 1) + a ^ 2) / 2 := by linarith
    have h2 : Real.sqrt (a ^ 2) ≤ Real.sqrt ((Real.sqrt (a ^ 4 + 1) + a ^ 2) / 2) := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by linarith)] at h2
  have hadd_ge : 2 * a ≤ ‖sqrtSqAddI a + (a : ℂ)‖ := by
    calc 2 * a ≤ (sqrtSqAddI a).re + a := by linarith
      _ = (sqrtSqAddI a + (a : ℂ)).re := by simp
      _ ≤ |(sqrtSqAddI a + (a : ℂ)).re| := le_abs_self _
      _ ≤ ‖sqrtSqAddI a + (a : ℂ)‖ := Complex.abs_re_le_norm _
  have hprod_norm : ‖sqrtSqAddI a - (a : ℂ)‖ * ‖sqrtSqAddI a + (a : ℂ)‖ = 1 := by
    rw [← norm_mul, hfac, Complex.norm_I]
  have hpos : 0 < ‖sqrtSqAddI a + (a : ℂ)‖ := by linarith
  calc ‖sqrtSqAddI a - (a : ℂ)‖
      = 1 / ‖sqrtSqAddI a + (a : ℂ)‖ := by rw [eq_div_iff hpos.ne']; exact hprod_norm
    _ ≤ 1 / (2 * a) := div_le_div_of_nonneg_left zero_le_one (by linarith) hadd_ge
    _ ≤ 1 / a := div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)

private lemma wavePropagator_scalar_eq_cos (w : ℂ) :
    wavePropagator (w ^ 2) (1 : ℂ) = Complex.cos w := by
  unfold wavePropagator
  rw [Complex.cos, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have h1 : ∀ z : ℂ, Summable (fun n : ℕ => z ^ n / (n.factorial : ℂ)) := fun z => by
    have h0 := NormedSpace.expSeries_summable_of_mem_ball' (𝕂 := ℂ) z
      (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top z 0)
    exact h0.congr fun n => by simp [smul_eq_mul, div_eq_inv_mul]
  rw [show -w * Complex.I = -(w * Complex.I) by ring,
    ← (h1 (w * Complex.I)).tsum_add (h1 (-(w * Complex.I))), ← tsum_div_const]
  let g : ℕ → ℂ := fun m => ((w * Complex.I) ^ m / (m.factorial : ℂ) +
    (-(w * Complex.I)) ^ m / (m.factorial : ℂ)) / 2
  have htot : Summable g := ((h1 (w * Complex.I)).add (h1 (-(w * Complex.I)))).div_const 2
  have hhi : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by dsimp at h; omega
  have hsum_comp : HasSum (g ∘ fun n : ℕ => 2 * n) (∑' m : ℕ, g m) := by
    refine (hhi.hasSum_iff (f := g) ?_).mpr htot.hasSum
    intro m hm
    have hodd : m % 2 = 1 := by
      by_contra h
      exact hm ⟨m / 2, by change 2 * (m / 2) = m; omega⟩
    have hneg : (-(w * Complex.I)) ^ m = -((w * Complex.I) ^ m) := by
      rw [neg_pow, show (-1 : ℂ) ^ m = -1 by
        rw [show m = 2 * (m / 2) + 1 by omega, pow_add, pow_mul]; norm_num]
      ring
    dsimp only [g]
    rw [hneg]; ring
  have hfun : (fun n : ℕ => (((2 * n).factorial : ℂ)⁻¹) • (-((1 : ℂ) ^ 2) • w ^ 2) ^ n) =
      g ∘ (fun n : ℕ => 2 * n) := by
    funext n
    dsimp only [Function.comp_apply, g]
    rw [neg_pow, show (-1 : ℂ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul]
    simp only [smul_eq_mul, one_pow, neg_mul, one_mul, mul_pow, pow_mul, Complex.I_sq]
    ring
  rw [hfun]
  exact hsum_comp.tsum_eq

private lemma norm_cos_sub_cos_le (z a : ℂ) (ha_im : a.im = 0) (hd : ‖z - a‖ ≤ 1) :
    ‖Complex.cos z - Complex.cos a‖ ≤ 4 * ‖z - a‖ := by
  have hexp_lip : ∀ u v : ℂ, ‖u - v‖ ≤ 1 → |v.re| = 0 →
      ‖Complex.exp u - Complex.exp v‖ ≤ 4 * ‖u - v‖ := by
    intro u v huv hv0
    have hfact : Complex.exp u - Complex.exp v = Complex.exp v * (Complex.exp (u - v) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    rw [hfact, norm_mul, Complex.norm_exp]
    have hv_re : v.re = 0 := abs_eq_zero.mp hv0
    rw [hv_re, Real.exp_zero, one_mul]
    have h1 := Complex.norm_exp_sub_one_le (x := u - v) huv
    linarith [norm_nonneg (u - v)]
  rw [Complex.cos, Complex.cos]
  have hsplit : (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 -
      (Complex.exp (a * Complex.I) + Complex.exp (-a * Complex.I)) / 2 =
      ((Complex.exp (z * Complex.I) - Complex.exp (a * Complex.I)) +
       (Complex.exp (-(z * Complex.I)) - Complex.exp (-(a * Complex.I)))) / 2 := by
    rw [show -z * Complex.I = -(z * Complex.I) by ring,
      show -a * Complex.I = -(a * Complex.I) by ring]
    ring
  rw [hsplit, norm_div, Complex.norm_ofNat]
  have h1 : ‖z * Complex.I - a * Complex.I‖ = ‖z - a‖ := by
    rw [← sub_mul, norm_mul, Complex.norm_I, mul_one]
  have h2 : ‖-(z * Complex.I) - -(a * Complex.I)‖ = ‖z - a‖ := by
    rw [show -(z * Complex.I) - -(a * Complex.I) = -((z - a) * Complex.I) by ring,
      norm_neg, norm_mul, Complex.norm_I, mul_one]
  have hre1 : |(a * Complex.I).re| = 0 := by simp [ha_im]
  have hre2 : |(-(a * Complex.I)).re| = 0 := by simp [ha_im]
  have hb1 := hexp_lip (z * Complex.I) (a * Complex.I) (by linarith) hre1
  have hb2 := hexp_lip (-(z * Complex.I)) (-(a * Complex.I)) (by linarith) hre2
  rw [h1] at hb1; rw [h2] at hb2
  calc ‖(Complex.exp (z * Complex.I) - Complex.exp (a * Complex.I)) +
          (Complex.exp (-(z * Complex.I)) - Complex.exp (-(a * Complex.I)))‖ / 2
      ≤ (‖Complex.exp (z * Complex.I) - Complex.exp (a * Complex.I)‖ +
          ‖Complex.exp (-(z * Complex.I)) - Complex.exp (-(a * Complex.I))‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (4 * ‖z - a‖ + 4 * ‖z - a‖) / 2 := by linarith
    _ = 4 * ‖z - a‖ := by ring

private lemma wavePropagator_diagonal_entry {I : Type} [Fintype I] [DecidableEq I]
    (d : I → ℂ) (t : ℂ) (i j : I) :
    wavePropagator (Matrix.diagonal d) t i j =
      if i = j then wavePropagator (d i) t else 0 := by
  unfold wavePropagator
  let eval_ij : Matrix I I ℂ →L[ℂ] ℂ :=
    { toLinearMap := { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hsum : Summable (fun n : ℕ => (((2 * n).factorial : ℂ)⁻¹) • (-(t ^ 2) • Matrix.diagonal d) ^ n) :=
    wave_series_summable (Matrix.diagonal d) t
  have hmap := eval_ij.map_tsum hsum
  change eval_ij (∑' n : ℕ, (((2 * n).factorial : ℂ)⁻¹) • (-(t ^ 2) • Matrix.diagonal d) ^ n) = _
  rw [hmap]
  have hterm : ∀ n : ℕ,
      ((((2 * n).factorial : ℂ)⁻¹) • (-(t ^ 2) • Matrix.diagonal d) ^ n) i j =
        if i = j then (((2 * n).factorial : ℂ)⁻¹) • (-(t ^ 2) • d i) ^ n else 0 := by
    intro n
    rw [Matrix.smul_apply, smul_eq_mul, ← Matrix.diagonal_smul, Matrix.diagonal_pow,
      Matrix.diagonal_apply]
    split_ifs <;> simp [smul_eq_mul]
  change (∑' n : ℕ, ((((2 * n).factorial : ℂ)⁻¹) • (-(t ^ 2) • Matrix.diagonal d) ^ n) i j) = _
  simp_rw [hterm]
  split_ifs
  · rfl
  · simp

/-- **Source Appendix D.7 (explicit `2×2` exponential separation instance)**:
For `t = 1`, `H = I`, `L_n = diag((2πn)², ((2n+1)π)²)`, `|u₀⟩ = (1/√2, 1/√2)ᵀ`, and any
`n ≥ 1` and fixed precision `0 < ε ≤ 1/2`:
1. `H` and `L_n` are positive definite, `|u₀⟩` is normalized, `‖H‖ = 1`,
   `‖L_n‖ = ((2n+1)π)² = Θ(n²)`, and `κ = max(‖L_n‖/λ_min(L_n), ‖H‖/λ_min(H)) ≤ 9/4 = O(1)`;
2. The exact wave output `u_n(1) = cos(√(L_n + i H)) u₀` satisfies
   `‖u_n(1) - (1/√2, -1/√2)ᵀ‖ ≤ 4 / (2 π n)` and hence `|‖u_n(1)‖ - 1| ≤ 4 / (2 π n)`
   (so `‖u_n(1)‖ / ‖u₀‖ → 1` as `n → ∞`, and `‖u_n(1)‖ ≥ 1/3` for all `n ≥ 1`);
3. The CBMD wave matrix-query budget (from `SecondOrderPaperStatement .wave` at `κ ≤ 9/4`,
   `β_H = 1`, `β_L = ((2n+1)π)²`, `ν ≥ 1/3`) is bounded by `C_cbmd · (n + 1)` (linear in `n`,
   `Õ(n)` at fixed `ε`);
4. The direct Taylor retained sum `S_M` at degree `M = directTaylorDegree .wave (‖L_n‖+1) 1 ε (1/3)`
   grows exponentially: `S_M ≥ (1/4) exp((2n + 1) π)`;
5. Consequently, the unamplified direct-Taylor success probability
   `p_n = (‖G_M u₀‖ / S_M)²` decays exponentially: `p_n ≤ 64 exp(-2 (2n + 1) π)`,
   and any `j`-iteration ordinary amplitude amplification (with success probability
   `≤ (2 j + 1)² p_n`) achieving constant success probability `c₀ > 0` requires
   `2 j + 1 ≥ (√c₀ / 8) exp((2n + 1) π)` calls — exponential in `n`! -/
theorem direct_taylor_exponential_separation_instance (n : ℕ) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let A := sepL n + Complex.I • sepH
    let u1 := stateVector (secondOrderPropagator .wave A 1 *ᵥ sepU0)
    let uLim : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
    let β := ‖sepL n‖ + ‖sepH‖
    let M := directTaylorDegree .wave β 1 ε (1 / 3)
    let S_M := taylorRetainedAbsSum .wave β 1 M
    let p_unamp := (‖stateVector (taylorPartialPropagator .wave A 1 M *ᵥ sepU0)‖ / S_M) ^ 2
    -- 1. PosDef, normalization, norms, and O(1) condition number
    (sepH.PosDef ∧ (sepL n).PosDef ∧ Normalized sepU0 ∧
      ‖sepH‖ = 1 ∧ ‖sepL n‖ = ((2 * (n : ℝ) + 1) * Real.pi) ^ 2 ∧
      ‖sepL n‖ / ((2 * (n : ℝ) * Real.pi) ^ 2) ≤ 9 / 4) ∧
    -- 2. Output state converges to (1/√2, -1/√2) and norm tends to 1 (with explicit 1/n rate)
    (‖u1 - uLim‖ ≤ 4 / (2 * (n : ℝ) * Real.pi) ∧
      |‖u1‖ - 1| ≤ 4 / (2 * (n : ℝ) * Real.pi) ∧
      (1 / 3 : ℝ) ≤ ‖u1‖ ∧ ‖u1‖ ≤ 2) ∧
    -- 3. CBMD wave query bound is O(n) at fixed ε
    (cosineDisplayedDegreeBound ‖sepL n‖ ‖sepH‖ ‖sepH‖ 1 ε (1 / 3) (9 / 4) ≤
      (((Real.sqrt (2 * (((2 * (n : ℝ) + 1) * Real.pi) ^ 2 +
          1352 * (Real.exp (Real.sqrt (1 / 2)) * 3) / ε)) +
        Real.log (2 + 1024 * (Real.exp (Real.sqrt (1 / 2)) * 3) * Real.log 3 / ε)) /
          Real.log 2 + 1) * (5 + 2048 * (9 / 4)))) ∧
    -- 4. Direct Taylor retained sum grows as exp(Θ(n))
    ((1 / 4 : ℝ) * Real.exp ((2 * (n : ℝ) + 1) * Real.pi) ≤ S_M) ∧
    -- 5. Unamplified success probability decays as exp(-Θ(n)) and AA requires exp(Θ(n)) calls
    (p_unamp ≤ 64 * Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi)) ∧
      ∀ (c₀ : ℝ) (j : ℕ), 0 < c₀ → c₀ ≤ ((2 * (j : ℝ) + 1) ^ 2) * p_unamp →
        (Real.sqrt c₀ / 8) * Real.exp ((2 * (n : ℝ) + 1) * Real.pi) ≤ 2 * (j : ℝ) + 1) := by
  intro A u1 uLim β M S_M p_unamp
  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ha0_pos : 0 < 2 * (n : ℝ) * Real.pi := by positivity
  have ha1_pos : 0 < (2 * (n : ℝ) + 1) * Real.pi := by positivity
  have ha0_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
  have ha1_ge1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_gt_three]
  -- 1. Spectral properties
  have hH_pd : sepH.PosDef := Matrix.PosDef.one
  have hL_pd : (sepL n).PosDef := by
    rw [sepL, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i
    · change (0 : ℂ) < (((2 * (n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ)
      exact_mod_cast pow_pos ha0_pos 2
    · change (0 : ℂ) < ((((2 * (n : ℝ) + 1) * Real.pi) ^ 2 : ℝ) : ℂ)
      exact_mod_cast pow_pos ha1_pos 2
  have hu0_norm : Normalized sepU0 := by
    unfold Normalized sepU0
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2),
      div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hH_norm : ‖sepH‖ = 1 := by
    rw [sepH, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, Pi.norm_def,
      show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    simp
  have hL_norm : ‖sepL n‖ = ((2 * (n : ℝ) + 1) * Real.pi) ^ 2 := by
    rw [sepL, Matrix.l2_opNorm_diagonal, Pi.norm_def,
      show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    simp only [Finset.sup_insert, Finset.sup_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, nnnorm_real, Real.nnnorm_of_nonneg (sq_nonneg _), NNReal.coe_max]
    exact max_eq_right (pow_le_pow_left₀ ha0_pos.le (by linarith [Real.pi_pos]) 2)
  have hcond : ‖sepL n‖ / ((2 * (n : ℝ) * Real.pi) ^ 2) ≤ 9 / 4 := by
    rw [hL_norm, div_le_iff₀ (pow_pos ha0_pos 2)]
    have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
    have h1 : (2 * (n : ℝ) + 1) ^ 2 ≤ (9 / 4) * (2 * (n : ℝ)) ^ 2 := by nlinarith
    calc ((2 * (n : ℝ) + 1) * Real.pi) ^ 2 = (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 := mul_pow _ _ 2
      _ ≤ ((9 / 4) * (2 * (n : ℝ)) ^ 2) * Real.pi ^ 2 := mul_le_mul_of_nonneg_right h1 hpi2.le
      _ = (9 / 4) * (2 * (n : ℝ) * Real.pi) ^ 2 := by ring
  -- 2. Diagonal wave output and convergence
  have hA_diag : A = Matrix.diagonal ![(((2 * (n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) + Complex.I,
      ((((2 * (n : ℝ) + 1) * Real.pi) ^ 2 : ℝ) : ℂ) + Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sepL, sepH]
  have hcos0 : Complex.cos ((2 * (n : ℝ) * Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_cos]
    have h : Real.cos (2 * (n : ℝ) * Real.pi) = 1 := by
      rw [show 2 * (n : ℝ) * Real.pi = (n : ℕ) * (2 * Real.pi) by ring,
        Real.cos_nat_mul_two_pi]
    rw [h, Complex.ofReal_one]
  have hcos1 : Complex.cos (((2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ) = -1 := by
    rw [← Complex.ofReal_cos]
    have h : Real.cos ((2 * (n : ℝ) + 1) * Real.pi) = -1 := by
      rw [show (2 * (n : ℝ) + 1) * Real.pi = (n : ℕ) * (2 * Real.pi) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_nat_mul_two_pi]
    rw [h, Complex.ofReal_neg, Complex.ofReal_one]
  have hdiff0 : ‖wavePropagator ((((2 * (n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) + Complex.I) 1 - 1‖ ≤
      4 / (2 * (n : ℝ) * Real.pi) := by
    have hsq := sqrtSqAddI_sq (2 * (n : ℝ) * Real.pi)
    have hcast : ((((2 * (n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) + Complex.I) =
        sqrtSqAddI (2 * (n : ℝ) * Real.pi) ^ 2 := by
      rw [hsq]; push_cast; rfl
    rw [hcast, wavePropagator_scalar_eq_cos, ← hcos0]
    have hd := norm_sqrtSqAddI_sub_le (2 * (n : ℝ) * Real.pi) ha0_ge1
    have hd1 : ‖sqrtSqAddI (2 * (n : ℝ) * Real.pi) - ((2 * (n : ℝ) * Real.pi : ℝ) : ℂ)‖ ≤ 1 :=
      hd.trans ((div_le_one ha0_pos).mpr ha0_ge1)
    have hmul : 4 * ‖sqrtSqAddI (2 * (n : ℝ) * Real.pi) - ((2 * (n : ℝ) * Real.pi : ℝ) : ℂ)‖ ≤
        4 * (1 / (2 * (n : ℝ) * Real.pi)) := mul_le_mul_of_nonneg_left hd (by norm_num)
    exact (norm_cos_sub_cos_le _ _ (by simp) hd1).trans
      (hmul.trans_eq (by ring))
  have hdiff1 : ‖wavePropagator (((((2 * (n : ℝ) + 1) * Real.pi) ^ 2 : ℝ) : ℂ) + Complex.I) 1 - (-1)‖ ≤
      4 / (2 * (n : ℝ) * Real.pi) := by
    have hsq := sqrtSqAddI_sq ((2 * (n : ℝ) + 1) * Real.pi)
    have hcast : (((((2 * (n : ℝ) + 1) * Real.pi) ^ 2 : ℝ) : ℂ) + Complex.I) =
        sqrtSqAddI ((2 * (n : ℝ) + 1) * Real.pi) ^ 2 := by
      rw [hsq]; push_cast; rfl
    rw [hcast, wavePropagator_scalar_eq_cos, ← hcos1]
    have hd := norm_sqrtSqAddI_sub_le ((2 * (n : ℝ) + 1) * Real.pi) ha1_ge1
    have hd1 : ‖sqrtSqAddI ((2 * (n : ℝ) + 1) * Real.pi) - (((2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ)‖ ≤ 1 :=
      hd.trans ((div_le_one ha1_pos).mpr ha1_ge1)
    have hstep : ‖Complex.cos (sqrtSqAddI ((2 * (n : ℝ) + 1) * Real.pi)) -
        Complex.cos (((2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ)‖ ≤ 4 / ((2 * (n : ℝ) + 1) * Real.pi) :=
      (norm_cos_sub_cos_le _ _ (by simp) hd1).trans
        ((mul_le_mul_of_nonneg_left hd (by norm_num)).trans_eq (by ring))
    exact hstep.trans (div_le_div_of_nonneg_left (by norm_num) ha0_pos (by linarith [Real.pi_pos]))
  have hu1_diff : ‖u1 - uLim‖ ≤ 4 / (2 * (n : ℝ) * Real.pi) := by
    have hsq : ‖u1 - uLim‖ ^ 2 ≤ (4 / (2 * (n : ℝ) * Real.pi)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hc0 : (u1 - uLim).ofLp 0 =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (wavePropagator ((((2 * (n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) + Complex.I) 1 - 1) := by
        simp only [u1, uLim, stateVector, secondOrderPropagator, hA_diag, Complex.ofReal_one,
          PiLp.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          wavePropagator_diagonal_entry, sepU0, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, Fin.isValue]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [h01, ↓reduceIte, zero_mul, add_zero]
        ring
      have hc1 : (u1 - uLim).ofLp 1 =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (wavePropagator (((((2 * (n : ℝ) + 1) * Real.pi) ^ 2 : ℝ) : ℂ) + Complex.I) 1 - (-1)) := by
        simp only [u1, uLim, stateVector, secondOrderPropagator, hA_diag, Complex.ofReal_one,
          PiLp.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          wavePropagator_diagonal_entry, sepU0, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, Fin.isValue]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h10, ↓reduceIte, zero_mul, zero_add]
        ring
      rw [hc0, hc1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2),
        mul_pow (1 / Real.sqrt 2), mul_pow (1 / Real.sqrt 2),
        div_pow 1 (Real.sqrt 2) 2, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h0sq : ‖wavePropagator ((((2 * (n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) + Complex.I) 1 - 1‖ ^ 2 ≤
          (4 / (2 * (n : ℝ) * Real.pi)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff0 2
      have h1sq : ‖wavePropagator (((((2 * (n : ℝ) + 1) * Real.pi) ^ 2 : ℝ) : ℂ) + Complex.I) 1 - (-1)‖ ^ 2 ≤
          (4 / (2 * (n : ℝ) * Real.pi)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff1 2
      linarith
    nlinarith [norm_nonneg (u1 - uLim), show 0 ≤ 4 / (2 * (n : ℝ) * Real.pi) by positivity]
  have huLim_norm : ‖uLim‖ = 1 := by
    have hsq : ‖uLim‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [uLim, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg uLim]
  have hu1_abs : |‖u1‖ - 1| ≤ 4 / (2 * (n : ℝ) * Real.pi) := by
    rw [← huLim_norm]
    exact (abs_norm_sub_norm_le u1 uLim).trans hu1_diff
  have herr_small : 4 / (2 * (n : ℝ) * Real.pi) ≤ 2 / 3 := by
    rw [div_le_iff₀ ha0_pos]
    nlinarith [Real.pi_gt_three]
  have hu1_ge : (1 / 3 : ℝ) ≤ ‖u1‖ := by linarith [(abs_le.mp hu1_abs).1]
  have hu1_le : ‖u1‖ ≤ 2 := by linarith [(abs_le.mp hu1_abs).2]
  -- 3. CBMD wave query bound (O(n) at fixed ε)
  have hcbmd : cosineDisplayedDegreeBound ‖sepL n‖ ‖sepH‖ ‖sepH‖ 1 ε (1 / 3) (9 / 4) ≤
      (((Real.sqrt (2 * (((2 * (n : ℝ) + 1) * Real.pi) ^ 2 +
          1352 * (Real.exp (Real.sqrt (1 / 2)) * 3) / ε)) +
        Real.log (2 + 1024 * (Real.exp (Real.sqrt (1 / 2)) * 3) * Real.log 3 / ε)) /
          Real.log 2 + 1) * (5 + 2048 * (9 / 4))) := by
    unfold cosineDisplayedDegreeBound cosineSelectedBmax cosineRelativeEnvelope
    rw [hL_norm, hH_norm]
    norm_num [div_eq_mul_inv]
  -- 4 & 5. Exponential growth of direct Taylor retained sum and decay of unamplified success prob
  have hbase := direct_taylor_baseline_eqs_D31_to_D33 .wave (sepL n) sepH 1 ε (1 / 3)
    zero_lt_one hε (by linarith) (by norm_num) sepU0 hu0_norm hu1_ge
  have hret_ge : (1 / 4 : ℝ) * Real.exp ((2 * (n : ℝ) + 1) * Real.pi) ≤ S_M := by
    have hfull_eq : taylorFullAbsSum .wave β 1 = Real.cosh (Real.sqrt β) := by
      have h := (direct_taylor_eq_D30_and_pochhammer_ratios β 1 (by dsimp [β]; positivity) zero_le_one).1
      simpa using h
    have hsqrt_ge : (2 * (n : ℝ) + 1) * Real.pi ≤ Real.sqrt β := by
      rw [Real.le_sqrt ha1_pos.le (by dsimp [β]; positivity)]
      dsimp only [β]; rw [hL_norm, hH_norm]; linarith
    have hcosh_ge : (1 / 2 : ℝ) * Real.exp ((2 * (n : ℝ) + 1) * Real.pi) ≤ Real.cosh (Real.sqrt β) := by
      rw [Real.cosh_eq]
      have hexp_ge := Real.exp_le_exp.mpr hsqrt_ge
      have hneg_pos := Real.exp_pos (-Real.sqrt β)
      linarith
    have h1 := hbase.2.2.2.2.1
    rw [hfull_eq] at h1
    have hcoeff : (1 / 2 : ℝ) ≤ 1 - ε / 8 := by linarith
    calc (1 / 4 : ℝ) * Real.exp ((2 * (n : ℝ) + 1) * Real.pi)
        = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp ((2 * (n : ℝ) + 1) * Real.pi)) := by ring
      _ ≤ (1 - ε / 8) * Real.cosh (Real.sqrt β) :=
          mul_le_mul hcoeff hcosh_ge (by positivity) (by linarith)
      _ ≤ S_M := h1
  have hSM_pos : 0 < S_M := lt_of_lt_of_le (by positivity) hret_ge
  have hGM_norm_le : ‖stateVector (taylorPartialPropagator .wave A 1 M *ᵥ sepU0)‖ ≤ 2 := by
    have hdiff := (abs_le.mp hbase.2.2.2.2.2.1).2
    have hu1_le_exact : ‖u1‖ ≤ 5 / 3 := by linarith [(abs_le.mp hu1_abs).2]
    linarith
  have hp_le : p_unamp ≤ 64 * Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi)) := by
    dsimp only [p_unamp]
    have hfrac : ‖stateVector (taylorPartialPropagator .wave A 1 M *ᵥ sepU0)‖ / S_M ≤
        8 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi)) := by
      calc ‖stateVector (taylorPartialPropagator .wave A 1 M *ᵥ sepU0)‖ / S_M
          ≤ 2 / ((1 / 4 : ℝ) * Real.exp ((2 * (n : ℝ) + 1) * Real.pi)) :=
            div_le_div₀ (by norm_num) hGM_norm_le (by positivity) hret_ge
        _ = 8 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi)) := by
            rw [Real.exp_neg]; field_simp; ring
    calc (‖stateVector (taylorPartialPropagator .wave A 1 M *ᵥ sepU0)‖ / S_M) ^ 2
        ≤ (8 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hfrac 2
      _ = 64 * Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have haa_lb : ∀ (c₀ : ℝ) (j : ℕ), 0 < c₀ → c₀ ≤ ((2 * (j : ℝ) + 1) ^ 2) * p_unamp →
      (Real.sqrt c₀ / 8) * Real.exp ((2 * (n : ℝ) + 1) * Real.pi) ≤ 2 * (j : ℝ) + 1 := by
    intro c₀ j hc₀ hsucc
    have hsq_le : c₀ ≤ ((2 * (j : ℝ) + 1) ^ 2) * (64 * Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi))) :=
      hsucc.trans (mul_le_mul_of_nonneg_left hp_le (sq_nonneg _))
    have hsq_rhs : ((2 * (j : ℝ) + 1) ^ 2) * (64 * Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi))) =
        ((2 * (j : ℝ) + 1) * 8 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi))) ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hsq_rhs] at hsq_le
    have hlin : Real.sqrt c₀ ≤ (2 * (j : ℝ) + 1) * 8 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi)) := by
      have h := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by positivity)] at h
    have hexp_pos : 0 < Real.exp ((2 * (n : ℝ) + 1) * Real.pi) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hlin hexp_pos.le
    have hcancel : Real.exp (-((2 * (n : ℝ) + 1) * Real.pi)) *
        Real.exp ((2 * (n : ℝ) + 1) * Real.pi) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [mul_assoc, hcancel, mul_one] at hmul
    linarith
  exact ⟨⟨hH_pd, hL_pd, hu0_norm, hH_norm, hL_norm, hcond⟩,
    ⟨hu1_diff, hu1_abs, hu1_ge, hu1_le⟩, hcbmd, hret_ge, ⟨hp_le, haa_lb⟩⟩

end CBMD
end Qatlib.Papers.Cbmd26.Results
