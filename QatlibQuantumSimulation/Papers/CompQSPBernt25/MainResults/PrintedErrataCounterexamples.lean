/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement
public import Qatlib.Concepts.Math.Analysis.LaurentPolys.ProfileFftBound.CanonicalComplementFFTConsumers
public import QatlibQuantumSimulation.Papers.CompQSPBernt25.MainResults.LaurentInputCompression
public import QatlibQuantumSimulation.Papers.CompQSPBernt25.MainResults.SchwarzPV
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Counterexamples to printed statements in Berntson–Sünderhauf (2025)

Machine-checked counterexamples for three printed claims in
[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2):

* `theorem3_printed_threshold_counterexample` (`e001`, Theorem 3 Eq. (4.8)):
  The printed threshold `N₀(ε, δ, d)` omits the `r ≤ 2` aliasing cap (and safe floor).
  At `d = 1`, `δ = 99/100`, `ε = 10⁻⁵`, `N = 2 = 2¹ ≥ d + 1`, and `P(z) = (1 + z)/200`,
  all hypotheses of Algorithm 1 and Theorem 3 hold, `N₀(ε, δ, d) ≤ 2 = N`, yet the
  computed coefficient `q̃₁` satisfies `‖q₁ - q̃₁‖ > ε`.
* `theorem6_missing_bound_counterexample` (`e004`, Appendix A.1 Theorem 6 Eq. (A.10)):
  The printed hypotheses omit `|F(z)| ≤ 1` on `𝕋`. The degree-1 odd real Laurent
  polynomial `F(z) = z + z⁻¹` satisfies `|F(1)|² = 4 > 1`, so Eq. (A.10) has no solution.
* `theorem10_plemelj_continuous_counterexample` (`e002`, Appendix B.3 Theorem 10 Eq. (B.4)–(B.6)):
  Continuity of the density `f : 𝕋 → ℂ` alone does not guarantee existence of the
  Euclidean-ball Cauchy principal value integral at `z₀ = 1`.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Polynomial Complex Filter MeasureTheory
open scoped BigOperators Topology Interval
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound
open Qatlib.Foundations.CbmdAnalysis.Residue.TauCeti.Contour

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-! ## Counterexample to Appendix A.1, Theorem 6 (`e004`) -/

/-- `F(z) = z + z⁻¹` satisfies all printed hypotheses of Appendix A.1, Theorem 6
(real Laurent polynomial of degree `d = 1` with parity `1 mod 2`), yet `|F(1)|² = 4 > 1`,
so no real Laurent polynomial `G` can satisfy Eq. (A.10). -/
theorem theorem6_missing_bound_counterexample :
    ∃ F : LaurentPolynomial ℝ,
      sourceLaurentDegree F = 1 ∧
      (∀ k ∈ F.coeff.support, k % 2 = (1 : ℤ) % 2) ∧
      ¬ ∃ G : LaurentPolynomial ℝ, ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 →
        ‖evalSourceRealLaurent F z‖ ^ 2 + ‖evalSourceRealLaurent G z‖ ^ 2 = 1 := by
  let F : LaurentPolynomial ℝ := LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)
  have hcoeff : ∀ k : ℤ, F.coeff k = (if k = 1 then (1 : ℝ) else 0) +
      (if k = -1 then (1 : ℝ) else 0) := by
    intro k
    change (Finsupp.single (1 : ℤ) (1 : ℝ) + Finsupp.single (-1 : ℤ) (1 : ℝ)) k = _
    simp [Finsupp.single_apply, eq_comm]
  have hsupp : F.coeff.support = {1, -1} := by
    ext k
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton, hcoeff]
    by_cases h1 : k = 1
    · subst h1; norm_num
    · by_cases hm : k = -1
      · subst hm; norm_num
      · simp [h1, hm]
  refine ⟨F, ?_, ?_, ?_⟩
  · unfold sourceLaurentDegree
    rw [hsupp]
    decide
  · intro k hk
    rw [hsupp] at hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · decide
    · rw [Finset.mem_singleton.mp hk']
      decide
  · rintro ⟨G, hG⟩
    have h1 := hG 1 (by simp)
    have hF1 : evalSourceRealLaurent F 1 = 2 := by
      unfold evalSourceRealLaurent F
      rw [map_add, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T]
      norm_num
    rw [hF1] at h1
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2] at h1
    nlinarith [sq_nonneg ‖evalSourceRealLaurent G 1‖]

/-! ## Counterexample to Theorem 3, Eq. (4.8) (`e001`) -/

/-- Exact counterexample to printed Theorem 3 (Eq. 4.8): with `d = 1`, `δ = 99/100`,
`ε = 10⁻⁵`, `N = 2 = 2¹ ≥ d + 1`, and `P(z) = (1 + z)/200`, all hypotheses of
Algorithm 1 and Theorem 3 hold (including `P.natDegree = 1`, `P.coeff 0 ≠ 0`,
`‖P(z)‖ ≤ 1 - δ` on `𝕋`, and `N₀(ε, δ, d) ≤ 2 = N`), yet the unique canonical
complement `Q` and the Algorithm 1 output `Q̃₂,₂` disagree in coefficient `n = 1`
by more than `ε`. -/
theorem theorem3_printed_threshold_counterexample :
    let d : ℕ := 1
    let δ : ℝ := 99 / 100
    let ε : ℝ := 1 / 100000
    let m : ℕ := 1
    let N : ℕ := 2 ^ m
    let rδ : ℝ := (1 / (1 - δ)) ^ (1 / (d : ℝ))
    let P : Polynomial ℂ := C ((1 / 200 : ℝ) : ℂ) * (C 1 + X)
    0 < d ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε < 1 ∧
    P.natDegree = d ∧ P.coeff 0 ≠ 0 ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ) ∧
    d + 1 ≤ N ∧
    Nat.ceil (2 / Real.log rδ * Real.log (8 * Real.log (1 / δ) / (rδ - 1) / ε)) ≤ N ∧
    ∃ Q : Polynomial ℂ, BoundaryCanonical P Q d ∧
      ε < ‖Q.coeff 1 - (canonicalComplementFourierPolynomial P d m).coeff 1‖ := by
  dsimp only
  let a : ℝ := 1 / 200
  let s : ℝ := Real.sqrt (1 - 4 * a ^ 2)
  let u : ℝ := Real.sqrt s
  let P : Polynomial ℂ := C (a : ℂ) * (C 1 + X)
  let q0 : ℝ := (1 + s) / 2
  let q1 : ℝ := (s - 1) / 2
  let Q : Polynomial ℂ := C (q0 : ℂ) + C (q1 : ℂ) * X
  have hs_arg_pos : 0 < 1 - 4 * a ^ 2 := by dsimp [a]; norm_num
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_arg_pos
  have hs_sq : s ^ 2 = 1 - 4 * a ^ 2 := Real.sq_sqrt hs_arg_pos.le
  have hs_lt_one : s < 1 := by
    have : s ^ 2 < 1 ^ 2 := by rw [hs_sq]; dsimp [a]; norm_num
    nlinarith
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hs_pos
  have hu_sq : u ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hu_lt_one : u < 1 := by nlinarith
  have hu_pow4 : u ^ 4 = 1 - 4 * a ^ 2 := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
    _ = s ^ 2 := by rw [hu_sq]
    _ = 1 - 4 * a ^ 2 := hs_sq
  have hP_eval (z : ℂ) : P.eval z = (a : ℂ) * (1 + z) := by simp [P]
  have hP_deg : P.natDegree = 1 := by
    have ha0 : ((a : ℝ) : ℂ) ≠ 0 := by dsimp [a]; norm_num
    rw [show P = C (a : ℂ) * (X + C 1) by simp [P, add_comm],
      natDegree_C_mul ha0, natDegree_X_add_C]
  have hP_c0 : P.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, hP_eval]
    dsimp [a]; norm_num
  have hP_bound : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - 99 / 100 := by
    intro z hz
    rw [hP_eval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp [a]; norm_num)]
    have htri : ‖(1 : ℂ) + z‖ ≤ 2 := by
      calc ‖(1 : ℂ) + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 2 := by simp [hz]; norm_num
    dsimp [a]
    nlinarith
  have hN0 : Nat.ceil (2 / Real.log ((1 / (1 - (99 / 100 : ℝ))) ^ (1 / (1 : ℝ))) *
      Real.log (8 * Real.log (1 / (99 / 100 : ℝ)) /
        ((1 / (1 - (99 / 100 : ℝ))) ^ (1 / (1 : ℝ)) - 1) / (1 / 100000))) ≤ 2 ^ 1 := by
    have hr : (1 / (1 - (99 / 100 : ℝ))) ^ (1 / (1 : ℝ)) = 100 := by norm_num
    rw [hr]
    have hlog100_pos : 0 < Real.log 100 := Real.log_pos (by norm_num)
    have hlog_inv_ub : Real.log (1 / (99 / 100 : ℝ)) ≤ 1 / 99 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (99 / 100 : ℝ))
      linarith
    have harg_pos : 0 < 8 * Real.log (1 / (99 / 100 : ℝ)) / (100 - 1) / (1 / 100000) := by
      have : 0 < Real.log (1 / (99 / 100 : ℝ)) := Real.log_pos (by norm_num)
      positivity
    have harg_lt : 8 * Real.log (1 / (99 / 100 : ℝ)) / (100 - 1) / (1 / 100000) < 100 := by
      nlinarith
    have hlog_lt : Real.log (8 * Real.log (1 / (99 / 100 : ℝ)) / (100 - 1) / (1 / 100000)) <
        Real.log 100 := Real.log_lt_log harg_pos harg_lt
    have hval_le : 2 / Real.log 100 *
        Real.log (8 * Real.log (1 / (99 / 100 : ℝ)) / (100 - 1) / (1 / 100000)) ≤ (2 ^ 1 : ℕ) := by
      push_cast
      rw [div_mul_eq_mul_div, div_le_iff₀ hlog100_pos]
      linarith
    exact Nat.ceil_le.mpr hval_le
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hP_deg, hP_c0, hP_bound, by norm_num, by simpa using hN0, Q, ?_, ?_⟩
  · -- Prove `BoundaryCanonical P Q 1`
    have hQ_deg : Q.natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans ?_
      simp only [natDegree_C, max_le_iff, zero_le, true_and]
      exact (natDegree_mul_le).trans (by simp)
    have hQ_unit : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1 := by
      intro z hz
      have hre2 : z.re ^ 2 + z.im ^ 2 = 1 := by
        have h := Complex.normSq_apply z
        rw [Complex.normSq_eq_norm_sq, hz] at h
        nlinarith
      have hPsq : ‖P.eval z‖ ^ 2 = 2 * a ^ 2 * (1 + z.re) := by
        rw [hP_eval, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by dsimp [a]; norm_num), ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
          Complex.one_im, zero_add]
        nlinarith [hre2]
      have hQsq : ‖Q.eval z‖ ^ 2 = q0 ^ 2 + q1 ^ 2 + 2 * q0 * q1 * z.re := by
        have hQe : Q.eval z = (q0 : ℂ) + (q1 : ℂ) * z := by simp [Q]
        rw [hQe, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, zero_add]
        nlinarith [hre2]
      have hsum1 : q0 ^ 2 + q1 ^ 2 = 1 - 2 * a ^ 2 := by
        dsimp [q0, q1]; linear_combination hs_sq / 2
      have hsum2 : q0 * q1 = -a ^ 2 := by
        dsimp [q0, q1]; linear_combination hs_sq / 4
      rw [hPsq, hQsq, hsum1]
      linear_combination 2 * z.re * hsum2
    refine ⟨hQ_deg, hQ_unit, Or.inr ⟨?_, ?_, ?_⟩⟩
    · simp only [Q, eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero, Complex.ofReal_re]
      dsimp [q0]; linarith
    · simp only [Q, eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero, Complex.ofReal_im]
    · intro z hz heq
      have hQe : (q0 : ℂ) + (q1 : ℂ) * z = 0 := by simpa [Q] using heq
      have h1 : (q0 : ℂ) = -((q1 : ℂ) * z) := eq_neg_of_add_eq_zero_left hQe
      have hn := congrArg norm h1
      simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
      have hq0_pos : 0 < q0 := by dsimp [q0]; linarith
      have hq1_neg : q1 < 0 := by dsimp [q1]; linarith
      rw [abs_of_pos hq0_pos, abs_of_neg hq1_neg] at hn
      have hlt : -q1 < q0 := by dsimp [q0, q1]; linarith
      nlinarith [norm_nonneg z]
  · -- Compute `(canonicalComplementFourierPolynomial P 1 1).coeff 1` and compare with `q1`
    have hcoeff_alg : (canonicalComplementFourierPolynomial P 1 1).coeff 1 =
        (((u ^ 4 - 1) / (2 * u) : ℝ) : ℂ) := by
      rw [canonicalComplementFourierPolynomial_coeff P 1 1 1 le_rfl]
      have hrun := canonicalComplementFourierRun_coefficients P 1 1 ⟨1 % 2 ^ 1, by norm_num⟩
      rw [hrun]
      simp only [Nat.reducePow, Nat.one_mod, Nat.reduceDiv, Nat.reduceAdd, Nat.cast_ofNat]
      set ω : ℂ := Complex.exp ((2 * Real.pi / (2 : ℝ) : ℝ) * Complex.I)
      have hω : ω = -1 := by
        dsimp [ω]
        rw [show (2 * Real.pi / (2 : ℝ) : ℝ) = Real.pi by ring]
        exact Complex.exp_pi_mul_I
      have hP1 : 1 - ‖P.eval 1‖ ^ 2 = 1 - 4 * a ^ 2 := by
        rw [hP_eval]
        have : ‖(a : ℂ) * (1 + 1)‖ = 2 * a := by
          rw [show (a : ℂ) * (1 + 1) = ((2 * a : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp [a]; norm_num)]
        rw [this]; ring
      have hPm1 : 1 - ‖P.eval (-1)‖ ^ 2 = 1 := by
        rw [hP_eval]; norm_num
      have hlog_u : Real.log (1 - 4 * a ^ 2) = 4 * Real.log u := by
        rw [← hu_pow4, Real.log_pow]; norm_num
      -- Evaluate all Fin 2 sums explicitly
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hω, pow_zero, pow_one,
        mul_zero, zero_mul, Nat.cast_zero, neg_zero, zpow_zero, mul_one, one_mul,
        zpow_neg, inv_one, hP1, hPm1, Real.log_one, Complex.ofReal_zero,
        zero_add, add_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        ↓reduceIte, one_ne_zero]
      rw [hlog_u]
      have he1 : Complex.exp ((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ((4 * Real.log u : ℝ) : ℂ)) +
          (2 : ℂ)⁻¹ * ((4 * Real.log u : ℝ) : ℂ)) = ((u ^ 3 : ℝ) : ℂ) := by
        have harg : (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ((4 * Real.log u : ℝ) : ℂ)) +
            (2 : ℂ)⁻¹ * ((4 * Real.log u : ℝ) : ℂ) = ((3 * Real.log u : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, ← Complex.ofReal_exp, show (3 : ℝ) * Real.log u = ((3 : ℕ) : ℝ) * Real.log u by norm_num,
          ← Real.log_pow, Real.exp_log (pow_pos hu_pos 3)]
      have he2 : Complex.exp ((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ((4 * Real.log u : ℝ) : ℂ)) +
          (2 : ℂ)⁻¹ * ((4 * Real.log u : ℝ) : ℂ) * -1) = ((u⁻¹ : ℝ) : ℂ) := by
        have harg : (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ((4 * Real.log u : ℝ) : ℂ)) +
            (2 : ℂ)⁻¹ * ((4 * Real.log u : ℝ) : ℂ) * -1 = ((-Real.log u : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hu_pos]
      rw [he1, he2]
      have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu_pos.ne'
      push_cast
      field_simp [hu0]
      ring
    have hQ_c1 : Q.coeff 1 = (q1 : ℂ) := by
      simp [Q]
    rw [hQ_c1, hcoeff_alg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hdiff : q1 - (u ^ 4 - 1) / (2 * u) = (1 - u ^ 2) * (u ^ 2 - u + 1) / (2 * u) := by
      dsimp [q1]
      rw [← hu_sq]
      field_simp [hu_pos.ne']
      ring
    have hpos_diff : a ^ 2 < q1 - (u ^ 4 - 1) / (2 * u) := by
      rw [hdiff, lt_div_iff₀ (by positivity : 0 < 2 * u)]
      have h1u2 : 2 * a ^ 2 < 1 - u ^ 2 := by
        have : (1 - u ^ 2) * (1 + u ^ 2) = 4 * a ^ 2 := by linarith [hu_pow4]
        nlinarith [hu_lt_one, hu_pos]
      have hquad : u < u ^ 2 - u + 1 := by nlinarith [sq_nonneg (1 - u), hu_lt_one]
      nlinarith [sq_nonneg a]
    have ha2 : (1 / 100000 : ℝ) < a ^ 2 := by dsimp [a]; norm_num
    have hlt : (1 / 100000 : ℝ) < q1 - (u ^ 4 - 1) / (2 * u) := ha2.trans hpos_diff
    rw [abs_of_pos (by linarith)]
    exact hlt

/-! ## Counterexample to Appendix B.3, Theorem 10 (`e002`) -/

/-- The continuous density on `ℂ` witnessing divergence of the Euclidean-ball Cauchy
principal value integral at `z₀ = 1` on the positively oriented unit circle `𝕋`. -/
noncomputable def plemeljCounterexampleDensity (z : ℂ) : ℝ :=
  if z.im = 0 then 0
  else (if 0 < z.im then 1 else -1) * max 0 z.re / Real.log (2 * Real.exp 1 / |z.im|)

private lemma plemelj_log_pos {y : ℝ} (hy0 : 0 < |y|) (hy1 : |y| ≤ 1) :
    1 < Real.log (2 * Real.exp 1 / |y|) := by
  have he : Real.exp 1 < 2 * Real.exp 1 / |y| := by
    rw [lt_div_iff₀ hy0]
    nlinarith [Real.exp_pos 1]
  have h := Real.log_lt_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at h

private lemma plemeljCounterexampleDensity_continuousOn_circle :
    ContinuousOn plemeljCounterexampleDensity (Metric.sphere (0 : ℂ) 1) := by
  intro z hz
  have hzn : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  by_cases him : z.im = 0
  · rw [ContinuousWithinAt, plemeljCounterexampleDensity, ite_eq_left him,
      Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let δ : ℝ := min (1 / 2) (2 * Real.exp 1 / Real.exp (2 / ε))
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    refine ⟨δ, hδ, fun w hw hwd => ?_⟩
    have hwn : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hw_im_le : |w.im| ≤ 1 := by
      calc |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
      _ = 1 := hwn
    have hw_re_le : max 0 w.re ≤ 1 := max_le (by norm_num) (by
      calc w.re ≤ |w.re| := le_abs_self _
      _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      _ = 1 := hwn)
    have hdist_im : |w.im| < δ := by
      have : |w.im| = |(w - z).im| := by simp [him]
      rw [this]
      exact (Complex.abs_im_le_norm (w - z)).trans_lt (by simpa [dist_eq_norm] using hwd)
    rw [Real.dist_eq, sub_zero]
    unfold plemeljCounterexampleDensity
    by_cases hw0 : w.im = 0
    · rw [ite_eq_left hw0]; simpa using hε
    · rw [ite_eq_right hw0]
      have hw_im_pos : 0 < |w.im| := abs_pos.mpr hw0
      have hlog_gt : 2 / ε < Real.log (2 * Real.exp 1 / |w.im|) := by
        have hlt_exp : Real.exp (2 / ε) < 2 * Real.exp 1 / |w.im| := by
          rw [lt_div_iff₀ hw_im_pos]
          have hle : |w.im| < 2 * Real.exp 1 / Real.exp (2 / ε) :=
            hdist_im.trans_le (min_le_right _ _)
          linarith [(lt_div_iff₀ (Real.exp_pos _)).mp hle]
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt_exp
      have hlog_pos : 0 < Real.log (2 * Real.exp 1 / |w.im|) :=
        (by positivity : (0 : ℝ) < 2 / ε).trans hlog_gt
      have habs_sign : |(if 0 < w.im then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
      rw [abs_div, abs_mul, habs_sign, one_mul, abs_of_nonneg (le_max_left _ _),
        abs_of_pos hlog_pos]
      calc max 0 w.re / Real.log (2 * Real.exp 1 / |w.im|)
          ≤ 1 / Real.log (2 * Real.exp 1 / |w.im|) :=
            div_le_div_of_nonneg_right hw_re_le hlog_pos.le
        _ < 1 / (2 / ε) := one_div_lt_one_div_of_lt (by positivity) hlog_gt
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
  · have hcont_at : ContinuousAt (fun w : ℂ =>
        (if 0 < z.im then (1 : ℝ) else -1) * max 0 w.re /
          Real.log (2 * Real.exp 1 / |w.im|)) z := by
      have hlog_ne : Real.log (2 * Real.exp 1 / |z.im|) ≠ 0 := by
        have hz_le : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans_eq hzn
        linarith [plemelj_log_pos (abs_pos.mpr him) hz_le]
      have habs_ne : |z.im| ≠ 0 := abs_ne_zero.mpr him
      have hdiv_ne : 2 * Real.exp 1 / |z.im| ≠ 0 := div_ne_zero (by positivity) habs_ne
      have hden : ContinuousAt (fun w : ℂ => 2 * Real.exp 1 / |w.im|) z :=
        continuousAt_const.div (continuous_abs.comp Complex.continuous_im).continuousAt habs_ne
      refine ContinuousAt.div ?_ ?_ hlog_ne
      · exact continuousAt_const.mul (continuousAt_const.max Complex.continuous_re.continuousAt)
      · exact hden.log hdiv_ne
    refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · rcases lt_or_gt_of_ne him with hneg | hpos
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg)]
          with w hw
        have hw0 : w.im ≠ 0 := ne_of_lt hw
        have hnot : ¬ (0 < w.im) := not_lt.mpr hw.le
        have hnotz : ¬ (0 < z.im) := not_lt.mpr hneg.le
        simp [plemeljCounterexampleDensity, hw0, hnot, hnotz]
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos)]
          with w hw
        have hw0 : w.im ≠ 0 := ne_of_gt hw
        simp [plemeljCounterexampleDensity, hw0, hw, hpos]
    · simp [plemeljCounterexampleDensity, him]

private lemma circleMap_sub_one_eq (t : ℝ) :
    circleMap (0 : ℂ) 1 t - 1 =
      Complex.exp ((t / 2 : ℝ) * I) * (2 * I * (Real.sin (t / 2) : ℂ)) := by
  simp only [circleMap_zero, Complex.ofReal_one, one_mul]
  have hsin : (Real.sin (t / 2) : ℂ) =
      (Complex.exp ((t / 2 : ℝ) * I) - Complex.exp (-((t / 2 : ℝ) * I))) / (2 * I) := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    have h2I : (2 * I : ℂ) ≠ 0 := by simp
    field_simp [h2I]
    ring_nf
    simp [Complex.I_sq]
  rw [hsin]
  have h2I : (2 * I : ℂ) ≠ 0 := by simp
  field_simp [h2I]
  rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  congr 2
  push_cast; ring

private lemma norm_circleMap_sub_one (t : ℝ) :
    ‖circleMap 0 1 t - 1‖ = 2 * |Real.sin (t / 2)| := by
  rw [circleMap_sub_one_eq t, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma circleMap_cauchy_re (t : ℝ) (hsin : Real.sin (t / 2) ≠ 0) :
    ((1 : ℂ) / (circleMap 0 1 t - 1) * deriv (circleMap 0 1) t).re =
      Real.cos (t / 2) / (2 * Real.sin (t / 2)) := by
  have hsub := circleMap_sub_one_eq t
  have hderiv : deriv (circleMap (0 : ℂ) 1) t =
      Complex.exp ((t / 2 : ℝ) * I) * Complex.exp ((t / 2 : ℝ) * I) * I := by
    rw [deriv_circleMap, circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_add]
    congr 1; congr 1; push_cast; ring
  have hexp_ne : Complex.exp ((t / 2 : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hsin_ne : (Real.sin (t / 2) : ℂ) ≠ 0 := by exact_mod_cast hsin
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hval : (1 : ℂ) / (circleMap 0 1 t - 1) * deriv (circleMap 0 1) t =
      Complex.exp ((t / 2 : ℝ) * I) / (2 * (Real.sin (t / 2) : ℂ)) := by
    rw [hsub, hderiv]
    field_simp [hexp_ne, hsin_ne, hI_ne]
  have hden : (2 * (Real.sin (t / 2) : ℂ)) = ((2 * Real.sin (t / 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [hval, hden, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]

private lemma plemelj_integrand_re_nonneg (ε t : ℝ) (hε : 0 < ε) (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * Real.pi) :
    0 ≤ (if ‖circleMap 0 1 t - 1‖ > ε then
      ((plemeljCounterexampleDensity (circleMap 0 1 t) : ℂ) / (circleMap 0 1 t - 1)) *
        deriv (circleMap 0 1) t else 0).re := by
  split_ifs with hcut
  · have ht0_lt : 0 < t := by
      rcases eq_or_lt_of_le ht0 with rfl | h
      · exfalso; simp [circleMap_zero] at hcut; linarith
      · exact h
    have ht2_lt : t < 2 * Real.pi := by
      rcases eq_or_lt_of_le ht2 with rfl | h
      · exfalso; simp [circleMap_zero, Complex.exp_two_pi_mul_I] at hcut; linarith
      · exact h
    have hsin_half : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hre : (((plemeljCounterexampleDensity (circleMap 0 1 t) : ℂ) / (circleMap 0 1 t - 1)) *
        deriv (circleMap 0 1) t).re =
        plemeljCounterexampleDensity (circleMap 0 1 t) *
          (Real.cos (t / 2) / (2 * Real.sin (t / 2))) := by
      have heq : ((plemeljCounterexampleDensity (circleMap 0 1 t) : ℂ) / (circleMap 0 1 t - 1)) *
          deriv (circleMap 0 1) t =
          (plemeljCounterexampleDensity (circleMap 0 1 t) : ℂ) *
            ((1 : ℂ) / (circleMap 0 1 t - 1) * deriv (circleMap 0 1) t) := by ring
      rw [heq, Complex.re_ofReal_mul, circleMap_cauchy_re t hsin_half.ne']
    rw [hre]
    have hcm_re : (circleMap 0 1 t).re = Real.cos t := by
      rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_re]
    have hcm_im : (circleMap 0 1 t).im = Real.sin t := by
      rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_im]
    unfold plemeljCounterexampleDensity
    rw [hcm_re, hcm_im]
    split_ifs with hs0 hspos
    · simp
    · have hlog : 0 < Real.log (2 * Real.exp 1 / |Real.sin t|) := by
        linarith [plemelj_log_pos (abs_pos.mpr hs0) (Real.abs_sin_le_one t)]
      have ht_lt_pi : t < Real.pi := by
        by_contra hge
        push Not at hge
        have hsin_nn : 0 ≤ Real.sin (t - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hsin_nn
        linarith
      have hcos_half : 0 ≤ Real.cos (t / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have h1 : 0 ≤ (1 : ℝ) * max 0 (Real.cos t) / Real.log (2 * Real.exp 1 / |Real.sin t|) :=
        div_nonneg (by simp) hlog.le
      have h2 : 0 ≤ Real.cos (t / 2) / (2 * Real.sin (t / 2)) := div_nonneg hcos_half (by positivity)
      exact mul_nonneg h1 h2
    · have hlog : 0 < Real.log (2 * Real.exp 1 / |Real.sin t|) := by
        linarith [plemelj_log_pos (abs_pos.mpr hs0) (Real.abs_sin_le_one t)]
      have hsneg : Real.sin t < 0 := lt_of_le_of_ne (not_lt.mp hspos) hs0
      have ht_gt_pi : Real.pi < t := by
        by_contra hle
        push Not at hle
        have := Real.sin_nonneg_of_nonneg_of_le_pi ht0 hle
        linarith
      have hcos_half : Real.cos (t / 2) ≤ 0 := by
        have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := t / 2) (by linarith) (by linarith)
        exact this
      have h1 : (-1 : ℝ) * max 0 (Real.cos t) / Real.log (2 * Real.exp 1 / |Real.sin t|) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [le_max_left (0 : ℝ) (Real.cos t)]) hlog.le
      have h2 : Real.cos (t / 2) / (2 * Real.sin (t / 2)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hcos_half (by positivity)
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · simp

/-- Counterexample to printed Appendix B.3, Theorem 10 (`e002`): there exists a function
`f : ℂ → ℂ` continuous on the positively oriented unit circle `𝕋 = Metric.sphere 0 1`
for which the Euclidean-ball Cauchy principal value integral at `z₀ = 1` does not exist
(the real part of the truncated integral diverges to `+∞` as `ε ↓ 0`). -/
theorem theorem10_plemelj_continuous_counterexample :
    ∃ f : ℂ → ℂ, ContinuousOn f (Metric.sphere (0 : ℂ) 1) ∧
      ¬ CauchyPVExistsAt (circleMap 0 1) 0 (2 * Real.pi) (fun u => f u / (u - 1)) 1 := by
  let f : ℂ → ℂ := fun z => (plemeljCounterexampleDensity z : ℂ)
  refine ⟨f, Complex.continuous_ofReal.comp_continuousOn plemeljCounterexampleDensity_continuousOn_circle, ?_⟩
  rintro ⟨L, hInt, hTend⟩
  -- For small positive ε, the real part of the truncated integral exceeds any bound M.
  have hReTend : Tendsto (fun ε : ℝ =>
      (∫ t in (0 : ℝ)..2 * Real.pi,
        if ‖circleMap 0 1 t - 1‖ > ε then
          (f (circleMap 0 1 t) / (circleMap 0 1 t - 1)) * deriv (circleMap 0 1) t else 0).re)
      (𝓝[>] 0) (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp hTend
  have hBound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ t in (0 : ℝ)..2 * Real.pi,
        if ‖circleMap 0 1 t - 1‖ > ε then
          (f (circleMap 0 1 t) / (circleMap 0 1 t - 1)) * deriv (circleMap 0 1) t else 0).re <
        L.re + 1 :=
    hReTend.eventually (gt_mem_nhds (by linarith))
  -- Pick a small ε > 0 where integrability and `< L.re + 1` hold, and log(log(2e / sin α)) is huge.
  let B : ℝ := max 1 (2 * (L.re + 1) + Real.log (Real.log (2 * Real.exp 1 / Real.sin (Real.pi / 3))) + 1)
  let ε₀ : ℝ := min (1 / 2) (Real.exp 1 / Real.exp (Real.exp B))
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hIoo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hε_int, hε_ub⟩ := (hIoo.and (hInt.and hBound)).exists
  have hε_half : ε < 1 / 2 := hε_lt.trans_le (min_le_left _ _)
  -- Set a := 2 * ε. Since sin(ε) > ε/2 (for ε < 1/2), 2*sin(a/2) = 2*sin(ε) > ε.
  have hsin_eps : ε / 2 < Real.sin ε := by
    have h := Real.sin_gt_sub_cube hε_pos
    nlinarith [sq_nonneg ε]
  let a : ℝ := 2 * ε
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have ha_lt_pi3 : a < Real.pi / 3 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    dsimp [a]; linarith
  have hpi3_lt_2pi : Real.pi / 3 < 2 * Real.pi := by linarith [Real.pi_pos]
  let G : ℝ → ℝ := fun t =>
    (if ‖circleMap 0 1 t - 1‖ > ε then
      (f (circleMap 0 1 t) / (circleMap 0 1 t - 1)) * deriv (circleMap 0 1) t else 0).re
  have hG_int : IntervalIntegrable G volume 0 (2 * Real.pi) :=
    ⟨Complex.reCLM.integrable_comp hε_int.1, Complex.reCLM.integrable_comp hε_int.2⟩
  have hre_eq : (∫ t in (0 : ℝ)..2 * Real.pi,
      if ‖circleMap 0 1 t - 1‖ > ε then
        (f (circleMap 0 1 t) / (circleMap 0 1 t - 1)) * deriv (circleMap 0 1) t else 0).re =
      ∫ t in (0 : ℝ)..2 * Real.pi, G t :=
    (Complex.reCLM.intervalIntegral_comp_comm hε_int).symm
  -- Split [0, 2π] = [0, a] ∪ [a, π/3] ∪ [π/3, 2π] and drop the nonneg outer pieces.
  have hG_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ G t :=
    fun t ht => plemelj_integrand_re_nonneg ε t hε_pos ht.1 ht.2
  have hInt_0a : IntervalIntegrable G volume 0 a :=
    hG_int.mono_set (by rw [Set.uIcc_of_le ha_pos.le, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hInt_a2 : IntervalIntegrable G volume a (2 * Real.pi) :=
    hG_int.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc ha_pos.le le_rfl)
  have hInt_ap : IntervalIntegrable G volume a (Real.pi / 3) :=
    hInt_a2.mono_set (by rw [Set.uIcc_of_le ha_lt_pi3.le, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl hpi3_lt_2pi.le)
  have hInt_p2 : IntervalIntegrable G volume (Real.pi / 3) (2 * Real.pi) :=
    hInt_a2.mono_set (by rw [Set.uIcc_of_le hpi3_lt_2pi.le, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc ha_lt_pi3.le le_rfl)
  have h0a_nn : 0 ≤ ∫ t in (0 : ℝ)..a, G t :=
    intervalIntegral.integral_nonneg ha_pos.le (fun t ht => hG_nonneg t ⟨ht.1, by linarith [ht.2]⟩)
  have hp2_nn : 0 ≤ ∫ t in (Real.pi / 3)..(2 * Real.pi), G t :=
    intervalIntegral.integral_nonneg hpi3_lt_2pi.le (fun t ht => hG_nonneg t ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hInt_0a hInt_a2
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hInt_ap hInt_p2
  have hlb_mid : ∫ t in a..(Real.pi / 3), G t ≤ ∫ t in (0 : ℝ)..2 * Real.pi, G t := by
    linarith
  -- Lower bound G on [a, π/3] by the exact derivative of -(1/2) * log (log (2e / sin t)).
  let F : ℝ → ℝ := fun t => -(1 / 2) * Real.log (Real.log (2 * Real.exp 1 / Real.sin t))
  let F' : ℝ → ℝ := fun t => (1 / 2) * (Real.cos t / (Real.sin t * Real.log (2 * Real.exp 1 / Real.sin t)))
  have hF_deriv : ∀ t ∈ Set.uIcc a (Real.pi / 3), HasDerivAt F (F' t) t := by
    intro t ht
    rw [Set.uIcc_of_le ha_lt_pi3.le] at ht
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hlog_pos : 0 < Real.log (2 * Real.exp 1 / Real.sin t) := by
      have h := plemelj_log_pos (by rw [abs_of_pos hsin_pos]; exact hsin_pos) (Real.abs_sin_le_one t)
      rw [abs_of_pos hsin_pos] at h; linarith
    have hq_pos : 0 < 2 * Real.exp 1 / Real.sin t := div_pos (by positivity) hsin_pos
    have hd1 : HasDerivAt (fun x => 2 * Real.exp 1 / Real.sin x)
        (-(2 * Real.exp 1 * Real.cos t) / Real.sin t ^ 2) t := by
      have h := (hasDerivAt_const t (2 * Real.exp 1)).div (Real.hasDerivAt_sin t) hsin_pos.ne'
      convert h using 1; ring
    have hd2 : HasDerivAt (fun x => Real.log (2 * Real.exp 1 / Real.sin x))
        (-(Real.cos t) / Real.sin t) t := by
      have h := hd1.log hq_pos.ne'
      convert h using 1
      field_simp [hsin_pos.ne', (Real.exp_pos 1).ne']
    have hd3 : HasDerivAt (fun x => Real.log (Real.log (2 * Real.exp 1 / Real.sin x)))
        (-(Real.cos t) / (Real.sin t * Real.log (2 * Real.exp 1 / Real.sin t))) t := by
      have h := hd2.log hlog_pos.ne'
      convert h using 1
      field_simp [hsin_pos.ne', hlog_pos.ne']
    have hd4 := hd3.const_mul (-(1 / 2 : ℝ))
    convert hd4 using 1
    dsimp [F']; ring
  have hF'_cont : ContinuousOn F' (Set.uIcc a (Real.pi / 3)) := by
    rw [Set.uIcc_of_le ha_lt_pi3.le]
    intro t ht
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hlog_pos : 0 < Real.log (2 * Real.exp 1 / Real.sin t) := by
      have h := plemelj_log_pos (by rw [abs_of_pos hsin_pos]; exact hsin_pos) (Real.abs_sin_le_one t)
      rw [abs_of_pos hsin_pos] at h; linarith
    have hq_ne : 2 * Real.exp 1 / Real.sin t ≠ 0 := (div_pos (by positivity) hsin_pos).ne'
    have hquot : ContinuousAt (fun x : ℝ => 2 * Real.exp 1 / Real.sin x) t :=
      continuousAt_const.div Real.continuous_sin.continuousAt hsin_pos.ne'
    refine (continuousAt_const.mul (Real.continuous_cos.continuousAt.div
      (Real.continuous_sin.continuousAt.mul (hquot.log hq_ne))
      (mul_ne_zero hsin_pos.ne' hlog_pos.ne'))).continuousWithinAt
  have hF'_int : IntervalIntegrable F' volume a (Real.pi / 3) :=
    hF'_cont.intervalIntegrable
  have hFTC : ∫ t in a..(Real.pi / 3), F' t = F (Real.pi / 3) - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
  have hF'_le_G : ∀ t ∈ Set.Icc a (Real.pi / 3), F' t ≤ G t := by
    intro t ht
    have hsin_half_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hcut : ‖circleMap 0 1 t - 1‖ > ε := by
      rw [norm_circleMap_sub_one, abs_of_pos hsin_half_pos]
      have hmono : Real.sin ε ≤ Real.sin (t / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ht.2]) (by dsimp [a] at ht; linarith [ht.1])
      linarith
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
    have hlog_pos : 0 < Real.log (2 * Real.exp 1 / Real.sin t) := by
      have h := plemelj_log_pos (by rw [abs_of_pos hsin_pos]; exact hsin_pos) (Real.abs_sin_le_one t)
      rw [abs_of_pos hsin_pos] at h; linarith
    have hG_eq : G t =
        (Real.cos t / Real.log (2 * Real.exp 1 / Real.sin t)) *
          (Real.cos (t / 2) / (2 * Real.sin (t / 2))) := by
      dsimp only [G, f]
      rw [ite_eq_left hcut]
      have heq : ((plemeljCounterexampleDensity (circleMap 0 1 t) : ℂ) / (circleMap 0 1 t - 1)) *
          deriv (circleMap 0 1) t =
          (plemeljCounterexampleDensity (circleMap 0 1 t) : ℂ) *
            ((1 : ℂ) / (circleMap 0 1 t - 1) * deriv (circleMap 0 1) t) := by ring
      rw [heq, Complex.re_ofReal_mul, circleMap_cauchy_re t hsin_half_pos.ne']
      congr 1
      have hcm_re : (circleMap 0 1 t).re = Real.cos t := by
        rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_re]
      have hcm_im : (circleMap 0 1 t).im = Real.sin t := by
        rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_im]
      unfold plemeljCounterexampleDensity
      rw [hcm_re, hcm_im, ite_eq_right hsin_pos.ne', ite_eq_left hsin_pos, one_mul,
        max_eq_right hcos_pos.le, abs_of_pos hsin_pos]
    rw [hG_eq]
    -- Since sin t = 2 sin(t/2) cos(t/2) and cos²(t/2) ≥ 1/2 on [0, π/3]:
    have hdouble : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2)
      rwa [show 2 * (t / 2) = t by ring] at this
    have hcos_half_ge : (1 / 2 : ℝ) ≤ Real.cos (t / 2) ^ 2 := by
      have hcos_t2 : Real.cos (Real.pi / 4) ≤ Real.cos (t / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [Real.pi_pos]) (by linarith [ht.2])
      rw [Real.cos_pi_div_four] at hcos_t2
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [F']
    have hrewrite : (Real.cos t / Real.log (2 * Real.exp 1 / Real.sin t)) *
        (Real.cos (t / 2) / (2 * Real.sin (t / 2))) =
        Real.cos (t / 2) ^ 2 * (Real.cos t / (Real.sin t * Real.log (2 * Real.exp 1 / Real.sin t))) := by
      rw [hdouble]
      have hch_ne : Real.cos (t / 2) ≠ 0 := by
        have := Real.cos_pos_of_mem_Ioo (x := t / 2) ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
        exact this.ne'
      field_simp [hsin_half_pos.ne', hch_ne, hlog_pos.ne']
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_right hcos_half_ge (div_nonneg hcos_pos.le (mul_nonneg hsin_pos.le hlog_pos.le))
  have hmid_lb : F (Real.pi / 3) - F a ≤ ∫ t in a..(Real.pi / 3), G t := by
    rw [← hFTC]
    exact intervalIntegral.integral_mono_on ha_lt_pi3.le hF'_int hInt_ap hF'_le_G
  -- Now show `L.re + 1 ≤ F (π/3) - F a` using `ε < exp 1 / exp (exp B)`.
  have hsin_a_le : Real.sin a ≤ 2 * ε := by
    dsimp [a]
    exact (Real.sin_le (by positivity)).trans le_rfl
  have hsin_a_pos : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi ha_pos (by linarith [Real.pi_pos])
  have hlog_big : Real.exp B < Real.log (2 * Real.exp 1 / Real.sin a) := by
    have hlt_exp : Real.exp (Real.exp B) < 2 * Real.exp 1 / Real.sin a := by
      have hε_small : ε < Real.exp 1 / Real.exp (Real.exp B) := hε_lt.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (Real.exp_pos _)] at hε_small
      rw [lt_div_iff₀ hsin_a_pos]
      nlinarith [Real.exp_pos (Real.exp B)]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt_exp
  have hloglog_big : B < Real.log (Real.log (2 * Real.exp 1 / Real.sin a)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlog_big
  have hB_ge : 2 * (L.re + 1) + Real.log (Real.log (2 * Real.exp 1 / Real.sin (Real.pi / 3))) + 1 ≤ B :=
    le_max_right _ _
  have hF_diff : L.re + 1 < F (Real.pi / 3) - F a := by
    dsimp only [F]
    linarith
  rw [hre_eq] at hε_ub
  linarith

end Qatlib.Papers.CompQSPBernt25.MainResults
