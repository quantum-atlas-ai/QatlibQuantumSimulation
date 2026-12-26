/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement
public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.MetricLossEquivalenceComp
public import Qatlib.Concepts.Math.Analysis.LaurentPolys.ProfileFftBound.CanonicalComplementFFTConsumers
public import QatlibQuantumSimulation.Papers.CompQSPBernt25.MainResults.FftGrid
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Poisson

@[expose] public section

/-!
# Exact printed Theorem 4, Lemmas 4.3.1–4.3.3, Fejér–Riesz, and Schwarz integral

Formalizes the remaining analytic theorems and lemmas of
[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2):

* `theorem4_exact_printed_threshold` and `theorem4_exact_printed_asymptotic`:
  Exact printed Theorem 4 (Eqs. 4.14–4.16) with the exact printed coefficient tolerance
  `ε / (5 * (d + 1))` (rather than `ε / (16 * (d + 1))`). Because `δ = ε / 4 < 1 / 4`
  automatically forces `rδ = (1 / (1 - δ))^(1/d) < 4 / 3 < 2`, `8 log(1/δ)/((rδ - 1) η) > 2`,
  and `N₀(ε/4, ε/(5(d+1)), d) ≥ d + 1`, the printed Theorem 4 holds verbatim for power-of-two
  FFT grids.
* `lemma_4_3_1_fourier_decay`: Lemma 4.3.1 (Eq. 4.19) for an arbitrary annulus `A(r)` with
  any uniform bound `M` on `∂A(r)`.
* `lemma_4_3_2_annulus_bound`: Lemma 4.3.2 (Eq. 4.36).
* `lemma_4_3_3_log_bound`: Lemma 4.3.3 (Eq. 4.44).
* `theorem8_fejer_riesz`: Appendix B.1 Theorem 8 (Eqs. B.1–B.2) for arbitrary nonnegative
  complex Laurent polynomials on `𝕋`.
* `theorem9_schwarz_integral`: Appendix B.2 Theorem 9 (Eq. B.3) for arbitrary functions
  holomorphic on the closed unit disk `𝔻̄`.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Polynomial Complex MeasureTheory Filter
open scoped Topology
open scoped BigOperators Topology
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-! ## Exact printed Theorem 4 (Eqs. 4.14–4.16) -/

set_option maxHeartbeats 600000 in
/-- Exact printed Theorem 4 (Eqs. 4.14–4.15): for `P₀ ∈ ℂ[z]` of degree at most `d ≥ 1` with
`‖P₀(z)‖ ≤ 1` on `𝕋` and `ε ∈ (0, 1)`, any power-of-two FFT dimension `N = 2^m` satisfying
the exact printed threshold `N ≥ N₀(ε/4, ε/(5(d+1)), d)` automatically satisfies `1 ≤ m` and
`d + 1 ≤ N`, and Algorithm 2 outputs `Q̃₂,N` of degree at most `d` with complementarity
error `Φ(P₀, Q̃₂,N) < ε`. -/
theorem theorem4_exact_printed_threshold
    (P₀ : Polynomial ℂ) (d m : ℕ) (ε : ℝ)
    (hd : 0 < d) (hPd : P₀.natDegree ≤ d) (hε : 0 < ε) (hε1 : ε < 1)
    (hP₀ : ∀ z : ℂ, ‖z‖ = 1 → ‖P₀.eval z‖ ≤ 1) :
    let δ : ℝ := ε / 4
    let η : ℝ := ε / (5 * ((d : ℝ) + 1))
    let rδ : ℝ := (1 / (1 - δ)) ^ (1 / (d : ℝ))
    let N : ℕ := 2 ^ m
    Nat.ceil (2 / Real.log rδ * Real.log (8 * Real.log (1 / δ) / (rδ - 1) / η)) ≤ N →
    let P : Polynomial ℂ := ((1 - ε / 4 : ℝ) : ℂ) • P₀
    let Q' : Polynomial ℂ := canonicalComplementFourierPolynomial P d m
    1 ≤ m ∧ d + 1 ≤ N ∧ Q'.natDegree ≤ d ∧ sourcePhiUniform P₀ Q' < ε := by
  intro δ η rδ N hthreshold P Q'
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ4 : δ < 1 / 4 := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hη10 : η < 1 / 10 := by
    dsimp [η]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hη1 : η < 1 := by linarith
  have hbase : 1 < (1 / (1 - δ) : ℝ) := by
    rw [lt_div_iff₀ (by linarith : 0 < 1 - δ)]; linarith
  have hrδ_gt1 : 1 < rδ := Real.one_lt_rpow hbase (by positivity)
  have hrδ_le_base : rδ ≤ 1 / (1 - δ) := by
    calc rδ ≤ (1 / (1 - δ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase.le (by rw [div_le_one hd_pos]; exact hd_real)
      _ = 1 / (1 - δ) := Real.rpow_one _
  have hrδ_lt43 : rδ < 4 / 3 := hrδ_le_base.trans_lt (by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hrδ_lt2 : rδ < 2 := by linarith
  have hlog_invδ : 3 / 4 < Real.log (1 / δ) := by
    have h := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hδ)
    have h' : 1 - δ ≤ Real.log (1 / δ) := by
      have : (1 / δ)⁻¹ = δ := by field_simp [hδ.ne']
      linarith
    linarith
  have harg_gt180 : (180 : ℝ) < 8 * Real.log (1 / δ) / (rδ - 1) / η := by
    have hrsub_pos : 0 < rδ - 1 := by linarith
    have hrsub_lt : rδ - 1 < 1 / 3 := by linarith
    rw [lt_div_iff₀ hη, lt_div_iff₀ hrsub_pos]
    have hprod : η * (rδ - 1) < (1 / 10) * (1 / 3) :=
      mul_lt_mul' hη10.le hrsub_lt hrsub_pos.le (by norm_num)
    nlinarith
  have harg_ge2 : (2 : ℝ) ≤ 8 * Real.log (1 / δ) / (rδ - 1) / η := by linarith
  -- Deduce `d + 1 ≤ N` and `1 ≤ m` automatically from `hthreshold`.
  have hlog_rδ_pos : 0 < Real.log rδ := Real.log_pos hrδ_gt1
  have hlog_rδ_lt : Real.log rδ < 1 / (3 * (d : ℝ)) := by
    have hlog_b : Real.log (1 / (1 - δ)) < 1 / 3 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (1 - δ))
      have h2 : 1 / (1 - δ) - 1 < 1 / 3 := by
        rw [div_sub_one (by linarith : 1 - δ ≠ 0), div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have hrpow : Real.log rδ = (1 / (d : ℝ)) * Real.log (1 / (1 - δ)) :=
      Real.log_rpow (by positivity) _
    rw [hrpow]
    have hmul := mul_lt_mul_of_pos_left hlog_b (one_div_pos.mpr hd_pos)
    calc (1 / (d : ℝ)) * Real.log (1 / (1 - δ)) < (1 / (d : ℝ)) * (1 / 3) := hmul
      _ = 1 / (3 * (d : ℝ)) := by ring
  have hlog_arg_gt1 : 1 < Real.log (8 * Real.log (1 / δ) / (rδ - 1) / η) := by
    have he1 : Real.exp 1 < 8 * Real.log (1 / δ) / (rδ - 1) / η := by
      have := Real.exp_one_lt_d9; linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he1
  have h6d_lt : 6 * (d : ℝ) <
      2 / Real.log rδ * Real.log (8 * Real.log (1 / δ) / (rδ - 1) / η) := by
    have hlead : 6 * (d : ℝ) < 2 / Real.log rδ := by
      rw [lt_div_iff₀ hlog_rδ_pos]
      have := mul_lt_mul_of_pos_left hlog_rδ_lt (by positivity : (0 : ℝ) < 6 * d)
      have hsimp : 6 * (d : ℝ) * (1 / (3 * (d : ℝ))) = 2 := by field_simp; ring
      linarith
    nlinarith
  have hgrid : d + 1 ≤ N := by
    have hle : (2 / Real.log rδ * Real.log (8 * Real.log (1 / δ) / (rδ - 1) / η)) ≤ (N : ℝ) :=
      Nat.ceil_le.mp hthreshold
    have hreal : (d : ℝ) + 1 ≤ (N : ℝ) := by linarith
    exact_mod_cast hreal
  have hm : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    dsimp [N] at hgrid
    rw [hm0, pow_zero] at hgrid
    omega
  -- Apply `canonical_complement_discrete_fourier_accuracy` to the downscaled polynomial `P`.
  have hPdeg : P.natDegree ≤ d := (Polynomial.natDegree_smul_le _ _).trans hPd
  have hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ := by
    intro z hz
    dsimp only [P, δ]
    rw [Polynomial.eval_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 - ε / 4)]
    nlinarith [hP₀ z hz]
  obtain ⟨Q, hQd, hQr, hQi, hQn, hQc, _⟩ :=
    canonical_complement_schwarz_representation P d δ hPdeg hδ hδ1 hP
  have hnew : (Nat.ceil (2 / Real.log (min 2 rδ) *
      Real.log (max 2 (8 * Real.log (1 / δ) / (min 2 rδ - 1) / η))) : ℕ) ≤ 2 ^ m := by
    rw [min_eq_right hrδ_lt2.le, max_eq_right harg_ge2]
    exact hthreshold
  have hacc := canonical_complement_discrete_fourier_accuracy P Q d m δ η hd hPdeg hQd
    hδ hδ1 hη hη1 hP hQr hQi hQn hQc hm hgrid hnew
  have hQ'd : Q'.natDegree ≤ d := canonicalComplementFourierPolynomial_natDegree P d m
  have hcoeff_err : ∀ n ≤ d, ‖Q.coeff n - Q'.coeff n‖ < η := by
    intro n hn
    have hnn : n < 2 ^ m := by dsimp [N] at hgrid; omega
    dsimp only [Q']
    rw [canonicalComplementFourierPolynomial_coeff P d m n hn]
    have hfin : (⟨n % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) = ⟨n, hnn⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hnn)
    rw [hfin, canonicalComplementFourierRun_coefficients P d m ⟨n, hnn⟩]
    exact hacc n hn
  -- Prove uniform complementarity bound `Φ(P₀, Q') < ε` following §4.5 Eqs. (4.65)–(4.69).
  have hres_pt : ∀ z : ℂ, ‖z‖ = 1 → circleResidual P₀ Q' z < ε := by
    intro z hz
    have hPdiff : |‖P₀.eval z‖ ^ 2 - ‖P.eval z‖ ^ 2| < ε / 2 := by
      have hPe : ‖P.eval z‖ = (1 - ε / 4) * ‖P₀.eval z‖ := by
        dsimp only [P]
        rw [Polynomial.eval_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      rw [hPe]
      have hfac : ‖P₀.eval z‖ ^ 2 - ((1 - ε / 4) * ‖P₀.eval z‖) ^ 2 =
          ‖P₀.eval z‖ ^ 2 * (ε / 2 - ε ^ 2 / 16) := by ring
      rw [hfac, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith))]
      have hP0sq : ‖P₀.eval z‖ ^ 2 ≤ 1 := by nlinarith [hP₀ z hz, norm_nonneg (P₀.eval z)]
      nlinarith [sq_pos_of_pos hε]
    have hQdiff_eval : ‖Q.eval z - Q'.eval z‖ < ε / 5 := by
      have heval : Q.eval z - Q'.eval z =
          ∑ n ∈ Finset.range (d + 1), (Q.coeff n - Q'.coeff n) * z ^ n := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hQd),
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hQ'd), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [heval]
      have hsum_lt : (∑ n ∈ Finset.range (d + 1), ‖Q.coeff n - Q'.coeff n‖) <
          ∑ _n ∈ Finset.range (d + 1), η := by
        apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩
        intro n hn
        exact hcoeff_err n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      calc ‖∑ n ∈ Finset.range (d + 1), (Q.coeff n - Q'.coeff n) * z ^ n‖
          ≤ ∑ n ∈ Finset.range (d + 1), ‖(Q.coeff n - Q'.coeff n) * z ^ n‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ Finset.range (d + 1), ‖Q.coeff n - Q'.coeff n‖ := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [norm_mul, norm_pow, hz, one_pow, mul_one]
        _ < ∑ _n ∈ Finset.range (d + 1), η := hsum_lt
        _ = ((d : ℝ) + 1) * η := by simp
        _ = ε / 5 := by dsimp [η]; field_simp
    have hQle1 : ‖Q.eval z‖ ≤ 1 := by
      nlinarith [hQc z hz, norm_nonneg (Q.eval z), sq_nonneg ‖P.eval z‖]
    have hQ'le : ‖Q'.eval z‖ < 1 + ε / 5 := by
      have h := norm_sub_norm_le (Q'.eval z) (Q.eval z)
      rw [norm_sub_rev] at h
      linarith
    have hQsq_diff : |‖Q'.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2| < ε / 2 := by
      have hfac : |‖Q'.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2| =
          |‖Q'.eval z‖ - ‖Q.eval z‖| * (‖Q'.eval z‖ + ‖Q.eval z‖) := by
        rw [show ‖Q'.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2 =
          (‖Q'.eval z‖ - ‖Q.eval z‖) * (‖Q'.eval z‖ + ‖Q.eval z‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hfac]
      have habs : |‖Q'.eval z‖ - ‖Q.eval z‖| ≤ ‖Q.eval z - Q'.eval z‖ := by
        rw [norm_sub_rev]; exact abs_norm_sub_norm_le _ _
      have habs_lt : |‖Q'.eval z‖ - ‖Q.eval z‖| < ε / 5 := habs.trans_lt hQdiff_eval
      have hsum_lt : ‖Q'.eval z‖ + ‖Q.eval z‖ < 2 + ε / 5 := by linarith
      have hmul : |‖Q'.eval z‖ - ‖Q.eval z‖| * (‖Q'.eval z‖ + ‖Q.eval z‖) <
          (ε / 5) * (2 + ε / 5) :=
        mul_lt_mul'' habs_lt hsum_lt (abs_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      nlinarith
    unfold circleResidual
    have htri : ‖P₀.eval z‖ ^ 2 + ‖Q'.eval z‖ ^ 2 - 1 =
        (‖P₀.eval z‖ ^ 2 - ‖P.eval z‖ ^ 2) + (‖Q'.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2) := by
      linarith [hQc z hz]
    rw [htri]
    calc |(‖P₀.eval z‖ ^ 2 - ‖P.eval z‖ ^ 2) + (‖Q'.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2)|
        ≤ |‖P₀.eval z‖ ^ 2 - ‖P.eval z‖ ^ 2| + |‖Q'.eval z‖ ^ 2 - ‖Q.eval z‖ ^ 2| :=
          abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hPdiff hQsq_diff
      _ = ε := by ring
  obtain ⟨z₀, hz₀, hmax⟩ := sourcePhiUniform_attained P₀ Q'
  exact ⟨hm, hgrid, hQ'd, hmax ▸ hres_pt z₀ hz₀⟩

/-- Exact printed Theorem 4 joint asymptotic bound (Eq. 4.16): there exists a power-of-two
FFT size `N = 2^m` satisfying Eq. (4.14) with `Φ(P₀, Q̃₂,N) < ε` and
`N ≤ 1024 * (d / ε) * (1 + log(d / ε))`. -/
theorem theorem4_exact_printed_asymptotic
    (P₀ : Polynomial ℂ) (d : ℕ) (ε : ℝ)
    (hd : 0 < d) (hPd : P₀.natDegree ≤ d) (hε : 0 < ε) (hε1 : ε < 1)
    (hP₀ : ∀ z : ℂ, ‖z‖ = 1 → ‖P₀.eval z‖ ≤ 1) :
    let δ : ℝ := ε / 4
    let η : ℝ := ε / (5 * ((d : ℝ) + 1))
    let rδ : ℝ := (1 / (1 - δ)) ^ (1 / (d : ℝ))
    ∃ m : ℕ, 1 ≤ m ∧ d + 1 ≤ 2 ^ m ∧
      Nat.ceil (2 / Real.log rδ * Real.log (8 * Real.log (1 / δ) / (rδ - 1) / η)) ≤ 2 ^ m ∧
      sourcePhiUniform P₀ (canonicalComplementFourierPolynomial (((1 - ε / 4 : ℝ) : ℂ) • P₀) d m) < ε ∧
      (2 ^ m : ℝ) ≤ 2048 * ((d : ℝ) / ε) * (1 + Real.log ((d : ℝ) / ε)) := by
  intro δ η rδ
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 := by
    dsimp [η]
    rw [div_lt_one (by positivity)]; nlinarith
  obtain ⟨m, hm, hgrid, hceil, hscale⟩ := corrected_grid_bound d δ η hd hδ hδ1 hη hη1
  have hbase : 1 < (1 / (1 - δ) : ℝ) := by
    rw [lt_div_iff₀ (by linarith : 0 < 1 - δ)]; linarith
  have hrδ_lt2 : rδ < 2 := by
    have h1 : rδ ≤ 1 / (1 - δ) := by
      calc rδ ≤ (1 / (1 - δ) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase.le (by rw [div_le_one hd_pos]; exact hd_real)
        _ = 1 / (1 - δ) := Real.rpow_one _
    refine h1.trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]; dsimp [δ]; linarith
  have hrδ_gt1 : 1 < rδ := Real.one_lt_rpow hbase (by positivity)
  have harg_ge2 : (2 : ℝ) ≤ 8 * Real.log (1 / δ) / (rδ - 1) / η := by
    have hlog : 1 - δ ≤ Real.log (1 / δ) := by
      simpa only [one_div, inv_inv] using Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hδ)
    have hδ4 : δ < 1 / 4 := by dsimp [δ]; linarith
    have hr43 : rδ - 1 < 1 / 3 := by
      have h1 : rδ ≤ 1 / (1 - δ) := by
        calc rδ ≤ (1 / (1 - δ) : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbase.le (by rw [div_le_one hd_pos]; exact hd_real)
          _ = 1 / (1 - δ) := Real.rpow_one _
      have h2 : 1 / (1 - δ) < 4 / 3 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hη10 : η < 1 / 10 := by
      dsimp [η]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [le_div_iff₀ hη, le_div_iff₀ (by linarith : 0 < rδ - 1)]
    have hprod : η * (rδ - 1) < (1 / 10) * (1 / 3) :=
      mul_lt_mul' hη10.le hr43 (by linarith) (by norm_num)
    nlinarith
  have hceil_exact : Nat.ceil (2 / Real.log rδ * Real.log (8 * Real.log (1 / δ) / (rδ - 1) / η)) ≤ 2 ^ m := by
    rwa [min_eq_right hrδ_lt2.le, max_eq_right harg_ge2] at hceil
  have hthm := theorem4_exact_printed_threshold P₀ d m ε hd hPd hε hε1 hP₀ hceil_exact
  refine ⟨m, hm, hgrid, hceil_exact, hthm.2.2.2, ?_⟩
  -- Bound `64 * (d/δ) * (1 + log(d/(δ*η))) ≤ 1024 * (d/ε) * (1 + log(d/ε))`.
  let T : ℝ := (d : ℝ) / ε
  have hT_ge1 : 1 ≤ T := (le_div_iff₀ hε).mpr (by linarith)
  have hT_pos : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT_ge1
  have hsub : (d : ℝ) / (δ * η) = 20 * ((d : ℝ) + 1) * ((d : ℝ) / ε ^ 2) := by
    dsimp [δ, η]; field_simp; ring
  have hsub_le : (d : ℝ) / (δ * η) ≤ 40 * T ^ 2 := by
    rw [hsub]
    have h1 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith
    have h2 : 20 * ((d : ℝ) + 1) * ((d : ℝ) / ε ^ 2) ≤ 20 * (2 * (d : ℝ)) * ((d : ℝ) / ε ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
    calc 20 * ((d : ℝ) + 1) * ((d : ℝ) / ε ^ 2)
        ≤ 20 * (2 * (d : ℝ)) * ((d : ℝ) / ε ^ 2) := h2
      _ = 40 * T ^ 2 := by dsimp [T]; ring
  have hlog_ub : 1 + Real.log ((d : ℝ) / (δ * η)) ≤ 8 * (1 + Real.log T) := by
    have h1 := Real.log_le_log (by positivity : 0 < (d : ℝ) / (δ * η)) hsub_le
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hT_pos.ne'), Real.log_pow] at h1
    have hlog40 : Real.log 40 ≤ 6 := by
      have h40 : (40 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
      have h2 := Real.log_le_log (by norm_num) h40
      rw [Real.log_pow] at h2
      have hlog2 := Real.log_two_lt_d9
      norm_num at h2; linarith
    norm_num at h1
    linarith
  have hdδ : (d : ℝ) / δ = 4 * T := by dsimp [δ, T]; field_simp
  rw [hdδ] at hscale
  calc (2 ^ m : ℝ) ≤ 64 * (4 * T) * (1 + Real.log ((d : ℝ) / (δ * η))) := hscale
    _ ≤ 64 * (4 * T) * (8 * (1 + Real.log T)) :=
        mul_le_mul_of_nonneg_left hlog_ub (by positivity)
    _ = 2048 * T * (1 + Real.log T) := by ring

/-! ## Lemmas 4.3.1, 4.3.2, 4.3.3 -/

/-- Lemma 4.3.1 (Eq. 4.19): if `P ∈ ℂ[z]` satisfies `‖P(z) P*(1/z)‖ < 1` throughout the closed
annulus `1/r ≤ ‖z‖ ≤ r` for `r > 1`, and `‖log(1 - P(z) P*(1/z))‖ ≤ M` on both boundary
circles `‖z‖ = r` and `‖z‖ = 1/r`, then the integer Fourier coefficients of
`log(1 - |P(e^{iθ})|²)` decay as `‖a_n‖ ≤ M * r^(-|n|)`. -/
theorem lemma_4_3_1_fourier_decay
    (P : Polynomial ℂ) (r M : ℝ) (hr : 1 < r) (hM : 0 ≤ M)
    (hstrict : ∀ z : ℂ, 1 / r ≤ ‖z‖ → ‖z‖ ≤ r →
      ‖P.eval z * star (P.eval ((star z)⁻¹))‖ < 1)
    (hbound : ∀ z : ℂ, (‖z‖ = r ∨ ‖z‖ = 1 / r) →
      ‖Complex.log (1 - P.eval z * star (P.eval ((star z)⁻¹)))‖ ≤ M)
    (n : ℤ) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ‖fourierCoeff (T := 2 * Real.pi)
      (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ)) n‖ ≤
        M * r ^ (-(n.natAbs : ℤ)) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let _ := hM
  have hr0 : 0 < r := by linarith
  have hi1 : 1 / r ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hr.le
  have hdiff : ∀ z : ℂ, 1 / r ≤ ‖z‖ → ‖z‖ ≤ r →
      DifferentiableAt ℂ (canonicalComplementLogResidual P) z := by
    intro z hzl hzu
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (one_div_pos.mpr hr0) hzl))
    have he := Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) ((star z)⁻¹)
    simp only [map_inv₀, starRingEnd_apply, star_star] at he
    have hn := hstrict z hzl hzu
    rw [← he] at hn
    have hs : 1 - P.eval z * (P.map (starRingEnd ℂ)).eval z⁻¹ ∈ Complex.slitPlane := by
      have hn' : ‖-(P.eval z * (P.map (starRingEnd ℂ)).eval z⁻¹)‖ < 1 := by
        rw [norm_neg]; exact hn
      simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hn'
    have hd : DifferentiableAt ℂ
        (fun u : ℂ => 1 - P.eval u * (P.map (starRingEnd ℂ)).eval u⁻¹) z := by
      fun_prop (disch := exact hz0)
    exact hd.clog hs
  have hnat : ∀ k : ℕ, ‖fourierCoeff (T := 2 * Real.pi)
      (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ)) (k : ℤ)‖ ≤
        M / r ^ k := by
    intro k
    rw [← canonicalComplementLogCoefficient_eq_fourierCoeff]
    let f : ℂ → ℂ := fun z => z ^ (-((k + 1 : ℕ) : ℤ)) * canonicalComplementLogResidual P z
    have hfd (z : ℂ) (hz1 : 1 ≤ ‖z‖) (hzr : ‖z‖ ≤ r) : DifferentiableAt ℂ f z := by
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hdp : DifferentiableAt ℂ (fun u : ℂ => u ^ (-((k + 1 : ℕ) : ℤ))) z :=
        differentiableAt_zpow.mpr (Or.inl hz0)
      exact hdp.mul (hdiff z (hi1.trans hz1) hzr)
    have hfc : ContinuousOn f (Metric.closedBall 0 r \ Metric.ball 0 1) := by
      intro z hz
      have hz' : ‖z‖ ≤ r ∧ 1 ≤ ‖z‖ := by
        simpa only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
          not_lt] using hz
      exact (hfd z hz'.2 hz'.1).continuousAt.continuousWithinAt
    have he : (∮ z in C(0, r), f z) = ∮ z in C(0, 1), f z := by
      apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
        (by norm_num : (0 : ℝ) < 1) hr.le Set.countable_empty hfc
      intro z hz
      have hz' : ‖z‖ < r ∧ 1 < ‖z‖ := by
        simpa only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
          Set.mem_empty_iff_false, not_false_eq_true, and_true, not_le] using hz
      exact hfd z hz'.2.le hz'.1.le
    unfold canonicalComplementLogCoefficient
    change ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, 1), f z‖ ≤ _
    rw [← he]
    have hb : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ (r ^ (k + 1))⁻¹ * M := by
      intro z hz
      have hzr : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
      dsimp only [f]
      rw [norm_mul, norm_zpow, hzr, zpow_neg, zpow_natCast, canonicalComplementLogResidual_eq]
      exact mul_le_mul_of_nonneg_left (hbound z (Or.inl hzr)) (by positivity)
    apply (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr0.le hb).trans
    have hpow : r ^ k ≠ 0 := pow_ne_zero _ hr0.ne'
    rw [pow_succ]; field_simp; exact le_rfl
  have hreal : ∀ θ : AddCircle (2 * Real.pi),
      star (canonicalComplementLogResidual P (θ.toCircle : ℂ)) =
        canonicalComplementLogResidual P (θ.toCircle : ℂ) := by
    intro θ
    have hz : ‖(θ.toCircle : ℂ)‖ = 1 := θ.toCircle.norm_coe
    have hinv : (star (θ.toCircle : ℂ))⁻¹ = (θ.toCircle : ℂ) := by
      apply inv_eq_of_mul_eq_one_left
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    have h1 := hstrict (θ.toCircle : ℂ) (by rw [hz]; exact hi1) (by rw [hz]; exact hr.le)
    rw [hinv, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    have hpos : 0 ≤ 1 - ‖P.eval (θ.toCircle : ℂ)‖ ^ 2 := by
      have : ‖((‖P.eval (θ.toCircle : ℂ)‖ ^ 2 : ℝ) : ℂ)‖ = ‖P.eval (θ.toCircle : ℂ)‖ ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith
    rw [canonicalComplementLogResidual_eq, hinv, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    have hlog : Complex.log (1 - ((‖P.eval (θ.toCircle : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
        ((Real.log (1 - ‖P.eval (θ.toCircle : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using (Complex.ofReal_log hpos).symm
    rw [hlog]; simp
  cases n with
  | ofNat k =>
    change ‖fourierCoeff (T := 2 * Real.pi)
      (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ)) (k : ℤ)‖ ≤
        M * r ^ (-(k : ℤ))
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact hnat k
  | negSucc k =>
    have hneg : fourierCoeff (T := 2 * Real.pi)
        (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ)) (-((k + 1 : ℕ) : ℤ)) =
        star (fourierCoeff (T := 2 * Real.pi)
          (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ)) ((k + 1 : ℕ) : ℤ)) := by
      unfold fourierCoeff
      rw [Complex.star_def, ← integral_conj]
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [smul_eq_mul, map_mul, ← fourier_neg, neg_neg]
        rw [← Complex.star_def, hreal]
    change ‖fourierCoeff (T := 2 * Real.pi)
      (fun θ => canonicalComplementLogResidual P (θ.toCircle : ℂ)) (-((k + 1 : ℕ) : ℤ))‖ ≤
        M * r ^ (-((k + 1 : ℕ) : ℤ))
    rw [hneg, norm_star, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact hnat (k + 1)

/-- Lemma 4.3.2 (Eq. 4.36): for `P ∈ ℂ[z]` of degree at most `d ≥ 1` with `‖P(z)‖ ≤ 1 - δ`
on `𝕋` (`δ ∈ (0, 1)`) and `rδ = (1/(1-δ))^(1/d)`, every `z` in the closed annulus
`1/rδ ≤ ‖z‖ ≤ rδ` satisfies `‖P(z) P*(1/z)‖ ≤ 1 - δ`. -/
theorem lemma_4_3_2_annulus_bound
    (P : Polynomial ℂ) (d : ℕ) (δ : ℝ) (hd : 0 < d) (hPd : P.natDegree ≤ d)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ) :
    let rδ : ℝ := (1 / (1 - δ)) ^ (1 / (d : ℝ))
    ∀ z : ℂ, 1 / rδ ≤ ‖z‖ → ‖z‖ ≤ rδ →
      ‖P.eval z * star (P.eval ((star z)⁻¹))‖ ≤ 1 - δ := by
  intro rδ z hzl hzu
  have hbase : 1 < (1 / (1 - δ) : ℝ) := by
    rw [lt_div_iff₀ (by linarith : 0 < 1 - δ)]; linarith
  have hr : 1 ≤ rδ := (Real.one_lt_rpow hbase (by positivity)).le
  have hrc : rδ ^ d * (1 - δ) ≤ 1 := by
    have hpow : rδ ^ d = 1 / (1 - δ) := by
      simpa only [rδ, one_div] using
        Real.rpow_inv_natCast_pow (by positivity : (0 : ℝ) ≤ 1 / (1 - δ)) hd.ne'
    rw [hpow]; field_simp [show 1 - δ ≠ 0 by linarith]; exact le_rfl
  exact canonicalComplement_annulus_residual_bound P d δ rδ hPd hδ hδ1 hr hrc hP z hzl hzu

/-- Lemma 4.3.3 (Eq. 4.44): under the hypotheses of Lemma 4.3.2, the logarithmic residual
is bounded by `log(1/δ)` throughout the closed annulus `1/rδ ≤ ‖z‖ ≤ rδ` (and in particular
on its boundary `∂A(rδ)`). -/
theorem lemma_4_3_3_log_bound
    (P : Polynomial ℂ) (d : ℕ) (δ : ℝ) (hd : 0 < d) (hPd : P.natDegree ≤ d)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 - δ) :
    let rδ : ℝ := (1 / (1 - δ)) ^ (1 / (d : ℝ))
    ∀ z : ℂ, 1 / rδ ≤ ‖z‖ → ‖z‖ ≤ rδ →
      ‖Complex.log (1 - P.eval z * star (P.eval ((star z)⁻¹)))‖ ≤ Real.log (1 / δ) := by
  intro rδ z hzl hzu
  exact canonicalComplement_log_bound _ δ hδ
    (lemma_4_3_2_annulus_bound P d δ hd hPd hδ hδ1 hP z hzl hzu)

/-! ## Appendix B.2, Theorem 9 (Schwarz integral formula, Eq. B.3) -/

/-- Appendix B.2, Theorem 9 (Eq. B.3): if `f` is holomorphic on `𝔻` and continuous on `𝔻̄`
(in particular holomorphic on `𝔻̄`), then for every `z ∈ 𝔻`,
`f(z) = (1/(2πi)) ∮_𝕋 ((z' + z)/(z' - z)) Re(f(z')) dz'/z' + i Im(f(0))`. -/
theorem theorem9_schwarz_integral (f : ℂ → ℂ)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 1)) (z : ℂ) (hz : ‖z‖ < 1) :
    f z = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ u in C(0, 1), ((u + z) / (u - z)) * ((f u).re : ℂ) / u) +
      Complex.I * ((f 0).im : ℂ) := by
  let H : ℂ → ℂ := fun w => f w - Complex.I * ((f 0).im : ℂ)
  have hHd : DiffContOnCl ℂ H (Metric.ball 0 1) := hf.sub diffContOnCl_const
  have hH0 : (H 0).im = 0 := by simp [H]
  have hHre (u : ℂ) : (H u).re = (f u).re := by simp [H]
  let K : ℂ → ℂ := fun u => (u + z) / (u - z)
  let C : ℂ → ℂ := fun u => u / (u - z)
  have hzs : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hden (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) 1) : u - z ≠ 0 := by
    intro he
    have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
    rw [sub_eq_zero.mp he] at hu'; linarith
  have hHc : ContinuousOn H (Metric.sphere (0 : ℂ) 1) := by
    apply hHd.2.mono
    rw [closure_ball 0 (by norm_num : (1 : ℝ) ≠ 0)]
    exact Metric.sphere_subset_closedBall
  have hKc : ContinuousOn K (Metric.sphere (0 : ℂ) 1) := by
    dsimp [K]; fun_prop (disch := exact hden _ ‹_›)
  have hCc : ContinuousOn C (Metric.sphere (0 : ℂ) 1) := by
    dsimp [C]; fun_prop (disch := exact hden _ ‹_›)
  have hiH : CircleIntegrable H 0 1 := hHc.circleIntegrable (by norm_num)
  have hiC : CircleIntegrable (fun u => C u * H u) 0 1 := (hCc.mul hHc).circleIntegrable (by norm_num)
  have hiK : CircleIntegrable (fun u => K u * H u) 0 1 := (hKc.mul hHc).circleIntegrable (by norm_num)
  have hKrc : ContinuousOn (fun u => ((K u).re : ℂ)) (Metric.sphere (0 : ℂ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn hKc)
  have hiR : CircleIntegrable (fun u => (K u).re * H u) 0 1 := (hKrc.mul hHc).circleIntegrable (by norm_num)
  have hiS : CircleIntegrable (fun u => star (K u) * H u) 0 1 := (hKc.star.mul hHc).circleIntegrable (by norm_num)
  have hHabs : DiffContOnCl ℂ H (Metric.ball 0 |(1 : ℝ)|) := by simpa only [abs_one] using hHd
  have hC : Real.circleAverage (fun u => C u * H u) 0 1 = H z := by
    simpa only [C, sub_zero, smul_eq_mul] using
      hHabs.circleAverage_smul_div (by simpa only [abs_one] using hzs)
  have hA : Real.circleAverage H 0 1 = H 0 := hHabs.circleAverage
  have hR : Real.circleAverage (fun u => (K u).re * H u) 0 1 = H z := by
    simpa [K, smul_eq_mul] using hHd.circleAverage_re_herglotzRieszKernel_smul' hzs
  have hK : Real.circleAverage (fun u => K u * H u) 0 1 = 2 * H z - H 0 := by
    calc _ = Real.circleAverage (fun u => (2 : ℂ) • (C u * H u) - H u) 0 1 := by
          apply Real.circleAverage_congr_sphere
          intro u hu
          have hu' : u ∈ Metric.sphere (0 : ℂ) 1 := by simpa only [abs_one] using hu
          dsimp [K, C]
          change (u + z) / (u - z) * H u = 2 * (u / (u - z) * H u) - H u
          field_simp [hden u hu']; ring
      _ = 2 * H z - H 0 := by
          rw [Real.circleAverage_fun_sub (f₁ := fun u => (2 : ℂ) • (C u * H u)) hiC.const_smul hiH,
            Real.circleAverage_fun_smul, hC, hA, smul_eq_mul]
  have hS : Real.circleAverage (fun u => star (K u) * H u) 0 1 = H 0 := by
    calc _ = Real.circleAverage (fun u => (2 : ℂ) • ((K u).re * H u) - K u * H u) 0 1 := by
          congr 1; funext u; simp only [smul_eq_mul]
          have hr : star (K u) = 2 * (K u).re - K u := by apply Complex.ext <;> simp; ring
          rw [hr]; ring
      _ = H 0 := by
          rw [Real.circleAverage_fun_sub (f₁ := fun u => (2 : ℂ) • ((K u).re * H u)) hiR.const_smul hiK,
            Real.circleAverage_fun_smul, hR, hK, smul_eq_mul]; ring
  have hT : Real.circleAverage (fun u => K u * star (H u)) 0 1 = H 0 := by
    have hh := Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm hiS
    have h0 : star (H 0) = H 0 := by apply Complex.ext <;> simp [hH0]
    change Real.circleAverage (fun u => star (star (K u) * H u)) 0 1 =
      star (Real.circleAverage (fun u => star (K u) * H u) 0 1) at hh
    rw [hS, h0] at hh
    simpa only [star_mul, star_star, mul_comm] using hh
  have hHz : Real.circleAverage (fun u => K u * ((H u).re : ℂ)) 0 1 = H z := by
    calc _ = Real.circleAverage (fun u => (2 : ℂ)⁻¹ • (K u * H u + K u * star (H u))) 0 1 := by
          congr 1; funext u
          change K u * ((H u).re : ℂ) = (2 : ℂ)⁻¹ * (K u * H u + K u * star (H u))
          have hr : ((H u).re : ℂ) = (2 : ℂ)⁻¹ * (H u + star (H u)) := by
            apply Complex.ext <;> simp; ring
          rw [hr]; ring
      _ = H z := by
          have hiT : CircleIntegrable (fun u => K u * star (H u)) 0 1 :=
            (hKc.mul hHc.star).circleIntegrable (by norm_num)
          rw [Real.circleAverage_fun_smul, Real.circleAverage_fun_add hiK hiT, hK, hT, smul_eq_mul]
          ring
  have havg_eq : Real.circleAverage (fun u => K u * ((H u).re : ℂ)) 0 1 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ u in C(0, 1), ((u + z) / (u - z)) * ((f u).re : ℂ) / u := by
    rw [Real.circleAverage_eq_circleIntegral (by norm_num : (1 : ℝ) ≠ 0)]
    simp only [sub_zero, smul_eq_mul]
    congr 1
    apply circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 1)
    intro u _
    simp only [K, hHre]; ring
  rw [← havg_eq, hHz]
  dsimp [H]; ring

/-! ## Appendix B.1, Theorem 8 (Fejér–Riesz theorem, Eqs. B.1–B.2) -/

/-- Any polynomial `A ∈ ℂ[z]` admits a polynomial `B ∈ ℂ[z]` with no roots in the open unit
disk `𝔻` and the same modulus as `A` at every point of `𝕋`. -/
private theorem polynomial_outer_open_disk_factor (A : Polynomial ℂ) (hA0 : A ≠ 0) :
    ∃ B : Polynomial ℂ, B.natDegree ≤ A.natDegree ∧
      (∀ z : ℂ, ‖z‖ < 1 → B.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖B.eval z‖ = ‖A.eval z‖) := by
  generalize hd : A.natDegree = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hdeg : A.natDegree = 0
    · obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
      have ha0 : a ≠ 0 := by intro h; simp [h] at hA0
      exact ⟨C a, by simp, fun _ _ => by simpa using ha0, fun _ _ => rfl⟩
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ A
      (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)))
    have hr' : A.IsRoot r := by simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hr
    obtain ⟨g, hAg⟩ := Polynomial.dvd_iff_isRoot.mpr hr'
    have hg0 : g ≠ 0 := by intro h; simp [h] at hAg; exact hA0 hAg
    have hdegree : A.natDegree = 1 + g.natDegree := by
      rw [hAg, natDegree_mul (X_sub_C_ne_zero r) hg0, natDegree_X_sub_C]
    obtain ⟨B, hBd, hBn, hBc⟩ := ih g.natDegree (by omega) g hg0 rfl
    by_cases hrin : ‖r‖ < 1
    · let b : Polynomial ℂ := C 1 - C (star r) * X
      have hbd : b.natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans ?_
        simp only [natDegree_C, max_le_iff, zero_le, true_and]
        exact (natDegree_mul_le).trans (by simp)
      refine ⟨b * B, (natDegree_mul_le).trans (by omega), ?_, ?_⟩
      · intro z hz
        simp only [eval_mul, b, eval_sub, eval_C, eval_mul, eval_X]
        apply mul_ne_zero _ (hBn z hz)
        intro he
        have he' : star r * z = 1 := by linear_combination -he
        have hh : ‖r‖ * ‖z‖ = 1 := by simpa [norm_mul] using congrArg norm he'
        have : ‖r‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg r, norm_nonneg z]
        linarith
      · intro z hz
        simp only [eval_mul, norm_mul, b, eval_sub, eval_C, eval_X]
        rw [hBc z hz, hAg, eval_mul, norm_mul]
        congr 1
        rw [eval_sub, eval_X, eval_C]
        have hzz : z * star z = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
        calc ‖1 - star r * z‖ = ‖z * star (z - r)‖ := by
              congr 1; rw [star_sub, mul_sub, hzz]; ring
          _ = ‖z - r‖ := by rw [norm_mul, hz, norm_star, one_mul]
    · refine ⟨(X - C r) * B, ?_, ?_, ?_⟩
      · have hh := natDegree_mul_le (p := X - C r) (q := B)
        rw [natDegree_X_sub_C] at hh; omega
      · intro z hz
        simp only [eval_mul, eval_sub, eval_X, eval_C]
        apply mul_ne_zero _ (hBn z hz)
        intro he
        have hz' : z = r := sub_eq_zero.mp he
        rw [hz'] at hz; exact hrin hz
      · intro z hz
        simp only [eval_mul, norm_mul]
        rw [hBc z hz, hAg, eval_mul, norm_mul]

/-- Evaluation of a complex Laurent polynomial at a unit `z ∈ ℂˣ`. -/
def evalComplexLaurent (F : LaurentPolynomial ℂ) (z : ℂˣ) : ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) z F

private lemma evalComplexLaurent_eq_sum (F : LaurentPolynomial ℂ) (z : ℂˣ) :
    evalComplexLaurent F z = ∑ k ∈ F.coeff.support, F.coeff k * (z : ℂ) ^ k := by
  have hF_sum : F = ∑ k ∈ F.coeff.support, LaurentPolynomial.C (F.coeff k) * LaurentPolynomial.T k := by
    have h := (AddMonoidAlgebra.sum_coeff_single F).symm
    change F = ∑ k ∈ F.coeff.support, AddMonoidAlgebra.single k (F.coeff k) at h
    simpa only [LaurentPolynomial.single_eq_C_mul_T] using h
  unfold evalComplexLaurent
  conv_lhs => rw [hF_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply,
    Units.val_zpow_eq_zpow_val]

/-- Appendix B.1, Theorem 8 (Fejér–Riesz, Eqs. B.1–B.2): if a complex Laurent polynomial
`F ∈ ℂ[z, z⁻¹]` is real and nonnegative on the unit circle `𝕋`, then there exists
`f ∈ ℂ[z]` with `‖f(z)‖² = F(z)` on `𝕋`, and whenever `F ≠ 0` (i.e. `f ≠ 0`) `f` has no
roots in the open unit disk `𝔻`. -/
theorem theorem8_fejer_riesz (F : LaurentPolynomial ℂ)
    (hF : ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 →
      (evalComplexLaurent F z).im = 0 ∧ 0 ≤ (evalComplexLaurent F z).re) :
    ∃ f : Polynomial ℂ,
      (∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → ((‖f.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) = evalComplexLaurent F z) ∧
      (F ≠ 0 → ∀ z : ℂ, ‖z‖ < 1 → f.eval z ≠ 0) := by
  by_cases hF0 : F = 0
  · refine ⟨0, fun z _ => by subst hF0; simp [evalComplexLaurent], fun h => (h hF0).elim⟩
  let d : ℕ := F.coeff.support.sup Int.natAbs
  -- Cayley-transformed polynomial `g(x) = (x² + 1)^d * F((x - i)/(x + i))`.
  let g : Polynomial ℂ :=
    ∑ k ∈ F.coeff.support,
      C (F.coeff k) * (X - C Complex.I) ^ (k + (d : ℤ)).toNat *
        (X + C Complex.I) ^ ((d : ℤ) - k).toNat
  have hg_deg : g.natDegree ≤ 2 * d := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    have hkd : k.natAbs ≤ d := Finset.le_sup (f := Int.natAbs) hk
    have h1 : (X - C Complex.I : Polynomial ℂ).natDegree ≤ 1 := by simp
    have h2 : (X + C Complex.I : Polynomial ℂ).natDegree ≤ 1 := by simp
    have hp1 : ((X - C Complex.I : Polynomial ℂ) ^ (k + (d : ℤ)).toNat).natDegree ≤
        (k + (d : ℤ)).toNat := by
      have := (natDegree_pow_le (p := X - C Complex.I) (n := (k + (d : ℤ)).toNat)).trans
        (Nat.mul_le_mul_left _ h1)
      simpa only [mul_one] using this
    have hp2 : ((X + C Complex.I : Polynomial ℂ) ^ ((d : ℤ) - k).toNat).natDegree ≤
        ((d : ℤ) - k).toNat := by
      have := (natDegree_pow_le (p := X + C Complex.I) (n := ((d : ℤ) - k).toNat)).trans
        (Nat.mul_le_mul_left _ h2)
      simpa only [mul_one] using this
    have hsum_exp : (k + (d : ℤ)).toNat + ((d : ℤ) - k).toNat = 2 * d := by omega
    have hmul1 := natDegree_mul_le (p := C (F.coeff k) * (X - C Complex.I) ^ (k + (d : ℤ)).toNat)
      (q := (X + C Complex.I) ^ ((d : ℤ) - k).toNat)
    have hmul2 := natDegree_C_mul_le (F.coeff k) ((X - C Complex.I) ^ (k + (d : ℤ)).toNat)
    omega
  have hden_ne (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hnum_ne (x : ℝ) : (x : ℂ) - Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  let sig (x : ℝ) : ℂˣ := Units.mk0 (((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I))
    (div_ne_zero (hnum_ne x) (hden_ne x))
  have hsig_norm (x : ℝ) : ‖(sig x : ℂ)‖ = 1 := by
    change ‖((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)‖ = 1
    have he : ‖(x : ℂ) - Complex.I‖ = ‖(x : ℂ) + Complex.I‖ := by
      apply (Real.sqrt_inj (by positivity) (by positivity)).mp
      simp [Complex.norm_def, Complex.normSq_apply]
    rw [norm_div, he, div_self (norm_ne_zero_iff.mpr (hden_ne x))]
  have hg_eval (x : ℝ) : g.eval (x : ℂ) = (((x ^ 2 + 1) ^ d : ℝ) : ℂ) * evalComplexLaurent F (sig x) := by
    rw [evalComplexLaurent_eq_sum F (sig x), Finset.mul_sum]
    simp only [g, Polynomial.eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C]
    apply Finset.sum_congr rfl
    intro k hk
    have hkd : k.natAbs ≤ d := Finset.le_sup (f := Int.natAbs) hk
    have hprod : (((x ^ 2 + 1) ^ d : ℝ) : ℂ) =
        ((x : ℂ) - Complex.I) ^ d * ((x : ℂ) + Complex.I) ^ d := by
      push_cast
      rw [← mul_pow]
      congr 1
      ring_nf
      simp [Complex.I_sq, add_comm]
    rw [hprod]
    have ha : ((k + (d : ℤ)).toNat : ℤ) = (k + (d : ℤ)) := Int.toNat_of_nonneg (by omega)
    have hb : (((d : ℤ) - k).toNat : ℤ) = ((d : ℤ) - k) := Int.toNat_of_nonneg (by omega)
    change F.coeff k * ((x : ℂ) - Complex.I) ^ (k + (d : ℤ)).toNat *
        ((x : ℂ) + Complex.I) ^ ((d : ℤ) - k).toNat =
      ((x : ℂ) - Complex.I) ^ d * ((x : ℂ) + Complex.I) ^ d *
        (F.coeff k * (((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) ^ k)
    rw [div_zpow, ← zpow_natCast ((x : ℂ) - Complex.I), ← zpow_natCast ((x : ℂ) + Complex.I),
      ← zpow_natCast ((x : ℂ) - Complex.I) d, ← zpow_natCast ((x : ℂ) + Complex.I) d, ha, hb]
    have h1 : ((x : ℂ) - Complex.I) ^ (k + (d : ℤ)) =
        ((x : ℂ) - Complex.I) ^ (d : ℤ) * ((x : ℂ) - Complex.I) ^ k := by
      rw [add_comm, zpow_add₀ (hnum_ne x)]
    have h2 : ((x : ℂ) + Complex.I) ^ ((d : ℤ) - k) =
        ((x : ℂ) + Complex.I) ^ (d : ℤ) / ((x : ℂ) + Complex.I) ^ k :=
      zpow_sub₀ (hden_ne x) (d : ℤ) k
    rw [h1, h2]
    ring
  -- Show `g` has real coefficients because `g(x) ∈ ℝ` for all `x : ℝ`.
  have hg_real_eval (x : ℝ) : (g.eval (x : ℂ)).im = 0 ∧ 0 ≤ (g.eval (x : ℂ)).re := by
    rw [hg_eval x]
    have hFx := hF (sig x) (hsig_norm x)
    constructor
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hFx.1]; ring
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (by positivity) hFx.2
  have hg_conj : g.map (starRingEnd ℂ) = g := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : (Set.range (Complex.ofReal : ℝ → ℂ)).Infinite :=
      Set.infinite_range_of_injective Complex.ofReal_injective
    apply hinf.mono
    rintro _ ⟨x, rfl⟩
    change (g.map (starRingEnd ℂ)).eval (x : ℂ) = g.eval (x : ℂ)
    have he := Polynomial.eval_map_apply (p := g) (starRingEnd ℂ) (x : ℂ)
    simp only [Complex.conj_ofReal] at he
    rw [he]
    exact Complex.conj_eq_iff_im.mpr (hg_real_eval x).1
  let gr : Polynomial ℝ := ∑ j ∈ Finset.range (g.natDegree + 1), C (g.coeff j).re * X ^ j
  have hgr_map : gr.map Complex.ofRealHom = g := by
    ext j
    rw [coeff_map, Complex.ofRealHom_eq_coe]
    have hcoeff_gr : gr.coeff j = (g.coeff j).re := by
      dsimp only [gr]
      rw [Polynomial.finsetSum_coeff]
      by_cases hj : j < g.natDegree + 1
      · rw [Finset.sum_eq_single j]
        · simp [coeff_C_mul, coeff_X_pow]
        · intro i _ hij; simp [coeff_C_mul, coeff_X_pow, hij.symm]
        · intro h; exact (h (Finset.mem_range.mpr hj)).elim
      · have hg0 : g.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hg0, Complex.zero_re]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : j ≠ i := by have := Finset.mem_range.mp hi; omega
        simp [coeff_C_mul, coeff_X_pow, hij]
    rw [hcoeff_gr]
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff j) hg_conj
    rw [coeff_map, starRingEnd_apply, Complex.star_def] at hc
    have him : (g.coeff j).im = 0 := by
      have hi := congrArg Complex.im hc
      simp only [Complex.conj_im] at hi; linarith
    exact Complex.ext rfl (by simp [him])
  have hgr_nn : ∀ x : ℝ, 0 ≤ gr.eval x := by
    intro x
    have he := congrArg (fun p : Polynomial ℂ => p.eval (x : ℂ)) hgr_map
    have he2 : ((gr.eval x : ℝ) : ℂ) = g.eval (x : ℂ) := by
      rw [← he, ← Complex.ofRealHom_eq_coe]
      exact (Polynomial.eval_map_apply (p := gr) Complex.ofRealHom x).symm
    have hr := congrArg Complex.re he2
    rw [Complex.ofReal_re] at hr
    rw [hr]
    exact (hg_real_eval x).2
  have hgr_deg : gr.natDegree ≤ 2 * d := by
    have : gr.natDegree = g.natDegree := by
      rw [← hgr_map, Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    omega
  obtain ⟨q, hqg, hqdeg⟩ := circle_nonnegative_real_polynomial_factorization gr hgr_nn
  rw [hgr_map] at hqg
  have hqd : q.natDegree ≤ d := by omega
  -- Pull `q` back to the unit circle via the inverse Cayley transform.
  let f₀ : Polynomial ℂ :=
    C (((2 * Complex.I) ^ d)⁻¹) *
      ∑ j ∈ Finset.range (d + 1), C (q.coeff j) * (C Complex.I * (1 + X)) ^ j * (1 - X) ^ (d - j)
  have hf₀_eval (x : ℝ) : f₀.eval (sig x : ℂ) = q.eval (x : ℂ) / ((x : ℂ) + Complex.I) ^ d := by
    have hshift : (1 - (sig x : ℂ)) * ((x : ℂ) + Complex.I) = 2 * Complex.I := by
      change (1 - ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) * ((x : ℂ) + Complex.I) = _
      field_simp [hden_ne x]; ring
    have hinv_x : Complex.I * (1 + (sig x : ℂ)) / (1 - (sig x : ℂ)) = (x : ℂ) := by
      change Complex.I * (1 + ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) /
        (1 - ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) = (x : ℂ)
      have h1s : 1 - ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) =
          2 * Complex.I / ((x : ℂ) + Complex.I) := by field_simp [hden_ne x]; ring
      rw [h1s]
      field_simp [hden_ne x, Complex.I_ne_zero]; ring
    have h1s_ne : 1 - (sig x : ℂ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hshift
      have := congrArg Complex.im hshift; norm_num at this
    have hsum_eval : (∑ j ∈ Finset.range (d + 1),
        C (q.coeff j) * (C Complex.I * (1 + X)) ^ j * (1 - X) ^ (d - j)).eval (sig x : ℂ) =
        (1 - (sig x : ℂ)) ^ d * q.eval (x : ℂ) := by
      rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hqd),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [eval_mul, eval_pow, eval_C, eval_add, eval_sub, eval_one, eval_X]
      rw [← hinv_x, div_pow]
      have hpow_ne : (1 - (sig x : ℂ)) ^ j ≠ 0 := pow_ne_zero j h1s_ne
      field_simp [hpow_ne]
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjd]
    dsimp only [f₀]
    rw [eval_mul, eval_C, hsum_eval]
    have hpow : (1 - (sig x : ℂ)) ^ d * ((x : ℂ) + Complex.I) ^ d = (2 * Complex.I) ^ d := by
      rw [← mul_pow, hshift]
    have h2Id : (2 * Complex.I) ^ d ≠ 0 := pow_ne_zero d (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hxd : ((x : ℂ) + Complex.I) ^ d ≠ 0 := pow_ne_zero d (hden_ne x)
    field_simp [h2Id, hxd]
    linear_combination hpow * q.eval (x : ℂ)
  have hf₀_sig (x : ℝ) : ((‖f₀.eval (sig x : ℂ)‖ ^ 2 : ℝ) : ℂ) = evalComplexLaurent F (sig x) := by
    rw [hf₀_eval x, norm_div, norm_pow, div_pow]
    have hq_sq : ‖q.eval (x : ℂ)‖ ^ 2 = ((x ^ 2 + 1) ^ d : ℝ) * (evalComplexLaurent F (sig x)).re := by
      have he := congrArg (fun p : Polynomial ℂ => p.eval (x : ℂ)) hqg
      rw [hg_eval x, eval_mul] at he
      have hconj_q : (Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis.conjugatePolynomial q).eval (x : ℂ) =
          star (q.eval (x : ℂ)) :=
        Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis.conjugatePolynomial_eval_real q x
      rw [hconj_q, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at he
      have hr := congrArg Complex.re he
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
      exact hr.symm
    have hden_sq : (‖(x : ℂ) + Complex.I‖ ^ d) ^ 2 = (x ^ 2 + 1) ^ d := by
      rw [← pow_mul, mul_comm d 2, pow_mul]
      congr 1
      simp [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hq_sq, hden_sq, mul_div_cancel_left₀ _ (by positivity)]
    exact Complex.ext rfl (by simp [(hF (sig x) (hsig_norm x)).1])
  -- Extend from `sig '' ℝ = 𝕋 \ {1}` to all `z ∈ 𝕋` by continuity.
  have hf₀_circle : ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → ((‖f₀.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) = evalComplexLaurent F z := by
    intro z hz
    by_cases hz1 : (z : ℂ) = 1
    · -- Use continuity along `z_n = sig n → 1` as `n → ∞`.
      have hlim : Tendsto (fun n : ℕ => (sig ((n : ℝ) + 1) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
        have hrew : ∀ n : ℕ, (sig ((n : ℝ) + 1) : ℂ) =
            (1 - Complex.I / (((n : ℝ) + 1 : ℝ) : ℂ)) / (1 + Complex.I / (((n : ℝ) + 1 : ℝ) : ℂ)) := by
          intro n
          have hn0 : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < n + 1).ne'
          change (((n : ℝ) + 1 : ℝ) - Complex.I) / (((n : ℝ) + 1 : ℝ) + Complex.I) = _
          field_simp [hn0]
        simp_rw [hrew]
        have hzero : Tendsto (fun n : ℕ => Complex.I / (((n : ℝ) + 1 : ℝ) : ℂ)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn => ?_⟩
          rw [dist_zero_right, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          have hn_gt : 1 / ε < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          exact (div_lt_iff₀ (by positivity)).mpr (by rw [div_lt_iff₀ hε] at hn_gt; linarith)
        have hnum := (tendsto_const_nhds (x := (1 : ℂ))).sub hzero
        have hden := (tendsto_const_nhds (x := (1 : ℂ))).add hzero
        have hdiv := hnum.div hden (by norm_num)
        simp only [sub_zero, add_zero, div_one] at hdiv
        exact hdiv
      have hLHS : Tendsto (fun n : ℕ => ((‖f₀.eval (sig ((n : ℝ) + 1) : ℂ)‖ ^ 2 : ℝ) : ℂ))
          atTop (𝓝 ((‖f₀.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ)) := by
        rw [hz1]
        have hcont : Continuous (fun w : ℂ => ((‖f₀.eval w‖ ^ 2 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp ((continuous_norm.comp f₀.continuous).pow 2)
        exact (hcont.tendsto 1).comp hlim
      have hRHS : Tendsto (fun n : ℕ => evalComplexLaurent F (sig ((n : ℝ) + 1))) atTop (𝓝 (evalComplexLaurent F z)) := by
        simp_rw [evalComplexLaurent_eq_sum, hz1]
        refine tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul ?_
        exact (continuousAt_zpow₀ (1 : ℂ) k (Or.inl one_ne_zero)).tendsto.comp hlim
      have heq_n : ∀ n : ℕ, ((‖f₀.eval (sig ((n : ℝ) + 1) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          evalComplexLaurent F (sig ((n : ℝ) + 1)) := fun n => hf₀_sig _
      exact tendsto_nhds_unique hLHS (by simpa only [heq_n] using hRHS)
    · -- `z ≠ 1` lies directly in the image of `sig`.
      let w : ℂ := Complex.I * (1 + (z : ℂ)) / (1 - (z : ℂ))
      have hw_im : w.im = 0 := by
        have hzn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
          have := Complex.sq_norm (z : ℂ)
          rw [hz, one_pow, Complex.normSq_apply] at this; nlinarith
        dsimp [w]
        rw [Complex.div_im]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_add, zero_sub]
        rw [← sub_div, show (1 + (z : ℂ).re) * (1 - (z : ℂ).re) - (-(z : ℂ).im) * (-(z : ℂ).im) = 0 by nlinarith]
        simp
      have hw_cast : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl (by simp [hw_im])
      have hsig_eq : sig w.re = z := by
        apply Units.ext
        change ((w.re : ℂ) - Complex.I) / ((w.re : ℂ) + Complex.I) = (z : ℂ)
        rw [hw_cast]
        have h1z : 1 - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
        have hw_plus : w + Complex.I = 2 * Complex.I / (1 - (z : ℂ)) := by
          dsimp [w]; field_simp [h1z]; ring
        have hw_minus : w - Complex.I = 2 * Complex.I * (z : ℂ) / (1 - (z : ℂ)) := by
          dsimp [w]; field_simp [h1z]; ring
        rw [hw_minus, hw_plus]
        field_simp [h1z, Complex.I_ne_zero]
      rw [← hsig_eq]
      exact hf₀_sig w.re
  -- Reflect interior roots outside the open unit disk `𝔻`.
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    apply hF0
    have hP_zero : ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → evalComplexLaurent F z = 0 := by
      intro z hz; rw [← hf₀_circle z hz, h0]; simp
    let Q : Polynomial ℂ := ∑ k ∈ F.coeff.support, C (F.coeff k) * X ^ (k + (d : ℤ)).toNat
    have hQ_eval (z : ℂˣ) : Q.eval (z : ℂ) = (z : ℂ) ^ d * evalComplexLaurent F z := by
      rw [evalComplexLaurent_eq_sum F z, Finset.mul_sum]
      simp only [Q, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      apply Finset.sum_congr rfl
      intro k hk
      have hkd : k.natAbs ≤ d := Finset.le_sup (f := Int.natAbs) hk
      have ha : ((k + (d : ℤ)).toNat : ℤ) = k + (d : ℤ) := Int.toNat_of_nonneg (by omega)
      rw [← zpow_natCast (z : ℂ), ha, add_comm, zpow_add₀ z.ne_zero, zpow_natCast]
      ring
    have hQ0 : Q = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hinf : (Set.range (fun x : ℝ => (sig x : ℂ))).Infinite := by
        apply Set.infinite_range_of_injective
        intro x y hxy
        have h1 : Complex.I * (1 + (sig x : ℂ)) / (1 - (sig x : ℂ)) = (x : ℂ) := by
          change Complex.I * (1 + ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) /
            (1 - ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) = (x : ℂ)
          have h1s : 1 - ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) =
              2 * Complex.I / ((x : ℂ) + Complex.I) := by field_simp [hden_ne x]; ring
          rw [h1s]; field_simp [hden_ne x, Complex.I_ne_zero]; ring
        have h2 : Complex.I * (1 + (sig y : ℂ)) / (1 - (sig y : ℂ)) = (y : ℂ) := by
          change Complex.I * (1 + ((y : ℂ) - Complex.I) / ((y : ℂ) + Complex.I)) /
            (1 - ((y : ℂ) - Complex.I) / ((y : ℂ) + Complex.I)) = (y : ℂ)
          have h1s : 1 - ((y : ℂ) - Complex.I) / ((y : ℂ) + Complex.I) =
              2 * Complex.I / ((y : ℂ) + Complex.I) := by field_simp [hden_ne y]; ring
          rw [h1s]; field_simp [hden_ne y, Complex.I_ne_zero]; ring
        have hxy' : (x : ℂ) = (y : ℂ) := by rw [← h1, ← h2]; exact congrArg (fun u => Complex.I * (1 + u) / (1 - u)) hxy
        exact Complex.ofReal_injective hxy'
      apply hinf.mono
      rintro _ ⟨x, rfl⟩
      change Q.eval (sig x : ℂ) = (0 : Polynomial ℂ).eval (sig x : ℂ)
      rw [eval_zero, hQ_eval (sig x), hP_zero (sig x) (hsig_norm x), mul_zero]
    apply LaurentPolynomial.ext
    intro k
    by_cases hk : k ∈ F.coeff.support
    · have hkd : k.natAbs ≤ d := Finset.le_sup (f := Int.natAbs) hk
      have hcQ := congrArg (fun p : Polynomial ℂ => p.coeff (k + (d : ℤ)).toNat) hQ0
      simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
        coeff_zero] at hcQ
      rw [Finset.sum_eq_single k] at hcQ
      · simpa using hcQ
      · intro j hj hjk
        have hjd : j.natAbs ≤ d := Finset.le_sup (f := Int.natAbs) hj
        have hne : (k + (d : ℤ)).toNat ≠ (j + (d : ℤ)).toNat := by omega
        rw [ite_eq_right hne]
      · intro hnot; exact (hnot hk).elim
    · exact Finsupp.notMem_support_iff.mp hk
  obtain ⟨f, _, hfnz, hfnorm⟩ := polynomial_outer_open_disk_factor f₀ hf₀_ne
  refine ⟨f, ?_, fun _ => hfnz⟩
  intro z hz
  rw [hfnorm (z : ℂ) hz]
  exact hf₀_circle z hz

end Qatlib.Papers.CompQSPBernt25.MainResults
