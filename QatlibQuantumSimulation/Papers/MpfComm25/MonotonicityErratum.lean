module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Confirmed Erratum in Proof of Theorem 6 for Mizuta (2025)

arXiv:2507.06557v4, p. 15, sentence following Eqs. (64)–(65).
-/

section E010

@[expose] public section

/-!
# Monotonicity sentence in the proof of Theorem 6

Mizuta, arXiv:2507.06557v4, p. 15, the sentence following Eqs. (64)-(65). The
proof of Eq. (64) invokes "the monotonicity of (log x + 1)^(m+1)/x^m in x > 1",
together with the standing relation `m ≥ 1` stated in the same sentence. This
file records that sentence as a proposition and contains no proof.
-/


namespace QatlibQuantumSimulation.MpfComm25.E010

/-- The sentence after Eq. (65): for every order `m ≥ 1`, the function
`(log x + 1)^(m+1)/x^m` is monotone on `x > 1`. The paper writes no direction
for the word "monotonicity", so `Candidate` covers both the nondecreasing and
the nonincreasing reading. -/
def Candidate : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    MonotoneOn (fun x : ℝ => (Real.log x + 1) ^ (m + 1) / x ^ m) (Set.Ioi 1) ∨
      AntitoneOn (fun x : ℝ => (Real.log x + 1) ^ (m + 1) / x ^ m) (Set.Ioi 1)

end QatlibQuantumSimulation.MpfComm25.E010

end

/-!
# Refutation of the monotonicity sentence following Eqs. (64)-(65)

Mizuta, arXiv:2507.06557v4, p. 15. The proof of Eq. (64) invokes "the monotonicity of
`(log x + 1)^(m+1)/x^m` in `x > 1`" together with `m ≥ 1`. As written, that sentence is
false: for every order `m ≥ 1` the function is unimodal on `x > 1`, increasing up to
`x = exp (1/m)` and decreasing afterwards. The frozen `Candidate` is therefore refuted
here with `m = 1`, using `exp (1/4) < exp (5/4)` and `exp 2 < exp 3` as witnesses.
-/


/-- Value of the `m = 1` function at `x = exp 2`. -/
private lemma val_exp2 :
    (Real.log (Real.exp 2) + 1) ^ (1 + 1) / Real.exp 2 ^ 1 = 9 / Real.exp 2 := by
  rw [Real.log_exp, pow_one]
  have h : (2 + 1 : ℝ) ^ (1 + 1) = 9 := by norm_num
  rw [h]

/-- Value of the `m = 1` function at `x = exp 3`. -/
private lemma val_exp3 :
    (Real.log (Real.exp 3) + 1) ^ (1 + 1) / Real.exp 3 ^ 1 = 16 / Real.exp 3 := by
  rw [Real.log_exp, pow_one]
  have h : (3 + 1 : ℝ) ^ (1 + 1) = 16 := by norm_num
  rw [h]

/-- Value of the `m = 1` function at `x = exp (1/4)`. -/
private lemma val_exp_quarter :
    (Real.log (Real.exp (1 / 4)) + 1) ^ (1 + 1) / Real.exp (1 / 4) ^ 1 =
      25 / 16 / Real.exp (1 / 4) := by
  rw [Real.log_exp, pow_one]
  have h : (1 / 4 + 1 : ℝ) ^ (1 + 1) = 25 / 16 := by norm_num
  rw [h]

/-- Value of the `m = 1` function at `x = exp (5/4)`. -/
private lemma val_exp_five_quarters :
    (Real.log (Real.exp (5 / 4)) + 1) ^ (1 + 1) / Real.exp (5 / 4) ^ 1 =
      81 / 16 / Real.exp (5 / 4) := by
  rw [Real.log_exp, pow_one]
  have h : (5 / 4 + 1 : ℝ) ^ (1 + 1) = 81 / 16 := by norm_num
  rw [h]

/-- The function decreases between `exp 2` and `exp 3`, which rules out `MonotoneOn`. -/
private lemma value_exp2_gt_exp3 : 16 / Real.exp 3 < 9 / Real.exp 2 := by
  have hE : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hE3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by
    have h : (3 : ℝ) = 2 + 1 := by norm_num
    rw [h, Real.exp_add]
  rw [div_lt_div_iff₀ (Real.exp_pos 3) (Real.exp_pos 2)]
  rw [hE3]
  have hmul : Real.exp 2 * 2 < Real.exp 2 * Real.exp 1 :=
    mul_lt_mul_of_pos_left hE (Real.exp_pos 2)
  calc 16 * Real.exp 2
      < 18 * Real.exp 2 := by linarith [Real.exp_pos 2]
    _ = 9 * (Real.exp 2 * 2) := by ring
    _ < 9 * (Real.exp 2 * Real.exp 1) := mul_lt_mul_of_pos_left hmul (by norm_num)

/-- The function increases between `exp (1/4)` and `exp (5/4)`, which rules out
`AntitoneOn`. -/
private lemma value_exp_quarter_lt_exp_five_quarters :
    25 / 16 / Real.exp (1 / 4) < 81 / 16 / Real.exp (5 / 4) := by
  have hE : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hE5 : Real.exp (5 / 4 : ℝ) = Real.exp (1 / 4) * Real.exp 1 := by
    have h : (5 / 4 : ℝ) = 1 / 4 + 1 := by norm_num
    rw [h, Real.exp_add]
  rw [div_lt_div_iff₀ (Real.exp_pos (1 / 4)) (Real.exp_pos (5 / 4))]
  rw [hE5]
  have hmul : Real.exp (1 / 4) * Real.exp 1 < Real.exp (1 / 4) * 3 :=
    mul_lt_mul_of_pos_left hE (Real.exp_pos (1 / 4))
  calc 25 / 16 * (Real.exp (1 / 4) * Real.exp 1)
      < 25 / 16 * (Real.exp (1 / 4) * 3) := mul_lt_mul_of_pos_left hmul (by norm_num)
    _ = 75 / 16 * Real.exp (1 / 4) := by ring
    _ < 81 / 16 * Real.exp (1 / 4) := by linarith [Real.exp_pos (1 / 4)]

/-- Confirmed erratum e001 (p. 15, after Eq. (65)): (log x + 1)^{m+1} / x^m is neither nondecreasing nor nonincreasing on x > 1 for m ≥ 1 (it increases on (1, e^{1/m}) and decreases on (e^{1/m}, ∞)). -/
public theorem QatlibQuantumSimulation.MpfComm25.thm6_log_ratio_nonmonotonicity_refutation : ¬ QatlibQuantumSimulation.MpfComm25.E010.Candidate := by
  intro h
  rcases h 1 le_rfl with hm | ha
  · have hx : Real.exp 2 ∈ Set.Ioi (1 : ℝ) := by
      rw [Set.mem_Ioi]
      exact Real.one_lt_exp_iff.mpr (by norm_num)
    have hy : Real.exp 3 ∈ Set.Ioi (1 : ℝ) := by
      rw [Set.mem_Ioi]
      exact Real.one_lt_exp_iff.mpr (by norm_num)
    have hxy : Real.exp 2 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
    have hle : (Real.log (Real.exp 2) + 1) ^ (1 + 1) / Real.exp 2 ^ 1 ≤
        (Real.log (Real.exp 3) + 1) ^ (1 + 1) / Real.exp 3 ^ 1 := hm hx hy hxy
    rw [val_exp2, val_exp3] at hle
    exact absurd (hle.trans_lt value_exp2_gt_exp3) (lt_irrefl _)
  · have hx : Real.exp (1 / 4) ∈ Set.Ioi (1 : ℝ) := by
      rw [Set.mem_Ioi]
      exact Real.one_lt_exp_iff.mpr (by norm_num)
    have hy : Real.exp (5 / 4) ∈ Set.Ioi (1 : ℝ) := by
      rw [Set.mem_Ioi]
      exact Real.one_lt_exp_iff.mpr (by norm_num)
    have hxy : Real.exp (1 / 4) ≤ Real.exp (5 / 4) := Real.exp_le_exp.mpr (by norm_num)
    have hge : (Real.log (Real.exp (5 / 4)) + 1) ^ (1 + 1) / Real.exp (5 / 4) ^ 1 ≤
        (Real.log (Real.exp (1 / 4)) + 1) ^ (1 + 1) / Real.exp (1 / 4) ^ 1 := ha hx hy hxy
    rw [val_exp_quarter, val_exp_five_quarters] at hge
    exact absurd (hge.trans_lt value_exp_quarter_lt_exp_five_quarters) (lt_irrefl _)

end E010
