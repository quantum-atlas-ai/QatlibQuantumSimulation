module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import QatlibQuantumSimulation.Papers.BanachSuzuki23.Coefficients
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Banach-algebra Suzuki-type estimates for Jordan and Jordan triple products

Complete formalization of Zhenhua Wang, *Suzuki Type Estimates for Exponentiated Sums and
Generalized Lie-Trotter Formulas in Banach Algebras*, `arXiv:2306.13791v4` (2025):

1. Section 1 (p. 2): Jordan product `A ∘ B = (AB + BA) / 2` and Jordan triple product
   `{ABC} = (A ∘ B) ∘ C + (C ∘ B) ∘ A - (A ∘ C) ∘ B = (ABC + CBA) / 2` with submultiplicativity.
2. Section 2 (Theorem 2.1, pp. 2–4): `1 / (3 n²)` error bound for arbitrary finite lists
   `A₁, …, Aₘ` in any unital Banach algebra over `ℝ` (hence also over `ℂ`).
3. Section 2 (Corollary 2.2, p. 4): Norm convergence of the left-associated Jordan-Trotter
   approximants for arbitrary finite lists, together with the `m = 2` Lie-Trotter specialization.
4. Section 3 (Theorem 3.1, pp. 4–7): `1 / (3 n²)` error bound for nested Jordan triple products
   of arbitrary odd length `2p + 1` in any unital Banach algebra.
5. Section 3 (Remark 3.2 & Corollary 3.3, p. 7): Reduction of Theorem 3.1 to Suzuki's 1985
   symmetrized product approximation when outside pairs are equal half-terms (note: Remark 3.2
   prints the final label as `B_p / 2` for `2p + 1` elements, whereas the `p` outer pairs plus
   center `B_1` sum `p + 1` terms `B_0 + ∑_{k=1}^p B_k`), and norm convergence as `n → ∞`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace QatlibQuantumSimulation.BanachSuzuki23

section JordanAlgebra

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The Jordan product `A ∘ B = (AB + BA) / 2` in an associative real algebra (p. 2). -/
noncomputable def jordanProd (X Y : A) : A :=
  (1 / 2 : ℝ) • (X * Y + Y * X)

/-- The Jordan triple product `{ABC} = (ABC + CBA) / 2` (p. 2). -/
noncomputable def jordanTriple (X Y Z : A) : A :=
  (1 / 2 : ℝ) • (X * Y * Z + Z * Y * X)

/-- Commutativity of the Jordan product: `X ∘ Y = Y ∘ X` (p. 2). -/
theorem jordanProd_comm (X Y : A) : jordanProd X Y = jordanProd Y X := by
  unfold jordanProd
  rw [add_comm]

/-- Equivalence of the Jordan triple product with the Jordan-product formula
`{ABC} = (A ∘ B) ∘ C + (C ∘ B) ∘ A - (A ∘ C) ∘ B = (ABC + CBA) / 2` (p. 2). -/
theorem jordanTriple_eq_jordanProd (X Y Z : A) :
    jordanTriple X Y Z =
      jordanProd (jordanProd X Y) Z + jordanProd (jordanProd Z Y) X -
        jordanProd (jordanProd X Z) Y := by
  unfold jordanTriple jordanProd
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc]
  module

/-- When the two outer factors coincide, `{XYX} = XYX` (used in Remark 3.2, p. 7). -/
theorem jordanTriple_symm_eq (X Y : A) : jordanTriple X Y X = X * Y * X := by
  unfold jordanTriple
  rw [← two_smul ℝ (X * Y * X), smul_smul]
  norm_num

end JordanAlgebra

section NormBounds

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Norm bound `‖X ∘ Y‖ ≤ ‖X‖ ‖Y‖` (p. 2). -/
theorem norm_jordanProd_le (X Y : A) : ‖jordanProd X Y‖ ≤ ‖X‖ * ‖Y‖ := by
  unfold jordanProd
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : ‖X * Y + Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_add_le _ _
  have h2 : ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := norm_mul_le X Y
  have h3 : ‖Y * X‖ ≤ ‖Y‖ * ‖X‖ := norm_mul_le Y X
  linarith

/-- Norm bound `‖{XYZ}‖ ≤ ‖X‖ ‖Y‖ ‖Z‖` (p. 2). -/
theorem norm_jordanTriple_le (X Y Z : A) : ‖jordanTriple X Y Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := by
  unfold jordanTriple
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : ‖X * Y * Z + Z * Y * X‖ ≤ ‖X * Y * Z‖ + ‖Z * Y * X‖ := norm_add_le _ _
  have h2 : ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
    (norm_mul_le (X * Y) Z).trans (mul_le_mul_of_nonneg_right (norm_mul_le X Y) (norm_nonneg Z))
  have h3 : ‖Z * Y * X‖ ≤ ‖Z‖ * ‖Y‖ * ‖X‖ :=
    (norm_mul_le (Z * Y) X).trans (mul_le_mul_of_nonneg_right (norm_mul_le Z Y) (norm_nonneg X))
  linarith

end NormBounds

section BanachApproximants

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- One step `D` of the left-associated Jordan-Trotter product of Theorem 2.1 (p. 2). -/
noncomputable def jordanStep (t : ℝ) : List A → A
  | [] => 1
  | a :: as =>
    as.foldl (fun acc b => jordanProd acc (NormedSpace.exp (t • b))) (NormedSpace.exp (t • a))

/-- The `n`-th power Jordan-Trotter approximant `g_n({A_j})` of Theorem 2.1 (p. 2). -/
noncomputable def jordanApprox (n : ℕ) (xs : List A) : A :=
  (jordanStep (1 / (n : ℝ)) xs) ^ n

/-- Indexed `Fin m` wrapper for `g_n({A_j})` matching `A₁, …, Aₘ` in Theorem 2.1. -/
noncomputable def jordanApproxFin {m : ℕ} (n : ℕ) (f : Fin m → A) : A :=
  jordanApprox n (List.ofFn f)

/-- One step `H` of the nested Jordan triple product of Theorem 3.1 (p. 5), starting from
center `a₀ = A₁` and nesting pairs `(A₂, A₃), …, (A_{2p}, A_{2p+1})`. -/
noncomputable def tripleStep (t : ℝ) (a₀ : A) (pairs : List (A × A)) : A :=
  pairs.foldl
    (fun acc pq => jordanTriple (NormedSpace.exp (t • pq.1)) acc (NormedSpace.exp (t • pq.2)))
    (NormedSpace.exp (t • a₀))

/-- The `n`-th power nested Jordan triple approximant `h_n({A_j})` of Theorem 3.1 (p. 5). -/
noncomputable def tripleApprox (n : ℕ) (a₀ : A) (pairs : List (A × A)) : A :=
  (tripleStep (1 / (n : ℝ)) a₀ pairs) ^ n

/-- Extract the `p` outer pairs `(A₂, A₃), …, (A_{2p}, A_{2p+1})` from `f : Fin (2 * p + 1) → A`. -/
def triplePairsFin {p : ℕ} (f : Fin (2 * p + 1) → A) : List (A × A) :=
  List.ofFn fun k : Fin p =>
    (f ⟨2 * k.val + 1, by omega⟩, f ⟨2 * k.val + 2, by omega⟩)

/-- Indexed `Fin (2 * p + 1)` wrapper for `h_n({A_j})` matching Theorem 3.1 (pp. 4–5). -/
noncomputable def tripleApproxFin {p : ℕ} (n : ℕ) (f : Fin (2 * p + 1) → A) : A :=
  tripleApprox n (f ⟨0, Nat.succ_pos _⟩) (triplePairsFin f)

/-- One step of Suzuki's symmetrized product (Remark 3.2, p. 7):
`exp(t B_p / 2) ⋯ exp(t B_1 / 2) exp(t B_0) exp(t B_1 / 2) ⋯ exp(t B_p / 2)`. -/
noncomputable def suzukiSymmetrizedStep (t : ℝ) (B₀ : A) (Bs : List A) : A :=
  Bs.foldl
    (fun acc B =>
      NormedSpace.exp ((t / 2 : ℝ) • B) * acc * NormedSpace.exp ((t / 2 : ℝ) • B))
    (NormedSpace.exp (t • B₀))

/-- The `n`-th power of Suzuki's symmetrized product (Remark 3.2, p. 7). -/
noncomputable def suzukiSymmetrizedApprox (n : ℕ) (B₀ : A) (Bs : List A) : A :=
  (suzukiSymmetrizedStep (1 / (n : ℝ)) B₀ Bs) ^ n

/-! ### Private majorized second-order exponential series engine -/

private theorem real_exp_eq_tsum_div (r : ℝ) :
    Real.exp r = ∑' k : ℕ, r ^ k / (k.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  exact tsum_congr fun k => by rw [smul_eq_mul, inv_mul_eq_div]

private theorem sum_antidiagonal_pow_div_factorial (a b : ℝ) (k : ℕ) :
    ∑ ij ∈ Finset.antidiagonal k,
        (a ^ ij.1 / (ij.1.factorial : ℝ)) * (b ^ ij.2 / (ij.2.factorial : ℝ)) =
      (a + b) ^ k / (k.factorial : ℝ) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (a ^ i / (i.factorial : ℝ)) * (b ^ j / (j.factorial : ℝ))),
    add_pow, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hfac : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hkpos : (k.factorial : ℝ) ≠ 0 := by positivity
  have hipos : (i.factorial : ℝ) ≠ 0 := by positivity
  have hkipos : ((k - i).factorial : ℝ) ≠ 0 := by positivity
  have hcpos : (k.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hik).ne'
  rw [← div_eq_mul_inv, ← hfac]
  field_simp

private def mulSeries (f g : ℕ → A) (k : ℕ) : A :=
  ∑ ij ∈ Finset.antidiagonal k, f ij.1 * g ij.2

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem mulSeries_zero (f g : ℕ → A) :
    mulSeries f g 0 = f 0 * g 0 := by
  simp [mulSeries]

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem mulSeries_one (f g : ℕ → A) :
    mulSeries f g 1 = f 0 * g 1 + f 1 * g 0 := by
  unfold mulSeries
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j)]
  simp [Finset.sum_range_succ]

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem mulSeries_two (f g : ℕ → A) :
    mulSeries f g 2 = f 0 * g 2 + f 1 * g 1 + f 2 * g 0 := by
  unfold mulSeries
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j)]
  simp [Finset.sum_range_succ]

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem norm_mulSeries_le {f g : ℕ → A} {a b : ℝ}
    (hf : ∀ k, ‖f k‖ ≤ a ^ k / (k.factorial : ℝ))
    (hg : ∀ k, ‖g k‖ ≤ b ^ k / (k.factorial : ℝ))
    (k : ℕ) :
    ‖mulSeries f g k‖ ≤ (a + b) ^ k / (k.factorial : ℝ) := by
  unfold mulSeries
  calc
    ‖∑ ij ∈ Finset.antidiagonal k, f ij.1 * g ij.2‖
        ≤ ∑ ij ∈ Finset.antidiagonal k, ‖f ij.1 * g ij.2‖ := norm_sum_le _ _
    _ ≤ ∑ ij ∈ Finset.antidiagonal k,
          (a ^ ij.1 / (ij.1.factorial : ℝ)) * (b ^ ij.2 / (ij.2.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun ij _ => ?_
        exact (norm_mul_le _ _).trans
          (mul_le_mul (hf ij.1) (hg ij.2) (norm_nonneg _)
            ((norm_nonneg _).trans (hf ij.1)))
    _ = (a + b) ^ k / (k.factorial : ℝ) := sum_antidiagonal_pow_div_factorial a b k

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem summable_norm_of_dom {f : ℕ → A} {r : ℝ}
    (hf : ∀ k, ‖f k‖ ≤ r ^ k / (k.factorial : ℝ)) :
    Summable fun k => ‖f k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf (Real.summable_pow_div_factorial r)

omit [NormOneClass A] [NormedAlgebra ℝ A] in
private theorem tsum_mulSeries_eq {f g : ℕ → A} {a b : ℝ}
    (hf : ∀ k, ‖f k‖ ≤ a ^ k / (k.factorial : ℝ))
    (hg : ∀ k, ‖g k‖ ≤ b ^ k / (k.factorial : ℝ)) :
    (∑' k, mulSeries f g k) = (∑' k, f k) * (∑' k, g k) :=
  (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_of_dom hf) (summable_norm_of_dom hg)).symm

/-- Predicate asserting that `x` admits an absolutely convergent series expansion
matching `1 + S + S² / 2` through degree 2 and majorized termwise by `r^k / k!`. -/
private def ExpDom (x S : A) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ c : ℕ → A,
    x = (∑' k, c k) ∧
    c 0 = 1 ∧
    c 1 = S ∧
    c 2 = (1 / 2 : ℝ) • (S * S) ∧
    ∀ k : ℕ, ‖c k‖ ≤ r ^ k / (k.factorial : ℝ)

omit [NormOneClass A] [CompleteSpace A] in
private theorem expDom_mono {x S : A} {r₁ r₂ : ℝ} (h : ExpDom x S r₁) (hle : r₁ ≤ r₂) :
    ExpDom x S r₂ := by
  rcases h with ⟨hr₁, c, hx, h0, h1, h2, hdom⟩
  refine ⟨hr₁.trans hle, c, hx, h0, h1, h2, fun k => (hdom k).trans ?_⟩
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁ hle k) (by positivity)

omit [CompleteSpace A] in
private theorem expDom_one : ExpDom (1 : A) 0 0 := by
  refine ⟨le_rfl, fun k => if k = 0 then 1 else 0, ?_, by simp, by simp, by simp, ?_⟩
  · symm
    rw [tsum_eq_single 0 (fun k hk => by simp [hk])]
    simp
  · intro k
    cases k with
    | zero => simp
    | succ k => simp

omit [CompleteSpace A] in
private theorem expDom_exp (X : A) : ExpDom (NormedSpace.exp X) X ‖X‖ := by
  refine ⟨norm_nonneg X, fun k => ((k.factorial : ℝ)⁻¹) • X ^ k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [NormedSpace.exp_eq_tsum ℝ]
  · simp
  · simp
  · simp [Nat.factorial, pow_two, one_div]
  · intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    cases k with
    | zero => simp
    | succ k => exact norm_pow_le' X (Nat.succ_pos k)

omit [NormOneClass A] in
private theorem expDom_jordanProd {x y U V : A} {a b : ℝ}
    (hx : ExpDom x U a) (hy : ExpDom y V b) :
    ExpDom (jordanProd x y) (U + V) (a + b) := by
  rcases hx with ⟨ha, cx, rfl, hx0, hx1, hx2, hxd⟩
  rcases hy with ⟨hb, cy, rfl, hy0, hy1, hy2, hyd⟩
  let f : ℕ → A := mulSeries cx cy
  let g : ℕ → A := mulSeries cy cx
  let cz : ℕ → A := fun k => (1 / 2 : ℝ) • (f k + g k)
  have hfdom : ∀ k, ‖f k‖ ≤ (a + b) ^ k / (k.factorial : ℝ) := norm_mulSeries_le hxd hyd
  have hgdom : ∀ k, ‖g k‖ ≤ (a + b) ^ k / (k.factorial : ℝ) := fun k => by
    simpa [add_comm] using norm_mulSeries_le hyd hxd k
  have hfs : Summable f := (summable_norm_of_dom hfdom).of_norm
  have hgs : Summable g := (summable_norm_of_dom hgdom).of_norm
  refine ⟨add_nonneg ha hb, cz, ?_, ?_, ?_, ?_, ?_⟩
  · unfold jordanProd
    rw [← tsum_mulSeries_eq hxd hyd, ← tsum_mulSeries_eq hyd hxd]
    change (1 / 2 : ℝ) • ((∑' k, f k) + (∑' k, g k)) = ∑' k, (1 / 2 : ℝ) • (f k + g k)
    exact ((hfs.hasSum.add hgs.hasSum).const_smul (1 / 2 : ℝ)).tsum_eq.symm
  · simp only [cz, f, g, mulSeries_zero, hx0, hy0, mul_one]
    rw [← two_smul ℝ (1 : A), smul_smul]
    norm_num
  · simp only [cz, f, g, mulSeries_one, hx0, hx1, hy0, hy1, one_mul, mul_one]
    module
  · simp only [cz, f, g, mulSeries_two, hx0, hx1, hx2, hy0, hy1, hy2, one_mul, mul_one,
      add_mul, mul_add]
    module
  · intro k
    change ‖(1 / 2 : ℝ) • (f k + g k)‖ ≤ (a + b) ^ k / (k.factorial : ℝ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hadd := (norm_add_le (f k) (g k)).trans (add_le_add (hfdom k) (hgdom k))
    linarith

omit [NormOneClass A] in
private theorem expDom_jordanTriple {p m q U V W : A} {a b c : ℝ}
    (hp : ExpDom p U a) (hm : ExpDom m V b) (hq : ExpDom q W c) :
    ExpDom (jordanTriple p m q) (U + V + W) (a + b + c) := by
  rcases hp with ⟨ha, cp, rfl, hp0, hp1, hp2, hpd⟩
  rcases hm with ⟨hb, cm, rfl, hm0, hm1, hm2, hmd⟩
  rcases hq with ⟨hc, cq, rfl, hq0, hq1, hq2, hqd⟩
  let pm := mulSeries cp cm
  let qm := mulSeries cq cm
  have hpmd : ∀ k, ‖pm k‖ ≤ (a + b) ^ k / (k.factorial : ℝ) := norm_mulSeries_le hpd hmd
  have hqmd : ∀ k, ‖qm k‖ ≤ (c + b) ^ k / (k.factorial : ℝ) := norm_mulSeries_le hqd hmd
  let f := mulSeries pm cq
  let g := mulSeries qm cp
  have hfdom : ∀ k, ‖f k‖ ≤ (a + b + c) ^ k / (k.factorial : ℝ) := norm_mulSeries_le hpmd hqd
  have hgdom : ∀ k, ‖g k‖ ≤ (a + b + c) ^ k / (k.factorial : ℝ) := fun k => by
    have h := norm_mulSeries_le hqmd hpd k
    rwa [show c + b + a = a + b + c by ring] at h
  have hfs : Summable f := (summable_norm_of_dom hfdom).of_norm
  have hgs : Summable g := (summable_norm_of_dom hgdom).of_norm
  let cw : ℕ → A := fun k => (1 / 2 : ℝ) • (f k + g k)
  refine ⟨by linarith, cw, ?_, ?_, ?_, ?_, ?_⟩
  · unfold jordanTriple
    rw [← tsum_mulSeries_eq hpd hmd, ← tsum_mulSeries_eq hpmd hqd,
      ← tsum_mulSeries_eq hqd hmd, ← tsum_mulSeries_eq hqmd hpd]
    change (1 / 2 : ℝ) • ((∑' k, f k) + (∑' k, g k)) = ∑' k, (1 / 2 : ℝ) • (f k + g k)
    exact ((hfs.hasSum.add hgs.hasSum).const_smul (1 / 2 : ℝ)).tsum_eq.symm
  · simp only [cw, f, g, pm, qm, mulSeries_zero, hp0, hm0, hq0, mul_one]
    rw [← two_smul ℝ (1 : A), smul_smul]
    norm_num
  · simp only [cw, f, g, pm, qm, mulSeries_one, mulSeries_zero, hp0, hp1, hm0, hm1, hq0, hq1,
      one_mul, mul_one]
    module
  · simp only [cw, f, g, pm, qm, mulSeries_two, mulSeries_one, mulSeries_zero,
      hp0, hp1, hp2, hm0, hm1, hm2, hq0, hq1, hq2, one_mul, mul_one, add_mul, mul_add]
    module
  · intro k
    change ‖(1 / 2 : ℝ) • (f k + g k)‖ ≤ (a + b + c) ^ k / (k.factorial : ℝ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hadd := (norm_add_le (f k) (g k)).trans (add_le_add (hfdom k) (hgdom k))
    linarith

omit [NormOneClass A] [CompleteSpace A] in
private theorem expDom_norm_le {x S : A} {r : ℝ} (h : ExpDom x S r) :
    ‖x‖ ≤ Real.exp r := by
  rcases h with ⟨_, c, rfl, _, _, _, hdom⟩
  rw [real_exp_eq_tsum_div]
  exact (norm_tsum_le_tsum_norm (summable_norm_of_dom hdom)).trans
    ((summable_norm_of_dom hdom).tsum_le_tsum hdom (Real.summable_pow_div_factorial r))

private theorem factorial_add_three_ge (m : ℕ) :
    6 * (m.factorial : ℝ) ≤ ((m + 3).factorial : ℝ) := by
  have hnat : 6 * m.factorial ≤ (m + 3).factorial := by
    have hrec : (m + 3).factorial = (m + 3) * (m + 2) * (m + 1) * m.factorial := by
      simp [Nat.factorial_succ, mul_assoc]
    rw [hrec]
    have h6 : 6 ≤ (m + 3) * (m + 2) * (m + 1) := by
      have h1 : 3 ≤ m + 3 := by omega
      have h2 : 2 ≤ m + 2 := by omega
      have h3 : 1 ≤ m + 1 := by omega
      exact (show 6 = 3 * 2 * 1 by decide) ▸
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact Nat.mul_le_mul_right _ h6
  exact_mod_cast hnat

omit [NormOneClass A] in
private theorem expDom_taylor2_error {x S : A} {r : ℝ} (h : ExpDom x S r) :
    ‖x - (1 + S + (1 / 2 : ℝ) • (S * S))‖ ≤ r ^ 3 / 6 * Real.exp r := by
  rcases h with ⟨hr, c, rfl, h0, h1, h2, hdom⟩
  have hsn : Summable fun k => ‖c k‖ := summable_norm_of_dom hdom
  have hs : Summable c := hsn.of_norm
  have hsum3 : HasSum (fun m => c (m + 3)) ((∑' k, c k) - ∑ i ∈ Finset.range 3, c i) :=
    (hasSum_nat_add_iff' 3).mpr hs.hasSum
  have hrange3 : ∑ i ∈ Finset.range 3, c i = 1 + S + (1 / 2 : ℝ) • (S * S) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, h0, h1, h2]
  rw [← hrange3, ← hsum3.tsum_eq]
  have hsn3 : Summable fun m => ‖c (m + 3)‖ := hsn.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hbound : ∀ m : ℕ, ‖c (m + 3)‖ ≤ (r ^ 3 / 6) * (r ^ m / (m.factorial : ℝ)) := by
    intro m
    refine (hdom (m + 3)).trans ?_
    have hnum : 0 ≤ r ^ 3 * r ^ m := mul_nonneg (pow_nonneg hr 3) (pow_nonneg hr m)
    have hden : 0 < 6 * (m.factorial : ℝ) :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos m))
    rw [pow_add, mul_comm (r ^ m) (r ^ 3), div_mul_div_comm]
    exact div_le_div_of_nonneg_left hnum hden (factorial_add_three_ge m)
  have hmaj : Summable fun m : ℕ => (r ^ 3 / 6) * (r ^ m / (m.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial r).mul_left _
  have h1 : ‖∑' m, c (m + 3)‖ ≤ ∑' m, ‖c (m + 3)‖ := norm_tsum_le_tsum_norm hsn3
  have h2 : ∑' m, ‖c (m + 3)‖ ≤ ∑' m, (r ^ 3 / 6) * (r ^ m / (m.factorial : ℝ)) :=
    hsn3.tsum_le_tsum hbound hmaj
  have h3 : (∑' m : ℕ, (r ^ 3 / 6) * (r ^ m / (m.factorial : ℝ))) = r ^ 3 / 6 * Real.exp r := by
    rw [real_exp_eq_tsum_div]
    exact ((Real.summable_pow_div_factorial r).hasSum.mul_left (r ^ 3 / 6)).tsum_eq
  linarith

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- General Banach-algebra power difference inequality
`‖x^n - y^n‖ ≤ n * ‖x - y‖ * M^(n - 1)` when `‖x‖ ≤ M` and `‖y‖ ≤ M` (Eqs. (2.2), (3.1)). -/
theorem norm_pow_sub_pow_le {x y : A} {M : ℝ} (hM : 0 ≤ M)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * ‖x - y‖ * M ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hsplit : x ^ (m + 2) - y ^ (m + 2) =
          (x - y) * x ^ (m + 1) + y * (x ^ (m + 1) - y ^ (m + 1)) := by
        simp only [pow_succ', sub_mul, mul_sub]
        abel
      rw [hsplit]
      have h1 : ‖(x - y) * x ^ (m + 1)‖ ≤ ‖x - y‖ * M ^ (m + 1) := by
        refine (norm_mul_le _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (norm_pow_le' x (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg x) hx _)
      have h2 : ‖y * (x ^ (m + 1) - y ^ (m + 1))‖ ≤ M * (((m + 1 : ℕ) : ℝ) * ‖x - y‖ * M ^ m) := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul hy ih (norm_nonneg _) hM
      have hpow : M * (((m + 1 : ℕ) : ℝ) * ‖x - y‖ * M ^ m) =
          ((m + 1 : ℕ) : ℝ) * ‖x - y‖ * M ^ (m + 1) := by
        rw [pow_succ]
        ring
      have hcast : (((m + 2 : ℕ) : ℝ)) = 1 + ((m + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      calc
        ‖(x - y) * x ^ (m + 1) + y * (x ^ (m + 1) - y ^ (m + 1))‖
            ≤ ‖(x - y) * x ^ (m + 1)‖ + ‖y * (x ^ (m + 1) - y ^ (m + 1))‖ := norm_add_le _ _
        _ ≤ ‖x - y‖ * M ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * ‖x - y‖ * M ^ (m + 1) := by
            linarith [h1, h2, hpow]
        _ = ((m + 2 : ℕ) : ℝ) * ‖x - y‖ * M ^ (m + 1) := by
            rw [hcast]
            ring

private theorem norm_exp_sub_pow_of_expDom {d S : A} {b : ℝ} {n : ℕ} (hn : 0 < n)
    (hSb : ‖S‖ ≤ b)
    (hd : ExpDom d ((1 / (n : ℝ)) • S) ((1 / (n : ℝ)) * b)) :
    ‖NormedSpace.exp S - d ^ n‖ ≤ (1 / (3 * (n : ℝ) ^ 2)) * b ^ 3 * Real.exp b := by
  let t : ℝ := 1 / (n : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hb : 0 ≤ b := (norm_nonneg S).trans hSb
  let C : A := NormedSpace.exp (t • S)
  have hCdom : ExpDom C (t • S) (t * b) := by
    refine expDom_mono (expDom_exp (t • S)) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hSb ht.le
  have hCn : C ^ n = NormedSpace.exp S := by
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    rw [← NormedSpace.exp_nsmul n (t • S)]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hnt : (n : ℝ) * t = 1 := by dsimp [t]; field_simp
    rw [hnt, one_smul]
  let F : A := 1 + t • S + (1 / 2 : ℝ) • ((t • S) * (t • S))
  have hCF : ‖C - F‖ ≤ (t * b) ^ 3 / 6 * Real.exp (t * b) := expDom_taylor2_error hCdom
  have hDF : ‖d - F‖ ≤ (t * b) ^ 3 / 6 * Real.exp (t * b) := expDom_taylor2_error hd
  have hCD : ‖C - d‖ ≤ (t * b) ^ 3 / 3 * Real.exp (t * b) := by
    have htri : ‖C - d‖ ≤ ‖C - F‖ + ‖d - F‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub C F d
      rwa [norm_sub_rev F d] at this
    linarith
  have hCnorm : ‖C‖ ≤ Real.exp (t * b) := expDom_norm_le hCdom
  have hdnorm : ‖d‖ ≤ Real.exp (t * b) := expDom_norm_le hd
  have hpow := norm_pow_sub_pow_le (Real.exp_pos (t * b)).le hCnorm hdnorm n
  rw [hCn] at hpow
  have hexpN : Real.exp (t * b) * Real.exp (t * b) ^ (n - 1) = Real.exp b := by
    rw [← pow_succ', Nat.sub_add_cancel hn, ← Real.exp_nat_mul]
    congr 1
    dsimp [t]
    field_simp
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  calc
    ‖NormedSpace.exp S - d ^ n‖
        ≤ (n : ℝ) * ‖C - d‖ * Real.exp (t * b) ^ (n - 1) := hpow
    _ ≤ (n : ℝ) * ((t * b) ^ 3 / 3 * Real.exp (t * b)) * Real.exp (t * b) ^ (n - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.exp_pos _).le _)
        exact mul_le_mul_of_nonneg_left hCD hnpos.le
    _ = (1 / (3 * (n : ℝ) ^ 2)) * b ^ 3 * (Real.exp (t * b) * Real.exp (t * b) ^ (n - 1)) := by
        dsimp [t]
        field_simp
    _ = (1 / (3 * (n : ℝ) ^ 2)) * b ^ 3 * Real.exp b := by rw [hexpN]

private theorem expDom_jordanFoldl (t : ℝ) {acc S : A} {r : ℝ} (hacc : ExpDom acc S r)
    (as : List A) :
    ExpDom (as.foldl (fun v b => jordanProd v (NormedSpace.exp (t • b))) acc)
      (S + t • as.sum) (r + |t| * (as.map norm).sum) := by
  induction as generalizing acc S r with
  | nil => simp [hacc]
  | cons b bs ih =>
    simp only [List.foldl_cons, List.sum_cons, List.map_cons, smul_add, mul_add]
    have hb : ExpDom (NormedSpace.exp (t • b)) (t • b) (|t| * ‖b‖) := by
      simpa [norm_smul, Real.norm_eq_abs] using expDom_exp (t • b)
    have hstep := ih (expDom_jordanProd hacc hb)
    simpa [add_assoc] using hstep

private theorem expDom_jordanStep (t : ℝ) (xs : List A) :
    ExpDom (jordanStep t xs) (t • xs.sum) (|t| * (xs.map norm).sum) := by
  cases xs with
  | nil => simp [jordanStep, expDom_one]
  | cons a as =>
    simp only [jordanStep, List.sum_cons, List.map_cons, smul_add, mul_add]
    have ha : ExpDom (NormedSpace.exp (t • a)) (t • a) (|t| * ‖a‖) := by
      simpa [norm_smul, Real.norm_eq_abs] using expDom_exp (t • a)
    exact expDom_jordanFoldl t ha as

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem norm_list_sum_le (xs : List A) : ‖xs.sum‖ ≤ (xs.map norm).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le a as.sum).trans (add_le_add le_rfl ih)

private theorem expDom_tripleFoldl (t : ℝ) {acc S : A} {r : ℝ} (hacc : ExpDom acc S r)
    (pairs : List (A × A)) :
    ExpDom
      (pairs.foldl
        (fun v pq => jordanTriple (NormedSpace.exp (t • pq.1)) v (NormedSpace.exp (t • pq.2)))
        acc)
      (S + t • (pairs.map fun pq => pq.1 + pq.2).sum)
      (r + |t| * (pairs.map fun pq => ‖pq.1‖ + ‖pq.2‖).sum) := by
  induction pairs generalizing acc S r with
  | nil => simp [hacc]
  | cons pq ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, smul_add, mul_add]
    have hp : ExpDom (NormedSpace.exp (t • pq.1)) (t • pq.1) (|t| * ‖pq.1‖) := by
      simpa [norm_smul, Real.norm_eq_abs] using expDom_exp (t • pq.1)
    have hq : ExpDom (NormedSpace.exp (t • pq.2)) (t • pq.2) (|t| * ‖pq.2‖) := by
      simpa [norm_smul, Real.norm_eq_abs] using expDom_exp (t • pq.2)
    have htri := expDom_jordanTriple hp hacc hq
    have htri' : ExpDom
        (jordanTriple (NormedSpace.exp (t • pq.1)) acc (NormedSpace.exp (t • pq.2)))
        (S + (t • pq.1 + t • pq.2)) (r + (|t| * ‖pq.1‖ + |t| * ‖pq.2‖)) := by
      have hS : t • pq.1 + S + t • pq.2 = S + (t • pq.1 + t • pq.2) := by abel
      have hR : |t| * ‖pq.1‖ + r + |t| * ‖pq.2‖ = r + (|t| * ‖pq.1‖ + |t| * ‖pq.2‖) := by ring
      rwa [hS, hR] at htri
    have hstep := ih htri'
    simpa [add_assoc] using hstep

private theorem expDom_tripleStep (t : ℝ) (a₀ : A) (pairs : List (A × A)) :
    ExpDom (tripleStep t a₀ pairs)
      (t • (a₀ + (pairs.map fun pq => pq.1 + pq.2).sum))
      (|t| * (‖a₀‖ + (pairs.map fun pq => ‖pq.1‖ + ‖pq.2‖).sum)) := by
  unfold tripleStep
  have ha₀ : ExpDom (NormedSpace.exp (t • a₀)) (t • a₀) (|t| * ‖a₀‖) := by
    simpa [norm_smul, Real.norm_eq_abs] using expDom_exp (t • a₀)
  simpa [smul_add, mul_add] using expDom_tripleFoldl t ha₀ pairs

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem norm_triple_sum_le (a₀ : A) (pairs : List (A × A)) :
    ‖a₀ + (pairs.map fun pq => pq.1 + pq.2).sum‖ ≤
      ‖a₀‖ + (pairs.map fun pq => ‖pq.1‖ + ‖pq.2‖).sum := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  induction pairs with
  | nil => simp
  | cons pq ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le pq.1 pq.2) ih)

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem tendsto_of_inv_sq_bound (V : ℕ → A) (U : A) (C : ℝ)
    (hbound : ∀ n : ℕ, 0 < n → ‖U - V n‖ ≤ (1 / (3 * (n : ℝ) ^ 2)) * C) :
    Tendsto V atTop (𝓝 U) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h0 : Tendsto (fun n : ℕ => (C / 3) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun n hn => ?_)
  rw [norm_sub_rev]
  calc
    ‖U - V n‖ ≤ (1 / (3 * (n : ℝ) ^ 2)) * C := hbound n hn
    _ = (C / 3) / (n : ℝ) ^ 2 := by ring

private theorem fin_sum_odd_split {p : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin (2 * p + 1) → M) :
    (∑ j : Fin (2 * p + 1), g j) =
      g ⟨0, Nat.succ_pos _⟩ +
        ∑ k : Fin p, (g ⟨2 * k.val + 1, by omega⟩ + g ⟨2 * k.val + 2, by omega⟩) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hsplit :
        (∑ j : Fin (2 * (p + 1) + 1), g j) =
          (∑ j : Fin (2 * p + 1), g ⟨j.val, by omega⟩) +
            (g ⟨2 * p + 1, by omega⟩ + g ⟨2 * p + 2, by omega⟩) := by
      have h1 : (∑ j : Fin (2 * (p + 1) + 1), g j) =
          (∑ i : Fin (2 * p + 2), g i.castSucc) + g (Fin.last (2 * p + 2)) :=
        Fin.sum_univ_castSucc (n := 2 * p + 2) g
      have h2 : (∑ i : Fin (2 * p + 2), g i.castSucc) =
          (∑ i : Fin (2 * p + 1), g i.castSucc.castSucc) + g (Fin.last (2 * p + 1)).castSucc :=
        Fin.sum_univ_castSucc (n := 2 * p + 1) (fun i : Fin (2 * p + 2) => g i.castSucc)
      rw [h1, h2, add_assoc]
      rfl
    rw [hsplit, ih, Fin.sum_univ_castSucc, add_assoc]
    rfl

/-! ### Section 2: Theorem 2.1 and Corollary 2.2 (pp. 2–4) -/

/-- **Theorem 2.1 (pp. 2–4, list form)**: For any finite list `xs` in a unital Banach algebra `A`
and any `n ≥ 1`, the left-associated Jordan-Trotter product `g_n` satisfies
`‖exp(∑ A_j) - g_n({A_j})‖ ≤ (1 / (3 n²)) (∑ ‖A_j‖)³ exp(∑ ‖A_j‖)`. -/
theorem theorem_2_1_jordan_list (xs : List A) {n : ℕ} (hn : 0 < n) :
    ‖NormedSpace.exp xs.sum - jordanApprox n xs‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * (xs.map norm).sum ^ 3 * Real.exp (xs.map norm).sum := by
  have htpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hd : ExpDom (jordanStep (1 / (n : ℝ)) xs) ((1 / (n : ℝ)) • xs.sum)
      ((1 / (n : ℝ)) * (xs.map norm).sum) := by
    simpa [abs_of_pos htpos] using expDom_jordanStep (1 / (n : ℝ)) xs
  exact norm_exp_sub_pow_of_expDom hn (norm_list_sum_le xs) hd

/-- **Theorem 2.1 (pp. 2–4, indexed `Fin m` form)**: Exact indexed version for `A₁, …, Aₘ`. -/
theorem theorem_2_1_jordan_fin {m : ℕ} (f : Fin m → A) {n : ℕ} (hn : 0 < n) :
    ‖NormedSpace.exp (∑ j : Fin m, f j) - jordanApproxFin n f‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * (∑ j : Fin m, ‖f j‖) ^ 3 * Real.exp (∑ j : Fin m, ‖f j‖) := by
  have hsum : (List.ofFn f).sum = ∑ j : Fin m, f j := List.sum_ofFn
  have hnorm : ((List.ofFn f).map norm).sum = ∑ j : Fin m, ‖f j‖ := by
    rw [List.map_ofFn]
    exact List.sum_ofFn
  simpa only [jordanApproxFin, hsum, hnorm] using theorem_2_1_jordan_list (List.ofFn f) hn

/-- **Corollary 2.2 (p. 4, list form)**: Generalized Lie-Trotter convergence for any finite list
of elements in a unital Banach algebra. -/
theorem corollary_2_2_jordan_limit (xs : List A) :
    Tendsto (fun n : ℕ => jordanApprox n xs) atTop (𝓝 (NormedSpace.exp xs.sum)) :=
  tendsto_of_inv_sq_bound _ _ ((xs.map norm).sum ^ 3 * Real.exp (xs.map norm).sum) fun n hn => by
    simpa only [mul_assoc] using theorem_2_1_jordan_list xs hn

/-- **Corollary 2.2 (p. 4, indexed `Fin m` form)**. -/
theorem corollary_2_2_jordan_fin_limit {m : ℕ} (f : Fin m → A) :
    Tendsto (fun n : ℕ => jordanApproxFin n f) atTop (𝓝 (NormedSpace.exp (∑ j : Fin m, f j))) :=
  tendsto_of_inv_sq_bound _ _ ((∑ j : Fin m, ‖f j‖) ^ 3 * Real.exp (∑ j : Fin m, ‖f j‖))
    fun n hn => by simpa only [mul_assoc] using theorem_2_1_jordan_fin f hn

/-- **Corollary 2.2, `m = 2` specialization (p. 4)**:
`exp(A + B) = lim_{n → ∞} [(1/2) (exp(A/n) exp(B/n) + exp(B/n) exp(A/n))]^n` in any unital
Banach algebra. -/
theorem corollary_2_2_binary_limit (X Y : A) :
    Tendsto
      (fun n : ℕ =>
        ((1 / 2 : ℝ) •
          (NormedSpace.exp ((1 / (n : ℝ)) • X) * NormedSpace.exp ((1 / (n : ℝ)) • Y) +
            NormedSpace.exp ((1 / (n : ℝ)) • Y) * NormedSpace.exp ((1 / (n : ℝ)) • X))) ^ n)
      atTop (𝓝 (NormedSpace.exp (X + Y))) := by
  simpa [jordanApprox, jordanStep, jordanProd] using corollary_2_2_jordan_limit [X, Y]

/-! ### Section 3: Theorem 3.1, Remark 3.2, and Corollary 3.3 (pp. 4–7) -/

/-- **Theorem 3.1 (pp. 4–7, pair-list form)**: For center `a₀` and any finite list of pairs
`pairs = [(A₂, A₃), …, (A_{2p}, A_{2p+1})]` in a unital Banach algebra `A` and any `n ≥ 1`,
`‖exp(∑ A_j) - h_n({A_j})‖ ≤ (1 / (3 n²)) (∑ ‖A_j‖)³ exp(∑ ‖A_j‖)`. -/
theorem theorem_3_1_triple_list (a₀ : A) (pairs : List (A × A)) {n : ℕ} (hn : 0 < n) :
    let S := a₀ + (pairs.map fun pq => pq.1 + pq.2).sum
    let b := ‖a₀‖ + (pairs.map fun pq => ‖pq.1‖ + ‖pq.2‖).sum
    ‖NormedSpace.exp S - tripleApprox n a₀ pairs‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * b ^ 3 * Real.exp b := by
  have htpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hd : ExpDom (tripleStep (1 / (n : ℝ)) a₀ pairs)
      ((1 / (n : ℝ)) • (a₀ + (pairs.map fun pq => pq.1 + pq.2).sum))
      ((1 / (n : ℝ)) * (‖a₀‖ + (pairs.map fun pq => ‖pq.1‖ + ‖pq.2‖).sum)) := by
    simpa [abs_of_pos htpos] using expDom_tripleStep (1 / (n : ℝ)) a₀ pairs
  exact norm_exp_sub_pow_of_expDom hn (norm_triple_sum_le a₀ pairs) hd

/-- **Theorem 3.1 (pp. 4–7, indexed `Fin (2 * p + 1)` form)**: Exact indexed statement matching
`A₁, A₂, A₃, …, A_{2p}, A_{2p+1}` in Theorem 3.1. -/
theorem theorem_3_1_triple_fin {p : ℕ} (f : Fin (2 * p + 1) → A) {n : ℕ} (hn : 0 < n) :
    ‖NormedSpace.exp (∑ j : Fin (2 * p + 1), f j) - tripleApproxFin n f‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * (∑ j : Fin (2 * p + 1), ‖f j‖) ^ 3 *
        Real.exp (∑ j : Fin (2 * p + 1), ‖f j‖) := by
  have hS : f ⟨0, Nat.succ_pos _⟩ + ((triplePairsFin f).map fun pq => pq.1 + pq.2).sum =
      ∑ j : Fin (2 * p + 1), f j := by
    rw [fin_sum_odd_split f, triplePairsFin, List.map_ofFn]
    exact congrArg (f ⟨0, Nat.succ_pos _⟩ + ·) List.sum_ofFn
  have hb : ‖f ⟨0, Nat.succ_pos _⟩‖ + ((triplePairsFin f).map fun pq => ‖pq.1‖ + ‖pq.2‖).sum =
      ∑ j : Fin (2 * p + 1), ‖f j‖ := by
    rw [fin_sum_odd_split (fun j => ‖f j‖), triplePairsFin, List.map_ofFn]
    exact congrArg (‖f ⟨0, Nat.succ_pos _⟩‖ + ·) List.sum_ofFn
  simpa only [tripleApproxFin, hS, hb] using
    theorem_3_1_triple_list (f ⟨0, Nat.succ_pos _⟩) (triplePairsFin f) hn

omit [NormOneClass A] [CompleteSpace A] in
/-- **Remark 3.2 (p. 7, reduction identity)**: Setting each outer pair to equal half-terms
`((1/2) • B, (1/2) • B)` reduces the nested Jordan triple product directly to Suzuki's 1985
symmetrized exponential product `[11, Formula 3, Eq. (1.15)]`. -/
theorem remark_3_2_suzuki_symmetrized_eq (t : ℝ) (B₀ : A) (Bs : List A) :
    tripleStep t B₀ (Bs.map fun B => ((1 / 2 : ℝ) • B, (1 / 2 : ℝ) • B)) =
      suzukiSymmetrizedStep t B₀ Bs := by
  unfold tripleStep suzukiSymmetrizedStep
  rw [List.foldl_map]
  have hstep : ∀ acc B : A,
      jordanTriple (NormedSpace.exp (t • ((1 / 2 : ℝ) • B))) acc
        (NormedSpace.exp (t • ((1 / 2 : ℝ) • B))) =
      NormedSpace.exp ((t / 2 : ℝ) • B) * acc * NormedSpace.exp ((t / 2 : ℝ) • B) := by
    intro acc B
    rw [jordanTriple_symm_eq, smul_smul, show t * (1 / 2 : ℝ) = t / 2 by ring]
  simp only [hstep]

/-- **Remark 3.2 (p. 7, Suzuki symmetrized error bound)**: Direct consequence of Theorem 3.1
for Suzuki's 1985 symmetrized product `exp(B_p/(2n)) ⋯ exp(B_0/n) ⋯ exp(B_p/(2n))`. -/
theorem remark_3_2_suzuki_symmetrized_error (B₀ : A) (Bs : List A) {n : ℕ} (hn : 0 < n) :
    let b := ‖B₀‖ + (Bs.map norm).sum
    ‖NormedSpace.exp (B₀ + Bs.sum) - suzukiSymmetrizedApprox n B₀ Bs‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * b ^ 3 * Real.exp b := by
  let pairs := Bs.map fun B => ((1 / 2 : ℝ) • B, (1 / 2 : ℝ) • B)
  have hS : (pairs.map fun pq => pq.1 + pq.2).sum = Bs.sum := by
    dsimp [pairs]
    rw [List.map_map]
    have hfun : (fun B : A => (1 / 2 : ℝ) • B + (1 / 2 : ℝ) • B) = id := by
      ext B
      rw [← add_smul]
      norm_num
    change (Bs.map (fun B : A => (1 / 2 : ℝ) • B + (1 / 2 : ℝ) • B)).sum = Bs.sum
    rw [hfun, List.map_id]
  have hb : (pairs.map fun pq => ‖pq.1‖ + ‖pq.2‖).sum = (Bs.map norm).sum := by
    dsimp [pairs]
    rw [List.map_map]
    have hfun : (fun B : A => ‖(1 / 2 : ℝ) • B‖ + ‖(1 / 2 : ℝ) • B‖) = norm := by
      ext B
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    change (Bs.map (fun B : A => ‖(1 / 2 : ℝ) • B‖ + ‖(1 / 2 : ℝ) • B‖)).sum = (Bs.map norm).sum
    rw [hfun]
  have happrox : tripleApprox n B₀ pairs = suzukiSymmetrizedApprox n B₀ Bs := by
    unfold tripleApprox suzukiSymmetrizedApprox
    rw [remark_3_2_suzuki_symmetrized_eq]
  simpa only [hS, hb, happrox] using theorem_3_1_triple_list B₀ pairs hn

/-- **Corollary 3.3 (p. 7, pair-list form)**: Generalized Lie-Trotter convergence for nested
Jordan triple products in any unital Banach algebra. -/
theorem corollary_3_3_triple_limit (a₀ : A) (pairs : List (A × A)) :
    Tendsto (fun n : ℕ => tripleApprox n a₀ pairs) atTop
      (𝓝 (NormedSpace.exp (a₀ + (pairs.map fun pq => pq.1 + pq.2).sum))) := by
  let b := ‖a₀‖ + (pairs.map fun pq => ‖pq.1‖ + ‖pq.2‖).sum
  exact tendsto_of_inv_sq_bound _ _ (b ^ 3 * Real.exp b) fun n hn => by
    simpa only [mul_assoc] using theorem_3_1_triple_list a₀ pairs hn

/-- **Corollary 3.3 (p. 7, indexed `Fin (2 * p + 1)` form)**. -/
theorem corollary_3_3_triple_fin_limit {p : ℕ} (f : Fin (2 * p + 1) → A) :
    Tendsto (fun n : ℕ => tripleApproxFin n f) atTop
      (𝓝 (NormedSpace.exp (∑ j : Fin (2 * p + 1), f j))) :=
  tendsto_of_inv_sq_bound _ _
    ((∑ j : Fin (2 * p + 1), ‖f j‖) ^ 3 * Real.exp (∑ j : Fin (2 * p + 1), ‖f j‖))
    fun n hn => by simpa only [mul_assoc] using theorem_3_1_triple_fin f hn

/-- **Remark 3.2 + Corollary 3.3 (p. 7)**: Convergence of Suzuki's symmetrized product
approximations in any unital Banach algebra. -/
theorem corollary_3_3_suzuki_symmetrized_limit (B₀ : A) (Bs : List A) :
    Tendsto (fun n : ℕ => suzukiSymmetrizedApprox n B₀ Bs) atTop
      (𝓝 (NormedSpace.exp (B₀ + Bs.sum))) := by
  let b := ‖B₀‖ + (Bs.map norm).sum
  exact tendsto_of_inv_sq_bound _ _ (b ^ 3 * Real.exp b) fun n hn => by
    simpa only [mul_assoc] using remark_3_2_suzuki_symmetrized_error B₀ Bs hn

end BanachApproximants

end QatlibQuantumSimulation.BanachSuzuki23
