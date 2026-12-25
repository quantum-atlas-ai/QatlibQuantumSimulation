module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.CommutatorProductFormula
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Confirmed Errata for Wittek and Cucchietti (2012)

arXiv:1208.2407v1, p. 3: Eq. (3) double time step, off-diagonal sign error for V < 0, and non-commutation of H₁ and H₂.
-/

section E001

@[expose] public section

/-!
# Second-order symmetrized step of the distributed Trotter–Suzuki solver

Wittek, Cucchietti, *A Second-Order Distributed Trotter-Suzuki Solver with a Hybrid Kernel*
(arXiv:1208.2407v1), p. 3, Eq. (3), and the first paragraph of p. 4.

The one-dimensional tight-binding Hamiltonian of the paper is split as `H = H₀ + H₁ + H₂`,
where `H₀ = diag(ε₁, …, ε_L)` and `H₁`, `H₂` are the block-diagonal hopping matrices with
`2 × 2` blocks `[[0, V], [V, 0]]` on the site pairs `(2k, 2k+1)` and `(2k+1, 2k+2)`.
The first-order step is `U₁(Δt) = e^{-iΔtH₀/ℏ} e^{-iΔtH₁/ℏ} e^{-iΔtH₂/ℏ}`, and the paper
states that approximants "correct up to second order" are obtained by symmetrization,
`U₂(Δt) = U₁(Δt)ᵀ U₁(Δt)`. `Candidate` is that assertion: for every chain length, on-site
energies, tunneling element and positive `ℏ`, the printed `U₂(Δt)` differs from the exact
step `U(Δt) = e^{-iΔtH/ℏ}` by `O(Δt³)` in operator norm.

Eq. (3) is kept as printed: the same `Δt` appears in both factors. The exponentials use
`HamiltonianEvolution`, that is `NormedSpace.exp ((-i t) • H)`.
-/

set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.DistSuzuki12.SecondOrderStep

/-- On-site matrix `H₀ = diag(ε₁, …, ε_L)` of p. 3. -/
def chainH0 (L : ℕ) (ε : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal fun l => (ε l : ℂ)

/-- Hopping matrix `H₁` of p. 3: `2 × 2` blocks `[[0, V], [V, 0]]` on the site pairs
`(2k, 2k+1)`, zero elsewhere. -/
def chainH1 (L : ℕ) (V : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j =>
    if i.val % 2 = 0 ∧ j.val = i.val + 1 then (V : ℂ)
    else if j.val % 2 = 0 ∧ i.val = j.val + 1 then (V : ℂ)
    else 0

/-- Hopping matrix `H₂` of p. 3: `2 × 2` blocks `[[0, V], [V, 0]]` on the site pairs
`(2k+1, 2k+2)`, zero elsewhere. -/
def chainH2 (L : ℕ) (V : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j =>
    if i.val % 2 = 1 ∧ j.val = i.val + 1 then (V : ℂ)
    else if j.val % 2 = 1 ∧ i.val = j.val + 1 then (V : ℂ)
    else 0

/-- The chain Hamiltonian `H = H₀ + H₁ + H₂` of p. 3. -/
def chainHamiltonian (L : ℕ) (ε : Fin L → ℝ) (V : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  chainH0 L ε + chainH1 L V + chainH2 L V

/-- First-order step `U₁(Δt) = e^{-iΔtH₀/ℏ} e^{-iΔtH₁/ℏ} e^{-iΔtH₂/ℏ}` of p. 3, in the printed
factor order. -/
def firstOrderStep (L : ℕ) (ε : Fin L → ℝ) (V ℏ Δt : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  HamiltonianEvolution (chainH0 L ε) (Δt / ℏ) *
    HamiltonianEvolution (chainH1 L V) (Δt / ℏ) *
    HamiltonianEvolution (chainH2 L V) (Δt / ℏ)

/-- Second-order step `U₂(Δt) = U₁(Δt)ᵀ U₁(Δt)` of Eq. (3), as printed. -/
def secondOrderStep (L : ℕ) (ε : Fin L → ℝ) (V ℏ Δt : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (firstOrderStep L ε V ℏ Δt)ᵀ * firstOrderStep L ε V ℏ Δt

/-- Exact step `U(Δt) = e^{-iΔtH/ℏ}` of Eq. (2) for `H = H₀ + H₁ + H₂`. -/
def exactStep (L : ℕ) (ε : Fin L → ℝ) (V ℏ Δt : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  HamiltonianEvolution (chainHamiltonian L ε V) (Δt / ℏ)

/-- Eq. (3): for every chain length, on-site energies, tunneling element and positive `ℏ`, the
printed `U₂(Δt)` is correct up to second order, meaning its operator-norm distance from the
exact step `U(Δt)` is at most `C |Δt|³` for all `|Δt| < δ`, with `C` and `δ` depending on the
chain. -/
def Candidate : Prop :=
  ∀ (L : ℕ) (ε : Fin L → ℝ) (V ℏ : ℝ), 0 < ℏ →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ Δt : ℝ, |Δt| < δ →
        ‖secondOrderStep L ε V ℏ Δt - exactStep L ε V ℏ Δt‖ ≤ C * |Δt| ^ 3

end Qatlib.Papers.DistSuzuki12.SecondOrderStep
end

end

open scoped Matrix Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.DistSuzuki12.SecondOrderStep.Refutation

private theorem chainH1_one_zero : chainH1 1 (0 : ℝ) = 0 := by
  funext i j
  simp [chainH1]

private theorem chainH2_one_zero : chainH2 1 (0 : ℝ) = 0 := by
  funext i j
  simp [chainH2]

private theorem evolution_zero (t : ℝ) : HamiltonianEvolution (0 : Matrix (Fin 1) (Fin 1) ℂ) t = 1 := by
  simp [HamiltonianEvolution]

private theorem evolution_ones (t : ℝ) :
    HamiltonianEvolution (chainH0 1 (fun _ => (1 : ℝ))) t =
      Matrix.diagonal (fun _ : Fin 1 => Complex.exp (-Complex.I * t)) := by
  rw [HamiltonianEvolution, chainH0, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  simp [Complex.exp_eq_exp_ℂ]

private theorem firstOrderStep_ones (t : ℝ) :
    firstOrderStep 1 (fun _ => (1 : ℝ)) 0 1 t =
      Matrix.diagonal (fun _ : Fin 1 => Complex.exp (-Complex.I * t)) := by
  have hz1 : HamiltonianEvolution (chainH1 1 (0 : ℝ)) t = 1 := by
    rw [chainH1_one_zero]
    exact evolution_zero t
  have hz2 : HamiltonianEvolution (chainH2 1 (0 : ℝ)) t = 1 := by
    rw [chainH2_one_zero]
    exact evolution_zero t
  unfold firstOrderStep
  simp only [div_one, evolution_ones, hz1, hz2, mul_one]

private theorem secondOrderStep_sub_exactStep_ones (t : ℝ) :
    secondOrderStep 1 (fun _ => (1 : ℝ)) 0 1 t - exactStep 1 (fun _ => (1 : ℝ)) 0 1 t =
      Matrix.diagonal (fun _ : Fin 1 =>
        Complex.exp (-Complex.I * t) ^ 2 - Complex.exp (-Complex.I * t)) := by
  have hH : chainHamiltonian 1 (fun _ => (1 : ℝ)) 0 = chainH0 1 (fun _ => (1 : ℝ)) := by
    simp [chainHamiltonian, chainH1_one_zero, chainH2_one_zero]
  have hU : exactStep 1 (fun _ => (1 : ℝ)) 0 1 t =
      Matrix.diagonal (fun _ : Fin 1 => Complex.exp (-Complex.I * t)) := by
    unfold exactStep
    simp only [div_one, hH, evolution_ones]
  rw [secondOrderStep, firstOrderStep_ones, hU]
  simp [Matrix.diagonal_mul_diagonal, pow_two]

private theorem error_ones (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖secondOrderStep 1 (fun _ => (1 : ℝ)) 0 1 t -
      exactStep 1 (fun _ => (1 : ℝ)) 0 1 t‖ = 2 * Real.sin (t / 2) := by
  have harg : -Complex.I * (t : ℝ) = Complex.I * ((-t : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg]
    ring
  have hsin : 0 ≤ Real.sin (t / 2) :=
    (Real.sin_pos_of_pos_of_le_one (by positivity) (by linarith)).le
  rw [secondOrderStep_sub_exactStep_ones, Matrix.l2_opNorm_diagonal, pi_norm_const]
  calc
    ‖Complex.exp (-Complex.I * t) ^ 2 - Complex.exp (-Complex.I * t)‖ =
        ‖Complex.exp (-Complex.I * t)‖ *
          ‖Complex.exp (-Complex.I * t) - 1‖ := by
      rw [show Complex.exp (-Complex.I * t) ^ 2 - Complex.exp (-Complex.I * t) =
        Complex.exp (-Complex.I * t) * (Complex.exp (-Complex.I * t) - 1) by ring]
      simp
    _ = ‖Complex.exp (-Complex.I * t) - 1‖ := by
      rw [harg, Complex.norm_exp_I_mul_ofReal]
      simp
    _ = ‖2 * Real.sin (-t / 2)‖ := by
      rw [harg]
      exact Complex.norm_exp_I_mul_ofReal_sub_one (-t)
    _ = 2 * Real.sin (t / 2) := by
      rw [show -t / 2 = -(t / 2) by ring, Real.sin_neg]
      simp [abs_of_nonneg hsin]

private theorem error_lower (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (1 / 2) * t ≤ ‖secondOrderStep 1 (fun _ => (1 : ℝ)) 0 1 t -
      exactStep 1 (fun _ => (1 : ℝ)) 0 1 t‖ := by
  rw [error_ones t ht ht1]
  have hs := Real.sin_ge_sub_cube (show 0 ≤ t / 2 by positivity)
  have hnonneg := mul_nonneg ht.le (sub_nonneg.mpr ht1)
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have ht3 : t ^ 3 ≤ t ^ 2 := by
    calc
      t ^ 3 = t ^ 2 * t := by ring
      _ ≤ t * t := mul_le_mul_of_nonneg_right ht2 ht.le
      _ = t ^ 2 := by ring
  have ht4 : t ^ 3 ≤ t := ht3.trans ht2
  ring_nf at hs ⊢
  nlinarith [hs, ht4]

end Qatlib.Papers.DistSuzuki12.SecondOrderStep.Refutation

open Qatlib.Papers.DistSuzuki12.SecondOrderStep.Refutation in
/-- Confirmed erratum e001 (p. 3, Eq. (3)): U₂(Δt) = U₁(Δt)ᵀ U₁(Δt) approximates exp(−2iΔtH/ℏ) rather than exp(−iΔtH/ℏ), incurring Θ(|Δt|) rather than O(|Δt|³) error. -/
public theorem QatlibQuantumSimulation.DistSuzuki12.eq3_double_timestep_refutation : ¬ Qatlib.Papers.DistSuzuki12.SecondOrderStep.Candidate := by
  intro h
  obtain ⟨C, δ, hC, hδ, hbound⟩ := h 1 (fun _ => (1 : ℝ)) 0 1 (by norm_num)
  let t := min (min (δ / 2) 1) (1 / (4 * C))
  have hInv : 0 < 1 / (4 * C) := by positivity
  have ht : 0 < t :=
    lt_min (lt_min (div_pos hδ zero_lt_two) zero_lt_one) hInv
  have htδ : t < δ := by
    dsimp [t]
    apply lt_of_le_of_lt (min_le_left _ _)
    apply lt_of_le_of_lt (min_le_left _ _)
    exact half_lt_self hδ
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have htC : t ≤ 1 / (4 * C) := by
    dsimp [t]
    exact min_le_right _ _
  have hb := hbound t (by rw [abs_of_pos ht]; exact htδ)
  rw [abs_of_pos ht] at hb
  have hstep : C * t * t ≤ (1 / 4) * t := by
    calc
      C * t * t ≤ C * t * (1 / (4 * C)) :=
        mul_le_mul_of_nonneg_left htC (mul_nonneg hC.le ht.le)
      _ = (1 / 4) * t := by field_simp
  have htt : t * t ≤ t := by
    calc
      t * t ≤ t * 1 := mul_le_mul_of_nonneg_left ht1 ht.le
      _ = t := mul_one t
  have hu : C * t ^ 3 ≤ (1 / 4) * t := by
    calc
      C * t ^ 3 = (C * t * t) * t := by ring
      _ ≤ ((1 / 4) * t) * t := mul_le_mul_of_nonneg_right hstep ht.le
      _ = (1 / 4) * (t * t) := by ring
      _ ≤ (1 / 4) * t := mul_le_mul_of_nonneg_left htt (by positivity)
  have hl := error_lower t ht ht1
  have hpos : 0 < (1 / 4) * t := by positivity
  have halgebra : (1 / 2) * t = (1 / 4) * t + (1 / 4) * t := by ring
  rw [halgebra] at hl
  linarith
end

end E001

section E002

@[expose] public section

open Matrix
open scoped Matrix

namespace DistSuzuki12.ErratumE002

/-- The tunneling element `V = -ħ² / (2ma²)` from the paper. -/
noncomputable def tunneling (hbar mass spacing : ℝ) : ℝ :=
  -(hbar ^ 2 / (2 * mass * spacing ^ 2))

/-- A two-by-two off-diagonal block `[[0, V], [V, 0]]`. -/
noncomputable def block (V : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else (V : ℂ)

/-- The matrix `M` printed in the paper, with negative imaginary off-diagonal entries. -/
noncomputable def printedMatrix (angle : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = j then
      ((Real.cos angle : ℝ) : ℂ)
    else
      -Complex.I * ((Real.sin angle : ℝ) : ℂ)

/-- The paper's printed block-rotation assertion, retaining the original sign. -/
def Candidate : Prop :=
  ∀ (hbar mass spacing deltaT : ℝ), 0 < hbar → 0 < mass → 0 < spacing →
    Qatlib.Foundations.PureStateMath.HamiltonianEvolution
      (block (tunneling hbar mass spacing)) (deltaT / hbar) =
    printedMatrix ((deltaT / hbar) * |tunneling hbar mass spacing|)

end DistSuzuki12.ErratumE002

end

open Matrix
open scoped Matrix
open NormedSpace

namespace DistSuzuki12.ErratumE002.Proof

open DistSuzuki12.ErratumE002

private theorem block_one_sq : block (1 : ℝ) * block (1 : ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_two]

private theorem imaginary_block_sq :
    (Complex.I • block (1 : ℝ)) * (Complex.I • block (1 : ℝ)) =
      (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_two]

private theorem exp_smul_sq_neg_one (C : Matrix (Fin 2) (Fin 2) ℂ)
    (hC : C * C = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (z : ℝ) :
    NormedSpace.exp (((z : ℝ) : ℂ) • C) =
      ((Complex.cos z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.sin z : ℂ) • C) := by
  have hpow_even (k : ℕ) :
      (((z : ℝ) : ℂ) • C) ^ (2 * k) =
        ((-1 : ℂ) ^ k * ((z : ℝ) : ℂ) ^ (2 * k)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [smul_pow, pow_mul C 2 k, pow_two C, hC]
    simp only [smul_pow, one_pow, smul_smul]
    ring
  have hpow_odd (k : ℕ) :
      (((z : ℝ) : ℂ) • C) ^ (2 * k + 1) =
        ((-1 : ℂ) ^ k * ((z : ℝ) : ℂ) ^ (2 * k + 1)) • C := by
    rw [pow_succ, hpow_even, smul_mul_assoc, one_mul, smul_smul]
    congr 1
    ring
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine HasSum.tsum_eq (HasSum.even_add_odd ?_ ?_)
  · convert (Complex.hasSum_cos z).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ) using 1
    ext n : 1
    rw [hpow_even n]
    simp only [smul_smul, div_eq_mul_inv]
    ring
  · convert (Complex.hasSum_sin z).smul_const C using 1
    ext n : 1
    rw [hpow_odd n]
    simp only [smul_smul, div_eq_mul_inv]
    ring

private theorem witness_left :
    Qatlib.Foundations.PureStateMath.HamiltonianEvolution
      (block (tunneling 1 1 1)) (Real.pi / 1) =
      (Complex.cos ((Real.pi / 2 : ℝ) : ℂ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.sin ((Real.pi / 2 : ℝ) : ℂ) : ℂ) • (Complex.I • block (1 : ℝ)) := by
  rw [Qatlib.Foundations.PureStateMath.HamiltonianEvolution]
  have harg :
      (-Complex.I * ((Real.pi / 1 : ℝ) : ℂ)) • block (tunneling 1 1 1) =
        ((Real.pi / 2 : ℝ) : ℂ) • (Complex.I • block (1 : ℝ)) := by
    ext i j
    by_cases h : i = j
    · simp [tunneling, block, smul_eq_mul, h]
    · simp [tunneling, block, smul_eq_mul, h]
      ring
  rw [harg]
  exact exp_smul_sq_neg_one _ imaginary_block_sq (Real.pi / 2)

end DistSuzuki12.ErratumE002.Proof

/-- Confirmed erratum e002 (p. 3, matrix M): since V = −ℏ²/(2ma²) < 0, exp(−i(Δt/ℏ)[[0,V],[V,0]]) has off-diagonal +i sin((Δt/ℏ)|V|) rather than the printed −i sin((Δt/ℏ)|V|). -/
public theorem QatlibQuantumSimulation.DistSuzuki12.tunneling_matrix_sign_refutation : ¬ DistSuzuki12.ErratumE002.Candidate := by
  intro h
  have hw := h 1 1 1 Real.pi (by norm_num) (by norm_num) (by norm_num)
  have h01 :
      (Qatlib.Foundations.PureStateMath.HamiltonianEvolution
        (DistSuzuki12.ErratumE002.block (DistSuzuki12.ErratumE002.tunneling 1 1 1))
        (Real.pi / 1)) 0 1 =
      (DistSuzuki12.ErratumE002.printedMatrix
        ((Real.pi / 1 : ℝ) *
          |DistSuzuki12.ErratumE002.tunneling 1 1 1|)) 0 1 := by
    rw [hw]
  have hleft :
      (Qatlib.Foundations.PureStateMath.HamiltonianEvolution
        (DistSuzuki12.ErratumE002.block (DistSuzuki12.ErratumE002.tunneling 1 1 1))
        (Real.pi / 1)) 0 1 = Complex.I := by
    rw [DistSuzuki12.ErratumE002.Proof.witness_left]
    simp [DistSuzuki12.ErratumE002.block]
  have hangle : ((Real.pi / 1 : ℝ) *
      |DistSuzuki12.ErratumE002.tunneling 1 1 1|) = Real.pi / 2 := by
    norm_num [DistSuzuki12.ErratumE002.tunneling]
    ring
  have hright :
      (DistSuzuki12.ErratumE002.printedMatrix
        ((Real.pi / 1 : ℝ) *
          |DistSuzuki12.ErratumE002.tunneling 1 1 1|)) 0 1 = -Complex.I := by
    rw [hangle]
    simp [DistSuzuki12.ErratumE002.printedMatrix, Real.sin_pi_div_two]
  rw [hleft, hright] at h01
  have h2 : (2 : ℂ) * Complex.I = 0 := by
    linear_combination h01
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num))

end E002

section E003

@[expose] public section

namespace QatlibQuantumSimulation.Papers.DistSuzuki12.Errata.E003

open Qatlib.Concepts.TrotterFormula.LieStrang

/-- The printed `H1`, with off-diagonal `V` entries on adjacent sites indexed by `(0, 1)`,
`(2, 3)`, and so on. -/
def h1 (L : ℕ) (V : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j =>
    if (i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
      (i.val % 2 = 1 ∧ i.val = j.val + 1) then (V : ℂ) else 0

/-- The printed `H2`, with off-diagonal `V` entries on adjacent sites indexed by `(1, 2)`,
`(3, 4)`, and so on. -/
def h2 (L : ℕ) (V : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j =>
    if (i.val % 2 = 1 ∧ j.val = i.val + 1) ∨
      (i.val % 2 = 0 ∧ i.val = j.val + 1) then (V : ℂ) else 0

/-- The cross-matrix reading of the phrase "two block-diagonal commuting matrices" on
page 3: the two printed matrices commute for every site count and every real tunneling
element. -/
def Candidate : Prop :=
  ∀ (L : ℕ) (V : ℝ), pfComm (h1 L V) (h2 L V) = 0

end QatlibQuantumSimulation.Papers.DistSuzuki12.Errata.E003

end

open Qatlib.Concepts.TrotterFormula.LieStrang
open QatlibQuantumSimulation.Papers.DistSuzuki12.Errata.E003

/-- Confirmed erratum e003 (p. 3, H₁ and H₂): the adjacent-pair hopping matrices H₁ and H₂ do not commute with each other ([H₁, H₂]_{0,2} = V² ≠ 0 at L = 3, V = 1). -/
public theorem QatlibQuantumSimulation.DistSuzuki12.h1_h2_noncommutation_refutation : ¬ QatlibQuantumSimulation.Papers.DistSuzuki12.Errata.E003.Candidate := by
  intro h
  have h03 := h 3 1
  have h02 : (pfComm (h1 3 1) (h2 3 1)) 0 2 = 1 := by
    simp [pfComm, h1, h2, Matrix.mul_apply, Fin.sum_univ_three]
  rw [h03] at h02
  simp at h02

end E003
