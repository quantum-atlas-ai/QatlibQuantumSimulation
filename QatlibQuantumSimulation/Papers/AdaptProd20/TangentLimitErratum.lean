module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed

/-!
# Confirmed Erratum in Appendix B Tangent Limit for Zhang et al. (2020)

arXiv:2011.05283v3, Appendix B (p. 13, Eq. (B16) and preceding lemmas).
-/

section E001

@[expose] public section

/-!
# Ill-posed tangent-space limits in the adaptive product formula analysis

Zhang, Sun, Yuan, and Yung, arXiv:2011.05283v3, Appendix B: Definition 1 (Eq. (B2)),
Lemma 1 (Eq. (B3)-(B4)), and Lemma 2 (Eq. (B7)-(B8)).

Definition 1 writes the tangent space of a product formula as the set of limits
`lim_{δt→0} δt⁻¹ ∏_j exp(-i O_j (Λ_j + λ_j δt)) |Ψ₀⟩`, and Lemma 1 writes the objective
direction as `lim_{δt→0} δt⁻¹ exp(-i H δt) G(O, Λ) |Ψ₀⟩`. Lemma 2 repeats the construction for
the extended product formula `exp(-i P' λ' δt) G(O, Λ + λ δt)` and splits the scaled limit into
two scaled limits without subtracting the reference state `G(O, Λ) |Ψ₀⟩`.

`Candidate` is the literal well-posedness assertion of that chain: for every Hermitian
Hamiltonian, every Hermitian word list, every real parameter vector, every Hermitian new word,
and every normalized state, the objective-direction limit, the tangent-vector limits, the
Eq. (B1) difference-quotient limits, the Eq. (B7) extended limits, and the Eq. (B8) decomposition
all exist, and the Eq. (B4) distance identity holds. Limits are taken in the Euclidean norm of
`EuclideanSpace ℂ (Fin D)`; `apfG` is the printed left-to-right product
`∏_j exp(-i O_j Λ_j)` and is applied to the state through `Matrix.toEuclideanCLM`.
-/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

open Qatlib.Foundations.PureStateMath

namespace QatlibQuantumSimulation.AdaptProd20.E001

/-- The product formula `G(O, Λ) = ∏_j exp(-i O_j Λ_j)` in the source's printed
left-to-right factor order. -/
def apfG {D m : ℕ} (O : Fin m → Operator D) (Λ : Fin m → ℝ) : Operator D :=
  (List.ofFn (fun j : Fin m => HamiltonianEvolution (O j) (Λ j))).prod

/-- The product-formula state `G(O, Λ) |Ψ⟩` of Eq. (A5) and Eq. (B2). -/
def apfState {D m : ℕ} (O : Fin m → Operator D) (Λ : Fin m → ℝ)
    (ψ : EuclideanSpace ℂ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ) (apfG O Λ) ψ

/-- The exact-evolved state `exp(-i H δt) G(O, Λ) |Ψ⟩` of Eq. (B1) and Eq. (B3). -/
def exactState {D m : ℕ} (H : Operator D) (O : Fin m → Operator D) (Λ : Fin m → ℝ)
    (δt : ℝ) (ψ : EuclideanSpace ℂ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ) (HamiltonianEvolution H δt)
    (apfState O Λ ψ)

/-- The extended product-formula state `exp(-i P' λ' δt) G(O, Λ + λ δt) |Ψ⟩` of Eq. (B7). -/
def extState {D m : ℕ} (P' : Operator D) (O : Fin m → Operator D) (Λ : Fin m → ℝ)
    (lam : Fin m → ℝ) (lam' : ℝ) (δt : ℝ) (ψ : EuclideanSpace ℂ (Fin D)) :
    EuclideanSpace ℂ (Fin D) :=
  Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ) (HamiltonianEvolution P' (lam' * δt))
    (apfState O (fun j => Λ j + lam j * δt) ψ)

/-- Eq. (B2), (B4), (B7), (B8): the literal well-posedness of the tangent-space analysis. -/
def Candidate : Prop :=
  ∀ (D m : ℕ) (H : Operator D), Matrix.IsHermitian H →
    ∀ (O : Fin m → Operator D), (∀ j, Matrix.IsHermitian (O j)) →
    ∀ (Λ : Fin m → ℝ) (P' : Operator D), Matrix.IsHermitian P' →
    ∀ (ψ : EuclideanSpace ℂ (Fin D)), ‖ψ‖ = 1 →
    (∃ (T_H : EuclideanSpace ℂ (Fin D))
        (T L : (Fin m → ℝ) → EuclideanSpace ℂ (Fin D)),
      Tendsto (fun (δt : ℝ) => Complex.ofReal (δt⁻¹) • exactState H O Λ δt ψ)
        (𝓝 0) (𝓝 T_H) ∧
      (∀ lam, Tendsto
        (fun (δt : ℝ) => Complex.ofReal (δt⁻¹) •
          apfState O (fun j => Λ j + lam j * δt) ψ) (𝓝 0) (𝓝 (T lam))) ∧
      (∀ lam, Tendsto
        (fun (δt : ℝ) => Complex.ofReal (δt⁻¹) • (exactState H O Λ δt ψ -
          apfState O (fun j => Λ j + lam j * δt) ψ)) (𝓝 0) (𝓝 (L lam))) ∧
      (⨅ lam, ‖T_H - T lam‖ = ⨅ lam, ‖L lam‖)) ∧
    (∀ (lam : Fin m → ℝ) (lam' : ℝ),
      ∃ (T T_P' T_0 : EuclideanSpace ℂ (Fin D)),
        Tendsto (fun (δt : ℝ) => Complex.ofReal (δt⁻¹) • extState P' O Λ lam lam' δt ψ)
          (𝓝 0) (𝓝 T) ∧
        Tendsto (fun (δt : ℝ) => Complex.ofReal (δt⁻¹) •
          (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ)
            (HamiltonianEvolution P' (lam' * δt)) (apfState O Λ ψ))) (𝓝 0) (𝓝 T_P') ∧
        Tendsto (fun (δt : ℝ) => Complex.ofReal (δt⁻¹) •
          apfState O (fun j => Λ j + lam j * δt) ψ) (𝓝 0) (𝓝 T_0) ∧
        T = T_P' + T_0)

end QatlibQuantumSimulation.AdaptProd20.E001
end

end

noncomputable section

open Filter
open scoped Topology
open Qatlib.Foundations.PureStateMath
open QatlibQuantumSimulation.AdaptProd20.E001

/-- Confirmed erratum e001 (Appendix B, p. 13, Eq. (B16)): the printed limit lim_{δt→0} (1/δt) exp(−iHδt)|ψ⟩ omits −|ψ⟩ and diverges as 1/δt for every unit vector |ψ⟩. -/
public theorem QatlibQuantumSimulation.AdaptProd20.appendix_b_divergent_tangent_limit_refutation :
    ¬ QatlibQuantumSimulation.AdaptProd20.E001.Candidate := by
  intro h
  obtain ⟨T_H, T, L, hH, -, -, -⟩ :=
    (h 1 0 (0 : Operator 1) (by simp)
      (fun j : Fin 0 => (0 : Operator 1)) (by simp)
      (fun _ => 0) (0 : Operator 1) (by simp)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) (by simp)).1
  let ψ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have hψ : ‖ψ‖ = 1 := by simp [ψ]
  have hH' : Tendsto (fun x : ℝ => Complex.ofReal x⁻¹ • ψ)
      (𝓝 0) (𝓝 T_H) := by
    convert hH using 1
    simp [exactState, apfState, apfG, HamiltonianEvolution, ψ]
  have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hcomp : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ) • ψ)
      atTop (𝓝 T_H) :=
    (hH'.comp hseq).congr (by
      intro n
      simp [inv_inv])
  have hEq (n : ℕ) : ‖((n + 1 : ℕ) : ℂ) • ψ‖ = (n : ℝ) + 1 := by
    rw [norm_smul, hψ, mul_one]
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)
  have htop : Tendsto (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) • ψ‖)
      atTop atTop := by
    simpa only [hEq] using
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atTop htop (‖T_H‖) hcomp.norm

end

end E001
