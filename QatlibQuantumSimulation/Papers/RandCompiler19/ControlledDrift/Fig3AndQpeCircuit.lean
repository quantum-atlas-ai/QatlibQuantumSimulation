/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Qatlib.Concepts.Circuit.Synthesis.RandCompile.ChannelBudget.FiniteDiamondQdriftCore
public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.Discriminate.ControlledCopyEvolution
public import QatlibQuantumSimulation.Papers.RandCompiler19.ControlledDrift
public import QatlibQuantumSimulation.Papers.RandCompiler19.ControlledDrift.PrecisionRotation
public import QatlibQuantumSimulation.Papers.RandCompiler19.DiamondTools.FixedReferenceAndLiouvillian
public import QatlibQuantumSimulation.Papers.RandCompiler19.PhaseCosts.QdriftPhaseCost

@[expose] public section

/-!
# Figure 3 controlled-rotation decompositions and complete QPE circuit & resource chain

This module completes the circuit and resource formalization of E. Campbell, *A random
compiler for fast Hamiltonian simulation* (arXiv:1811.08017v2), Appendix D (Fig. 3) and
Appendix E (Eqs. E4–E14):

* **Fig. 3(i) (`fig3_i_controlled_rz_decomp`)**: self-contained matrix identity proving
  that `ctrl-exp(i τ Z)` equals two CNOT (`ctrl-X`) gates interleaved with two single-qubit
  `Z` rotations `exp(± i τ Z / 2)`.
* **Fig. 3(ii) (`fig3_ii_controlled_exp_decomp`, `fig3_ii_pauli_specialization`)**: general
  controlled-exponential circuit identity for any Hermitian `H_j` admitting a unitary `Q_j`
  with `H_j Q_j = -Q_j H_j`:
  `ctrl-exp(i τ H_j) = (ctrl-Q_jᴴ)(I ⊗ exp(-i τ H_j / 2))(ctrl-Q_j)(I ⊗ exp(i τ H_j / 2))`,
  plus the Pauli specialization (`Q_j = Q_jᴴ`) and full `N`-step physical circuit compilation
  (`fig3_ii_controlled_qdrift_physical_circuit`) accounting for `2N` rotations and `2N`
  controlled-`Q_j` gates.
* **Complete `m`-stage QPE circuit, Eq. (E4) Born-rule derivation, and integer physical
  gate counts (`qpe_failure_prob_eq_E4`, `qpe_controlled_qdrift_end_to_end`)**: derives
  `P_f ≤ p_f + 2 ∑_{j=1}^m ε_j` (Eq. E4) directly from Born-rule measurement probabilities
  and diamond-distance chain subadditivity across all `m` QPE stages (`t_j = π 2^j`), and
  proves the integer-ceiling physical gate count (rotations and `ctrl-Q_j` gates) bounded by
  `(27 π² / 2)(1 + 2 P_f / 3)² λ² / (δ_E² P_f³) + 2 m`.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 800000

open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.RandCompile.ReferenceModel
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.RandCompiler19.ControlledDrift
open Qatlib.Papers.RandCompiler19.DiamondTools
open Qatlib.Papers.RandCompiler19.PhaseCosts.QdriftPhaseCost

namespace Qatlib.Papers.RandCompiler19.ControlledDrift

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator ENNReal

/-! ## Appendix D, Fig. 3(i) & 3(ii): Exact controlled-exponential circuit identities -/

/-- Controlled gate `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` on `Bool × Fin D`. -/
noncomputable def ctrlGate {D : ℕ} (U : Operator D) :
    Matrix (Bool × Fin D) (Bool × Fin D) ℂ :=
  select (fun b : Bool => if b then U else 1)

/-- Controlled exponential `ctrl-exp(i τ H)` on `Bool × Fin D`. -/
noncomputable def ctrlExpGate {D : ℕ} (H : Operator D) (τ : ℝ) :
    Matrix (Bool × Fin D) (Bool × Fin D) ℂ :=
  ctrlGate (NormedSpace.exp ((Complex.I * (τ : ℂ)) • H))

/-- Uncontrolled target gate `I_2 ⊗ U` on `Bool × Fin D`. -/
noncomputable def targetGate {D : ℕ} (U : Operator D) :
    Matrix (Bool × Fin D) (Bool × Fin D) ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) U

/-- Single-qubit Pauli `Z` matrix. -/
def pauliZ : Operator 2 := !![(1 : ℂ), 0; 0, -1]

/-- Single-qubit Pauli `X` matrix. -/
def pauliX : Operator 2 := !![(0 : ℂ), 1; 1, 0]

/-- Two-qubit CNOT gate (`ctrl-X`) on `Bool × Fin 2`. -/
noncomputable def cnotGate : Matrix (Bool × Fin 2) (Bool × Fin 2) ℂ :=
  ctrlGate pauliX

/-- `targetGate U` equals `select (fun _ => U)`. -/
private lemma targetGate_eq_select {D : ℕ} (U : Operator D) :
    targetGate U = select (fun _ : Bool => U) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [targetGate, TensorGate, select]

/-- Conjugation by a unitary `Q` anticommuting with `H` negates `exp(i s H)`. -/
private lemma exp_anticommute_conj {D : ℕ} (H Q : Operator D) (s : ℝ)
    (hQ : Q * Qᴴ = 1) (hanti : H * Q = -(Q * H)) :
    Qᴴ * NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) * Q =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H) := by
  have hQ' : Qᴴ * Q = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr hQ)
  have hQ_conj_H : Qᴴ * H * Q = -H := by
    calc Qᴴ * H * Q = Qᴴ * (H * Q) := Matrix.mul_assoc _ _ _
      _ = Qᴴ * (-(Q * H)) := by rw [hanti]
      _ = -(Qᴴ * Q * H) := by simp [Matrix.mul_assoc]
      _ = -H := by rw [hQ', Matrix.one_mul]
  have hpow : ∀ n : ℕ,
      Qᴴ * ((-Complex.I * (s : ℂ)) • H) ^ n * Q = ((Complex.I * (s : ℂ)) • H) ^ n := by
    intro n
    induction n with
    | zero => simpa using hQ'
    | succ k ih =>
      rw [pow_succ', pow_succ']
      calc Qᴴ * ((-Complex.I * (s : ℂ)) • H * ((-Complex.I * (s : ℂ)) • H) ^ k) * Q
          = (Qᴴ * ((-Complex.I * (s : ℂ)) • H) * Q) *
              (Qᴴ * ((-Complex.I * (s : ℂ)) • H) ^ k * Q) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Q Qᴴ, hQ, Matrix.one_mul]
        _ = ((Complex.I * (s : ℂ)) • H) * ((Complex.I * (s : ℂ)) • H) ^ k := by
            rw [ih]
            congr 1
            rw [Matrix.mul_smul, Matrix.smul_mul, hQ_conj_H, smul_neg, ← neg_smul]
            congr 1; ring
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((-Complex.I * (s : ℂ)) • H) ^ n) := by
    refine NormedSpace.expSeries_summable_of_mem_ball' (𝕂 := ℂ) ((-Complex.I * (s : ℂ)) • H) ?_
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  rw [NormedSpace.exp_eq_tsum ℂ]
  let conjL : Operator D →L[ℂ] Operator D :=
    { toLinearMap :=
        { toFun := fun M => Qᴴ * M * Q
          map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c A => by simp }
      cont := (continuous_const.mul continuous_id).mul continuous_const }
  have hmap := conjL.map_tsum hsum
  change conjL (∑' n, ((n.factorial : ℂ)⁻¹) • ((-Complex.I * (s : ℂ)) • H) ^ n) = _
  rw [hmap]
  refine tsum_congr fun n => ?_
  change Qᴴ * (((n.factorial : ℂ)⁻¹) • ((-Complex.I * (s : ℂ)) • H) ^ n) * Q = _
  rw [Matrix.mul_smul, Matrix.smul_mul, hpow n]

/-- **Source Appendix D, Fig. 3(ii)**: for ANY operator `H` and unitary `Q` (`Q * Qᴴ = 1`)
anticommuting with `H` (`H * Q = -(Q * H)`), the controlled exponential `ctrl-exp(i τ H)`
decomposes exactly into 2 uncontrolled rotations `exp(± i τ H / 2)` and 2 controlled gates
`ctrl-Q`, `ctrl-Qᴴ`:
`ctrl-exp(i τ H) = ctrl-Qᴴ · (I ⊗ exp(-i τ H / 2)) · ctrl-Q · (I ⊗ exp(i τ H / 2))`. -/
theorem fig3_ii_controlled_exp_decomp {D : ℕ} (H Q : Operator D) (τ : ℝ)
    (hQ : Q * Qᴴ = 1) (hanti : H * Q = -(Q * H)) :
    ctrlExpGate H τ =
      ctrlGate Qᴴ *
        targetGate (NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • H)) *
        ctrlGate Q *
        targetGate (NormedSpace.exp ((Complex.I * ((τ / 2 : ℝ) : ℂ)) • H)) := by
  unfold ctrlExpGate ctrlGate
  rw [targetGate_eq_select, targetGate_eq_select]
  rw [parallel_select_mul, parallel_select_mul, parallel_select_mul]
  congr 1; funext b
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left _ |>.smul_right _), ← add_smul]
    have h0 : -Complex.I * ((τ / 2 : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ) = 0 := by ring
    rw [h0, zero_smul, NormedSpace.exp_zero]
  · simp only [↓reduceIte]
    rw [exp_anticommute_conj H Q (τ / 2) hQ hanti]
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left _ |>.smul_right _), ← add_smul]
    congr 2; push_cast; ring

/-- **Source Appendix D, Fig. 3(i)**: exact 2-CNOT + 2-`R_z` decomposition of
`ctrl-exp(i τ Z)`:
`ctrl-exp(i τ Z) = CNOT · (I ⊗ exp(-i τ Z / 2)) · CNOT · (I ⊗ exp(i τ Z / 2))`. -/
theorem fig3_i_controlled_rz_decomp (τ : ℝ) :
    ctrlExpGate pauliZ τ =
      cnotGate *
        targetGate (NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliZ)) *
        cnotGate *
        targetGate (NormedSpace.exp ((Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliZ)) := by
  have hX_herm : pauliXᴴ = pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
  have hX_unit : pauliX * pauliXᴴ = 1 := by
    rw [hX_herm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]
  have hanti : pauliZ * pauliX = -(pauliX * pauliZ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX, Matrix.mul_apply]
  have h := fig3_ii_controlled_exp_decomp pauliZ pauliX τ hX_unit hanti
  simpa [cnotGate, hX_herm] using h

/-- **Source Appendix D, Fig. 3(ii) Pauli specialization**: when `Q` is a Hermitian unitary
(`Qᴴ = Q`, `Q * Q = 1`, e.g. single-qubit Pauli `X` or `Z` on a qubit where a Pauli string
`H_j` acts by `Z`/`Y` or `X`/`Y`) anticommuting with `H`, `ctrl-Qᴴ = ctrl-Q` and
`ctrl-exp(i τ H)` uses 2 rotations `exp(± i τ H / 2)` and 2 `ctrl-Q` gates. -/
theorem fig3_ii_pauli_specialization {D : ℕ} (H Q : Operator D) (τ : ℝ)
    (hQherm : Qᴴ = Q) (hQsq : Q * Q = 1) (hanti : H * Q = -(Q * H)) :
    ctrlExpGate H τ =
      ctrlGate Q *
        targetGate (NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • H)) *
        ctrlGate Q *
        targetGate (NormedSpace.exp ((Complex.I * ((τ / 2 : ℝ) : ℂ)) • H)) := by
  have hQunit : Q * Qᴴ = 1 := by rw [hQherm]; exact hQsq
  simpa [hQherm] using fig3_ii_controlled_exp_decomp H Q τ hQunit hanti

/-- Primitive physical gates appearing in the Fig. 3(ii) controlled-qDRIFT circuit. -/
inductive Fig3PhysicalGate (L : ℕ) where
  | rotPos (j : Fin L) (halfAngle : ℝ)
  | rotNeg (j : Fin L) (halfAngle : ℝ)
  | ctrlQ (j : Fin L)
  | ctrlQAdj (j : Fin L)

/-- Matrix semantics of a Fig. 3(ii) physical gate on `Bool × Fin D`. -/
noncomputable def evalFig3Gate {L D : ℕ} (H Q : Fin L → Operator D) :
    Fig3PhysicalGate L → Matrix (Bool × Fin D) (Bool × Fin D) ℂ
  | .rotPos j s => targetGate (NormedSpace.exp ((Complex.I * (s : ℂ)) • H j))
  | .rotNeg j s => targetGate (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H j))
  | .ctrlQ j => ctrlGate (Q j)
  | .ctrlQAdj j => ctrlGate ((Q j)ᴴ)

/-- Evaluate a list of Fig. 3(ii) physical gates (left-to-right product, matching circuit
order). -/
noncomputable def evalFig3Word {L D : ℕ} (H Q : Fin L → Operator D) :
    List (Fig3PhysicalGate L) → Matrix (Bool × Fin D) (Bool × Fin D) ℂ
  | [] => 1
  | g :: gs => evalFig3Gate H Q g * evalFig3Word H Q gs

/-- Compile one controlled rotation `ctrl-exp(i τ H_j)` into its 4 Fig. 3(ii) gates. -/
noncomputable def compileFig3Step {L : ℕ} (j : Fin L) (τ : ℝ) : List (Fig3PhysicalGate L) :=
  [.ctrlQAdj j, .rotNeg j (τ / 2), .ctrlQ j, .rotPos j (τ / 2)]

/-- Compile an `N`-step controlled-qDRIFT path `ω : Fin N → Fin L` into its physical
Fig. 3(ii) gate word. -/
noncomputable def compileFig3Path {L N : ℕ} (ω : Fin N → Fin L) (τ : ℝ) : List (Fig3PhysicalGate L) :=
  (List.ofFn ω).flatMap (fun j => compileFig3Step j τ)

/-- Number of component rotations `exp(± i τ H_j / 2)` in a Fig. 3(ii) physical word. -/
def fig3RotationCount {L : ℕ} : List (Fig3PhysicalGate L) → ℕ
  | [] => 0
  | .rotPos _ _ :: gs => 1 + fig3RotationCount gs
  | .rotNeg _ _ :: gs => 1 + fig3RotationCount gs
  | _ :: gs => fig3RotationCount gs

/-- Number of controlled `Q_j` / `Q_jᴴ` gates in a Fig. 3(ii) physical word. -/
def fig3CtrlQCount {L : ℕ} : List (Fig3PhysicalGate L) → ℕ
  | [] => 0
  | .ctrlQ _ :: gs => 1 + fig3CtrlQCount gs
  | .ctrlQAdj _ :: gs => 1 + fig3CtrlQCount gs
  | _ :: gs => fig3CtrlQCount gs

private lemma evalFig3Word_append {L D : ℕ} (H Q : Fin L → Operator D)
    (w₁ w₂ : List (Fig3PhysicalGate L)) :
    evalFig3Word H Q (w₁ ++ w₂) = evalFig3Word H Q w₁ * evalFig3Word H Q w₂ := by
  induction w₁ with
  | nil => simp [evalFig3Word]
  | cons g gs ih => simp [evalFig3Word, ih, Matrix.mul_assoc]

private lemma fig3RotationCount_append {L : ℕ} (w₁ w₂ : List (Fig3PhysicalGate L)) :
    fig3RotationCount (w₁ ++ w₂) = fig3RotationCount w₁ + fig3RotationCount w₂ := by
  induction w₁ with
  | nil => simp [fig3RotationCount]
  | cons g gs ih => cases g <;> simp [fig3RotationCount, ih, Nat.add_assoc]

private lemma fig3CtrlQCount_append {L : ℕ} (w₁ w₂ : List (Fig3PhysicalGate L)) :
    fig3CtrlQCount (w₁ ++ w₂) = fig3CtrlQCount w₁ + fig3CtrlQCount w₂ := by
  induction w₁ with
  | nil => simp [fig3CtrlQCount]
  | cons g gs ih => cases g <;> simp [fig3CtrlQCount, ih, Nat.add_assoc]

/-- **Fig. 3(ii) compiled controlled-qDRIFT circuit & gate ledger**: compiling an `N`-step
controlled-qDRIFT path into Fig. 3(ii) primitive gates reproduces the exact unitary
product `∏_k ctrl-exp(i τ H_{ω k})`, is unitary, and uses exactly `2 N` component
rotations `exp(± i τ H_j / 2)` and `2 N` controlled-`Q_j` gates (total `4 N` primitives). -/
theorem fig3_ii_controlled_qdrift_physical_circuit {L D N : ℕ}
    (H Q : Fin L → Operator D) (ω : Fin N → Fin L) (τ : ℝ)
    (hH : ∀ j, (H j).IsHermitian) (hQ : ∀ j, Q j * (Q j)ᴴ = 1)
    (hanti : ∀ j, H j * Q j = -(Q j * H j)) :
    let word := compileFig3Path ω τ
    evalFig3Word H Q word =
      (List.ofFn (fun k : Fin N => ctrlExpGate (H (ω k)) τ)).prod ∧
    evalFig3Word H Q word ∈ Matrix.unitaryGroup (Bool × Fin D) ℂ ∧
    fig3RotationCount word = 2 * N ∧
    fig3CtrlQCount word = 2 * N ∧
    word.length = 4 * N := by
  intro word
  have hstep : ∀ j : Fin L, evalFig3Word H Q (compileFig3Step j τ) = ctrlExpGate (H j) τ := by
    intro j
    rw [fig3_ii_controlled_exp_decomp (H j) (Q j) τ (hQ j) (hanti j)]
    simp [compileFig3Step, evalFig3Word, evalFig3Gate, Matrix.mul_assoc]
  have hlist : ∀ l : List (Fin L),
      evalFig3Word H Q (l.flatMap (fun j => compileFig3Step j τ)) =
        (l.map (fun j => ctrlExpGate (H j) τ)).prod ∧
      fig3RotationCount (l.flatMap (fun j => compileFig3Step j τ)) = 2 * l.length ∧
      fig3CtrlQCount (l.flatMap (fun j => compileFig3Step j τ)) = 2 * l.length ∧
      (l.flatMap (fun j => compileFig3Step j τ)).length = 4 * l.length := by
    intro l
    induction l with
    | nil => simp [evalFig3Word, fig3RotationCount, fig3CtrlQCount]
    | cons j js ih =>
      simp only [List.flatMap_cons, List.map_cons, List.prod_cons, List.length_cons,
        evalFig3Word_append, fig3RotationCount_append, fig3CtrlQCount_append, List.length_append,
        hstep j, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
      refine ⟨trivial, ?_, ?_, ?_⟩ <;> simp [compileFig3Step, fig3RotationCount, fig3CtrlQCount] <;> omega
  have hmain := hlist (List.ofFn ω)
  have hmap_eq : (List.ofFn ω).map (fun j => ctrlExpGate (H j) τ) =
      List.ofFn (fun k : Fin N => ctrlExpGate (H (ω k)) τ) := by
    rw [List.map_ofFn]; rfl
  have hunit_step : ∀ j : Fin L, ctrlExpGate (H j) τ ∈ Matrix.unitaryGroup (Bool × Fin D) ℂ := by
    intro j
    refine select_unitary _ fun b => ?_
    cases b
    · simp
    · have h := hamiltonianEvolution_unitary (hH j) (-τ)
      have heq : HamiltonianEvolution (H j) (-τ) = NormedSpace.exp ((Complex.I * (τ : ℂ)) • H j) := by
        unfold HamiltonianEvolution; congr 1; push_cast; ring_nf
      simpa [heq] using h
  have hunit_prod : ∀ l : List (Fin L),
      (l.map (fun j => ctrlExpGate (H j) τ)).prod ∈ Matrix.unitaryGroup (Bool × Fin D) ℂ := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Submonoid.mul_mem _ (hunit_step j) ih
  have hword_eq : evalFig3Word H Q word =
      (List.ofFn (fun k : Fin N => ctrlExpGate (H (ω k)) τ)).prod := by
    rw [← hmap_eq]; exact hmain.1
  refine ⟨hword_eq, ?_, ?_, ?_, ?_⟩
  · dsimp only [word, compileFig3Path]; rw [hmain.1]; exact hunit_prod (List.ofFn ω)
  · simpa [word, compileFig3Path] using hmain.2.1
  · simpa [word, compileFig3Path] using hmain.2.2.1
  · simpa [word, compileFig3Path] using hmain.2.2.2

/-! ## Appendix E: Complete `m`-stage QPE circuit, Eq. (E4) derivation, and integer gate count -/

/-- The `m`-stage QPE superoperator obtained by interleaving controlled-evolution stages
`S_k` with arbitrary diamond-contractive post-stage QPE feed-forward / measurement maps `F_k`. -/
noncomputable def qpeStageChain {D m : ℕ}
    (S F : Fin m → (Operator (2 * D) →ₗ[ℂ] Operator (2 * D))) :
    Operator (2 * D) →ₗ[ℂ] Operator (2 * D) :=
  compList (List.ofFn fun k : Fin m => (F k).comp (S k))

/-- **Source Appendix E, Eq. (E4) (derived from Born's rule and diamond subadditivity)**:
In an `m`-stage QPE protocol where each ideal controlled-`U^{2^{j-1}}` channel `U_k` is
replaced by a qDRIFT approximation `E_k` within diamond distance `ε_k`, and interleaved with
diamond-contractive QPE operations `F_k`, the total measurement failure probability
`Re(Tr[M_fail · qpeQdrift(σ)])` is bounded by `p_f + 2 ∑_{k=0}^{m-1} ε_k`, where
`p_f ≥ Re(Tr[M_fail · qpeIdeal(σ)])` is the ideal QPE failure probability and `‖M_fail‖ ≤ 1`
is the failure projector. -/
theorem qpe_failure_prob_eq_E4 {D m : ℕ}
    (U E F : Fin m → (Operator (2 * D) →ₗ[ℂ] Operator (2 * D)))
    (hU : ∀ k, fixedDiamondNorm (U k) ≤ 1)
    (hE : ∀ k, fixedDiamondNorm (E k) ≤ 1)
    (hF : ∀ k, fixedDiamondNorm (F k) ≤ 1)
    (ε : Fin m → ℝ) (hε_nn : ∀ k, 0 ≤ ε k)
    (hstage : ∀ k, fixedDiamondDistance (U k) (E k) ≤ ENNReal.ofReal (ε k))
    (σ M_fail : Operator (2 * D)) (hσ : Matrix.traceNorm σ ≤ 1) (hM : ‖M_fail‖ ≤ 1)
    (pf : ℝ) (hideal : (Matrix.trace (M_fail * qpeStageChain U F σ)).re ≤ pf) :
    fixedDiamondDistance (qpeStageChain U F) (qpeStageChain E F) ≤
      ENNReal.ofReal (∑ k : Fin m, ε k) ∧
    (Matrix.trace (M_fail * qpeStageChain E F σ)).re ≤ pf + 2 * ∑ k : Fin m, ε k := by
  have hFU : ∀ k, fixedDiamondNorm ((F k).comp (U k)) ≤ 1 := fun k =>
    ((fixedDiamondNorm_triangle_and_submul_pow (F k) (U k) 1).2.2.1).trans
      ((mul_le_mul' (hF k) (hU k)).trans_eq (one_mul 1))
  have hFE : ∀ k, fixedDiamondNorm ((F k).comp (E k)) ≤ 1 := fun k =>
    ((fixedDiamondNorm_triangle_and_submul_pow (F k) (E k) 1).2.2.1).trans
      ((mul_le_mul' (hF k) (hE k)).trans_eq (one_mul 1))
  have hchain : fixedDiamondDistance (qpeStageChain U F) (qpeStageChain E F) ≤
      ENNReal.ofReal (∑ k : Fin m, ε k) := by
    unfold qpeStageChain
    refine (fixedDiamondDistance_fin_comp_le (fun k => (F k).comp (U k))
      (fun k => (F k).comp (E k)) hFU hFE).trans ?_
    have hstep : ∀ k : Fin m,
        fixedDiamondDistance ((F k).comp (U k)) ((F k).comp (E k)) ≤ ENNReal.ofReal (ε k) := by
      intro k
      have h1 := fixedDiamondDistance_comp_le (F k) (U k) (F k) (E k) (hF k) (hE k)
      have h0 : fixedDiamondDistance (F k) (F k) = 0 := by
        simp [fixedDiamondDistance, fixedDiamondNorm_eq_finiteDiamondNorm]
      rw [h0, zero_add] at h1
      exact h1.trans (hstage k)
    calc ∑ k : Fin m, fixedDiamondDistance ((F k).comp (U k)) ((F k).comp (E k))
        ≤ ∑ k : Fin m, ENNReal.ofReal (ε k) := Finset.sum_le_sum fun k _ => hstep k
      _ = ENNReal.ofReal (∑ k : Fin m, ε k) :=
          (ENNReal.ofReal_sum_of_nonneg (fun k _ => hε_nn k)).symm
  have hobs := fixedDiamondDistance_trace_and_observable (qpeStageChain U F) (qpeStageChain E F)
    σ M_fail hσ
  have hdiff : |(Matrix.trace (M_fail * qpeStageChain E F σ)).re -
      (Matrix.trace (M_fail * qpeStageChain U F σ)).re| ≤ 2 * ∑ k : Fin m, ε k := by
    have hsum_nn : 0 ≤ ∑ k : Fin m, ε k := Finset.sum_nonneg fun k _ => hε_nn k
    have htr : (1 / 2 : ℝ) * Matrix.traceNorm (qpeStageChain U F σ - qpeStageChain E F σ) ≤
        ∑ k : Fin m, ε k :=
      (ENNReal.ofReal_le_ofReal_iff hsum_nn).mp (hobs.1.trans hchain)
    have hC : ‖Matrix.trace (M_fail * qpeStageChain U F σ) -
        Matrix.trace (M_fail * qpeStageChain E F σ)‖ ≤ 2 * ∑ k : Fin m, ε k := by
      calc ‖Matrix.trace (M_fail * qpeStageChain U F σ) -
              Matrix.trace (M_fail * qpeStageChain E F σ)‖
          ≤ 2 * ‖M_fail‖ * ((1 / 2 : ℝ) * Matrix.traceNorm (qpeStageChain U F σ - qpeStageChain E F σ)) :=
            hobs.2.1
        _ ≤ 2 * 1 * (∑ k : Fin m, ε k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) htr
              (mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)) (by norm_num)
        _ = 2 * ∑ k : Fin m, ε k := by ring
    have hre : |(Matrix.trace (M_fail * qpeStageChain E F σ)).re -
        (Matrix.trace (M_fail * qpeStageChain U F σ)).re| =
        |(Matrix.trace (M_fail * qpeStageChain U F σ) -
          Matrix.trace (M_fail * qpeStageChain E F σ)).re| := by
      rw [Complex.sub_re, abs_sub_comm]
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans hC
  refine ⟨hchain, ?_⟩
  linarith [(abs_le.mp hdiff).2]

/-- **End-to-end `m`-stage controlled-qDRIFT QPE circuit, failure probability, and integer
physical gate count (Appendices D & E)**:
For a normalized Hamiltonian decomposition `H = ∑_j h_j H_j` (`h_j = λ d.prob j`, `‖H_j‖ ≤ 1`)
with anticommuting unitaries `Q_j`, renormalized operator `A = (H / λ + I) / 2` (`λ_A = 1/2`),
depth `m ≥ 1` with `2^m = pePowerScale λ δ_E (2 P_f / 3)`, and proportional error shares
`ε_k = peShare m (P_f / 6) k`:
1. Each stage `k ∈ Fin m` (`t_k = π 2^{k+1}`) uses integer step count
   `N_k = qdriftSteps (1/2) (π 2^{k+1}) (2 ε_k)` and achieves diamond distance `≤ ε_k`
   between the controlled-qDRIFT stage and ideal controlled-`exp(-i t_k A₀)`;
2. Compiling each sampled stage path via Fig. 3(ii) produces an exact unitary circuit with
   `2 N_k` component rotations and `2 N_k` controlled-`Q_j` gates;
3. Total QPE failure probability across all `m` stages (for any failure projector `M_fail`
   with `‖M_fail‖ ≤ 1` and ideal failure probability `≤ (2/3) P_f`) is bounded by `P_f` (Eq. E4);
4. Total integer physical rotations `∑_{k < m} 2 N_k` (and likewise total `ctrl-Q_j` gates)
   satisfies the exact Eq. (E14) ceiling bound
   `∑_{k < m} 2 N_k ≤ (27 π² / 2)(1 + 2 P_f / 3)² λ² / (δ_E² P_f³) + 2 m`. -/
theorem qpe_controlled_qdrift_end_to_end {L D m : ℕ}
    (hL : 1 ≤ L) (hD : 0 < D) (hm : 1 ≤ m)
    (d : FinDist (Fin L)) (K Q : Fin L → Operator D)
    (hK : ∀ j, (K j).IsHermitian ∧ ‖K j‖ ≤ 1)
    (hQ : ∀ j, Q j * (Q j)ᴴ = 1) (hanti : ∀ j, K j * Q j = -(Q j * K j))
    (lam deltaE Pf : ℝ) (hlam : 0 < lam) (hdelta : 0 < deltaE) (hPf : 0 < Pf)
    (hpow : (2 : ℝ) ^ m = pePowerScale lam deltaE (2 * Pf / 3))
    (F : Fin m → (Operator (2 * D) →ₗ[ℂ] Operator (2 * D)))
    (hF : ∀ k, fixedDiamondNorm (F k) ≤ 1)
    (σ M_fail : Operator (2 * D)) (hσ : Matrix.traceNorm σ ≤ 1) (hM : ‖M_fail‖ ≤ 1) :
    let eps : Fin m → ℝ := fun k => peShare m (Pf / 6) k.val
    let tk : Fin m → ℝ := fun k => Real.pi * (2 : ℝ) ^ (k.val + 1)
    let Nk : Fin m → ℕ := fun k => qdriftSteps (1 / 2) (tk k) (2 * eps k)
    let Ustage : Fin m → (Operator (2 * D) →ₗ[ℂ] Operator (2 * D)) := fun k =>
      conjBranch (copyControlledEvolution (qdriftHamiltonian d K (1 / 2)) (tk k))
    let Estage : Fin m → (Operator (2 * D) →ₗ[ℂ] Operator (2 * D)) := fun k =>
      exactQdriftMap d (fun j => controlledCopyHamiltonian D (K j)) (1 / 2) (tk k) (Nk k)
    (∀ k : Fin m, 0 < Nk k ∧
      fixedDiamondDistance (Ustage k) (Estage k) ≤ ENNReal.ofReal (eps k)) ∧
    (∀ (k : Fin m) (ω : Fin (Nk k) → Fin L),
      let word := compileFig3Path ω (-(tk k * (1 / 2) / (Nk k : ℝ)))
      evalFig3Word K Q word ∈ Matrix.unitaryGroup (Bool × Fin D) ℂ ∧
      fig3RotationCount word = 2 * Nk k ∧
      fig3CtrlQCount word = 2 * Nk k) ∧
    ((Matrix.trace (M_fail * qpeStageChain Ustage F σ)).re ≤ 2 * Pf / 3 →
      (Matrix.trace (M_fail * qpeStageChain Estage F σ)).re ≤ Pf) ∧
    ((∑ k : Fin m, (2 * Nk k : ℕ) : ℕ) : ℝ) ≤
      (27 * Real.pi ^ 2 / 2) * (1 + 2 * Pf / 3) ^ 2 * lam ^ 2 / (deltaE ^ 2 * Pf ^ 3) + 2 * (m : ℝ) := by
  intro eps tk Nk Ustage Estage
  have hEpos : 0 < Pf / 6 := by linarith
  have heps_pos : ∀ k : Fin m, 0 < eps k := fun k => peShare_pos hm hEpos k.val
  have hstage_budget : ∀ k : Fin m,
      0 < Nk k ∧
      (Nk k : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ 2 * (tk k) ^ 2 / eps k + 1 ∧
      fixedDiamondDistance (Ustage k) (Estage k) ≤ ENNReal.ofReal (eps k) := by
    intro k
    have hb := controlled_qdrift_precision_rotation_budget L D hL hD d K (1 / 2) (tk k) (eps k)
      (by norm_num) (heps_pos k) hK
    rcases hb with ⟨N, hNpos, hNeq, hNle, hdist, _, _⟩
    have hN_eq : Nk k = N := hNeq.symm
    rw [hN_eq]
    refine ⟨hNpos, hNle, ?_⟩
    rw [fixedDiamondDistance_eq_finiteDiamondDistance]
    have hsymm : finiteDiamondDistance (Ustage k) (Estage k) =
        finiteDiamondDistance (Estage k) (Ustage k) := by
      unfold finiteDiamondDistance
      congr 1
      have h1 : Ustage k - Estage k = -(Estage k - Ustage k) := by abel
      rw [h1]
      unfold finiteDiamondNorm
      refine iSup_congr fun r => iSup_congr fun X => ?_
      split_ifs
      · have h2 : tensorLeft (-(Estage k - Ustage k)) X =
            (-1 : ℂ) • tensorLeft (Estage k - Ustage k) X := by
          ext a b
          change (-(Estage k - Ustage k)) (fun i j => X (i, a.2) (j, b.2)) a.1 b.1 = _
          simp [tensorLeft]
        rw [h2, Matrix.traceNorm_smul]; simp
      · rfl
    rw [hsymm]
    dsimp only [Estage, Ustage]
    rw [hN_eq]
    exact hdist
  have hU_contr : ∀ k : Fin m, fixedDiamondNorm (Ustage k) ≤ 1 := by
    intro k
    rw [fixedDiamondNorm_eq_finiteDiamondNorm]
    have hH_herm : (qdriftHamiltonian d K (1 / 2)).IsHermitian := by
      rw [Matrix.IsHermitian, qdriftHamiltonian, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sum]
      simp only [RCLike.star_def, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_smul, (hK j).1.eq]
      simp [RCLike.star_def]
    have hunit := copyControlledEvolution_unitarity (qdriftHamiltonian d K (1 / 2)) hH_herm (tk k)
    have h1 : finiteDiamondNorm (Ustage k) ≤ ENNReal.ofReal 1 := by
      rw [finiteDiamondNorm_le_iff_uniform (2 * D) (2 * D) (Ustage k) 1 zero_le_one]
      intro r X
      rw [one_mul, tensorLeft_conjBranch, finite_reference_unitary_traceNorm _ r X hunit]
    simpa using h1
  have hE_contr : ∀ k : Fin m, fixedDiamondNorm (Estage k) ≤ 1 := by
    intro k
    rw [fixedDiamondNorm_eq_finiteDiamondNorm]
    have hunit : ∀ j : Fin L,
        HamiltonianEvolution (controlledCopyHamiltonian D (K j)) (tk k * (1 / 2) / (Nk k : ℝ)) ∈
          Matrix.unitaryGroup (Fin (2 * D)) ℂ := fun j =>
      hamiltonianEvolution_unitary (source_controlled_components D (K j) (hK j).1 (hK j).2).1 _
    have h1 : finiteDiamondNorm (Estage k) ≤ ENNReal.ofReal 1 := by
      rw [finiteDiamondNorm_le_iff_uniform (2 * D) (2 * D) (Estage k) 1 zero_le_one]
      intro r X
      rw [one_mul]
      dsimp only [Estage, exactQdriftMap]
      rw [tensorLeft_mixturePowerMap]
      have hstep_contr : ∀ (n : ℕ) (Y : Matrix (Fin (2 * D) × Fin r) (Fin (2 * D) × Fin r) ℂ),
          Matrix.traceNorm (referenceMixturePower d
            (fun j => HamiltonianEvolution (controlledCopyHamiltonian D (K j)) (tk k * (1 / 2) / (Nk k : ℝ)))
            r n Y) ≤ Matrix.traceNorm Y := by
        intro n
        induction n with
        | zero => intro Y; simp [referenceMixturePower]
        | succ s ih =>
          intro Y
          have hiter : referenceMixturePower d
              (fun j => HamiltonianEvolution (controlledCopyHamiltonian D (K j)) (tk k * (1 / 2) / (Nk k : ℝ)))
              r (s + 1) Y =
            referenceMixture d
              (fun j => HamiltonianEvolution (controlledCopyHamiltonian D (K j)) (tk k * (1 / 2) / (Nk k : ℝ)))
              r (referenceMixturePower d
                (fun j => HamiltonianEvolution (controlledCopyHamiltonian D (K j)) (tk k * (1 / 2) / (Nk k : ℝ)))
                r s Y) := Function.iterate_succ_apply' _ s Y
          rw [hiter]
          refine le_trans ?_ (ih Y)
          set Z := referenceMixturePower d
            (fun j => HamiltonianEvolution (controlledCopyHamiltonian D (K j)) (tk k * (1 / 2) / (Nk k : ℝ)))
            r s Y
          unfold referenceMixture ChannelMixture
          have htri : ∀ (s : Finset (Fin L))
              (M : Fin L → Matrix (Fin (2 * D) × Fin r) (Fin (2 * D) × Fin r) ℂ),
              Matrix.traceNorm (∑ j ∈ s, (d.prob j : ℂ) • M j) ≤
                ∑ j ∈ s, d.prob j * Matrix.traceNorm (M j) := by
            intro s M
            classical
            induction s using Finset.induction_on with
            | empty => simp [Matrix.traceNorm_zero]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              refine (Matrix.traceNorm_add_le _ _).trans ?_
              rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (d.nonneg a)]
              exact add_le_add le_rfl ih
          refine (htri Finset.univ _).trans ?_
          have hj : ∀ j : Fin L,
              Matrix.traceNorm (TensorGate
                (HamiltonianEvolution (controlledCopyHamiltonian D (K j)) (tk k * (1 / 2) / (Nk k : ℝ)))
                (1 : Operator r) * Z *
                (TensorGate
                  (HamiltonianEvolution (controlledCopyHamiltonian D (K j)) (tk k * (1 / 2) / (Nk k : ℝ)))
                  (1 : Operator r))ᴴ) = Matrix.traceNorm Z := fun j =>
            finite_reference_unitary_traceNorm _ r Z (hunit j)
          simp_rw [hj, ← Finset.sum_mul, d.sum_one, one_mul]
          exact le_rfl
      exact hstep_contr (Nk k) X
    simpa using h1
  refine ⟨fun k => ⟨(hstage_budget k).1, (hstage_budget k).2.2⟩, ?_, ?_, ?_⟩
  · intro k ω
    have hcirc := fig3_ii_controlled_qdrift_physical_circuit K Q ω (-(tk k * (1 / 2) / (Nk k : ℝ)))
      (fun j => (hK j).1) hQ hanti
    exact ⟨hcirc.2.1, hcirc.2.2.1, hcirc.2.2.2.1⟩
  · intro hideal
    have hE4 := (qpe_failure_prob_eq_E4 Ustage Estage F hU_contr hE_contr hF
      eps (fun k => (heps_pos k).le) (fun k => (hstage_budget k).2.2)
      σ M_fail hσ hM (2 * Pf / 3) hideal).2
    have hsum_eps : ∑ k : Fin m, eps k = Pf / 6 := by
      dsimp only [eps]
      rw [Fin.sum_univ_eq_sum_range (fun k => peShare m (Pf / 6) k) m]
      exact peShare_sum hm (Pf / 6)
    linarith [hE4, hsum_eps]
  · have hbound_real : ∑ k : Fin m, (2 * (Nk k : ℝ)) ≤
        (∑ k ∈ range m, peQueryGates (k + 1) (peShare m (Pf / 6) k)) + 2 * (m : ℝ) := by
      have hterm : ∀ k : Fin m,
          2 * (Nk k : ℝ) ≤ peQueryGates (k.val + 1) (peShare m (Pf / 6) k.val) + 2 := by
        intro k
        have hle := (hstage_budget k).2.1
        rw [peQueryGates_eq_source]
        dsimp only [tk, eps] at hle
        linarith
      calc ∑ k : Fin m, (2 * (Nk k : ℝ))
          ≤ ∑ k : Fin m, (peQueryGates (k.val + 1) (peShare m (Pf / 6) k.val) + 2) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = (∑ k : Fin m, peQueryGates (k.val + 1) (peShare m (Pf / 6) k.val)) +
              ∑ _k : Fin m, (2 : ℝ) := Finset.sum_add_distrib
        _ = (∑ k ∈ range m, peQueryGates (k + 1) (peShare m (Pf / 6) k)) + 2 * (m : ℝ) := by
            rw [Fin.sum_univ_eq_sum_range (fun k => peQueryGates (k + 1) (peShare m (Pf / 6) k)) m,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hcast : ((∑ k : Fin m, (2 * Nk k : ℕ) : ℕ) : ℝ) = ∑ k : Fin m, (2 * (Nk k : ℝ)) := by
      push_cast; rfl
    rw [hcast]
    have hE14 := qdriftPhaseEstimation_gateBound hlam hdelta hPf hm hpow
    linarith

end Qatlib.Papers.RandCompiler19.ControlledDrift
