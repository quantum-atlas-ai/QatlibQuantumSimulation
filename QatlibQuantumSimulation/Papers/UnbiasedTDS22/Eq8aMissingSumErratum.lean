module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ProductMeasure
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabulary
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.MatrixTensor
public import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.TimeOrderedEvolution
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator

/-!
# Confirmed Erratum for Printed Eq. (8a) Missing Outer Sum

Zhang et al., arXiv:2212.09445v1, p. 3, Eq. (8a).
-/

@[expose] public section

/-!
# Continuous sampling of a fixed-order Dyson word

This file freezes Algorithm 1 of `UnbiasedTDS22` and the adjacent printed Eq. (8a).
The raw time law is the product of continuous measures with density `h_tot / λ`.
Its sort-descending pushforward is composed with the conditional label kernels.
The fixed-`p` left side and `p`-free right side of Eq. (8a) are both retained as printed.
-/

open Matrix
open MeasureTheory Set
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical BigOperators

set_option autoImplicit false

namespace UnbiasedTDS22.C002.ContinuousSampling

/-- A Pauli word with an independent global sign, as in `ℙ±` in the source. -/
abbrev SignedPauliWord (n : ℕ) := Bool × (Fin n → Fin 4)

/-- The signed `n`-qubit Pauli-string matrix, with tensor factors ordered by qubit index. -/
noncomputable def signedPauliMatrix {n : ℕ} (σ : SignedPauliWord n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (if σ.1 then (-1 : ℂ) else 1) •
    Qatlib.Concepts.PauliClifford.ExactRank.tensorPauliProduct n
      (fun i => Qatlib.Concepts.GateVocabulary.GateVocab.pauliFin (σ.2 i))

/-- The total strength `λ = ∑ₚ ∫ hₚ`. -/
noncomputable def strengthIntegral {P : ℕ} (h : Fin P → ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑ p, ∫ t in a..b, h p t

/-- The pointwise total Hamiltonian strength. -/
noncomputable def totalStrength {P : ℕ} (h : Fin P → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ p, h p t

/-- The unnormalized time-ordered simplex mass for a fixed Pauli-index word.
Index `p 0` is the latest time, matching Qatlib's `orderedDysonTerm`. -/
noncomputable def dysonSimplex {P : ℕ} (h : Fin P → ℝ → ℝ) (a b : ℝ) :
    (l : ℕ) → (Fin l → Fin P) → ℝ
  | 0, _ => 1
  | l + 1, p =>
      ∫ u in a..b, h (p 0) u *
        dysonSimplex h a u l (fun i => p i.succ)

/-- The normalized conditional mass `Pdy(l; p)` from Eq. (4c). -/
noncomputable def dysonProbability {P : ℕ} (h : Fin P → ℝ → ℝ) (a b : ℝ)
    (l : ℕ) (p : Fin l → Fin P) : ℝ :=
  (l.factorial : ℝ) / (strengthIntegral h a b) ^ l * dysonSimplex h a b l p

/-- The ordered product `(-iσₚ₀) ⋯ (-iσₚₗ₋₁)`; the empty product is the identity. -/
noncomputable def signedWordMatrix {n P : ℕ} (σ : Fin P → SignedPauliWord n)
    {l : ℕ} (p : Fin l → Fin P) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (List.ofFn fun i => (-Complex.I : ℂ) • signedPauliMatrix (σ (p i))).prod

/-- The continuous time density on `[a,b]`, namely `h_tot(t) / λ`. -/
noncomputable def timeDensity {P : ℕ} (h : Fin P → ℝ → ℝ) (a b : ℝ) (t : ℝ) : ENNReal :=
  if t ∈ Set.Icc a b then
    ENNReal.ofReal (totalStrength h t / strengthIntegral h a b)
  else 0

/-- The normalized continuous time law used for each independent draw in Algorithm 1. -/
noncomputable def timeMeasure {P : ℕ} (h : Fin P → ℝ → ℝ) (a b : ℝ) : Measure ℝ :=
  volume.withDensity (timeDensity h a b)

/-- Sort the sampled times from largest to smallest. Equal raw times have zero mass under
the absolutely continuous time law; the default zero is never used on a sorted input. -/
noncomputable def sortDescending {l : ℕ} (t : Fin l → ℝ) : Fin l → ℝ :=
  fun i => ((List.ofFn t).mergeSort (· ≥ ·)).getD i.val 0

/-- The conditional label law at a sorted time: `Pr[p_j = p] = h_p(t) / h_tot(t)`.
Where `h_tot(t) = 0`, the time density is zero and this arbitrary zero convention has no mass. -/
noncomputable def labelKernel {P : ℕ} (h : Fin P → ℝ → ℝ) (t : ℝ) : Measure (Fin P) :=
  ∑ p, ENNReal.ofReal (h p t / totalStrength h t) • Measure.dirac p

/-- The actual Algorithm 1 law: independent continuous times, descending sort, then
conditionally independent label draws through the product of the label kernels. -/
noncomputable def algorithmMeasure {P : ℕ} (h : Fin P → ℝ → ℝ)
    (a b : ℝ) (l : ℕ) : Measure (Fin l → Fin P) :=
  Measure.bind
    (Measure.map sortDescending (Measure.pi (fun _ : Fin l => timeMeasure h a b)))
    (fun t => Measure.pi (fun j : Fin l => labelKernel h (t j)))

/-- The mass assigned by Algorithm 1 to one ordered Pauli-index word. -/
noncomputable def algorithmMass {P : ℕ} (h : Fin P → ℝ → ℝ)
    (a b : ℝ) (l : ℕ) (p : Fin l → Fin P) : ℝ :=
  (algorithmMeasure h a b l {p}).toReal

/-- The operator `Q(t)` in Eq. (8b). The division is total in Lean; its zero-denominator
values are supported only on the null set excluded by the continuous time density. -/
noncomputable def conditionalOperator {n P : ℕ} (σ : Fin P → SignedPauliWord n)
    (h : Fin P → ℝ → ℝ) (t : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ p, ((h p t / totalStrength h t : ℝ) : ℂ) •
    (-Complex.I : ℂ) • signedPauliMatrix (σ p)

/-- The right side of Eq. (8a), with `Q(t₀) ⋯ Q(tₗ)` in latest-time-first order.
The negative generator cancels the minus sign in Qatlib's `orderedDysonTerm`. -/
noncomputable def printedRight {n P : ℕ} (σ : Fin P → SignedPauliWord n)
    (h : Fin P → ℝ → ℝ) (a b : ℝ) (l : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((l.factorial : ℝ) / (strengthIntegral h a b) ^ l) •
    Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution.orderedDysonTerm
      (fun t => -((totalStrength h t : ℂ) • conditionalOperator σ h t)) a l b

/-- Algorithm 1 has the exact `Pdy` output law, and the printed fixed-`p` Eq. (8a)
is retained separately. Integrability and positivity of `λ` make the continuous time law
and the denominators defined; no quantitative runtime bound is added. -/
noncomputable def Candidate : Prop :=
  ∀ (n P l : ℕ) (a b : ℝ), a ≤ b →
    ∀ (σ : Fin P → SignedPauliWord n) (h : Fin P → ℝ → ℝ),
      (∀ p t, 0 ≤ h p t) →
      (∀ p, IntervalIntegrable (h p) volume a b) →
      0 < strengthIntegral h a b →
      (∃ d : FinDist (Fin l → Fin P),
          d.prob = algorithmMass h a b l ∧
          ∀ p : Fin l → Fin P, d.prob p = dysonProbability h a b l p) ∧
      ∀ p : Fin l → Fin P,
        (dysonProbability h a b l p : ℝ) • signedWordMatrix σ p =
          printedRight σ h a b l

end UnbiasedTDS22.C002.ContinuousSampling

end

open Matrix MeasureTheory Set
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open UnbiasedTDS22.C002.ContinuousSampling
open scoped Classical BigOperators

set_option autoImplicit false

/-- Confirmed typo erratum e001 (§Unbiased continuous sampling, p. 3, Eq. (8a)):
printed Eq. (8a) omits the outer sum `∑_{p_1,...,p_l = 1}^P` on its left-hand side, equating a
fixed-index term `Pdy(l; p) P̂(p)` to the `p`-independent RHS `D(l)`. Witnessed on a non-degenerate
1-qubit Hamiltonian (`n = 1, P = 2`) with distinct Pauli words `σ₀ = I`, `σ₁ = Z`. -/
public theorem QatlibQuantumSimulation.UnbiasedTDS22.eq8a_missing_sum_counterexample :
    ¬ UnbiasedTDS22.C002.ContinuousSampling.Candidate := by
  intro hcand
  let σ : Fin 2 → SignedPauliWord 1 := fun p => (false, fun _ => if p = 0 then 0 else 3)
  let w : Fin 2 → ℝ → ℝ := fun p _ => if p = 0 then 1 else 0
  have hcand := hcand 1 2 1 0 1 (by norm_num : (0 : ℝ) ≤ 1) σ w
    (fun p _ => by
      change 0 ≤ if p = 0 then (1 : ℝ) else 0
      split <;> norm_num)
    (fun p => by
      unfold w
      exact intervalIntegrable_const)
    (by norm_num [strengthIntegral, w])
  obtain ⟨_, heq⟩ := hcand
  have e0 := heq (fun _ : Fin 1 => (0 : Fin 2))
  have e1 := heq (fun _ : Fin 1 => (1 : Fin 2))
  have hsame := e0.trans e1.symm
  simp [dysonProbability, dysonSimplex, strengthIntegral, signedWordMatrix,
    signedPauliMatrix, w, σ] at hsame
  have hunit := Qatlib.Concepts.GateVocabulary.GateVocab.tensor_product_unitary 1
    (fun _ : Fin 1 => Qatlib.Concepts.GateVocabulary.GateVocab.pauliFin 0)
    (fun _ => Qatlib.Concepts.GateVocabulary.GateVocab.pauliFin_unitary 0)
  have hone := Matrix.mem_unitaryGroup_iff'.mp hunit
  rw [hsame] at hone
  have h00 := congrArg (fun M : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ => M 0 0) hone
  norm_num [Matrix.one_apply] at h00
