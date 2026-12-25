module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliAlgebra.CliffordStabilizerCoreDefs
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.TensorRegisters

/-!
# Interaction-Picture Spin Hamiltonian (Eq. 13)

Zhang et al., arXiv:2212.09445v1, Examples, p. 4, Eq. (13).
-/

@[expose] public section

/-!
# Interaction-picture Hamiltonian of the spin model

This file freezes Eq. (13) of `UnbiasedTDS22` (Examples, p. 4). For the `n`-spin model
`H = H₀ + H_int` with `H₀ = (ω/2) ∑ₖ (−1)^k Ẑₖ` and
`H_int = (J/2) ∑ₖ (X̂ₖX̂ₖ₊₁ + ŶₖŶₖ₊₁)`, the interaction-picture Hamiltonian
`H̃(t) = e^{iH₀t} H_int e^{−iH₀t}` equals `(J/2)(cos(2ωt) G₁ + sin(2ωt) G₂)`.

Spin sites are 0-based in Lean: the source's 1-based site `k` is the `Fin n` index `i`
with `k = i + 1`, so the source's `(−1)^k` is `(-1)^(i+1)` below. The nearest-neighbour sums
`∑_{k=1}^{n-1}` run over the 0-based pairs `(i, i+1)` with `i + 1 < n` and are empty when
`n ≤ 1`.
-/

open Matrix
open scoped Classical BigOperators

set_option autoImplicit false

namespace UnbiasedTDS22.C010.InteractionPictureSpin

open Qatlib.Concepts.PauliClifford.PauliAlgebra Qatlib.Foundations.PureStateMath

/-- The single-site Pauli operator `a` on qubit `i` of an `n`-qubit register: the `n`-qubit
Pauli word with letter `a` at site `i` and `I` elsewhere, representing `X̂ᵢ`, `Ŷᵢ`, `Ẑᵢ`. -/
noncomputable def sitePauli (n : ℕ) (i : Fin n) (a : Pauli1) : Matrix (Reg n) (Reg n) ℂ :=
  pauliWordOp n fun j => if j = i then a else Pauli1.I

/-- The nearest-neighbour sum `∑_{k=1}^{n-1} f(k, k+1)`, with the source's 1-based sites
`k, k+1` represented by the 0-based `Fin n` indices `i, i+1`; the sum is empty when `n ≤ 1`. -/
noncomputable def pairSum (n : ℕ) (f : Fin n → Fin n → Matrix (Reg n) (Reg n) ℂ) :
    Matrix (Reg n) (Reg n) ℂ :=
  ∑ i : Fin n, if h : (i : ℕ) + 1 < n then f i ⟨(i : ℕ) + 1, h⟩ else 0

/-- `G₁ = ∑ₖ (X̂ₖX̂ₖ₊₁ + ŶₖŶₖ₊₁)` from Eq. (13). -/
noncomputable def spinG1 (n : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  pairSum n fun i j =>
    sitePauli n i Pauli1.X * sitePauli n j Pauli1.X
      + sitePauli n i Pauli1.Y * sitePauli n j Pauli1.Y

/-- `G₂ = ∑ₖ (−1)^k (X̂ₖŶₖ₊₁ − ŶₖX̂ₖ₊₁)` from Eq. (13). -/
noncomputable def spinG2 (n : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  pairSum n fun i j =>
    ((-1 : ℂ) ^ ((i : ℕ) + 1)) •
      (sitePauli n i Pauli1.X * sitePauli n j Pauli1.Y
        - sitePauli n i Pauli1.Y * sitePauli n j Pauli1.X)

/-- The free Hamiltonian `H₀ = (ω/2) ∑ₖ (−1)^k Ẑₖ`. -/
noncomputable def spinFree (n : ℕ) (ω : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  ((ω / 2 : ℝ) : ℂ) •
    ∑ i : Fin n, ((-1 : ℂ) ^ ((i : ℕ) + 1)) • sitePauli n i Pauli1.Z

/-- The interaction Hamiltonian `H_int = (J/2) ∑ₖ (X̂ₖX̂ₖ₊₁ + ŶₖŶₖ₊₁)`. -/
noncomputable def spinInteraction (n : ℕ) (J : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  ((J / 2 : ℝ) : ℂ) •
    pairSum n fun i j =>
      sitePauli n i Pauli1.X * sitePauli n j Pauli1.X
        + sitePauli n i Pauli1.Y * sitePauli n j Pauli1.Y

/-- Eq. (13): for every spin number `n` and real coupling `J`, frequency `ω`, and time `t`,
the interaction-picture Hamiltonian `e^{iH₀t} H_int e^{−iH₀t}` equals
`(J/2)(cos(2ωt) G₁ + sin(2ωt) G₂)`. No premise beyond the model definitions is imposed. -/
noncomputable def Candidate : Prop :=
  ∀ (n : ℕ) (J ω t : ℝ),
    NormedSpace.exp ((Complex.I * (t : ℂ)) • spinFree n ω) * spinInteraction n J
        * NormedSpace.exp ((-Complex.I * (t : ℂ)) • spinFree n ω)
      = ((J / 2 : ℝ) : ℂ) •
          ((Real.cos (2 * ω * t) : ℂ) • spinG1 n
            + (Real.sin (2 * ω * t) : ℂ) • spinG2 n)

end UnbiasedTDS22.C010.InteractionPictureSpin

end

/-!
# Interaction-picture Hamiltonian of the spin model: Eq. (13) of `UnbiasedTDS22`

`H₀` is diagonal in the computational basis, so `e^{cH₀}` is the product over the sites of the
diagonal single-site factors `e^{θₖ Z}` with `θₖ = c ω (-1)^k / 2`. Through `productMatrix` the
conjugation of a Pauli word by such a product acts site by site,
`e^{iθZ} X e^{-iθZ} = cos(ωt) X - (-1)^k sin(ωt) Y` and
`e^{iθZ} Y e^{-iθZ} = (-1)^k sin(ωt) X + cos(ωt) Y`. On a nearest-neighbour pair `k, k+1` the two
sites carry opposite signs, which turns `XₖXₖ₊₁ + YₖYₖ₊₁` into
`cos 2ωt (XₖXₖ₊₁ + YₖYₖ₊₁) + (-1)^k sin 2ωt (XₖYₖ₊₁ - YₖXₖ₊₁)`.
-/

open Matrix
open scoped Classical BigOperators

set_option autoImplicit false

open Qatlib.Concepts.PauliClifford.PauliAlgebra Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Foundations.PureStateMath (Reg)

namespace UnbiasedTDS22.C010.InteractionPictureSpin.Proof

/-- The `Z` eigenvalue `+1`/`-1` of the Boolean basis value `false`/`true`. -/
def zz : Bool → ℂ
  | false => 1
  | true => -1

theorem zz_not (a : Bool) : zz (!a) = -zz a := by cases a <;> simp [zz]

/-- `P1 .Z` is the diagonal matrix of `Z` eigenvalues. -/
theorem P1_Z : P1 .Z = Matrix.diagonal zz := by
  ext a b
  cases a <;> cases b <;> simp [P1, zz]

/-- A single-site Pauli operator is a product matrix with the Pauli factor at site `i`. -/
theorem site_eq (n : ℕ) (i : Fin n) (a : Pauli1) :
    sitePauli n i a = productMatrix (fun k => if k = i then P1 a else 1) := by
  show pauliWordOp n (fun j => if j = i then a else Pauli1.I) = _
  rw [pauliWordOp_eq]
  congr 1
  funext k
  by_cases h : k = i
  · simp [h]
  · simp [h, P1_one]

/-- A diagonal factor at a single site. -/
theorem single_diag (n : ℕ) (i : Fin n) (w : Bool → ℂ) :
    productMatrix (fun k => if k = i then Matrix.diagonal w else 1)
      = Matrix.diagonal (fun x => w (x i)) := by
  ext x y
  by_cases h : x = y
  · subst h
    show (∏ k : Fin n, (if k = i then Matrix.diagonal w else (1 : Matrix Bool Bool ℂ)) (x k) (x k))
      = Matrix.diagonal (fun x => w (x i)) x x
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i) (fun k _ hk => by
      rw [ite_eq_right hk]
      exact Matrix.one_apply_eq (x k))]
    rw [ite_eq_left rfl, Matrix.diagonal_apply, Matrix.diagonal_apply, ite_eq_left rfl,
      ite_eq_left rfl]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    have hz : (if k = i then Matrix.diagonal w else (1 : Matrix Bool Bool ℂ)) (x k) (y k) = 0 := by
      by_cases hki : k = i
      · subst hki
        rw [ite_eq_left rfl]
        exact Matrix.diagonal_apply_ne w hk
      · rw [ite_eq_right hki]
        exact Matrix.one_apply_ne hk
    show (∏ k : Fin n, (if k = i then Matrix.diagonal w else (1 : Matrix Bool Bool ℂ)) (x k) (y k))
      = Matrix.diagonal (fun x => w (x i)) x y
    rw [Matrix.diagonal_apply_ne (fun x => w (x i)) h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) hz

/-- A product of diagonal single-site factors is the diagonal of the pointwise product. -/
theorem diag_prod (n : ℕ) (g : Fin n → Bool → ℂ) :
    productMatrix (fun k => Matrix.diagonal (g k))
      = Matrix.diagonal (fun x => ∏ k, g k (x k)) := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [productMatrix]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    have hz : Matrix.diagonal (g k) (x k) (y k) = 0 := Matrix.diagonal_apply_ne (g k) hk
    show (∏ k : Fin n, Matrix.diagonal (g k) (x k) (y k))
      = Matrix.diagonal (fun x => ∏ k, g k (x k)) x y
    rw [Matrix.diagonal_apply_ne (fun x => ∏ k, g k (x k)) h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) hz

/-- A sum of diagonal matrices is the diagonal of the pointwise sum. -/
theorem diag_sum (n : ℕ) (f : Fin n → Reg n → ℂ) :
    (∑ k, Matrix.diagonal (f k)) = Matrix.diagonal (fun x => ∑ k, f k x) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

/-- Powers of `-1` are signs. -/
theorem neg_one_pow_cases (m : ℕ) : (-1 : ℂ) ^ m = 1 ∨ (-1 : ℂ) ^ m = -1 := by
  induction m with
  | zero => left; rfl
  | succ m ih =>
    rcases ih with h | h
    · right; rw [pow_succ, h]; ring
    · left; rw [pow_succ, h]; ring

/-- The scaled free Hamiltonian is diagonal with the phase rates of the computational basis. -/
theorem spinFree_diag (n : ℕ) (ω : ℝ) (c : ℂ) :
    c • spinFree n ω
      = Matrix.diagonal (fun (x : Reg n) => ∑ k : Fin n,
          c * ((ω / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1) * zz (x k)) := by
  rw [spinFree, smul_smul, Finset.smul_sum, ← diag_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, site_eq, P1_Z, ← productMatrix_if_smul, ← Matrix.diagonal_smul, single_diag]
  rfl

/-- The exponential of the scaled free Hamiltonian as a product of diagonal single-site factors. -/
theorem exp_free (n : ℕ) (ω : ℝ) (c : ℂ) :
    NormedSpace.exp (c • spinFree n ω)
      = productMatrix (fun (k : Fin n) => Matrix.diagonal (fun b =>
          Complex.exp (c * ((ω / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1) * zz b))) := by
  rw [spinFree_diag, Matrix.exp_diagonal, diag_prod]
  congr 1
  funext x
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_sum]

theorem exp_free_pos (n : ℕ) (ω t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • spinFree n ω)
      = productMatrix (fun (k : Fin n) => Matrix.diagonal (fun b =>
          Complex.exp (Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1) * zz b))) := by
  rw [exp_free]
  have h : (fun (k : Fin n) => Matrix.diagonal (fun b =>
            Complex.exp (Complex.I * (t : ℂ) * ((ω / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1) * zz b)))
      = (fun (k : Fin n) => Matrix.diagonal (fun b =>
          Complex.exp (Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1) * zz b))) := by
    funext k
    apply congrArg Matrix.diagonal
    funext b
    apply congrArg Complex.exp
    push_cast
    ring
  rw [h]

theorem exp_free_neg (n : ℕ) (ω t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • spinFree n ω)
      = productMatrix (fun (k : Fin n) => Matrix.diagonal (fun b =>
          Complex.exp ((-Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1)) * zz b))) := by
  rw [exp_free]
  have h : (fun (k : Fin n) => Matrix.diagonal (fun b =>
            Complex.exp ((-Complex.I * (t : ℂ)) * ((ω / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1) * zz b)))
      = (fun (k : Fin n) => Matrix.diagonal (fun b =>
          Complex.exp ((-Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1)) * zz b))) := by
    funext k
    apply congrArg Matrix.diagonal
    funext b
    apply congrArg Complex.exp
    push_cast
    ring
  rw [h]

/-- Two single-site insertions multiply to a two-site insertion. -/
theorem two_sites (n : ℕ) {i j : Fin n} (hne : i ≠ j) (a b : Pauli1) :
    sitePauli n i a * sitePauli n j b
      = productMatrix (fun k => if k = i then P1 a else if k = j then P1 b else 1) := by
  rw [site_eq n i a, site_eq n j b, productMatrix_mul]
  congr 1
  funext k
  by_cases hik : k = i
  · subst hik
    simp [hne]
  · by_cases hjk : k = j
    · subst hjk
      simp [Ne.symm hne]
    · simp [hik, hjk]

/-- A product matrix with a zero factor outside its support vanishes. -/
theorem prod_zero (n : ℕ) (F : Fin n → Matrix Bool Bool ℂ) (k : Fin n) (hk : F k = 1)
    (x y : Reg n) (hxy : x k ≠ y k) : productMatrix F x y = 0 := by
  simp only [productMatrix]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rw [hk]
  show (if x k = y k then (1 : ℂ) else 0) = 0
  simp [hxy]

/-- A product matrix supported on two sites reduces to the product of its two factors. -/
theorem prod_two (n : ℕ) {i j : Fin n} (hne : i ≠ j) (F : Fin n → Matrix Bool Bool ℂ)
    (hF : ∀ k, k ≠ i → k ≠ j → F k = 1) (x y : Reg n)
    (hxy : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    productMatrix F x y = F i (x i) (y i) * F j (x j) (y j) := by
  simp only [productMatrix]
  rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
    (f := fun k => F k (x k) (y k)) (fun k _ hk => by
      have h1 : k ≠ i := fun hk1 => hk (Finset.mem_insert.mpr (Or.inl hk1))
      have h2 : k ≠ j := fun hk2 => hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hk2)))
      rw [hF k h1 h2]
      show (if x k = y k then (1 : ℂ) else 0) = 1
      simp [hxy k h1 h2])]
  rw [Finset.prod_insert (f := fun k => F k (x k) (y k)) (by simp [hne]), Finset.prod_singleton]

theorem prod_zero_if (n : ℕ) {i j : Fin n} (f g : Matrix Bool Bool ℂ) (k : Fin n) (hki : k ≠ i)
    (hkj : k ≠ j) (x y : Reg n) (hxy : x k ≠ y k) :
    productMatrix (fun k => if k = i then f else if k = j then g else 1) x y = 0 :=
  prod_zero n _ k (by simp [hki, hkj]) x y hxy

theorem prod_two_if (n : ℕ) {i j : Fin n} (hne : i ≠ j) (f g : Matrix Bool Bool ℂ) (x y : Reg n)
    (hxy : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    productMatrix (fun k => if k = i then f else if k = j then g else 1) x y
      = f (x i) (y i) * g (x j) (y j) := by
  rw [prod_two n hne _ (fun k h1 h2 => by simp [h1, h2]) x y hxy]
  simp [Ne.symm hne]

/-- Entries of a diagonal conjugation. -/
theorem diag_mul_diag_apply (e e' : Bool → ℂ) (M : Matrix Bool Bool ℂ) (a b : Bool) :
    (Matrix.diagonal e * M * Matrix.diagonal e') a b = e a * M a b * e' b := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem P1X_off (a : Bool) : P1 .X a (!a) = 1 := by cases a <;> rfl

theorem P1Y_off (a : Bool) : P1 .Y a (!a) = -Complex.I * zz a := by
  cases a <;> simp [P1, zz]

/-- Two exponentials of opposite phases on opposite `Z` eigenvalues combine. -/
theorem key_exp (θ θ' : ℂ) (a : Bool) (h : θ' = -θ) :
    Complex.exp (θ * zz a) * Complex.exp (θ' * zz (!a)) = Complex.exp (2 * θ * zz a) := by
  subst h
  rw [zz_not a, ← Complex.exp_add]
  exact congrArg Complex.exp (by ring)

/-- Exponential of an imaginary sign multiple. -/
theorem exp_sign (u : ℝ) {w : ℂ} (hw : w = 1 ∨ w = -1) :
    Complex.exp (Complex.I * ((u : ℝ) : ℂ) * w) = Real.cos u + Complex.I * w * Real.sin u := by
  rcases hw with rfl | rfl
  · rw [show Complex.I * ((u : ℝ) : ℂ) * 1 = (u : ℝ) * Complex.I from by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · rw [show Complex.I * ((u : ℝ) : ℂ) * (-1) = ((-u : ℝ) : ℂ) * Complex.I from by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring

/-- Conjugation of the identity at a site by the diagonal phase factor. -/
theorem single_I (θ θ' : ℂ) (h : θ + θ' = 0) :
    (Matrix.diagonal fun b => Complex.exp (θ * zz b))
      * (Matrix.diagonal fun b => Complex.exp (θ' * zz b)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext b
  rw [← Complex.exp_add, show θ * zz b + θ' * zz b = 0 from by rw [← add_mul, h, zero_mul],
    Complex.exp_zero]

/-- Conjugation of `X` at a site by the diagonal phase factor. -/
theorem single_X (u : ℝ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    (Matrix.diagonal fun b => Complex.exp (Complex.I * ((u / 2 : ℝ) : ℂ) * σ * zz b)) * P1 .X
      * (Matrix.diagonal fun b => Complex.exp (-Complex.I * ((u / 2 : ℝ) : ℂ) * σ * zz b))
      = Real.cos u • P1 .X - (σ * Real.sin u) • P1 .Y := by
  ext a b
  rw [diag_mul_diag_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  by_cases hab : b = !a
  · subst hab
    have hsign : σ * zz a = 1 ∨ σ * zz a = -1 := by
      rcases hσ with rfl | rfl <;> cases a <;> simp [zz]
    simp only [P1X_off, P1Y_off, mul_one]
    rw [show -Complex.I * ((u / 2 : ℝ) : ℂ) * σ * zz (!a)
        = -(Complex.I * ((u / 2 : ℝ) : ℂ) * σ) * zz (!a) from by ring]
    have hkey := key_exp (Complex.I * ((u / 2 : ℝ) : ℂ) * σ)
      (-(Complex.I * ((u / 2 : ℝ) : ℂ) * σ)) a (by ring)
    rw [hkey,
      show 2 * (Complex.I * ((u / 2 : ℝ) : ℂ) * σ) * zz a
        = Complex.I * ((u : ℝ) : ℂ) * (σ * zz a) from by push_cast; ring,
      exp_sign u hsign]
    ring
  · have hab' : a = b := by
      cases a <;> cases b <;> simp_all
    subst hab'
    simp [P1]

/-- Conjugation of `Y` at a site by the diagonal phase factor. -/
theorem single_Y (u : ℝ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    (Matrix.diagonal fun b => Complex.exp (Complex.I * ((u / 2 : ℝ) : ℂ) * σ * zz b)) * P1 .Y
      * (Matrix.diagonal fun b => Complex.exp (-Complex.I * ((u / 2 : ℝ) : ℂ) * σ * zz b))
      = (σ * Real.sin u) • P1 .X + Real.cos u • P1 .Y := by
  ext a b
  rw [diag_mul_diag_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  by_cases hab : b = !a
  · subst hab
    have hsign : σ * zz a = 1 ∨ σ * zz a = -1 := by
      rcases hσ with rfl | rfl <;> cases a <;> simp [zz]
    simp only [P1X_off, P1Y_off, mul_one]
    rw [show -Complex.I * ((u / 2 : ℝ) : ℂ) * σ * zz (!a)
        = -(Complex.I * ((u / 2 : ℝ) : ℂ) * σ) * zz (!a) from by ring]
    have hkey := key_exp (Complex.I * ((u / 2 : ℝ) : ℂ) * σ)
      (-(Complex.I * ((u / 2 : ℝ) : ℂ) * σ)) a (by ring)
    rw [show Complex.exp (Complex.I * ((u / 2 : ℝ) : ℂ) * σ * zz a) * (-Complex.I * zz a)
          * Complex.exp (-(Complex.I * ((u / 2 : ℝ) : ℂ) * σ) * zz (!a))
        = (-Complex.I * zz a) * (Complex.exp (Complex.I * ((u / 2 : ℝ) : ℂ) * σ * zz a)
          * Complex.exp (-(Complex.I * ((u / 2 : ℝ) : ℂ) * σ) * zz (!a))) from by ring,
      hkey,
      show 2 * (Complex.I * ((u / 2 : ℝ) : ℂ) * σ) * zz a
        = Complex.I * ((u : ℝ) : ℂ) * (σ * zz a) from by push_cast; ring,
      exp_sign u hsign]
    have hi2 : Complex.I ^ 2 = -1 := by rw [pow_two]; exact Complex.I_mul_I
    have hsq : zz a ^ 2 = 1 := by cases a <;> simp [zz]
    ring_nf
    rw [hi2, hsq]
    ring
  · have hab' : a = b := by
      cases a <;> cases b <;> simp_all
    subst hab'
    simp [P1]

/-- The site-wise expansion on a pair of sites. -/
theorem pair_tail (n : ℕ) (c s r : ℂ) {i j : Fin n} (hne : i ≠ j) (hr : r = 1 ∨ r = -1) :
    productMatrix (fun k => if k = i then (c • P1 .X + -(r * s) • P1 .Y)
        else if k = j then (c • P1 .X + (r * s) • P1 .Y) else 1)
      + productMatrix (fun k => if k = i then ((r * s) • P1 .X + c • P1 .Y)
        else if k = j then (-(r * s) • P1 .X + c • P1 .Y) else 1)
      = (c * c - s * s) • (productMatrix (fun k => if k = i then P1 .X else if k = j then P1 .X else 1)
          + productMatrix (fun k => if k = i then P1 .Y else if k = j then P1 .Y else 1))
        + (2 * s * c * r) • (productMatrix (fun k => if k = i then P1 .X else if k = j then P1 .Y else 1)
          - productMatrix (fun k => if k = i then P1 .Y else if k = j then P1 .X else 1)) := by
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hex : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [prod_two_if (n := n) (hne := hne) (hxy := hex), Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    rcases hr with rfl | rfl <;> ring
  · have hex' : ∃ k, (k ≠ i ∧ k ≠ j) ∧ x k ≠ y k := by
      by_contra hcon
      apply hex
      intro k hki hkj
      by_contra hxy
      exact hcon ⟨k, ⟨hki, hkj⟩, hxy⟩
    obtain ⟨k, ⟨hki, hkj⟩, hxy⟩ := hex'
    simp only [prod_zero_if (n := n) (k := k) (hki := hki) (hkj := hkj) (hxy := hxy)]
    simp

/-- Eq. (13) on one nearest-neighbour pair. -/
theorem pair_conj (n : ℕ) (ω t : ℝ) (i : Fin n) (h : (i : ℕ) + 1 < n) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • spinFree n ω)
      * (sitePauli n i Pauli1.X * sitePauli n ⟨(i : ℕ) + 1, h⟩ Pauli1.X
          + sitePauli n i Pauli1.Y * sitePauli n ⟨(i : ℕ) + 1, h⟩ Pauli1.Y)
      * NormedSpace.exp ((-Complex.I * (t : ℂ)) • spinFree n ω)
      = (Real.cos (2 * ω * t) : ℂ) • (sitePauli n i Pauli1.X * sitePauli n ⟨(i : ℕ) + 1, h⟩ Pauli1.X
          + sitePauli n i Pauli1.Y * sitePauli n ⟨(i : ℕ) + 1, h⟩ Pauli1.Y)
        + (Real.sin (2 * ω * t) : ℂ) • ((-1 : ℂ) ^ ((i : ℕ) + 1) •
          (sitePauli n i Pauli1.X * sitePauli n ⟨(i : ℕ) + 1, h⟩ Pauli1.Y
            - sitePauli n i Pauli1.Y * sitePauli n ⟨(i : ℕ) + 1, h⟩ Pauli1.X)) := by
  have hne : i ≠ ⟨(i : ℕ) + 1, h⟩ := by
    intro h'
    have hv : (i : ℕ) = (i : ℕ) + 1 := congrArg Fin.val h'
    omega
  have hr : (-1 : ℂ) ^ ((i : ℕ) + 1) = 1 ∨ (-1 : ℂ) ^ ((i : ℕ) + 1) = -1 := neg_one_pow_cases _
  have hj : (-1 : ℂ) ^ (((⟨(i : ℕ) + 1, h⟩ : Fin n) : ℕ) + 1) = -((-1 : ℂ) ^ ((i : ℕ) + 1)) := by
    show (-1 : ℂ) ^ ((i : ℕ) + 1 + 1) = _
    rw [pow_succ]
    ring
  have hjc : (-1 : ℂ) ^ (((⟨(i : ℕ) + 1, h⟩ : Fin n) : ℕ) + 1) = 1
      ∨ (-1 : ℂ) ^ (((⟨(i : ℕ) + 1, h⟩ : Fin n) : ℕ) + 1) = -1 := neg_one_pow_cases _
  have htwo := two_sites (n := n) hne
  rw [htwo Pauli1.X Pauli1.X, htwo Pauli1.Y Pauli1.Y, htwo Pauli1.X Pauli1.Y,
    htwo Pauli1.Y Pauli1.X, exp_free_pos, exp_free_neg]
  rw [mul_add, add_mul]
  rw [productMatrix_mul, productMatrix_mul, productMatrix_mul, productMatrix_mul]
  have hXX : (fun (k : Fin n) =>
        (Matrix.diagonal (fun b => Complex.exp (Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1) * zz b)))
        * (if k = i then P1 .X else if k = ⟨(i : ℕ) + 1, h⟩ then P1 .X else 1)
        * (Matrix.diagonal (fun b => Complex.exp ((-Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1)) * zz b))))
      = (fun k => if k = i then (Real.cos (ω * t) • P1 .X + -((-1 : ℂ) ^ ((i : ℕ) + 1) * Real.sin (ω * t)) • P1 .Y)
        else if k = ⟨(i : ℕ) + 1, h⟩ then (Real.cos (ω * t) • P1 .X + ((-1 : ℂ) ^ ((i : ℕ) + 1) * Real.sin (ω * t)) • P1 .Y) else 1) := by
    funext k
    by_cases hik : k = i
    · rw [hik]
      simp only [ite_true]
      rw [single_X (ω * t) hr, sub_eq_add_neg, ← neg_smul]
    · by_cases hjk : k = ⟨(i : ℕ) + 1, h⟩
      · rw [hjk]
        simp only [ite_eq_right (fun (h' : (⟨(i : ℕ) + 1, h⟩ : Fin n) = i) => hne h'.symm), ite_true]
        rw [single_X (ω * t) hjc, hj, neg_mul, neg_smul, sub_neg_eq_add]
      · simp only [ite_eq_right hik, ite_eq_right hjk]
        rw [mul_one,
          show -Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1)
            = -(Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1)) from by ring]
        have hI := single_I (Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1))
          (-(Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1))) (by ring)
        rw [hI]
  have hYY : (fun (k : Fin n) =>
        (Matrix.diagonal (fun b => Complex.exp (Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1) * zz b)))
        * (if k = i then P1 .Y else if k = ⟨(i : ℕ) + 1, h⟩ then P1 .Y else 1)
        * (Matrix.diagonal (fun b => Complex.exp ((-Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1)) * zz b))))
      = (fun k => if k = i then (((-1 : ℂ) ^ ((i : ℕ) + 1) * Real.sin (ω * t)) • P1 .X + Real.cos (ω * t) • P1 .Y)
        else if k = ⟨(i : ℕ) + 1, h⟩ then (-((-1 : ℂ) ^ ((i : ℕ) + 1) * Real.sin (ω * t)) • P1 .X + Real.cos (ω * t) • P1 .Y) else 1) := by
    funext k
    by_cases hik : k = i
    · rw [hik]
      simp only [ite_true]
      rw [single_Y (ω * t) hr]
    · by_cases hjk : k = ⟨(i : ℕ) + 1, h⟩
      · rw [hjk]
        simp only [ite_eq_right (fun (h' : (⟨(i : ℕ) + 1, h⟩ : Fin n) = i) => hne h'.symm), ite_true]
        rw [single_Y (ω * t) hjc, hj, neg_mul]
      · simp only [ite_eq_right hik, ite_eq_right hjk]
        rw [mul_one,
          show -Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1)
            = -(Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1)) from by ring]
        have hI := single_I (Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1))
          (-(Complex.I * ((ω * t / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((k : ℕ) + 1))) (by ring)
        rw [hI]
  rw [hXX, hYY]
  have hcos : ((Real.cos (2 * ω * t) : ℝ) : ℂ)
      = ((Real.cos (ω * t) : ℝ) : ℂ) * ((Real.cos (ω * t) : ℝ) : ℂ)
        - ((Real.sin (ω * t) : ℝ) : ℂ) * ((Real.sin (ω * t) : ℝ) : ℂ) := by
    rw [show (2 * ω * t : ℝ) = ω * t + ω * t from by ring, Real.cos_add]
    push_cast
    ring
  have hsin : ((Real.sin (2 * ω * t) : ℝ) : ℂ)
      = 2 * ((Real.sin (ω * t) : ℝ) : ℂ) * ((Real.cos (ω * t) : ℝ) : ℂ) := by
    rw [show (2 * ω * t : ℝ) = ω * t + ω * t from by ring, Real.sin_add]
    push_cast
    ring
  rw [hcos, hsin, smul_smul]
  exact pair_tail n ((Real.cos (ω * t) : ℝ) : ℂ) ((Real.sin (ω * t) : ℝ) : ℂ)
    ((-1 : ℂ) ^ ((i : ℕ) + 1)) hne hr

end UnbiasedTDS22.C010.InteractionPictureSpin.Proof

/-- Examples, Eq. (13) (p. 4): proves the exact interaction-picture spin Hamiltonian identity e^{i H₀ t} H_int e^{-i H₀ t} = (J/2)(cos(2ωt) G₁ + sin(2ωt) G₂) for all n, J, ω, t. -/
public theorem QatlibQuantumSimulation.UnbiasedTDS22.interaction_picture_spin_eq13 : UnbiasedTDS22.C010.InteractionPictureSpin.Candidate := by
  intro n J ω t
  unfold UnbiasedTDS22.C010.InteractionPictureSpin.spinInteraction
    UnbiasedTDS22.C010.InteractionPictureSpin.spinG1 UnbiasedTDS22.C010.InteractionPictureSpin.spinG2
    UnbiasedTDS22.C010.InteractionPictureSpin.pairSum
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [smul_add, smul_smul, smul_smul, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : (k : ℕ) + 1 < n
  · simp only [dite_eq_left hk]
    rw [UnbiasedTDS22.C010.InteractionPictureSpin.Proof.pair_conj n ω t k hk]
    simp only [smul_add, smul_smul, mul_assoc]
  · simp only [dite_eq_right hk]
    simp
