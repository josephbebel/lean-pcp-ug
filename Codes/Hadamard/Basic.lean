import Mathlib.Algebra.BigOperators.Field
import Codes.ListDecoding.LocalDecoding

/-!
# Hadamard and quadratic Hadamard encodings

This file formalizes the Hadamard and quadratic Hadamard encodings of Dinur–Harsha–Kindler
(DHK), *Polynomially low error PCPs with polyloglog n queries via modular composition*,
Definitions 6.1 and 6.2, together with the algebra used in the completeness and soundness proofs
of DHK's quadratic-Hadamard decodable PCP (Theorem 5.3, proved in Section 6.2), and the agreement
bounds of both codes over a finite field.

The paper defines the Hadamard encoding of `a : F^m` by
`h(α) = ∑ i, α_i a_i`, and defines the quadratic Hadamard encoding `QH_a`
as the Hadamard encoding of `a ∘ (a ⊗ a)`.  We use the coordinate type
`ι ⊕ (ι × ι)` for `m + m^2`.

## Main results

* `quadraticHadamard_mulTest`, `quadraticHadamard_polynomialQuery`: an honest quadratic
  Hadamard word passes the multiplication test and evaluates the checked quadratic polynomial.
* `linearHadamard_mulTest_defect`: for a linear word, the multiplication-test expression is the
  double sum of the quadratic-coordinate defects.
* `hadamard_agreement_eventProb`, `quadraticHadamard_agreement_eventProb`: two distinct
  codewords agree on exactly a `1 / |K|` fraction of queries.
* `quadraticHadamard_decodeFailure_prob_le_two_mul_tau`: DHK Claim 2.3 for the quadratic
  Hadamard code.
-/

namespace Codes

open scoped BigOperators

noncomputable section

-- `eventProb_equiv` and `sum_eventProb_eq_one_of_unique` come from `Probability.Events.Basic`.

namespace Hadamard
open Probability

variable {ι κ K : Type*}

/-- Standard coordinate vector. -/
def basisVector [DecidableEq ι] [Zero K] [One K] (i : ι) : ι → K :=
  fun j => if j = i then 1 else 0

/--
The Hadamard encoding of `a` (DHK Definition 6.1) evaluated at the query `α`:
`h(α) = ∑ i, α_i a_i`.
-/
def hadamard [Fintype ι] [Semiring K] (a : ι → K) (α : ι → K) : K :=
  ∑ i : ι, α i * a i

/-- Coordinate evaluation for the Hadamard encoding, matching `h(e_i)=a_i`. -/
theorem hadamard_basisVector [Fintype ι] [DecidableEq ι] [Semiring K]
    (a : ι → K) (i : ι) :
    hadamard a (basisVector (K := K) i) = a i := by
  unfold hadamard basisVector
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _hj hji
    simp [hji]
  · intro hi
    simp at hi

/-- Coordinate type for the quadratic Hadamard vector `a ∘ (a ⊗ a)`. -/
abbrev QuadraticIndex (ι : Type*) := ι ⊕ (ι × ι)

/--
The vector `a ∘ (a ⊗ a)` whose Hadamard encoding is the quadratic Hadamard encoding of `a`
(DHK Definition 6.2).
-/
def quadraticHadamardVector [Mul K] (a : ι → K) : QuadraticIndex ι → K
  | Sum.inl i => a i
  | Sum.inr ij => a ij.1 * a ij.2

/-- The quadratic Hadamard encoding `QH_a`. -/
def quadraticHadamard [Fintype ι] [Semiring K]
    (a : ι → K) (α : QuadraticIndex ι → K) : K :=
  hadamard (quadraticHadamardVector a) α

/--
The first coordinate identity after the paper's quadratic Hadamard definition:
`QH_a(e_i)=a_i`.
-/
theorem quadraticHadamard_left_basis [Fintype ι] [DecidableEq ι] [Semiring K]
    (a : ι → K) (i : ι) :
    quadraticHadamard a (basisVector (K := K) (Sum.inl i : QuadraticIndex ι)) = a i := by
  unfold quadraticHadamard
  rw [hadamard_basisVector]
  rfl

/--
The product-coordinate identity after the paper's quadratic Hadamard
definition: `QH_a(e_{i,j})=a_i a_j`.
-/
theorem quadraticHadamard_pair_basis [Fintype ι] [DecidableEq ι] [Semiring K]
    (a : ι → K) (i j : ι) :
    quadraticHadamard a (basisVector (K := K) (Sum.inr (i, j) : QuadraticIndex ι)) =
      a i * a j := by
  unfold quadraticHadamard
  rw [hadamard_basisVector]
  rfl

theorem quadraticHadamardVector_injective [Mul K] :
    Function.Injective (quadraticHadamardVector (ι := ι) (K := K)) := by
  intro a b h
  funext i
  exact congrFun h (Sum.inl i)

/--
The query `u_1 = ∑ i, β_i e_i` of the multiplication test in DHK's quadratic-Hadamard
decoder.
-/
def linearQuery [Zero K] (β : ι → K) : QuadraticIndex ι → K
  | Sum.inl i => β i
  | Sum.inr _ => 0

/--
The query `u_3 = ∑ i j, β_i γ_j e_{ij}` of the multiplication test in DHK's
quadratic-Hadamard decoder.
-/
def productQuery [Zero K] [Mul K] (β γ : ι → K) : QuadraticIndex ι → K
  | Sum.inl _ => 0
  | Sum.inr ij => β ij.1 * γ ij.2

/--
The query `z = ∑ i, α_i e_i + ∑ i j, α_{ij} e_{ij}` of DHK's quadratic-Hadamard decoder,
formed from the linear and quadratic coefficients of a quadratic polynomial checked by the
initial verifier `V_0`.
-/
def quadraticPolynomialQuery [Zero K]
    (lin : ι → K) (quad : ι × ι → K) : QuadraticIndex ι → K
  | Sum.inl i => lin i
  | Sum.inr ij => quad ij

/--
The quadratic polynomial value represented by the coefficients in
`quadraticPolynomialQuery`, including the constant term.
-/
def quadraticPolynomialEval [Fintype ι] [Semiring K]
    (constant : K) (lin : ι → K) (quad : ι × ι → K) (a : ι → K) : K :=
  constant + (∑ i : ι, lin i * a i) +
    ∑ ij : ι × ι, quad ij * (a ij.1 * a ij.2)

/--
Evaluation of a Hadamard-encoded vector on the paper's linear multiplication
test query `u_1`.
-/
theorem hadamard_linearQuery [Fintype ι] [Semiring K]
    (w : QuadraticIndex ι → K) (β : ι → K) :
    hadamard w (linearQuery β) = ∑ i : ι, β i * w (Sum.inl i) := by
  unfold hadamard linearQuery
  rw [Fintype.sum_sum_type]
  simp

/--
Evaluation of a Hadamard-encoded vector on the paper's product multiplication
test query `u_3`.
-/
theorem hadamard_productQuery [Fintype ι] [Semiring K]
    (w : QuadraticIndex ι → K) (β γ : ι → K) :
    hadamard w (productQuery β γ) =
      ∑ ij : ι × ι, β ij.1 * γ ij.2 * w (Sum.inr ij) := by
  unfold hadamard productQuery
  rw [Fintype.sum_sum_type]
  simp

/--
Finite product expansion used by the quadratic-Hadamard multiplication test.
It is the algebra behind the paper's line
`B(u_1)B(u_2) - B(u_3) = ∑ β_i γ_j (...)`.
-/
theorem pair_sum_eq_product [Fintype ι] [CommSemiring K]
    (a β γ : ι → K) :
    (∑ x : ι × ι, β x.1 * γ x.2 * (a x.1 * a x.2)) =
      (∑ i : ι, β i * a i) * ∑ i : ι, γ i * a i := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  ring

/--
For an honest quadratic-Hadamard word, the paper's linear query `u_1` evaluates
to the ordinary Hadamard value on the first-coordinate block.
-/
theorem quadraticHadamard_linearQuery [Fintype ι] [Semiring K]
    (a β : ι → K) :
    quadraticHadamard a (linearQuery β) = hadamard a β := by
  unfold quadraticHadamard hadamard linearQuery quadraticHadamardVector
  rw [Fintype.sum_sum_type]
  simp

/--
For an honest quadratic-Hadamard word, the paper's product query `u_3`
evaluates to the product of the two ordinary Hadamard values.
-/
theorem quadraticHadamard_productQuery [Fintype ι] [CommSemiring K]
    (a β γ : ι → K) :
    quadraticHadamard a (productQuery β γ) = hadamard a β * hadamard a γ := by
  unfold quadraticHadamard hadamard productQuery quadraticHadamardVector
  rw [Fintype.sum_sum_type]
  simp
  exact pair_sum_eq_product a β γ

/--
Perfect completeness of DHK's quadratic-Hadamard decoder, multiplication test: an honest
quadratic-Hadamard encoding satisfies `QH_a(u_1) QH_a(u_2) = QH_a(u_3)`.
-/
theorem quadraticHadamard_mulTest [Fintype ι] [CommSemiring K]
    (a β γ : ι → K) :
    quadraticHadamard a (linearQuery β) * quadraticHadamard a (linearQuery γ) =
      quadraticHadamard a (productQuery β γ) := by
  rw [quadraticHadamard_linearQuery, quadraticHadamard_linearQuery,
    quadraticHadamard_productQuery]

/--
Perfect completeness of DHK's quadratic-Hadamard decoder, polynomial check: the constant term
plus the quadratic Hadamard value at the query `z` equals the value at `a` of the quadratic
polynomial checked by `V_0`.
-/
theorem quadraticHadamard_polynomialQuery [Fintype ι] [Semiring K]
    (constant : K) (lin : ι → K) (quad : ι × ι → K) (a : ι → K) :
    constant + quadraticHadamard a (quadraticPolynomialQuery lin quad) =
      quadraticPolynomialEval constant lin quad a := by
  unfold quadraticHadamard quadraticPolynomialQuery quadraticPolynomialEval
    hadamard quadraticHadamardVector
  rw [Fintype.sum_sum_type]
  simp [add_assoc]

/--
Embed a quadratic-Hadamard query for the input block into the
quadratic-Hadamard query space of a larger proof string `input ∘ tail`.
This is the formal version of the perfect-completeness paragraph saying that
the `QH` encoding of `π = a ∘ b ∘ s` contains the `QH` encoding of `a`.
-/
def liftInputQuadraticQuery [Zero K]
    (j : QuadraticIndex ι → K) : QuadraticIndex (ι ⊕ κ) → K
  | Sum.inl (Sum.inl i) => j (Sum.inl i)
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr (Sum.inl i, Sum.inl i') => j (Sum.inr (i, i'))
  | Sum.inr _ => 0

/--
Perfect completeness of DHK's quadratic-Hadamard decoder, output identity:
the lifted input query has the same value on the full proof's
quadratic-Hadamard encoding as the original query has on the input's
quadratic-Hadamard encoding.
-/
theorem quadraticHadamard_liftInputQuadraticQuery
    [Fintype ι] [Fintype κ] [Semiring K]
    (a : ι → K) (tail : κ → K) (j : QuadraticIndex ι → K) :
    quadraticHadamard (Sum.elim a tail) (liftInputQuadraticQuery j) =
      quadraticHadamard a j := by
  unfold quadraticHadamard hadamard liftInputQuadraticQuery quadraticHadamardVector
  rw [Fintype.sum_sum_type]
  simp
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_sum_type]
  simp
  rw [Fintype.sum_prod_type (fun x : ι × ι => j (Sum.inr x) * (a x.1 * a x.2))]

/--
The algebraic converse used in DHK Lemma 6.12 (soundness against linear words): if every
quadratic coordinate equals the product of its two linear coordinates, then the
word is exactly a quadratic-Hadamard vector.
-/
theorem quadraticHadamardVector_ext_of_pair_consistent [Mul K]
    {w : QuadraticIndex ι → K}
    (h : ∀ i j, w (Sum.inr (i, j)) = w (Sum.inl i) * w (Sum.inl j)) :
    w = quadraticHadamardVector (fun i => w (Sum.inl i)) := by
  funext q
  cases q with
  | inl i => rfl
  | inr ij => exact h ij.1 ij.2

/--
DHK Lemma 6.12 (soundness against linear words), algebraic part: if a word is not the
quadratic-Hadamard vector of its first-coordinate block, then some quadratic coordinate `(i, j)`
differs from the product of the linear coordinates `i` and `j`.
-/
theorem exists_pair_mismatch_of_ne_quadraticHadamardVector [Mul K]
    {w : QuadraticIndex ι → K}
    (hneq : w ≠ quadraticHadamardVector (fun i => w (Sum.inl i))) :
    ∃ i j, w (Sum.inr (i, j)) ≠ w (Sum.inl i) * w (Sum.inl j) := by
  by_contra hnone
  apply hneq
  apply quadraticHadamardVector_ext_of_pair_consistent
  intro i j
  by_contra hbad
  exact hnone ⟨i, j, hbad⟩

/--
The multiplication-defect identity in DHK Lemma 6.12 (soundness against linear words):
for a linear Hadamard word `B(x)=⟨w,x⟩`, the test expression
`B(u_1)B(u_2)-B(u_3)` is the double sum of the pairwise quadratic-coordinate
defects.
-/
theorem linearHadamard_mulTest_defect [Fintype ι] [CommRing K]
    (w : QuadraticIndex ι → K) (β γ : ι → K) :
    hadamard w (linearQuery β) * hadamard w (linearQuery γ) -
        hadamard w (productQuery β γ) =
      ∑ ij : ι × ι, β ij.1 * γ ij.2 *
        (w (Sum.inl ij.1) * w (Sum.inl ij.2) - w (Sum.inr ij)) := by
  rw [hadamard_linearQuery, hadamard_linearQuery, hadamard_productQuery]
  rw [← pair_sum_eq_product (a := fun i => w (Sum.inl i)) (β := β) (γ := γ)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ij _hij
  ring

/-- Updating one query coordinate shifts the Hadamard value by the expected amount. -/
theorem hadamard_update_add [Fintype ι] [DecidableEq ι] [CommRing K]
    (c x : ι → K) (i : ι) (d : K) :
    hadamard c (Function.update x i (x i + d)) = hadamard c x + d * c i := by
  unfold hadamard
  calc
    (∑ j, Function.update x i (x i + d) j * c j)
        = ∑ j, (x j * c j + if j = i then d * c i else 0) := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          by_cases hji : j = i
          · subst j
            simp [Function.update]
            ring
          · simp [Function.update, hji]
    _ = (∑ j, x j * c j) + ∑ j, (if j = i then d * c i else 0) := by
          rw [← Finset.sum_add_distrib]
    _ = (∑ j, x j * c j) + d * c i := by
          simp

/-- Translation of a single coordinate of the Hadamard query space. -/
def coordinateShiftEquiv [DecidableEq ι] [AddGroup K]
    (i : ι) (d : K) : (ι → K) ≃ (ι → K) where
  toFun x := Function.update x i (x i + d)
  invFun x := Function.update x i (x i - d)
  left_inv x := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [Function.update]
    · simp [Function.update, hji]
  right_inv x := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [Function.update]
    · simp [Function.update, hji]

/-- Every fiber of a nonzero finite-field linear form has the same probability. -/
theorem linearFiber_eventProb_eq [Fintype ι] [DecidableEq ι] [Field K]
    [Fintype K] (c : ι → K) {i : ι} (hi : c i ≠ 0) (t u : K) :
    eventProb (fun x : ι → K => hadamard c x = t) =
      eventProb (fun x : ι → K => hadamard c x = u) := by
  let d : K := (u - t) / c i
  refine eventProb_equiv (coordinateShiftEquiv i d)
    (fun x : ι → K => hadamard c x = t)
    (fun x : ι → K => hadamard c x = u) ?_
  intro x
  constructor
  · intro hx
    dsimp [coordinateShiftEquiv]
    rw [hadamard_update_add, hx]
    dsimp [d]
    field_simp [hi]
    ring
  · intro hx
    dsimp [coordinateShiftEquiv] at hx
    rw [hadamard_update_add] at hx
    dsimp [d] at hx
    field_simp [hi] at hx
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at hx
    ring_nf at hx ⊢
    exact hx

/-- A nonzero finite-field linear form is uniform on the field. -/
theorem linearFiber_eventProb [Fintype ι] [DecidableEq ι] [Field K]
    [Fintype K] [DecidableEq K]
    (c : ι → K) {i : ι} (hi : c i ≠ 0) (t : K) :
    eventProb (fun x : ι → K => hadamard c x = t) =
      1 / (Fintype.card K : ℝ) := by
  let p : ℝ := eventProb (fun x : ι → K => hadamard c x = t)
  have hsum := sum_eventProb_eq_one_of_unique (fun x : ι → K => hadamard c x)
  have hall : ∀ u : K,
      eventProb (fun x : ι → K => hadamard c x = u) = p := by
    intro u
    dsimp [p]
    exact (linearFiber_eventProb_eq c hi t u).symm
  have hsum' :
      (∑ u : K, eventProb (fun x : ι → K => hadamard c x = u)) =
        (Fintype.card K : ℝ) * p := by
    simp [hall, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card K : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [hsum'] at hsum
  change p = 1 / (Fintype.card K : ℝ)
  field_simp [hcard]
  nlinarith [hsum]

theorem hadamard_sub [Fintype ι] [CommRing K] (a b α : ι → K) :
    hadamard (fun i => a i - b i) α = hadamard a α - hadamard b α := by
  unfold hadamard
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/--
Hadamard distance over a finite field: two distinct messages agree on exactly
`1 / |K|` of Hadamard queries.
-/
theorem hadamard_agreement_eventProb [Fintype ι] [DecidableEq ι] [Field K]
    [Fintype K] [DecidableEq K]
    {a b : ι → K} (hab : a ≠ b) :
    eventProb (fun α : ι → K => hadamard a α = hadamard b α) =
      1 / (Fintype.card K : ℝ) := by
  classical
  have hdiff : ∃ i : ι, a i - b i ≠ 0 := by
    by_contra hnone
    apply hab
    funext i
    have hi : a i - b i = 0 := by
      by_contra hi
      exact hnone ⟨i, hi⟩
    exact sub_eq_zero.mp hi
  rcases hdiff with ⟨i, hi⟩
  have hprob := linearFiber_eventProb (c := fun i => a i - b i) (i := i) hi (0 : K)
  have hevent :
      (fun α : ι → K => hadamard a α = hadamard b α) =
        (fun α : ι → K => hadamard (fun i => a i - b i) α = 0) := by
    funext α
    apply propext
    rw [hadamard_sub]
    constructor
    · intro h
      rw [h]
      simp
    · intro h
      exact sub_eq_zero.mp h
  rw [hevent]
  exact hprob

/--
Quadratic Hadamard distance over a finite field.  This is the same Hadamard
distance applied to the vector `a ∘ (a ⊗ a)`, using the first coordinates to
separate distinct `a`.
-/
theorem quadraticHadamard_agreement_eventProb [Fintype ι] [DecidableEq ι] [Field K]
    [Fintype K] [DecidableEq K]
    {a b : ι → K} (hab : a ≠ b) :
    eventProb (fun α : QuadraticIndex ι → K => quadraticHadamard a α = quadraticHadamard b α) =
      1 / (Fintype.card K : ℝ) := by
  exact hadamard_agreement_eventProb
    (ι := QuadraticIndex ι) (K := K)
    (a := quadraticHadamardVector a) (b := quadraticHadamardVector b)
    (fun h => hab (quadraticHadamardVector_injective h))

/-- Distinct Hadamard codewords over a finite field `K` agree on at most a `1 / |K|` fraction
of queries (`Agreement.CodeAgreementAtMost`). -/
theorem hadamard_codeAgreementAtMost [Fintype ι] [DecidableEq ι] [Field K]
    [Fintype K] [DecidableEq K] :
    Agreement.CodeAgreementAtMost
      (fun a : ι → K => fun α : ι → K => hadamard a α)
      (1 / (Fintype.card K : ℝ)) := by
  intro a b hab
  exact le_of_eq (hadamard_agreement_eventProb hab)

/-- Distinct quadratic Hadamard codewords over a finite field `K` agree on at most a `1 / |K|`
fraction of queries (`Agreement.CodeAgreementAtMost`). -/
theorem quadraticHadamard_codeAgreementAtMost [Fintype ι] [DecidableEq ι] [Field K]
    [Fintype K] [DecidableEq K] :
    Agreement.CodeAgreementAtMost
      (fun a : ι → K => fun α : QuadraticIndex ι → K => quadraticHadamard a α)
      (1 / (Fintype.card K : ℝ)) := by
  intro a b hab
  exact le_of_eq (quadraticHadamard_agreement_eventProb hab)

/--
DHK Claim 2.3 for the quadratic Hadamard code, with the parameter choice of Remark 2.4: if
`0 < τ ≤ 1` and `τ³ = 4 / |K|`, then for any received word `w` and message `y`, local decoding
of `w` fails against `QH_y` with probability at most `2τ`.
-/
theorem quadraticHadamard_decodeFailure_prob_le_two_mul_tau
    [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]
    (w : (QuadraticIndex ι → K) → K) (τ : ℝ) (y : ι → K)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hcube : τ ^ 3 = 4 * (1 / (Fintype.card K : ℝ))) :
    eventProb
        (fun α : QuadraticIndex ι → K =>
          Agreement.DecodeFailureAgainst
            (fun a : ι → K => fun α : QuadraticIndex ι → K => quadraticHadamard a α)
            w τ y α)
      ≤ 2 * τ := by
  exact Agreement.decodeFailure_prob_le_two_mul_tau_of_tau_cube
    (E := fun a : ι → K => fun α : QuadraticIndex ι → K => quadraticHadamard a α)
    (w := w) (τ := τ) (μ := 1 / (Fintype.card K : ℝ)) (y := y)
    hτ0 hτ1 hcube quadraticHadamard_codeAgreementAtMost

end Hadamard

end

end Codes
