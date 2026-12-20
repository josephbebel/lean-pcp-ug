import PCP.DFKRS.Foundations
import Probability.Events.Basic
import PCP.Composition.PaperSoundness
import PCP.LinearAlgebra.DualCounting
import PCP.ABSSW.BooleanBLR
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Degree-bounded Hadamard encoding (Section 3.3 and Appendix B)

Section 3.3 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple algebraic proof of the
PCP theorem* (ECCC TR26-134). The degree-`r` Hadamard encoding of a binary vector `x`
(Definition 3.5) is the table of values `Q(x)` of all binary polynomials `Q` of total degree at
most `r`. This file develops its algebra and its test.

## Main results

* `degreeHadamardEncode_iff_syntactic`: Claim 3.9, a table is a codeword if and only if it is
  additive, maps `1` to `1`, and respects the admissible products.
* `degreeHadamardEncodeFunction_eventProb`, `homogeneousHadamardEncodeFunction_eventProb`:
  the two equalities of Observation 3.8 (encoding halves relative distance).
* `degreeHadamardTest_soundness`, `degreeHadamardTest_degreeOne_soundness`,
  `degreeHadamardTest_joint_soundness`: Lemma 3.10 for Algorithm 3 (HadTest) at the threshold
  `1 / 20`, proved along Appendix B (BLR linearity testing followed by a degree induction).
* `degreeHadamardEncode_affineQueryLift`: Claim 3.7, a binary affine query of `P(lambda)` is
  a degree-bounded query of the binary coordinates of `lambda`.
-/

namespace PCP.ABSSW
section

open scoped BigOperators

noncomputable section

local instance : Fact (1 < (2 : Nat)) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem coeff_fintype_sum {α : Type*} [Fintype α] {σ : Type*}
    {R : Type*} [CommSemiring R] (f : α → MvPolynomial σ R) :
    (∑ a, f a).coeff = ∑ a, (f a).coeff := by
  exact AddMonoidAlgebra.coeff_sum (s := Finset.univ) (f := f)

/-- Two distinct bits sum to one. -/
theorem zmod2_add_eq_one_of_ne (a b : ZMod 2) (hab : a ≠ b) : a + b = 1 := by
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · decide
  · decide
  · exact (hab rfl).elim

/-- Over `ZMod 2`, a zero sum has equal summands. -/
theorem zmod2_eq_of_add_eq_zero (a b : ZMod 2) (hab : a + b = 0) : a = b := by
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add]
  exact hab

/-- The degree-`r` Boolean-polynomial queries in Definition 3.5. -/
abbrev DegreeHadamardQuery (t r : ℕ) : Type :=
  MvPolynomial.restrictTotalDegree (Fin t) (ZMod 2) r

/-- The exponent vectors of the monomials available to a degree-`r` query. -/
abbrev DegreeHadamardMonomial (t r : ℕ) : Type :=
  {d : Fin t →₀ ℕ // d.sum (fun _ e => e) ≤ r}

/-- A bounded exponent vector is encoded coordinatewise with entries below
`r + 1`. -/
def degreeHadamardMonomialCoordinates (t r : ℕ) :
    DegreeHadamardMonomial t r → Fin t → Fin (r + 1) :=
  fun d i => ⟨d.1 i, Nat.lt_succ_of_le <| by
    by_cases h : d.1 i = 0
    · simp [h]
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) <|
        Finsupp.mem_support_iff.mpr h).trans d.2⟩

/-- The coordinatewise bounded-vector representation is injective. -/
theorem degreeHadamardMonomialCoordinates_injective (t r : ℕ) :
    Function.Injective (degreeHadamardMonomialCoordinates t r) := by
  intro d e h
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  simpa [degreeHadamardMonomialCoordinates] using congrArg Fin.val (congrFun h i)

/-- A concrete finite enumeration of the bounded monomial set. -/
@[instance_reducible] noncomputable def degreeHadamardMonomialFintype (t r : ℕ) :
    Fintype (DegreeHadamardMonomial t r) :=
  let : Finite (DegreeHadamardMonomial t r) :=
    Finite.of_injective (degreeHadamardMonomialCoordinates t r)
      (degreeHadamardMonomialCoordinates_injective t r)
  Fintype.ofFinite _

/-- A finite enumeration of Definition 3.5's query space, obtained from the
paper's bounded monomial set and its binary coefficient functions. -/
@[instance_reducible] noncomputable def degreeHadamardQueryFintype (t r : ℕ) :
    Fintype (DegreeHadamardQuery t r) := by
  letI : Fintype (DegreeHadamardMonomial t r) := degreeHadamardMonomialFintype t r
  let : Finite ↑({d : Fin t →₀ ℕ | d.sum (fun _ e => e) ≤ r} : Set (Fin t →₀ ℕ)) :=
    Fintype.finite (degreeHadamardMonomialFintype t r)
  letI : Fintype ↑({d : Fin t →₀ ℕ | d.sum (fun _ e => e) ≤ r} : Set (Fin t →₀ ℕ)) :=
    Fintype.ofFinite _
  change Fintype (MvPolynomial.restrictSupport (ZMod 2)
    {d : Fin t →₀ ℕ | d.sum (fun _ e => e) ≤ r})
  let e : MvPolynomial.restrictSupport (ZMod 2)
      {d : Fin t →₀ ℕ | d.sum (fun _ e => e) ≤ r} ≃
      (↑({d : Fin t →₀ ℕ | d.sum (fun _ e => e) ≤ r} : Set (Fin t →₀ ℕ)) → ZMod 2) :=
    (MvPolynomial.basisRestrictSupport (R := ZMod 2)
      {d : Fin t →₀ ℕ | d.sum (fun _ e => e) ≤ r}).equivFun
  exact Fintype.ofEquiv _ e.symm

/-- The degree-`r` query space has one binary coefficient for each bounded
monomial.  This is the exact finite-coordinate count used by the
Algorithm-8 proof-size calculation. -/
theorem card_degreeHadamardQuery (t r : ℕ) :
    letI : Fintype (DegreeHadamardMonomial t r) := degreeHadamardMonomialFintype t r
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Fintype.card (DegreeHadamardQuery t r) =
      2 ^ Fintype.card (DegreeHadamardMonomial t r) := by
  let : Fintype (DegreeHadamardMonomial t r) := degreeHadamardMonomialFintype t r
  let : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let : Fintype ↑({d : Fin t →₀ ℕ | d.sum (fun _ e => e) ≤ r} : Set (Fin t →₀ ℕ)) :=
    degreeHadamardMonomialFintype t r
  let e : DegreeHadamardQuery t r ≃
      (DegreeHadamardMonomial t r → ZMod 2) := by
    change MvPolynomial.restrictSupport (ZMod 2)
      {d : Fin t →₀ ℕ | d.sum (fun _ e => e) ≤ r} ≃
        (DegreeHadamardMonomial t r → ZMod 2)
    exact (MvPolynomial.basisRestrictSupport (R := ZMod 2)
      {d : Fin t →₀ ℕ | d.sum (fun _ e => e) ≤ r}).equivFun.toEquiv
  rw [Fintype.card_congr e]
  simp

/-- Definition 3.5: evaluate every degree-`r` Boolean polynomial at `x`. -/
def degreeHadamardEncode {t r : ℕ} (x : Fin t → ZMod 2) :
    DegreeHadamardQuery t r → ZMod 2 :=
  fun R => MvPolynomial.eval x R.1

/-- Definition 3.5 specialized along the paper's fixed binary coordinate map
`rho : F → (Fin t → ZMod 2)`. -/
def degreeHadamardEncodeField {F : Type*} {t r : ℕ}
    (rho : F → Fin t → ZMod 2) (u : F) : DegreeHadamardQuery t r → ZMod 2 :=
  degreeHadamardEncode (rho u)

/-- Definition 3.6: encode every value of a function independently. -/
def degreeHadamardEncodeFunction {A : Type*} {t r : ℕ}
    (f : A → Fin t → ZMod 2) : A → DegreeHadamardQuery t r → ZMod 2 :=
  fun a => degreeHadamardEncode (f a)

/-- The closest degree-Hadamard codeword coordinate vector for one received
table, chosen by finite disagreement cardinality. -/
noncomputable def degreeHadamardNearestPoint {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2) : Fin t → ZMod 2 :=
  letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  Classical.choose (Finite.exists_min fun x : Fin t → ZMod 2 =>
    Fintype.card {Q : DegreeHadamardQuery t r // H Q ≠ degreeHadamardEncode x Q})

/-- The chosen nearest coordinate vector minimizes disagreement cardinality
against every degree-Hadamard codeword. -/
theorem degreeHadamardNearestPoint_card_le {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2) (x : Fin t → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Fintype.card {Q : DegreeHadamardQuery t r //
      H Q ≠ degreeHadamardEncode (degreeHadamardNearestPoint H) Q} ≤
      Fintype.card {Q : DegreeHadamardQuery t r // H Q ≠ degreeHadamardEncode x Q} := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  exact Classical.choose_spec (Finite.exists_min fun y : Fin t → ZMod 2 =>
    Fintype.card {Q : DegreeHadamardQuery t r // H Q ≠ degreeHadamardEncode y Q}) x

/-- The nearest degree-Hadamard codeword also minimizes normalized full-query
disagreement probability. -/
theorem degreeHadamardNearestPoint_eventProb_le {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2) (x : Fin t → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
      H Q ≠ degreeHadamardEncode (degreeHadamardNearestPoint H) Q) ≤
      Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
        H Q ≠ degreeHadamardEncode x Q) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  classical
  let _ : Fintype {Q : DegreeHadamardQuery t r //
    H Q ≠ degreeHadamardEncode (degreeHadamardNearestPoint H) Q} := Subtype.fintype _
  let _ : Fintype {Q : DegreeHadamardQuery t r //
    H Q ≠ degreeHadamardEncode x Q} := Subtype.fintype _
  rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div,
    PCP.DFKRS.DHK.eventProb_eq_card_filter_div]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast degreeHadamardNearestPoint_card_le H x)
    (Nat.cast_nonneg _)

/-- The homogeneous linear queries in the second equality of Observation 3.8,
represented by their binary coefficient vectors. -/
abbrev HomogeneousHadamardQuery (t : ℕ) := Fin t → ZMod 2

/-- Evaluation of the homogeneous linear query `L` at a binary point `x`. -/
def homogeneousHadamardEncode {t : ℕ}
    (x : Fin t → ZMod 2) (L : HomogeneousHadamardQuery t) : ZMod 2 :=
  ∑ i : Fin t, L i * x i

/-- View a homogeneous degree-one query as an element of the degree-`r`
Hadamard query space. -/
def homogeneousHadamardDegreeQuery {t r : ℕ} (hr : 1 ≤ r)
    (L : HomogeneousHadamardQuery t) : DegreeHadamardQuery t r :=
  ⟨∑ i : Fin t, MvPolynomial.C (L i) * MvPolynomial.X i, by
    rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    apply Finset.sup_le
    intro i hi
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    simpa using hr⟩

/-- The degree-`r` Hadamard table at an included homogeneous query is the
ordinary homogeneous linear evaluation. -/
theorem degreeHadamardEncode_homogeneousHadamardDegreeQuery {t r : ℕ}
    (hr : 1 ≤ r) (x : Fin t → ZMod 2) (L : HomogeneousHadamardQuery t) :
    degreeHadamardEncode x (homogeneousHadamardDegreeQuery hr L) =
      homogeneousHadamardEncode x L := by
  simp [degreeHadamardEncode, homogeneousHadamardDegreeQuery,
    homogeneousHadamardEncode]

/-- A homogeneous coefficient vector, interpreted after a fixed binary basis,
as an additive query on field elements. -/
def homogeneousHadamardFieldAddHom {F : Type*} [AddCommMonoid F]
    [Module (ZMod 2) F] {t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (L : HomogeneousHadamardQuery t) : F →+ (ZMod 2) where
  toFun x := homogeneousHadamardEncode (basis.repr x) L
  map_zero' := by
    simp [homogeneousHadamardEncode]
  map_add' x y := by
    change (∑ i : Fin t, L i * (basis.repr (x + y)) i) = _
    rw [map_add]
    unfold homogeneousHadamardEncode
    simp_rw [Finsupp.add_apply, mul_add]
    rw [Finset.sum_add_distrib]

/-- Evaluating the homogeneous field query is exactly evaluation of the
homogeneous coefficient vector after the basis coordinate map. -/
@[simp] theorem homogeneousHadamardFieldAddHom_apply {F : Type*} [AddCommMonoid F]
    [Module (ZMod 2) F] {t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (L : HomogeneousHadamardQuery t) (x : F) :
    homogeneousHadamardFieldAddHom basis L x =
      homogeneousHadamardEncode (basis.repr x) L := rfl

/-- The homogeneous binary query as a `ZMod 2`-linear functional on field
elements through the chosen basis. -/
def homogeneousHadamardFieldLinear {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {t : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (L : HomogeneousHadamardQuery t) : F →ₗ[ZMod 2] ZMod 2 :=
  (PCP.FiniteLinearAlgebra.piDualEquiv (Fin t) (ZMod 2) L).comp
    basis.equivFun.toLinearMap

/-- The linear-functional and additive-query presentations agree. -/
theorem homogeneousHadamardFieldLinear_apply {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (L : HomogeneousHadamardQuery t) (x : F) :
    homogeneousHadamardFieldLinear basis L x =
      homogeneousHadamardFieldAddHom basis L x := by
  simp [homogeneousHadamardFieldLinear, homogeneousHadamardFieldAddHom,
    homogeneousHadamardEncode, PCP.FiniteLinearAlgebra.piDualEquiv_apply_apply,
    mul_comm]

/-- The homogeneous query which first multiplies its field input by `eta` and
then applies `L`.  This is the coefficient-scaled query required by the
randomized barycentric syntax check. -/
def homogeneousHadamardQueryFieldMul {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {t : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (eta : F) (L : HomogeneousHadamardQuery t) : HomogeneousHadamardQuery t :=
  fun i => homogeneousHadamardFieldLinear basis L (eta * basis i)

/-- A coefficient-scaled homogeneous query evaluates the correspondingly
scaled field element. -/
theorem homogeneousHadamardEncode_basis_fieldMulQuery {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (eta x : F) (L : HomogeneousHadamardQuery t) :
    homogeneousHadamardEncode (basis.repr x)
      (homogeneousHadamardQueryFieldMul basis eta L) =
        homogeneousHadamardFieldAddHom basis L (eta * x) := by
  let lin : F →ₗ[ZMod 2] ZMod 2 :=
    (homogeneousHadamardFieldLinear basis L).comp (LinearMap.mulLeft (ZMod 2) eta)
  have hlin : lin x = ∑ i : Fin t, basis.equivFun x i • lin (basis i) := by
    calc
      lin x = lin (∑ i : Fin t, basis.equivFun x i • basis i) := by
        rw [basis.sum_equivFun]
      _ = ∑ i : Fin t, lin (basis.equivFun x i • basis i) := by
        rw [map_sum]
      _ = ∑ i : Fin t, basis.equivFun x i • lin (basis i) := by
        simp
  calc
    homogeneousHadamardEncode (basis.repr x)
        (homogeneousHadamardQueryFieldMul basis eta L) =
        ∑ i : Fin t, lin (basis i) * basis.equivFun x i := by
          simp [homogeneousHadamardEncode, homogeneousHadamardQueryFieldMul, lin]
    _ = ∑ i : Fin t, basis.equivFun x i • lin (basis i) := by
      simp [smul_eq_mul, mul_comm]
    _ = lin x := hlin.symm
    _ = homogeneousHadamardFieldAddHom basis L (eta * x) := by
      exact homogeneousHadamardFieldLinear_apply basis L (eta * x)

/-- Coefficient-scaled homogeneous queries compose by multiplying their field
coefficients. -/
theorem homogeneousHadamardQueryFieldMul_mul {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (a b : F) (L : HomogeneousHadamardQuery t) :
    homogeneousHadamardQueryFieldMul basis a
      (homogeneousHadamardQueryFieldMul basis b L) =
        homogeneousHadamardQueryFieldMul basis (a * b) L := by
  funext i
  calc
    homogeneousHadamardQueryFieldMul basis a
        (homogeneousHadamardQueryFieldMul basis b L) i =
        homogeneousHadamardFieldLinear basis
          (homogeneousHadamardQueryFieldMul basis b L) (a * basis i) := rfl
    _ = homogeneousHadamardFieldAddHom basis
        (homogeneousHadamardQueryFieldMul basis b L) (a * basis i) :=
      homogeneousHadamardFieldLinear_apply basis
        (homogeneousHadamardQueryFieldMul basis b L) (a * basis i)
    _ = homogeneousHadamardEncode (basis.repr (a * basis i))
        (homogeneousHadamardQueryFieldMul basis b L) := rfl
    _ = homogeneousHadamardFieldAddHom basis L (b * (a * basis i)) :=
      homogeneousHadamardEncode_basis_fieldMulQuery basis b (a * basis i) L
    _ = homogeneousHadamardFieldLinear basis L (b * (a * basis i)) :=
      (homogeneousHadamardFieldLinear_apply basis L (b * (a * basis i))).symm
    _ = homogeneousHadamardFieldLinear basis L ((a * b) * basis i) := by ring_nf
    _ = homogeneousHadamardQueryFieldMul basis (a * b) L i := rfl

/-- Scaling a homogeneous query by the multiplicative unit leaves it
unchanged. -/
theorem homogeneousHadamardQueryFieldMul_one {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (L : HomogeneousHadamardQuery t) :
    homogeneousHadamardQueryFieldMul basis 1 L = L := by
  funext i
  change homogeneousHadamardFieldLinear basis L (1 * basis i) = L i
  rw [one_mul, homogeneousHadamardFieldLinear_apply,
    homogeneousHadamardFieldAddHom_apply]
  rw [Module.Basis.repr_self]
  change (∑ j : Fin t, L j * (Finsupp.single i 1) j) = L i
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- Multiplication by a nonzero field coefficient permutes homogeneous binary
queries. -/
noncomputable def homogeneousHadamardQueryFieldMulEquiv {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F) (eta : F) (heta : eta ≠ 0) :
    HomogeneousHadamardQuery t ≃ HomogeneousHadamardQuery t where
  toFun := homogeneousHadamardQueryFieldMul basis eta
  invFun := homogeneousHadamardQueryFieldMul basis eta⁻¹
  left_inv L := by
    rw [homogeneousHadamardQueryFieldMul_mul]
    simpa [inv_mul_cancel₀ heta] using homogeneousHadamardQueryFieldMul_one basis L
  right_inv L := by
    rw [homogeneousHadamardQueryFieldMul_mul]
    simpa [mul_inv_cancel₀ heta] using homogeneousHadamardQueryFieldMul_one basis L

/-- A nonzero coefficient-scaled homogeneous query preserves the uniform query
event probability. -/
theorem homogeneousHadamardQueryFieldMul_eventProb_eq {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod 2) F] {t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F) (eta : F) (heta : eta ≠ 0)
    (E : HomogeneousHadamardQuery t → Prop) :
    Probability.eventProb (fun L => E (homogeneousHadamardQueryFieldMul basis eta L)) =
      Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_comp_equiv
    (homogeneousHadamardQueryFieldMulEquiv basis eta heta) E

/-- An honest degree-Hadamard value at the coefficient-scaled homogeneous
query is the original additive field query applied after multiplication by
that coefficient. -/
theorem degreeHadamardEncode_basis_homogeneousHadamardFieldMulQuery
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {t r : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (eta x : F) (L : HomogeneousHadamardQuery t) :
    degreeHadamardEncode (basis.repr x)
      (homogeneousHadamardDegreeQuery hr
        (homogeneousHadamardQueryFieldMul basis eta L)) =
      homogeneousHadamardFieldAddHom basis L (eta * x) := by
  rw [degreeHadamardEncode_homogeneousHadamardDegreeQuery]
  exact homogeneousHadamardEncode_basis_fieldMulQuery basis eta x L

/-- An honest degree-Hadamard table at the included homogeneous query is the
additive field query used by Algorithm 5. -/
theorem degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery
    {F : Type*} [AddCommMonoid F] [Module (ZMod 2) F] {t r : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (x : F) (L : HomogeneousHadamardQuery t) :
    degreeHadamardEncode (basis.repr x) (homogeneousHadamardDegreeQuery hr L) =
      homogeneousHadamardFieldAddHom basis L x := by
  rw [degreeHadamardEncode_homogeneousHadamardDegreeQuery]
  rfl

/-- The coordinate homogeneous linear query. -/
def homogeneousHadamardCoordinateQuery {t : ℕ} (i : Fin t) :
    HomogeneousHadamardQuery t :=
  fun j => if j = i then 1 else 0

/-- Translation of a homogeneous linear query by a coordinate query. -/
def homogeneousHadamardQueryTranslate {t : ℕ} (i : Fin t)
    (L : HomogeneousHadamardQuery t) : HomogeneousHadamardQuery t :=
  L + homogeneousHadamardCoordinateQuery i

/-- A coordinate homogeneous query reads its corresponding input coordinate. -/
@[simp] theorem homogeneousHadamardEncode_coordinate {t : ℕ}
    (x : Fin t → ZMod 2) (i : Fin t) :
    homogeneousHadamardEncode x (homogeneousHadamardCoordinateQuery i) = x i := by
  unfold homogeneousHadamardEncode homogeneousHadamardCoordinateQuery
  simp [ite_mul]

/-- Homogeneous-query evaluation is additive in the query polynomial. -/
theorem homogeneousHadamardEncode_add {t : ℕ}
    (x : Fin t → ZMod 2) (L M : HomogeneousHadamardQuery t) :
    homogeneousHadamardEncode x (L + M) =
      homogeneousHadamardEncode x L + homogeneousHadamardEncode x M := by
  unfold homogeneousHadamardEncode
  simp only [Pi.add_apply, add_mul]
  rw [Finset.sum_add_distrib]

/-- Coordinate translation is an involution on homogeneous linear queries. -/
theorem homogeneousHadamardQueryTranslate_involutive {t : ℕ}
    (i : Fin t) (L : HomogeneousHadamardQuery t) :
    homogeneousHadamardQueryTranslate i (homogeneousHadamardQueryTranslate i L) = L := by
  funext j
  unfold homogeneousHadamardQueryTranslate
  simp only [Pi.add_apply]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Translating a homogeneous linear query changes the two-symbol sum by the
input-coordinate sum, as in the Observation 3.8 pairing. -/
theorem homogeneousHadamardEncode_coordinate_translate_sum {t : ℕ}
    (x y : Fin t → ZMod 2) (L : HomogeneousHadamardQuery t) (i : Fin t) :
    homogeneousHadamardEncode x (homogeneousHadamardQueryTranslate i L) +
      homogeneousHadamardEncode y (homogeneousHadamardQueryTranslate i L) =
        (homogeneousHadamardEncode x L + homogeneousHadamardEncode y L) + (x i + y i) := by
  unfold homogeneousHadamardQueryTranslate
  rw [homogeneousHadamardEncode_add, homogeneousHadamardEncode_add,
    homogeneousHadamardEncode_coordinate, homogeneousHadamardEncode_coordinate]
  ring

/-- At a differing coordinate, homogeneous-query translation exchanges
agreement and disagreement. -/
theorem homogeneousHadamardEncode_coordinate_translate_ne {t : ℕ}
    (x y : Fin t → ZMod 2) (L : HomogeneousHadamardQuery t) (i : Fin t)
    (hxy : x i ≠ y i) :
    (homogeneousHadamardEncode x L = homogeneousHadamardEncode y L) ↔
      ¬ (homogeneousHadamardEncode x (homogeneousHadamardQueryTranslate i L) =
        homogeneousHadamardEncode y (homogeneousHadamardQueryTranslate i L)) := by
  have hcoord : x i + y i = 1 := zmod2_add_eq_one_of_ne _ _ hxy
  constructor
  · intro hL htranslated
    have hsum := homogeneousHadamardEncode_coordinate_translate_sum x y L i
    rw [hL, htranslated, CharTwo.add_self_eq_zero, hcoord] at hsum
    exact zero_ne_one (by simpa only [CharTwo.add_self_eq_zero, zero_add] using hsum)
  · intro hnot
    apply Classical.byContradiction
    intro hL
    have horiginal : homogeneousHadamardEncode x L + homogeneousHadamardEncode y L = 1 :=
      zmod2_add_eq_one_of_ne _ _ hL
    have hsum := homogeneousHadamardEncode_coordinate_translate_sum x y L i
    have htranslated_sum :
        homogeneousHadamardEncode x (homogeneousHadamardQueryTranslate i L) +
          homogeneousHadamardEncode y (homogeneousHadamardQueryTranslate i L) = 0 := by
      rw [horiginal, hcoord] at hsum
      simpa only [CharTwo.add_self_eq_zero] using hsum
    exact hnot (zmod2_eq_of_add_eq_zero _ _ htranslated_sum)

/-- Coordinate translation pairs agreeing and disagreeing homogeneous queries. -/
def homogeneousHadamardEncode_agreementEquivDisagreement {t : ℕ}
    (x y : Fin t → ZMod 2) (i : Fin t) (hxy : x i ≠ y i) :
    {L : HomogeneousHadamardQuery t //
      homogeneousHadamardEncode x L = homogeneousHadamardEncode y L} ≃
      {L : HomogeneousHadamardQuery t //
        homogeneousHadamardEncode x L ≠ homogeneousHadamardEncode y L} where
  toFun L :=
    ⟨homogeneousHadamardQueryTranslate i L,
      (homogeneousHadamardEncode_coordinate_translate_ne x y L i hxy).mp L.property⟩
  invFun L :=
    ⟨homogeneousHadamardQueryTranslate i L,
      (homogeneousHadamardEncode_coordinate_translate_ne x y
        (homogeneousHadamardQueryTranslate i L) i hxy).mpr (by
          rw [homogeneousHadamardQueryTranslate_involutive]
          exact L.property)⟩
  left_inv L := by
    apply Subtype.ext
    exact homogeneousHadamardQueryTranslate_involutive i L
  right_inv L := by
    apply Subtype.ext
    exact homogeneousHadamardQueryTranslate_involutive i L

/-- Distinct inputs disagree on exactly half of homogeneous linear queries. -/
theorem two_mul_homogeneousHadamardEncode_disagreement_card {t : ℕ}
    (x y : Fin t → ZMod 2) (hxy : x ≠ y) :
    2 * Fintype.card
      {L : HomogeneousHadamardQuery t //
        homogeneousHadamardEncode x L ≠ homogeneousHadamardEncode y L} =
      Fintype.card (HomogeneousHadamardQuery t) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    apply hxy
    funext j
    exact h j
  have hcards := Fintype.card_congr
    (homogeneousHadamardEncode_agreementEquivDisagreement x y i hi)
  have hcomplement := Fintype.card_subtype_compl
    (fun L : HomogeneousHadamardQuery t =>
      homogeneousHadamardEncode x L = homogeneousHadamardEncode y L)
  rw [← hcards] at hcomplement
  omega

/-- The mismatch event when sampling both a source point and a homogeneous
linear query. -/
abbrev HomogeneousHadamardFunctionDisagreement {A : Type*} {t : ℕ}
    (f g : A → Fin t → ZMod 2) :=
  {p : A × HomogeneousHadamardQuery t //
    homogeneousHadamardEncode (f p.1) p.2 ≠ homogeneousHadamardEncode (g p.1) p.2}

/-- Partition homogeneous-query disagreements by their source fiber. -/
def homogeneousHadamardFunctionDisagreementEquivSigma {A : Type*} {t : ℕ}
    (f g : A → Fin t → ZMod 2) :
    HomogeneousHadamardFunctionDisagreement f g ≃
      Σ a : A, {L : HomogeneousHadamardQuery t //
        homogeneousHadamardEncode (f a) L ≠ homogeneousHadamardEncode (g a) L} :=
  Equiv.subtypeProdEquivSigmaSubtype fun a L =>
    homogeneousHadamardEncode (f a) L ≠ homogeneousHadamardEncode (g a) L

/-- Count the homogeneous-query mismatch event by source fibers. -/
theorem homogeneousHadamardFunctionDisagreement_card_eq_sum {A : Type*} {t : ℕ}
    [Fintype A] (f g : A → Fin t → ZMod 2) :
    Fintype.card (HomogeneousHadamardFunctionDisagreement f g) =
      ∑ a : A, Fintype.card {L : HomogeneousHadamardQuery t //
        homogeneousHadamardEncode (f a) L ≠ homogeneousHadamardEncode (g a) L} := by
  rw [Fintype.card_congr (homogeneousHadamardFunctionDisagreementEquivSigma f g),
    Fintype.card_sigma]

/-- The exact homogeneous-linear counterpart of the function-level fiber
count in Observation 3.8. -/
theorem two_mul_homogeneousHadamardFunctionDisagreement_card_eq_sum
    {A : Type*} {t : ℕ} [Fintype A] (f g : A → Fin t → ZMod 2) :
    2 * Fintype.card (HomogeneousHadamardFunctionDisagreement f g) =
      ∑ a : A, if f a = g a then 0 else Fintype.card (HomogeneousHadamardQuery t) := by
  rw [homogeneousHadamardFunctionDisagreement_card_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = g a
  · rw [ite_eq_left h]
    let hEmpty : IsEmpty {L : HomogeneousHadamardQuery t //
        homogeneousHadamardEncode (f a) L ≠ homogeneousHadamardEncode (g a) L} :=
      ⟨fun L => L.property (by simp [h])⟩
    have hcard : Fintype.card {L : HomogeneousHadamardQuery t //
        homogeneousHadamardEncode (f a) L ≠ homogeneousHadamardEncode (g a) L} = 0 :=
      @Fintype.card_eq_zero _ _ hEmpty
    rw [hcard, mul_zero]
  · rw [ite_eq_right h]
    exact two_mul_homogeneousHadamardEncode_disagreement_card (f a) (g a) h

/-- Reindex the nonzero homogeneous-query fibers by mismatching source points. -/
theorem homogeneousHadamardFunction_mismatch_source_sum
    {A : Type*} {t : ℕ} [Fintype A] (f g : A → Fin t → ZMod 2) :
    (∑ a : A, if f a = g a then (0 : ℕ) else Fintype.card (HomogeneousHadamardQuery t)) =
      Fintype.card {a : A // f a ≠ g a} * Fintype.card (HomogeneousHadamardQuery t) := by
  classical
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_subtype]
  rfl

/-- The exact count underlying the second equality of Observation 3.8. -/
theorem two_mul_homogeneousHadamardFunctionDisagreement_card
    {A : Type*} {t : ℕ} [Fintype A] (f g : A → Fin t → ZMod 2) :
    2 * Fintype.card (HomogeneousHadamardFunctionDisagreement f g) =
      Fintype.card {a : A // f a ≠ g a} * Fintype.card (HomogeneousHadamardQuery t) := by
  rw [two_mul_homogeneousHadamardFunctionDisagreement_card_eq_sum f g]
  exact homogeneousHadamardFunction_mismatch_source_sum f g

/-- The second equality of Observation 3.8: sampling a homogeneous linear
query also divides the relative disagreement probability by two. -/
theorem homogeneousHadamardEncodeFunction_eventProb
    {A : Type*} {t : ℕ} [Fintype A] [Nonempty A]
    (f g : A → Fin t → ZMod 2) :
    Probability.eventProb (fun p : A × HomogeneousHadamardQuery t =>
      homogeneousHadamardEncode (f p.1) p.2 ≠ homogeneousHadamardEncode (g p.1) p.2) =
      (1 / 2 : ℝ) * Probability.eventProb (fun a : A => f a ≠ g a) := by
  classical
  let hHNonempty : Nonempty (HomogeneousHadamardQuery t) := ⟨fun _ => 0⟩
  rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div,
    PCP.DFKRS.DHK.eventProb_eq_card_filter_div]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, Fintype.card_prod]
  have hA : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hH : (Fintype.card (HomogeneousHadamardQuery t) : ℝ) ≠ 0 := by
    exact_mod_cast @Fintype.card_ne_zero _ _ hHNonempty
  have hglobalCard :
      Fintype.card {p : A × HomogeneousHadamardQuery t //
        homogeneousHadamardEncode (f p.1) p.2 ≠ homogeneousHadamardEncode (g p.1) p.2} =
        Fintype.card (HomogeneousHadamardFunctionDisagreement f g) :=
    Fintype.card_congr (Equiv.refl _)
  have hcardNat :
      2 * Fintype.card {p : A × HomogeneousHadamardQuery t //
        homogeneousHadamardEncode (f p.1) p.2 ≠ homogeneousHadamardEncode (g p.1) p.2} =
        Fintype.card {a : A // f a ≠ g a} * Fintype.card (HomogeneousHadamardQuery t) := by
    rw [hglobalCard]
    exact two_mul_homogeneousHadamardFunctionDisagreement_card f g
  have hcard :
      2 * (Fintype.card {p : A × HomogeneousHadamardQuery t //
        homogeneousHadamardEncode (f p.1) p.2 ≠ homogeneousHadamardEncode (g p.1) p.2} : ℝ) =
        Fintype.card {a : A // f a ≠ g a} * Fintype.card (HomogeneousHadamardQuery t) := by
    exact_mod_cast hcardNat
  field_simp
  rw [Nat.cast_mul]
  calc
    _ = (Fintype.card A : ℝ) *
        (2 * (Fintype.card {p : A × HomogeneousHadamardQuery t //
          homogeneousHadamardEncode (f p.1) p.2 ≠
            homogeneousHadamardEncode (g p.1) p.2} : ℝ)) := by ring
    _ = (Fintype.card A : ℝ) *
        ((Fintype.card {a : A // f a ≠ g a} : ℝ) *
          Fintype.card (HomogeneousHadamardQuery t)) := by rw [hcard]
    _ = _ := by ring

/-- A nonzero field element is detected by a uniform homogeneous binary query
with probability exactly one half. -/
theorem homogeneousHadamardFieldAddHom_ne_zero_eventProb_eq_half
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F) (x : F) (hx : x ≠ 0) :
    Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
      homogeneousHadamardFieldAddHom basis L x ≠ 0) = (1 / 2 : ℝ) := by
  have hxrepr : basis.repr x ≠ 0 := by
    intro h
    apply hx
    apply basis.repr.injective
    simpa using h
  let f : Unit → Fin t → ZMod 2 := fun _ => basis.repr x
  let g : Unit → Fin t → ZMod 2 := fun _ => 0
  have h := homogeneousHadamardEncodeFunction_eventProb f g
  have hright : Probability.eventProb (fun a : Unit => f a ≠ g a) = 1 := by
    simp only [f, g]
    rw [Probability.eventProb_const]
    simp [hxrepr, Probability.propIndicator]
  have hleft : Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
      homogeneousHadamardFieldAddHom basis L x ≠ 0) =
      Probability.eventProb (fun p : Unit × HomogeneousHadamardQuery t =>
        homogeneousHadamardEncode (f p.1) p.2 ≠ homogeneousHadamardEncode (g p.1) p.2) := by
    calc
      Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
          homogeneousHadamardFieldAddHom basis L x ≠ 0) =
          Probability.eventProb (fun p : HomogeneousHadamardQuery t × Unit =>
            homogeneousHadamardFieldAddHom basis p.1 x ≠ 0) :=
        (PCP.DFKRS.DHK.eventProb_fst _).symm
      _ = Probability.eventProb (fun p : Unit × HomogeneousHadamardQuery t =>
          homogeneousHadamardEncode (f p.1) p.2 ≠ homogeneousHadamardEncode (g p.1) p.2) := by
        simpa [f, g, homogeneousHadamardFieldAddHom, homogeneousHadamardEncode] using
          (PCP.DFKRS.DHK.eventProb_comp_equiv
            (Equiv.prodComm (HomogeneousHadamardQuery t) Unit)
            (fun p : Unit × HomogeneousHadamardQuery t =>
              homogeneousHadamardEncode (f p.1) p.2 ≠ homogeneousHadamardEncode (g p.1) p.2))
  rw [hleft, h, hright]
  norm_num

/-- The coordinate polynomial is an allowed degree-`r` query once `r ≥ 1`. -/
def degreeHadamardCoordinateQuery (t r : ℕ) (hr : 1 ≤ r) (i : Fin t) :
    DegreeHadamardQuery t r :=
  ⟨MvPolynomial.X i, by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X]
    exact hr⟩

@[simp] theorem degreeHadamardEncode_coordinate {t r : ℕ} (hr : 1 ≤ r)
    (x : Fin t → ZMod 2) (i : Fin t) :
    degreeHadamardEncode x (degreeHadamardCoordinateQuery t r hr i) = x i := by
  simp [degreeHadamardEncode, degreeHadamardCoordinateQuery]

/-- Honest degree-Hadamard encodings preserve addition of query polynomials. -/
theorem degreeHadamardEncode_add {t r : ℕ} (x : Fin t → ZMod 2)
    (R S : DegreeHadamardQuery t r) :
    degreeHadamardEncode x (R + S) =
      degreeHadamardEncode x R + degreeHadamardEncode x S := by
  simp [degreeHadamardEncode, MvPolynomial.eval_add]

/-- The constant-one query in the degree-bounded space. -/
def degreeHadamardOneQuery (t r : ℕ) : DegreeHadamardQuery t r :=
  ⟨1, by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]
    exact Nat.zero_le _⟩

/-- A constant polynomial, viewed as a degree-bounded query. -/
def degreeHadamardConstantQuery (t r : ℕ) (c : ZMod 2) : DegreeHadamardQuery t r :=
  ⟨MvPolynomial.C c, by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]
    exact Nat.zero_le _⟩

/-- A bounded monomial, viewed as a degree-Hadamard query. -/
def degreeHadamardMonomialQuery {t r : ℕ}
    (d : Fin t →₀ ℕ) (hd : d.sum (fun _ e => e) ≤ r) : DegreeHadamardQuery t r :=
  ⟨MvPolynomial.monomial d 1, by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_monomial_le d 1).trans hd⟩

/-- Honest encoding evaluates a bounded monomial as the corresponding product
of reconstructed coordinates. -/
theorem degreeHadamardEncode_monomial {t r : ℕ}
    (x : Fin t → ZMod 2) (d : Fin t →₀ ℕ) (hd : d.sum (fun _ e => e) ≤ r) :
    degreeHadamardEncode x (degreeHadamardMonomialQuery d hd) =
      d.prod fun i e => x i ^ e := by
  unfold degreeHadamardEncode degreeHadamardMonomialQuery
  simp [MvPolynomial.eval_monomial]

/-- Honest degree-Hadamard encodings map the unit query to one. -/
@[simp] theorem degreeHadamardEncode_one {t r : ℕ} (x : Fin t → ZMod 2) :
    degreeHadamardEncode x (degreeHadamardOneQuery t r) = 1 := by
  unfold degreeHadamardEncode degreeHadamardOneQuery
  simp

/-- The product query is available whenever the two total degrees fit in the
same degree budget. -/
def degreeHadamardQueryMul {t r : ℕ}
    (P R : DegreeHadamardQuery t r) (h : P.1.totalDegree + R.1.totalDegree ≤ r) :
    DegreeHadamardQuery t r :=
  ⟨P.1 * R.1, by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_mul _ _).trans h⟩

/-- Honest degree-Hadamard encodings preserve each product query admitted by
the degree budget. -/
theorem degreeHadamardEncode_mul {t r : ℕ} (x : Fin t → ZMod 2)
    (P R : DegreeHadamardQuery t r) (h : P.1.totalDegree + R.1.totalDegree ≤ r) :
    degreeHadamardEncode x (degreeHadamardQueryMul P R h) =
      degreeHadamardEncode x P * degreeHadamardEncode x R := by
  unfold degreeHadamardEncode degreeHadamardQueryMul
  rw [MvPolynomial.eval_mul]

/-- One variable factor extends a bounded monomial query whenever the extended
exponent vector still fits the degree budget. -/
theorem degreeHadamardMonomialQuery_succ {t r : ℕ}
    (d : Fin t →₀ ℕ) (i : Fin t)
    (h : (d + Finsupp.single i 1).sum (fun _ n => n) ≤ r) :
    degreeHadamardMonomialQuery (d + Finsupp.single i 1) h =
      degreeHadamardQueryMul
        (degreeHadamardMonomialQuery d (by
          have hs : (d + Finsupp.single i 1).sum (fun _ n => n) =
              d.sum (fun _ n => n) + 1 := by
            simp [Finsupp.sum_add_index]
          omega))
        (degreeHadamardCoordinateQuery t r (by
          have hs : (d + Finsupp.single i 1).sum (fun _ n => n) =
              d.sum (fun _ n => n) + 1 := by
            simp [Finsupp.sum_add_index]
          omega) i)
        (by
          simp only [degreeHadamardMonomialQuery, degreeHadamardCoordinateQuery]
          rw [MvPolynomial.totalDegree_X]
          calc
            (MvPolynomial.monomial d 1).totalDegree + 1 ≤
                d.sum (fun _ n => n) + 1 :=
              Nat.add_le_add_right (MvPolynomial.totalDegree_monomial_le d (1 : ZMod 2)) 1
            _ ≤ r := by
              have hs : (d + Finsupp.single i 1).sum (fun _ n => n) =
                  d.sum (fun _ n => n) + 1 := by
                simp [Finsupp.sum_add_index]
              omega) := by
  apply Subtype.ext
  simp only [degreeHadamardMonomialQuery, degreeHadamardQueryMul,
    degreeHadamardCoordinateQuery]
  rw [MvPolynomial.monomial_add_single]
  simp

/-- The three exact syntactic laws in Claim 3.9 for a table on the
degree-bounded query space. -/
structure DegreeHadamardSyntactic {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2) : Prop where
  add : ∀ P R, H (P + R) = H P + H R
  one : H (degreeHadamardOneQuery t r) = 1
  mul : ∀ (P R : DegreeHadamardQuery t r)
    (h : P.1.totalDegree + R.1.totalDegree ≤ r),
    H (degreeHadamardQueryMul P R h) = H P * H R

/-- The forward direction of Claim 3.9, collected as the paper's three
syntactic laws. -/
theorem degreeHadamardEncode_syntactic {t r : ℕ} (x : Fin t → ZMod 2) :
    DegreeHadamardSyntactic (degreeHadamardEncode (r := r) x) :=
  ⟨degreeHadamardEncode_add x, degreeHadamardEncode_one x,
    fun P R h => degreeHadamardEncode_mul x P R h⟩

/-- The candidate point in the converse of Claim 3.9 is read from the
coordinate-query values. -/
def degreeHadamardSyntacticPoint {t r : ℕ} (hr : 1 ≤ r)
    (H : DegreeHadamardQuery t r → ZMod 2) : Fin t → ZMod 2 :=
  fun i => H (degreeHadamardCoordinateQuery t r hr i)

/-- An additive syntactic table maps the zero query to zero. -/
theorem DegreeHadamardSyntactic.zero {t r : ℕ}
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H) :
    H 0 = 0 := by
  calc
    H 0 = H (0 + 0) := by rw [zero_add]
    _ = H 0 + H 0 := hH.add 0 0
    _ = 0 := CharTwo.add_self_eq_zero _

/-- Algorithm 3's unit residual is identically satisfied by every syntactic
degree-Hadamard table. -/
theorem degreeHadamardSyntactic_unit_residual {t r : ℕ}
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H)
    (R : DegreeHadamardQuery t r) :
    H (degreeHadamardOneQuery t r + R) - H R = 1 := by
  rw [hH.add, hH.one]
  ring

/-- Algorithm 3's additive residual is identically satisfied by every
syntactic degree-Hadamard table. -/
theorem degreeHadamardSyntactic_additive_residual {t r : ℕ}
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H)
    (P R : DegreeHadamardQuery t r) :
    H (P + R) - H R = H P := by
  rw [hH.add]
  ring

/-- Algorithm 3's bounded multiplicative residual is identically satisfied by
every syntactic degree-Hadamard table. -/
theorem degreeHadamardSyntactic_mul_residual {t r : ℕ}
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H)
    (L P R : DegreeHadamardQuery t r)
    (hLP : L.1.totalDegree + P.1.totalDegree ≤ r) :
    H (degreeHadamardQueryMul L P hLP + R) - H R =
      (H (L + R) - H R) * (H (P + R) - H R) := by
  rw [hH.add, hH.mul, hH.add, hH.add]
  ring

/-- One deterministic choice of Algorithm 3's sampled checks. The degree
witness is exactly the side condition needed for its multiplication query. -/
def degreeHadamardTestPoint {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2)
    (R R' L P : DegreeHadamardQuery t r)
    (hLP : L.1.totalDegree + P.1.totalDegree ≤ r) : Prop :=
  H (R + R') = H R + H R' ∧
  H (degreeHadamardOneQuery t r + R) - H R = 1 ∧
  H (L + R) - H R = H L ∧
  H (degreeHadamardQueryMul L P hLP + R) - H R =
    (H (L + R) - H R) * (H (P + R) - H R)

/-- Every deterministic Algorithm 3 check accepts an honest table. -/
theorem degreeHadamardSyntactic_hadTestPoint {t r : ℕ}
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H)
    (R R' L P : DegreeHadamardQuery t r)
    (hLP : L.1.totalDegree + P.1.totalDegree ≤ r) :
    degreeHadamardTestPoint H R R' L P hLP :=
  ⟨hH.add R R', degreeHadamardSyntactic_unit_residual hH R,
    degreeHadamardSyntactic_additive_residual hH L R,
    degreeHadamardSyntactic_mul_residual hH L P R hLP⟩

/-- Include a lower-degree query in a larger degree-query space. -/
def degreeHadamardQueryLift {t a b : ℕ} (hab : a ≤ b)
    (P : DegreeHadamardQuery t a) : DegreeHadamardQuery t b :=
  ⟨P.1, by
    rw [MvPolynomial.mem_restrictTotalDegree]
    have hP : P.1.totalDegree ≤ a := by
      rw [← MvPolynomial.mem_restrictTotalDegree]
      exact P.2
    exact hP.trans hab⟩

/-- Inclusion of a lower-degree query space into a larger space, as a
binary linear map. This is used to state Appendix B's bilinear discrepancy on
its native degree-one and degree-`k - 1` coefficient spaces. -/
def degreeHadamardQueryLiftLinear {t a b : ℕ} (hab : a ≤ b) :
    DegreeHadamardQuery t a →ₗ[ZMod 2] DegreeHadamardQuery t b where
  toFun := degreeHadamardQueryLift hab
  map_add' := by
    intro P Q
    apply Subtype.ext
    rfl
  map_smul' := by
    intro c P
    apply Subtype.ext
    rfl

/-- Multiplication of a degree-one query and a degree-`k - 1` query, viewed
as a bilinear map into the degree-`k` space. -/
def degreeHadamardDegreeOneMul {t k : ℕ} (hk : 1 ≤ k) :
    DegreeHadamardQuery t 1 →ₗ[ZMod 2]
      DegreeHadamardQuery t (k - 1) →ₗ[ZMod 2] DegreeHadamardQuery t k :=
  LinearMap.mk₂ (ZMod 2)
    (fun L P => ⟨L.1 * P.1, by
      rw [MvPolynomial.mem_restrictTotalDegree]
      have hL : L.1.totalDegree ≤ 1 := by
        rw [← MvPolynomial.mem_restrictTotalDegree]
        exact L.2
      have hP : P.1.totalDegree ≤ k - 1 := by
        rw [← MvPolynomial.mem_restrictTotalDegree]
        exact P.2
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)⟩)
    (by
      intro L L' P
      apply Subtype.ext
      change (L.1 + L'.1) * P.1 = L.1 * P.1 + L'.1 * P.1
      rw [add_mul])
    (by
      intro c L P
      fin_cases c
      · apply Subtype.ext
        change (0 : ZMod 2) • L.1 * P.1 = (0 : ZMod 2) • (L.1 * P.1)
        simp
      · apply Subtype.ext
        change (1 : ZMod 2) • L.1 * P.1 = (1 : ZMod 2) • (L.1 * P.1)
        simp)
    (by
      intro L P P'
      apply Subtype.ext
      change L.1 * (P.1 + P'.1) = L.1 * P.1 + L.1 * P'.1
      rw [mul_add])
    (by
      intro c L P
      fin_cases c
      · apply Subtype.ext
        change L.1 * ((0 : ZMod 2) • P.1) = (0 : ZMod 2) • (L.1 * P.1)
        simp
      · apply Subtype.ext
        change L.1 * ((1 : ZMod 2) • P.1) = (1 : ZMod 2) • (L.1 * P.1)
        simp)

/-- Algorithm 3's full random sample: `R`, `R'`, a linear `L`, and one
degree-`j + 1` query for each loop index `j + 2`. -/
abbrev DegreeHadamardTestSample (t r : ℕ) : Type :=
  DegreeHadamardQuery t r × DegreeHadamardQuery t r × DegreeHadamardQuery t 1 ×
    ((j : Fin (r - 1)) → DegreeHadamardQuery t (j.1 + 1))

/-- The product of Algorithm 3's finite query choices is itself finite. -/
@[instance_reducible] noncomputable instance degreeHadamardTestSampleFintype (t r : ℕ) :
    Fintype (DegreeHadamardTestSample t r) := by
  letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : ∀ j : Fin (r - 1), Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
    fun j => degreeHadamardQueryFintype t (j.1 + 1)
  exact Fintype.ofFinite _

/-- The finite degree-query space is linearly equivalent to a binary coordinate
space of its dimension. Through this equivalence the finite-group BLR theorem of
Appendix B.1 applies to degree-Hadamard tables. -/
noncomputable def degreeHadamardQueryLinearEquiv (t r : ℕ) :
    DegreeHadamardQuery t r ≃ₗ[ZMod 2]
      (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) :=
  LinearEquiv.ofFinrankEq
    (DegreeHadamardQuery t r)
    (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2)
    (by simp)

/-- The queried table transported to the finite binary coordinate space used
by the Appendix B.1 BLR theorem. -/
noncomputable def degreeHadamardCoordinateWord {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2) :
    (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) → ZMod 2 :=
  fun x => H ((degreeHadamardQueryLinearEquiv t r).symm x)

/-- The full Algorithm 3 sample space contains the all-zero tuple. -/
@[instance] theorem degreeHadamardTestSample_nonempty (t r : ℕ) :
    Nonempty (DegreeHadamardTestSample t r) :=
  ⟨(0, 0, 0, fun _ => 0)⟩

/-- Split one multiplication-query coordinate from Algorithm 3's complete
dependent query table. This reindexing exposes
the degree-`k` residual check without fixing the other sampled queries. -/
def degreeHadamardTestSampleSplitP {t r : ℕ} (j : Fin (r - 1)) :
    DegreeHadamardTestSample t r ≃
      DegreeHadamardQuery t r × DegreeHadamardQuery t r × DegreeHadamardQuery t 1 ×
        (DegreeHadamardQuery t (j.1 + 1) ×
          ((j' : {j' : Fin (r - 1) // j' ≠ j}) → DegreeHadamardQuery t (j'.1.1 + 1))) where
  toFun s := (s.1, s.2.1, s.2.2.1,
    (s.2.2.2 j, fun j' => s.2.2.2 j'.1))
  invFun s := (s.1, s.2.1, s.2.2.1, fun j' =>
    if h : j' = j then by
      subst j'
      exact s.2.2.2.1
    else s.2.2.2.2 ⟨j', h⟩)
  left_inv s := by
    rcases s with ⟨R, R', L, Ps⟩
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    funext j'
    dsimp
    split_ifs with h
    · subst j'
      rfl
    · rfl
  right_inv s := by
    rcases s with ⟨R, R', L, P, Ps⟩
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    apply Prod.ext
    · simp
    funext j'
    exact dite_eq_right j'.2

/-- Rebracket the complete Algorithm 3 sampler into the three live queries
of its `j`-th multiplication field and independent ignored randomness. -/
def degreeHadamardTestSampleMulFieldEquiv {t r : ℕ} (j : Fin (r - 1)) :
    DegreeHadamardTestSample t r ≃
      (DegreeHadamardQuery t r × DegreeHadamardQuery t 1 ×
        DegreeHadamardQuery t (j.1 + 1)) ×
        (DegreeHadamardQuery t r ×
          ((j' : {j' : Fin (r - 1) // j' ≠ j}) → DegreeHadamardQuery t (j'.1.1 + 1))) :=
  (degreeHadamardTestSampleSplitP j).trans
    { toFun := fun s => ((s.1, s.2.2.1, s.2.2.2.1), (s.2.1, s.2.2.2.2))
      invFun := fun s => (s.1.1, s.2.1, s.1.2.1, (s.1.2.2, s.2.2))
      left_inv := by intro s; rfl
      right_inv := by intro s; rfl }

/-- The sampled linear query, included in the degree-`r` space. -/
def degreeHadamardTestSampleL {t r : ℕ} (hr : 1 ≤ r)
    (s : DegreeHadamardTestSample t r) : DegreeHadamardQuery t r :=
  degreeHadamardQueryLift hr s.2.2.1

/-- The sampled `P_{j+2}`, included in the degree-`r` space. -/
def degreeHadamardTestSampleP {t r : ℕ} (hr : 1 ≤ r)
    (s : DegreeHadamardTestSample t r) (j : Fin (r - 1)) :
    DegreeHadamardQuery t r :=
  degreeHadamardQueryLift (by omega) (s.2.2.2 j)

/-- The product in Algorithm 3 stays within the final degree budget. -/
theorem degreeHadamardTestSample_mul_degree_le {t r : ℕ} (hr : 1 ≤ r)
    (s : DegreeHadamardTestSample t r) (j : Fin (r - 1)) :
    (degreeHadamardTestSampleL hr s).1.totalDegree +
      (degreeHadamardTestSampleP hr s j).1.totalDegree ≤ r := by
  have hL : s.2.2.1.1.totalDegree ≤ 1 := by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    exact s.2.2.1.2
  have hP : (s.2.2.2 j).1.totalDegree ≤ j.1 + 1 := by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    exact (s.2.2.2 j).2
  change s.2.2.1.1.totalDegree + (s.2.2.2 j).1.totalDegree ≤ r
  omega

/-- Acceptance of all checks made by Algorithm 3 on one full random sample. -/
def degreeHadamardTestAccept {t r : ℕ} (hr : 1 ≤ r)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (s : DegreeHadamardTestSample t r) : Prop :=
  H (s.1 + s.2.1) = H s.1 + H s.2.1 ∧
  H (degreeHadamardOneQuery t r + s.1) - H s.1 = 1 ∧
  H (degreeHadamardTestSampleL hr s + s.1) - H s.1 =
    H (degreeHadamardTestSampleL hr s) ∧
  ∀ j : Fin (r - 1),
    H (degreeHadamardQueryMul (degreeHadamardTestSampleL hr s)
      (degreeHadamardTestSampleP hr s j)
      (degreeHadamardTestSample_mul_degree_le hr s j) + s.1) - H s.1 =
        (H (degreeHadamardTestSampleL hr s + s.1) - H s.1) *
        (H (degreeHadamardTestSampleP hr s j + s.1) - H s.1)

/-- Failure of one fixed multiplication field of Algorithm 3. -/
def degreeHadamardTestMulReject {t r : ℕ} (hr : 1 ≤ r)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (s : DegreeHadamardTestSample t r) (j : Fin (r - 1)) : Prop :=
  H (degreeHadamardQueryMul (degreeHadamardTestSampleL hr s)
      (degreeHadamardTestSampleP hr s j)
      (degreeHadamardTestSample_mul_degree_le hr s j) + s.1) - H s.1 ≠
    (H (degreeHadamardTestSampleL hr s + s.1) - H s.1) *
      (H (degreeHadamardTestSampleP hr s j + s.1) - H s.1)

/-- The multiplication-field failure expressed on precisely its three live
random queries: anchor, linear query, and the selected `P_j`. -/
def degreeHadamardTestMulRejectAt {t r : ℕ} (H : DegreeHadamardQuery t r → ZMod 2)
    (j : Fin (r - 1)) (R : DegreeHadamardQuery t r)
    (L : DegreeHadamardQuery t 1) (P : DegreeHadamardQuery t (j.1 + 1)) : Prop :=
  H (degreeHadamardQueryMul
      (degreeHadamardQueryLift (by
        have hj := j.2
        omega) L)
      (degreeHadamardQueryLift (by
        have hj := j.2
        omega) P)
      (by
        have hL : L.1.totalDegree ≤ 1 := by
          rw [← MvPolynomial.mem_restrictTotalDegree]
          exact L.2
        have hP : P.1.totalDegree ≤ j.1 + 1 := by
          rw [← MvPolynomial.mem_restrictTotalDegree]
          exact P.2
        change L.1.totalDegree + P.1.totalDegree ≤ r
        have hj := j.2
        omega) + R) - H R ≠
    (H (degreeHadamardQueryLift (by
      have hj := j.2
      omega) L + R) - H R) *
      (H (degreeHadamardQueryLift (by
        have hj := j.2
        omega) P + R) - H R)

/-- The full sample field is exactly the three-query residual event. -/
theorem degreeHadamardTestMulReject_iff_at {t r : ℕ} (hr : 1 ≤ r)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (s : DegreeHadamardTestSample t r) (j : Fin (r - 1)) :
    degreeHadamardTestMulReject hr H s j ↔
      degreeHadamardTestMulRejectAt H j s.1 s.2.2.1 (s.2.2.2 j) := by
  rfl

/-- The pointwise algebra behind Appendix B's residual comparison. Four
agreement values and a passing residual field force the additive
approximation's multiplication discrepancy to vanish. -/
theorem additiveApproximation_mulDefect_eq_zero_of_residual {t r : ℕ}
    (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (R L P : DegreeHadamardQuery t r)
    (hLP : L.1.totalDegree + P.1.totalDegree ≤ r)
    (hR : A R = H R)
    (hL : A (L + R) = H (L + R))
    (hP : A (P + R) = H (P + R))
    (hLPagree : A (degreeHadamardQueryMul L P hLP + R) =
      H (degreeHadamardQueryMul L P hLP + R))
    (hresidual : H (degreeHadamardQueryMul L P hLP + R) - H R =
      (H (L + R) - H R) * (H (P + R) - H R)) :
    A (degreeHadamardQueryMul L P hLP) - A L * A P = 0 := by
  have hprod : A (degreeHadamardQueryMul L P hLP) =
      H (degreeHadamardQueryMul L P hLP + R) - H R := by
    calc
      A (degreeHadamardQueryMul L P hLP) =
          A (degreeHadamardQueryMul L P hLP + R) - A R := by
            rw [A.map_add]
            ring
      _ = H (degreeHadamardQueryMul L P hLP + R) - H R := by rw [hLPagree, hR]
  have hlinear : A L = H (L + R) - H R := by
    calc
      A L = A (L + R) - A R := by
        rw [A.map_add]
        ring
      _ = H (L + R) - H R := by rw [hL, hR]
  have hpoly : A P = H (P + R) - H R := by
    calc
      A P = A (P + R) - A R := by
        rw [A.map_add]
        ring
      _ = H (P + R) - H R := by rw [hP, hR]
  rw [hprod, hlinear, hpoly, hresidual]
  ring

/-- A failed multiplication field rejects the complete HadTest sample. -/
theorem degreeHadamardTestMulReject_implies_not_accept {t r : ℕ} (hr : 1 ≤ r)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (s : DegreeHadamardTestSample t r) (j : Fin (r - 1)) :
    degreeHadamardTestMulReject hr H s j → ¬ degreeHadamardTestAccept hr H s := by
  intro hmul haccept
  exact hmul (haccept.2.2.2 j)

/-- The uniform failure probability of any fixed multiplication field is at
most the rejection probability of the complete HadTest. -/
theorem degreeHadamardTestMulReject_eventProb_le_not_accept {t r : ℕ}
    (hr : 1 ≤ r) (H : DegreeHadamardQuery t r → ZMod 2)
    (j : Fin (r - 1)) :
    Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
      degreeHadamardTestMulReject hr H s j) ≤
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) :=
  Probability.eventProb_mono fun s => degreeHadamardTestMulReject_implies_not_accept hr H s j

/-- Splitting off the selected query and marginalizing all ignored coordinates
identifies its full-sampler rejection probability with the three-query
residual probability. -/
theorem degreeHadamardTestMulReject_eventProb_eq_at {t r : ℕ}
    (hr : 1 ≤ r) (H : DegreeHadamardQuery t r → ZMod 2)
    (j : Fin (r - 1)) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
      degreeHadamardQueryFintype t (j.1 + 1)
    Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
      degreeHadamardTestMulReject hr H s j) =
      Probability.eventProb (fun p : DegreeHadamardQuery t r × DegreeHadamardQuery t 1 ×
        DegreeHadamardQuery t (j.1 + 1) =>
        degreeHadamardTestMulRejectAt H j p.1 p.2.1 p.2.2) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let _ : Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
    degreeHadamardQueryFintype t (j.1 + 1)
  let _ : ∀ j' : {j' : Fin (r - 1) // j' ≠ j},
      Fintype (DegreeHadamardQuery t (j'.1.1 + 1)) :=
    fun j' => degreeHadamardQueryFintype t (j'.1.1 + 1)
  let _ : Fintype (DegreeHadamardQuery t r ×
      ((j' : {j' : Fin (r - 1) // j' ≠ j}) → DegreeHadamardQuery t (j'.1.1 + 1))) :=
    Fintype.ofFinite _
  let e := degreeHadamardTestSampleMulFieldEquiv (t := t) j
  let Q : DegreeHadamardQuery t r × DegreeHadamardQuery t 1 ×
      DegreeHadamardQuery t (j.1 + 1) → Prop :=
    fun p => degreeHadamardTestMulRejectAt H j p.1 p.2.1 p.2.2
  have hevent : (fun s : DegreeHadamardTestSample t r =>
      degreeHadamardTestMulReject hr H s j) = fun s => Q (e s).1 := by
    funext s
    apply propext
    exact degreeHadamardTestMulReject_iff_at hr H s j
  rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => Q p.1)]
  exact PCP.DFKRS.DHK.eventProb_fst Q

/-- Honest degree-Hadamard tables accept every full Algorithm 3 sample. -/
theorem degreeHadamardSyntactic_hadTestAccept {t r : ℕ} (hr : 1 ≤ r)
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H)
    (s : DegreeHadamardTestSample t r) : degreeHadamardTestAccept hr H s := by
  refine ⟨hH.add s.1 s.2.1, degreeHadamardSyntactic_unit_residual hH s.1,
    degreeHadamardSyntactic_additive_residual hH (degreeHadamardTestSampleL hr s) s.1, ?_⟩
  intro j
  exact degreeHadamardSyntactic_mul_residual hH (degreeHadamardTestSampleL hr s)
    (degreeHadamardTestSampleP hr s j) s.1
    (degreeHadamardTestSample_mul_degree_le hr s j)

/-- Algorithm 3 accepts an honest table with probability one over any finite
enumeration of its complete sample space. -/
theorem degreeHadamardSyntactic_hadTestAccept_eventProb {t r : ℕ}
    (hr : 1 ≤ r)
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H) :
    Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
      degreeHadamardTestAccept hr H s) = 1 := by
  have haccept : ∀ s : DegreeHadamardTestSample t r,
      degreeHadamardTestAccept hr H s :=
    fun s => degreeHadamardSyntactic_hadTestAccept hr hH s
  have hevent : (fun s : DegreeHadamardTestSample t r =>
      degreeHadamardTestAccept hr H s) = fun _ => True := by
    funext s
    apply propext
    constructor
    · intro _
      trivial
    · intro _
      exact haccept s
  rw [hevent]
  unfold Probability.eventProb Probability.avg
  have hcard : (Fintype.card (DegreeHadamardTestSample t r) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- The additivity-rejection event in Appendix B's BLR test. -/
def degreeHadamardBLRReject {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2)
    (p : DegreeHadamardQuery t r × DegreeHadamardQuery t r) : Prop :=
  H (p.1 + p.2) ≠ H p.1 + H p.2

/-- The Appendix B.1 BLR rejection event is invariant under the finite linear
coordinate equivalence of the degree-query space. -/
theorem degreeHadamardBLRReject_eventProb_eq_coordinate {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    let e := degreeHadamardQueryLinearEquiv t r
    Probability.eventProb (degreeHadamardBLRReject H) =
      Probability.eventProb (fun p :
        (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) ×
          (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) =>
        H (e.symm p.1 + e.symm p.2) ≠ H (e.symm p.1) + H (e.symm p.2)) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let e := degreeHadamardQueryLinearEquiv t r
  let E := e.symm.toEquiv.prodCongr e.symm.toEquiv
  calc
    Probability.eventProb (degreeHadamardBLRReject H) =
        Probability.eventProb (fun p => degreeHadamardBLRReject H (E p)) :=
      (PCP.DFKRS.DHK.eventProb_comp_equiv E (degreeHadamardBLRReject H)).symm
    _ = _ := rfl

/-- The coordinate word preserves the additive input to the BLR equation. -/
theorem degreeHadamardCoordinateWord_add {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2)
    (x y : Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) :
    degreeHadamardCoordinateWord H (x + y) =
      H ((degreeHadamardQueryLinearEquiv t r).symm x +
        (degreeHadamardQueryLinearEquiv t r).symm y) := by
  rw [degreeHadamardCoordinateWord]
  congr 1
  exact (degreeHadamardQueryLinearEquiv t r).symm.map_add x y

/-- Agreement with a linear candidate is likewise invariant under the finite
linear coordinate equivalence of the degree-query space. -/
theorem degreeHadamard_eventProb_ne_linear_eq_coordinate {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2)
    (L : (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) →ₗ[ZMod 2]
      ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    let e := degreeHadamardQueryLinearEquiv t r
    Probability.eventProb (fun Q : DegreeHadamardQuery t r => H Q ≠ L (e Q)) =
      Probability.eventProb (fun x : Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2 =>
        H (e.symm x) ≠ L x) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let e := degreeHadamardQueryLinearEquiv t r
  calc
    Probability.eventProb (fun Q : DegreeHadamardQuery t r => H Q ≠ L (e Q)) =
        Probability.eventProb (fun x => H (e.symm x) ≠ L (e (e.symm x))) :=
      (PCP.DFKRS.DHK.eventProb_comp_equiv e.symm.toEquiv
        (fun Q : DegreeHadamardQuery t r => H Q ≠ L (e Q))).symm
    _ = _ := by simp [e]

/-- BLR rejection is the first-field rejection probability of the complete
HadTest, hence is bounded by complete HadTest rejection. -/
theorem degreeHadamardBLRReject_eventProb_le_not_accept {t r : ℕ}
    (hr : 1 ≤ r) (H : DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Probability.eventProb (degreeHadamardBLRReject H) ≤
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let _ : ∀ j : Fin (r - 1), Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
    fun j => degreeHadamardQueryFintype t (j.1 + 1)
  let _ : Fintype (DegreeHadamardQuery t 1 ×
      ((j : Fin (r - 1)) → DegreeHadamardQuery t (j.1 + 1))) := Fintype.ofFinite _
  let e : DegreeHadamardTestSample t r ≃
      (DegreeHadamardQuery t r × DegreeHadamardQuery t r) ×
        (DegreeHadamardQuery t 1 ×
          ((j : Fin (r - 1)) → DegreeHadamardQuery t (j.1 + 1))) :=
    { toFun := fun s => ((s.1, s.2.1), (s.2.2.1, s.2.2.2))
      invFun := fun s => (s.1.1, s.1.2, s.2.1, s.2.2)
      left_inv := by intro s; rfl
      right_inv := by intro s; rfl }
  let E : DegreeHadamardTestSample t r → Prop := fun s =>
    H (s.1 + s.2.1) ≠ H s.1 + H s.2.1
  have hE : Probability.eventProb E = Probability.eventProb (degreeHadamardBLRReject H) := by
    rw [show E = fun s => degreeHadamardBLRReject H (e s).1 from rfl,
      PCP.DFKRS.DHK.eventProb_comp_equiv e
        (fun p => degreeHadamardBLRReject H p.1)]
    exact PCP.DFKRS.DHK.eventProb_fst (degreeHadamardBLRReject H)
  calc
    Probability.eventProb (degreeHadamardBLRReject H) = Probability.eventProb E := hE.symm
    _ ≤ Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) := by
      apply Probability.eventProb_mono
      intro s hE haccept
      exact hE haccept.1

/-- The unit-residual rejection probability is bounded by full HadTest
rejection, by marginalizing the complete sample space over its anchor. -/
theorem degreeHadamardTestUnitReject_eventProb_le_not_accept {t r : ℕ}
    (hr : 1 ≤ r) (H : DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Probability.eventProb (fun R : DegreeHadamardQuery t r =>
      H (degreeHadamardOneQuery t r + R) - H R ≠ 1) ≤
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let _ : ∀ j : Fin (r - 1), Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
    fun j => degreeHadamardQueryFintype t (j.1 + 1)
  let _ : Fintype (DegreeHadamardQuery t 1 ×
      ((j : Fin (r - 1)) → DegreeHadamardQuery t (j.1 + 1))) := Fintype.ofFinite _
  let Extra := DegreeHadamardQuery t 1 ×
    ((j : Fin (r - 1)) → DegreeHadamardQuery t (j.1 + 1))
  let e : DegreeHadamardTestSample t r ≃
      (DegreeHadamardQuery t r × DegreeHadamardQuery t r) × Extra :=
    { toFun := fun s => ((s.1, s.2.1), (s.2.2.1, s.2.2.2))
      invFun := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)
      left_inv := by intro s; rfl
      right_inv := by intro p; rfl }
  let U : DegreeHadamardQuery t r → Prop := fun R =>
    H (degreeHadamardOneQuery t r + R) - H R ≠ 1
  let E : DegreeHadamardTestSample t r → Prop := fun s => U s.1
  let V : DegreeHadamardQuery t r × DegreeHadamardQuery t r → Prop := fun p => U p.1
  have hE : Probability.eventProb E = Probability.eventProb V := by
    rw [show E = fun s => V (e s).1 from rfl,
      PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => V p.1)]
    exact PCP.DFKRS.DHK.eventProb_fst V
  have hV : Probability.eventProb V = Probability.eventProb U := by
    exact PCP.DFKRS.DHK.eventProb_fst U
  calc
    Probability.eventProb U = Probability.eventProb V := hV.symm
    _ = Probability.eventProb E := hE.symm
    _ ≤ Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) := by
      apply Probability.eventProb_mono
      intro s hU haccept
      exact hU haccept.2.1

/-- The degree-one residual field of Algorithm 3, on its native anchor and
linear-query space. -/
def degreeHadamardTestDegreeOneRejectAt {t r : ℕ} (hr : 1 ≤ r)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (R : DegreeHadamardQuery t r) (L : DegreeHadamardQuery t 1) : Prop :=
  H (degreeHadamardQueryLift hr L + R) - H R ≠ H (degreeHadamardQueryLift hr L)

/-- The uniform degree-one residual failure probability is bounded by complete
HadTest rejection, after marginalizing the unused sampler fields. -/
theorem degreeHadamardTestDegreeOneRejectAt_eventProb_le_not_accept {t r : ℕ}
    (hr : 1 ≤ r) (H : DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Probability.eventProb (fun p : DegreeHadamardQuery t r × DegreeHadamardQuery t 1 =>
      degreeHadamardTestDegreeOneRejectAt hr H p.1 p.2) ≤
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let _ : ∀ j : Fin (r - 1), Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
    fun j => degreeHadamardQueryFintype t (j.1 + 1)
  let _ : Fintype ((j : Fin (r - 1)) → DegreeHadamardQuery t (j.1 + 1)) :=
    Fintype.ofFinite _
  let e : DegreeHadamardTestSample t r ≃
      (DegreeHadamardQuery t r × DegreeHadamardQuery t 1) ×
        (DegreeHadamardQuery t r ×
          ((j : Fin (r - 1)) → DegreeHadamardQuery t (j.1 + 1))) :=
    { toFun := fun s => ((s.1, s.2.2.1), (s.2.1, s.2.2.2))
      invFun := fun p => (p.1.1, p.2.1, p.1.2, p.2.2)
      left_inv := by intro s; rfl
      right_inv := by intro p; rfl }
  let E : DegreeHadamardQuery t r × DegreeHadamardQuery t 1 → Prop := fun p =>
    degreeHadamardTestDegreeOneRejectAt hr H p.1 p.2
  have hE : Probability.eventProb (fun s : DegreeHadamardTestSample t r => E (e s).1) =
      Probability.eventProb E := by
    rw [PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E p.1)]
    exact PCP.DFKRS.DHK.eventProb_fst E
  calc
    Probability.eventProb E = Probability.eventProb (fun s : DegreeHadamardTestSample t r => E (e s).1) :=
      hE.symm
    _ ≤ Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) := by
      apply Probability.eventProb_mono
      intro s hreject haccept
      exact hreject haccept.2.2.1

/-- The deterministic core of Lemma 3.10's degree-one restriction bound. -/
theorem additiveApproximation_degreeOne_agreement_of_residual {t r : ℕ}
    (hr : 1 ≤ r) (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (R : DegreeHadamardQuery t r) (L : DegreeHadamardQuery t 1)
    (hR : A R = H R)
    (hLR : A (degreeHadamardQueryLift hr L + R) = H (degreeHadamardQueryLift hr L + R))
    (hresidual : H (degreeHadamardQueryLift hr L + R) - H R =
      H (degreeHadamardQueryLift hr L)) :
    A (degreeHadamardQueryLift hr L) = H (degreeHadamardQueryLift hr L) := by
  apply add_right_cancel (b := H R)
  calc
    A (degreeHadamardQueryLift hr L) + H R =
        A (degreeHadamardQueryLift hr L + R) := by rw [A.map_add, hR]
    _ = H (degreeHadamardQueryLift hr L + R) := hLR
    _ = H (degreeHadamardQueryLift hr L) + H R := sub_eq_iff_eq_add.mp hresidual

/-- Appendix B's three-event union bound for agreement on a uniformly sampled
degree-one query. -/
theorem additiveApproximation_degreeOne_eventProb_le {t r : ℕ}
    (hr : 1 ≤ r) (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
      A (degreeHadamardQueryLift hr L) ≠ H (degreeHadamardQueryLift hr L)) ≤
      2 * Probability.eventProb (fun Q : DegreeHadamardQuery t r => A Q ≠ H Q) +
        Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr H s) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let BadL : DegreeHadamardQuery t 1 → Prop := fun L =>
    A (degreeHadamardQueryLift hr L) ≠ H (degreeHadamardQueryLift hr L)
  let E0 : DegreeHadamardQuery t r × DegreeHadamardQuery t 1 → Prop := fun p =>
    A p.1 ≠ H p.1
  let E1 : DegreeHadamardQuery t r × DegreeHadamardQuery t 1 → Prop := fun p =>
    A (degreeHadamardQueryLift hr p.2 + p.1) ≠
      H (degreeHadamardQueryLift hr p.2 + p.1)
  let E2 : DegreeHadamardQuery t r × DegreeHadamardQuery t 1 → Prop := fun p =>
    degreeHadamardTestDegreeOneRejectAt hr H p.1 p.2
  have hcover : ∀ p : DegreeHadamardQuery t r × DegreeHadamardQuery t 1,
      BadL p.2 → (E0 p ∨ E1 p) ∨ E2 p := by
    intro p hbad
    by_cases hR : A p.1 = H p.1
    · by_cases hLR : A (degreeHadamardQueryLift hr p.2 + p.1) =
          H (degreeHadamardQueryLift hr p.2 + p.1)
      · by_cases hresidual : E2 p
        · exact Or.inr hresidual
        · apply False.elim
          apply hbad
          exact additiveApproximation_degreeOne_agreement_of_residual hr A H p.1 p.2 hR hLR
            (not_not.mp hresidual)
      · exact Or.inl (Or.inr hLR)
    · exact Or.inl (Or.inl hR)
  have hbadMarg : Probability.eventProb (fun p :
      DegreeHadamardQuery t r × DegreeHadamardQuery t 1 => BadL p.2) = Probability.eventProb BadL := by
    calc
      _ = Probability.eventProb (fun p : DegreeHadamardQuery t 1 ×
          DegreeHadamardQuery t r => BadL p.1) := by
        exact PCP.DFKRS.DHK.eventProb_comp_equiv
          (Equiv.prodComm (DegreeHadamardQuery t r) (DegreeHadamardQuery t 1))
          (fun p => BadL p.1)
      _ = _ := PCP.DFKRS.DHK.eventProb_fst BadL
  have hE0 : Probability.eventProb E0 =
      Probability.eventProb (fun Q : DegreeHadamardQuery t r => A Q ≠ H Q) := by
    exact PCP.DFKRS.DHK.eventProb_fst (fun Q => A Q ≠ H Q)
  have hE1 : Probability.eventProb E1 =
      Probability.eventProb (fun Q : DegreeHadamardQuery t r => A Q ≠ H Q) := by
    have hshift : E1 = fun p : DegreeHadamardQuery t r × DegreeHadamardQuery t 1 =>
        A (p.1 + degreeHadamardQueryLift hr p.2) ≠
          H (p.1 + degreeHadamardQueryLift hr p.2) := by
      funext p
      dsimp [E1]
      rw [add_comm]
    rw [hshift]
    exact PCP.DFKRS.DHK.eventProb_add_shift_eq
      (fun L => degreeHadamardQueryLift hr L) (fun Q => A Q ≠ H Q)
  have hE2 : Probability.eventProb E2 ≤ Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
      ¬ degreeHadamardTestAccept hr H s) :=
    degreeHadamardTestDegreeOneRejectAt_eventProb_le_not_accept hr H
  calc
    Probability.eventProb BadL = Probability.eventProb (fun p :
        DegreeHadamardQuery t r × DegreeHadamardQuery t 1 => BadL p.2) := hbadMarg.symm
    _ ≤ Probability.eventProb (fun p => (E0 p ∨ E1 p) ∨ E2 p) :=
      Probability.eventProb_mono fun p => hcover p
    _ ≤ Probability.eventProb (fun p => E0 p ∨ E1 p) + Probability.eventProb E2 :=
      PCP.DFKRS.DHK.eventProb_or_le (fun p => E0 p ∨ E1 p) E2
    _ ≤ (Probability.eventProb E0 + Probability.eventProb E1) + Probability.eventProb E2 := by
      gcongr
      exact PCP.DFKRS.DHK.eventProb_or_le E0 E1
    _ = 2 * Probability.eventProb (fun Q : DegreeHadamardQuery t r => A Q ≠ H Q) +
        Probability.eventProb E2 := by rw [hE0, hE1]; ring
    _ ≤ _ := add_le_add le_rfl hE2

/-- Appendix B.1: finite BLR linearity testing on the degree-bounded query
space. A table is no farther from some additive table than its additivity
rejection probability. -/
theorem degreeHadamard_blr_linearity {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    ∃ A : DegreeHadamardQuery t r →+ ZMod 2,
      Probability.eventProb (fun Q => H Q ≠ A Q) ≤ Probability.eventProb (degreeHadamardBLRReject H) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let f := degreeHadamardCoordinateWord H
  obtain ⟨L, hL⟩ :=
    exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2 f
  let A : DegreeHadamardQuery t r →+ ZMod 2 :=
    (L.comp (degreeHadamardQueryLinearEquiv t r).toLinearMap).toAddMonoidHom
  refine ⟨A, ?_⟩
  have haccept : DHK.HadLintest.globalBLRAcceptProb f =
      1 - Probability.eventProb (degreeHadamardBLRReject H) := by
    rw [DHK.HadLintest.globalBLRAcceptProb]
    change Probability.eventProb (fun p :
      (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) ×
        (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) =>
      H ((degreeHadamardQueryLinearEquiv t r).symm p.1) +
          H ((degreeHadamardQueryLinearEquiv t r).symm p.2) =
        H ((degreeHadamardQueryLinearEquiv t r).symm (p.1 + p.2))) = _
    let E :
        (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) ×
          (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) → Prop :=
      fun p => H ((degreeHadamardQueryLinearEquiv t r).symm p.1 +
        (degreeHadamardQueryLinearEquiv t r).symm p.2) ≠
          H ((degreeHadamardQueryLinearEquiv t r).symm p.1) +
            H ((degreeHadamardQueryLinearEquiv t r).symm p.2)
    have hgood :
        (fun p :
          (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) ×
            (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) =>
          H ((degreeHadamardQueryLinearEquiv t r).symm p.1) +
              H ((degreeHadamardQueryLinearEquiv t r).symm p.2) =
            H ((degreeHadamardQueryLinearEquiv t r).symm (p.1 + p.2))) =
          fun p => ¬ E p := by
      funext p
      rw [(degreeHadamardQueryLinearEquiv t r).symm.map_add]
      simp only [E, not_not]
      apply propext
      exact eq_comm
    rw [hgood, Probability.eventProb_not_eq_one_sub E]
    rw [degreeHadamardBLRReject_eventProb_eq_coordinate H]
  have hagreement : DHK.HadLintest.linearAgreementProb f L =
      1 - Probability.eventProb (fun x =>
        H ((degreeHadamardQueryLinearEquiv t r).symm x) ≠ L x) := by
    rw [DHK.HadLintest.linearAgreementProb]
    change Probability.eventProb (fun x =>
      H ((degreeHadamardQueryLinearEquiv t r).symm x) = L x) = _
    have hgood :
        (fun x => H ((degreeHadamardQueryLinearEquiv t r).symm x) = L x) =
          fun x => ¬ (H ((degreeHadamardQueryLinearEquiv t r).symm x) ≠ L x) := by
      funext x
      simp only [not_not]
    rw [hgood]
    exact Probability.eventProb_not_eq_one_sub _
  have hcoordinate : Probability.eventProb (fun x =>
      H ((degreeHadamardQueryLinearEquiv t r).symm x) ≠ L x) ≤
      Probability.eventProb (degreeHadamardBLRReject H) := by
    rw [haccept, hagreement] at hL
    linarith
  calc
    Probability.eventProb (fun Q => H Q ≠ A Q) =
        Probability.eventProb (fun x => H ((degreeHadamardQueryLinearEquiv t r).symm x) ≠ L x) := by
          exact degreeHadamard_eventProb_ne_linear_eq_coordinate H L
    _ ≤ Probability.eventProb (degreeHadamardBLRReject H) := hcoordinate

/-- An additive approximation on a binary query space is automatically an
`F₂`-linear map. This is the coefficient-level form used by Appendix B's
bilinear multiplication discrepancy. -/
def additiveApproximationLinear {t r : ℕ}
    (A : DegreeHadamardQuery t r →+ ZMod 2) :
    DegreeHadamardQuery t r →ₗ[ZMod 2] ZMod 2 where
  toFun := A
  map_add' := A.map_add
  map_smul' := by
    intro c Q
    fin_cases c
    · change A ((0 : ZMod 2) • Q) = (0 : ZMod 2) • A Q
      rw [zero_smul, A.map_zero, zero_smul]
    · change A ((1 : ZMod 2) • Q) = (1 : ZMod 2) • A Q
      rw [one_smul, one_smul]

/-- Appendix B's degree-`k` multiplication discrepancy for an additive
approximation, represented on the independent degree-one and degree-`k - 1`
query spaces. -/
def additiveApproximationMulDefect {t r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r)
    (A : DegreeHadamardQuery t r →+ ZMod 2) :
    DegreeHadamardQuery t 1 →ₗ[ZMod 2]
      DegreeHadamardQuery t (k - 1) →ₗ[ZMod 2] ZMod 2 :=
  let Bmul := degreeHadamardDegreeOneMul (t := t) hk
  let evalK := (additiveApproximationLinear A).comp
    (degreeHadamardQueryLiftLinear hkr)
  let evalL := (additiveApproximationLinear A).comp
    (degreeHadamardQueryLiftLinear (hk.trans hkr))
  let evalP := (additiveApproximationLinear A).comp
    (degreeHadamardQueryLiftLinear ((Nat.sub_le k 1).trans hkr))
  LinearMap.mk₂ (ZMod 2)
    (fun L P => evalK (Bmul L P) - evalL L * evalP P)
    (by
      intro L L' P
      have hmul : Bmul (L + L') P = Bmul L P + Bmul L' P :=
        LinearMap.congr_fun (Bmul.map_add L L') P
      rw [hmul, evalK.map_add, evalL.map_add, add_mul]
      ring)
    (by
      intro c L P
      have hmul : Bmul (c • L) P = c • Bmul L P :=
        LinearMap.congr_fun (Bmul.map_smul c L) P
      rw [hmul, evalK.map_smul, evalL.map_smul]
      fin_cases c
      · change (0 : ZMod 2) • evalK (Bmul L P) -
          ((0 : ZMod 2) • evalL L) * evalP P =
          (0 : ZMod 2) • (evalK (Bmul L P) - evalL L * evalP P)
        simp
      · change (1 : ZMod 2) • evalK (Bmul L P) -
          ((1 : ZMod 2) • evalL L) * evalP P =
          (1 : ZMod 2) • (evalK (Bmul L P) - evalL L * evalP P)
        simp)
    (by
      intro L P P'
      have hmul : Bmul L (P + P') = Bmul L P + Bmul L P' :=
        (Bmul L).map_add P P'
      rw [hmul, evalK.map_add, evalP.map_add, mul_add]
      ring)
    (by
      intro c L P
      have hmul : Bmul L (c • P) = c • Bmul L P :=
        (Bmul L).map_smul c P
      rw [hmul, evalK.map_smul, evalP.map_smul]
      fin_cases c
      · change (0 : ZMod 2) • evalK (Bmul L P) -
          evalL L * ((0 : ZMod 2) • evalP P) =
          (0 : ZMod 2) • (evalK (Bmul L P) - evalL L * evalP P)
        simp
      · change (1 : ZMod 2) • evalK (Bmul L P) -
          evalL L * ((1 : ZMod 2) • evalP P) =
          (1 : ZMod 2) • (evalK (Bmul L P) - evalL L * evalP P)
        simp)

/-- At Algorithm 3 loop index `j`, a nonzero degree-`j + 2` discrepancy is
witnessed by one of the four approximation mismatches or by residual failure. -/
theorem additiveApproximationMulDefect_ne_zero_implies_residual_bad {t r : ℕ}
    (j : Fin (r - 1))
    (hk : 1 ≤ j.1 + 2) (hkr : j.1 + 2 ≤ r)
    (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (R : DegreeHadamardQuery t r) (L : DegreeHadamardQuery t 1)
    (P : DegreeHadamardQuery t (j.1 + 1))
    (hdefect : additiveApproximationMulDefect hk hkr A L P ≠ 0) :
    let Lr := degreeHadamardQueryLift (hk.trans hkr) L
    let Pr := degreeHadamardQueryLift (by omega) P
    let B := degreeHadamardQueryLift hkr (degreeHadamardDegreeOneMul hk L P)
    A R ≠ H R ∨ A (Lr + R) ≠ H (Lr + R) ∨ A (Pr + R) ≠ H (Pr + R) ∨
      A (B + R) ≠ H (B + R) ∨ degreeHadamardTestMulRejectAt H j R L P := by
  dsimp only
  have hpr : j.1 + 1 ≤ r := by omega
  let Lr := degreeHadamardQueryLift (hk.trans hkr) L
  let Pr := degreeHadamardQueryLift hpr P
  let B := degreeHadamardQueryLift hkr (degreeHadamardDegreeOneMul hk L P)
  by_contra hbad
  push Not at hbad
  rcases hbad with ⟨hR, hL, hP, hLP, hres⟩
  have hLPdegree : Lr.1.totalDegree + Pr.1.totalDegree ≤ r := by
    change L.1.totalDegree + P.1.totalDegree ≤ r
    have hLdegree : L.1.totalDegree ≤ 1 := by
      rw [← MvPolynomial.mem_restrictTotalDegree]
      exact L.2
    have hPdegree : P.1.totalDegree ≤ j.1 + 1 := by
      rw [← MvPolynomial.mem_restrictTotalDegree]
      exact P.2
    have hj := j.2
    omega
  have hproduct : B = degreeHadamardQueryMul Lr Pr hLPdegree := by
    apply Subtype.ext
    rfl
  apply hdefect
  change A B - A Lr * A Pr = 0
  rw [hproduct]
  apply additiveApproximation_mulDefect_eq_zero_of_residual A H R
    Lr Pr hLPdegree hR hL hP hLP
  exact not_not.mp hres

/-- Appendix B's finite residual comparison at a fixed loop index. The
nonzero discrepancy event is controlled by four table disagreements and the
selected multiplication-field failure. -/
theorem additiveApproximationMulDefect_eventProb_ne_zero_le {t r : ℕ}
    (j : Fin (r - 1))
    (hk : 1 ≤ j.1 + 2) (hkr : j.1 + 2 ≤ r)
    (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
      degreeHadamardQueryFintype t (j.1 + 1)
    Probability.eventProb (fun p : DegreeHadamardQuery t r × DegreeHadamardQuery t 1 ×
      DegreeHadamardQuery t (j.1 + 1) =>
      additiveApproximationMulDefect hk hkr A p.2.1 p.2.2 ≠ 0) ≤
      4 * Probability.eventProb (fun Q : DegreeHadamardQuery t r => A Q ≠ H Q) +
        Probability.eventProb (fun p : DegreeHadamardQuery t r × DegreeHadamardQuery t 1 ×
          DegreeHadamardQuery t (j.1 + 1) =>
          degreeHadamardTestMulRejectAt H j p.1 p.2.1 p.2.2) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let _ : Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
    degreeHadamardQueryFintype t (j.1 + 1)
  let X := DegreeHadamardQuery t r × DegreeHadamardQuery t 1 ×
    DegreeHadamardQuery t (j.1 + 1)
  let E : DegreeHadamardQuery t r → Prop := fun Q => A Q ≠ H Q
  let E0 : X → Prop := fun p => E p.1
  let E1 : X → Prop := fun p => E (p.1 + degreeHadamardQueryLift (hk.trans hkr) p.2.1)
  let E2 : X → Prop := fun p => E (p.1 + degreeHadamardQueryLift (by omega) p.2.2)
  let E3 : X → Prop := fun p => E (p.1 + degreeHadamardQueryLift hkr
    (degreeHadamardDegreeOneMul hk p.2.1 p.2.2))
  let E4 : X → Prop := fun p => degreeHadamardTestMulRejectAt H j p.1 p.2.1 p.2.2
  let D : X → Prop := fun p => additiveApproximationMulDefect hk hkr A p.2.1 p.2.2 ≠ 0
  have hsplit : ∀ p : X, D p → E0 p ∨ E1 p ∨ E2 p ∨ E3 p ∨ E4 p := by
    intro p hp
    simpa [D, E0, E1, E2, E3, E4, E, add_comm] using
      (additiveApproximationMulDefect_ne_zero_implies_residual_bad j hk hkr A H
        p.1 p.2.1 p.2.2 hp)
  have hUnion : Probability.eventProb D ≤ Probability.eventProb E0 + Probability.eventProb E1 +
      Probability.eventProb E2 + Probability.eventProb E3 + Probability.eventProb E4 := by
    calc
      Probability.eventProb D ≤ Probability.eventProb (fun p => E0 p ∨ E1 p ∨ E2 p ∨ E3 p ∨ E4 p) :=
        Probability.eventProb_mono hsplit
      _ ≤ Probability.eventProb E0 + Probability.eventProb (fun p => E1 p ∨ E2 p ∨ E3 p ∨ E4 p) :=
        PCP.DFKRS.DHK.eventProb_or_le E0 _
      _ ≤ Probability.eventProb E0 + (Probability.eventProb E1 +
          Probability.eventProb (fun p => E2 p ∨ E3 p ∨ E4 p)) := by
        gcongr
        exact PCP.DFKRS.DHK.eventProb_or_le E1 _
      _ ≤ Probability.eventProb E0 + (Probability.eventProb E1 + (Probability.eventProb E2 +
          Probability.eventProb (fun p => E3 p ∨ E4 p))) := by
        gcongr
        exact PCP.DFKRS.DHK.eventProb_or_le E2 _
      _ ≤ Probability.eventProb E0 + (Probability.eventProb E1 + (Probability.eventProb E2 +
          (Probability.eventProb E3 + Probability.eventProb E4))) := by
        gcongr
        exact PCP.DFKRS.DHK.eventProb_or_le E3 E4
      _ = _ := by ring
  have hE0 : Probability.eventProb E0 = Probability.eventProb E :=
    PCP.DFKRS.DHK.eventProb_fst E
  have hE1 : Probability.eventProb E1 = Probability.eventProb E :=
    PCP.DFKRS.DHK.eventProb_add_shift_eq
      (fun q : DegreeHadamardQuery t 1 × DegreeHadamardQuery t (j.1 + 1) =>
        degreeHadamardQueryLift (hk.trans hkr) q.1) E
  have hE2 : Probability.eventProb E2 = Probability.eventProb E :=
    PCP.DFKRS.DHK.eventProb_add_shift_eq
      (fun q : DegreeHadamardQuery t 1 × DegreeHadamardQuery t (j.1 + 1) =>
        degreeHadamardQueryLift (by omega) q.2) E
  have hE3 : Probability.eventProb E3 = Probability.eventProb E :=
    PCP.DFKRS.DHK.eventProb_add_shift_eq
      (fun q : DegreeHadamardQuery t 1 × DegreeHadamardQuery t (j.1 + 1) =>
        degreeHadamardQueryLift hkr (degreeHadamardDegreeOneMul hk q.1 q.2)) E
  exact (hUnion.trans_eq (by rw [hE0, hE1, hE2, hE3]; ring))

/-- The selected residual term in Appendix B's discrepancy comparison is at
most the rejection probability of the complete HadTest. -/
theorem additiveApproximationMulDefect_eventProb_ne_zero_le_not_accept {t r : ℕ}
    (j : Fin (r - 1))
    (hk : 1 ≤ j.1 + 2) (hkr : j.1 + 2 ≤ r)
    (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
      degreeHadamardQueryFintype t (j.1 + 1)
    Probability.eventProb (fun p : DegreeHadamardQuery t r × DegreeHadamardQuery t 1 ×
      DegreeHadamardQuery t (j.1 + 1) =>
      additiveApproximationMulDefect hk hkr A p.2.1 p.2.2 ≠ 0) ≤
      4 * Probability.eventProb (fun Q : DegreeHadamardQuery t r => A Q ≠ H Q) +
        Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept (hk.trans hkr) H s) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let _ : Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
    degreeHadamardQueryFintype t (j.1 + 1)
  have hbase := additiveApproximationMulDefect_eventProb_ne_zero_le j hk hkr A H
  have hresidual : Probability.eventProb (fun p : DegreeHadamardQuery t r ×
      DegreeHadamardQuery t 1 × DegreeHadamardQuery t (j.1 + 1) =>
      degreeHadamardTestMulRejectAt H j p.1 p.2.1 p.2.2) ≤
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept (hk.trans hkr) H s) := by
    calc
      _ = Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
          degreeHadamardTestMulReject (hk.trans hkr) H s j) :=
        (degreeHadamardTestMulReject_eventProb_eq_at (hk.trans hkr) H j).symm
      _ ≤ _ := degreeHadamardTestMulReject_eventProb_le_not_accept (hk.trans hkr) H j
  exact hbase.trans (by gcongr)

/-- The deterministic induction step in Appendix B: if the bilinear
multiplication discrepancy vanishes and an additive approximation already
agrees with an honest table through degree `k - 1`, then it agrees through
degree `k`. -/
theorem additiveApproximation_degree_le_of_mulDefect_eq_zero {t r k : ℕ}
    (hk2 : 2 ≤ k) (hkr : k ≤ r)
    (A : DegreeHadamardQuery t r →+ ZMod 2) (x : Fin t → ZMod 2)
    (hprev : ∀ Q : DegreeHadamardQuery t r, Q.1.totalDegree ≤ k - 1 →
      A Q = degreeHadamardEncode x Q)
    (hdefect : additiveApproximationMulDefect (Nat.one_le_iff_ne_zero.mpr (by omega)) hkr A = 0)
    (Q : DegreeHadamardQuery t r) (hQdegree : Q.1.totalDegree ≤ k) :
    A Q = degreeHadamardEncode x Q := by
  have hk : 1 ≤ k := by omega
  have h1r : 1 ≤ r := hk.trans hkr
  have hk1r : k - 1 ≤ r := (Nat.sub_le k 1).trans hkr
  let f : Q.1.support → DegreeHadamardQuery t r := fun d =>
    degreeHadamardMonomialQuery d.1
      (((MvPolynomial.le_totalDegree d.2).trans hQdegree).trans hkr)
  have hQsum : Q = ∑ d ∈ Q.1.support.attach, f d := by
    apply Subtype.ext
    dsimp [f]
    rw [Submodule.coe_sum]
    change Q.1 = ∑ d ∈ Q.1.support.attach, MvPolynomial.monomial d.1 1
    calc
      Q.1 = ∑ d ∈ Q.1.support, MvPolynomial.monomial d (Q.1.coeff d) := Q.1.as_sum
      _ = ∑ d ∈ Q.1.support, MvPolynomial.monomial d 1 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hne : Q.1.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have hcoeff : Q.1.coeff d = 0 ∨ Q.1.coeff d = 1 := by
          generalize hc : Q.1.coeff d = c
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [hcoeff.resolve_left hne]
      _ = ∑ d ∈ Q.1.support.attach, MvPolynomial.monomial d.1 1 :=
        (Finset.sum_attach Q.1.support fun d => MvPolynomial.monomial d 1).symm
  calc
    A Q = A (∑ d ∈ Q.1.support.attach, f d) := congrArg A hQsum
    _ = ∑ d ∈ Q.1.support.attach, A (f d) := by simp only [map_sum]
    _ = ∑ d ∈ Q.1.support.attach, degreeHadamardEncode x (f d) := by
      apply Finset.sum_congr rfl
      intro d _
      dsimp [f]
      have hdle : d.1.sum (fun _ e => e) ≤ k :=
        (MvPolynomial.le_totalDegree d.2).trans hQdegree
      by_cases hsmall : d.1.sum (fun _ e => e) ≤ k - 1
      · apply hprev
        exact (MvPolynomial.totalDegree_monomial_le d.1 (1 : ZMod 2)).trans hsmall
      have hdeq : d.1.sum (fun _ e => e) = k := by omega
      have hsupport : d.1.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hzero : d.1 = 0 := by
          rw [← Finsupp.support_eq_empty, hempty]
        simp [hzero] at hdeq
        omega
      obtain ⟨i, hi⟩ := hsupport
      let p : Fin t →₀ ℕ := d.1 - Finsupp.single i 1
      have hdi : d.1 i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hpadd : p + Finsupp.single i 1 = d.1 := by
        exact Finsupp.sub_add_single_one_cancel hdi
      have hpsum : p.sum (fun _ e => e) + 1 = k := by
        calc
          p.sum (fun _ e => e) + 1 =
              (p + Finsupp.single i 1).sum (fun _ e => e) := by
                simp [Finsupp.sum_add_index]
          _ = d.1.sum (fun _ e => e) := congrArg (fun e => e.sum (fun _ n => n)) hpadd
          _ = k := hdeq
      have hpdegree : p.sum (fun _ e => e) ≤ k - 1 := by omega
      let L : DegreeHadamardQuery t 1 := degreeHadamardCoordinateQuery t 1 le_rfl i
      let P : DegreeHadamardQuery t (k - 1) :=
        degreeHadamardMonomialQuery p hpdegree
      have hfactor : degreeHadamardQueryLift hkr
          (degreeHadamardDegreeOneMul hk L P) =
          degreeHadamardMonomialQuery d.1 (hdle.trans hkr) := by
        apply Subtype.ext
        change MvPolynomial.X i * MvPolynomial.monomial p 1 =
          MvPolynomial.monomial d.1 1
        rw [mul_comm, ← pow_one (MvPolynomial.X i),
          ← MvPolynomial.monomial_add_single, hpadd]
      have hLprev : A (degreeHadamardQueryLift h1r L) =
          degreeHadamardEncode x (degreeHadamardQueryLift h1r L) := by
        apply hprev
        change (MvPolynomial.X i : MvPolynomial (Fin t) (ZMod 2)).totalDegree ≤ k - 1
        rw [MvPolynomial.totalDegree_X]
        omega
      have hPprev : A (degreeHadamardQueryLift hk1r P) =
          degreeHadamardEncode x (degreeHadamardQueryLift hk1r P) := by
        apply hprev
        change P.1.totalDegree ≤ k - 1
        rw [← MvPolynomial.mem_restrictTotalDegree]
        exact P.2
      have hdefectEval := LinearMap.congr_fun (LinearMap.congr_fun hdefect L) P
      change A (degreeHadamardQueryLift hkr
        (degreeHadamardDegreeOneMul hk L P)) -
          A (degreeHadamardQueryLift h1r L) *
            A (degreeHadamardQueryLift hk1r P) = 0 at hdefectEval
      have hdefectEq : A (degreeHadamardQueryLift hkr
          (degreeHadamardDegreeOneMul hk L P)) =
          A (degreeHadamardQueryLift h1r L) *
            A (degreeHadamardQueryLift hk1r P) :=
        sub_eq_zero.mp hdefectEval
      rw [← hfactor, hdefectEq, hLprev, hPprev]
      simp [degreeHadamardEncode, degreeHadamardQueryLift,
        degreeHadamardDegreeOneMul, MvPolynomial.eval_mul]
    _ = degreeHadamardEncode x (∑ d ∈ Q.1.support.attach, f d) := by
      unfold degreeHadamardEncode
      rw [Submodule.coe_sum]
      exact (MvPolynomial.eval_sum Q.1.support.attach (fun d => (f d).1) x).symm
    _ = degreeHadamardEncode x Q := (congrArg (degreeHadamardEncode x) hQsum).symm

/-- The Appendix B discrepancy is nonzero as soon as the degree-`k` induction
fails above the already-correct degree-`k - 1` part. -/
theorem additiveApproximationMulDefect_ne_zero_of_degree_disagreement {t r k : ℕ}
    (hk2 : 2 ≤ k) (hkr : k ≤ r)
    (A : DegreeHadamardQuery t r →+ ZMod 2) (x : Fin t → ZMod 2)
    (hprev : ∀ Q : DegreeHadamardQuery t r, Q.1.totalDegree ≤ k - 1 →
      A Q = degreeHadamardEncode x Q)
    (Q : DegreeHadamardQuery t r) (hQdegree : Q.1.totalDegree ≤ k)
    (hdisagree : A Q ≠ degreeHadamardEncode x Q) :
    additiveApproximationMulDefect (Nat.one_le_iff_ne_zero.mpr (by omega)) hkr A ≠ 0 := by
  intro hzero
  exact hdisagree
    (additiveApproximation_degree_le_of_mulDefect_eq_zero hk2 hkr A x hprev hzero Q hQdegree)

/-- The deterministic core of Appendix B's base case: if an additive
approximation agrees with `H` on a unit translate and its anchor, then an
accepted unit residual forces the approximation to preserve the unit. -/
theorem additiveApproximation_one_of_unit_residual {t r : ℕ}
    (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (R : DegreeHadamardQuery t r)
    (hR : A R = H R)
    (hOneR : A (degreeHadamardOneQuery t r + R) =
      H (degreeHadamardOneQuery t r + R))
    (hUnit : H (degreeHadamardOneQuery t r + R) - H R = 1) :
    A (degreeHadamardOneQuery t r) = 1 := by
  apply add_right_cancel (b := H R)
  calc
    A (degreeHadamardOneQuery t r) + H R =
        A (degreeHadamardOneQuery t r + R) := by rw [A.map_add, hR]
    _ = H (degreeHadamardOneQuery t r + R) := hOneR
    _ = 1 + H R := sub_eq_iff_eq_add.mp hUnit

/-- Translation by the unit query, the change of variables used in Appendix B's
base-case union bound. -/
def degreeHadamardQueryUnitTranslate (t r : ℕ) :
    DegreeHadamardQuery t r → DegreeHadamardQuery t r :=
  fun R => degreeHadamardOneQuery t r + R

/-- Unit-query translation is self-inverse in characteristic two. -/
theorem degreeHadamardQueryUnitTranslate_involutive (t r : ℕ)
    (R : DegreeHadamardQuery t r) :
    degreeHadamardQueryUnitTranslate t r
      (degreeHadamardQueryUnitTranslate t r R) = R := by
  apply Subtype.ext
  change (1 : MvPolynomial (Fin t) (ZMod 2)) + (1 + R.1) = R.1
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The unit translation as an equivalence of the degree-bounded query
space. -/
def degreeHadamardQueryUnitTranslateEquiv (t r : ℕ) :
    DegreeHadamardQuery t r ≃ DegreeHadamardQuery t r where
  toFun := degreeHadamardQueryUnitTranslate t r
  invFun := degreeHadamardQueryUnitTranslate t r
  left_inv := degreeHadamardQueryUnitTranslate_involutive t r
  right_inv := degreeHadamardQueryUnitTranslate_involutive t r

/-- Uniform distance events are invariant under translation by the unit query. -/
theorem degreeHadamard_eventProb_unit_translate {t r : ℕ}
    [Fintype (DegreeHadamardQuery t r)]
    (E : DegreeHadamardQuery t r → Prop) :
    Probability.eventProb (fun R => E (degreeHadamardQueryUnitTranslate t r R)) =
      Probability.eventProb E := by
  exact Probability.eventProb_equiv (degreeHadamardQueryUnitTranslateEquiv t r)
    (fun R => E (degreeHadamardQueryUnitTranslate t r R)) E (fun _ => Iff.rfl)

/-- Appendix B's base-case union bound produces a single query where the
additive approximation agrees at both ends of the unit translate and the unit
test accepts. -/
theorem exists_unit_residual_good_sample {t r : ℕ}
    [Fintype (DegreeHadamardQuery t r)] [Nonempty (DegreeHadamardQuery t r)]
    (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2) {δ : ℝ}
    (hclose : Probability.eventProb (fun Q => H Q ≠ A Q) ≤ δ)
    (hunit : Probability.eventProb (fun R =>
      H (degreeHadamardOneQuery t r + R) - H R ≠ 1) ≤ δ)
    (hδ : 3 * δ < 1) :
    ∃ R : DegreeHadamardQuery t r,
      A R = H R ∧
      A (degreeHadamardOneQuery t r + R) = H (degreeHadamardOneQuery t r + R) ∧
      H (degreeHadamardOneQuery t r + R) - H R = 1 := by
  let Bad : Fin 3 → DegreeHadamardQuery t r → Prop := fun i R =>
    match i with
    | 0 => H R ≠ A R
    | 1 => H (degreeHadamardQueryUnitTranslate t r R) ≠
        A (degreeHadamardQueryUnitTranslate t r R)
    | 2 => H (degreeHadamardOneQuery t r + R) - H R ≠ 1
  have hbad : ∀ i : Fin 3, Probability.eventProb (Bad i) ≤ δ := by
    intro i
    fin_cases i
    · exact hclose
    · calc
        Probability.eventProb (Bad 1) = Probability.eventProb (fun Q => H Q ≠ A Q) := by
          simpa [Bad] using degreeHadamard_eventProb_unit_translate
            (fun Q => H Q ≠ A Q)
        _ ≤ δ := hclose
    · exact hunit
  by_contra hgood
  have hcover : ∀ R : DegreeHadamardQuery t r, ∃ i : Fin 3, Bad i R := by
    intro R
    by_cases hR : H R ≠ A R
    · exact ⟨0, hR⟩
    by_cases hOneR : H (degreeHadamardQueryUnitTranslate t r R) ≠
        A (degreeHadamardQueryUnitTranslate t r R)
    · exact ⟨1, hOneR⟩
    by_cases hUnit : H (degreeHadamardOneQuery t r + R) - H R ≠ 1
    · exact ⟨2, hUnit⟩
    exfalso
    apply hgood
    have hReq : H R = A R := not_not.mp hR
    have hOneReq : H (degreeHadamardQueryUnitTranslate t r R) =
        A (degreeHadamardQueryUnitTranslate t r R) := not_not.mp hOneR
    have hUnitEq : H (degreeHadamardOneQuery t r + R) - H R = 1 := not_not.mp hUnit
    refine ⟨R, hReq.symm, ?_, hUnitEq⟩
    simpa [degreeHadamardQueryUnitTranslate] using hOneReq.symm
  have hevent : (fun R : DegreeHadamardQuery t r => ∃ i : Fin 3, Bad i R) =
      fun _ => True := by
    funext R
    apply propext
    constructor
    · intro _
      trivial
    · intro _
      exact hcover R
  have hprob : Probability.eventProb (fun R : DegreeHadamardQuery t r => ∃ i : Fin 3, Bad i R) = 1 := by
    rw [hevent, Probability.eventProb_const]
    simp [Probability.propIndicator]
  have hunion := Probability.eventProb_exists_le_sum Bad
  have hsum : (∑ i : Fin 3, Probability.eventProb (Bad i)) ≤ 3 * δ := by
    calc
      (∑ i : Fin 3, Probability.eventProb (Bad i)) ≤ ∑ _i : Fin 3, δ :=
        Finset.sum_le_sum fun i _ => hbad i
      _ = 3 * δ := by simp [nsmul_eq_mul]
  rw [hprob] at hunion
  linarith

/-- Appendix B's base case: the additive BLR approximation preserves the
unit whenever the closeness and unit-residual error budgets total below one. -/
theorem additiveApproximation_one_of_prob_bounds {t r : ℕ}
    [Fintype (DegreeHadamardQuery t r)] [Nonempty (DegreeHadamardQuery t r)]
    (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2) {δ : ℝ}
    (hclose : Probability.eventProb (fun Q => H Q ≠ A Q) ≤ δ)
    (hunit : Probability.eventProb (fun R =>
      H (degreeHadamardOneQuery t r + R) - H R ≠ 1) ≤ δ)
    (hδ : 3 * δ < 1) :
    A (degreeHadamardOneQuery t r) = 1 := by
  obtain ⟨R, hR, hOneR, hUnit⟩ :=
    exists_unit_residual_good_sample A H hclose hunit hδ
  exact additiveApproximation_one_of_unit_residual A H R hR hOneR hUnit

/-- A nonconstant monomial of total degree at most one is a coordinate
variable. This is the monomial classification used in Appendix B's degree-one
base case. -/
theorem degreeHadamardExponent_eq_zero_or_single_of_sum_le_one {ι : Type*}
    [DecidableEq ι] (d : ι →₀ ℕ) (hd : d.sum (fun _ e => e) ≤ 1) :
    d = 0 ∨ ∃ i, d = Finsupp.single i 1 := by
  by_cases hzero : d = 0
  · exact Or.inl hzero
  right
  have hsupport : d.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    apply hzero
    rw [← Finsupp.support_eq_empty, hempty]
  obtain ⟨i, hi⟩ := hsupport
  refine ⟨i, Finsupp.ext fun j => ?_⟩
  by_cases hji : j = i
  · subst j
    rw [Finsupp.single_eq_same]
    have hle : d i ≤ d.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hpos : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp hi)
    omega
  · rw [Finsupp.single_eq_of_ne hji]
    by_contra hjzero
    have hj : j ∈ d.support := Finsupp.mem_support_iff.mpr hjzero
    have hpair : ({i, j} : Finset ι) ⊆ d.support := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hi
      · exact hj
    have hle : d i + d j ≤ d.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      calc
        d i + d j = ∑ k ∈ ({i, j} : Finset ι), d k := by
          rw [Finset.sum_insert]
          · simp
          · simpa using Ne.symm hji
        _ ≤ ∑ k ∈ d.support, d k := Finset.sum_le_sum_of_subset hpair
    have hi_pos : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp hi)
    have hj_pos : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr hjzero
    omega

/-- A degree-one binary query is its constant coefficient plus its homogeneous
linear coefficient vector.  This is the finite form of the paper's
observation that homogeneous linear queries make up one of the two affine
linear cosets. -/
theorem degreeHadamardQuery_degree_one_normalForm {t : ℕ}
    (Q : DegreeHadamardQuery t 1) :
    degreeHadamardConstantQuery t 1 (Q.1.coeff 0) +
      homogeneousHadamardDegreeQuery le_rfl
        (fun i => Q.1.coeff (Finsupp.single i 1)) = Q := by
  apply Subtype.ext
  apply MvPolynomial.ext
  intro d
  have hQdegree : Q.1.totalDegree ≤ 1 := by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    exact Q.2
  by_cases hdzero : d = 0
  · subst d
    change (MvPolynomial.C (Q.1.coeff 0) +
      ∑ i : Fin t, MvPolynomial.C (Q.1.coeff (Finsupp.single i 1)) *
        MvPolynomial.X i).coeff 0 = Q.1.coeff 0
    rw [AddMonoidAlgebra.coeff_add, coeff_fintype_sum]
    simp_rw [MvPolynomial.C_mul_X_eq_monomial]
    have h0 : ∀ i : Fin t, (0 : Fin t →₀ ℕ) ≠ Finsupp.single i 1 := fun i =>
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_monomial, h0]
  · by_cases hdsingle : ∃ i : Fin t, d = Finsupp.single i 1
    · rcases hdsingle with ⟨i, rfl⟩
      have hsingle : Finsupp.single i 1 ≠ (0 : Fin t →₀ ℕ) :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have hzero : (0 : Fin t →₀ ℕ) ≠ Finsupp.single i 1 := Ne.symm hsingle
      change (MvPolynomial.C (Q.1.coeff 0) +
        ∑ j : Fin t, MvPolynomial.C (Q.1.coeff (Finsupp.single j 1)) *
          MvPolynomial.X j).coeff (Finsupp.single i 1) =
        Q.1.coeff (Finsupp.single i 1)
      rw [AddMonoidAlgebra.coeff_add, coeff_fintype_sum]
      simp_rw [MvPolynomial.C_mul_X_eq_monomial]
      simp [MvPolynomial.coeff_monomial, Finsupp.single_eq_single_iff, hzero]
    · have hcoeff : Q.1.coeff d = 0 := by
        by_contra hcoeff
        have hdmem : d ∈ Q.1.support := Finsupp.mem_support_iff.mpr hcoeff
        rcases degreeHadamardExponent_eq_zero_or_single_of_sum_le_one d
            ((MvPolynomial.le_totalDegree hdmem).trans hQdegree) with hzero | ⟨i, hi⟩
        · exact hdzero hzero
        · exact hdsingle ⟨i, hi⟩
      have hzero : (0 : Fin t →₀ ℕ) ≠ d := Ne.symm hdzero
      have hsingle : ∀ i : Fin t, Finsupp.single i 1 ≠ d := by
        intro i hi
        exact hdsingle ⟨i, hi.symm⟩
      change (MvPolynomial.C (Q.1.coeff 0) +
        ∑ i : Fin t, MvPolynomial.C (Q.1.coeff (Finsupp.single i 1)) *
          MvPolynomial.X i).coeff d = Q.1.coeff d
      rw [AddMonoidAlgebra.coeff_add, coeff_fintype_sum]
      simp_rw [MvPolynomial.C_mul_X_eq_monomial]
      simp [MvPolynomial.coeff_monomial, hsingle, hzero, hcoeff, hdzero,
        fun i => (hsingle i).symm]

/-- The degree-one query space is equivalent to the product of a constant bit and a
homogeneous linear query. This equivalence gives the two equal fibers used in Lemma 4.7. -/
noncomputable def degreeOneHadamardQueryEquiv (t : ℕ) :
    ZMod 2 × HomogeneousHadamardQuery t ≃ DegreeHadamardQuery t 1 where
  toFun p := degreeHadamardConstantQuery t 1 p.1 +
    homogeneousHadamardDegreeQuery le_rfl p.2
  invFun Q := (Q.1.coeff 0, fun i => Q.1.coeff (Finsupp.single i 1))
  left_inv p := by
    rcases p with ⟨b, L⟩
    apply Prod.ext
    · change (degreeHadamardConstantQuery t 1 b +
        homogeneousHadamardDegreeQuery le_rfl L).1.coeff 0 = b
      change (MvPolynomial.C b + ∑ i : Fin t, MvPolynomial.C (L i) *
        MvPolynomial.X i).coeff 0 = b
      rw [AddMonoidAlgebra.coeff_add, coeff_fintype_sum]
      simp_rw [MvPolynomial.C_mul_X_eq_monomial]
      have h0 : ∀ i : Fin t, (0 : Fin t →₀ ℕ) ≠ Finsupp.single i 1 := fun i =>
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp [MvPolynomial.coeff_monomial, h0]
    · funext i
      have hsingle : Finsupp.single i 1 ≠ (0 : Fin t →₀ ℕ) :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have hzero : (0 : Fin t →₀ ℕ) ≠ Finsupp.single i 1 := Ne.symm hsingle
      change (degreeHadamardConstantQuery t 1 b +
        homogeneousHadamardDegreeQuery le_rfl L).1.coeff (Finsupp.single i 1) = L i
      change (MvPolynomial.C b + ∑ j : Fin t, MvPolynomial.C (L j) *
        MvPolynomial.X j).coeff (Finsupp.single i 1) = L i
      rw [AddMonoidAlgebra.coeff_add, coeff_fintype_sum]
      simp_rw [MvPolynomial.C_mul_X_eq_monomial]
      simp [MvPolynomial.coeff_monomial, Finsupp.single_eq_single_iff, hzero]
  right_inv Q := degreeHadamardQuery_degree_one_normalForm Q

/-- A bad event on homogeneous linear queries has density at most twice its
density on all degree-one queries.  This is the exact half-density step in
the first summand of Lemma 4.7. -/
theorem homogeneousHadamardDegreeQuery_eventProb_le_two_mul {t : ℕ}
    (E : DegreeHadamardQuery t 1 → Prop) :
    letI : Fintype (DegreeHadamardQuery t 1) :=
      degreeHadamardQueryFintype t 1
    Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
      E (homogeneousHadamardDegreeQuery le_rfl L)) ≤
      2 * Probability.eventProb E := by
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let e := degreeOneHadamardQueryEquiv t
  have hzero (L : HomogeneousHadamardQuery t) :
      e (0, L) = homogeneousHadamardDegreeQuery le_rfl L := by
    apply Subtype.ext
    simp [e, degreeOneHadamardQueryEquiv, degreeHadamardConstantQuery,
      homogeneousHadamardDegreeQuery]
  have hproduct : Probability.eventProb (fun p : ZMod 2 × HomogeneousHadamardQuery t =>
      E (e p)) =
      (Probability.eventProb (fun L : HomogeneousHadamardQuery t => E (e (0, L))) +
        Probability.eventProb (fun L : HomogeneousHadamardQuery t => E (e (1, L)))) / 2 := by
    classical
    unfold Probability.eventProb Probability.avg
    rw [Fintype.card_prod, ZMod.card, Fintype.sum_prod_type]
    have hne : (0 : ZMod 2) ≠ 1 := by decide
    have hsum (f : ZMod 2 → ℝ) : ∑ z : ZMod 2, f z = f 0 + f 1 := by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
        ext z
        fin_cases z
        · constructor
          · intro _
            exact Finset.mem_insert_self _ _
          · intro _
            exact Finset.mem_univ _
        · constructor
          · intro _
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · intro _
            exact Finset.mem_univ _
      rw [huniv]
      simp [hne]
    rw [hsum]
    have hcard : (Fintype.card (HomogeneousHadamardQuery t) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp
    norm_num [Nat.cast_mul]
    ring
  have hnonneg : 0 ≤ Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
      E (e (1, L))) := Probability.eventProb_nonneg _
  have hle : Probability.eventProb (fun L : HomogeneousHadamardQuery t => E (e (0, L))) ≤
      2 * Probability.eventProb (fun p : ZMod 2 × HomogeneousHadamardQuery t => E (e p)) := by
    rw [hproduct]
    linarith
  calc
    Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        E (homogeneousHadamardDegreeQuery le_rfl L)) =
      Probability.eventProb (fun L : HomogeneousHadamardQuery t => E (e (0, L))) := by
        congr 1
        funext L
        rw [hzero]
    _ ≤ 2 * Probability.eventProb (fun p : ZMod 2 × HomogeneousHadamardQuery t => E (e p)) := hle
    _ = 2 * Probability.eventProb E := by
      rw [PCP.DFKRS.DHK.eventProb_comp_equiv e E]

/-- The homogeneous-query density bound after including degree-one queries in
any degree-`r` space.  This is the form used in
Lemma 4.7's first summand. -/
theorem homogeneousHadamardDegreeQueryLift_eventProb_le_two_mul {t r : ℕ}
    (hr : 1 ≤ r) (E : DegreeHadamardQuery t r → Prop) :
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
      E (homogeneousHadamardDegreeQuery hr L)) ≤
      2 * Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
        E (degreeHadamardQueryLift hr Q)) := by
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  simpa only [degreeHadamardQueryLift, homogeneousHadamardDegreeQuery] using
    (homogeneousHadamardDegreeQuery_eventProb_le_two_mul
      (fun Q : DegreeHadamardQuery t 1 => E (degreeHadamardQueryLift hr Q)))

/-- Appendix B's degree-one monomial step: an additive approximation that
preserves the unit agrees with its coordinate table on every degree-one
monomial. -/
theorem additiveApproximation_monomial_of_degree_le_one {t r : ℕ} (hr : 1 ≤ r)
    (A : DegreeHadamardQuery t r →+ ZMod 2)
    (hAone : A (degreeHadamardOneQuery t r) = 1)
    (d : Fin t →₀ ℕ) (hd : d.sum (fun _ e => e) ≤ 1) :
    A (degreeHadamardMonomialQuery d (hd.trans hr)) =
      degreeHadamardEncode (degreeHadamardSyntacticPoint hr A)
        (degreeHadamardMonomialQuery d (hd.trans hr)) := by
  rcases degreeHadamardExponent_eq_zero_or_single_of_sum_le_one d hd with hzero | ⟨i, hi⟩
  · subst d
    have hmonomial : degreeHadamardMonomialQuery 0 (hd.trans hr) =
        degreeHadamardOneQuery t r := by
      apply Subtype.ext
      simp [degreeHadamardMonomialQuery, degreeHadamardOneQuery]
    rw [hmonomial, hAone, degreeHadamardEncode_one]
  · subst d
    have hmonomial : degreeHadamardMonomialQuery (Finsupp.single i 1) (hd.trans hr) =
        degreeHadamardCoordinateQuery t r hr i := by
      apply Subtype.ext
      simpa [degreeHadamardMonomialQuery, degreeHadamardCoordinateQuery] using
        (MvPolynomial.X_pow_eq_monomial (R := ZMod 2) (n := i) (e := 1)).symm
    rw [hmonomial, degreeHadamardEncode_coordinate]
    rfl

/-- Appendix B's degree-one base case: every additive approximation preserving
the unit is the honest coordinate-evaluation table on degree-one queries. -/
theorem additiveApproximation_degree_one_eval {t r : ℕ} (hr : 1 ≤ r)
    (A : DegreeHadamardQuery t r →+ ZMod 2)
    (hAone : A (degreeHadamardOneQuery t r) = 1)
    (Q : DegreeHadamardQuery t r) (hQdegree : Q.1.totalDegree ≤ 1) :
    A Q = degreeHadamardEncode (degreeHadamardSyntacticPoint hr A) Q := by
  let f : Q.1.support → DegreeHadamardQuery t r := fun d =>
    degreeHadamardMonomialQuery d.1
      (((MvPolynomial.le_totalDegree d.2).trans hQdegree).trans hr)
  have hQsum : Q = ∑ d ∈ Q.1.support.attach, f d := by
    apply Subtype.ext
    dsimp [f]
    rw [Submodule.coe_sum]
    change Q.1 = ∑ d ∈ Q.1.support.attach, MvPolynomial.monomial d.1 1
    calc
      Q.1 = ∑ d ∈ Q.1.support, MvPolynomial.monomial d (Q.1.coeff d) := Q.1.as_sum
      _ = ∑ d ∈ Q.1.support, MvPolynomial.monomial d 1 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hne : Q.1.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have hcoeff : Q.1.coeff d = 0 ∨ Q.1.coeff d = 1 := by
          generalize hc : Q.1.coeff d = c
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [hcoeff.resolve_left hne]
      _ = ∑ d ∈ Q.1.support.attach, MvPolynomial.monomial d.1 1 :=
        (Finset.sum_attach Q.1.support fun d => MvPolynomial.monomial d 1).symm
  calc
    A Q = A (∑ d ∈ Q.1.support.attach, f d) := congrArg A hQsum
    _ = ∑ d ∈ Q.1.support.attach, A (f d) := by simp only [map_sum]
    _ = ∑ d ∈ Q.1.support.attach,
        degreeHadamardEncode (degreeHadamardSyntacticPoint hr A) (f d) := by
      apply Finset.sum_congr rfl
      intro d _
      exact additiveApproximation_monomial_of_degree_le_one hr A hAone d.1
        ((MvPolynomial.le_totalDegree d.2).trans hQdegree)
    _ = degreeHadamardEncode (degreeHadamardSyntacticPoint hr A)
        (∑ d ∈ Q.1.support.attach, f d) := by
      unfold degreeHadamardEncode
      rw [Submodule.coe_sum]
      exact (MvPolynomial.eval_sum Q.1.support.attach (fun d => (f d).1)
        (degreeHadamardSyntacticPoint hr A)).symm
    _ = degreeHadamardEncode (degreeHadamardSyntacticPoint hr A) Q :=
      (congrArg (degreeHadamardEncode (degreeHadamardSyntacticPoint hr A)) hQsum).symm

/-- The finite-field distance fact for a nonzero linear functional over the
binary field. This is the one-dimensional fiber estimate in Appendix B's
bilinear degree-two argument. -/
theorem linearMap_eventProb_ne_zero_eq_half {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (g : V →ₗ[ZMod 2] ZMod 2) (hg : g ≠ 0) :
    Probability.eventProb (fun x => g x ≠ 0) = 1 / 2 := by
  classical
  have hchar (x : V) : x + x = 0 := by
    rw [← two_smul (ZMod 2) x]
    show (2 : ZMod 2) • x = 0
    have htwo : (2 : ZMod 2) = 0 := by exact ZMod.natCast_self 2
    rw [htwo, zero_smul]
  have hexists : ∃ x : V, g x ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext x
    exact h x
  obtain ⟨x0, hx0⟩ := hexists
  have hx0one : g x0 = 1 := by
    generalize hgx : g x0 = b
    fin_cases b
    · exact (hx0 hgx).elim
    · rfl
  let e : {x : V // g x = 0} ≃ {x : V // g x ≠ 0} := {
    toFun := fun x => ⟨x.1 + x0, by
      rw [g.map_add, x.property, hx0one]
      decide⟩
    invFun := fun x => ⟨x.1 + x0, by
      rw [g.map_add, hx0one]
      generalize hgx : g x.1 = b
      fin_cases b
      · exact (x.property hgx).elim
      · decide⟩
    left_inv := by
      intro x
      apply Subtype.ext
      change (x.1 + x0) + x0 = x.1
      rw [add_assoc, hchar, add_zero]
    right_inv := by
      intro x
      apply Subtype.ext
      change (x.1 + x0) + x0 = x.1
      rw [add_assoc, hchar, add_zero] }
  have hcard : Fintype.card {x : V // g x = 0} =
      Fintype.card {x : V // g x ≠ 0} := Fintype.card_congr e
  have hcompl := Fintype.card_subtype_compl (fun x : V => g x = 0)
  have hcompl' : Fintype.card {x : V // g x ≠ 0} =
      Fintype.card V - Fintype.card {x : V // g x = 0} := by
    exact hcompl
  have hsum : 2 * Fintype.card {x : V // g x ≠ 0} = Fintype.card V := by
    omega
  rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div]
  rw [← Fintype.card_subtype]
  have hV : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsumR : (2 : ℝ) * Fintype.card {x : V // g x ≠ 0} = Fintype.card V := by
    exact_mod_cast hsum
  have hhalf : (Fintype.card {x : V // g x ≠ 0} : ℝ) =
      (Fintype.card V : ℝ) / 2 := by
    linarith
  rw [hhalf]
  field_simp

/-- The binary-field degree-two distance estimate used in Appendix B: a
nonzero bilinear form is nonzero on at least one quarter of the product
space. The proof applies the exact linear half-fiber bound in each factor. -/
theorem bilinearMap_eventProb_ne_zero_ge_quarter {U V : Type*}
    [AddCommGroup U] [AddCommGroup V]
    [Module (ZMod 2) U] [Module (ZMod 2) V] [Fintype U] [Fintype V]
    (B : U →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hB : B ≠ 0) :
    (1 / 4 : ℝ) ≤ Probability.eventProb (fun p : U × V => B p.1 p.2 ≠ 0) := by
  classical
  have hhalfU (g : U →ₗ[ZMod 2] ZMod 2) (hg : g ≠ 0) :
      2 * Fintype.card {u : U // g u ≠ 0} = Fintype.card U := by
    have hprob := linearMap_eventProb_ne_zero_eq_half g hg
    rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div,
      ← Fintype.card_subtype] at hprob
    have hU : (Fintype.card U : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp [hU] at hprob
    simpa [Nat.mul_comm] using
      (show Fintype.card {u : U // g u ≠ 0} * 2 = Fintype.card U by
        exact_mod_cast hprob)
  have hhalfV (g : V →ₗ[ZMod 2] ZMod 2) (hg : g ≠ 0) :
      2 * Fintype.card {v : V // g v ≠ 0} = Fintype.card V := by
    have hprob := linearMap_eventProb_ne_zero_eq_half g hg
    rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div,
      ← Fintype.card_subtype] at hprob
    have hV : (Fintype.card V : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp [hV] at hprob
    simpa [Nat.mul_comm] using
      (show Fintype.card {v : V // g v ≠ 0} * 2 = Fintype.card V by
        exact_mod_cast hprob)
  have hu : ∃ u : U, B u ≠ 0 := by
    by_contra h
    push Not at h
    apply hB
    ext u v
    exact LinearMap.congr_fun (h u) v
  obtain ⟨u0, hu0⟩ := hu
  have hv : ∃ v : V, B u0 v ≠ 0 := by
    by_contra h
    push Not at h
    apply hu0
    ext v
    exact h v
  obtain ⟨v0, hv0⟩ := hv
  let gU : U →ₗ[ZMod 2] ZMod 2 := B.flip v0
  have hgU : gU ≠ 0 := by
    intro h
    apply hv0
    simpa [gU] using LinearMap.congr_fun h u0
  let s : Finset U := Finset.univ.filter fun u => B u v0 ≠ 0
  have hs_card : s.card = Fintype.card {u : U // gU u ≠ 0} := by
    unfold s
    rw [← Fintype.card_subtype]
    rfl
  let fiber : U → ℕ := fun u => Fintype.card {v : V // B u v ≠ 0}
  have hfiber (u : U) (hmem : u ∈ s) : 2 * fiber u = Fintype.card V := by
    apply hhalfV (B u)
    intro hzero
    have hne : B u v0 ≠ 0 := by simpa [s] using hmem
    exact hne (LinearMap.congr_fun hzero v0)
  have hsub : s.sum fiber ≤ Finset.univ.sum fiber :=
    Finset.sum_le_sum_of_subset (by simp [s])
  have hsum_s : 2 * s.sum fiber = s.card * Fintype.card V := by
    rw [Finset.mul_sum]
    calc
      ∑ x ∈ s, 2 * fiber x = ∑ x ∈ s, Fintype.card V := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hfiber x hx
      _ = s.card * Fintype.card V := by simp
  have hequiv : Fintype.card {p : U × V // B p.1 p.2 ≠ 0} =
      Finset.univ.sum fiber := by
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun u v => B u v ≠ 0),
      Fintype.card_sigma]
  have hS : 2 * s.card = Fintype.card U := by
    rw [hs_card]
    exact hhalfU gU hgU
  have hcard : Fintype.card U * Fintype.card V ≤
      4 * Fintype.card {p : U × V // B p.1 p.2 ≠ 0} := by
    rw [hequiv]
    calc
      Fintype.card U * Fintype.card V = 4 * s.sum fiber := by
        calc
          Fintype.card U * Fintype.card V = (2 * s.card) * Fintype.card V := by rw [hS]
          _ = 2 * (s.card * Fintype.card V) := by ring
          _ = 2 * (2 * s.sum fiber) := by rw [hsum_s]
          _ = 4 * s.sum fiber := by ring
      _ ≤ 4 * Finset.univ.sum fiber := Nat.mul_le_mul_left 4 hsub
  rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div,
    ← Fintype.card_subtype, Fintype.card_prod]
  rw [Nat.cast_mul]
  have hUpos : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ (mul_pos hUpos hVpos)).mpr
  calc
    (1 / 4 : ℝ) * ((Fintype.card U : ℝ) * Fintype.card V) =
        ((Fintype.card U : ℝ) * Fintype.card V) / 4 := by ring
    _ ≤ (4 * Fintype.card {p : U × V // B p.1 p.2 ≠ 0}) / 4 := by
      apply div_le_div_of_nonneg_right
      · exact_mod_cast hcard
      · norm_num
    _ = Fintype.card {p : U × V // B p.1 p.2 ≠ 0} := by ring

/-- Appendix B's numerical contradiction at one degree-induction step. A
degree-`j + 2` disagreement forces HadTest rejection probability at least
`1 / 20`. -/
theorem degreeHadamardTest_reject_lower_of_degree_disagreement {t r : ℕ}
    (j : Fin (r - 1))
    (hk : 1 ≤ j.1 + 2) (hkr : j.1 + 2 ≤ r)
    (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (x : Fin t → ZMod 2)
    (hprev : ∀ Q : DegreeHadamardQuery t r, Q.1.totalDegree ≤ j.1 + 1 →
      A Q = degreeHadamardEncode x Q)
    (Q : DegreeHadamardQuery t r) (hQdegree : Q.1.totalDegree ≤ j.1 + 2)
    (hdisagree : A Q ≠ degreeHadamardEncode x Q) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
      degreeHadamardQueryFintype t (j.1 + 1)
    Probability.eventProb (fun Q : DegreeHadamardQuery t r => A Q ≠ H Q) ≤
      Probability.eventProb (degreeHadamardBLRReject H) →
      (1 / 4 : ℝ) ≤ 5 * Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept (hk.trans hkr) H s) := by
  intro happrox
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let _ : Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
    degreeHadamardQueryFintype t (j.1 + 1)
  let _ : Fintype (DegreeHadamardQuery t (j.1 + 2 - 1)) :=
    degreeHadamardQueryFintype t (j.1 + 2 - 1)
  have hdefect : additiveApproximationMulDefect hk hkr A ≠ 0 :=
    additiveApproximationMulDefect_ne_zero_of_degree_disagreement
      (by omega) hkr A x hprev Q hQdegree hdisagree
  have hlower := bilinearMap_eventProb_ne_zero_ge_quarter
    (additiveApproximationMulDefect hk hkr A) hdefect
  have hupper := additiveApproximationMulDefect_eventProb_ne_zero_le_not_accept
    j hk hkr A H
  let D : DegreeHadamardQuery t 1 × DegreeHadamardQuery t (j.1 + 1) → Prop :=
    fun p => additiveApproximationMulDefect hk hkr A p.1 p.2 ≠ 0
  have hDprob : Probability.eventProb (fun p : DegreeHadamardQuery t r ×
      DegreeHadamardQuery t 1 × DegreeHadamardQuery t (j.1 + 1) => D p.2) =
      Probability.eventProb D := by
    calc
      _ = Probability.eventProb (fun p : (DegreeHadamardQuery t 1 ×
          DegreeHadamardQuery t (j.1 + 1)) × DegreeHadamardQuery t r => D p.1) := by
        exact PCP.DFKRS.DHK.eventProb_comp_equiv
          (Equiv.prodComm (DegreeHadamardQuery t r)
            (DegreeHadamardQuery t 1 × DegreeHadamardQuery t (j.1 + 1)))
          (fun p => D p.1)
      _ = _ := PCP.DFKRS.DHK.eventProb_fst D
  have hblr : Probability.eventProb (degreeHadamardBLRReject H) ≤
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept (hk.trans hkr) H s) :=
    degreeHadamardBLRReject_eventProb_le_not_accept (hk.trans hkr) H
  change (1 / 4 : ℝ) ≤ Probability.eventProb D at hlower
  change Probability.eventProb (fun p : DegreeHadamardQuery t r ×
    DegreeHadamardQuery t 1 × DegreeHadamardQuery t (j.1 + 1) => D p.2) ≤ _ at hupper
  rw [hDprob] at hupper
  nlinarith

/-- Appendix B's degree induction: once the additive approximation preserves
the unit, a HadTest rejection probability below `1 / 20` forces it to be the
honest degree-Hadamard table determined by its coordinates. -/
theorem additiveApproximation_eq_encode_of_hadTest_reject_lt_one_twentieth {t r : ℕ}
    (hr : 1 ≤ r) (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (hAone : A (degreeHadamardOneQuery t r) = 1)
    (happrox : letI : Fintype (DegreeHadamardQuery t r) :=
      degreeHadamardQueryFintype t r
      Probability.eventProb (fun Q : DegreeHadamardQuery t r => A Q ≠ H Q) ≤
        Probability.eventProb (degreeHadamardBLRReject H))
    (hreject : letI : Fintype (DegreeHadamardQuery t r) :=
      degreeHadamardQueryFintype t r
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) < 1 / 20) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    ∀ Q : DegreeHadamardQuery t r,
      A Q = degreeHadamardEncode (degreeHadamardSyntacticPoint hr A) Q := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let x := degreeHadamardSyntacticPoint hr A
  have hbase : ∀ Q : DegreeHadamardQuery t r, Q.1.totalDegree ≤ 1 →
      A Q = degreeHadamardEncode x Q := by
    intro Q hQdegree
    exact additiveApproximation_degree_one_eval hr A hAone Q hQdegree
  have hdegree : ∀ n : ℕ, n ≤ r → ∀ Q : DegreeHadamardQuery t r,
      Q.1.totalDegree ≤ n → A Q = degreeHadamardEncode x Q := by
    intro n hnr
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro Q hQdegree
        by_cases hn : n ≤ 1
        · exact hbase Q (hQdegree.trans hn)
        · have hn2 : 2 ≤ n := by omega
          let j : Fin (r - 1) := ⟨n - 2, by omega⟩
          have hprev : ∀ Q' : DegreeHadamardQuery t r, Q'.1.totalDegree ≤ j.1 + 1 →
              A Q' = degreeHadamardEncode x Q' := by
            intro Q' hQ'degree
            apply ih Q'.1.totalDegree
            · dsimp [j] at hQ'degree
              omega
            · rw [← MvPolynomial.mem_restrictTotalDegree]
              exact Q'.2
            · exact le_rfl
          by_contra hdisagree
          have hlower := degreeHadamardTest_reject_lower_of_degree_disagreement
            j (by omega) (by omega) A H x hprev Q (by
              have hj : j.1 + 2 = n := by
                dsimp [j]
                omega
              rw [hj]
              exact hQdegree) hdisagree happrox
          nlinarith
  intro Q
  exact hdegree r le_rfl Q (by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    exact Q.2)

/-- Appendix B's soundness assembly for a fixed BLR additive approximation. -/
theorem additiveApproximation_eq_encode_of_blr_and_hadTest_reject_lt_one_twentieth
    {t r : ℕ} (hr : 1 ≤ r) (A : DegreeHadamardQuery t r →+ ZMod 2)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (hclose : letI : Fintype (DegreeHadamardQuery t r) :=
      degreeHadamardQueryFintype t r
      Probability.eventProb (fun Q : DegreeHadamardQuery t r => H Q ≠ A Q) ≤
        Probability.eventProb (degreeHadamardBLRReject H))
    (hreject : letI : Fintype (DegreeHadamardQuery t r) :=
      degreeHadamardQueryFintype t r
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) < 1 / 20) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    ∀ Q : DegreeHadamardQuery t r,
      A Q = degreeHadamardEncode (degreeHadamardSyntacticPoint hr A) Q := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  have hblr := degreeHadamardBLRReject_eventProb_le_not_accept hr H
  have hunit := degreeHadamardTestUnitReject_eventProb_le_not_accept hr H
  have hcloseReject : Probability.eventProb (fun Q : DegreeHadamardQuery t r => H Q ≠ A Q) ≤
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) := hclose.trans hblr
  have hAone : A (degreeHadamardOneQuery t r) = 1 :=
    additiveApproximation_one_of_prob_bounds A H hcloseReject hunit (by nlinarith)
  apply additiveApproximation_eq_encode_of_hadTest_reject_lt_one_twentieth
    hr A H hAone
  · have hsymm : (fun Q : DegreeHadamardQuery t r => A Q ≠ H Q) =
        fun Q => H Q ≠ A Q := by
      funext Q
      apply propext
      exact ne_comm
    rw [hsymm]
    exact hclose
  · exact hreject

/-- Lemma 3.10 soundness at the explicit Appendix B threshold: a table whose
HadTest rejection probability is below `1 / 20` is at most that far from an
honest degree-Hadamard table. -/
theorem degreeHadamardTest_soundness {t r : ℕ} (hr : 1 ≤ r)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (hreject : letI : Fintype (DegreeHadamardQuery t r) :=
      degreeHadamardQueryFintype t r
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) < 1 / 20) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    ∃ x : Fin t → ZMod 2,
      Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
        H Q ≠ degreeHadamardEncode x Q) ≤
        Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr H s) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  obtain ⟨A, hclose⟩ := degreeHadamard_blr_linearity H
  let x := degreeHadamardSyntacticPoint hr A
  have hAeq := additiveApproximation_eq_encode_of_blr_and_hadTest_reject_lt_one_twentieth
    hr A H hclose hreject
  refine ⟨x, ?_⟩
  have hevent : (fun Q : DegreeHadamardQuery t r => H Q ≠ degreeHadamardEncode x Q) =
      fun Q => H Q ≠ A Q := by
    funext Q
    rw [← hAeq Q]
  rw [hevent]
  exact hclose.trans (degreeHadamardBLRReject_eventProb_le_not_accept hr H)

/-- The degree-one restriction conclusion of Lemma 3.10: the same corrected
table is within three times full HadTest rejection on uniformly sampled
degree-one queries. -/
theorem degreeHadamardTest_degreeOne_soundness {t r : ℕ} (hr : 1 ≤ r)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (hreject : letI : Fintype (DegreeHadamardQuery t r) :=
      degreeHadamardQueryFintype t r
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) < 1 / 20) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    ∃ x : Fin t → ZMod 2,
      Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
        H (degreeHadamardQueryLift hr L) ≠ degreeHadamardEncode x
          (degreeHadamardQueryLift hr L)) ≤
        3 * Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr H s) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  obtain ⟨A, hclose⟩ := degreeHadamard_blr_linearity H
  let x := degreeHadamardSyntacticPoint hr A
  have hAeq := additiveApproximation_eq_encode_of_blr_and_hadTest_reject_lt_one_twentieth
    hr A H hclose hreject
  have hdegree := additiveApproximation_degreeOne_eventProb_le hr A H
  have hcloseReject : Probability.eventProb (fun Q : DegreeHadamardQuery t r => H Q ≠ A Q) ≤
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) :=
    hclose.trans (degreeHadamardBLRReject_eventProb_le_not_accept hr H)
  refine ⟨x, ?_⟩
  have hdegree' : Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
      H (degreeHadamardQueryLift hr L) ≠ A (degreeHadamardQueryLift hr L)) ≤
      2 * Probability.eventProb (fun Q : DegreeHadamardQuery t r => H Q ≠ A Q) +
        Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr H s) := by
    simpa only [ne_comm] using hdegree
  have hevent : (fun L : DegreeHadamardQuery t 1 =>
      H (degreeHadamardQueryLift hr L) ≠ degreeHadamardEncode x
        (degreeHadamardQueryLift hr L)) =
      fun L => H (degreeHadamardQueryLift hr L) ≠ A (degreeHadamardQueryLift hr L) := by
    funext L
    rw [← hAeq (degreeHadamardQueryLift hr L)]
  rw [hevent]
  nlinarith

/-- The two conclusions of Lemma 3.10 hold for the same reconstructed binary
point. This joint form is needed when a correction is defined as the nearest
codeword on the full query space. -/
theorem degreeHadamardTest_joint_soundness {t r : ℕ} (hr : 1 ≤ r)
    (H : DegreeHadamardQuery t r → ZMod 2)
    (hreject : letI : Fintype (DegreeHadamardQuery t r) :=
      degreeHadamardQueryFintype t r
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) < 1 / 20) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    ∃ x : Fin t → ZMod 2,
      Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
        H Q ≠ degreeHadamardEncode x Q) ≤
        Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr H s) ∧
      Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
        H (degreeHadamardQueryLift hr L) ≠ degreeHadamardEncode x
          (degreeHadamardQueryLift hr L)) ≤
        3 * Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr H s) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  obtain ⟨A, hclose⟩ := degreeHadamard_blr_linearity H
  let x := degreeHadamardSyntacticPoint hr A
  have hAeq := additiveApproximation_eq_encode_of_blr_and_hadTest_reject_lt_one_twentieth
    hr A H hclose hreject
  have hcloseReject : Probability.eventProb (fun Q : DegreeHadamardQuery t r => H Q ≠ A Q) ≤
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) :=
    hclose.trans (degreeHadamardBLRReject_eventProb_le_not_accept hr H)
  have hfull : Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
      H Q ≠ degreeHadamardEncode x Q) ≤
      Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr H s) := by
    have hevent : (fun Q : DegreeHadamardQuery t r => H Q ≠ degreeHadamardEncode x Q) =
        fun Q => H Q ≠ A Q := by
      funext Q
      rw [← hAeq Q]
    rw [hevent]
    exact hcloseReject
  have hdegree := additiveApproximation_degreeOne_eventProb_le hr A H
  have hdegree' : Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
      H (degreeHadamardQueryLift hr L) ≠ A (degreeHadamardQueryLift hr L)) ≤
      2 * Probability.eventProb (fun Q : DegreeHadamardQuery t r => H Q ≠ A Q) +
        Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr H s) := by
    simpa only [ne_comm] using hdegree
  refine ⟨x, hfull, ?_⟩
  have hevent : (fun L : DegreeHadamardQuery t 1 =>
      H (degreeHadamardQueryLift hr L) ≠ degreeHadamardEncode x
        (degreeHadamardQueryLift hr L)) =
      fun L => H (degreeHadamardQueryLift hr L) ≠ A (degreeHadamardQueryLift hr L) := by
    funext L
    rw [← hAeq (degreeHadamardQueryLift hr L)]
  rw [hevent]
  nlinarith

/-- Additivity of a syntactic table extends over every finite query sum. -/
theorem DegreeHadamardSyntactic.sum {t r : ℕ}
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H)
    {α : Type*} [DecidableEq α] (s : Finset α) (f : α → DegreeHadamardQuery t r) :
    H (∑ a ∈ s, f a) = ∑ a ∈ s, H (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [hH.zero]
  | insert a s ha ih =>
      simp only [Finset.sum_insert, ha, not_false_eq_true, hH.add, ih]

/-- Honest degree-Hadamard evaluation extends over every finite query sum. -/
theorem degreeHadamardEncode_sum {t r : ℕ}
    (x : Fin t → ZMod 2) {α : Type*}
    [DecidableEq α] (s : Finset α) (f : α → DegreeHadamardQuery t r) :
    degreeHadamardEncode x (∑ a ∈ s, f a) = ∑ a ∈ s, degreeHadamardEncode x (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [degreeHadamardEncode]
  | insert a s ha ih =>
      simp only [Finset.sum_insert, ha, not_false_eq_true, degreeHadamardEncode_add, ih]

/-- The reconstructed point agrees with the syntactic table on each coordinate
generator. -/
theorem degreeHadamardEncode_syntacticPoint_coordinate {t r : ℕ} (hr : 1 ≤ r)
    (H : DegreeHadamardQuery t r → ZMod 2) (i : Fin t) :
    degreeHadamardEncode (degreeHadamardSyntacticPoint hr H)
      (degreeHadamardCoordinateQuery t r hr i) =
      H (degreeHadamardCoordinateQuery t r hr i) := by
  simp [degreeHadamardSyntacticPoint]

/-- The reconstructed point's honest table agrees with every syntactic table
on the unit query. -/
theorem degreeHadamardEncode_syntacticPoint_one {t r : ℕ} (hr : 1 ≤ r)
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H) :
    degreeHadamardEncode (degreeHadamardSyntacticPoint hr H)
      (degreeHadamardOneQuery t r) = H (degreeHadamardOneQuery t r) := by
  rw [degreeHadamardEncode_one, hH.one]

/-- A syntactic table agrees with honest evaluation on every constant query. -/
theorem degreeHadamardSyntactic_constant {t r : ℕ}
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H)
    (c : ZMod 2) : H (degreeHadamardConstantQuery t r c) = c := by
  have hc : c = (0 : ZMod 2) ∨ c = (1 : ZMod 2) := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with rfl | rfl
  · have hz : degreeHadamardConstantQuery t r 0 = (0 : DegreeHadamardQuery t r) := by
      apply Subtype.ext
      simp [degreeHadamardConstantQuery]
    rw [hz]
    exact hH.zero
  · have h1 : degreeHadamardConstantQuery t r 1 = degreeHadamardOneQuery t r := by
      apply Subtype.ext
      simp [degreeHadamardConstantQuery, degreeHadamardOneQuery]
    rw [h1]
    exact hH.one

/-- The Claim 3.9 laws force the value of every bounded monomial. -/
theorem degreeHadamardSyntactic_monomial {t r : ℕ} (hr : 1 ≤ r)
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H)
    (d : Fin t →₀ ℕ) (hd : d.sum (fun _ e => e) ≤ r) :
    H (degreeHadamardMonomialQuery d hd) =
      degreeHadamardEncode (degreeHadamardSyntacticPoint hr H)
        (degreeHadamardMonomialQuery d hd) := by
  induction d using Finsupp.induction with
  | zero =>
      have hzero : degreeHadamardMonomialQuery 0 hd = degreeHadamardOneQuery t r := by
        apply Subtype.ext
        simp [degreeHadamardMonomialQuery, degreeHadamardOneQuery]
      rw [hzero, hH.one, degreeHadamardEncode_one]
  | single_add i e p hip he ih =>
      have hstep : ∀ e : ℕ,
          ∀ h : (p + Finsupp.single i e).sum (fun _ n => n) ≤ r,
            H (degreeHadamardMonomialQuery (p + Finsupp.single i e) h) =
              degreeHadamardEncode (degreeHadamardSyntacticPoint hr H)
                (degreeHadamardMonomialQuery (p + Finsupp.single i e) h) := by
        intro e
        induction e with
        | zero =>
            intro h
            have hp : p.sum (fun _ n => n) ≤ r := by
              simpa using h
            simpa using ih hp
        | succ e ihe =>
            intro h
            let dprev : Fin t →₀ ℕ := p + Finsupp.single i e
            have hprev : dprev.sum (fun _ n => n) ≤ r := by
              dsimp [dprev]
              have hs : (p + Finsupp.single i (e + 1)).sum (fun _ n => n) =
                  p.sum (fun _ n => n) + (e + 1) := by
                simp [Finsupp.sum_add_index]
              have hs' : (p + Finsupp.single i e).sum (fun _ n => n) =
                  p.sum (fun _ n => n) + e := by
                simp [Finsupp.sum_add_index]
              omega
            have hsum : dprev + Finsupp.single i 1 = p + Finsupp.single i (e + 1) := by
              apply Finsupp.ext
              intro j
              by_cases hji : j = i
              · subst j
                simp [dprev, add_assoc]
              · simp [dprev, hji]
            have hnext : (dprev + Finsupp.single i 1).sum (fun _ n => n) ≤ r := by
              rw [hsum]
              exact h
            have hmono :
                degreeHadamardMonomialQuery (p + Finsupp.single i (e + 1)) h =
                  degreeHadamardMonomialQuery (dprev + Finsupp.single i 1) hnext := by
              apply Subtype.ext
              change MvPolynomial.monomial (p + Finsupp.single i (e + 1)) 1 =
                MvPolynomial.monomial (dprev + Finsupp.single i 1) 1
              rw [hsum]
            have hquery := hmono.trans (degreeHadamardMonomialQuery_succ dprev i hnext)
            rw [hquery,
              hH.mul, degreeHadamardEncode_mul]
            rw [ihe hprev, degreeHadamardEncode_syntacticPoint_coordinate]
      simpa [add_comm] using hstep e (by simpa [add_comm] using hd)

/-- The Claim 3.9 laws determine a syntactic table on every bounded query. -/
theorem degreeHadamardSyntactic_eval {t r : ℕ} (hr : 1 ≤ r)
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H)
    (Q : DegreeHadamardQuery t r) :
    H Q = degreeHadamardEncode (degreeHadamardSyntacticPoint hr H) Q := by
  have hQdegree : Q.1.totalDegree ≤ r := by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    exact Q.2
  let f : Q.1.support → DegreeHadamardQuery t r := fun d =>
    degreeHadamardMonomialQuery d.1
      ((MvPolynomial.le_totalDegree d.2).trans hQdegree)
  have hQsum : Q = ∑ d ∈ Q.1.support.attach, f d := by
    apply Subtype.ext
    dsimp [f]
    rw [Submodule.coe_sum]
    change Q.1 = ∑ d ∈ Q.1.support.attach, MvPolynomial.monomial d.1 1
    calc
      Q.1 = ∑ d ∈ Q.1.support, MvPolynomial.monomial d (Q.1.coeff d) := Q.1.as_sum
      _ = ∑ d ∈ Q.1.support, MvPolynomial.monomial d 1 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hne : Q.1.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have hcoeff : Q.1.coeff d = 0 ∨ Q.1.coeff d = 1 := by
          generalize hc : Q.1.coeff d = c
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [hcoeff.resolve_left hne]
      _ = ∑ d ∈ Q.1.support.attach, MvPolynomial.monomial d.1 1 :=
        (Finset.sum_attach Q.1.support fun d => MvPolynomial.monomial d 1).symm
  calc
    H Q = H (∑ d ∈ Q.1.support.attach, f d) := congrArg H hQsum
    _ = ∑ d ∈ Q.1.support.attach, H (f d) :=
      DegreeHadamardSyntactic.sum hH Q.1.support.attach f
    _ = ∑ d ∈ Q.1.support.attach,
        degreeHadamardEncode (degreeHadamardSyntacticPoint hr H) (f d) := by
      apply Finset.sum_congr rfl
      intro d _
      exact degreeHadamardSyntactic_monomial hr hH d.1 _
    _ = degreeHadamardEncode (degreeHadamardSyntacticPoint hr H)
        (∑ d ∈ Q.1.support.attach, f d) :=
      (degreeHadamardEncode_sum (degreeHadamardSyntacticPoint hr H)
        Q.1.support.attach f).symm
    _ = degreeHadamardEncode (degreeHadamardSyntacticPoint hr H) Q :=
      (congrArg (degreeHadamardEncode (degreeHadamardSyntacticPoint hr H)) hQsum).symm

/-- A syntactic degree-Hadamard table is the honest evaluation table at its
reconstructed point. -/
theorem degreeHadamardSyntactic_eq_encode {t r : ℕ} (hr : 1 ≤ r)
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H) :
    H = degreeHadamardEncode (degreeHadamardSyntacticPoint hr H) := by
  funext Q
  exact degreeHadamardSyntactic_eval hr hH Q

/-- The Claim 3.9 laws reconstruct a binary input point when the query degree
includes the coordinate generators. -/
theorem degreeHadamardSyntactic_exists_encode {t r : ℕ} (hr : 1 ≤ r)
    {H : DegreeHadamardQuery t r → ZMod 2} (hH : DegreeHadamardSyntactic H) :
    ∃ x : Fin t → ZMod 2, H = degreeHadamardEncode x :=
  ⟨degreeHadamardSyntacticPoint hr H, degreeHadamardSyntactic_eq_encode hr hH⟩

/-- Over positive degree bounds, the three syntactic laws exactly characterize
honest degree-Hadamard evaluation tables. -/
theorem degreeHadamardEncode_iff_syntactic_of_one_le {t r : ℕ} (hr : 1 ≤ r)
    (H : DegreeHadamardQuery t r → ZMod 2) :
    (∃ x : Fin t → ZMod 2, H = degreeHadamardEncode x) ↔
      DegreeHadamardSyntactic H := by
  constructor
  · rintro ⟨x, rfl⟩
    exact degreeHadamardEncode_syntactic x
  · exact degreeHadamardSyntactic_exists_encode hr

/-- At degree zero, the syntactic laws determine the constant query table. -/
theorem degreeHadamardSyntactic_exists_encode_zero {t : ℕ}
    {H : DegreeHadamardQuery t 0 → ZMod 2} (hH : DegreeHadamardSyntactic H) :
    ∃ x : Fin t → ZMod 2, H = degreeHadamardEncode x := by
  refine ⟨0, ?_⟩
  funext Q
  have hQle : Q.1.totalDegree ≤ 0 := by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    exact Q.2
  have hQconstant : Q.1 = MvPolynomial.C (Q.1.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hQle)
  have hQ : Q = degreeHadamardConstantQuery t 0 (Q.1.coeff 0) := by
    apply Subtype.ext
    exact hQconstant
  rw [hQ, degreeHadamardSyntactic_constant hH]
  unfold degreeHadamardEncode degreeHadamardConstantQuery
  simp

/-- Claim 3.9: the three syntactic laws exactly characterize honest
degree-Hadamard evaluation tables. -/
theorem degreeHadamardEncode_iff_syntactic {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2) :
    (∃ x : Fin t → ZMod 2, H = degreeHadamardEncode x) ↔
      DegreeHadamardSyntactic H := by
  constructor
  · rintro ⟨x, rfl⟩
    exact degreeHadamardEncode_syntactic x
  · intro hH
    cases r with
    | zero => exact degreeHadamardSyntactic_exists_encode_zero hH
    | succ r =>
        exact degreeHadamardSyntactic_exists_encode (Nat.succ_le_succ (Nat.zero_le r)) hH

/-- The coordinate translation `Q ↦ Q + Z_i` used in Observation 3.8. -/
def degreeHadamardQueryTranslate (t r : ℕ) (hr : 1 ≤ r) (i : Fin t) :
    DegreeHadamardQuery t r → DegreeHadamardQuery t r :=
  fun Q => Q + degreeHadamardCoordinateQuery t r hr i

/-- Coordinate translation is self-inverse over the binary query field. -/
theorem degreeHadamardQueryTranslate_involutive (t r : ℕ) (hr : 1 ≤ r)
    (i : Fin t) : Function.Involutive (degreeHadamardQueryTranslate t r hr i) := by
  intro Q
  apply Subtype.ext
  change (Q.1 + MvPolynomial.X i) + MvPolynomial.X i = Q.1
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Translating by `Z_i` changes the sum of the two codeword symbols by
`x i + y i`, the identity behind Observation 3.8. -/
theorem degreeHadamardEncode_coordinate_translate_sum {t r : ℕ} (hr : 1 ≤ r)
    (x y : Fin t → ZMod 2) (Q : DegreeHadamardQuery t r) (i : Fin t) :
    degreeHadamardEncode x (Q + degreeHadamardCoordinateQuery t r hr i) +
      degreeHadamardEncode y (Q + degreeHadamardCoordinateQuery t r hr i) =
        (degreeHadamardEncode x Q + degreeHadamardEncode y Q) + (x i + y i) := by
  rw [degreeHadamardEncode_add, degreeHadamardEncode_add]
  simp only [degreeHadamardEncode_coordinate]
  ring

/-- At a coordinate where two binary points differ, `Q ↦ Q + Z_i` exchanges
agreement and disagreement of their degree-Hadamard symbols. -/
theorem degreeHadamardEncode_coordinate_translate_ne {t r : ℕ} (hr : 1 ≤ r)
    (x y : Fin t → ZMod 2) (Q : DegreeHadamardQuery t r) (i : Fin t)
    (hxy : x i ≠ y i) :
    (degreeHadamardEncode x Q = degreeHadamardEncode y Q) ↔
      ¬ (degreeHadamardEncode x (Q + degreeHadamardCoordinateQuery t r hr i) =
        degreeHadamardEncode y (Q + degreeHadamardCoordinateQuery t r hr i)) := by
  have hcoord : x i + y i = 1 := zmod2_add_eq_one_of_ne _ _ hxy
  constructor
  · intro hQ htranslated
    have hsum := degreeHadamardEncode_coordinate_translate_sum hr x y Q i
    rw [hQ, htranslated, CharTwo.add_self_eq_zero, hcoord] at hsum
    exact zero_ne_one (by simpa only [CharTwo.add_self_eq_zero, zero_add] using hsum)
  · intro hnot
    apply Classical.byContradiction
    intro hQ
    have horiginal : degreeHadamardEncode x Q + degreeHadamardEncode y Q = 1 :=
      zmod2_add_eq_one_of_ne _ _ hQ
    have hsum := degreeHadamardEncode_coordinate_translate_sum hr x y Q i
    have htranslated_sum :
        degreeHadamardEncode x (Q + degreeHadamardCoordinateQuery t r hr i) +
          degreeHadamardEncode y (Q + degreeHadamardCoordinateQuery t r hr i) = 0 := by
      rw [horiginal, hcoord] at hsum
      simpa only [CharTwo.add_self_eq_zero] using hsum
    exact hnot (zmod2_eq_of_add_eq_zero _ _ htranslated_sum)

/-- Coordinate translation pairs the degree-bounded queries on which two
distinct binary points agree with those on which they disagree. -/
def degreeHadamardEncode_agreementEquivDisagreement {t r : ℕ} (hr : 1 ≤ r)
    (x y : Fin t → ZMod 2) (i : Fin t) (hxy : x i ≠ y i) :
    {Q : DegreeHadamardQuery t r // degreeHadamardEncode x Q = degreeHadamardEncode y Q} ≃
      {Q : DegreeHadamardQuery t r // degreeHadamardEncode x Q ≠ degreeHadamardEncode y Q} where
  toFun Q :=
    ⟨degreeHadamardQueryTranslate t r hr i Q,
      (degreeHadamardEncode_coordinate_translate_ne hr x y Q i hxy).mp Q.property⟩
  invFun Q :=
    ⟨degreeHadamardQueryTranslate t r hr i Q,
      (degreeHadamardEncode_coordinate_translate_ne hr x y
        (degreeHadamardQueryTranslate t r hr i Q) i hxy).mpr (by
          change ¬ (degreeHadamardEncode x
            (degreeHadamardQueryTranslate t r hr i
              (degreeHadamardQueryTranslate t r hr i Q)) =
            degreeHadamardEncode y
              (degreeHadamardQueryTranslate t r hr i
                (degreeHadamardQueryTranslate t r hr i Q)))
          rw [degreeHadamardQueryTranslate_involutive]
          exact Q.property)⟩
  left_inv Q := by
    apply Subtype.ext
    exact degreeHadamardQueryTranslate_involutive t r hr i Q
  right_inv Q := by
    apply Subtype.ext
    exact degreeHadamardQueryTranslate_involutive t r hr i Q

/-- The agreement and disagreement query sets have the same cardinality at a
coordinate where the two binary points differ. -/
theorem degreeHadamardEncode_agreement_card_eq_disagreement_card {t r : ℕ}
    [Fintype (DegreeHadamardQuery t r)] (hr : 1 ≤ r)
    (x y : Fin t → ZMod 2) (i : Fin t) (hxy : x i ≠ y i) :
    Fintype.card
      {Q : DegreeHadamardQuery t r // degreeHadamardEncode x Q = degreeHadamardEncode y Q} =
      Fintype.card
        {Q : DegreeHadamardQuery t r // degreeHadamardEncode x Q ≠ degreeHadamardEncode y Q} :=
  Fintype.card_congr (degreeHadamardEncode_agreementEquivDisagreement hr x y i hxy)

/-- The pointwise half-cardinality assertion used by the first equality of
Observation 3.8. -/
theorem two_mul_degreeHadamardEncode_agreement_card {t r : ℕ}
    [Fintype (DegreeHadamardQuery t r)] (hr : 1 ≤ r)
    (x y : Fin t → ZMod 2) (i : Fin t) (hxy : x i ≠ y i) :
    2 * Fintype.card
      {Q : DegreeHadamardQuery t r // degreeHadamardEncode x Q = degreeHadamardEncode y Q} =
      Fintype.card (DegreeHadamardQuery t r) := by
  have hcomplement := Fintype.card_subtype_compl
    (fun Q : DegreeHadamardQuery t r => degreeHadamardEncode x Q = degreeHadamardEncode y Q)
  have hcards := degreeHadamardEncode_agreement_card_eq_disagreement_card hr x y i hxy
  rw [← hcards] at hcomplement
  omega

/-- For any two distinct binary points, exactly half of the degree-bounded
queries make their Hadamard symbols disagree. -/
theorem two_mul_degreeHadamardEncode_disagreement_card {t r : ℕ}
    [Fintype (DegreeHadamardQuery t r)] (hr : 1 ≤ r)
    (x y : Fin t → ZMod 2) (hxy : x ≠ y) :
    2 * Fintype.card
      {Q : DegreeHadamardQuery t r // degreeHadamardEncode x Q ≠ degreeHadamardEncode y Q} =
      Fintype.card (DegreeHadamardQuery t r) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    apply hxy
    funext j
    exact h j
  calc
    2 * Fintype.card
        {Q : DegreeHadamardQuery t r // degreeHadamardEncode x Q ≠ degreeHadamardEncode y Q} =
        2 * Fintype.card
          {Q : DegreeHadamardQuery t r // degreeHadamardEncode x Q = degreeHadamardEncode y Q} := by
      rw [degreeHadamardEncode_agreement_card_eq_disagreement_card hr x y i hi]
    _ = Fintype.card (DegreeHadamardQuery t r) :=
      two_mul_degreeHadamardEncode_agreement_card hr x y i hi

/-- Distinct degree-Hadamard codewords have uniform disagreement probability
exactly one half on the full degree-`r` query space. -/
theorem degreeHadamardEncode_disagreement_eventProb_eq_half {t r : ℕ}
    [Fintype (DegreeHadamardQuery t r)] (hr : 1 ≤ r)
    (x y : Fin t → ZMod 2) (hxy : x ≠ y) :
    Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
      degreeHadamardEncode x Q ≠ degreeHadamardEncode y Q) = 1 / 2 := by
  let _ : Nonempty (DegreeHadamardQuery t r) := ⟨0⟩
  rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div, ← Fintype.card_subtype]
  have hcard := two_mul_degreeHadamardEncode_disagreement_card hr x y hxy
  have hcard' : 2 * (Fintype.card {Q : DegreeHadamardQuery t r //
      degreeHadamardEncode x Q ≠ degreeHadamardEncode y Q} : ℝ) =
      Fintype.card (DegreeHadamardQuery t r) := by
    exact_mod_cast hcard
  have hcardpos : (0 : ℝ) < Fintype.card (DegreeHadamardQuery t r) := by
    exact_mod_cast Fintype.card_pos
  apply (div_eq_iff hcardpos.ne').2
  nlinarith

/-- At distance below one quarter from a codeword, the full-query nearest
degree-Hadamard codeword is uniquely that codeword. -/
theorem degreeHadamardNearestPoint_eq_of_eventProb_lt_one_fourth {t r : ℕ}
    (hr : 1 ≤ r) (H : DegreeHadamardQuery t r → ZMod 2)
    (x : Fin t → ZMod 2)
    (hclose : letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
      Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
        H Q ≠ degreeHadamardEncode x Q) < 1 / 4) :
    degreeHadamardNearestPoint H = x := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  by_contra hne
  have hhalf := degreeHadamardEncode_disagreement_eventProb_eq_half hr
    (degreeHadamardNearestPoint H) x hne
  have hnearest := degreeHadamardNearestPoint_eventProb_le H x
  have htriangle : Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
      degreeHadamardEncode (degreeHadamardNearestPoint H) Q ≠ degreeHadamardEncode x Q) ≤
      Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
        H Q ≠ degreeHadamardEncode (degreeHadamardNearestPoint H) Q) +
        Probability.eventProb (fun Q : DegreeHadamardQuery t r => H Q ≠ degreeHadamardEncode x Q) := by
    calc
      Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
          degreeHadamardEncode (degreeHadamardNearestPoint H) Q ≠ degreeHadamardEncode x Q) ≤
          Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
            H Q ≠ degreeHadamardEncode (degreeHadamardNearestPoint H) Q ∨
              H Q ≠ degreeHadamardEncode x Q) := by
        apply Probability.eventProb_mono
        intro Q hdiff
        by_cases hH : H Q = degreeHadamardEncode (degreeHadamardNearestPoint H) Q
        · right
          rw [hH]
          exact hdiff
        · left
          exact hH
      _ ≤ _ := PCP.DFKRS.DHK.eventProb_or_le _ _
  nlinarith

/-- The degree-Hadamard query fiber at a source point on which two encoded
functions disagree. -/
abbrev DegreeHadamardDisagreementFiber {A : Type*} {t : ℕ}
    (r : ℕ) (f g : A → Fin t → ZMod 2) (a : A) :=
  {Q : DegreeHadamardQuery t r //
    degreeHadamardEncode (f a) Q ≠ degreeHadamardEncode (g a) Q}

/-- The full mismatch event for two degree-Hadamard encoded functions. -/
abbrev DegreeHadamardFunctionDisagreement {A : Type*} {t : ℕ}
    (r : ℕ) (f g : A → Fin t → ZMod 2) :=
  {p : A × DegreeHadamardQuery t r //
    degreeHadamardEncode (f p.1) p.2 ≠ degreeHadamardEncode (g p.1) p.2}

/-- The paper's finite partition of the mismatch event into source fibers. -/
def degreeHadamardFunctionDisagreementEquivSigma {A : Type*} {t r : ℕ}
    (f g : A → Fin t → ZMod 2) :
    DegreeHadamardFunctionDisagreement r f g ≃
      Σ a : A, DegreeHadamardDisagreementFiber r f g a :=
  Equiv.subtypeProdEquivSigmaSubtype fun a Q =>
    degreeHadamardEncode (f a) Q ≠ degreeHadamardEncode (g a) Q

/-- Counting disagreement pairs is the sum of the pointwise disagreement
fibers, with no source point discarded before its query fiber is counted. -/
theorem degreeHadamardFunctionDisagreement_card_eq_sum {A : Type*} {t r : ℕ}
    [Fintype A] [Fintype (DegreeHadamardQuery t r)]
    (f g : A → Fin t → ZMod 2) :
    Fintype.card (DegreeHadamardFunctionDisagreement r f g) =
      ∑ a : A, Fintype.card (DegreeHadamardDisagreementFiber r f g a) := by
  rw [Fintype.card_congr (degreeHadamardFunctionDisagreementEquivSigma f g),
    Fintype.card_sigma]

/-- The paper's function-level fiber count: after multiplying by two, each
source fiber contributes either zero or the full query-space cardinality. -/
theorem two_mul_degreeHadamardFunctionDisagreement_card_eq_sum
    {A : Type*} {t r : ℕ} [Fintype A] [Fintype (DegreeHadamardQuery t r)]
    (hr : 1 ≤ r) (f g : A → Fin t → ZMod 2) :
    2 * Fintype.card (DegreeHadamardFunctionDisagreement r f g) =
      ∑ a : A, if f a = g a then 0 else Fintype.card (DegreeHadamardQuery t r) := by
  rw [degreeHadamardFunctionDisagreement_card_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = g a
  · rw [ite_eq_left h]
    let hEmpty : IsEmpty (DegreeHadamardDisagreementFiber r f g a) :=
      ⟨fun q => q.property (by simp [h])⟩
    have hcard : Fintype.card (DegreeHadamardDisagreementFiber r f g a) = 0 :=
      @Fintype.card_eq_zero _ _ hEmpty
    rw [hcard, mul_zero]
  · rw [ite_eq_right h]
    exact two_mul_degreeHadamardEncode_disagreement_card hr (f a) (g a) h

/-- Reindex the nonzero source fibers by the subtype on which the two input
functions differ. -/
theorem degreeHadamardFunction_mismatch_source_sum
    {A : Type*} {t r : ℕ} [Fintype A] [Fintype (DegreeHadamardQuery t r)]
    (f g : A → Fin t → ZMod 2) :
    (∑ a : A, if f a = g a then (0 : ℕ) else Fintype.card (DegreeHadamardQuery t r)) =
      Fintype.card {a : A // f a ≠ g a} * Fintype.card (DegreeHadamardQuery t r) := by
  classical
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_subtype]
  rfl

/-- Observation 3.8's exact function-level disagreement count. -/
theorem two_mul_degreeHadamardFunctionDisagreement_card
    {A : Type*} {t r : ℕ} [Fintype A] [Fintype (DegreeHadamardQuery t r)]
    (hr : 1 ≤ r) (f g : A → Fin t → ZMod 2) :
    2 * Fintype.card (DegreeHadamardFunctionDisagreement r f g) =
      Fintype.card {a : A // f a ≠ g a} * Fintype.card (DegreeHadamardQuery t r) := by
  rw [two_mul_degreeHadamardFunctionDisagreement_card_eq_sum hr f g]
  exact degreeHadamardFunction_mismatch_source_sum f g

/-- The first equality of Observation 3.8: degree-Hadamard encoding divides
the relative disagreement probability by two. -/
theorem degreeHadamardEncodeFunction_eventProb
    {A : Type*} {t r : ℕ} [Fintype A] [Nonempty A]
    [Fintype (DegreeHadamardQuery t r)]
    (hr : 1 ≤ r) (f g : A → Fin t → ZMod 2) :
    Probability.eventProb (fun p : A × DegreeHadamardQuery t r =>
      degreeHadamardEncodeFunction f p.1 p.2 ≠ degreeHadamardEncodeFunction g p.1 p.2) =
      (1 / 2 : ℝ) * Probability.eventProb (fun a : A => f a ≠ g a) := by
  classical
  let hQNonempty : Nonempty (DegreeHadamardQuery t r) := ⟨0⟩
  rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div,
    PCP.DFKRS.DHK.eventProb_eq_card_filter_div]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, Fintype.card_prod]
  have hA : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hQ : (Fintype.card (DegreeHadamardQuery t r) : ℝ) ≠ 0 := by
    exact_mod_cast @Fintype.card_ne_zero _ _ hQNonempty
  have hglobalCard :
      Fintype.card
        {p : A × DegreeHadamardQuery t r //
          degreeHadamardEncodeFunction f p.1 p.2 ≠
            degreeHadamardEncodeFunction g p.1 p.2} =
        Fintype.card (DegreeHadamardFunctionDisagreement r f g) :=
    Fintype.card_congr (Equiv.refl _)
  have hcardNat :
      2 * Fintype.card
        {p : A × DegreeHadamardQuery t r //
          degreeHadamardEncodeFunction f p.1 p.2 ≠
            degreeHadamardEncodeFunction g p.1 p.2} =
        Fintype.card {a : A // f a ≠ g a} * Fintype.card (DegreeHadamardQuery t r) := by
    rw [hglobalCard]
    exact two_mul_degreeHadamardFunctionDisagreement_card hr f g
  have hcard :
      2 * (Fintype.card
        {p : A × DegreeHadamardQuery t r //
          degreeHadamardEncodeFunction f p.1 p.2 ≠
            degreeHadamardEncodeFunction g p.1 p.2} : ℝ) =
        Fintype.card {a : A // f a ≠ g a} *
          Fintype.card (DegreeHadamardQuery t r) := by
    exact_mod_cast hcardNat
  field_simp
  rw [Nat.cast_mul]
  calc
    _ = (Fintype.card A : ℝ) *
        (2 * (Fintype.card
          {p : A × DegreeHadamardQuery t r //
            degreeHadamardEncodeFunction f p.1 p.2 ≠
              degreeHadamardEncodeFunction g p.1 p.2} : ℝ)) := by ring
    _ = (Fintype.card A : ℝ) *
        ((Fintype.card {a : A // f a ≠ g a} : ℝ) *
          Fintype.card (DegreeHadamardQuery t r)) := by rw [hcard]
    _ = _ := by ring

/-- The degree-`r` evaluation table determines its binary input whenever it
contains linear queries. -/
theorem degreeHadamardEncode_injective {t r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (degreeHadamardEncode (t := t) (r := r)) := by
  intro x y hxy
  funext i
  have hcoordinate := congrFun hxy (degreeHadamardCoordinateQuery t r hr i)
  simpa only [degreeHadamardEncode_coordinate hr] using hcoordinate

/-- When `rho` identifies field elements with their binary coordinates, its
degree-Hadamard encoding identifies them as well. -/
theorem degreeHadamardEncodeField_injective {F : Type*} {t r : ℕ}
    (rho : F → Fin t → ZMod 2) (hrho : Function.Injective rho) (hr : 1 ≤ r) :
    Function.Injective (degreeHadamardEncodeField (r := r) rho) := by
  intro u v huv
  apply hrho
  exact degreeHadamardEncode_injective hr huv

/-! ### Claim 3.7: the homogeneous-query polynomial -/

/-- The monomial indexed by an ordered `k`-tuple of binary coordinates in the
homogeneous expansion from Claim 3.7. -/
def homogeneousQueryLiftMonomial (t k : ℕ) (indices : Fin k → Fin t) :
    MvPolynomial (Fin t) (ZMod 2) :=
  ∏ j : Fin k, MvPolynomial.X (indices j)

/-- An ordered `k`-tuple contributes a degree-`k` monomial. -/
theorem homogeneousQueryLiftMonomial_totalDegree_le (t k : ℕ)
    (indices : Fin k → Fin t) :
    (homogeneousQueryLiftMonomial t k indices).totalDegree ≤ k := by
  unfold homogeneousQueryLiftMonomial
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ j : Fin k, (MvPolynomial.X (indices j) : MvPolynomial (Fin t) (ZMod 2)).totalDegree
        ≤ ∑ _j : Fin k, 1 := by
      refine Finset.sum_le_sum ?_
      intro j _
      rw [MvPolynomial.totalDegree_X]
    _ = k := by simp

/-- Evaluating an ordered-tuple monomial gives exactly the matching product of
binary coordinates. -/
theorem homogeneousQueryLiftMonomial_eval (t k : ℕ) (indices : Fin k → Fin t)
    (alpha : Fin t → ZMod 2) :
    MvPolynomial.eval alpha (homogeneousQueryLiftMonomial t k indices) =
      ∏ j : Fin k, alpha (indices j) := by
  simp [homogeneousQueryLiftMonomial]

/-- The polynomial `Lambda_{P,L}` from the homogeneous part of Claim 3.7.
Its coefficient at an ordered tuple `(i₁,...,iₖ)` is the binary linear query
applied to `cₖ v_{i₁} ... v_{iₖ}`. -/
def homogeneousQueryLift {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {t : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (phi : F →ₗ[ZMod 2] ZMod 2) (P : Polynomial F) :
    MvPolynomial (Fin t) (ZMod 2) :=
  ∑ k ∈ P.support, ∑ indices : Fin k → Fin t,
    MvPolynomial.C (phi (P.coeff k * ∏ j : Fin k, basis (indices j))) *
      homogeneousQueryLiftMonomial t k indices

/-- The explicit homogeneous-query polynomial has the degree required by
Claim 3.7. -/
theorem homogeneousQueryLift_totalDegree_le {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {t r : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (phi : F →ₗ[ZMod 2] ZMod 2) (P : Polynomial F) (hP : P.natDegree ≤ r) :
    (homogeneousQueryLift basis phi P).totalDegree ≤ r := by
  unfold homogeneousQueryLift
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro k hk
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro indices _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (homogeneousQueryLiftMonomial_totalDegree_le t k indices).trans
    ((P.le_natDegree_of_mem_supp k hk).trans hP)

/-- The ordered-tuple sum for one coefficient of `P` evaluates to the matching
power of the binary-coordinate expansion.  This is the single-degree step in
Claim 3.7, used by `homogeneousQueryLift_eval`. -/
theorem homogeneousQueryLift_degree_eval {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {t k : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (phi : F →ₗ[ZMod 2] ZMod 2) (c : F) (alpha : Fin t → ZMod 2) :
    (∑ indices : Fin k → Fin t,
      phi (c * ∏ j : Fin k, basis (indices j)) * ∏ j : Fin k, alpha (indices j)) =
      phi (c * (∑ i : Fin t, alpha i • basis i) ^ k) := by
  rw [Fintype.sum_pow, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro indices _
  rw [mul_comm]
  change (∏ j : Fin k, alpha (indices j)) •
      phi (c * ∏ j : Fin k, basis (indices j)) = _
  rw [← phi.map_smul]
  congr 1
  simp only [Algebra.smul_def]
  rw [Finset.prod_mul_distrib]
  conv_rhs => rw [← map_prod (algebraMap (ZMod 2) F)]
  ring

/-- Claim 3.7 for a homogeneous binary linear query: the explicit
degree-bounded query polynomial evaluates to the query on the substituted
univariate polynomial. -/
theorem homogeneousQueryLift_eval {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {t : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (phi : F →ₗ[ZMod 2] ZMod 2) (P : Polynomial F)
    (alpha : Fin t → ZMod 2) :
    MvPolynomial.eval alpha (homogeneousQueryLift basis phi P) =
      phi (P.eval (∑ i : Fin t, alpha i • basis i)) := by
  unfold homogeneousQueryLift
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    homogeneousQueryLiftMonomial_eval]
  rw [Polynomial.eval_eq_sum]
  simp only [Polynomial.sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact homogeneousQueryLift_degree_eval basis phi (P.coeff k) alpha

/-- The query polynomial for the affine form `x ↦ phi x + b` in the final
step of Claim 3.7. -/
def affineQueryLift {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {t : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (phi : F →ₗ[ZMod 2] ZMod 2) (P : Polynomial F) (b : ZMod 2) :
    MvPolynomial (Fin t) (ZMod 2) :=
  homogeneousQueryLift basis phi P + MvPolynomial.C b

/-- Adding the affine constant in Claim 3.7 preserves its degree bound. -/
theorem affineQueryLift_totalDegree_le {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {t r : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (phi : F →ₗ[ZMod 2] ZMod 2) (P : Polynomial F) (b : ZMod 2)
    (hP : P.natDegree ≤ r) :
    (affineQueryLift basis phi P b).totalDegree ≤ r := by
  unfold affineQueryLift
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  apply max_le
  · exact homogeneousQueryLift_totalDegree_le basis phi P hP
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _

/-- The affine conclusion of Claim 3.7: the added constant is preserved by
both degree-Hadamard evaluations. -/
theorem affineQueryLift_eval {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {t : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (phi : F →ₗ[ZMod 2] ZMod 2) (P : Polynomial F) (b : ZMod 2)
    (alpha : Fin t → ZMod 2) :
    MvPolynomial.eval alpha (affineQueryLift basis phi P b) =
      phi (P.eval (∑ i : Fin t, alpha i • basis i)) + b := by
  unfold affineQueryLift
  rw [MvPolynomial.eval_add, MvPolynomial.eval_C,
    homogeneousQueryLift_eval]

/-- The degree-`r` Hadamard query constructed for the affine linear polynomial
in Claim 3.7. -/
def affineQueryLiftQuery {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {t r : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (phi : F →ₗ[ZMod 2] ZMod 2) (P : Polynomial F) (b : ZMod 2)
    (hP : P.natDegree ≤ r) : DegreeHadamardQuery t r :=
  ⟨affineQueryLift basis phi P b, by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact affineQueryLift_totalDegree_le basis phi P b hP⟩

/-- Claim 3.7: evaluating the constructed degree-Hadamard query at the basis
coordinates of `lambda` gives the affine binary query of `P(lambda)`. -/
theorem degreeHadamardEncode_affineQueryLift {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {t r : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (phi : F →ₗ[ZMod 2] ZMod 2) (P : Polynomial F) (b : ZMod 2)
    (hP : P.natDegree ≤ r) (lambda : F) :
    degreeHadamardEncode (basis.repr lambda)
      (affineQueryLiftQuery basis phi P b hP) = phi (P.eval lambda) + b := by
  change MvPolynomial.eval (basis.repr lambda) (affineQueryLift basis phi P b) = _
  rw [affineQueryLift_eval, basis.sum_repr]

end

end
end PCP.ABSSW
