import UniqueGames.KMS.Candidate.Enumeration

/-!
# KMS: canonical raw color coordinates

In the semantic reduction, the label set `Fin (2 ^ ell)` of a block vertex is identified with its
colors through an arbitrary equivalence obtained from a cardinality count.  This file gives an
executable alternative.  An accepted raw candidate receives an ordered Gaussian basis of its
block span, and its colors (linear functionals extending the equation-side values) are listed
as coefficient tables on that basis, in a fixed scan order, without constructing a `Submodule`
witness or invoking `Finite.equivFinOfCardEq`.  The same is done for the common-side colors of a
2-to-2 edge.  The 1-to-1 maps and the pairs of 2-to-2 projections of the game are then evaluated
entry by entry from these scans, and `rawOneToOneColorIndexFixed?_eq_some_of_valid` and
`rawTwoToTwoColorIndexFixed?_eq_some_of_valid` show that on valid candidates they agree with the
semantic constraint maps.
-/

namespace UniqueGames.KMS
namespace ExecutableColorEncoding

open ComputationalEncoding
open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open ExecutableCandidateEnumeration
open ExecutableRowReduction
open ExecutableSourceEncoding
open OuterPoints
open UniqueGames.KMS.SourceEncoding Boolean Grassmann

/-! ## Raw Gaussian bases for block spans -/

/-- The ordered Gaussian basis of a raw block span, given the size of the local support. -/
def rawBlockSpanBasisRowsOfCard {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (equationSourceBits : Fin m → Bool) :
    List (PivotRow n) :=
  reduceRows (rawBlockSpanGeneratorRowsOfCard T sourceBits hsupport localBits
    equationSourceBits)

/-- The ordered Gaussian basis for a raw block span without a semantic support proof. -/
def rawBlockSpanBasisRowsDirect {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (localBits : LocalSubspaceBitString k)
    (equationSourceBits : Fin m → Bool) : List (PivotRow n) :=
  reduceRows (rawBlockSpanGeneratorRowsDirect T sourceBits localBits equationSourceBits)

theorem rawBlockSpanBasisRowsDirect_eq_of_card {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (equationSourceBits : Fin m → Bool) :
    rawBlockSpanBasisRowsDirect T sourceBits localBits equationSourceBits =
      rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits equationSourceBits := by
  rfl

theorem rawBlockSpanBasisRowsOfCard_length_eq {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (equationSourceBits : Fin m → Bool) :
    (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits equationSourceBits).length =
      pivotRank (rawBlockSpanGeneratorRowsOfCard T sourceBits hsupport localBits
        equationSourceBits) := by
  rfl

theorem rawBlockSpanBasisRowsOfCard_length_eq_ell_add_k {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hvalid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true) :
    (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits).length =
      ell + k := by
  have hconditions :
      pivotRank (rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits) = ell + k ∧
        pivotRank (rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits) =
          pivotRank (rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits ++
            rawEquationGeneratorRows T sourceBits) := by
    simpa [rawLocalBlockSpanValid?, hsupport] using hvalid
  rw [rawBlockSpanBasisRowsOfCard_length_eq]
  change pivotRank (rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits ++
    rawEquationGeneratorRows T sourceBits) = ell + k
  exact hconditions.2.symm.trans hconditions.1

theorem rawBlockSpanBasisRowsOfCard_span {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (equationSourceBits : Fin m → Bool) :
    rowSpan (pivotVectors
      (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits equationSourceBits)) =
      localSubspaceDecodeToAmbient
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset sourceBits ∈
              legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hU)
          localBits ⊔
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
          (bitsFinset equationSourceBits) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let hU' : bitsFinset sourceBits ∈ legitTuples I.inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hU
  let rawRows := rawBlockSpanGeneratorRowsOfCard T sourceBits hsupport localBits equationSourceBits
  let semanticRows := blockSpanGeneratorRows I hU' localBits equationSourceBits
  have hrows : rawRows = semanticRows := by
    exact (rawBlockSpanGeneratorRowsOfCard_eq_semantic T hcard sourceBits hU
      hsupport localBits equationSourceBits).trans
      (rawBlockSpanGeneratorRows_eq_semantic T hcard hthin hdegree sourceBits hU
        localBits equationSourceBits)
  have hrowFinset : rowFinset semanticRows =
      blockSpanGenerators I hU' localBits (bitsFinset equationSourceBits) := by
    exact rowFinset_blockSpanGeneratorRows_eq I hU' localBits equationSourceBits
  dsimp [I] at hU' semanticRows hrows hrowFinset ⊢
  unfold ExecutableSourceEncoding.Raw.sourceTableToBundled at hU' semanticRows hrows hrowFinset ⊢
  change List (BoolVector n) at semanticRows
  change rowSpan (pivotVectors (reduceRows rawRows)) = _
  rw [rowSpan_reduceRows_eq rawRows, hrows]
  unfold rowSpan
  rw [rowSet_eq_rowFinset, hrowFinset]
  exact (localSubspaceDecodeToAmbient_sup_eq_span_blockSpanGenerators I hU'
    localBits (bitsFinset equationSourceBits)).symm

/-! ## Raw coefficient tables and coordinate lookup -/

/-- All Boolean coefficient tables for an ordered raw basis. -/
def rawBasisCoefficientCodes {n : ℕ} (basis : List (PivotRow n)) :
    List (Fin basis.length → Bool) :=
  (ExecutableSourceEncoding.Raw.finList (2 ^ basis.length)).map
    (rawLocalBoolVectorDecode basis.length)

@[simp] theorem rawBasisCoefficientCodes_toFinset {n : ℕ}
    (basis : List (PivotRow n)) :
    (rawBasisCoefficientCodes basis).toFinset =
      (Finset.univ : Finset (Fin basis.length → Bool)) := by
  ext coefficients
  simp only [rawBasisCoefficientCodes, List.mem_toFinset, List.mem_map,
    Finset.mem_univ, iff_true]
  exact ⟨boolVectorEncode basis.length coefficients,
    ExecutableSourceEncoding.Raw.finList_mem _ _, by
      rw [rawLocalBoolVectorDecode_eq_boolVectorDecode]
      exact boolVectorDecode_encode _ _⟩

theorem rawBasisCoefficientCodes_nodup {n : ℕ}
    (basis : List (PivotRow n)) :
    (rawBasisCoefficientCodes basis).Nodup := by
  unfold rawBasisCoefficientCodes
  apply List.Nodup.map
  · intro left right hdecode
    have hdecode' := congrArg (boolVectorEncode basis.length) hdecode
    rw [rawLocalBoolVectorDecode_eq_boolVectorDecode,
      rawLocalBoolVectorDecode_eq_boolVectorDecode] at hdecode'
    simpa only [boolVectorEncode_decode] using hdecode'
  · exact ExecutableSourceEncoding.Raw.finList_nodup _

/-! ## Proof-free lookup in function-valued raw tables -/

/-- Compare two Boolean functions by scanning their complete finite coordinate domain. -/
def rawBasisCodeEq? {q : ℕ} (left right : Fin q → Bool) : Bool :=
  (ExecutableSourceEncoding.Raw.finList q).all (fun i => left i == right i)

theorem rawBasisCodeEq_iff {q : ℕ} (left right : Fin q → Bool) :
    rawBasisCodeEq? left right = true ↔ left = right := by
  unfold rawBasisCodeEq?
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have hi := h i (ExecutableSourceEncoding.Raw.finList_mem q i)
    rw [beq_iff_eq] at hi
    exact hi
  · intro h i hi
    subst right
    simp

/-- Locate a Boolean function in an ordered function-valued table without `List.idxOf`. -/
def rawBasisCodeIndex? {q : ℕ} :
    List (Fin q → Bool) → (Fin q → Bool) → Option Nat
  | [], _ => none
  | head :: tail, code =>
      if rawBasisCodeEq? head code = true then some 0
      else (rawBasisCodeIndex? tail code).map Nat.succ

theorem rawBasisCodeIndex_eq_idxOf {q : ℕ}
    (codes : List (Fin q → Bool)) (code : Fin q → Bool) :
    rawBasisCodeIndex? codes code =
      if code ∈ codes then some (codes.idxOf code) else none := by
  classical
  induction codes with
  | nil =>
      simp [rawBasisCodeIndex?]
  | cons head tail ih =>
      by_cases h : head = code
      · subst head
        have hself : rawBasisCodeEq? code code = true :=
          (rawBasisCodeEq_iff code code).2 rfl
        simp [rawBasisCodeIndex?, hself]
      · have h' : code ≠ head := Ne.symm h
        have hbeq : rawBasisCodeEq? head code ≠ true := by
          intro hEq
          exact h ((rawBasisCodeEq_iff head code).1 hEq)
        simp [rawBasisCodeIndex?, hbeq, ih, h, h']

/-- Convert a recursive raw function-table index to the fixed-width `Fin` alphabet. -/
def rawBasisCodeIndexFin? {q ell : ℕ}
    (codes : List (Fin q → Bool))
    (code : Fin q → Bool) : Option (Fin (2 ^ ell)) :=
  match rawBasisCodeIndex? codes code with
  | none => none
  | some j =>
      if _ : codes.length = 2 ^ ell then
        if hlt : j < 2 ^ ell then some ⟨j, hlt⟩ else none
      else none

theorem rawBasisCodeIndexFin_eq_semantic {q ell : ℕ}
    (codes : List (Fin q → Bool))
    (hcount : codes.length = 2 ^ ell)
    (code : Fin q → Bool) :
    rawBasisCodeIndexFin? codes code =
      (if hmem : code ∈ codes then
        some ⟨codes.idxOf code, by
          have hlt := List.idxOf_lt_length_of_mem hmem
          rw [hcount] at hlt
          exact hlt⟩
      else none) := by
  unfold rawBasisCodeIndexFin?
  rw [rawBasisCodeIndex_eq_idxOf]
  by_cases hmem : code ∈ codes
  · have hlt := List.idxOf_lt_length_of_mem hmem
    rw [hcount] at hlt
    simp only [ite_eq_left hmem, dite_eq_left hmem]
    rw [dite_eq_left hcount, dite_eq_left hlt]
  · simp only [ite_eq_right hmem, dite_eq_right hmem]

/-- Add a selected raw basis row to an accumulating Boolean combination. -/
def rawBasisCombinationStep {n : ℕ} (coefficient : Bool)
    (row accumulator : BoolVector n) : BoolVector n :=
  if coefficient then xorVector accumulator row else accumulator

/-- Evaluate a Boolean coefficient table on the ordered raw basis. -/
def rawBasisCombination {n : ℕ} :
    (basis : List (PivotRow n)) → (Fin basis.length → Bool) → BoolVector n
  | [], _ => fun _ => false
  | row :: basis, coefficients =>
      rawBasisCombinationStep (coefficients 0) row.2
        (rawBasisCombination basis (fun i => coefficients i.succ))

theorem fintypeLinearCombination_finCons_F2 {q n : ℕ}
    (head : Fin n → F2) (tail : Fin q → Fin n → F2)
    (headCoefficient : F2) (tailCoefficients : Fin q → F2) :
    Fintype.linearCombination F2 (Fin.cons head tail)
        (Fin.cons headCoefficient tailCoefficients) =
      headCoefficient • head +
        Fintype.linearCombination F2 tail tailCoefficients := by
  funext i
  simp [Fintype.linearCombination_apply, Fin.sum_univ_succ]

theorem toF2_rawBasisCombination {n : ℕ} (basis : List (PivotRow n))
    (coefficients : Fin basis.length → Bool) :
    toF2 (rawBasisCombination basis coefficients) =
      Fintype.linearCombination F2 (basisVectorFunction basis)
        (fun i => boolF2Equiv (coefficients i)) := by
  induction basis with
  | nil =>
      funext i
      change boolF2Equiv false = 0
      norm_num [boolF2Equiv, finTwoEquiv]
  | cons row basis ih =>
      have hcoefficients :
          (fun i : Fin (row :: basis).length => boolF2Equiv (coefficients i)) =
            Fin.cons (boolF2Equiv (coefficients 0))
              (fun i => boolF2Equiv (coefficients i.succ)) := by
        funext i
        refine Fin.cases rfl (fun j => rfl) i
      have hbasisFunction :
          basisVectorFunction (row :: basis) =
            Fin.cons (toF2 row.2) (basisVectorFunction basis) := rfl
      rw [hcoefficients, hbasisFunction, fintypeLinearCombination_finCons_F2]
      cases hcoefficient : coefficients 0 with
      | false =>
          simp [rawBasisCombination, rawBasisCombinationStep, hcoefficient]
          rw [ih]
          simp [boolF2Equiv, finTwoEquiv]
      | true =>
          simp only [rawBasisCombination, rawBasisCombinationStep, hcoefficient, ite_true]
          rw [toF2_xorVector, ih]
          simp [boolF2Equiv, finTwoEquiv]
          rw [add_comm]

theorem rawBasisCombination_single {n : ℕ} (basis : List (PivotRow n))
    (i : Fin basis.length) :
    rawBasisCombination basis (fun j => if j = i then true else false) =
      (basis.get i).2 := by
  funext j
  apply boolF2Equiv.injective
  have hcomb := congrFun
    (toF2_rawBasisCombination basis (fun q => if q = i then true else false)) j
  calc
    boolF2Equiv (rawBasisCombination basis (fun q => if q = i then true else false) j) =
        (Fintype.linearCombination F2 (basisVectorFunction basis)
          (fun q => boolF2Equiv (if q = i then true else false))) j := hcomb
    _ = (toF2 (basis.get i).2) j := by
      rw [Fintype.linearCombination_apply]
      rw [Fintype.sum_eq_single i]
      · simp [basisVectorFunction_get, boolF2Equiv, finTwoEquiv]
      · intro q hqi
        simp [hqi, boolF2Equiv, finTwoEquiv]
    _ = boolF2Equiv ((basis.get i).2 j) := rfl

/-! ## The ordered basis as a coordinate equivalence -/

/-- The linear map sending a coefficient table to the corresponding combination of the basis
rows, as an element of their span `W`. -/
def rawBasisCombinationIntoSpan {n : ℕ} (basis : List (PivotRow n))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction basis)) = W) :
    (Fin basis.length → F2) →ₗ[F2] W :=
  (Fintype.linearCombination F2 (basisVectorFunction basis)).codRestrict W (by
    intro coefficients
    rw [← hspan]
    exact (Fintype.range_linearCombination (R := F2)
      (v := basisVectorFunction basis)).le ⟨coefficients, rfl⟩)

theorem rawBasisCombinationIntoSpan_injective {n : ℕ}
    (basis : List (PivotRow n))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction basis)) = W)
    (hbasis : ReducedBasis basis) :
    Function.Injective (rawBasisCombinationIntoSpan basis W hspan) := by
  intro left right h
  apply (linearIndependent_basisVectorFunction hbasis).fintypeLinearCombination_injective
  exact congrArg (fun x : W => (x : Fin n → F2)) h

theorem rawBasisCombinationIntoSpan_surjective {n : ℕ}
    (basis : List (PivotRow n))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction basis)) = W) :
    Function.Surjective (rawBasisCombinationIntoSpan basis W hspan) := by
  intro x
  have hx : (x : Fin n → F2) ∈
      Submodule.span F2 (Set.range (basisVectorFunction basis)) := by
    rw [hspan]
    exact x.property
  have hx' : (x : Fin n → F2) ∈ LinearMap.range
      (Fintype.linearCombination F2 (basisVectorFunction basis)) := by
    rw [Fintype.range_linearCombination]
    exact hx
  rcases hx' with ⟨coefficients, hcoefficients⟩
  refine ⟨coefficients, Subtype.ext ?_⟩
  exact hcoefficients

/-- For a reduced basis spanning `W`, coefficient tables are linearly equivalent to `W`. -/
noncomputable def rawBasisCombinationEquiv {n : ℕ} (basis : List (PivotRow n))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction basis)) = W)
    (hbasis : ReducedBasis basis) :
    (Fin basis.length → F2) ≃ₗ[F2] W :=
  LinearEquiv.ofBijective (rawBasisCombinationIntoSpan basis W hspan)
    ⟨rawBasisCombinationIntoSpan_injective basis W hspan hbasis,
      rawBasisCombinationIntoSpan_surjective basis W hspan⟩

/-- Coefficient vectors in `F₂^q` are equivalent to linear functionals on `F₂^q`, by the standard
dot product. -/
def coordinateFunctionalEquiv (q : ℕ) :
    (Fin q → F2) ≃ ((Fin q → F2) →ₗ[F2] F2) where
  toFun coefficients := Fintype.linearCombination F2 coefficients
  invFun functional := fun i => functional (Pi.single i 1)
  left_inv := by
    intro coefficients
    funext i
    simp only [Fintype.linearCombination_apply]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hji
      simp only [Pi.single_apply]
      split <;> simp_all
  right_inv := by
    intro functional
    apply LinearMap.ext
    intro coefficients
    calc
      Fintype.linearCombination F2
          (fun i => functional (Pi.single i 1)) coefficients =
          ∑ i : Fin q, coefficients i • functional (Pi.single i 1) := by
            simp [Fintype.linearCombination_apply]
      _ = functional (∑ i : Fin q, coefficients i • Pi.single i 1) := by
        rw [map_sum]
        simp_rw [map_smul]
      _ = functional coefficients := by
        congr 1
        funext i
        simp only [Finset.sum_apply]
        rw [Fintype.sum_eq_single i]
        · simp
        · intro j hji
          by_cases hEq : j = i
          · exact False.elim (hji hEq)
          · simp [Ne.symm hEq]

/-- For a reduced basis spanning `W`, coefficient tables are equivalent to linear functionals on
`W`: a table gives the functional whose values on the basis rows are its entries. -/
noncomputable def rawBasisFunctionalEquiv {n : ℕ} (basis : List (PivotRow n))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction basis)) = W)
    (hbasis : ReducedBasis basis) :
    (Fin basis.length → F2) ≃ (W →ₗ[F2] F2) where
  toFun coefficients :=
    (coordinateFunctionalEquiv basis.length coefficients).comp
      (rawBasisCombinationEquiv basis W hspan hbasis).symm.toLinearMap
  invFun functional :=
    (coordinateFunctionalEquiv basis.length).symm
      (functional.comp (rawBasisCombinationEquiv basis W hspan hbasis).toLinearMap)
  left_inv := by
    intro coefficients
    apply (coordinateFunctionalEquiv basis.length).injective
    simp only [Equiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    simp [LinearMap.comp_apply]
  right_inv := by
    intro functional
    apply LinearMap.ext
    intro x
    simp [LinearMap.comp_apply]

theorem exists_bool_coefficients_of_rawBasisFunctionalEquiv
    {n : ℕ} (basis : List (PivotRow n))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction basis)) = W)
    (hbasis : ReducedBasis basis) (functional : W →ₗ[F2] F2) :
    ∃ coefficients : Fin basis.length → Bool,
      rawBasisFunctionalEquiv basis W hspan hbasis
          (fun i => boolF2Equiv (coefficients i)) = functional := by
  let g := rawBasisFunctionalEquiv basis W hspan hbasis
  let coefficients : Fin basis.length → Bool :=
    fun i => boolF2Equiv.symm ((g.symm functional) i)
  refine ⟨coefficients, ?_⟩
  have hcoefficients : (fun i => boolF2Equiv (coefficients i)) = g.symm functional := by
    funext i
    exact boolF2Equiv.apply_symm_apply _
  change g (fun i => boolF2Equiv (coefficients i)) = functional
  rw [hcoefficients]
  exact g.apply_symm_apply _

/-- Test one coefficient table against a raw target row by explicit coordinate comparison. -/
def rawBasisCombinationCheck? {n : ℕ} (basis : List (PivotRow n))
    (coefficients : Fin basis.length → Bool) (target : BoolVector n) : Bool :=
  decide (∀ i : Fin n, rawBasisCombination basis coefficients i = target i)

/-- The finite raw scan of coefficient tables representing one target row. -/
def rawBasisCombinationCandidates {n : ℕ} (basis : List (PivotRow n))
    (target : BoolVector n) : List (Fin basis.length → Bool) :=
  (rawBasisCoefficientCodes basis).filter
    (fun coefficients => rawBasisCombinationCheck? basis coefficients target)

/-- Select the first raw coefficient table representing a target row, if one exists. -/
def rawBasisCoordinates? {n : ℕ} (basis : List (PivotRow n))
    (target : BoolVector n) : Option (Fin basis.length → Bool) :=
  (rawBasisCombinationCandidates basis target).head?

theorem rawBasisCombinationCheck?_iff {n : ℕ} (basis : List (PivotRow n))
    (coefficients : Fin basis.length → Bool) (target : BoolVector n) :
    rawBasisCombinationCheck? basis coefficients target = true ↔
      rawBasisCombination basis coefficients = target := by
  simp only [rawBasisCombinationCheck?, decide_eq_true_eq]
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    rw [h]

theorem xorVector_right_injective {n : ℕ} {pivot left right : BoolVector n}
    (h : xorVector left pivot = xorVector right pivot) : left = right := by
  funext i
  have hi := congrFun h i
  cases hpivot : pivot i <;> cases hleft : left i <;> cases hright : right i <;>
    simp [xorVector, hpivot, hleft, hright] at hi ⊢

theorem rawBasisCombination_at_false_of_reduced_tail {n : ℕ}
    (basis : List (PivotRow n)) (pivot : Fin n)
    (hzero : ∀ row ∈ basis, row.2 pivot = false)
    (coefficients : Fin basis.length → Bool) :
    rawBasisCombination basis coefficients pivot = false := by
  induction basis with
  | nil => rfl
  | cons row basis ih =>
      have hrow : row.2 pivot = false := hzero row (by simp)
      have htail : ∀ next ∈ basis, next.2 pivot = false := by
        intro next hnext
        exact hzero next (by simp [hnext])
      by_cases hcoefficient : coefficients 0 = true
      · simp [rawBasisCombination, rawBasisCombinationStep, hcoefficient, hrow,
          xorVector, ih htail (fun i => coefficients i.succ)]
      · simp [rawBasisCombination, rawBasisCombinationStep, hcoefficient,
          ih htail (fun i => coefficients i.succ)]

theorem rawBasisCombination_at_head_of_reduced {n : ℕ}
    {row : PivotRow n} {basis : List (PivotRow n)}
    (hbasis : ReducedBasis (row :: basis))
    (coefficients : Fin (row :: basis).length → Bool) :
    rawBasisCombination (row :: basis) coefficients row.1 = coefficients 0 := by
  have htail := rawBasisCombination_at_false_of_reduced_tail basis row.1 hbasis.2.1
    (fun i => coefficients i.succ)
  by_cases hcoefficient : coefficients 0 = true
  · simp [rawBasisCombination, rawBasisCombinationStep, hcoefficient, hbasis.1, htail,
      xorVector]
  · simp [rawBasisCombination, rawBasisCombinationStep, hcoefficient, htail]

theorem rawBasisCombination_injective_of_reduced {n : ℕ}
    (basis : List (PivotRow n)) (hbasis : ReducedBasis basis) :
    Function.Injective (rawBasisCombination basis) := by
  induction basis with
  | nil =>
      intro left right h
      funext i
      exact Fin.elim0 i
  | cons row basis ih =>
      intro left right hcombination
      have hhead : left 0 = right 0 := by
        have hpivot := congrFun hcombination row.1
        rw [rawBasisCombination_at_head_of_reduced hbasis left,
          rawBasisCombination_at_head_of_reduced hbasis right] at hpivot
        exact hpivot
      have htail :
          rawBasisCombination basis (fun i => left i.succ) =
            rawBasisCombination basis (fun i => right i.succ) := by
        by_cases hleft : left 0 = true
        · have hright : right 0 = true := by simpa [hhead] using hleft
          have hxor :
              xorVector
                  (rawBasisCombination basis (fun i => left i.succ)) row.2 =
                xorVector
                  (rawBasisCombination basis (fun i => right i.succ)) row.2 := by
            simpa [rawBasisCombination, rawBasisCombinationStep, hleft, hright] using
              hcombination
          exact xorVector_right_injective hxor
        · have hright : right 0 ≠ true := by
            intro hright
            apply hleft
            simpa [hhead] using hright
          simpa [rawBasisCombination, rawBasisCombinationStep, hleft, hright] using
            hcombination
      have htailCoefficients := ih hbasis.2.2 htail
      funext i
      refine Fin.cases hhead (fun j => ?_) i
      exact congrFun htailCoefficients j

theorem rawBasisCoordinates?_some_of_combination {n : ℕ}
    (basis : List (PivotRow n)) (target : BoolVector n)
    (coefficients : Fin basis.length → Bool)
    (hcombination : rawBasisCombination basis coefficients = target) :
    (rawBasisCoordinates? basis target).isSome := by
  unfold rawBasisCoordinates?
  rw [List.isSome_head?]
  intro hempty
  have hmem : coefficients ∈ rawBasisCombinationCandidates basis target := by
    unfold rawBasisCombinationCandidates
    rw [List.mem_filter]
    constructor
    · rw [← List.mem_toFinset]
      rw [rawBasisCoefficientCodes_toFinset]
      exact Finset.mem_univ _
    · exact (rawBasisCombinationCheck?_iff basis coefficients target).2 hcombination
  rw [hempty] at hmem
  simp at hmem

theorem rawBasisCoordinates?_some_of_mem_rowSpan {n : ℕ}
    (basis : List (PivotRow n)) (target : BoolVector n)
    (htarget : toF2 target ∈ rowSpan (pivotVectors basis)) :
    (rawBasisCoordinates? basis target).isSome := by
  have htarget' :
      toF2 target ∈ Submodule.span F2 (Set.range (basisVectorFunction basis)) := by
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction basis]
    exact htarget
  have hcoeffRange :
      toF2 target ∈ LinearMap.range
        (Fintype.linearCombination F2 (basisVectorFunction basis)) := by
    rw [Fintype.range_linearCombination]
    exact htarget'
  rcases hcoeffRange with ⟨coefficients, hcoefficients⟩
  let boolCoefficients : Fin basis.length → Bool :=
    fun i => boolF2Equiv.symm (coefficients i)
  have hrawF2 :
      toF2 (rawBasisCombination basis boolCoefficients) =
        Fintype.linearCombination F2 (basisVectorFunction basis) coefficients := by
    simpa [boolCoefficients] using toF2_rawBasisCombination basis boolCoefficients
  have hraw : rawBasisCombination basis boolCoefficients = target := by
    funext i
    apply boolF2Equiv.injective
    have hi := congrFun (hrawF2.trans hcoefficients) i
    exact hi
  exact rawBasisCoordinates?_some_of_combination basis target boolCoefficients hraw

theorem rawBasisCoordinates?_eq_some_of_combination {n : ℕ}
    (basis : List (PivotRow n)) (hbasis : ReducedBasis basis)
    (target : BoolVector n) (coefficients : Fin basis.length → Bool)
    (hcombination : rawBasisCombination basis coefficients = target) :
    rawBasisCoordinates? basis target = some coefficients := by
  unfold rawBasisCoordinates?
  have hmem : coefficients ∈ rawBasisCombinationCandidates basis target := by
    unfold rawBasisCombinationCandidates
    rw [List.mem_filter]
    constructor
    · rw [← List.mem_toFinset]
      rw [rawBasisCoefficientCodes_toFinset]
      exact Finset.mem_univ _
    · exact (rawBasisCombinationCheck?_iff basis coefficients target).2 hcombination
  have hnonempty : rawBasisCombinationCandidates basis target ≠ [] := by
    intro hempty
    rw [hempty] at hmem
    simp at hmem
  have hheadmem :
      (rawBasisCombinationCandidates basis target).head hnonempty ∈
        rawBasisCombinationCandidates basis target :=
    List.head_mem hnonempty
  have hheadcheck :
      rawBasisCombinationCheck? basis
          ((rawBasisCombinationCandidates basis target).head hnonempty) target = true := by
    exact (List.mem_filter.mp hheadmem).2
  have hheadcombination :
      rawBasisCombination basis
          ((rawBasisCombinationCandidates basis target).head hnonempty) = target :=
    (rawBasisCombinationCheck?_iff basis _ _).1 hheadcheck
  have hhead_eq :
      (rawBasisCombinationCandidates basis target).head hnonempty = coefficients :=
    rawBasisCombination_injective_of_reduced basis hbasis
      (hheadcombination.trans hcombination.symm)
  rw [List.head?_eq_some_head hnonempty, hhead_eq]

/-! ## Raw basis for a common intersection -/

-- `ReducedBasis` recurses on the list, so unfolding it forces `whnf` to evaluate the large
-- bases below; keep it opaque from here on.
attribute [local irreducible] ReducedBasis

/-- The raw vectors in the span of `left` that also have a coordinate table on `right`. -/
def rawBasisIntersectionGenerators {n : ℕ}
    (left right : List (PivotRow n)) : List (BoolVector n) :=
  (rawBasisCoefficientCodes left).filterMap fun coefficients =>
    if (rawBasisCoordinates? right (rawBasisCombination left coefficients)).isSome = true then
      some (rawBasisCombination left coefficients)
    else none

theorem rawBasisIntersectionGenerators_mem {n : ℕ}
    (left right : List (PivotRow n))
    {row : BoolVector n} (hrow : row ∈ rawBasisIntersectionGenerators left right) :
    toF2 row ∈ rowSpan (pivotVectors left) ⊓ rowSpan (pivotVectors right) := by
  change row ∈
    (rawBasisCoefficientCodes left).filterMap (fun coefficients =>
      if (rawBasisCoordinates? right (rawBasisCombination left coefficients)).isSome = true then
        some (rawBasisCombination left coefficients)
      else none) at hrow
  rw [List.mem_filterMap] at hrow
  rcases hrow with ⟨coefficients, hcoefficients, hmap⟩
  have hleftCoeff : rawBasisCombination left coefficients = row := by
    by_cases hcoord :
        (rawBasisCoordinates? right (rawBasisCombination left coefficients)).isSome = true
    · simp [hcoord] at hmap
      exact hmap
    · simp [hcoord] at hmap
  have hrightCoord :
      (rawBasisCoordinates? right row).isSome = true := by
    rw [← hleftCoeff]
    exact by
      by_cases hcoord :
          (rawBasisCoordinates? right (rawBasisCombination left coefficients)).isSome = true
      · exact hcoord
      · simp [hcoord] at hmap
  have hright : toF2 row ∈ rowSpan (pivotVectors right) := by
    unfold rawBasisCoordinates? at hrightCoord
    rw [List.isSome_head?] at hrightCoord
    let witness := (rawBasisCombinationCandidates right row).head hrightCoord
    have hmem := List.head_mem hrightCoord
    have hcheck := (List.mem_filter.mp hmem).2
    have hcombination :
        rawBasisCombination right witness = row :=
      (rawBasisCombinationCheck?_iff right witness row).1 hcheck
    rw [← hcombination]
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
    rw [← Fintype.range_linearCombination]
    refine ⟨fun i => boolF2Equiv (witness i), ?_⟩
    exact (toF2_rawBasisCombination right witness).symm
  have hleft : toF2 row ∈ rowSpan (pivotVectors left) := by
    rw [← hleftCoeff]
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
    rw [← Fintype.range_linearCombination]
    refine ⟨fun i => boolF2Equiv (coefficients i), ?_⟩
    exact (toF2_rawBasisCombination left coefficients).symm
  exact ⟨hleft, hright⟩

theorem rawBasisIntersectionGenerators_span {n : ℕ}
    (left right : List (PivotRow n)) :
    rowSpan (rawBasisIntersectionGenerators left right) =
      rowSpan (pivotVectors left) ⊓ rowSpan (pivotVectors right) := by
  apply le_antisymm
  · unfold rowSpan
    apply Submodule.span_le.2
    intro v hv
    rcases hv with ⟨row, hrow, hrowValue⟩
    rw [← hrowValue]
    exact rawBasisIntersectionGenerators_mem left right hrow
  · intro v hv
    rcases hv with ⟨hleft, hright⟩
    let target : BoolVector n := fun i => boolF2Equiv.symm (v i)
    have htarget : toF2 target = v := by
      funext i
      exact boolF2Equiv.apply_symm_apply (v i)
    have hleftTarget : toF2 target ∈ rowSpan (pivotVectors left) := by
      rw [htarget]
      exact hleft
    have hleftCoord :
        (rawBasisCoordinates? left target).isSome = true :=
      rawBasisCoordinates?_some_of_mem_rowSpan left target hleftTarget
    unfold rawBasisCoordinates? at hleftCoord
    rw [List.isSome_head?] at hleftCoord
    let coefficients := (rawBasisCombinationCandidates left target).head hleftCoord
    have hmem := List.head_mem hleftCoord
    have hcheck := (List.mem_filter.mp hmem).2
    have hcombination :
        rawBasisCombination left coefficients = target :=
      (rawBasisCombinationCheck?_iff left coefficients target).1 hcheck
    have hrightTarget : toF2 target ∈ rowSpan (pivotVectors right) := by
      rw [htarget]
      exact hright
    have hrightCoordTarget :
        (rawBasisCoordinates? right target).isSome = true :=
      rawBasisCoordinates?_some_of_mem_rowSpan right target hrightTarget
    have hrightCoord :
        (rawBasisCoordinates? right (rawBasisCombination left coefficients)).isSome = true := by
      rw [hcombination]
      exact hrightCoordTarget
    have hcoefficients : coefficients ∈ rawBasisCoefficientCodes left := by
      rw [← List.mem_toFinset, rawBasisCoefficientCodes_toFinset]
      exact Finset.mem_univ _
    have hmap :
        (if (rawBasisCoordinates? right (rawBasisCombination left coefficients)).isSome = true then
          some (rawBasisCombination left coefficients)
        else none) = some target := by
      rw [ite_eq_left hrightCoord, hcombination]
    have hrow : target ∈ rawBasisIntersectionGenerators left right := by
      change target ∈
        (rawBasisCoefficientCodes left).filterMap (fun coefficients =>
          if (rawBasisCoordinates? right (rawBasisCombination left coefficients)).isSome = true then
            some (rawBasisCombination left coefficients)
          else none)
      rw [List.mem_filterMap]
      exact ⟨coefficients, hcoefficients, hmap⟩
    unfold rowSpan
    apply Submodule.subset_span
    exact ⟨target, hrow, htarget⟩

/-- Reduce the ordered raw common-intersection generators to a pivot basis. -/
def rawBasisIntersectionBasis {n : ℕ}
    (left right : List (PivotRow n)) : List (PivotRow n) :=
  reduceRows (rawBasisIntersectionGenerators left right)

theorem rawBasisIntersectionBasis_span {n : ℕ}
    (left right : List (PivotRow n)) :
    rowSpan (pivotVectors (rawBasisIntersectionBasis left right)) =
      rowSpan (pivotVectors left) ⊓ rowSpan (pivotVectors right) := by
  change rowSpan (pivotVectors (reduceRows (rawBasisIntersectionGenerators left right))) = _
  rw [rowSpan_reduceRows_eq]
  exact rawBasisIntersectionGenerators_span left right

theorem rawBasisIntersectionBasis_reduced {n : ℕ}
    (left right : List (PivotRow n)) :
    ReducedBasis (rawBasisIntersectionBasis left right) := by
  exact reducedBasis_reduceRows _

/-! ## Raw Boolean evaluation of a functional on basis coordinates -/

/-- The XOR dot product of two Boolean coordinate tables. -/
def rawBasisDotProductAux :
    (q : ℕ) → (Fin q → Bool) → (Fin q → Bool) → Bool
  | 0, _, _ => false
  | q + 1, left, right =>
      Bool.xor (left 0 && right 0)
        (rawBasisDotProductAux q (fun i => left i.succ) (fun i => right i.succ))

/-- The XOR dot product of two Boolean coordinate tables of the same length. -/
def rawBasisDotProduct {q : ℕ} (left right : Fin q → Bool) : Bool :=
  rawBasisDotProductAux q left right

theorem boolF2Equiv_rawBasisDotProduct {q : ℕ}
    (left right : Fin q → Bool) :
    boolF2Equiv (rawBasisDotProduct left right) =
      ∑ i : Fin q, boolF2Equiv (left i) * boolF2Equiv (right i) := by
  induction q with
  | zero =>
      change boolF2Equiv false = 0
      norm_num [boolF2Equiv, finTwoEquiv]
  | succ q ih =>
      have ih_tail :
          boolF2Equiv
              (rawBasisDotProductAux q (fun i => left i.succ) (fun i => right i.succ)) =
            ∑ i : Fin q, boolF2Equiv (left i.succ) * boolF2Equiv (right i.succ) := by
        simpa [rawBasisDotProduct] using
          ih (fun i => left i.succ) (fun i => right i.succ)
      simp only [rawBasisDotProduct, rawBasisDotProductAux, Fin.sum_univ_succ]
      rw [boolF2Equiv_xor, ih_tail]
      cases hleft : left 0 <;> cases hright : right 0 <;>
        simp [boolF2Equiv, finTwoEquiv]

theorem rawBasisDotProduct_single {q : ℕ} (coefficients : Fin q → Bool)
    (i : Fin q) :
    rawBasisDotProduct coefficients (fun j => if j = i then true else false) =
      coefficients i := by
  apply boolF2Equiv.injective
  rw [boolF2Equiv_rawBasisDotProduct, Fintype.sum_eq_single i]
  · simp [boolF2Equiv, finTwoEquiv]
  · intro j hji
    simp [hji, boolF2Equiv, finTwoEquiv]

theorem rawBasisFunctionalEquiv_apply_of_combination {n : ℕ}
    (basis : List (PivotRow n))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction basis)) = W)
    (hbasis : ReducedBasis basis)
    (coefficients coordinates : Fin basis.length → Bool)
    (target : BoolVector n)
    (htarget : toF2 target ∈ W)
    (hcombination : rawBasisCombination basis coordinates = target) :
    (rawBasisFunctionalEquiv basis W hspan hbasis
      (fun i => boolF2Equiv (coefficients i)))
        ⟨toF2 target, htarget⟩ =
      boolF2Equiv (rawBasisDotProduct coefficients coordinates) := by
  let coordinateCoefficients : Fin basis.length → F2 :=
    fun i => boolF2Equiv (coordinates i)
  have hcombinationF2 :
      toF2 (rawBasisCombination basis coordinates) =
        Fintype.linearCombination F2 (basisVectorFunction basis)
          coordinateCoefficients := by
    simpa [coordinateCoefficients] using
      toF2_rawBasisCombination basis coordinates
  have htargetF2 :
      toF2 target =
        Fintype.linearCombination F2 (basisVectorFunction basis)
          coordinateCoefficients := by
    exact (congrArg toF2 hcombination).symm.trans hcombinationF2
  have hcoordinate :
      (rawBasisCombinationEquiv basis W hspan hbasis).symm
          ⟨toF2 target, htarget⟩ = coordinateCoefficients := by
    rw [← show rawBasisCombinationEquiv basis W hspan hbasis coordinateCoefficients =
        ⟨toF2 target, htarget⟩ by
      apply Subtype.ext
      exact htargetF2.symm]
    exact (rawBasisCombinationEquiv basis W hspan hbasis).symm_apply_apply _
  unfold rawBasisFunctionalEquiv coordinateFunctionalEquiv
  change (Fintype.linearCombination F2
      (fun i => boolF2Equiv (coefficients i)))
        ((rawBasisCombinationEquiv basis W hspan hbasis).symm
          ⟨toF2 target, htarget⟩) = _
  rw [hcoordinate, Fintype.linearCombination_apply]
  simp only [coordinateCoefficients, smul_eq_mul]
  rw [show (∑ i : Fin basis.length,
      boolF2Equiv (coordinates i) * boolF2Equiv (coefficients i)) =
      ∑ i : Fin basis.length,
        boolF2Equiv (coefficients i) * boolF2Equiv (coordinates i) by
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _]
  rw [← boolF2Equiv_rawBasisDotProduct coefficients coordinates]

theorem rawBasisFunctionalEquiv_apply_basis_get {n : ℕ}
    (basis : List (PivotRow n))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction basis)) = W)
    (hbasis : ReducedBasis basis)
    (coefficients : Fin basis.length → Bool) (i : Fin basis.length) :
    rawBasisFunctionalEquiv basis W hspan hbasis
        (fun j => boolF2Equiv (coefficients j))
        ⟨toF2 (basis.get i).2, by
          rw [← hspan]
          exact Submodule.subset_span ⟨i, basisVectorFunction_get basis i⟩⟩ =
      boolF2Equiv (coefficients i) := by
  rw [rawBasisFunctionalEquiv_apply_of_combination basis W hspan hbasis
    coefficients (fun j => if j = i then true else false) (basis.get i).2 _
    (rawBasisCombination_single basis i)]
  rw [rawBasisDotProduct_single]

/-- Evaluate a coefficient table on a target row by exhaustive basis-coordinate lookup. -/
def rawBasisFunctionalValue? {n : ℕ} (basis : List (PivotRow n))
    (coefficients : Fin basis.length → Bool) (target : BoolVector n) : Option Bool :=
  (rawBasisCoordinates? basis target).map (rawBasisDotProduct coefficients)

theorem rawBasisFunctionalValue?_isSome_of_combination {n : ℕ}
    (basis : List (PivotRow n)) (target : BoolVector n)
    (coefficients coordinates : Fin basis.length → Bool)
    (hcombination : rawBasisCombination basis coordinates = target) :
    (rawBasisFunctionalValue? basis coefficients target).isSome := by
  unfold rawBasisFunctionalValue?
  simp only [Option.isSome_map]
  exact rawBasisCoordinates?_some_of_combination basis target coordinates hcombination

theorem rawBasisFunctionalValue?_eq_some_of_combination {n : ℕ}
    (basis : List (PivotRow n)) (hbasis : ReducedBasis basis)
    (target : BoolVector n) (coefficients coordinates : Fin basis.length → Bool)
    (hcombination : rawBasisCombination basis coordinates = target) :
    rawBasisFunctionalValue? basis coefficients target =
      some (rawBasisDotProduct coefficients coordinates) := by
  unfold rawBasisFunctionalValue?
  rw [rawBasisCoordinates?_eq_some_of_combination basis hbasis target coordinates hcombination]
  rfl

theorem rawBasisFunctionalValue?_eq_some_of_basis_get {n : ℕ}
    (basis : List (PivotRow n)) (hbasis : ReducedBasis basis)
    (coefficients : Fin basis.length → Bool) (i : Fin basis.length) :
    rawBasisFunctionalValue? basis coefficients (basis.get i).2 =
      some (coefficients i) := by
  rw [rawBasisFunctionalValue?_eq_some_of_combination basis hbasis
    (basis.get i).2 coefficients (fun j => if j = i then true else false)
    (rawBasisCombination_single basis i)]
  rw [rawBasisDotProduct_single]

theorem rawBasisFunctional_restrict_eq_of_target_values {n : ℕ}
    (jointBasis targetBasis : List (PivotRow n))
    (WJoint WTarget : Submodule F2 (Fin n → F2))
    (hjointSpan : Submodule.span F2 (Set.range (basisVectorFunction jointBasis)) = WJoint)
    (htargetSpan : Submodule.span F2 (Set.range (basisVectorFunction targetBasis)) = WTarget)
    (hjointBasis : ReducedBasis jointBasis) (htargetBasis : ReducedBasis targetBasis)
    (hTargetJoint : WTarget ≤ WJoint)
    (jointCoefficients : Fin jointBasis.length → Bool)
    (targetCoefficients : Fin targetBasis.length → Bool)
    (hjointCoordinates : ∀ i, ∃ coordinates,
      rawBasisCombination jointBasis coordinates = (targetBasis.get i).2)
    (hvalues : ∀ i, rawBasisFunctionalValue? jointBasis jointCoefficients
      (targetBasis.get i).2 = some (targetCoefficients i))
    (x : WTarget) :
    rawBasisFunctionalEquiv targetBasis WTarget htargetSpan htargetBasis
        (fun i => boolF2Equiv (targetCoefficients i)) x =
      rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
        (fun i => boolF2Equiv (jointCoefficients i))
        ⟨x.1, hTargetJoint x.2⟩ := by
  let fTarget : WTarget →ₗ[F2] F2 :=
    rawBasisFunctionalEquiv targetBasis WTarget htargetSpan htargetBasis
      (fun i => boolF2Equiv (targetCoefficients i))
  let fJoint : WJoint →ₗ[F2] F2 :=
    rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
      (fun i => boolF2Equiv (jointCoefficients i))
  let c : Fin targetBasis.length → F2 :=
    (rawBasisCombinationEquiv targetBasis WTarget htargetSpan htargetBasis).symm x
  let vTarget : Fin targetBasis.length → WTarget := fun i =>
    ⟨basisVectorFunction targetBasis i, by
      rw [← htargetSpan]
      exact Submodule.subset_span ⟨i, rfl⟩⟩
  have hx : x = ∑ i : Fin targetBasis.length, c i • vTarget i := by
    apply Subtype.ext
    have hcoord :=
      (rawBasisCombinationEquiv targetBasis WTarget htargetSpan htargetBasis).apply_symm_apply x
    have hcoord' := congrArg (fun z : WTarget => (z : Fin n → F2)) hcoord.symm
    change (x : Fin n → F2) =
      Fintype.linearCombination F2 (basisVectorFunction targetBasis)
        ((rawBasisCombinationEquiv targetBasis WTarget htargetSpan htargetBasis).symm x) at hcoord'
    have hlinear :
        Fintype.linearCombination F2 (basisVectorFunction targetBasis)
            ((rawBasisCombinationEquiv targetBasis WTarget htargetSpan htargetBasis).symm x) =
          ∑ i : Fin targetBasis.length,
            ((rawBasisCombinationEquiv targetBasis WTarget htargetSpan htargetBasis).symm x) i •
              basisVectorFunction targetBasis i := by
      funext j
      simp [Fintype.linearCombination_apply]
    rw [hlinear] at hcoord'
    simpa [c, vTarget] using hcoord'
  have htarget_eval (i : Fin targetBasis.length) :
      fTarget (vTarget i) = boolF2Equiv (targetCoefficients i) := by
    dsimp [fTarget, vTarget]
    simpa [basisVectorFunction_get] using
      (rawBasisFunctionalEquiv_apply_basis_get targetBasis WTarget htargetSpan htargetBasis
        targetCoefficients i)
  have hjoint_eval (i : Fin targetBasis.length) :
      fJoint ⟨(vTarget i : Fin n → F2), hTargetJoint (vTarget i).property⟩ =
        boolF2Equiv (targetCoefficients i) := by
    obtain ⟨coordinates, hcoordinates⟩ := hjointCoordinates i
    have htargetMem : toF2 (targetBasis.get i).2 ∈ WTarget := by
      rw [← basisVectorFunction_get targetBasis i]
      exact (vTarget i).property
    have hjointMem : toF2 (targetBasis.get i).2 ∈ WJoint :=
      hTargetJoint htargetMem
    have hraw := rawBasisFunctionalValue?_eq_some_of_combination jointBasis hjointBasis
      (targetBasis.get i).2 jointCoefficients coordinates hcoordinates
    have hdot : rawBasisDotProduct jointCoefficients coordinates = targetCoefficients i :=
      Option.some.inj (hraw.symm.trans (hvalues i))
    have hfun := rawBasisFunctionalEquiv_apply_of_combination jointBasis WJoint hjointSpan
      hjointBasis jointCoefficients coordinates (targetBasis.get i).2 hjointMem hcoordinates
    simpa [fJoint, vTarget, basisVectorFunction_get, hdot] using hfun
  have hsum :
      (∑ i : Fin targetBasis.length, c i •
        (⟨(vTarget i : Fin n → F2), hTargetJoint (vTarget i).property⟩ : WJoint)) =
        ⟨x.1, hTargetJoint x.2⟩ := by
    apply Subtype.ext
    simpa only [c, vTarget, Submodule.coe_sum, Submodule.coe_smul] using
      congrArg (fun z : WTarget => (z : Fin n → F2)) hx.symm
  calc
    fTarget x = fTarget (∑ i : Fin targetBasis.length, c i • vTarget i) := by rw [hx]
    _ = ∑ i : Fin targetBasis.length, c i • fTarget (vTarget i) := by
      rw [map_sum]
      simp only [map_smul]
    _ = ∑ i : Fin targetBasis.length, c i • boolF2Equiv (targetCoefficients i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [htarget_eval]
    _ = ∑ i : Fin targetBasis.length, c i •
        fJoint ⟨(vTarget i : Fin n → F2), hTargetJoint (vTarget i).property⟩ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hjoint_eval]
    _ = fJoint
        (∑ i : Fin targetBasis.length, c i •
          (⟨(vTarget i : Fin n → F2), hTargetJoint (vTarget i).property⟩ : WJoint)) := by
      rw [map_sum]
      simp only [map_smul]
    _ = fJoint ⟨x.1, hTargetJoint x.2⟩ := by rw [hsum]

/-! ## The raw side-respecting color scan -/

/-- Check a coefficient table on every selected source equation row. -/
def rawBasisSideRestrictionCheck? {n m : ℕ} (basis : List (PivotRow n))
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (coefficients : Fin basis.length → Bool) : Bool :=
  ((ExecutableSourceEncoding.Raw.finList m).filter sourceBits).all
    (fun e =>
      match rawBasisFunctionalValue? basis coefficients (T.vars e) with
      | some value => value == T.rhs e
      | none => false)

theorem rawBasisSideRestrictionCheck?_iff {n m : ℕ}
    (basis : List (PivotRow n)) (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) (coefficients : Fin basis.length → Bool) :
    rawBasisSideRestrictionCheck? basis T sourceBits coefficients = true ↔
      ∀ e : Fin m, sourceBits e = true →
        rawBasisFunctionalValue? basis coefficients (T.vars e) = some (T.rhs e) := by
  unfold rawBasisSideRestrictionCheck?
  rw [List.all_eq_true]
  constructor
  · intro h e he
    have hemem : e ∈ (ExecutableSourceEncoding.Raw.finList m).filter sourceBits := by
      rw [List.mem_filter]
      exact ⟨ExecutableSourceEncoding.Raw.finList_mem m e, he⟩
    have hvalue := h e hemem
    cases hlookup : rawBasisFunctionalValue? basis coefficients (T.vars e) with
    | none =>
        simp [hlookup] at hvalue
    | some value =>
        simpa [hlookup] using hvalue

  · intro h e he
    have hvalue := h e ((List.mem_filter.mp he).2)
    cases hlookup : rawBasisFunctionalValue? basis coefficients (T.vars e) with
    | none =>
        simp [hlookup] at hvalue
    | some value =>
        simpa [hlookup] using hvalue

theorem rawBasisSideRestrictionCheck?_iff_functional_side
    {k : ℕ}
    (I : BundledThreeLin)
    (basis : List (PivotRow I.n))
    (W : Submodule F2 (Fin I.n → F2))
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction basis)) = W)
    (hbasis : ReducedBasis basis)
    (T : ExecutableSourceEncoding.Raw.SourceTable I.n I.m)
    (sourceBits : Fin I.m → Bool)
    (hU : bitsFinset sourceBits ∈ legitTuples I.inst k)
    (hH : I.inst.eqSpace (bitsFinset sourceBits) ≤ W)
    (hvars : ∀ e : Fin I.m, T.vars e = fromF2 (I.inst.eqVec e))
    (hrhs : ∀ e : Fin I.m, boolF2Equiv (T.rhs e) = I.inst.rhs e)
    (hrow : ∀ e : Fin I.m, sourceBits e = true → toF2 (T.vars e) ∈ W)
    (hcombination : ∀ e : Fin I.m, sourceBits e = true →
      ∃ coordinates, rawBasisCombination basis coordinates = T.vars e)
    (coefficients : Fin basis.length → Bool) :
    rawBasisSideRestrictionCheck? basis T sourceBits coefficients = true ↔
      resLE hH
          (rawBasisFunctionalEquiv basis W hspan hbasis
            (fun i => boolF2Equiv (coefficients i))) =
        I.inst.eqFun (bitsFinset sourceBits) := by
  let f : W →ₗ[F2] F2 :=
    rawBasisFunctionalEquiv basis W hspan hbasis
      (fun i => boolF2Equiv (coefficients i))
  have hUlegit : I.inst.Legit (bitsFinset sourceBits) :=
    legit_of_mem_legitTuples hU
  have hgenerator_of_check :
      rawBasisSideRestrictionCheck? basis T sourceBits coefficients = true →
        ∀ (e : Fin I.m) (he : sourceBits e = true),
          f ⟨I.inst.eqVec e, hH (I.inst.eqVec_mem_eqSpace
            ((mem_bitsFinset_iff sourceBits e).2 he))⟩ =
            I.inst.rhs e := by
    intro hcheck e he
    have heU : e ∈ bitsFinset sourceBits := (mem_bitsFinset_iff sourceBits e).2 he
    have heEq : I.inst.eqVec e ∈ I.inst.eqSpace (bitsFinset sourceBits) :=
      I.inst.eqVec_mem_eqSpace heU
    have hWrow : toF2 (T.vars e) ∈ W := hrow e he
    obtain ⟨coordinates, hcoordinates⟩ := hcombination e he
    have hraw := rawBasisFunctionalValue?_eq_some_of_combination basis hbasis
      (T.vars e) coefficients coordinates hcoordinates
    have hfun := rawBasisFunctionalEquiv_apply_of_combination basis W hspan hbasis
      coefficients coordinates (T.vars e) hWrow hcoordinates
    have hvalue := (rawBasisSideRestrictionCheck?_iff basis T sourceBits coefficients).1
      hcheck e he
    have hdot : rawBasisDotProduct coefficients coordinates = T.rhs e := by
      exact Option.some.inj (hraw.symm.trans hvalue)
    have htarget :
        (⟨toF2 (T.vars e), hWrow⟩ : W) =
          ⟨I.inst.eqVec e, hH heEq⟩ := by
      apply Subtype.ext
      exact (congrArg toF2 (hvars e)).trans (toF2_fromF2 _)
    calc
      f ⟨I.inst.eqVec e, hH heEq⟩ =
          f ⟨toF2 (T.vars e), hWrow⟩ := by rw [htarget]
      _ = boolF2Equiv (rawBasisDotProduct coefficients coordinates) := by
        simpa [f] using hfun
      _ = boolF2Equiv (T.rhs e) := by rw [hdot]
      _ = I.inst.rhs e := hrhs e
  have hside_of_values :
      (∀ (e : Fin I.m) (he : sourceBits e = true),
        f ⟨I.inst.eqVec e, hH (I.inst.eqVec_mem_eqSpace
          ((mem_bitsFinset_iff sourceBits e).2 he))⟩ =
          I.inst.rhs e) →
        resLE hH f = I.inst.eqFun (bitsFinset sourceBits) := by
    intro hvalues
    apply LinearMap.ext
    intro v
    have hspan_value :
        ∀ (x : Fin I.n → F2) (hx : x ∈ I.inst.eqSpace (bitsFinset sourceBits)),
          f ⟨x, hH hx⟩ =
            I.inst.eqFun (bitsFinset sourceBits) ⟨x, hx⟩ := by
      intro x hx
      have hEq : I.inst.eqSpace (bitsFinset sourceBits) =
          Submodule.span F2
            (Set.range (fun e : bitsFinset sourceBits => I.inst.eqVec (e : Fin I.m))) :=
        I.inst.eqSpace_eq_span_range (bitsFinset sourceBits)
      have hx' : x ∈ Submodule.span F2
          (Set.range (fun e : bitsFinset sourceBits => I.inst.eqVec (e : Fin I.m))) := by
        rw [← hEq]
        exact hx
      have hresult :
          f ⟨x, hH (hEq.symm ▸ hx')⟩ =
            I.inst.eqFun (bitsFinset sourceBits) ⟨x, hEq.symm ▸ hx'⟩ := by
        refine Submodule.span_induction
          (p := fun y hy =>
            f ⟨y, hH (hEq.symm ▸ hy)⟩ =
              I.inst.eqFun (bitsFinset sourceBits) ⟨y, hEq.symm ▸ hy⟩)
          ?_ ?_ ?_ ?_ hx'
        · rintro _ ⟨e, rfl⟩
          have he : sourceBits (e : Fin I.m) = true :=
            (mem_bitsFinset_iff sourceBits (e : Fin I.m)).mp e.property
          calc
            f ⟨I.inst.eqVec (e : Fin I.m), _⟩ = I.inst.rhs (e : Fin I.m) := by
              simpa only [Subsingleton.elim] using hvalues (e : Fin I.m) he
            _ = I.inst.eqFun (bitsFinset sourceBits) ⟨I.inst.eqVec (e : Fin I.m), _⟩ := by
              symm
              exact I.inst.eqFun_eqVec hUlegit e.property
        · have hzero : f (0 : W) =
              I.inst.eqFun (bitsFinset sourceBits) (0 : I.inst.eqSpace (bitsFinset sourceBits)) := by
            simp
          convert hzero using 1
        · intro y z hy_mem hz_mem hy hz
          have hadd :
              f (⟨y, hH (hEq.symm ▸ hy_mem)⟩ + ⟨z, hH (hEq.symm ▸ hz_mem)⟩) =
                I.inst.eqFun (bitsFinset sourceBits)
                  (⟨y, hEq.symm ▸ hy_mem⟩ + ⟨z, hEq.symm ▸ hz_mem⟩) := by
            rw [map_add, map_add, hy, hz]
          convert hadd using 1
        · intro c y hy_mem hy
          have hsmul :
              f (c • ⟨y, hH (hEq.symm ▸ hy_mem)⟩) =
                I.inst.eqFun (bitsFinset sourceBits)
                  (c • ⟨y, hEq.symm ▸ hy_mem⟩) := by
            rw [map_smul, map_smul, hy]
          convert hsmul using 1
      simpa only [Subsingleton.elim] using hresult
    simpa only [resLE_apply] using hspan_value v.1 v.2
  constructor
  · intro hcheck
    apply hside_of_values
    exact hgenerator_of_check hcheck
  · intro hside
    apply (rawBasisSideRestrictionCheck?_iff basis T sourceBits coefficients).2
    intro e he
    have heU : e ∈ bitsFinset sourceBits := (mem_bitsFinset_iff sourceBits e).2 he
    have heEq : I.inst.eqVec e ∈ I.inst.eqSpace (bitsFinset sourceBits) :=
      I.inst.eqVec_mem_eqSpace heU
    have hWrow : toF2 (T.vars e) ∈ W := hrow e he
    obtain ⟨coordinates, hcoordinates⟩ := hcombination e he
    have hraw := rawBasisFunctionalValue?_eq_some_of_combination basis hbasis
      (T.vars e) coefficients coordinates hcoordinates
    have hfun := rawBasisFunctionalEquiv_apply_of_combination basis W hspan hbasis
      coefficients coordinates (T.vars e) hWrow hcoordinates
    have hvalue :
        f ⟨I.inst.eqVec e, hH heEq⟩ = I.inst.rhs e := by
      have heval := congrArg
        (fun g : I.inst.eqSpace (bitsFinset sourceBits) →ₗ[F2] F2 =>
          g ⟨I.inst.eqVec e, heEq⟩) hside
      rw [I.inst.eqFun_eqVec hUlegit heU] at heval
      simpa [f] using heval
    have htarget :
        (⟨toF2 (T.vars e), hWrow⟩ : W) =
          ⟨I.inst.eqVec e, hH heEq⟩ := by
      apply Subtype.ext
      exact (congrArg toF2 (hvars e)).trans (toF2_fromF2 _)
    have hdot : rawBasisDotProduct coefficients coordinates = T.rhs e := by
      apply boolF2Equiv.injective
      calc
        boolF2Equiv (rawBasisDotProduct coefficients coordinates) =
            f ⟨toF2 (T.vars e), hWrow⟩ := by
          simpa [f, htarget] using hfun.symm
        _ = I.inst.rhs e := by rw [htarget]; exact hvalue
        _ = boolF2Equiv (T.rhs e) := (hrhs e).symm
    rw [hraw, hdot]
/-- Ordered raw coefficient tables satisfying the source-side restriction. -/
def rawBlockSpanSideColorCodes {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k) :
    List (Fin (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits).length →
      Bool) := by
  let basis := rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits
  exact (rawBasisCoefficientCodes basis).filter
    (rawBasisSideRestrictionCheck? basis T sourceBits)

/-- The ordered side-color scan over the proof-free raw Gaussian basis. -/
def rawBlockSpanSideColorCodesDirect {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (localBits : LocalSubspaceBitString k) :
    List (Fin (rawBlockSpanBasisRowsDirect T sourceBits localBits sourceBits).length → Bool) :=
  let basis := rawBlockSpanBasisRowsDirect T sourceBits localBits sourceBits
  (rawBasisCoefficientCodes basis).filter
    (rawBasisSideRestrictionCheck? basis T sourceBits)

theorem rawBlockSpanSideColorCodesDirect_eq_of_card {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k) :
    rawBlockSpanSideColorCodesDirect T sourceBits localBits =
      rawBlockSpanSideColorCodes T sourceBits hsupport localBits := by
  rfl

theorem rawBlockSpanSideColorCodes_length_le {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k) :
    (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length ≤
      2 ^ (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits).length := by
  let basis := rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits
  change
    ((rawBasisCoefficientCodes basis).filter
      (rawBasisSideRestrictionCheck? basis T sourceBits)).length ≤ 2 ^ basis.length
  calc
    ((rawBasisCoefficientCodes basis).filter
        (rawBasisSideRestrictionCheck? basis T sourceBits)).length ≤
        (rawBasisCoefficientCodes basis).length := List.length_filter_le _ _
    _ = 2 ^ basis.length := by
      unfold rawBasisCoefficientCodes
      rw [List.length_map]
      rw [← List.toFinset_card_of_nodup
        (ExecutableSourceEncoding.Raw.finList_nodup (2 ^ basis.length)),
        ExecutableSourceEncoding.Raw.finList_toFinset]
      simp

theorem rawBlockSpanSideColorCodes_length_le_of_valid {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hvalid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true) :
    (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length ≤
      2 ^ (ell + k) := by
  calc
    (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length ≤
        2 ^ (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits).length :=
      rawBlockSpanSideColorCodes_length_le T sourceBits hsupport localBits
    _ = 2 ^ (ell + k) := by
      rw [rawBlockSpanBasisRowsOfCard_length_eq_ell_add_k T sourceBits hsupport localBits hvalid]

theorem rawBlockSpanSideColorCodes_length_eq_of_valid {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hvalid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true) :
    (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length =
      2 ^ ell := by
  classical
  let rawRows := rawBlockSpanGeneratorRowsOfCard T sourceBits hsupport localBits sourceBits
  let basis := rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits
  let W : Submodule F2 (Fin n → F2) :=
    localSubspaceDecodeToAmbient
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        (by
          change bitsFinset sourceBits ∈
            legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
          exact hU)
        localBits ⊔
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
        (bitsFinset sourceBits)
  have hrowSpan : rowSpan (pivotVectors basis) = W := by
    dsimp [basis, W]
    exact rawBlockSpanBasisRowsOfCard_span T hcard hthin hdegree sourceBits hU
      hsupport localBits sourceBits
  have hspan : Submodule.span F2 (Set.range (basisVectorFunction basis)) = W := by
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction basis]
    exact hrowSpan
  have hbasis : ReducedBasis basis := by
    dsimp [basis, rawRows]
    exact reducedBasis_reduceRows _
  have hWrank : Module.finrank F2 W = ell + k := by
    calc
      Module.finrank F2 W = basis.length := by
        rw [← hspan]
        simpa only [Fintype.card_fin] using
          finrank_span_eq_card (linearIndependent_basisVectorFunction hbasis)
      _ = ell + k :=
        rawBlockSpanBasisRowsOfCard_length_eq_ell_add_k T sourceBits hsupport localBits hvalid
  have hH :
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
          (bitsFinset sourceBits) ≤ W := by
    exact le_sup_right
  have hvars : ∀ e : Fin m, T.vars e = fromF2
      ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqVec e) := by
    intro e
    exact rawEquationRow_eq_semantic T hcard hthin hdegree e
  have hrhs : ∀ e : Fin m, boolF2Equiv (T.rhs e) =
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.rhs e := by
    intro e
    rfl
  have hrowSpan_mem : ∀ e : Fin m, sourceBits e = true →
      toF2 (T.vars e) ∈ rowSpan (pivotVectors basis) := by
    intro e he
    change toF2 (T.vars e) ∈ rowSpan (pivotVectors (reduceRows rawRows))
    rw [rowSpan_reduceRows_eq rawRows]
    unfold rowSpan
    apply Submodule.subset_span
    refine ⟨T.vars e, ?_, rfl⟩
    unfold rawRows rawBlockSpanGeneratorRowsOfCard
    apply List.mem_append.mpr
    right
    apply List.mem_map.mpr
    refine ⟨e, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨ExecutableSourceEncoding.Raw.finList_mem m e, he⟩
  have hrow : ∀ e : Fin m, sourceBits e = true → toF2 (T.vars e) ∈ W := by
    intro e he
    rw [← hspan, ← rowSpan_pivotVectors_eq_span_basisVectorFunction basis]
    exact hrowSpan_mem e he
  have hcombination : ∀ e : Fin m, sourceBits e = true →
      ∃ coordinates, rawBasisCombination basis coordinates = T.vars e := by
    intro e he
    have hsome := rawBasisCoordinates?_some_of_mem_rowSpan basis (T.vars e)
      (hrowSpan_mem e he)
    unfold rawBasisCoordinates? at hsome
    rw [List.isSome_head?] at hsome
    let coordinates :=
      (rawBasisCombinationCandidates basis (T.vars e)).head hsome
    refine ⟨coordinates, ?_⟩
    have hmem := List.head_mem hsome
    have hcheck := (List.mem_filter.mp hmem).2
    exact (rawBasisCombinationCheck?_iff basis coordinates (T.vars e)).1 hcheck
  have hcheck_iff (coefficients : Fin basis.length → Bool) :
      rawBasisSideRestrictionCheck? basis T sourceBits coefficients = true ↔
      resLE hH
            (rawBasisFunctionalEquiv basis W hspan hbasis
              (fun i => boolF2Equiv (coefficients i))) =
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
            (bitsFinset sourceBits) := by
    exact rawBasisSideRestrictionCheck?_iff_functional_side
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
      basis W hspan hbasis T sourceBits (by
        change bitsFinset sourceBits ∈
          legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
        exact hU) hH hvars hrhs hrow hcombination coefficients
  have hlistNodup :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).Nodup := by
    change ((rawBasisCoefficientCodes basis).filter
      (rawBasisSideRestrictionCheck? basis T sourceBits)).Nodup
    exact (rawBasisCoefficientCodes_nodup basis).filter _
  have hfilter :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).toFinset =
        (Finset.univ : Finset (Fin basis.length → Bool)).filter
          (fun coefficients =>
            rawBasisSideRestrictionCheck? basis T sourceBits coefficients = true) := by
    change ((rawBasisCoefficientCodes basis).filter
      (rawBasisSideRestrictionCheck? basis T sourceBits)).toFinset = _
    ext coefficients
    have hmem : coefficients ∈ rawBasisCoefficientCodes basis := by
      rw [← List.mem_toFinset, rawBasisCoefficientCodes_toFinset]
      exact Finset.mem_univ _
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    simp [hmem]
  let g : (Fin basis.length → F2) ≃ (W →ₗ[F2] F2) :=
    rawBasisFunctionalEquiv basis W hspan hbasis
  let eFiber :
      {coefficients : Fin basis.length → Bool //
          rawBasisSideRestrictionCheck? basis T sourceBits coefficients = true} ≃
        {f : W →ₗ[F2] F2 //
          resLE hH f =
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
              (bitsFinset sourceBits)} :=
    { toFun := fun coefficients =>
        ⟨g (fun i => boolF2Equiv (coefficients.1 i)), by
          exact (hcheck_iff coefficients.1).1 coefficients.2⟩
      invFun := fun f =>
        ⟨(fun i => boolF2Equiv.symm ((g.symm f.1) i)), by
          apply (hcheck_iff _).2
          change resLE hH
            (g (fun i => boolF2Equiv
              (boolF2Equiv.symm ((g.symm f.1) i)))) = _
          have hcoeff :
              (fun i => boolF2Equiv
                (boolF2Equiv.symm ((g.symm f.1) i))) = g.symm f.1 := by
            funext i
            exact boolF2Equiv.apply_symm_apply _
          rw [hcoeff]
          rw [g.apply_symm_apply]
          exact f.2⟩
      left_inv := by
        intro coefficients
        apply Subtype.ext
        funext i
        change boolF2Equiv.symm
            ((g.symm (g (fun j => boolF2Equiv (coefficients.1 j)))) i) =
          coefficients.1 i
        rw [g.symm_apply_apply]
        exact boolF2Equiv.symm_apply_apply _
      right_inv := by
        intro f
        apply Subtype.ext
        change g (fun i => boolF2Equiv
          (boolF2Equiv.symm ((g.symm f.1) i))) = f.1
        have hcoeff :
            (fun i => boolF2Equiv
              (boolF2Equiv.symm ((g.symm f.1) i))) = g.symm f.1 := by
          funext i
          exact boolF2Equiv.apply_symm_apply _
        rw [hcoeff]
        exact g.apply_symm_apply _ }
  have hboolFiberCard :
      Fintype.card {coefficients : Fin basis.length → Bool //
        rawBasisSideRestrictionCheck? basis T sourceBits coefficients = true} =
        ((Finset.univ : Finset (Fin basis.length → Bool)).filter
          (fun coefficients =>
            rawBasisSideRestrictionCheck? basis T sourceBits coefficients = true)).card := by
    apply Fintype.card_of_subtype
    intro coefficients
    simp
  have hHrank : Module.finrank F2
      ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
        (bitsFinset sourceBits)) = k := by
    change Module.finrank F2
      ((ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard).eqSpace
        (bitsFinset sourceBits)) = k
    rw [finrank_eqSpace (legit_of_mem_legitTuples hU),
      card_of_mem_legitTuples hU]
  have hfiberCard :
      Fintype.card {f : W →ₗ[F2] F2 //
        resLE hH f =
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
            (bitsFinset sourceBits)} = 2 ^ ell := by
    calc
      Fintype.card {f : W →ₗ[F2] F2 //
          resLE hH f =
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
              (bitsFinset sourceBits)} =
          Nat.card {f : W →ₗ[F2] F2 //
            resLE hH f =
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
                (bitsFinset sourceBits)} := by
        symm
        exact Nat.card_eq_fintype_card
      _ = 2 ^ (Module.finrank F2 W -
          Module.finrank F2
            ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              (bitsFinset sourceBits))) :=
        card_resLE_fiber_pow hH
          ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
            (bitsFinset sourceBits))
      _ = 2 ^ ell := by
        rw [hWrank, hHrank]
        congr 1
        omega
  calc
    (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length =
        (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).toFinset.card := by
      symm
      exact List.toFinset_card_of_nodup hlistNodup
    _ = ((Finset.univ : Finset (Fin basis.length → Bool)).filter
          (fun coefficients =>
            rawBasisSideRestrictionCheck? basis T sourceBits coefficients = true)).card := by
      rw [hfilter]
    _ = Fintype.card {coefficients : Fin basis.length → Bool //
          rawBasisSideRestrictionCheck? basis T sourceBits coefficients = true} := by
      exact hboolFiberCard.symm
    _ = Fintype.card {f : W →ₗ[F2] F2 //
          resLE hH f =
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
              (bitsFinset sourceBits)} :=
      Fintype.card_congr eFiber
    _ = 2 ^ ell := hfiberCard

/-! ## Canonical access to the ordered raw color alphabet -/

/-- Read the `i`-th raw side color in the order produced by the executable scan.

The cardinality proof is an explicit input so this accessor is a computable `Fin (2 ^ ell)`
alphabet, rather than a noncomputable equivalence chosen from a finite-cardinality theorem. -/
def rawBlockSpanSideColorCodeAt {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hcount : (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell)
    (i : Fin (2 ^ ell)) :
  Fin (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits).length → Bool :=
  (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).get
    ⟨i.1, by rw [hcount]; exact i.2⟩

theorem rawBlockSpanSideColorCodeAt_mem {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hcount : (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell)
    (i : Fin (2 ^ ell)) :
    rawBlockSpanSideColorCodeAt T sourceBits hsupport localBits hcount i ∈
    rawBlockSpanSideColorCodes T sourceBits hsupport localBits := by
  exact List.get_mem _ _

/-- Read a raw side color from the proof-free ordered scan when its list has the requested size. -/
def rawBlockSpanSideColorCodeAtDirect? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (localBits : LocalSubspaceBitString k)
    (i : Fin (2 ^ ell)) :
    Option (Fin (rawBlockSpanBasisRowsDirect T sourceBits localBits sourceBits).length → Bool) :=
  let codes := rawBlockSpanSideColorCodesDirect T sourceBits localBits
  if hcount : codes.length = 2 ^ ell then
    some (codes.get ⟨i.1, by rw [hcount]; exact i.2⟩)
  else none

theorem rawBlockSpanSideColorCodeAtDirect_eq_of_card {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hcount :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell)
    (i : Fin (2 ^ ell)) :
    rawBlockSpanSideColorCodeAtDirect? T sourceBits localBits i =
      some (cast (congrArg (fun basis : List (PivotRow n) =>
        Fin basis.length → Bool)
        (rawBlockSpanBasisRowsDirect_eq_of_card T sourceBits hsupport localBits sourceBits).symm)
        (rawBlockSpanSideColorCodeAt T sourceBits hsupport localBits hcount i)) := by
  let hbasis := rawBlockSpanBasisRowsDirect_eq_of_card T sourceBits hsupport localBits sourceBits
  change (let codes := rawBlockSpanSideColorCodesDirect T sourceBits localBits
    if hcount' : codes.length = 2 ^ ell then
      some (codes.get ⟨i.1, by rw [hcount']; exact i.2⟩)
    else none) =
      some (cast (congrArg (fun basis : List (PivotRow n) =>
        Fin basis.length → Bool) hbasis.symm)
        (rawBlockSpanSideColorCodeAt T sourceBits hsupport localBits hcount i))
  cases hbasis
  rw [rawBlockSpanSideColorCodesDirect_eq_of_card T sourceBits hsupport localBits]
  dsimp only
  split
  · next hcount' =>
      have : hcount' = hcount := Subsingleton.elim _ _
      subst this
      unfold rawBlockSpanSideColorCodeAt
      rfl
  · next hcount' =>
      exact False.elim (hcount' hcount)

/-! ## Raw joint-span scans for map coordinates -/

/-- Compare two raw functionals on every pivot row of a source basis. -/
def rawBasisFunctionalAgreement? {n : ℕ}
    (jointBasis sourceBasis : List (PivotRow n))
    (sourceCoefficients : Fin sourceBasis.length → Bool)
    (jointCoefficients : Fin jointBasis.length → Bool) : Bool :=
  sourceBasis.all (fun row =>
    match rawBasisFunctionalValue? jointBasis jointCoefficients row.2,
      rawBasisFunctionalValue? sourceBasis sourceCoefficients row.2 with
    | some jointValue, some sourceValue => jointValue == sourceValue
    | _, _ => false)

/-- Scan a raw joint basis for an extension of a source color satisfying a target side condition.

The first matching joint coefficient table is then evaluated on the target basis.  This is the
raw counterpart of the paper's finite joint-span extension step; a missing coordinate lookup is
rejected rather than replaced by a default value. -/
def rawBasisFunctionalTargetCode? {n m : ℕ}
    (jointBasis targetBasis : List (PivotRow n))
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (targetSourceBits : Fin m → Bool)
    (sourceBasis : List (PivotRow n))
    (sourceCoefficients : Fin sourceBasis.length → Bool) :
    Option (Fin targetBasis.length → Bool) := by
  let matching := (rawBasisCoefficientCodes jointBasis).find? (fun jointCoefficients =>
    rawBasisFunctionalAgreement? jointBasis sourceBasis sourceCoefficients jointCoefficients &&
      rawBasisSideRestrictionCheck? jointBasis T targetSourceBits jointCoefficients)
  exact matching.map (fun jointCoefficients i =>
    match rawBasisFunctionalValue? jointBasis jointCoefficients (targetBasis.get i).2 with
    | some value => value
    | none => false)

theorem rawBasisFunctionalTargetCode?_isSome_of_witness {n m : ℕ}
    (jointBasis targetBasis : List (PivotRow n))
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (targetSourceBits : Fin m → Bool)
    (sourceBasis : List (PivotRow n))
    (sourceCoefficients : Fin sourceBasis.length → Bool)
    (jointCoefficients : Fin jointBasis.length → Bool)
    (hagreement :
      rawBasisFunctionalAgreement? jointBasis sourceBasis sourceCoefficients jointCoefficients = true)
    (hside : rawBasisSideRestrictionCheck? jointBasis T targetSourceBits jointCoefficients = true) :
    (rawBasisFunctionalTargetCode? jointBasis targetBasis T targetSourceBits
      sourceBasis sourceCoefficients).isSome := by
  unfold rawBasisFunctionalTargetCode?
  simp only [Option.isSome_map]
  rw [List.find?_isSome]
  refine ⟨jointCoefficients, ?_, ?_⟩
  · rw [← List.mem_toFinset, rawBasisCoefficientCodes_toFinset]
    exact Finset.mem_univ _
  · simp [hagreement, hside]

theorem rawBasisFunctionalTargetCode?_some_apply {n m : ℕ}
    (jointBasis targetBasis : List (PivotRow n))
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (targetSourceBits : Fin m → Bool)
    (sourceBasis : List (PivotRow n))
    (sourceCoefficients : Fin sourceBasis.length → Bool)
    (jointCoefficients : Fin jointBasis.length → Bool)
    (targetCoefficients : Fin targetBasis.length → Bool)
    (i : Fin targetBasis.length) (targetValue : Bool)
    (hfind : (rawBasisCoefficientCodes jointBasis).find? (fun candidate =>
      rawBasisFunctionalAgreement? jointBasis sourceBasis sourceCoefficients candidate &&
        rawBasisSideRestrictionCheck? jointBasis T targetSourceBits candidate) =
      some jointCoefficients)
    (hscan : rawBasisFunctionalTargetCode? jointBasis targetBasis T targetSourceBits
      sourceBasis sourceCoefficients = some targetCoefficients)
    (hvalue : rawBasisFunctionalValue? jointBasis jointCoefficients
        (targetBasis.get i).2 = some targetValue) :
    targetCoefficients i = targetValue := by
  have hscan' := hscan
  unfold rawBasisFunctionalTargetCode? at hscan'
  simp only [hfind, Option.map_some, Option.some.injEq] at hscan'
  subst targetCoefficients
  change (match rawBasisFunctionalValue? jointBasis jointCoefficients (targetBasis.get i).2 with
    | some value => value
    | none => false) = targetValue
  unfold rawBasisFunctionalValue? at hvalue ⊢
  cases hcoordinates : rawBasisCoordinates? jointBasis (targetBasis.get i).2 with
  | none =>
      rw [hcoordinates] at hvalue
      simp at hvalue
  | some coordinates =>
      simp only [hcoordinates, Option.map_some, Option.some.injEq] at hvalue ⊢
      exact hvalue

theorem rawBasisFunctionalAgreement_restrict_eq {n : ℕ}
    (jointBasis sourceBasis : List (PivotRow n))
    (WJoint WSource : Submodule F2 (Fin n → F2))
    (hjointSpan : Submodule.span F2 (Set.range (basisVectorFunction jointBasis)) = WJoint)
    (hsourceSpan : Submodule.span F2 (Set.range (basisVectorFunction sourceBasis)) = WSource)
    (hjointBasis : ReducedBasis jointBasis) (hsourceBasis : ReducedBasis sourceBasis)
    (hSourceJoint : WSource ≤ WJoint)
    (jointCoefficients : Fin jointBasis.length → Bool)
    (sourceCoefficients : Fin sourceBasis.length → Bool)
    (hAgreement : rawBasisFunctionalAgreement? jointBasis sourceBasis sourceCoefficients
      jointCoefficients = true) :
    resLE hSourceJoint
        (rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
          (fun i => boolF2Equiv (jointCoefficients i))) =
      rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
        (fun i => boolF2Equiv (sourceCoefficients i)) := by
  classical
  have hcombination_of_rowSpan {target : BoolVector n}
      (hmem : toF2 target ∈ rowSpan (pivotVectors jointBasis)) :
      ∃ coordinates, rawBasisCombination jointBasis coordinates = target := by
    have hsome := rawBasisCoordinates?_some_of_mem_rowSpan jointBasis target hmem
    unfold rawBasisCoordinates? at hsome
    rw [List.isSome_head?] at hsome
    let coordinates := (rawBasisCombinationCandidates jointBasis target).head hsome
    refine ⟨coordinates, ?_⟩
    have hmem' := List.head_mem hsome
    have hcheck := (List.mem_filter.mp hmem').2
    exact (rawBasisCombinationCheck?_iff jointBasis coordinates target).1 hcheck
  have hsourceCoordinates : ∀ i : Fin sourceBasis.length, ∃ coordinates,
      rawBasisCombination jointBasis coordinates = (sourceBasis.get i).2 := by
    intro i
    apply hcombination_of_rowSpan
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction jointBasis, hjointSpan]
    apply hSourceJoint
    rw [← hsourceSpan]
    exact Submodule.subset_span ⟨i, basisVectorFunction_get sourceBasis i⟩
  have hvalues : ∀ i : Fin sourceBasis.length,
      rawBasisFunctionalValue? jointBasis jointCoefficients (sourceBasis.get i).2 =
        some (sourceCoefficients i) := by
    unfold rawBasisFunctionalAgreement? at hAgreement
    have hall := List.all_eq_true.mp hAgreement
    intro i
    have hrow := hall (sourceBasis.get i) (List.get_mem _ _)
    cases hj : rawBasisFunctionalValue? jointBasis jointCoefficients (sourceBasis.get i).2 with
    | none =>
        cases hs : rawBasisFunctionalValue? sourceBasis sourceCoefficients (sourceBasis.get i).2 with
        | none =>
            rw [hj, hs] at hrow
            simp at hrow
        | some sourceValue =>
            rw [hj, hs] at hrow
            simp at hrow
    | some jointValue =>
        cases hs : rawBasisFunctionalValue? sourceBasis sourceCoefficients (sourceBasis.get i).2 with
        | none =>
            rw [hj, hs] at hrow
            simp at hrow
        | some sourceValue =>
            have hjs : (jointValue == sourceValue) = true := by
              rw [hj, hs] at hrow
              exact hrow
            have hEq : jointValue = sourceValue := by
              cases jointValue <;> cases sourceValue <;> simp_all
            have hsourceValue := rawBasisFunctionalValue?_eq_some_of_basis_get sourceBasis
              hsourceBasis sourceCoefficients i
            have hsourceEq : sourceValue = sourceCoefficients i :=
              Option.some.inj (hs.symm.trans hsourceValue)
            rw [hEq, hsourceEq]
  apply LinearMap.ext
  intro x
  have hrestrict := rawBasisFunctional_restrict_eq_of_target_values jointBasis sourceBasis
    WJoint WSource hjointSpan hsourceSpan hjointBasis hsourceBasis hSourceJoint jointCoefficients
    sourceCoefficients hsourceCoordinates hvalues x
  simpa [resLE_apply] using hrestrict.symm

theorem rawLinearFunctional_eq_of_sup_restrictions {n : ℕ}
    (W H : Submodule F2 (Fin n → F2))
    (f g : ((W ⊔ H : Submodule F2 (Fin n → F2))) →ₗ[F2] F2)
    (hW : resLE (le_sup_left : W ≤ W ⊔ H) f =
      resLE (le_sup_left : W ≤ W ⊔ H) g)
    (hH : resLE (le_sup_right : H ≤ W ⊔ H) f =
      resLE (le_sup_right : H ≤ W ⊔ H) g) :
    f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨w, hw, h, hh, hsum⟩ := Submodule.mem_sup.mp z.property
  have hz : z =
      (⟨w, (le_sup_left : W ≤ W ⊔ H) hw⟩ :
          (W ⊔ H : Submodule F2 (Fin n → F2))) +
        (⟨h, (le_sup_right : H ≤ W ⊔ H) hh⟩ :
          (W ⊔ H : Submodule F2 (Fin n → F2))) := by
    apply Subtype.ext
    exact hsum.symm
  have hW' := congrArg (fun q : W →ₗ[F2] F2 => q ⟨w, hw⟩) hW
  have hH' := congrArg (fun q : H →ₗ[F2] F2 => q ⟨h, hh⟩) hH
  calc
    f z = f (⟨w, (le_sup_left : W ≤ W ⊔ H) hw⟩ :
        (W ⊔ H : Submodule F2 (Fin n → F2))) +
        f (⟨h, (le_sup_right : H ≤ W ⊔ H) hh⟩ :
          (W ⊔ H : Submodule F2 (Fin n → F2))) := by
      rw [hz, map_add]
    _ = g (⟨w, (le_sup_left : W ≤ W ⊔ H) hw⟩ :
        (W ⊔ H : Submodule F2 (Fin n → F2))) +
        g (⟨h, (le_sup_right : H ≤ W ⊔ H) hh⟩ :
          (W ⊔ H : Submodule F2 (Fin n → F2))) := by
      simpa [resLE_apply] using congrArg₂ (· + ·) hW' hH'
    _ = g z := by
      rw [hz, map_add]

theorem rawBlockSpanBasisRowsOfCard_row_mem {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits equationSourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k) (e : Fin m)
    (he : equationSourceBits e = true) :
    toF2 (T.vars e) ∈ rowSpan (pivotVectors
      (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits equationSourceBits)) := by
  change toF2 (T.vars e) ∈ rowSpan (pivotVectors (reduceRows
    (rawBlockSpanGeneratorRowsOfCard T sourceBits hsupport localBits equationSourceBits)))
  rw [rowSpan_reduceRows_eq]
  unfold rowSpan
  apply Submodule.subset_span
  refine ⟨T.vars e, ?_, rfl⟩
  unfold rawBlockSpanGeneratorRowsOfCard
  apply List.mem_append.mpr
  right
  apply List.mem_map.mpr
  refine ⟨e, ?_, rfl⟩
  exact List.mem_filter.mpr ⟨ExecutableSourceEncoding.Raw.finList_mem m e, he⟩

theorem rawBasisCombination_exists_of_rowSpan {n : ℕ}
    (basis : List (PivotRow n)) (target : BoolVector n)
    (hmem : toF2 target ∈ rowSpan (pivotVectors basis)) :
    ∃ coordinates, rawBasisCombination basis coordinates = target := by
  have hsome := rawBasisCoordinates?_some_of_mem_rowSpan basis target hmem
  unfold rawBasisCoordinates? at hsome
  rw [List.isSome_head?] at hsome
  let coordinates := (rawBasisCombinationCandidates basis target).head hsome
  refine ⟨coordinates, ?_⟩
  have hmem' := List.head_mem hsome
  have hcheck := (List.mem_filter.mp hmem').2
  exact (rawBasisCombinationCheck?_iff basis coordinates target).1 hcheck

/-- Locate a raw coefficient table in the canonical ordered side-color list. -/
def rawBlockSpanSideColorCodeIndex? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hcount : (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell)
    (code : Fin (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits).length → Bool) :
    Option (Fin (2 ^ ell)) := by
  let codes := rawBlockSpanSideColorCodes T sourceBits hsupport localBits
  exact if hmem : code ∈ codes then
    some ⟨codes.idxOf code, by
      have hlt := List.idxOf_lt_length_of_mem hmem
      rw [hcount] at hlt
      exact hlt⟩
  else none

theorem rawBlockSpanSideColorCodeAt_eq_of_index_some {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hcount :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell)
    (code : Fin (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits).length → Bool)
    (i : Fin (2 ^ ell))
    (hindex : rawBlockSpanSideColorCodeIndex? T sourceBits hsupport localBits hcount code = some i) :
    rawBlockSpanSideColorCodeAt T sourceBits hsupport localBits hcount i = code := by
  unfold rawBlockSpanSideColorCodeIndex? at hindex
  dsimp only at hindex
  split at hindex
  · next hmem =>
      simp only [Option.some.injEq] at hindex
      cases hindex
      unfold rawBlockSpanSideColorCodeAt
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
  · simp at hindex

/-- Locate a raw side color in the proof-free ordered scan. -/
def rawBlockSpanSideColorCodeIndexDirect? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (localBits : LocalSubspaceBitString k)
    (code : Fin (rawBlockSpanBasisRowsDirect T sourceBits localBits sourceBits).length → Bool) :
    Option (Fin (2 ^ ell)) :=
  rawBasisCodeIndexFin? (rawBlockSpanSideColorCodesDirect T sourceBits localBits) code

theorem rawBlockSpanSideColorCodeIndexDirect_eq_of_card {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hcount :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell)
    (code : Fin (rawBlockSpanBasisRowsDirect T sourceBits localBits sourceBits).length → Bool) :
    rawBlockSpanSideColorCodeIndexDirect? T sourceBits localBits code =
      rawBlockSpanSideColorCodeIndex? T sourceBits hsupport localBits hcount
        (cast (congrArg (fun basis : List (PivotRow n) =>
          Fin basis.length → Bool)
          (rawBlockSpanBasisRowsDirect_eq_of_card T sourceBits hsupport localBits sourceBits)) code) := by
  let hbasis := rawBlockSpanBasisRowsDirect_eq_of_card T sourceBits hsupport localBits sourceBits
  change rawBasisCodeIndexFin? (rawBlockSpanSideColorCodesDirect T sourceBits localBits) code =
    rawBlockSpanSideColorCodeIndex? T sourceBits hsupport localBits hcount
      (cast (congrArg (fun basis : List (PivotRow n) =>
        Fin basis.length → Bool) hbasis) code)
  cases hbasis
  rw [rawBlockSpanSideColorCodesDirect_eq_of_card T sourceBits hsupport localBits]
  exact rawBasisCodeIndexFin_eq_semantic _ hcount _

theorem globalBlockOneToOneScanColor_eq_joint_restriction
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    (hOne : blockOneToOne x.2 y.2) (i : Fin (2 ^ ell)) :
    (globalBlockOneToOneScanColor I hthin hOne i).1 =
      resLE (by
        change y.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1
        rw [(blockOneToOne_spans_eq hOne).1]
        exact le_sup_right)
        (globalBlockJointScan I hthin (x := x) (y := y) i).1 := by
  unfold globalBlockOneToOneScanColor
  unfold globalBlockJointScan
  dsimp
  apply generatorFunctionalExtensionTargetCoordinatesByGenerators_eval

theorem rawBlockSpanBasisRowsOfCard_span_eq_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool) (localBits : LocalSubspaceBitString k)
    (hheader : rawLegitimateHeader? T k sourceBits = true)
    (hvalid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k) :
    Submodule.span F2 (Set.range (basisVectorFunction
      (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits))) =
      (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits hheader hvalid).2.1 := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let hUraw : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard sourceBits).1 hheader
  let hU : bitsFinset sourceBits ∈ legitTuples I.inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hUraw
  let x := rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits
    hheader hvalid
  have hrowSpan := rawBlockSpanBasisRowsOfCard_span T hcard hthin hdegree
    sourceBits hUraw hsupport localBits sourceBits
  have hdecode : localSubspaceDecodeToAmbient I hU localBits = x.2.1 := by
    dsimp [x, rawCandidateVertexOfValid]
  dsimp [x, rawCandidateVertexOfValid]
  rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction]
  have hrowSpan' :
      rowSpan (pivotVectors
        (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)) =
        localSubspaceDecodeToAmbient I hU localBits ⊔
          I.inst.eqSpace (bitsFinset sourceBits) := by
    simpa [I, hU] using hrowSpan
  rw [hrowSpan', hdecode]
  have hside : I.inst.eqSpace (bitsFinset sourceBits) ≤ x.2.1 := by
    simpa [I, x, rawCandidateVertexOfValid, DKKMS.ThreeLin.sideCondition_H] using
      (blockVertex_side_le x.2)
  exact sup_eq_left.mpr hside

theorem rawBlockSpanBasisRowsOfCard_span_eq_valid_with_equations
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool) (localBits : LocalSubspaceBitString k)
    (hheader : rawLegitimateHeader? T k sourceBits = true)
    (hvalid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (equationSourceBits : Fin m → Bool) :
    Submodule.span F2 (Set.range (basisVectorFunction
      (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits equationSourceBits))) =
      (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits hheader hvalid).2.1 ⊔
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
          (bitsFinset equationSourceBits) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let hUraw : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard sourceBits).1 hheader
  let hU : bitsFinset sourceBits ∈ legitTuples I.inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hUraw
  let x := rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits
    hheader hvalid
  have hrowSpan := rawBlockSpanBasisRowsOfCard_span T hcard hthin hdegree
    sourceBits hUraw hsupport localBits equationSourceBits
  have hdecode : localSubspaceDecodeToAmbient I hU localBits = x.2.1 := by
    dsimp [x, rawCandidateVertexOfValid]
  dsimp [x, rawCandidateVertexOfValid]
  rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction]
  have hrowSpan' :
      rowSpan (pivotVectors
        (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits equationSourceBits)) =
        localSubspaceDecodeToAmbient I hU localBits ⊔
          I.inst.eqSpace (bitsFinset equationSourceBits) := by
    simpa [I, hU] using hrowSpan
  rw [hrowSpan', hdecode]

theorem rawTwoToTwoCommonSideColorBasis_span_eq_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k) :
    let x := rawCandidateVertexOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid
    Submodule.span F2 (Set.range (basisVectorFunction
      (rawBasisIntersectionBasis
        (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits)
        (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits)))) =
      aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U ⊓
        aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  let leftJointBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits
  let rightJointBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits
  let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
  have hxU : x.1.1 = bitsFinset leftSourceBits := by
    dsimp [x, rawCandidateVertexOfValid]
    rfl
  have hyU : y.1.1 = bitsFinset rightSourceBits := by
    dsimp [y, rawCandidateVertexOfValid]
    rfl
  have hleftJointSpan :
      Submodule.span F2 (Set.range (basisVectorFunction leftJointBasis)) =
        x.2.1 ⊔ I.inst.eqSpace (bitsFinset rightSourceBits) := by
    simpa [leftJointBasis, I] using
      (rawBlockSpanBasisRowsOfCard_span_eq_valid_with_equations T hcard hthin hdegree
        leftSourceBits leftBits hleftHeader hleftValid hleftSupport rightSourceBits)
  have hrightJointSpan :
      Submodule.span F2 (Set.range (basisVectorFunction rightJointBasis)) =
        y.2.1 ⊔ I.inst.eqSpace (bitsFinset leftSourceBits) := by
    simpa [rightJointBasis, I] using
      (rawBlockSpanBasisRowsOfCard_span_eq_valid_with_equations T hcard hthin hdegree
        rightSourceBits rightBits hrightHeader hrightValid hrightSupport leftSourceBits)
  let WCommon : Submodule F2 (Fin n → F2) :=
    (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
      (y.2.1 ⊔ I.inst.eqSpace x.1.1)
  have hleftJointRowSpan :
      rowSpan (pivotVectors leftJointBasis) =
        x.2.1 ⊔ I.inst.eqSpace y.1.1 := by
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
    rw [hyU]
    exact hleftJointSpan
  have hrightJointRowSpan :
      rowSpan (pivotVectors rightJointBasis) =
        y.2.1 ⊔ I.inst.eqSpace x.1.1 := by
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
    rw [hxU]
    exact hrightJointSpan
  have hcommonSpan : rowSpan (pivotVectors commonBasis) = WCommon := by
    dsimp [commonBasis, WCommon]
    rw [rawBasisIntersectionBasis_span, hleftJointRowSpan, hrightJointRowSpan]
    rfl
  have hspanRaw :
      Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = WCommon := by
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction commonBasis]
    exact hcommonSpan
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  let S := aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U
  have hCommonSpace : S = WCommon := by
    dsimp [S, WCommon, a, b]
    exact globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
  change Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = S
  exact hspanRaw.trans hCommonSpace.symm

theorem rawOneToOneRankTestOfCard_valid_blockOneToOne
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hOneRaw : rawOneToOneRankTestOfCard T leftSourceBits leftBits
      rightSourceBits rightBits = true) :
    blockOneToOne
      (rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
        hleftHeader hleftValid).2
      (rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
        hrightHeader hrightValid).2 := by
  apply (rawOneToOneRankTestOfCard_iff_blockOneToOne T hcard hthin hdegree
    leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
    (rawCandidateVertexOfValid_decode T hcard hthin hdegree leftSourceBits leftBits
      hleftHeader hleftValid)
    (rawCandidateVertexOfValid_decode T hcard hthin hdegree rightSourceBits rightBits
      hrightHeader hrightValid)).1
  exact hOneRaw

/-- Evaluate one raw 1-to-1 map entry by the joint-span coefficient scan. -/
def rawOneToOneColorIndex? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (leftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits leftSupport leftBits).length = 2 ^ ell)
    (rightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits rightSupport rightBits).length = 2 ^ ell)
    (i : Fin (2 ^ ell)) : Option (Fin (2 ^ ell)) := by
  let leftBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits leftSourceBits
  let rightBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits rightSourceBits
  let jointBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits rightSourceBits
  exact (rawBasisFunctionalTargetCode? jointBasis rightBasis T rightSourceBits leftBasis
      (rawBlockSpanSideColorCodeAt T leftSourceBits leftSupport leftBits leftCount i)).bind
    (rawBlockSpanSideColorCodeIndex? T rightSourceBits rightSupport rightBits rightCount)

/-- Evaluate a raw 1-to-1 map entry using only direct ordered basis and color scans. -/
def rawOneToOneColorIndexDirect? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (i : Fin (2 ^ ell)) : Option (Fin (2 ^ ell)) := by
  let leftBasis :=
    rawBlockSpanBasisRowsDirect T leftSourceBits leftBits leftSourceBits
  let rightBasis :=
    rawBlockSpanBasisRowsDirect T rightSourceBits rightBits rightSourceBits
  let jointBasis :=
    rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits
  exact match rawBlockSpanSideColorCodeAtDirect? T leftSourceBits leftBits i with
  | none => none
  | some sourceCoefficients =>
      (rawBasisFunctionalTargetCode? jointBasis rightBasis T rightSourceBits leftBasis
        sourceCoefficients).bind
        (rawBlockSpanSideColorCodeIndexDirect? T rightSourceBits rightBits)

theorem rawOneToOneColorIndexDirect_eq_of_card {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (leftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits leftSupport leftBits).length = 2 ^ ell)
    (rightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits rightSupport rightBits).length = 2 ^ ell)
    (i : Fin (2 ^ ell)) :
    rawOneToOneColorIndexDirect? T leftSourceBits rightSourceBits leftBits rightBits i =
      rawOneToOneColorIndex? T leftSourceBits rightSourceBits leftSupport rightSupport
        leftBits rightBits leftCount rightCount i := by
  let hleftBasis := rawBlockSpanBasisRowsDirect_eq_of_card T leftSourceBits leftSupport
    leftBits leftSourceBits
  let hrightBasis := rawBlockSpanBasisRowsDirect_eq_of_card T rightSourceBits rightSupport
    rightBits rightSourceBits
  let hjointBasis := rawBlockSpanBasisRowsDirect_eq_of_card T leftSourceBits leftSupport
    leftBits rightSourceBits
  change (let leftBasis := rawBlockSpanBasisRowsDirect T leftSourceBits leftBits leftSourceBits
    let rightBasis := rawBlockSpanBasisRowsDirect T rightSourceBits rightBits rightSourceBits
    let jointBasis := rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits
    match rawBlockSpanSideColorCodeAtDirect? T leftSourceBits leftBits i with
    | none => none
    | some sourceCoefficients =>
        (rawBasisFunctionalTargetCode? jointBasis rightBasis T rightSourceBits leftBasis
          sourceCoefficients).bind
          (rawBlockSpanSideColorCodeIndexDirect? T rightSourceBits rightBits)) =
      rawOneToOneColorIndex? T leftSourceBits rightSourceBits leftSupport rightSupport
        leftBits rightBits leftCount rightCount i
  cases hleftBasis
  cases hrightBasis
  cases hjointBasis
  simp only [rawBlockSpanSideColorCodeAtDirect_eq_of_card T leftSourceBits leftSupport
      leftBits leftCount i]
  simp only [rawBlockSpanSideColorCodeIndexDirect_eq_of_card T rightSourceBits rightSupport
      rightBits rightCount]
  rfl

/-- Assemble a direct raw 1-to-1 table from the complete fixed-width source-color scan. -/
def rawOneToOneColorIndexTableDirect? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k) :
    Option (Fin (2 ^ ell) → Fin (2 ^ ell)) := by
  let entries : Fin (2 ^ ell) → Option (Fin (2 ^ ell)) := fun i =>
    rawOneToOneColorIndexDirect? T leftSourceBits rightSourceBits leftBits rightBits i
  let indices := ExecutableSourceEncoding.Raw.finList (2 ^ ell)
  exact if hentries : indices.all (fun i => (entries i).isSome) = true then
    some (fun i => (entries i).getD 0)
  else none

theorem rawOneToOneColorIndex?_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hOneRaw : rawOneToOneRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits = true)
    (i : Fin (2 ^ ell)) :
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    let x := rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
      hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
      hrightHeader hrightValid
    let sourceBasis :=
      rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits leftSourceBits
    let targetBasis :=
      rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits rightSourceBits
    let jointBasis :=
      rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits
    let WSource : Submodule F2 (Fin n → F2) := x.2.1
    let WTarget : Submodule F2 (Fin n → F2) := y.2.1
    let hsourceSpan :
        Submodule.span F2 (Set.range (basisVectorFunction sourceBasis)) = WSource :=
      rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree leftSourceBits leftBits
        hleftHeader hleftValid hleftSupport
    let htargetSpan :
        Submodule.span F2 (Set.range (basisVectorFunction targetBasis)) = WTarget :=
      rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree rightSourceBits rightBits
        hrightHeader hrightValid hrightSupport
    let hsourceBasis : ReducedBasis sourceBasis := reducedBasis_reduceRows _
    let htargetBasis : ReducedBasis targetBasis := reducedBasis_reduceRows _
    let hOne : blockOneToOne x.2 y.2 :=
      rawOneToOneRankTestOfCard_valid_blockOneToOne T hcard hthin hdegree
        leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
        hrightHeader hrightValid hOneRaw
    let sourceCoefficients := rawBlockSpanSideColorCodeAt T leftSourceBits hleftSupport
      leftBits hleftCount i
    let targetScan := rawBasisFunctionalTargetCode? jointBasis targetBasis T rightSourceBits
      sourceBasis sourceCoefficients
    ∃ sourceIndex : Fin (2 ^ ell), ∃ targetCoefficients : Fin targetBasis.length → Bool,
      ∃ targetIndex : Fin (2 ^ ell), ∃ targetColor : GlobalBlockColor y,
        ((globalBlockColorEquivFin x).symm sourceIndex).1 =
            rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
              (fun j => boolF2Equiv (sourceCoefficients j)) ∧
        targetScan = some targetCoefficients ∧
        rawBlockSpanSideColorCodeIndex? T rightSourceBits hrightSupport rightBits hrightCount
            targetCoefficients = some targetIndex ∧
        rawOneToOneColorIndex? T leftSourceBits rightSourceBits hleftSupport hrightSupport
            leftBits rightBits hleftCount hrightCount i = some targetIndex ∧
        targetColor.1 =
          rawBasisFunctionalEquiv targetBasis WTarget htargetSpan htargetBasis
            (fun j => boolF2Equiv (targetCoefficients j)) ∧
        globalBlockColorEquivFin y targetColor =
          globalBlockOneToOneScanFunction I I.regular.thin hOne sourceIndex := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let hleftUraw : bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard leftSourceBits).1 hleftHeader
  let hrightUraw : bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard rightSourceBits).1 hrightHeader
  let hleftU : bitsFinset leftSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleftUraw
  let hrightU : bitsFinset rightSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hrightUraw
  let x := rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
    hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
    hrightHeader hrightValid
  have hyU : y.1.1 = bitsFinset rightSourceBits := by
    dsimp [y, rawCandidateVertexOfValid]
    rfl
  let hleftDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let hrightDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  have hOne : blockOneToOne x.2 y.2 := by
    apply (rawOneToOneRankTestOfCard_iff_blockOneToOne T hcard hthin hdegree
      leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
      (by simpa [x] using hleftDecode) (by simpa [y] using hrightDecode)).1
    exact hOneRaw
  let sourceBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits leftSourceBits
  let targetBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits rightSourceBits
  let jointBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits
  let WSource : Submodule F2 (Fin n → F2) := x.2.1
  let WTarget : Submodule F2 (Fin n → F2) := y.2.1
  let WJoint : Submodule F2 (Fin n → F2) := x.2.1 ⊔ I.inst.eqSpace y.1.1
  have hsourceSpan :
      Submodule.span F2 (Set.range (basisVectorFunction sourceBasis)) = WSource := by
    have hrowSpan := rawBlockSpanBasisRowsOfCard_span T hcard hthin hdegree
      leftSourceBits hleftUraw hleftSupport leftBits leftSourceBits
    have hdecode : localSubspaceDecodeToAmbient I hleftU leftBits = x.2.1 := by
      dsimp [x, rawCandidateVertexOfValid]
    have hside : I.inst.eqSpace (bitsFinset leftSourceBits) ≤ x.2.1 :=
      blockVertex_side_le x.2
    dsimp [sourceBasis, WSource]
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction]
    have hrowSpan' :
        rowSpan (pivotVectors
          (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits leftSourceBits)) =
        localSubspaceDecodeToAmbient I hleftU leftBits ⊔
          I.inst.eqSpace (bitsFinset leftSourceBits) := by
      simpa [I, hleftU] using hrowSpan
    rw [hrowSpan', hdecode]
    exact sup_eq_left.mpr hside
  have htargetSpan :
      Submodule.span F2 (Set.range (basisVectorFunction targetBasis)) = WTarget := by
    have hrowSpan := rawBlockSpanBasisRowsOfCard_span T hcard hthin hdegree
      rightSourceBits hrightUraw hrightSupport rightBits rightSourceBits
    have hdecode : localSubspaceDecodeToAmbient I hrightU rightBits = y.2.1 := by
      dsimp [y, rawCandidateVertexOfValid]
    have hside : I.inst.eqSpace (bitsFinset rightSourceBits) ≤ y.2.1 :=
      blockVertex_side_le y.2
    dsimp [targetBasis, WTarget]
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction]
    have hrowSpan' :
        rowSpan (pivotVectors
          (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits rightSourceBits)) =
        localSubspaceDecodeToAmbient I hrightU rightBits ⊔
          I.inst.eqSpace (bitsFinset rightSourceBits) := by
      simpa [I, hrightU] using hrowSpan
    rw [hrowSpan', hdecode]
    exact sup_eq_left.mpr hside
  have hjointSpan :
      Submodule.span F2 (Set.range (basisVectorFunction jointBasis)) = WJoint := by
    have hrowSpan := rawBlockSpanBasisRowsOfCard_span T hcard hthin hdegree
      leftSourceBits hleftUraw hleftSupport leftBits rightSourceBits
    have hdecode : localSubspaceDecodeToAmbient I hleftU leftBits = x.2.1 := by
      dsimp [x, rawCandidateVertexOfValid]
    dsimp [jointBasis, WJoint]
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction]
    have hrowSpan' :
        rowSpan (pivotVectors
          (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits)) =
        localSubspaceDecodeToAmbient I hleftU leftBits ⊔
          I.inst.eqSpace (bitsFinset rightSourceBits) := by
      simpa [I, hleftU] using hrowSpan
    rw [hrowSpan', hdecode]
    rfl
  have hsourceBasis : ReducedBasis sourceBasis := by
    exact reducedBasis_reduceRows _
  have htargetBasis : ReducedBasis targetBasis := by
    exact reducedBasis_reduceRows _
  have hjointBasis : ReducedBasis jointBasis := by
    exact reducedBasis_reduceRows _
  have hSourceJoint : WSource ≤ WJoint := le_sup_left
  have hTargetJoint : WTarget ≤ WJoint := by
    change y.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1
    rw [(blockOneToOne_spans_eq hOne).1]
    exact le_sup_right
  have hTargetSide : I.inst.eqSpace (bitsFinset rightSourceBits) ≤ WTarget :=
    blockVertex_side_le y.2
  have hEquationJoint : I.inst.eqSpace y.1.1 ≤ WJoint :=
    le_sup_right
  have hEqSpace :
      I.inst.eqSpace (bitsFinset rightSourceBits) = I.inst.eqSpace y.1.1 :=
    congrArg I.inst.eqSpace hyU.symm
  have hEquationJointBits : I.inst.eqSpace (bitsFinset rightSourceBits) ≤ WJoint := by
    rw [hEqSpace]
    exact hEquationJoint
  have hrowSpan_mem_of_basis
      (basisSourceBits equationSourceBits : Fin m → Bool)
      (hsupport : (rawLocalSupport T basisSourceBits).card = 3 * k)
      (localBits : LocalSubspaceBitString k) (e : Fin m)
      (he : equationSourceBits e = true) :
      toF2 (T.vars e) ∈ rowSpan (pivotVectors
        (rawBlockSpanBasisRowsOfCard T basisSourceBits hsupport localBits equationSourceBits)) := by
    change toF2 (T.vars e) ∈ rowSpan (pivotVectors (reduceRows
      (rawBlockSpanGeneratorRowsOfCard T basisSourceBits hsupport localBits equationSourceBits)))
    rw [rowSpan_reduceRows_eq]
    unfold rowSpan
    apply Submodule.subset_span
    refine ⟨T.vars e, ?_, rfl⟩
    unfold rawBlockSpanGeneratorRowsOfCard
    apply List.mem_append.mpr
    right
    apply List.mem_map.mpr
    refine ⟨e, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨ExecutableSourceEncoding.Raw.finList_mem m e, he⟩
  have hcombination_of_rowSpan {basis : List (PivotRow n)}
      (target : BoolVector n)
      (hmem : toF2 target ∈ rowSpan (pivotVectors basis)) :
      ∃ coordinates, rawBasisCombination basis coordinates = target := by
    have hsome := rawBasisCoordinates?_some_of_mem_rowSpan basis target hmem
    unfold rawBasisCoordinates? at hsome
    rw [List.isSome_head?] at hsome
    let coordinates := (rawBasisCombinationCandidates basis target).head hsome
    refine ⟨coordinates, ?_⟩
    have hmem' := List.head_mem hsome
    have hcheck := (List.mem_filter.mp hmem').2
    exact (rawBasisCombinationCheck?_iff basis coordinates target).1 hcheck
  have hrow_left : ∀ e : Fin m, leftSourceBits e = true →
      toF2 (T.vars e) ∈ WSource := by
    intro e he
    rw [← hsourceSpan, ← rowSpan_pivotVectors_eq_span_basisVectorFunction sourceBasis]
    exact hrowSpan_mem_of_basis leftSourceBits leftSourceBits hleftSupport leftBits e he
  have hrow_right : ∀ e : Fin m, rightSourceBits e = true →
      toF2 (T.vars e) ∈ WTarget := by
    intro e he
    rw [← htargetSpan, ← rowSpan_pivotVectors_eq_span_basisVectorFunction targetBasis]
    exact hrowSpan_mem_of_basis rightSourceBits rightSourceBits hrightSupport rightBits e he
  have hrow_joint_right : ∀ e : Fin m, rightSourceBits e = true →
      toF2 (T.vars e) ∈ WJoint := by
    intro e he
    apply hTargetJoint
    exact hrow_right e he
  have hcombination_left : ∀ e : Fin m, leftSourceBits e = true →
      ∃ coordinates, rawBasisCombination sourceBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    simpa [sourceBasis] using
      hrowSpan_mem_of_basis leftSourceBits leftSourceBits hleftSupport leftBits e he
  have hcombination_right : ∀ e : Fin m, rightSourceBits e = true →
      ∃ coordinates, rawBasisCombination targetBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    simpa [targetBasis] using
      hrowSpan_mem_of_basis rightSourceBits rightSourceBits hrightSupport rightBits e he
  have hcombination_joint_right : ∀ e : Fin m, rightSourceBits e = true →
      ∃ coordinates, rawBasisCombination jointBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    simpa [jointBasis] using
      hrowSpan_mem_of_basis leftSourceBits rightSourceBits hleftSupport leftBits e he
  have hvars : ∀ e : Fin m, T.vars e = fromF2 (I.inst.eqVec e) := by
    intro e
    simpa [I] using (rawEquationRow_eq_semantic T hcard hthin hdegree e)
  have hrhs : ∀ e : Fin m, boolF2Equiv (T.rhs e) = I.inst.rhs e := by
    intro e
    rfl
  have hsourceCheck_iff (coefficients : Fin sourceBasis.length → Bool) :
      rawBasisSideRestrictionCheck? sourceBasis T leftSourceBits coefficients = true ↔
        resLE (blockVertex_side_le x.2)
          (rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
            (fun j => boolF2Equiv (coefficients j))) =
          I.inst.eqFun (bitsFinset leftSourceBits) := by
    exact rawBasisSideRestrictionCheck?_iff_functional_side I sourceBasis WSource
      hsourceSpan hsourceBasis T leftSourceBits hleftU (blockVertex_side_le x.2)
      hvars hrhs hrow_left hcombination_left coefficients
  have htargetCheck_iff (coefficients : Fin targetBasis.length → Bool) :
      rawBasisSideRestrictionCheck? targetBasis T rightSourceBits coefficients = true ↔
        resLE hTargetSide
          (rawBasisFunctionalEquiv targetBasis WTarget htargetSpan htargetBasis
            (fun j => boolF2Equiv (coefficients j))) =
          I.inst.eqFun (bitsFinset rightSourceBits) := by
    exact rawBasisSideRestrictionCheck?_iff_functional_side I targetBasis WTarget
      htargetSpan htargetBasis T rightSourceBits hrightU hTargetSide hvars hrhs
      hrow_right hcombination_right coefficients
  have hjointCheck_iff (coefficients : Fin jointBasis.length → Bool) :
      rawBasisSideRestrictionCheck? jointBasis T rightSourceBits coefficients = true ↔
        resLE hEquationJointBits
          (rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
            (fun j => boolF2Equiv (coefficients j))) =
          I.inst.eqFun (bitsFinset rightSourceBits) := by
    exact rawBasisSideRestrictionCheck?_iff_functional_side I jointBasis WJoint
      hjointSpan hjointBasis T rightSourceBits hrightU hEquationJointBits hvars hrhs
      hrow_joint_right hcombination_joint_right coefficients
  let sourceCoefficients := rawBlockSpanSideColorCodeAt T leftSourceBits hleftSupport
    leftBits hleftCount i
  have hsourceCheck :
      rawBasisSideRestrictionCheck? sourceBasis T leftSourceBits sourceCoefficients = true := by
    have hmem := rawBlockSpanSideColorCodeAt_mem T leftSourceBits hleftSupport leftBits
      hleftCount i
    change sourceCoefficients ∈
      (rawBasisCoefficientCodes sourceBasis).filter
        (rawBasisSideRestrictionCheck? sourceBasis T leftSourceBits) at hmem
    exact (List.mem_filter.mp hmem).2
  have hsourceSide :
      resLE (blockVertex_side_le x.2)
          (rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
            (fun j => boolF2Equiv (sourceCoefficients j))) =
        I.inst.eqFun (bitsFinset leftSourceBits) :=
    (hsourceCheck_iff sourceCoefficients).1 hsourceCheck
  let sourceColor : GlobalBlockColor x :=
    ⟨rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
      (fun j => boolF2Equiv (sourceCoefficients j)), by
        have hxU : x.1.1 = bitsFinset leftSourceBits := by
          dsimp [x, rawCandidateVertexOfValid]
          rfl
        change resLE (blockVertex_side_le x.2)
          (rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
            (fun j => boolF2Equiv (sourceCoefficients j))) =
          (I.inst.sideCondition x.1.1).h
        have hsourceSide' :
            resLE (blockVertex_side_le x.2)
                (show LocalFun x.2.1 from
                  rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                    (fun j => boolF2Equiv (sourceCoefficients j))) =
              I.inst.eqFun (bitsFinset leftSourceBits) := by
          simpa [WSource] using hsourceSide
        have hEqFun : I.inst.eqFun x.1.1 = (I.inst.sideCondition x.1.1).h := rfl
        have hsourceSideX :
            resLE (blockVertex_side_le x.2)
                (show LocalFun x.2.1 from
                  rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                    (fun j => boolF2Equiv (sourceCoefficients j))) =
              I.inst.eqFun x.1.1 := by
          cases hxU
          exact hsourceSide'
        exact hsourceSideX.trans hEqFun⟩
  let sourceIndex : Fin (2 ^ ell) := globalBlockColorEquivFin x sourceColor
  let jointFunctional : WJoint →ₗ[F2] F2 :=
    (globalBlockJointScan I I.regular.thin (x := x) (y := y) sourceIndex).1
  have hjointSource :
      resLE hSourceJoint jointFunctional =
        rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j)) := by
    have hscan := (globalBlockJointScan I I.regular.thin (x := x) (y := y) sourceIndex).2.1
    have hSourceJoint' :
        hSourceJoint =
          (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1) :=
      Subsingleton.elim _ _
    rw [hSourceJoint']
    have hsourceColorValue :
        ((globalBlockColorEquivFin x).symm sourceIndex).1 =
            rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
              (fun j => boolF2Equiv (sourceCoefficients j)) := by
      simp only [sourceIndex, Equiv.symm_apply_apply]
      rfl
    change resLE (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1)
      (globalBlockJointScan I I.regular.thin (x := x) (y := y) sourceIndex).1 =
        rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j))
    convert hscan using 1
    constructor
    · intro h
      exact h.trans hsourceColorValue.symm
    · intro h
      exact h.trans hsourceColorValue
  have hjointTarget :
      resLE hEquationJoint jointFunctional = I.inst.eqFun y.1.1 := by
    have hscan := (globalBlockJointScan I I.regular.thin (x := x) (y := y) sourceIndex).2.2
    change resLE hEquationJoint
      (globalBlockJointScan I I.regular.thin (x := x) (y := y) sourceIndex).1 =
        I.inst.eqFun y.1.1
    exact hscan
  have hjointTargetBits :
      resLE hEquationJointBits jointFunctional = I.inst.eqFun (bitsFinset rightSourceBits) := by
    cases hyU
    exact hjointTarget
  obtain ⟨witnessCoefficients, hwitness⟩ :=
    exists_bool_coefficients_of_rawBasisFunctionalEquiv jointBasis WJoint hjointSpan
      hjointBasis jointFunctional
  have hwitnessAgreement :
      rawBasisFunctionalAgreement? jointBasis sourceBasis sourceCoefficients
        witnessCoefficients = true := by
    unfold rawBasisFunctionalAgreement?
    rw [List.all_eq_true]
    intro row hrow
    obtain ⟨i, hrowEq⟩ := (List.mem_iff_get.mp hrow)
    subst row
    obtain ⟨coordinates, hcoordinates⟩ := hcombination_of_rowSpan
      (basis := jointBasis) (sourceBasis.get i).2 (by
        rw [rowSpan_pivotVectors_eq_span_basisVectorFunction jointBasis, hjointSpan]
        apply hSourceJoint
        rw [← hsourceSpan]
        exact Submodule.subset_span ⟨i, basisVectorFunction_get sourceBasis i⟩)
    have hjointValue := rawBasisFunctionalValue?_eq_some_of_combination jointBasis
      hjointBasis (sourceBasis.get i).2 witnessCoefficients coordinates hcoordinates
    have hsourceValue := rawBasisFunctionalValue?_eq_some_of_basis_get sourceBasis
      hsourceBasis sourceCoefficients i
    have hjointEval := rawBasisFunctionalEquiv_apply_of_combination jointBasis WJoint
      hjointSpan hjointBasis witnessCoefficients coordinates (sourceBasis.get i).2 (by
        apply hSourceJoint
        rw [← hsourceSpan]
        exact Submodule.subset_span ⟨i, basisVectorFunction_get sourceBasis i⟩)
      hcoordinates
    have hsourceEval := rawBasisFunctionalEquiv_apply_basis_get sourceBasis WSource
      hsourceSpan hsourceBasis sourceCoefficients i
    have hjointAtSource :
        jointFunctional ⟨toF2 (sourceBasis.get i).2, hSourceJoint (by
          rw [← hsourceSpan]
          exact Submodule.subset_span ⟨i, basisVectorFunction_get sourceBasis i⟩)⟩ =
          boolF2Equiv (sourceCoefficients i) := by
      have hrestrict := congrArg
        (fun f : WSource →ₗ[F2] F2 => f ⟨toF2 (sourceBasis.get i).2, by
          rw [← hsourceSpan]
          exact Submodule.subset_span ⟨i, basisVectorFunction_get sourceBasis i⟩⟩)
        hjointSource
      simpa [resLE_apply] using hrestrict.trans hsourceEval
    have hdot : rawBasisDotProduct witnessCoefficients coordinates = sourceCoefficients i := by
      apply boolF2Equiv.injective
      calc
        boolF2Equiv (rawBasisDotProduct witnessCoefficients coordinates) =
            rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
              (fun j => boolF2Equiv (witnessCoefficients j))
              ⟨toF2 (sourceBasis.get i).2, by
                apply hSourceJoint
                rw [← hsourceSpan]
                exact Submodule.subset_span ⟨i, basisVectorFunction_get sourceBasis i⟩⟩ :=
          hjointEval.symm
        _ = jointFunctional ⟨toF2 (sourceBasis.get i).2, hSourceJoint (by
          rw [← hsourceSpan]
          exact Submodule.subset_span ⟨i, basisVectorFunction_get sourceBasis i⟩)⟩ := by
          rw [hwitness]
        _ = boolF2Equiv (sourceCoefficients i) := hjointAtSource
    rw [hjointValue, hsourceValue, hdot]
    simp
  have hwitnessSideCheck :
      rawBasisSideRestrictionCheck? jointBasis T rightSourceBits witnessCoefficients = true :=
    (hjointCheck_iff witnessCoefficients).2 (by
      rw [hwitness]
      exact hjointTargetBits)
  have hrawScanIsSome := rawBasisFunctionalTargetCode?_isSome_of_witness jointBasis targetBasis
    T rightSourceBits sourceBasis sourceCoefficients witnessCoefficients
    hwitnessAgreement hwitnessSideCheck
  rcases Option.isSome_iff_exists.mp (show
      (rawBasisFunctionalTargetCode? jointBasis targetBasis T rightSourceBits sourceBasis
        sourceCoefficients).isSome = true from hrawScanIsSome) with
    ⟨targetCoefficients, hscan⟩
  have hscan' := hscan
  unfold rawBasisFunctionalTargetCode? at hscan'
  rcases Option.map_eq_some_iff.mp hscan' with ⟨selectedCoefficients, hfind, _⟩
  have hselectedSideCheck :
      rawBasisSideRestrictionCheck? jointBasis T rightSourceBits selectedCoefficients = true := by
    have hfound := List.find?_some hfind
    rw [Bool.and_eq_true] at hfound
    exact hfound.2
  have hselectedAgreement :
      rawBasisFunctionalAgreement? jointBasis sourceBasis sourceCoefficients
        selectedCoefficients = true := by
    have hfound := List.find?_some hfind
    rw [Bool.and_eq_true] at hfound
    exact hfound.1
  have hselectedRestrict :
      resLE hSourceJoint
          (rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j)) :=
    rawBasisFunctionalAgreement_restrict_eq jointBasis sourceBasis WJoint WSource
      hjointSpan hsourceSpan hjointBasis hsourceBasis hSourceJoint selectedCoefficients
      sourceCoefficients hselectedAgreement
  have hselectedTarget :
      resLE hEquationJoint
          (rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        I.inst.eqFun y.1.1 := by
    have hcheck := (hjointCheck_iff selectedCoefficients).1 hselectedSideCheck
    cases hyU
    exact hcheck
  have hselectedFunctional :
      rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
          (fun j => boolF2Equiv (selectedCoefficients j)) = jointFunctional := by
    apply rawLinearFunctional_eq_of_sup_restrictions WSource (I.inst.eqSpace y.1.1)
    · change resLE hSourceJoint
          (rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        resLE hSourceJoint jointFunctional
      rw [hselectedRestrict, hjointSource]
    · change resLE hEquationJoint
          (rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        resLE hEquationJoint jointFunctional
      rw [hselectedTarget, hjointTarget]
  have htargetCoordinates : ∀ j : Fin targetBasis.length, ∃ coordinates,
      rawBasisCombination jointBasis coordinates = (targetBasis.get j).2 := by
    intro j
    apply hcombination_of_rowSpan
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction jointBasis, hjointSpan]
    apply hTargetJoint
    rw [← htargetSpan]
    exact Submodule.subset_span ⟨j, basisVectorFunction_get targetBasis j⟩
  have htargetValues : ∀ j : Fin targetBasis.length,
      rawBasisFunctionalValue? jointBasis selectedCoefficients (targetBasis.get j).2 =
        some (targetCoefficients j) := by
    intro j
    obtain ⟨coordinates, hcoordinates⟩ := htargetCoordinates j
    have hvalue := rawBasisFunctionalValue?_eq_some_of_combination jointBasis hjointBasis
      (targetBasis.get j).2 selectedCoefficients coordinates hcoordinates
    have happly := rawBasisFunctionalTargetCode?_some_apply jointBasis targetBasis T
      rightSourceBits sourceBasis sourceCoefficients selectedCoefficients targetCoefficients j
      (rawBasisDotProduct selectedCoefficients coordinates) hfind hscan hvalue
    rw [happly]
    exact hvalue
  have htargetRestriction (z : WTarget) :
      rawBasisFunctionalEquiv targetBasis WTarget htargetSpan htargetBasis
          (fun j => boolF2Equiv (targetCoefficients j)) z =
        rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
          (fun j => boolF2Equiv (selectedCoefficients j))
          ⟨z.1, hTargetJoint z.2⟩ := by
    exact rawBasisFunctional_restrict_eq_of_target_values jointBasis targetBasis WJoint WTarget
      hjointSpan htargetSpan hjointBasis htargetBasis hTargetJoint selectedCoefficients
      targetCoefficients htargetCoordinates htargetValues z
  have htargetSide :
      resLE hTargetSide
          (rawBasisFunctionalEquiv targetBasis WTarget htargetSpan htargetBasis
            (fun j => boolF2Equiv (targetCoefficients j))) =
        I.inst.eqFun (bitsFinset rightSourceBits) := by
    apply LinearMap.ext
    intro z
    have hrestrict := htargetRestriction ⟨z.1, hTargetSide z.2⟩
    have hcheck := (hjointCheck_iff selectedCoefficients).1 hselectedSideCheck
    have hjoint' := congrArg
      (fun f : I.inst.eqSpace (bitsFinset rightSourceBits) →ₗ[F2] F2 => f z) hcheck
    change
      (rawBasisFunctionalEquiv targetBasis WTarget htargetSpan htargetBasis
        (fun j => boolF2Equiv (targetCoefficients j)))
          ⟨z.1, hTargetSide z.2⟩ = I.inst.eqFun (bitsFinset rightSourceBits) z
    simpa [resLE_apply] using hrestrict.trans hjoint'
  have htargetCheck :
      rawBasisSideRestrictionCheck? targetBasis T rightSourceBits targetCoefficients = true :=
    (htargetCheck_iff targetCoefficients).2 htargetSide
  have htargetMem : targetCoefficients ∈
      rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits := by
    change targetCoefficients ∈
      (rawBasisCoefficientCodes targetBasis).filter
        (rawBasisSideRestrictionCheck? targetBasis T rightSourceBits)
    apply List.mem_filter.mpr
    constructor
    · rw [← List.mem_toFinset, rawBasisCoefficientCodes_toFinset]
      exact Finset.mem_univ _
    · exact htargetCheck
  have htargetIndex :
      (rawBlockSpanSideColorCodeIndex? T rightSourceBits hrightSupport rightBits hrightCount
        targetCoefficients).isSome := by
    unfold rawBlockSpanSideColorCodeIndex?
    simp [htargetMem]
  rcases Option.isSome_iff_exists.mp (show
      (rawBlockSpanSideColorCodeIndex? T rightSourceBits hrightSupport rightBits hrightCount
        targetCoefficients).isSome = true from htargetIndex) with
    ⟨targetIndex, htargetIndexSome⟩
  have hrawIndex :
      rawOneToOneColorIndex? T leftSourceBits rightSourceBits hleftSupport hrightSupport
        leftBits rightBits hleftCount hrightCount i = some targetIndex := by
    unfold rawOneToOneColorIndex?
    dsimp only
    rw [hscan]
    rw [Option.bind_some, htargetIndexSome]
  let targetFunctional : LocalFun y.2.1 :=
    rawBasisFunctionalEquiv targetBasis y.2.1
      (by simpa [WTarget] using htargetSpan) htargetBasis
      (fun j => boolF2Equiv (targetCoefficients j))
  let hspace : I.inst.eqSpace (bitsFinset rightSourceBits) =
      I.inst.eqSpace y.1.1 := congrArg I.inst.eqSpace hyU.symm
  have hTargetSide' : I.inst.eqSpace (bitsFinset rightSourceBits) ≤ y.2.1 := by
    simpa [WTarget] using hTargetSide
  have htargetSideValue :
      resLE hTargetSide' targetFunctional = I.inst.eqFun (bitsFinset rightSourceBits) := by
    simpa [targetFunctional, WTarget] using htargetSide
  have htransport :
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S) hspace)
          (resLE hTargetSide' targetFunctional) =
        resLE (blockVertex_side_le y.2) targetFunctional := by
    dsimp [hspace]
    cases hyU
    rfl
  have hEqFun :
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S) hspace)
          (I.inst.eqFun (bitsFinset rightSourceBits)) = I.inst.eqFun y.1.1 := by
    cases hyU
    rfl
  have htargetSideY :
      resLE (blockVertex_side_le y.2) targetFunctional = I.inst.eqFun y.1.1 := by
    have htargetSideCast :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S) hspace)
            (resLE hTargetSide' targetFunctional) =
          Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S) hspace)
            (I.inst.eqFun (bitsFinset rightSourceBits)) := by
      exact congrArg
        (fun q : LocalFun (I.inst.eqSpace (bitsFinset rightSourceBits)) =>
          Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S) hspace) q)
        htargetSideValue
    rw [← htransport, htargetSideCast, hEqFun]
  let targetColor : GlobalBlockColor y :=
    ⟨targetFunctional, by
      exact htargetSideY.trans rfl⟩
  have hsourceIndexColor :
      ((globalBlockColorEquivFin x).symm sourceIndex).1 =
        rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j)) := by
    simp [sourceIndex, sourceColor]
    rfl
  have htargetSemantic :
      targetFunctional =
        resLE hTargetJoint jointFunctional := by
    apply LinearMap.ext
    intro z
    have hrestrict := htargetRestriction z
    have hfunctionalAt := congrArg
      (fun f : WJoint →ₗ[F2] F2 => f ⟨z.1, hTargetJoint z.2⟩)
      hselectedFunctional
    change targetFunctional z = (resLE hTargetJoint jointFunctional) z
    calc
      targetFunctional z =
          (rawBasisFunctionalEquiv targetBasis WTarget htargetSpan htargetBasis
            (fun j => boolF2Equiv (targetCoefficients j))) z := by
        rfl
      _ =
          (rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
            (fun j => boolF2Equiv (selectedCoefficients j)))
            ⟨z.1, hTargetJoint z.2⟩ := hrestrict
      _ = jointFunctional ⟨z.1, hTargetJoint z.2⟩ := hfunctionalAt
      _ = (resLE hTargetJoint jointFunctional) z := by
        rfl
  have hscanColor := globalBlockOneToOneScanColor_eq_joint_restriction I I.regular.thin
    hOne sourceIndex
  have htargetColorMap :
      globalBlockColorEquivFin y targetColor =
        globalBlockOneToOneScanFunction I I.regular.thin hOne sourceIndex := by
    unfold globalBlockOneToOneScanFunction
    have hcolor : targetColor = globalBlockOneToOneScanColor I I.regular.thin hOne sourceIndex := by
      apply Subtype.ext
      exact htargetSemantic.trans hscanColor.symm
    exact congrArg (globalBlockColorEquivFin y) hcolor
  refine ⟨sourceIndex, targetCoefficients, targetIndex, targetColor, ?_, hscan,
    htargetIndexSome, hrawIndex, ?_, htargetColorMap⟩
  · exact hsourceIndexColor
  · change targetFunctional =
      rawBasisFunctionalEquiv targetBasis WTarget htargetSpan htargetBasis
        (fun j => boolF2Equiv (targetCoefficients j))
    rfl

theorem rawOneToOneColorIndex?_isSome_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hOneRaw : rawOneToOneRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits = true)
    (i : Fin (2 ^ ell)) :
    (rawOneToOneColorIndex? T leftSourceBits rightSourceBits hleftSupport hrightSupport
      leftBits rightBits hleftCount hrightCount i).isSome := by
  obtain ⟨sourceIndex, targetCoefficients, targetIndex, targetColor, hsourceIndex,
    hscan, htargetIndex, hrawIndex, htargetColor, htargetMap⟩ :=
    rawOneToOneColorIndex?_of_valid T hcard hthin hdegree leftSourceBits rightSourceBits
      leftBits rightBits hleftHeader hleftValid hrightHeader hrightValid hleftSupport
      hrightSupport hleftCount hrightCount hOneRaw i
  show (rawOneToOneColorIndex? T leftSourceBits rightSourceBits hleftSupport hrightSupport
      leftBits rightBits hleftCount hrightCount i).isSome = true
  exact Option.isSome_iff_exists.mpr ⟨targetIndex, hrawIndex⟩

/-- Assemble the raw 1-to-1 entries when every source color has a target index. -/
def rawOneToOneColorIndexTable? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (leftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits leftSupport leftBits).length = 2 ^ ell)
    (rightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits rightSupport rightBits).length = 2 ^ ell) :
    Option (Fin (2 ^ ell) → Fin (2 ^ ell)) := by
  let entries : Fin (2 ^ ell) → Option (Fin (2 ^ ell)) := fun i =>
    rawOneToOneColorIndex? T leftSourceBits rightSourceBits leftSupport rightSupport
      leftBits rightBits leftCount rightCount i
  let indices := ExecutableSourceEncoding.Raw.finList (2 ^ ell)
  exact if hentries : indices.all (fun i => (entries i).isSome) = true then
    some (fun i => (entries i).getD 0)
  else none

theorem rawOneToOneColorIndexTableDirect_eq_of_card {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (leftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits leftSupport leftBits).length = 2 ^ ell)
    (rightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits rightSupport rightBits).length = 2 ^ ell) :
    rawOneToOneColorIndexTableDirect? T leftSourceBits rightSourceBits leftBits rightBits =
      rawOneToOneColorIndexTable? T leftSourceBits rightSourceBits leftSupport rightSupport
        leftBits rightBits leftCount rightCount := by
  unfold rawOneToOneColorIndexTableDirect? rawOneToOneColorIndexTable?
  dsimp only
  simp only [rawOneToOneColorIndexDirect_eq_of_card T leftSourceBits rightSourceBits
    leftSupport rightSupport leftBits rightBits leftCount rightCount]

theorem rawOneToOneColorIndexTable?_isSome_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hOneRaw : rawOneToOneRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits = true) :
    (rawOneToOneColorIndexTable? T leftSourceBits rightSourceBits hleftSupport hrightSupport
      leftBits rightBits hleftCount hrightCount).isSome := by
  classical
  unfold rawOneToOneColorIndexTable?
  dsimp only
  have hentries :
      (ExecutableSourceEncoding.Raw.finList (2 ^ ell)).all
          (fun i =>
            (rawOneToOneColorIndex? T leftSourceBits rightSourceBits hleftSupport hrightSupport
              leftBits rightBits hleftCount hrightCount i).isSome) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    exact rawOneToOneColorIndex?_isSome_of_valid T hcard hthin hdegree
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport hleftCount hrightCount hOneRaw i
  rw [dite_eq_left hentries]
  simp

/-! ## Raw common-side colors on a 2-to-2 edge -/

/-- Check a coefficient table on the common intersection basis against the equation-side values
of both endpoints.  This is the raw finite counterpart of the paper's common side-color fiber. -/
def rawBasisCommonSideRestrictionCheck? {n m : ℕ}
    (basis : List (PivotRow n))
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (coefficients : Fin basis.length → Bool) : Bool :=
  rawBasisSideRestrictionCheck? basis T leftSourceBits coefficients &&
    rawBasisSideRestrictionCheck? basis T rightSourceBits coefficients

theorem rawBasisCommonSideRestrictionCheck?_iff_functional_sides
    {k : ℕ}
    (I : BundledThreeLin)
    (basis : List (PivotRow I.n))
    (W : Submodule F2 (Fin I.n → F2))
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction basis)) = W)
    (hbasis : ReducedBasis basis)
    (T : ExecutableSourceEncoding.Raw.SourceTable I.n I.m)
    (leftSourceBits rightSourceBits : Fin I.m → Bool)
    (hleftU : bitsFinset leftSourceBits ∈ legitTuples I.inst k)
    (hrightU : bitsFinset rightSourceBits ∈ legitTuples I.inst k)
    (hleftH : I.inst.eqSpace (bitsFinset leftSourceBits) ≤ W)
    (hrightH : I.inst.eqSpace (bitsFinset rightSourceBits) ≤ W)
    (hvars : ∀ e : Fin I.m, T.vars e = fromF2 (I.inst.eqVec e))
    (hrhs : ∀ e : Fin I.m, boolF2Equiv (T.rhs e) = I.inst.rhs e)
    (hleftRow : ∀ e : Fin I.m, leftSourceBits e = true →
      toF2 (T.vars e) ∈ W)
    (hrightRow : ∀ e : Fin I.m, rightSourceBits e = true →
      toF2 (T.vars e) ∈ W)
    (hleftCombination : ∀ e : Fin I.m, leftSourceBits e = true →
      ∃ coordinates, rawBasisCombination basis coordinates = T.vars e)
    (hrightCombination : ∀ e : Fin I.m, rightSourceBits e = true →
      ∃ coordinates, rawBasisCombination basis coordinates = T.vars e)
    (coefficients : Fin basis.length → Bool) :
    rawBasisCommonSideRestrictionCheck? basis T leftSourceBits rightSourceBits
        coefficients = true ↔
      (resLE hleftH
          (rawBasisFunctionalEquiv basis W hspan hbasis
            (fun i => boolF2Equiv (coefficients i))) =
          I.inst.eqFun (bitsFinset leftSourceBits)) ∧
      (resLE hrightH
          (rawBasisFunctionalEquiv basis W hspan hbasis
            (fun i => boolF2Equiv (coefficients i))) =
          I.inst.eqFun (bitsFinset rightSourceBits)) := by
  unfold rawBasisCommonSideRestrictionCheck?
  rw [Bool.and_eq_true]
  constructor
  · intro h
    constructor
    · exact (rawBasisSideRestrictionCheck?_iff_functional_side I basis W hspan hbasis
        T leftSourceBits hleftU hleftH hvars hrhs hleftRow hleftCombination coefficients).1 h.1
    · exact (rawBasisSideRestrictionCheck?_iff_functional_side I basis W hspan hbasis
        T rightSourceBits hrightU hrightH hvars hrhs hrightRow hrightCombination coefficients).1 h.2
  · rintro ⟨hleft, hright⟩
    constructor
    · exact (rawBasisSideRestrictionCheck?_iff_functional_side I basis W hspan hbasis
        T leftSourceBits hleftU hleftH hvars hrhs hleftRow hleftCombination coefficients).2 hleft
    · exact (rawBasisSideRestrictionCheck?_iff_functional_side I basis W hspan hbasis
        T rightSourceBits hrightU hrightH hvars hrhs hrightRow hrightCombination coefficients).2 hright

/-- Ordered raw coefficient tables whose common-intersection functional obeys
both endpoint equation-side laws. -/
def rawTwoToTwoCommonSideColorCodes {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k) :
    List (Fin (rawBasisIntersectionBasis
      (rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits rightSourceBits)
      (rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits leftSourceBits)).length →
      Bool) := by
  let leftJointBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits rightSourceBits
  let rightJointBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits leftSourceBits
  let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
  exact (rawBasisCoefficientCodes commonBasis).filter
    (rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits)

/-- The ordered common-side coefficient scan over the proof-free joint bases. -/
def rawTwoToTwoCommonSideColorCodesDirect {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k) :
    List (Fin (rawBasisIntersectionBasis
      (rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits)
      (rawBlockSpanBasisRowsDirect T rightSourceBits rightBits leftSourceBits)).length →
      Bool) := by
  let leftJointBasis :=
    rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits
  let rightJointBasis :=
    rawBlockSpanBasisRowsDirect T rightSourceBits rightBits leftSourceBits
  let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
  exact (rawBasisCoefficientCodes commonBasis).filter
    (rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits)

theorem rawTwoToTwoCommonSideColorCodesDirect_eq_of_card {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k) :
    rawTwoToTwoCommonSideColorCodesDirect T leftSourceBits rightSourceBits leftBits rightBits =
      rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits := by
  let hleftJointBasis := rawBlockSpanBasisRowsDirect_eq_of_card T leftSourceBits leftSupport
    leftBits rightSourceBits
  let hrightJointBasis := rawBlockSpanBasisRowsDirect_eq_of_card T rightSourceBits rightSupport
    rightBits leftSourceBits
  change
    (let leftJointBasis :=
        rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits
      let rightJointBasis :=
        rawBlockSpanBasisRowsDirect T rightSourceBits rightBits leftSourceBits
      let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
      (rawBasisCoefficientCodes commonBasis).filter
        (rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits)) =
      rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits
  cases hleftJointBasis
  cases hrightJointBasis
  rfl

theorem rawTwoToTwoCommonSideColorCodes_length_eq_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hTwoRaw : rawTwoToTwoRankTestOfCard T leftSourceBits leftBits
      rightSourceBits rightBits = true) :
    (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
      hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1) := by
  classical
  let I : BundledThreeLin :=
    { n := n
      m := m
      inst := ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard
      regular := ⟨hthin, hdegree⟩ }
  let hleftUraw : bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard leftSourceBits).1 hleftHeader
  let hrightUraw : bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard rightSourceBits).1 hrightHeader
  let hleftU : bitsFinset leftSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleftUraw
  let hrightU : bitsFinset rightSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hrightUraw
  let hleftUanon : bitsFinset leftSourceBits ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleftUraw
  let hrightUanon : bitsFinset rightSourceBits ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hrightUraw
  let x : GlobalBlockVertex I.inst ell k :=
    rawCandidateVertexOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid
  let y : GlobalBlockVertex I.inst ell k :=
    rawCandidateVertexOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid
  have hxU : x.1.1 = bitsFinset leftSourceBits := by
    dsimp [x, rawCandidateVertexOfValid]
    rfl
  have hyU : y.1.1 = bitsFinset rightSourceBits := by
    dsimp [y, rawCandidateVertexOfValid]
    rfl
  let hleftDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let hrightDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  have hTwo : blockTwoToTwo x.2 y.2 := by
    apply (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
      leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
      (by simpa [x] using hleftDecode) (by simpa [y] using hrightDecode)).1
    exact hTwoRaw
  let leftJointBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits
  let rightJointBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits
  let commonBasis :=
    rawBasisIntersectionBasis leftJointBasis rightJointBasis
  have hleftJointSpan :
      Submodule.span F2 (Set.range (basisVectorFunction leftJointBasis)) =
        x.2.1 ⊔ I.inst.eqSpace (bitsFinset rightSourceBits) := by
    have hrowSpan := rawBlockSpanBasisRowsOfCard_span T hcard hthin hdegree
      leftSourceBits hleftUraw hleftSupport leftBits rightSourceBits
    change rowSpan (pivotVectors
        (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits)) =
      localSubspaceDecodeToAmbient
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hleftUanon leftBits ⊔
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
          (bitsFinset rightSourceBits) at hrowSpan
    have hdecodeI : localSubspaceDecodeToAmbient I hleftU leftBits =
        localSubspaceDecodeToAmbient
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hleftUraw leftBits := by
      unfold localSubspaceDecodeToAmbient localSubspaceToAmbientLinearMap
      congr 1
    have hdecodeJ :
        localSubspaceDecodeToAmbient
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            hleftUraw leftBits = x.2.1 := by
      dsimp [x, rawCandidateVertexOfValid]
    have hdecode := hdecodeI.trans hdecodeJ
    dsimp [leftJointBasis]
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction]
    have hrowSpan' :
        rowSpan (pivotVectors
          (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits)) =
        localSubspaceDecodeToAmbient I hleftU leftBits ⊔
        I.inst.eqSpace (bitsFinset rightSourceBits) := by
        rw [hdecodeI]
        change rowSpan (pivotVectors
            (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits)) =
          localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hleftUanon leftBits ⊔
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              (bitsFinset rightSourceBits)
        exact hrowSpan
    rw [hrowSpan', hdecode]
  have hrightJointSpan :
      Submodule.span F2 (Set.range (basisVectorFunction rightJointBasis)) =
        y.2.1 ⊔ I.inst.eqSpace (bitsFinset leftSourceBits) := by
    have hrowSpan := rawBlockSpanBasisRowsOfCard_span T hcard hthin hdegree
      rightSourceBits hrightUraw hrightSupport rightBits leftSourceBits
    change rowSpan (pivotVectors
        (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits)) =
      localSubspaceDecodeToAmbient
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hrightUanon rightBits ⊔
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
          (bitsFinset leftSourceBits) at hrowSpan
    have hdecodeI : localSubspaceDecodeToAmbient I hrightU rightBits =
        localSubspaceDecodeToAmbient
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hrightUraw rightBits := by
      unfold localSubspaceDecodeToAmbient localSubspaceToAmbientLinearMap
      congr 1
    have hdecodeJ :
        localSubspaceDecodeToAmbient
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            hrightUraw rightBits = y.2.1 := by
      dsimp [y, rawCandidateVertexOfValid]
    have hdecode := hdecodeI.trans hdecodeJ
    dsimp [rightJointBasis]
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction]
    have hrowSpan' :
        rowSpan (pivotVectors
          (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits)) =
        localSubspaceDecodeToAmbient I hrightU rightBits ⊔
        I.inst.eqSpace (bitsFinset leftSourceBits) := by
        rw [hdecodeI]
        change rowSpan (pivotVectors
            (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits)) =
          localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hrightUanon rightBits ⊔
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              (bitsFinset leftSourceBits)
        exact hrowSpan
    rw [hrowSpan', hdecode]
  have hleftJointRowSpan :
      rowSpan (pivotVectors leftJointBasis) =
        x.2.1 ⊔ I.inst.eqSpace (bitsFinset rightSourceBits) := by
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
    exact hleftJointSpan
  have hrightJointRowSpan :
      rowSpan (pivotVectors rightJointBasis) =
        y.2.1 ⊔ I.inst.eqSpace (bitsFinset leftSourceBits) := by
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
    exact hrightJointSpan
  let WLeftJoint : Submodule F2 (Fin n → F2) :=
    x.2.1 ⊔ I.inst.eqSpace (bitsFinset rightSourceBits)
  let WRightJoint : Submodule F2 (Fin n → F2) :=
    y.2.1 ⊔ I.inst.eqSpace (bitsFinset leftSourceBits)
  let WCommon : Submodule F2 (Fin n → F2) := WLeftJoint ⊓ WRightJoint
  have hcommonSpan : rowSpan (pivotVectors commonBasis) = WCommon := by
    dsimp [commonBasis, WCommon, WLeftJoint, WRightJoint]
    rw [rawBasisIntersectionBasis_span, hleftJointRowSpan, hrightJointRowSpan]
  have hspan :
      Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = WCommon := by
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction commonBasis]
    exact hcommonSpan
  have hcommonBasis : ReducedBasis commonBasis := by
    exact rawBasisIntersectionBasis_reduced leftJointBasis rightJointBasis
  have hleftCommon :
      I.inst.eqSpace (bitsFinset leftSourceBits) ≤ WCommon := by
    dsimp [WCommon, WLeftJoint, WRightJoint]
    refine le_inf ?_ ?_
    · have hside : I.inst.eqSpace (bitsFinset leftSourceBits) ≤ x.2.1 :=
        blockVertex_side_le x.2
      exact le_trans hside le_sup_left
    · exact le_sup_right
  have hrightCommon :
      I.inst.eqSpace (bitsFinset rightSourceBits) ≤ WCommon := by
    dsimp [WCommon, WLeftJoint, WRightJoint]
    refine le_inf ?_ ?_
    · exact le_sup_right
    · have hside : I.inst.eqSpace (bitsFinset rightSourceBits) ≤ y.2.1 :=
        blockVertex_side_le y.2
      exact le_trans hside le_sup_left
  have hvars : ∀ e : Fin m, T.vars e = fromF2 (I.inst.eqVec e) := by
    intro e
    change T.vars e = fromF2
      ((ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard).eqVec e)
    exact rawEquationRow_eq_semantic T hcard hthin hdegree e
  have hraw : ∀ e : Fin m, toF2 (T.vars e) = I.inst.eqVec e := by
    intro e
    have h := congrArg toF2 (rawEquationRow_eq_semantic T hcard hthin hdegree e)
    exact h.trans (toF2_fromF2 _)
  have hrhs : ∀ e : Fin m, boolF2Equiv (T.rhs e) = I.inst.rhs e := by
    intro e
    rfl
  have hcombination_of_rowSpan {basis : List (PivotRow n)}
      (target : BoolVector n)
      (hmem : toF2 target ∈ rowSpan (pivotVectors basis)) :
      ∃ coordinates, rawBasisCombination basis coordinates = target := by
    have hsome := rawBasisCoordinates?_some_of_mem_rowSpan basis target hmem
    unfold rawBasisCoordinates? at hsome
    rw [List.isSome_head?] at hsome
    let coordinates := (rawBasisCombinationCandidates basis target).head hsome
    refine ⟨coordinates, ?_⟩
    have hmem' := List.head_mem hsome
    have hcheck := (List.mem_filter.mp hmem').2
    exact (rawBasisCombinationCheck?_iff basis coordinates target).1 hcheck
  have hrowCommon : ∀ (sourceBits : Fin m → Bool)
      (hside : I.inst.eqSpace (bitsFinset sourceBits) ≤ WCommon)
      (e : Fin m), sourceBits e = true → toF2 (T.vars e) ∈ WCommon := by
    intro sourceBits hside e he
    have heU : e ∈ bitsFinset sourceBits :=
      (mem_bitsFinset_iff sourceBits e).2 he
    have heEq : I.inst.eqVec e ∈ I.inst.eqSpace (bitsFinset sourceBits) :=
      I.inst.eqVec_mem_eqSpace heU
    have hraw_e := hraw e
    rw [hraw_e]
    exact hside heEq
  have hleftRow : ∀ e : Fin m, leftSourceBits e = true →
      toF2 (T.vars e) ∈ WCommon :=
    hrowCommon leftSourceBits hleftCommon
  have hrightRow : ∀ e : Fin m, rightSourceBits e = true →
      toF2 (T.vars e) ∈ WCommon :=
    hrowCommon rightSourceBits hrightCommon
  have hleftCombination : ∀ e : Fin m, leftSourceBits e = true →
      ∃ coordinates, rawBasisCombination commonBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    rw [hcommonSpan]
    exact hleftRow e he
  have hrightCombination : ∀ e : Fin m, rightSourceBits e = true →
      ∃ coordinates, rawBasisCombination commonBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    rw [hcommonSpan]
    exact hrightRow e he
  have hcheck_iff (coefficients : Fin commonBasis.length → Bool) :
      rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
          coefficients = true ↔
        (resLE hleftCommon
            (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
              (fun i => boolF2Equiv (coefficients i))) =
            I.inst.eqFun (bitsFinset leftSourceBits)) ∧
        (resLE hrightCommon
            (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
              (fun i => boolF2Equiv (coefficients i))) =
            I.inst.eqFun (bitsFinset rightSourceBits)) := by
    exact rawBasisCommonSideRestrictionCheck?_iff_functional_sides I commonBasis
      WCommon hspan hcommonBasis T leftSourceBits rightSourceBits hleftU hrightU
      hleftCommon hrightCommon hvars hrhs hleftRow hrightRow hleftCombination
      hrightCombination coefficients
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  let S : Submodule F2 (Fin n → F2) :=
    aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U
  have hUx : I.inst.eqSpace x.1.1 = I.inst.eqSpace (bitsFinset leftSourceBits) :=
    congrArg I.inst.eqSpace hxU
  have hUy : I.inst.eqSpace y.1.1 = I.inst.eqSpace (bitsFinset rightSourceBits) :=
    congrArg I.inst.eqSpace hyU
  have hCommonSpace : S = WCommon := by
    simpa [I, a, b, S, WCommon, WLeftJoint, WRightJoint, hUx, hUy] using
      (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y))
  let hAI : I.inst.eqSpace a.U ≤ S :=
    le_inf (le_trans le_sup_left le_sup_right)
      (le_trans le_sup_right le_sup_right)
  let hBI : I.inst.eqSpace b.U ≤ S :=
    le_inf (le_trans le_sup_right le_sup_right)
      (le_trans le_sup_left le_sup_right)
  have ha := globalBlockWitness_spec x
  have hb := globalBlockWitness_spec y
  let hA : I.inst.eqSpace a.U = I.inst.eqSpace (bitsFinset leftSourceBits) :=
    congrArg I.inst.eqSpace (ha.1.trans hxU)
  let hB : I.inst.eqSpace b.U = I.inst.eqSpace (bitsFinset rightSourceBits) :=
    congrArg I.inst.eqSpace (hb.1.trans hyU)
  have hEqFunTransport :
      ∀ {U U' : Finset (Fin m)} (h : U = U'),
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S)
              (congrArg (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard).eqSpace h))
            ((ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard).eqFun U) =
          (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard).eqFun U' := by
    intro U U' h
    cases h
    rfl
  have hEqFunA :
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hA)
          (I.inst.eqFun a.U) = I.inst.eqFun (bitsFinset leftSourceBits) := by
    simpa [I] using (hEqFunTransport (ha.1.trans hxU))
  have hEqFunB :
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hB)
          (I.inst.eqFun b.U) = I.inst.eqFun (bitsFinset rightSourceBits) := by
    simpa [I] using (hEqFunTransport (hb.1.trans hyU))
  let eSpace : S ≃ₗ[F2] WCommon := LinearEquiv.ofEq S WCommon hCommonSpace
  let eFunctional : (WCommon →ₗ[F2] F2) ≃ (S →ₗ[F2] F2) :=
    { toFun := fun f => f.comp eSpace.toLinearMap
      invFun := fun f => f.comp eSpace.symm.toLinearMap
      left_inv := by
        intro f
        apply LinearMap.ext
        intro z
        change f (eSpace (eSpace.symm z)) = f z
        rw [eSpace.apply_symm_apply]
      right_inv := by
        intro f
        apply LinearMap.ext
        intro z
        change f (eSpace.symm (eSpace z)) = f z
        rw [eSpace.symm_apply_apply] }
  have hcast_ofEq :
      ∀ {S W : Submodule F2 (Fin n → F2)} (h : S = W) (f : LocalFun W),
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S) h).symm f =
          f.comp (LinearEquiv.ofEq S W h).toLinearMap := by
    intro S W h f
    apply LinearMap.ext
    intro z
    cases h
    rfl
  have hleftTransport (f : WCommon →ₗ[F2] F2) :
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hA)
        (resLE hAI (eFunctional f)) = resLE hleftCommon f := by
    have hcast := hcast_ofEq hCommonSpace f
    have hcast' : eFunctional f =
        Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S)
            hCommonSpace).symm f := by
      simpa [eFunctional, eSpace] using hcast.symm
    calc
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hA)
          (resLE hAI (eFunctional f)) =
          Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hA)
            (resLE hAI
              (Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S)
                  hCommonSpace).symm f)) := by
        rw [hcast']
      _ = resLE hleftCommon f := resLE_equivCast_both hA hCommonSpace hAI hleftCommon f
  have hrightTransport (f : WCommon →ₗ[F2] F2) :
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hB)
        (resLE hBI (eFunctional f)) = resLE hrightCommon f := by
    have hcast := hcast_ofEq hCommonSpace f
    have hcast' : eFunctional f =
        Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S)
            hCommonSpace).symm f := by
      simpa [eFunctional, eSpace] using hcast.symm
    calc
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hB)
          (resLE hBI (eFunctional f)) =
          Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hB)
            (resLE hBI
              (Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S)
                  hCommonSpace).symm f)) := by
        rw [hcast']
      _ = resLE hrightCommon f := resLE_equivCast_both hB hCommonSpace hBI hrightCommon f
  have hsemanticFiberEquiv :
      {f : WCommon →ₗ[F2] F2 //
        resLE hleftCommon f = I.inst.eqFun (bitsFinset leftSourceBits) ∧
        resLE hrightCommon f = I.inst.eqFun (bitsFinset rightSourceBits)} ≃
      aVertexCommonSideColor a b := by
    refine
      { toFun := fun f => ?_
        invFun := fun u => ?_
        left_inv := ?_
        right_inv := ?_ }
    · refine ⟨eFunctional f.1, ?_⟩
      change resLE hAI (eFunctional f.1) = I.inst.eqFun a.U ∧
        resLE hBI (eFunctional f.1) = I.inst.eqFun b.U
      constructor
      · apply (Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hA)).injective
        calc
          Equiv.cast
              (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hA)
              (resLE hAI (eFunctional f.1)) =
            resLE hleftCommon f.1 := hleftTransport f.1
          _ = I.inst.eqFun (bitsFinset leftSourceBits) := f.2.1
          _ = Equiv.cast
              (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hA)
              (I.inst.eqFun a.U) := hEqFunA.symm
      · apply (Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hB)).injective
        calc
          Equiv.cast
              (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hB)
              (resLE hBI (eFunctional f.1)) =
            resLE hrightCommon f.1 := hrightTransport f.1
          _ = I.inst.eqFun (bitsFinset rightSourceBits) := f.2.2
          _ = Equiv.cast
              (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hB)
              (I.inst.eqFun b.U) := hEqFunB.symm
    · refine ⟨eFunctional.symm u.1, ?_⟩
      constructor
      · calc
          resLE hleftCommon (eFunctional.symm u.1) =
              Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hA)
                (resLE hAI (eFunctional (eFunctional.symm u.1))) :=
            (hleftTransport (eFunctional.symm u.1)).symm
          _ = Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hA)
                (resLE hAI u.1) := by
            have hInv : eFunctional (eFunctional.symm u.1) = u.1 :=
              eFunctional.apply_symm_apply u.1
            rw [hInv]
          _ = Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hA)
                (I.inst.eqFun a.U) := by
            congr 1
            have hsideA : (I.inst.sideCondition a.U).Respects hAI u.1 := u.2.1
            change resLE hAI u.1 = I.inst.eqFun a.U at hsideA
            exact hsideA
          _ = I.inst.eqFun (bitsFinset leftSourceBits) := hEqFunA
      · calc
          resLE hrightCommon (eFunctional.symm u.1) =
              Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hB)
                (resLE hBI (eFunctional (eFunctional.symm u.1))) :=
            (hrightTransport (eFunctional.symm u.1)).symm
          _ = Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hB)
                (resLE hBI u.1) := by
            have hInv : eFunctional (eFunctional.symm u.1) = u.1 :=
              eFunctional.apply_symm_apply u.1
            rw [hInv]
          _ = Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hB)
                (I.inst.eqFun b.U) := by
            congr 1
            have hsideB : (I.inst.sideCondition b.U).Respects hBI u.1 := u.2.2
            change resLE hBI u.1 = I.inst.eqFun b.U at hsideB
            exact hsideB
          _ = I.inst.eqFun (bitsFinset rightSourceBits) := hEqFunB
    · intro f
      apply Subtype.ext
      exact eFunctional.symm_apply_apply f.1
    · intro u
      apply Subtype.ext
      exact eFunctional.apply_symm_apply u.1
  let : Finite (aVertexCommonSideColor a b) :=
    Finite.of_injective (fun u => u.1) (by
      intro u v h
      exact Subtype.ext h)
  let : Fintype (aVertexCommonSideColor a b) := Fintype.ofFinite _
  have hsemanticCard : Fintype.card (aVertexCommonSideColor a b) = 2 ^ (ell - 1) := by
    calc
      Fintype.card (aVertexCommonSideColor a b) =
          Nat.card (aVertexCommonSideColor a b) := (Nat.card_eq_fintype_card).symm
      _ = 2 ^ (ell - 1) :=
        aVertexCommonSideColor_card I.regular.thin a b hell
          (globalBlockWitness_twoToTwo hTwo)
  have hlistNodup :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).Nodup := by
    change ((rawBasisCoefficientCodes commonBasis).filter
      (rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits)).Nodup
    exact (rawBasisCoefficientCodes_nodup commonBasis).filter _
  have hfilter :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).toFinset =
        (Finset.univ : Finset (Fin commonBasis.length → Bool)).filter
          (fun coefficients =>
            rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
              coefficients = true) := by
    change ((rawBasisCoefficientCodes commonBasis).filter
      (rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits)).toFinset = _
    ext coefficients
    have hmem : coefficients ∈ rawBasisCoefficientCodes commonBasis := by
      rw [← List.mem_toFinset, rawBasisCoefficientCodes_toFinset]
      exact Finset.mem_univ _
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    simp [hmem]
  have hboolFiberCard :
      Fintype.card {coefficients : Fin commonBasis.length → Bool //
        rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
            coefficients = true} =
        ((Finset.univ : Finset (Fin commonBasis.length → Bool)).filter
          (fun coefficients =>
            rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
              coefficients = true)).card := by
    apply Fintype.card_of_subtype
    intro coefficients
    simp
  let g : (Fin commonBasis.length → F2) ≃ (WCommon →ₗ[F2] F2) :=
    rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
  have hFiber :
      {coefficients : Fin commonBasis.length → Bool //
        rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
            coefficients = true} ≃
      {f : WCommon →ₗ[F2] F2 //
        resLE hleftCommon f = I.inst.eqFun (bitsFinset leftSourceBits) ∧
        resLE hrightCommon f = I.inst.eqFun (bitsFinset rightSourceBits)} := by
    refine
      { toFun := fun coefficients =>
          ⟨g (fun i => boolF2Equiv (coefficients.1 i)),
            (hcheck_iff coefficients.1).1 coefficients.2⟩
        invFun := fun f =>
          ⟨(fun i => boolF2Equiv.symm ((g.symm f.1) i)), ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · apply (hcheck_iff _).2
      change
        (resLE hleftCommon
            (g (fun i => boolF2Equiv
              (boolF2Equiv.symm ((g.symm f.1) i)))) =
            I.inst.eqFun (bitsFinset leftSourceBits)) ∧
          (resLE hrightCommon
            (g (fun i => boolF2Equiv
              (boolF2Equiv.symm ((g.symm f.1) i)))) =
            I.inst.eqFun (bitsFinset rightSourceBits))
      have hcoeff :
          (fun i => boolF2Equiv
            (boolF2Equiv.symm ((g.symm f.1) i))) = g.symm f.1 := by
        funext i
        exact boolF2Equiv.apply_symm_apply _
      rw [hcoeff]
      rw [g.apply_symm_apply]
      exact f.2
    · intro coefficients
      apply Subtype.ext
      funext i
      change boolF2Equiv.symm
          ((g.symm (g (fun j => boolF2Equiv (coefficients.1 j)))) i) =
        coefficients.1 i
      rw [g.symm_apply_apply]
      exact boolF2Equiv.symm_apply_apply _
    · intro f
      apply Subtype.ext
      change g (fun i => boolF2Equiv
        (boolF2Equiv.symm ((g.symm f.1) i))) = f.1
      have hcoeff :
          (fun i => boolF2Equiv
            (boolF2Equiv.symm ((g.symm f.1) i))) = g.symm f.1 := by
        funext i
        exact boolF2Equiv.apply_symm_apply _
      rw [hcoeff]
      exact g.apply_symm_apply _
  have hfiberCard :
      Fintype.card {f : WCommon →ₗ[F2] F2 //
        resLE hleftCommon f = I.inst.eqFun (bitsFinset leftSourceBits) ∧
        resLE hrightCommon f = I.inst.eqFun (bitsFinset rightSourceBits)} =
        2 ^ (ell - 1) := by
    calc
      Fintype.card {f : WCommon →ₗ[F2] F2 //
          resLE hleftCommon f = I.inst.eqFun (bitsFinset leftSourceBits) ∧
          resLE hrightCommon f = I.inst.eqFun (bitsFinset rightSourceBits)} =
          Nat.card {f : WCommon →ₗ[F2] F2 //
            resLE hleftCommon f = I.inst.eqFun (bitsFinset leftSourceBits) ∧
            resLE hrightCommon f = I.inst.eqFun (bitsFinset rightSourceBits)} := by
        symm
        exact Nat.card_eq_fintype_card
      _ = Nat.card (aVertexCommonSideColor a b) := Nat.card_congr hsemanticFiberEquiv
      _ = Fintype.card (aVertexCommonSideColor a b) := Nat.card_eq_fintype_card
      _ = 2 ^ (ell - 1) := hsemanticCard
  calc
    (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length =
        (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
          hleftSupport hrightSupport leftBits rightBits).toFinset.card := by
      symm
      exact List.toFinset_card_of_nodup hlistNodup
    _ = ((Finset.univ : Finset (Fin commonBasis.length → Bool)).filter
          (fun coefficients =>
            rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
              coefficients = true)).card := by
      rw [hfilter]
    _ = Fintype.card {coefficients : Fin commonBasis.length → Bool //
          rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
            coefficients = true} := hboolFiberCard.symm
    _ = Fintype.card {f : WCommon →ₗ[F2] F2 //
          resLE hleftCommon f = I.inst.eqFun (bitsFinset leftSourceBits) ∧
          resLE hrightCommon f = I.inst.eqFun (bitsFinset rightSourceBits)} :=
      Fintype.card_congr hFiber
    _ = 2 ^ (ell - 1) := hfiberCard

/-! ## Ordered raw common-side colors -/

/-- Identify the ordered raw common-side coefficient list with its fixed-width alphabet. -/
noncomputable def rawTwoToTwoCommonSideColorCodeEquiv
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hcount : (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1)) :
    Fin (2 ^ (ell - 1)) ≃
      {code : Fin (rawBasisIntersectionBasis
          (rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits rightSourceBits)
          (rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits leftSourceBits)).length →
          Bool //
        rawBasisCommonSideRestrictionCheck?
          (rawBasisIntersectionBasis
            (rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits rightSourceBits)
            (rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits leftSourceBits))
          T leftSourceBits rightSourceBits code = true} := by
  classical
  let basis := rawBasisIntersectionBasis
    (rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits rightSourceBits)
    (rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits leftSourceBits)
  let codes := rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
    leftSupport rightSupport leftBits rightBits
  have hnodup : codes.Nodup := by
    change ((rawBasisCoefficientCodes basis).filter
      (rawBasisCommonSideRestrictionCheck? basis T leftSourceBits rightSourceBits)).Nodup
    exact (rawBasisCoefficientCodes_nodup basis).filter _
  have hcheck_of_mem {code : Fin basis.length → Bool} (hmem : code ∈ codes) :
      rawBasisCommonSideRestrictionCheck? basis T leftSourceBits rightSourceBits code = true := by
    change code ∈
      (rawBasisCoefficientCodes basis).filter
        (rawBasisCommonSideRestrictionCheck? basis T leftSourceBits rightSourceBits) at hmem
    exact (List.mem_filter.mp hmem).2
  have hmemEquiv :
      {code : Fin basis.length → Bool // code ∈ codes} ≃
        {code : Fin basis.length → Bool //
          rawBasisCommonSideRestrictionCheck? basis T leftSourceBits rightSourceBits code = true} :=
    { toFun := fun code => ⟨code.1, hcheck_of_mem code.2⟩
      invFun := fun code =>
        ⟨code.1, by
          change code.1 ∈
            (rawBasisCoefficientCodes basis).filter
              (rawBasisCommonSideRestrictionCheck? basis T leftSourceBits rightSourceBits)
          apply List.mem_filter.mpr
          constructor
          · rw [← List.mem_toFinset, rawBasisCoefficientCodes_toFinset]
            exact Finset.mem_univ _
          · exact code.2⟩
      left_inv := by
        intro code
        rfl
      right_inv := by
        intro code
        rfl }
  have hcast : 2 ^ (ell - 1) = codes.length := hcount.symm
  exact (Equiv.cast (congrArg (fun q => Fin q) hcast)).trans
    ((hnodup.getEquiv codes).trans hmemEquiv)

/-- Transport the ordered raw common-side coefficient alphabet to the semantic
common-side color alphabet, retaining both equation-side restrictions. -/
noncomputable def rawTwoToTwoCommonSideColorEquivOfValid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (hTwoRaw : rawTwoToTwoRankTestOfCard T leftSourceBits leftBits
      rightSourceBits rightBits = true) :
    Fin (2 ^ (ell - 1)) ≃
      aVertexCommonSideColor
        (globalBlockWitness
          (rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
            hleftHeader hleftValid))
        (globalBlockWitness
          (rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
            hrightHeader hrightValid)) := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  let hleftU : bitsFinset leftSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact (rawLegitimateHeader?_iff T hcard leftSourceBits).1 hleftHeader
  let hrightU : bitsFinset rightSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact (rawLegitimateHeader?_iff T hcard rightSourceBits).1 hrightHeader
  let leftJointBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits
  let rightJointBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits
  let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
  let S := aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U
  have hspan :
      Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = S := by
    simpa [x, y, a, b, commonBasis, S] using
      (rawTwoToTwoCommonSideColorBasis_span_eq_valid T hcard hthin hdegree
        leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
        hrightHeader hrightValid hleftSupport hrightSupport)
  have hcommonBasis : ReducedBasis commonBasis := by
    exact rawBasisIntersectionBasis_reduced leftJointBasis rightJointBasis
  have hxU : x.1.1 = bitsFinset leftSourceBits := by
    dsimp [x, rawCandidateVertexOfValid]
    rfl
  have hyU : y.1.1 = bitsFinset rightSourceBits := by
    dsimp [y, rawCandidateVertexOfValid]
    rfl
  let hleftDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let hrightDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  have hTwo : blockTwoToTwo x.2 y.2 := by
    apply (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
      leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
      (by simpa [x] using hleftDecode) (by simpa [y] using hrightDecode)).1
    exact hTwoRaw
  let hAI : I.inst.eqSpace a.U ≤ S :=
    le_inf (le_trans le_sup_left le_sup_right)
      (le_trans le_sup_right le_sup_right)
  let hBI : I.inst.eqSpace b.U ≤ S :=
    le_inf (le_trans le_sup_right le_sup_right)
      (le_trans le_sup_left le_sup_right)
  have ha := globalBlockWitness_spec x
  have hb := globalBlockWitness_spec y
  let hA : I.inst.eqSpace a.U = I.inst.eqSpace (bitsFinset leftSourceBits) :=
    congrArg I.inst.eqSpace (ha.1.trans hxU)
  let hB : I.inst.eqSpace b.U = I.inst.eqSpace (bitsFinset rightSourceBits) :=
    congrArg I.inst.eqSpace (hb.1.trans hyU)
  have hEqFunTransport :
      ∀ {U U' : Finset (Fin m)} (h : U = U'),
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
              (congrArg I.inst.eqSpace h))
            (I.inst.eqFun U) = I.inst.eqFun U' := by
    intro U U' h
    cases h
    rfl
  have hEqFunA :
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hA)
        (I.inst.eqFun a.U) = I.inst.eqFun (bitsFinset leftSourceBits) := by
    change
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            (congrArg I.inst.eqSpace (ha.1.trans hxU)))
        (I.inst.eqFun (globalBlockWitness x).U) =
      I.inst.eqFun (bitsFinset leftSourceBits)
    exact hEqFunTransport (ha.1.trans hxU)
  have hEqFunB :
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hB)
        (I.inst.eqFun b.U) = I.inst.eqFun (bitsFinset rightSourceBits) := by
    change
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            (congrArg I.inst.eqSpace (hb.1.trans hyU)))
        (I.inst.eqFun (globalBlockWitness y).U) =
      I.inst.eqFun (bitsFinset rightSourceBits)
    exact hEqFunTransport (hb.1.trans hyU)
  let hleftCommon : I.inst.eqSpace (bitsFinset leftSourceBits) ≤ S := by
    rw [← hA]
    exact hAI
  let hrightCommon : I.inst.eqSpace (bitsFinset rightSourceBits) ≤ S := by
    rw [← hB]
    exact hBI
  have hvars : ∀ e : Fin m, T.vars e = fromF2 (I.inst.eqVec e) := by
    intro e
    change T.vars e = fromF2
      ((ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard).eqVec e)
    exact rawEquationRow_eq_semantic T hcard hthin hdegree e
  have hraw : ∀ e : Fin m, toF2 (T.vars e) = I.inst.eqVec e := by
    intro e
    have h := congrArg toF2 (rawEquationRow_eq_semantic T hcard hthin hdegree e)
    exact h.trans (toF2_fromF2 _)
  have hrhs : ∀ e : Fin m, boolF2Equiv (T.rhs e) = I.inst.rhs e := by
    intro e
    rfl
  have hrowCommon : ∀ (sourceBits : Fin m → Bool)
      (hside : I.inst.eqSpace (bitsFinset sourceBits) ≤ S)
      (e : Fin m), sourceBits e = true → toF2 (T.vars e) ∈ S := by
    intro sourceBits hside e he
    have heU : e ∈ bitsFinset sourceBits :=
      (mem_bitsFinset_iff sourceBits e).2 he
    have heEq : I.inst.eqVec e ∈ I.inst.eqSpace (bitsFinset sourceBits) :=
      I.inst.eqVec_mem_eqSpace heU
    rw [hraw e]
    exact hside heEq
  have hleftRow : ∀ e : Fin m, leftSourceBits e = true → toF2 (T.vars e) ∈ S :=
    hrowCommon leftSourceBits hleftCommon
  have hrightRow : ∀ e : Fin m, rightSourceBits e = true → toF2 (T.vars e) ∈ S :=
    hrowCommon rightSourceBits hrightCommon
  have hcommonRowSpan : rowSpan (pivotVectors commonBasis) = S := by
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
    exact hspan
  have hcombination_of_rowSpan {basis : List (PivotRow n)}
      (target : BoolVector n)
      (hmem : toF2 target ∈ rowSpan (pivotVectors basis)) :
      ∃ coordinates, rawBasisCombination basis coordinates = target := by
    exact rawBasisCombination_exists_of_rowSpan basis target hmem
  have hleftCombination : ∀ e : Fin m, leftSourceBits e = true →
      ∃ coordinates, rawBasisCombination commonBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    rw [hcommonRowSpan]
    exact hleftRow e he
  have hrightCombination : ∀ e : Fin m, rightSourceBits e = true →
      ∃ coordinates, rawBasisCombination commonBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    rw [hcommonRowSpan]
    exact hrightRow e he
  have hcheck_iff (coefficients : Fin commonBasis.length → Bool) :
      rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
          coefficients = true ↔
        (resLE hleftCommon
            (rawBasisFunctionalEquiv commonBasis S hspan hcommonBasis
              (fun j => boolF2Equiv (coefficients j))) =
            I.inst.eqFun (bitsFinset leftSourceBits)) ∧
        (resLE hrightCommon
            (rawBasisFunctionalEquiv commonBasis S hspan hcommonBasis
              (fun j => boolF2Equiv (coefficients j))) =
            I.inst.eqFun (bitsFinset rightSourceBits)) := by
    exact rawBasisCommonSideRestrictionCheck?_iff_functional_sides I commonBasis S
      hspan hcommonBasis T leftSourceBits rightSourceBits hleftU hrightU hleftCommon
      hrightCommon hvars hrhs hleftRow hrightRow hleftCombination hrightCombination
      coefficients
  have hleftTransport (f : S →ₗ[F2] F2) :
      Equiv.cast
          (congrArg (fun R : Submodule F2 (Fin I.n → F2) => LocalFun R) hA)
        (resLE hAI f) = resLE hleftCommon f := by
    exact KMS.OuterPoints.resLE_equivCast_both hA rfl hAI hleftCommon f
  have hrightTransport (f : S →ₗ[F2] F2) :
      Equiv.cast
          (congrArg (fun R : Submodule F2 (Fin I.n → F2) => LocalFun R) hB)
        (resLE hBI f) = resLE hrightCommon f := by
    exact KMS.OuterPoints.resLE_equivCast_both hB rfl hBI hrightCommon f
  let RawCode :=
    {code : Fin commonBasis.length → Bool //
      rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
        code = true}
  let codeToColor : RawCode → aVertexCommonSideColor a b := fun code => by
    let f : S →ₗ[F2] F2 := rawBasisFunctionalEquiv commonBasis S hspan hcommonBasis
      (fun j => boolF2Equiv (code.1 j))
    refine ⟨f, ?_⟩
    have hside := (hcheck_iff code.1).1 code.2
    have hleft : resLE hAI f = I.inst.eqFun a.U := by
      apply (Equiv.cast
          (congrArg (fun R : Submodule F2 (Fin I.n → F2) => LocalFun R) hA)).injective
      calc
        Equiv.cast
            (congrArg (fun R : Submodule F2 (Fin I.n → F2) => LocalFun R) hA)
            (resLE hAI f) = resLE hleftCommon f := hleftTransport f
        _ = I.inst.eqFun (bitsFinset leftSourceBits) := hside.1
        _ = Equiv.cast
            (congrArg (fun R : Submodule F2 (Fin I.n → F2) => LocalFun R) hA)
            (I.inst.eqFun a.U) := hEqFunA.symm
    have hright : resLE hBI f = I.inst.eqFun b.U := by
      apply (Equiv.cast
          (congrArg (fun R : Submodule F2 (Fin I.n → F2) => LocalFun R) hB)).injective
      calc
        Equiv.cast
            (congrArg (fun R : Submodule F2 (Fin I.n → F2) => LocalFun R) hB)
            (resLE hBI f) = resLE hrightCommon f := hrightTransport f
        _ = I.inst.eqFun (bitsFinset rightSourceBits) := hside.2
        _ = Equiv.cast
            (congrArg (fun R : Submodule F2 (Fin I.n → F2) => LocalFun R) hB)
            (I.inst.eqFun b.U) := hEqFunB.symm
    change resLE hAI f = I.inst.eqFun a.U ∧
      resLE hBI f = I.inst.eqFun b.U
    exact ⟨hleft, hright⟩
  have hcodeToColor_injective : Function.Injective codeToColor := by
    intro code₁ code₂ h
    apply Subtype.ext
    have hfun :
        rawBasisFunctionalEquiv commonBasis S hspan hcommonBasis
            (fun j => boolF2Equiv (code₁.1 j)) =
          rawBasisFunctionalEquiv commonBasis S hspan hcommonBasis
            (fun j => boolF2Equiv (code₂.1 j)) := by
      exact congrArg Subtype.val h
    have hcoeff := (rawBasisFunctionalEquiv commonBasis S hspan hcommonBasis).injective hfun
    funext j
    exact boolF2Equiv.injective (congrFun hcoeff j)
  let codeEquiv : Fin (2 ^ (ell - 1)) ≃ RawCode := by
    dsimp [RawCode]
    simpa [commonBasis] using
      (rawTwoToTwoCommonSideColorCodeEquiv T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits hcommonCount)
  letI : Finite (aVertexCommonSideColor a b) :=
    Finite.of_injective (fun u => u.1) (by
      intro u v h
      exact Subtype.ext h)
  letI : Fintype (aVertexCommonSideColor a b) := Fintype.ofFinite _
  have hcodeCard : Fintype.card RawCode = 2 ^ (ell - 1) := by
    calc
      Fintype.card RawCode = Fintype.card (Fin (2 ^ (ell - 1))) :=
        (Fintype.card_congr codeEquiv).symm
      _ = 2 ^ (ell - 1) := Fintype.card_fin _
  have hsemanticCard : Fintype.card (aVertexCommonSideColor a b) = 2 ^ (ell - 1) := by
    calc
      Fintype.card (aVertexCommonSideColor a b) =
          Nat.card (aVertexCommonSideColor a b) := (Nat.card_eq_fintype_card).symm
      _ = 2 ^ (ell - 1) :=
        aVertexCommonSideColor_card I.regular.thin a b hell
          (globalBlockWitness_twoToTwo hTwo)
  have hcodeToColor_bijective : Function.Bijective codeToColor :=
    (Fintype.bijective_iff_injective_and_card codeToColor).2
      ⟨hcodeToColor_injective, hcodeCard.trans hsemanticCard.symm⟩
  have hsemanticEquiv : RawCode ≃ aVertexCommonSideColor a b :=
    Equiv.ofBijective codeToColor hcodeToColor_bijective
  simpa [x, y, a, b] using codeEquiv.trans hsemanticEquiv

theorem rawTwoToTwoCommonSideColorEquivOfValid_apply_code
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (hTwoRaw : rawTwoToTwoRankTestOfCard T leftSourceBits leftBits
      rightSourceBits rightBits = true)
    (i : Fin (2 ^ (ell - 1))) :
    let x := rawCandidateVertexOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid
    let a := globalBlockWitness x
    let b := globalBlockWitness y
    let commonBasis := rawBasisIntersectionBasis
      (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits)
      (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits)
    let S := aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U
    let hspan : Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = S := by
      simpa [x, y, a, b, commonBasis, S] using
        (rawTwoToTwoCommonSideColorBasis_span_eq_valid T hcard hthin hdegree
          leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
          hrightHeader hrightValid hleftSupport hrightSupport)
    let hcommonBasis : ReducedBasis commonBasis :=
      rawBasisIntersectionBasis_reduced
        (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits)
        (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits)
    (rawTwoToTwoCommonSideColorEquivOfValid T hcard hthin hdegree hell
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid hrightHeader
      hrightValid hleftSupport hrightSupport hcommonCount hTwoRaw i).1 =
      rawBasisFunctionalEquiv commonBasis S hspan hcommonBasis
        (fun j => boolF2Equiv
          ((rawTwoToTwoCommonSideColorCodeEquiv T leftSourceBits rightSourceBits
            hleftSupport hrightSupport leftBits rightBits hcommonCount i).1 j)) := by
  classical
  unfold rawTwoToTwoCommonSideColorEquivOfValid
  dsimp only [Equiv.trans_apply]
  rfl

/-! ## Proof-free raw 2-to-2 common-side access -/

/-- Read a common-side coefficient table from the proof-free ordered scan. -/
def rawTwoToTwoCommonSideColorCodeAtDirect? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (i : Fin (2 ^ (ell - 1))) :
    Option (Fin (rawBasisIntersectionBasis
      (rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits)
      (rawBlockSpanBasisRowsDirect T rightSourceBits rightBits leftSourceBits)).length →
      Bool) :=
  let codes := rawTwoToTwoCommonSideColorCodesDirect T leftSourceBits rightSourceBits
    leftBits rightBits
  if hcount : codes.length = 2 ^ (ell - 1) then
    some (codes.get ⟨i.1, by rw [hcount]; exact i.2⟩)
  else none

/-- Locate a common-side coefficient table in the proof-free ordered scan. -/
def rawTwoToTwoCommonSideColorCodeIndexDirect? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (code : Fin (rawBasisIntersectionBasis
      (rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits)
      (rawBlockSpanBasisRowsDirect T rightSourceBits rightBits leftSourceBits)).length →
      Bool) :
    Option (Fin (2 ^ (ell - 1))) :=
  rawBasisCodeIndexFin?
    (rawTwoToTwoCommonSideColorCodesDirect T leftSourceBits rightSourceBits leftBits rightBits)
    code

/-! ## Raw 2-to-2 projection-entry scans -/

/-- Locate a common-side coefficient table in the ordered raw common-side list. -/
def rawTwoToTwoCommonSideColorCodeIndex? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hcount : (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (code : Fin (rawBasisIntersectionBasis
      (rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits rightSourceBits)
      (rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits leftSourceBits)).length →
      Bool) : Option (Fin (2 ^ (ell - 1))) := by
  let codes := rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
    leftSupport rightSupport leftBits rightBits
  exact if hmem : code ∈ codes then
    some ⟨codes.idxOf code, by
      have hlt := List.idxOf_lt_length_of_mem hmem
      rw [hcount] at hlt
      exact hlt⟩
  else none

/-- Read the `i`-th common-side coefficient table in the scan order, given that the scan has
length `2 ^ (ell - 1)`. -/
def rawTwoToTwoCommonSideColorCodeAt {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hcount : (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (i : Fin (2 ^ (ell - 1))) :
    Fin (rawBasisIntersectionBasis
      (rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits rightSourceBits)
      (rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits leftSourceBits)).length →
      Bool :=
  (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
    leftSupport rightSupport leftBits rightBits).get
    ⟨i.1, by rw [hcount]; exact i.2⟩

theorem list_get_idxOf_of_index_some {α : Type*} [DecidableEq α] {N : ℕ}
    (codes : List α) (hcount : codes.length = N) (code : α) (i : Fin N)
    (h : (if hmem : code ∈ codes then
        some (⟨codes.idxOf code, by
          have hlt := List.idxOf_lt_length_of_mem hmem
          rw [hcount] at hlt
          exact hlt⟩ : Fin N)
      else none) = some i) :
    codes.get ⟨i.1, by rw [hcount]; exact i.2⟩ = code := by
  split at h
  · next hmem =>
      simp only [Option.some.injEq] at h
      cases h
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
  · simp at h

theorem rawTwoToTwoCommonSideColorCodeAt_eq_of_index_some {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hcount : (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (code : Fin (rawBasisIntersectionBasis
      (rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits rightSourceBits)
      (rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits leftSourceBits)).length →
      Bool)
    (i : Fin (2 ^ (ell - 1)))
    (hindex : rawTwoToTwoCommonSideColorCodeIndex? T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits hcount code = some i) :
    rawTwoToTwoCommonSideColorCodeAt T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits hcount i = code := by
  unfold rawTwoToTwoCommonSideColorCodeIndex? at hindex
  dsimp only at hindex
  unfold rawTwoToTwoCommonSideColorCodeAt
  exact list_get_idxOf_of_index_some _ hcount code i hindex

theorem rawTwoToTwoCommonSideColorCodeEquiv_apply_codeAt
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hcount : (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (i : Fin (2 ^ (ell - 1))) :
    (rawTwoToTwoCommonSideColorCodeEquiv T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits hcount i).1 =
      rawTwoToTwoCommonSideColorCodeAt T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits hcount i := by
  unfold rawTwoToTwoCommonSideColorCodeEquiv
  dsimp only [Equiv.trans_apply]
  unfold List.Nodup.getEquiv
  dsimp
  have cast_val {a b : ℕ} (h : a = b) (i : Fin a) :
      (↑(cast (congrArg (fun q => Fin q) h) i) : Nat) = i.1 := by
    cases h
    rfl
  have hindices :
      cast (congrArg (fun q => Fin q) hcount.symm) i =
        (⟨i.1, by rw [hcount]; exact i.2⟩ :
          Fin (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
            leftSupport rightSupport leftBits rightBits).length) := by
    apply Fin.ext
    exact cast_val hcount.symm i
  rw [rawTwoToTwoCommonSideColorCodeAt, hindices]
  rfl

theorem rawTwoToTwoCommonSideColorCodeAtDirect_eq_of_card {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hcount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (i : Fin (2 ^ (ell - 1))) :
    rawTwoToTwoCommonSideColorCodeAtDirect? T leftSourceBits rightSourceBits leftBits rightBits i =
      some (cast (congrArg (fun basis : List (PivotRow n) =>
        Fin basis.length → Bool)
        (congrArg₂ rawBasisIntersectionBasis
          (rawBlockSpanBasisRowsDirect_eq_of_card T leftSourceBits leftSupport
            leftBits rightSourceBits)
          (rawBlockSpanBasisRowsDirect_eq_of_card T rightSourceBits rightSupport
            rightBits leftSourceBits)).symm)
        (rawTwoToTwoCommonSideColorCodeAt T leftSourceBits rightSourceBits
          leftSupport rightSupport leftBits rightBits hcount i)) := by
  have hc := rawTwoToTwoCommonSideColorCodesDirect_eq_of_card T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits
  have hlen : (rawTwoToTwoCommonSideColorCodesDirect T leftSourceBits rightSourceBits
      leftBits rightBits).length = 2 ^ (ell - 1) := by
    rw [hc]
    exact hcount
  unfold rawTwoToTwoCommonSideColorCodeAtDirect?
  dsimp only
  simp only [hlen, ↓reduceDIte]
  unfold rawTwoToTwoCommonSideColorCodeAt
  apply congrArg some
  apply eq_of_heq
  refine HEq.trans ?_ (cast_heq _ _).symm
  exact heq_of_eq (List.get_of_eq hc _)

theorem rawTwoToTwoCommonSideColorCodeIndexDirect_eq_of_card {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hcount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (code : Fin (rawBasisIntersectionBasis
      (rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits)
      (rawBlockSpanBasisRowsDirect T rightSourceBits rightBits leftSourceBits)).length →
      Bool) :
    rawTwoToTwoCommonSideColorCodeIndexDirect? T leftSourceBits rightSourceBits leftBits rightBits code =
      rawTwoToTwoCommonSideColorCodeIndex? T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits hcount
        (cast (congrArg (fun basis : List (PivotRow n) =>
          Fin basis.length → Bool)
          (congrArg₂ rawBasisIntersectionBasis
            (rawBlockSpanBasisRowsDirect_eq_of_card T leftSourceBits leftSupport
              leftBits rightSourceBits)
            (rawBlockSpanBasisRowsDirect_eq_of_card T rightSourceBits rightSupport
              rightBits leftSourceBits))) code) := by
  let hleftJointBasis := rawBlockSpanBasisRowsDirect_eq_of_card T leftSourceBits leftSupport
    leftBits rightSourceBits
  let hrightJointBasis := rawBlockSpanBasisRowsDirect_eq_of_card T rightSourceBits rightSupport
    rightBits leftSourceBits
  let hcommonBasis := congrArg₂ rawBasisIntersectionBasis hleftJointBasis hrightJointBasis
  change rawBasisCodeIndexFin?
      (rawTwoToTwoCommonSideColorCodesDirect T leftSourceBits rightSourceBits
        leftBits rightBits) code =
    rawTwoToTwoCommonSideColorCodeIndex? T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits hcount
      (cast (congrArg (fun basis : List (PivotRow n) =>
        Fin basis.length → Bool) hcommonBasis) code)
  cases hleftJointBasis
  cases hrightJointBasis
  rw [rawTwoToTwoCommonSideColorCodesDirect_eq_of_card T leftSourceBits rightSourceBits
    leftSupport rightSupport leftBits rightBits]
  exact rawBasisCodeIndexFin_eq_semantic _ hcount _

/-- Evaluate one raw left 2-to-2 projection entry on the common-side basis. -/
def rawTwoToTwoCommonSideColorIndexLeft? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (leftCount : (rawBlockSpanSideColorCodes T leftSourceBits leftSupport leftBits).length = 2 ^ ell)
    (commonCount : (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (i : Fin (2 ^ ell)) : Option (Fin (2 ^ (ell - 1))) := by
  let leftBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits leftSourceBits
  let rightJointBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits leftSourceBits
  let leftJointBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits rightSourceBits
  let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
  exact (rawBasisFunctionalTargetCode? leftJointBasis commonBasis T rightSourceBits leftBasis
      (rawBlockSpanSideColorCodeAt T leftSourceBits leftSupport leftBits leftCount i)).bind
    (rawTwoToTwoCommonSideColorCodeIndex? T leftSourceBits rightSourceBits leftSupport
      rightSupport leftBits rightBits commonCount)

/-- Evaluate one raw right 2-to-2 projection entry on the common-side basis. -/
def rawTwoToTwoCommonSideColorIndexRight? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (rightCount : (rawBlockSpanSideColorCodes T rightSourceBits rightSupport rightBits).length = 2 ^ ell)
    (commonCount : (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (i : Fin (2 ^ ell)) : Option (Fin (2 ^ (ell - 1))) := by
  let leftBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits leftSourceBits
  let rightBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits rightSourceBits
  let leftJointBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits leftSupport leftBits rightSourceBits
  let rightJointBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits rightSupport rightBits leftSourceBits
  let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
  exact (rawBasisFunctionalTargetCode? rightJointBasis commonBasis T leftSourceBits rightBasis
      (rawBlockSpanSideColorCodeAt T rightSourceBits rightSupport rightBits rightCount i)).bind
    (rawTwoToTwoCommonSideColorCodeIndex? T leftSourceBits rightSourceBits leftSupport
      rightSupport leftBits rightBits commonCount)

/-- Evaluate a raw left 2-to-2 projection entry on the proof-free common-side basis. -/
def rawTwoToTwoCommonSideColorIndexLeftDirect? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (i : Fin (2 ^ ell)) : Option (Fin (2 ^ (ell - 1))) := by
  let leftBasis :=
    rawBlockSpanBasisRowsDirect T leftSourceBits leftBits leftSourceBits
  let rightJointBasis :=
    rawBlockSpanBasisRowsDirect T rightSourceBits rightBits leftSourceBits
  let leftJointBasis :=
    rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits
  let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
  exact (rawBlockSpanSideColorCodeAtDirect? T leftSourceBits leftBits i).bind
    (fun sourceCoefficients =>
      (rawBasisFunctionalTargetCode? leftJointBasis commonBasis T rightSourceBits leftBasis
        sourceCoefficients).bind
        (rawTwoToTwoCommonSideColorCodeIndexDirect? T leftSourceBits rightSourceBits
          leftBits rightBits))

/-- Evaluate a raw right 2-to-2 projection entry on the proof-free common-side basis. -/
def rawTwoToTwoCommonSideColorIndexRightDirect? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (i : Fin (2 ^ ell)) : Option (Fin (2 ^ (ell - 1))) := by
  let leftBasis :=
    rawBlockSpanBasisRowsDirect T leftSourceBits leftBits leftSourceBits
  let rightBasis :=
    rawBlockSpanBasisRowsDirect T rightSourceBits rightBits rightSourceBits
  let leftJointBasis :=
    rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits
  let rightJointBasis :=
    rawBlockSpanBasisRowsDirect T rightSourceBits rightBits leftSourceBits
  let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
  exact (rawBlockSpanSideColorCodeAtDirect? T rightSourceBits rightBits i).bind
    (fun sourceCoefficients =>
      (rawBasisFunctionalTargetCode? rightJointBasis commonBasis T leftSourceBits rightBasis
        sourceCoefficients).bind
        (rawTwoToTwoCommonSideColorCodeIndexDirect? T leftSourceBits rightSourceBits
          leftBits rightBits))

theorem rawTwoToTwoCommonSideColorIndexLeftDirect_eq_of_card {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (leftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits leftSupport leftBits).length = 2 ^ ell)
    (commonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (i : Fin (2 ^ ell)) :
    rawTwoToTwoCommonSideColorIndexLeftDirect? T leftSourceBits rightSourceBits
      leftBits rightBits i =
      rawTwoToTwoCommonSideColorIndexLeft? T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits leftCount commonCount i := by
  let hleftBasis := rawBlockSpanBasisRowsDirect_eq_of_card T leftSourceBits leftSupport
    leftBits leftSourceBits
  let hrightJointBasis := rawBlockSpanBasisRowsDirect_eq_of_card T rightSourceBits rightSupport
    rightBits leftSourceBits
  let hleftJointBasis := rawBlockSpanBasisRowsDirect_eq_of_card T leftSourceBits leftSupport
    leftBits rightSourceBits
  change
    (let leftBasis :=
        rawBlockSpanBasisRowsDirect T leftSourceBits leftBits leftSourceBits
      let rightJointBasis :=
        rawBlockSpanBasisRowsDirect T rightSourceBits rightBits leftSourceBits
      let leftJointBasis :=
        rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits
      let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
      (rawBlockSpanSideColorCodeAtDirect? T leftSourceBits leftBits i).bind
        (fun sourceCoefficients =>
          (rawBasisFunctionalTargetCode? leftJointBasis commonBasis T rightSourceBits leftBasis
            sourceCoefficients).bind
            (rawTwoToTwoCommonSideColorCodeIndexDirect? T leftSourceBits rightSourceBits
              leftBits rightBits))) =
      rawTwoToTwoCommonSideColorIndexLeft? T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits leftCount commonCount i
  cases hleftBasis
  cases hrightJointBasis
  cases hleftJointBasis
  simp only [rawBlockSpanSideColorCodeAtDirect_eq_of_card T leftSourceBits leftSupport
      leftBits leftCount i]
  simp only [rawTwoToTwoCommonSideColorCodeIndexDirect_eq_of_card T leftSourceBits
      rightSourceBits leftSupport rightSupport leftBits rightBits commonCount]
  rfl

theorem rawTwoToTwoCommonSideColorIndexRightDirect_eq_of_card {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (rightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits rightSupport rightBits).length = 2 ^ ell)
    (commonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (i : Fin (2 ^ ell)) :
    rawTwoToTwoCommonSideColorIndexRightDirect? T leftSourceBits rightSourceBits
      leftBits rightBits i =
      rawTwoToTwoCommonSideColorIndexRight? T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits rightCount commonCount i := by
  let hleftBasis := rawBlockSpanBasisRowsDirect_eq_of_card T leftSourceBits leftSupport
    leftBits leftSourceBits
  let hrightBasis := rawBlockSpanBasisRowsDirect_eq_of_card T rightSourceBits rightSupport
    rightBits rightSourceBits
  let hleftJointBasis := rawBlockSpanBasisRowsDirect_eq_of_card T leftSourceBits leftSupport
    leftBits rightSourceBits
  let hrightJointBasis := rawBlockSpanBasisRowsDirect_eq_of_card T rightSourceBits rightSupport
    rightBits leftSourceBits
  change
    (let leftBasis :=
        rawBlockSpanBasisRowsDirect T leftSourceBits leftBits leftSourceBits
      let rightBasis :=
        rawBlockSpanBasisRowsDirect T rightSourceBits rightBits rightSourceBits
      let leftJointBasis :=
        rawBlockSpanBasisRowsDirect T leftSourceBits leftBits rightSourceBits
      let rightJointBasis :=
        rawBlockSpanBasisRowsDirect T rightSourceBits rightBits leftSourceBits
      let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
      (rawBlockSpanSideColorCodeAtDirect? T rightSourceBits rightBits i).bind
        (fun sourceCoefficients =>
          (rawBasisFunctionalTargetCode? rightJointBasis commonBasis T leftSourceBits rightBasis
            sourceCoefficients).bind
            (rawTwoToTwoCommonSideColorCodeIndexDirect? T leftSourceBits rightSourceBits
              leftBits rightBits))) =
      rawTwoToTwoCommonSideColorIndexRight? T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits rightCount commonCount i
  cases hleftBasis
  cases hrightBasis
  cases hleftJointBasis
  cases hrightJointBasis
  simp only [rawBlockSpanSideColorCodeAtDirect_eq_of_card T rightSourceBits rightSupport
      rightBits rightCount i]
  simp only [rawTwoToTwoCommonSideColorCodeIndexDirect_eq_of_card T leftSourceBits
      rightSourceBits leftSupport rightSupport leftBits rightBits commonCount]
  rfl

/-- Assemble the direct left 2-to-2 projection entries when every entry is present. -/
def rawTwoToTwoCommonSideColorIndexLeftTableDirect? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k) :
    Option (Fin (2 ^ ell) → Fin (2 ^ (ell - 1))) := by
  let entries : Fin (2 ^ ell) → Option (Fin (2 ^ (ell - 1))) := fun i =>
    rawTwoToTwoCommonSideColorIndexLeftDirect? T leftSourceBits rightSourceBits
      leftBits rightBits i
  let indices := ExecutableSourceEncoding.Raw.finList (2 ^ ell)
  exact if hentries : indices.all (fun i => (entries i).isSome) = true then
    some (fun i => (entries i).getD 0)
  else none

/-- Assemble the direct right 2-to-2 projection entries when every entry is present. -/
def rawTwoToTwoCommonSideColorIndexRightTableDirect? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k) :
    Option (Fin (2 ^ ell) → Fin (2 ^ (ell - 1))) := by
  let entries : Fin (2 ^ ell) → Option (Fin (2 ^ (ell - 1))) := fun i =>
    rawTwoToTwoCommonSideColorIndexRightDirect? T leftSourceBits rightSourceBits
      leftBits rightBits i
  let indices := ExecutableSourceEncoding.Raw.finList (2 ^ ell)
  exact if hentries : indices.all (fun i => (entries i).isSome) = true then
    some (fun i => (entries i).getD 0)
  else none

theorem rawTwoToTwoCommonSideColorIndexLeft?_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (i : Fin (2 ^ ell)) :
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    let x := rawCandidateVertexOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid
    let sourceBasis :=
      rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits leftSourceBits
    let leftJointBasis :=
      rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits
    let commonBasis := rawBasisIntersectionBasis leftJointBasis
      (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits)
    let WSource : Submodule F2 (Fin n → F2) := x.2.1
    let WJoint : Submodule F2 (Fin n → F2) := x.2.1 ⊔ I.inst.eqSpace y.1.1
    let WRightJoint : Submodule F2 (Fin n → F2) :=
      y.2.1 ⊔ I.inst.eqSpace x.1.1
    let WCommon : Submodule F2 (Fin n → F2) := WJoint ⊓ WRightJoint
    let hsourceSpan :
        Submodule.span F2 (Set.range (basisVectorFunction sourceBasis)) = WSource :=
      rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree leftSourceBits leftBits
        hleftHeader hleftValid hleftSupport
    let hsourceBasis : ReducedBasis sourceBasis := reducedBasis_reduceRows _
    let hspan :
        Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = WCommon := by
      have hspanSemantic :
          Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) =
            aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U ⊓
              aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U := by
        simpa [leftJointBasis, commonBasis] using
          (rawTwoToTwoCommonSideColorBasis_span_eq_valid T hcard hthin hdegree
            leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
            hrightHeader hrightValid hleftSupport hrightSupport)
      have hspace :
          aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U ⊓
              aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U = WCommon := by
        dsimp [WCommon, WJoint, WRightJoint]
        exact globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
      exact hspanSemantic.trans hspace
    let hcommonBasis : ReducedBasis commonBasis :=
      rawBasisIntersectionBasis_reduced leftJointBasis
        (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits)
    let hcommonSpace :
        aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U ⊓
            aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U = WCommon :=
      globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
    let sourceCoefficients := rawBlockSpanSideColorCodeAt T leftSourceBits hleftSupport
      leftBits hleftCount i
    let targetScan := rawBasisFunctionalTargetCode? leftJointBasis commonBasis T rightSourceBits
      sourceBasis sourceCoefficients
    ∃ sourceIndex : Fin (2 ^ ell), ∃ targetCoefficients : Fin commonBasis.length → Bool,
      ∃ targetIndex : Fin (2 ^ (ell - 1)),
        ∃ targetColor : aVertexCommonSideColor
          (globalBlockWitness x) (globalBlockWitness y),
        ((globalBlockColorEquivFin x).symm sourceIndex).1 =
            rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
              (fun j => boolF2Equiv (sourceCoefficients j)) ∧
        targetScan = some targetCoefficients ∧
        rawTwoToTwoCommonSideColorCodeIndex? T leftSourceBits rightSourceBits
            hleftSupport hrightSupport leftBits rightBits hcommonCount targetCoefficients =
          some targetIndex ∧
        rawTwoToTwoCommonSideColorIndexLeft? T leftSourceBits rightSourceBits
          hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount i =
          some targetIndex ∧
        targetColor.1 =
          Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S)
              hcommonSpace.symm)
            (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
              (fun j => boolF2Equiv (targetCoefficients j))) ∧
        targetColor =
          globalBlockTwoToTwoScanCommonColorLeft I I.regular.thin
            (x := x) (y := y) sourceIndex := by
  classical
  let I : BundledThreeLin :=
    { n := n
      m := m
      inst := ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard
      regular := ⟨hthin, hdegree⟩ }
  let hleftUraw : bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard leftSourceBits).1 hleftHeader
  let hrightUraw : bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard rightSourceBits).1 hrightHeader
  let hleftU : bitsFinset leftSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleftUraw
  let hrightU : bitsFinset rightSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hrightUraw
  let hleftUanon : bitsFinset leftSourceBits ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleftUraw
  let hrightUanon : bitsFinset rightSourceBits ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hrightUraw
  let x : GlobalBlockVertex I.inst ell k :=
    rawCandidateVertexOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid
  let y : GlobalBlockVertex I.inst ell k :=
    rawCandidateVertexOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid
  have hxU : x.1.1 = bitsFinset leftSourceBits := by
    dsimp [x, rawCandidateVertexOfValid]
    rfl
  have hyU : y.1.1 = bitsFinset rightSourceBits := by
    dsimp [y, rawCandidateVertexOfValid]
    rfl
  let sourceBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits leftSourceBits
  let leftJointBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits
  let rightJointBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits
  let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
  let WSource : Submodule F2 (Fin n → F2) := x.2.1
  let WJoint : Submodule F2 (Fin n → F2) := x.2.1 ⊔ I.inst.eqSpace y.1.1
  let WRightJoint : Submodule F2 (Fin n → F2) :=
    y.2.1 ⊔ I.inst.eqSpace x.1.1
  let WCommon : Submodule F2 (Fin n → F2) := WJoint ⊓ WRightJoint
  have hsourceSpan :
      Submodule.span F2 (Set.range (basisVectorFunction sourceBasis)) = WSource :=
    rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree leftSourceBits leftBits
      hleftHeader hleftValid hleftSupport
  have hleftJointSpanRaw :
      Submodule.span F2 (Set.range (basisVectorFunction leftJointBasis)) =
        x.2.1 ⊔ I.inst.eqSpace (bitsFinset rightSourceBits) :=
    rawBlockSpanBasisRowsOfCard_span_eq_valid_with_equations T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid hleftSupport rightSourceBits
  have hrightJointSpanRaw :
      Submodule.span F2 (Set.range (basisVectorFunction rightJointBasis)) =
        y.2.1 ⊔ I.inst.eqSpace (bitsFinset leftSourceBits) :=
    rawBlockSpanBasisRowsOfCard_span_eq_valid_with_equations T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid hrightSupport leftSourceBits
  have hleftJointSpan :
      Submodule.span F2 (Set.range (basisVectorFunction leftJointBasis)) = WJoint := by
    dsimp [WJoint]
    rw [hyU]
    exact hleftJointSpanRaw
  have hrightJointSpan :
      Submodule.span F2 (Set.range (basisVectorFunction rightJointBasis)) = WRightJoint := by
    dsimp [WRightJoint]
    rw [hxU]
    exact hrightJointSpanRaw
  have hleftJointRowSpan :
      rowSpan (pivotVectors leftJointBasis) = WJoint := by
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
    exact hleftJointSpan
  have hrightJointRowSpan :
      rowSpan (pivotVectors rightJointBasis) = WRightJoint := by
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
    exact hrightJointSpan
  have hcommonSpan : rowSpan (pivotVectors commonBasis) = WCommon := by
    dsimp [commonBasis, WCommon]
    rw [rawBasisIntersectionBasis_span, hleftJointRowSpan, hrightJointRowSpan]
  have hspan :
      Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = WCommon := by
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction commonBasis]
    exact hcommonSpan
  have hsourceBasis : ReducedBasis sourceBasis := by
    exact reducedBasis_reduceRows _
  have hleftJointBasis : ReducedBasis leftJointBasis := by
    exact reducedBasis_reduceRows _
  have hcommonBasis : ReducedBasis commonBasis := by
    exact rawBasisIntersectionBasis_reduced leftJointBasis rightJointBasis
  have hSourceJoint : WSource ≤ WJoint := le_sup_left
  have hCommonJoint : WCommon ≤ WJoint := inf_le_left
  have hEquationJoint : I.inst.eqSpace y.1.1 ≤ WJoint := le_sup_right
  have hEquationJointBits :
      I.inst.eqSpace (bitsFinset rightSourceBits) ≤ WJoint := by
    rw [← hyU]
    exact hEquationJoint
  have hleftSource : I.inst.eqSpace (bitsFinset leftSourceBits) ≤ WSource := by
    rw [← hxU]
    dsimp [WSource]
    simpa only [I.inst.sideCondition_H] using (blockVertex_side_le x.2)
  have hleftCommon :
      I.inst.eqSpace (bitsFinset leftSourceBits) ≤ WCommon := by
    dsimp [WCommon, WJoint, WRightJoint]
    refine le_inf ?_ ?_
    · rw [← hxU]
      have hside : I.inst.eqSpace x.1.1 ≤ x.2.1 := by
        simpa only [I.inst.sideCondition_H] using (blockVertex_side_le x.2)
      exact le_trans hside le_sup_left
    · exact le_sup_right
  have hrightCommon :
      I.inst.eqSpace (bitsFinset rightSourceBits) ≤ WCommon := by
    dsimp [WCommon, WJoint, WRightJoint]
    refine le_inf ?_ ?_
    · exact le_sup_right
    · rw [← hyU]
      have hside : I.inst.eqSpace y.1.1 ≤ y.2.1 := by
        simpa only [I.inst.sideCondition_H] using (blockVertex_side_le y.2)
      exact le_trans hside le_sup_left
  have hvars : ∀ e : Fin m, T.vars e = fromF2 (I.inst.eqVec e) := by
    intro e
    change T.vars e = fromF2
      ((ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard).eqVec e)
    exact rawEquationRow_eq_semantic T hcard hthin hdegree e
  have hraw : ∀ e : Fin m, toF2 (T.vars e) = I.inst.eqVec e := by
    intro e
    have h := congrArg toF2 (rawEquationRow_eq_semantic T hcard hthin hdegree e)
    exact h.trans (toF2_fromF2 _)
  have hrhs : ∀ e : Fin m, boolF2Equiv (T.rhs e) = I.inst.rhs e := by
    intro e
    rfl
  have hrowSpan_mem_of_basis := rawBlockSpanBasisRowsOfCard_row_mem (k := k) T
  have hcombination_of_rowSpan := rawBasisCombination_exists_of_rowSpan (n := n)
  have hrow_source : ∀ e : Fin m, leftSourceBits e = true →
      toF2 (T.vars e) ∈ WSource := by
    intro e he
    rw [← hsourceSpan, ← rowSpan_pivotVectors_eq_span_basisVectorFunction sourceBasis]
    exact hrowSpan_mem_of_basis leftSourceBits leftSourceBits hleftSupport leftBits e he
  have hrow_joint_right : ∀ e : Fin m, rightSourceBits e = true →
      toF2 (T.vars e) ∈ WJoint := by
    intro e he
    rw [← hleftJointSpan, ← rowSpan_pivotVectors_eq_span_basisVectorFunction leftJointBasis]
    exact hrowSpan_mem_of_basis leftSourceBits rightSourceBits hleftSupport leftBits e he
  have hrowCommon : ∀ (sourceBits : Fin m → Bool)
      (hside : I.inst.eqSpace (bitsFinset sourceBits) ≤ WCommon)
      (e : Fin m), sourceBits e = true → toF2 (T.vars e) ∈ WCommon := by
    intro sourceBits hside e he
    have heU : e ∈ bitsFinset sourceBits := (mem_bitsFinset_iff sourceBits e).2 he
    have heEq : I.inst.eqVec e ∈ I.inst.eqSpace (bitsFinset sourceBits) :=
      I.inst.eqVec_mem_eqSpace heU
    rw [hraw e]
    exact hside heEq
  have hleftRow : ∀ e : Fin m, leftSourceBits e = true →
      toF2 (T.vars e) ∈ WCommon := hrowCommon leftSourceBits hleftCommon
  have hrightRow : ∀ e : Fin m, rightSourceBits e = true →
      toF2 (T.vars e) ∈ WCommon := hrowCommon rightSourceBits hrightCommon
  have hcombination_source : ∀ e : Fin m, leftSourceBits e = true →
      ∃ coordinates, rawBasisCombination sourceBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    simpa [sourceBasis] using
      hrowSpan_mem_of_basis leftSourceBits leftSourceBits hleftSupport leftBits e he
  have hcombination_joint_right : ∀ e : Fin m, rightSourceBits e = true →
      ∃ coordinates, rawBasisCombination leftJointBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    simpa [leftJointBasis] using
      hrowSpan_mem_of_basis leftSourceBits rightSourceBits hleftSupport leftBits e he
  have hleftCombination : ∀ e : Fin m, leftSourceBits e = true →
      ∃ coordinates, rawBasisCombination commonBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    rw [hcommonSpan]
    exact hleftRow e he
  have hrightCombination : ∀ e : Fin m, rightSourceBits e = true →
      ∃ coordinates, rawBasisCombination commonBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    rw [hcommonSpan]
    exact hrightRow e he
  have hsourceCheck_iff (coefficients : Fin sourceBasis.length → Bool) :
      rawBasisSideRestrictionCheck? sourceBasis T leftSourceBits coefficients = true ↔
        resLE hleftSource
          (rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
            (fun j => boolF2Equiv (coefficients j))) =
          I.inst.eqFun (bitsFinset leftSourceBits) := by
    exact rawBasisSideRestrictionCheck?_iff_functional_side I sourceBasis WSource
      hsourceSpan hsourceBasis T leftSourceBits hleftU hleftSource hvars hrhs
      hrow_source hcombination_source coefficients
  have hjointCheck_iff (coefficients : Fin leftJointBasis.length → Bool) :
      rawBasisSideRestrictionCheck? leftJointBasis T rightSourceBits coefficients = true ↔
        resLE hEquationJointBits
          (rawBasisFunctionalEquiv leftJointBasis WJoint hleftJointSpan hleftJointBasis
            (fun j => boolF2Equiv (coefficients j))) =
          I.inst.eqFun (bitsFinset rightSourceBits) := by
    exact rawBasisSideRestrictionCheck?_iff_functional_side I leftJointBasis WJoint
      hleftJointSpan hleftJointBasis T rightSourceBits hrightU hEquationJointBits hvars hrhs
      hrow_joint_right hcombination_joint_right coefficients
  have hcommonCheck_iff (coefficients : Fin commonBasis.length → Bool) :
      rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
          coefficients = true ↔
        (resLE hleftCommon
            (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
              (fun j => boolF2Equiv (coefficients j))) =
            I.inst.eqFun (bitsFinset leftSourceBits)) ∧
        (resLE hrightCommon
            (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
              (fun j => boolF2Equiv (coefficients j))) =
            I.inst.eqFun (bitsFinset rightSourceBits)) := by
    exact rawBasisCommonSideRestrictionCheck?_iff_functional_sides I commonBasis WCommon
      hspan hcommonBasis T leftSourceBits rightSourceBits hleftU hrightU hleftCommon
      hrightCommon hvars hrhs hleftRow hrightRow hleftCombination hrightCombination coefficients
  let sourceCoefficients := rawBlockSpanSideColorCodeAt T leftSourceBits hleftSupport
    leftBits hleftCount i
  have hsourceCheck :
      rawBasisSideRestrictionCheck? sourceBasis T leftSourceBits sourceCoefficients = true := by
    have hmem := rawBlockSpanSideColorCodeAt_mem T leftSourceBits hleftSupport leftBits
      hleftCount i
    change sourceCoefficients ∈
      (rawBasisCoefficientCodes sourceBasis).filter
        (rawBasisSideRestrictionCheck? sourceBasis T leftSourceBits) at hmem
    exact (List.mem_filter.mp hmem).2
  have hsourceSide :
      resLE hleftSource
          (rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
            (fun j => boolF2Equiv (sourceCoefficients j))) =
        I.inst.eqFun (bitsFinset leftSourceBits) :=
    (hsourceCheck_iff sourceCoefficients).1 hsourceCheck
  let sourceColor : GlobalBlockColor x :=
    ⟨rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
      (fun j => boolF2Equiv (sourceCoefficients j)), by
        change resLE (blockVertex_side_le x.2)
          (rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
            (fun j => boolF2Equiv (sourceCoefficients j))) =
          (I.inst.sideCondition x.1.1).h
        have hsourceSideX :
            resLE (blockVertex_side_le x.2)
                (show LocalFun x.2.1 from
                  rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                    (fun j => boolF2Equiv (sourceCoefficients j))) =
              I.inst.eqFun x.1.1 := by
          have hspace :
              I.inst.eqSpace (bitsFinset leftSourceBits) = I.inst.eqSpace x.1.1 :=
            congrArg I.inst.eqSpace hxU.symm
          have hside : I.inst.eqSpace x.1.1 ≤ x.2.1 := by
            simpa only [I.inst.sideCondition_H] using (blockVertex_side_le x.2)
          have htransport :
              Equiv.cast (congrArg
                  (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hspace)
                (resLE hleftSource
                  (show LocalFun x.2.1 from
                    rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                      (fun j => boolF2Equiv (sourceCoefficients j)))) =
                resLE hside
                  (show LocalFun x.2.1 from
                    rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                      (fun j => boolF2Equiv (sourceCoefficients j))) := by
            simpa using KMS.OuterPoints.resLE_equivCast_both hspace rfl hleftSource hside
              (show LocalFun x.2.1 from
                rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                  (fun j => boolF2Equiv (sourceCoefficients j)))
          have hEqFunTransport :
              Equiv.cast (congrArg
                  (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hspace)
                (I.inst.eqFun (bitsFinset leftSourceBits)) = I.inst.eqFun x.1.1 := by
            have hEqFunTransport' :
                ∀ {U U' : Finset (Fin I.m)} (h : U = U'),
                  Equiv.cast (congrArg
                      (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
                      (congrArg I.inst.eqSpace h))
                    (I.inst.eqFun U) = I.inst.eqFun U' := by
              intro U U' h
              cases h
              rfl
            exact hEqFunTransport' hxU.symm
          have hsourceSideX' :
              resLE hside
                  (show LocalFun x.2.1 from
                    rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                      (fun j => boolF2Equiv (sourceCoefficients j))) =
                I.inst.eqFun x.1.1 :=
            htransport.symm.trans ((congrArg _ hsourceSide).trans hEqFunTransport)
          simpa only [DKKMS.ThreeLin.sideCondition, Subsingleton.elim] using hsourceSideX'
        have hEqFun : I.inst.eqFun x.1.1 = (I.inst.sideCondition x.1.1).h := rfl
        exact hsourceSideX.trans hEqFun⟩
  let sourceIndex : Fin (2 ^ ell) := globalBlockColorEquivFin x sourceColor
  let jointFunctional : WJoint →ₗ[F2] F2 :=
    (globalBlockJointScan I I.regular.thin (x := x) (y := y) sourceIndex).1
  have hjointSource :
      resLE hSourceJoint jointFunctional =
        rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j)) := by
    have hscan := (globalBlockJointScan I I.regular.thin (x := x) (y := y) sourceIndex).2.1
    have hSourceJoint' :
        hSourceJoint =
          (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1) :=
      Subsingleton.elim _ _
    rw [hSourceJoint']
    have hsourceColorValue :
        ((globalBlockColorEquivFin x).symm sourceIndex).1 =
            rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
              (fun j => boolF2Equiv (sourceCoefficients j)) := by
      simp only [sourceIndex, Equiv.symm_apply_apply]
      rfl
    change resLE (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1)
      (globalBlockJointScan I I.regular.thin (x := x) (y := y) sourceIndex).1 =
        rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j))
    convert hscan using 1
    exact hsourceColorValue.symm
  have hjointTarget :
      resLE hEquationJoint jointFunctional = I.inst.eqFun y.1.1 := by
    have hscan := (globalBlockJointScan I I.regular.thin (x := x) (y := y) sourceIndex).2.2
    change resLE hEquationJoint
      (globalBlockJointScan I I.regular.thin (x := x) (y := y) sourceIndex).1 =
        I.inst.eqFun y.1.1
    exact hscan
  have hjointTargetBits :
      resLE hEquationJointBits jointFunctional =
        I.inst.eqFun (bitsFinset rightSourceBits) := by
    cases hyU
    exact hjointTarget
  obtain ⟨witnessCoefficients, hwitness⟩ :=
    exists_bool_coefficients_of_rawBasisFunctionalEquiv leftJointBasis WJoint
      hleftJointSpan hleftJointBasis jointFunctional
  have hwitnessAgreement :
      rawBasisFunctionalAgreement? leftJointBasis sourceBasis sourceCoefficients
        witnessCoefficients = true := by
    unfold rawBasisFunctionalAgreement?
    rw [List.all_eq_true]
    intro row hrow
    obtain ⟨j, hrowEq⟩ := (List.mem_iff_get.mp hrow)
    subst row
    obtain ⟨coordinates, hcoordinates⟩ := hcombination_of_rowSpan
      (basis := leftJointBasis) (sourceBasis.get j).2 (by
        rw [rowSpan_pivotVectors_eq_span_basisVectorFunction leftJointBasis, hleftJointSpan]
        apply hSourceJoint
        rw [← hsourceSpan]
        exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩)
    have hjointValue := rawBasisFunctionalValue?_eq_some_of_combination leftJointBasis
      hleftJointBasis (sourceBasis.get j).2 witnessCoefficients coordinates hcoordinates
    have hsourceValue := rawBasisFunctionalValue?_eq_some_of_basis_get sourceBasis
      hsourceBasis sourceCoefficients j
    have hjointEval := rawBasisFunctionalEquiv_apply_of_combination leftJointBasis WJoint
      hleftJointSpan hleftJointBasis witnessCoefficients coordinates (sourceBasis.get j).2 (by
        apply hSourceJoint
        rw [← hsourceSpan]
        exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩)
      hcoordinates
    have hsourceEval := rawBasisFunctionalEquiv_apply_basis_get sourceBasis WSource
      hsourceSpan hsourceBasis sourceCoefficients j
    have hjointAtSource :
        jointFunctional ⟨toF2 (sourceBasis.get j).2, hSourceJoint (by
          rw [← hsourceSpan]
          exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩)⟩ =
          boolF2Equiv (sourceCoefficients j) := by
      have hrestrict := congrArg
        (fun f : WSource →ₗ[F2] F2 => f ⟨toF2 (sourceBasis.get j).2, by
          rw [← hsourceSpan]
          exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩⟩)
        hjointSource
      simpa [resLE_apply] using hrestrict.trans hsourceEval
    have hdot : rawBasisDotProduct witnessCoefficients coordinates = sourceCoefficients j := by
      apply boolF2Equiv.injective
      calc
        boolF2Equiv (rawBasisDotProduct witnessCoefficients coordinates) =
            rawBasisFunctionalEquiv leftJointBasis WJoint hleftJointSpan hleftJointBasis
              (fun q => boolF2Equiv (witnessCoefficients q))
              ⟨toF2 (sourceBasis.get j).2, by
                apply hSourceJoint
                rw [← hsourceSpan]
                exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩⟩ :=
          hjointEval.symm
        _ = jointFunctional ⟨toF2 (sourceBasis.get j).2, hSourceJoint (by
          rw [← hsourceSpan]
          exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩)⟩ := by
          rw [hwitness]
        _ = boolF2Equiv (sourceCoefficients j) := hjointAtSource
    rw [hjointValue, hsourceValue, hdot]
    simp
  have hwitnessSideCheck :
      rawBasisSideRestrictionCheck? leftJointBasis T rightSourceBits witnessCoefficients = true :=
    (hjointCheck_iff witnessCoefficients).2 (by
      rw [hwitness]
      exact hjointTargetBits)
  have hrawScanIsSome := rawBasisFunctionalTargetCode?_isSome_of_witness leftJointBasis
    commonBasis T rightSourceBits sourceBasis sourceCoefficients witnessCoefficients
    hwitnessAgreement hwitnessSideCheck
  rcases Option.isSome_iff_exists.mp (show
      (rawBasisFunctionalTargetCode? leftJointBasis commonBasis T rightSourceBits sourceBasis
        sourceCoefficients).isSome = true from hrawScanIsSome) with
    ⟨targetCoefficients, hscan⟩
  have hscan' := hscan
  unfold rawBasisFunctionalTargetCode? at hscan'
  rcases Option.map_eq_some_iff.mp hscan' with ⟨selectedCoefficients, hfind, _⟩
  have hselectedAgreement :
      rawBasisFunctionalAgreement? leftJointBasis sourceBasis sourceCoefficients
        selectedCoefficients = true := by
    have hfound := List.find?_some hfind
    rw [Bool.and_eq_true] at hfound
    exact hfound.1
  have hselectedSideCheck :
      rawBasisSideRestrictionCheck? leftJointBasis T rightSourceBits selectedCoefficients = true := by
    have hfound := List.find?_some hfind
    rw [Bool.and_eq_true] at hfound
    exact hfound.2
  have hselectedRestrict :
      resLE hSourceJoint
          (rawBasisFunctionalEquiv leftJointBasis WJoint hleftJointSpan hleftJointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j)) :=
      rawBasisFunctionalAgreement_restrict_eq leftJointBasis sourceBasis WJoint WSource
      hleftJointSpan hsourceSpan hleftJointBasis hsourceBasis hSourceJoint selectedCoefficients
      sourceCoefficients hselectedAgreement
  have hselectedTarget :
      resLE hEquationJoint
          (rawBasisFunctionalEquiv leftJointBasis WJoint hleftJointSpan hleftJointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        I.inst.eqFun y.1.1 := by
    have hcheck := (hjointCheck_iff selectedCoefficients).1 hselectedSideCheck
    cases hyU
    exact hcheck
  have hselectedFunctional :
      rawBasisFunctionalEquiv leftJointBasis WJoint hleftJointSpan hleftJointBasis
          (fun j => boolF2Equiv (selectedCoefficients j)) = jointFunctional := by
    apply rawLinearFunctional_eq_of_sup_restrictions WSource (I.inst.eqSpace y.1.1)
    · change resLE hSourceJoint
          (rawBasisFunctionalEquiv leftJointBasis WJoint hleftJointSpan hleftJointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        resLE hSourceJoint jointFunctional
      rw [hselectedRestrict, hjointSource]
    · change resLE hEquationJoint
          (rawBasisFunctionalEquiv leftJointBasis WJoint hleftJointSpan hleftJointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        resLE hEquationJoint jointFunctional
      rw [hselectedTarget, hjointTarget]
  have htargetCoordinates : ∀ j : Fin commonBasis.length, ∃ coordinates,
      rawBasisCombination leftJointBasis coordinates = (commonBasis.get j).2 := by
    intro j
    apply hcombination_of_rowSpan
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction leftJointBasis, hleftJointSpan]
    apply hCommonJoint
    rw [← hspan]
    exact Submodule.subset_span ⟨j, basisVectorFunction_get commonBasis j⟩
  have htargetValues : ∀ j : Fin commonBasis.length,
      rawBasisFunctionalValue? leftJointBasis selectedCoefficients (commonBasis.get j).2 =
        some (targetCoefficients j) := by
    intro j
    obtain ⟨coordinates, hcoordinates⟩ := htargetCoordinates j
    have hvalue := rawBasisFunctionalValue?_eq_some_of_combination leftJointBasis
      hleftJointBasis (commonBasis.get j).2 selectedCoefficients coordinates hcoordinates
    have happly := rawBasisFunctionalTargetCode?_some_apply leftJointBasis commonBasis T
      rightSourceBits sourceBasis sourceCoefficients selectedCoefficients targetCoefficients j
      (rawBasisDotProduct selectedCoefficients coordinates) hfind hscan hvalue
    rw [happly]
    exact hvalue
  have htargetRestriction (z : WCommon) :
      rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
          (fun j => boolF2Equiv (targetCoefficients j)) z =
        rawBasisFunctionalEquiv leftJointBasis WJoint hleftJointSpan hleftJointBasis
          (fun j => boolF2Equiv (selectedCoefficients j))
          ⟨z.1, hCommonJoint z.2⟩ := by
    exact rawBasisFunctional_restrict_eq_of_target_values leftJointBasis commonBasis
      WJoint WCommon hleftJointSpan hspan hleftJointBasis hcommonBasis hCommonJoint
      selectedCoefficients targetCoefficients htargetCoordinates htargetValues z
  have htargetCommonLeft :
      resLE hleftCommon
          (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
            (fun j => boolF2Equiv (targetCoefficients j))) =
        I.inst.eqFun (bitsFinset leftSourceBits) := by
    apply LinearMap.ext
    intro z
    have hrestrict := htargetRestriction ⟨z.1, hleftCommon z.2⟩
    have hselectedAt := congrArg
      (fun f : WSource →ₗ[F2] F2 => f ⟨z.1, hleftSource z.2⟩)
      hselectedRestrict
    have hsourceAt := congrArg
      (fun f : I.inst.eqSpace (bitsFinset leftSourceBits) →ₗ[F2] F2 => f z)
      hsourceSide
    rw [resLE_apply]
    calc
      (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
        (fun j => boolF2Equiv (targetCoefficients j)))
          ⟨z.1, hleftCommon z.2⟩ =
        (rawBasisFunctionalEquiv leftJointBasis WJoint hleftJointSpan hleftJointBasis
          (fun j => boolF2Equiv (selectedCoefficients j)))
          ⟨z.1, hCommonJoint (hleftCommon z.2)⟩ := hrestrict
      _ = (rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j)))
          ⟨z.1, hleftSource z.2⟩ := by
        simpa [resLE_apply] using hselectedAt
      _ = I.inst.eqFun (bitsFinset leftSourceBits) z := hsourceAt
  have htargetCommonRight :
      resLE hrightCommon
          (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
            (fun j => boolF2Equiv (targetCoefficients j))) =
        I.inst.eqFun (bitsFinset rightSourceBits) := by
    apply LinearMap.ext
    intro z
    have hrestrict := htargetRestriction ⟨z.1, hrightCommon z.2⟩
    have hcheck := (hjointCheck_iff selectedCoefficients).1 hselectedSideCheck
    have hjoint' := congrArg
      (fun f : I.inst.eqSpace (bitsFinset rightSourceBits) →ₗ[F2] F2 => f z) hcheck
    rw [resLE_apply]
    simpa [resLE_apply] using hrestrict.trans hjoint'
  have htargetCheck :
      rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
          targetCoefficients = true :=
    (hcommonCheck_iff targetCoefficients).2 ⟨htargetCommonLeft, htargetCommonRight⟩
  have htargetMem : targetCoefficients ∈
      rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits := by
    change targetCoefficients ∈
      (rawBasisCoefficientCodes commonBasis).filter
        (rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits)
    apply List.mem_filter.mpr
    constructor
    · rw [← List.mem_toFinset, rawBasisCoefficientCodes_toFinset]
      exact Finset.mem_univ _
    · exact htargetCheck
  have htargetIndex :
      (rawTwoToTwoCommonSideColorCodeIndex? T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits hcommonCount targetCoefficients).isSome := by
    unfold rawTwoToTwoCommonSideColorCodeIndex?
    simp [htargetMem]
  obtain ⟨targetIndex, htargetIndexSome⟩ :=
    Option.isSome_iff_exists.mp htargetIndex
  have hrawIndex :
      rawTwoToTwoCommonSideColorIndexLeft? T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount i =
        some targetIndex := by
    unfold rawTwoToTwoCommonSideColorIndexLeft?
    dsimp only
    rw [hscan]
    simp [htargetIndexSome]
  have htargetSemantic :
      rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
          (fun j => boolF2Equiv (targetCoefficients j)) =
        resLE hCommonJoint jointFunctional := by
    apply LinearMap.ext
    intro z
    have hrestrict := htargetRestriction z
    have hfunctionalAt := congrArg
      (fun f : WJoint →ₗ[F2] F2 => f ⟨z.1, hCommonJoint z.2⟩)
      hselectedFunctional
    change
      (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
        (fun j => boolF2Equiv (targetCoefficients j))) z =
      (resLE hCommonJoint jointFunctional) z
    calc
      (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
        (fun j => boolF2Equiv (targetCoefficients j))) z =
          (rawBasisFunctionalEquiv leftJointBasis WJoint hleftJointSpan hleftJointBasis
            (fun j => boolF2Equiv (selectedCoefficients j)))
            ⟨z.1, hCommonJoint z.2⟩ := hrestrict
      _ = jointFunctional ⟨z.1, hCommonJoint z.2⟩ := hfunctionalAt
      _ = (resLE hCommonJoint jointFunctional) z := by
        rfl
  let hcommonSpace :
      aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U ⊓
          aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U = WCommon := by
    exact globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
  let targetColor :=
    globalBlockTwoToTwoScanCommonColorLeft I I.regular.thin (x := x) (y := y) sourceIndex
  have htargetColorFunctional :
      targetColor.1 =
        Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S) hcommonSpace.symm)
          (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
            (fun j => boolF2Equiv (targetCoefficients j))) := by
    rw [htargetSemantic]
    rfl
  refine ⟨sourceIndex, targetCoefficients, targetIndex, targetColor, ?_, ?_,
    htargetIndexSome, hrawIndex, ?_, ?_⟩
  · have hsourceColor :
        ((globalBlockColorEquivFin x).symm sourceIndex).1 = sourceColor.1 := by
      exact congrArg Subtype.val
        ((globalBlockColorEquivFin x).symm_apply_apply sourceColor)
    change ((globalBlockColorEquivFin x).symm sourceIndex).1 = sourceColor.1
    exact hsourceColor
  · exact hscan
  · exact htargetColorFunctional
  · rfl

theorem rawTwoToTwoCommonSideColorIndexLeft?_isSome_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (i : Fin (2 ^ ell)) :
    (rawTwoToTwoCommonSideColorIndexLeft? T leftSourceBits rightSourceBits
      hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount i).isSome := by
  obtain ⟨_, _, targetIndex, _, _, _, _, hrawIndex, _, _⟩ :=
    rawTwoToTwoCommonSideColorIndexLeft?_of_valid T hcard hthin hdegree
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport hleftCount hcommonCount i
  rw [hrawIndex]
  simp

theorem rawTwoToTwoCommonSideColorIndexRight?_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (i : Fin (2 ^ ell)) :
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    let x := rawCandidateVertexOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid
    let sourceBasis :=
      rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits rightSourceBits
    let rightJointBasis :=
      rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits
    let commonBasis := rawBasisIntersectionBasis
      (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits)
      rightJointBasis
    let WSource : Submodule F2 (Fin n → F2) := y.2.1
    let WLeftJoint : Submodule F2 (Fin n → F2) :=
      x.2.1 ⊔ I.inst.eqSpace y.1.1
    let WJoint : Submodule F2 (Fin n → F2) :=
      y.2.1 ⊔ I.inst.eqSpace x.1.1
    let WCommon : Submodule F2 (Fin n → F2) := WLeftJoint ⊓ WJoint
    let hsourceSpan :
        Submodule.span F2 (Set.range (basisVectorFunction sourceBasis)) = WSource :=
      rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree rightSourceBits rightBits
        hrightHeader hrightValid hrightSupport
    let hsourceBasis : ReducedBasis sourceBasis := reducedBasis_reduceRows _
    let hspan :
        Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = WCommon := by
      have hspanSemantic :
          Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) =
            aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U ⊓
              aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U := by
        simpa [rightJointBasis, commonBasis] using
          (rawTwoToTwoCommonSideColorBasis_span_eq_valid T hcard hthin hdegree
            leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
            hrightHeader hrightValid hleftSupport hrightSupport)
      have hspace :
          aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U ⊓
              aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U = WCommon := by
        dsimp [WCommon, WLeftJoint, WJoint]
        exact globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
      exact hspanSemantic.trans hspace
    let hcommonBasis : ReducedBasis commonBasis :=
      rawBasisIntersectionBasis_reduced
        (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits)
        rightJointBasis
    let hcommonSpace :
        aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U ⊓
            aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U = WCommon :=
      globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
    let sourceCoefficients := rawBlockSpanSideColorCodeAt T rightSourceBits hrightSupport
      rightBits hrightCount i
    let targetScan := rawBasisFunctionalTargetCode? rightJointBasis commonBasis T leftSourceBits
      sourceBasis sourceCoefficients
    ∃ sourceIndex : Fin (2 ^ ell), ∃ targetCoefficients : Fin commonBasis.length → Bool,
      ∃ targetIndex : Fin (2 ^ (ell - 1)),
        ∃ targetColor : aVertexCommonSideColor
          (globalBlockWitness x) (globalBlockWitness y),
        ((globalBlockColorEquivFin y).symm sourceIndex).1 =
            rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
              (fun j => boolF2Equiv (sourceCoefficients j)) ∧
        targetScan = some targetCoefficients ∧
        rawTwoToTwoCommonSideColorCodeIndex? T leftSourceBits rightSourceBits
            hleftSupport hrightSupport leftBits rightBits hcommonCount targetCoefficients =
          some targetIndex ∧
        rawTwoToTwoCommonSideColorIndexRight? T leftSourceBits rightSourceBits
          hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount i =
          some targetIndex ∧
        targetColor.1 =
          Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S)
              hcommonSpace.symm)
            (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
              (fun j => boolF2Equiv (targetCoefficients j))) ∧
        targetColor =
          globalBlockTwoToTwoScanCommonColorRight I I.regular.thin
            (x := x) (y := y) sourceIndex := by
  classical
  let I : BundledThreeLin :=
    { n := n
      m := m
      inst := ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard
      regular := ⟨hthin, hdegree⟩ }
  let hleftUraw : bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard leftSourceBits).1 hleftHeader
  let hrightUraw : bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard rightSourceBits).1 hrightHeader
  let hleftU : bitsFinset leftSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleftUraw
  let hrightU : bitsFinset rightSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hrightUraw
  let hleftUanon : bitsFinset leftSourceBits ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleftUraw
  let hrightUanon : bitsFinset rightSourceBits ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hrightUraw
  let x : GlobalBlockVertex I.inst ell k :=
    rawCandidateVertexOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid
  let y : GlobalBlockVertex I.inst ell k :=
    rawCandidateVertexOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid
  have hxU : x.1.1 = bitsFinset leftSourceBits := by
    dsimp [x, rawCandidateVertexOfValid]
    rfl
  have hyU : y.1.1 = bitsFinset rightSourceBits := by
    dsimp [y, rawCandidateVertexOfValid]
    rfl
  let sourceBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits rightSourceBits
  let leftJointBasis :=
    rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits
  let rightJointBasis :=
    rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits
  let commonBasis := rawBasisIntersectionBasis leftJointBasis rightJointBasis
  let WSource : Submodule F2 (Fin n → F2) := y.2.1
  let WLeftJoint : Submodule F2 (Fin n → F2) :=
    x.2.1 ⊔ I.inst.eqSpace y.1.1
  let WJoint : Submodule F2 (Fin n → F2) :=
    y.2.1 ⊔ I.inst.eqSpace x.1.1
  let WCommon : Submodule F2 (Fin n → F2) := WLeftJoint ⊓ WJoint
  have hsourceSpan :
      Submodule.span F2 (Set.range (basisVectorFunction sourceBasis)) = WSource :=
    rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree rightSourceBits rightBits
      hrightHeader hrightValid hrightSupport
  have hleftJointSpanRaw :
      Submodule.span F2 (Set.range (basisVectorFunction leftJointBasis)) =
        x.2.1 ⊔ I.inst.eqSpace (bitsFinset rightSourceBits) :=
    rawBlockSpanBasisRowsOfCard_span_eq_valid_with_equations T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid hleftSupport rightSourceBits
  have hrightJointSpanRaw :
      Submodule.span F2 (Set.range (basisVectorFunction rightJointBasis)) =
        y.2.1 ⊔ I.inst.eqSpace (bitsFinset leftSourceBits) :=
    rawBlockSpanBasisRowsOfCard_span_eq_valid_with_equations T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid hrightSupport leftSourceBits
  have hleftJointSpan :
      Submodule.span F2 (Set.range (basisVectorFunction leftJointBasis)) = WLeftJoint := by
    dsimp [WLeftJoint]
    rw [hyU]
    exact hleftJointSpanRaw
  have hrightJointSpan :
      Submodule.span F2 (Set.range (basisVectorFunction rightJointBasis)) = WJoint := by
    dsimp [WJoint]
    rw [hxU]
    exact hrightJointSpanRaw
  have hleftJointRowSpan :
      rowSpan (pivotVectors leftJointBasis) = WLeftJoint := by
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
    exact hleftJointSpan
  have hrightJointRowSpan :
      rowSpan (pivotVectors rightJointBasis) = WJoint := by
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
    exact hrightJointSpan
  have hcommonSpan : rowSpan (pivotVectors commonBasis) = WCommon := by
    dsimp [commonBasis, WCommon]
    rw [rawBasisIntersectionBasis_span, hleftJointRowSpan, hrightJointRowSpan]
  have hspan :
      Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = WCommon := by
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction commonBasis]
    exact hcommonSpan
  have hsourceBasis : ReducedBasis sourceBasis := by
    exact reducedBasis_reduceRows _
  have hrightJointBasis : ReducedBasis rightJointBasis := by
    exact reducedBasis_reduceRows _
  have hcommonBasis : ReducedBasis commonBasis := by
    exact rawBasisIntersectionBasis_reduced leftJointBasis rightJointBasis
  have hSourceJoint : WSource ≤ WJoint := le_sup_left
  have hCommonJoint : WCommon ≤ WJoint := inf_le_right
  have hEquationJoint : I.inst.eqSpace x.1.1 ≤ WJoint := le_sup_right
  have hEquationJointBits :
      I.inst.eqSpace (bitsFinset leftSourceBits) ≤ WJoint := by
    rw [← hxU]
    exact hEquationJoint
  have hrightSource : I.inst.eqSpace (bitsFinset rightSourceBits) ≤ WSource := by
    rw [← hyU]
    dsimp [WSource]
    simpa only [I.inst.sideCondition_H] using (blockVertex_side_le y.2)
  have hleftCommon :
      I.inst.eqSpace (bitsFinset leftSourceBits) ≤ WCommon := by
    dsimp [WCommon, WLeftJoint, WJoint]
    refine le_inf ?_ ?_
    · rw [← hxU]
      have hside : I.inst.eqSpace x.1.1 ≤ x.2.1 := by
        simpa only [I.inst.sideCondition_H] using (blockVertex_side_le x.2)
      exact le_trans hside le_sup_left
    · exact le_sup_right
  have hrightCommon :
      I.inst.eqSpace (bitsFinset rightSourceBits) ≤ WCommon := by
    dsimp [WCommon, WLeftJoint, WJoint]
    refine le_inf ?_ ?_
    · exact le_sup_right
    · rw [← hyU]
      have hside : I.inst.eqSpace y.1.1 ≤ y.2.1 := by
        simpa only [I.inst.sideCondition_H] using (blockVertex_side_le y.2)
      exact le_trans hside le_sup_left
  have hvars : ∀ e : Fin m, T.vars e = fromF2 (I.inst.eqVec e) := by
    intro e
    change T.vars e = fromF2
      ((ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard).eqVec e)
    exact rawEquationRow_eq_semantic T hcard hthin hdegree e
  have hraw : ∀ e : Fin m, toF2 (T.vars e) = I.inst.eqVec e := by
    intro e
    have h := congrArg toF2 (rawEquationRow_eq_semantic T hcard hthin hdegree e)
    exact h.trans (toF2_fromF2 _)
  have hrhs : ∀ e : Fin m, boolF2Equiv (T.rhs e) = I.inst.rhs e := by
    intro e
    rfl
  have hrowSpan_mem_of_basis := rawBlockSpanBasisRowsOfCard_row_mem (k := k) T
  have hcombination_of_rowSpan := rawBasisCombination_exists_of_rowSpan (n := n)
  have hrow_source : ∀ e : Fin m, rightSourceBits e = true →
      toF2 (T.vars e) ∈ WSource := by
    intro e he
    rw [← hsourceSpan, ← rowSpan_pivotVectors_eq_span_basisVectorFunction sourceBasis]
    exact hrowSpan_mem_of_basis rightSourceBits rightSourceBits hrightSupport rightBits e he
  have hrow_joint_left : ∀ e : Fin m, leftSourceBits e = true →
      toF2 (T.vars e) ∈ WJoint := by
    intro e he
    rw [← hrightJointSpan, ← rowSpan_pivotVectors_eq_span_basisVectorFunction rightJointBasis]
    exact hrowSpan_mem_of_basis rightSourceBits leftSourceBits hrightSupport rightBits e he
  have hrowCommon : ∀ (sourceBits : Fin m → Bool)
      (hside : I.inst.eqSpace (bitsFinset sourceBits) ≤ WCommon)
      (e : Fin m), sourceBits e = true → toF2 (T.vars e) ∈ WCommon := by
    intro sourceBits hside e he
    have heU : e ∈ bitsFinset sourceBits := (mem_bitsFinset_iff sourceBits e).2 he
    have heEq : I.inst.eqVec e ∈ I.inst.eqSpace (bitsFinset sourceBits) :=
      I.inst.eqVec_mem_eqSpace heU
    rw [hraw e]
    exact hside heEq
  have hleftRow : ∀ e : Fin m, leftSourceBits e = true →
      toF2 (T.vars e) ∈ WCommon := hrowCommon leftSourceBits hleftCommon
  have hrightRow : ∀ e : Fin m, rightSourceBits e = true →
      toF2 (T.vars e) ∈ WCommon := hrowCommon rightSourceBits hrightCommon
  have hcombination_source : ∀ e : Fin m, rightSourceBits e = true →
      ∃ coordinates, rawBasisCombination sourceBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    simpa [sourceBasis] using
      hrowSpan_mem_of_basis rightSourceBits rightSourceBits hrightSupport rightBits e he
  have hcombination_joint_left : ∀ e : Fin m, leftSourceBits e = true →
      ∃ coordinates, rawBasisCombination rightJointBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    simpa [rightJointBasis] using
      hrowSpan_mem_of_basis rightSourceBits leftSourceBits hrightSupport rightBits e he
  have hleftCombination : ∀ e : Fin m, leftSourceBits e = true →
      ∃ coordinates, rawBasisCombination commonBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    rw [hcommonSpan]
    exact hleftRow e he
  have hrightCombination : ∀ e : Fin m, rightSourceBits e = true →
      ∃ coordinates, rawBasisCombination commonBasis coordinates = T.vars e := by
    intro e he
    apply hcombination_of_rowSpan
    rw [hcommonSpan]
    exact hrightRow e he
  have hsourceCheck_iff (coefficients : Fin sourceBasis.length → Bool) :
      rawBasisSideRestrictionCheck? sourceBasis T rightSourceBits coefficients = true ↔
        resLE hrightSource
          (rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
            (fun j => boolF2Equiv (coefficients j))) =
          I.inst.eqFun (bitsFinset rightSourceBits) := by
    exact rawBasisSideRestrictionCheck?_iff_functional_side I sourceBasis WSource
      hsourceSpan hsourceBasis T rightSourceBits hrightU hrightSource hvars hrhs
      hrow_source hcombination_source coefficients
  have hjointCheck_iff (coefficients : Fin rightJointBasis.length → Bool) :
      rawBasisSideRestrictionCheck? rightJointBasis T leftSourceBits coefficients = true ↔
        resLE hEquationJointBits
          (rawBasisFunctionalEquiv rightJointBasis WJoint hrightJointSpan hrightJointBasis
            (fun j => boolF2Equiv (coefficients j))) =
          I.inst.eqFun (bitsFinset leftSourceBits) := by
    exact rawBasisSideRestrictionCheck?_iff_functional_side I rightJointBasis WJoint
      hrightJointSpan hrightJointBasis T leftSourceBits hleftU hEquationJointBits hvars hrhs
      hrow_joint_left hcombination_joint_left coefficients
  have hcommonCheck_iff (coefficients : Fin commonBasis.length → Bool) :
      rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
          coefficients = true ↔
        (resLE hleftCommon
            (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
              (fun j => boolF2Equiv (coefficients j))) =
            I.inst.eqFun (bitsFinset leftSourceBits)) ∧
        (resLE hrightCommon
            (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
              (fun j => boolF2Equiv (coefficients j))) =
            I.inst.eqFun (bitsFinset rightSourceBits)) := by
    exact rawBasisCommonSideRestrictionCheck?_iff_functional_sides I commonBasis WCommon
      hspan hcommonBasis T leftSourceBits rightSourceBits hleftU hrightU hleftCommon
      hrightCommon hvars hrhs hleftRow hrightRow hleftCombination hrightCombination coefficients
  let sourceCoefficients := rawBlockSpanSideColorCodeAt T rightSourceBits hrightSupport
    rightBits hrightCount i
  have hsourceCheck :
      rawBasisSideRestrictionCheck? sourceBasis T rightSourceBits sourceCoefficients = true := by
    have hmem := rawBlockSpanSideColorCodeAt_mem T rightSourceBits hrightSupport rightBits
      hrightCount i
    change sourceCoefficients ∈
      (rawBasisCoefficientCodes sourceBasis).filter
        (rawBasisSideRestrictionCheck? sourceBasis T rightSourceBits) at hmem
    exact (List.mem_filter.mp hmem).2
  have hsourceSide :
      resLE hrightSource
          (rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
            (fun j => boolF2Equiv (sourceCoefficients j))) =
        I.inst.eqFun (bitsFinset rightSourceBits) :=
    (hsourceCheck_iff sourceCoefficients).1 hsourceCheck
  let sourceColor : GlobalBlockColor y :=
    ⟨rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
      (fun j => boolF2Equiv (sourceCoefficients j)), by
        change resLE (blockVertex_side_le y.2)
          (rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
            (fun j => boolF2Equiv (sourceCoefficients j))) =
          (I.inst.sideCondition y.1.1).h
        have hsourceSideY :
            resLE (blockVertex_side_le y.2)
                (show LocalFun y.2.1 from
                  rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                    (fun j => boolF2Equiv (sourceCoefficients j))) =
              I.inst.eqFun y.1.1 := by
          have hspace :
              I.inst.eqSpace (bitsFinset rightSourceBits) = I.inst.eqSpace y.1.1 :=
            congrArg I.inst.eqSpace hyU.symm
          have hside : I.inst.eqSpace y.1.1 ≤ y.2.1 := by
            simpa only [I.inst.sideCondition_H] using (blockVertex_side_le y.2)
          have htransport :
              Equiv.cast (congrArg
                  (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hspace)
                (resLE hrightSource
                  (show LocalFun y.2.1 from
                    rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                      (fun j => boolF2Equiv (sourceCoefficients j)))) =
                resLE hside
                  (show LocalFun y.2.1 from
                    rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                      (fun j => boolF2Equiv (sourceCoefficients j))) := by
            simpa using KMS.OuterPoints.resLE_equivCast_both hspace rfl hrightSource hside
              (show LocalFun y.2.1 from
                rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                  (fun j => boolF2Equiv (sourceCoefficients j)))
          have hEqFunTransport :
              Equiv.cast (congrArg
                  (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hspace)
                (I.inst.eqFun (bitsFinset rightSourceBits)) = I.inst.eqFun y.1.1 := by
            have hEqFunTransport' :
                ∀ {U U' : Finset (Fin I.m)} (h : U = U'),
                  Equiv.cast (congrArg
                      (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
                      (congrArg I.inst.eqSpace h))
                    (I.inst.eqFun U) = I.inst.eqFun U' := by
              intro U U' h
              cases h
              rfl
            exact hEqFunTransport' hyU.symm
          have hsourceSideY' :
              resLE hside
                  (show LocalFun y.2.1 from
                    rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
                      (fun j => boolF2Equiv (sourceCoefficients j))) =
                I.inst.eqFun y.1.1 :=
            htransport.symm.trans ((congrArg _ hsourceSide).trans hEqFunTransport)
          simpa only [DKKMS.ThreeLin.sideCondition, Subsingleton.elim] using hsourceSideY'
        have hEqFun : I.inst.eqFun y.1.1 = (I.inst.sideCondition y.1.1).h := rfl
        exact hsourceSideY.trans hEqFun⟩
  let sourceIndex : Fin (2 ^ ell) := globalBlockColorEquivFin y sourceColor
  let jointFunctional : WJoint →ₗ[F2] F2 :=
    (globalBlockJointScan I I.regular.thin (x := y) (y := x) sourceIndex).1
  have hjointSource :
      resLE hSourceJoint jointFunctional =
        rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j)) := by
    have hscan := (globalBlockJointScan I I.regular.thin
      (x := y) (y := x) sourceIndex).2.1
    have hSourceJoint' :
        hSourceJoint =
          (le_sup_left : y.2.1 ≤ y.2.1 ⊔ I.inst.eqSpace x.1.1) :=
      Subsingleton.elim _ _
    rw [hSourceJoint']
    have hsourceColorValue :
        ((globalBlockColorEquivFin y).symm sourceIndex).1 =
            rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
              (fun j => boolF2Equiv (sourceCoefficients j)) := by
      simp only [sourceIndex, Equiv.symm_apply_apply]
      rfl
    change resLE (le_sup_left : y.2.1 ≤ y.2.1 ⊔ I.inst.eqSpace x.1.1)
      (globalBlockJointScan I I.regular.thin (x := y) (y := x) sourceIndex).1 =
        rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j))
    convert hscan using 1
    exact hsourceColorValue.symm
  have hjointTarget :
      resLE hEquationJoint jointFunctional = I.inst.eqFun x.1.1 := by
    have hscan := (globalBlockJointScan I I.regular.thin
      (x := y) (y := x) sourceIndex).2.2
    change resLE hEquationJoint
      (globalBlockJointScan I I.regular.thin (x := y) (y := x) sourceIndex).1 =
        I.inst.eqFun x.1.1
    exact hscan
  have hjointTargetBits :
      resLE hEquationJointBits jointFunctional =
        I.inst.eqFun (bitsFinset leftSourceBits) := by
    cases hxU
    exact hjointTarget
  obtain ⟨witnessCoefficients, hwitness⟩ :=
    exists_bool_coefficients_of_rawBasisFunctionalEquiv rightJointBasis WJoint
      hrightJointSpan hrightJointBasis jointFunctional
  have hwitnessAgreement :
      rawBasisFunctionalAgreement? rightJointBasis sourceBasis sourceCoefficients
        witnessCoefficients = true := by
    unfold rawBasisFunctionalAgreement?
    rw [List.all_eq_true]
    intro row hrow
    obtain ⟨j, hrowEq⟩ := (List.mem_iff_get.mp hrow)
    subst row
    obtain ⟨coordinates, hcoordinates⟩ := hcombination_of_rowSpan
      (basis := rightJointBasis) (sourceBasis.get j).2 (by
        rw [rowSpan_pivotVectors_eq_span_basisVectorFunction rightJointBasis, hrightJointSpan]
        apply hSourceJoint
        rw [← hsourceSpan]
        exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩)
    have hjointValue := rawBasisFunctionalValue?_eq_some_of_combination rightJointBasis
      hrightJointBasis (sourceBasis.get j).2 witnessCoefficients coordinates hcoordinates
    have hsourceValue := rawBasisFunctionalValue?_eq_some_of_basis_get sourceBasis
      hsourceBasis sourceCoefficients j
    have hjointEval := rawBasisFunctionalEquiv_apply_of_combination rightJointBasis WJoint
      hrightJointSpan hrightJointBasis witnessCoefficients coordinates (sourceBasis.get j).2 (by
        apply hSourceJoint
        rw [← hsourceSpan]
        exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩)
      hcoordinates
    have hsourceEval := rawBasisFunctionalEquiv_apply_basis_get sourceBasis WSource
      hsourceSpan hsourceBasis sourceCoefficients j
    have hjointAtSource :
        jointFunctional ⟨toF2 (sourceBasis.get j).2, hSourceJoint (by
          rw [← hsourceSpan]
          exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩)⟩ =
          boolF2Equiv (sourceCoefficients j) := by
      have hrestrict := congrArg
        (fun f : WSource →ₗ[F2] F2 => f ⟨toF2 (sourceBasis.get j).2, by
          rw [← hsourceSpan]
          exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩⟩)
        hjointSource
      simpa [resLE_apply] using hrestrict.trans hsourceEval
    have hdot : rawBasisDotProduct witnessCoefficients coordinates = sourceCoefficients j := by
      apply boolF2Equiv.injective
      calc
        boolF2Equiv (rawBasisDotProduct witnessCoefficients coordinates) =
            rawBasisFunctionalEquiv rightJointBasis WJoint hrightJointSpan hrightJointBasis
              (fun q => boolF2Equiv (witnessCoefficients q))
              ⟨toF2 (sourceBasis.get j).2, by
                apply hSourceJoint
                rw [← hsourceSpan]
                exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩⟩ :=
          hjointEval.symm
        _ = jointFunctional ⟨toF2 (sourceBasis.get j).2, hSourceJoint (by
          rw [← hsourceSpan]
          exact Submodule.subset_span ⟨j, basisVectorFunction_get sourceBasis j⟩)⟩ := by
          rw [hwitness]
        _ = boolF2Equiv (sourceCoefficients j) := hjointAtSource
    rw [hjointValue, hsourceValue, hdot]
    simp
  have hwitnessSideCheck :
      rawBasisSideRestrictionCheck? rightJointBasis T leftSourceBits witnessCoefficients = true :=
    (hjointCheck_iff witnessCoefficients).2 (by
      rw [hwitness]
      exact hjointTargetBits)
  have hrawScanIsSome := rawBasisFunctionalTargetCode?_isSome_of_witness rightJointBasis
    commonBasis T leftSourceBits sourceBasis sourceCoefficients witnessCoefficients
    hwitnessAgreement hwitnessSideCheck
  rcases Option.isSome_iff_exists.mp (show
      (rawBasisFunctionalTargetCode? rightJointBasis commonBasis T leftSourceBits sourceBasis
        sourceCoefficients).isSome = true from hrawScanIsSome) with
    ⟨targetCoefficients, hscan⟩
  have hscan' := hscan
  unfold rawBasisFunctionalTargetCode? at hscan'
  rcases Option.map_eq_some_iff.mp hscan' with ⟨selectedCoefficients, hfind, _⟩
  have hselectedAgreement :
      rawBasisFunctionalAgreement? rightJointBasis sourceBasis sourceCoefficients
        selectedCoefficients = true := by
    have hfound := List.find?_some hfind
    rw [Bool.and_eq_true] at hfound
    exact hfound.1
  have hselectedSideCheck :
      rawBasisSideRestrictionCheck? rightJointBasis T leftSourceBits selectedCoefficients = true := by
    have hfound := List.find?_some hfind
    rw [Bool.and_eq_true] at hfound
    exact hfound.2
  have hselectedRestrict :
      resLE hSourceJoint
          (rawBasisFunctionalEquiv rightJointBasis WJoint hrightJointSpan hrightJointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j)) :=
      rawBasisFunctionalAgreement_restrict_eq rightJointBasis sourceBasis WJoint WSource
      hrightJointSpan hsourceSpan hrightJointBasis hsourceBasis hSourceJoint selectedCoefficients
      sourceCoefficients hselectedAgreement
  have hselectedTarget :
      resLE hEquationJoint
          (rawBasisFunctionalEquiv rightJointBasis WJoint hrightJointSpan hrightJointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        I.inst.eqFun x.1.1 := by
    have hcheck := (hjointCheck_iff selectedCoefficients).1 hselectedSideCheck
    cases hxU
    exact hcheck
  have hselectedFunctional :
      rawBasisFunctionalEquiv rightJointBasis WJoint hrightJointSpan hrightJointBasis
          (fun j => boolF2Equiv (selectedCoefficients j)) = jointFunctional := by
    apply rawLinearFunctional_eq_of_sup_restrictions WSource (I.inst.eqSpace x.1.1)
    · change resLE hSourceJoint
          (rawBasisFunctionalEquiv rightJointBasis WJoint hrightJointSpan hrightJointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        resLE hSourceJoint jointFunctional
      rw [hselectedRestrict, hjointSource]
    · change resLE hEquationJoint
          (rawBasisFunctionalEquiv rightJointBasis WJoint hrightJointSpan hrightJointBasis
            (fun j => boolF2Equiv (selectedCoefficients j))) =
        resLE hEquationJoint jointFunctional
      rw [hselectedTarget, hjointTarget]
  have htargetCoordinates : ∀ j : Fin commonBasis.length, ∃ coordinates,
      rawBasisCombination rightJointBasis coordinates = (commonBasis.get j).2 := by
    intro j
    apply hcombination_of_rowSpan
    rw [rowSpan_pivotVectors_eq_span_basisVectorFunction rightJointBasis, hrightJointSpan]
    apply hCommonJoint
    rw [← hspan]
    exact Submodule.subset_span ⟨j, basisVectorFunction_get commonBasis j⟩
  have htargetValues : ∀ j : Fin commonBasis.length,
      rawBasisFunctionalValue? rightJointBasis selectedCoefficients (commonBasis.get j).2 =
        some (targetCoefficients j) := by
    intro j
    obtain ⟨coordinates, hcoordinates⟩ := htargetCoordinates j
    have hvalue := rawBasisFunctionalValue?_eq_some_of_combination rightJointBasis
      hrightJointBasis (commonBasis.get j).2 selectedCoefficients coordinates hcoordinates
    have happly := rawBasisFunctionalTargetCode?_some_apply rightJointBasis commonBasis T
      leftSourceBits sourceBasis sourceCoefficients selectedCoefficients targetCoefficients j
      (rawBasisDotProduct selectedCoefficients coordinates) hfind hscan hvalue
    rw [happly]
    exact hvalue
  have htargetRestriction (z : WCommon) :
      rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
          (fun j => boolF2Equiv (targetCoefficients j)) z =
        rawBasisFunctionalEquiv rightJointBasis WJoint hrightJointSpan hrightJointBasis
          (fun j => boolF2Equiv (selectedCoefficients j))
          ⟨z.1, hCommonJoint z.2⟩ := by
    exact rawBasisFunctional_restrict_eq_of_target_values rightJointBasis commonBasis
      WJoint WCommon hrightJointSpan hspan hrightJointBasis hcommonBasis hCommonJoint
      selectedCoefficients targetCoefficients htargetCoordinates htargetValues z
  have htargetCommonLeft :
      resLE hleftCommon
          (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
            (fun j => boolF2Equiv (targetCoefficients j))) =
        I.inst.eqFun (bitsFinset leftSourceBits) := by
    apply LinearMap.ext
    intro z
    have hrestrict := htargetRestriction ⟨z.1, hleftCommon z.2⟩
    have hcheck := (hjointCheck_iff selectedCoefficients).1 hselectedSideCheck
    have hjoint' := congrArg
      (fun f : I.inst.eqSpace (bitsFinset leftSourceBits) →ₗ[F2] F2 => f z) hcheck
    rw [resLE_apply]
    simpa [resLE_apply] using hrestrict.trans hjoint'
  have htargetCommonRight :
      resLE hrightCommon
          (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
            (fun j => boolF2Equiv (targetCoefficients j))) =
        I.inst.eqFun (bitsFinset rightSourceBits) := by
    apply LinearMap.ext
    intro z
    have hrestrict := htargetRestriction ⟨z.1, hrightCommon z.2⟩
    have hselectedAt := congrArg
      (fun f : WSource →ₗ[F2] F2 => f ⟨z.1, hrightSource z.2⟩)
      hselectedRestrict
    have hsourceAt := congrArg
      (fun f : I.inst.eqSpace (bitsFinset rightSourceBits) →ₗ[F2] F2 => f z)
      hsourceSide
    rw [resLE_apply]
    calc
      (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
        (fun j => boolF2Equiv (targetCoefficients j)))
          ⟨z.1, hrightCommon z.2⟩ =
        (rawBasisFunctionalEquiv rightJointBasis WJoint hrightJointSpan hrightJointBasis
          (fun j => boolF2Equiv (selectedCoefficients j)))
          ⟨z.1, hCommonJoint (hrightCommon z.2)⟩ := hrestrict
      _ = (rawBasisFunctionalEquiv sourceBasis WSource hsourceSpan hsourceBasis
          (fun j => boolF2Equiv (sourceCoefficients j)))
          ⟨z.1, hrightSource z.2⟩ := by
        simpa [resLE_apply] using hselectedAt
      _ = I.inst.eqFun (bitsFinset rightSourceBits) z := hsourceAt
  have htargetCheck :
      rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits
          targetCoefficients = true :=
    (hcommonCheck_iff targetCoefficients).2 ⟨htargetCommonLeft, htargetCommonRight⟩
  have htargetMem : targetCoefficients ∈
      rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits := by
    change targetCoefficients ∈
      (rawBasisCoefficientCodes commonBasis).filter
        (rawBasisCommonSideRestrictionCheck? commonBasis T leftSourceBits rightSourceBits)
    apply List.mem_filter.mpr
    constructor
    · rw [← List.mem_toFinset, rawBasisCoefficientCodes_toFinset]
      exact Finset.mem_univ _
    · exact htargetCheck
  have htargetIndex :
      (rawTwoToTwoCommonSideColorCodeIndex? T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits hcommonCount targetCoefficients).isSome := by
    unfold rawTwoToTwoCommonSideColorCodeIndex?
    simp [htargetMem]
  obtain ⟨targetIndex, htargetIndexSome⟩ :=
    Option.isSome_iff_exists.mp htargetIndex
  have hrawIndex :
      rawTwoToTwoCommonSideColorIndexRight? T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount i =
        some targetIndex := by
    unfold rawTwoToTwoCommonSideColorIndexRight?
    dsimp only
    rw [hscan]
    simp [htargetIndexSome]
  have htargetSemantic :
      rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
          (fun j => boolF2Equiv (targetCoefficients j)) =
        resLE hCommonJoint jointFunctional := by
    apply LinearMap.ext
    intro z
    have hrestrict := htargetRestriction z
    have hfunctionalAt := congrArg
      (fun f : WJoint →ₗ[F2] F2 => f ⟨z.1, hCommonJoint z.2⟩)
      hselectedFunctional
    change
      (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
        (fun j => boolF2Equiv (targetCoefficients j))) z =
      (resLE hCommonJoint jointFunctional) z
    calc
      (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
        (fun j => boolF2Equiv (targetCoefficients j))) z =
          (rawBasisFunctionalEquiv rightJointBasis WJoint hrightJointSpan hrightJointBasis
            (fun j => boolF2Equiv (selectedCoefficients j)))
            ⟨z.1, hCommonJoint z.2⟩ := hrestrict
      _ = jointFunctional ⟨z.1, hCommonJoint z.2⟩ := hfunctionalAt
      _ = (resLE hCommonJoint jointFunctional) z := by
        rfl
  let hcommonSpace :
      aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U ⊓
          aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U = WCommon := by
    exact globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
  let targetColor :=
    globalBlockTwoToTwoScanCommonColorRight I I.regular.thin (x := x) (y := y) sourceIndex
  have htargetColorFunctional :
      targetColor.1 =
        Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin n → F2) => LocalFun S) hcommonSpace.symm)
          (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
            (fun j => boolF2Equiv (targetCoefficients j))) := by
    rw [htargetSemantic]
    have hspaceProof :
        hcommonSpace = globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y) :=
      Subsingleton.elim _ _
    rw [hspaceProof]
    have hscanFunctional :
        globalBlockTwoToTwoScanCommonFunctionRight I I.regular.thin
            (x := x) (y := y) sourceIndex =
        resLE hCommonJoint jointFunctional := by
      let hInf := globalBlockTwoToTwoCommonSpace_swap I (x := x) (y := y)
      have hcast :
          Equiv.cast
              (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInf)
            (resLE
              (inf_le_left :
                ((y.2.1 ⊔ I.inst.eqSpace x.1.1) ⊓
                  (x.2.1 ⊔ I.inst.eqSpace y.1.1)) ≤
                y.2.1 ⊔ I.inst.eqSpace x.1.1)
              jointFunctional) =
            resLE hCommonJoint jointFunctional := by
        exact resLE_equivCast_both hInf rfl
          (inf_le_left :
            ((y.2.1 ⊔ I.inst.eqSpace x.1.1) ⊓
              (x.2.1 ⊔ I.inst.eqSpace y.1.1)) ≤
            y.2.1 ⊔ I.inst.eqSpace x.1.1)
          hCommonJoint jointFunctional
      change
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInf)
          (resLE
            (inf_le_left :
              ((y.2.1 ⊔ I.inst.eqSpace x.1.1) ⊓
                (x.2.1 ⊔ I.inst.eqSpace y.1.1)) ≤
              y.2.1 ⊔ I.inst.eqSpace x.1.1)
            jointFunctional) =
        resLE hCommonJoint jointFunctional
      exact hcast
    have hscanFunctional' := congrArg
      (fun f : LocalFun WCommon =>
        Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)).symm) f)
      hscanFunctional
    change
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)).symm)
        (globalBlockTwoToTwoScanCommonFunctionRight I I.regular.thin
          (x := x) (y := y) sourceIndex) =
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)).symm)
        (resLE hCommonJoint jointFunctional)
    exact hscanFunctional'
  refine ⟨sourceIndex, targetCoefficients, targetIndex, targetColor, ?_, ?_,
    htargetIndexSome, hrawIndex, ?_, ?_⟩
  · have hsourceColor :
        ((globalBlockColorEquivFin y).symm sourceIndex).1 = sourceColor.1 := by
      exact congrArg Subtype.val
        ((globalBlockColorEquivFin y).symm_apply_apply sourceColor)
    change ((globalBlockColorEquivFin y).symm sourceIndex).1 = sourceColor.1
    exact hsourceColor
  · exact hscan
  · exact htargetColorFunctional
  · rfl

theorem rawTwoToTwoCommonSideColorIndexRight?_isSome_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (i : Fin (2 ^ ell)) :
    (rawTwoToTwoCommonSideColorIndexRight? T leftSourceBits rightSourceBits
      hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount i).isSome := by
  obtain ⟨_, _, targetIndex, _, _, _, _, hrawIndex, _, _⟩ :=
    rawTwoToTwoCommonSideColorIndexRight?_of_valid T hcard hthin hdegree
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport hrightCount hcommonCount i
  rw [hrawIndex]
  simp

/-- Assemble the raw left 2-to-2 projection entries when every entry has a common-side index. -/
def rawTwoToTwoCommonSideColorIndexLeftTable? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (leftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits leftSupport leftBits).length = 2 ^ ell)
    (commonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1)) :
    Option (Fin (2 ^ ell) → Fin (2 ^ (ell - 1))) := by
  let entries : Fin (2 ^ ell) → Option (Fin (2 ^ (ell - 1))) := fun i =>
    rawTwoToTwoCommonSideColorIndexLeft? T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits leftCount commonCount i
  let indices := ExecutableSourceEncoding.Raw.finList (2 ^ ell)
  exact if hentries : indices.all (fun i => (entries i).isSome) = true then
    some (fun i => (entries i).getD 0)
  else none

/-- Assemble the raw right 2-to-2 projection entries when every entry has a common-side index. -/
def rawTwoToTwoCommonSideColorIndexRightTable? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (rightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits rightSupport rightBits).length = 2 ^ ell)
    (commonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1)) :
    Option (Fin (2 ^ ell) → Fin (2 ^ (ell - 1))) := by
  let entries : Fin (2 ^ ell) → Option (Fin (2 ^ (ell - 1))) := fun i =>
    rawTwoToTwoCommonSideColorIndexRight? T leftSourceBits rightSourceBits
      leftSupport rightSupport leftBits rightBits rightCount commonCount i
  let indices := ExecutableSourceEncoding.Raw.finList (2 ^ ell)
  exact if hentries : indices.all (fun i => (entries i).isSome) = true then
    some (fun i => (entries i).getD 0)
  else none

theorem rawTwoToTwoCommonSideColorIndexLeftTableDirect_eq_of_card {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (leftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits leftSupport leftBits).length = 2 ^ ell)
    (commonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1)) :
    rawTwoToTwoCommonSideColorIndexLeftTableDirect? T leftSourceBits rightSourceBits
      leftBits rightBits =
      rawTwoToTwoCommonSideColorIndexLeftTable? T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits leftCount commonCount := by
  unfold rawTwoToTwoCommonSideColorIndexLeftTableDirect?
    rawTwoToTwoCommonSideColorIndexLeftTable?
  dsimp only
  simp only [rawTwoToTwoCommonSideColorIndexLeftDirect_eq_of_card T leftSourceBits
    rightSourceBits leftSupport rightSupport leftBits rightBits leftCount commonCount]

theorem rawTwoToTwoCommonSideColorIndexRightTableDirect_eq_of_card {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (leftBits rightBits : LocalSubspaceBitString k)
    (rightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits rightSupport rightBits).length = 2 ^ ell)
    (commonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits).length = 2 ^ (ell - 1)) :
    rawTwoToTwoCommonSideColorIndexRightTableDirect? T leftSourceBits rightSourceBits
      leftBits rightBits =
      rawTwoToTwoCommonSideColorIndexRightTable? T leftSourceBits rightSourceBits
        leftSupport rightSupport leftBits rightBits rightCount commonCount := by
  unfold rawTwoToTwoCommonSideColorIndexRightTableDirect?
    rawTwoToTwoCommonSideColorIndexRightTable?
  dsimp only
  simp only [rawTwoToTwoCommonSideColorIndexRightDirect_eq_of_card T leftSourceBits
    rightSourceBits leftSupport rightSupport leftBits rightBits rightCount commonCount]

theorem rawTwoToTwoCommonSideColorIndexLeftTable?_isSome_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1)) :
    (rawTwoToTwoCommonSideColorIndexLeftTable? T leftSourceBits rightSourceBits
      hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount).isSome := by
  classical
  unfold rawTwoToTwoCommonSideColorIndexLeftTable?
  dsimp only
  have hentries :
      (ExecutableSourceEncoding.Raw.finList (2 ^ ell)).all
          (fun i =>
            (rawTwoToTwoCommonSideColorIndexLeft? T leftSourceBits rightSourceBits
              hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount i).isSome) =
        true := by
    apply List.all_eq_true.mpr
    intro i _
    exact rawTwoToTwoCommonSideColorIndexLeft?_isSome_of_valid T hcard hthin hdegree
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport hleftCount hcommonCount i
  rw [dite_eq_left hentries]
  simp

theorem rawTwoToTwoCommonSideColorIndexRightTable?_isSome_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits rightSourceBits : Fin m → Bool)
    (leftBits rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1)) :
    (rawTwoToTwoCommonSideColorIndexRightTable? T leftSourceBits rightSourceBits
      hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount).isSome := by
  classical
  unfold rawTwoToTwoCommonSideColorIndexRightTable?
  dsimp only
  have hentries :
      (ExecutableSourceEncoding.Raw.finList (2 ^ ell)).all
          (fun i =>
            (rawTwoToTwoCommonSideColorIndexRight? T leftSourceBits rightSourceBits
              hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount i).isSome) =
        true := by
    apply List.all_eq_true.mpr
    intro i _
    exact rawTwoToTwoCommonSideColorIndexRight?_isSome_of_valid T hcard hthin hdegree
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport hrightCount hcommonCount i
  rw [dite_eq_left hentries]
  simp

/-- The scan order identifies `Fin (2 ^ ell)` with the coefficient tables that pass the side
restriction check, when the scan has length `2 ^ ell`. -/
noncomputable def rawBlockSpanSideColorCodeEquiv
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hcount :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell) :
    Fin (2 ^ ell) ≃
      {code : Fin (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits).length →
          Bool //
        rawBasisSideRestrictionCheck?
            (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)
            T sourceBits code = true} := by
  classical
  let basis := rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits
  let codes := rawBlockSpanSideColorCodes T sourceBits hsupport localBits
  have hnodup : codes.Nodup := by
    change ((rawBasisCoefficientCodes basis).filter
      (rawBasisSideRestrictionCheck? basis T sourceBits)).Nodup
    exact (rawBasisCoefficientCodes_nodup basis).filter _
  have hside_of_mem {code : Fin basis.length → Bool} (hmem : code ∈ codes) :
      rawBasisSideRestrictionCheck? basis T sourceBits code = true := by
    change code ∈
      (rawBasisCoefficientCodes basis).filter
        (rawBasisSideRestrictionCheck? basis T sourceBits) at hmem
    exact (List.mem_filter.mp hmem).2
  have hmemEquiv :
      {code : Fin basis.length → Bool // code ∈ codes} ≃
        {code : Fin basis.length → Bool //
          rawBasisSideRestrictionCheck? basis T sourceBits code = true} :=
    { toFun := fun code => ⟨code.1, hside_of_mem code.2⟩
      invFun := fun code =>
        ⟨code.1, by
          change code.1 ∈
            (rawBasisCoefficientCodes basis).filter
              (rawBasisSideRestrictionCheck? basis T sourceBits)
          apply List.mem_filter.mpr
          constructor
          · rw [← List.mem_toFinset, rawBasisCoefficientCodes_toFinset]
            exact Finset.mem_univ _
          · exact code.2⟩
      left_inv := by
        intro code
        rfl
      right_inv := by
        intro code
        rfl }
  have hcast : 2 ^ ell = codes.length := by
    simpa [codes] using hcount.symm
  exact (Equiv.cast (congrArg (fun q => Fin q) hcast)).trans
    ((hnodup.getEquiv codes).trans hmemEquiv)

/-- The scan order identifies `Fin (2 ^ ell)` with the linear functionals on the block span `W`
whose restriction to the equation space equals the equation-side values. -/
noncomputable def rawBlockSpanSideColorFunctionalEquiv
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hcount :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell)
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction
      (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits))) = W)
    (hbasis : ReducedBasis
      (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits))
    (hH : (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
      (bitsFinset sourceBits) ≤ W)
    (hcheck_iff : ∀ coefficients : Fin
        (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits).length → Bool,
      rawBasisSideRestrictionCheck?
          (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)
          T sourceBits coefficients = true ↔
        resLE hH
            (rawBasisFunctionalEquiv
              (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)
              W hspan hbasis (fun i => boolF2Equiv (coefficients i))) =
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
            (bitsFinset sourceBits)) :
    Fin (2 ^ ell) ≃
      {f : W →ₗ[F2] F2 //
        resLE hH f =
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
            (bitsFinset sourceBits)} := by
  classical
  let basis :=
    rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits
  let coefficientsEquiv :
      (Fin basis.length → Bool) ≃ (Fin basis.length → F2) :=
    Equiv.piCongrRight (fun _ => boolF2Equiv)
  let functionalEquiv : (Fin basis.length → F2) ≃ (W →ₗ[F2] F2) :=
    rawBasisFunctionalEquiv basis W hspan hbasis
  let codeEquiv := rawBlockSpanSideColorCodeEquiv T sourceBits hsupport localBits hcount
  let fiberEquiv :
      {code : Fin basis.length → Bool //
          rawBasisSideRestrictionCheck? basis T sourceBits code = true} ≃
        {f : W →ₗ[F2] F2 //
          resLE hH f =
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
              (bitsFinset sourceBits)} :=
    { toFun := fun code =>
        ⟨functionalEquiv (coefficientsEquiv code.1),
          (hcheck_iff code.1).1 code.2⟩
      invFun := fun f =>
        ⟨coefficientsEquiv.symm (functionalEquiv.symm f.1), by
          apply (hcheck_iff _).2
          change resLE hH
            (functionalEquiv
              (coefficientsEquiv
                (coefficientsEquiv.symm (functionalEquiv.symm f.1)))) =
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
              (bitsFinset sourceBits)
          rw [coefficientsEquiv.apply_symm_apply, functionalEquiv.apply_symm_apply]
          exact f.2⟩
      left_inv := by
        intro code
        apply Subtype.ext
        change coefficientsEquiv.symm
            (functionalEquiv.symm
              (functionalEquiv (coefficientsEquiv code.1))) = code.1
        rw [functionalEquiv.symm_apply_apply, coefficientsEquiv.symm_apply_apply]
      right_inv := by
        intro f
        apply Subtype.ext
        change functionalEquiv
            (coefficientsEquiv
              (coefficientsEquiv.symm (functionalEquiv.symm f.1))) = f.1
        rw [coefficientsEquiv.apply_symm_apply, functionalEquiv.apply_symm_apply] }
  exact codeEquiv.trans fiberEquiv

/-- The linear functionals on the span of a global block vertex that restrict to its equation-side
values are exactly its colors. -/
noncomputable def rawSideFunctionalFiberGlobalColorEquiv
    {ell k : ℕ}
    (I : BundledThreeLin)
    (x : GlobalBlockVertex I.inst ell k)
    (sourceBits : Fin I.m → Bool)
    (hxU : x.1.1 = bitsFinset sourceBits)
    (hH : I.inst.eqSpace (bitsFinset sourceBits) ≤ x.2.1) :
    {f : x.2.1 →ₗ[F2] F2 //
        resLE hH f = I.inst.eqFun (bitsFinset sourceBits)} ≃
      GlobalBlockColor x := by
  have hspace :
      I.inst.eqSpace (bitsFinset sourceBits) = I.inst.eqSpace x.1.1 :=
    congrArg I.inst.eqSpace hxU.symm
  have hside : I.inst.eqSpace x.1.1 ≤ x.2.1 := by
    simpa only [I.inst.sideCondition_H] using (blockVertex_side_le x.2)
  have htransport (f : LocalFun x.2.1) :
      Equiv.cast (congrArg
          (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hspace)
        (resLE hH f) = resLE hside f := by
    simpa using KMS.OuterPoints.resLE_equivCast_both hspace rfl hH hside f
  have hEqFun :
      Equiv.cast (congrArg
          (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hspace)
        (I.inst.eqFun (bitsFinset sourceBits)) = I.inst.eqFun x.1.1 := by
    have hEqFunTransport :
        ∀ {U U' : Finset (Fin I.m)} (h : U = U'),
          Equiv.cast (congrArg
              (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
              (congrArg I.inst.eqSpace h))
            (I.inst.eqFun U) = I.inst.eqFun U' := by
      intro U U' h
      cases h
      rfl
    exact hEqFunTransport hxU.symm
  refine
    { toFun := fun f =>
        ⟨f.1, ?_⟩
      invFun := fun f =>
        ⟨f.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change resLE (blockVertex_side_le x.2) f.1 = I.inst.eqFun x.1.1
    have h := f.2
    have hsideValue : resLE hside f.1 = I.inst.eqFun x.1.1 :=
      (htransport f.1).symm.trans ((congrArg _ h).trans hEqFun)
    simpa only [DKKMS.ThreeLin.sideCondition, Subsingleton.elim] using hsideValue
  · have h := f.2
    apply (Equiv.cast (congrArg
      (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hspace)).injective
    change resLE (blockVertex_side_le x.2) f.1 = I.inst.eqFun x.1.1 at h
    have hsideValue : resLE hside f.1 = I.inst.eqFun x.1.1 := by
      simpa only [DKKMS.ThreeLin.sideCondition, Subsingleton.elim] using h
    exact (htransport f.1).trans (hsideValue.trans hEqFun.symm)
  · intro f
    rfl
  · intro f
    rfl

/-- The scan order identifies `Fin (2 ^ ell)` with the colors of the global block vertex `x` whose
span is the raw block span. -/
noncomputable def rawBlockSpanSideColorGlobalEquiv
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hcount :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell)
    (x : GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k)
    (hxU : x.1.1 = bitsFinset sourceBits)
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction
      (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits))) = x.2.1)
    (hbasis : ReducedBasis
      (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits))
    (hH : (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
      (bitsFinset sourceBits) ≤ x.2.1)
    (hcheck_iff : ∀ coefficients : Fin
        (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits).length → Bool,
      rawBasisSideRestrictionCheck?
          (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)
          T sourceBits coefficients = true ↔
        resLE hH
            (rawBasisFunctionalEquiv
              (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)
              x.2.1 hspan hbasis (fun i => boolF2Equiv (coefficients i))) =
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
            (bitsFinset sourceBits)) :
    Fin (2 ^ ell) ≃ GlobalBlockColor x :=
  (rawBlockSpanSideColorFunctionalEquiv T hcard hthin hdegree sourceBits hsupport localBits
    hcount x.2.1 hspan hbasis hH hcheck_iff).trans
    (rawSideFunctionalFiberGlobalColorEquiv (ell := ell) (k := k)
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
      x sourceBits hxU hH)

theorem rawBlockSpanSideColorGlobalEquiv_apply_codeAt
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (hcount :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell)
    (x : GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k)
    (hxU : x.1.1 = bitsFinset sourceBits)
    (hspan : Submodule.span F2 (Set.range (basisVectorFunction
      (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits))) = x.2.1)
    (hbasis : ReducedBasis
      (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits))
    (hH : (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
      (bitsFinset sourceBits) ≤ x.2.1)
    (hcheck_iff : ∀ coefficients : Fin
        (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits).length → Bool,
      rawBasisSideRestrictionCheck?
          (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)
          T sourceBits coefficients = true ↔
        resLE hH
            (rawBasisFunctionalEquiv
              (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)
              x.2.1 hspan hbasis (fun i => boolF2Equiv (coefficients i))) =
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqFun
            (bitsFinset sourceBits))
    (i : Fin (2 ^ ell)) :
    (rawBlockSpanSideColorGlobalEquiv T hcard hthin hdegree sourceBits hsupport localBits
      hcount x hxU hspan hbasis hH hcheck_iff i).1 =
      rawBasisFunctionalEquiv
        (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)
        x.2.1 hspan hbasis
        (fun j => boolF2Equiv
          (rawBlockSpanSideColorCodeAt T sourceBits hsupport localBits hcount i j)) := by
  simp only [rawBlockSpanSideColorGlobalEquiv]
  change
    (rawBlockSpanSideColorFunctionalEquiv T hcard hthin hdegree sourceBits hsupport localBits
      hcount x.2.1 hspan hbasis hH hcheck_iff i).1 = _
  unfold rawBlockSpanSideColorFunctionalEquiv
  simp only [Equiv.trans_apply]
  change
    rawBasisFunctionalEquiv
        (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)
        x.2.1 hspan hbasis
        ((Equiv.piCongrRight (fun _ => boolF2Equiv))
          ((rawBlockSpanSideColorCodeEquiv T sourceBits hsupport localBits hcount i).1)) = _
  refine congrArg (rawBasisFunctionalEquiv _ _ _ _) (funext fun j => ?_)
  simp only [Equiv.piCongrRight_apply]
  change
    boolF2Equiv
        ((rawBlockSpanSideColorCodeEquiv T sourceBits hsupport localBits hcount i).1 j) =
      boolF2Equiv (rawBlockSpanSideColorCodeAt T sourceBits hsupport localBits hcount i j)
  apply congrArg boolF2Equiv
  unfold rawBlockSpanSideColorCodeEquiv
  simp only [Equiv.trans_apply]
  unfold List.Nodup.getEquiv
  dsimp
  have cast_val {a b : ℕ} (h : a = b) (i : Fin a) :
      (↑(cast (congrArg (fun q => Fin q) h) i) : Nat) = i.1 := by
    cases h
    rfl
  have hindices :
      cast (congrArg (fun q => Fin q) hcount.symm) i =
        (⟨i.1, by rw [hcount]; exact i.2⟩ :
          Fin (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length) := by
    apply Fin.ext
    exact cast_val hcount.symm i
  unfold rawBlockSpanSideColorCodeAt
  rw [hindices]
  rfl

/-- The scan order identifies `Fin (2 ^ ell)` with the colors of the global block vertex decoded
from a valid raw candidate. -/
noncomputable def rawBlockSpanSideColorGlobalEquivOfValid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (localBits : LocalSubspaceBitString k)
    (hheader : rawLegitimateHeader? T k sourceBits = true)
    (hvalid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (hcount :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell) :
    Fin (2 ^ ell) ≃ GlobalBlockColor
      (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits hheader hvalid) := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let hUraw : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard sourceBits).1 hheader
  let hU : bitsFinset sourceBits ∈ legitTuples I.inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hUraw
  let x := rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits hheader hvalid
  have hxU : x.1.1 = bitsFinset sourceBits := by
    dsimp [x, rawCandidateVertexOfValid]
    rfl
  let basis :=
    rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits
  have hspan :
      Submodule.span F2 (Set.range (basisVectorFunction basis)) = x.2.1 := by
    have hrowSpan := rawBlockSpanBasisRowsOfCard_span T hcard hthin hdegree
      sourceBits hUraw hsupport localBits sourceBits
    have hdecode : localSubspaceDecodeToAmbient I hU localBits = x.2.1 := by
      dsimp [x, rawCandidateVertexOfValid]
    have hside : I.inst.eqSpace (bitsFinset sourceBits) ≤ x.2.1 := by
      simpa [I, x, rawCandidateVertexOfValid, DKKMS.ThreeLin.sideCondition_H] using
        (blockVertex_side_le x.2)
    dsimp [basis]
    rw [← rowSpan_pivotVectors_eq_span_basisVectorFunction]
    have hrowSpan' :
        rowSpan (pivotVectors
          (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)) =
        localSubspaceDecodeToAmbient I hU localBits ⊔
          I.inst.eqSpace (bitsFinset sourceBits) := by
      simpa [I, hU] using hrowSpan
    rw [hrowSpan', hdecode]
    exact sup_eq_left.mpr hside
  have hbasis : ReducedBasis basis := by
    exact reducedBasis_reduceRows _
  have hH : I.inst.eqSpace (bitsFinset sourceBits) ≤ x.2.1 := by
    simpa [I, x, rawCandidateVertexOfValid, DKKMS.ThreeLin.sideCondition_H] using
      (blockVertex_side_le x.2)
  have hvars : ∀ e : Fin m, T.vars e = fromF2 (I.inst.eqVec e) := by
    intro e
    simpa [I] using (rawEquationRow_eq_semantic T hcard hthin hdegree e)
  have hrhs : ∀ e : Fin m, boolF2Equiv (T.rhs e) = I.inst.rhs e := by
    intro e
    rfl
  have hrow : ∀ e : Fin m, sourceBits e = true →
      toF2 (T.vars e) ∈ x.2.1 := by
    intro e he
    rw [← hspan, ← rowSpan_pivotVectors_eq_span_basisVectorFunction basis]
    exact rawBlockSpanBasisRowsOfCard_row_mem T sourceBits sourceBits hsupport localBits e he
  have hcombination : ∀ e : Fin m, sourceBits e = true →
      ∃ coordinates, rawBasisCombination basis coordinates = T.vars e := by
    intro e he
    apply rawBasisCombination_exists_of_rowSpan
    simpa [basis] using
      (rawBlockSpanBasisRowsOfCard_row_mem T sourceBits sourceBits hsupport localBits e he)
  have hcheck_iff : ∀ coefficients : Fin basis.length → Bool,
      rawBasisSideRestrictionCheck? basis T sourceBits coefficients = true ↔
        resLE hH
            (rawBasisFunctionalEquiv basis x.2.1 hspan hbasis
              (fun i => boolF2Equiv (coefficients i))) =
          I.inst.eqFun (bitsFinset sourceBits) := by
    intro coefficients
    exact rawBasisSideRestrictionCheck?_iff_functional_side I basis x.2.1 hspan hbasis
      T sourceBits hU hH hvars hrhs hrow hcombination coefficients
  exact rawBlockSpanSideColorGlobalEquiv T hcard hthin hdegree sourceBits hsupport localBits
    hcount x hxU hspan hbasis hH (by
      intro coefficients
      simpa [basis, I] using hcheck_iff coefficients)

theorem rawBlockSpanSideColorGlobalEquivOfValid_apply_codeAt
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (localBits : LocalSubspaceBitString k)
    (hheader : rawLegitimateHeader? T k sourceBits = true)
    (hvalid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (hcount :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell)
    (i : Fin (2 ^ ell)) :
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree sourceBits localBits
      hheader hvalid hsupport hcount i).1 =
      rawBasisFunctionalEquiv
        (rawBlockSpanBasisRowsOfCard T sourceBits hsupport localBits sourceBits)
        (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits hheader hvalid).2.1
        (rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree sourceBits localBits
          hheader hvalid hsupport)
        (reducedBasis_reduceRows _)
        (fun j => boolF2Equiv
          (rawBlockSpanSideColorCodeAt T sourceBits hsupport localBits hcount i j)) := by
  unfold rawBlockSpanSideColorGlobalEquivOfValid
  dsimp
  apply rawBlockSpanSideColorGlobalEquiv_apply_codeAt

/-- The pair of 2-to-2 projections `Fin (2 ^ ell) → Fin (2 ^ (ell - 1))` of the edge between two
valid raw candidates that pass the raw 2-to-2 rank test, computed from the raw scans and
expressed in the vertices' `Fin` labelings; `none` if some table entry is missing. -/
noncomputable def rawTwoToTwoColorIndexFixed?
    {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (ell : ℕ) (hell : 1 ≤ ell)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (hTwoRaw : rawTwoToTwoRankTestOfCard T leftSourceBits leftBits
      rightSourceBits rightBits = true) :
    Option ((Fin (2 ^ ell) → Fin (2 ^ (ell - 1))) ×
      (Fin (2 ^ ell) → Fin (2 ^ (ell - 1)))) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  let hleftDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let hrightDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  let hTwo : blockTwoToTwo x.2 y.2 := by
    apply (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
      leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
      (by simpa [x] using hleftDecode) (by simpa [y] using hrightDecode)).1
    exact hTwoRaw
  let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid hleftSupport hleftCount).trans
      (globalBlockColorEquivFin x)
  let targetSourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid hrightSupport hrightCount).trans
      (globalBlockColorEquivFin y)
  let commonEquiv : Fin (2 ^ (ell - 1)) ≃ Fin (2 ^ (ell - 1)) :=
    (rawTwoToTwoCommonSideColorEquivOfValid T hcard hthin hdegree hell
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport hcommonCount hTwoRaw).trans
      (aVertexCommonSideColorEquivFin I.regular.thin (globalBlockWitness x)
        (globalBlockWitness y) hell (globalBlockWitness_twoToTwo hTwo))
  exact match rawTwoToTwoCommonSideColorIndexLeftTable? T leftSourceBits rightSourceBits
      hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount,
    rawTwoToTwoCommonSideColorIndexRightTable? T leftSourceBits rightSourceBits
      hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount with
  | some leftTable, some rightTable =>
      some
        (fun i => commonEquiv (leftTable (sourceEquiv.symm i)),
         fun j => commonEquiv (rightTable (targetSourceEquiv.symm j)))
  | some _, none => none
  | none, some _ => none
  | none, none => none

/-- On valid raw candidates that pass the 2-to-2 rank test, the raw computation of the two
projections returns the semantic projections `globalBlockTwoToTwoScanFunctionLeft` and
`globalBlockTwoToTwoScanFunctionRight`. -/
theorem rawTwoToTwoColorIndexFixed?_eq_some_of_valid
    {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (ell : ℕ) (hell : 1 ≤ ell)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (hTwoRaw : rawTwoToTwoRankTestOfCard T leftSourceBits leftBits
      rightSourceBits rightBits = true) :
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    let x := rawCandidateVertexOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid
    let hTwo : blockTwoToTwo x.2 y.2 :=
      (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
        leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
        (rawCandidateVertexOfValid_decode T hcard hthin hdegree leftSourceBits leftBits
          hleftHeader hleftValid)
        (rawCandidateVertexOfValid_decode T hcard hthin hdegree rightSourceBits rightBits
          hrightHeader hrightValid)).1 hTwoRaw
    rawTwoToTwoColorIndexFixed? T hcard hthin hdegree ell hell leftSourceBits leftBits
      rightSourceBits rightBits hleftHeader hleftValid hrightHeader hrightValid
      hleftSupport hrightSupport hleftCount hrightCount hcommonCount hTwoRaw =
      some
        (globalBlockTwoToTwoScanFunctionLeft I I.regular.thin hell hTwo,
         globalBlockTwoToTwoScanFunctionRight I I.regular.thin hell hTwo) := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  let hleftDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let hrightDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  let hTwo : blockTwoToTwo x.2 y.2 := by
    apply (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
      leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
      (by simpa [x] using hleftDecode) (by simpa [y] using hrightDecode)).1
    exact hTwoRaw
  let sourceRawEquiv : Fin (2 ^ ell) ≃ GlobalBlockColor x :=
    rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree leftSourceBits leftBits
      hleftHeader hleftValid hleftSupport hleftCount
  let targetRawEquiv : Fin (2 ^ ell) ≃ GlobalBlockColor y :=
    rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree rightSourceBits rightBits
      hrightHeader hrightValid hrightSupport hrightCount
  let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    sourceRawEquiv.trans (globalBlockColorEquivFin x)
  let targetSourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    targetRawEquiv.trans (globalBlockColorEquivFin y)
  let a := globalBlockWitness
    (rawCandidateVertexOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid)
  let b := globalBlockWitness
    (rawCandidateVertexOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid)
  let commonBasis := rawBasisIntersectionBasis
    (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits)
    (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits)
  let S : Submodule F2 (Fin n → F2) := aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U
  let WCommon : Submodule F2 (Fin n → F2) := (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
    (y.2.1 ⊔ I.inst.eqSpace x.1.1)
  have hspanSemantic :
      Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = S := by
    dsimp [a, b, commonBasis, S]
    exact rawTwoToTwoCommonSideColorBasis_span_eq_valid T hcard hthin hdegree
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport
  have hcommonBasis : ReducedBasis commonBasis := by
    exact rawBasisIntersectionBasis_reduced
      (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits rightSourceBits)
      (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits leftSourceBits)
  have hcommonSpace : S = WCommon := by
    dsimp [S, WCommon, a, b]
    exact globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
  have hspan :
      Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = WCommon := by
    exact hspanSemantic.trans hcommonSpace
  let rawCodeEquiv := rawTwoToTwoCommonSideColorCodeEquiv T leftSourceBits rightSourceBits
    hleftSupport hrightSupport leftBits rightBits hcommonCount
  let commonRawEquiv : Fin (2 ^ (ell - 1)) ≃ aVertexCommonSideColor a b :=
    rawTwoToTwoCommonSideColorEquivOfValid T hcard hthin hdegree hell
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport hcommonCount hTwoRaw
  let commonFinEquiv :=
    aVertexCommonSideColorEquivFin I.regular.thin a b hell
      (globalBlockWitness_twoToTwo hTwo)
  let commonEquiv := commonRawEquiv.trans commonFinEquiv
  have hrawBasisTransport :
      ∀ {R R' : Submodule F2 (Fin n → F2)}
        (h : R = R')
        (hR : Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = R)
        (hR' : Submodule.span F2 (Set.range (basisVectorFunction commonBasis)) = R')
        (f : Fin commonBasis.length → F2),
        Equiv.cast
            (congrArg (fun Q : Submodule F2 (Fin n → F2) => LocalFun Q) h.symm)
            (rawBasisFunctionalEquiv commonBasis R' hR' hcommonBasis f) =
          rawBasisFunctionalEquiv commonBasis R hR hcommonBasis f := by
    intro R R' h hR hR' f
    cases h
    rfl
  have hcommonColor_of_index :
      ∀ (targetCoefficients : Fin commonBasis.length → Bool)
        (targetIndex : Fin (2 ^ (ell - 1)))
        (targetColor : aVertexCommonSideColor a b),
        rawTwoToTwoCommonSideColorCodeIndex? T leftSourceBits rightSourceBits
            hleftSupport hrightSupport leftBits rightBits hcommonCount targetCoefficients =
          some targetIndex →
        targetColor.1 =
          Equiv.cast
            (congrArg (fun R : Submodule F2 (Fin n → F2) => LocalFun R)
              hcommonSpace.symm)
            (rawBasisFunctionalEquiv commonBasis WCommon hspan hcommonBasis
              (fun j => boolF2Equiv (targetCoefficients j))) →
        commonRawEquiv targetIndex = targetColor := by
    intro targetCoefficients targetIndex targetColor htargetIndex htargetColor
    apply Subtype.ext
    have htargetCode := rawTwoToTwoCommonSideColorCodeAt_eq_of_index_some T
      leftSourceBits rightSourceBits hleftSupport hrightSupport leftBits rightBits
      hcommonCount targetCoefficients targetIndex htargetIndex
    have hcodeEquiv :
        (rawCodeEquiv targetIndex).1 =
          rawTwoToTwoCommonSideColorCodeAt T leftSourceBits rightSourceBits
            hleftSupport hrightSupport leftBits rightBits hcommonCount targetIndex := by
      simpa [rawCodeEquiv] using
        (rawTwoToTwoCommonSideColorCodeEquiv_apply_codeAt T leftSourceBits rightSourceBits
          hleftSupport hrightSupport leftBits rightBits hcommonCount targetIndex)
    have hrawTarget :
        (commonRawEquiv targetIndex).1 =
          rawBasisFunctionalEquiv commonBasis S hspanSemantic hcommonBasis
            (fun j => boolF2Equiv ((rawCodeEquiv targetIndex).1 j)) := by
      dsimp [commonRawEquiv, rawCodeEquiv, commonBasis, S]
      exact rawTwoToTwoCommonSideColorEquivOfValid_apply_code T hcard hthin hdegree hell
        leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
        hrightHeader hrightValid hleftSupport hrightSupport hcommonCount hTwoRaw targetIndex
    have hcoeff :
        (fun j => boolF2Equiv ((rawCodeEquiv targetIndex).1 j)) =
          (fun j => boolF2Equiv (targetCoefficients j)) := by
      funext j
      rw [hcodeEquiv, htargetCode]
    have hrawTarget' :
        (commonRawEquiv targetIndex).1 =
          rawBasisFunctionalEquiv commonBasis S hspanSemantic hcommonBasis
            (fun j => boolF2Equiv (targetCoefficients j)) := by
      exact hrawTarget.trans (congrArg
        (rawBasisFunctionalEquiv commonBasis S hspanSemantic hcommonBasis) hcoeff)
    have htargetCore :
        targetColor.1 =
          rawBasisFunctionalEquiv commonBasis S hspanSemantic hcommonBasis
            (fun j => boolF2Equiv (targetCoefficients j)) := by
      exact htargetColor.trans (hrawBasisTransport hcommonSpace hspanSemantic hspan
        (fun j => boolF2Equiv (targetCoefficients j)))
    exact hrawTarget'.trans htargetCore.symm
  have hpointLeft (i : Fin (2 ^ ell)) :
      commonEquiv
          ((rawTwoToTwoCommonSideColorIndexLeft? T leftSourceBits rightSourceBits
            hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount i).getD 0) =
        globalBlockTwoToTwoScanFunctionLeft I I.regular.thin hell hTwo (sourceEquiv i) := by
    obtain ⟨sourceIndex, targetCoefficients, targetIndex, targetColor, hsourceIndex,
      _, htargetIndex, hrawIndex, htargetColor, htargetMap⟩ :=
      rawTwoToTwoCommonSideColorIndexLeft?_of_valid T hcard hthin hdegree
        leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
        hrightHeader hrightValid hleftSupport hrightSupport hleftCount hcommonCount i
    have hsourceColor : sourceRawEquiv i =
        (globalBlockColorEquivFin x).symm sourceIndex := by
      apply Subtype.ext
      have hrawSource :
          (sourceRawEquiv i).1 =
            rawBasisFunctionalEquiv
              (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits leftSourceBits)
              x.2.1
              (rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree
                leftSourceBits leftBits hleftHeader hleftValid hleftSupport)
              (reducedBasis_reduceRows _)
              (fun j => boolF2Equiv
                (rawBlockSpanSideColorCodeAt T leftSourceBits hleftSupport leftBits hleftCount i j)) := by
        simpa [sourceRawEquiv, I, x] using
          (rawBlockSpanSideColorGlobalEquivOfValid_apply_codeAt T hcard hthin hdegree
            leftSourceBits leftBits hleftHeader hleftValid hleftSupport hleftCount i)
      have hsourceCore :
          ((globalBlockColorEquivFin x).symm sourceIndex).1 =
            rawBasisFunctionalEquiv
              (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits leftSourceBits)
              x.2.1
              (rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree
                leftSourceBits leftBits hleftHeader hleftValid hleftSupport)
              (reducedBasis_reduceRows _)
              (fun j => boolF2Equiv
                (rawBlockSpanSideColorCodeAt T leftSourceBits hleftSupport leftBits hleftCount i j)) := by
        simpa [I, x] using hsourceIndex
      exact hrawSource.trans hsourceCore.symm
    have hsourceEquiv : sourceEquiv i = sourceIndex := by
      dsimp [sourceEquiv]
      rw [hsourceColor]
      exact (globalBlockColorEquivFin x).apply_symm_apply sourceIndex
    have htargetColorEq : commonRawEquiv targetIndex = targetColor :=
      hcommonColor_of_index targetCoefficients targetIndex targetColor htargetIndex (by
        convert htargetColor using 1; rfl)
    have htargetEquiv : commonEquiv targetIndex = commonFinEquiv targetColor := by
      change commonFinEquiv (commonRawEquiv targetIndex) = commonFinEquiv targetColor
      rw [htargetColorEq]
    have htargetMap' :
        commonFinEquiv targetColor =
          globalBlockTwoToTwoScanFunctionLeft I I.regular.thin hell hTwo sourceIndex := by
      unfold globalBlockTwoToTwoScanFunctionLeft
      have htargetMap'' : targetColor =
          globalBlockTwoToTwoScanCommonColorLeft I I.regular.thin
            (x := x) (y := y) sourceIndex := by
        simpa [I, x, y, hTwo] using htargetMap
      rw [htargetMap'']
    rw [hrawIndex]
    simp only [Option.getD_some]
    rw [htargetEquiv, htargetMap', hsourceEquiv]
  have hpointRight (i : Fin (2 ^ ell)) :
      commonEquiv
          ((rawTwoToTwoCommonSideColorIndexRight? T leftSourceBits rightSourceBits
            hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount i).getD 0) =
        globalBlockTwoToTwoScanFunctionRight I I.regular.thin hell hTwo (targetSourceEquiv i) := by
    obtain ⟨sourceIndex, targetCoefficients, targetIndex, targetColor, hsourceIndex,
      _, htargetIndex, hrawIndex, htargetColor, htargetMap⟩ :=
      rawTwoToTwoCommonSideColorIndexRight?_of_valid T hcard hthin hdegree
        leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
        hrightHeader hrightValid hleftSupport hrightSupport hrightCount hcommonCount i
    have hsourceColor : targetRawEquiv i =
        (globalBlockColorEquivFin y).symm sourceIndex := by
      apply Subtype.ext
      have hrawSource :
          (targetRawEquiv i).1 =
            rawBasisFunctionalEquiv
              (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits rightSourceBits)
              y.2.1
              (rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree
                rightSourceBits rightBits hrightHeader hrightValid hrightSupport)
              (reducedBasis_reduceRows _)
              (fun j => boolF2Equiv
                (rawBlockSpanSideColorCodeAt T rightSourceBits hrightSupport rightBits hrightCount i j)) := by
        simpa [targetRawEquiv, I, y] using
          (rawBlockSpanSideColorGlobalEquivOfValid_apply_codeAt T hcard hthin hdegree
            rightSourceBits rightBits hrightHeader hrightValid hrightSupport hrightCount i)
      have hsourceCore :
          ((globalBlockColorEquivFin y).symm sourceIndex).1 =
            rawBasisFunctionalEquiv
              (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits rightSourceBits)
              y.2.1
              (rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree
                rightSourceBits rightBits hrightHeader hrightValid hrightSupport)
              (reducedBasis_reduceRows _)
              (fun j => boolF2Equiv
                (rawBlockSpanSideColorCodeAt T rightSourceBits hrightSupport rightBits hrightCount i j)) := by
        simpa [I, y] using hsourceIndex
      exact hrawSource.trans hsourceCore.symm
    have hsourceEquiv : targetSourceEquiv i = sourceIndex := by
      dsimp [targetSourceEquiv]
      rw [hsourceColor]
      exact (globalBlockColorEquivFin y).apply_symm_apply sourceIndex
    have htargetColorEq : commonRawEquiv targetIndex = targetColor :=
      hcommonColor_of_index targetCoefficients targetIndex targetColor htargetIndex (by
        convert htargetColor using 1; rfl)
    have htargetEquiv : commonEquiv targetIndex = commonFinEquiv targetColor := by
      dsimp [commonEquiv]
      rw [htargetColorEq]
    have htargetMap' :
        commonFinEquiv targetColor =
          globalBlockTwoToTwoScanFunctionRight I I.regular.thin hell hTwo sourceIndex := by
      unfold globalBlockTwoToTwoScanFunctionRight
      have htargetMap'' : targetColor =
          globalBlockTwoToTwoScanCommonColorRight I I.regular.thin
            (x := x) (y := y) sourceIndex := by
        simpa [I, x, y, hTwo] using htargetMap
      rw [htargetMap'']
    rw [hrawIndex]
    simp only [Option.getD_some]
    rw [htargetEquiv, htargetMap', hsourceEquiv]
  have hleftEntries :
      (ExecutableSourceEncoding.Raw.finList (2 ^ ell)).all
          (fun i =>
            (rawTwoToTwoCommonSideColorIndexLeft? T leftSourceBits rightSourceBits
              hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount i).isSome) =
        true := by
    apply List.all_eq_true.mpr
    intro i _
    exact rawTwoToTwoCommonSideColorIndexLeft?_isSome_of_valid T hcard hthin hdegree
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport hleftCount hcommonCount i
  have hrightEntries :
      (ExecutableSourceEncoding.Raw.finList (2 ^ ell)).all
          (fun i =>
            (rawTwoToTwoCommonSideColorIndexRight? T leftSourceBits rightSourceBits
              hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount i).isSome) =
        true := by
    apply List.all_eq_true.mpr
    intro i _
    exact rawTwoToTwoCommonSideColorIndexRight?_isSome_of_valid T hcard hthin hdegree
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport hrightCount hcommonCount i
  have hleftTable :
      rawTwoToTwoCommonSideColorIndexLeftTable? T leftSourceBits rightSourceBits
          hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount =
        some (fun i =>
          (rawTwoToTwoCommonSideColorIndexLeft? T leftSourceBits rightSourceBits
            hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount i).getD 0) := by
    unfold rawTwoToTwoCommonSideColorIndexLeftTable?
    dsimp only
    rw [dite_eq_left hleftEntries]
  have hrightTable :
      rawTwoToTwoCommonSideColorIndexRightTable? T leftSourceBits rightSourceBits
          hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount =
        some (fun i =>
          (rawTwoToTwoCommonSideColorIndexRight? T leftSourceBits rightSourceBits
            hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount i).getD 0) := by
    unfold rawTwoToTwoCommonSideColorIndexRightTable?
    dsimp only
    rw [dite_eq_left hrightEntries]
  unfold rawTwoToTwoColorIndexFixed?
  dsimp only
  rw [hleftTable, hrightTable]
  simp only [Option.some.injEq]
  apply Prod.ext
  · funext i
    let rawIndex := sourceEquiv.symm i
    have h := hpointLeft rawIndex
    simpa [rawIndex, sourceEquiv, sourceRawEquiv, commonEquiv, commonRawEquiv,
      commonFinEquiv, a, b, I, x, y] using h
  · funext i
    let rawIndex := targetSourceEquiv.symm i
    have h := hpointRight rawIndex
    simpa [rawIndex, targetSourceEquiv, targetRawEquiv, commonEquiv, commonRawEquiv,
      commonFinEquiv, a, b, I, x, y] using h

/-- The 1-to-1 map `Fin (2 ^ ell) → Fin (2 ^ ell)` between two valid raw candidates, computed from
the raw scans and expressed in the vertices' `Fin` labelings; `none` if some table entry is
missing. -/
noncomputable def rawOneToOneColorIndexFixed?
    {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (ell : ℕ)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell) :
    Option (Fin (2 ^ ell) → Fin (2 ^ ell)) := by
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree leftSourceBits leftBits
      hleftHeader hleftValid hleftSupport hleftCount).trans
      (globalBlockColorEquivFin x)
  let targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree rightSourceBits rightBits
      hrightHeader hrightValid hrightSupport hrightCount).trans
      (globalBlockColorEquivFin y)
  exact (rawOneToOneColorIndexTable? T leftSourceBits rightSourceBits hleftSupport hrightSupport
    leftBits rightBits hleftCount hrightCount).map (fun table i =>
      targetEquiv (table (sourceEquiv.symm i)))

/-- On valid raw candidates that pass the 1-to-1 rank test, the raw computation of the 1-to-1 map
returns the semantic map `globalBlockOneToOneScanFunction`. -/
theorem rawOneToOneColorIndexFixed?_eq_some_of_valid
    {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (ell : ℕ)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hOneRaw : rawOneToOneRankTestOfCard T leftSourceBits leftBits
      rightSourceBits rightBits = true) :
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    let x := rawCandidateVertexOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid
    let hOne : blockOneToOne x.2 y.2 :=
      rawOneToOneRankTestOfCard_valid_blockOneToOne T hcard hthin hdegree
        leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
        hrightHeader hrightValid hOneRaw
    rawOneToOneColorIndexFixed? T hcard hthin hdegree ell leftSourceBits leftBits
      rightSourceBits rightBits hleftHeader hleftValid hrightHeader hrightValid
      hleftSupport hrightSupport hleftCount hrightCount =
      some (fun i =>
        globalBlockOneToOneScanFunction I I.regular.thin hOne i) := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  let hOne : blockOneToOne x.2 y.2 :=
    rawOneToOneRankTestOfCard_valid_blockOneToOne T hcard hthin hdegree
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hOneRaw
  let sourceRawEquiv : Fin (2 ^ ell) ≃ GlobalBlockColor x :=
    rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree leftSourceBits leftBits
      hleftHeader hleftValid hleftSupport hleftCount
  let targetRawEquiv : Fin (2 ^ ell) ≃ GlobalBlockColor y :=
    rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree rightSourceBits rightBits
      hrightHeader hrightValid hrightSupport hrightCount
  let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    sourceRawEquiv.trans (globalBlockColorEquivFin x)
  let targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    targetRawEquiv.trans (globalBlockColorEquivFin y)
  have hentries :
      (ExecutableSourceEncoding.Raw.finList (2 ^ ell)).all
          (fun i =>
            (rawOneToOneColorIndex? T leftSourceBits rightSourceBits hleftSupport hrightSupport
              leftBits rightBits hleftCount hrightCount i).isSome) = true := by
    apply List.all_eq_true.mpr
    intro i _
    exact rawOneToOneColorIndex?_isSome_of_valid T hcard hthin hdegree
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport hleftCount hrightCount hOneRaw i
  have htable :
      rawOneToOneColorIndexTable? T leftSourceBits rightSourceBits hleftSupport hrightSupport
          leftBits rightBits hleftCount hrightCount =
        some (fun i =>
          (rawOneToOneColorIndex? T leftSourceBits rightSourceBits hleftSupport hrightSupport
            leftBits rightBits hleftCount hrightCount i).getD 0) := by
    unfold rawOneToOneColorIndexTable?
    dsimp only
    rw [dite_eq_left hentries]
  have hpoint (i : Fin (2 ^ ell)) :
      targetEquiv
          ((rawOneToOneColorIndex? T leftSourceBits rightSourceBits hleftSupport hrightSupport
            leftBits rightBits hleftCount hrightCount i).getD 0) =
        globalBlockOneToOneScanFunction I I.regular.thin hOne (sourceEquiv i) := by
    obtain ⟨sourceIndex, targetCoefficients, targetIndex, targetColor, hsourceIndex,
      hscan, htargetIndex, hrawIndex, htargetColor, htargetMap⟩ :=
      rawOneToOneColorIndex?_of_valid T hcard hthin hdegree leftSourceBits rightSourceBits
        leftBits rightBits hleftHeader hleftValid hrightHeader hrightValid hleftSupport
        hrightSupport hleftCount hrightCount hOneRaw i
    have hsourceColor : sourceRawEquiv i =
        (globalBlockColorEquivFin x).symm sourceIndex := by
      apply Subtype.ext
      have hrawSource :
          (sourceRawEquiv i).1 =
            rawBasisFunctionalEquiv
              (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits leftSourceBits)
              x.2.1
              (rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree
                leftSourceBits leftBits hleftHeader hleftValid hleftSupport)
              (reducedBasis_reduceRows _)
              (fun j => boolF2Equiv
                (rawBlockSpanSideColorCodeAt T leftSourceBits hleftSupport leftBits hleftCount i j)) := by
        simpa [sourceRawEquiv, x] using
          (rawBlockSpanSideColorGlobalEquivOfValid_apply_codeAt T hcard hthin hdegree
            leftSourceBits leftBits hleftHeader hleftValid hleftSupport hleftCount i)
      have hsourceCore :
          ((globalBlockColorEquivFin x).symm sourceIndex).1 =
            rawBasisFunctionalEquiv
              (rawBlockSpanBasisRowsOfCard T leftSourceBits hleftSupport leftBits leftSourceBits)
              x.2.1
              (rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree
                leftSourceBits leftBits hleftHeader hleftValid hleftSupport)
              (reducedBasis_reduceRows _)
              (fun j => boolF2Equiv
                (rawBlockSpanSideColorCodeAt T leftSourceBits hleftSupport leftBits hleftCount i j)) := by
        simpa [x] using hsourceIndex
      exact hrawSource.trans hsourceCore.symm
    have hsourceEquiv : sourceEquiv i = sourceIndex := by
      dsimp [sourceEquiv]
      rw [hsourceColor]
      exact (globalBlockColorEquivFin x).apply_symm_apply sourceIndex
    have htargetCode :
        rawBlockSpanSideColorCodeAt T rightSourceBits hrightSupport rightBits hrightCount
            targetIndex = targetCoefficients :=
      rawBlockSpanSideColorCodeAt_eq_of_index_some T rightSourceBits hrightSupport rightBits
        hrightCount targetCoefficients targetIndex htargetIndex
    have htargetColorEq : targetRawEquiv targetIndex = targetColor := by
      apply Subtype.ext
      have hrawTarget :
          (targetRawEquiv targetIndex).1 =
            rawBasisFunctionalEquiv
              (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits
                rightSourceBits)
              y.2.1
              (rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree
                rightSourceBits rightBits hrightHeader hrightValid hrightSupport)
              (reducedBasis_reduceRows _)
              (fun j => boolF2Equiv
                (rawBlockSpanSideColorCodeAt T rightSourceBits hrightSupport rightBits
                  hrightCount targetIndex j)) := by
        simpa [targetRawEquiv, y] using
          (rawBlockSpanSideColorGlobalEquivOfValid_apply_codeAt T hcard hthin hdegree
            rightSourceBits rightBits hrightHeader hrightValid hrightSupport hrightCount
            targetIndex)
      have htargetCore :
          targetColor.1 =
            rawBasisFunctionalEquiv
              (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits
                rightSourceBits)
              y.2.1
              (rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree
                rightSourceBits rightBits hrightHeader hrightValid hrightSupport)
              (reducedBasis_reduceRows _)
              (fun j => boolF2Equiv (targetCoefficients j)) := by
        simpa [y] using htargetColor
      have hcoeff :
          (fun j => boolF2Equiv
            (rawBlockSpanSideColorCodeAt T rightSourceBits hrightSupport rightBits
              hrightCount targetIndex j)) =
            (fun j => boolF2Equiv (targetCoefficients j)) := by
        funext j
        rw [htargetCode]
      exact hrawTarget.trans ((congrArg
        (rawBasisFunctionalEquiv
          (rawBlockSpanBasisRowsOfCard T rightSourceBits hrightSupport rightBits
            rightSourceBits)
          y.2.1
          (rawBlockSpanBasisRowsOfCard_span_eq_valid T hcard hthin hdegree
            rightSourceBits rightBits hrightHeader hrightValid hrightSupport)
          (reducedBasis_reduceRows _)) hcoeff).trans htargetCore.symm)
    have htargetEquiv : targetEquiv targetIndex =
        globalBlockColorEquivFin y targetColor := by
      dsimp [targetEquiv]
      rw [htargetColorEq]
    have htargetMap' :
        globalBlockColorEquivFin y targetColor =
          globalBlockOneToOneScanFunction I I.regular.thin hOne sourceIndex := by
      simpa only [I, x, y, hOne] using htargetMap
    rw [hrawIndex]
    simp only [Option.getD_some]
    rw [htargetEquiv, htargetMap', hsourceEquiv]
  change
    (rawOneToOneColorIndexTable? T leftSourceBits rightSourceBits hleftSupport hrightSupport
      leftBits rightBits hleftCount hrightCount).map
        (fun table i => targetEquiv (table (sourceEquiv.symm i))) =
      some (fun i =>
        globalBlockOneToOneScanFunction I I.regular.thin hOne i)
  rw [htable]
  simp only [Option.map_some, Option.some.injEq]
  funext i
  let rawIndex := sourceEquiv.symm i
  have h := hpoint rawIndex
  simpa [rawIndex] using h

theorem rawOneToOneColorIndexFixed?_isSome_of_valid
    {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (ell : ℕ)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hOneRaw : rawOneToOneRankTestOfCard T leftSourceBits leftBits
      rightSourceBits rightBits = true) :
    (rawOneToOneColorIndexFixed? T hcard hthin hdegree ell leftSourceBits leftBits
      rightSourceBits rightBits hleftHeader hleftValid hrightHeader hrightValid
      hleftSupport hrightSupport hleftCount hrightCount).isSome := by
  have htable := rawOneToOneColorIndexTable?_isSome_of_valid T hcard hthin hdegree
    leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
    hrightHeader hrightValid hleftSupport hrightSupport hleftCount hrightCount hOneRaw
  unfold rawOneToOneColorIndexFixed?
  dsimp only
  simp [htable]

theorem rawBasisFunctionalTargetCode?_target_restriction_eq
    {n m : ℕ}
    (jointBasis targetBasis sourceBasis : List (PivotRow n))
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (targetSourceBits : Fin m → Bool)
    (WJoint WTarget : Submodule F2 (Fin n → F2))
    (hjointSpan : Submodule.span F2 (Set.range (basisVectorFunction jointBasis)) = WJoint)
    (htargetSpan : Submodule.span F2 (Set.range (basisVectorFunction targetBasis)) = WTarget)
    (hjointBasis : ReducedBasis jointBasis) (htargetBasis : ReducedBasis targetBasis)
    (hTargetJoint : WTarget ≤ WJoint)
    (sourceCoefficients : Fin sourceBasis.length → Bool)
    (jointCoefficients : Fin jointBasis.length → Bool)
    (targetCoefficients : Fin targetBasis.length → Bool)
    (hfind : (rawBasisCoefficientCodes jointBasis).find? (fun candidate =>
      rawBasisFunctionalAgreement? jointBasis sourceBasis sourceCoefficients candidate &&
        rawBasisSideRestrictionCheck? jointBasis T targetSourceBits candidate) =
      some jointCoefficients)
    (hscan : rawBasisFunctionalTargetCode? jointBasis targetBasis T targetSourceBits
      sourceBasis sourceCoefficients = some targetCoefficients)
    (hTargetCoordinates : ∀ j : Fin targetBasis.length, ∃ coordinates,
      rawBasisCombination jointBasis coordinates = (targetBasis.get j).2) :
    rawBasisFunctionalEquiv targetBasis WTarget htargetSpan htargetBasis
        (fun j => boolF2Equiv (targetCoefficients j)) =
      resLE hTargetJoint
        (rawBasisFunctionalEquiv jointBasis WJoint hjointSpan hjointBasis
          (fun j => boolF2Equiv (jointCoefficients j))) := by
  have htargetValues : ∀ j : Fin targetBasis.length,
      rawBasisFunctionalValue? jointBasis jointCoefficients (targetBasis.get j).2 =
        some (targetCoefficients j) := by
    intro j
    obtain ⟨coordinates, hcoordinates⟩ := hTargetCoordinates j
    have hvalue := rawBasisFunctionalValue?_eq_some_of_combination jointBasis hjointBasis
      (targetBasis.get j).2 jointCoefficients coordinates hcoordinates
    have happly := rawBasisFunctionalTargetCode?_some_apply jointBasis targetBasis T
      targetSourceBits sourceBasis sourceCoefficients jointCoefficients targetCoefficients j
      (rawBasisDotProduct jointCoefficients coordinates) hfind hscan hvalue
    rw [happly]
    exact hvalue
  apply LinearMap.ext
  intro z
  have hrestrict := rawBasisFunctional_restrict_eq_of_target_values jointBasis targetBasis
    WJoint WTarget hjointSpan htargetSpan hjointBasis htargetBasis hTargetJoint jointCoefficients
    targetCoefficients hTargetCoordinates htargetValues z
  simpa [resLE_apply] using hrestrict

end ExecutableColorEncoding
end UniqueGames.KMS
