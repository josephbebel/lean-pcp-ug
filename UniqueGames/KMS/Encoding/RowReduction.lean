import ForMathlib.LinearAlgebra.BinaryRowReduction
import UniqueGames.KMS.Encoding.Runtime
import UniqueGames.KMS.Encoding.Source

/-!
# KMS: Boolean row-reduction primitives

The running-time analysis needs a concrete alternative to the semantic
`Submodule`/`Module.finrank` tests. This file uses the binary row-reduction library to decide
span membership (`rowSpanCharacteristicBits_eq_subspaceEncode`). It then writes the generator
rows of block spans and of pairs of local spans directly from a raw source table, and shows that
the rank tests of the 1-to-1 and 2-to-2 cases computed from these rows agree with the semantic
rank conditions (`rawOneToOneRankTest_iff`, `rawTwoToTwoRankTest_iff`).  The row-reduction state
is a list, so its computation does not choose a basis or enumerate coefficient functions.
-/

namespace UniqueGames.KMS
open UniqueGames.DKKMS
namespace ExecutableRowReduction

open ConstantRegime ComputationalEncoding
open Boolean UniqueGames.DKKMS.ThreeLin Boolean UniqueGames.KMS.OuterPoints Boolean UniqueGames.KMS.SourceEncoding Boolean

export ForMathlib.BinaryRowReduction (
  BoolVector PivotRow toF2 xorVector toF2_xorVector f2_add_self toF2_add_self eliminateAt
  eliminateAt_toF2 eliminateAt_at_of_true firstTrue? firstTrue?_some firstTrue?_none_eq_false
  toF2_eq_zero_of_firstTrue?_eq_none clearPivot reduceAgainst insertPivotRow reduceRows pivotRank
  rowReductionInsertWork rowReductionWorkAux rowReductionWork clearPivot_length
  insertPivotRow_length_le rowReductionWorkAux_le rowReductionWork_le_at pivotVectors ReducedBasis
  coordinateKernel basisVectorFunction basisVectorFunction_get
  linearIndependent_basisVectorFunction reduceAgainst_coord_unchanged_of_false
  reduceAgainst_at_of_reduced reducedBasis_clearPivot reducedBasis_insertPivotRow rowSet rowSpan
  rowSet_cons rowSet_perm rowSpan_perm rowSet_append rowSpan_append
  rowSpan_append_single_eq_of_mem rowSpan_replace_of_mem rowSpan_initial_append_reduceAgainst_eq
  rowSpan_initial_append_clearPivot_eq rowSpan_insertPivotRow_eq rowSpan_fold_insertPivotRow_eq
  rowSpan_reduceRows_eq reducedBasis_reduceRows basisVectorFunction_range_eq_rowSet
  rowSpan_pivotVectors_eq_span_basisVectorFunction pivotRank_eq_finrank_rowSpan
  pivotRank_eq_finrank_rowSpan_input rowFinset fromF2 toF2_fromF2 rowSpan_append_zero_eq
  finrank_rowSpan_pivotVectors_eq_length firstTrue_none_iff_mem_rowSpan
  rowSpan_cons_eliminateAt_eq)

@[simp] theorem boolF2Equiv_xor (a b : Bool) :
    boolF2Equiv (Bool.xor a b) = boolF2Equiv a + boolF2Equiv b := by
  cases a <;> cases b <;> decide

/-- The characteristic table of the span of a Boolean row list, computed by reducing each ambient
vector against the reduced basis and testing whether the remainder is zero. -/
def rowSpanCharacteristicBits {n : ℕ} (rows : List (BoolVector n)) :
    SubspaceBitString n :=
  let member := ForMathlib.BinaryRowReduction.rowSpanMember rows
  fun i => member (fromF2 (vectorDecode n i))

/-- The computed characteristic table is the characteristic table of the span of the rows. -/
theorem rowSpanCharacteristicBits_eq_subspaceEncode {n : ℕ}
    (rows : List (BoolVector n)) :
    rowSpanCharacteristicBits rows = subspaceEncode (rowSpan rows) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [rowSpanCharacteristicBits, subspaceEncode]

/-! ## Raw source coordinates -/

/-- The ambient support of a selected raw equation tuple. -/
def rawLocalSupport {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) : Finset (Fin n) :=
  (bitsFinset sourceBits).biUnion
    (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T)

/-- The canonical increasing enumeration of a raw tuple's incident variables. -/
def rawLocalSupportEquiv {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k) :
    Fin (3 * k) ≃ rawLocalSupport T sourceBits :=
  (Finset.orderIsoOfFin (rawLocalSupport T sourceBits) (by
    unfold rawLocalSupport
    change
      ((bitsFinset sourceBits).biUnion
        (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard).vars).card = 3 * k
    rw [card_biUnion_vars (legit_of_mem_legitTuples hU)]
    rw [card_of_mem_legitTuples hU])).toEquiv

/-- Extend a fixed-width local `F₂` vector by zero outside the raw tuple's support. -/
def rawLocalVectorToAmbient {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (v : Fin (3 * k) → F2) : BoolVector n :=
  fun i => boolF2Equiv.symm
    (if hi : i ∈ rawLocalSupport T sourceBits then
      v ((rawLocalSupportEquiv T hcard sourceBits hU).symm ⟨i, hi⟩)
    else 0)

theorem rawLocalVectorToAmbient_eq_semantic {n m k : ℕ}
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
    (hU : bitsFinset sourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (v : Fin (3 * k) → F2) :
    toF2 (rawLocalVectorToAmbient T hcard sourceBits hU v) =
      localSubspaceToAmbientLinearMap
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        (by
          change bitsFinset sourceBits ∈ legitTuples
            (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
          exact hU) v := by
  classical
  have hsupport : rawLocalSupport T sourceBits =
      (bitsFinset sourceBits).biUnion
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.vars := by
    rfl
  dsimp [ExecutableSourceEncoding.Raw.sourceTableToBundled,
    ExecutableSourceEncoding.Raw.sourceTableToThreeLin]
  funext i
  change boolF2Equiv (boolF2Equiv.symm
      (if hi' : i ∈ rawLocalSupport T sourceBits then
        v ((rawLocalSupportEquiv T hcard sourceBits hU).symm ⟨i, hi'⟩)
      else 0)) =
    if hi' : i ∈ rawLocalSupport T sourceBits then
      v ((rawLocalSupportEquiv T hcard sourceBits hU).symm ⟨i, hi'⟩)
    else 0
  by_cases hi : i ∈ rawLocalSupport T sourceBits
  · simp [hi]
  · simp [hi]

/-- Enumerate the local characteristic vectors as explicit ambient Boolean rows. -/
def rawLocalAmbientGeneratorRows {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (localBits : LocalSubspaceBitString k) : List (BoolVector n) :=
  ((ExecutableSourceEncoding.Raw.finList (2 ^ (3 * k))).filter localBits).map
    (fun i => rawLocalVectorToAmbient T hcard sourceBits hU
      (vectorDecode (3 * k) i))

/-- Enumerate selected raw source equations as Boolean incidence rows. -/
def rawEquationGeneratorRows {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) : List (BoolVector n) :=
  ((ExecutableSourceEncoding.Raw.finList m).filter sourceBits).map T.vars

theorem rawEquationGeneratorRows_length_le {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) :
    (rawEquationGeneratorRows T sourceBits).length ≤ m := by
  unfold rawEquationGeneratorRows
  simp only [List.length_map]
  calc
    ((ExecutableSourceEncoding.Raw.finList m).filter sourceBits).length ≤
        (ExecutableSourceEncoding.Raw.finList m).length :=
      List.length_filter_le _ _
    _ = m := by
      rw [← List.toFinset_card_of_nodup
        (ExecutableSourceEncoding.Raw.finList_nodup m),
        ExecutableSourceEncoding.Raw.finList_toFinset]
      simp

/-- The complete raw Boolean generator list for one block span. -/
def rawBlockSpanGeneratorRows {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (localSourceBits : Fin m → Bool)
    (hU : bitsFinset localSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (localBits : LocalSubspaceBitString k)
    (equationSourceBits : Fin m → Bool) : List (BoolVector n) :=
  rawLocalAmbientGeneratorRows T hcard localSourceBits hU localBits ++
    rawEquationGeneratorRows T equationSourceBits

/-- The complete raw Boolean generator list for a pair of local spans. -/
def rawLocalSpanPairGeneratorRows {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (leftSourceBits : Fin m → Bool)
    (hleft : bitsFinset leftSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : bitsFinset rightSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (rightBits : LocalSubspaceBitString k) : List (BoolVector n) :=
  rawLocalAmbientGeneratorRows T hcard leftSourceBits hleft leftBits ++
    rawLocalAmbientGeneratorRows T hcard rightSourceBits hright rightBits

/-- A finite set of `F₂` vectors as a list of Boolean rows. -/
noncomputable def finsetToBoolRows {n : ℕ} (s : Finset (Fin n → F2)) : List (BoolVector n) :=
  s.toList.map fromF2

theorem rowFinset_finsetToBoolRows {n : ℕ} (s : Finset (Fin n → F2)) :
    rowFinset (finsetToBoolRows s) = s := by
  ext v
  simp [rowFinset, finsetToBoolRows]

theorem rowSet_eq_rowFinset {n : ℕ} (rows : List (BoolVector n)) :
    rowSet rows = (rowFinset rows : Set (Fin n → F2)) := by
  ext v
  simp [rowSet, rowFinset]

theorem pivotRank_eq_generatorSpanRank {n : ℕ} (rows : List (BoolVector n)) :
    pivotRank rows = generatorSpanRank (rowFinset rows) := by
  calc
    pivotRank rows = Module.finrank F2 (rowSpan rows) :=
      pivotRank_eq_finrank_rowSpan_input rows
    _ = Module.finrank F2
        (Submodule.span F2 (rowFinset rows : Set (Fin n → F2))) := by
      unfold rowSpan
      rw [rowSet_eq_rowFinset]
    _ = generatorSpanRank (rowFinset rows) :=
      (generatorSpanRank_eq_finrank_span (rowFinset rows)).symm

theorem pivotRank_finsetToBoolRows_eq_generatorSpanRank {n : ℕ}
    (s : Finset (Fin n → F2)) :
    pivotRank (finsetToBoolRows s) = generatorSpanRank s := by
  rw [pivotRank_eq_generatorSpanRank, rowFinset_finsetToBoolRows]

theorem finList_filter_map_toFinset_eq_image {n : ℕ} {α : Type*}
    [DecidableEq α] (p : Fin n → Bool) (f : Fin n → α) :
    (((ExecutableSourceEncoding.Raw.finList n).filter p).map f).toFinset =
      ((Finset.univ : Finset (Fin n)).filter (fun i => p i = true)).image f := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨_, ha⟩, hax⟩
    exact ⟨a, ha, hax⟩
  · rintro ⟨a, ha, hax⟩
    exact ⟨a, ⟨ExecutableSourceEncoding.Raw.finList_mem n a, ha⟩, hax⟩

theorem finset_filter_image_vectorDecode_eq {q : ℕ} {α : Type*}
    [DecidableEq α] (bits : Fin (2 ^ q) → Bool) (f : (Fin q → F2) → α) :
    ((Finset.univ : Finset (Fin (2 ^ q))).filter (fun i => bits i = true)).image
        (fun i => f (vectorDecode q i)) =
      ((Finset.univ : Finset (Fin q → F2)).filter
        (fun x => bits (vectorEncode q x) = true)).image f := by
  ext v
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hvalue⟩
    refine ⟨vectorDecode q i, ?_, hvalue⟩
    simpa only [vectorEncode_decode] using hi
  · rintro ⟨x, hx, hvalue⟩
    refine ⟨vectorEncode q x, ?_, ?_⟩
    · exact hx
    · simpa only [vectorDecode_encode] using hvalue

/-- The ambient Boolean rows of the vectors marked present in a local characteristic table on the
incident variables of `U`. -/
def localSubspaceAmbientGeneratorRows
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k) :
    List (BoolVector I.n) :=
  ((ExecutableSourceEncoding.Raw.finList (2 ^ (3 * k))).filter bits).map
    (fun i => fromF2
      (localSubspaceToAmbientLinearMap I hU (vectorDecode (3 * k) i)))

theorem rawLocalAmbientGeneratorRows_eq_semantic {n m k : ℕ}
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
    (hU : bitsFinset sourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (localBits : LocalSubspaceBitString k) :
    rawLocalAmbientGeneratorRows T hcard sourceBits hU localBits =
      localSubspaceAmbientGeneratorRows
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        (by
          change bitsFinset sourceBits ∈ legitTuples
            (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
          exact hU)
        localBits := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hU' : bitsFinset sourceBits ∈ legitTuples I.inst k := by
    change bitsFinset sourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hU
  have hmap :
      (fun i => rawLocalVectorToAmbient T hcard sourceBits hU
        (vectorDecode (3 * k) i)) =
      (fun i => fromF2
        (localSubspaceToAmbientLinearMap I hU' (vectorDecode (3 * k) i))) := by
    funext i
    exact (ForMathlib.BinaryRowReduction.fromF2_toF2 _).symm.trans
      (congrArg fromF2 (rawLocalVectorToAmbient_eq_semantic T hcard hthin hdegree
        sourceBits hU (vectorDecode (3 * k) i)))
  change rawLocalAmbientGeneratorRows T hcard sourceBits hU localBits =
    localSubspaceAmbientGeneratorRows I hU' localBits
  simp only [rawLocalAmbientGeneratorRows, localSubspaceAmbientGeneratorRows]
  rw [hmap]
  rfl

/-- The incidence rows of the equations selected by `sourceBits`. -/
def equationSpaceGeneratorRows
    (I : BundledThreeLin) (sourceBits : Fin I.m → Bool) :
    List (BoolVector I.n) :=
  ((ExecutableSourceEncoding.Raw.finList I.m).filter sourceBits).map
    (fun e => fromF2 (I.inst.eqVec e))

theorem rawEquationRow_eq_semantic {n m : ℕ}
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
    (e : Fin m) :
    T.vars e =
      fromF2 ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqVec e) := by
  funext i
  cases hbit : T.vars e i with
  | false =>
      dsimp [ExecutableSourceEncoding.Raw.sourceTableToBundled,
        ExecutableSourceEncoding.Raw.sourceTableToThreeLin, fromF2,
        DKKMS.ThreeLin.eqVec]
      have hmem : i ∉ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e := by
        simp [ExecutableSourceEncoding.Raw.sourceTableVarsFinset, hbit]
      change false = boolF2Equiv.symm
        (if i ∈ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e then
          (1 : F2) else 0)
      simp [hmem, boolF2Equiv, finTwoEquiv]
  | true =>
      dsimp [ExecutableSourceEncoding.Raw.sourceTableToBundled,
        ExecutableSourceEncoding.Raw.sourceTableToThreeLin, fromF2,
        DKKMS.ThreeLin.eqVec]
      have hmem : i ∈ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e := by
        simp [ExecutableSourceEncoding.Raw.sourceTableVarsFinset, hbit]
      change true = boolF2Equiv.symm
        (if i ∈ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e then
          (1 : F2) else 0)
      simp [hmem, boolF2Equiv, finTwoEquiv]

theorem rawEquationGeneratorRows_eq_semantic {n m : ℕ}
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
    (sourceBits : Fin m → Bool) :
    rawEquationGeneratorRows T sourceBits =
      equationSpaceGeneratorRows
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        sourceBits := by
  have hmap :
      T.vars =
        (fun e => fromF2
          ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqVec e)) := by
    funext e
    exact rawEquationRow_eq_semantic T hcard hthin hdegree e
  simp only [rawEquationGeneratorRows, equationSpaceGeneratorRows]
  change
    ((ExecutableSourceEncoding.Raw.finList m).filter sourceBits).map T.vars =
      ((ExecutableSourceEncoding.Raw.finList m).filter sourceBits).map
        (fun e => fromF2
          ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqVec e))
  rw [hmap]
  rfl

/-- The generator rows of a block span: the local-table rows of `U` followed by the equation rows
selected by `sourceBits`. -/
def blockSpanGeneratorRows
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (sourceBits : Fin I.m → Bool) : List (BoolVector I.n) :=
  localSubspaceAmbientGeneratorRows I hU bits ++
    equationSpaceGeneratorRows I sourceBits

/-- The generator rows of the sum of two local spans. -/
def localSpanPairGeneratorRows
    (I : BundledThreeLin) {k : ℕ}
    {U U' : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (hU' : U' ∈ legitTuples I.inst k) (bits' : LocalSubspaceBitString k) :
    List (BoolVector I.n) :=
  localSubspaceAmbientGeneratorRows I hU bits ++
    localSubspaceAmbientGeneratorRows I hU' bits'

theorem rawBlockSpanGeneratorRows_eq_semantic {n m k : ℕ}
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
    (localSourceBits : Fin m → Bool)
    (hU : bitsFinset localSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (localBits : LocalSubspaceBitString k)
    (equationSourceBits : Fin m → Bool) :
    rawBlockSpanGeneratorRows T hcard localSourceBits hU localBits equationSourceBits =
      blockSpanGeneratorRows
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        (by
          change bitsFinset localSourceBits ∈ legitTuples
            (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
          exact hU)
        localBits equationSourceBits := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hU' : bitsFinset localSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset localSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hU
  change rawBlockSpanGeneratorRows T hcard localSourceBits hU localBits equationSourceBits =
    blockSpanGeneratorRows I hU' localBits equationSourceBits
  unfold rawBlockSpanGeneratorRows blockSpanGeneratorRows
  rw [rawLocalAmbientGeneratorRows_eq_semantic T hcard hthin hdegree
      localSourceBits hU localBits,
    rawEquationGeneratorRows_eq_semantic T hcard hthin hdegree equationSourceBits]
  rfl

theorem rawLocalSpanPairGeneratorRows_eq_semantic {n m k : ℕ}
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
    (leftSourceBits : Fin m → Bool)
    (hleft : bitsFinset leftSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : bitsFinset rightSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (rightBits : LocalSubspaceBitString k) :
    rawLocalSpanPairGeneratorRows T hcard leftSourceBits hleft leftBits
        rightSourceBits hright rightBits =
      localSpanPairGeneratorRows
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        (by
          change bitsFinset leftSourceBits ∈ legitTuples
            (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
          exact hleft)
        leftBits
        (by
          change bitsFinset rightSourceBits ∈ legitTuples
            (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
          exact hright)
        rightBits := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hleft' : bitsFinset leftSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset leftSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleft
  have hright' : bitsFinset rightSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset rightSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hright
  change rawLocalSpanPairGeneratorRows T hcard leftSourceBits hleft leftBits
      rightSourceBits hright rightBits =
    localSpanPairGeneratorRows I hleft' leftBits hright' rightBits
  unfold rawLocalSpanPairGeneratorRows localSpanPairGeneratorRows
  rw [rawLocalAmbientGeneratorRows_eq_semantic T hcard hthin hdegree
      leftSourceBits hleft leftBits,
    rawLocalAmbientGeneratorRows_eq_semantic T hcard hthin hdegree
      rightSourceBits hright rightBits]
  rfl

theorem rowFinset_localSubspaceAmbientGeneratorRows_eq
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k) :
    rowFinset (localSubspaceAmbientGeneratorRows I hU bits) =
      localSubspaceAmbientGenerators I hU bits := by
  unfold rowFinset localSubspaceAmbientGeneratorRows
    localSubspaceAmbientGenerators localSubspaceDecodedVectors
  simp only [List.map_map]
  change
    (((ExecutableSourceEncoding.Raw.finList (2 ^ (3 * k))).filter bits).map
      (fun i => toF2 (fromF2
        (localSubspaceToAmbientLinearMap I hU (vectorDecode (3 * k) i))))).toFinset =
      ((Finset.univ : Finset (Fin (3 * k) → F2)).filter
        (fun x => bits (vectorEncode (3 * k) x) = true)).image
        (localSubspaceToAmbientLinearMap I hU)
  simp only [toF2_fromF2]
  rw [finList_filter_map_toFinset_eq_image]
  exact finset_filter_image_vectorDecode_eq bits
    (localSubspaceToAmbientLinearMap I hU)

theorem rowFinset_equationSpaceGeneratorRows_eq
    (I : BundledThreeLin) (sourceBits : Fin I.m → Bool) :
    rowFinset (equationSpaceGeneratorRows I sourceBits) =
      equationSpaceGenerators I (bitsFinset sourceBits) := by
  unfold rowFinset equationSpaceGeneratorRows equationSpaceGenerators bitsFinset
  simp only [List.map_map]
  change
    (((ExecutableSourceEncoding.Raw.finList I.m).filter sourceBits).map
      (fun e => toF2 (fromF2 (I.inst.eqVec e)))).toFinset =
      ((Finset.univ : Finset (Fin I.m)).filter
        (fun e => sourceBits e = true)).image (I.inst.eqVec)
  simp only [toF2_fromF2]
  rw [finList_filter_map_toFinset_eq_image]

theorem rowFinset_append {n : ℕ} (rows rows' : List (BoolVector n)) :
    rowFinset (rows ++ rows') = rowFinset rows ∪ rowFinset rows' := by
  ext v
  simp [rowFinset]

theorem rowFinset_blockSpanGeneratorRows_eq
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (sourceBits : Fin I.m → Bool) :
    rowFinset (blockSpanGeneratorRows I hU bits sourceBits) =
      blockSpanGenerators I hU bits (bitsFinset sourceBits) := by
  rw [blockSpanGeneratorRows, rowFinset_append,
    rowFinset_localSubspaceAmbientGeneratorRows_eq,
    rowFinset_equationSpaceGeneratorRows_eq]
  rfl

theorem rowFinset_localSpanPairGeneratorRows_eq
    (I : BundledThreeLin) {k : ℕ}
    {U U' : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (hU' : U' ∈ legitTuples I.inst k) (bits' : LocalSubspaceBitString k) :
    rowFinset (localSpanPairGeneratorRows I hU bits hU' bits') =
      localSpanPairGenerators I hU bits hU' bits' := by
  rw [localSpanPairGeneratorRows, rowFinset_append,
    rowFinset_localSubspaceAmbientGeneratorRows_eq,
    rowFinset_localSubspaceAmbientGeneratorRows_eq]
  rfl

theorem pivotRank_blockSpanGeneratorRows_eq_generatorSpanRank
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (sourceBits : Fin I.m → Bool) :
    pivotRank (blockSpanGeneratorRows I hU bits sourceBits) =
      generatorSpanRank (blockSpanGenerators I hU bits (bitsFinset sourceBits)) := by
  rw [pivotRank_eq_generatorSpanRank,
    rowFinset_blockSpanGeneratorRows_eq]

theorem pivotRank_localSpanPairGeneratorRows_eq_generatorSpanRank
    (I : BundledThreeLin) {k : ℕ}
    {U U' : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (hU' : U' ∈ legitTuples I.inst k) (bits' : LocalSubspaceBitString k) :
    pivotRank (localSpanPairGeneratorRows I hU bits hU' bits') =
      generatorSpanRank (localSpanPairGenerators I hU bits hU' bits') := by
  rw [pivotRank_eq_generatorSpanRank,
    rowFinset_localSpanPairGeneratorRows_eq]

/-- The rank test of the 1-to-1 case: the rows `left` and `right` have equal rank, equal to the
rank of `pair`.  It is applied to the generator rows of two block spans and of their pair span. -/
def oneToOneRankTestFromRows {n : ℕ}
    (left right pair : List (BoolVector n)) : Bool :=
  decide (pivotRank left = pivotRank right ∧ pivotRank left = pivotRank pair)

/-- The rank test of the 2-to-2 case: the rows `left` and `right` have equal rank, and `pair` has
rank one more. -/
def twoToTwoRankTestFromRows {n : ℕ}
    (left right pair : List (BoolVector n)) : Bool :=
  decide (pivotRank left = pivotRank right ∧ pivotRank left + 1 = pivotRank pair)

/-- The cost of the three row reductions used by either rank test. -/
def rankTestWorkFromRows {n : ℕ}
    (left right pair : List (BoolVector n)) : ℕ :=
  rowReductionWork left + rowReductionWork right + rowReductionWork pair

theorem rankTestWorkFromRows_le_at {n : ℕ}
    (left right pair : List (BoolVector n)) :
    rankTestWorkFromRows left right pair ≤
      left.length * (2 * left.length + 1) * (n + 1) +
        right.length * (2 * right.length + 1) * (n + 1) +
        pair.length * (2 * pair.length + 1) * (n + 1) := by
  unfold rankTestWorkFromRows
  exact Nat.add_le_add (Nat.add_le_add
    (rowReductionWork_le_at left) (rowReductionWork_le_at right))
    (rowReductionWork_le_at pair)

/-- Width-based bound for the three rank computations on a common ambient space. -/
theorem rankTestWorkFromRows_le_of_width {n : ℕ}
    (left right pair : List (BoolVector n)) :
    rankTestWorkFromRows left right pair ≤
      (left.length + right.length + pair.length) * ((2 * n + 1) * (n + 1)) := by
  rw [rankTestWorkFromRows, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add
    (ForMathlib.BinaryRowReduction.rowReductionWork_le_of_width left)
    (ForMathlib.BinaryRowReduction.rowReductionWork_le_of_width right))
    (ForMathlib.BinaryRowReduction.rowReductionWork_le_of_width pair)

/-- The rank test of the 1-to-1 case, computed directly from a raw source table. -/
def rawOneToOneRankTest {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (leftSourceBits : Fin m → Bool)
    (hleft : bitsFinset leftSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : bitsFinset rightSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (rightBits : LocalSubspaceBitString k) : Bool :=
  oneToOneRankTestFromRows
    (rawBlockSpanGeneratorRows T hcard leftSourceBits hleft leftBits rightSourceBits)
    (rawBlockSpanGeneratorRows T hcard rightSourceBits hright rightBits leftSourceBits)
    (rawLocalSpanPairGeneratorRows T hcard leftSourceBits hleft leftBits
      rightSourceBits hright rightBits)

/-- The rank test of the 2-to-2 case, computed directly from a raw source table. -/
def rawTwoToTwoRankTest {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (leftSourceBits : Fin m → Bool)
    (hleft : bitsFinset leftSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : bitsFinset rightSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (rightBits : LocalSubspaceBitString k) : Bool :=
  twoToTwoRankTestFromRows
    (rawBlockSpanGeneratorRows T hcard leftSourceBits hleft leftBits rightSourceBits)
    (rawBlockSpanGeneratorRows T hcard rightSourceBits hright rightBits leftSourceBits)
    (rawLocalSpanPairGeneratorRows T hcard leftSourceBits hleft leftBits
      rightSourceBits hright rightBits)

theorem oneToOneRankTestFromRows_blockSpan_iff
    (I : BundledThreeLin) {k : ℕ}
    {U U' : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (leftBits : LocalSubspaceBitString k)
    (hU' : U' ∈ legitTuples I.inst k) (rightBits : LocalSubspaceBitString k)
    (leftSourceBits rightSourceBits : Fin I.m → Bool) :
    oneToOneRankTestFromRows
      (blockSpanGeneratorRows I hU leftBits leftSourceBits)
      (blockSpanGeneratorRows I hU' rightBits rightSourceBits)
      (localSpanPairGeneratorRows I hU leftBits hU' rightBits) = true ↔
      (generatorSpanRank (blockSpanGenerators I hU leftBits
          (bitsFinset leftSourceBits)) =
        generatorSpanRank (blockSpanGenerators I hU' rightBits
          (bitsFinset rightSourceBits)) ∧
        generatorSpanRank (blockSpanGenerators I hU leftBits
          (bitsFinset leftSourceBits)) =
        generatorSpanRank (localSpanPairGenerators I hU leftBits hU' rightBits)) := by
  simp only [oneToOneRankTestFromRows, decide_eq_true_eq]
  rw [pivotRank_blockSpanGeneratorRows_eq_generatorSpanRank,
    pivotRank_blockSpanGeneratorRows_eq_generatorSpanRank,
    pivotRank_localSpanPairGeneratorRows_eq_generatorSpanRank]

theorem twoToTwoRankTestFromRows_blockSpan_iff
    (I : BundledThreeLin) {k : ℕ}
    {U U' : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (leftBits : LocalSubspaceBitString k)
    (hU' : U' ∈ legitTuples I.inst k) (rightBits : LocalSubspaceBitString k)
    (leftSourceBits rightSourceBits : Fin I.m → Bool) :
    twoToTwoRankTestFromRows
      (blockSpanGeneratorRows I hU leftBits leftSourceBits)
      (blockSpanGeneratorRows I hU' rightBits rightSourceBits)
      (localSpanPairGeneratorRows I hU leftBits hU' rightBits) = true ↔
      (generatorSpanRank (blockSpanGenerators I hU leftBits
          (bitsFinset leftSourceBits)) =
        generatorSpanRank (blockSpanGenerators I hU' rightBits
          (bitsFinset rightSourceBits)) ∧
        generatorSpanRank (blockSpanGenerators I hU leftBits
          (bitsFinset leftSourceBits)) + 1 =
        generatorSpanRank (localSpanPairGenerators I hU leftBits hU' rightBits)) := by
  simp only [twoToTwoRankTestFromRows, decide_eq_true_eq]
  rw [pivotRank_blockSpanGeneratorRows_eq_generatorSpanRank,
    pivotRank_blockSpanGeneratorRows_eq_generatorSpanRank,
    pivotRank_localSpanPairGeneratorRows_eq_generatorSpanRank]

/-- The raw 1-to-1 rank test returns `true` exactly when the semantic rank conditions hold for the
bundled instance of the source table. -/
theorem rawOneToOneRankTest_iff {n m k : ℕ}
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
    (leftSourceBits : Fin m → Bool)
    (hleft : bitsFinset leftSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : bitsFinset rightSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (rightBits : LocalSubspaceBitString k) :
    rawOneToOneRankTest T hcard leftSourceBits hleft leftBits
        rightSourceBits hright rightBits = true ↔
      (generatorSpanRank (blockSpanGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset leftSourceBits ∈ legitTuples
              (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hleft)
          leftBits (bitsFinset rightSourceBits)) =
        generatorSpanRank (blockSpanGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset rightSourceBits ∈ legitTuples
              (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hright)
          rightBits (bitsFinset leftSourceBits)) ∧
        generatorSpanRank (blockSpanGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset leftSourceBits ∈ legitTuples
              (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hleft)
          leftBits (bitsFinset rightSourceBits)) =
        generatorSpanRank (localSpanPairGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset leftSourceBits ∈ legitTuples
              (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hleft)
          leftBits
          (by
            change bitsFinset rightSourceBits ∈ legitTuples
              (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hright)
          rightBits)) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hleft' : bitsFinset leftSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset leftSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleft
  have hright' : bitsFinset rightSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset rightSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hright
  change rawOneToOneRankTest T hcard leftSourceBits hleft leftBits
      rightSourceBits hright rightBits = true ↔
    (generatorSpanRank (blockSpanGenerators I hleft' leftBits
        (bitsFinset rightSourceBits)) =
      generatorSpanRank (blockSpanGenerators I hright' rightBits
        (bitsFinset leftSourceBits)) ∧
      generatorSpanRank (blockSpanGenerators I hleft' leftBits
        (bitsFinset rightSourceBits)) =
      generatorSpanRank (localSpanPairGenerators I hleft' leftBits hright' rightBits))
  unfold rawOneToOneRankTest
  rw [rawBlockSpanGeneratorRows_eq_semantic T hcard hthin hdegree
      leftSourceBits hleft leftBits rightSourceBits,
    rawBlockSpanGeneratorRows_eq_semantic T hcard hthin hdegree
      rightSourceBits hright rightBits leftSourceBits,
    rawLocalSpanPairGeneratorRows_eq_semantic T hcard hthin hdegree
      leftSourceBits hleft leftBits rightSourceBits hright rightBits]
  exact oneToOneRankTestFromRows_blockSpan_iff I hleft' leftBits hright' rightBits
    rightSourceBits leftSourceBits

/-- The raw 2-to-2 rank test returns `true` exactly when the semantic rank conditions hold for the
bundled instance of the source table. -/
theorem rawTwoToTwoRankTest_iff {n m k : ℕ}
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
    (leftSourceBits : Fin m → Bool)
    (hleft : bitsFinset leftSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : bitsFinset rightSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (rightBits : LocalSubspaceBitString k) :
    rawTwoToTwoRankTest T hcard leftSourceBits hleft leftBits
        rightSourceBits hright rightBits = true ↔
      (generatorSpanRank (blockSpanGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset leftSourceBits ∈ legitTuples
              (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hleft)
          leftBits (bitsFinset rightSourceBits)) =
        generatorSpanRank (blockSpanGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset rightSourceBits ∈ legitTuples
              (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hright)
          rightBits (bitsFinset leftSourceBits)) ∧
        generatorSpanRank (blockSpanGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset leftSourceBits ∈ legitTuples
              (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hleft)
          leftBits (bitsFinset rightSourceBits)) + 1 =
        generatorSpanRank (localSpanPairGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset leftSourceBits ∈ legitTuples
              (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hleft)
          leftBits
          (by
            change bitsFinset rightSourceBits ∈ legitTuples
              (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hright)
          rightBits)) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hleft' : bitsFinset leftSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset leftSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleft
  have hright' : bitsFinset rightSourceBits ∈ legitTuples I.inst k := by
    change bitsFinset rightSourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hright
  change rawTwoToTwoRankTest T hcard leftSourceBits hleft leftBits
      rightSourceBits hright rightBits = true ↔
    (generatorSpanRank (blockSpanGenerators I hleft' leftBits
        (bitsFinset rightSourceBits)) =
      generatorSpanRank (blockSpanGenerators I hright' rightBits
        (bitsFinset leftSourceBits)) ∧
      generatorSpanRank (blockSpanGenerators I hleft' leftBits
        (bitsFinset rightSourceBits)) + 1 =
      generatorSpanRank (localSpanPairGenerators I hleft' leftBits hright' rightBits))
  unfold rawTwoToTwoRankTest
  rw [rawBlockSpanGeneratorRows_eq_semantic T hcard hthin hdegree
      leftSourceBits hleft leftBits rightSourceBits,
    rawBlockSpanGeneratorRows_eq_semantic T hcard hthin hdegree
      rightSourceBits hright rightBits leftSourceBits,
    rawLocalSpanPairGeneratorRows_eq_semantic T hcard hthin hdegree
      leftSourceBits hleft leftBits rightSourceBits hright rightBits]
  exact twoToTwoRankTestFromRows_blockSpan_iff I hleft' leftBits hright' rightBits
    rightSourceBits leftSourceBits

end ExecutableRowReduction
end UniqueGames.KMS
