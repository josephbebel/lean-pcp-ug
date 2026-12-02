import ForMathlib.LinearAlgebra.BinaryRowReduction.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Correctness of binary Gaussian elimination

The retained Boolean rows span the input row space. Their pivots certify
linear independence, so the pivot count gives the rank. Reducing a query
row against those pivots decides span membership.
-/

namespace ForMathlib.BinaryRowReduction

/-- The rows of a reduced basis, without their pivots. -/
def pivotVectors {n : ℕ} (basis : List (PivotRow n)) : List (BoolVector n) :=
  basis.map Prod.snd

/-- The later rows are zero at every pivot chosen earlier. -/
def ReducedBasis {n : ℕ} : List (PivotRow n) → Prop
  | [] => True
  | (p, row) :: basis =>
      row p = true ∧
        (∀ b ∈ basis, b.2 p = false) ∧
        ReducedBasis basis

/-- The subspace of vectors whose `p`-th coordinate is zero. -/
def coordinateKernel {n : ℕ} (p : Fin n) :
    Submodule (ZMod 2) (Fin n → (ZMod 2)) where
  carrier := {v | v p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change v p = 0 at hv
    change w p = 0 at hw
    change (v + w) p = 0
    simp [hv, hw]
  smul_mem' := by
    intro c v hv
    change v p = 0 at hv
    change (c • v) p = 0
    simp [hv]

/-- The rows of a pivot basis as an indexed family of `F₂` vectors. -/
def basisVectorFunction {n : ℕ} :
    (basis : List (PivotRow n)) → Fin basis.length → Fin n → (ZMod 2)
  | [] => Fin.elim0
  | b :: basis => Fin.cons (toF2 b.2) (basisVectorFunction basis)

theorem basisVectorFunction_get {n : ℕ}
    (basis : List (PivotRow n)) (i : Fin basis.length) :
    basisVectorFunction basis i = toF2 (basis.get i).2 := by
  induction basis with
  | nil => exact Fin.elim0 i
  | cons b basis ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simpa [basisVectorFunction] using ih j

theorem linearIndependent_basisVectorFunction {n : ℕ}
    {basis : List (PivotRow n)} (hbasis : ReducedBasis basis) :
    LinearIndependent (ZMod 2) (basisVectorFunction basis) := by
  induction basis with
  | nil =>
      change LinearIndependent (ZMod 2) (Fin.elim0 : Fin 0 → Fin n → ZMod 2)
      exact linearIndependent_empty_type
  | cons b basis ih =>
      change LinearIndependent (ZMod 2)
        (Fin.cons (toF2 b.2) (basisVectorFunction basis))
      rw [linearIndependent_finCons]
      constructor
      · exact ih hbasis.2.2
      · intro hspan
        have hkernel :
            Submodule.span (ZMod 2) (Set.range (basisVectorFunction basis)) ≤
              coordinateKernel b.1 := by
          apply Submodule.span_le.2
          rintro v ⟨i, rfl⟩
          change basisVectorFunction basis i b.1 = 0
          rw [basisVectorFunction_get]
          change bitEquiv ((basis.get i).2 b.1) = 0
          have hzero := hbasis.2.1 (basis.get i) (List.get_mem basis i)
          rw [hzero]
          norm_num [bitEquiv, finTwoEquiv]
        have hhead := hkernel hspan
        change bitEquiv (b.2 b.1) = 0 at hhead
        rw [hbasis.1] at hhead
        norm_num [bitEquiv, finTwoEquiv] at hhead

theorem reduceAgainst_coord_unchanged_of_false {n : ℕ}
    (basis : List (PivotRow n)) (q : Fin n) (row : BoolVector n)
    (hzero : ∀ b ∈ basis, b.2 q = false) :
    reduceAgainst basis row q = row q := by
  induction basis generalizing row with
  | nil => rfl
  | cons b basis ih =>
      have hbzero : b.2 q = false := hzero b (by simp)
      have htailzero : ∀ c ∈ basis, c.2 q = false := by
        intro c hc
        exact hzero c (by simp [hc])
      have hrow : eliminateAt b.1 b.2 row q = row q := by
        by_cases hrowb : row b.1 = true
        · simp [eliminateAt, hrowb, xorVector, hbzero]
        · simp [eliminateAt, hrowb]
      simp only [reduceAgainst]
      rw [ih (row := eliminateAt b.1 b.2 row) htailzero, hrow]

theorem reduceAgainst_at_of_reduced {n : ℕ}
    {basis : List (PivotRow n)} (hbasis : ReducedBasis basis)
    {b : PivotRow n} (hb : b ∈ basis) (row : BoolVector n) :
    reduceAgainst basis row b.1 = false := by
  induction basis generalizing row with
  | nil => simp at hb
  | cons c basis ih =>
      rcases List.mem_cons.mp hb with hbc | hb
      · subst b
        have hclear : eliminateAt c.1 c.2 row c.1 = false := by
          by_cases hrow : row c.1 = true
          · exact eliminateAt_at_of_true c.1 c.2 row hbasis.1 hrow
          · simp [eliminateAt, hrow]
        have hunchanged := reduceAgainst_coord_unchanged_of_false
          basis c.1 (eliminateAt c.1 c.2 row) hbasis.2.1
        simp only [reduceAgainst]
        rw [hunchanged, hclear]
      · simp only [reduceAgainst]
        exact ih hbasis.2.2 hb (eliminateAt c.1 c.2 row)

theorem reducedBasis_clearPivot {n : ℕ}
    {basis : List (PivotRow n)} (hbasis : ReducedBasis basis)
    (p : Fin n) (pivot : BoolVector n)
    (hpivot : ∀ b ∈ basis, pivot b.1 = false) :
    ReducedBasis (clearPivot p pivot basis) := by
  induction basis generalizing p pivot with
  | nil => simp [clearPivot, ReducedBasis]
  | cons b basis ih =>
      have hbpivot : pivot b.1 = false := hpivot b (by simp)
      have hhead : eliminateAt p pivot b.2 b.1 = true := by
        by_cases hrow : b.2 p = true
        · simp [eliminateAt, hrow, xorVector, hbpivot, hbasis.1]
        · simp [eliminateAt, hrow, hbasis.1]
      have htailzero : ∀ c ∈ basis, c.2 b.1 = false := hbasis.2.1
      have hheadzero : ∀ c ∈ clearPivot p pivot basis,
          c.2 b.1 = false := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
        have hdzero : d.2 b.1 = false := htailzero d hd
        by_cases hrow : d.2 p = true
        · simp [eliminateAt, hrow, xorVector, hdzero, hbpivot]
        · simp [eliminateAt, hrow, hdzero]
      have htail := ih hbasis.2.2 p pivot (fun c hc => hpivot c (by simp [hc]))
      simp only [clearPivot, List.map_cons]
      exact ⟨hhead, hheadzero, htail⟩

theorem reducedBasis_insertPivotRow {n : ℕ}
    {basis : List (PivotRow n)} (hbasis : ReducedBasis basis)
    (row : BoolVector n) :
    ReducedBasis (insertPivotRow basis row) := by
  let reduced := reduceAgainst basis row
  cases hfirst : firstTrue? reduced with
  | none =>
      simpa [insertPivotRow, reduced, hfirst] using hbasis
  | some p =>
      have hpivot : reduced p = true := firstTrue?_some reduced hfirst
      have hzero : ∀ b ∈ basis, reduced b.1 = false := by
        intro b hb
        exact reduceAgainst_at_of_reduced hbasis hb row
      have hcleared : ReducedBasis (clearPivot p reduced basis) :=
        reducedBasis_clearPivot hbasis p reduced hzero
      have hheadzero : ∀ b ∈ clearPivot p reduced basis,
          b.2 p = false := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
        by_cases hrow : c.2 p = true
        · exact eliminateAt_at_of_true p reduced c.2 hpivot hrow
        · simp [eliminateAt, hrow]
      simp only [insertPivotRow, reduced, hfirst]
      exact ⟨hpivot, hheadzero, hcleared⟩

/-- The set of `F₂` rows represented by an explicit list of Boolean rows. -/
def rowSet {n : ℕ} (rows : List (BoolVector n)) : Set (Fin n → (ZMod 2)) :=
  {v | ∃ row, row ∈ rows ∧ toF2 row = v}

/-- The semantic span of an explicit Boolean row list, used only in correctness theorems. -/
def rowSpan {n : ℕ} (rows : List (BoolVector n)) : Submodule (ZMod 2) (Fin n → (ZMod 2)) :=
  Submodule.span (ZMod 2) (rowSet rows)

@[simp] theorem rowSet_cons {n : ℕ} (row : BoolVector n) (rows : List (BoolVector n)) :
    rowSet (row :: rows) = Set.insert (toF2 row) (rowSet rows) := by
  ext v
  change (∃ a, a ∈ row :: rows ∧ toF2 a = v) ↔
    v = toF2 row ∨ ∃ a, a ∈ rows ∧ toF2 a = v
  simp [eq_comm]

theorem rowSet_perm {n : ℕ} {rows rows' : List (BoolVector n)}
    (hperm : rows.Perm rows') : rowSet rows = rowSet rows' := by
  ext v
  constructor
  · rintro ⟨row, hrow, hvalue⟩
    exact ⟨row, hperm.mem_iff.mp hrow, hvalue⟩
  · rintro ⟨row, hrow, hvalue⟩
    exact ⟨row, hperm.mem_iff.mpr hrow, hvalue⟩

theorem rowSpan_perm {n : ℕ} {rows rows' : List (BoolVector n)}
    (hperm : rows.Perm rows') : rowSpan rows = rowSpan rows' := by
  unfold rowSpan
  rw [rowSet_perm hperm]

theorem rowSet_append {n : ℕ} (rows rows' : List (BoolVector n)) :
    rowSet (rows ++ rows') = rowSet rows ∪ rowSet rows' := by
  ext v
  constructor
  · rintro ⟨row, hrow, hvalue⟩
    simp only [List.mem_append] at hrow
    rcases hrow with hrow | hrow
    · exact Or.inl ⟨row, hrow, hvalue⟩
    · exact Or.inr ⟨row, hrow, hvalue⟩
  · intro hv
    rcases hv with hv | hv
    · rcases hv with ⟨row, hrow, hvalue⟩
      exact ⟨row, by simp [hrow], hvalue⟩
    · rcases hv with ⟨row, hrow, hvalue⟩
      exact ⟨row, by simp [hrow], hvalue⟩

theorem rowSpan_append {n : ℕ} (rows rows' : List (BoolVector n)) :
    rowSpan (rows ++ rows') = rowSpan rows ⊔ rowSpan rows' := by
  unfold rowSpan
  rw [rowSet_append, Submodule.span_union]

theorem rowSpan_append_single_eq_of_mem {n : ℕ}
    (rows : List (BoolVector n)) (row : BoolVector n)
    (hrow : toF2 row ∈ rowSpan rows) :
    rowSpan (rows ++ [row]) = rowSpan rows := by
  rw [rowSpan_append]
  apply sup_eq_left.mpr
  unfold rowSpan
  apply Submodule.span_le.2
  intro v hv
  rcases hv with ⟨r, hr, hvalue⟩
  have hr' : r = row := by simpa using hr
  subst r
  simpa [rowSpan, hvalue] using hrow

theorem rowSpan_replace_of_mem {n : ℕ}
    (initial : List (BoolVector n)) (p : Fin n) (pivot row : BoolVector n)
    (rows : List (BoolVector n)) (hpivot : pivot ∈ initial) :
    rowSpan (initial ++ row :: rows) =
      rowSpan (initial ++ eliminateAt p pivot row :: rows) := by
  by_cases hrow : row p = true
  · have hrowF2 : toF2 row =
        toF2 (eliminateAt p pivot row) + toF2 pivot := by
      rw [eliminateAt_toF2]
      simp only [hrow, ↓reduceIte]
      rw [add_assoc, toF2_add_self]
      simp
    have helimF2 : toF2 (eliminateAt p pivot row) =
        toF2 row + toF2 pivot := by
      rw [eliminateAt_toF2]
      simp [hrow]
    unfold rowSpan
    apply le_antisymm
    · apply Submodule.span_le.2
      intro v hv
      rcases hv with ⟨r, hr, hvalue⟩
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hr | hr | hr
      · exact Submodule.subset_span ⟨r, by simp [hr], hvalue⟩
      · subst r
        rw [hrowF2] at hvalue
        rw [← hvalue]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨eliminateAt p pivot row, by simp, rfl⟩)
          (Submodule.subset_span ⟨pivot, by simp [hpivot], rfl⟩)
      · exact Submodule.subset_span ⟨r, by simp [hr], hvalue⟩
    · apply Submodule.span_le.2
      intro v hv
      rcases hv with ⟨r, hr, hvalue⟩
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hr | hr | hr
      · exact Submodule.subset_span ⟨r, by simp [hr], hvalue⟩
      · subst r
        rw [helimF2] at hvalue
        rw [← hvalue]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨row, by simp, rfl⟩)
          (Submodule.subset_span ⟨pivot, by simp [hpivot], rfl⟩)
      · exact Submodule.subset_span ⟨r, by simp [hr], hvalue⟩
  · simp [eliminateAt, hrow]

theorem rowSpan_initial_append_reduceAgainst_eq {n : ℕ}
    (initial : List (BoolVector n)) (basis : List (PivotRow n))
    (row : BoolVector n) :
    rowSpan (initial ++ pivotVectors basis ++ [row]) =
      rowSpan (initial ++ pivotVectors basis ++ [reduceAgainst basis row]) := by
  induction basis generalizing initial row with
  | nil => simp [pivotVectors, reduceAgainst]
  | cons b basis ih =>
      have hreplace := rowSpan_replace_of_mem
        (initial ++ b.2 :: pivotVectors basis) b.1 b.2 row [] (by simp)
      calc
        rowSpan (initial ++ pivotVectors (b :: basis) ++ [row]) =
            rowSpan ((initial ++ b.2 :: pivotVectors basis) ++
              [eliminateAt b.1 b.2 row]) := by
          simpa [pivotVectors, List.append_assoc] using hreplace
        _ = rowSpan ((initial ++ [b.2]) ++ pivotVectors basis ++
              [reduceAgainst basis (eliminateAt b.1 b.2 row)]) := by
          simpa [List.append_assoc] using
            (ih (initial := initial ++ [b.2])
              (row := eliminateAt b.1 b.2 row))
        _ = rowSpan (initial ++ pivotVectors (b :: basis) ++
              [reduceAgainst (b :: basis) row]) := by
          simp [pivotVectors, reduceAgainst, List.append_assoc]

theorem rowSpan_initial_append_clearPivot_eq {n : ℕ}
    (initial : List (BoolVector n)) (p : Fin n) (pivot : BoolVector n)
    (basis : List (PivotRow n)) (hpivot : pivot ∈ initial) :
    rowSpan (initial ++ pivotVectors basis) =
      rowSpan (initial ++ pivotVectors (clearPivot p pivot basis)) := by
  induction basis generalizing initial with
  | nil => simp [pivotVectors, clearPivot]
  | cons b basis ih =>
      have hreplace := rowSpan_replace_of_mem
        initial p pivot b.2 (pivotVectors basis) hpivot
      calc
        rowSpan (initial ++ pivotVectors (b :: basis)) =
            rowSpan (initial ++ eliminateAt p pivot b.2 ::
              pivotVectors basis) := by
          simpa [pivotVectors, clearPivot, List.append_assoc] using hreplace
        _ = rowSpan ((initial ++ [eliminateAt p pivot b.2]) ++
              pivotVectors basis) := by
          simp [List.append_assoc]
        _ = rowSpan ((initial ++ [eliminateAt p pivot b.2]) ++
              pivotVectors (clearPivot p pivot basis)) := by
          exact ih (initial := initial ++ [eliminateAt p pivot b.2]) (by
            simp [hpivot])
        _ = rowSpan (initial ++ pivotVectors (clearPivot p pivot (b :: basis))) := by
          simp [pivotVectors, clearPivot, List.append_assoc]

theorem rowSpan_insertPivotRow_eq {n : ℕ}
    (basis : List (PivotRow n)) (row : BoolVector n) :
    rowSpan (pivotVectors (insertPivotRow basis row)) =
      rowSpan (pivotVectors basis ++ [row]) := by
  let reduced := reduceAgainst basis row
  cases hfirst : firstTrue? reduced with
  | none =>
      have hzero : toF2 reduced ∈ rowSpan (pivotVectors basis) := by
        rw [toF2_eq_zero_of_firstTrue?_eq_none reduced hfirst]
        exact (rowSpan (pivotVectors basis)).zero_mem
      have happ := rowSpan_append_single_eq_of_mem (pivotVectors basis) reduced hzero
      have hreduce := rowSpan_initial_append_reduceAgainst_eq
        ([] : List (BoolVector n)) basis row
      calc
        rowSpan (pivotVectors (insertPivotRow basis row)) =
            rowSpan (pivotVectors basis) := by
          simp [insertPivotRow, reduced, hfirst]
        _ = rowSpan (pivotVectors basis ++ [reduced]) := happ.symm
        _ = rowSpan (pivotVectors basis ++ [row]) := by
          simpa [reduced] using hreduce.symm
  | some p =>
      have hclear := rowSpan_initial_append_clearPivot_eq
        ([reduced] : List (BoolVector n)) p reduced basis (by simp)
      have hreduce := rowSpan_initial_append_reduceAgainst_eq
        ([] : List (BoolVector n)) basis row
      have hperm := rowSpan_perm
        (List.perm_append_comm (l₁ := pivotVectors basis) (l₂ := [reduced]))
      calc
        rowSpan (pivotVectors (insertPivotRow basis row)) =
            rowSpan ([reduced] ++
              pivotVectors (clearPivot p reduced basis)) := by
          simp [insertPivotRow, reduced, hfirst, pivotVectors]
        _ = rowSpan ([reduced] ++ pivotVectors basis) := hclear.symm
        _ = rowSpan (pivotVectors basis ++ [reduced]) := hperm.symm
        _ = rowSpan (pivotVectors basis ++ [row]) := by
          simpa [reduced] using hreduce.symm

theorem rowSpan_fold_insertPivotRow_eq {n : ℕ}
    (basis : List (PivotRow n)) (rows : List (BoolVector n)) :
    rowSpan (pivotVectors (rows.foldl (fun acc row => insertPivotRow acc row) basis)) =
      rowSpan (pivotVectors basis ++ rows) := by
  induction rows generalizing basis with
  | nil => simp
  | cons row rows ih =>
      simp only [List.foldl]
      calc
        rowSpan (pivotVectors
            (rows.foldl (fun acc row => insertPivotRow acc row)
              (insertPivotRow basis row))) =
            rowSpan (pivotVectors (insertPivotRow basis row) ++ rows) :=
          ih (basis := insertPivotRow basis row)
        _ = rowSpan (pivotVectors (insertPivotRow basis row)) ⊔ rowSpan rows :=
          rowSpan_append _ _
        _ = rowSpan (pivotVectors basis ++ [row]) ⊔ rowSpan rows := by
          rw [rowSpan_insertPivotRow_eq]
        _ = rowSpan ((pivotVectors basis ++ [row]) ++ rows) :=
          (rowSpan_append _ _).symm
        _ = rowSpan (pivotVectors basis ++ (row :: rows)) := by
          simp [List.append_assoc]

theorem rowSpan_reduceRows_eq {n : ℕ} (rows : List (BoolVector n)) :
    rowSpan (pivotVectors (reduceRows rows)) = rowSpan rows := by
  have hfold := rowSpan_fold_insertPivotRow_eq
    ([] : List (PivotRow n)) rows
  simpa [reduceRows, pivotVectors] using hfold

theorem reducedBasis_reduceRows {n : ℕ} (rows : List (BoolVector n)) :
    ReducedBasis (reduceRows rows) := by
  have hfold : ∀ (xs : List (BoolVector n)) (basis : List (PivotRow n)),
      ReducedBasis basis →
        ReducedBasis (xs.foldl (fun acc row => insertPivotRow acc row) basis) := by
    intro xs
    induction xs with
    | nil =>
        intro basis hbasis
        simpa using hbasis
    | cons row xs ih =>
        intro basis hbasis
        simp only [List.foldl]
        exact ih (insertPivotRow basis row)
          (reducedBasis_insertPivotRow hbasis row)
  have hempty : ReducedBasis ([] : List (PivotRow n)) := by simp [ReducedBasis]
  simpa [reduceRows] using hfold rows [] hempty

theorem basisVectorFunction_range_eq_rowSet {n : ℕ}
    (basis : List (PivotRow n)) :
    Set.range (basisVectorFunction basis) = rowSet (pivotVectors basis) := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(basis.get i).2, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨basis.get i, List.get_mem basis i, rfl⟩
    · exact (basisVectorFunction_get basis i).symm
  · rintro ⟨row, hrow, hvalue⟩
    rcases List.mem_map.mp hrow with ⟨b, hb, hbr⟩
    obtain ⟨i, hi⟩ := List.get_of_mem hb
    refine ⟨i, ?_⟩
    calc
      basisVectorFunction basis i = toF2 (basis.get i).2 :=
        basisVectorFunction_get basis i
      _ = toF2 b.2 := by rw [hi]
      _ = toF2 row := by rw [hbr]
      _ = v := hvalue

theorem rowSpan_pivotVectors_eq_span_basisVectorFunction {n : ℕ}
    (basis : List (PivotRow n)) :
    rowSpan (pivotVectors basis) =
      Submodule.span (ZMod 2) (Set.range (basisVectorFunction basis)) := by
  unfold rowSpan
  rw [basisVectorFunction_range_eq_rowSet]

theorem pivotRank_eq_finrank_rowSpan {n : ℕ}
    (rows : List (BoolVector n)) :
    pivotRank rows = Module.finrank (ZMod 2) (rowSpan (pivotVectors (reduceRows rows))) := by
  have hli := linearIndependent_basisVectorFunction
    (reducedBasis_reduceRows rows)
  have hfin := finrank_span_eq_card hli
  rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
  simpa [pivotRank] using hfin.symm

/-- The number of pivots retained by row reduction is the dimension of the `F₂` span of the input
rows. -/
theorem pivotRank_eq_finrank_rowSpan_input {n : ℕ}
    (rows : List (BoolVector n)) :
    pivotRank rows = Module.finrank (ZMod 2) (rowSpan rows) := by
  rw [pivotRank_eq_finrank_rowSpan, rowSpan_reduceRows_eq]

/-- The finite set of `F₂` vectors represented by a list of Boolean rows. -/
def rowFinset {n : ℕ} (rows : List (BoolVector n)) :
    Finset (Fin n → (ZMod 2)) := (rows.map toF2).toFinset

/-- Read an `F₂` vector as a Boolean row. -/
def fromF2 {n : ℕ} (v : Fin n → (ZMod 2)) : BoolVector n :=
  fun i => bitEquiv.symm (v i)

@[simp] theorem toF2_fromF2 {n : ℕ} (v : Fin n → (ZMod 2)) :
    toF2 (fromF2 v) = v := by
  funext i
  simp [toF2, fromF2]

@[simp] theorem fromF2_toF2 {n : ℕ} (row : BoolVector n) :
    fromF2 (toF2 row) = row := by
  funext i
  simp [toF2, fromF2]

/-! ## Membership and characteristic closure

The canonical local code records the characteristic function of the span of the vectors selected
by an input table.  The reducer above evaluates that characteristic function without proofs:
reduce a queried vector against the retained pivots and test whether the remainder is zero.  The
lemmas below prove that this test decides membership in the `F₂` span.
-/

theorem rowSpan_append_zero_eq {n : ℕ}
    (basis : List (PivotRow n)) (row : BoolVector n)
    (hzero : toF2 row = 0) :
    rowSpan (pivotVectors basis ++ [row]) = rowSpan (pivotVectors basis) := by
  rw [rowSpan_append]
  apply sup_eq_left.mpr
  unfold rowSpan
  apply Submodule.span_le.2
  rintro v ⟨r, hr, hvalue⟩
  have hr' : r = row := by simpa using hr
  subst r
  rw [hzero] at hvalue
  rw [← hvalue]
  exact (rowSpan (pivotVectors basis)).zero_mem

theorem finrank_rowSpan_pivotVectors_eq_length {n : ℕ}
    {basis : List (PivotRow n)} (hbasis : ReducedBasis basis) :
    Module.finrank (ZMod 2) (rowSpan (pivotVectors basis)) = basis.length := by
  have hli := linearIndependent_basisVectorFunction hbasis
  have hfin := finrank_span_eq_card hli
  rw [rowSpan_pivotVectors_eq_span_basisVectorFunction]
  simpa using hfin

theorem firstTrue_none_iff_mem_rowSpan {n : ℕ}
    {basis : List (PivotRow n)} (hbasis : ReducedBasis basis)
    (row : BoolVector n) :
    firstTrue? (reduceAgainst basis row) = none ↔
      toF2 row ∈ rowSpan (pivotVectors basis) := by
  constructor
  · intro hnone
    have hzero := toF2_eq_zero_of_firstTrue?_eq_none
      (reduceAgainst basis row) hnone
    have hspan0 := rowSpan_initial_append_reduceAgainst_eq
      ([] : List (BoolVector n)) basis row
    have hspan :
        rowSpan (pivotVectors basis ++ [row]) =
          rowSpan (pivotVectors basis ++ [reduceAgainst basis row]) := by
      simpa using hspan0
    have hv : toF2 row ∈ rowSpan (pivotVectors basis ++ [row]) := by
      apply Submodule.subset_span
      exact ⟨row, by simp, rfl⟩
    rw [hspan] at hv
    rw [rowSpan_append_zero_eq basis (reduceAgainst basis row) hzero] at hv
    exact hv
  · intro hmem
    by_contra hnot
    cases hfirst : firstTrue? (reduceAgainst basis row) with
    | none => exact hnot hfirst
    | some p =>
      have hnew := reducedBasis_insertPivotRow hbasis row
      have hlen : (insertPivotRow basis row).length = basis.length + 1 := by
        simp [insertPivotRow, hfirst, clearPivot]
      have hfinnew :
          Module.finrank (ZMod 2)
              (rowSpan (pivotVectors (insertPivotRow basis row))) =
            (insertPivotRow basis row).length :=
        finrank_rowSpan_pivotVectors_eq_length hnew
      have hfinnew' :
          Module.finrank (ZMod 2)
              (rowSpan (pivotVectors (insertPivotRow basis row))) =
            basis.length + 1 := by
        rw [hfinnew, hlen]
      have hspan := rowSpan_insertPivotRow_eq basis row
      have hrowspan :
          rowSpan (pivotVectors (insertPivotRow basis row)) =
            rowSpan (pivotVectors basis) := by
        rw [hspan, rowSpan_append_single_eq_of_mem _ row hmem]
      have hfinold := finrank_rowSpan_pivotVectors_eq_length hbasis
      rw [hrowspan, hfinold] at hfinnew'
      omega

theorem rowSpan_cons_eliminateAt_eq {n : ℕ}
    (p : Fin n) (pivot row : BoolVector n) (rows : List (BoolVector n)) :
    rowSpan (pivot :: row :: rows) =
      rowSpan (pivot :: eliminateAt p pivot row :: rows) := by
  by_cases hrow : row p = true
  · unfold rowSpan
    rw [rowSet_cons, rowSet_cons, rowSet_cons, rowSet_cons]
    apply le_antisymm
    · apply Submodule.span_le.2
      intro v hv
      rcases Set.mem_insert_iff.mp hv with hv | hv
      · subst v
        exact Submodule.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl))
      rcases Set.mem_insert_iff.mp hv with hv | hv
      · have hrowF2 : toF2 row =
            toF2 (eliminateAt p pivot row) + toF2 pivot := by
          rw [eliminateAt_toF2]
          simp only [hrow, ↓reduceIte]
          rw [add_assoc, toF2_add_self]
          simp
        subst v
        rw [hrowF2]
        exact Submodule.add_mem _
          (Submodule.subset_span (Set.mem_insert_iff.mpr (Or.inr
            (Set.mem_insert_iff.mpr (Or.inl rfl)))))
          (Submodule.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl)))
      · exact Submodule.subset_span (Set.mem_insert_iff.mpr (Or.inr
          (Set.mem_insert_iff.mpr (Or.inr hv))))
    · apply Submodule.span_le.2
      intro v hv
      rcases Set.mem_insert_iff.mp hv with hv | hv
      · subst v
        exact Submodule.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl))
      rcases Set.mem_insert_iff.mp hv with hv | hv
      · have hrowF2 : toF2 (eliminateAt p pivot row) =
            toF2 row + toF2 pivot := by
          rw [eliminateAt_toF2]
          simp [hrow]
        subst v
        rw [hrowF2]
        exact Submodule.add_mem _
          (Submodule.subset_span (Set.mem_insert_iff.mpr (Or.inr
            (Set.mem_insert_iff.mpr (Or.inl rfl)))))
          (Submodule.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl)))
      · exact Submodule.subset_span (Set.mem_insert_iff.mpr (Or.inr
          (Set.mem_insert_iff.mpr (Or.inr hv))))
  · simp [rowSpan, eliminateAt, hrow]

/-- Decide whether the queried Boolean row lies in the span of the input rows. -/
def rowSpanMember {n : ℕ} (rows : List (BoolVector n)) : BoolVector n → Bool :=
  let basis := reduceRows rows
  fun row => decide (firstTrue? (reduceAgainst basis row) = none)

@[simp] theorem rowSpanMember_eq_true {n : ℕ} (rows : List (BoolVector n))
    (row : BoolVector n) : rowSpanMember rows row = true ↔ toF2 row ∈ rowSpan rows := by
  rw [rowSpanMember, decide_eq_true_eq, firstTrue_none_iff_mem_rowSpan (reducedBasis_reduceRows rows),
    rowSpan_reduceRows_eq]

/-- Adding rows preserves the computed rank exactly when their span is already contained. -/
theorem pivotRank_append_eq_iff {n : ℕ} (rows added : List (BoolVector n)) :
    pivotRank (rows ++ added) = pivotRank rows ↔ rowSpan added ≤ rowSpan rows := by
  rw [pivotRank_eq_finrank_rowSpan_input, pivotRank_eq_finrank_rowSpan_input, rowSpan_append]
  constructor
  · intro h
    have hspan := Submodule.eq_of_le_of_finrank_eq
      (le_sup_left : rowSpan rows ≤ rowSpan rows ⊔ rowSpan added) h.symm
    rw [hspan]
    exact le_sup_right
  · intro h
    rw [sup_eq_left.mpr h]

/-- Rank is additive under row concatenation exactly when the two spans meet only at zero. -/
theorem pivotRank_append_eq_add_iff {n : ℕ} (rows added : List (BoolVector n)) :
    pivotRank (rows ++ added) = pivotRank rows + pivotRank added ↔
      rowSpan rows ⊓ rowSpan added = ⊥ := by
  rw [pivotRank_eq_finrank_rowSpan_input (rows ++ added),
    pivotRank_eq_finrank_rowSpan_input rows, pivotRank_eq_finrank_rowSpan_input added,
    rowSpan_append, ← Submodule.finrank_eq_zero]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (rowSpan rows) (rowSpan added)
  omega

/-- The number of retained rows in a reduced basis is bounded by the column count. -/
theorem reducedBasis_length_le {n : ℕ} {basis : List (PivotRow n)} (h : ReducedBasis basis) :
    basis.length ≤ n := by
  rw [← finrank_rowSpan_pivotVectors_eq_length h]
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    Submodule.finrank_le (rowSpan (pivotVectors basis))

/-- With `n` columns, an insertion uses at most `2 * n` row passes and one pivot search. -/
theorem rowReductionWorkAux_le_of_reducedBasis {n : ℕ} (rows : List (BoolVector n))
    (basis : List (PivotRow n)) (h : ReducedBasis basis) :
    rowReductionWorkAux rows basis ≤ rows.length * ((2 * n + 1) * (n + 1)) := by
  induction rows generalizing basis with
  | nil => simp [rowReductionWorkAux]
  | cons row rows ih =>
    have hwork : rowReductionInsertWork basis ≤ (2 * n + 1) * (n + 1) := by
      have hlen := reducedBasis_length_le h
      exact Nat.mul_le_mul_right _ (show 2 * basis.length + 1 ≤ 2 * n + 1 by omega)
    rw [rowReductionWorkAux, List.length_cons, Nat.succ_mul, Nat.add_comm (rows.length * _)]
    exact Nat.add_le_add hwork (ih _ (reducedBasis_insertPivotRow h row))

/-- The row-cell work is linear in the row count and quadratic in the number of columns. -/
theorem rowReductionWork_le_of_width {n : ℕ} (rows : List (BoolVector n)) :
    rowReductionWork rows ≤ rows.length * ((2 * n + 1) * (n + 1)) :=
  rowReductionWorkAux_le_of_reducedBasis rows [] trivial

end ForMathlib.BinaryRowReduction
