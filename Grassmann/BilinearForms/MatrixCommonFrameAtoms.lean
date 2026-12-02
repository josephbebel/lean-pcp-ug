import Grassmann.BilinearForms.PhaseKernel.FiberProductUniformity

/-!
# Incidence atoms for matrix common frames

This file formalizes the finite-geometric rigidity step in the exact matrix common-frame theorem.
Row and column atoms are fibers of one nonzero matrix readout.  Their exact
intersection laws imply that every pairwise-disjoint nonempty atom family lies
inside one pure-row, pure-column, or mixed generalized-cross partition.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- One of the three common partitions occurring in the matrix common-frame theorem. -/
inductive MatrixCrossFrame (p q : ℕ) where
  /-- All fibers of one nonzero row readout. -/
  | row (u : NonzeroVector p)
  /-- All fibers of one nonzero column readout. -/
  | column (v : NonzeroVector q)
  /-- Row atoms `uᵀT = w` with `⟨v,w⟩ = sigma` together with column atoms `T v = c` with
`⟨u,c⟩ = sigma + 1`. -/
  | mixed (u : NonzeroVector p) (v : NonzeroVector q) (sigma : F2)

/-- A row-readout fiber or a column-readout fiber. -/
inductive MatrixIncidenceAtom (p q : ℕ) where
  /-- The matrices satisfying `uᵀ T = w`. -/
  | row (u : NonzeroVector p) (w : Fin q → F2)
  /-- The matrices satisfying `T v = c`. -/
  | column (v : NonzeroVector q) (c : Fin p → F2)

namespace MatrixIncidenceAtom

/-- The set of matrices in an incidence atom. -/
def carrier {p q : ℕ} : MatrixIncidenceAtom p q → Set (MatrixSpace p q)
  | .row u w => {T | rowReadout u.1 T = w}
  | .column v c => {T | columnReadout T v.1 = c}

/-- An atom belongs to a common frame when it is one of that frame's partition atoms. -/
def BelongsToFrame {p q : ℕ} :
    MatrixCrossFrame p q → MatrixIncidenceAtom p q → Prop
  | .row u, .row u' _ => u' = u
  | .row _, .column _ _ => False
  | .column _, .row _ _ => False
  | .column v, .column v' _ => v' = v
  | .mixed u v sigma, .row u' w => u' = u ∧ dotProduct v.1 w = sigma
  | .mixed u v sigma, .column v' c => v' = v ∧ dotProduct u.1 c = sigma + 1

/-- Two row atoms are disjoint exactly when they have the same direction and
different labels. -/
theorem row_disjoint_iff {p q : ℕ} (u u' : NonzeroVector p)
    (w w' : Fin q → F2) :
    Disjoint (carrier (.row u w)) (carrier (.row u' w')) ↔
      u = u' ∧ w ≠ w' := by
  constructor
  · intro hdisjoint
    have huu' : u = u' := by
      by_contra hne
      have hvalue : u.1 ≠ u'.1 := by
        intro heq
        exact hne (Subtype.ext heq)
      obtain ⟨T, hT⟩ := jointRowReadout_surjective u.2 u'.2 hvalue (w, w')
      have hTleft : rowReadout u.1 T = w := congrArg Prod.fst hT
      have hTright : rowReadout u'.1 T = w' := congrArg Prod.snd hT
      exact (Set.disjoint_left.1 hdisjoint hTleft hTright).elim
    subst u'
    refine ⟨rfl, ?_⟩
    intro hww'
    subst w'
    obtain ⟨T, hT⟩ := rowReadoutLinear_surjective (q := q) u.2 w
    exact Set.disjoint_left.1 hdisjoint hT hT
  · rintro ⟨rfl, hww'⟩
    refine Set.disjoint_left.2 ?_
    intro T hT hT'
    exact hww' (hT.symm.trans hT')

/-- Two column atoms are disjoint exactly when they have the same direction and
different labels. -/
theorem column_disjoint_iff {p q : ℕ} (v v' : NonzeroVector q)
    (c c' : Fin p → F2) :
    Disjoint (carrier (.column v c)) (carrier (.column v' c')) ↔
      v = v' ∧ c ≠ c' := by
  constructor
  · intro hdisjoint
    have hvv' : v = v' := by
      by_contra hne
      have hvalue : v.1 ≠ v'.1 := by
        intro heq
        exact hne (Subtype.ext heq)
      obtain ⟨S, hS⟩ := jointRowReadout_surjective v.2 v'.2 hvalue (c, c')
      have hSleft : rowReadout v.1 S = c := congrArg Prod.fst hS
      have hSright : rowReadout v'.1 S = c' := congrArg Prod.snd hS
      have hleft : Matrix.transpose S ∈ carrier (.column v c) := by
        change columnReadout S.transpose v.1 = c
        rw [columnReadout_transpose]
        exact hSleft
      have hright : Matrix.transpose S ∈ carrier (.column v' c') := by
        change columnReadout S.transpose v'.1 = c'
        rw [columnReadout_transpose]
        exact hSright
      exact (Set.disjoint_left.1 hdisjoint hleft hright).elim
    subst v'
    refine ⟨rfl, ?_⟩
    intro hcc'
    subst c'
    obtain ⟨S, hS⟩ := rowReadoutLinear_surjective (q := p) v.2 c
    have hT : Matrix.transpose S ∈ carrier (.column v c) := by
      change columnReadout S.transpose v.1 = c
      rw [columnReadout_transpose]
      exact hS
    exact Set.disjoint_left.1 hdisjoint hT hT
  · rintro ⟨rfl, hcc'⟩
    refine Set.disjoint_left.2 ?_
    intro T hT hT'
    exact hcc' (hT.symm.trans hT')

/-- The row atom `uᵀT = w` and the column atom `T v = c` are disjoint exactly when
`⟨v,w⟩ ≠ ⟨u,c⟩`, since both scalars equal `uᵀ T v` on a common matrix. -/
theorem row_column_disjoint_iff {p q : ℕ} (u : NonzeroVector p)
    (v : NonzeroVector q) (w : Fin q → F2) (c : Fin p → F2) :
    Disjoint (carrier (.row u w)) (carrier (.column v c)) ↔
      dotProduct v.1 w ≠ dotProduct u.1 c := by
  constructor
  · intro hdisjoint hcompatible
    let pair : CompatibleRowColumn u.1 v.1 := ⟨(w, c), by
      change dotProduct v.1 w + dotProduct u.1 c = 0
      rw [hcompatible]
      exact f2_add_self _⟩
    obtain ⟨T, hT⟩ := rowColumnReadoutLinear_surjective u v pair
    have hpair := congrArg Subtype.val hT
    have hrow : T ∈ carrier (.row u w) := congrArg Prod.fst hpair
    have hcolumn : T ∈ carrier (.column v c) := congrArg Prod.snd hpair
    exact Set.disjoint_left.1 hdisjoint hrow hcolumn
  · intro hincompatible
    refine Set.disjoint_left.2 ?_
    intro T hrow hcolumn
    apply hincompatible
    rw [← hrow, ← hcolumn]
    exact dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T

/-- Every pairwise-disjoint nonempty family of matrix incidence atoms is contained
in one common generalized-cross frame. -/
theorem exists_frame_of_pairwise_disjoint {p q : ℕ}
    (atoms : Set (MatrixIncidenceAtom p q)) (hnonempty : atoms.Nonempty)
    (hdisjoint : atoms.Pairwise fun a b => Disjoint a.carrier b.carrier) :
    ∃ frame : MatrixCrossFrame p q, ∀ a ∈ atoms, a.BelongsToFrame frame := by
  by_cases hrow : ∃ u w, MatrixIncidenceAtom.row u w ∈ atoms
  · obtain ⟨u, w, huw⟩ := hrow
    have allRows : ∀ u' w', MatrixIncidenceAtom.row u' w' ∈ atoms → u' = u := by
      intro u' w' hu'w'
      by_cases heq : MatrixIncidenceAtom.row u' w' = MatrixIncidenceAtom.row u w
      · cases heq
        rfl
      · have hpair := hdisjoint hu'w' huw heq
        exact (row_disjoint_iff u' u w' w).1 hpair |>.1
    by_cases hcolumn : ∃ v c, MatrixIncidenceAtom.column v c ∈ atoms
    · obtain ⟨v, c, hvc⟩ := hcolumn
      have allColumns : ∀ v' c', MatrixIncidenceAtom.column v' c' ∈ atoms → v' = v := by
        intro v' c' hv'c'
        by_cases heq : MatrixIncidenceAtom.column v' c' = MatrixIncidenceAtom.column v c
        · cases heq
          rfl
        · have hpair := hdisjoint hv'c' hvc heq
          exact (column_disjoint_iff v' v c' c).1 hpair |>.1
      let sigma := dotProduct v.1 w
      refine ⟨.mixed u v sigma, ?_⟩
      intro a ha
      cases a with
      | row u' w' =>
          have hu' : u' = u := allRows u' w' ha
          subst u'
          refine ⟨rfl, ?_⟩
          have hbase : dotProduct v.1 w ≠ dotProduct u.1 c :=
            (row_column_disjoint_iff u v w c).1
              (hdisjoint huw hvc (by simp))
          have hother : dotProduct v.1 w' ≠ dotProduct u.1 c :=
            (row_column_disjoint_iff u v w' c).1
              (hdisjoint ha hvc (by simp))
          change dotProduct v.1 w' = dotProduct v.1 w
          rw [(f2_eq_add_one_iff_ne _ _).2 hother,
            (f2_eq_add_one_iff_ne _ _).2 hbase]
      | column v' c' =>
          have hv' : v' = v := allColumns v' c' ha
          subst v'
          refine ⟨rfl, ?_⟩
          have hother : dotProduct v.1 w ≠ dotProduct u.1 c' :=
            (row_column_disjoint_iff u v w c').1
              (hdisjoint huw ha (by simp))
          exact (f2_eq_add_one_iff_ne _ _).2 hother.symm
    · refine ⟨.row u, ?_⟩
      intro a ha
      cases a with
      | row u' w' => exact allRows u' w' ha
      | column v c => exact (hcolumn ⟨v, c, ha⟩).elim
  · obtain ⟨a, ha⟩ := hnonempty
    cases a with
    | row u w => exact (hrow ⟨u, w, ha⟩).elim
    | column v c =>
        have allColumns : ∀ v' c', MatrixIncidenceAtom.column v' c' ∈ atoms → v' = v := by
          intro v' c' hv'c'
          by_cases heq : MatrixIncidenceAtom.column v' c' = MatrixIncidenceAtom.column v c
          · cases heq
            rfl
          · have hpair := hdisjoint hv'c' ha heq
            exact (column_disjoint_iff v' v c' c).1 hpair |>.1
        refine ⟨.column v, ?_⟩
        intro a' ha'
        cases a' with
        | row u' w' => exact (hrow ⟨u', w', ha'⟩).elim
        | column v' c' => exact allColumns v' c' ha'

end MatrixIncidenceAtom

end
end Grassmann.BilinearForms
