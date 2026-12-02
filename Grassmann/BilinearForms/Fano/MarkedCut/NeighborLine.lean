import Grassmann.BilinearForms.Fano.MarkedCut.PairCount

/-!
# Fano lines formed by row-marked neighbors

The three plane normals through a fixed Fano point form a line in the dual Fano plane: their sum is
zero.  Consequently, a plane normal `n` and any two distinct row-marked neighbors of `n` (planes
whose overlap with `n` is blocked by the row mark of the local cross on `n`) satisfy the same linear
relation, and `n` has no third row-marked neighbor.

This relation sharpens the counting bound `card_le_five_of_pairwise_rowMarkedNeighbor_cover`: a
family of plane normals in which every distinct pair is covered by a row mark has at most three
members (`card_le_three_of_pairwise_rowMarkedNeighbor_cover`), and three such normals either form
a dual Fano line or carry cyclically oriented marks.  For planes on the column side of the marked
cut (outside `fanoOffsetTypePlanes`), four or more of them contain a column-connected pair with a
common column direction (`exists_connected_pair_with_common_columnDirection_of_four_le_card`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

/-- The sum of two distinct plane normals through a Fano point is the unique
third plane normal through that point. -/
theorem add_eq_third_of_distinct_planes_through_fanoPoint
    (x : NonzeroVector 3) (n a b : FanoPlanesThroughPoint x)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b) :
    n.1.1 + a.1.1 = b.1.1 := by
  have hsumNe : n.1.1 + a.1.1 ≠ 0 := by
    intro hsum
    apply hna
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact (f2_add_eq_zero_iff_eq (n.1.1 i) (a.1.1 i)).mp
      (congrFun hsum i)
  let sumNormal : NonzeroVector 3 := ⟨n.1.1 + a.1.1, hsumNe⟩
  have hsumMem : sumNormal.1 ∈ fanoPlane x := by
    exact (fanoPlane x).add_mem
      ((fanoPlanesThroughPointEquiv x n).2)
      ((fanoPlanesThroughPointEquiv x a).2)
  let sumPoint : FanoPlanePoint x := ⟨sumNormal, hsumMem⟩
  let sumPlane : FanoPlanesThroughPoint x :=
    (fanoPlanesThroughPointEquiv x).symm sumPoint
  have hsumPlaneVal : sumPlane.1.1 = n.1.1 + a.1.1 := by
    rfl
  have hsumPlaneNeN : sumPlane ≠ n := by
    intro heq
    have hv : n.1.1 + a.1.1 = n.1.1 := by
      rw [← hsumPlaneVal]
      exact congrArg (fun plane : FanoPlanesThroughPoint x ↦ plane.1.1) heq
    apply a.1.2
    funext i
    apply add_left_cancel (a := n.1.1 i)
    simpa using congrFun hv i
  have hsumPlaneNeA : sumPlane ≠ a := by
    intro heq
    have hv : n.1.1 + a.1.1 = a.1.1 := by
      rw [← hsumPlaneVal]
      exact congrArg (fun plane : FanoPlanesThroughPoint x ↦ plane.1.1) heq
    apply n.1.2
    funext i
    apply add_right_cancel (b := a.1.1 i)
    simpa [add_comm] using congrFun hv i
  have hall : ({n, a, b} : Finset (FanoPlanesThroughPoint x)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_fanoPlanesThroughPoint]
    simp [hna, hnb, hab]
  have hsumIn : sumPlane ∈ ({n, a, b} : Finset (FanoPlanesThroughPoint x)) := by
    rw [hall]
    exact Finset.mem_univ sumPlane
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsumIn
  rcases hsumIn with heq | heq | heq
  · exact False.elim (hsumPlaneNeN heq)
  · exact False.elim (hsumPlaneNeA heq)
  · rw [← hsumPlaneVal]
    exact congrArg (fun plane : FanoPlanesThroughPoint x ↦ plane.1.1) heq

/-- The three distinct plane normals through a Fano point sum to zero. -/
theorem add_add_eq_zero_of_distinct_planes_through_fanoPoint
    (x : NonzeroVector 3) (n a b : FanoPlanesThroughPoint x)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b) :
    n.1.1 + a.1.1 + b.1.1 = 0 := by
  rw [add_eq_third_of_distinct_planes_through_fanoPoint x n a b hna hnb hab]
  funext i
  exact f2_add_self (b.1.1 i)

/-- A Fano line has a unique third point once its first two points are fixed. -/
theorem fanoLine_third_unique (u v w z : NonzeroVector 3)
    (hw : u.1 + v.1 + w.1 = 0) (hz : u.1 + v.1 + z.1 = 0) :
    w = z := by
  apply Subtype.ext
  funext i
  have hwi := (f2_add_eq_zero_iff_eq
    (u.1 i + v.1 i) (w.1 i)).mp (congrFun hw i)
  have hzi := (f2_add_eq_zero_iff_eq
    (u.1 i + v.1 i) (z.1 i)).mp (congrFun hz i)
  exact hwi.symm.trans hzi

/-- Two distinct members of the other-plane set, together with the selected
normal, satisfy the Fano-line equation. -/
theorem add_add_eq_zero_of_mem_fanoOtherPlaneNormalsAtPoint
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x)
    (a b : NonzeroVector 3)
    (ha : a ∈ fanoOtherPlaneNormalsAtPoint x n)
    (hb : b ∈ fanoOtherPlaneNormalsAtPoint x n) (hab : a ≠ b) :
    n.1.1 + a.1 + b.1 = 0 := by
  have haData := (mem_fanoOtherPlaneNormalsAtPoint_iff x n a).mp ha
  have hbData := (mem_fanoOtherPlaneNormalsAtPoint_iff x n b).mp hb
  let aPlane : FanoPlanesThroughPoint x := ⟨a, haData.2⟩
  let bPlane : FanoPlanesThroughPoint x := ⟨b, hbData.2⟩
  apply add_add_eq_zero_of_distinct_planes_through_fanoPoint x n aPlane bPlane
  · intro heq
    apply haData.1
    exact (congrArg Subtype.val heq).symm
  · intro heq
    apply hbData.1
    exact (congrArg Subtype.val heq).symm
  · intro heq
    apply hab
    exact congrArg Subtype.val heq

namespace Cross

/-- Two distinct row-marked neighbors of a plane, together with that plane's
normal, satisfy the Fano-line equation determined by the row mark. -/
theorem add_add_eq_zero_of_mem_fanoRowMarkedNeighbors
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n x a b : NonzeroVector 3) (hxn : x.1 ∈ fanoPlane n)
    (hrow : (localCross n).rowDirection? = some x)
    (ha : a ∈ fanoRowMarkedNeighbors localCross n)
    (hb : b ∈ fanoRowMarkedNeighbors localCross n) (hab : a ≠ b) :
    n.1 + a.1 + b.1 = 0 := by
  rw [fanoRowMarkedNeighbors_eq_of_rowDirection_eq
    localCross n x hxn hrow] at ha hb
  exact add_add_eq_zero_of_mem_fanoOtherPlaneNormalsAtPoint
    x ⟨n, hxn⟩ a b ha hb hab

/-- Any two distinct members of one row-marked neighbor set form a Fano line
with the marked plane normal. -/
theorem add_add_eq_zero_of_two_mem_fanoRowMarkedNeighbors
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n a b : NonzeroVector 3)
    (ha : a ∈ fanoRowMarkedNeighbors localCross n)
    (hb : b ∈ fanoRowMarkedNeighbors localCross n) (hab : a ≠ b) :
    n.1 + a.1 + b.1 = 0 := by
  generalize hdirection : (localCross n).rowDirection? = direction
  cases direction with
  | none =>
      unfold fanoRowMarkedNeighbors at ha
      rw [hdirection] at ha
      simp at ha
  | some x =>
      by_cases hxn : x.1 ∈ fanoPlane n
      · exact add_add_eq_zero_of_mem_fanoRowMarkedNeighbors
          localCross n x a b hxn hdirection ha hb hab
      · unfold fanoRowMarkedNeighbors at ha
        rw [hdirection] at ha
        simp [hxn] at ha

/-- Once two distinct normals are row-marked neighbors of `n`, no third
distinct normal can be another row-marked neighbor of `n`. -/
theorem not_mem_fanoRowMarkedNeighbors_of_two_mem
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n a b c : NonzeroVector 3)
    (ha : a ∈ fanoRowMarkedNeighbors localCross n)
    (hb : b ∈ fanoRowMarkedNeighbors localCross n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c ∉ fanoRowMarkedNeighbors localCross n := by
  intro hc
  have hsubset : ({a, b, c} : Finset (NonzeroVector 3)) ⊆
      fanoRowMarkedNeighbors localCross n := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard := Finset.card_le_card hsubset
  have hbound := card_fanoRowMarkedNeighbors_le_two localCross n
  have htriple : ({a, b, c} : Finset (NonzeroVector 3)).card = 3 := by
    simp [hab, hac, hbc]
  omega

/-- Four distinct planes cannot be pairwise row-mark covered if one endpoint
already marks two of the other three.  The Fano-line equation, rather than
only the outdegree bound, supplies the contradiction. -/
theorem false_of_two_marks_among_four_pairwise_covered
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3))
    (hcover : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      v ∈ fanoRowMarkedNeighbors localCross u ∨
        u ∈ fanoRowMarkedNeighbors localCross v)
    (n a b c : NonzeroVector 3)
    (hn : n ∈ s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hna : n ≠ a) (hnb : n ≠ b) (hnc : n ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnaMarked : a ∈ fanoRowMarkedNeighbors localCross n)
    (hnbMarked : b ∈ fanoRowMarkedNeighbors localCross n) : False := by
  have hlineN := add_add_eq_zero_of_two_mem_fanoRowMarkedNeighbors
    localCross n a b hnaMarked hnbMarked hab
  have hncNotMarked : c ∉ fanoRowMarkedNeighbors localCross n :=
    not_mem_fanoRowMarkedNeighbors_of_two_mem
      localCross n a b c hnaMarked hnbMarked hab hac hbc
  have hcnMarked : n ∈ fanoRowMarkedNeighbors localCross c :=
    (hcover c hc n hn hnc.symm).resolve_right hncNotMarked
  have hcaNotMarked : a ∉ fanoRowMarkedNeighbors localCross c := by
    intro hcaMarked
    have hlineC := add_add_eq_zero_of_two_mem_fanoRowMarkedNeighbors
      localCross c n a hcnMarked hcaMarked hna
    have hbcEq : b = c := fanoLine_third_unique n a b c hlineN (by
      simpa [add_comm, add_left_comm, add_assoc] using hlineC)
    exact hbc hbcEq
  have hcbNotMarked : b ∉ fanoRowMarkedNeighbors localCross c := by
    intro hcbMarked
    have hlineC := add_add_eq_zero_of_two_mem_fanoRowMarkedNeighbors
      localCross c n b hcnMarked hcbMarked hnb
    have hacEq : a = c := fanoLine_third_unique n b a c (by
      simpa [add_comm, add_left_comm, add_assoc] using hlineN) (by
      simpa [add_comm, add_left_comm, add_assoc] using hlineC)
    exact hac hacEq
  have hacMarked : c ∈ fanoRowMarkedNeighbors localCross a :=
    (hcover a ha c hc hac).resolve_right hcaNotMarked
  have hbcMarked : c ∈ fanoRowMarkedNeighbors localCross b :=
    (hcover b hb c hc hbc).resolve_right hcbNotMarked
  rcases hcover a ha b hb hab with habMarked | hbaMarked
  · have hlineA := add_add_eq_zero_of_two_mem_fanoRowMarkedNeighbors
      localCross a b c habMarked hacMarked hbc
    have hncEq : n = c := fanoLine_third_unique a b n c (by
      simpa [add_comm, add_left_comm, add_assoc] using hlineN) hlineA
    exact hnc hncEq
  · have hlineB := add_add_eq_zero_of_two_mem_fanoRowMarkedNeighbors
      localCross b a c hbaMarked hbcMarked hac
    have hncEq : n = c := fanoLine_third_unique a b n c (by
      simpa [add_comm, add_left_comm, add_assoc] using hlineN) (by
      simpa [add_comm, add_left_comm, add_assoc] using hlineB)
    exact hnc hncEq

/-- Every family of plane normals in which each distinct pair is covered by a row mark of one of
its endpoints has at most three members.  This sharpens
`card_le_five_of_pairwise_rowMarkedNeighbor_cover` by using the Fano-line equation. -/
theorem card_le_three_of_pairwise_rowMarkedNeighbor_cover
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3))
    (hcover : ∀ n ∈ s, ∀ m ∈ s, n ≠ m →
      m ∈ fanoRowMarkedNeighbors localCross n ∨
        n ∈ fanoRowMarkedNeighbors localCross m) :
    s.card ≤ 3 := by
  by_contra hcard
  have hfour : 3 < s.card := Nat.lt_of_not_ge hcard
  rcases Finset.three_lt_card.mp hfour with
    ⟨n, hn, a, ha, b, hb, c, hc, hna, hnb, hnc, hab, hac, hbc⟩
  by_cases hnaMarked : a ∈ fanoRowMarkedNeighbors localCross n
  · by_cases hnbMarked : b ∈ fanoRowMarkedNeighbors localCross n
    · exact false_of_two_marks_among_four_pairwise_covered
        localCross s hcover n a b c hn ha hb hc hna hnb hnc hab hac hbc
          hnaMarked hnbMarked
    · by_cases hncMarked : c ∈ fanoRowMarkedNeighbors localCross n
      · exact false_of_two_marks_among_four_pairwise_covered
          localCross s hcover n a c b hn ha hc hb hna hnc hnb hac hab hbc.symm
            hnaMarked hncMarked
      · have hbnMarked : n ∈ fanoRowMarkedNeighbors localCross b :=
          (hcover n hn b hb hnb).resolve_left hnbMarked
        have hcnMarked : n ∈ fanoRowMarkedNeighbors localCross c :=
          (hcover n hn c hc hnc).resolve_left hncMarked
        rcases hcover b hb c hc hbc with hbcMarked | hcbMarked
        · exact false_of_two_marks_among_four_pairwise_covered
            localCross s hcover b n c a hb hn hc ha hnb.symm hbc hab.symm
              hnc hna hac.symm hbnMarked hbcMarked
        · exact false_of_two_marks_among_four_pairwise_covered
            localCross s hcover c n b a hc hn hb ha hnc.symm hbc.symm hac.symm
              hnb hna hab.symm hcnMarked hcbMarked
  · have hanMarked : n ∈ fanoRowMarkedNeighbors localCross a :=
      (hcover n hn a ha hna).resolve_left hnaMarked
    by_cases hnbMarked : b ∈ fanoRowMarkedNeighbors localCross n
    · by_cases hncMarked : c ∈ fanoRowMarkedNeighbors localCross n
      · exact false_of_two_marks_among_four_pairwise_covered
          localCross s hcover n b c a hn hb hc ha hnb hnc hna hbc hab.symm
            hac.symm hnbMarked hncMarked
      · have hcnMarked : n ∈ fanoRowMarkedNeighbors localCross c :=
          (hcover n hn c hc hnc).resolve_left hncMarked
        rcases hcover a ha c hc hac with hacMarked | hcaMarked
        · exact false_of_two_marks_among_four_pairwise_covered
            localCross s hcover a n c b ha hn hc hb hna.symm hac hab
              hnc hnb hbc.symm hanMarked hacMarked
        · exact false_of_two_marks_among_four_pairwise_covered
            localCross s hcover c n a b hc hn ha hb hnc.symm hac.symm hbc.symm
              hna hnb hab hcnMarked hcaMarked
    · have hbnMarked : n ∈ fanoRowMarkedNeighbors localCross b :=
        (hcover n hn b hb hnb).resolve_left hnbMarked
      rcases hcover a ha b hb hab with habMarked | hbaMarked
      · exact false_of_two_marks_among_four_pairwise_covered
          localCross s hcover a n b c ha hn hb hc hna.symm hab hac
            hnb hnc hbc hanMarked habMarked
      · exact false_of_two_marks_among_four_pairwise_covered
          localCross s hcover b n a c hb hn ha hc hnb.symm hab.symm hbc
            hna hnc hac hbnMarked hbaMarked

/-- Three pairwise covered planes either form a dual Fano line, or their
covering marks form one of the two directed three-cycles. -/
theorem fanoLine_or_cyclic_marks_of_three_pairwise_covered
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3))
    (hcover : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      v ∈ fanoRowMarkedNeighbors localCross u ∨
        u ∈ fanoRowMarkedNeighbors localCross v)
    (n a b : NonzeroVector 3) (hn : n ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b) :
    n.1 + a.1 + b.1 = 0 ∨
      (a ∈ fanoRowMarkedNeighbors localCross n ∧
        b ∈ fanoRowMarkedNeighbors localCross a ∧
        n ∈ fanoRowMarkedNeighbors localCross b) ∨
      (b ∈ fanoRowMarkedNeighbors localCross n ∧
        n ∈ fanoRowMarkedNeighbors localCross a ∧
        a ∈ fanoRowMarkedNeighbors localCross b) := by
  rcases hcover n hn a ha hna with hnaMarked | hanMarked
  · rcases hcover n hn b hb hnb with hnbMarked | hbnMarked
    · left
      exact add_add_eq_zero_of_two_mem_fanoRowMarkedNeighbors
        localCross n a b hnaMarked hnbMarked hab
    · rcases hcover a ha b hb hab with habMarked | hbaMarked
      · exact Or.inr (Or.inl ⟨hnaMarked, habMarked, hbnMarked⟩)
      · left
        have hline := add_add_eq_zero_of_two_mem_fanoRowMarkedNeighbors
          localCross b n a hbnMarked hbaMarked hna
        simpa [add_comm, add_left_comm, add_assoc] using hline
  · rcases hcover n hn b hb hnb with hnbMarked | hbnMarked
    · rcases hcover a ha b hb hab with habMarked | hbaMarked
      · left
        have hline := add_add_eq_zero_of_two_mem_fanoRowMarkedNeighbors
          localCross a n b hanMarked habMarked hnb
        simpa [add_comm, add_left_comm, add_assoc] using hline
      · exact Or.inr (Or.inr ⟨hnbMarked, hanMarked, hbaMarked⟩)
    · rcases hcover a ha b hb hab with habMarked | hbaMarked
      · left
        have hline := add_add_eq_zero_of_two_mem_fanoRowMarkedNeighbors
          localCross a n b hanMarked habMarked hnb
        simpa [add_comm, add_left_comm, add_assoc] using hline
      · left
        have hline := add_add_eq_zero_of_two_mem_fanoRowMarkedNeighbors
          localCross b n a hbnMarked hbaMarked hna
        simpa [add_comm, add_left_comm, add_assoc] using hline

/-- If three pairwise covered planes are not a dual Fano line, their row
marks necessarily form one of the two cyclic orientations. -/
theorem cyclic_marks_of_three_pairwise_covered_of_not_fanoLine
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3))
    (hcover : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      v ∈ fanoRowMarkedNeighbors localCross u ∨
        u ∈ fanoRowMarkedNeighbors localCross v)
    (n a b : NonzeroVector 3) (hn : n ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0) :
    (a ∈ fanoRowMarkedNeighbors localCross n ∧
      b ∈ fanoRowMarkedNeighbors localCross a ∧
      n ∈ fanoRowMarkedNeighbors localCross b) ∨
    (b ∈ fanoRowMarkedNeighbors localCross n ∧
      n ∈ fanoRowMarkedNeighbors localCross a ∧
      a ∈ fanoRowMarkedNeighbors localCross b) := by
  exact (fanoLine_or_cyclic_marks_of_three_pairwise_covered
    localCross s hcover n a b hn ha hb hna hnb hab).resolve_left hnotLine

/-- A family of column-side planes (outside `fanoOffsetTypePlanes`) that are pairwise not
`FanoColumnConnected` contains at most three plane normals. -/
theorem card_le_three_of_pairwise_not_FanoColumnConnected
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ n ∈ s, n ∉ fanoOffsetTypePlanes localCross)
    (hdisconnected : ∀ n ∈ s, ∀ m ∈ s, n ≠ m →
      ¬FanoColumnConnected localCross n m) :
    s.card ≤ 3 := by
  apply card_le_three_of_pairwise_rowMarkedNeighbor_cover localCross s
  intro n hn m hm hnm
  exact rowMarkedNeighbor_cover_of_not_FanoColumnConnected
    localCross n m hnm (houtside n hn) (houtside m hm)
      (hdisconnected n hn m hm hnm)

/-- If the average conditional residual is below `1/84` and the average overlap disagreement is
below `1/504`, then any four or more column-side planes contain a `FanoColumnConnected` pair
`n ≠ m` that are column planes in one common direction `v`. -/
theorem exists_connected_pair_with_common_columnDirection_of_four_le_card
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ n ∈ s, n ∉ fanoOffsetTypePlanes localCross)
    (hcard : 4 ≤ s.card) :
    ∃ n ∈ s, ∃ m ∈ s, n ≠ m ∧
      FanoColumnConnected localCross n m ∧
      ∃ v : NonzeroVector q,
        FanoColumnPlaneType localCross n v ∧
          FanoColumnPlaneType localCross m v := by
  have hconnected : ∃ n ∈ s, ∃ m ∈ s, n ≠ m ∧
      FanoColumnConnected localCross n m := by
    by_contra hnone
    push Not at hnone
    have hbound := card_le_three_of_pairwise_not_FanoColumnConnected
      localCross s houtside (by
        intro n hn m hm hnm
        exact hnone n hn m hm hnm)
    omega
  rcases hconnected with ⟨n, hn, m, hm, hnm, hnmConnected⟩
  have hcolumn :=
    (fanoOffsetTypePlanes_column_and_rowAligned_cut
      localCross hresidual hoverlap).1
  obtain ⟨v, hnColumn⟩ := hcolumn n (houtside n hn)
  obtain ⟨w, hmColumn⟩ := hcolumn m (houtside m hm)
  have hvw := columnDirections_eq_of_FanoColumnConnected
    localCross hresidual hoverlap n m v w hnmConnected hnColumn hmColumn
  subst w
  exact ⟨n, hn, m, hm, hnm, hnmConnected, v, hnColumn, hmColumn⟩

end Cross

end
end Grassmann.BilinearForms
