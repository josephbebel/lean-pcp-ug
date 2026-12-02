import Grassmann.BilinearForms.Fano.MarkedCut.NeighborLine

/-!
# Three-component patterns in the marked Fano cut

This file turns the classification of three pairwise row-mark-covered planes
(`fanoLine_or_cyclic_marks_of_three_pairwise_covered`) into equalities for the row directions
`rowDirection?` of the local crosses.  For three pairwise non-connected column-side planes: if their
normals form a dual Fano line, the planes have one common point, and at least two of the local
crosses have it as their row direction; otherwise the row directions are the pairwise common
points, arranged in one of the two cyclic orders, and these three points are distinct.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- If `m` is a row-marked neighbor of `n`, the row direction of the local cross on `n` is the
common point `fanoCommonPoint n m hnm` of the two planes. -/
theorem rowDirection_eq_fanoCommonPoint_of_mem_fanoRowMarkedNeighbors
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n m : NonzeroVector 3) (hnm : n ≠ m)
    (hm : m ∈ fanoRowMarkedNeighbors localCross n) :
    (localCross n).rowDirection? = some (fanoCommonPoint n m hnm) := by
  generalize hdirection : (localCross n).rowDirection? = direction
  cases direction with
  | none =>
      unfold fanoRowMarkedNeighbors at hm
      rw [hdirection] at hm
      simp at hm
  | some x =>
      by_cases hxn : x.1 ∈ fanoPlane n
      · have hmOther : m ∈
            fanoOtherPlaneNormalsAtPoint x
              (⟨n, hxn⟩ : FanoPlanesThroughPoint x) := by
          rw [← fanoRowMarkedNeighbors_eq_of_rowDirection_eq
            localCross n x hxn hdirection]
          exact hm
        have hxm :=
          (mem_fanoOtherPlaneNormalsAtPoint_iff
            x (⟨n, hxn⟩ : FanoPlanesThroughPoint x) m).mp hmOther
        have hxCommon := eq_fanoCommonPoint_of_mem n m x hnm hxn hxm.2
        simp [hxCommon]
      · unfold fanoRowMarkedNeighbors at hm
        rw [hdirection] at hm
        simp [hxn] at hm

end Cross

/-- If three distinct plane normals form a dual Fano line, their three pairwise common points
`fanoCommonPoint` are equal. -/
theorem fanoCommonPoints_eq_of_add_add_eq_zero
    (n a b : NonzeroVector 3) (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hline : n.1 + a.1 + b.1 = 0) :
    fanoCommonPoint n a hna = fanoCommonPoint n b hnb ∧
      fanoCommonPoint n a hna = fanoCommonPoint a b hab := by
  have hnormal : n.1 + a.1 = b.1 := by
    funext i
    exact (f2_add_eq_zero_iff_eq
      (n.1 i + a.1 i) (b.1 i)).mp (congrFun hline i)
  let x := fanoCommonPoint n a hna
  have hxn : x.1 ∈ fanoPlane n := fanoCommonPoint_mem_left n a hna
  have hxa : x.1 ∈ fanoPlane a := fanoCommonPoint_mem_right n a hna
  have hxb : x.1 ∈ fanoPlane b := by
    change dotProduct b.1 x.1 = 0
    rw [← hnormal, add_dotProduct]
    change dotProduct n.1 x.1 + dotProduct a.1 x.1 = 0
    rw [(mem_fanoPlane_iff n x.1).mp hxn]
    rw [(mem_fanoPlane_iff a x.1).mp hxa]
    simp
  constructor
  · exact eq_fanoCommonPoint_of_mem n b x hnb hxn hxb
  · exact eq_fanoCommonPoint_of_mem a b x hab hxa hxb

/-- If three distinct plane normals do not form a dual Fano line, their three pairwise common
points `fanoCommonPoint` are pairwise distinct. -/
theorem fanoCommonPoints_pairwise_ne_of_add_add_ne_zero
    (n a b : NonzeroVector 3) (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0) :
    fanoCommonPoint n a hna ≠ fanoCommonPoint a b hab ∧
      fanoCommonPoint n a hna ≠ fanoCommonPoint b n hnb.symm ∧
      fanoCommonPoint a b hab ≠ fanoCommonPoint b n hnb.symm := by
  have hlineOfCommon : ∀ x : NonzeroVector 3,
      x.1 ∈ fanoPlane n → x.1 ∈ fanoPlane a → x.1 ∈ fanoPlane b →
      n.1 + a.1 + b.1 = 0 := by
    intro x hxn hxa hxb
    exact add_add_eq_zero_of_distinct_planes_through_fanoPoint x
      (⟨n, hxn⟩ : FanoPlanesThroughPoint x)
      (⟨a, hxa⟩ : FanoPlanesThroughPoint x)
      (⟨b, hxb⟩ : FanoPlanesThroughPoint x)
      (by exact fun h ↦ hna (congrArg Subtype.val h))
      (by exact fun h ↦ hnb (congrArg Subtype.val h))
      (by exact fun h ↦ hab (congrArg Subtype.val h))
  constructor
  · intro heq
    apply hnotLine
    apply hlineOfCommon (fanoCommonPoint n a hna)
    · exact fanoCommonPoint_mem_left n a hna
    · exact fanoCommonPoint_mem_right n a hna
    · rw [heq]
      exact fanoCommonPoint_mem_right a b hab
  · constructor
    · intro heq
      apply hnotLine
      apply hlineOfCommon (fanoCommonPoint n a hna)
      · exact fanoCommonPoint_mem_left n a hna
      · exact fanoCommonPoint_mem_right n a hna
      · rw [heq]
        exact fanoCommonPoint_mem_left b n hnb.symm
    · intro heq
      apply hnotLine
      apply hlineOfCommon (fanoCommonPoint a b hab)
      · rw [heq]
        exact fanoCommonPoint_mem_right b n hnb.symm
      · exact fanoCommonPoint_mem_left a b hab
      · exact fanoCommonPoint_mem_right a b hab

namespace Cross

/-- Three pairwise non-connected column-side planes `n`, `a`, `b` either form a dual Fano line
(`n + a + b = 0`), or their row directions are the pairwise common points in one of the two
cyclic orders (`n ↦ n ∩ a`, `a ↦ a ∩ b`, `b ↦ b ∩ n`, or the reverse). -/
theorem fanoLine_or_cyclic_rowDirections_of_three_pairwise_not_connected
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ u ∈ s, u ∉ fanoOffsetTypePlanes localCross)
    (hdisconnected : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      ¬FanoColumnConnected localCross u v)
    (n a b : NonzeroVector 3) (hn : n ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b) :
    n.1 + a.1 + b.1 = 0 ∨
      ((localCross n).rowDirection? = some (fanoCommonPoint n a hna) ∧
        (localCross a).rowDirection? = some (fanoCommonPoint a b hab) ∧
        (localCross b).rowDirection? = some (fanoCommonPoint b n hnb.symm)) ∨
      ((localCross n).rowDirection? = some (fanoCommonPoint n b hnb) ∧
        (localCross a).rowDirection? = some (fanoCommonPoint a n hna.symm) ∧
        (localCross b).rowDirection? = some (fanoCommonPoint b a hab.symm)) := by
  have hcover : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      v ∈ fanoRowMarkedNeighbors localCross u ∨
        u ∈ fanoRowMarkedNeighbors localCross v := by
    intro u hu v hv huv
    exact rowMarkedNeighbor_cover_of_not_FanoColumnConnected
      localCross u v huv (houtside u hu) (houtside v hv)
        (hdisconnected u hu v hv huv)
  rcases fanoLine_or_cyclic_marks_of_three_pairwise_covered
      localCross s hcover n a b hn ha hb hna hnb hab with
    hline | hcycle | hcycle
  · exact Or.inl hline
  · exact Or.inr (Or.inl ⟨
      rowDirection_eq_fanoCommonPoint_of_mem_fanoRowMarkedNeighbors
        localCross n a hna hcycle.1,
      rowDirection_eq_fanoCommonPoint_of_mem_fanoRowMarkedNeighbors
        localCross a b hab hcycle.2.1,
      rowDirection_eq_fanoCommonPoint_of_mem_fanoRowMarkedNeighbors
        localCross b n hnb.symm hcycle.2.2⟩)
  · exact Or.inr (Or.inr ⟨
      rowDirection_eq_fanoCommonPoint_of_mem_fanoRowMarkedNeighbors
        localCross n b hnb hcycle.1,
      rowDirection_eq_fanoCommonPoint_of_mem_fanoRowMarkedNeighbors
        localCross a n hna.symm hcycle.2.1,
      rowDirection_eq_fanoCommonPoint_of_mem_fanoRowMarkedNeighbors
        localCross b a hab.symm hcycle.2.2⟩)

/-- If three pairwise non-connected column-side planes form a dual Fano line, there is a point `x`
lying on all three planes that is the row direction of at least two of the three local crosses. -/
theorem exists_common_rowDirection_pair_of_fanoLine
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ u ∈ s, u ∉ fanoOffsetTypePlanes localCross)
    (hdisconnected : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      ¬FanoColumnConnected localCross u v)
    (n a b : NonzeroVector 3) (hn : n ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hline : n.1 + a.1 + b.1 = 0) :
    ∃ x : NonzeroVector 3,
      x.1 ∈ fanoPlane n ∧ x.1 ∈ fanoPlane a ∧ x.1 ∈ fanoPlane b ∧
      (((localCross n).rowDirection? = some x ∧
          (localCross a).rowDirection? = some x) ∨
        ((localCross n).rowDirection? = some x ∧
          (localCross b).rowDirection? = some x) ∨
        ((localCross a).rowDirection? = some x ∧
          (localCross b).rowDirection? = some x)) := by
  let x := fanoCommonPoint n a hna
  have hcommon := fanoCommonPoints_eq_of_add_add_eq_zero
    n a b hna hnb hab hline
  have hxn : x.1 ∈ fanoPlane n := fanoCommonPoint_mem_left n a hna
  have hxa : x.1 ∈ fanoPlane a := fanoCommonPoint_mem_right n a hna
  have hxb : x.1 ∈ fanoPlane b := by
    change (fanoCommonPoint n a hna).1 ∈ fanoPlane b
    rw [hcommon.1]
    exact fanoCommonPoint_mem_right n b hnb
  have hnaCover := rowAligned_at_fanoCommonPoint_of_not_FanoColumnConnected
    localCross n a hna (houtside n hn) (houtside a ha)
      (hdisconnected n hn a ha hna)
  have hnbCover := rowAligned_at_fanoCommonPoint_of_not_FanoColumnConnected
    localCross n b hnb (houtside n hn) (houtside b hb)
      (hdisconnected n hn b hb hnb)
  have habCover := rowAligned_at_fanoCommonPoint_of_not_FanoColumnConnected
    localCross a b hab (houtside a ha) (houtside b hb)
      (hdisconnected a ha b hb hab)
  change (localCross n).rowDirection? = some x ∨
    (localCross a).rowDirection? = some x at hnaCover
  rw [← hcommon.1] at hnbCover
  rw [← hcommon.2] at habCover
  refine ⟨x, hxn, hxa, hxb, ?_⟩
  rcases hnaCover with hnRow | haRow
  · rcases hnbCover with hnRow' | hbRow
    · rcases habCover with haRow | hbRow
      · exact Or.inl ⟨hnRow, haRow⟩
      · exact Or.inr (Or.inl ⟨hnRow, hbRow⟩)
    · exact Or.inr (Or.inl ⟨hnRow, hbRow⟩)
  · rcases hnbCover with hnRow | hbRow
    · exact Or.inl ⟨hnRow, haRow⟩
    · exact Or.inr (Or.inr ⟨haRow, hbRow⟩)

/-- Classification of three pairwise non-connected column-side planes: either a point common to
all three planes is the row direction of two of the local crosses, or the row directions are the
pairwise common points in one of the two cyclic orders and these three points are pairwise
distinct. -/
theorem common_rowDirection_pair_or_distinct_cyclic_rowDirections
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ u ∈ s, u ∉ fanoOffsetTypePlanes localCross)
    (hdisconnected : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      ¬FanoColumnConnected localCross u v)
    (n a b : NonzeroVector 3) (hn : n ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b) :
    (∃ x : NonzeroVector 3,
      x.1 ∈ fanoPlane n ∧ x.1 ∈ fanoPlane a ∧ x.1 ∈ fanoPlane b ∧
      (((localCross n).rowDirection? = some x ∧
          (localCross a).rowDirection? = some x) ∨
        ((localCross n).rowDirection? = some x ∧
          (localCross b).rowDirection? = some x) ∨
        ((localCross a).rowDirection? = some x ∧
          (localCross b).rowDirection? = some x))) ∨
      (((localCross n).rowDirection? = some (fanoCommonPoint n a hna) ∧
          (localCross a).rowDirection? = some (fanoCommonPoint a b hab) ∧
          (localCross b).rowDirection? = some (fanoCommonPoint b n hnb.symm)) ∧
        (fanoCommonPoint n a hna ≠ fanoCommonPoint a b hab ∧
          fanoCommonPoint n a hna ≠ fanoCommonPoint b n hnb.symm ∧
          fanoCommonPoint a b hab ≠ fanoCommonPoint b n hnb.symm)) ∨
      (((localCross n).rowDirection? = some (fanoCommonPoint n b hnb) ∧
          (localCross a).rowDirection? = some (fanoCommonPoint a n hna.symm) ∧
          (localCross b).rowDirection? = some (fanoCommonPoint b a hab.symm)) ∧
        (fanoCommonPoint n a hna ≠ fanoCommonPoint a b hab ∧
          fanoCommonPoint n a hna ≠ fanoCommonPoint b n hnb.symm ∧
          fanoCommonPoint a b hab ≠ fanoCommonPoint b n hnb.symm)) := by
  by_cases hline : n.1 + a.1 + b.1 = 0
  · left
    exact exists_common_rowDirection_pair_of_fanoLine
      localCross s houtside hdisconnected n a b hn ha hb hna hnb hab hline
  · right
    have hdistinct := fanoCommonPoints_pairwise_ne_of_add_add_ne_zero
      n a b hna hnb hab hline
    have hcycles :=
      (fanoLine_or_cyclic_rowDirections_of_three_pairwise_not_connected
        localCross s houtside hdisconnected n a b hn ha hb hna hnb hab).resolve_left hline
    rcases hcycles with hcycle | hcycle
    · exact Or.inl ⟨hcycle, hdistinct⟩
    · exact Or.inr ⟨hcycle, hdistinct⟩

end Cross

end
end Grassmann.BilinearForms
