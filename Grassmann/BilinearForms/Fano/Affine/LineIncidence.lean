import Grassmann.BilinearForms.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Bitwise

/-!
# Incidence inequality for seven affine Fano lines

The points of `F₂³` are numbered `0, …, 7` by their binary expansion, and the nonzero direction
numbered `d + 1` (`d : Fin 7`) has four parallel affine lines `{b, b ⊕ (d + 1)}`. A configuration
`config : Fin 7 → Fin 4` selects one line in each of the seven directions. (In the decoding
argument, an even Boolean pattern on a Fano plane is the restriction of exactly two linear
functionals on `F₂³`, and these two form such a line, directed by the plane normal.) This file
proves by double counting that some point `a` satisfies
`4 · #(selected lines missing a) ≤ #(ordered pairs of disjoint selected lines)`
(`exists_four_mul_fanoExplicitLineMissCount_le_orderedDisjointLineCount`).
-/

namespace Grassmann.BilinearForms
section

/-- The smaller endpoint, as a number in `0, …, 7`, of the affine line number `choice` among the
four lines in direction `d + 1`. -/
def fanoExplicitLineBaseCode (d : Fin 7) (choice : Fin 4) : ℕ :=
  if d.val = 0 then 2 * choice.val
  else if d.val = 1 ∨ d.val = 2 then choice.val % 2 + 4 * (choice.val / 2)
  else choice.val

/-- Whether the point numbered `a` lies on the selected line `{b, b ⊕ (d + 1)}` in direction
`d + 1`, where `b = fanoExplicitLineBaseCode d (config d)`. -/
def fanoExplicitLineContains (config : Fin 7 → Fin 4)
    (d : Fin 7) (a : Fin 8) : Bool :=
  decide (a.val = fanoExplicitLineBaseCode d (config d)) ||
    decide (a.val = fanoExplicitLineBaseCode d (config d) ^^^ (d.val + 1))

/-- The two cube points on the selected affine line in direction `d + 1`. -/
def fanoExplicitLinePoints (config : Fin 7 → Fin 4) (d : Fin 7) :
    Finset (Fin 8) :=
  Finset.univ.filter (fun a ↦ fanoExplicitLineContains config d a = true)

@[simp] theorem mem_fanoExplicitLinePoints
    (config : Fin 7 → Fin 4) (d : Fin 7) (a : Fin 8) :
    a ∈ fanoExplicitLinePoints config d ↔
      fanoExplicitLineContains config d a = true := by
  simp [fanoExplicitLinePoints]

/-- Every explicit affine Fano line contains exactly two cube points. -/
theorem card_fanoExplicitLinePoints (config : Fin 7 → Fin 4) (d : Fin 7) :
    (fanoExplicitLinePoints config d).card = 2 := by
  unfold fanoExplicitLinePoints fanoExplicitLineContains
  fin_cases d <;>
    generalize hchoice : config _ = choice <;>
    fin_cases choice <;>
    decide

/-- Selected affine lines in distinct directions meet in at most one cube
point. -/
theorem card_inter_fanoExplicitLinePoints_le_one
    (config : Fin 7 → Fin 4) {d e : Fin 7} (hne : d ≠ e) :
    (fanoExplicitLinePoints config d ∩
      fanoExplicitLinePoints config e).card ≤ 1 := by
  unfold fanoExplicitLinePoints fanoExplicitLineContains
  fin_cases d <;> fin_cases e <;>
    simp_all only [ne_eq, not_true_eq_false]
  all_goals
    generalize hd : config _ = firstChoice
    generalize he : config _ = secondChoice
    fin_cases firstChoice <;> fin_cases secondChoice <;> decide

/-- Number of selected affine lines through one cube point. -/
def fanoExplicitPointDegree (config : Fin 7 → Fin 4) (a : Fin 8) : ℕ :=
  (Finset.univ.filter (fun d ↦
    fanoExplicitLineContains config d a = true)).card

/-- Complementary number of selected lines missed by a cube point. -/
def fanoExplicitLineMissCount
    (config : Fin 7 → Fin 4) (a : Fin 8) : ℕ :=
  (Finset.univ.filter (fun d ↦
    fanoExplicitLineContains config d a = false)).card

/-- Through-degree and missed-line count partition the seven directions. -/
theorem pointDegree_add_lineMissCount_eq_seven
    (config : Fin 7 → Fin 4) (a : Fin 8) :
    fanoExplicitPointDegree config a +
      fanoExplicitLineMissCount config a = 7 := by
  unfold fanoExplicitPointDegree fanoExplicitLineMissCount
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 7)))
    (p := fun d ↦ fanoExplicitLineContains config d a = true)
  convert hpartition using 1 <;> simp

/-- The seven two-point affine lines have total point-degree fourteen. -/
theorem sum_fanoExplicitPointDegree_eq_fourteen
    (config : Fin 7 → Fin 4) :
    ∑ a, fanoExplicitPointDegree config a = 14 := by
  classical
  unfold fanoExplicitPointDegree
  calc
    (∑ a : Fin 8, ((Finset.univ : Finset (Fin 7)).filter
        (fun d ↦ fanoExplicitLineContains config d a = true)).card) =
        ∑ a : Fin 8, ∑ d : Fin 7,
          if fanoExplicitLineContains config d a = true then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.card_eq_sum_ones]
      simp
    _ = ∑ d : Fin 7, ∑ a : Fin 8,
          if fanoExplicitLineContains config d a = true then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ d : Fin 7, (fanoExplicitLinePoints config d).card := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.card_eq_sum_ones]
      simp [fanoExplicitLinePoints]
    _ = 14 := by
      simp [card_fanoExplicitLinePoints]

/-- The selected directions whose affine lines contain a cube point. -/
def fanoExplicitLinesThrough (config : Fin 7 → Fin 4) (a : Fin 8) :
    Finset (Fin 7) :=
  Finset.univ.filter (fun d ↦ fanoExplicitLineContains config d a = true)

@[simp] theorem card_fanoExplicitLinesThrough
    (config : Fin 7 → Fin 4) (a : Fin 8) :
    (fanoExplicitLinesThrough config a).card =
      fanoExplicitPointDegree config a := rfl

/-- Directions through `a` whose selected line also meets the selected line
in direction `e`. -/
def fanoExplicitAnchorMeetingDirections
    (config : Fin 7 → Fin 4) (a : Fin 8) (e : Fin 7) : Finset (Fin 7) :=
  (fanoExplicitLinesThrough config a).filter (fun d ↦
    (fanoExplicitLinePoints config d ∩
      fanoExplicitLinePoints config e).Nonempty)

/-- Selected directions whose affine lines miss a cube point. -/
def fanoExplicitLinesMissing (config : Fin 7 → Fin 4) (a : Fin 8) :
    Finset (Fin 7) :=
  Finset.univ.filter (fun d ↦ fanoExplicitLineContains config d a = false)

@[simp] theorem card_fanoExplicitLinesMissing
    (config : Fin 7 → Fin 4) (a : Fin 8) :
    (fanoExplicitLinesMissing config a).card =
      fanoExplicitLineMissCount config a := rfl

/-- Oriented missing/through direction pairs whose selected lines meet. -/
def fanoExplicitAnchorCrossMeetingPairs
    (config : Fin 7 → Fin 4) (a : Fin 8) : Finset (Fin 7 × Fin 7) :=
  (fanoExplicitLinesMissing config a ×ˢ
    fanoExplicitLinesThrough config a).filter (fun pair ↦
      (fanoExplicitLinePoints config pair.2 ∩
        fanoExplicitLinePoints config pair.1).Nonempty)

/-- Oriented missing/through direction pairs whose selected lines are
disjoint. -/
def fanoExplicitAnchorCrossDisjointPairs
    (config : Fin 7 → Fin 4) (a : Fin 8) : Finset (Fin 7 × Fin 7) :=
  (fanoExplicitLinesMissing config a ×ˢ
    fanoExplicitLinesThrough config a).filter (fun pair ↦
      (fanoExplicitLinePoints config pair.2 ∩
        fanoExplicitLinePoints config pair.1).card = 0)

/-- Ordered pairs of distinct selected directions whose affine lines meet. -/
def fanoExplicitMeetingDirectionPairs (config : Fin 7 → Fin 4) :
    Finset (Fin 7 × Fin 7) :=
  ((Finset.univ : Finset (Fin 7)) ×ˢ Finset.univ).filter (fun pair ↦
    pair.1 ≠ pair.2 ∧
      (fanoExplicitLinePoints config pair.1 ∩
        fanoExplicitLinePoints config pair.2).Nonempty)

/-- The unique cube point where a meeting pair of distinct selected affine
lines intersects; its fallback value is irrelevant off meeting pairs. -/
noncomputable def fanoExplicitCommonPoint (config : Fin 7 → Fin 4)
    (pair : Fin 7 × Fin 7) : Fin 8 :=
  if h : (fanoExplicitLinePoints config pair.1 ∩
      fanoExplicitLinePoints config pair.2).Nonempty then
    h.choose
  else 0

theorem fanoExplicitCommonPoint_mem
    (config : Fin 7 → Fin 4) (pair : Fin 7 × Fin 7)
    (hmeet : (fanoExplicitLinePoints config pair.1 ∩
      fanoExplicitLinePoints config pair.2).Nonempty) :
    fanoExplicitCommonPoint config pair ∈
      fanoExplicitLinePoints config pair.1 ∩
        fanoExplicitLinePoints config pair.2 := by
  rw [fanoExplicitCommonPoint, dite_eq_left hmeet]
  exact hmeet.choose_spec

/-- The chosen common point is characterized by membership in both lines. -/
theorem fanoExplicitCommonPoint_eq_iff_mem_inter
    (config : Fin 7 → Fin 4) {pair : Fin 7 × Fin 7}
    (hne : pair.1 ≠ pair.2)
    (hmeet : (fanoExplicitLinePoints config pair.1 ∩
      fanoExplicitLinePoints config pair.2).Nonempty)
    (a : Fin 8) :
    fanoExplicitCommonPoint config pair = a ↔
      a ∈ fanoExplicitLinePoints config pair.1 ∩
        fanoExplicitLinePoints config pair.2 := by
  let intersection := fanoExplicitLinePoints config pair.1 ∩
    fanoExplicitLinePoints config pair.2
  have hcard : intersection.card ≤ 1 :=
    card_inter_fanoExplicitLinePoints_le_one config hne
  have hchosen : fanoExplicitCommonPoint config pair ∈ intersection :=
    fanoExplicitCommonPoint_mem config pair hmeet
  constructor
  · intro heq
    rwa [heq] at hchosen
  · intro ha
    by_contra hnePoint
    have hsub : ({fanoExplicitCommonPoint config pair, a} : Finset (Fin 8)) ⊆
        intersection := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hchosen
      · exact ha
    have htwo : ({fanoExplicitCommonPoint config pair, a} :
        Finset (Fin 8)).card = 2 := by
      simp [hnePoint]
    have hle := Finset.card_le_card hsub
    omega

/-- A two-point affine line missing `a` can meet at most two of the selected
lines through `a`. -/
theorem card_fanoExplicitAnchorMeetingDirections_le_two
    (config : Fin 7 → Fin 4) (a : Fin 8) (e : Fin 7)
    (hae : fanoExplicitLineContains config e a = false) :
    (fanoExplicitAnchorMeetingDirections config a e).card ≤ 2 := by
  classical
  let source := fanoExplicitAnchorMeetingDirections config a e
  let target := fanoExplicitLinePoints config e
  let intersectionPoint := fun d : Fin 7 ↦
    fanoExplicitCommonPoint config (d, e)
  have hmaps : Set.MapsTo intersectionPoint source target := by
    intro d hd
    have hdData := Finset.mem_filter.mp hd
    have hdMeet := hdData.2
    have hchosen := fanoExplicitCommonPoint_mem config (d, e) hdMeet
    exact (Finset.mem_inter.mp hchosen).2
  have hinjective : (source : Set (Fin 7)).InjOn intersectionPoint := by
    intro d hd f hf heq
    by_contra hdf
    have hdData := Finset.mem_filter.mp hd
    have hfData := Finset.mem_filter.mp hf
    have hdThrough := (Finset.mem_filter.mp hdData.1).2
    have hfThrough := (Finset.mem_filter.mp hfData.1).2
    have hdMeet := hdData.2
    have hfMeet := hfData.2
    have hde : d ≠ e := by
      intro h
      subst d
      rw [hae] at hdThrough
      exact Bool.false_ne_true hdThrough
    have hfe : f ≠ e := by
      intro h
      subst f
      rw [hae] at hfThrough
      exact Bool.false_ne_true hfThrough
    let x := intersectionPoint d
    have hxD : x ∈ fanoExplicitLinePoints config d :=
      (Finset.mem_inter.mp
        (fanoExplicitCommonPoint_mem config (d, e) hdMeet)).1
    have hxE : x ∈ fanoExplicitLinePoints config e :=
      (Finset.mem_inter.mp
        (fanoExplicitCommonPoint_mem config (d, e) hdMeet)).2
    have hxF : x ∈ fanoExplicitLinePoints config f := by
      have hchosenF := fanoExplicitCommonPoint_mem config (f, e) hfMeet
      have hxF' := (Finset.mem_inter.mp hchosenF).1
      change intersectionPoint f ∈ fanoExplicitLinePoints config f at hxF'
      change intersectionPoint d ∈ fanoExplicitLinePoints config f
      rwa [heq]
    have haD : a ∈ fanoExplicitLinePoints config d :=
      (mem_fanoExplicitLinePoints config d a).mpr hdThrough
    have haF : a ∈ fanoExplicitLinePoints config f :=
      (mem_fanoExplicitLinePoints config f a).mpr hfThrough
    have hxa : x ≠ a := by
      intro h
      rw [h] at hxE
      have := (mem_fanoExplicitLinePoints config e a).mp hxE
      rw [hae] at this
      exact Bool.false_ne_true this
    have hsub : ({x, a} : Finset (Fin 8)) ⊆
        fanoExplicitLinePoints config d ∩
          fanoExplicitLinePoints config f := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxD, hxF⟩
      · exact Finset.mem_inter.mpr ⟨haD, haF⟩
    have htwo : ({x, a} : Finset (Fin 8)).card = 2 := by
      simp [hxa]
    have hinterCard :=
      card_inter_fanoExplicitLinePoints_le_one config hdf
    have hle := Finset.card_le_card hsub
    omega
  have hcard := Finset.card_le_card_of_injOn intersectionPoint hmaps hinjective
  change source.card ≤ 2
  calc
    source.card ≤ target.card := hcard
    _ = 2 := card_fanoExplicitLinePoints config e

/-- Across a fixed anchor point, at most two meeting through-lines are
charged to each selected line missing the anchor. -/
theorem card_fanoExplicitAnchorCrossMeetingPairs_le
    (config : Fin 7 → Fin 4) (a : Fin 8) :
    (fanoExplicitAnchorCrossMeetingPairs config a).card ≤
      2 * (fanoExplicitLinesMissing config a).card := by
  classical
  let cross := fanoExplicitAnchorCrossMeetingPairs config a
  let missing := fanoExplicitLinesMissing config a
  have hmaps : (cross : Set (Fin 7 × Fin 7)).MapsTo Prod.fst missing := by
    intro pair hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [Finset.card_eq_sum_card_fiberwise
    (t := missing) (f := Prod.fst) hmaps]
  calc
    (∑ e ∈ missing, (cross.filter (fun pair ↦ pair.1 = e)).card) ≤
        ∑ e ∈ missing, 2 := by
      apply Finset.sum_le_sum
      intro e he
      change e ∈ fanoExplicitLinesMissing config a at he
      rw [show cross.filter (fun pair ↦ pair.1 = e) =
          ({e} : Finset (Fin 7)) ×ˢ
            fanoExplicitAnchorMeetingDirections config a e by
        ext pair
        rcases pair with ⟨first, second⟩
        simp [cross, fanoExplicitAnchorCrossMeetingPairs,
          fanoExplicitAnchorMeetingDirections, and_assoc, and_comm]
        constructor
        · rintro ⟨hfirst, hmeet, hmissing, hthrough⟩
          subst first
          exact ⟨rfl, hmeet, hthrough⟩
        · rintro ⟨hfirst, hmeet, hthrough⟩
          subst first
          exact ⟨rfl, hmeet, he, hthrough⟩]
      simp only [Finset.card_product, Finset.card_singleton, one_mul]
      have hae := (Finset.mem_filter.mp he).2
      exact card_fanoExplicitAnchorMeetingDirections_le_two config a e hae
    _ = 2 * missing.card := by simp [mul_comm]

/-- The missing/through rectangle partitions into meeting and disjoint
selected-line pairs. -/
theorem card_anchorCrossDisjoint_add_meeting_eq
    (config : Fin 7 → Fin 4) (a : Fin 8) :
    (fanoExplicitAnchorCrossDisjointPairs config a).card +
      (fanoExplicitAnchorCrossMeetingPairs config a).card =
      (fanoExplicitLinesMissing config a).card *
        (fanoExplicitLinesThrough config a).card := by
  let rectangle := fanoExplicitLinesMissing config a ×ˢ
    fanoExplicitLinesThrough config a
  let meets := fun pair : Fin 7 × Fin 7 ↦
    (fanoExplicitLinePoints config pair.2 ∩
      fanoExplicitLinePoints config pair.1).Nonempty
  have hmeeting : fanoExplicitAnchorCrossMeetingPairs config a =
      rectangle.filter meets := rfl
  have hdisjoint : fanoExplicitAnchorCrossDisjointPairs config a =
      rectangle.filter (fun pair ↦ ¬ meets pair) := by
    ext pair
    simp only [fanoExplicitAnchorCrossDisjointPairs, rectangle, meets,
      Finset.mem_filter, Finset.not_nonempty_iff_eq_empty,
      Finset.card_eq_zero]
  rw [hmeeting, hdisjoint, add_comm]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_product]

/-- For every point `a`, the number of disjoint (missing, through) pairs of selected lines is at
least `#missing(a) · (#through(a) - 2)`. -/
theorem mul_degree_sub_two_le_card_anchorCrossDisjoint
    (config : Fin 7 → Fin 4) (a : Fin 8) :
    (fanoExplicitLinesMissing config a).card *
        ((fanoExplicitLinesThrough config a).card - 2) ≤
      (fanoExplicitAnchorCrossDisjointPairs config a).card := by
  have hpartition := card_anchorCrossDisjoint_add_meeting_eq config a
  have hmeeting := card_fanoExplicitAnchorCrossMeetingPairs_le config a
  rw [Nat.mul_sub_left_distrib, mul_two]
  omega

/-- Finset of all ordered selected-line pairs with empty intersection. -/
def fanoExplicitDisjointDirectionPairs (config : Fin 7 → Fin 4) :
    Finset (Fin 7 × Fin 7) :=
  ((Finset.univ : Finset (Fin 7)) ×ˢ Finset.univ).filter (fun pair ↦
    (fanoExplicitLinePoints config pair.1 ∩
      fanoExplicitLinePoints config pair.2).card = 0)

/-- Each oriented missing/through disjoint pair contributes both orders to
the global ordered-disjoint count. -/
theorem two_mul_card_anchorCrossDisjoint_le_disjointDirectionPairs
    (config : Fin 7 → Fin 4) (a : Fin 8) :
    2 * (fanoExplicitAnchorCrossDisjointPairs config a).card ≤
      (fanoExplicitDisjointDirectionPairs config).card := by
  classical
  let cross := fanoExplicitAnchorCrossDisjointPairs config a
  let reversed := cross.image Prod.swap
  let global := fanoExplicitDisjointDirectionPairs config
  have hforward : cross ⊆ global := by
    intro pair hp
    have hpData := Finset.mem_filter.mp hp
    have hpProduct := Finset.mem_product.mp hpData.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    simpa [Finset.inter_comm] using hpData.2
  have hreverse : reversed ⊆ global := by
    intro pair hp
    obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hp
    have hsourceData := Finset.mem_filter.mp hsource
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    exact hsourceData.2
  have hdisjoint : Disjoint cross reversed := by
    rw [Finset.disjoint_left]
    intro pair hp hpReverse
    obtain ⟨source, hsource, hswap⟩ := Finset.mem_image.mp hpReverse
    have hpProduct := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hsProduct := Finset.mem_product.mp (Finset.mem_filter.mp hsource).1
    have hpMissing := (Finset.mem_filter.mp hpProduct.1).2
    have hpThrough := (Finset.mem_filter.mp hpProduct.2).2
    have hsMissing := (Finset.mem_filter.mp hsProduct.1).2
    have hsThrough := (Finset.mem_filter.mp hsProduct.2).2
    have hfirst := congrArg Prod.fst hswap
    have hsecond := congrArg Prod.snd hswap
    dsimp only [Prod.swap] at hfirst hsecond
    rw [← hfirst] at hpMissing
    rw [← hsecond] at hpThrough
    rw [hsThrough] at hpMissing
    simp at hpMissing
  have hswapInjective : Function.Injective
      (@Prod.swap (Fin 7) (Fin 7)) := by
    intro first second h
    have := congrArg Prod.swap h
    simpa using this
  have hcardReversed : reversed.card = cross.card := by
    unfold reversed
    exact Finset.card_image_iff.mpr hswapInjective.injOn
  have hunionSubset : cross ∪ reversed ⊆ global :=
    Finset.union_subset hforward hreverse
  have hcardUnion : (cross ∪ reversed).card = 2 * cross.card := by
    rw [Finset.card_union_of_disjoint hdisjoint, hcardReversed]
    omega
  have hle := Finset.card_le_card hunionSubset
  change 2 * cross.card ≤ global.card
  rw [← hcardUnion]
  exact hle

/-- For every point `a`, `2 · #missing(a) · (#through(a) - 2)` is at most the number of ordered
disjoint pairs of selected lines. -/
theorem two_mul_missing_mul_degree_sub_two_le_disjointCount
    (config : Fin 7 → Fin 4) (a : Fin 8) :
    2 * ((fanoExplicitLinesMissing config a).card *
        ((fanoExplicitLinesThrough config a).card - 2)) ≤
      (fanoExplicitDisjointDirectionPairs config).card := by
  calc
    2 * ((fanoExplicitLinesMissing config a).card *
        ((fanoExplicitLinesThrough config a).card - 2)) ≤
        2 * (fanoExplicitAnchorCrossDisjointPairs config a).card := by
      exact Nat.mul_le_mul_left 2
        (mul_degree_sub_two_le_card_anchorCrossDisjoint config a)
    _ ≤ (fanoExplicitDisjointDirectionPairs config).card :=
      two_mul_card_anchorCrossDisjoint_le_disjointDirectionPairs config a

/-- Double counting meeting direction pairs by their unique common cube
point. -/
theorem card_fanoExplicitMeetingDirectionPairs_eq_sum_degree_mul_pred
    (config : Fin 7 → Fin 4) :
    (fanoExplicitMeetingDirectionPairs config).card =
      ∑ a, fanoExplicitPointDegree config a *
        (fanoExplicitPointDegree config a - 1) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
    (f := fanoExplicitCommonPoint config) (by simp)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [show (fanoExplicitMeetingDirectionPairs config).filter
      (fun pair ↦ fanoExplicitCommonPoint config pair = a) =
      (fanoExplicitLinesThrough config a).offDiag by
    ext pair
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, fanoExplicitMeetingDirectionPairs, Finset.mem_offDiag,
      fanoExplicitLinesThrough, ne_eq]
    constructor
    · rintro ⟨⟨hne, hmeet⟩, hpoint⟩
      have haInter :=
        (fanoExplicitCommonPoint_eq_iff_mem_inter config hne hmeet a).mp hpoint
      have haLines := Finset.mem_inter.mp haInter
      exact ⟨(mem_fanoExplicitLinePoints config pair.1 a).mp haLines.1,
        (mem_fanoExplicitLinePoints config pair.2 a).mp haLines.2, hne⟩
    · rintro ⟨hfirst, hsecond, hne⟩
      have hmeet : (fanoExplicitLinePoints config pair.1 ∩
          fanoExplicitLinePoints config pair.2).Nonempty := by
        exact ⟨a, Finset.mem_inter.mpr
          ⟨(mem_fanoExplicitLinePoints config pair.1 a).mpr hfirst,
            (mem_fanoExplicitLinePoints config pair.2 a).mpr hsecond⟩⟩
      exact ⟨⟨hne, hmeet⟩,
        (fanoExplicitCommonPoint_eq_iff_mem_inter config hne hmeet a).mpr
          (Finset.mem_inter.mpr
            ⟨(mem_fanoExplicitLinePoints config pair.1 a).mpr hfirst,
              (mem_fanoExplicitLinePoints config pair.2 a).mpr hsecond⟩)⟩]
  rw [Finset.offDiag_card, card_fanoExplicitLinesThrough]
  rw [Nat.mul_sub_left_distrib, mul_one]

/-- The number of ordered pairs of directions whose selected lines share no point, stated with
the Boolean membership test `fanoExplicitLineContains`. -/
def fanoExplicitOrderedDisjointLineCount
    (config : Fin 7 → Fin 4) : ℕ :=
  ((Finset.univ : Finset (Fin 7)) ×ˢ Finset.univ).filter
    (fun pair : Fin 7 × Fin 7 ↦
      ((Finset.univ : Finset (Fin 8)).filter (fun a ↦
        (fanoExplicitLineContains config pair.1 a &&
          fanoExplicitLineContains config pair.2 a) = true)).card = 0) |>.card

/-- The two definitions of the ordered disjoint-pair count agree. -/
theorem card_fanoExplicitDisjointDirectionPairs
    (config : Fin 7 → Fin 4) :
    (fanoExplicitDisjointDirectionPairs config).card =
      fanoExplicitOrderedDisjointLineCount config := by
  unfold fanoExplicitDisjointDirectionPairs
    fanoExplicitOrderedDisjointLineCount
  apply congrArg Finset.card
  ext pair
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  have hsets : fanoExplicitLinePoints config pair.1 ∩
      fanoExplicitLinePoints config pair.2 =
      (Finset.univ : Finset (Fin 8)).filter (fun a ↦
        (fanoExplicitLineContains config pair.1 a &&
          fanoExplicitLineContains config pair.2 a) = true) := by
    ext a
    simp [fanoExplicitLinePoints, Bool.and_eq_true]
  rw [hsets]

/-- The 42 ordered pairs of distinct directions partition into meeting and
disjoint selected affine-line pairs. -/
theorem card_disjoint_add_card_meeting_eq_forty_two
    (config : Fin 7 → Fin 4) :
    (fanoExplicitDisjointDirectionPairs config).card +
      (fanoExplicitMeetingDirectionPairs config).card = 42 := by
  let allDirections := (Finset.univ : Finset (Fin 7))
  let meets := fun pair : Fin 7 × Fin 7 ↦
    (fanoExplicitLinePoints config pair.1 ∩
      fanoExplicitLinePoints config pair.2).Nonempty
  have hmeeting : fanoExplicitMeetingDirectionPairs config =
      allDirections.offDiag.filter meets := by
    ext pair
    simp [fanoExplicitMeetingDirectionPairs, allDirections, meets]
  have hdisjoint : fanoExplicitDisjointDirectionPairs config =
      allDirections.offDiag.filter (fun pair ↦ ¬ meets pair) := by
    ext pair
    simp only [fanoExplicitDisjointDirectionPairs,
      fanoExplicitDisjointDirectionPairs, allDirections, meets,
      Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_offDiag, Finset.not_nonempty_iff_eq_empty,
      Finset.card_eq_zero]
    constructor
    · intro hempty
      refine ⟨?_, hempty⟩
      intro heq
      have hcard := card_fanoExplicitLinePoints config pair.1
      have hinter : fanoExplicitLinePoints config pair.1 ∩
          fanoExplicitLinePoints config pair.2 =
          fanoExplicitLinePoints config pair.1 := by
        rw [heq, Finset.inter_self]
      have hlineEmpty : fanoExplicitLinePoints config pair.1 = ∅ :=
        hinter.symm.trans hempty
      rw [hlineEmpty] at hcard
      norm_num at hcard
    · exact And.right
  rw [hmeeting, hdisjoint, add_comm]
  rw [Finset.card_filter_add_card_filter_not]
  simp [allDirections, Finset.offDiag_card]

/-- Incidence identity for seven selected lines: the number of ordered disjoint pairs plus
`∑ₐ deg a · (deg a - 1)` equals `42`. -/
theorem orderedDisjointLineCount_add_sum_degree_mul_pred_eq_forty_two
    (config : Fin 7 → Fin 4) :
    fanoExplicitOrderedDisjointLineCount config +
      (∑ a, fanoExplicitPointDegree config a *
        (fanoExplicitPointDegree config a - 1)) = 42 := by
  rw [← card_fanoExplicitDisjointDirectionPairs,
    ← card_fanoExplicitMeetingDirectionPairs_eq_sum_degree_mul_pred]
  exact card_disjoint_add_card_meeting_eq_forty_two config

/-- If eight nonnegative degrees are at most three and have total fourteen,
then some degree is one or two. -/
theorem exists_degree_eq_one_or_two_of_sum_eq_fourteen
    (degree : Fin 8 → ℕ) (hle : ∀ a, degree a ≤ 3)
    (hsum : ∑ a, degree a = 14) :
    ∃ a, degree a = 1 ∨ degree a = 2 := by
  by_contra h
  push Not at h
  have hcase (a : Fin 8) : degree a = 0 ∨ degree a = 3 := by
    have ha := hle a
    have hone := (h a).1
    have htwo := (h a).2
    omega
  have hmod : (∑ a, degree a) ≡ 0 [MOD 3] := by
    apply Nat.ModEq.sum_zero
    intro a ha
    rcases hcase a with hzero | hthree
    · rw [hzero]
    · rw [hthree]
      decide
  rw [hsum] at hmod
  norm_num [Nat.ModEq] at hmod

/-- The ordered-pair contribution of a degree at most three is at most twice
that degree. -/
theorem degree_mul_pred_le_two_mul (r : ℕ) (hr : r ≤ 3) :
    r * (r - 1) ≤ 2 * r := by
  interval_cases r <;> omega

/-- Degrees one and two save two ordered pairs from the preceding bound. -/
theorem degree_mul_pred_add_two_le_two_mul (r : ℕ)
    (hr : r = 1 ∨ r = 2) :
    r * (r - 1) + 2 ≤ 2 * r := by
  rcases hr with rfl | rfl <;> decide

/-- If eight degrees are at most three and sum to fourteen, then `∑ deg · (deg - 1) ≤ 26`. -/
theorem sum_degree_mul_pred_le_twenty_six
    (degree : Fin 8 → ℕ) (hle : ∀ a, degree a ≤ 3)
    (hsum : ∑ a, degree a = 14) :
    ∑ a, degree a * (degree a - 1) ≤ 26 := by
  obtain ⟨a, ha⟩ :=
    exists_degree_eq_one_or_two_of_sum_eq_fourteen degree hle hsum
  have hbound (x : Fin 8) :
      degree x * (degree x - 1) ≤ 2 * degree x :=
    degree_mul_pred_le_two_mul (degree x) (hle x)
  have hstrict : degree a * (degree a - 1) + 2 ≤ 2 * degree a :=
    degree_mul_pred_add_two_le_two_mul (degree a) ha
  have hpoint (x : Fin 8) :
      degree x * (degree x - 1) + (if x = a then 2 else 0) ≤
        2 * degree x := by
    by_cases hxa : x = a
    · subst x
      simp [hstrict]
    · simp [hxa, hbound x]
  have htotal := Finset.sum_le_sum
    (s := (Finset.univ : Finset (Fin 8))) (fun x hx ↦ hpoint x)
  simp only [Finset.sum_add_distrib] at htotal
  have hindicator : ∑ x : Fin 8, (if x = a then 2 else 0) = 2 := by
    simp
  rw [hindicator] at htotal
  rw [← Finset.mul_sum] at htotal
  rw [hsum] at htotal
  omega

/-- For degrees at most two, the ordered-pair contribution is at most the
degree itself. -/
theorem degree_mul_pred_le_self (r : ℕ) (hr : r ≤ 2) :
    r * (r - 1) ≤ r := by
  interval_cases r <;> omega

/-- If eight degrees are at most three and sum to fourteen, some point `a` satisfies
`4 · (7 - deg a) + ∑ deg · (deg - 1) ≤ 42`. -/
theorem exists_four_mul_degree_complement_add_pairContribution_le_forty_two
    (degree : Fin 8 → ℕ) (hle : ∀ a, degree a ≤ 3)
    (hsum : ∑ a, degree a = 14) :
    ∃ a, 4 * (7 - degree a) +
      (∑ x, degree x * (degree x - 1)) ≤ 42 := by
  by_cases hthree : ∃ a, degree a = 3
  · obtain ⟨a, ha⟩ := hthree
    refine ⟨a, ?_⟩
    have hpairs := sum_degree_mul_pred_le_twenty_six degree hle hsum
    omega
  · push Not at hthree
    have hleTwo (a : Fin 8) : degree a ≤ 2 := by
      have ha := hle a
      have hne := hthree a
      omega
    have hsumPairs : ∑ x, degree x * (degree x - 1) ≤ 14 := by
      calc
        (∑ x, degree x * (degree x - 1)) ≤ ∑ x, degree x := by
          apply Finset.sum_le_sum
          intro x hx
          exact degree_mul_pred_le_self (degree x) (hleTwo x)
        _ = 14 := hsum
    have hexistsTwo : ∃ a, 2 ≤ degree a := by
      by_contra h
      push Not at h
      have hsumLe : (∑ a, degree a) ≤ ∑ _a : Fin 8, 1 := by
        apply Finset.sum_le_sum
        intro a ha
        have haLt := h a
        omega
      simp at hsumLe
      omega
    obtain ⟨a, ha⟩ := hexistsTwo
    refine ⟨a, ?_⟩
    have haUpper := hleTwo a
    omega

/-- The seven-line inequality when every point lies on at most three selected lines. -/
theorem exists_four_mul_lineMissCount_le_disjointCount_of_degree_le_three
    (config : Fin 7 → Fin 4)
    (hle : ∀ a, fanoExplicitPointDegree config a ≤ 3) :
    ∃ a, 4 * fanoExplicitLineMissCount config a ≤
      fanoExplicitOrderedDisjointLineCount config := by
  obtain ⟨a, ha⟩ :=
    exists_four_mul_degree_complement_add_pairContribution_le_forty_two
      (fanoExplicitPointDegree config) hle
      (sum_fanoExplicitPointDegree_eq_fourteen config)
  refine ⟨a, ?_⟩
  have hpartition := pointDegree_add_lineMissCount_eq_seven config a
  have hpairPartition :=
    orderedDisjointLineCount_add_sum_degree_mul_pred_eq_forty_two config
  omega

/-- Arithmetic step for an anchor of degree at least four: if `4 ≤ degree`, then
`4 · missing ≤ 2 · (missing · (degree - 2))`. -/
theorem four_mul_missing_le_two_mul_missing_mul_degree_sub_two
    (missing degree : ℕ) (hdegree : 4 ≤ degree) :
    4 * missing ≤ 2 * (missing * (degree - 2)) := by
  have htwo : 2 ≤ degree - 2 := by omega
  calc
    4 * missing = 2 * (missing * 2) := by ring
    _ ≤ 2 * (missing * (degree - 2)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left missing htwo)

/-- The seven-line inequality when some point lies on at least four selected lines. -/
theorem exists_four_mul_lineMissCount_le_disjointCount_of_degree_ge_four
    (config : Fin 7 → Fin 4)
    (hhigh : ∃ a, 4 ≤ fanoExplicitPointDegree config a) :
    ∃ a, 4 * fanoExplicitLineMissCount config a ≤
      fanoExplicitOrderedDisjointLineCount config := by
  obtain ⟨a, ha⟩ := hhigh
  refine ⟨a, ?_⟩
  have hcross :=
    two_mul_missing_mul_degree_sub_two_le_disjointCount config a
  have hscale := four_mul_missing_le_two_mul_missing_mul_degree_sub_two
    (fanoExplicitLinesMissing config a).card
    (fanoExplicitLinesThrough config a).card ha
  change 4 * (fanoExplicitLinesMissing config a).card ≤
    fanoExplicitOrderedDisjointLineCount config
  calc
    4 * (fanoExplicitLinesMissing config a).card ≤
        2 * ((fanoExplicitLinesMissing config a).card *
          ((fanoExplicitLinesThrough config a).card - 2)) := hscale
    _ ≤ (fanoExplicitDisjointDirectionPairs config).card := hcross
    _ = fanoExplicitOrderedDisjointLineCount config := by
      exact card_fanoExplicitDisjointDirectionPairs config

/-- Seven-line incidence inequality: for every choice of one affine line in each of the seven
directions, some point `a ∈ F₂³` satisfies
`4 · fanoExplicitLineMissCount config a ≤ fanoExplicitOrderedDisjointLineCount config`. -/
theorem exists_four_mul_fanoExplicitLineMissCount_le_orderedDisjointLineCount
    (config : Fin 7 → Fin 4) :
    ∃ a, 4 * fanoExplicitLineMissCount config a ≤
      fanoExplicitOrderedDisjointLineCount config := by
  by_cases hlow : ∀ a, fanoExplicitPointDegree config a ≤ 3
  · obtain ⟨a, ha⟩ :=
      exists_four_mul_lineMissCount_le_disjointCount_of_degree_le_three
        config hlow
    exact ⟨a, ha⟩
  · push Not at hlow
    apply exists_four_mul_lineMissCount_le_disjointCount_of_degree_ge_four
    obtain ⟨a, ha⟩ := hlow
    exact ⟨a, by omega⟩

end
end Grassmann.BilinearForms
