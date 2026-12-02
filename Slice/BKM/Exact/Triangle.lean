import Slice.BKM.Exact.Basic

/-!
# BKM balanced multislice: triangle decomposition and the spectral triangle identity

Formalizes §1–§2 of the BKM multislice notes (see `Slice.BKM.Exact.Basic`): Theorem 1.1
(triangle decomposition), Theorem 2.1 (spectral triangle identity), and its Corollaries 2.2–2.3
(least eigenvalue, least eigenspace = `ker B`). Also records the centered level-1 space `L₁` and
the easy half `L₁ ⊆ ker B` of Theorem 4.1 (kernel isolation).
-/

namespace Slice.BKM.Exact

open UniqueGames UniqueGames.RichGames UniqueGames
open scoped BigOperators

noncomputable section

/-- **Third-color completion.** For `x ~ y`, `thirdWord x y` is the word whose `i`-th entry is
the unique color different from both `x_i` and `y_i`. -/
def thirdWord {n : ℕ} (x y : LongCodePoint 3 (wordLen n)) : LongCodePoint 3 (wordLen n) :=
  fun i => thirdColor (x i) (y i)

/-- **BKM triangle.** A `Finset` `C` of three words such that every coordinate takes all three
colors across `C` (the paper's `{x_i,y_i,z_i} = {0,1,2}` condition, stated via
`C.image (·i) = Finset.univ`), and every pair of distinct elements of `C` is a BKM edge. -/
def IsTriangleSet (n : ℕ) (C : Finset (LongCodePoint 3 (wordLen n))) : Prop :=
  C.card = 3 ∧
    (∀ i : Fin (wordLen n), C.image (fun x => x i) = Finset.univ) ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → IsBkmAdj x y)

/-- `Tcal_n`, the finite set of all BKM triangles. -/
def triangleSet (n : ℕ) : Finset (Finset (LongCodePoint 3 (wordLen n))) := by
  classical
  exact Finset.univ.filter fun C => IsTriangleSet n C

@[simp] theorem mem_triangleSet {n : ℕ} {C : Finset (LongCodePoint 3 (wordLen n))} :
    C ∈ triangleSet n ↔ IsTriangleSet n C := by
  classical
  simp [triangleSet]

/-- Third-color completion preserves adjacency: if `x ~ y` then `x ~ thirdWord x y`. -/
theorem isBkmAdj_thirdWord_left {n : ℕ} {x y : LongCodePoint 3 (wordLen n)}
    (hxy : IsBkmAdj x y) : IsBkmAdj x (thirdWord x y) := by
  intro a b hab
  have hfilter : (Finset.univ.filter fun i : Fin (wordLen n) =>
        x i = a ∧ thirdWord x y i = b)
      = (Finset.univ.filter fun i : Fin (wordLen n) => x i = a ∧ y i = thirdColor a b) := by
    apply Finset.filter_congr
    intro i _
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [thirdWord, h1] at h2
      exact (thirdColor_eq_comm a b (y i)).mp h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [thirdWord, h1]
      exact (thirdColor_eq_comm a b (y i)).mpr h2
  show pairCount x (thirdWord x y) a b = n
  rw [pairCount, hfilter, ← pairCount]
  exact hxy a (thirdColor a b) (Ne.symm (thirdColor_ne_left a b hab))

theorem isBkmAdj_thirdWord_right {n : ℕ} {x y : LongCodePoint 3 (wordLen n)}
    (hxy : IsBkmAdj x y) : IsBkmAdj y (thirdWord x y) := by
  have hyx : IsBkmAdj y x := isBkmAdj_comm.mp hxy
  have hstep := isBkmAdj_thirdWord_left hyx
  have hcomm : thirdWord y x = thirdWord x y := by
    funext i; show thirdColor (y i) (x i) = thirdColor (x i) (y i); exact thirdColor_comm _ _
  rwa [hcomm] at hstep

/-- **Theorem 1.1** (triangle decomposition, existence/uniqueness half). If `x ~ y`, the
coordinatewise third-color word `thirdWord x y` lies in `V_n`, is adjacent to both `x` and `y`,
and is the *unique* word simultaneously adjacent to both `x` and `y`. -/
theorem exists_unique_triangle_of_adj {n : ℕ} {x y : LongCodePoint 3 (wordLen n)}
    (hxy : IsBkmAdj x y) :
    thirdWord x y ∈ multislice n ∧
      IsBkmAdj x (thirdWord x y) ∧ IsBkmAdj y (thirdWord x y) ∧
      ∀ w : LongCodePoint 3 (wordLen n), IsBkmAdj x w → IsBkmAdj y w → w = thirdWord x y := by
  have hxz := isBkmAdj_thirdWord_left hxy
  have hyz := isBkmAdj_thirdWord_right hxy
  refine ⟨isBkmAdj_mem_multislice_right hxz, hxz, hyz, ?_⟩
  intro w hxw hyw
  funext i
  have hne : x i ≠ y i := isBkmAdj_ne_coord hxy i
  have hwx : w i ≠ x i := (isBkmAdj_ne_coord hxw i).symm
  have hwy : w i ≠ y i := (isBkmAdj_ne_coord hyw i).symm
  show w i = thirdColor (x i) (y i)
  exact ((thirdColor_eq_iff (x i) (y i) (w i) hne).mpr ⟨hwx, hwy⟩).symm

/-- Every BKM edge `{x,y}` completes to a BKM triangle, namely `{x,y,thirdWord x y}`. -/
theorem isTriangleSet_of_adj {n : ℕ} (hn : 1 ≤ n) {x y : LongCodePoint 3 (wordLen n)}
    (hxy : IsBkmAdj x y) :
    IsTriangleSet n {x, y, thirdWord x y} := by
  have hxz := isBkmAdj_thirdWord_left hxy
  have hyz := isBkmAdj_thirdWord_right hxy
  -- the word length is positive under `hn`, giving us a witness coordinate
  have hpos : 0 < wordLen n := by unfold wordLen; omega
  obtain ⟨i0⟩ : Nonempty (Fin (wordLen n)) := ⟨⟨0, hpos⟩⟩
  have hxy' : x ≠ y := fun h => (isBkmAdj_ne_coord hxy i0) (congrFun h i0)
  have hxz' : x ≠ thirdWord x y := fun h => (isBkmAdj_ne_coord hxz i0) (congrFun h i0)
  have hyz' : y ≠ thirdWord x y := fun h => (isBkmAdj_ne_coord hyz i0) (congrFun h i0)
  refine ⟨?_, ?_, ?_⟩
  · -- cardinality: three pairwise-distinct elements
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz']
    · simp [hxy', hxz']
  · -- coordinatewise coverage: every color appears among `{x_i, y_i, thirdWord x y i}`
    intro i
    apply Finset.eq_univ_iff_forall.mpr
    intro b
    by_cases hb1 : b = x i
    · exact Finset.mem_image.mpr ⟨x, by simp, hb1.symm⟩
    · by_cases hb2 : b = y i
      · exact Finset.mem_image.mpr ⟨y, by simp, hb2.symm⟩
      · have hz : thirdWord x y i = b :=
          (thirdColor_eq_iff (x i) (y i) b (isBkmAdj_ne_coord hxy i)).mpr ⟨hb1, hb2⟩
        exact Finset.mem_image.mpr ⟨thirdWord x y, by simp, hz⟩
  · -- pairwise adjacency
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl huv
      | exact hxy
      | exact isBkmAdj_comm.mp hxy
      | exact hxz
      | exact isBkmAdj_comm.mp hxz
      | exact hyz
      | exact isBkmAdj_comm.mp hyz

lemma neighborColorCases (a b : ZMod 3) (h : a ≠ b) :
    b = a + 1 ∨ b = a + 2 := by
  fin_cases a <;> fin_cases b <;> simp [ZMod] at *

lemma neighborAddOneNe (a : ZMod 3) : a + 1 ≠ a := by
  fin_cases a <;> simp [ZMod]

lemma neighborAddOneNeAddTwo (a : ZMod 3) : a + 1 ≠ a + 2 := by
  fin_cases a <;> simp [ZMod]

/-- The coordinates where `x` carries color `a`. -/
def neighborColorFiber {n : ℕ} (x : LongCodePoint 3 (wordLen n)) (a : ZMod 3) :
    Finset (Fin (wordLen n)) :=
  Finset.univ.filter (fun i => x i = a)

lemma neighborColorFiber_card {n : ℕ} {x : LongCodePoint 3 (wordLen n)}
    (hx : x ∈ multislice n) (a : ZMod 3) : (neighborColorFiber x a).card = 2 * n := by
  change symbolCount x a = 2 * n
  exact (mem_multislice.mp hx) a

/-- The choice data for a neighbor of `x`: for each color `a`, an `n`-element subset of the
coordinates where `x` carries `a`. -/
def neighborChoiceSet {n : ℕ} (x : LongCodePoint 3 (wordLen n)) :
    Finset (ZMod 3 → Finset (Fin (wordLen n))) :=
  Fintype.piFinset (fun a => Finset.powersetCard n (neighborColorFiber x a))

/-- The word obtained from `x` by moving the chosen coordinates `S (x i)` to color `x i + 1` and
all other coordinates to color `x i + 2`; for `S ∈ neighborChoiceSet x` this is a neighbor of
`x`. -/
def neighborOfChoices {n : ℕ} (x : LongCodePoint 3 (wordLen n))
    (S : ZMod 3 → Finset (Fin (wordLen n))) : LongCodePoint 3 (wordLen n) :=
  fun i => if i ∈ S (x i) then x i + 1 else x i + 2

/-- The coordinates where `x` carries `a` and `y` carries `a + 1`; inverse to `neighborOfChoices`
on neighbors of `x`. -/
def choicesOfNeighbor {n : ℕ} (x y : LongCodePoint 3 (wordLen n)) (a : ZMod 3) :
    Finset (Fin (wordLen n)) :=
  Finset.univ.filter (fun i => x i = a ∧ y i = a + 1)

lemma neighborOfChoices_next_filter {n : ℕ} {x : LongCodePoint 3 (wordLen n)}
    {S : ZMod 3 → Finset (Fin (wordLen n))}
    (hS : ∀ a, S a ⊆ neighborColorFiber x a) (a : ZMod 3) :
    Finset.univ.filter (fun i => x i = a ∧ neighborOfChoices x S i = a + 1) = S a := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ S a
  · have hxa : x i = a := (Finset.mem_filter.mp (hS a hi)).2
    simp [neighborOfChoices, hxa, hi]
  · by_cases hxa : x i = a
    · have hne : a + 2 ≠ a + 1 := (neighborAddOneNeAddTwo a).symm
      simp [neighborOfChoices, hxa, hi, hne]
    · simp [hxa, hi]

lemma neighborOfChoices_prev_filter {n : ℕ} {x : LongCodePoint 3 (wordLen n)}
    {S : ZMod 3 → Finset (Fin (wordLen n))}
    (hS : ∀ a, S a ⊆ neighborColorFiber x a) (a : ZMod 3) :
    Finset.univ.filter (fun i => x i = a ∧ neighborOfChoices x S i = a + 2) =
      neighborColorFiber x a \ S a := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  by_cases hi : i ∈ S a
  · have hxa : x i = a := (Finset.mem_filter.mp (hS a hi)).2
    have hne : a + 1 ≠ a + 2 := neighborAddOneNeAddTwo a
    simp [neighborOfChoices, neighborColorFiber, hxa, hi, hne]
  · by_cases hxa : x i = a
    · simp [neighborOfChoices, neighborColorFiber, hxa, hi]
    · simp [neighborColorFiber, hxa, hi]

lemma neighborOfChoices_adj {n : ℕ} {x : LongCodePoint 3 (wordLen n)}
    (hx : x ∈ multislice n) (S : ZMod 3 → Finset (Fin (wordLen n)))
    (hchoice : S ∈ neighborChoiceSet x) : IsBkmAdj x (neighborOfChoices x S) := by
  intro a b hab
  have hS : ∀ a, S a ⊆ neighborColorFiber x a := by
    intro a
    exact (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hchoice a)).1
  have hScard : ∀ a, (S a).card = n := by
    intro a
    exact (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hchoice a)).2
  rcases neighborColorCases a b hab with rfl | rfl
  · rw [pairCount, neighborOfChoices_next_filter hS a, hScard a]
  · rw [pairCount, neighborOfChoices_prev_filter hS a]
    rw [Finset.card_sdiff_of_subset (hS a), neighborColorFiber_card hx a, hScard a]
    omega

lemma choicesOfNeighbor_mem {n : ℕ} {x y : LongCodePoint 3 (wordLen n)}
    (hxy : IsBkmAdj x y) : choicesOfNeighbor x y ∈ neighborChoiceSet x := by
  apply Fintype.mem_piFinset.mpr
  intro a
  apply Finset.mem_powersetCard.mpr
  constructor
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
  · simpa [choicesOfNeighbor, pairCount] using hxy a (a + 1) (neighborAddOneNe a).symm

lemma neighborOfChoices_choicesOfNeighbor {n : ℕ} {x y : LongCodePoint 3 (wordLen n)}
    (hxy : IsBkmAdj x y) : neighborOfChoices x (choicesOfNeighbor x y) = y := by
  funext i
  have hne : x i ≠ y i := isBkmAdj_ne_coord hxy i
  rcases neighborColorCases (x i) (y i) hne with hnext | hprev
  · have hi : i ∈ choicesOfNeighbor x y (x i) := by
      simp [choicesOfNeighbor, hnext]
    simp [neighborOfChoices, hi, hnext]
  · have hnot : i ∉ choicesOfNeighbor x y (x i) := by
      have hne' : x i + 2 ≠ x i + 1 := (neighborAddOneNeAddTwo (x i)).symm
      simp [choicesOfNeighbor, hprev, hne']
    simp [neighborOfChoices, hnot, hprev]

lemma choicesOfNeighbor_neighborOfChoices {n : ℕ} {x : LongCodePoint 3 (wordLen n)}
    (S : ZMod 3 → Finset (Fin (wordLen n)))
    (hchoice : S ∈ neighborChoiceSet x) :
    choicesOfNeighbor x (neighborOfChoices x S) = S := by
  have hS : ∀ a, S a ⊆ neighborColorFiber x a := by
    intro a
    exact (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hchoice a)).1
  funext a
  ext i
  simp only [choicesOfNeighbor, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ S a
  · have hxa : x i = a := (Finset.mem_filter.mp (hS a hi)).2
    simp [neighborOfChoices, hxa, hi]
  · by_cases hxa : x i = a
    · have hne : a + 2 ≠ a + 1 := (neighborAddOneNeAddTwo a).symm
      simp [neighborOfChoices, hxa, hi, hne]
    · simp [neighborOfChoices, hxa, hi]

lemma neighbor_card_bij {n : ℕ} {x : LongCodePoint 3 (wordLen n)}
    (hx : x ∈ multislice n) : (neighbors n x).card = (neighborChoiceSet x).card := by
  refine Finset.card_bij' (s := neighbors n x) (t := neighborChoiceSet x)
    (fun y _ => choicesOfNeighbor x y) (fun S _ => neighborOfChoices x S) ?_ ?_ ?_ ?_
  · intro y hy
    exact choicesOfNeighbor_mem (mem_neighbors.mp hy)
  · intro S hS
    exact mem_neighbors.mpr (neighborOfChoices_adj hx S hS)
  · intro y hy
    exact neighborOfChoices_choicesOfNeighbor (mem_neighbors.mp hy)
  · intro S hS
    exact choicesOfNeighbor_neighborOfChoices S hS

lemma neighbor_choice_card {n : ℕ} {x : LongCodePoint 3 (wordLen n)}
    (hx : x ∈ multislice n) : (neighborChoiceSet x).card = degree n := by
  rw [neighborChoiceSet, Fintype.card_piFinset]
  simp_rw [Finset.card_powersetCard, neighborColorFiber_card hx]
  unfold degree
  rw [Finset.prod_const]
  simp [ZMod.card]

/-- The BKM graph is `degree n`-regular on `V_n`. -/
theorem card_neighbors_eq_degree {n : ℕ} {x : LongCodePoint 3 (wordLen n)}
    (hx : x ∈ multislice n) : (neighbors n x).card = degree n := by
  calc
    (neighbors n x).card = (neighborChoiceSet x).card := neighbor_card_bij hx
    _ = degree n := neighbor_choice_card hx

/-- The BKM triangles containing `x`. -/
def trianglesThrough {n : ℕ} (x : LongCodePoint 3 (wordLen n)) :
    Finset (Finset (LongCodePoint 3 (wordLen n))) :=
  (triangleSet n).filter (fun C => x ∈ C)

/-- The pairs `(C, y)` with `C` a triangle through `x` and `y ∈ C` different from `x`. -/
def triangleIncidences {n : ℕ} (x : LongCodePoint 3 (wordLen n)) :
    Finset (Σ _ : Finset (LongCodePoint 3 (wordLen n)), LongCodePoint 3 (wordLen n)) :=
  (trianglesThrough x).sigma (fun C => C.erase x)

lemma triangleIncidences_card {n : ℕ} {x : LongCodePoint 3 (wordLen n)} :
    (triangleIncidences x).card = 2 * (trianglesThrough x).card := by
  rw [triangleIncidences, Finset.card_sigma]
  have hErase : ∀ C ∈ trianglesThrough x, (C.erase x).card = 2 := by
    intro C hC
    have hC' := Finset.mem_filter.mp hC
    have htri := mem_triangleSet.mp hC'.1
    rw [Finset.card_erase_of_mem hC'.2, htri.1]
  rw [Finset.sum_congr rfl hErase]
  simp [Nat.mul_comm]

lemma triangleWords_ne_of_adj {n : ℕ} (hn : 1 ≤ n)
    {x y : LongCodePoint 3 (wordLen n)} (hxy : IsBkmAdj x y) : x ≠ y := by
  intro h
  have hpos : 0 < wordLen n := by unfold wordLen; omega
  obtain ⟨i⟩ : Nonempty (Fin (wordLen n)) := ⟨⟨0, hpos⟩⟩
  exact (isBkmAdj_ne_coord hxy i) (congrFun h i)

lemma triangle_eq_canonical_of_adj {n : ℕ} (hn : 1 ≤ n)
    {x y : LongCodePoint 3 (wordLen n)} (hxy : IsBkmAdj x y)
    {C : Finset (LongCodePoint 3 (wordLen n))}
    (hC : C ∈ triangleSet n) (hxC : x ∈ C) (hyC : y ∈ C) :
    C = {x, y, thirdWord x y} := by
  have hCtri := mem_triangleSet.mp hC
  have hxy_ne := triangleWords_ne_of_adj hn hxy
  have hsub : C ⊆ ({x, y, thirdWord x y} : Finset (LongCodePoint 3 (wordLen n))) := by
    intro w hw
    by_cases hwx : w = x
    · subst w
      simp
    by_cases hwy : w = y
    · subst w
      simp
    have hxw : x ≠ w := fun h => hwx h.symm
    have hyw : y ≠ w := fun h => hwy h.symm
    have hxw_adj := hCtri.2.2 x hxC w hw hxw
    have hyw_adj := hCtri.2.2 y hyC w hw hyw
    have hwthird := (exists_unique_triangle_of_adj hxy).2.2.2 w hxw_adj hyw_adj
    simp [hwthird]
  apply Finset.eq_of_subset_of_card_le hsub
  rw [hCtri.1, (isTriangleSet_of_adj hn hxy).1]

lemma triangleIncidences_card_neighbors {n : ℕ} (hn : 1 ≤ n)
    {x : LongCodePoint 3 (wordLen n)} :
    (triangleIncidences x).card = (neighbors n x).card := by
  classical
  refine Finset.card_bij' (s := triangleIncidences x) (t := neighbors n x)
    (fun p _ => p.2)
    (fun y _ => ⟨{x, y, thirdWord x y}, y⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨C, y⟩
    have hp' := Finset.mem_sigma.mp hp
    have hC' := Finset.mem_filter.mp hp'.1
    have htri := mem_triangleSet.mp hC'.1
    have hy' := Finset.mem_erase.mp hp'.2
    exact mem_neighbors.mpr (htri.2.2 x hC'.2 y hy'.2 hy'.1.symm)
  · intro y hy
    have hxy := mem_neighbors.mp hy
    have hbase := isTriangleSet_of_adj hn hxy
    have hbase_mem : {x, y, thirdWord x y} ∈ triangleSet n := mem_triangleSet.mpr hbase
    have hxy_ne := triangleWords_ne_of_adj hn hxy
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr
        ⟨hbase_mem, Finset.mem_insert.mpr (Or.inl rfl)⟩, ?_⟩
    exact Finset.mem_erase.mpr
      ⟨hxy_ne.symm, Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))⟩
  · intro p hp
    rcases p with ⟨C, y⟩
    have hp' := Finset.mem_sigma.mp hp
    have hC' := Finset.mem_filter.mp hp'.1
    have htri := mem_triangleSet.mp hC'.1
    have hy' := Finset.mem_erase.mp hp'.2
    have hxy : IsBkmAdj x y := htri.2.2 x hC'.2 y hy'.2 hy'.1.symm
    have heq := triangle_eq_canonical_of_adj hn hxy hC'.1 hC'.2 hy'.2
    congr 1
    exact heq.symm
  · intro y hy
    rfl

lemma triangleSet_zero_empty :
    triangleSet 0 = (∅ : Finset (Finset (LongCodePoint 3 (wordLen 0)))) := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C hC
  have htri := mem_triangleSet.mp hC
  have hcard : C.card ≤ 1 := Finset.card_le_one.mpr (by
    intro a _ b _
    funext i
    exact Fin.elim0 i)
  have hthree : C.card = 3 := htri.1
  omega

/-- Every vertex of `V_n` lies in exactly `d/2` BKM triangles, `d = degree n`. -/
theorem card_triangles_containing_eq {n : ℕ} {x : LongCodePoint 3 (wordLen n)}
    (hx : x ∈ multislice n) :
    ((triangleSet n).filter fun C => x ∈ C).card = degree n / 2 := by
  classical
  by_cases hn : 1 ≤ n
  · change (trianglesThrough x).card = degree n / 2
    have hinc : 2 * (trianglesThrough x).card = degree n := by
      calc
        2 * (trianglesThrough x).card = (triangleIncidences x).card :=
          (triangleIncidences_card (x := x)).symm
        _ = (neighbors n x).card := triangleIncidences_card_neighbors hn
        _ = degree n := card_neighbors_eq_degree hx
    omega
  · have hn0 : n = 0 := by omega
    subst n
    rw [triangleSet_zero_empty]
    simp [degree]

/-- Every BKM edge lies in exactly one triangle. -/
theorem existsUnique_triangleSet_containing_edge {n : ℕ} (hn : 1 ≤ n)
    {x y : LongCodePoint 3 (wordLen n)} (hxy : IsBkmAdj x y) :
    ∃! C : Finset (LongCodePoint 3 (wordLen n)), C ∈ triangleSet n ∧ x ∈ C ∧ y ∈ C := by
  have hbase : IsTriangleSet n {x, y, thirdWord x y} := isTriangleSet_of_adj hn hxy
  have hbase_mem : {x, y, thirdWord x y} ∈ triangleSet n := mem_triangleSet.mpr hbase
  refine ⟨{x, y, thirdWord x y}, ⟨hbase_mem, by simp, by simp⟩, ?_⟩
  intro C hC
  have hCtri : IsTriangleSet n C := mem_triangleSet.mp hC.1
  obtain ⟨_, _, _, hthird⟩ := exists_unique_triangle_of_adj hxy
  have hsub : C ⊆ ({x, y, thirdWord x y} : Finset (LongCodePoint 3 (wordLen n))) := by
    intro w hw
    by_cases hwx : w = x
    · subst w
      simp
    by_cases hwy : w = y
    · subst w
      simp
    have hxw : x ≠ w := fun h => hwx h.symm
    have hyw : y ≠ w := fun h => hwy h.symm
    have hxw_adj := hCtri.2.2 x hC.2.1 w hw hxw
    have hyw_adj := hCtri.2.2 y hC.2.2 w hw hyw
    have hwthird : w = thirdWord x y := hthird w hxw_adj hyw_adj
    simp [hwthird]
  apply Finset.eq_of_subset_of_card_le hsub
  rw [hbase.1, hCtri.1]

/-- **Triangle-incidence operator** `(Bh)(C) = ∑_{x ∈ C} h(x)`. -/
def B (n : ℕ) (h : LongCodePoint 3 (wordLen n) → ℝ)
    (C : Finset (LongCodePoint 3 (wordLen n))) : ℝ :=
  ∑ x ∈ C, h x

/-! The next identity is the ordered off-diagonal part of the triangle-square expansion. -/

lemma triangle_offdiag_sum_eq_neighbor_sum {n : ℕ} (hn : 1 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ) :
    (∑ C ∈ triangleSet n, ∑ x ∈ C, ∑ y ∈ C.erase x, h x * h y) =
      ∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h x * h y := by
  classical
  let s : Finset (Σ C : Finset (LongCodePoint 3 (wordLen n)),
      Σ x : LongCodePoint 3 (wordLen n), LongCodePoint 3 (wordLen n)) :=
    (triangleSet n).sigma (fun C => C.sigma (fun x => C.erase x))
  let t : Finset (Σ x : LongCodePoint 3 (wordLen n), LongCodePoint 3 (wordLen n)) :=
    (multislice n).sigma (fun x => neighbors n x)
  have hbij :
      (∑ p ∈ s, h p.2.1 * h p.2.2) =
        ∑ q ∈ t, h q.1 * h q.2 := by
    refine Finset.sum_bij'
      (s := s) (t := t)
      (i := fun p _ => (⟨p.2.1, p.2.2⟩ :
        Σ x : LongCodePoint 3 (wordLen n), LongCodePoint 3 (wordLen n)))
      (j := fun q _ => (⟨{q.1, q.2, thirdWord q.1 q.2}, ⟨q.1, q.2⟩⟩ :
        Σ C : Finset (LongCodePoint 3 (wordLen n)),
          Σ x : LongCodePoint 3 (wordLen n), LongCodePoint 3 (wordLen n)))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨C, x, y⟩
      have hp' := Finset.mem_sigma.mp hp
      have hy := Finset.mem_sigma.mp hp'.2
      have htri := mem_triangleSet.mp hp'.1
      have hyerase := Finset.mem_erase.mp hy.2
      have hxy : IsBkmAdj x y := htri.2.2 x hy.1 y hyerase.2 hyerase.1.symm
      exact Finset.mem_sigma.mpr
        ⟨isBkmAdj_mem_multislice_left hxy, mem_neighbors.mpr hxy⟩
    · intro q hq
      rcases q with ⟨x, y⟩
      have hq' := Finset.mem_sigma.mp hq
      have hxy := mem_neighbors.mp hq'.2
      have hxy_ne := triangleWords_ne_of_adj hn hxy
      have hC := isTriangleSet_of_adj hn hxy
      have hCmem : {x, y, thirdWord x y} ∈ triangleSet n := mem_triangleSet.mpr hC
      have hxmem : x ∈ ({x, y, thirdWord x y} : Finset (LongCodePoint 3 (wordLen n))) := by
        simp
      have hyerase : y ∈ ({x, y, thirdWord x y} : Finset (LongCodePoint 3 (wordLen n))).erase x := by
        exact Finset.mem_erase.mpr ⟨hxy_ne.symm, by simp⟩
      exact Finset.mem_sigma.mpr
        ⟨hCmem, Finset.mem_sigma.mpr ⟨hxmem, hyerase⟩⟩
    · intro p hp
      rcases p with ⟨C, x, y⟩
      have hp' := Finset.mem_sigma.mp hp
      have hy := Finset.mem_sigma.mp hp'.2
      have hyerase := Finset.mem_erase.mp hy.2
      have htri := mem_triangleSet.mp hp'.1
      have hxy : IsBkmAdj x y := htri.2.2 x hy.1 y hyerase.2 hyerase.1.symm
      have hCeq0 := triangle_eq_canonical_of_adj hn hxy hp'.1 hy.1 hyerase.2
      have hCeq : C = {x, y, thirdWord x y} := by simpa using hCeq0
      rw [hCeq]
    · intro q hq
      rfl
    · intro p hp
      rfl
  simpa [s, t, Finset.sum_sigma'] using hbij

lemma triangle_diag_sum_eq_vertex_sum {n : ℕ}
    (h : LongCodePoint 3 (wordLen n) → ℝ) :
    (∑ C ∈ triangleSet n, ∑ x ∈ C, (h x) ^ 2) =
      ((degree n / 2 : ℕ) : ℝ) * ∑ x ∈ multislice n, (h x) ^ 2 := by
  classical
  let s : Finset (Σ C : Finset (LongCodePoint 3 (wordLen n)),
      LongCodePoint 3 (wordLen n)) :=
    (triangleSet n).sigma (fun C => C)
  let t : Finset (Σ x : LongCodePoint 3 (wordLen n),
      Finset (LongCodePoint 3 (wordLen n))) :=
    (multislice n).sigma (fun x => trianglesThrough x)
  have hbij :
      (∑ p ∈ s, (h p.2) ^ 2) =
        ∑ q ∈ t, (h q.1) ^ 2 := by
    refine Finset.sum_bij'
      (s := s) (t := t)
      (i := fun p _ => (⟨p.2, p.1⟩ :
        Σ x : LongCodePoint 3 (wordLen n), Finset (LongCodePoint 3 (wordLen n))))
      (j := fun q _ => (⟨q.2, q.1⟩ :
        Σ C : Finset (LongCodePoint 3 (wordLen n)), LongCodePoint 3 (wordLen n)))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨C, x⟩
      have hp' := Finset.mem_sigma.mp hp
      have htri := mem_triangleSet.mp hp'.1
      have herase : (C.erase x).card = 2 := by
        rw [Finset.card_erase_of_mem hp'.2, htri.1]
      obtain ⟨y, hy⟩ : ∃ y, y ∈ C.erase x := by
        have hpos : 0 < (C.erase x).card := by omega
        exact Finset.card_pos.mp hpos
      have hy' := Finset.mem_erase.mp hy
      have hxy : IsBkmAdj x y := htri.2.2 x hp'.2 y hy'.2 hy'.1.symm
      exact Finset.mem_sigma.mpr
        ⟨isBkmAdj_mem_multislice_left hxy,
          Finset.mem_filter.mpr ⟨hp'.1, hp'.2⟩⟩
    · intro q hq
      rcases q with ⟨x, C⟩
      have hq' := Finset.mem_sigma.mp hq
      have hC := Finset.mem_filter.mp hq'.2
      exact Finset.mem_sigma.mpr ⟨hC.1, hC.2⟩
    · intro p hp
      rfl
    · intro q hq
      rfl
    · intro p hp
      rfl
  have hinc :
      (∑ C ∈ triangleSet n, ∑ x ∈ C, (h x) ^ 2) =
        ∑ x ∈ multislice n, ∑ C ∈ trianglesThrough x, (h x) ^ 2 := by
    simpa only [s, t, Finset.sum_sigma'] using hbij
  calc
    (∑ C ∈ triangleSet n, ∑ x ∈ C, (h x) ^ 2) =
        ∑ x ∈ multislice n, ∑ C ∈ trianglesThrough x, (h x) ^ 2 := hinc
    _ = ∑ x ∈ multislice n, ((degree n / 2 : ℕ) : ℝ) * (h x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [show (∑ C ∈ trianglesThrough x, (h x) ^ 2) =
          ((trianglesThrough x).card : ℝ) * (h x) ^ 2 by
        simp [Finset.sum_const, mul_comm]]
      have htriCard : (trianglesThrough x).card = degree n / 2 :=
        card_triangles_containing_eq hx
      rw [htriCard]
    _ = ((degree n / 2 : ℕ) : ℝ) * ∑ x ∈ multislice n, (h x) ^ 2 := by
      rw [Finset.mul_sum]

/-- **Theorem 2.1** (spectral triangle identity), for the paper's range `n ≥ 1`:
`⟨h,(T_n + ½I)h⟩ = (1/6) E_{C ∈ Tcal_n}[(∑_{x ∈ C} h(x))²]`, with `⟨·,·⟩` the uniform pairing
`E_{x ∈ V_n}[h(x)k(x)]` and `E_C[·]` the uniform average over `triangleSet n`. -/
theorem triangle_sum_identity {n : ℕ} (hn : 1 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ) :
    Probability.avgOn (multislice n) (fun x => h x * (T n h x + h x / 2))
      = (1 / 6) * Probability.avgOn (triangleSet n) (fun C => (B n h C) ^ 2) := by
  classical
  have hdegree_pos_nat : 0 < degree n := by
    unfold degree
    exact pow_pos (Nat.choose_pos (by omega)) _
  have hdegree_ne : (degree n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hdegree_pos_nat)
  have hVcard : (multislice n).card ≠ 0 := by
    have hsum : ∑ s : ZMod 3, (2 * n) = wordLen n := by
      simp [wordLen, ZMod.card]
      ring
    have hcount := card_symbolClass_mul_prod_factorial (m := 3) (N := wordLen n)
      (A := fun _ : ZMod 3 => 2 * n) hsum
    have hEq : (multislice n).card * ∏ s : ZMod 3, Nat.factorial (2 * n) =
        Nat.factorial (wordLen n) := by
      simpa [multislice] using hcount
    have hprod : 0 < (multislice n).card * ∏ s : ZMod 3, Nat.factorial (2 * n) := by
      rw [hEq]
      exact Nat.factorial_pos _
    exact Nat.ne_of_gt (pos_of_mul_pos_left hprod (Nat.zero_le _))
  have hVpos : 0 < ((multislice n).card : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero hVcard)
  have hcard_rel :
      (6 : ℝ) * (triangleSet n).card =
        (multislice n).card * (degree n : ℝ) := by
    have hsum := triangle_offdiag_sum_eq_neighbor_sum hn
      (fun _ : LongCodePoint 3 (wordLen n) => (1 : ℝ))
    have hleft :
        (∑ C ∈ triangleSet n,
          ∑ x ∈ C, ∑ y ∈ C.erase x, (1 : ℝ) * 1) =
          (6 : ℝ) * (triangleSet n).card := by
      calc
        (∑ C ∈ triangleSet n,
            ∑ x ∈ C, ∑ y ∈ C.erase x, (1 : ℝ) * 1) =
            ∑ C ∈ triangleSet n, (6 : ℝ) := by
          apply Finset.sum_congr rfl
          intro C hC
          have htri := mem_triangleSet.mp hC
          calc
            (∑ x ∈ C, ∑ y ∈ C.erase x, (1 : ℝ) * 1) =
                ∑ x ∈ C, ((C.erase x).card : ℝ) := by
              apply Finset.sum_congr rfl
              intro x hx
              simp [Finset.sum_const]
            _ = ∑ x ∈ C, (2 : ℝ) := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [Finset.card_erase_of_mem hx, htri.1]
              norm_num
            _ = 6 := by
              rw [Finset.sum_const, htri.1]
              norm_num
        _ = (6 : ℝ) * (triangleSet n).card := by
          simp [Finset.sum_const, mul_comm]
    have hright :
        (∑ x ∈ multislice n, ∑ y ∈ neighbors n x, (1 : ℝ) * 1) =
          (multislice n).card * (degree n : ℝ) := by
      calc
        (∑ x ∈ multislice n, ∑ y ∈ neighbors n x, (1 : ℝ) * 1) =
            ∑ x ∈ multislice n, ((neighbors n x).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [Finset.sum_const]
        _ = ∑ x ∈ multislice n, (degree n : ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [card_neighbors_eq_degree hx]
        _ = (multislice n).card * (degree n : ℝ) := by
          simp [Finset.sum_const, mul_comm]
    rw [← hleft, ← hright]
    exact hsum
  have hTpos : 0 < ((triangleSet n).card : ℝ) := by
    have hprod : 0 < ((multislice n).card : ℝ) * (degree n : ℝ) :=
      mul_pos hVpos (by exact_mod_cast hdegree_pos_nat)
    nlinarith [hcard_rel]
  have hTcard : (triangleSet n).card ≠ 0 := by
    exact Nat.ne_of_gt (by exact_mod_cast hTpos)
  have hTcast_ne : ((triangleSet n).card : ℝ) ≠ 0 := by
    exact_mod_cast hTcard
  have hVcast_ne : ((multislice n).card : ℝ) ≠ 0 := by
    exact_mod_cast hVcard
  have hdiag_rel :
      (3 : ℝ) * (triangleSet n).card =
        ((degree n / 2 : ℕ) : ℝ) * (multislice n).card := by
    have hsum := triangle_diag_sum_eq_vertex_sum
      (n := n) (fun _ : LongCodePoint 3 (wordLen n) => (1 : ℝ))
    have hleft :
        (∑ C ∈ triangleSet n, ∑ x ∈ C, (1 : ℝ) ^ 2) =
          (3 : ℝ) * (triangleSet n).card := by
      calc
        (∑ C ∈ triangleSet n, ∑ x ∈ C, (1 : ℝ) ^ 2) =
            ∑ C ∈ triangleSet n, (3 : ℝ) := by
          apply Finset.sum_congr rfl
          intro C hC
          have htri := mem_triangleSet.mp hC
          simp [Finset.sum_const, htri.1]
        _ = (3 : ℝ) * (triangleSet n).card := by
          simp [Finset.sum_const, mul_comm]
    have hright :
        ((degree n / 2 : ℕ) : ℝ) * ∑ x ∈ multislice n, (1 : ℝ) ^ 2 =
          ((degree n / 2 : ℕ) : ℝ) * (multislice n).card := by
      simp [Finset.sum_const, mul_comm]
    rw [← hleft, ← hright]
    exact hsum
  have hhalf : (degree n : ℝ) = 2 * ((degree n / 2 : ℕ) : ℝ) := by
    have hmul : ((multislice n).card : ℝ) * (degree n : ℝ) =
        ((multislice n).card : ℝ) * (2 * ((degree n / 2 : ℕ) : ℝ)) := by
      calc
        ((multislice n).card : ℝ) * (degree n : ℝ) =
            (6 : ℝ) * (triangleSet n).card := hcard_rel.symm
        _ = 2 * ((3 : ℝ) * (triangleSet n).card) := by ring
        _ = 2 * (((degree n / 2 : ℕ) : ℝ) * (multislice n).card) := by
          rw [hdiag_rel]
        _ = ((multislice n).card : ℝ) *
            (2 * ((degree n / 2 : ℕ) : ℝ)) := by ring
    exact mul_left_cancel₀ hVcast_ne hmul
  have hsquare :
      (∑ C ∈ triangleSet n, (B n h C) ^ 2) =
        (∑ C ∈ triangleSet n, ∑ x ∈ C, (h x) ^ 2) +
          ∑ C ∈ triangleSet n, ∑ x ∈ C, ∑ y ∈ C.erase x, h x * h y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C hC
    have hCexpand :
        (B n h C) ^ 2 =
          (∑ x ∈ C, (h x) ^ 2) + ∑ x ∈ C, ∑ y ∈ C.erase x, h x * h y := by
      unfold B
      rw [show (∑ x ∈ C, h x) ^ 2 =
          (∑ x ∈ C, h x) * (∑ y ∈ C, h y) by ring]
      rw [Finset.sum_mul_sum]
      calc
        (∑ x ∈ C, ∑ y ∈ C, h x * h y) =
            ∑ x ∈ C, (h x * h x + ∑ y ∈ C.erase x, h x * h y) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [← Finset.sum_erase_add _ _ hx]
          ring
        _ = (∑ x ∈ C, (h x) ^ 2) +
            ∑ x ∈ C, ∑ y ∈ C.erase x, h x * h y := by
          rw [Finset.sum_add_distrib]
          simp [pow_two]
    exact hCexpand
  have hdiag := triangle_diag_sum_eq_vertex_sum (n := n) h
  have hoff := triangle_offdiag_sum_eq_neighbor_sum hn h
  have htriangle_sum :
      (∑ C ∈ triangleSet n, (B n h C) ^ 2) =
        ((degree n / 2 : ℕ) : ℝ) * ∑ x ∈ multislice n, (h x) ^ 2 +
          ∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h x * h y := by
    rw [hsquare, hdiag, hoff]
  have hTpoint : ∀ x ∈ multislice n,
      T n h x = (∑ y ∈ neighbors n x, h y) / (degree n : ℝ) := by
    intro x hx
    have hdeg := card_neighbors_eq_degree hx
    have hne : (neighbors n x).card ≠ 0 := by
      rw [hdeg]
      exact Nat.ne_of_gt hdegree_pos_nat
    unfold T
    simp [Probability.avgOn, hdeg, Nat.ne_of_gt hdegree_pos_nat]
  have hLexpand :
      (∑ x ∈ multislice n,
        h x * ((∑ y ∈ neighbors n x, h y) / (degree n : ℝ) + h x / 2)) =
        (1 / (degree n : ℝ)) *
            (∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h x * h y) +
          (1 / 2) * ∑ x ∈ multislice n, (h x) ^ 2 := by
    calc
      (∑ x ∈ multislice n,
          h x * ((∑ y ∈ neighbors n x, h y) / (degree n : ℝ) + h x / 2)) =
          ∑ x ∈ multislice n,
            (h x * ((∑ y ∈ neighbors n x, h y) / (degree n : ℝ)) +
              h x * (h x / 2)) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = (∑ x ∈ multislice n,
            h x * ((∑ y ∈ neighbors n x, h y) / (degree n : ℝ))) +
          ∑ x ∈ multislice n, h x * (h x / 2) := by
        rw [Finset.sum_add_distrib]
      _ = (∑ x ∈ multislice n,
            (1 / (degree n : ℝ)) *
              (∑ y ∈ neighbors n x, h x * h y)) +
          (1 / 2) * ∑ x ∈ multislice n, (h x) ^ 2 := by
        congr 1
        · apply Finset.sum_congr rfl
          intro x hx
          calc
            h x * ((∑ y ∈ neighbors n x, h y) / (degree n : ℝ)) =
                (1 / (degree n : ℝ)) *
                  (h x * ∑ y ∈ neighbors n x, h y) := by
              field_simp
            _ = (1 / (degree n : ℝ)) *
                (∑ y ∈ neighbors n x, h x * h y) := by
              rw [Finset.mul_sum]
        · calc
            (∑ x ∈ multislice n, h x * (h x / 2)) =
                ∑ x ∈ multislice n, (1 / 2) * (h x) ^ 2 := by
              apply Finset.sum_congr rfl
              intro x hx
              ring
            _ = (1 / 2) * ∑ x ∈ multislice n, (h x) ^ 2 := by
              rw [Finset.mul_sum]
      _ = (1 / (degree n : ℝ)) *
            (∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h x * h y) +
          (1 / 2) * ∑ x ∈ multislice n, (h x) ^ 2 := by
        rw [← Finset.mul_sum]
  have hLsum :
      (∑ x ∈ multislice n, h x * (T n h x + h x / 2)) =
        (1 / (degree n : ℝ)) *
            (∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h x * h y) +
          (1 / 2) * ∑ x ∈ multislice n, (h x) ^ 2 := by
    calc
      (∑ x ∈ multislice n, h x * (T n h x + h x / 2)) =
          ∑ x ∈ multislice n,
            h x * ((∑ y ∈ neighbors n x, h y) / (degree n : ℝ) + h x / 2) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hTpoint x hx]
      _ = _ := hLexpand
  simp only [Probability.avgOn, dite_eq_right hVcard, dite_eq_right hTcard]
  rw [hLsum, htriangle_sum]
  field_simp [hdegree_ne, hVcast_ne, hTcast_ne]
  have hcard_mul := congrArg
    (fun z : ℝ => z *
      (2 * (∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h x * h y) +
        (degree n : ℝ) * ∑ x ∈ multislice n, (h x) ^ 2)) hcard_rel
  have hhalf_mul := congrArg
    (fun z : ℝ => z * ∑ x ∈ multislice n, (h x) ^ 2) hhalf
  nlinarith [hcard_mul, hhalf_mul]

/-! The next three lemmas are the coordinate-fiber calculation used for Corollary 2.2. -/

lemma card_neighbors_coord_colors_eq_half {n : ℕ}
    {x : LongCodePoint 3 (wordLen n)} (hx : x ∈ multislice n) (i : Fin (wordLen n)) :
    ((neighbors n x).filter (fun y => y i = x i + 1)).card = degree n / 2 ∧
      ((neighbors n x).filter (fun y => y i = x i + 2)).card = degree n / 2 ∧
      degree n = 2 * (degree n / 2) := by
  let plus := (neighbors n x).filter (fun y => y i = x i + 1)
  let minus := (neighbors n x).filter (fun y => y i = x i + 2)
  have hnext : ∀ a : ZMod 3, thirdColor a (a + 1) = a + 2 := by decide
  have hprev : ∀ a : ZMod 3, thirdColor a (a + 2) = a + 1 := by decide
  have hinvol : ∀ {y}, y ∈ neighbors n x → thirdWord x (thirdWord x y) = y := by
    intro y hy
    have hxy := mem_neighbors.mp hy
    funext j
    have hne : x j ≠ y j := isBkmAdj_ne_coord hxy j
    rcases neighborColorCases (x j) (y j) hne with hnext' | hprev'
    · rw [thirdWord, thirdWord, hnext', hnext (x j), hprev (x j)]
    · rw [thirdWord, thirdWord, hprev', hprev (x j), hnext (x j)]
  have hplus_minus : plus.card = minus.card := by
    refine Finset.card_bij' (s := plus) (t := minus)
      (fun y _ => thirdWord x y) (fun y _ => thirdWord x y) ?_ ?_ ?_ ?_
    · intro y hy
      have hy' := Finset.mem_filter.mp hy
      have hxy := mem_neighbors.mp hy'.1
      have hthird := (exists_unique_triangle_of_adj hxy).2.1
      refine Finset.mem_filter.mpr ⟨mem_neighbors.mpr hthird, ?_⟩
      rw [thirdWord, hy'.2, hnext]
    · intro y hy
      have hy' := Finset.mem_filter.mp hy
      have hxy := mem_neighbors.mp hy'.1
      have hthird := (exists_unique_triangle_of_adj hxy).2.1
      refine Finset.mem_filter.mpr ⟨mem_neighbors.mpr hthird, ?_⟩
      rw [thirdWord, hy'.2, hprev]
    · intro y hy
      exact hinvol (Finset.mem_filter.mp hy).1
    · intro y hy
      exact hinvol (Finset.mem_filter.mp hy).1
  have hpartition : plus ∪ minus = neighbors n x := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_union.mp hy with hy' | hy'
      · exact (Finset.mem_filter.mp hy').1
      · exact (Finset.mem_filter.mp hy').1
    · intro hy
      have hxy := mem_neighbors.mp hy
      have hne : x i ≠ y i := isBkmAdj_ne_coord hxy i
      rcases neighborColorCases (x i) (y i) hne with hnext' | hprev'
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy, hnext'⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy, hprev'⟩))
  have hdisj : Disjoint plus minus := by
    rw [Finset.disjoint_left]
    intro y hyplus hyminus
    have hplus' := (Finset.mem_filter.mp hyplus).2
    have hminus' := (Finset.mem_filter.mp hyminus).2
    exact (neighborAddOneNeAddTwo (x i)) (hplus'.symm.trans hminus')
  have hsum : plus.card + minus.card = degree n := by
    calc
      plus.card + minus.card = (plus ∪ minus).card :=
        (Finset.card_union_of_disjoint hdisj).symm
      _ = (neighbors n x).card := by rw [hpartition]
      _ = degree n := card_neighbors_eq_degree hx
  have hplus : plus.card = degree n / 2 := by omega
  have hminus : minus.card = degree n / 2 := by omega
  exact ⟨hplus, hminus, by omega⟩

lemma neighbor_coord_indicator_sum {n : ℕ}
    {x : LongCodePoint 3 (wordLen n)} (hx : x ∈ multislice n) (i : Fin (wordLen n))
    (a : ZMod 3) :
    ∑ y ∈ neighbors n x, (if y i = a then (1 : ℝ) else 0) =
      if a = x i then 0 else ((degree n / 2 : ℕ) : ℝ) := by
  classical
  have hcounts := card_neighbors_coord_colors_eq_half hx i
  by_cases hax : a = x i
  · simp only [hax, ↓reduceIte]
    have hzero : (neighbors n x).filter (fun y => y i = a) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      exact (isBkmAdj_ne_coord (mem_neighbors.mp hy'.1) i) (hy'.2.trans hax).symm
    have hzero' : (neighbors n x).filter (fun y => y i = x i) = ∅ := by
      simpa [hax] using hzero
    rw [Finset.sum_boole, hzero']
    simp
  · rcases neighborColorCases (x i) a (Ne.symm hax) with hnext | hprev
    · rw [hnext]
      have hfilter : (neighbors n x).filter (fun y => y i = x i + 1) =
          (neighbors n x).filter (fun y => y i = x i + 1) := rfl
      rw [Finset.sum_boole, hfilter, hcounts.1]
      simp
    · rw [hprev]
      have hfilter : (neighbors n x).filter (fun y => y i = x i + 2) =
          (neighbors n x).filter (fun y => y i = x i + 2) := rfl
      rw [Finset.sum_boole, hfilter, hcounts.2.1]
      have hne2 : x i + 2 ≠ x i := by
        exact (show ∀ a : ZMod 3, a + 2 ≠ a by decide) (x i)
      simp [hne2]

lemma neighbor_coord_centered_eigen {n : ℕ} (hn : 1 ≤ n)
    {x : LongCodePoint 3 (wordLen n)} (hx : x ∈ multislice n) (i : Fin (wordLen n))
    (a : ZMod 3) :
    T n (fun y => (if y i = a then (1 : ℝ) else 0) - 1 / 3) x =
      (-1 / 2) * ((if x i = a then (1 : ℝ) else 0) - 1 / 3) := by
  classical
  have hdegree_pos_nat : 0 < degree n := by
    unfold degree
    exact pow_pos (Nat.choose_pos (by omega)) _
  have hdeg : (neighbors n x).card = degree n := card_neighbors_eq_degree hx
  have hne : (neighbors n x).card ≠ 0 := by
    rw [hdeg]
    exact Nat.ne_of_gt hdegree_pos_nat
  have hsum_indicator := neighbor_coord_indicator_sum hx i a
  have hsum :
      (∑ y ∈ neighbors n x,
        ((if y i = a then (1 : ℝ) else 0) - 1 / 3)) =
        (if a = x i then 0 else ((degree n / 2 : ℕ) : ℝ)) -
          (degree n : ℝ) / 3 := by
    calc
      (∑ y ∈ neighbors n x,
          ((if y i = a then (1 : ℝ) else 0) - 1 / 3)) =
          (∑ y ∈ neighbors n x, (if y i = a then (1 : ℝ) else 0)) -
            ((neighbors n x).card : ℝ) * (1 / 3) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const]
        simp only [nsmul_eq_mul]
      _ = (if a = x i then 0 else ((degree n / 2 : ℕ) : ℝ)) -
            (degree n : ℝ) / 3 := by
        rw [hsum_indicator, hdeg]
        ring
  unfold T
  simp only [Probability.avgOn, dite_eq_right hne]
  rw [hdeg, hsum]
  have hcounts := card_neighbors_coord_colors_eq_half hx i
  have hhalf_nat := hcounts.2.2
  have hhalf : (degree n : ℝ) = 2 * ((degree n / 2 : ℕ) : ℝ) := by
    exact_mod_cast hhalf_nat
  by_cases hax : a = x i
  · simp [hax]
    field_simp [hdegree_pos_nat]
    norm_num
  · simp only [hax, ite_false]
    rcases neighborColorCases (x i) a (Ne.symm hax) with hnext | hprev
    · have hne' : x i + 1 ≠ x i := neighborAddOneNe (x i)
      rw [hnext]
      have hne'' : x i ≠ x i + 1 := Ne.symm hne'
      simp [hne'']
      field_simp [hdegree_pos_nat]
      nlinarith [hhalf]
    · have hne' : x i + 2 ≠ x i := by
        exact (show ∀ b : ZMod 3, b + 2 ≠ b by decide) (x i)
      rw [hprev]
      have hne'' : x i ≠ x i + 2 := Ne.symm hne'
      simp [hne'']
      field_simp [hdegree_pos_nat]
      nlinarith [hhalf]

lemma triangle_through_sum_eq_neighbor_sum {n : ℕ} (hn : 1 ≤ n)
    {x : LongCodePoint 3 (wordLen n)} (h : LongCodePoint 3 (wordLen n) → ℝ) :
    (∑ C ∈ trianglesThrough x, ∑ y ∈ C.erase x, h y) =
      ∑ y ∈ neighbors n x, h y := by
  classical
  let s : Finset (Σ C : Finset (LongCodePoint 3 (wordLen n)),
      LongCodePoint 3 (wordLen n)) :=
    (trianglesThrough x).sigma (fun C => C.erase x)
  have hbij : (∑ p ∈ s, h p.2) = ∑ y ∈ neighbors n x, h y := by
    refine Finset.sum_bij'
      (s := s) (t := neighbors n x)
      (i := fun p _ => p.2)
      (j := fun y _ =>
        (⟨{x, y, thirdWord x y}, y⟩ :
          Σ C : Finset (LongCodePoint 3 (wordLen n)), LongCodePoint 3 (wordLen n)))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨C, y⟩
      have hp' := Finset.mem_sigma.mp hp
      have hC' := Finset.mem_filter.mp hp'.1
      have htri := mem_triangleSet.mp hC'.1
      have hy' := Finset.mem_erase.mp hp'.2
      exact mem_neighbors.mpr (htri.2.2 x hC'.2 y hy'.2 hy'.1.symm)
    · intro y hy
      have hxy := mem_neighbors.mp hy
      have hxy_ne := triangleWords_ne_of_adj hn hxy
      have hC := isTriangleSet_of_adj hn hxy
      have hCmem : {x, y, thirdWord x y} ∈ triangleSet n := mem_triangleSet.mpr hC
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr
            ⟨hCmem, Finset.mem_insert.mpr (Or.inl rfl)⟩,
          Finset.mem_erase.mpr
            ⟨hxy_ne.symm, Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))⟩⟩
    · intro p hp
      rcases p with ⟨C, y⟩
      have hp' := Finset.mem_sigma.mp hp
      have hC' := Finset.mem_filter.mp hp'.1
      have hy' := Finset.mem_erase.mp hp'.2
      have htri := mem_triangleSet.mp hC'.1
      have hxy : IsBkmAdj x y := htri.2.2 x hC'.2 y hy'.2 hy'.1.symm
      have hCeq0 := triangle_eq_canonical_of_adj hn hxy hC'.1 hC'.2 hy'.2
      have hCeq : C = {x, y, thirdWord x y} := by simpa using hCeq0
      rw [hCeq]
    · intro y hy
      rfl
    · intro p hp
      rfl
  simpa [s, Finset.sum_sigma'] using hbij

/-- **`ker B`**: the functions with zero triangle-sum on every BKM triangle. -/
def kerB (n : ℕ) (h : LongCodePoint 3 (wordLen n) → ℝ) : Prop :=
  ∀ C ∈ triangleSet n, B n h C = 0

/-- **Corollary 2.2** (least eigenvalue): `λ_min(T_n) = -1/2` for every `n ≥ 1`. Formalized as:
`-1/2` is attained by some eigenpair, and no eigenvalue of `T_n` (restricted to `V_n`) is
smaller. -/
theorem eigenvalue_min_eq_neg_half (n : ℕ) (hn : 1 ≤ n) :
    (∃ h : LongCodePoint 3 (wordLen n) → ℝ, (∃ x ∈ multislice n, h x ≠ 0) ∧
        ∀ x ∈ multislice n, T n h x = (-1 / 2) * h x) ∧
      ∀ (lam : ℝ) (h : LongCodePoint 3 (wordLen n) → ℝ), (∃ x ∈ multislice n, h x ≠ 0) →
        (∀ x ∈ multislice n, T n h x = lam * h x) → -1 / 2 ≤ lam := by
  classical
  have hVcard : (multislice n).card ≠ 0 := by
    have hsum : ∑ s : ZMod 3, (2 * n) = wordLen n := by
      simp [wordLen, ZMod.card]
      ring
    have hcount := card_symbolClass_mul_prod_factorial (m := 3) (N := wordLen n)
      (A := fun _ : ZMod 3 => 2 * n) hsum
    have hEq : (multislice n).card * ∏ s : ZMod 3, Nat.factorial (2 * n) =
        Nat.factorial (wordLen n) := by
      simpa [multislice] using hcount
    have hprod : 0 < (multislice n).card * ∏ s : ZMod 3, Nat.factorial (2 * n) := by
      rw [hEq]
      exact Nat.factorial_pos _
    exact Nat.ne_of_gt (pos_of_mul_pos_left hprod (Nat.zero_le _))
  have hwordLen_pos : 0 < wordLen n := by
    unfold wordLen
    omega
  constructor
  · let i : Fin (wordLen n) := ⟨0, hwordLen_pos⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hVcard)
    let a : ZMod 3 := x i
    let g : LongCodePoint 3 (wordLen n) → ℝ :=
      fun y => (if y i = a then (1 : ℝ) else 0) - 1 / 3
    refine ⟨g, ?_, ?_⟩
    · refine ⟨x, hx, ?_⟩
      dsimp [g, a]
      norm_num
    · intro y hy
      simpa [g] using (neighbor_coord_centered_eigen hn hy i a)
  · intro lam h hnonzero heig
    have hsqsum_pos : 0 < ∑ x ∈ multislice n, (h x) ^ 2 := by
      obtain ⟨x, hx, hxne⟩ := hnonzero
      refine Finset.sum_pos' (fun y _ => sq_nonneg (h y)) ?_
      exact ⟨x, hx, sq_pos_of_ne_zero hxne⟩
    have hVpos : 0 < ((multislice n).card : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero hVcard)
    have havg_sq_pos : 0 < Probability.avgOn (multislice n) (fun x => (h x) ^ 2) := by
      simp only [Probability.avgOn, dite_eq_right hVcard]
      exact div_pos hsqsum_pos hVpos
    have htriangle_nonneg :
        0 ≤ Probability.avgOn (triangleSet n) (fun C => (B n h C) ^ 2) := by
      unfold Probability.avgOn
      split_ifs with hcard
      · simp
      · exact div_nonneg (Finset.sum_nonneg (fun C _ => sq_nonneg (B n h C)))
          (Nat.cast_nonneg _)
    have hquad_nonneg :
        0 ≤ Probability.avgOn (multislice n)
          (fun x => h x * (T n h x + h x / 2)) := by
      rw [triangle_sum_identity hn h]
      exact mul_nonneg (by norm_num) htriangle_nonneg
    have hsum_eigen :
        (∑ x ∈ multislice n, h x * (T n h x + h x / 2)) =
          (lam + 1 / 2) * ∑ x ∈ multislice n, (h x) ^ 2 := by
      calc
        (∑ x ∈ multislice n, h x * (T n h x + h x / 2)) =
            ∑ x ∈ multislice n, ((lam + 1 / 2) * (h x) ^ 2) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [heig x hx]
          ring
        _ = (lam + 1 / 2) * ∑ x ∈ multislice n, (h x) ^ 2 := by
          rw [Finset.mul_sum]
    have hquad_eigen :
        Probability.avgOn (multislice n)
          (fun x => h x * (T n h x + h x / 2)) =
          (lam + 1 / 2) * Probability.avgOn (multislice n) (fun x => (h x) ^ 2) := by
      simp only [Probability.avgOn, dite_eq_right hVcard]
      rw [hsum_eigen]
      ring
    have hprod_nonneg :
        0 ≤ (lam + 1 / 2) * Probability.avgOn (multislice n) (fun x => (h x) ^ 2) := by
      rw [← hquad_eigen]
      exact hquad_nonneg
    have hshift : 0 ≤ lam + 1 / 2 :=
      (mul_nonneg_iff_of_pos_right havg_sq_pos).mp hprod_nonneg
    linarith

/-- **Corollary 2.3** (least eigenspace as triangle kernel):
`E_{-1/2}(T_n) = ker B = {h : ∑_{x∈C} h(x) = 0 for every BKM triangle C}`. -/
theorem leastEigenspace_eq_ker_B {n : ℕ} (hn : 1 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ) :
    (∀ x ∈ multislice n, T n h x = (-1 / 2) * h x) ↔ kerB n h := by
  classical
  have hVcard : (multislice n).card ≠ 0 := by
    have hsum : ∑ s : ZMod 3, (2 * n) = wordLen n := by
      simp [wordLen, ZMod.card]
      ring
    have hcount := card_symbolClass_mul_prod_factorial (m := 3) (N := wordLen n)
      (A := fun _ : ZMod 3 => 2 * n) hsum
    have hEq : (multislice n).card * ∏ s : ZMod 3, Nat.factorial (2 * n) =
        Nat.factorial (wordLen n) := by
      simpa [multislice] using hcount
    have hprod : 0 < (multislice n).card * ∏ s : ZMod 3, Nat.factorial (2 * n) := by
      rw [hEq]
      exact Nat.factorial_pos _
    exact Nat.ne_of_gt (pos_of_mul_pos_left hprod (Nat.zero_le _))
  constructor
  · intro heig
    have hquad_zero :
        Probability.avgOn (multislice n)
          (fun x => h x * (T n h x + h x / 2)) = 0 := by
      simp only [Probability.avgOn, dite_eq_right hVcard]
      have hsumzero :
          (∑ x ∈ multislice n, h x * (T n h x + h x / 2)) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [heig x hx]
        ring
      rw [hsumzero]
      simp
    have htriangle_avg_zero :
        Probability.avgOn (triangleSet n) (fun C => (B n h C) ^ 2) = 0 := by
      have hidentity := triangle_sum_identity hn h
      rw [hquad_zero] at hidentity
      nlinarith [hidentity]
    have htriangle_sum_zero : ∑ C ∈ triangleSet n, (B n h C) ^ 2 = 0 := by
      by_cases hcard : (triangleSet n).card = 0
      · have hempty : triangleSet n = ∅ := Finset.card_eq_zero.mp hcard
        simp [hempty]
      · have hcard_ne : ((triangleSet n).card : ℝ) ≠ 0 := by
          exact_mod_cast hcard
        have hdiv := htriangle_avg_zero
        simp only [Probability.avgOn, dite_eq_right hcard] at hdiv
        exact (div_eq_zero_iff.mp hdiv).resolve_right hcard_ne
    intro C hC
    have hnonneg : ∀ C ∈ triangleSet n, 0 ≤ (B n h C) ^ 2 := by
      intro C _
      exact sq_nonneg _
    have hsquare := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htriangle_sum_zero C hC
    exact sq_eq_zero_iff.mp hsquare
  · intro hker x hx
    have hdegree_pos_nat : 0 < degree n := by
      unfold degree
      exact pow_pos (Nat.choose_pos (by omega)) _
    have hdeg : (neighbors n x).card = degree n := card_neighbors_eq_degree hx
    have hne : (neighbors n x).card ≠ 0 := by
      rw [hdeg]
      exact Nat.ne_of_gt hdegree_pos_nat
    have hwordLen_pos : 0 < wordLen n := by
      unfold wordLen
      omega
    let i : Fin (wordLen n) := ⟨0, hwordLen_pos⟩
    have hhalf_nat := (card_neighbors_coord_colors_eq_half hx i).2.2
    have hhalf : (degree n : ℝ) = 2 * ((degree n / 2 : ℕ) : ℝ) := by
      exact_mod_cast hhalf_nat
    have hthrough_sum :
        (∑ C ∈ trianglesThrough x, ∑ y ∈ C.erase x, h y) =
          - ((trianglesThrough x).card : ℝ) * h x := by
      calc
        (∑ C ∈ trianglesThrough x, ∑ y ∈ C.erase x, h y) =
            ∑ C ∈ trianglesThrough x, (-h x) := by
          apply Finset.sum_congr rfl
          intro C hC
          have hC' := Finset.mem_filter.mp hC
          have hb := hker C hC'.1
          have hsum_erase : (∑ y ∈ C.erase x, h y) = -h x := by
            unfold B at hb
            rw [← Finset.sum_erase_add _ _ hC'.2] at hb
            linarith
          rw [hsum_erase]
        _ = - ((trianglesThrough x).card : ℝ) * h x := by
          simp [Finset.sum_const, mul_comm]
    have hneighbor_sum :
        (∑ y ∈ neighbors n x, h y) =
          - ((degree n / 2 : ℕ) : ℝ) * h x := by
      rw [← triangle_through_sum_eq_neighbor_sum hn h, hthrough_sum]
      have htriCard : (trianglesThrough x).card = degree n / 2 := by
        simpa [trianglesThrough] using card_triangles_containing_eq hx
      rw [htriCard]
    unfold T
    simp only [Probability.avgOn, dite_eq_right hne]
    rw [hdeg, hneighbor_sum]
    have hdegree_ne : (degree n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hdegree_pos_nat)
    apply (div_eq_iff hdegree_ne).2
    rw [hhalf]
    ring

/-- The centered indicator that coordinate `i` carries color `a`. -/
def coordIndicator {n : ℕ} (i : Fin (wordLen n)) (a : ZMod 3) :
    LongCodePoint 3 (wordLen n) → ℝ :=
  fun x => (if x i = a then (1 : ℝ) else 0) - 1 / 3

/-- **`L₁`**, the centered level-1 multislice space: the span of the centered coordinate-color
functions `coordIndicator i a`. -/
def L1 (n : ℕ) : Submodule ℝ (LongCodePoint 3 (wordLen n) → ℝ) :=
  Submodule.span ℝ (Set.range fun p : Fin (wordLen n) × ZMod 3 => coordIndicator p.1 p.2)

lemma coordIndicator_triangle_sum {n : ℕ}
    (i : Fin (wordLen n)) (a : ZMod 3)
    (C : Finset (LongCodePoint 3 (wordLen n)))
    (hC : C ∈ triangleSet n) :
    B n (coordIndicator i a) C = 0 := by
  classical
  have htri := (mem_triangleSet.mp hC)
  have hcardImage :
      (C.image (fun x : LongCodePoint 3 (wordLen n) => x i)).card = C.card := by
    rw [htri.2.1 i, htri.1]
    simp [ZMod.card]
  have hinj : Set.InjOn (fun x : LongCodePoint 3 (wordLen n) => x i) C :=
    Finset.injOn_of_card_image_eq hcardImage
  have hfilterImage :
      (C.filter (fun x : LongCodePoint 3 (wordLen n) => x i = a)).image
          (fun x => x i) = {a} := by
    ext b
    constructor
    · intro hb
      rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
    · intro hb
      have hba : b = a := Finset.mem_singleton.mp hb
      subst b
      have haimg : a ∈ C.image (fun x : LongCodePoint 3 (wordLen n) => x i) := by
        rw [htri.2.1 i]
        simp
      rcases Finset.mem_image.mp haimg with ⟨x, hx, hxa⟩
      exact Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, hxa⟩, hxa⟩
  have hinjFilter :
      Set.InjOn (fun x : LongCodePoint 3 (wordLen n) => x i)
        (C.filter (fun x => x i = a)) := by
    intro x hx y hy hxy
    apply hinj
    · exact Finset.mem_filter.mp hx |>.1
    · exact Finset.mem_filter.mp hy |>.1
    · exact hxy
  have hfilterCard :
      (C.filter (fun x : LongCodePoint 3 (wordLen n) => x i = a)).card = 1 := by
    have himageCard := Finset.card_image_of_injOn hinjFilter
    rw [hfilterImage] at himageCard
    simpa using himageCard.symm
  unfold B coordIndicator
  rw [Finset.sum_sub_distrib, Finset.sum_boole, hfilterCard]
  simp only [Finset.sum_const, htri.1]
  norm_num

/-- **Easy half of Theorem 4.1**: `L₁ ⊆ ker B`. In every triangle, every coordinate takes each
color exactly once, so every centered coordinate-color function has triangle-sum zero. -/
theorem L1_subset_kerB {n : ℕ} (h : LongCodePoint 3 (wordLen n) → ℝ) (hh : h ∈ L1 n) :
    kerB n h := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro g ⟨p, rfl⟩
    exact fun C hC => coordIndicator_triangle_sum p.1 p.2 C hC
  · intro C hC
    simp [B]
  · intro x y _ _ hx hy C hC
    unfold B
    simp only [Pi.add_apply]
    have hx' := hx C hC
    have hy' := hy C hC
    unfold B at hx' hy'
    rw [Finset.sum_add_distrib, hx', hy', add_zero]
  · intro r x _ hx C hC
    unfold B
    simp only [Pi.smul_apply, smul_eq_mul]
    have hx' := hx C hC
    unfold B at hx'
    rw [← Finset.mul_sum, hx', mul_zero]

end

end Slice.BKM.Exact
