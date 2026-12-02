import UniqueGames.DKKMS.Weighted.Game

/-!
# DKKMS Appendix A.1: splitting a 2-to-2 constraint into Unique constraints

The proof of the Unique Games corollary of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a
proof of the 2-to-1 Games Conjecture?* (Appendix A.1), passes through a 2-to-2 game over a common
alphabet.  Each of its constraints is the union of two perfect matchings.  The appendix replaces
one such edge by the two matching edges, each with half the original weight, and then adds a
disjoint, fully satisfiable component.

This file formalizes both operations at the level of weighted games with an abstract edge index.
The edge index is needed: the two matching constraints have the same endpoints, so a `Finset` of
endpoint pairs cannot represent both of them.

## Main results

* `splitGame`, `splitGame_value_bounds`: for every assignment, the split Unique Game has value
  between half the value of the 2-to-2 game and its full value.
* `addPerfectMass`: adding a disjoint satisfiable component of mass `η`.
* `paddedSplitGame` with `paddedSplitGame_completeness` (value at least `1 - ε` becomes at least
  `1/2`), `paddedSplitGame_soundness` (value at most `ε` becomes at most `3ε`) and
  `paddedSplitGame_isUniqueGame`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

variable {A B Ed Label : Type*}

/-- The normalized mass `2ε / (1 + 2ε)` of the fully satisfiable component when the appendix adds
`2ε` padding mass for every unit mass of original edges. -/
def appendixPaddingMass (ε : ℝ) : ℝ :=
  2 * ε / (1 + 2 * ε)

theorem appendixPaddingMass_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ appendixPaddingMass ε := by
  exact div_nonneg (mul_nonneg (by norm_num) hε) (by linarith)

theorem appendixPaddingMass_le_one {ε : ℝ} (hε : 0 ≤ ε) :
    appendixPaddingMass ε ≤ 1 := by
  rw [appendixPaddingMass, div_le_one (by linarith)]
  linarith

/-- The numerical completeness line displayed in the appendix. -/
theorem appendix_completeness_arith {ε v : ℝ} (hε : 0 ≤ ε) (hv : 1 - ε ≤ v) :
    1 / 2 ≤ (1 - appendixPaddingMass ε) * (v / 2) + appendixPaddingMass ε := by
  have heta : 0 ≤ 1 - appendixPaddingMass ε :=
    sub_nonneg.2 (appendixPaddingMass_le_one hε)
  calc
    1 / 2 ≤ (1 - appendixPaddingMass ε) * ((1 - ε) / 2) +
        appendixPaddingMass ε := by
      rw [appendixPaddingMass]
      field_simp
      nlinarith [sq_nonneg ε]
    _ ≤ _ := by
      gcongr

/-- The numerical `3 * ε` soundness line displayed in the appendix. -/
theorem appendix_soundness_arith {ε v : ℝ} (hε : 0 ≤ ε) (hv : v ≤ ε) :
    (1 - appendixPaddingMass ε) * v + appendixPaddingMass ε ≤ 3 * ε := by
  have heta : 0 ≤ 1 - appendixPaddingMass ε :=
    sub_nonneg.2 (appendixPaddingMass_le_one hε)
  calc
    _ ≤ (1 - appendixPaddingMass ε) * ε + appendixPaddingMass ε := by
      gcongr
    _ ≤ 3 * ε := by
      rw [appendixPaddingMass]
      field_simp
      nlinarith [sq_nonneg ε]

/-- A presentation of every constraint of `G` as a union of two perfect matchings of the common
alphabet `Label` (so every constraint is 2-to-2). -/
structure WeightedGame.TwoToTwoSplit
    (G : WeightedGame A B Ed (fun _ => Label) (fun _ => Label)) where
  /-- The two perfect matchings on each edge. -/
  matching : Ed → Fin 2 → Equiv.Perm Label
  /-- The original constraint is exactly their union. -/
  accepts_iff : ∀ e x y, G.accepts e x y ↔ ∃ i : Fin 2, matching e i x = y

namespace WeightedGame.TwoToTwoSplit

variable [DecidableEq Ed]
variable (G : WeightedGame A B Ed (fun _ => Label) (fun _ => Label))
variable (h : G.TwoToTwoSplit)

/-- The split game: every 2-to-2 edge is replaced by its two perfect matchings, each with half the
edge weight. -/
def splitGame : WeightedGame A B (Ed × Fin 2) (fun _ => Label) (fun _ => Label) where
  edges := G.edges ×ˢ Finset.univ
  weight ei := G.weight ei.1 / 2
  left ei := G.left ei.1
  right ei := G.right ei.1
  accepts ei x y := h.matching ei.1 ei.2 x = y
  weight_nonneg ei hei := by
    exact div_nonneg (G.weight_nonneg ei.1 (Finset.mem_product.1 hei).1) (by norm_num)
  weight_total := by
    calc
      Finset.sum (G.edges ×ˢ (Finset.univ : Finset (Fin 2)))
          (fun ei => G.weight ei.1 / 2)
          = ∑ e ∈ G.edges, ∑ i ∈ (Finset.univ : Finset (Fin 2)), G.weight e / 2 :=
        Finset.sum_product G.edges Finset.univ (fun ei => G.weight ei.1 / 2)
      _ = ∑ e ∈ G.edges, G.weight e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Finset.sum_const, Finset.card_fin]
        ring
      _ = 1 := G.weight_total

/-- An assignment of `G`, as an assignment of the split game with the same vertex labels. -/
def splitAssignment (c : G.Assignment) : (splitGame G h).Assignment where
  labelA := c.labelA
  labelB := c.labelB

/-- An assignment of the split game, as an assignment of `G` with the same vertex labels. -/
def unsplitAssignment (c : (splitGame G h).Assignment) : G.Assignment where
  labelA := c.labelA
  labelB := c.labelB

omit [DecidableEq Ed] in
open Classical in
/-- The value of the split game is the original edge average of the number of satisfied
matchings, divided by two. -/
theorem splitGame_value (c : G.Assignment) :
    (splitGame G h).value (splitAssignment G h c) =
      ∑ e ∈ G.edges, G.weight e *
        (((if h.matching e 0 (c.labelA (G.left e)) = c.labelB (G.right e) then (1 : ℝ) else 0) +
          (if h.matching e 1 (c.labelA (G.left e)) = c.labelB (G.right e) then (1 : ℝ) else 0)) /
            2) := by
  rw [WeightedGame.value, wexp]
  simp only [splitGame, splitAssignment, WeightedGame.Satisfies]
  calc
    _ = ∑ e ∈ G.edges, ∑ i ∈ (Finset.univ : Finset (Fin 2)),
            G.weight e / 2 *
              if h.matching e i (c.labelA (G.left e)) = c.labelB (G.right e) then 1 else 0 :=
      Finset.sum_product G.edges Finset.univ
        (fun ei => G.weight ei.1 / 2 *
          if h.matching ei.1 ei.2 (c.labelA (G.left ei.1)) = c.labelB (G.right ei.1)
          then 1 else 0)
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Fin.sum_univ_two]
      ring

theorem exists_fin_two_iff (p : Fin 2 → Prop) :
    (∃ i, p i) ↔ p 0 ∨ p 1 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h0 | h1)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩

omit [DecidableEq Ed] in
open Classical in
/-- Pointwise form of the appendix's two estimates: a satisfied 2-to-2 edge contributes at least
one of the two matching indicators, while either matching indicator implies the original edge. -/
theorem splitIndicator_bounds (c : G.Assignment) (e : Ed) :
    (if G.Satisfies c e then (1 : ℝ) else 0) / 2 ≤
        ((if h.matching e 0 (c.labelA (G.left e)) = c.labelB (G.right e) then (1 : ℝ) else 0) +
          (if h.matching e 1 (c.labelA (G.left e)) = c.labelB (G.right e) then (1 : ℝ) else 0)) /
            2 ∧
      ((if h.matching e 0 (c.labelA (G.left e)) = c.labelB (G.right e) then (1 : ℝ) else 0) +
          (if h.matching e 1 (c.labelA (G.left e)) = c.labelB (G.right e) then (1 : ℝ) else 0)) /
            2 ≤ (if G.Satisfies c e then (1 : ℝ) else 0) := by
  have hs : G.Satisfies c e ↔
      h.matching e 0 (c.labelA (G.left e)) = c.labelB (G.right e) ∨
      h.matching e 1 (c.labelA (G.left e)) = c.labelB (G.right e) := by
    exact (h.accepts_iff e _ _).trans (exists_fin_two_iff _)
  by_cases h0 : h.matching e 0 (c.labelA (G.left e)) = c.labelB (G.right e)
  · have hg : G.Satisfies c e := hs.2 (Or.inl h0)
    by_cases h1 : h.matching e 1 (c.labelA (G.left e)) = c.labelB (G.right e)
    · norm_num [h0, h1, hg]
    · norm_num [h0, h1, hg]
  · by_cases h1 : h.matching e 1 (c.labelA (G.left e)) = c.labelB (G.right e)
    · have hg : G.Satisfies c e := hs.2 (Or.inr h1)
      norm_num [h0, h1, hg]
    · have hg : ¬G.Satisfies c e := fun hg => (hs.1 hg).elim h0 h1
      norm_num [h0, h1, hg]

omit [DecidableEq Ed] in
open Classical in
/-- **The appendix's unpadded completeness and soundness bounds.**  Splitting a 2-to-2 game into
its two matching constraints loses at most a factor two in completeness and does not increase
soundness. -/
theorem splitGame_value_bounds (c : G.Assignment) :
    G.value c / 2 ≤ (splitGame G h).value (splitAssignment G h c) ∧
      (splitGame G h).value (splitAssignment G h c) ≤ G.value c := by
  rw [splitGame_value, WeightedGame.value, wexp]
  constructor
  · calc
      (∑ e ∈ G.edges, G.weight e * (if G.Satisfies c e then 1 else 0)) / 2 =
          ∑ e ∈ G.edges, G.weight e * ((if G.Satisfies c e then 1 else 0) / 2) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun e _ => ?_
            ring
      _ ≤ _ := Finset.sum_le_sum fun e he =>
        mul_le_mul_of_nonneg_left (splitIndicator_bounds G h c e).1 (G.weight_nonneg e he)
  · exact Finset.sum_le_sum fun e he =>
      mul_le_mul_of_nonneg_left (splitIndicator_bounds G h c e).2 (G.weight_nonneg e he)

omit [DecidableEq Ed] in
open Classical in
/-- Soundness form for an arbitrary assignment of the split game. -/
theorem splitGame_value_le (c : (splitGame G h).Assignment) :
    (splitGame G h).value c ≤ G.value (unsplitAssignment G h c) := by
  simpa [splitAssignment, unsplitAssignment] using
    (splitGame_value_bounds G h (unsplitAssignment G h c)).2

theorem natCard_fiber_equiv (f : Equiv.Perm Label) (y : Label) :
    Nat.card {x : Label // f x = y} = 1 := by
  let center : {x : Label // f x = y} := ⟨f.symm y, f.apply_symm_apply y⟩
  let e : {x : Label // f x = y} ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => center
    left_inv := fun x => Subtype.ext (f.injective (center.property.trans x.property.symm))
    right_inv := fun x => by cases x; rfl
  }
  rw [Nat.card_congr e]
  exact Nat.card_unique

omit [DecidableEq Ed] in
/-- Every split constraint is a perfect matching, hence the result is a Unique Game. -/
theorem splitGame_isUniqueGame : (splitGame G h).IsUniqueGame := by
  intro ei _
  exact ⟨h.matching ei.1 ei.2, fun _ _ => Iff.rfl,
    natCard_fiber_equiv (h.matching ei.1 ei.2)⟩

end WeightedGame.TwoToTwoSplit

namespace WeightedGame

variable [DecidableEq Ed]
variable (G : WeightedGame A B Ed (fun _ => Label) (fun _ => Label))

/-- `G` with a disjoint, perfectly satisfiable edge of mass `η` added and the old edge distribution
scaled by `1 - η`.  The new edge joins the new vertices `none`, so it is disjoint from the old
game. -/
def addPerfectMass (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    WeightedGame (Option A) (Option B) (Ed ⊕ Unit) (fun _ => Label) (fun _ => Label) where
  edges := insert (Sum.inr ()) (G.edges.map Function.Embedding.inl)
  weight
    | Sum.inl e => (1 - η) * G.weight e
    | Sum.inr _ => η
  left
    | Sum.inl e => some (G.left e)
    | Sum.inr _ => none
  right
    | Sum.inl e => some (G.right e)
    | Sum.inr _ => none
  accepts e x y :=
    match e with
    | Sum.inl e => G.accepts e x y
    | Sum.inr _ => x = y
  weight_nonneg e he := by
    cases e with
    | inl e =>
        exact mul_nonneg (sub_nonneg.2 hη1)
          (G.weight_nonneg e (by simpa using (Finset.mem_insert.1 he).resolve_left (by simp)))
    | inr u => exact hη0
  weight_total := by
    rw [Finset.sum_insert (by simp), Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    calc
      η + ∑ e ∈ G.edges, (1 - η) * G.weight e =
          η + (1 - η) * ∑ e ∈ G.edges, G.weight e := by rw [Finset.mul_sum]
      _ = 1 := by rw [G.weight_total]; ring

/-- An assignment of `G` extended to the padded game by giving both new vertices the label
`label`. -/
def toPaddedAssignment {η : ℝ} {hη0 hη1} (c : G.Assignment) (label : Label) :
    (addPerfectMass G η hη0 hη1).Assignment where
  labelA
    | some a => c.labelA a
    | none => label
  labelB
    | some b => c.labelB b
    | none => label

/-- The restriction of an assignment of the padded game to the old vertices. -/
def ofPaddedAssignment {η : ℝ} {hη0 hη1}
    (c : (addPerfectMass G η hη0 hη1).Assignment) : G.Assignment where
  labelA a := c.labelA (some a)
  labelB b := c.labelB (some b)

open Classical in
/-- Exact value formula for the disjoint padding operation. -/
theorem value_addPerfectMass (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (c : (addPerfectMass G η hη0 hη1).Assignment) :
    (addPerfectMass G η hη0 hη1).value c =
      (1 - η) * G.value (ofPaddedAssignment G c) +
        η * (if c.labelA none = c.labelB none then 1 else 0) := by
  rw [WeightedGame.value, WeightedGame.value, wexp, wexp]
  simp only [addPerfectMass, ofPaddedAssignment, WeightedGame.Satisfies]
  rw [Finset.sum_insert (by simp), Finset.sum_map]
  simp only [Function.Embedding.inl_apply]
  have hsum :
      (∑ e ∈ G.edges, (1 - η) * G.weight e *
        (if G.accepts e (c.labelA (some (G.left e))) (c.labelB (some (G.right e))) then 1 else 0)) =
      (1 - η) * ∑ e ∈ G.edges, G.weight e *
        (if G.accepts e (c.labelA (some (G.left e))) (c.labelB (some (G.right e))) then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hsum]
  exact add_comm _ _

open Classical in
/-- A chosen old assignment attains its scaled value plus all of the perfect padding mass. -/
theorem value_toPaddedAssignment {η : ℝ} {hη0 : 0 ≤ η} {hη1 : η ≤ 1}
    (c : G.Assignment) (label : Label) :
    (addPerfectMass G η hη0 hη1).value (toPaddedAssignment G c label) =
      (1 - η) * G.value c + η := by
  rw [value_addPerfectMass]
  simp [toPaddedAssignment, ofPaddedAssignment]

open Classical in
/-- Every padded assignment has value at most its old restricted value, scaled, plus `η`. -/
theorem value_addPerfectMass_le (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (c : (addPerfectMass G η hη0 hη1).Assignment) :
    (addPerfectMass G η hη0 hη1).value c ≤
      (1 - η) * G.value (ofPaddedAssignment G c) + η := by
  rw [value_addPerfectMass]
  by_cases heq : c.labelA none = c.labelB none
  · simp [heq]
  · simp [heq, hη0]

/-- Adding the disjoint identity constraint preserves the Unique Game property. -/
theorem addPerfectMass_isUniqueGame (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hG : G.IsUniqueGame) : (addPerfectMass G η hη0 hη1).IsUniqueGame := by
  intro e he
  cases e with
  | inl e =>
      simpa [addPerfectMass] using
        hG e (by simpa using (Finset.mem_insert.1 he).resolve_left (by simp))
  | inr u =>
      exact ⟨id, fun _ _ => Iff.rfl,
        TwoToTwoSplit.natCard_fiber_equiv (Equiv.refl Label)⟩

end WeightedGame

namespace WeightedGame.TwoToTwoSplit

variable [DecidableEq Ed]
variable (G : WeightedGame A B Ed (fun _ => Label) (fun _ => Label))
variable (h : G.TwoToTwoSplit)

/-- The complete appendix construction: split every 2-to-2 edge into its two matchings, then add
the fully satisfiable component whose unnormalized size is `2 * ε` times the original size. -/
def paddedSplitGame (ε : ℝ) (hε : 0 ≤ ε) :=
  WeightedGame.addPerfectMass (splitGame G h) (appendixPaddingMass ε)
    (appendixPaddingMass_nonneg hε) (appendixPaddingMass_le_one hε)

/-- Completeness of the appendix conversion: value at least `1 - ε` becomes value at least
`1 / 2`. -/
theorem paddedSplitGame_completeness (ε : ℝ) (hε : 0 ≤ ε) (c : G.Assignment)
    (label : Label) (hc : 1 - ε ≤ G.value c) :
    ∃ c' : (paddedSplitGame G h ε hε).Assignment,
      1 / 2 ≤ (paddedSplitGame G h ε hε).value c' := by
  let cs := splitAssignment G h c
  let cp := WeightedGame.toPaddedAssignment (G := splitGame G h)
    (η := appendixPaddingMass ε) (hη0 := appendixPaddingMass_nonneg hε)
    (hη1 := appendixPaddingMass_le_one hε) cs label
  refine ⟨cp, ?_⟩
  change 1 / 2 ≤
    (WeightedGame.addPerfectMass (splitGame G h) (appendixPaddingMass ε)
      (appendixPaddingMass_nonneg hε) (appendixPaddingMass_le_one hε)).value cp
  rw [WeightedGame.value_toPaddedAssignment]
  calc
    1 / 2 ≤ (1 - appendixPaddingMass ε) * (G.value c / 2) + appendixPaddingMass ε :=
      appendix_completeness_arith hε hc
    _ ≤ (1 - appendixPaddingMass ε) * (splitGame G h).value cs +
        appendixPaddingMass ε := by
      have heta : 0 ≤ 1 - appendixPaddingMass ε :=
        sub_nonneg.2 (appendixPaddingMass_le_one hε)
      simpa [cs, add_comm] using
        add_le_add_right (mul_le_mul_of_nonneg_left (splitGame_value_bounds G h c).1 heta)
          (appendixPaddingMass ε)

/-- Soundness of the appendix conversion: value at most `ε` becomes value at most `3 * ε`. -/
theorem paddedSplitGame_soundness (ε : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ c : G.Assignment, G.value c ≤ ε) :
    ∀ c' : (paddedSplitGame G h ε hε).Assignment,
      (paddedSplitGame G h ε hε).value c' ≤ 3 * ε := by
  intro c'
  let cs := WeightedGame.ofPaddedAssignment (splitGame G h) c'
  let c := unsplitAssignment G h cs
  calc
    (paddedSplitGame G h ε hε).value c' ≤
        (1 - appendixPaddingMass ε) * (splitGame G h).value cs +
          appendixPaddingMass ε := by
      exact WeightedGame.value_addPerfectMass_le (splitGame G h) _ _ _ c'
    _ ≤ (1 - appendixPaddingMass ε) * G.value c + appendixPaddingMass ε := by
      have heta : 0 ≤ 1 - appendixPaddingMass ε :=
        sub_nonneg.2 (appendixPaddingMass_le_one hε)
      simpa [c, add_comm] using
        add_le_add_right (mul_le_mul_of_nonneg_left (splitGame_value_le G h cs) heta)
          (appendixPaddingMass ε)
    _ ≤ 3 * ε := appendix_soundness_arith hε (hs c)

/-- The completed appendix construction is a Unique Game. -/
theorem paddedSplitGame_isUniqueGame (ε : ℝ) (hε : 0 ≤ ε) :
    (paddedSplitGame G h ε hε).IsUniqueGame := by
  exact WeightedGame.addPerfectMass_isUniqueGame (splitGame G h) _ _ _
    (splitGame_isUniqueGame G h)

end WeightedGame.TwoToTwoSplit

end UniqueGames.DKKMS
