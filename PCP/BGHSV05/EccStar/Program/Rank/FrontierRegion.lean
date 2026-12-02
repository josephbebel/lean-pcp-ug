import PCP.BGHSV05.EccStar.Program.Rank.FrontierEnvelope
import PCP.BGHSV05.EccStar.Program.Rank.Residue

/-! Frontier compilation of a fixed-slope affine region count. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM
open scoped BigOperators

abbrev AffineRowFamily (σ : Type) := ℤ × ℤ × (σ → ℤ)

def affineRowFamilyAt {σ : Type} (r : AffineRowFamily σ) (p : σ) : AffineInequality :=
  (r.1, r.2.1, r.2.2 p)

def residueUpperFamily {σ : Type} (stride r : ℤ) (row : AffineRowFamily σ) : AffineLineFamily σ :=
  (-(row.1 * (stride / row.2.1)), fun p => (row.2.2 p - row.1 * r) / row.2.1)

def residueLowerFamily {σ : Type} (stride r : ℤ) (row : AffineRowFamily σ) : AffineLineFamily σ :=
  (row.1 * (stride / -row.2.1), fun p => -((row.2.2 p - row.1 * r) / -row.2.1))

def residueFlatFamily {σ : Type} (stride r : ℤ) (row : AffineRowFamily σ) : AffineLineFamily σ :=
  (row.1 * stride, fun p => row.2.2 p - row.1 * r)

theorem signedPoly_residueRegionDoubleCount {σ : Type} {e : σ ↪ List Bool} (stride r : ℤ)
    (hs : 0 < stride) (rows : List (AffineRowFamily σ)) (xl xh yl yh : σ → ℤ)
    (hxl : SignedPoly e xl) (hxh : SignedPoly e xh) (hyl : SignedPoly e yl) (hyh : SignedPoly e yh)
    (hrows : ∀ row ∈ rows, SignedPoly e row.2.2) :
    SignedPoly e (fun p => residueRegionDoubleCount stride r (rows.map fun a => affineRowFamilyAt a p)
      (xl p, xh p) (yl p, yh p)) := by
  let low := (rows.filter fun a => a.2.1 < 0).map (residueLowerFamily stride r)
  let high := (rows.filter fun a => 0 < a.2.1).map (residueUpperFamily stride r)
  let lower := (0, yl) :: low
  let upper := (0, yh) :: high
  let sides := (rows.filter fun a => a.2.1 == 0).map (residueFlatFamily stride r)
  have hconst (a : AffineRowFamily σ) (ha : a ∈ rows) :
      SignedPoly e (fun p => a.2.2 p - a.1 * r) :=
    (hrows a ha).sub (SignedPoly.const _)
  have hl (l : AffineLineFamily σ) (hl : l ∈ lower) : SignedPoly e l.2 := by
    rcases List.mem_cons.mp hl with rfl | hm
    · exact hyl
    · change l ∈ (rows.filter fun a => a.2.1 < 0).map (residueLowerFamily stride r) at hm
      obtain ⟨a, hmem, rfl⟩ := (List.mem_map (f := residueLowerFamily stride r)
        (l := rows.filter fun a => a.2.1 < 0)).mp hm
      obtain ⟨ha, hneg⟩ := List.mem_filter.mp hmem
      have hdiv := (hconst a ha).div (-a.2.1) (neg_pos.mpr (of_decide_eq_true hneg))
      exact ((SignedPoly.const 0).sub hdiv).of_eq fun p => zero_sub _
  have hu (u : AffineLineFamily σ) (hu : u ∈ upper) : SignedPoly e u.2 := by
    rcases List.mem_cons.mp hu with rfl | hm
    · exact hyh
    · change u ∈ (rows.filter fun a => 0 < a.2.1).map (residueUpperFamily stride r) at hm
      obtain ⟨a, hmem, rfl⟩ := (List.mem_map (f := residueUpperFamily stride r)
        (l := rows.filter fun a => 0 < a.2.1)).mp hm
      obtain ⟨ha, hpos⟩ := List.mem_filter.mp hmem
      exact (hconst a ha).div a.2.1 (of_decide_eq_true hpos)
  have hside (l : AffineLineFamily σ) (hm : l ∈ sides) : SignedPoly e l.2 := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact hconst a (List.mem_filter.mp ha).1
  let lo := fun p => -((r - xl p) / stride)
  let hi := fun p => (xh p - r) / stride
  have hlo : SignedPoly e lo :=
    ((SignedPoly.const 0).sub (((SignedPoly.const r).sub hxl).div stride hs)).of_eq
      fun p => zero_sub _
  have hhi : SignedPoly e hi := (hxh.sub (SignedPoly.const r)).div stride hs
  have hcount (i : Fin (low.length + 1)) (j : Fin (high.length + 1)) :=
    signedPoly_affineEnvelopePairCount lower.get upper.get i j sides lo hi
      (fun i => hl _ (List.get_mem lower i)) (fun j => hu _ (List.get_mem upper j)) hside hlo hhi
  refine (SignedPoly.sum Finset.univ _ (fun i _ =>
    SignedPoly.sum Finset.univ _ (fun j _ => hcount i j))).of_eq fun p => ?_
  have hlEq : lower.map (fun l => affineLineFamilyAt l p) =
      residueLowerLines stride r (yl p) (rows.map fun a => affineRowFamilyAt a p) := by
    simp only [lower, low, residueLowerLines, List.map_cons, List.map_map, List.filter_map]
    rfl
  have huEq : upper.map (fun l => affineLineFamilyAt l p) =
      residueUpperLines stride r (yh p) (rows.map fun a => affineRowFamilyAt a p) := by
    simp only [upper, high, residueUpperLines, List.map_cons, List.map_map, List.filter_map]
    rfl
  have hsEq : (sides.map fun a => (0, a.1, a.2 p)) =
      residueFlatRows stride r (rows.map fun a => affineRowFamilyAt a p) := by
    simp only [sides, residueFlatRows, List.map_map, List.filter_map]
    rfl
  let result := fun (ls us : List AffineLine) (side : List AffineInequality) =>
    ∑ i : Fin (ls.length + 1), ∑ j : Fin (us.length + 1),
      affineEnvelopePairCount ((0, yl p) :: ls).get ((0, yh p) :: us).get i j side
        (residueIndexBounds stride r (xl p, xh p))
  change _ = result (residueLowerLines stride r (yl p)
    (rows.map fun a => affineRowFamilyAt a p)).tail (residueUpperLines stride r (yh p)
    (rows.map fun a => affineRowFamilyAt a p)).tail _
  have hlTail := congrArg List.tail hlEq
  have huTail := congrArg List.tail huEq
  rw [← hlTail, ← huTail, ← hsEq]
  change _ = result (low.map (fun l => affineLineFamilyAt l p))
    (high.map (fun l => affineLineFamilyAt l p)) _
  change _ = ∑ i : Fin ((low.map (fun l => affineLineFamilyAt l p)).length + 1),
    ∑ j : Fin ((high.map (fun l => affineLineFamilyAt l p)).length + 1),
      affineEnvelopePairCount
        (fun a => (lower.map (fun l => affineLineFamilyAt l p)).get a)
        (fun b => (upper.map (fun l => affineLineFamilyAt l p)).get b)
        i j (sides.map fun r => (0, r.1, r.2 p)) (lo p, hi p)
  simp only [List.get_eq_getElem, List.getElem_map, Finset.sum_fin_eq_sum_range, List.length_map]
  apply Finset.sum_congr rfl
  intro i hi'
  simp only [dite_eq_left (Finset.mem_range.mp hi')]
  apply Finset.sum_congr rfl
  intro j hj'
  simp only [dite_eq_left (Finset.mem_range.mp hj')]
  have htransport (n k : ℕ) (hn : n = low.length) (hk : k = high.length) :
      affineEnvelopePairCount
        (fun a : Fin (low.length + 1) => affineLineFamilyAt (lower.get a) p)
        (fun b : Fin (high.length + 1) => affineLineFamilyAt (upper.get b) p)
        ⟨i, Finset.mem_range.mp hi'⟩ ⟨j, Finset.mem_range.mp hj'⟩
        (sides.map fun r => (0, r.1, r.2 p)) (lo p, hi p) =
      affineEnvelopePairCount
        (fun a : Fin (n + 1) => affineLineFamilyAt (getElem lower a.val (by
          exact lt_of_lt_of_eq a.isLt (congrArg (· + 1) hn))) p)
        (fun b : Fin (k + 1) => affineLineFamilyAt (getElem upper b.val (by
          exact lt_of_lt_of_eq b.isLt (congrArg (· + 1) hk))) p)
        ⟨i, by rw [hn]; exact Finset.mem_range.mp hi'⟩
        ⟨j, by rw [hk]; exact Finset.mem_range.mp hj'⟩
        (sides.map fun r => (0, r.1, r.2 p)) (lo p, hi p) := by
    subst n k
    rfl
  exact htransport _ _ (List.length_map _) (List.length_map _)

theorem signedPoly_affineRegionDoubleCount {σ : Type} {e : σ ↪ List Bool} (stride : ℤ)
    (hs : 0 < stride) (rows : List (AffineRowFamily σ)) (xl xh yl yh : σ → ℤ)
    (hxl : SignedPoly e xl) (hxh : SignedPoly e xh) (hyl : SignedPoly e yl) (hyh : SignedPoly e yh)
    (hrows : ∀ row ∈ rows, SignedPoly e row.2.2) :
    SignedPoly e (fun p => affineRegionDoubleCount stride (rows.map fun a => affineRowFamilyAt a p)
      (xl p, xh p) (yl p, yh p)) :=
  SignedPoly.sum (Finset.Ico 0 stride) _ (fun r _ =>
    signedPoly_residueRegionDoubleCount stride r hs rows xl xh yl yh hxl hxh hyl hyh hrows)

end PCP.BGHSV05
