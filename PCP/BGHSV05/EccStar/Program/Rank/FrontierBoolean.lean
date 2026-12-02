import PCP.BGHSV05.EccStar.Program.Rank.FrontierRegion
import PCP.BGHSV05.EccStar.Program.Rank.BooleanRegion

/-! A Frontier certificate for a fixed Boolean family of affine comparisons. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM
open scoped Classical BigOperators

def affineRowFamilyWithTruth {σ : Type} (row : AffineRowFamily σ) (truth : Bool) :
    AffineRowFamily σ :=
  if truth then row else (-row.1, -row.2.1, fun p => -row.2.2 p - 1)

theorem affineRowFamilyWithTruth_at {σ : Type} (row : AffineRowFamily σ) (truth : Bool) (p : σ) :
    affineRowFamilyAt (affineRowFamilyWithTruth row truth) p =
      affineRowWithTruth (affineRowFamilyAt row p) truth := by
  cases truth <;> rfl

theorem signedPoly_affineRowFamilyWithTruth {σ : Type} {e : σ ↪ List Bool}
    (row : AffineRowFamily σ) (truth : Bool) (hr : SignedPoly e row.2.2) :
    SignedPoly e (affineRowFamilyWithTruth row truth).2.2 := by
  cases truth
  · exact (((SignedPoly.const 0).sub hr).sub (SignedPoly.const 1)).of_eq fun p => by
      change 0 - row.2.2 p - 1 = -row.2.2 p - 1
      rw [zero_sub]
  · exact hr

theorem signedPoly_affineFamilyDoubleCount {σ ι : Type} {e : σ ↪ List Bool} [Fintype ι]
    (stride : ℤ) (hs : 0 < stride) (family : ι → AffineRowFamily σ) (accept : (ι → Bool) → Bool)
    (xl xh yl yh : σ → ℤ) (hxl : SignedPoly e xl) (hxh : SignedPoly e xh)
    (hyl : SignedPoly e yl) (hyh : SignedPoly e yh) (hr : ∀ i, SignedPoly e (family i).2.2) :
    SignedPoly e (fun p => affineFamilyDoubleCount stride (fun i => affineRowFamilyAt (family i) p)
      accept (xl p, xh p) (yl p, yh p)) := by
  classical
  let templates := fun truth : ι → Bool => List.ofFn fun i =>
    affineRowFamilyWithTruth (family ((Fintype.equivFin ι).symm i)) (truth ((Fintype.equivFin ι).symm i))
  have htemplates (truth : ι → Bool) :
      ∀ row ∈ templates truth, SignedPoly e row.2.2 := by
    intro row hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    exact signedPoly_affineRowFamilyWithTruth _ _ (hr ((Fintype.equivFin ι).symm i))
  refine (SignedPoly.sum (Finset.univ.filter (fun t => accept t)) _
    (fun truth _ => signedPoly_affineRegionDoubleCount stride hs (templates truth)
      xl xh yl yh hxl hxh hyl hyh (htemplates truth))).of_eq fun p => ?_
  unfold affineFamilyDoubleCount
  apply Finset.sum_congr rfl
  intro truth _
  have hmap : (templates truth).map (fun row => affineRowFamilyAt row p) =
      affineRowsOfFamily (fun i => affineRowWithTruth (affineRowFamilyAt (family i) p) (truth i)) := by
    simp only [templates, List.map_ofFn, affineRowsOfFamily]
    congr 1
    funext i
    exact affineRowFamilyWithTruth_at _ _ _
  rw [hmap]

end PCP.BGHSV05
