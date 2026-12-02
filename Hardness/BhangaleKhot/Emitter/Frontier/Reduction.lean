import Hardness.BhangaleKhot.Emitter.Gap
import UniqueGames.DKKMS.MainResult.Degenerate
import Hardness.BhangaleKhot.Emitter.Frontier.Writer
import CslibFrontier.Computability.Complexity.Classes.Promise.Randomized

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS Cslib.Complexity Turing.MultiTapeTM BhangaleKhot.Poly.Apps.AKS
open Turing.MultiTapeTM.ComputableInPolyTime

theorem frontierEmitter_computableInPolyTime (Pa : Params) (hk : 13 ≤ Pa.k)
    {P : BundledThreeLin → MultWeightedGame}
    (hP : ∀ I, NonDegenerate Pa.k I → P I = foldedMult Pa I) :
    ComputableInPolyTime P bundledThreeLinEncoding.embedding multWeightedGameEncoding.embedding := by
  let n := Pa.k ^ 3
  let limit := 8 * n + 4 * (n * n) + 6
  let small (w : List Bool) := (BundledThreeLin.decode? w).elim [] fun I => (P I).encode
  let write (w : List Bool) := if weightedWireSize 0 w < n
    then small (w.take limit) else frontierEmit Pa w
  have ht := bitsTake.comp (id'.prod (const limit))
  have hs := boundedWordTable_computableInPolyTime encBits limit [] small ht
    (fun _ => by simp [List.length_take])
  have hw : ComputableInPolyTime write encBits encBits :=
    ite_decide (unary_lt' (weightedWireSize_computableInPolyTime 0) (const n))
      hs (frontierEmit_computableInPolyTime Pa)
  refine computableInPolyTime_of_wireMap bundledThreeLinEncoding.embedding
    multWeightedGameEncoding.embedding P hw fun I => ?_
  change (P I).encode = write I.encode
  unfold write
  rw [threeLinWireSize_n]
  by_cases h : I.n < n
  · rw [if_pos h, List.take_of_length_le (I.encode_length_le h)]
    simp [small, BundledThreeLin.decode?_encode]
  · rw [if_neg h, frontierEmit_encode, hP I ((nonDegenerate_iff_cube_le hk I).2 (Nat.le_of_not_gt h))]

theorem foldedEmitterGap_frontier (s : ℝ) (hs : s < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ ell : ℕ,
      ∀ target : PromiseProblem MultWeightedGame,
        target.yes = {Q | SplitSrcYes ell δ Q} →
        target.no = {Q | SplitSrcNo ell δ Q} →
        ∃ source : PromiseProblem BundledThreeLin,
          source.yes = {I | Gap3LinYes ε I} ∧ source.no = {I | Gap3LinNo s I} ∧
          PromiseProblem.PolyTimeReducible bundledThreeLinEncoding.embedding
            multWeightedGameEncoding.embedding source target := by
  obtain ⟨ε, hε, ell, Pa, hPa, P, hP, hy, hn⟩ := foldedEmitterGap_mapsTo s hs δ hδ
  refine ⟨ε, hε, ell, fun target hY hN => ?_⟩
  have hyes : Set.MapsTo P {I | Gap3LinYes ε I} target.yes := fun I hi => hY ▸ hy I hi
  have hno : Set.MapsTo P {I | Gap3LinNo s I} target.no := fun I hi => hN ▸ hn I hi
  let source : PromiseProblem BundledThreeLin :=
    ⟨{I | Gap3LinYes ε I}, {I | Gap3LinNo s I},
      Set.disjoint_left.mpr fun _ hym hnm => Set.disjoint_left.mp target.disjoint (hyes hym) (hno hnm)⟩
  exact ⟨source, rfl, rfl, P, frontierEmitter_computableInPolyTime Pa hPa.hk hP, hyes, hno⟩

end Hardness.BhangaleKhot.Poly.FE
