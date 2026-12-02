import PCP.HarshaSudan.Encoded.Graph.TheoremColor
import PCP.HarshaSudan.AP.Hardness
import PCP.HarshaSudan.Encoded.Graph.FrontierTheoremColor

/-! Source graph theorem-color reflection and invariance of vertex search under embeddings. -/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS PCP.BenSassonSudan in
theorem frontierGraphTheoremColorWord_eq_legacy (C scale : ℕ)
    (source lower metadata layer : List Bool) (hit : Bool)
    (word : List Bool) :
    let packet := wirePair (wirePair [hit] metadata) (wirePair word.reverse layer)
    let ports := sourceRulePorts C scale (wirePair (wirePair source (List.replicate layer.length true)) word)
    frontierGraphTheoremColorWord C scale source lower packet =
      encodedGraphTheoremColorWord (wirePair lower (wirePair packet ports)) := by
  dsimp only
  rw [encodedGraphTheoremColorWord_wirePair, sourceRulePorts_wirePair]
  simp only [frontierGraphTheoremColorWord, frontierGraphRulePorts, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, List.reverse_reverse, List.head?_cons, List.length_replicate]
  cases hit
  · rw [encodedColorFieldWord_pair, List.replicate_append_replicate, Nat.add_comm]
    simp only [List.reverse_replicate]
  · rw [encodedRuleTheoremFieldWord_pair, encodedColorFieldWord_pair]
    rfl

theorem activeVertexSearch_injective_map {A B : Type*}
    [DecidableEq A] [DecidableEq B] (n : ℕ)
    (e : ExtendedDeBruijnVertex n → A) (y : A)
    (f : A → B) (hf : Function.Injective f) :
    activeVertexSearch n (f ∘ e) (f y) = activeVertexSearch n e y := by
  unfold activeVertexSearch
  congr 1
  funext v
  simp [Function.comp_apply, hf.eq_iff]

theorem zmod_finEquiv_symm_natCast (m : ℕ) [NeZero m] (i : Fin m) :
    (ZMod.finEquiv m).symm (i.val : ZMod m) = i := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change (i.val : ZMod (m + 1)) = i
    apply Fin.ext
    exact ZMod.val_natCast_of_lt i.isLt

noncomputable section

open scoped Classical

/-- The graph search is unchanged by an injective coordinatewise field lift. -/
theorem activeVertexSearch_homogeneous_lift
    (mm k : ℕ) (p : Polynomial (ZMod 2))
    (H : Type*) [Field H] (F : Type*) [Field F]
    (inner : AdjoinRoot p →+* H) (outer : H →+* F)
    (y : Fin (mm + 1) → H) :
    activeVertexSearch (mm * k)
      (fun v i => outer (inner (homogeneousExtendedEncode p mm k v i)))
      (fun i => outer (y i)) =
    activeVertexSearch (mm * k)
      (fun v i => inner (homogeneousExtendedEncode p mm k v i)) y := by
  classical
  let f : (Fin (mm + 1) → H) → (Fin (mm + 1) → F) :=
    fun z i => outer (z i)
  have hf : Function.Injective f := by
    intro a b hab
    funext i
    exact outer.injective (congrFun hab i)
  exact activeVertexSearch_injective_map (mm * k)
    (fun v i => inner (homogeneousExtendedEncode p mm k v i)) y f hf

/-- A vertex found by `activeVertexSearch` has layer below `5n`, so its layer in `ZMod (5n)` is
its index without reduction. -/
theorem activeVertexSearch_some_active {A : Type*} [DecidableEq A]
    (n : ℕ) (e : ExtendedDeBruijnVertex n → A) (y : A)
    (v : ExtendedDeBruijnVertex n) (hv : activeVertexSearch n e y = some v) :
    v.2.val < 5 * n := by
  apply (mem_activeVertexCandidates n v).mp
  exact List.mem_of_find?_eq_some hv

end

end
end PCP.HarshaSudan
