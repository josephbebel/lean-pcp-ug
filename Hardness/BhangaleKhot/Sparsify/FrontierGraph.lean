import Hardness.BhangaleKhot.Sparsify.FrontierEndpoints
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace Hardness.BhangaleKhot.Sparsify

open UniqueGames.DKKMS BhangaleKhot.Poly.Apps Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- The number of samples read by the graph writer. -/
def frontierSampleCount (P : Params) (w : List Bool) : ℕ :=
  P.dRate * frontierCopies P w

theorem frontierSampleCount_encode (P : Params) (T : WeightedTupleInstance) :
    frontierSampleCount P (weightedTupleEncoding.encode T) = nSamples P T := by
  simp only [frontierSampleCount, frontierCopies_encode, nSamples]

theorem frontierSampleCount_computableInPolyTime (P : Params) :
    ComputableInPolyTime (frontierSampleCount P) encBits encUnary :=
  unary_mul' (const P.dRate) (frontierCopies_computableInPolyTime P)

/-- Count the non-loop samples incident to one vertex number. -/
def frontierSampleDegree (P : Params) (w ρ : List Bool) (u : ℕ) : ℕ :=
  (List.range (frontierSampleCount P w)).countP fun t =>
    let a := frontierSampleEndpoint P 0 w ρ t
    let b := frontierSampleEndpoint P 1 w ρ t
    decide (a ≠ b ∧ (a = u ∨ b = u))

theorem frontierSampleDegree_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (P : Params) {w ρ : X → List Bool} {u : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hρ : ComputableInPolyTime ρ enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => frontierSampleDegree P (w x) (ρ x) (u x)) enc encUnary := by
  apply countPWithInput (range.comp ((frontierSampleCount_computableInPolyTime P).comp hw))
  have hx := fst enc encUnary
  have ht := snd enc encUnary
  have ha := frontierSampleEndpoint_computableInPolyTime P 0 (hw.comp hx) (hρ.comp hx) ht
  have hb := frontierSampleEndpoint_computableInPolyTime P 1 (hw.comp hx) (hρ.comp hx) ht
  have hne := bool_not.comp (unary_eq' ha hb)
  exact bool_and' (hne.of_enc_eq fun _ => by simp)
    (bool_or' (unary_eq' ha (hu.comp hx)) (unary_eq' hb (hu.comp hx)))

theorem frontierSampleDegree_encode (P : Params) (T : WeightedTupleInstance)
    (hk : T.k = 2) (ρ : List Bool) (u : ℕ) :
    frontierSampleDegree P (weightedTupleEncoding.encode T) ρ u =
      degN P hk (coinsOf P T ρ) u := by
  classical
  let hit (t : ℕ) : Prop :=
    let a := frontierSampleEndpoint P 0 (weightedTupleEncoding.encode T) ρ t
    let b := frontierSampleEndpoint P 1 (weightedTupleEncoding.encode T) ρ t
    a ≠ b ∧ (a = u ∨ b = u)
  letI (t : ℕ) : Decidable (hit t) := inferInstanceAs (Decidable (_ ∧ _))
  unfold frontierSampleDegree
  rw [frontierSampleCount_encode]
  change ((List.range (nSamples P T)).countP fun t => decide (hit t)) = _
  rw [← List.Nodup.card_eq_countP (P := hit)
    (List.nodup_range : (List.range (nSamples P T)).Nodup)]
  have hr : (List.range (nSamples P T)).toFinset = Finset.range (nSamples P T) := by
    ext t
    simp
  rw [hr, degN, Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_congr _ _ fun t => ?_
  dsimp only
  simp only [show frontierSampleEndpoint P 0 (weightedTupleEncoding.encode T) ρ t.val =
      sIdx P hk (coinsOf P T ρ) t false from frontierSampleEndpoint_encode P T hk ρ t false,
    show frontierSampleEndpoint P 1 (weightedTupleEncoding.encode T) ρ t.val =
      sIdx P hk (coinsOf P T ρ) t true from frontierSampleEndpoint_encode P T hk ρ t true]

/-- Test whether this sample supplies the edge after the degree cutoff. -/
def frontierSampleEdge (P : Params) (w ρ : List Bool) (x y t : ℕ) : Prop :=
  let a := frontierSampleEndpoint P 0 w ρ t
  let b := frontierSampleEndpoint P 1 w ρ t
  a ≠ b ∧ frontierSampleDegree P w ρ a ≤ P.Dmax ∧
    frontierSampleDegree P w ρ b ≤ P.Dmax ∧ a = x ∧ b = y

instance (P : Params) (w ρ : List Bool) (x y t : ℕ) :
    Decidable (frontierSampleEdge P w ρ x y t) := inferInstanceAs (Decidable (_ ∧ _))

theorem frontierSampleEdge_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (P : Params) {w ρ : X → List Bool} {x y t : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hρ : ComputableInPolyTime ρ enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hy : ComputableInPolyTime y enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun p => decide (frontierSampleEdge P (w p) (ρ p) (x p) (y p) (t p)))
      enc encBool := by
  have ha := frontierSampleEndpoint_computableInPolyTime P 0 hw hρ ht
  have hb := frontierSampleEndpoint_computableInPolyTime P 1 hw hρ ht
  have hne := bool_not.comp (unary_eq' ha hb)
  have hda := unary_le' (frontierSampleDegree_computableInPolyTime P hw hρ ha) (const P.Dmax)
  have hdb := unary_le' (frontierSampleDegree_computableInPolyTime P hw hρ hb) (const P.Dmax)
  exact bool_and' (hne.of_enc_eq fun _ => by simp)
    (bool_and' hda (bool_and' hdb (bool_and' (unary_eq' ha hx) (unary_eq' hb hy))))

/-- The adjacency bit, including the fixed extra edge. -/
def frontierGraphBit (P : Params) (w ρ : List Bool) (x y : ℕ) : Bool :=
  decide (x = frontierCopies P w ∧ y = frontierCopies P w + 1) ||
    (List.range (frontierSampleCount P w)).any (fun t => decide (frontierSampleEdge P w ρ x y t))

theorem frontierGraphBit_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (P : Params)
    {w ρ : X → List Bool} {x y : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hρ : ComputableInPolyTime ρ enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun p => frontierGraphBit P (w p) (ρ p) (x p) (y p)) enc encBool := by
  have hn := (frontierCopies_computableInPolyTime P).comp hw
  have hfixed := bool_and' (unary_eq' hx hn) (unary_eq' hy (unary_add' hn (const 1)))
  have hp := fst enc encUnary
  have hsample := frontierSampleEdge_computableInPolyTime P (hw.comp hp) (hρ.comp hp)
    (hx.comp hp) (hy.comp hp) (snd enc encUnary)
  have hany := anyWith hsample id'
    (range.comp ((frontierSampleCount_computableInPolyTime P).comp hw))
  exact bool_or.comp (hfixed.prod hany)

open Classical in
theorem frontierGraphBit_encode (P : Params) (T : WeightedTupleInstance) (hk : T.k = 2)
    (ρ : List Bool) (x y : ℕ) :
    frontierGraphBit P (weightedTupleEncoding.encode T) ρ x y =
      decide (specBit P hk (coinsOf P T ρ) x y) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [frontierGraphBit, frontierCopies_encode, frontierSampleCount_encode,
    Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, specBit]
  apply or_congr_right
  have hmatch (t : Fin (nSamples P T)) :
      frontierSampleEdge P (weightedTupleEncoding.encode T) ρ x y t.val ↔
        sIdx P hk (coinsOf P T ρ) t false ≠ sIdx P hk (coinsOf P T ρ) t true ∧
          degN P hk (coinsOf P T ρ) (sIdx P hk (coinsOf P T ρ) t false) ≤ P.Dmax ∧
          degN P hk (coinsOf P T ρ) (sIdx P hk (coinsOf P T ρ) t true) ≤ P.Dmax ∧
          sIdx P hk (coinsOf P T ρ) t false = x ∧ sIdx P hk (coinsOf P T ρ) t true = y := by
    simp only [frontierSampleEdge, frontierSampleDegree_encode P T hk ρ,
      show frontierSampleEndpoint P 0 (weightedTupleEncoding.encode T) ρ t.val =
        sIdx P hk (coinsOf P T ρ) t false from frontierSampleEndpoint_encode P T hk ρ t false,
      show frontierSampleEndpoint P 1 (weightedTupleEncoding.encode T) ρ t.val =
        sIdx P hk (coinsOf P T ρ) t true from frontierSampleEndpoint_encode P T hk ρ t true]
  exact ⟨fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, (hmatch ⟨t, ht⟩).mp h⟩,
    fun ⟨t, h⟩ => ⟨t.val, t.isLt, (hmatch t).mpr h⟩⟩

/-- Write the graph on two separate words, with the existing fixed graph for nonbinary arity. -/
def frontierSparsifyGraph (P : Params) (w ρ : List Bool) : List Bool :=
  if frontierTupleSize 3 w = 2 then
    let n := frontierCopies P w + 2
    wirePair (unary n) ((List.range (n * n)).map fun i => frontierGraphBit P w ρ (i / n) (i % n))
  else bundledGraphEncoding.encode trivialGraph

theorem frontierSparsifyGraph_computableInPolyTime (P : Params) :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierSparsifyGraph P p.1 p.2)
      (encPair encBits encBits) encBits := by
  have hw := fst encBits encBits
  have hρ := snd encBits encBits
  have hn := unary_add' ((frontierCopies_computableInPolyTime P).comp hw) (const 2)
  have htest := unary_eq' ((frontierTupleSize_computableInPolyTime 3).comp hw) (const 2)
  have htable : ComputableInPolyTime (fun p : List Bool × List Bool =>
      let n := frontierCopies P p.1 + 2
      (List.range (n * n)).map fun i => frontierGraphBit P p.1 p.2 (i / n) (i % n))
      (encPair encBits encBits) encBits := by
    apply mapToBitsWithInput (range.comp (unary_mul' hn hn))
    have hp := fst (encPair encBits encBits) encUnary
    have hi := snd (encPair encBits encBits) encUnary
    exact frontierGraphBit_computableInPolyTime P (hw.comp hp) (hρ.comp hp)
      (unary_div' hi (hn.comp hp)) (unary_mod' hi (hn.comp hp))
  exact ite_decide htest
    (wirePair_computableInPolyTime.comp (((bitsReplicate true).comp hn).prod htable))
    (const (bundledGraphEncoding.encode trivialGraph))

theorem frontierSparsifyGraph_encode (P : Params) (T : WeightedTupleInstance) (ρ : List Bool) :
    frontierSparsifyGraph P (weightedTupleEncoding.encode T) ρ =
      bundledGraphEncoding.encode (sparsifyOut P T ρ) := by
  have hkval : frontierTupleSize 3 (weightedTupleEncoding.encode T) = T.k := by
    simp [frontierTupleSize, weightedTupleEncoding, WeightedTupleInstance.encode,
      Function.iterate_succ_apply]
  unfold frontierSparsifyGraph sparsifyOut
  rw [hkval]
  split_ifs with hk
  · rw [encode_outGraph, frontierCopies_encode]
    dsimp only
    apply congrArg (wirePair (unary (nCopies P T + 2)))
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_ofFn]
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact frontierGraphBit_encode P T hk ρ _ _
  · rfl

/-- The deterministic part of the sparsifier takes a typed tuple and a supplied coin word. -/
theorem sparsifyOut_computableInPolyTime (P : Params) :
    ComputableInPolyTime (fun p : WeightedTupleInstance × List Bool => sparsifyOut P p.1 p.2)
      (encPair weightedTupleEncoding.embedding encBits) bundledGraphEncoding.embedding := by
  have hw : ComputableInPolyTime weightedTupleEncoding.encode
      weightedTupleEncoding.embedding encBits :=
    (ComputableInPolyTime.id' (encIn := weightedTupleEncoding.embedding)).of_enc_eq fun _ => rfl
  have hfst := hw.comp (fst weightedTupleEncoding.embedding encBits)
  have hsnd := snd weightedTupleEncoding.embedding encBits
  have hgraph := (frontierSparsifyGraph_computableInPolyTime P).comp (hfst.prod hsnd)
  exact hgraph.of_enc_eq fun p => (frontierSparsifyGraph_encode P p.1 p.2).symm

/-- Polynomial-time wire map for the randomized sparsifier on properly encoded tuples. -/
theorem sparsifyFn_enc_computableInPolyTime (P : Params) :
    ∃ g : List Bool → List Bool, ComputableInPolyTime g encBits encBits ∧
      ∀ (T : WeightedTupleInstance) (ρ : List Bool),
        g (wirePair (weightedTupleEncoding.encode T) ρ) =
          sparsifyFn P (wirePair (weightedTupleEncoding.encode T) ρ) := by
  have hpair : ComputableInPolyTime (fun w => (wirePairPrefix w, wirePairSuffix w))
      encBits (encPair encBits encBits) :=
    wirePairPrefix_computableInPolyTime.prod wirePairSuffix_computableInPolyTime
  have hgraph := (frontierSparsifyGraph_computableInPolyTime P).comp hpair
  refine ⟨_, hgraph, ?_⟩
  intro T ρ
  simp only [Function.comp_apply]
  rw [wirePairPrefix_wirePair, wirePairSuffix_wirePair, sparsifyFn_pair]
  exact frontierSparsifyGraph_encode P T ρ

end Hardness.BhangaleKhot.Sparsify
