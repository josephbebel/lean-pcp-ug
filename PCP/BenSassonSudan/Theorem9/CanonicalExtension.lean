import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace PCP.BenSassonSudan.CnfAlloc

/-- Preserve the occupied sources and match the unused sources and targets
in increasing order. This is the finite routing permutation. -/
def canonicalInjExtension (N : ℕ) (f : ℕ → ℕ) (P : ℕ → Bool) (n : ℕ) : ℕ :=
  let occupied := (List.range N).filter P
  let unusedSources := (List.range N).filter (fun x => !P x)
  let unusedTargets := (List.range N).filter
    (fun y => !((occupied.map f).contains y))
  if P n then f n else unusedTargets[unusedSources.idxOf n]?.getD N

end PCP.BenSassonSudan.CnfAlloc

namespace PCP.HarshaSudan

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime PCP.BenSassonSudan in
theorem canonicalInjExtension_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {count address : X → ℕ} {occupied : X → ℕ → Bool} {source : X → ℕ → ℕ}
    (hn : ComputableInPolyTime count enc encUnary)
    (ha : ComputableInPolyTime address enc encUnary)
    (hp : ComputableInPolyTime (fun p : X × ℕ => occupied p.1 p.2)
      (Turing.MultiTapeTM.encPair enc encUnary) encBool)
    (hf : ComputableInPolyTime (fun p : X × ℕ => source p.1 p.2)
      (Turing.MultiTapeTM.encPair enc encUnary) encUnary) :
    ComputableInPolyTime (fun x => CnfAlloc.canonicalInjExtension (count x) (source x)
      (occupied x) (address x)) enc encUnary := by
  have hrange := range.comp hn
  have hoccupied := filterWithInput (test := occupied) hrange hp
  have hunused := filterWithInput (test := fun x i => !occupied x i) hrange (bool_not.comp hp)
  have himage := mapWithInput (f := source) hoccupied hf
  have himageAt := himage.comp (fst enc encUnary)
  have hidx := idxOfWithInput himageAt (snd enc encUnary)
  have hmiss := unary_le' ((length_list encUnary).comp himageAt) hidx
  have htargets := filterWithInput (test := fun x i =>
    !(((List.range (count x)).filter (occupied x)).map (source x)).contains i)
    hrange (hmiss.of_enc_eq fun ⟨x, i⟩ => by
      simp only [Function.comp_apply, ← Nat.not_lt, List.idxOf_lt_length_iff]
      generalize ((List.range (count x)).filter (occupied x)).map (source x) = image
      by_cases hi : i ∈ image <;> simp [hi])
  have hrank := idxOfWithInput hunused ha
  have htarget := listGetDWithInput htargets hrank 0
  have hselected := ComputableInPolyTime.ite
    (unary_lt' hrank ((length_list encUnary).comp htargets)) htarget hn
  have hout := (id'.prod ha)
  have h := ComputableInPolyTime.ite (hp.comp hout) (hf.comp hout) hselected
  exact h.of_enc_eq fun x => by
    simp only [CnfAlloc.canonicalInjExtension, Function.comp_apply, decide_eq_true_eq,
      List.getD_eq_getElem?_getD]
    congr 1
    split
    · rfl
    · generalize (List.range (count x)).filter (fun i =>
        !(((List.range (count x)).filter (occupied x)).map (source x)).contains i) = targets
      generalize ((List.range (count x)).filter (fun i => !occupied x i)).idxOf (address x) = rank
      by_cases hk : rank < targets.length
      · simp [hk]
      · simp [hk]

end PCP.HarshaSudan
