import UniqueGames.DKKMS.GameEncoding
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

namespace UniqueGames.DKKMS

open Turing.MultiTapeTM

/-- A polynomial-time bit-string map preserving both sides of an encoded gap problem. -/
def EncodedGapReducesPoly {S T : Type*} (ES : InstanceEncoding S) (ET : InstanceEncoding T)
    (srcYes srcNo : S → Prop) (tgtYes tgtNo : T → Prop) : Prop :=
  ∃ f : List Bool → List Bool, ComputableInPolyTime f encBits encBits ∧
    (∀ s, srcYes s → ∃ t, f (ES.encode s) = ET.encode t ∧ tgtYes t) ∧
    (∀ s, srcNo s → ∃ t, f (ES.encode s) = ET.encode t ∧ tgtNo t)

namespace EncodedGapReducesPoly

variable {S T : Type*}

theorem trans {U : Type*} {ES : InstanceEncoding S} {ET : InstanceEncoding T}
    {EU : InstanceEncoding U} {sy sn : S → Prop} {ty tn : T → Prop} {uy un : U → Prop}
    (hst : EncodedGapReducesPoly ES ET sy sn ty tn)
    (htu : EncodedGapReducesPoly ET EU ty tn uy un) :
    EncodedGapReducesPoly ES EU sy sn uy un := by
  obtain ⟨f, hf, hfy, hfn⟩ := hst
  obtain ⟨g, hg, hgy, hgn⟩ := htu
  refine ⟨g ∘ f, hg.comp hf, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, hy⟩ := hfy s hs
    obtain ⟨u, hu, huy⟩ := hgy t hy
    exact ⟨u, (congrArg g ht).trans hu, huy⟩
  · intro s hs
    obtain ⟨t, ht, hn⟩ := hfn s hs
    obtain ⟨u, hu, hun⟩ := hgn t hn
    exact ⟨u, (congrArg g ht).trans hu, hun⟩

/-- Forget the computational bound by decoding the mapped strings. -/
theorem gapReduces [Nonempty T] {ES : InstanceEncoding S} {ET : InstanceEncoding T}
    {sy sn : S → Prop} {ty tn : T → Prop} (h : EncodedGapReducesPoly ES ET sy sn ty tn) :
    GapReduces sy sn ty tn := by
  classical
  obtain ⟨f, _, hfy, hfn⟩ := h
  refine ⟨fun s => (ET.decode? (f (ES.encode s))).getD (Classical.arbitrary T), ?_, ?_⟩
  · intro s hs
    obtain ⟨t, hft, ht⟩ := hfy s hs
    simpa [hft, ET.decode?_encode] using ht
  · intro s hs
    obtain ⟨t, hft, ht⟩ := hfn s hs
    simpa [hft, ET.decode?_encode] using ht

end EncodedGapReducesPoly

open Classical in
/-- **`GapReduces` is witnessed by a constant-style map.**  If the source's YES and NO sides are
disjoint and the target has at least one YES instance `tp` and at least one NO instance `tm`, then
`GapReduces` holds, by the map sending YES instances to `tp` and everything else to `tm`.

This applies to `UniqueGamesConjecture`, `DTo1Conjecture`, `MainResultStatementAt` and the
sliding-scale conjectures of `PCP.SlidingScale`. -/
theorem gapReduces_of_degenerate {S T : Type*} {srcYes srcNo : S → Prop}
    {tgtYes tgtNo : T → Prop} (hdisj : ∀ s, srcYes s → ¬ srcNo s) {tp tm : T}
    (hp : tgtYes tp) (hm : tgtNo tm) : GapReduces srcYes srcNo tgtYes tgtNo := by
  refine ⟨fun s => if srcYes s then tp else tm, fun s hs => ?_, fun s hs => ?_⟩
  · simpa [hs] using hp
  · have hns : ¬ srcYes s := fun h => hdisj s h hs
    simpa [hns] using hm

/-- The language of the YES side of a promise problem, under an encoding: the encodings of YES
instances (strings that are not encodings at all are excluded, since the decoder fails on
them). -/
def yesLanguage {S : Type*} (E : InstanceEncoding S) (srcYes : S → Prop) :
    Set (List Bool) :=
  {x | ∃ s, E.decode? x = some s ∧ srcYes s}

theorem mem_yesLanguage_encode {S : Type*} (E : InstanceEncoding S) (srcYes : S → Prop)
    (s : S) : E.encode s ∈ yesLanguage E srcYes ↔ srcYes s := by
  constructor
  · rintro ⟨s', hs', hy⟩
    rw [E.decode?_encode] at hs'
    obtain rfl : s = s' := Option.some_inj.1 hs'
    exact hy
  · exact fun hy => ⟨s, E.decode?_encode s, hy⟩

open Classical in
/-- The constant-style reduction map on bit strings: output the fixed string `yp` on encodings of
YES instances and the fixed string `ym` on everything else.  This is `gapReduces_of_degenerate`'s
witness, read through an encoding. -/
noncomputable def constStyleMap {S : Type*} (E : InstanceEncoding S) (srcYes : S → Prop)
    (yp ym : List Bool) : List Bool → List Bool :=
  fun x => if x ∈ yesLanguage E srcYes then yp else ym

/-- Distinct constant outputs allow the source YES language to be decided in polynomial time. -/
theorem yesLanguage_mem_P_of_constStyle_computableInPolyTime {S : Type*}
    {E : InstanceEncoding S} {srcYes : S → Prop} {yp ym : List Bool} (hne : yp ≠ ym)
    (h : ComputableInPolyTime (constStyleMap E srcYes yp ym) encBits encBits) :
    yesLanguage E srcYes ∈ Cslib.Complexity.P encBits := by
  classical
  refine ⟨_, h.beq (ComputableInPolyTime.const yp), ?_⟩
  intro x
  by_cases hx : x ∈ yesLanguage E srcYes
  · simp [constStyleMap, hx]
  · simp [constStyleMap, hx, Ne.symm hne]

end UniqueGames.DKKMS
