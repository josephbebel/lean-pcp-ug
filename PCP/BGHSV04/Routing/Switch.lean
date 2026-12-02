import PCP.BGHSV04.Routing.EdgePath

/-!
# Switch settings from an edge-disjoint route family (§6.1)

Let `E p s` be the `s`-th edge of the walk of packet `p` in the wrapped de Bruijn graph; the
switch at a vertex of layer `i > 0` is read off from the step-`(i - 1)` edges entering it. If the
walks are connected and the edge table `(p, s) ↦ E p s` is injective, then every vertex in a
nonzero layer has a Boolean switch table
(`wrappedRouteSwitch`) sending each used incoming edge to the outgoing edge of the same packet
(`wrappedRouteSwitch_route_transition`), and this table is a permutation of `Bool`
(`wrappedRouteSwitch_bijective`). Unused incoming labels are filled in by the unique extension of
the used partial map to a permutation. The existence of such route families is proved in the other
`PCP.BGHSV04.Routing` modules and is not used here.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The step `i - 1` preceding a nonzero step `i`. -/
def wrappedRoutePredecessorStep {l : ℕ} (i : Fin l) (hi : 0 < i.1) : Fin l :=
  ⟨i.1 - 1, by omega⟩

lemma wrappedRoutePredecessorStep_succ {l : ℕ} (i : Fin l) (hi : 0 < i.1) :
    (wrappedRoutePredecessorStep i hi).1 + 1 = i.1 := by
  have hi' : 1 ≤ i.1 := by omega
  simp [wrappedRoutePredecessorStep, Nat.sub_add_cancel hi']

/-- Complete a partial Boolean branch map to a total Boolean map. -/
def extendPartialBool (f : Bool → Option Bool) (b : Bool) : Bool :=
  match f b, f (!b) with
  | some c, _ => c
  | none, some c => !c
  | none, none => b

lemma extendPartialBool_injective {f : Bool → Option Bool}
    (huniq : ∀ {b₁ b₂ c}, f b₁ = some c → f b₂ = some c → b₁ = b₂) :
    Function.Injective (extendPartialBool f) := by
  have hcross :
      extendPartialBool f false ≠ extendPartialBool f true := by
    intro heq
    cases h0 : f false with
    | none =>
        cases h1 : f true with
        | none => simp [extendPartialBool, h0, h1] at heq
        | some c =>
            cases c <;> simp [extendPartialBool, h0, h1] at heq
    | some c0 =>
        cases h1 : f true with
        | none =>
            cases c0 <;> simp [extendPartialBool, h0, h1] at heq
        | some c1 =>
            have hcne : c0 ≠ c1 := by
              intro hEq
              have htrue : f true = some c0 := by simpa [hEq] using h1
              have hb := huniq h0 htrue
              cases hb
            apply hcne
            simpa [extendPartialBool, h0, h1] using heq
  intro b₁ b₂ h
  cases b₁ with
  | false =>
      cases b₂ with
      | false => rfl
      | true => exact (hcross h).elim
  | true =>
      cases b₂ with
      | false => exact (hcross h.symm).elim
      | true => rfl

section Route

variable {P : Type*} {N l : ℕ}

/-- The packet whose step-`(i - 1)` edge is the incoming edge labelled `b` of vertex `v` in layer
`i > 0`, if there is one (a choice among such packets; by edge-disjointness there is at most
one). -/
def wrappedRoutePacketAt (hN : 0 < N) (hl : 0 < l)
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (i : Fin l) (v : Fin N → ZMod 2) (b : Bool) (hi : 0 < i.1) : Option P :=
  by
    classical
    exact if h : ∃ p, E p (wrappedRoutePredecessorStep i hi) =
        wrappedDeBruijnIncomingEdge hN hl i v b then
      some (Classical.choose h)
    else none

lemma wrappedRoutePacketAt_spec (hN : 0 < N) (hl : 0 < l)
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (i : Fin l) (v : Fin N → ZMod 2) (b : Bool) (hi : 0 < i.1)
    {p : P} (hp : wrappedRoutePacketAt hN hl E i v b hi = some p) :
    E p (wrappedRoutePredecessorStep i hi) =
      wrappedDeBruijnIncomingEdge hN hl i v b := by
  classical
  by_cases h : ∃ q, E q (wrappedRoutePredecessorStep i hi) =
      wrappedDeBruijnIncomingEdge hN hl i v b
  · have hp' : some (Classical.choose h) = some p := by
      simpa [wrappedRoutePacketAt, h] using hp
    have hc : Classical.choose h = p := Option.some.inj hp'
    rw [← hc]
    exact Classical.choose_spec h
  · simp [wrappedRoutePacketAt, h] at hp

/-- The outgoing label used at vertex `v` of layer `i > 0` by the packet entering along the incoming
edge labelled `b`, if such a packet exists. -/
def wrappedRoutePartialBranch (hN : 0 < N) (hl : 0 < l)
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (i : Fin l) (v : Fin N → ZMod 2) (b : Bool) (hi : 0 < i.1) : Option Bool :=
  match wrappedRoutePacketAt hN hl E i v b hi with
  | none => none
  | some p => some (E p i).2

lemma wrappedRoutePartialBranch_spec (hN : 0 < N) (hl : 0 < l)
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (i : Fin l) (v : Fin N → ZMod 2) (b : Bool) (hi : 0 < i.1)
    {c : Bool} (hc : wrappedRoutePartialBranch hN hl E i v b hi = some c) :
    ∃ p, E p (wrappedRoutePredecessorStep i hi) =
      wrappedDeBruijnIncomingEdge hN hl i v b ∧ (E p i).2 = c := by
  classical
  cases hpacket : wrappedRoutePacketAt hN hl E i v b hi with
  | none =>
      simp [wrappedRoutePartialBranch, hpacket] at hc
  | some p =>
      refine ⟨p, wrappedRoutePacketAt_spec hN hl E i v b hi hpacket, ?_⟩
      have hsome : some (E p i).2 = some c := by
        simpa [wrappedRoutePartialBranch, hpacket] using hc
      exact Option.some.inj hsome

lemma wrappedRoutePartialBranch_unique
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (hdisj : Function.Injective (fun z : P × Fin l => E z.1 z.2))
    (hN : 0 < N) (hl : 0 < l)
    (hstep : ∀ (p : P) (s : Fin l) (hs : s.1 + 1 < l),
      wrappedDeBruijnEdgeTarget hN hl (E p s) =
        (E p ⟨s.1 + 1, hs⟩).1)
    (i : Fin l) (v : Fin N → ZMod 2) (hi : 0 < i.1) :
    ∀ {b₁ b₂ c},
      wrappedRoutePartialBranch hN hl E i v b₁ hi = some c →
      wrappedRoutePartialBranch hN hl E i v b₂ hi = some c →
      b₁ = b₂ := by
  intro b₁ b₂ c h₁ h₂
  rcases wrappedRoutePartialBranch_spec hN hl E i v b₁ hi h₁ with
    ⟨p₁, hp₁, hc₁⟩
  rcases wrappedRoutePartialBranch_spec hN hl E i v b₂ hi h₂ with
    ⟨p₂, hp₂, hc₂⟩
  have hpred_lt : (wrappedRoutePredecessorStep i hi).1 + 1 < l := by
    rw [wrappedRoutePredecessorStep_succ i hi]
    exact i.isLt
  have htarget₁ := hstep p₁ (wrappedRoutePredecessorStep i hi) hpred_lt
  have htarget₂ := hstep p₂ (wrappedRoutePredecessorStep i hi) hpred_lt
  have htarget₁' : (i, v) = (E p₁ i).1 := by
    simpa [hp₁, wrappedRoutePredecessorStep_succ i hi,
      wrappedDeBruijnIncomingEdge_target hN hl i v b₁] using htarget₁
  have htarget₂' : (i, v) = (E p₂ i).1 := by
    simpa [hp₂, wrappedRoutePredecessorStep_succ i hi,
      wrappedDeBruijnIncomingEdge_target hN hl i v b₂] using htarget₂
  have hedge : E p₁ i = E p₂ i := by
    apply Prod.ext
    · exact htarget₁'.symm.trans htarget₂'
    · exact hc₁.trans hc₂.symm
  have hpair : (p₁, i) = (p₂, i) := by
    apply hdisj
    exact hedge
  have hpacket : p₁ = p₂ := congrArg Prod.fst hpair
  subst p₂
  have hincoming : wrappedDeBruijnIncomingEdge hN hl i v b₁ =
      wrappedDeBruijnIncomingEdge hN hl i v b₂ := hp₁.symm.trans hp₂
  exact congrArg Prod.snd hincoming

lemma wrappedRoutePacketAt_ne_none_of_route (hN : 0 < N) (hl : 0 < l)
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (i : Fin l) (v : Fin N → ZMod 2) (b : Bool) (hi : 0 < i.1)
    {p : P} (hp : E p (wrappedRoutePredecessorStep i hi) =
      wrappedDeBruijnIncomingEdge hN hl i v b) :
    wrappedRoutePacketAt hN hl E i v b hi ≠ none := by
  classical
  unfold wrappedRoutePacketAt
  classical
  split_ifs with h
  · simp
  · exact (h ⟨p, hp⟩).elim

lemma wrappedRoutePartialBranch_ne_none_of_route (hN : 0 < N) (hl : 0 < l)
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (i : Fin l) (v : Fin N → ZMod 2) (b : Bool) (hi : 0 < i.1)
    {p : P} (hp : E p (wrappedRoutePredecessorStep i hi) =
      wrappedDeBruijnIncomingEdge hN hl i v b) :
    wrappedRoutePartialBranch hN hl E i v b hi ≠ none := by
  classical
  intro hnone
  cases hpacket : wrappedRoutePacketAt hN hl E i v b hi with
  | none => exact wrappedRoutePacketAt_ne_none_of_route hN hl E i v b hi hp hpacket
  | some q => simp [wrappedRoutePartialBranch, hpacket] at hnone

lemma wrappedRoutePartialBranch_eq_some_of_route
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (hdisj : Function.Injective (fun z : P × Fin l => E z.1 z.2))
    (hN : 0 < N) (hl : 0 < l)
    (i : Fin l) (v : Fin N → ZMod 2) (b : Bool) (hi : 0 < i.1)
    {p : P} (hp : E p (wrappedRoutePredecessorStep i hi) =
      wrappedDeBruijnIncomingEdge hN hl i v b) :
    wrappedRoutePartialBranch hN hl E i v b hi = some (E p i).2 := by
  classical
  have hne := wrappedRoutePartialBranch_ne_none_of_route hN hl E i v b hi hp
  cases hpartial : wrappedRoutePartialBranch hN hl E i v b hi with
  | none => exact (hne hpartial).elim
  | some c =>
      rcases wrappedRoutePartialBranch_spec hN hl E i v b hi hpartial with
        ⟨q, hq, hc⟩
      have hpred : E q (wrappedRoutePredecessorStep i hi) =
          E p (wrappedRoutePredecessorStep i hi) := hq.trans hp.symm
      have hpair : (q, wrappedRoutePredecessorStep i hi) =
          (p, wrappedRoutePredecessorStep i hi) := by
        apply hdisj
        simpa using hpred
      have hqp : q = p := congrArg Prod.fst hpair
      subst q
      exact congrArg some hc.symm

/-- The switch table at vertex `v` of layer `i` induced by a route family: at a nonzero layer, the
partial map `wrappedRoutePartialBranch` completed by `extendPartialBool`; at layer zero, the
identity. -/
def wrappedRouteSwitch (hN : 0 < N) (hl : 0 < l)
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (i : Fin l) (v : Fin N → ZMod 2) (b : Bool) : Bool :=
  if hi : 0 < i.1 then
    extendPartialBool
      (fun b => wrappedRoutePartialBranch hN hl E i v b hi) b
  else b

lemma wrappedRouteSwitch_injective
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (hdisj : Function.Injective (fun z : P × Fin l => E z.1 z.2))
    (hN : 0 < N) (hl : 0 < l)
    (hstep : ∀ (p : P) (s : Fin l) (hs : s.1 + 1 < l),
      wrappedDeBruijnEdgeTarget hN hl (E p s) =
        (E p ⟨s.1 + 1, hs⟩).1)
    (i : Fin l) (v : Fin N → ZMod 2) :
    Function.Injective (wrappedRouteSwitch hN hl E i v) := by
  classical
  by_cases hi : 0 < i.1
  · intro b₁ b₂ h
    apply extendPartialBool_injective
      (fun {b₁ b₂ c} h₁ h₂ =>
        wrappedRoutePartialBranch_unique E hdisj hN hl hstep i v hi h₁ h₂)
    simpa [wrappedRouteSwitch, hi] using h
  · intro b₁ b₂ h
    simpa [wrappedRouteSwitch, hi] using h

/-- For a connected, edge-disjoint route family, every switch table `wrappedRouteSwitch` is a
permutation of `Bool`. Injectivity comes from edge-disjointness; on the finite type `Bool` it
gives surjectivity. -/
theorem wrappedRouteSwitch_bijective
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (hdisj : Function.Injective (fun z : P × Fin l => E z.1 z.2))
    (hN : 0 < N) (hl : 0 < l)
    (hstep : ∀ (p : P) (s : Fin l) (hs : s.1 + 1 < l),
      wrappedDeBruijnEdgeTarget hN hl (E p s) =
        (E p ⟨s.1 + 1, hs⟩).1)
    (i : Fin l) (v : Fin N → ZMod 2) :
    Function.Bijective (wrappedRouteSwitch hN hl E i v) := by
  have hinj := wrappedRouteSwitch_injective E hdisj hN hl hstep i v
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

/-- If the walk of packet `p` enters vertex `v` of layer `i > 0` along the incoming edge labelled
`b`, then its next edge leaves `(i, v)` and the switch table at `(i, v)` sends `b` to that edge's
label. -/
lemma wrappedRouteSwitch_route_transition
    (E : P → Fin l → WrappedDeBruijnEdge N l)
    (hdisj : Function.Injective (fun z : P × Fin l => E z.1 z.2))
    (hN : 0 < N) (hl : 0 < l)
    (hstep : ∀ (p : P) (s : Fin l) (hs : s.1 + 1 < l),
        wrappedDeBruijnEdgeTarget hN hl (E p s) =
        (E p ⟨s.1 + 1, hs⟩).1)
    (i : Fin l) (hi : 0 < i.1) (v : Fin N → ZMod 2) (b : Bool) (p : P)
    (hp : E p (wrappedRoutePredecessorStep i hi) =
      wrappedDeBruijnIncomingEdge hN hl i v b) :
    (E p i).1 = (i, v) ∧
      wrappedRouteSwitch hN hl E i v b = (E p i).2 := by
  have hsucc : (wrappedRoutePredecessorStep i hi).1 + 1 = i.1 :=
    wrappedRoutePredecessorStep_succ i hi
  have hpred_lt : (wrappedRoutePredecessorStep i hi).1 + 1 < l := by
    rw [wrappedRoutePredecessorStep_succ i hi]
    exact i.isLt
  have hstep' := hstep p (wrappedRoutePredecessorStep i hi) hpred_lt
  have htarget : wrappedDeBruijnEdgeTarget hN hl
      (E p (wrappedRoutePredecessorStep i hi)) = (E p i).1 := by
    simpa [hsucc] using hstep'
  rw [hp, wrappedDeBruijnIncomingEdge_target hN hl i v b] at htarget
  constructor
  · exact (htarget).symm
  · rw [wrappedRouteSwitch, dite_eq_left hi]
    simp [extendPartialBool,
      wrappedRoutePartialBranch_eq_some_of_route E hdisj hN hl i v b hi hp]

end Route

end

end
end PCP.BGHSV04
