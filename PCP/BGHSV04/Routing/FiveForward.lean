import PCP.BGHSV04.Routing.Butterfly.Channel

namespace PCP.BGHSV04
section

/-!
# Five-stage two-slot routing: Beneš, channel connector, Beneš

A two-slot packet `z = (x, j)` (a word `x : Fin n → Bool` and a slot `j : Fin 2`) is routed in
`n + 2n + 2n = 5n` stages: the first half of a two-stage Beneš route, then one of the two
`2n`-stage channel families of `PCP.BGHSV04.Routing.Butterfly.Channel` (selected by the route bit
at stage `n`), then a second full Beneš route. The channel connector has two outgoing packets at
every word, so the output of the first two segments is a permutation of the two-slot packets
(`channelConnectorOutputEquiv`), and any demand with fibers of size at most `2` can be
reindexed through it and fed to the second Beneš network (`exists_postBenes_twoSlotRoute`).
The main result `exists_fiveStageCarrier_twoSlot` gives, for every such demand, an edge-injective
five-stage carrier that delivers each packet to its demanded word.

The stages here are those of the Boolean networks; at stage `n` the two-stage Beneš network
toggles coordinate `n - 1`, not the coordinate `n % n` of the forward wrapped graph
(`benesTwoStageCoordinate_at_middle_ne_forward_cycle`), so this carrier is not by itself a
forward path in the wrapped graph.
-/

noncomputable section

/-- The family bit of packet `z` for the channel connector: the Beneš route bit at stage `n`. -/
def channelConnectorFamily {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) : Bool :=
  route z ⟨n, by omega⟩

/-- The word reached by packet `z` after the first `n` stages of the Beneš route `route`. -/
def channelConnectorMidpoint {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) : Fin n → Bool :=
  benesTwoStagePrefix hN route z ⟨n, by omega⟩

/-- The word at which packet `z` leaves the channel connector: the endpoint of the complement
channel (family `true`) or the bit reversal (family `false`) of the midpoint word. -/
def channelConnectorEndpoint {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) : Fin n → Bool :=
  if channelConnectorFamily hN route z then
    channelComplementEndpoint hN (channelConnectorMidpoint hN route z)
  else
    bitReverseWord (channelConnectorMidpoint hN route z)

/-- The two-slot packet leaving the channel connector: the endpoint word, with the family bit as
its slot. -/
def channelConnectorOutput {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) : (Fin n → Bool) × Fin 2 :=
  (channelConnectorEndpoint hN route z,
    boolToFinTwo (channelConnectorFamily hN route z))

/-- If the Beneš route `route` is edge-injective, distinct packets leave the channel connector as
distinct two-slot packets. -/
lemma channelConnectorOutput_injective {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2)) :
    Function.Injective (channelConnectorOutput hN route) := by
  intro z w hout
  have hslot : boolToFinTwo (channelConnectorFamily hN route z) =
      boolToFinTwo (channelConnectorFamily hN route w) :=
    congrArg Prod.snd hout
  have hfamily : channelConnectorFamily hN route z =
      channelConnectorFamily hN route w := by
    cases hz : channelConnectorFamily hN route z <;>
      cases hw : channelConnectorFamily hN route w <;>
        simp [hz, hw, boolToFinTwo] at hslot ⊢
  have hend : channelConnectorEndpoint hN route z =
      channelConnectorEndpoint hN route w := congrArg Prod.fst hout
  have hmid : channelConnectorMidpoint hN route z =
      channelConnectorMidpoint hN route w := by
    by_cases hfamily' : channelConnectorFamily hN route z
    · have hfamily_w : channelConnectorFamily hN route w := by
        exact hfamily ▸ hfamily'
      rw [show channelConnectorEndpoint hN route z =
          channelComplementEndpoint hN (channelConnectorMidpoint hN route z) by
            simp [channelConnectorEndpoint, hfamily']] at hend
      rw [show channelConnectorEndpoint hN route w =
          channelComplementEndpoint hN (channelConnectorMidpoint hN route w) by
            simp [channelConnectorEndpoint, hfamily_w]] at hend
      exact channelComplementEndpoint_injective hN hend
    · have hfamily_w : ¬ channelConnectorFamily hN route w := by
        intro hw
        apply hfamily'
        exact hfamily.symm ▸ hw
      rw [show channelConnectorEndpoint hN route z =
          bitReverseWord (channelConnectorMidpoint hN route z) by
            simp [channelConnectorEndpoint, hfamily']] at hend
      rw [show channelConnectorEndpoint hN route w =
          bitReverseWord (channelConnectorMidpoint hN route w) by
            simp [channelConnectorEndpoint, hfamily_w]] at hend
      have hbr := congrArg (bitReverseWord) hend
      simpa only [bitReverseWord_involutive] using hbr
  have hstage :
      benesTwoRouteEdge hN route z ⟨n, by omega⟩ =
        benesTwoRouteEdge hN route w ⟨n, by omega⟩ := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hmid
    · exact hfamily
  have hpack : z = w := by
    have hpack' := hroute (show
        (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
          benesTwoRouteEdge hN route u.1 u.2)
          (z, ⟨n, by omega⟩) =
        (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
          benesTwoRouteEdge hN route u.1 u.2)
          (w, ⟨n, by omega⟩) from hstage)
    exact congrArg Prod.fst hpack'
  exact hpack

/-- The connector output map, as a permutation of the two-slot packets (it is injective on a
finite type). -/
noncomputable def channelConnectorOutputEquiv {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2)) :
    ((Fin n → Bool) × Fin 2) ≃ ((Fin n → Bool) × Fin 2) :=
  let hbij : Function.Bijective (channelConnectorOutput hN route) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨channelConnectorOutput_injective hN route hroute, rfl⟩
  Equiv.ofBijective (channelConnectorOutput hN route) hbij

/-- The demand `d` reindexed through the connector: the demanded word of the packet that leaves
the connector as `u`. -/
def channelPostDemand {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2))
    (d : (Fin n → Bool) → Fin 2 → (Fin n → Bool))
    (u : (Fin n → Bool) × Fin 2) : Fin n → Bool :=
  let z := (channelConnectorOutputEquiv hN route hroute).symm u
  d z.1 z.2

lemma channelPostDemand_fiber_card_le_two {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2))
    (d : (Fin n → Bool) → Fin 2 → (Fin n → Bool))
    (hbound : ∀ y, (Finset.univ.filter (fun z : (Fin n → Bool) × Fin 2 =>
      d z.1 z.2 = y)).card ≤ 2) (y : Fin n → Bool) :
    (Finset.univ.filter (fun u : (Fin n → Bool) × Fin 2 =>
      channelPostDemand hN route hroute d u = y)).card ≤ 2 := by
  let e := channelConnectorOutputEquiv hN route hroute
  let S : Finset ((Fin n → Bool) × Fin 2) := Finset.univ.filter (fun u =>
    channelPostDemand hN route hroute d u = y)
  let T : Finset ((Fin n → Bool) × Fin 2) := Finset.univ.filter (fun z =>
    d z.1 z.2 = y)
  have heq : S.card = T.card := by
    apply Finset.card_bij (s := S) (t := T)
      (fun u _ => e.symm u)
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hu' := (Finset.mem_filter.mp hu).2
        simpa [channelPostDemand, e] using hu'
      ⟩
    · intro u₁ hu₁ u₂ hu₂ he
      exact e.injective (by simpa using congrArg e he)
    · intro z hz
      refine ⟨e z, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change d (e.symm (e z)).1 (e.symm (e z)).2 = y
        simpa [e] using (Finset.mem_filter.mp hz).2
      · simp
  change S.card ≤ 2
  rw [heq]
  exact hbound y

/-- For an edge-injective Beneš route `route` and a demand `d` whose fibers have at most two
elements, there is an edge-injective second Beneš route that carries each connector output of
packet `z` to `d z.1 z.2`. -/
theorem exists_postBenes_twoSlotRoute {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2))
    (d : (Fin n → Bool) → Fin 2 → (Fin n → Bool))
    (hbound : ∀ y, (Finset.univ.filter (fun z : (Fin n → Bool) × Fin 2 =>
      d z.1 z.2 = y)).card ≤ 2) :
    ∃ postRoute : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool),
      (∀ z, benesTwoStageWalk hN (2 * n) (by omega)
        (postRoute (channelConnectorOutput hN route z))
        (channelConnectorOutput hN route z).1 = d z.1 z.2) ∧
      Function.Injective (fun u :
          ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
        benesTwoRouteEdge hN postRoute u.1 u.2) := by
  let e := channelConnectorOutputEquiv hN route hroute
  let postDemand : (Fin n → Bool) → Fin 2 → (Fin n → Bool) :=
    fun x j => channelPostDemand hN route hroute d (x, j)
  have hbound' : ∀ y, (Finset.univ.filter (fun u : (Fin n → Bool) × Fin 2 =>
      postDemand u.1 u.2 = y)).card ≤ 2 := by
    intro y
    exact channelPostDemand_fiber_card_le_two hN route hroute d hbound y
  obtain ⟨postRoute, hpost, hpostInj⟩ :=
    exists_benes_twoPacketEdgeDisjointRouteTable hN postDemand hbound'
  refine ⟨postRoute, ?_, hpostInj⟩
  intro z
  have hz := hpost (e z)
  change benesTwoStageWalk hN (2 * n) (by omega)
      (postRoute (e z)) (e z).1 =
    d (e.symm (e z)).1 (e.symm (e z)).2 at hz
  rw [e.symm_apply_apply z] at hz
  exact hz

/-- The edge used by packet `z` at stage `s` of the five-stage carrier: stages `s < n` follow the
first half of `route`, stages `n ≤ s < 3n` follow the channel connector, and stages `3n ≤ s`
follow `postRoute` from the connector output. -/
noncomputable def channelFiveStageCarrier {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (postRoute : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (5 * n)) :
    ((Fin (5 * n) × (Fin n → Bool)) × Bool) :=
  if hs : s.1 < n then
    ((s, benesTwoStagePrefix hN route z ⟨s.1, by omega⟩),
      route z ⟨s.1, by omega⟩)
  else if hs' : s.1 < 3 * n then
    let t : Fin (2 * n) := ⟨s.1 - n, by omega⟩
    let e := channelBenesMiddleEdge hN route z t
    ((s, e.1.2), e.2)
  else
    let t : Fin (2 * n) := ⟨s.1 - 3 * n, by omega⟩
    let e := benesTwoRouteEdge hN postRoute
      (channelConnectorOutput hN route z) t
    ((s, e.1.2), e.2)

lemma channelTwoFamilyEdge_stage {n : ℕ} (hN : 0 < n)
    (family : Bool) (x : Fin n → Bool) (s : Fin (2 * n)) :
    (channelTwoFamilyEdge hN (family, x, s)).1.1 = s := by
  cases family <;>
    simp [channelTwoFamilyEdge, foldBitReverseRouteEdge, channelComplementEdge]

lemma channelFiveStageCarrier_stage {n : ℕ} (hN : 0 < n)
    (route postRoute : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (5 * n)) :
    (channelFiveStageCarrier hN route postRoute z s).1.1 = s := by
  by_cases hs : s.1 < n
  · simp [channelFiveStageCarrier, hs]
  · by_cases hs3 : s.1 < 3 * n
    · simp [channelFiveStageCarrier, hs, hs3]
    · simp [channelFiveStageCarrier, hs, hs3]

/-- If both Beneš routes are edge-injective, the five-stage carrier uses distinct edges for
distinct (packet, stage) pairs. -/
lemma channelFiveStageCarrier_injective {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2))
    (postRoute : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hpost : Function.Injective (fun u :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN postRoute u.1 u.2)) :
    Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (5 * n) =>
      channelFiveStageCarrier hN route postRoute z.1 z.2) := by
  rintro ⟨z, s⟩ ⟨w, t⟩ hedge
  have hstage : s = t := by
    calc
        s = (channelFiveStageCarrier hN route postRoute z s).1.1 :=
        (channelFiveStageCarrier_stage hN route postRoute z s).symm
      _ = (channelFiveStageCarrier hN route postRoute w t).1.1 :=
        congrArg (fun e : ((Fin (5 * n) × (Fin n → Bool)) × Bool) => e.1.1) hedge
      _ = t := channelFiveStageCarrier_stage hN route postRoute w t
  subst t
  by_cases hs : s.1 < n
  · have hraw : benesTwoRouteEdge hN route z ⟨s.1, by omega⟩ =
        benesTwoRouteEdge hN route w ⟨s.1, by omega⟩ := by
      apply Prod.ext
      · apply Prod.ext
        · rfl
        · simpa [channelFiveStageCarrier, benesTwoRouteEdge, hs] using congrArg
            (fun e : ((Fin (5 * n) × (Fin n → Bool)) × Bool) => e.1.2) hedge
      · simpa [channelFiveStageCarrier, benesTwoRouteEdge, hs] using congrArg
          (fun e : ((Fin (5 * n) × (Fin n → Bool)) × Bool) => e.2) hedge
    have hzw : z = w := by
      exact congrArg Prod.fst (hroute (show
        (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
          benesTwoRouteEdge hN route u.1 u.2)
          (z, ⟨s.1, by omega⟩) =
        (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
          benesTwoRouteEdge hN route u.1 u.2)
          (w, ⟨s.1, by omega⟩) from hraw))
    exact Prod.ext hzw rfl
  · have hs3 : s.1 < 3 * n ∨ 3 * n ≤ s.1 := by omega
    rcases hs3 with hs3 | hs3
    · have hmiddle : channelBenesMiddleEdge hN route z
          ⟨s.1 - n, by omega⟩ =
          channelBenesMiddleEdge hN route w ⟨s.1 - n, by omega⟩ := by
        apply Prod.ext
        · apply Prod.ext
          · calc
              (channelBenesMiddleEdge hN route z ⟨s.1 - n, by omega⟩).1.1 =
                  ⟨s.1 - n, by omega⟩ := by
                simpa [channelBenesMiddleEdge] using
                  channelTwoFamilyEdge_stage hN
                    (route z ⟨n, by omega⟩)
                    (benesTwoStagePrefix hN route z ⟨n, by omega⟩)
                    ⟨s.1 - n, by omega⟩
              _ = (channelBenesMiddleEdge hN route w
                  ⟨s.1 - n, by omega⟩).1.1 := by
                symm
                simpa [channelBenesMiddleEdge] using
                  channelTwoFamilyEdge_stage hN
                    (route w ⟨n, by omega⟩)
                    (benesTwoStagePrefix hN route w ⟨n, by omega⟩)
                    ⟨s.1 - n, by omega⟩
          · simpa [channelFiveStageCarrier, benesTwoRouteEdge, hs, hs3] using congrArg
              (fun e : ((Fin (5 * n) × (Fin n → Bool)) × Bool) => e.1.2) hedge
        · simpa [channelFiveStageCarrier, benesTwoRouteEdge, hs, hs3] using congrArg
            (fun e : ((Fin (5 * n) × (Fin n → Bool)) × Bool) => e.2) hedge
      have hpack : (z, (⟨s.1 - n, by omega⟩ : Fin (2 * n))) =
          (w, (⟨s.1 - n, by omega⟩ : Fin (2 * n))) := by
        apply channelBenesMiddleEdge_injective hN route hroute
        exact hmiddle
      have hzw : z = w := congrArg (fun p :
          ((Fin n → Bool) × Fin 2) × Fin (2 * n) => p.1) hpack
      exact Prod.ext hzw rfl
    · have hpostEdge : benesTwoRouteEdge hN postRoute
          (channelConnectorOutput hN route z) ⟨s.1 - 3 * n, by omega⟩ =
          benesTwoRouteEdge hN postRoute
            (channelConnectorOutput hN route w) ⟨s.1 - 3 * n, by omega⟩ := by
        have hs3' : ¬ s.1 < 3 * n := by omega
        apply Prod.ext
        · apply Prod.ext
          · apply Fin.ext
            simp [benesTwoRouteEdge]
          · simpa [channelFiveStageCarrier, benesTwoRouteEdge, hs, hs3, hs3'] using congrArg
              (fun e : ((Fin (5 * n) × (Fin n → Bool)) × Bool) => e.1.2) hedge
        · simpa [channelFiveStageCarrier, benesTwoRouteEdge, hs, hs3, hs3'] using congrArg
            (fun e : ((Fin (5 * n) × (Fin n → Bool)) × Bool) => e.2) hedge
      have houtput : channelConnectorOutput hN route z =
          channelConnectorOutput hN route w := by
        have hpack := hpost (show
          (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
            benesTwoRouteEdge hN postRoute u.1 u.2)
            ((channelConnectorOutput hN route z),
              ⟨s.1 - 3 * n, by omega⟩) =
          (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
            benesTwoRouteEdge hN postRoute u.1 u.2)
            ((channelConnectorOutput hN route w),
              ⟨s.1 - 3 * n, by omega⟩) from hpostEdge)
        exact congrArg Prod.fst hpack
      have hzw : z = w :=
        channelConnectorOutput_injective hN route hroute houtput
      exact Prod.ext hzw rfl

lemma benesTwoStageCoordinate_at_middle {n : ℕ} (hN : 0 < n) :
    benesTwoStageCoordinate (n := n) ⟨n, by omega⟩ = ⟨n - 1, by omega⟩ := by
  apply Fin.ext
  simp [benesTwoStageCoordinate]
  omega

/-- For `n ≥ 2`, the coordinate toggled at stage `n` of the two-stage Beneš network is not the
coordinate `n % n` toggled at the corresponding stage of the forward wrapped graph. -/
lemma benesTwoStageCoordinate_at_middle_ne_forward_cycle {n : ℕ}
    (hN : 0 < n) (h2 : 2 ≤ n) :
    benesTwoStageCoordinate ⟨n, by omega⟩ ≠
      ⟨n % n, Nat.mod_lt _ hN⟩ := by
  rw [benesTwoStageCoordinate_at_middle hN]
  intro h
  have hval := congrArg Fin.val h
  simp at hval
  omega

/-- For every two-slot demand `d` with fibers of size at most `2`, there are Beneš routes
`route` and `postRoute` such that the five-stage carrier delivers each packet `z` to
`d z.1 z.2` and is injective on (packet, stage) pairs. -/
theorem exists_fiveStageCarrier_twoSlot {n : ℕ} (hN : 0 < n)
    (d : (Fin n → Bool) → Fin 2 → (Fin n → Bool))
    (hbound : ∀ y, (Finset.univ.filter (fun z : (Fin n → Bool) × Fin 2 =>
      d z.1 z.2 = y)).card ≤ 2) :
    ∃ route postRoute : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool),
      (∀ z, benesTwoStageWalk hN (2 * n) (by omega)
        (postRoute (channelConnectorOutput hN route z))
        (channelConnectorOutput hN route z).1 = d z.1 z.2) ∧
      Function.Injective (fun z :
          ((Fin n → Bool) × Fin 2) × Fin (5 * n) =>
        channelFiveStageCarrier hN route postRoute z.1 z.2) := by
  obtain ⟨route, hroute, hrouteInj⟩ :=
    exists_benes_twoPacketEdgeDisjointRouteTable hN
      (fun x j => x) (by
        intro y
        have hcard := benesTailFiber_card_eq_two
          (Equiv.refl (Fin (n + 1) → Bool)) y
        simpa [benesPacketWord] using hcard.le)
  obtain ⟨postRoute, hpostEnd, hpostInj⟩ :=
    exists_postBenes_twoSlotRoute hN route hrouteInj d hbound
  refine ⟨route, postRoute, hpostEnd,
    channelFiveStageCarrier_injective hN route hrouteInj postRoute hpostInj⟩

end

end
end PCP.BGHSV04
