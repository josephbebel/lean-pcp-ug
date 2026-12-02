import PCP.BGHSV04.Routing.Butterfly.Wrapped

/-!
# Two-slot connectors between Beneš halves

In the two-packet routing of §6.1 (Proposition 6.5) each source word sends two packets, so two
packets can share a Beneš midpoint. The forward-only simulation of a Beneš network
(`PCP.BGHSV04.Routing.Butterfly.BitReverse`) joins the two Beneš halves by a two-pass
bit-reversal connector indexed by the midpoint word alone; this file gives connectors that also
keep track of the packet. All statements are about Boolean butterfly networks; the transport to
the wrapped de Bruijn graph is in `PCP.BGHSV04.Routing.Butterfly.Wrapped`.

## Main results

* `channelBitReverseConnector_endpoint`: a two-pass bit-reversal connector whose midpoint
  encodes the slot.
* `channelIdentityEdge_injective`: a two-slot identity channel with pairwise edge-disjoint routes.
* `channelTwoFamilyEdge_injective`: the canonical fold route and its complementary route
  (the other outgoing edge at every switch) are together edge-disjoint;
  `channelComplementEndpoint_eq_highToggle_bitReverseWord` computes the complementary endpoint.
* `channelFourForwardEndpoint_eq_bitReverse_benesTwoStageWalk`: with either connector family
  chosen by the middle Beneš label, the four-forward simulation ends at the bit reversal of the
  Beneš endpoint; `channelCanonicalFinalEdge_injective` and `channelComplementFinalEdge_injective`
  give edge-disjointness of the final forward passes from that of the Beneš routes.
-/

namespace PCP.BGHSV04
section

/-- The midpoint word of the two-slot bit-reversal connector for source `x` and slot `j`:
coordinate `n - 1` holds `j`, coordinate `0` holds `x (n - 2) ^^ j`, and coordinate `q` with
`0 < q < n - 1` holds `x (n - 2 - q)`. In particular the slot `j` is coordinate `n - 1`. -/
def channelBitReverseMidpoint {n : ℕ} (_hN : 0 < n) (h2 : 2 ≤ n)
    (x : Fin n → Bool) (j : Fin 2) : Fin n → Bool :=
  fun q =>
    if hq : q.1 = 0 then
      x ⟨n - 2, by omega⟩ ^^ finTwoToBool j
    else if hq' : q.1 = n - 1 then
      finTwoToBool j
    else
      x ⟨n - 2 - q.1, by omega⟩

/-- Labels of the first pass of the two-slot bit-reversal connector: one forward pass with them
carries `x` to `channelBitReverseMidpoint x j`. -/
def channelBitReverseFirstBranch {n : ℕ} (hN : 0 < n) (h2 : 2 ≤ n)
    (x : Fin n → Bool) (j : Fin 2) : Fin n → Bool :=
  fun q => channelBitReverseMidpoint hN h2 x j q ^^ x q

/-- Labels of the second pass of the two-slot bit-reversal connector: one forward pass with them
carries the midpoint to `bitReverseWord x`. -/
def channelBitReverseSecondBranch {n : ℕ} (hN : 0 < n) (h2 : 2 ≤ n)
    (x : Fin n → Bool) (j : Fin 2) : Fin n → Bool :=
  fun q => channelBitReverseMidpoint hN h2 x j q ^^ bitReverseWord x q

/-- The endpoint of the two-slot bit-reversal connector from `x` in slot `j`; it is
`bitReverseWord x` by `channelBitReverseConnector_endpoint`. -/
def channelBitReverseConnector {n : ℕ} (hN : 0 < n) (h2 : 2 ≤ n)
    (x : Fin n → Bool) (j : Fin 2) : Fin n → Bool :=
  twoForwardButterflyWordWalk hN
    (channelBitReverseFirstBranch hN h2 x j)
    (channelBitReverseSecondBranch hN h2 x j) x

/-- Closed form of a forward pass: after `k` stages, coordinate `q < k` is `x q ^^ branch q`, and
the other coordinates are unchanged. -/
theorem forwardButterflyWordWalkFull_apply {n : ℕ} (hN : 0 < n)
    (k : ℕ) (hk : k ≤ n) (branch : Fin n → Bool) (x : Fin n → Bool)
    (q : Fin n) :
    forwardButterflyWordWalkFull hN k hk branch x q =
      if q.1 < k then x q ^^ branch q else x q := by
  induction k with
  | zero => simp [forwardButterflyWordWalkFull]
  | succ k ih =>
      have hklt : k < n := by omega
      simp only [forwardButterflyWordWalkFull]
      by_cases hq : q = ⟨k, hklt⟩
      · subst q
        have hprev := ih (by omega)
        simp only [butterflyCoordinateStep, Function.update_self]
        rw [hprev]
        cases hx : x ⟨k, hklt⟩ <;>
          cases hb : branch ⟨k, hklt⟩ <;>
            simp
      · have hqc : (⟨k, hklt⟩ : Fin n) ≠ q := Ne.symm hq
        have hqk : q.1 ≠ k := by
          intro h
          apply hq
          exact Fin.ext h
        simp only [butterflyCoordinateStep]
        rw [Function.update_of_ne hq, ih]
        by_cases hqk' : q.1 < k
        · have hqnext : q.1 < k + 1 := by omega
          simp [hqk', hqnext]
        · have hqk'' : k < q.1 := by omega
          simp [hqk', hqk'']

theorem channelBitReverseConnector_endpoint {n : ℕ} (hN : 0 < n)
    (h2 : 2 ≤ n) (x : Fin n → Bool) (j : Fin 2) :
    channelBitReverseConnector hN h2 x j = bitReverseWord x := by
  unfold channelBitReverseConnector twoForwardButterflyWordWalk
  have hfirst :
      forwardButterflyWordWalkFull hN n (by omega)
        (channelBitReverseFirstBranch hN h2 x j) x =
        channelBitReverseMidpoint hN h2 x j := by
    funext q
    rw [forwardButterflyWordWalkFull_apply]
    simp only [channelBitReverseFirstBranch]
    cases hx : x q <;>
      cases hm : channelBitReverseMidpoint hN h2 x j q <;>
        simp
  have hsecond := forwardButterflyWordWalkFull_apply hN n (by omega)
    (channelBitReverseSecondBranch hN h2 x j)
    (channelBitReverseMidpoint hN h2 x j)
  rw [hfirst]
  funext q
  have hsecond' := hsecond q
  simpa [channelBitReverseSecondBranch] using hsecond'

/-! ### A two-slot identity channel

Both forward passes flip every coordinate by the slot bit, so the second pass undoes the first
(`channelIdentityEndpoint`). Since the slot is the branch label at every stage, the routes of all
pairs (source, slot) are pairwise edge-disjoint (`channelIdentityEdge_injective`).
-/

/-- The constant branch labels equal to the slot bit `j`. -/
def channelIdentityBranch {n : ℕ} (j : Fin 2) : Fin n → Bool :=
  fun _ => finTwoToBool j

/-- The word reached after the first `s` of the `2n` switches of the identity channel from `x` in
slot `j`. -/
def channelIdentityPrefix {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (j : Fin 2) (s : Fin (2 * n)) : Fin n → Bool :=
  if hs : s.1 < n then
    forwardButterflyWordWalkFull hN s.1 (by omega)
      (channelIdentityBranch j) x
  else
    forwardButterflyWordWalkFull hN (s.1 - n) (by omega)
      (channelIdentityBranch j)
      (forwardButterflyWordWalkFull hN n (by omega)
        (channelIdentityBranch j) x)

/-- The edge used at stage `s` by the identity channel for packet `z = (x, j)`: the stage, the
current word and the branch `j`. -/
def channelIdentityEdge {n : ℕ} (hN : 0 < n)
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n)) :
    ((Fin (2 * n) × (Fin n → Bool)) × Bool) :=
  ((s, channelIdentityPrefix hN z.1 z.2 s),
    channelIdentityBranch z.2 ⟨s.1 % n, Nat.mod_lt _ hN⟩)

/-- Two forward passes with constant labels `j` return every word to itself. -/
theorem channelIdentityEndpoint {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (j : Fin 2) :
    forwardButterflyWordWalkFull hN n (by omega)
        (channelIdentityBranch j)
        (forwardButterflyWordWalkFull hN n (by omega)
          (channelIdentityBranch j) x) = x := by
  funext q
  rw [forwardButterflyWordWalkFull_apply,
    forwardButterflyWordWalkFull_apply]
  cases hfirst : x q <;>
    cases hj : finTwoToBool j <;>
      simp [channelIdentityBranch, hj]

/-- The identity-channel routes of all pairs (source, slot) are pairwise edge-disjoint. -/
theorem channelIdentityEdge_injective {n : ℕ} (hN : 0 < n) :
    Function.Injective (fun z : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      channelIdentityEdge hN z.1 z.2) := by
  rintro ⟨⟨x, j⟩, s⟩ ⟨⟨y, k⟩, t⟩ h
  have hstage : s = t := by
    exact congrArg
      (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.1) h
  subst t
  have hbranch : finTwoToBool j = finTwoToBool k := by
    have h' := congrArg
      (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.2) h
    simpa [channelIdentityEdge, channelIdentityBranch] using h'
  have hjk : j = k := by
    have h' := congrArg boolToFinTwo hbranch
    simpa only [boolToFinTwo_finTwoToBool] using h'
  subst k
  apply Prod.ext
  · apply Prod.ext
    · funext q
      change x q = y q
      by_cases hs : s.1 < n
      · have hstate := congrArg
          (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.2 q) h
        simp [channelIdentityEdge, channelIdentityPrefix, hs] at hstate
        simp only [forwardButterflyWordWalkFull_apply] at hstate
        by_cases hq : q.1 < s.1
        · simp only [hq, ↓reduceIte] at hstate
          cases hx : x q <;> cases hy : y q <;>
            cases hj : finTwoToBool j <;>
              simp [channelIdentityBranch, hx, hy, hj] at hstate ⊢
        · have hq' : ¬ q.1 < s.1 := hq
          simp only [hq', ↓reduceIte] at hstate
          exact hstate
      · let r : ℕ := s.1 - n
        have hr : r < n := by
          dsimp [r]
          omega
        have hstate := congrArg
          (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.2 q) h
        simp [channelIdentityEdge, channelIdentityPrefix, hs] at hstate
        simp only [forwardButterflyWordWalkFull_apply] at hstate
        by_cases hq : q.1 < r
        · have hqr : q.1 < s.1 - n := by
            simpa [r] using hq
          simp only [hqr, Fin.isLt, ↓reduceIte] at hstate
          cases hx : x q <;> cases hy : y q <;>
            cases hj : finTwoToBool j <;>
              simp [channelIdentityBranch, hx, hy, hj] at hstate ⊢
        · have hq' : ¬ q.1 < r := hq
          have hqr : ¬ q.1 < s.1 - n := by
            simpa [r] using hq'
          simp only [hqr, Fin.isLt, ↓reduceIte] at hstate
          cases hx : x q <;> cases hy : y q <;>
            cases hj : finTwoToBool j <;>
              simp [channelIdentityBranch, hx, hy, hj] at hstate ⊢
    · rfl
  · rfl

/-! ### Two-port bit-reversal connector

A port-aware variant of the bit-reversal connector for two packets that share a word. The walk
state is a word together with the branch bit on which the current switch was entered, and each
switch outputs that bit XORed with its setting. With the incoming bit kept in the state, every
step is injective on (word, bit) pairs (`channelBitReverseTwoPortStep_injective`), hence so is
every prefix of the walk (`channelBitReverseTwoPortWalk_injective`). -/

/-- The switch setting at stage `s` on word `v`: straight in the first `n` stages, and
`bitReverseButterflyBranch v (s - n)` in the last `n`. -/
def channelBitReverseTwoPortSetting {n : ℕ}
    (s : Fin (2 * n)) (v : Fin n → Bool) : Bool :=
  if hs : s.1 < n then
    false
  else
    bitReverseButterflyBranch v ⟨s.1 - n, by omega⟩

/-- One step at stage `s` on a state (word, incoming bit): the outgoing bit is the incoming bit
XORed with the setting, and coordinate `s mod n` of the word flips when the outgoing bit is set. -/
def channelBitReverseTwoPortStep {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) (z : (Fin n → Bool) × Bool) :
    (Fin n → Bool) × Bool :=
  let out := z.2 ^^ channelBitReverseTwoPortSetting s z.1
  (butterflyCoordinateStep ⟨s.1 % n, Nat.mod_lt _ hN⟩ out z.1, out)

/-- The first `k` steps of the two-port connector. -/
def channelBitReverseTwoPortWalk {n : ℕ} (hN : 0 < n) :
    (k : ℕ) → k ≤ 2 * n →
      ((Fin n → Bool) × Bool) → ((Fin n → Bool) × Bool)
  | 0, _, z => z
  | k + 1, hk, z =>
      channelBitReverseTwoPortStep hN ⟨k, by omega⟩
        (channelBitReverseTwoPortWalk hN k (by omega) z)

/-- The word reached after `s` steps of the two-port connector from source `x`, entered on port
`j`. -/
def channelBitReverseTwoPortPrefix {n : ℕ} (hN : 0 < n)
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n)) : Fin n → Bool :=
  (channelBitReverseTwoPortWalk hN s.1 (by omega)
    (z.1, finTwoToBool z.2)).1

/-- The outgoing branch bit at stage `s` of the two-port connector for packet `z = (x, j)`. -/
def channelBitReverseTwoPortBranch {n : ℕ} (hN : 0 < n)
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n)) : Bool :=
  (channelBitReverseTwoPortStep hN s
    (channelBitReverseTwoPortWalk hN s.1 (by omega)
      (z.1, finTwoToBool z.2))).2

/-- The edge used at stage `s` by the two-port connector for packet `z`: the stage, the current
word and the outgoing branch. -/
def channelBitReverseTwoPortEdge {n : ℕ} (hN : 0 < n)
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n)) :
    ((Fin (2 * n) × (Fin n → Bool)) × Bool) :=
  ((s, channelBitReverseTwoPortPrefix hN z s),
    channelBitReverseTwoPortBranch hN z s)

lemma channelBitReverseTwoPortStep_injective {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) :
    Function.Injective (channelBitReverseTwoPortStep hN s) := by
  rintro ⟨v, b⟩ ⟨w, c⟩ h
  have hout :
      (channelBitReverseTwoPortStep hN s (v, b)).2 =
        (channelBitReverseTwoPortStep hN s (w, c)).2 :=
    congrArg Prod.snd h
  have hstate :
      (channelBitReverseTwoPortStep hN s (v, b)).1 =
        (channelBitReverseTwoPortStep hN s (w, c)).1 :=
    congrArg Prod.fst h
  have hvw : v = w := by
    funext q
    by_cases hq : q = ⟨s.1 % n, Nat.mod_lt _ hN⟩
    · subst q
      have hq' := congrFun hstate ⟨s.1 % n, Nat.mod_lt _ hN⟩
      cases hb : b <;> cases hc : c <;>
        cases hvs : channelBitReverseTwoPortSetting s v <;>
          cases hws : channelBitReverseTwoPortSetting s w <;>
            simp [channelBitReverseTwoPortStep, butterflyCoordinateStep,
              hb, hc, hvs, hws] at hq' hout ⊢ <;>
                exact hq'
    · have hq' := congrFun hstate q
      simp [channelBitReverseTwoPortStep, butterflyCoordinateStep, hq] at hq'
      exact hq'
  subst w
  have hbranch := hout
  cases b <;> cases c <;>
    simp [channelBitReverseTwoPortStep] at hbranch ⊢

lemma channelBitReverseTwoPortWalk_injective {n : ℕ} (hN : 0 < n)
    (k : ℕ) (hk : k ≤ 2 * n) :
    Function.Injective (channelBitReverseTwoPortWalk hN k hk) := by
  revert hk
  induction k with
  | zero =>
      intro hk z w h
      exact h
  | succ k ih =>
      intro hk z w h
      apply ih (by omega)
      apply channelBitReverseTwoPortStep_injective hN ⟨k, by omega⟩
      simpa [channelBitReverseTwoPortWalk] using h

/-! ### The complementary port of the canonical connector

The canonical fold route (`foldBitReverseRouteEdge`) takes one outgoing edge at every stage
vertex. Its stagewise prefix maps are bijections (`channelCanonicalVertexEquiv`), so taking the
other outgoing edge at every switch defines a second family of routes, `channelComplementWalk`.
The two families together are edge-disjoint (`channelTwoFamilyEdge_injective`). The
complementary endpoint map is a bijection (`channelComplementEndpointEquiv`) and is computed
explicitly further below.
-/

/-- The word at stage `k ∈ [0, 2n]` of the canonical fold route from `x`; at `k = 2n` it is the
endpoint `foldBitReverseRouteWalk hN x`. -/
def channelCanonicalVertex {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (k : Fin (2 * n + 1)) : Fin n → Bool :=
  if hk : k.1 < 2 * n then
    foldBitReverseRoutePrefix hN x ⟨k.1, by omega⟩
  else
    foldBitReverseRouteWalk hN x

lemma channelCanonicalVertex_injective {n : ℕ} (hN : 0 < n)
    (k : Fin (2 * n + 1)) :
    Function.Injective (channelCanonicalVertex hN · k) := by
  intro x y hxy
  by_cases hk : k.1 < 2 * n
  · apply foldBitReverseRoutePrefix_injective hN ⟨k.1, hk⟩
    simpa [channelCanonicalVertex, hk] using hxy
  · have hk' : k.1 = 2 * n := by omega
    have hkEq : k = ⟨2 * n, by omega⟩ := by
      apply Fin.ext
      exact hk'
    rw [hkEq] at hxy
    have hxy' : foldBitReverseRouteWalk hN x =
        foldBitReverseRouteWalk hN y := by
      simpa [channelCanonicalVertex, hk] using hxy
    change twoForwardButterflyWordWalk hN
        (foldLeftRightBranch x)
        (foldLeftBranch (foldRightWord (foldLeftWord x))) x =
      twoForwardButterflyWordWalk hN
        (foldLeftRightBranch y)
        (foldLeftBranch (foldRightWord (foldLeftWord y))) y at hxy'
    have hx := (foldBitReverseRoute_correct hN).1 x
    have hy := (foldBitReverseRoute_correct hN).1 y
    rw [hx, hy] at hxy'
    have hrev := congrArg (bitReverseWord) hxy'
    simpa only [bitReverseWord_involutive] using hrev

lemma channelCanonicalVertex_surjective {n : ℕ} (hN : 0 < n)
    (k : Fin (2 * n + 1)) :
    Function.Surjective (channelCanonicalVertex hN · k) := by
  have hbij : Function.Bijective (channelCanonicalVertex hN · k) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨
      channelCanonicalVertex_injective hN k, rfl⟩
  exact hbij.2

/-- For fixed `k`, the map `x ↦ channelCanonicalVertex hN x k` as a bijection of words. -/
noncomputable def channelCanonicalVertexEquiv {n : ℕ} (hN : 0 < n)
    (k : Fin (2 * n + 1)) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  Equiv.ofBijective (channelCanonicalVertex hN · k)
    ⟨channelCanonicalVertex_injective hN k,
      channelCanonicalVertex_surjective hN k⟩

/-- The source of the canonical fold route that passes through word `v` at stage `k`. -/
noncomputable def channelCanonicalSourceAt {n : ℕ} (hN : 0 < n)
    (k : Fin (2 * n + 1)) (v : Fin n → Bool) : Fin n → Bool :=
  (channelCanonicalVertexEquiv hN k).symm v

lemma channelCanonicalSourceAt_vertex {n : ℕ} (hN : 0 < n)
    (k : Fin (2 * n + 1)) (v : Fin n → Bool) :
    channelCanonicalVertex hN (channelCanonicalSourceAt hN k v) k = v := by
  exact (channelCanonicalVertexEquiv hN k).apply_symm_apply v

lemma butterflyCoordinateStep_complement_injective {n : ℕ} (c : Fin n)
    (branch : (Fin n → Bool) → Bool)
    (hforward : Function.Injective
      (fun x => butterflyCoordinateStep c (branch x) x)) :
    Function.Injective
      (fun x => butterflyCoordinateStep c (!(branch x)) x) := by
  let toggle : (Fin n → Bool) → (Fin n → Bool) :=
    fun x => butterflyCoordinateStep c true x
  have htoggle_ne (x : Fin n → Bool) : toggle x ≠ x := by
    intro h
    have hc := congrFun h c
    simp [toggle, butterflyCoordinateStep] at hc
  have hswap {x : Fin n → Bool} {a b : Bool} (hb : b = !a) :
      butterflyCoordinateStep c a x =
        butterflyCoordinateStep c b (toggle x) := by
    funext q
    by_cases hq : q = c
    · subst q
      cases hx : x c <;> cases ha : a <;>
        simp [toggle, butterflyCoordinateStep, hb, hx, ha]
    · simp [toggle, butterflyCoordinateStep, hq]
  have hsameStep {x : Fin n → Bool} (a : Bool) :
      butterflyCoordinateStep c (!a) x ≠
        butterflyCoordinateStep c (!a) (toggle x) := by
    intro h
    have hc := congrFun h c
    cases hx : x c <;> cases ha : a <;>
      simp [toggle, butterflyCoordinateStep, hx, ha] at hc
  have hbranch_const (x : Fin n → Bool) :
      branch (toggle x) = branch x := by
    by_contra hne
    have hbt : branch (toggle x) = !(branch x) := by
      cases hb : branch x <;> cases hbt' : branch (toggle x) <;>
        simp [hb, hbt'] at hne ⊢
    have hcoll :
        butterflyCoordinateStep c (branch x) x =
          butterflyCoordinateStep c (branch (toggle x)) (toggle x) :=
      hswap hbt
    have htoggle : toggle x = x := hforward hcoll.symm
    exact htoggle_ne x htoggle
  intro x y hxy
  have hother : ∀ q, q ≠ c → x q = y q := by
    intro q hq
    have hq' := congrFun hxy q
    simp [butterflyCoordinateStep, hq] at hq'
    exact hq'
  by_cases hxc : x c = y c
  · funext q
    by_cases hq : q = c
    · simp [hq, hxc]
    · exact hother q hq
  · have htoggle : y = toggle x := by
      funext q
      by_cases hq : q = c
      · subst q
        cases hx : x c <;> cases hy : y c <;>
          simp [toggle, butterflyCoordinateStep, hx, hy] at hxc ⊢
      · simp [toggle, butterflyCoordinateStep, hq, hother q hq]
    change butterflyCoordinateStep c (!(branch x)) x =
      butterflyCoordinateStep c (!(branch y)) y at hxy
    rw [htoggle, hbranch_const x] at hxy
    exact False.elim (hsameStep (branch x) hxy)

lemma forwardButterflyWordWalkFull_succ {n k : ℕ} (hN : 0 < n)
    (hk : k + 1 ≤ n) (branch : Fin n → Bool) (x : Fin n → Bool) :
    forwardButterflyWordWalkFull hN (k + 1) hk branch x =
      butterflyCoordinateStep ⟨k, by omega⟩ (branch ⟨k, by omega⟩)
        (forwardButterflyWordWalkFull hN k (by omega) branch x) := by
  rfl

lemma forwardButterflyWordWalkFull_congr {n k j : ℕ} (hN : 0 < n)
    (hk : k ≤ n) (hj : j ≤ n) (heq : k = j)
    (branch : Fin n → Bool) (x : Fin n → Bool) :
    forwardButterflyWordWalkFull hN k hk branch x =
      forwardButterflyWordWalkFull hN j hj branch x := by
  subst j
  rfl

lemma channelCanonicalVertex_step {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (s : Fin (2 * n)) :
    channelCanonicalVertex hN x ⟨s.1 + 1, by omega⟩ =
      butterflyCoordinateStep ⟨s.1 % n, Nat.mod_lt _ hN⟩
        (foldBitReverseRouteBranch x s)
    (channelCanonicalVertex hN x ⟨s.1, by omega⟩) := by
  by_cases hfirst : s.1 + 1 < n
  · have hs : s.1 < n := by omega
    have hnext : s.1 + 1 < 2 * n := by omega
    have hmod : s.1 % n = s.1 := Nat.mod_eq_of_lt hs
    simp [channelCanonicalVertex, foldBitReverseRoutePrefix,
      foldBitReverseRouteBranch, hfirst, hnext, hs, hmod,
      forwardButterflyWordWalkFull, butterflyCoordinateStep]
  · by_cases hcross : s.1 < n
    · have hs : s.1 + 1 = n := by omega
      have hnext : s.1 + 1 < 2 * n := by omega
      have hs_last : s.1 = n - 1 := by omega
      rw [show s = ⟨n - 1, by omega⟩ by
        apply Fin.ext
        exact hs_last]
      have hn : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
      have hcurrent :
          channelCanonicalVertex hN x ⟨n - 1, by omega⟩ =
            forwardButterflyWordWalkFull hN (n - 1) (by omega)
              (foldLeftRightBranch x) x := by
        simp [channelCanonicalVertex, foldBitReverseRoutePrefix,
          hN, show n - 1 < 2 * n by omega]
      have hnextVertex :
          channelCanonicalVertex hN x ⟨n, by omega⟩ =
            forwardButterflyWordWalkFull hN n (by omega)
              (foldLeftRightBranch x) x := by
        have hbase :
            forwardButterflyWordWalkFull hN (n - n) (by omega)
                (foldLeftBranch (foldRightWord (foldLeftWord x)))
                (forwardButterflyWordWalkFull hN n (by omega)
                  (foldLeftRightBranch x) x) =
              forwardButterflyWordWalkFull hN 0 (by omega)
                (foldLeftBranch (foldRightWord (foldLeftWord x)))
                (forwardButterflyWordWalkFull hN n (by omega)
                  (foldLeftRightBranch x) x) := by
          exact forwardButterflyWordWalkFull_congr hN (by omega) (by omega)
            (Nat.sub_self n)
            (foldLeftBranch (foldRightWord (foldLeftWord x)))
            (forwardButterflyWordWalkFull hN n (by omega)
              (foldLeftRightBranch x) x)
        calc
          channelCanonicalVertex hN x ⟨n, by omega⟩ =
              forwardButterflyWordWalkFull hN (n - n) (by omega)
                (foldLeftBranch (foldRightWord (foldLeftWord x)))
                (forwardButterflyWordWalkFull hN n (by omega)
                  (foldLeftRightBranch x) x) := by
            simp [channelCanonicalVertex, foldBitReverseRoutePrefix,
              show n < 2 * n by omega]
          _ = forwardButterflyWordWalkFull hN 0 (by omega)
                (foldLeftBranch (foldRightWord (foldLeftWord x)))
                (forwardButterflyWordWalkFull hN n (by omega)
                  (foldLeftRightBranch x) x) := hbase
          _ = forwardButterflyWordWalkFull hN n (by omega)
                (foldLeftRightBranch x) x := rfl
      have hbranch : foldBitReverseRouteBranch x
          ⟨n - 1, by omega⟩ = foldLeftRightBranch x ⟨n - 1, by omega⟩ := by
        simp [foldBitReverseRouteBranch, hN]
      have hcoord :
          (⟨(n - 1) % n, Nat.mod_lt _ hN⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt (show n - 1 < n by omega)
      have hfull := forwardButterflyWordWalkFull_succ hN
        (k := n - 1) (by omega) (foldLeftRightBranch x) x
      have hfull' :
          forwardButterflyWordWalkFull hN n (by omega)
            (foldLeftRightBranch x) x =
          butterflyCoordinateStep ⟨n - 1, by omega⟩
            (foldLeftRightBranch x ⟨n - 1, by omega⟩)
            (forwardButterflyWordWalkFull hN (n - 1) (by omega)
              (foldLeftRightBranch x) x) := by
        calc
          forwardButterflyWordWalkFull hN n (by omega)
              (foldLeftRightBranch x) x =
              forwardButterflyWordWalkFull hN (n - 1 + 1) (by omega)
                (foldLeftRightBranch x) x := by
            exact forwardButterflyWordWalkFull_congr hN (by omega) (by omega)
              hn.symm (foldLeftRightBranch x) x
          _ = _ := hfull
      calc
        channelCanonicalVertex hN x ⟨(n - 1) + 1, by omega⟩ =
            channelCanonicalVertex hN x ⟨n, by omega⟩ := by
              apply congrArg (channelCanonicalVertex hN x)
              apply Fin.ext
              exact hn
        _ = forwardButterflyWordWalkFull hN n (by omega)
              (foldLeftRightBranch x) x := hnextVertex
        _ = _ := hfull'
        _ = butterflyCoordinateStep ⟨(n - 1) % n, Nat.mod_lt _ hN⟩
              (foldBitReverseRouteBranch x ⟨n - 1, by omega⟩)
              (channelCanonicalVertex hN x ⟨n - 1, by omega⟩) := by
          rw [hcoord, hbranch, hcurrent]
    · have hs : n ≤ s.1 := by omega
      by_cases hlast : s.1 + 1 < 2 * n
      · have hsecond : s.1 - n + 1 < n := by omega
        have hsecond0 : s.1 - n < n := by omega
        have hmod : s.1 % n = s.1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt hsecond0
        have hsub_succ : s.1 - n + 1 = s.1 + 1 - n := by omega
        have hfull := forwardButterflyWordWalkFull_succ hN
          (k := s.1 - n) (by omega)
          (foldLeftBranch (foldRightWord (foldLeftWord x)))
            (forwardButterflyWordWalkFull hN n (by omega)
              (foldLeftRightBranch x) x)
        have hfull' :
            forwardButterflyWordWalkFull hN (s.1 + 1 - n) (by omega)
              (foldLeftBranch (foldRightWord (foldLeftWord x)))
              (forwardButterflyWordWalkFull hN n (by omega)
                (foldLeftRightBranch x) x) =
            butterflyCoordinateStep ⟨s.1 - n, by omega⟩
              (foldLeftBranch (foldRightWord (foldLeftWord x))
                ⟨s.1 - n, by omega⟩)
              (forwardButterflyWordWalkFull hN (s.1 - n) (by omega)
                (foldLeftBranch (foldRightWord (foldLeftWord x)))
                  (forwardButterflyWordWalkFull hN n (by omega)
                    (foldLeftRightBranch x) x)) := by
          have hstart :
              forwardButterflyWordWalkFull hN (s.1 + 1 - n) (by omega)
                  (foldLeftBranch (foldRightWord (foldLeftWord x)))
                  (forwardButterflyWordWalkFull hN n (by omega)
                    (foldLeftRightBranch x) x) =
                forwardButterflyWordWalkFull hN (s.1 - n + 1) (by omega)
                  (foldLeftBranch (foldRightWord (foldLeftWord x)))
                  (forwardButterflyWordWalkFull hN n (by omega)
                    (foldLeftRightBranch x) x) := by
            exact forwardButterflyWordWalkFull_congr hN
              (k := s.1 + 1 - n) (j := s.1 - n + 1)
              (by omega) (by omega) hsub_succ.symm
              (foldLeftBranch (foldRightWord (foldLeftWord x)))
              (forwardButterflyWordWalkFull hN n (by omega)
                (foldLeftRightBranch x) x)
          calc
            forwardButterflyWordWalkFull hN (s.1 + 1 - n) (by omega)
                (foldLeftBranch (foldRightWord (foldLeftWord x)))
                (forwardButterflyWordWalkFull hN n (by omega)
                  (foldLeftRightBranch x) x) =
                forwardButterflyWordWalkFull hN (s.1 - n + 1) (by omega)
                  (foldLeftBranch (foldRightWord (foldLeftWord x)))
                  (forwardButterflyWordWalkFull hN n (by omega)
                    (foldLeftRightBranch x) x) := hstart
            _ = _ := hfull
        simpa [channelCanonicalVertex, foldBitReverseRoutePrefix,
          foldBitReverseRouteBranch, hfirst, hcross, hs, hlast,
          hsecond, hsecond0, hmod] using hfull'
      · have hs_last : s.1 = 2 * n - 1 := by omega
        have hs_sub : s.1 - n = n - 1 := by omega
        have hzero : ¬ 2 * n - 1 + 1 < 2 * n := by omega
        have hfirstlast : ¬ 2 * n - 1 + 1 < n := by omega
        have hprev : 2 * n - 1 < 2 * n := by omega
        have hmodlast : (2 * n - 1) % n = n - 1 := by
          rw [Nat.mod_eq_sub_mod (by omega)]
          have hsub : 2 * n - 1 - n = n - 1 := by omega
          rw [hsub]
          exact Nat.mod_eq_of_lt (by omega)
        have hprev_first : ¬ 2 * n - 1 < n := by omega
        rw [show s = ⟨2 * n - 1, by omega⟩ by
          apply Fin.ext
          exact hs_last]
        have hfull := forwardButterflyWordWalkFull_succ hN
          (k := n - 1) (by omega)
          (foldLeftBranch (foldRightWord (foldLeftWord x)))
            (forwardButterflyWordWalkFull hN n (by omega)
                (foldLeftRightBranch x) x)
        have hn : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
        have hfull_n :
            forwardButterflyWordWalkFull hN n (by omega)
                (foldLeftBranch (foldRightWord (foldLeftWord x)))
                (forwardButterflyWordWalkFull hN n (by omega)
                  (foldLeftRightBranch x) x) =
              butterflyCoordinateStep ⟨n - 1, by omega⟩
                (foldLeftBranch (foldRightWord (foldLeftWord x))
                  ⟨n - 1, by omega⟩)
                (forwardButterflyWordWalkFull hN (n - 1) (by omega)
                  (foldLeftBranch (foldRightWord (foldLeftWord x)))
                  (forwardButterflyWordWalkFull hN n (by omega)
                    (foldLeftRightBranch x) x)) := by
          calc
            forwardButterflyWordWalkFull hN n (by omega)
                (foldLeftBranch (foldRightWord (foldLeftWord x)))
                (forwardButterflyWordWalkFull hN n (by omega)
                  (foldLeftRightBranch x) x) =
                forwardButterflyWordWalkFull hN (n - 1 + 1) (by omega)
                  (foldLeftBranch (foldRightWord (foldLeftWord x)))
                  (forwardButterflyWordWalkFull hN n (by omega)
                    (foldLeftRightBranch x) x) := by
              exact forwardButterflyWordWalkFull_congr hN
                (k := n) (j := n - 1 + 1) (by omega) (by omega) hn.symm
                (foldLeftBranch (foldRightWord (foldLeftWord x)))
                (forwardButterflyWordWalkFull hN n (by omega)
                  (foldLeftRightBranch x) x)
            _ = _ := hfull
        have hcurrent_last :
            channelCanonicalVertex hN x ⟨2 * n - 1, by omega⟩ =
              forwardButterflyWordWalkFull hN (n - 1) (by omega)
                (foldLeftBranch (foldRightWord (foldLeftWord x)))
                (forwardButterflyWordWalkFull hN n (by omega)
                  (foldLeftRightBranch x) x) := by
          have hprefix_sub : 2 * n - 1 - n = n - 1 := by omega
          have hprefix_last :
              forwardButterflyWordWalkFull hN (2 * n - 1 - n) (by omega)
                  (foldLeftBranch (foldRightWord (foldLeftWord x)))
                  (forwardButterflyWordWalkFull hN n (by omega)
                    (foldLeftRightBranch x) x) =
                forwardButterflyWordWalkFull hN (n - 1) (by omega)
                  (foldLeftBranch (foldRightWord (foldLeftWord x)))
                  (forwardButterflyWordWalkFull hN n (by omega)
                    (foldLeftRightBranch x) x) := by
            exact forwardButterflyWordWalkFull_congr hN
              (k := 2 * n - 1 - n) (j := n - 1)
              (by omega) (by omega) hprefix_sub
              (foldLeftBranch (foldRightWord (foldLeftWord x)))
              (forwardButterflyWordWalkFull hN n (by omega)
                (foldLeftRightBranch x) x)
          simpa [channelCanonicalVertex, foldBitReverseRoutePrefix,
            hN, hprev_first] using hprefix_last
        have hbranch_last :
            foldBitReverseRouteBranch x ⟨2 * n - 1, by omega⟩ =
              foldLeftBranch (foldRightWord (foldLeftWord x))
                ⟨n - 1, by omega⟩ := by
          simp [foldBitReverseRouteBranch, hprev_first,
            show 2 * n - 1 - n = n - 1 by omega]
        have hcoord_last :
            (⟨(2 * n - 1) % n, Nat.mod_lt _ hN⟩ : Fin n) =
              ⟨n - 1, by omega⟩ := by
          apply Fin.ext
          exact hmodlast
        have hstage_last :
            (⟨(2 * n - 1) + 1, by omega⟩ : Fin (2 * n + 1)) =
              ⟨2 * n, by omega⟩ := by
          apply Fin.ext
          change (2 * n - 1) + 1 = 2 * n
          omega
        calc
          channelCanonicalVertex hN x ⟨(2 * n - 1) + 1, by omega⟩ =
              channelCanonicalVertex hN x ⟨2 * n, by omega⟩ :=
            congrArg (channelCanonicalVertex hN x) hstage_last
          _ = foldBitReverseRouteWalk hN x := by
            simp [channelCanonicalVertex]
          _ = twoForwardButterflyWordWalk hN
                (foldLeftRightBranch x)
                (foldLeftBranch (foldRightWord (foldLeftWord x))) x := rfl
          _ = forwardButterflyWordWalkFull hN n (by omega)
                (foldLeftBranch (foldRightWord (foldLeftWord x)))
                (forwardButterflyWordWalkFull hN n (by omega)
                  (foldLeftRightBranch x) x) := rfl
          _ = butterflyCoordinateStep ⟨n - 1, by omega⟩
                (foldLeftBranch (foldRightWord (foldLeftWord x))
                  ⟨n - 1, by omega⟩)
                (forwardButterflyWordWalkFull hN (n - 1) (by omega)
                  (foldLeftBranch (foldRightWord (foldLeftWord x)))
                  (forwardButterflyWordWalkFull hN n (by omega)
                    (foldLeftRightBranch x) x)) := by
            exact hfull_n
          _ = butterflyCoordinateStep ⟨(2 * n - 1) % n, Nat.mod_lt _ hN⟩
                (foldBitReverseRouteBranch x ⟨2 * n - 1, by omega⟩)
                (channelCanonicalVertex hN x ⟨2 * n - 1, by omega⟩) := by
            rw [hcoord_last, hbranch_last, hcurrent_last]

/-- The canonical switch at stage `s` as a map on words: `v` moves along the edge taken by the
canonical route through `v`. -/
noncomputable def channelCanonicalStepMap {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) (v : Fin n → Bool) : Fin n → Bool :=
  butterflyCoordinateStep ⟨s.1 % n, Nat.mod_lt _ hN⟩
    (foldBitReverseRouteBranch
      (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v) s) v

lemma channelCanonicalStepMap_eq_vertex {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) (v : Fin n → Bool) :
    channelCanonicalStepMap hN s v =
      channelCanonicalVertex hN
        (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v)
        ⟨s.1 + 1, by omega⟩ := by
  let y := channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v
  have hy : channelCanonicalVertex hN y ⟨s.1, by omega⟩ = v := by
    exact channelCanonicalSourceAt_vertex hN ⟨s.1, by omega⟩ v
  have hstep := channelCanonicalVertex_step hN y s
  change butterflyCoordinateStep ⟨s.1 % n, Nat.mod_lt _ hN⟩
      (foldBitReverseRouteBranch y s) v =
    channelCanonicalVertex hN y ⟨s.1 + 1, by omega⟩
  rw [← hy]
  exact hstep.symm

lemma channelCanonicalStepMap_injective {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) :
    Function.Injective (channelCanonicalStepMap hN s) := by
  intro v w hvw
  let y := channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v
  let z := channelCanonicalSourceAt hN ⟨s.1, by omega⟩ w
  have hy : channelCanonicalVertex hN y ⟨s.1, by omega⟩ = v := by
    exact channelCanonicalSourceAt_vertex hN ⟨s.1, by omega⟩ v
  have hz : channelCanonicalVertex hN z ⟨s.1, by omega⟩ = w := by
    exact channelCanonicalSourceAt_vertex hN ⟨s.1, by omega⟩ w
  have hnext :
      channelCanonicalVertex hN y ⟨s.1 + 1, by omega⟩ =
        channelCanonicalVertex hN z ⟨s.1 + 1, by omega⟩ := by
    calc
      channelCanonicalVertex hN y ⟨s.1 + 1, by omega⟩ =
          channelCanonicalStepMap hN s v := by
        symm
        simpa [y] using channelCanonicalStepMap_eq_vertex hN s v
      _ = channelCanonicalStepMap hN s w := hvw
      _ = channelCanonicalVertex hN z ⟨s.1 + 1, by omega⟩ := by
        simpa [z] using channelCanonicalStepMap_eq_vertex hN s w
  have hyz : y = z :=
    channelCanonicalVertex_injective hN ⟨s.1 + 1, by omega⟩ hnext
  rw [← hy, ← hz, hyz]

/-- The complementary switch at stage `s`: `v` moves along the outgoing edge that the canonical
route through `v` does not take. -/
noncomputable def channelComplementStepMap {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) (v : Fin n → Bool) : Fin n → Bool :=
  butterflyCoordinateStep ⟨s.1 % n, Nat.mod_lt _ hN⟩
    (!(foldBitReverseRouteBranch
      (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v) s)) v

lemma channelComplementStepMap_injective {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) :
    Function.Injective (channelComplementStepMap hN s) := by
  apply butterflyCoordinateStep_complement_injective
  intro v w h
  exact channelCanonicalStepMap_injective hN s h

/-- The first `k` complementary switches applied to `x`. -/
noncomputable def channelComplementWalk {n : ℕ} (hN : 0 < n) :
    (k : ℕ) → k ≤ 2 * n →
      (Fin n → Bool) → (Fin n → Bool)
  | 0, _, x => x
  | k + 1, hk, x =>
      channelComplementStepMap hN ⟨k, by omega⟩
        (channelComplementWalk hN k (by omega) x)

lemma channelComplementWalk_injective {n : ℕ} (hN : 0 < n)
    (k : ℕ) (hk : k ≤ 2 * n) :
    Function.Injective (channelComplementWalk hN k hk) := by
  revert hk
  induction k with
  | zero =>
      intro hk x y hxy
      exact hxy
  | succ k ih =>
      intro hk x y hxy
      apply ih (by omega)
      apply channelComplementStepMap_injective hN ⟨k, by omega⟩
      simpa [channelComplementWalk] using hxy

/-- The branch taken at stage `s` by the complementary route from `x`. -/
noncomputable def channelComplementBranch {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (s : Fin (2 * n)) : Bool :=
  !(foldBitReverseRouteBranch
    (channelCanonicalSourceAt hN ⟨s.1, by omega⟩
      (channelComplementWalk hN s.1 (by omega) x)) s)

/-- The edge used at stage `s` by the complementary route from `x`: the stage, the current word
and the branch taken. -/
noncomputable def channelComplementEdge {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (s : Fin (2 * n)) :
    ((Fin (2 * n) × (Fin n → Bool)) × Bool) :=
  ((s, channelComplementWalk hN s.1 (by omega) x),
    channelComplementBranch hN x s)

lemma channelComplementEdge_injective {n : ℕ} (hN : 0 < n) :
    Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n) =>
      channelComplementEdge hN z.1 z.2) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hstage : s = t := by
    exact congrArg
      (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.1) h
  subst t
  have hprefix := congrArg
    (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.2) h
  have hxy : x = y := by
    apply channelComplementWalk_injective hN s.1 (by omega)
    simpa [channelComplementEdge] using hprefix
  exact Prod.ext hxy rfl

/-- The endpoint of the complementary route from `x` after all `2n` stages. -/
noncomputable def channelComplementEndpoint {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) : Fin n → Bool :=
  channelComplementWalk hN (2 * n) (by omega) x

lemma channelComplementEndpoint_injective {n : ℕ} (hN : 0 < n) :
    Function.Injective (channelComplementEndpoint hN) := by
  exact channelComplementWalk_injective hN (2 * n) (by omega)

lemma channelComplementEndpoint_surjective {n : ℕ} (hN : 0 < n) :
    Function.Surjective (channelComplementEndpoint hN) := by
  have hbij : Function.Bijective (channelComplementEndpoint hN) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨
      channelComplementEndpoint_injective hN, rfl⟩
  exact hbij.2

/-- The complementary endpoint map as a bijection of words. -/
noncomputable def channelComplementEndpointEquiv {n : ℕ} (hN : 0 < n) :
    (Fin n → Bool) ≃ (Fin n → Bool) :=
  Equiv.ofBijective (channelComplementEndpoint hN)
    ⟨channelComplementEndpoint_injective hN,
      channelComplementEndpoint_surjective hN⟩

/-- At the same stage, a canonical edge and a complementary edge are never equal. -/
lemma channelCanonicalEdge_ne_channelComplementEdge {n : ℕ} (hN : 0 < n)
    (x y : Fin n → Bool) (s : Fin (2 * n)) :
    foldBitReverseRouteEdge hN x s ≠ channelComplementEdge hN y s := by
  intro hedge
  have hstate := congrArg
    (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.2) hedge
  have hbranch := congrArg
    (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.2) hedge
  let z := channelCanonicalSourceAt hN ⟨s.1, by omega⟩
      (channelComplementWalk hN s.1 (by omega) y)
  have hz : foldBitReverseRoutePrefix hN z s =
      channelComplementWalk hN s.1 (by omega) y := by
    have hz' := channelCanonicalSourceAt_vertex hN
      ⟨s.1, by omega⟩ (channelComplementWalk hN s.1 (by omega) y)
    simpa [z, channelCanonicalVertex,
      show s.1 < 2 * n by exact s.isLt] using hz'
  have hxy : foldBitReverseRoutePrefix hN x s =
      foldBitReverseRoutePrefix hN z s := by
    simpa [foldBitReverseRouteEdge, channelComplementEdge] using hstate.trans hz.symm
  have hxz : x = z := foldBitReverseRoutePrefix_injective hN s hxy
  have hbranch' : foldBitReverseRouteBranch x s =
      !(foldBitReverseRouteBranch z s) := by
    simpa [foldBitReverseRouteEdge, channelComplementEdge,
      channelComplementBranch, z] using hbranch
  rw [hxz] at hbranch'
  cases hbit : foldBitReverseRouteBranch z s <;>
    simp [hbit] at hbranch'

/-- The edges of both connector families, indexed by (family flag, source, stage): flag `true`
selects the complementary route and `false` the canonical one. -/
noncomputable def channelTwoFamilyEdge {n : ℕ} (hN : 0 < n)
    (z : Bool × ((Fin n → Bool) × Fin (2 * n))) :
    ((Fin (2 * n) × (Fin n → Bool)) × Bool) :=
  if z.1 then
    channelComplementEdge hN z.2.1 z.2.2
  else
    foldBitReverseRouteEdge hN z.2.1 z.2.2

/-- The canonical and complementary routes from all sources are together pairwise
edge-disjoint. -/
lemma channelTwoFamilyEdge_injective {n : ℕ} (hN : 0 < n) :
    Function.Injective (channelTwoFamilyEdge hN) := by
  rintro ⟨family, x, s⟩ ⟨other, y, t⟩ hedge
  cases hfamily : family <;> cases hother : other
  all_goals
    have hstage : s = t := by
      have hstage' := congrArg
        (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.1) hedge
      simpa [channelTwoFamilyEdge, foldBitReverseRouteEdge,
        channelComplementEdge, hfamily, hother] using hstage'
    cases hstage
  · have hcanonical :
        foldBitReverseRouteEdge hN x s = foldBitReverseRouteEdge hN y s := by
      simpa [channelTwoFamilyEdge, hfamily, hother] using hedge
    have hxy : (x, s) = (y, s) :=
      foldBitReverseRouteEdge_injective hN hcanonical
    cases hxy
    rfl
  · exfalso
    apply channelCanonicalEdge_ne_channelComplementEdge hN x y s
    simpa [channelTwoFamilyEdge, foldBitReverseRouteEdge,
      channelComplementEdge, hfamily, hother] using hedge
  · exfalso
    apply channelCanonicalEdge_ne_channelComplementEdge hN y x s
    simpa [channelTwoFamilyEdge, foldBitReverseRouteEdge,
      channelComplementEdge, hfamily, hother] using hedge.symm
  · have hcomplement :
        channelComplementEdge hN x s = channelComplementEdge hN y s := by
      simpa [channelTwoFamilyEdge, foldBitReverseRouteEdge,
        channelComplementEdge, hfamily, hother] using hedge
    have hxy : (x, s) = (y, s) :=
      channelComplementEdge_injective hN hcomplement
    cases hxy
    rfl

/-- For a Beneš packet `z` with route table `route`, the stage-`s` connector edge used from its
Beneš midpoint (the prefix at stage `n`), in the family selected by its middle label
`route z n`. -/
noncomputable def channelBenesMiddleEdge {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n)) :
    ((Fin (2 * n) × (Fin n → Bool)) × Bool) :=
  channelTwoFamilyEdge hN
    (route z ⟨n, by omega⟩,
      benesTwoStagePrefix hN route z ⟨n, by omega⟩, s)

/-- If the Beneš routes are pairwise edge-disjoint, so are the connector routes taken from their
midpoints. -/
lemma channelBenesMiddleEdge_injective {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2)) :
    Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      channelBenesMiddleEdge hN route z.1 z.2) := by
  rintro ⟨z, s⟩ ⟨w, t⟩ h
  have hconnector := channelTwoFamilyEdge_injective hN h
  have hstage : s = t := by
    exact congrArg
      (fun e : Bool × ((Fin n → Bool) × Fin (2 * n)) => e.2.2)
      hconnector
  subst t
  have hfamily : route z ⟨n, by omega⟩ = route w ⟨n, by omega⟩ := by
    exact congrArg
      (fun e : Bool × ((Fin n → Bool) × Fin (2 * n)) => e.1)
      hconnector
  have hprefix : benesTwoStagePrefix hN route z ⟨n, by omega⟩ =
      benesTwoStagePrefix hN route w ⟨n, by omega⟩ := by
    exact congrArg
      (fun e : Bool × ((Fin n → Bool) × Fin (2 * n)) => e.2.1)
      hconnector
  have hbenes : benesTwoRouteEdge hN route z ⟨n, by omega⟩ =
      benesTwoRouteEdge hN route w ⟨n, by omega⟩ := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hprefix
    · exact hfamily
  have hstagepack :
      (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
        benesTwoRouteEdge hN route u.1 u.2)
          (z, ⟨n, by omega⟩) =
        (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
          benesTwoRouteEdge hN route u.1 u.2)
            (w, ⟨n, by omega⟩) := by
    simpa using hbenes
  have hzw : z = w := congrArg Prod.fst (hroute hstagepack)
  exact Prod.ext hzw rfl

/-! ### A direct forward block to a prescribed word

One forward pass with labels `source q ^^ target q` carries `source` to `target`
(`forwardButterflyWordWalkFull_xor_target`). The lemmas after it compute the branch labels of the
canonical fold route as a function of the current word (`channelCanonicalBranch_sourceAt`).
-/

lemma forwardButterflyWordWalkFull_xor_target_prefix {n : ℕ} (hN : 0 < n)
    (source target : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    forwardButterflyWordWalkFull hN k hk
        (fun q => source q ^^ target q) source =
      (fun q => if q.1 < k then target q else source q) := by
  induction k with
  | zero =>
      funext q
      simp [forwardButterflyWordWalkFull]
  | succ k ih =>
      have hklt : k < n := by omega
      have hprev := ih (by omega)
      simp only [forwardButterflyWordWalkFull]
      rw [hprev]
      funext q
      by_cases hq : q = ⟨k, hklt⟩
      · subst q
        have hsource :
            (fun q => if q.1 < k then target q else source q)
                ⟨k, hklt⟩ = source ⟨k, hklt⟩ := by
          simp
        simp [butterflyCoordinateStep]
        cases hs : source ⟨k, hklt⟩ <;>
          cases ht : target ⟨k, hklt⟩ <;>
          simp
      · by_cases hqk : q.1 < k
        · have hqsucc : q.1 < k + 1 := by omega
          simp [butterflyCoordinateStep, hq, hqk, hqsucc]
        · have hqval : q.1 ≠ k := by
            intro hval
            apply hq
            apply Fin.ext
            exact hval
          have hqsucc : ¬ q.1 < k + 1 := by omega
          simp [butterflyCoordinateStep, hq, hqk, hqsucc]

lemma forwardButterflyWordWalkFull_xor_target {n : ℕ} (hN : 0 < n)
    (source target : Fin n → Bool) :
    forwardButterflyWordWalkFull hN n (by omega)
        (fun q => source q ^^ target q) source = target := by
  have hprefix := forwardButterflyWordWalkFull_xor_target_prefix
    hN source target n (by omega)
  funext q
  have hq := congrFun hprefix q
  simpa using hq

lemma channelCanonicalBranch_sourceAt_first_low {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) (v : Fin n → Bool)
    (hs : s.1 < n) (hlow : s.1 < n / 2) :
    foldBitReverseRouteBranch
        (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v) s =
      v (bitReverseIndex ⟨s.1, by omega⟩) := by
  let z := channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v
  have hz := channelCanonicalSourceAt_vertex hN ⟨s.1, by omega⟩ v
  have hprefix :
      forwardButterflyWordWalkFull hN s.1 (by omega)
          (foldLeftRightBranch z) z = v := by
    simpa [channelCanonicalVertex, foldBitReverseRoutePrefix, hs] using hz
  let r : Fin n := bitReverseIndex ⟨s.1, by omega⟩
  have hr_ge : foldHalf n ≤ r.1 :=
    bitReverseIndex_ge_foldHalf_of_lt ⟨s.1, by omega⟩ hlow
  have hs_lt_half : s.1 < foldHalf n :=
    lt_of_lt_of_le hlow (foldHalf_ge_floor n)
  have hr_not : ¬ r.1 < s.1 := by
    exact Nat.not_lt_of_ge (le_trans (le_of_lt hs_lt_half) hr_ge)
  have hcoord := congrFun hprefix r
  rw [forwardButterflyWordWalkFull_apply] at hcoord
  have hzr : z r = v r := by
    simpa [r, hr_not, foldLeftRightBranch, foldLeftBranch, hlow] using hcoord
  have hbranch :
      foldLeftRightBranch z ⟨s.1, by omega⟩ = z r := by
    have hsr :
        (bitReverseIndex ⟨s.1, by omega⟩ : Fin n) = r := by
      apply Fin.ext
      rfl
    simp [foldLeftRightBranch, foldLeftBranch, hlow, hsr]
  calc
    foldBitReverseRouteBranch
        (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v) s =
        foldBitReverseRouteBranch z s := by rfl
    _ = z r := by
      simpa [foldBitReverseRouteBranch, hs] using hbranch
    _ = v r := hzr
    _ = v (bitReverseIndex ⟨s.1, by omega⟩) := by rfl

lemma channelCanonicalBranch_sourceAt_first_high {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) (v : Fin n → Bool)
    (hs : s.1 < n) (hhigh : foldHalf n ≤ s.1) :
    foldBitReverseRouteBranch
        (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v) s =
      v (bitReverseIndex ⟨s.1, by omega⟩) := by
  let z := channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v
  have hz := channelCanonicalSourceAt_vertex hN ⟨s.1, by omega⟩ v
  have hprefix :
      forwardButterflyWordWalkFull hN s.1 (by omega)
          (foldLeftRightBranch z) z = v := by
    simpa [channelCanonicalVertex, foldBitReverseRoutePrefix, hs] using hz
  let r : Fin n := bitReverseIndex ⟨s.1, by omega⟩
  have hr_lt : r.1 < n / 2 :=
    bitReverseIndex_lt_floor_of_ge_foldHalf ⟨s.1, by omega⟩ hhigh
  have hr_lt_s : r.1 < s.1 := by
    exact lt_of_lt_of_le hr_lt (le_trans (foldHalf_ge_floor n) hhigh)
  have hrev : bitReverseIndex r = ⟨s.1, by omega⟩ := by
    apply Fin.ext
    dsimp [r, bitReverseIndex]
    omega
  have hcoord := congrFun hprefix r
  rw [forwardButterflyWordWalkFull_apply] at hcoord
  have hbranch_r :
      foldLeftRightBranch z r = z (bitReverseIndex r) := by
    simp [foldLeftRightBranch, foldLeftBranch, hr_lt]
  have hcoord_s :
      (z r ^^ foldLeftRightBranch z r) = v r := by
    calc
      (z r ^^ foldLeftRightBranch z r) =
          (if r.1 < s.1 then (z r ^^ foldLeftRightBranch z r) else z r) :=
        (ite_eq_left hr_lt_s).symm
      _ = v r := hcoord
  have hcoord' : v r = (z r ^^ z ⟨s.1, by omega⟩) := by
    calc
      v r = (z r ^^ foldLeftRightBranch z r) := hcoord_s.symm
      _ = (z r ^^ z ⟨s.1, by omega⟩) := by rw [hbranch_r, hrev]
  have hbranch :
      foldLeftRightBranch z ⟨s.1, by omega⟩ = v r := by
    have hs_not_low : ¬ s.1 < n / 2 := by
      exact Nat.not_lt_of_ge (le_trans (foldHalf_ge_floor n) hhigh)
    have hsr :
        (bitReverseIndex ⟨s.1, by omega⟩ : Fin n) = r := by
      apply Fin.ext
      rfl
    calc
      foldLeftRightBranch z ⟨s.1, by omega⟩ =
          foldLeftWord z (bitReverseIndex ⟨s.1, by omega⟩) := by
        unfold foldLeftRightBranch foldRightBranch
        rw [ite_eq_right hs_not_low, ite_eq_left hhigh]
      _ = foldLeftWord z r := by rw [hsr]
      _ = (z r ^^ z (bitReverseIndex r)) := by
        unfold foldLeftWord
        rw [ite_eq_left hr_lt]
      _ = (z r ^^ z ⟨s.1, by omega⟩) := by rw [hrev]
      _ = v r := hcoord'.symm
  calc
    foldBitReverseRouteBranch
        (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v) s =
        foldBitReverseRouteBranch z s := by rfl
    _ = foldLeftRightBranch z ⟨s.1, by omega⟩ := by
      simp [foldBitReverseRouteBranch, hs]
    _ = v r := hbranch
    _ = v (bitReverseIndex ⟨s.1, by omega⟩) := by rfl

lemma channelCanonicalBranch_sourceAt_first {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) (v : Fin n → Bool) (hs : s.1 < n) :
    foldBitReverseRouteBranch
        (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v) s =
      if s.1 < n / 2 ∨ foldHalf n ≤ s.1 then
        v (bitReverseIndex ⟨s.1, by omega⟩)
      else false := by
  by_cases hlow : s.1 < n / 2
  · simpa [hlow] using
      (channelCanonicalBranch_sourceAt_first_low hN s v hs hlow)
  · by_cases hhigh : foldHalf n ≤ s.1
    · simpa [hlow, hhigh] using
        (channelCanonicalBranch_sourceAt_first_high hN s v hs hhigh)
    · simp [foldBitReverseRouteBranch, foldLeftRightBranch,
        foldRightBranch, hs, hlow, hhigh]

lemma channelCanonicalBranch_sourceAt_second_low {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) (v : Fin n → Bool)
    (hs : n ≤ s.1) (hlow : s.1 - n < n / 2) :
    foldBitReverseRouteBranch
        (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v) s =
      v (bitReverseIndex ⟨s.1 - n, by omega⟩) := by
  let z := channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v
  have hz := channelCanonicalSourceAt_vertex hN ⟨s.1, by omega⟩ v
  have hs_not_first : ¬ s.1 < n := by omega
  let t : Fin n := ⟨s.1 - n, by omega⟩
  have hprefix :
      forwardButterflyWordWalkFull hN t.1 (by omega)
          (foldLeftBranch (foldRightWord (foldLeftWord z)))
          (forwardButterflyWordWalkFull hN n (by omega)
            (foldLeftRightBranch z) z) = v := by
    simpa [channelCanonicalVertex, foldBitReverseRoutePrefix,
      hs_not_first, t] using hz
  let r : Fin n := bitReverseIndex t
  have hr_ge : foldHalf n ≤ r.1 :=
    bitReverseIndex_ge_foldHalf_of_lt t hlow
  have ht_lt_half : t.1 < foldHalf n :=
    lt_of_lt_of_le hlow (foldHalf_ge_floor n)
  have hr_not : ¬ r.1 < t.1 := by
    exact Nat.not_lt_of_ge (le_trans (le_of_lt ht_lt_half) hr_ge)
  have hrev : bitReverseIndex r = t := by
    apply Fin.ext
    dsimp [r, bitReverseIndex]
    omega
  have hfirst :
      forwardButterflyWordWalkFull hN n (by omega)
          (foldLeftRightBranch z) z =
        foldRightWord (foldLeftWord z) :=
    forwardButterflyWordWalk_foldLeftRight hN z
  let m := forwardButterflyWordWalkFull hN n (by omega)
      (foldLeftRightBranch z) z
  have hcoord := congrFun hprefix r
  rw [forwardButterflyWordWalkFull_apply] at hcoord
  have hcoord_m : m r = v r := by
    calc
      m r = (if r.1 < t.1 then
          m r ^^ (foldLeftBranch (foldRightWord (foldLeftWord z)) r)
        else m r) := (ite_eq_right hr_not).symm
      _ = v r := by simpa [m] using hcoord
  have hr_not_left : ¬ r.1 < n / 2 := by
    exact Nat.not_lt_of_ge (le_trans (foldHalf_ge_floor n) hr_ge)
  have hleft_r : foldLeftWord z r = z r := by
    unfold foldLeftWord
    rw [ite_eq_right hr_not_left]
  have hleft_t :
      foldLeftWord z t = (z t ^^ z r) := by
    have hrt : bitReverseIndex t = r := by
      apply Fin.ext
      rfl
    unfold foldLeftWord
    rw [ite_eq_left hlow, hrt]
  have hmr : m r = (foldLeftWord z r ^^
      foldLeftWord z (bitReverseIndex r)) := by
    dsimp [m]
    rw [hfirst]
    unfold foldRightWord
    rw [ite_eq_left hr_ge]
  have hmr_t : m r = z t := by
    rw [hmr, hleft_r, hrev, hleft_t]
    cases hxr : z r <;> cases hxt : z t <;> simp
  have hbranch :
      foldLeftBranch m t = v r := by
    have htlow : t.1 < n / 2 := by
      simpa [t] using hlow
    calc
      foldLeftBranch m t = m (bitReverseIndex t) := by
        unfold foldLeftBranch
        rw [ite_eq_left htlow]
      _ = m r := by
        have hrt : bitReverseIndex t = r := by
          apply Fin.ext
          rfl
        rw [hrt]
      _ = v r := hcoord_m
  calc
    foldBitReverseRouteBranch
        (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v) s =
        foldBitReverseRouteBranch z s := by rfl
    _ = foldLeftBranch m t := by
      unfold foldBitReverseRouteBranch
      simp only [dite_eq_right hs_not_first]
      change foldLeftBranch
        (foldRightWord (foldLeftWord z)) t = foldLeftBranch m t
      rw [← hfirst]
    _ = v r := hbranch
    _ = v (bitReverseIndex ⟨s.1 - n, by omega⟩) := by rfl

lemma channelCanonicalBranch_sourceAt_second {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) (v : Fin n → Bool) (hs : n ≤ s.1) :
    foldBitReverseRouteBranch
        (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v) s =
      if s.1 - n < n / 2 then
        v (bitReverseIndex ⟨s.1 - n, by omega⟩)
      else false := by
  by_cases hlow : s.1 - n < n / 2
  · simpa [hlow] using
      (channelCanonicalBranch_sourceAt_second_low hN s v hs hlow)
  · simp [foldBitReverseRouteBranch, foldLeftBranch, hs, hlow]

lemma channelCanonicalBranch_sourceAt {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) (v : Fin n → Bool) :
    foldBitReverseRouteBranch
        (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ v) s =
      if hs : s.1 < n then
        if s.1 < n / 2 ∨ foldHalf n ≤ s.1 then
          v (bitReverseIndex ⟨s.1, by omega⟩)
        else false
      else if s.1 - n < n / 2 then
        v (bitReverseIndex ⟨s.1 - n, by omega⟩)
      else false := by
  by_cases hs : s.1 < n
  · simpa [hs] using (channelCanonicalBranch_sourceAt_first hN s v hs)
  · have hs' : n ≤ s.1 := by omega
    simpa [hs] using (channelCanonicalBranch_sourceAt_second hN s v hs')

/-! ### The fixed coordinate toggle used by the complementary endpoint

The complementary route from `x` ends at `channelHighToggle (bitReverseWord x)`, the bit
reversal followed by a flip of every coordinate `q ≥ foldHalf n`
(`channelComplementEndpoint_eq_highToggle_bitReverseWord`). This toggle is a coordinatewise
translation, so it commutes with every butterfly switch. That commutation is used to conjugate
the reversed Beneš tail of a complementary packet to a forward butterfly tail.
-/

/-- Flip every coordinate `q ≥ foldHalf n` of `x`. -/
def channelHighToggle {n : ℕ} (x : Fin n → Bool) : Fin n → Bool :=
  fun q => if foldHalf n ≤ q.1 then ! (x q) else x q

/-- The labels of the first `n` stages of the complementary route from `x`, written in terms of
`x` (`channelComplementWalk_first_eq`). -/
def channelComplementFirstBranch {n : ℕ}
    (x : Fin n → Bool) (q : Fin n) : Bool :=
  if q.1 < n / 2 then
    !(x (bitReverseIndex q))
  else if foldHalf n ≤ q.1 then
    x q ^^ x (bitReverseIndex q)
  else true

/-- The labels of the last `n` stages of the complementary route from `x`, written in terms of
`x` (`channelComplementWalk_second_eq`). -/
def channelComplementSecondBranch {n : ℕ} (x : Fin n → Bool)
    (q : Fin n) : Bool :=
  if q.1 < n / 2 then !(x q) else true

lemma channelComplementWalk_first_eq {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    channelComplementWalk hN k (by omega) x =
      forwardButterflyWordWalkFull hN k hk
        (channelComplementFirstBranch x) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k ≤ n := by omega
      rw [channelComplementWalk, forwardButterflyWordWalkFull, ih hk']
      let s : Fin (2 * n) := ⟨k, by omega⟩
      have hcanon := channelCanonicalBranch_sourceAt hN s
        (forwardButterflyWordWalkFull hN k hk'
          (channelComplementFirstBranch x) x)
      have hs : s.1 < n := by
        dsimp [s]
        omega
      have hcanon' :
          foldBitReverseRouteBranch
              (channelCanonicalSourceAt hN ⟨s.1, by omega⟩
                (forwardButterflyWordWalkFull hN k hk'
                  (channelComplementFirstBranch x) x)) s =
            if s.1 < n / 2 ∨ foldHalf n ≤ s.1 then
              (forwardButterflyWordWalkFull hN k hk'
                (channelComplementFirstBranch x) x)
                (bitReverseIndex ⟨s.1, by omega⟩)
            else false := by
        simpa [s, hs] using hcanon
      unfold channelComplementStepMap
      have hcoord_stage :
          (⟨s.1 % n, Nat.mod_lt _ hN⟩ : Fin n) = ⟨k, by omega⟩ := by
        apply Fin.ext
        simp [s, Nat.mod_eq_of_lt (show k < n by omega)]
      rw [hcoord_stage]
      dsimp [s] at hcanon' ⊢
      change butterflyCoordinateStep ⟨k, by omega⟩
          (!(foldBitReverseRouteBranch
            (channelCanonicalSourceAt hN ⟨k, by omega⟩
              (forwardButterflyWordWalkFull hN k hk'
                (channelComplementFirstBranch x) x)) ⟨k, by omega⟩))
          (forwardButterflyWordWalkFull hN k hk'
            (channelComplementFirstBranch x) x) = _
      rw [show (⟨k, by omega⟩ : Fin (2 * n)) = s by
        apply Fin.ext
        rfl]
      rw [hcanon']
      by_cases hlow : k < n / 2
      · have hbr_ge : foldHalf n ≤ (bitReverseIndex (n := n) ⟨k, by omega⟩).1 := by
          simp only [bitReverseIndex, Fin.val_mk]
          have h := bitReverseIndex_ge_foldHalf_of_lt
            (⟨k, by omega⟩ : Fin n) hlow
          simpa [bitReverseIndex] using h
        have hbr_not : ¬ (bitReverseIndex (n := n) ⟨k, by omega⟩).1 < k := by
          simp only [bitReverseIndex, Fin.val_mk]
          exact Nat.not_lt_of_ge
            (le_trans (le_of_lt (lt_of_lt_of_le hlow (foldHalf_ge_floor n))) hbr_ge)
        rw [forwardButterflyWordWalkFull_apply]
        simp [channelComplementFirstBranch, hlow, hbr_not]
      · by_cases hhigh : foldHalf n ≤ k
        · have hbr_lt : (bitReverseIndex (n := n) ⟨k, by omega⟩).1 < n / 2 := by
            simp only [bitReverseIndex, Fin.val_mk]
            have h := bitReverseIndex_lt_floor_of_ge_foldHalf
              (⟨k, by omega⟩ : Fin n) hhigh
            simpa [bitReverseIndex] using h
          have hbr_lt_k : (bitReverseIndex (n := n) ⟨k, by omega⟩).1 < k := by
            simp only [bitReverseIndex, Fin.val_mk]
            exact lt_of_lt_of_le hbr_lt (le_trans (foldHalf_ge_floor n) hhigh)
          rw [forwardButterflyWordWalkFull_apply]
          have hbrbr :
              bitReverseIndex (bitReverseIndex (n := n) ⟨k, by omega⟩) =
                ⟨k, by omega⟩ :=
            bitReverseIndex_involutive ⟨k, by omega⟩
          simp [channelComplementFirstBranch, hlow, hhigh, hbr_lt,
            hbr_lt_k, hbrbr]
          have hbool :
              (x (bitReverseIndex ⟨k, by omega⟩) != x ⟨k, by omega⟩) =
                (x ⟨k, by omega⟩ ^^ x (bitReverseIndex ⟨k, by omega⟩)) := by
            cases hxk : x ⟨k, by omega⟩ <;>
              cases hxbr : x (bitReverseIndex ⟨k, by omega⟩) <;>
                simp only [Bool.bne_true, Bool.bne_false, Bool.not_false, Bool.bne_false]
          rw [hbool]
        · have hmid : k < foldHalf n := by omega
          simp [channelComplementFirstBranch, hlow, hhigh]

lemma channelComplementWalk_first_endpoint {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) :
    channelComplementWalk hN n (by omega) x =
      fun q =>
        if q.1 < n / 2 then
          x q ^^ !(x (bitReverseIndex q))
        else if foldHalf n ≤ q.1 then
          x (bitReverseIndex q)
        else ! (x q) := by
  rw [channelComplementWalk_first_eq hN x n (by omega)]
  funext q
  rw [forwardButterflyWordWalkFull_apply]
  simp only [q.isLt, ↓reduceIte]
  by_cases hlow : q.1 < n / 2
  · simp [channelComplementFirstBranch, hlow]
  · by_cases hhigh : foldHalf n ≤ q.1
    · have hq_lt : q.1 < n := q.isLt
      have hbr_lt : (bitReverseIndex q).1 < n / 2 :=
        bitReverseIndex_lt_floor_of_ge_foldHalf q hhigh
      have hbrbr := bitReverseIndex_involutive q
      simp [channelComplementFirstBranch, hlow, hhigh]
    · simp [channelComplementFirstBranch, hlow, hhigh]

lemma channelComplementWalk_second_eq {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    channelComplementWalk hN (n + k) (by omega) x =
      forwardButterflyWordWalkFull hN k hk
        (channelComplementSecondBranch x)
        (channelComplementWalk hN n (by omega) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k ≤ n := by omega
      change channelComplementStepMap hN ⟨n + k, by omega⟩
          (channelComplementWalk hN (n + k) (by omega) x) =
        butterflyCoordinateStep ⟨k, by omega⟩
          (channelComplementSecondBranch x ⟨k, by omega⟩)
          (forwardButterflyWordWalkFull hN k hk'
            (channelComplementSecondBranch x)
            (channelComplementWalk hN n (by omega) x))
      rw [ih hk']
      let s : Fin (2 * n) := ⟨n + k, by omega⟩
      let m : Fin n → Bool := channelComplementWalk hN n (by omega) x
      let y : Fin n → Bool :=
        forwardButterflyWordWalkFull hN k hk'
          (channelComplementSecondBranch x) m
      have hcanon := channelCanonicalBranch_sourceAt_second hN s y (by
        dsimp [s]
        omega)
      have hcanon' :
          foldBitReverseRouteBranch
              (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ y) s =
            if s.1 - n < n / 2 then
              y (bitReverseIndex ⟨s.1 - n, by omega⟩)
            else false := by
        simpa using hcanon
      unfold channelComplementStepMap
      have hcoord_stage :
          (⟨s.1 % n, Nat.mod_lt _ hN⟩ : Fin n) = ⟨k, by omega⟩ := by
        apply Fin.ext
        simp [s, Nat.mod_eq_of_lt (show k < n by omega)]
      rw [hcoord_stage]
      dsimp [s] at hcanon' ⊢
      change butterflyCoordinateStep ⟨k, by omega⟩
          (!(foldBitReverseRouteBranch
            (channelCanonicalSourceAt hN ⟨s.1, by omega⟩ y) s)) y = _
      rw [hcanon']
      by_cases hlow : k < n / 2
      · have hbr_ge : foldHalf n ≤ (bitReverseIndex (n := n) ⟨k, by omega⟩).1 := by
          simp only [bitReverseIndex, Fin.val_mk]
          have h := bitReverseIndex_ge_foldHalf_of_lt
            (⟨k, by omega⟩ : Fin n) hlow
          simpa [bitReverseIndex] using h
        have hbr_not : ¬ (bitReverseIndex (n := n) ⟨k, by omega⟩).1 < k := by
          simp only [bitReverseIndex, Fin.val_mk]
          exact Nat.not_lt_of_ge
            (le_trans (le_of_lt (lt_of_lt_of_le hlow (foldHalf_ge_floor n))) hbr_ge)
        have hbr_not_floor :
            ¬ (bitReverseIndex (n := n) ⟨k, by omega⟩).1 < n / 2 := by
          simp only [bitReverseIndex, Fin.val_mk]
          exact Nat.not_lt_of_ge
            (le_trans (foldHalf_ge_floor n) hbr_ge)
        have hm_endpoint :=
          congrFun (channelComplementWalk_first_endpoint hN x)
            (bitReverseIndex ⟨k, by omega⟩)
        have hm_br :
            m (bitReverseIndex ⟨k, by omega⟩) = x ⟨k, by omega⟩ := by
          simpa [m, hbr_ge, hbr_not_floor,
            bitReverseIndex_involutive] using hm_endpoint
        have hy_br :
            y (bitReverseIndex ⟨k, by omega⟩) = x ⟨k, by omega⟩ := by
          dsimp [y]
          rw [forwardButterflyWordWalkFull_apply]
          simp [hbr_not, hm_br]
        simp [y, m, channelComplementSecondBranch, hlow, hy_br]
      · simp [y, m, channelComplementSecondBranch, hlow]

lemma channelComplementWalk_nat_congr {n : ℕ} (hN : 0 < n)
    {k l : ℕ} (hkl : k = l) (hk : k ≤ 2 * n) (hl : l ≤ 2 * n)
    (x : Fin n → Bool) :
    channelComplementWalk hN k hk x = channelComplementWalk hN l hl x := by
  subst l
  rfl

/-- The complementary route from `x` ends at `bitReverseWord x` with every coordinate
`q ≥ foldHalf n` flipped. -/
lemma channelComplementEndpoint_eq_highToggle_bitReverseWord {n : ℕ}
    (hN : 0 < n) (x : Fin n → Bool) :
    channelComplementEndpoint hN x =
      channelHighToggle (bitReverseWord x) := by
  have hsecond := channelComplementWalk_second_eq hN x n (by omega)
  have hwalk :
      channelComplementWalk hN (2 * n) (by omega) x =
        forwardButterflyWordWalkFull hN n (by omega)
          (channelComplementSecondBranch x)
          (channelComplementWalk hN n (by omega) x) := by
    have hnat : 2 * n = n + n := by
      exact two_mul n
    calc
        channelComplementWalk hN (2 * n) (by omega) x =
          channelComplementWalk hN (n + n) (by omega) x :=
        channelComplementWalk_nat_congr hN hnat (by omega) (by omega) x
      _ = _ := hsecond
  unfold channelComplementEndpoint
  rw [hwalk]
  funext q
  rw [forwardButterflyWordWalkFull_apply]
  have hfirst := congrFun (channelComplementWalk_first_endpoint hN x) q
  by_cases hlow : q.1 < n / 2
  · have hhigh : ¬ foldHalf n ≤ q.1 := by
      exact Nat.not_le_of_gt (lt_of_lt_of_le hlow (foldHalf_ge_floor n))
    rw [hfirst]
    simp [channelHighToggle, bitReverseWord, channelComplementSecondBranch,
      hlow, hhigh]
    cases hq : x q <;>
      cases hbr : x (bitReverseIndex q) <;>
        simp only [Bool.bne_true, Bool.bne_false, Bool.not_false, bne_self_eq_false]
  · by_cases hhigh : foldHalf n ≤ q.1
    · rw [hfirst]
      simp [channelHighToggle, bitReverseWord, channelComplementSecondBranch,
        hlow, hhigh]
    · have hq_fold : q.1 < foldHalf n := Nat.lt_of_not_ge hhigh
      have hbr_self : bitReverseIndex q = q := by
        apply Fin.ext
        dsimp [bitReverseIndex]
        rcases foldHalf_eq_floor_or_succ n with hhalf | hhalf
        · rw [hhalf] at hq_fold
          omega
        · rw [hhalf] at hq_fold
          have hhalf' : (n + 1) / 2 = n / 2 + 1 := by
            simpa [foldHalf] using hhalf
          rw [← hhalf'] at hq_fold
          omega
      rw [hfirst]
      simp [channelHighToggle, bitReverseWord, channelComplementSecondBranch,
        hlow, hhigh, hbr_self]

lemma channelHighToggle_injective {n : ℕ} :
    Function.Injective (channelHighToggle (n := n)) := by
  intro x y hxy
  funext q
  have hq := congrFun hxy q
  by_cases hhigh : foldHalf n ≤ q.1
  · cases hx : x q <;> cases hy : y q <;>
      simp [channelHighToggle, hhigh, hx, hy] at hq ⊢
  · simpa [channelHighToggle, hhigh] using hq

lemma channelHighToggle_involutive {n : ℕ} (x : Fin n → Bool) :
    channelHighToggle (channelHighToggle x) = x := by
  funext q
  by_cases hhigh : foldHalf n ≤ q.1
  · cases hx : x q <;> simp [channelHighToggle, hhigh, hx]
  · simp [channelHighToggle, hhigh]

lemma channelHighToggle_butterflyCoordinateStep {n : ℕ}
    (c : Fin n) (b : Bool) (x : Fin n → Bool) :
    channelHighToggle (butterflyCoordinateStep c b x) =
      butterflyCoordinateStep c b (channelHighToggle x) := by
  funext q
  by_cases hq : q = c
  · subst q
    by_cases hhigh : foldHalf n ≤ c.1
    · cases hx : x c <;> cases hb : b <;>
        simp [channelHighToggle, butterflyCoordinateStep, hhigh, hx]
    · cases hx : x c <;> cases hb : b <;>
        simp [channelHighToggle, butterflyCoordinateStep, hhigh, hx]
  · by_cases hhigh : foldHalf n ≤ q.1
    · simp [channelHighToggle, butterflyCoordinateStep, hq, hhigh]
    · simp [channelHighToggle, butterflyCoordinateStep, hq, hhigh]

lemma channelHighToggle_forwardButterflyWordWalk {n : ℕ}
    (hN : 0 < n) (k : ℕ) (hk : k ≤ n) (branch : Fin k → Bool)
    (x : Fin n → Bool) :
    channelHighToggle
        (forwardButterflyWordWalk hN k hk branch x) =
      forwardButterflyWordWalk hN k hk branch (channelHighToggle x) := by
  revert hk branch x
  induction k with
  | zero =>
      intro hk branch x
      rfl
  | succ k ih =>
      intro hk branch x
      simp only [forwardButterflyWordWalk]
      rw [channelHighToggle_butterflyCoordinateStep]
      exact congrArg (fun y =>
        butterflyCoordinateStep ⟨k, by omega⟩ (branch ⟨k, by omega⟩) y)
        (ih (by omega) (fun i => branch i.castSucc) x)

lemma forwardButterflyWordWalkFull_channelComplementEndpoint {n : ℕ}
    (hN : 0 < n) (branch : Fin n → Bool) (x : Fin n → Bool) :
    forwardButterflyWordWalkFull hN n (by omega) branch
        (channelComplementEndpoint hN x) =
      channelHighToggle
        (forwardButterflyWordWalkFull hN n (by omega) branch
          (bitReverseWord x)) := by
  rw [channelComplementEndpoint_eq_highToggle_bitReverseWord hN x]
  rw [forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk hN n
    (by omega) branch]
  rw [forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk hN n
    (by omega) branch]
  exact (channelHighToggle_forwardButterflyWordWalk hN n (by omega)
    (fun i : Fin n => branch ⟨i.1, by omega⟩) (bitReverseWord x)).symm

/-- Branch labels with every coordinate `q ≥ foldHalf n` negated. A full forward pass with these
labels from `channelHighToggle source` ends where the original labels end from `source`
(`forwardButterflyWordWalkFull_highToggleBranch`). -/
def channelHighToggleBranch {n : ℕ} (branch : Fin n → Bool) : Fin n → Bool :=
  fun q => if foldHalf n ≤ q.1 then !(branch q) else branch q

lemma forwardButterflyWordWalkFull_eq_xor_source_branch {n : ℕ}
    (hN : 0 < n) (branch : Fin n → Bool) (source : Fin n → Bool) :
    forwardButterflyWordWalkFull hN n (by omega) branch source =
      (fun q => source q ^^ branch q) := by
  let target : Fin n → Bool := fun q => source q ^^ branch q
  have hbranch : (fun q => source q ^^ target q) = branch := by
    funext q
    simp [target]
  have htarget := forwardButterflyWordWalkFull_xor_target hN source target
  rw [hbranch] at htarget
  simpa [target] using htarget

lemma forwardButterflyWordWalkFull_highToggleBranch {n : ℕ}
    (hN : 0 < n) (branch : Fin n → Bool) (source : Fin n → Bool) :
    forwardButterflyWordWalkFull hN n (by omega)
        (channelHighToggleBranch branch) (channelHighToggle source) =
      forwardButterflyWordWalkFull hN n (by omega) branch source := by
  have hleft := forwardButterflyWordWalkFull_eq_xor_source_branch hN
    (channelHighToggleBranch branch) (channelHighToggle source)
  have hright := forwardButterflyWordWalkFull_eq_xor_source_branch hN
    branch source
  rw [hleft, hright]
  funext q
  by_cases hhigh : foldHalf n ≤ q.1
  · simp [channelHighToggleBranch, channelHighToggle, hhigh]
  · simp [channelHighToggleBranch, channelHighToggle, hhigh]

/-- The endpoint of the four-forward simulation for Beneš packet `z`: the connector from the
Beneš midpoint (canonical, ending at its bit reversal, when the middle label `route z n` is
`false`; complementary otherwise), followed by a forward pass with the second-half labels,
negated on the high coordinates for the complementary family. -/
noncomputable def channelFourForwardEndpoint {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) : Fin n → Bool :=
  let midpoint := benesTwoStagePrefix hN route z ⟨n, by omega⟩
  let family := route z ⟨n, by omega⟩
  let secondBranch : Fin n → Bool := fun i => route z ⟨n + i.1, by omega⟩
  let connectorEndpoint :=
    if family then channelComplementEndpoint hN midpoint
    else bitReverseWord midpoint
  let finalBranch := if family then channelHighToggleBranch secondBranch else secondBranch
  forwardButterflyWordWalkFull hN n (by omega) finalBranch connectorEndpoint

/-- With either connector family, the four-forward simulation of a Beneš packet ends at the bit
reversal of its Beneš endpoint. -/
lemma channelFourForwardEndpoint_eq_bitReverse_benesTwoStageWalk {n : ℕ}
    (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) :
    channelFourForwardEndpoint hN route z =
      bitReverseWord
        (benesTwoStageWalk hN (2 * n) (by omega) (route z) z.1) := by
  let firstBranch : Fin n → Bool := fun i => route z ⟨i.1, by omega⟩
  let secondBranch : Fin n → Bool := fun i => route z ⟨n + i.1, by omega⟩
  let midpoint := benesTwoStagePrefix hN route z ⟨n, by omega⟩
  have hfirstfull :
      forwardButterflyWordWalkFull hN n (by omega) firstBranch z.1 =
        forwardButterflyWordWalk hN n (by omega)
          (fun i : Fin n => firstBranch ⟨i.1, by omega⟩) z.1 :=
    forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk hN n
      (by omega) firstBranch z.1
  have hsecondfull (v : Fin n → Bool) :
      forwardButterflyWordWalkFull hN n (by omega) secondBranch v =
        forwardButterflyWordWalk hN n (by omega)
          (fun i : Fin n => secondBranch ⟨i.1, by omega⟩) v :=
    forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk hN n
      (by omega) secondBranch v
  have hmidpoint : midpoint =
      forwardButterflyWordWalk hN n (by omega)
        (fun i : Fin n => firstBranch ⟨i.1, by omega⟩) z.1 := by
    have hprefix := benesTwoStageWalk_prefix_forward hN n (by omega)
      (fun i : Fin n => route z ⟨i.1, by omega⟩) z.1
    simpa [midpoint, benesTwoStagePrefix, firstBranch] using hprefix
  have hbenes := benesTwoStageWalk_bitReverse hN (route z) z.1
  have hcanonical :
      forwardButterflyWordWalkFull hN n (by omega) secondBranch
          (bitReverseWord midpoint) =
        bitReverseWord
          (benesTwoStageWalk hN (2 * n) (by omega) (route z) z.1) := by
    calc
      forwardButterflyWordWalkFull hN n (by omega) secondBranch
          (bitReverseWord midpoint) =
          forwardButterflyWordWalk hN n (by omega)
            (fun i : Fin n => secondBranch ⟨i.1, by omega⟩)
            (bitReverseWord midpoint) := hsecondfull _
      _ = forwardButterflyWordWalk hN n (by omega)
            (fun i : Fin n => route z ⟨n + i.1, by omega⟩)
            (bitReverseWord
              (forwardButterflyWordWalk hN n (by omega)
                (fun i : Fin n => route z ⟨i.1, by omega⟩) z.1)) := by
        rw [hmidpoint]
      _ = bitReverseWord
          (benesTwoStageWalk hN (2 * n) (by omega) (route z) z.1) :=
        hbenes.symm
  let family := route z ⟨n, by omega⟩
  let connectorEndpoint :=
    if family then channelComplementEndpoint hN midpoint
    else bitReverseWord midpoint
  let finalBranch := if family then channelHighToggleBranch secondBranch else secondBranch
  change forwardButterflyWordWalkFull hN n (by omega) finalBranch connectorEndpoint = _
  by_cases hfamily : family
  · simp only [finalBranch, connectorEndpoint, hfamily]
    have hcomp := forwardButterflyWordWalkFull_highToggleBranch hN secondBranch
      (bitReverseWord midpoint)
    have hend := channelComplementEndpoint_eq_highToggle_bitReverseWord hN midpoint
    rw [hend]
    exact hcomp.trans hcanonical
  · simp only [finalBranch, connectorEndpoint, hfamily]
    exact hcanonical

/-- The edge used at stage `k` of the final forward pass of packet `z` after the canonical
connector: Beneš stage `n + k`, the word reached from the bit reversal of the Beneš midpoint after
`k` switches, and the label `route z (n + k)`. By
`channelCanonicalFinalPrefix_eq_bitReverse_benesTwoStagePrefix` that word is the bit reversal of
the Beneš prefix at stage `n + k`. -/
noncomputable def channelCanonicalFinalEdge {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) :
    ((Fin (2 * n) × (Fin n → Bool)) × Bool) :=
  ((⟨n + k.1, by omega⟩,
      forwardButterflyWordWalkFull hN k.1 (by omega)
        (fun i : Fin n => route z ⟨n + i.1, by omega⟩)
        (bitReverseWord
          (benesTwoStagePrefix hN route z ⟨n, by omega⟩))),
    route z ⟨n + k.1, by omega⟩)

lemma channelCanonicalFinalPrefix_eq_bitReverse_benesTwoStagePrefix {n : ℕ}
    (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) :
    forwardButterflyWordWalkFull hN k.1 (by omega)
        (fun i : Fin n => route z ⟨n + i.1, by omega⟩)
        (bitReverseWord
          (benesTwoStagePrefix hN route z ⟨n, by omega⟩)) =
      bitReverseWord
        (benesTwoStagePrefix hN route z ⟨n + k.1, by omega⟩) := by
  let firstBranch : Fin n → Bool := fun i => route z ⟨i.1, by omega⟩
  let secondBranch : Fin n → Bool := fun i => route z ⟨n + i.1, by omega⟩
  let secondPrefixBranch : Fin k.1 → Bool :=
    fun i => secondBranch ⟨i.1, by omega⟩
  have hmidpoint : benesTwoStagePrefix hN route z ⟨n, by omega⟩ =
      forwardButterflyWordWalk hN n (by omega) firstBranch z.1 := by
    simpa [benesTwoStagePrefix, firstBranch] using
      benesTwoStageWalk_prefix_forward hN n (by omega)
        (fun i : Fin n => route z ⟨i.1, by omega⟩) z.1
  have hsplit := benesTwoStageWalk_split hN k.1 (by omega)
    (fun i : Fin (n + k.1) => route z ⟨i.1, by omega⟩) z.1
  have hsplit' : benesTwoStagePrefix hN route z ⟨n + k.1, by omega⟩ =
      reverseButterflyWordWalk hN k.1 (by omega) secondPrefixBranch
        (forwardButterflyWordWalk hN n (by omega) firstBranch z.1) := by
    simpa [benesTwoStagePrefix, firstBranch, secondBranch, secondPrefixBranch] using hsplit
  calc
    forwardButterflyWordWalkFull hN k.1 (by omega) secondBranch
        (bitReverseWord
          (benesTwoStagePrefix hN route z ⟨n, by omega⟩)) =
        forwardButterflyWordWalk hN k.1 (by omega) secondPrefixBranch
          (bitReverseWord
            (benesTwoStagePrefix hN route z ⟨n, by omega⟩)) :=
      by
        simpa [secondPrefixBranch] using
          (forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk hN k.1
            (by omega) secondBranch
            (bitReverseWord
              (benesTwoStagePrefix hN route z ⟨n, by omega⟩)))
    _ = bitReverseWord
        (reverseButterflyWordWalk hN k.1 (by omega) secondPrefixBranch
          (benesTwoStagePrefix hN route z ⟨n, by omega⟩)) := by
      rw [hmidpoint]
      exact (reverseButterflyWordWalk_bitReverse hN k.1 (by omega)
        secondPrefixBranch (forwardButterflyWordWalk hN n (by omega)
          firstBranch z.1)).symm
    _ = bitReverseWord
        (benesTwoStagePrefix hN route z ⟨n + k.1, by omega⟩) := by
      rw [hsplit', hmidpoint]

/-- If the Beneš routes are pairwise edge-disjoint, so are the final forward passes after the
canonical connector. -/
lemma channelCanonicalFinalEdge_injective {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2)) :
    Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin n =>
      channelCanonicalFinalEdge hN route z.1 z.2) := by
  rintro ⟨z, k⟩ ⟨w, l⟩ h
  have hstage : k = l := by
    have hstage' := congrArg
      (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.1) h
    apply Fin.ext
    simpa [channelCanonicalFinalEdge] using congrArg Fin.val hstage'
  subst l
  have hvertex := congrArg
    (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.2) h
  have hbranch := congrArg
    (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.2) h
  have hprefix : benesTwoStagePrefix hN route z ⟨n + k.1, by omega⟩ =
      benesTwoStagePrefix hN route w ⟨n + k.1, by omega⟩ := by
    have hvertex' :
        bitReverseWord
            (benesTwoStagePrefix hN route z ⟨n + k.1, by omega⟩) =
          bitReverseWord
            (benesTwoStagePrefix hN route w ⟨n + k.1, by omega⟩) := by
      rw [← channelCanonicalFinalPrefix_eq_bitReverse_benesTwoStagePrefix
        hN route z k, ← channelCanonicalFinalPrefix_eq_bitReverse_benesTwoStagePrefix
        hN route w k]
      simpa [channelCanonicalFinalEdge] using hvertex
    have hvertex'' := congrArg (bitReverseWord) hvertex'
    simpa only [bitReverseWord_involutive] using hvertex''
  have hbenes : benesTwoRouteEdge hN route z ⟨n + k.1, by omega⟩ =
      benesTwoRouteEdge hN route w ⟨n + k.1, by omega⟩ := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hprefix
    · change route z ⟨n + k.1, by omega⟩ = route w ⟨n + k.1, by omega⟩
      simpa [channelCanonicalFinalEdge] using hbranch
  have hzw : z = w := by
    have hpack := hroute (show
        (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
          benesTwoRouteEdge hN route u.1 u.2)
          (z, ⟨n + k.1, by omega⟩) =
        (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
          benesTwoRouteEdge hN route u.1 u.2)
          (w, ⟨n + k.1, by omega⟩) from hbenes)
    exact congrArg Prod.fst hpack
  exact Prod.ext hzw rfl

/-- Flip every coordinate `q` of `x` with `k ≤ q` and `foldHalf n ≤ q`. -/
def channelFinalPartialToggle {n : ℕ} (k : ℕ) (x : Fin n → Bool) : Fin n → Bool :=
  fun q => if k ≤ q.1 ∧ foldHalf n ≤ q.1 then !(x q) else x q

lemma channelFinalPartialToggle_injective {n : ℕ} (k : ℕ) :
    Function.Injective (channelFinalPartialToggle (n := n) k) := by
  intro x y hxy
  funext q
  have hq := congrFun hxy q
  by_cases htoggle : k ≤ q.1 ∧ foldHalf n ≤ q.1
  · cases hx : x q <;> cases hy : y q <;>
      simp [channelFinalPartialToggle, htoggle, hx, hy] at hq ⊢
  · simpa [channelFinalPartialToggle, htoggle] using hq

lemma forwardButterflyWordWalkFull_highToggleBranch_prefix {n : ℕ} (hN : 0 < n)
    (k : ℕ) (hk : k ≤ n) (branch source : Fin n → Bool) :
    forwardButterflyWordWalkFull hN k hk
        (channelHighToggleBranch branch) (channelHighToggle source) =
      channelFinalPartialToggle k
        (forwardButterflyWordWalkFull hN k hk branch source) := by
  let target : Fin n → Bool := fun q => source q ^^ branch q
  have hbranch : (fun q => source q ^^ target q) = branch := by
    funext q
    simp [target]
  have hcanonical := forwardButterflyWordWalkFull_xor_target_prefix hN
    source target k hk
  rw [hbranch] at hcanonical
  have hbranch' :
      (fun q => channelHighToggle source q ^^ target q) =
        channelHighToggleBranch branch := by
    funext q
    by_cases hhigh : foldHalf n ≤ q.1
    · cases hs : source q <;> cases hb : branch q <;>
        simp [channelHighToggle, channelHighToggleBranch, target, hhigh,
          hs, hb]
    · simp [channelHighToggle, channelHighToggleBranch, target, hhigh]
  have hcomplement := forwardButterflyWordWalkFull_xor_target_prefix hN
    (channelHighToggle source) target k hk
  rw [hbranch'] at hcomplement
  funext q
  have hcanonical_q := congrFun hcanonical q
  have hcomplement_q := congrFun hcomplement q
  by_cases hbefore : q.1 < k
  · have hnot : ¬ (k ≤ q.1 ∧ foldHalf n ≤ q.1) := by omega
    have hcanonical_before :
        forwardButterflyWordWalkFull hN k hk branch source q = target q := by
      simpa [hbefore] using hcanonical_q
    have hcomplement_before :
        forwardButterflyWordWalkFull hN k hk
            (channelHighToggleBranch branch) (channelHighToggle source) q =
          target q := by
      simpa [hbefore] using hcomplement_q
    simpa [channelFinalPartialToggle, hbefore, hnot] using
      hcomplement_before.trans hcanonical_before.symm
  · have hafter : k ≤ q.1 := Nat.le_of_not_gt hbefore
    by_cases hhigh : foldHalf n ≤ q.1
    ·
      have hcanonical_after :
          forwardButterflyWordWalkFull hN k hk branch source q = source q := by
        simpa [hbefore] using hcanonical_q
      have hcomplement_after :
          forwardButterflyWordWalkFull hN k hk
              (channelHighToggleBranch branch) (channelHighToggle source) q =
            Bool.not (source q) := by
        simpa [hbefore, channelHighToggle, hhigh] using hcomplement_q
      have hneg :
          Bool.not (source q) =
            Bool.not (forwardButterflyWordWalkFull hN k hk branch source q) :=
        congrArg Bool.not hcanonical_after.symm
      simpa [channelFinalPartialToggle, hbefore, hafter, hhigh] using
        hcomplement_after.trans hneg
    ·
      have hcanonical_after :
          forwardButterflyWordWalkFull hN k hk branch source q = source q := by
        simpa [hbefore] using hcanonical_q
      have hcomplement_after :
          forwardButterflyWordWalkFull hN k hk
              (channelHighToggleBranch branch) (channelHighToggle source) q =
            source q := by
        simpa [hbefore, channelHighToggle, hhigh] using hcomplement_q
      have hnot : ¬ (k ≤ q.1 ∧ foldHalf n ≤ q.1) := by omega
      simpa [channelFinalPartialToggle, hbefore, hafter, hhigh, hnot] using
        hcomplement_after.trans hcanonical_after.symm

lemma forwardButterflyWordWalkFull_highToggleBranch_prefix_channelComplementEndpoint
    {n : ℕ} (hN : 0 < n) (k : Fin n)
    (branch : Fin n → Bool) (x : Fin n → Bool) :
    forwardButterflyWordWalkFull hN k.1 (by omega)
        (channelHighToggleBranch branch) (channelComplementEndpoint hN x) =
      channelFinalPartialToggle k.1
        (forwardButterflyWordWalkFull hN k.1 (by omega) branch
          (bitReverseWord x)) := by
  rw [channelComplementEndpoint_eq_highToggle_bitReverseWord hN x]
  exact forwardButterflyWordWalkFull_highToggleBranch_prefix hN k.1
    (by omega) branch (bitReverseWord x)

/-- The edge used at stage `k` of the final forward pass of packet `z` after the complementary
connector: Beneš stage `n + k`, the current word, and the second-half label negated on the high
coordinates. -/
noncomputable def channelComplementFinalEdge {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (k : Fin n) :
    ((Fin (2 * n) × (Fin n → Bool)) × Bool) :=
  ((⟨n + k.1, by omega⟩,
      forwardButterflyWordWalkFull hN k.1 (by omega)
        (channelHighToggleBranch (fun i : Fin n =>
          route z ⟨n + i.1, by omega⟩))
        (channelComplementEndpoint hN
          (benesTwoStagePrefix hN route z ⟨n, by omega⟩))),
    channelHighToggleBranch (fun i : Fin n =>
      route z ⟨n + i.1, by omega⟩) ⟨k.1, by omega⟩)

/-- If the Beneš routes are pairwise edge-disjoint, so are the final forward passes after the
complementary connector. -/
lemma channelComplementFinalEdge_injective {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hroute : Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN route z.1 z.2)) :
    Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin n =>
      channelComplementFinalEdge hN route z.1 z.2) := by
  rintro ⟨z, k⟩ ⟨w, l⟩ h
  have hstage : k = l := by
    have hstage' := congrArg
      (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.1) h
    apply Fin.ext
    simpa [channelComplementFinalEdge] using congrArg Fin.val hstage'
  subst l
  have hvertex := congrArg
    (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.2) h
  have hbranch := congrArg
    (fun e : ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.2) h
  let zBranch : Fin n → Bool := fun i => route z ⟨n + i.1, by omega⟩
  let wBranch : Fin n → Bool := fun i => route w ⟨n + i.1, by omega⟩
  have hpartial :
      channelFinalPartialToggle k.1
          (forwardButterflyWordWalkFull hN k.1 (by omega) zBranch
            (bitReverseWord (benesTwoStagePrefix hN route z ⟨n, by omega⟩))) =
        channelFinalPartialToggle k.1
          (forwardButterflyWordWalkFull hN k.1 (by omega) wBranch
            (bitReverseWord (benesTwoStagePrefix hN route w ⟨n, by omega⟩))) := by
    rw [← forwardButterflyWordWalkFull_highToggleBranch_prefix_channelComplementEndpoint
      hN k zBranch (benesTwoStagePrefix hN route z ⟨n, by omega⟩),
      ← forwardButterflyWordWalkFull_highToggleBranch_prefix_channelComplementEndpoint
        hN k wBranch (benesTwoStagePrefix hN route w ⟨n, by omega⟩)]
    simpa [channelComplementFinalEdge, zBranch, wBranch] using hvertex
  have hcanonical :
      forwardButterflyWordWalkFull hN k.1 (by omega) zBranch
          (bitReverseWord (benesTwoStagePrefix hN route z ⟨n, by omega⟩)) =
        forwardButterflyWordWalkFull hN k.1 (by omega) wBranch
          (bitReverseWord (benesTwoStagePrefix hN route w ⟨n, by omega⟩)) :=
    channelFinalPartialToggle_injective k.1 hpartial
  have hprefix : benesTwoStagePrefix hN route z ⟨n + k.1, by omega⟩ =
      benesTwoStagePrefix hN route w ⟨n + k.1, by omega⟩ := by
    have hreverse :
        bitReverseWord (benesTwoStagePrefix hN route z ⟨n + k.1, by omega⟩) =
          bitReverseWord (benesTwoStagePrefix hN route w ⟨n + k.1, by omega⟩) := by
      rw [← channelCanonicalFinalPrefix_eq_bitReverse_benesTwoStagePrefix
        hN route z k, ← channelCanonicalFinalPrefix_eq_bitReverse_benesTwoStagePrefix
        hN route w k]
      simpa [zBranch, wBranch] using hcanonical
    have hreverse' := congrArg (bitReverseWord) hreverse
    simpa only [bitReverseWord_involutive] using hreverse'
  have hroutebranch : route z ⟨n + k.1, by omega⟩ =
      route w ⟨n + k.1, by omega⟩ := by
    have hbranch' : channelHighToggleBranch zBranch ⟨k.1, by omega⟩ =
        channelHighToggleBranch wBranch ⟨k.1, by omega⟩ := by
      simpa [channelComplementFinalEdge, zBranch, wBranch] using hbranch
    by_cases hhigh : foldHalf n ≤ k.1
    · cases hz : route z ⟨n + k.1, by omega⟩ <;>
        cases hw : route w ⟨n + k.1, by omega⟩ <;>
          simp [channelHighToggleBranch, zBranch, wBranch, hhigh, hz, hw] at hbranch' ⊢
    · simpa [channelHighToggleBranch, zBranch, wBranch, hhigh] using hbranch'
  have hbenes : benesTwoRouteEdge hN route z ⟨n + k.1, by omega⟩ =
      benesTwoRouteEdge hN route w ⟨n + k.1, by omega⟩ := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hprefix
    · exact hroutebranch
  have hzw : z = w := by
    have hpack := hroute (show
        (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
          benesTwoRouteEdge hN route u.1 u.2)
          (z, ⟨n + k.1, by omega⟩) =
        (fun u : ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
          benesTwoRouteEdge hN route u.1 u.2)
          (w, ⟨n + k.1, by omega⟩) from hbenes)
    exact congrArg Prod.fst hpack
  exact Prod.ext hzw rfl

lemma channelHighToggle_bitReverseWord_coordinateStep {n : ℕ}
    (c : Fin n) (b : Bool) (x : Fin n → Bool) :
    channelHighToggle (bitReverseWord (butterflyCoordinateStep c b x)) =
      butterflyCoordinateStep (bitReverseIndex c) b
        (channelHighToggle (bitReverseWord x)) := by
  rw [bitReverseWord_coordinateStep c b x]
  exact channelHighToggle_butterflyCoordinateStep
    (bitReverseIndex c) b (bitReverseWord x)

/-- The high toggle of the bit reversal conjugates a reversed butterfly pass to a forward pass with
the same labels. -/
lemma channelHighToggle_reverseButterflyWordWalk_bitReverse {n : ℕ}
    (hN : 0 < n) (k : ℕ) (hk : k ≤ n) (branch : Fin k → Bool)
    (x : Fin n → Bool) :
    channelHighToggle
        (bitReverseWord (reverseButterflyWordWalk hN k hk branch x)) =
      forwardButterflyWordWalk hN k hk branch
        (channelHighToggle (bitReverseWord x)) := by
  rw [reverseButterflyWordWalk_bitReverse hN k hk branch x]
  exact channelHighToggle_forwardButterflyWordWalk hN k hk branch
    (bitReverseWord x)

end
end PCP.BGHSV04
