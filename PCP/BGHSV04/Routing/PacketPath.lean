import PCP.BGHSV04.Routing.DeBruijn.Wrapped

/-!
# The path of one packet in the wrapped de Bruijn graph (§6.1)

The elementary single-packet path of §6.1: starting at a node `v` in layer `0`, the path flips,
during the first `N` layers, the bits on which `v` and its target `w` differ, and then takes
straight edges for the remaining `4N` layers. Since the wrapped graph has `5N` layers, the path
ends at `w` back in layer `0` (`wrappedDeBruijnWalk_packet_endpoint`).

The file is about one path. Families of paths, edge-disjointness and switch settings are treated
in the other `PCP.BGHSV04.Routing` modules.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The walk in the wrapped de Bruijn graph from `start` whose `s`-th edge has label `branch s`;
`wrappedDeBruijnWalk hN hl start branch s` is the node reached after `s` steps. -/
def wrappedDeBruijnWalk {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (start : Fin l × (Fin N → ZMod 2)) (branch : ℕ → Bool) : ℕ →
    Fin l × (Fin N → ZMod 2)
  | 0 => start
  | s + 1 =>
      let prev := wrappedDeBruijnWalk hN hl start branch s
      wrappedDeBruijnNeighbor hN hl prev.1 (branch s) prev.2

/-- The edge labels of the single-packet path from `source` to `target`: at step `s < N`, flip bit
`s` exactly when `source` and `target` differ there; take the straight edge at every later step. -/
def packetBranch {N : ℕ} (source target : Fin N → ZMod 2) (s : ℕ) : Bool :=
  if hs : s < N then decide (source ⟨s, hs⟩ ≠ target ⟨s, hs⟩) else false

/-- The word reached by the single-packet path after `s ≤ N` steps: it agrees with `target` on the
first `s` bits and with `source` on the rest. -/
def packetPrefixNode {N : ℕ} (source target : Fin N → ZMod 2) (s : ℕ)
    (q : Fin N) : ZMod 2 :=
  if q.1 < s then target q else source q

lemma zmodTwo_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have ha : a.val < 2 := ZMod.val_lt a
  rcases Nat.eq_zero_or_pos a.val with ha0 | ha0
  · left
    apply ZMod.val_injective
    simp [ha0]
  · have ha1 : a.val = 1 := by omega
    right
    apply ZMod.val_injective
    simpa only [ZMod.val_one] using ha1

lemma zmodTwo_add_one_eq_of_ne {a b : ZMod 2} (h : a ≠ b) : a + 1 = b := by
  rcases zmodTwo_cases a with rfl | rfl
  · rcases zmodTwo_cases b with rfl | rfl
    · exact (h rfl).elim
    · simp
  · rcases zmodTwo_cases b with rfl | rfl
    · rw [← ZMod.natCast_self 2]
      norm_num
    · exact (h rfl).elim

lemma packetPrefixNode_step {N : ℕ}
    (source target : Fin N → ZMod 2) {s : ℕ} (hs : s < N) (q : Fin N) :
    (if packetBranch source target s then
        Function.update (packetPrefixNode source target s) ⟨s, hs⟩
          (packetPrefixNode source target s ⟨s, hs⟩ + 1) q
      else packetPrefixNode source target s q) =
      packetPrefixNode source target (s + 1) q := by
  by_cases hq : q.1 = s
  · have hqeq : q = (⟨s, hs⟩ : Fin N) := Fin.ext hq
    rw [hqeq]
    simp only [packetPrefixNode]
    by_cases hst : source ⟨s, hs⟩ = target ⟨s, hs⟩
    · simp [packetBranch, hs, hst]
    · simp [packetBranch, hs, hst, zmodTwo_add_one_eq_of_ne hst]
  · simp only [packetPrefixNode]
    have hq' : q ≠ (⟨s, hs⟩ : Fin N) := by
      intro hq'
      apply hq
      exact congrArg Fin.val hq'
    simp only [Function.update_apply, ite_eq_right hq']
    by_cases hq_lt : q.1 < s
    · have hq_succ : q.1 < s + 1 := by omega
      simp [packetPrefixNode, hq_lt, hq_succ]
    · have hq_gt : s < q.1 := by omega
      have hq_succ : ¬ q.1 < s + 1 := by omega
      simp [packetPrefixNode, hq_lt, hq_succ]

lemma wrappedDeBruijnWalk_layer
    {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (start : Fin l × (Fin N → ZMod 2)) (branch : ℕ → Bool) (s : ℕ) :
    (wrappedDeBruijnWalk hN hl start branch s).1 =
      ⟨(start.1.1 + s) % l, Nat.mod_lt _ hl⟩ := by
  induction s with
  | zero =>
      apply Fin.ext
      simp only [wrappedDeBruijnWalk]
      rw [Nat.add_zero, Nat.mod_eq_of_lt start.1.isLt]
  | succ s ih =>
      simp only [wrappedDeBruijnWalk, wrappedDeBruijnNeighbor,
        wrappedDeBruijnLayerSuccessor]
      rw [ih]
      apply Fin.ext
      simp only
      calc
        ((start.1.1 + s) % l + 1) % l =
            (start.1.1 + s + 1) % l := by
              simp only [Nat.mod_add_mod]
        _ = (start.1.1 + (s + 1)) % l := by
          simp only [Nat.add_assoc]

lemma wrappedDeBruijnWalk_prefix
    {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (hNl : N ≤ l) (source target : Fin N → ZMod 2) (s : ℕ) (hs : s ≤ N) :
    (wrappedDeBruijnWalk hN hl (⟨0, by omega⟩, source)
      (packetBranch source target) s).2 = packetPrefixNode source target s := by
  induction s with
  | zero => rfl
  | succ s ih =>
      have hslt : s < N := by omega
      funext q
      rw [show s + 1 = Nat.succ s by rfl]
      simp only [wrappedDeBruijnWalk]
      rw [ih (by omega)]
      have hlayer :
          (wrappedDeBruijnWalk hN hl (⟨0, by omega⟩, source)
            (packetBranch source target) s).1 = ⟨s, by omega⟩ := by
        rw [wrappedDeBruijnWalk_layer]
        apply Fin.ext
        simp only [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hlayer]
      simp only [wrappedDeBruijnNeighbor, wrappedDeBruijnNeighborOne,
        wrappedDeBruijnNeighborZero]
      have hidx :
          (⟨s % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨s, hslt⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hslt
      rw [hidx]
      cases hbranch : packetBranch source target s with
      | false =>
          simpa [hbranch] using packetPrefixNode_step source target hslt q
      | true =>
          simpa [hbranch] using packetPrefixNode_step source target hslt q

lemma wrappedDeBruijnWalk_straight_tail
    {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (hNl : N ≤ l) (source target : Fin N → ZMod 2) (r : ℕ) (hr : r ≤ 4 * N) :
    (wrappedDeBruijnWalk hN hl (⟨0, by omega⟩, source)
      (packetBranch source target) (N + r)).2 = target := by
  induction r with
  | zero =>
      have hprefix := wrappedDeBruijnWalk_prefix hN hl hNl source target N le_rfl
      change (wrappedDeBruijnWalk hN hl (⟨0, by omega⟩, source)
        (packetBranch source target) N).2 = target
      rw [hprefix]
      funext q
      simp [packetPrefixNode]
  | succ r ih =>
      have htail : ¬ N + r < N := by omega
      have hprev := ih (by omega)
      funext q
      simp [wrappedDeBruijnWalk, wrappedDeBruijnNeighbor, wrappedDeBruijnNeighborZero,
        packetBranch, htail, hprev]

/-- The single-packet path of §6.1 in the wrapped de Bruijn graph with `5N` layers goes from
`(0, source)` to `(0, target)` in `5N` steps. -/
theorem wrappedDeBruijnWalk_packet_endpoint
    {N : ℕ} (hN : 0 < N) (source target : Fin N → ZMod 2) :
    wrappedDeBruijnWalk (N := N) (l := 5 * N) hN (by omega)
      (⟨0, by omega⟩, source) (packetBranch source target) (5 * N) =
      (⟨0, by omega⟩, target) := by
  apply Prod.ext
  · rw [wrappedDeBruijnWalk_layer]
    apply Fin.ext
    simp only [Nat.zero_add, Nat.mod_self]
  · change (wrappedDeBruijnWalk hN (by omega) (⟨0, by omega⟩, source)
      (packetBranch source target) (5 * N)).2 = target
    simpa only [show 5 * N = N + 4 * N by omega] using
      wrappedDeBruijnWalk_straight_tail hN (by omega) (by omega) source target (4 * N) le_rfl

end

end
end PCP.BGHSV04
