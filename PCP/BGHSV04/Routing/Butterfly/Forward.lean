import PCP.BGHSV04.Routing.DeBruijn.Walk

/-!
# Forward butterfly blocks in the wrapped de Bruijn graph

The reduction of §6 routes along forward butterfly networks, which can be identified with
directed walks in the wrapped de Bruijn graph: at step `s` a walk either keeps its bit string or
flips coordinate `s mod N`. This file defines the forward butterfly step and walk and proves that
a wrapped de Bruijn walk started on layer `0` has the forward butterfly walk as its bit-string
coordinate for its first `l` steps (`forwardButterflyWalk_eq_wrappedWalk`). The reversed half of
a Beneš network is not treated here.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- One step of a forward butterfly network on `N`-bit strings: on branch `true`, flip bit
`s mod N`; on branch `false`, keep the string. -/
def forwardButterflyStep {N : ℕ} (hN : 0 < N) (s : ℕ)
    (branch : Bool) (v : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  if branch then
    Function.update v ⟨s % N, Nat.mod_lt _ hN⟩
      (v ⟨s % N, Nat.mod_lt _ hN⟩ + 1)
  else v

/-- The forward butterfly walk from `source`, taking branch `branch s` at step `s`. -/
def forwardButterflyWalk {N : ℕ} (hN : 0 < N)
    (source : Fin N → ZMod 2) (branch : ℕ → Bool) : ℕ → Fin N → ZMod 2
  | 0 => source
  | s + 1 => forwardButterflyStep hN s (branch s)
      (forwardButterflyWalk hN source branch s)

lemma wrappedNeighbor_second_eq_forwardButterflyStep
    {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (i : Fin l) (branch : Bool) (v : Fin N → ZMod 2) :
    (wrappedDeBruijnNeighbor hN hl i branch v).2 =
      forwardButterflyStep hN i.1 branch v := by
  cases branch <;> rfl

/-- For `s ≤ l`, the bit-string coordinate of the `s`-step wrapped de Bruijn walk started at
layer `0` is the `s`-step forward butterfly walk with the same branches. -/
theorem forwardButterflyWalk_eq_wrappedWalk
    {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (source : Fin N → ZMod 2) (branch : ℕ → Bool)
    {s : ℕ} (hs : s ≤ l) :
    (wrappedDeBruijnWalk (N := N) (l := l) hN hl
      (⟨0, by omega⟩, source) branch s).2 =
      forwardButterflyWalk hN source branch s := by
  induction s with
  | zero => rfl
  | succ s ih =>
      have hslt : s < l := by omega
      simp only [wrappedDeBruijnWalk, forwardButterflyWalk]
      rw [ih (by omega)]
      have hlayer :
          (wrappedDeBruijnWalk (N := N) (l := l) hN hl
            (⟨0, by omega⟩, source) branch s).1 = ⟨s, by omega⟩ := by
        rw [wrappedDeBruijnWalk_layer]
        apply Fin.ext
        simp only [Nat.zero_add]
        exact Nat.mod_eq_of_lt hslt
      rw [hlayer]
      exact wrappedNeighbor_second_eq_forwardButterflyStep hN hl
        ⟨s, by omega⟩ (branch s)
        (forwardButterflyWalk hN source branch s)

end

end
end PCP.BGHSV04
