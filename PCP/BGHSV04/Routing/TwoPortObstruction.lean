import PCP.BGHSV04.Routing.ForwardCarrier
import PCP.BGHSV04.Routing.Butterfly.BitReverse
import PCP.BGHSV04.Routing.Benes.TwoPacket

namespace PCP.BGHSV04
section

/-!
# The fixed-input two-port bit-reversal connector is not edge-injective

A two-port variant of the bit-reversal connector fixes its switch settings by the input word alone
(`fixedPortBitReverseSetting`), the port entering only as the initial branch bit. Each step is
injective (`fixedPortBitReverseStep_injective`), but the induced edge table is not injective across
input words: `fixedPortBitReverseCandidate_not_edge_injective` exhibits a collision at `n = 2`.
The connector of `PCP.BGHSV04.Routing.Butterfly.Channel` encodes the incoming channel in its
midpoint word instead (`channelBitReverseMidpoint`). The declarations here are not used by that
construction.
-/

noncomputable section

/-- Switch settings of the fixed-input connector on input `x`: `false` for the first `n` steps,
then the bit-reversal labels `bitReverseButterflyBranch x`. -/
def fixedPortBitReverseSetting {n : ℕ}
    (x : Fin n → Bool) (s : Fin (2 * n)) : Bool :=
  if hs : s.1 < n then
    false
  else
    bitReverseButterflyBranch x ⟨s.1 - n, by omega⟩

/-- One step of the fixed-input connector on a state `(word, branch bit)`: the new branch bit is the
old one XOR the setting at step `s`, and it decides whether coordinate `s % n` of the word flips. -/
def fixedPortBitReverseStep {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (s : Fin (2 * n))
    (z : (Fin n → Bool) × Bool) : (Fin n → Bool) × Bool :=
  let out := z.2 ^^ fixedPortBitReverseSetting x s
  (butterflyCoordinateStep ⟨s.1 % n, Nat.mod_lt _ hN⟩ out z.1, out)

/-- The first `k` steps of the fixed-input connector on input `x`, applied to a state. -/
def fixedPortBitReverseWalk {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) :
    (k : ℕ) → k ≤ 2 * n →
      ((Fin n → Bool) × Bool) → ((Fin n → Bool) × Bool)
  | 0, _, z => z
  | k + 1, hk, z =>
      fixedPortBitReverseStep hN x ⟨k, by omega⟩
        (fixedPortBitReverseWalk hN x k (by omega) z)

/-- The word reached after `s` steps of the fixed-input connector, started at `x` with initial
branch bit given by `port`. -/
def fixedPortBitReversePrefix {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (port : Fin 2) (s : Fin (2 * n)) : Fin n → Bool :=
  (fixedPortBitReverseWalk hN x s.1 (by omega)
    (x, finTwoToBool port)).1

/-- The branch bit taken at step `s` of the fixed-input connector, started at `x` with initial
branch bit given by `port`. -/
def fixedPortBitReverseBranch {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (port : Fin 2) (s : Fin (2 * n)) : Bool :=
  (fixedPortBitReverseStep hN x s
    (fixedPortBitReverseWalk hN x s.1 (by omega)
      (x, finTwoToBool port))).2

/-- Edge `s` of the fixed-input connector for `(x, port)`: the step, the word reached, and the
branch bit taken. -/
def fixedPortBitReverseEdge {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (port : Fin 2) (s : Fin (2 * n)) :
    ((Fin (2 * n) × (Fin n → Bool)) × Bool) :=
  ((s, fixedPortBitReversePrefix hN x port s),
    fixedPortBitReverseBranch hN x port s)

lemma fixedPortBitReverseStep_injective {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (s : Fin (2 * n)) :
    Function.Injective (fixedPortBitReverseStep hN x s) := by
  rintro ⟨v, b⟩ ⟨w, c⟩ h
  have hout := congrArg Prod.snd h
  have hstate := congrArg Prod.fst h
  have hvw : v = w := by
    funext q
    by_cases hq : q = ⟨s.1 % n, Nat.mod_lt _ hN⟩
    · subst q
      have hq' := congrFun hstate ⟨s.1 % n, Nat.mod_lt _ hN⟩
      cases hb : b <;> cases hc : c <;>
        cases hbs : fixedPortBitReverseSetting x s <;>
          simp [fixedPortBitReverseStep, butterflyCoordinateStep,
            hb, hc, hbs] at hq' hout ⊢ <;>
              exact hq'
    · have hq' := congrFun hstate q
      simp [fixedPortBitReverseStep, butterflyCoordinateStep, hq] at hq'
      exact hq'
  subst w
  have hbranch : b = c := by
    simpa [fixedPortBitReverseStep] using hout
  exact Prod.ext rfl hbranch

/-- For `n = 2` the edge table of the fixed-input connector is not injective: the inputs `00` and
`10` (bit `0` set) with port `0` share their edge at step `3`. -/
theorem fixedPortBitReverseCandidate_not_edge_injective :
    ¬ Function.Injective (fun z :
        (((Fin 2 → Bool) × Fin 2) × Fin (2 * 2)) =>
      fixedPortBitReverseEdge (n := 2) (by omega)
        z.1.1 z.1.2 z.2) := by
  intro hinj
  let x : Fin 2 → Bool := fun _ => false
  let y : Fin 2 → Bool := fun q => q = 0
  have hxy : x ≠ y := by
    intro h
    have := congrFun h 0
    simp [x, y] at this
  have hedge :
      fixedPortBitReverseEdge (n := 2) (by omega) x 0 3 =
        fixedPortBitReverseEdge (n := 2) (by omega) y 0 3 := by
    decide
  have hlabels :
      ((x, (0 : Fin 2)), (3 : Fin (2 * 2))) =
        ((y, (0 : Fin 2)), (3 : Fin (2 * 2))) := by
    apply hinj
    simpa using hedge
  apply hxy
  exact congrArg (fun z : ((Fin 2 → Bool) × Fin 2) × Fin (2 * 2) => z.1.1)
    hlabels

end

end
end PCP.BGHSV04
