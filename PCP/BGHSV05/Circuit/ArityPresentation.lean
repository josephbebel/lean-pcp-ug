import PCP.BGHSV05.Circuit.ArityConjunction
import PCP.BGHSV05.Circuit.Pad

/-!
# Bounded-arity conjunctions are linearly circuit-presented

The robust PCPP machinery of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding* (BGHSV04a), needs the verifier's decision
predicate to have a circuit of size linear in its input. This file proves a sufficient condition:
whenever a pair language is, at each explicit input, a conjunction of `m ≤ c₀·K` checks, each
reading a fixed injective `k`-tuple of the implicit input's coordinates, it is
`LinearCircuitPresented` at the constant `4 + c₀·(2^k·(k+2)+k+4)`.

The arity `k` enters the constant exponentially, since a single check is realized by its DNF
(`PCP.HPS.exists_circuit_of_predicate`); so the hypothesis needed is that the checks have constant
arity, not that there are few of them.

* `PCP.BGHSV05.allChecks`: the conjunction of the first `m` checks.
* `PCP.BGHSV05.conjProgram`: the straight-line program evaluating it, built from `trueSeed` and
  `m` steps `conjStep`, with `3 + m·(2^k·(k+2)+k+4)` gates.
* `PCP.BGHSV05.exists_boundedArityCircuitPresentation`: the resulting circuit presentation, at
  that exact gate count.
* `PCP.BGHSV05.linearCircuitPresented_of_boundedArity`: the same in `LinearCircuitPresented` form.
-/

namespace PCP.BGHSV05
section

noncomputable section

variable {K k : ℕ}

/-- The conjunction of the first `m` checks, as a Boolean. -/
def allChecks (Q : ℕ → (Fin k → Bool) → Bool) (sel : ℕ → Fin k → Fin K)
    (inp : Fin K → Bool) : ℕ → Bool
  | 0 => true
  | m + 1 => allChecks Q sel inp m && Q m fun i => inp (sel m i)

theorem allChecks_eq_true (Q : ℕ → (Fin k → Bool) → Bool) (sel : ℕ → Fin k → Fin K)
    (inp : Fin K → Bool) (m : ℕ) :
    allChecks Q sel inp m = true ↔ ∀ j, j < m → Q j (fun i => inp (sel j i)) = true := by
  induction m with
  | zero => simp [allChecks]
  | succ m ih =>
      rw [allChecks, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases (by omega : j < m ∨ j = m) with h | h
        · exact h1 j h
        · subst h; exact h2
      · intro h
        exact ⟨fun j hj => h j (by omega), h m (by omega)⟩

/-- **The conjunction chain**: the constant `true`, then one spliced DNF plus one `and` gate per
check. -/
def conjProgram (hK : 0 < K) (hk : 0 < k) (Q : ℕ → (Fin k → Bool) → Bool)
    (sel : ℕ → Fin k → Fin K) (hsel : ∀ j, Function.Injective (sel j)) : ℕ → RawProgram K
  | 0 => trueSeed K hK
  | m + 1 => conjStep hk (conjProgram hK hk Q sel hsel m) (Q m) (hsel m)

theorem conjProgram_numGates (hK : 0 < K) (hk : 0 < k) (Q : ℕ → (Fin k → Bool) → Bool)
    (sel : ℕ → Fin k → Fin K) (hsel : ∀ j, Function.Injective (sel j)) (m : ℕ) :
    (conjProgram hK hk Q sel hsel m).numGates = 3 + m * (2 ^ k * (k + 2) + k + 4) := by
  induction m with
  | zero => show (3 : ℕ) = _; omega
  | succ m ih =>
      rw [conjProgram, conjStep_numGates, ih]
      ring

theorem conjProgram_val_out (hK : 0 < K) (hk : 0 < k) (Q : ℕ → (Fin k → Bool) → Bool)
    (sel : ℕ → Fin k → Fin K) (hsel : ∀ j, Function.Injective (sel j)) (inp : Fin K → Bool)
    (m : ℕ) :
    (conjProgram hK hk Q sel hsel m).val inp (conjProgram hK hk Q sel hsel m).out
      = allChecks Q sel inp m := by
  induction m with
  | zero => exact trueSeed_val K hK inp
  | succ m ih => rw [conjProgram, conjStep_val_out, ih, allChecks]

/-! ## The presentation -/

/-- **A conjunction of `m` checks of arity `k` is decided by a circuit with
`3 + m·(2^k·(k+2)+k+4)` gates.** -/
theorem exists_boundedArityCircuitPresentation {X : Type} {m : ℕ} (hK : 0 < K) (hk : 0 < k)
    (L : PCP.BGHSV04.PairLanguage X K 1) (Q : X → ℕ → (Fin k → Bool) → Bool)
    (sel : X → ℕ → Fin k → Fin K) (hsel : ∀ x j, Function.Injective (sel x j))
    (hL : ∀ (x : X) (y : PCP.BGHSV04.ImplicitInput K 1),
      L x y ↔ ∀ j, j < m → Q x j (fun i => decide (y (sel x j i) = 1)) = true) :
    Nonempty (CircuitPresentation X K (3 + m * (2 ^ k * (k + 2) + k + 4)) L) := by
  refine ⟨{ circuit := fun x => (conjProgram hK hk (Q x) (sel x) (hsel x) m).toCircuit
            numVars_eq := fun x => ?_
            decides := fun x y => ?_ }⟩
  · show K + (conjProgram hK hk (Q x) (sel x) (hsel x) m).numGates = _
    rw [conjProgram_numGates]
  · rw [RawProgram.satByInput_toCircuit, conjProgram_val_out, allChecks_eq_true]
    exact hL x y

/-- The arithmetic of the linear bound, at `m ≤ c₀·K`. -/
theorem boundedArity_gates_le {m c₀ B : ℕ} (hK : 0 < K) (hm : m ≤ c₀ * K) :
    K + (3 + m * B) ≤ (4 + c₀ * B) * K := by
  have h1 : m * B ≤ c₀ * K * B := Nat.mul_le_mul_right B hm
  have h2 : 3 ≤ 3 * K := by omega
  calc K + (3 + m * B) ≤ K + (3 * K + c₀ * K * B) := by omega
    _ = (4 + c₀ * B) * K := by ring

/-- **A pair language that is a conjunction of `≤ c₀·K` checks of arity `k` is linearly circuit
presented**, at the constant `4 + c₀·(2^k·(k+2)+k+4)`. -/
theorem linearCircuitPresented_of_boundedArity {X : Type} {m c₀ : ℕ} (hK : 0 < K) (hk : 0 < k)
    (L : PCP.BGHSV04.PairLanguage X K 1) (Q : X → ℕ → (Fin k → Bool) → Bool)
    (sel : X → ℕ → Fin k → Fin K) (hsel : ∀ x j, Function.Injective (sel x j))
    (hL : ∀ (x : X) (y : PCP.BGHSV04.ImplicitInput K 1),
      L x y ↔ ∀ j, j < m → Q x j (fun i => decide (y (sel x j i) = 1)) = true)
    (hm : m ≤ c₀ * K) :
    LinearCircuitPresented (4 + c₀ * (2 ^ k * (k + 2) + k + 4)) X K L := by
  obtain ⟨P⟩ := exists_boundedArityCircuitPresentation hK hk L Q sel hsel hL
  exact ⟨K + (3 + m * (2 ^ k * (k + 2) + k + 4)), Nat.le_add_right _ _,
    boundedArity_gates_le hK hm, ⟨P.padGates hK (Nat.le_add_left _ _)⟩⟩

end

end
end PCP.BGHSV05
