import PCP.BGHSV05.PhysicalCircuit.CodeCheck
import PCP.BGHSV05.MainConstruct.BundleEncoding
import PCP.BGHSV04.Verifier.BalancedArity

/-!
# Repetition check for the balanced local word

The balanced Main-Construct verifier queries `L` copies of every original local symbol. Given a
Boolean ("physical") decision circuit `physical` for the original local predicate, which reads the
binary encodings of the `N` queried `a`-bit symbols, `balancedLocalDecisionSharedCircuit` runs
`physical` on copy zero of every symbol and checks that every bit of every copy equals the
corresponding bit of copy zero. The main results are its semantics
(`balancedLocalDecisionSharedCircuit_symbol_eval_iff`: it accepts a word of `N * L` symbols iff the
word consists of `L` copies of a word accepted by the predicate) and its gate count
(`balancedLocalDecisionSharedCircuit_size_le`).
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04

/-- The original slot represented by an index of the `N * L` balanced product. -/
def balancedProductSlot {N L : ℕ} (q : Fin (N * L)) : Fin N :=
  (finProdFinEquiv.symm q).1

/-- Copy zero of one original slot. -/
def balancedCopyZeroIndex {N L : ℕ} (hL : 0 < L) (q : Fin N) : Fin (N * L) :=
  finProdFinEquiv (q, ⟨0, hL⟩)

@[simp]
theorem balancedProductSlot_copyZeroIndex {N L : ℕ} (hL : 0 < L) (q : Fin N) :
    balancedProductSlot (balancedCopyZeroIndex hL q) = q := by
  simp [balancedProductSlot, balancedCopyZeroIndex]

/-- For `N` slots and `balancedQueryCount N L = N * L` queries, the balanced slot map
`balancedQueryCountSlot` is the product projection `balancedProductSlot`: since `N` divides
`N * L`, there are no remainder queries. -/
theorem balancedQueryCountSlot_self_eq_balancedProductSlot {N L : ℕ} (hN : 0 < N)
    (q : Fin (balancedQueryCount N L)) :
    balancedQueryCountSlot N L hN q =
      balancedProductSlot (Fin.cast (balancedQueryCount_eq N L) q) := by
  have hrep : balancedQueryRepeat N L N = L := Nat.mul_div_right L hN
  have hrem : balancedQueryRemainder N L N = 0 := Nat.mul_mod_right N L
  let r : Fin (N * balancedQueryRepeat N L N +
      balancedQueryRemainder N L N) :=
    Fin.cast (balancedQuery_spec N L N).symm q
  have hr : r.val < N * balancedQueryRepeat N L N := by
    have := r.isLt
    omega
  let p : Fin (N * balancedQueryRepeat N L N) := ⟨r.val, hr⟩
  have hr_eq : r = Fin.castLE (Nat.le_add_right _ _) p := by
    apply Fin.ext
    rfl
  unfold balancedQueryCountSlot balancedQuerySlot
  change Fin.append _ _ r = _
  rw [hr_eq, Fin.append_left']
  apply Fin.ext
  change p.val / balancedQueryRepeat N L N =
    (Fin.cast (balancedQueryCount_eq N L) q).val / L
  simp [p, r, hrep]
  rfl

/-- Flatten the bits of a word of `a`-bit symbols. -/
def symbolWordBits {N a : ℕ} (word : Fin N → Fin (2 ^ a)) : Fin (N * a) → Bool :=
  fun p =>
    let q := finProdFinEquiv.symm p
    symbolBits (word q.1) q.2

/-- Read an original `N * a` bit coordinate from copy zero of the balanced word. -/
def balancedCopyZeroBaseBitIndex {N L a : ℕ} (hL : 0 < L) :
    Fin (N * a) → Fin ((N * L) * a) := fun p =>
  let q := finProdFinEquiv.symm p
  finProdFinEquiv (balancedCopyZeroIndex hL q.1, q.2)

/-- The copy-zero representative of an arbitrary balanced bit coordinate. -/
def balancedRepresentativeBitIndex {N L a : ℕ} (hL : 0 < L) :
    Fin ((N * L) * a) → Fin ((N * L) * a) := fun p =>
  let q := finProdFinEquiv.symm p
  let slotCopy := finProdFinEquiv.symm q.1
  finProdFinEquiv (balancedCopyZeroIndex hL slotCopy.1, q.2)

/-- The local word obtained by selecting copy zero of every original symbol. -/
def balancedCopyZeroWord {N L a : ℕ} (hL : 0 < L)
    (view : Fin (N * L) → Fin (2 ^ a)) : Fin N → Fin (2 ^ a) :=
  fun q => view (balancedCopyZeroIndex hL q)

theorem symbolWordBits_balancedCopyZeroWord {N L a : ℕ} (hL : 0 < L)
    (view : Fin (N * L) → Fin (2 ^ a)) :
    symbolWordBits (balancedCopyZeroWord hL view) =
      fun p => symbolWordBits view (balancedCopyZeroBaseBitIndex hL p) := by
  funext p
  simp [symbolWordBits, balancedCopyZeroWord, balancedCopyZeroBaseBitIndex]

/-- The balanced decision circuit: run `physical` on copy zero of every symbol, and require that
every bit equals the corresponding bit of copy zero. -/
noncomputable def balancedLocalDecisionSharedCircuit {N L a : ℕ} (hL : 0 < L)
    (physical : SharedBinaryEncoderCircuit (N * a) 1) :
    SharedBinaryEncoderCircuit ((N * L) * a) 1 :=
  let physicalOnCopyZero :=
    compose (wireCircuit (balancedCopyZeroBaseBitIndex hL)) physical
  let differences :=
    indexedXorSharedCircuit (fun p => p) (balancedRepresentativeBitIndex hL)
  let repetitionsAgree :=
    compose differences (allFalseMaskSharedCircuit (fun _ => true))
  compose (parallel physicalOnCopyZero repetitionsAgree) andGateSharedCircuit

/-- Bitwise semantics of `balancedLocalDecisionSharedCircuit`: it accepts `x` iff `physical`
accepts the copy-zero bits of `x` and every bit of `x` equals its copy-zero representative. -/
theorem balancedLocalDecisionSharedCircuit_eval_eq_true_iff {N L a : ℕ}
    (hL : 0 < L) (physical : SharedBinaryEncoderCircuit (N * a) 1)
    (x : Fin ((N * L) * a) → Bool) :
    (balancedLocalDecisionSharedCircuit hL physical).evalOutputs x 0 = true ↔
      physical.evalOutputs (fun p => x (balancedCopyZeroBaseBitIndex hL p)) 0 = true ∧
        ∀ p, x p = x (balancedRepresentativeBitIndex hL p) := by
  rw [balancedLocalDecisionSharedCircuit, compose_evalOutputs,
    andGateSharedCircuit_eval, parallel_evalOutputs]
  change (_ && _) = true ↔ _
  rw [Bool.and_eq_true]
  change
    (((wireCircuit (balancedCopyZeroBaseBitIndex hL)).compose physical).evalOutputs x 0 = true ∧
      ((indexedXorSharedCircuit (fun p => p) (balancedRepresentativeBitIndex hL)).compose
        (allFalseMaskSharedCircuit (fun _ => true))).evalOutputs x 0 = true) ↔ _
  rw [compose_evalOutputs, wireCircuit_evalOutputs,
    compose_evalOutputs, allFalseMaskSharedCircuit_eval,
    allFalseMaskValue_eq_true_iff, indexedXorSharedCircuit_eval]
  have hxor : ∀ u v : Bool, ((u ^^ v) = false ↔ u = v) := by decide
  constructor
  · rintro ⟨hphysical, hagree⟩
    refine ⟨hphysical, fun p => ?_⟩
    have hp := hagree p rfl
    exact (hxor _ _).mp hp
  · rintro ⟨hphysical, hagree⟩
    refine ⟨hphysical, fun p _ => ?_⟩
    exact (hxor _ _).mpr (hagree p)

/-- The balanced circuit costs at most `3 · (N · L · a) + 2` gates beyond `physical`. -/
theorem balancedLocalDecisionSharedCircuit_size_le {N L a : ℕ}
    (hL : 0 < L) (physical : SharedBinaryEncoderCircuit (N * a) 1) :
    (balancedLocalDecisionSharedCircuit hL physical).size ≤
      physical.size + 3 * ((N * L) * a) + 2 := by
  simp only [balancedLocalDecisionSharedCircuit, compose_size, parallel_size,
    wireCircuit_size, indexedXorSharedCircuit_size, andGateSharedCircuit_size]
  have hall := allFalseMaskSharedCircuit_size_le
    (fun _ : Fin ((N * L) * a) => true)
  omega

theorem balancedRepresentativeBits_iff {N L a : ℕ} (hL : 0 < L)
    (view : Fin (N * L) → Fin (2 ^ a)) :
    (∀ p, symbolWordBits view p =
        symbolWordBits view (balancedRepresentativeBitIndex hL p)) ↔
      ∀ q, view q = balancedCopyZeroWord hL view (balancedProductSlot q) := by
  constructor
  · intro h q
    apply (bitsFinPowEquiv a).symm.injective
    change symbolBits (view q) =
      symbolBits (balancedCopyZeroWord hL view (balancedProductSlot q))
    funext bit
    have hp := h (finProdFinEquiv (q, bit))
    simpa [symbolWordBits, balancedRepresentativeBitIndex, balancedCopyZeroWord,
      balancedProductSlot] using hp
  · intro h p
    let q := finProdFinEquiv.symm p
    have hq := h q.1
    have hbit := congrArg (fun z => symbolBits z q.2) hq
    simpa [q, symbolWordBits, balancedRepresentativeBitIndex, balancedCopyZeroWord,
      balancedProductSlot] using hbit

/-- If `physical` decides `physicalAccepts` on encoded words, then the balanced circuit accepts the
encoding of `view` iff `view` is `L` copies of some word `localView` accepted by
`physicalAccepts`. -/
theorem balancedLocalDecisionSharedCircuit_symbol_eval_iff {N L a : ℕ}
    (hL : 0 < L) (physical : SharedBinaryEncoderCircuit (N * a) 1)
    (physicalAccepts : (Fin N → Fin (2 ^ a)) → Prop)
    (hphysical : ∀ word,
      physical.evalOutputs (symbolWordBits word) 0 = true ↔ physicalAccepts word)
    (view : Fin (N * L) → Fin (2 ^ a)) :
    (balancedLocalDecisionSharedCircuit hL physical).evalOutputs
        (symbolWordBits view) 0 = true ↔
      ∃ localView, physicalAccepts localView ∧
        ∀ q, view q = localView (balancedProductSlot q) := by
  rw [balancedLocalDecisionSharedCircuit_eval_eq_true_iff]
  rw [← symbolWordBits_balancedCopyZeroWord hL view, hphysical,
    balancedRepresentativeBits_iff]
  constructor
  · rintro ⟨haccepts, hagree⟩
    exact ⟨balancedCopyZeroWord hL view, haccepts, hagree⟩
  · rintro ⟨localView, haccepts, hagree⟩
    have hcopy : balancedCopyZeroWord hL view = localView := by
      funext q
      simpa [balancedCopyZeroWord] using hagree (balancedCopyZeroIndex hL q)
    rw [hcopy]
    refine ⟨haccepts, ?_⟩
    intro q
    exact hagree q

/-- `balancedLocalDecisionSharedCircuit_symbol_eval_iff` with views indexed by
`Fin (balancedQueryCount N L)` and copies assigned by `balancedQueryCountSlot`, the indexing used
by the balanced Main-Construct verifier. -/
theorem balancedLocalDecisionSharedCircuit_symbol_eval_iff_balancedQueryCount
    {N L a : ℕ} (hN : 0 < N) (hL : 0 < L)
    (physical : SharedBinaryEncoderCircuit (N * a) 1)
    (physicalAccepts : (Fin N → Fin (2 ^ a)) → Prop)
    (hphysical : ∀ word,
      physical.evalOutputs (symbolWordBits word) 0 = true ↔ physicalAccepts word)
    (view : Fin (balancedQueryCount N L) → Fin (2 ^ a)) :
    (balancedLocalDecisionSharedCircuit hL physical).evalOutputs
        (symbolWordBits view) 0 = true ↔
      ∃ localView, physicalAccepts localView ∧
        ∀ q, view q = localView (balancedQueryCountSlot N L hN q) := by
  have hproduct := balancedLocalDecisionSharedCircuit_symbol_eval_iff
    hL physical physicalAccepts hphysical view
  rw [hproduct]
  constructor
  · rintro ⟨localView, haccepts, hagree⟩
    refine ⟨localView, haccepts, fun q => ?_⟩
    have hq := hagree (Fin.cast (balancedQueryCount_eq N L) q)
    have hcast : Fin.cast (balancedQueryCount_eq N L) q = q := by
      apply Fin.ext
      rfl
    rw [hcast] at hq
    rw [balancedQueryCountSlot_self_eq_balancedProductSlot hN q]
    exact hq
  · rintro ⟨localView, haccepts, hagree⟩
    refine ⟨localView, haccepts, fun q => ?_⟩
    have hq := hagree (Fin.cast (balancedQueryCount_eq N L).symm q)
    rw [balancedQueryCountSlot_self_eq_balancedProductSlot] at hq
    simpa using hq

end
end PCP.BGHSV05
