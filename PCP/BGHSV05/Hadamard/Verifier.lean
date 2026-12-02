import PCP.BGHSV05.Hadamard.ConstraintTransport

/-!
# The Hadamard PCP of proximity for a circuit read on its input wires

This file builds the terminal base test of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding* (BGHSV04a): a
`PCP.BGHSV04.PCPPVerifier` for the pair language "the circuit attached to `x` accepts the implicit
input, read verbatim on its input wires", at proximity `δ`, soundness error `1/2`, `O(⌈1/δ⌉)`
queries, and a local decision predicate that is a conjunction of `O(⌈1/δ⌉)` checks of arity `11`.

## The layout

The proof is a **single** Hadamard table
`π : (QuadraticIndex (Fin M) → GF(2)) → GF(2)` at `M = K + gates`, so the linear and tensor blocks
are coordinate blocks of the same word and no cross-table consistency test is needed.

The random tape is `(Fin 20 → HadAlgRand) × (HadPt × (Fin B → HadConsRand))` at `B = 4⌈1/δ⌉`:

* twenty independent copies of the **algebraic block** (a BLR pair, a tensor-consistency sample and
  a random-`GF(2)`-combination constraint sample), each costing `Θ(M²)` bits;
* one shared offset `ρ`, and `B` **input-consistency blocks**, each costing only a coordinate in
  `Fin K` and a linear shift in `GF(2)^M`.

Every check reads exactly eleven oracle slots, and the `j`-th check owns slots `11j, …, 11j+10`, so
`PCP.BGHSV05.BoundedArityLocalPredicate 1 11` holds by definition.

## Why twenty copies, and why the case split

Soundness is a case split on the algebraic block's single-copy acceptance probability `p`:

* if `p ≤ 27/28` then twenty independent copies accept with probability `(27/28)²⁰ ≤ 1/2`;
* if `p > 27/28` then `PCP.BGHSV05.exists_forall_holds_of_algebraicAcceptance` applies at
  `ε = 1 - p < 1/28` (the thresholds `3/4 + 6ε` and `1/2 + 2ε` follow from `p > 27/28`) and
  produces the assignment the input-consistency block compares `y` against. There
  `PCP.BGHSV05.eventProb_consistencyBlocks_le_quarter` gives `1/4 + 4ε ≤ 1/4 + 1/7 < 1/2`.

The split is needed: the input-consistency block has no soundness guarantee on its own (against an
arbitrary table it may accept everything), and has one only in the second case.

It is also why a *uniform* repetition does not work. Repeating the whole test `Θ(⌈1/δ⌉)` times
costs `Θ(M²·K)` random bits, cubic in `M` and above the `2^{cP(M+1)²}` random strings allowed for
the terminal base test, even after the truncation `⌈1/δ⌉ ≤ K`. The two blocks are repeated at
*different* rates, and the offsets of the consistency blocks share a single `GF(2)^{M+M²}` sample
(`PCP.BGHSV05.cosetErrorRate`); see `PCP.BGHSV05.Hadamard.ConsistencyBlock`.
-/

namespace PCP.BGHSV05
section

noncomputable section

open scoped BigOperators

-- The random tape is a deeply nested product of function spaces; the default instance-search
-- size limit stops just short of it.
set_option synthInstance.maxSize 4000

/-! ## Reading a one-bit oracle answer as a `GF(2)` value -/

/-- The `GF(2)` value of a one-bit oracle answer. -/
def ansGF (a : Fin (2 ^ 1)) : ZMod 2 := PCP.HPS.boolToZMod 2 (decide (a = 1))

/-- The one-bit oracle answer encoding a `GF(2)` value. -/
def gfAns (x : ZMod 2) : Fin (2 ^ 1) := if x = 1 then 1 else 0

@[simp] theorem ansGF_gfAns (x : ZMod 2) : ansGF (gfAns x) = x := by revert x; decide

@[simp] theorem decide_gfAns (x : ZMod 2) : decide (gfAns x = 1) = decide (x = 1) := by
  revert x; decide

@[simp] theorem gfAns_ansGF (a : Fin (2 ^ 1)) : gfAns (ansGF a) = a := by revert a; decide

@[simp] theorem ansGF_eq_boolToZMod (a : Fin (2 ^ 1)) :
    PCP.HPS.boolToZMod 2 (decide (a = 1)) = ansGF a := rfl

/-! ## The pair language of a circuit family -/

/-- The pair language "the circuit attached to the explicit input accepts the implicit input, read
verbatim on the circuit's input wires".

This is the language a `PCP.BGHSV05.CircuitPresentation` presents, on the nose: its `decides` field
is exactly the statement that the presented language *is* this one. -/
def circuitInputLanguage {X : Type} {K : ℕ} (Cf : X → PCP.Circuit K) :
    PCP.BGHSV04.PairLanguage X K 1 :=
  fun x y => (Cf x).satByInput fun i => decide (y i = 1)


/-! ## The local decision predicate as a bounded-arity conjunction -/

/-- **The verifier's local decision predicate is a conjunction of at most `c₀·q` checks of arity
`k`.**

The decision predicate of BGHSV04a's terminal base test has this shape: a BLR triple on the
Hadamard table, a tensor-consistency triple, the random-linear-combination check and one
self-corrected input-consistency triple per sampled input coordinate. It is the hypothesis of
`PCP.BGHSV05.linearCircuitPresented_of_boundedArity`, which yields a circuit of size `O(q)` for the
local predicate; the resulting corollary is
`decisionComplexityPresented_of_boundedArityLocalPredicate` (in
`PCP.BGHSV05.Theorem26.TerminalBase`), with the absolute constant `4 + c₀·(2^k·(k+2)+k+4)`. -/
def BoundedArityLocalPredicate (c₀ k : ℕ) {X : Type} {K proofLen queryCount : ℕ} {Rand : Type}
    [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s) : Prop :=
  ∃ (m : ℕ) (Q : X × Rand → ℕ → (Fin k → Bool) → Bool)
      (sel : X × Rand → ℕ → Fin k → Fin queryCount),
    m ≤ c₀ * queryCount ∧
    (∀ p j, Function.Injective (sel p j)) ∧
    ∀ (p : X × Rand) (w : PCP.BGHSV04.ImplicitInput queryCount 1),
      PCP.BGHSV04.compositionInnerLang V p w ↔
        ∀ j, j < m → Q p j (fun i => decide (w (sel p j i) = 1)) = true


/-! ## The construction's types -/

/-- The Hadamard construction's variable index: the circuit's `K + gates` wires. -/
abbrev HadVar (K gates : ℕ) : Type := Fin (K + gates)

/-- The quadratic-Hadamard query space, which is also the table's index set and the
self-correcting offset group. -/
abbrev HadPt (K gates : ℕ) : Type := Codes.Hadamard.QuadraticIndex (HadVar K gates) → ZMod 2

/-- One round of the algebraic block's randomness: a BLR pair, a tensor-consistency sample, and a
random-`GF(2)`-combination constraint sample. -/
abbrev HadAlgRand (K gates : ℕ) : Type :=
  (HadPt K gates × HadPt K gates)
    × ((((HadVar K gates → ZMod 2) × (HadVar K gates → ZMod 2))
          × (HadPt K gates × (HadPt K gates × HadPt K gates)))
        × ((Option (Fin gates) → ZMod 2) × HadPt K gates))

/-- One input-consistency block's randomness: a coordinate of the implicit input and a linear
shift of the shared offset. -/
abbrev HadConsRand (K gates : ℕ) : Type := Fin K × (HadVar K gates → ZMod 2)

/-- The whole random tape: twenty algebraic rounds, then the shared offset and `B` consistency
blocks. -/
abbrev HadRand (K gates B : ℕ) : Type :=
  (Fin 20 → HadAlgRand K gates) × (HadPt K gates × (Fin B → HadConsRand K gates))

/-- A Hadamard proof table: an arbitrary `GF(2)`-valued function of the query space. -/
abbrev HadTable (K gates : ℕ) : Type := HadPt K gates → ZMod 2

instance instNonemptyHadRand (K gates B : ℕ) [NeZero K] : Nonempty (HadRand K gates B) :=
  ⟨fun _ => ⟨⟨fun _ => 0, fun _ => 0⟩,
      ⟨⟨⟨fun _ => 0, fun _ => 0⟩, ⟨fun _ => 0, ⟨fun _ => 0, fun _ => 0⟩⟩⟩,
        ⟨fun _ => 0, fun _ => 0⟩⟩⟩,
    ⟨fun _ => 0, fun _ => ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩, fun _ => 0⟩⟩⟩

/-- The proof length: one Hadamard table on the quadratic index set. -/
def hadProofLen (K gates : ℕ) : ℕ := Fintype.card (HadPt K gates)

/-- The identification of table entries with proof positions. -/
def hadPtEquiv (K gates : ℕ) : HadPt K gates ≃ Fin (hadProofLen K gates) := Fintype.equivFin _

/-- The position of the implicit input's `i`-th symbol in the combined oracle. -/
def hadInputPos (K gates : ℕ) (i : Fin K) : Fin (K + hadProofLen K gates) :=
  Fin.castAdd _ i

/-- The position of the table entry at `g` in the combined oracle. -/
def hadProofPos (K gates : ℕ) (g : HadPt K gates) : Fin (K + hadProofLen K gates) :=
  Fin.natAdd K (hadPtEquiv K gates g)

/-! ## The eleven positions of a check -/

/-- The eleven oracle positions read by one round of the algebraic block: the BLR triple, the
three self-corrected reads of the tensor test, and the one self-corrected read of the constraint
test. -/
def hadAlgArg (K gates : ℕ) (cs : Option (Fin gates) → GF2Constraint (HadVar K gates))
    (A : HadAlgRand K gates) : Fin 11 → HadPt K gates :=
  ![A.1.1,
    A.1.2,
    A.1.1 + A.1.2,
    A.2.1.2.1 + Codes.Hadamard.linearQuery A.2.1.1.1,
    A.2.1.2.1,
    A.2.1.2.2.1 + Codes.Hadamard.linearQuery A.2.1.1.2,
    A.2.1.2.2.1,
    A.2.1.2.2.2 + Codes.Hadamard.productQuery A.2.1.1.1 A.2.1.1.2,
    A.2.1.2.2.2,
    A.2.2.2 + Codes.Hadamard.quadraticPolynomialQuery
      (combineConstraints cs A.2.2.1).lin (combineConstraints cs A.2.2.1).quad,
    A.2.2.2]

/-- The eleven oracle positions of an algebraic round: all of them are table entries. -/
def hadAlgPos (K gates : ℕ) (cs : Option (Fin gates) → GF2Constraint (HadVar K gates))
    (A : HadAlgRand K gates) : Fin 11 → Fin (K + hadProofLen K gates) :=
  fun i => hadProofPos K gates (hadAlgArg K gates cs A i)

/-- The eleven oracle positions read by one input-consistency block: the sampled implicit-input
symbol and the two table entries of its self-corrected read; the remaining eight slots repeat the
first and are ignored. -/
def hadConsPos (K gates : ℕ) (ρ : HadPt K gates) (b : HadConsRand K gates) :
    Fin 11 → Fin (K + hadProofLen K gates) :=
  ![hadInputPos K gates b.1,
    hadProofPos K gates (ρ + Codes.Hadamard.linearQuery b.2
      + Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coordIdx K gates b.1))),
    hadProofPos K gates (ρ + Codes.Hadamard.linearQuery b.2),
    hadInputPos K gates b.1, hadInputPos K gates b.1, hadInputPos K gates b.1,
    hadInputPos K gates b.1, hadInputPos K gates b.1, hadInputPos K gates b.1,
    hadInputPos K gates b.1, hadInputPos K gates b.1]

/-- The check indexed by `j : Fin (20 + B)`: an algebraic round, or an input-consistency block. -/
def hadCheckOn (K gates B : ℕ) (cs : Option (Fin gates) → GF2Constraint (HadVar K gates))
    (R : HadRand K gates B) : Fin (20 + B) → Fin 11 → Fin (K + hadProofLen K gates) :=
  Fin.addCases (fun r : Fin 20 => hadAlgPos K gates cs (R.1 r))
    (fun b : Fin B => hadConsPos K gates R.2.1 (R.2.2 b))

/-- The check indexed by a natural number, totalized outside the range by reading the table's
zero entry. -/
def hadCheckPos (K gates B : ℕ) (cs : Option (Fin gates) → GF2Constraint (HadVar K gates))
    (R : HadRand K gates B) (j : ℕ) : Fin 11 → Fin (K + hadProofLen K gates) :=
  if h : j < 20 + B then hadCheckOn K gates B cs R ⟨j, h⟩
  else fun _ => hadProofPos K gates (fun _ => 0)

/-! ## The eleven-bit local predicate of a check -/

/-- The Boolean predicate of one algebraic round: the BLR triple, the tensor identity on the three
self-corrected reads, and the combined constraint at its single self-corrected read. -/
def hadAlgPred (K gates : ℕ) (cs : Option (Fin gates) → GF2Constraint (HadVar K gates))
    (A : HadAlgRand K gates) (v : Fin 11 → ZMod 2) : Bool :=
  decide (v 0 + v 1 = v 2)
    && decide ((v 3 + v 4) * (v 5 + v 6) - (v 7 + v 8) = 0)
    && decide ((combineConstraints cs A.2.2.1).const + (v 9 + v 10) = 0)

/-- The Boolean predicate of one input-consistency block. -/
def hadConsPred (v : Fin 11 → ZMod 2) : Bool := decide (v 0 = v 1 + v 2)

/-- The check predicate indexed by `j : Fin (20 + B)`. -/
def hadCheckPredOn (K gates B : ℕ) (cs : Option (Fin gates) → GF2Constraint (HadVar K gates))
    (R : HadRand K gates B) : Fin (20 + B) → (Fin 11 → ZMod 2) → Bool :=
  Fin.addCases (fun r : Fin 20 => hadAlgPred K gates cs (R.1 r)) (fun _ : Fin B => hadConsPred)

/-- The check predicate indexed by a natural number, totalized outside the range by accepting. -/
def hadCheckPred (K gates B : ℕ) (cs : Option (Fin gates) → GF2Constraint (HadVar K gates))
    (R : HadRand K gates B) (j : ℕ) (bs : Fin 11 → Bool) : Bool :=
  if h : j < 20 + B then
    hadCheckPredOn K gates B cs R ⟨j, h⟩ (fun i => PCP.HPS.boolToZMod 2 (bs i))
  else true

/-! ## The flat query layout: eleven consecutive slots per check -/

/-- The `j`-th check's `i`-th slot, as a position of the flat local view. -/
def hadSel (B : ℕ) (j : ℕ) (i : Fin 11) : Fin (11 * (20 + B)) :=
  if h : 11 * j + 10 < 11 * (20 + B) then ⟨11 * j + i, by omega⟩
  else ⟨(i : ℕ), by have := i.2; omega⟩

/-- The slot map of a check is injective: the `j`-th check owns eleven consecutive slots. -/
theorem hadSel_injective (B j : ℕ) : Function.Injective (hadSel B j) := by
  intro a b hab
  unfold hadSel at hab
  by_cases h : 11 * j + 10 < 11 * (20 + B)
  · rw [dite_eq_left h, dite_eq_left h] at hab
    have hv : 11 * j + (a : ℕ) = 11 * j + (b : ℕ) := congrArg Fin.val hab
    exact Fin.ext (by omega)
  · rw [dite_eq_right h, dite_eq_right h] at hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)

/-- Decoding a flat query position into its check and slot. -/
def hadQuery (K gates B : ℕ) (cs : Option (Fin gates) → GF2Constraint (HadVar K gates))
    (R : HadRand K gates B) (idx : Fin (11 * (20 + B))) : Fin (K + hadProofLen K gates) :=
  hadCheckPos K gates B cs R ((idx : ℕ) / 11) ⟨(idx : ℕ) % 11, Nat.mod_lt _ (by norm_num)⟩

/-- The flat layout is a section of the decoding: the `j`-th check's `i`-th slot decodes back to
the `j`-th check's `i`-th position. -/
theorem hadQuery_hadSel (K gates B : ℕ)
    (cs : Option (Fin gates) → GF2Constraint (HadVar K gates)) (R : HadRand K gates B)
    {j : ℕ} (hj : j < 20 + B) (i : Fin 11) :
    hadQuery K gates B cs R (hadSel B j i) = hadCheckPos K gates B cs R j i := by
  have hlt : 11 * j + 10 < 11 * (20 + B) := by omega
  unfold hadQuery hadSel
  rw [dite_eq_left hlt]
  have hi : (i : ℕ) < 11 := i.2
  have hdiv : (11 * j + (i : ℕ)) / 11 = j := by omega
  have hmod : (11 * j + (i : ℕ)) % 11 = (i : ℕ) := by omega
  simp only [hdiv, hmod]

/-! ## What a check means -/

/-- One algebraic round holds: the BLR triple, the tensor-consistency test on self-corrected
reads, and the random-`GF(2)`-combination constraint test. -/
def hadAlgHolds (K gates : ℕ) (cs : Option (Fin gates) → GF2Constraint (HadVar K gates))
    (π : HadTable K gates) (A : HadAlgRand K gates) : Prop :=
  (π A.1.1 + π A.1.2 = π (A.1.1 + A.1.2)) ∧ tensorAccept π A.2.1 ∧ constraintAccept cs π A.2.2

/-- The Boolean predicate of an algebraic round is exactly its three tests. -/
theorem hadAlgPred_eq_true_iff (K gates : ℕ)
    (cs : Option (Fin gates) → GF2Constraint (HadVar K gates)) (A : HadAlgRand K gates)
    (π : HadTable K gates) :
    hadAlgPred K gates cs A (fun i => π (hadAlgArg K gates cs A i)) = true
      ↔ hadAlgHolds K gates cs π A := by
  unfold hadAlgPred hadAlgHolds hadAlgArg tensorAccept constraintAccept scRead
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨decide_eq_true h1, decide_eq_true h2⟩, decide_eq_true h3⟩

/-- The `GF(2)` table a proof string carries. -/
def hadTable (K gates : ℕ) (proof : PCP.QueryProof (K + hadProofLen K gates) 1) :
    HadTable K gates := fun g => ansGF (proof (hadProofPos K gates g))

/-- The `GF(2)` reading of the implicit-input block of a proof string. -/
def hadInputWord (K gates : ℕ) (proof : PCP.QueryProof (K + hadProofLen K gates) 1) :
    Fin K → ZMod 2 := fun i => ansGF (proof (hadInputPos K gates i))

/-- The values an algebraic round reads off a proof string. -/
theorem hadAlgVals (K gates : ℕ) (cs : Option (Fin gates) → GF2Constraint (HadVar K gates))
    (A : HadAlgRand K gates) (proof : PCP.QueryProof (K + hadProofLen K gates) 1) :
    (fun i => PCP.HPS.boolToZMod 2 (decide (proof (hadAlgPos K gates cs A i) = 1)))
      = fun i => hadTable K gates proof (hadAlgArg K gates cs A i) := rfl

/-- The values an input-consistency block reads off a proof string. -/
theorem hadConsVals (K gates : ℕ) (ρ : HadPt K gates) (b : HadConsRand K gates)
    (proof : PCP.QueryProof (K + hadProofLen K gates) 1) :
    (fun i => PCP.HPS.boolToZMod 2 (decide (proof (hadConsPos K gates ρ b i) = 1)))
      = ![hadInputWord K gates proof b.1,
          hadTable K gates proof (ρ + Codes.Hadamard.linearQuery b.2
            + Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coordIdx K gates b.1))),
          hadTable K gates proof (ρ + Codes.Hadamard.linearQuery b.2),
          hadInputWord K gates proof b.1, hadInputWord K gates proof b.1,
          hadInputWord K gates proof b.1, hadInputWord K gates proof b.1,
          hadInputWord K gates proof b.1, hadInputWord K gates proof b.1,
          hadInputWord K gates proof b.1, hadInputWord K gates proof b.1] := by
  funext i
  fin_cases i <;> rfl

/-- The Boolean predicate of an input-consistency block is exactly the block's check. -/
theorem hadConsPred_eq_true_iff (K gates : ℕ) (ρ : HadPt K gates) (b : HadConsRand K gates)
    (proof : PCP.QueryProof (K + hadProofLen K gates) 1) :
    hadConsPred (fun i => PCP.HPS.boolToZMod 2 (decide (proof (hadConsPos K gates ρ b i) = 1))) = true
      ↔ consistencyAccept (hadTable K gates proof) (hadInputWord K gates proof)
          (coordIdx K gates) ρ b := by
  rw [hadConsVals]
  unfold hadConsPred consistencyAccept scRead
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-! ## Selecting a check by its natural-number index -/

theorem hadCheckPos_alg (K gates B : ℕ)
    (cs : Option (Fin gates) → GF2Constraint (HadVar K gates)) (R : HadRand K gates B)
    (r : Fin 20) :
    hadCheckPos K gates B cs R (r : ℕ) = hadAlgPos K gates cs (R.1 r) := by
  have hlt : (r : ℕ) < 20 + B := by omega
  have hcast : (⟨(r : ℕ), hlt⟩ : Fin (20 + B)) = Fin.castAdd B r := Fin.ext rfl
  unfold hadCheckPos
  rw [dite_eq_left hlt, hcast]
  unfold hadCheckOn
  rw [Fin.addCases_left]

theorem hadCheckPos_cons (K gates B : ℕ)
    (cs : Option (Fin gates) → GF2Constraint (HadVar K gates)) (R : HadRand K gates B)
    (b : Fin B) :
    hadCheckPos K gates B cs R (20 + (b : ℕ)) = hadConsPos K gates R.2.1 (R.2.2 b) := by
  have hlt : 20 + (b : ℕ) < 20 + B := by omega
  have hcast : (⟨20 + (b : ℕ), hlt⟩ : Fin (20 + B)) = Fin.natAdd 20 b := Fin.ext rfl
  unfold hadCheckPos
  rw [dite_eq_left hlt, hcast]
  unfold hadCheckOn
  rw [Fin.addCases_right]

theorem hadCheckPred_alg (K gates B : ℕ)
    (cs : Option (Fin gates) → GF2Constraint (HadVar K gates)) (R : HadRand K gates B)
    (r : Fin 20) (bs : Fin 11 → Bool) :
    hadCheckPred K gates B cs R (r : ℕ) bs
      = hadAlgPred K gates cs (R.1 r) (fun i => PCP.HPS.boolToZMod 2 (bs i)) := by
  have hlt : (r : ℕ) < 20 + B := by omega
  have hcast : (⟨(r : ℕ), hlt⟩ : Fin (20 + B)) = Fin.castAdd B r := Fin.ext rfl
  unfold hadCheckPred
  rw [dite_eq_left hlt, hcast]
  unfold hadCheckPredOn
  rw [Fin.addCases_left]

theorem hadCheckPred_cons (K gates B : ℕ)
    (cs : Option (Fin gates) → GF2Constraint (HadVar K gates)) (R : HadRand K gates B)
    (b : Fin B) (bs : Fin 11 → Bool) :
    hadCheckPred K gates B cs R (20 + (b : ℕ)) bs
      = hadConsPred (fun i => PCP.HPS.boolToZMod 2 (bs i)) := by
  have hlt : 20 + (b : ℕ) < 20 + B := by omega
  have hcast : (⟨20 + (b : ℕ), hlt⟩ : Fin (20 + B)) = Fin.natAdd 20 b := Fin.ext rfl
  unfold hadCheckPred
  rw [dite_eq_left hlt, hcast]
  unfold hadCheckPredOn
  rw [Fin.addCases_right]

/-! ## The query verifier and what its acceptance means -/

/-- The underlying query verifier of the Hadamard PCPP: `11 · (20 + B)` queries into the combined
oracle, and a local predicate that is the conjunction of the `20 + B` eleven-slot checks. -/
def hadQueryVerifier (K gates B : ℕ) {X : Type}
    (csf : X → Option (Fin gates) → GF2Constraint (HadVar K gates)) :
    PCP.QueryPCPVerifier X (K + hadProofLen K gates) 1 (11 * (20 + B))
      (HadRand K gates B) where
  query := fun x R idx => hadQuery K gates B (csf x) R idx
  acceptLocal := fun x R ans =>
    ∀ j, j < 20 + B →
      hadCheckPred K gates B (csf x) R j (fun i => decide (ans (hadSel B j i) = 1)) = true
  validProof := fun _ _ => True

/-- **Acceptance is exactly the twenty algebraic rounds together with the `B` consistency
blocks.** -/
theorem hadAccepts_iff (K gates B : ℕ) {X : Type}
    (csf : X → Option (Fin gates) → GF2Constraint (HadVar K gates)) (x : X)
    (proof : PCP.QueryProof (K + hadProofLen K gates) 1) (R : HadRand K gates B) :
    (hadQueryVerifier K gates B csf).accepts x proof R ↔
      (∀ r : Fin 20, hadAlgHolds K gates (csf x) (hadTable K gates proof) (R.1 r))
        ∧ (∀ b : Fin B, consistencyAccept (hadTable K gates proof) (hadInputWord K gates proof)
            (coordIdx K gates) R.2.1 (R.2.2 b)) := by
  have hview : ∀ (j : ℕ), j < 20 + B →
      (fun i => decide ((hadQueryVerifier K gates B csf).localView x proof R (hadSel B j i) = 1))
        = (fun i => decide (proof (hadCheckPos K gates B (csf x) R j i) = 1)) := by
    intro j hj
    funext i
    exact congrArg (fun p => decide (proof p = 1)) (hadQuery_hadSel K gates B (csf x) R hj i)
  have hflat : (hadQueryVerifier K gates B csf).accepts x proof R ↔
      ∀ j, ∀ hj : j < 20 + B,
        hadCheckPred K gates B (csf x) R j
          (fun i => decide (proof (hadCheckPos K gates B (csf x) R j i) = 1)) = true := by
    refine ⟨fun H j hj => ?_, fun H j hj => ?_⟩
    · rw [← hview j hj]; exact H j hj
    · rw [hview j hj]; exact H j hj
  rw [hflat]
  constructor
  · intro H
    refine ⟨fun r => ?_, fun b => ?_⟩
    · have hr := H (r : ℕ) (by omega)
      rw [hadCheckPred_alg, hadCheckPos_alg] at hr
      exact (hadAlgPred_eq_true_iff K gates (csf x) (R.1 r) (hadTable K gates proof)).mp hr
    · have hb := H (20 + (b : ℕ)) (by omega)
      rw [hadCheckPred_cons, hadCheckPos_cons] at hb
      exact (hadConsPred_eq_true_iff K gates R.2.1 (R.2.2 b) proof).mp hb
  · rintro ⟨H1, H2⟩ j hj
    rcases lt_or_ge j 20 with hlt | hge
    · have hj20 : j = ((⟨j, hlt⟩ : Fin 20) : ℕ) := rfl
      rw [hj20, hadCheckPred_alg, hadCheckPos_alg]
      exact (hadAlgPred_eq_true_iff K gates (csf x) _ (hadTable K gates proof)).mpr
        (H1 ⟨j, hlt⟩)
    · have hb : j - 20 < B := by omega
      have hjb : j = 20 + ((⟨j - 20, hb⟩ : Fin B) : ℕ) := by
        change j = 20 + (j - 20)
        omega
      rw [hjb, hadCheckPred_cons, hadCheckPos_cons]
      exact (hadConsPred_eq_true_iff K gates R.2.1 _ proof).mpr (H2 ⟨j - 20, hb⟩)

/-! ## The honest table -/

/-- The honest proof: the quadratic-Hadamard encoding of an assignment of the circuit's wires. -/
def hadHonestTable (K gates : ℕ) (a : HadVar K gates → ZMod 2) : HadTable K gates :=
  fun g => Codes.Hadamard.hadamard (Codes.Hadamard.quadraticHadamardVector a) g

/-- On an exactly-linear table the self-corrected read is exact, at every offset. -/
theorem scRead_hadHonestTable (K gates : ℕ) (a : HadVar K gates → ZMod 2)
    (r z : HadPt K gates) :
    scRead (hadHonestTable K gates a) r z = hadHonestTable K gates a z := by
  unfold scRead hadHonestTable
  rw [hadamard_add_right]
  have hself : ∀ u v : ZMod 2, u + v + u = v := by decide
  exact hself _ _

/-- **Perfect completeness of the algebraic block.** -/
theorem hadAlgHolds_hadHonestTable (K gates : ℕ)
    (cs : Option (Fin gates) → GF2Constraint (HadVar K gates)) (a : HadVar K gates → ZMod 2)
    (hcs : ∀ o, (cs o).holds a) (A : HadAlgRand K gates) :
    hadAlgHolds K gates cs (hadHonestTable K gates a) A := by
  refine ⟨?_, ?_, ?_⟩
  · show Codes.Hadamard.hadamard _ A.1.1 + Codes.Hadamard.hadamard _ A.1.2
      = Codes.Hadamard.hadamard _ (A.1.1 + A.1.2)
    rw [hadamard_add_right]
  · show scRead (hadHonestTable K gates a) A.2.1.2.1
        (Codes.Hadamard.linearQuery A.2.1.1.1)
      * scRead (hadHonestTable K gates a) A.2.1.2.2.1 (Codes.Hadamard.linearQuery A.2.1.1.2)
      - scRead (hadHonestTable K gates a) A.2.1.2.2.2
        (Codes.Hadamard.productQuery A.2.1.1.1 A.2.1.1.2) = 0
    rw [scRead_hadHonestTable, scRead_hadHonestTable, scRead_hadHonestTable]
    have hmul := Codes.Hadamard.quadraticHadamard_mulTest a A.2.1.1.1 A.2.1.1.2
    show Codes.Hadamard.quadraticHadamard a (Codes.Hadamard.linearQuery A.2.1.1.1)
        * Codes.Hadamard.quadraticHadamard a (Codes.Hadamard.linearQuery A.2.1.1.2)
      - Codes.Hadamard.quadraticHadamard a (Codes.Hadamard.productQuery A.2.1.1.1 A.2.1.1.2) = 0
    rw [hmul, sub_self]
  · show (combineConstraints cs A.2.2.1).const
      + scRead (hadHonestTable K gates a) A.2.2.2 (Codes.Hadamard.quadraticPolynomialQuery
          (combineConstraints cs A.2.2.1).lin (combineConstraints cs A.2.2.1).quad) = 0
    rw [scRead_hadHonestTable]
    exact (GF2Constraint.holds_iff_quadraticHadamard (combineConstraints cs A.2.2.1) a).mp
      (combineConstraints_holds_of_forall_holds cs a hcs A.2.2.1)

/-- **Perfect completeness of the input-consistency block.** -/
theorem consistencyAccept_hadHonestTable (K gates : ℕ) (a : HadVar K gates → ZMod 2)
    (y : Fin K → ZMod 2) (hy : ∀ i, y i = a (coordIdx K gates i))
    (ρ : HadPt K gates) (b : HadConsRand K gates) :
    consistencyAccept (hadHonestTable K gates a) y (coordIdx K gates) ρ b := by
  show y b.1 = scRead (hadHonestTable K gates a) (ρ + Codes.Hadamard.linearQuery b.2)
    (Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coordIdx K gates b.1)))
  rw [scRead_hadHonestTable]
  show y b.1 = Codes.Hadamard.hadamard (Codes.Hadamard.quadraticHadamardVector a)
    (Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coordIdx K gates b.1)))
  rw [hadamard_linearQuery_basisVector]
  exact hy b.1

/-! ## Reading a combined oracle -/

/-- The honest proof string. -/
def hadHonestProof (K gates : ℕ) (a : HadVar K gates → ZMod 2) :
    Fin (hadProofLen K gates) → Fin (2 ^ 1) :=
  fun p => gfAns (hadHonestTable K gates a ((hadPtEquiv K gates).symm p))

/-- The implicit-input block of a combined oracle is the implicit input. -/
theorem hadInputWord_combineProof (K gates : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1)
    (π : Fin (hadProofLen K gates) → Fin (2 ^ 1)) :
    hadInputWord K gates (PCP.BGHSV04.combineProof y π) = fun i => ansGF (y i) := by
  funext i
  show ansGF (Fin.append y π (Fin.castAdd _ i)) = ansGF (y i)
  rw [Fin.append_left]

/-- The table block of a combined oracle is the proof string, read through the identification of
table entries with proof positions. -/
theorem hadTable_combineProof (K gates : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1)
    (π : Fin (hadProofLen K gates) → Fin (2 ^ 1)) :
    hadTable K gates (PCP.BGHSV04.combineProof y π) = fun g => ansGF (π (hadPtEquiv K gates g)) := by
  funext g
  show ansGF (Fin.append y π (Fin.natAdd K (hadPtEquiv K gates g))) = _
  rw [Fin.append_right]

/-- The honest proof string carries the honest table. -/
theorem hadTable_combineProof_honest (K gates : ℕ) (a : HadVar K gates → ZMod 2)
    (y : PCP.BGHSV04.ImplicitInput K 1) :
    hadTable K gates (PCP.BGHSV04.combineProof y (hadHonestProof K gates a))
      = hadHonestTable K gates a := by
  rw [hadTable_combineProof]
  funext g
  show ansGF (gfAns (hadHonestTable K gates a ((hadPtEquiv K gates).symm
    (hadPtEquiv K gates g)))) = _
  rw [ansGF_gfAns, Equiv.symm_apply_apply]

/-! ## The algebraic block's acceptance probability, and its three marginals -/

/-- The acceptance probability of a *single* round of the algebraic block. -/
def hadAlgProb (K gates : ℕ) (cs : Option (Fin gates) → GF2Constraint (HadVar K gates))
    (π : HadTable K gates) : ℝ :=
  Probability.eventProb (hadAlgHolds K gates cs π)

theorem hadAlgProb_le_blr (K gates : ℕ)
    (cs : Option (Fin gates) → GF2Constraint (HadVar K gates)) (π : HadTable K gates) :
    hadAlgProb K gates cs π ≤ blrAcceptProb π := by
  have : Nonempty (HadPt K gates) := ⟨fun _ => 0⟩
  have : Nonempty (HadVar K gates → ZMod 2) := ⟨fun _ => 0⟩
  have : Nonempty (Option (Fin gates) → ZMod 2) := ⟨fun _ => 0⟩
  have hmono : hadAlgProb K gates cs π
      ≤ Probability.eventProb (fun A : HadAlgRand K gates => π A.1.1 + π A.1.2 = π (A.1.1 + A.1.2)) :=
    Probability.eventProb_mono (fun _ h => h.1)
  rwa [eventProb_marginal_fst
    (A := fun u : HadPt K gates × HadPt K gates => π u.1 + π u.2 = π (u.1 + u.2))] at hmono

theorem hadAlgProb_le_tensor (K gates : ℕ)
    (cs : Option (Fin gates) → GF2Constraint (HadVar K gates)) (π : HadTable K gates) :
    hadAlgProb K gates cs π ≤ Probability.eventProb (tensorAccept π) := by
  have : Nonempty (HadPt K gates) := ⟨fun _ => 0⟩
  have : Nonempty (HadVar K gates → ZMod 2) := ⟨fun _ => 0⟩
  have : Nonempty (Option (Fin gates) → ZMod 2) := ⟨fun _ => 0⟩
  have hmono : hadAlgProb K gates cs π
      ≤ Probability.eventProb (fun A : HadAlgRand K gates => tensorAccept π A.2.1) :=
    Probability.eventProb_mono (fun _ h => h.2.1)
  rw [eventProb_marginal_snd (U := HadPt K gates × HadPt K gates)
      (B := fun v : (((HadVar K gates → ZMod 2) × (HadVar K gates → ZMod 2))
            × (HadPt K gates × (HadPt K gates × HadPt K gates)))
          × ((Option (Fin gates) → ZMod 2) × HadPt K gates) => tensorAccept π v.1),
    eventProb_marginal_fst (V := (Option (Fin gates) → ZMod 2) × HadPt K gates)
      (A := tensorAccept π)] at hmono
  exact hmono

theorem hadAlgProb_le_constraint (K gates : ℕ)
    (cs : Option (Fin gates) → GF2Constraint (HadVar K gates)) (π : HadTable K gates) :
    hadAlgProb K gates cs π ≤ Probability.eventProb (constraintAccept cs π) := by
  have : Nonempty (HadPt K gates) := ⟨fun _ => 0⟩
  have : Nonempty (HadVar K gates → ZMod 2) := ⟨fun _ => 0⟩
  have : Nonempty (Option (Fin gates) → ZMod 2) := ⟨fun _ => 0⟩
  have hmono : hadAlgProb K gates cs π
      ≤ Probability.eventProb (fun A : HadAlgRand K gates => constraintAccept cs π A.2.2) :=
    Probability.eventProb_mono (fun _ h => h.2.2)
  rw [eventProb_marginal_snd (U := HadPt K gates × HadPt K gates)
      (B := fun v : (((HadVar K gates → ZMod 2) × (HadVar K gates → ZMod 2))
            × (HadPt K gates × (HadPt K gates × HadPt K gates)))
          × ((Option (Fin gates) → ZMod 2) × HadPt K gates) => constraintAccept cs π v.2),
    eventProb_marginal_snd (U := ((HadVar K gates → ZMod 2) × (HadVar K gates → ZMod 2))
        × (HadPt K gates × (HadPt K gates × HadPt K gates)))
      (B := constraintAccept cs π)] at hmono
  exact hmono

/-! ## The two cases of soundness -/

/-- **The algebraic case.** If a single round of the algebraic block accepts with probability at
most `27/28`, then twenty independent rounds accept with probability at most `1/2`. -/
theorem eventProb_forall_alg_le_half (K gates B : ℕ) (hK : 0 < K)
    (cs : Option (Fin gates) → GF2Constraint (HadVar K gates)) (π : HadTable K gates)
    (hp : hadAlgProb K gates cs π ≤ 27 / 28) :
    Probability.eventProb (fun R : HadRand K gates B =>
      ∀ r : Fin 20, hadAlgHolds K gates cs π (R.1 r)) ≤ 1 / 2 := by
  have : Nonempty (HadPt K gates) := ⟨fun _ => 0⟩
  have : Nonempty (HadConsRand K gates) := ⟨⟨⟨0, hK⟩, fun _ => 0⟩⟩
  have : Nonempty (HadAlgRand K gates) := ⟨⟨⟨fun _ => 0, fun _ => 0⟩,
    ⟨⟨⟨fun _ => 0, fun _ => 0⟩, ⟨fun _ => 0, ⟨fun _ => 0, fun _ => 0⟩⟩⟩,
      ⟨fun _ => 0, fun _ => 0⟩⟩⟩⟩
  rw [eventProb_marginal_fst (V := HadPt K gates × (Fin B → HadConsRand K gates))
    (A := fun v : Fin 20 → HadAlgRand K gates => ∀ r, hadAlgHolds K gates cs π (v r))]
  rw [eventProb_forall_eq_pow (hadAlgHolds K gates cs π) 20]
  have h0 : (0 : ℝ) ≤ hadAlgProb K gates cs π := Probability.eventProb_nonneg _
  have hpow : hadAlgProb K gates cs π ^ 20 ≤ (27 / 28 : ℝ) ^ 20 :=
    pow_le_pow_left₀ h0 hp 20
  have hnum : ((27 : ℝ) / 28) ^ 20 ≤ 1 / 2 := by norm_num
  exact hpow.trans hnum

/-- **The consistency case.** If `π` is within `ε` of `hadamard w` and the input word `yw`
disagrees with `w`'s input coordinates on a set `S` of density at least `δ`, the
`4⌈1/δ⌉` input-consistency blocks accept with probability at most `1/4 + 4ε`. -/
theorem eventProb_forall_cons_le (K gates : ℕ) (hK : 0 < K) (π : HadTable K gates)
    (w : HadPt K gates) (yw : Fin K → ZMod 2) (S : Finset (Fin K))
    (hS : ∀ i ∈ S, yw i ≠ Codes.Hadamard.hadamard w
      (Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coordIdx K gates i))))
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδS : δ * (K : ℝ) ≤ (S.card : ℝ))
    (hε : Probability.eventProb (fun x : HadPt K gates => π x ≠ Codes.Hadamard.hadamard w x) ≤ ε) :
    Probability.eventProb (fun R : HadRand K gates (4 * ⌈(1 : ℝ) / δ⌉₊) =>
        ∀ b, consistencyAccept π yw (coordIdx K gates) R.2.1 (R.2.2 b))
      ≤ 1 / 4 + 4 * ε := by
  have : Nonempty (HadAlgRand K gates) := ⟨⟨⟨fun _ => 0, fun _ => 0⟩,
    ⟨⟨⟨fun _ => 0, fun _ => 0⟩, ⟨fun _ => 0, ⟨fun _ => 0, fun _ => 0⟩⟩⟩,
      ⟨fun _ => 0, fun _ => 0⟩⟩⟩⟩
  rw [eventProb_marginal_snd (U := Fin 20 → HadAlgRand K gates)
    (B := fun q : HadPt K gates × (Fin (4 * ⌈(1 : ℝ) / δ⌉₊) → HadConsRand K gates) =>
      ∀ b, consistencyAccept π yw (coordIdx K gates) q.1 (q.2 b))]
  exact eventProb_consistencyBlocks_le_quarter hK π w yw (coordIdx K gates) S hS hδ0 hδ1 hδS hε

/-! ## Completeness -/

/-- The honest assignment's input coordinates read the implicit input. -/
theorem hadHonest_coord (K gates : ℕ) (C : PCP.Circuit K) (h : C.numVars = K + gates)
    (inp : Fin K → Bool) (i : Fin K) :
    gf2Assign C inp (finCongr h.symm (coordIdx K gates i)) = PCP.HPS.boolToZMod 2 (inp i) := by
  show PCP.HPS.boolToZMod 2 (C.value inp (finCongr h.symm (coordIdx K gates i))) = _
  have hlt : ((finCongr h.symm (coordIdx K gates i) : Fin C.numVars) : ℕ) < K := i.2
  rw [C.value_input inp _ hlt]
  exact congrArg (PCP.HPS.boolToZMod 2) (congrArg inp (Fin.ext rfl))

/-- **Perfect completeness.** The quadratic-Hadamard encoding of the assignment obtained by
running the circuit on the implicit input is accepted at every random string. -/
theorem hadCompleteness (K gates B : ℕ) {X : Type} (Cf : X → PCP.Circuit K)
    (hnum : ∀ x, (Cf x).numVars = K + gates) (x : X) (y : PCP.BGHSV04.ImplicitInput K 1)
    (hy : circuitInputLanguage Cf x y) :
    ∃ π : Fin (hadProofLen K gates) → Fin (2 ^ 1), ∀ R : HadRand K gates B,
      (hadQueryVerifier K gates B (fun x => circuitConstraints (Cf x) (hnum x))).accepts x
        (PCP.BGHSV04.combineProof y π) R := by
  classical
  set inp : Fin K → Bool := fun i => decide (y i = 1) with hinp
  have hsat : (Cf x).satByInput inp := hy
  have hfull : GF2FullySat (Cf x) (gf2Assign (Cf x) inp) :=
    gf2FullySat_of_satByInput (Cf x) inp hsat
  set a : HadVar K gates → ZMod 2 :=
    fun i => gf2Assign (Cf x) inp (finCongr (hnum x).symm i) with ha
  have hcs : ∀ o, (circuitConstraints (Cf x) (hnum x) o).holds a :=
    circuitConstraints_holds (Cf x) (hnum x) hfull
  refine ⟨hadHonestProof K gates a, fun R => ?_⟩
  rw [hadAccepts_iff, hadTable_combineProof_honest, hadInputWord_combineProof]
  refine ⟨fun r => hadAlgHolds_hadHonestTable K gates _ a hcs (R.1 r), fun b => ?_⟩
  refine consistencyAccept_hadHonestTable K gates a _ (fun i => ?_) R.2.1 (R.2.2 b)
  show ansGF (y i) = a (coordIdx K gates i)
  rw [ha]
  show ansGF (y i) = gf2Assign (Cf x) inp (finCongr (hnum x).symm (coordIdx K gates i))
  rw [hadHonest_coord K gates (Cf x) (hnum x) inp i]
  rfl

/-! ## Soundness -/

/-- The `δ`-dense set of coordinates on which the implicit input disagrees with the assignment the
table decodes to. -/
theorem hadFar_card (K : ℕ) (hK : 0 < K) {X : Type} {Cf : X → PCP.Circuit K} {x : X}
    {y y' : PCP.BGHSV04.ImplicitInput K 1} {δ : ℝ}
    (hfar : PCP.BGHSV04.IsFarFromLanguage (circuitInputLanguage Cf) x y δ)
    (hy' : circuitInputLanguage Cf x y') :
    δ * (K : ℝ) ≤ (((Finset.univ : Finset (Fin K)).filter (fun i => y i ≠ y' i)).card : ℝ) := by
  classical
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hge : δ ≤ RobustLTC.relativeDistance y y' := hfar y' hy'
  have hrd : RobustLTC.relativeDistance y y'
      = (((Finset.univ : Finset (Fin K)).filter (fun i => y i ≠ y' i)).card : ℝ) / (K : ℝ) := by
    rw [RobustLTC.relativeDistance]
    simp [RobustLTC.hammingDistance]
  rw [hrd, le_div_iff₀ hKR] at hge
  exact hge

/-- **Soundness.** A `δ`-far implicit input is accepted with probability at most `1/2`, whatever
the proof table. -/
theorem hadSoundness (K gates : ℕ) (hK : 0 < K) {X : Type} (Cf : X → PCP.Circuit K)
    (hnum : ∀ x, (Cf x).numVars = K + gates) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (x : X) (y : PCP.BGHSV04.ImplicitInput K 1)
    (hfar : PCP.BGHSV04.IsFarFromLanguage (circuitInputLanguage Cf) x y δ)
    (π : Fin (hadProofLen K gates) → Fin (2 ^ 1)) :
    (hadQueryVerifier K gates (4 * ⌈(1 : ℝ) / δ⌉₊)
        (fun x => circuitConstraints (Cf x) (hnum x))).acceptanceProb x
      (PCP.BGHSV04.combineProof y π) ≤ 1 / 2 := by
  classical
  set B := 4 * ⌈(1 : ℝ) / δ⌉₊ with hB
  set cs := circuitConstraints (Cf x) (hnum x) with hcs
  set proof := PCP.BGHSV04.combineProof y π with hproof
  set T := hadTable K gates proof with hT
  set yw := hadInputWord K gates proof with hyw
  have hprob : (hadQueryVerifier K gates B
        (fun x => circuitConstraints (Cf x) (hnum x))).acceptanceProb x proof
      = Probability.eventProb (fun R : HadRand K gates B =>
          (∀ r : Fin 20, hadAlgHolds K gates cs T (R.1 r))
            ∧ (∀ b : Fin B, consistencyAccept T yw (coordIdx K gates) R.2.1 (R.2.2 b))) := by
    unfold PCP.QueryPCPVerifier.acceptanceProb
    refine congrArg Probability.eventProb (funext fun R => ?_)
    exact propext (hadAccepts_iff K gates B _ x proof R)
  rw [hprob]
  set p := hadAlgProb K gates cs T with hp
  by_cases hcase : p ≤ 27 / 28
  · refine le_trans (Probability.eventProb_mono (fun _ h => h.1)) ?_
    exact eventProb_forall_alg_le_half K gates B hK cs T hcase
  · push Not at hcase
    have hp1 : p ≤ 1 := Probability.eventProb_le_one _
    have hblr := hadAlgProb_le_blr K gates cs T
    have hten := hadAlgProb_le_tensor K gates cs T
    have hcon := hadAlgProb_le_constraint K gates cs T
    obtain ⟨a, hcsa, hclose⟩ :=
      exists_forall_holds_of_algebraicAcceptance cs T (ε := 1 - p)
        (by linarith) (by linarith) (by linarith)
    -- the decoded assignment gives a member of the language
    have hsat : (Cf x).satByInput (gf2Input (Cf x) (fun j => a (finCongr (hnum x) j))) :=
      satByInput_of_gf2FullySat (Cf x)
        (gf2FullySat_of_circuitConstraints (Cf x) (hnum x) hcsa)
    set y' : PCP.BGHSV04.ImplicitInput K 1 := fun i => gfAns (a (coordIdx K gates i)) with hy'def
    have hy' : circuitInputLanguage Cf x y' := by
      show (Cf x).satByInput (fun i => decide (y' i = 1))
      have hfun : (fun i => decide (y' i = 1))
          = gf2Input (Cf x) (fun j => a (finCongr (hnum x) j)) := by
        funext i
        rw [gf2Input_eq_decide_coordIdx (Cf x) (hnum x) a i]
        exact decide_gfAns _
      rw [hfun]
      exact hsat
    -- the disagreement set is δ-dense, and on it the table's word disagrees with the input
    set S := (Finset.univ : Finset (Fin K)).filter (fun i => y i ≠ y' i) with hS
    have hdense : δ * (K : ℝ) ≤ (S.card : ℝ) := hadFar_card K hK hfar hy'
    have hSne : ∀ i ∈ S, yw i ≠ Codes.Hadamard.hadamard
        (Codes.Hadamard.quadraticHadamardVector a)
        (Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coordIdx K gates i))) := by
      intro i hi hcontra
      have hne : y i ≠ y' i := (Finset.mem_filter.mp hi).2
      rw [hadamard_linearQuery_basisVector] at hcontra
      have hyi : yw i = ansGF (y i) := by
        rw [hyw, hproof, hadInputWord_combineProof]
      rw [hyi] at hcontra
      exact hne (by rw [← gfAns_ansGF (y i), hcontra]; rfl)
    -- the consistency block now rejects
    have hcons := eventProb_forall_cons_le K gates hK T
      (Codes.Hadamard.quadraticHadamardVector a) yw S hSne hδ0 hδ1 hdense hclose
    refine le_trans (Probability.eventProb_mono (fun _ h => h.2)) ?_
    refine le_trans hcons ?_
    linarith

/-! ## Proof length and randomness -/

theorem card_hadPt (K gates : ℕ) :
    Fintype.card (HadPt K gates) = 2 ^ (K + gates + (K + gates) * (K + gates)) := by
  simp

theorem card_hadVarFun (K gates : ℕ) :
    Fintype.card (HadVar K gates → ZMod 2) = 2 ^ (K + gates) := by
  simp

theorem card_optFun (gates : ℕ) :
    Fintype.card (Option (Fin gates) → ZMod 2) = 2 ^ (gates + 1) := by
  simp

theorem card_hadConsRand (K gates : ℕ) :
    Fintype.card (HadConsRand K gates) = K * 2 ^ (K + gates) := by
  simp

theorem card_hadAlgRand (K gates : ℕ) :
    Fintype.card (HadAlgRand K gates)
      = 2 ^ (6 * (K + gates + (K + gates) * (K + gates)) + 2 * (K + gates) + (gates + 1)) := by
  simp only [Fintype.card_prod, card_hadPt, card_hadVarFun, card_optFun, ← pow_add]
  congr 1
  ring

theorem card_hadRand (K gates B : ℕ) :
    Fintype.card (HadRand K gates B)
      = Fintype.card (HadAlgRand K gates) ^ 20
        * (2 ^ (K + gates + (K + gates) * (K + gates)) * (K * 2 ^ (K + gates)) ^ B) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_hadPt, Fintype.card_fun, Fintype.card_fun,
    card_hadConsRand, Fintype.card_fin, Fintype.card_fin]

/-- The proof is one Hadamard table on the quadratic index set, of `2^{M+M²}` entries. -/
theorem hadProofLen_le (K gates : ℕ) :
    hadProofLen K gates ≤ 2 ^ ((K + gates + 1) ^ 2) := by
  have h : (K + gates + 1) ^ 2 = (K + gates) * (K + gates) + 2 * (K + gates) + 1 := by ring
  show Fintype.card (HadPt K gates) ≤ _
  rw [card_hadPt]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- One algebraic round costs `Θ(M²)` random bits. -/
theorem exponent_alg_le (M gates : ℕ) (h : gates ≤ M) :
    6 * (M + M * M) + 2 * M + (gates + 1) ≤ 9 * (M + 1) ^ 2 := by
  have hq : (M + 1) ^ 2 = M * M + 2 * M + 1 := by ring
  rw [hq]
  nlinarith

/-- **The size of the random tape**: with `B = 4n` consistency blocks,
`|HadRand| ≤ 2^{264 (M+1)²} · (2^{264 (M+1)})^n` for `M = K + gates`.

Twenty algebraic rounds and the shared offset cost `Θ(M²)` bits between them; each consistency
block costs only `2M` (a coordinate in `Fin K` and a shift in `GF(2)^M`). -/
theorem card_hadRand_le (K gates n : ℕ) :
    Fintype.card (HadRand K gates (4 * n))
      ≤ 2 ^ (264 * (K + gates + 1) ^ 2) * (2 ^ (264 * (K + gates + 1))) ^ n := by
  have hE := exponent_alg_le (K + gates) gates (by omega)
  have hq : (K + gates + 1) ^ 2 = (K + gates) * (K + gates) + 2 * (K + gates) + 1 := by ring
  have halg : Fintype.card (HadAlgRand K gates) ^ 20
      * 2 ^ (K + gates + (K + gates) * (K + gates))
      ≤ 2 ^ (264 * (K + gates + 1) ^ 2) := by
    rw [card_hadAlgRand, ← pow_mul, ← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    nlinarith [hE, hq]
  have hK2 : K ≤ 2 ^ (K + gates) :=
    le_of_lt (lt_of_le_of_lt (Nat.le_add_right K gates) Nat.lt_two_pow_self)
  have h1 : K * 2 ^ (K + gates) ≤ 2 ^ (2 * (K + gates)) := by
    calc K * 2 ^ (K + gates) ≤ 2 ^ (K + gates) * 2 ^ (K + gates) :=
          Nat.mul_le_mul_right _ hK2
      _ = 2 ^ (2 * (K + gates)) := by rw [← pow_add]; ring_nf
  have h2 : (K * 2 ^ (K + gates)) ^ 4 ≤ 2 ^ (264 * (K + gates + 1)) := by
    calc (K * 2 ^ (K + gates)) ^ 4 ≤ (2 ^ (2 * (K + gates))) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 2 ^ (8 * (K + gates)) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (264 * (K + gates + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcons : (K * 2 ^ (K + gates)) ^ (4 * n) ≤ (2 ^ (264 * (K + gates + 1))) ^ n := by
    calc (K * 2 ^ (K + gates)) ^ (4 * n) = ((K * 2 ^ (K + gates)) ^ 4) ^ n := by rw [pow_mul]
      _ ≤ (2 ^ (264 * (K + gates + 1))) ^ n := Nat.pow_le_pow_left h2 n
  rw [card_hadRand]
  calc Fintype.card (HadAlgRand K gates) ^ 20
        * (2 ^ (K + gates + (K + gates) * (K + gates)) * (K * 2 ^ (K + gates)) ^ (4 * n))
      = Fintype.card (HadAlgRand K gates) ^ 20
          * 2 ^ (K + gates + (K + gates) * (K + gates)) * (K * 2 ^ (K + gates)) ^ (4 * n) := by
        ring
    _ ≤ 2 ^ (264 * (K + gates + 1) ^ 2) * (2 ^ (264 * (K + gates + 1))) ^ n :=
        Nat.mul_le_mul halg hcons

/-! ## The exact randomness complexity

The randomness is *quadratic in the circuit's variable count*, and this section computes it
exactly.

Writing `M = K + gates`, the tape has `2^{121M² + 161M + 20·gates + 20 + B·M} · K^B` elements
(`card_hadRand_eq_pow`), so `log₂|Rand| = 121M² + 161M + 20·gates + 20 + B·(M + log₂K)`.

The quadratic term is a property of the construction: `card_hadRand_ge_pow` shows
`2^{121M²} ≤ |Rand|`. Its source is that the proof table is a function on
`Codes.Hadamard.QuadraticIndex (Fin M) → GF(2)`, a group with `M + M²` coordinates, and every
self-correcting offset is uniform on that whole group: BLR gives closeness only as an average over
the full domain, so an offset drawn from a proper subgroup carries no guarantee. Naming one point of
that group costs `M + M²` bits, and the construction draws `121` of them: six per algebraic round
(the BLR pair, the tensor test's three offsets, the constraint test's one) times twenty rounds,
plus the single shared consistency offset. Even a one-round variant without consistency blocks
spends `2(M+M²)` bits on the BLR pair alone.

The constant `121` is the number of full-domain samples, set by the twenty-fold repetition that
gives `(27/28)²⁰ ≤ 1/2`; a sharper tensor bound would lower it. The `4⌈1/δ⌉` consistency blocks add
only `4⌈1/δ⌉·(M + log₂K)`, which the truncation `⌈1/δ⌉ ≤ K` caps at `4M² + 4M·log₂M`. So the exact
exponent is largest at `gates = 0, K = M, δ = 1/K`, where it is

  `125M² + 161M + 20 + 4M·log₂M`,

with leading coefficient `125`; `125` is not a uniform constant for `(M+1)²` (the `M·log₂M` term
overtakes it at `M = 2²³`) and `126` is the smallest one that is. `card_hadRand_le_sharp` proves
`129`, because it bounds `log₂K` by `M` rather than by `log₂M`. -/

/-- **The exact size of the random tape.** -/
theorem card_hadRand_eq_pow (K gates B : ℕ) :
    Fintype.card (HadRand K gates B)
      = 2 ^ (121 * ((K + gates) * (K + gates)) + 161 * (K + gates) + 20 * gates + 20
          + B * (K + gates)) * K ^ B := by
  have hexp : (6 * (K + gates + (K + gates) * (K + gates)) + 2 * (K + gates) + (gates + 1)) * 20
      + (K + gates + (K + gates) * (K + gates)) + (K + gates) * B
      = 121 * ((K + gates) * (K + gates)) + 161 * (K + gates) + 20 * gates + 20
        + B * (K + gates) := by ring
  rw [card_hadRand, card_hadAlgRand, ← pow_mul, mul_pow, ← pow_mul, ← hexp]
  ring

/-- **The randomness is at least quadratic**: `2^{121 M²} ≤ |HadRand K gates B|` for
`M = K + gates` and `K > 0`.

These are `121` full-domain samples of `Codes.Hadamard.QuadraticIndex (Fin M) → GF(2)` (six per
algebraic round, twenty rounds, plus the shared consistency offset), each costing `M + M²` bits. -/
theorem card_hadRand_ge_pow (K gates B : ℕ) (hK : 0 < K) :
    2 ^ (121 * ((K + gates) * (K + gates))) ≤ Fintype.card (HadRand K gates B) := by
  rw [card_hadRand_eq_pow]
  have hKB : 1 ≤ K ^ B := Nat.one_le_pow _ _ hK
  calc 2 ^ (121 * ((K + gates) * (K + gates)))
      ≤ 2 ^ (121 * ((K + gates) * (K + gates)) + 161 * (K + gates) + 20 * gates + 20
          + B * (K + gates)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ hKB

/-- **The randomness in the truncated regime: `log₂|Rand| ≤ 129·(M+1)²`** for `B = 4n` consistency
blocks with `n ≤ K`.

`128` does not suffice (at `M = 77` the exact exponent already exceeds `128·(M+1)²`), so `129` is
the smallest integer constant of this shape. -/
theorem card_hadRand_le_sharp (K gates n : ℕ) (hn : n ≤ K) :
    Fintype.card (HadRand K gates (4 * n)) ≤ 2 ^ (129 * (K + gates + 1) ^ 2) := by
  have hKle : K ≤ 2 ^ (K + gates) :=
    le_of_lt (lt_of_le_of_lt (Nat.le_add_right K gates) Nat.lt_two_pow_self)
  have hKpow : K ^ (4 * n) ≤ 2 ^ (4 * n * (K + gates)) := by
    calc K ^ (4 * n) ≤ (2 ^ (K + gates)) ^ (4 * n) := Nat.pow_le_pow_left hKle _
      _ = 2 ^ (4 * n * (K + gates)) := by rw [← pow_mul]; ring_nf
  have hnM : n ≤ K + gates := by omega
  have hsq : (K + gates + 1) ^ 2 = (K + gates) * (K + gates) + 2 * (K + gates) + 1 := by ring
  have hmul : 4 * n * (K + gates) ≤ 4 * ((K + gates) * (K + gates)) := by
    have := Nat.mul_le_mul_right (K + gates) (Nat.mul_le_mul_left 4 hnM)
    calc 4 * n * (K + gates) ≤ 4 * (K + gates) * (K + gates) := this
      _ = 4 * ((K + gates) * (K + gates)) := by ring
  rw [card_hadRand_eq_pow]
  calc 2 ^ (121 * ((K + gates) * (K + gates)) + 161 * (K + gates) + 20 * gates + 20
        + 4 * n * (K + gates)) * K ^ (4 * n)
      ≤ 2 ^ (121 * ((K + gates) * (K + gates)) + 161 * (K + gates) + 20 * gates + 20
          + 4 * n * (K + gates)) * 2 ^ (4 * n * (K + gates)) :=
        Nat.mul_le_mul_left _ hKpow
    _ = 2 ^ (121 * ((K + gates) * (K + gates)) + 161 * (K + gates) + 20 * gates + 20
          + 4 * n * (K + gates) + 4 * n * (K + gates)) := by rw [← pow_add]
    _ ≤ 2 ^ (129 * (K + gates + 1) ^ 2) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        rw [hsq]
        omega

/-! ## The randomness bound in terms of `decisionBudget`

With `M = bound + decisionBudget cIn bound` variables, and the randomness measured against
`(decisionBudget cIn bound + q + 1)²` as in `PCP.BGHSV05.ChainLevelRecords`, the bound
`bound ≤ decisionBudget cIn bound` turns the constant `129` of `card_hadRand_le_sharp` into
`4·129 = 516`. -/

/-- For `0 < cIn`, `bound ≤ decisionBudget cIn bound`, so the exponent
`129 (bound + decisionBudget cIn bound + 1)²` is at most `516 (decisionBudget cIn bound + q + 1)²`.
-/
theorem hadRandExponent_le_decisionBudget (cIn bound q : ℕ) (hcIn : 0 < cIn) :
    129 * (bound + decisionBudget cIn bound + 1) ^ 2
      ≤ 516 * (decisionBudget cIn bound + q + 1) ^ 2 := by
  have hb : bound ≤ decisionBudget cIn bound :=
    le_trans (Nat.le_mul_of_pos_left bound hcIn) (le_decisionBudget cIn bound)
  have hstep : bound + decisionBudget cIn bound + 1
      ≤ 2 * (decisionBudget cIn bound + q + 1) := by omega
  calc 129 * (bound + decisionBudget cIn bound + 1) ^ 2
      ≤ 129 * (2 * (decisionBudget cIn bound + q + 1)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hstep 2)
    _ = 516 * (decisionBudget cIn bound + q + 1) ^ 2 := by ring

/-! ## The verifier and its parameters -/

/-- **The Hadamard PCP of proximity for a circuit family, read on the circuit's input wires**: the
query verifier `hadQueryVerifier` with `4⌈1/δ⌉` consistency blocks, perfect completeness
(`hadCompleteness`) and soundness error `1/2` at proximity `δ` (`hadSoundness`). -/
def hadPCPPVerifier (K gates : ℕ) (hK : 0 < K) {X : Type} (Cf : X → PCP.Circuit K)
    (hnum : ∀ x, (Cf x).numVars = K + gates) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    PCP.BGHSV04.PCPPVerifier X K (hadProofLen K gates) 1 (11 * (20 + 4 * ⌈(1 : ℝ) / δ⌉₊))
      (HadRand K gates (4 * ⌈(1 : ℝ) / δ⌉₊)) (circuitInputLanguage Cf) δ (1 / 2) where
  toQueryVerifier := hadQueryVerifier K gates (4 * ⌈(1 : ℝ) / δ⌉₊)
    (fun x => circuitConstraints (Cf x) (hnum x))
  completeness := fun x y hy => hadCompleteness K gates _ Cf hnum x y hy
  soundness := fun x y hfar π => hadSoundness K gates hK Cf hnum hδ0 hδ1 x y hfar π

/-- **The local decision predicate is a conjunction of `20 + 4⌈1/δ⌉` checks of arity `11`.**

This holds by construction: the verifier's `acceptLocal` *is* that conjunction, and the `j`-th
check's eleven slots are `11j, …, 11j+10`. -/
theorem boundedArity_hadPCPPVerifier (K gates : ℕ) (hK : 0 < K) {X : Type}
    (Cf : X → PCP.Circuit K) (hnum : ∀ x, (Cf x).numVars = K + gates) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    BoundedArityLocalPredicate 1 11 (hadPCPPVerifier K gates hK Cf hnum hδ0 hδ1) :=
  ⟨20 + 4 * ⌈(1 : ℝ) / δ⌉₊,
    fun p j => hadCheckPred K gates (4 * ⌈(1 : ℝ) / δ⌉₊)
      (circuitConstraints (Cf p.1) (hnum p.1)) p.2 j,
    fun _ j => hadSel (4 * ⌈(1 : ℝ) / δ⌉₊) j, by omega,
    fun _ j => hadSel_injective _ j, fun _ _ => Iff.rfl⟩

/-- **The Hadamard PCP of proximity for a circuit family, in the truncated proximity regime.**

There are constants `cH, c₀, k` such that for `K > 0` and `1/K ≤ δ ≤ 1` there are a proof length
`pl ≤ 2^{(M+1)²}`, a random tape with at most `2^{cH (M+1)²} · (2^{cH (M+1)})^{⌈1/δ⌉}` elements
and a query count `q ≤ cH·⌈1/δ⌉` (for `M = K + gates`), and, for every circuit family with
`K + gates` variables whose language has a member over every `x`, a PCPP verifier with these
parameters, soundness error `1/2` and a local predicate that is a conjunction of at most `c₀·q`
checks of arity `k`. This is the case `K > 0`, `1/K ≤ δ` of
`PCP.BGHSV05.exists_hadamardCircuitInputPCPP`.

The condition `k ≤ cH` says that the arity of a single check does not exceed the per-sample query
count; enlarging `cH` restores it. -/
theorem exists_hadamardCircuitInputPCPP_dense :
    ∃ cH c₀ k : ℕ, 0 < cH ∧ 0 < c₀ ∧ 0 < k ∧ k ≤ cH ∧
      ∀ (K gates : ℕ) (δ : ℝ), 0 < K → 1 / (K : ℝ) ≤ δ → δ ≤ 1 →
        ∃ (pl q : ℕ) (Rand : Type) (randFintype : Fintype Rand) (_ : Nonempty Rand),
          pl ≤ 2 ^ ((K + gates + 1) ^ 2) ∧
          @Fintype.card Rand randFintype
              ≤ 2 ^ (cH * (K + gates + 1) ^ 2)
                * (2 ^ (cH * (K + gates + 1))) ^ ⌈(1 : ℝ) / δ⌉₊ ∧
          q ≤ cH * ⌈(1 : ℝ) / δ⌉₊ ∧
          ∀ (X : Type) (Cf : X → PCP.Circuit K),
            (∀ x, (Cf x).numVars = K + gates) →
            (∀ x : X, ∃ y : PCP.BGHSV04.ImplicitInput K 1, circuitInputLanguage Cf x y) →
              ∃ V : PCP.BGHSV04.PCPPVerifier X K pl 1 q Rand (circuitInputLanguage Cf) δ (1 / 2),
                BoundedArityLocalPredicate c₀ k V := by
  refine ⟨264, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro K gates δ hK hδK hδ1
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδK
  have hceil : 1 ≤ ⌈(1 : ℝ) / δ⌉₊ := Nat.ceil_pos.2 (by positivity)
  have : NeZero K := ⟨by omega⟩
  refine ⟨hadProofLen K gates, 11 * (20 + 4 * ⌈(1 : ℝ) / δ⌉₊),
    HadRand K gates (4 * ⌈(1 : ℝ) / δ⌉₊), inferInstance, inferInstance,
    hadProofLen_le K gates, card_hadRand_le K gates _, by omega, ?_⟩
  intro X Cf hnum _hinh
  exact ⟨hadPCPPVerifier K gates hK Cf hnum hδ0 hδ1,
    boundedArity_hadPCPPVerifier K gates hK Cf hnum hδ0 hδ1⟩

end

end
end PCP.BGHSV05
