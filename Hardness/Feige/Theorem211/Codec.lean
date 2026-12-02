import Hardness.Feige.Basic
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# A bit-string codec for 3CNF-B formulas

The unary run-length codec `encodeB` / `decodeB` used in the statement of Feige's Theorem 2.1.1
(`Hardness.Feige.maxThreeSatB_gapHard`). A formula is written as six unary numbers per clause
(variable index and sign of each literal), each terminated by `false`.

`runs` is structurally recursive and `encodeB` is a fixed concatenation, so the round trip
`decodeB (encodeB ψ) = ψ` (`decodeB_encodeB`) determines the output bit string of any reduction
that emits its formula through `encodeB`. `encodeB_length_le` bounds the length of the encoding.
-/

noncomputable section

namespace Hardness.Feige

open HastadKhot

/-! ## A parser for 3CNF-B formulas -/

/-- The unary run lengths of a bit string: the numbers whose unary codes, separated by `false`,
make up the string (a final run without a terminating `false` is also counted). -/
def runs : List Bool → List ℕ
  | [] => []
  | false :: t => 0 :: runs t
  | true :: t =>
    match runs t with
    | [] => [1]
    | n :: r => (n + 1) :: r

/-- Read a bit string as a 3CNF-B formula: six run lengths per clause, alternating variable index
and sign. -/
def decodeB (w : List Bool) : CNFB where
  numClauses := (runs w).length / 6
  var k i := (runs w).getD (6 * (k : ℕ) + 2 * (i : ℕ)) 0
  sign k i := decide ((runs w).getD (6 * (k : ℕ) + 2 * (i : ℕ) + 1) 0 % 2 = 1)

/-- Unary blocks, each terminated by a separator. -/
def encodeRuns (ns : List ℕ) : List Bool :=
  ns.flatMap fun n => List.replicate n true ++ [false]

open Turing.MultiTapeTM ComputableInPolyTime in
theorem encodeRuns_computableInPolyTime :
    ComputableInPolyTime encodeRuns (encList encUnary) encBits := by
  have hfield : ComputableInPolyTime (fun n : ℕ => List.replicate n true ++ [false])
      encUnary encBits :=
    bitsAppend (bitsReplicate true) (const [false])
  exact flatMapToBitsWithInput (f := fun _ n => List.replicate n true ++ [false]) id'
    (hfield.comp (snd (encList encUnary) encUnary))

theorem runs_block (n : ℕ) (w : List Bool) :
    runs (List.replicate n true ++ false :: w) = n :: runs w := by
  induction n with
  | zero => simp [runs]
  | succ n ih => simp [List.replicate_succ, runs, ih]

theorem runs_encodeRuns (ns : List ℕ) : runs (encodeRuns ns) = ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change runs ((List.replicate n true ++ [false]) ++ encodeRuns ns) = n :: ns
    rw [List.append_assoc]
    change runs (List.replicate n true ++ false :: encodeRuns ns) = _
    rw [runs_block, ih]

/-- The `6 · numClauses` numbers of the encoding of `ψ`, in clause order: for each literal, its
variable index followed by its sign (`1` for `true`, `0` for `false`). -/
def fieldsB (ψ : CNFB) (j : Fin (6 * ψ.numClauses)) : ℕ :=
  let k : Fin ψ.numClauses := ⟨j.val / 6, by have := j.isLt; omega⟩
  let i : Fin 3 := ⟨(j.val % 6) / 2, by omega⟩
  if j.val % 2 = 0 then ψ.var k i else if ψ.sign k i then 1 else 0

/-- Write a formula in the fixed format accepted by `decodeB`. -/
def encodeB (ψ : CNFB) : List Bool := encodeRuns (List.ofFn (fieldsB ψ))

/-- `decodeB` inverts `encodeB`: the formula is recovered exactly, including clause order and
multiplicities. -/
theorem decodeB_encodeB (ψ : CNFB) : decodeB (encodeB ψ) = ψ := by
  have hn : (decodeB (encodeB ψ)).numClauses = ψ.numClauses := by
    simp [decodeB, encodeB, runs_encodeRuns]
  have ext (φ χ : CNFB) (hn : φ.numClauses = χ.numClauses)
      (hv : ∀ k i, φ.var (Fin.cast hn.symm k) i = χ.var k i)
      (hs : ∀ k i, φ.sign (Fin.cast hn.symm k) i = χ.sign k i) : φ = χ := by
    cases φ with
    | mk m v s =>
      cases χ with
      | mk n w t =>
        dsimp at hn
        subst n
        congr 1
        · funext k i; exact hv k i
        · funext k i; exact hs k i
  apply ext _ _ hn
  · intro k i
    change (runs (encodeB ψ)).getD (6 * k.val + 2 * i.val) 0 = ψ.var k i
    rw [encodeB, runs_encodeRuns, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    simp only [fieldsB]
    have h0 : (6 * k.val + 2 * i.val) / 6 = k.val := by omega
    have h1 : ((6 * k.val + 2 * i.val) % 6) / 2 = i.val := by omega
    have h2 : (6 * k.val + 2 * i.val) % 2 = 0 := by omega
    simp only [h0, h1, h2, ↓reduceIte, Fin.eta]
  · intro k i
    change decide ((runs (encodeB ψ)).getD (6 * k.val + 2 * i.val + 1) 0 % 2 = 1) = ψ.sign k i
    rw [encodeB, runs_encodeRuns, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    simp only [fieldsB]
    have h0 : (6 * k.val + 2 * i.val + 1) / 6 = k.val := by omega
    have h1 : ((6 * k.val + 2 * i.val + 1) % 6) / 2 = i.val := by omega
    have h2 : (6 * k.val + 2 * i.val + 1) % 2 = 1 := by omega
    simp only [h0, h1, h2]
    cases ψ.sign k i <;> rfl

/-- The existing six-field clause format, as a typed Frontier encoding. -/
def cnfBEncoding : CNFB ↪ List Bool :=
  ⟨encodeB, (show Function.LeftInverse decodeB encodeB from decodeB_encodeB).injective⟩

theorem encodeRuns_length_le (ns : List ℕ) (M : ℕ) (h : ∀ n ∈ ns, n ≤ M) :
    (encodeRuns ns).length ≤ ns.length * (M + 1) := by
  induction ns with
  | nil => simp [encodeRuns]
  | cons n ns ih =>
    have hn := h n (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    change ((List.replicate n true ++ [false]) ++ encodeRuns ns).length ≤ _
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    nlinarith

/-- If every variable index of `ψ` is at most `M`, the encoding of `ψ` has length at most
`6 · numClauses · (M + 2)`. -/
theorem encodeB_length_le (ψ : CNFB) (M : ℕ) (h : ∀ k i, ψ.var k i ≤ M) :
    (encodeB ψ).length ≤ 6 * ψ.numClauses * (M + 2) := by
  unfold encodeB
  have hb : ∀ n ∈ List.ofFn (fieldsB ψ), n ≤ M + 1 := by
    intro n hn
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hn
    dsimp [fieldsB]
    split_ifs
    · exact (h _ _).trans (Nat.le_succ M)
    · omega
    · omega
  have ht := encodeRuns_length_le _ (M + 1) hb
  simp only [List.length_ofFn] at ht
  exact ht

example : runs [true, true, false, false] = [2, 0] := rfl

example :
    runs [false, true, false, true, false, true, false, true, true, false, true, false]
      = [0, 1, 1, 1, 2, 1] := rfl

example :
    (decodeB [false, true, false, true, false, true, false, true, true, false, true,
      false]).numClauses = 1 := rfl

end Hardness.Feige

end
