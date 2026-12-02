import UniqueGames.KMS.Encoding.ThreeLin
import PCP.BGHSV05.Machine.Universal.Wire
import UniqueGames.DKKMS.GameEncoding

/-!
# KMS: executable source-table parsing

The source instance in Section 4 is an explicit Boolean table: each of the `m` equation rows has
one bit for each of the `n` variables and one right-hand-side bit.  The semantic source encoder in
`UniqueGames.KMS.Encoding.ThreeLin` is useful for round-trip theorems, but its generic finite-type
decoder uses classical enumeration.  This file supplies the corresponding row-major parser and
validates the three concrete source promises needed by the bundled KMS construction.

The file handles only the input; candidate generation and relation-table emission are done
elsewhere.
-/

namespace UniqueGames.KMS
namespace ExecutableSourceEncoding

open DKKMS
open DKKMS.ThreeLin

open UniqueGames.KMS.SourceEncoding Boolean

/-! ## Row-major source tables -/

/-- The paper's explicit source wire: one block of `n + 1` bits for each equation. -/
abbrev SourceBitString (n m : ℕ) := Fin (m * (n + 1)) → Bool

/-- The product index of one source equation and one bit in its row. -/
def sourceBitIndex {n m : ℕ} (e : Fin m) (j : Fin (n + 1)) : Fin (m * (n + 1)) :=
  finProdFinEquiv (e, j)

/-- Decode the `n` incidence bits in one source row as a finite variable set. -/
def sourceEquationVars {n m : ℕ}
    (bits : SourceBitString n m) (e : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    bits (sourceBitIndex e ⟨i, Nat.lt_succ_of_lt i.isLt⟩) = true

/-- Decode the final bit in one source row as an `F₂` right-hand side. -/
def sourceEquationRhs {n m : ℕ}
    (bits : SourceBitString n m) (e : Fin m) : F2 :=
  boolF2Equiv (bits (sourceBitIndex e (Fin.last n)))

/-- The decoded source table before its cardinality and regularity checks. -/
def sourceTableDecode {n m : ℕ}
    (bits : SourceBitString n m)
    (hcard : ∀ e, (sourceEquationVars bits e).card = 3) :
    ThreeLin (Fin n) (Fin m) where
  vars := sourceEquationVars bits
  card_vars := hcard
  rhs := sourceEquationRhs bits

/-- Check that every decoded equation has exactly three variables. -/
def sourceCardValid? {n m : ℕ} (bits : SourceBitString n m) : Bool :=
  decide (∀ e : Fin m, (sourceEquationVars bits e).card = 3)

/-- Check the pairwise-thin source promise directly on the decoded table. -/
def sourcePairwiseThin? {n m : ℕ} (bits : SourceBitString n m) : Bool :=
  decide (∀ e e' : Fin m, e ≠ e' →
    (sourceEquationVars bits e ∩ sourceEquationVars bits e').card ≤ 1)

/-- Check the degree-five source promise directly on the decoded table. -/
def sourceDegreeFive? {n m : ℕ} (bits : SourceBitString n m) : Bool :=
  decide (∀ i : Fin n,
    (Finset.univ.filter fun e : Fin m => i ∈ sourceEquationVars bits e).card = 5)

theorem sourceCardValid?_iff {n m : ℕ} (bits : SourceBitString n m) :
    sourceCardValid? bits = true ↔
      ∀ e : Fin m, (sourceEquationVars bits e).card = 3 := by
  simp [sourceCardValid?]

theorem sourcePairwiseThin?_iff {n m : ℕ} (bits : SourceBitString n m) :
    sourcePairwiseThin? bits = true ↔
      ∀ e e' : Fin m, e ≠ e' →
        (sourceEquationVars bits e ∩ sourceEquationVars bits e').card ≤ 1 := by
  simp [sourcePairwiseThin?]

theorem sourceDegreeFive?_iff {n m : ℕ} (bits : SourceBitString n m) :
    sourceDegreeFive? bits = true ↔
      ∀ i : Fin n,
        (Finset.univ.filter fun e : Fin m => i ∈ sourceEquationVars bits e).card = 5 := by
  simp [sourceDegreeFive?]

/-! ## The validated executable parser -/

/-- Parse a row-major source wire, rejecting malformed or nonregular tables. -/
def decodeBundledThreeLin? {n m : ℕ}
    (bits : SourceBitString n m) : Option BundledThreeLin := by
  exact if hcard : sourceCardValid? bits = true then
    let hcard' : ∀ e : Fin m, (sourceEquationVars bits e).card = 3 :=
      sourceCardValid?_iff bits |>.1 hcard
    let inst := sourceTableDecode bits hcard'
    if hthin : sourcePairwiseThin? bits = true then
      if hdegree : sourceDegreeFive? bits = true then
        let hthin' : inst.PairwiseThin := by
          change ∀ e e' : Fin m, e ≠ e' →
            (sourceEquationVars bits e ∩ sourceEquationVars bits e').card ≤ 1
          exact (sourcePairwiseThin?_iff bits).1 hthin
        let hdegree' : ∀ i : Fin n,
            (Finset.univ.filter fun e : Fin m => i ∈ inst.vars e).card = 5 := by
          change ∀ i : Fin n,
            (Finset.univ.filter fun e : Fin m =>
              i ∈ sourceEquationVars bits e).card = 5
          exact (sourceDegreeFive?_iff bits).1 hdegree
        some { n := n, m := m, inst := inst, regular := ⟨hthin', hdegree'⟩ }
      else none
    else none
  else none

/-! ## Explicit encoding and round trip -/

/-- Encode a bundled source using the same row-major wire layout as the parser. -/
def encodeBundledThreeLinBits (I : BundledThreeLin) : SourceBitString I.n I.m :=
  fun q =>
    let p := finProdFinEquiv.symm q
    if h : p.2.val < I.n then
      finsetBits (I.inst.vars p.1) ⟨p.2.val, h⟩
    else
      boolF2Equiv.symm (I.inst.rhs p.1)

theorem sourceEquationVars_encode (I : BundledThreeLin) (e : Fin I.m) :
    sourceEquationVars (encodeBundledThreeLinBits I) e = I.inst.vars e := by
  ext i
  simp [sourceEquationVars, encodeBundledThreeLinBits, sourceBitIndex, finsetBits]

theorem sourceEquationRhs_encode (I : BundledThreeLin) (e : Fin I.m) :
    sourceEquationRhs (encodeBundledThreeLinBits I) e = I.inst.rhs e := by
  simp [sourceEquationRhs, encodeBundledThreeLinBits, sourceBitIndex]

theorem sourceCardValid_encode (I : BundledThreeLin) :
    sourceCardValid? (encodeBundledThreeLinBits I) = true := by
  rw [sourceCardValid?_iff]
  intro e
  rw [sourceEquationVars_encode]
  exact I.inst.card_vars e

theorem sourcePairwiseThin_encode (I : BundledThreeLin) :
    sourcePairwiseThin? (encodeBundledThreeLinBits I) = true := by
  rw [sourcePairwiseThin?_iff]
  intro e e' hne
  simpa only [sourceEquationVars_encode] using I.regular.thin e e' hne

theorem sourceDegreeFive_encode (I : BundledThreeLin) :
    sourceDegreeFive? (encodeBundledThreeLinBits I) = true := by
  rw [sourceDegreeFive?_iff]
  intro i
  simpa only [sourceEquationVars_encode] using I.regular.degree i

@[simp] theorem decodeBundledThreeLin?_encode (I : BundledThreeLin) :
    decodeBundledThreeLin? (encodeBundledThreeLinBits I) = some I := by
  have hcard : ∀ e : Fin I.m,
      (sourceEquationVars (encodeBundledThreeLinBits I) e).card = 3 :=
    fun e => by rw [sourceEquationVars_encode]; exact I.inst.card_vars e
  have hthin : ∀ e e' : Fin I.m, e ≠ e' →
      (sourceEquationVars (encodeBundledThreeLinBits I) e ∩
        sourceEquationVars (encodeBundledThreeLinBits I) e').card ≤ 1 := by
    intro e e' hne
    simpa only [sourceEquationVars_encode] using I.regular.thin e e' hne
  have hdegree : ∀ i : Fin I.n,
      (Finset.univ.filter fun e : Fin I.m =>
        i ∈ sourceEquationVars (encodeBundledThreeLinBits I) e).card = 5 := by
    intro i
    simpa only [sourceEquationVars_encode] using I.regular.degree i
  have hinst : sourceTableDecode (encodeBundledThreeLinBits I) hcard = I.inst := by
    cases hI : I.inst with
    | mk vars card_vars rhs =>
        change
          ({ vars := sourceEquationVars (encodeBundledThreeLinBits I),
              card_vars := hcard,
              rhs := sourceEquationRhs (encodeBundledThreeLinBits I) } :
            ThreeLin (Fin I.n) (Fin I.m)) =
          ({ vars := vars, card_vars := card_vars, rhs := rhs } :
            ThreeLin (Fin I.n) (Fin I.m))
        have hvars : sourceEquationVars (encodeBundledThreeLinBits I) = vars := by
          funext e
          simpa [hI] using sourceEquationVars_encode I e
        have hrhs : sourceEquationRhs (encodeBundledThreeLinBits I) = rhs := by
          funext e
          simpa [hI] using sourceEquationRhs_encode I e
        cases hvars
        cases hrhs
        rfl
  unfold decodeBundledThreeLin?
  rw [dite_eq_left (sourceCardValid_encode I)]
  dsimp
  have hthinBool : sourcePairwiseThin? (encodeBundledThreeLinBits I) = true :=
    sourcePairwiseThin_encode I
  have hdegreeBool : sourceDegreeFive? (encodeBundledThreeLinBits I) = true :=
    sourceDegreeFive_encode I
  rw [dite_eq_left hthinBool, dite_eq_left hdegreeBool]
  simp only [hinst]

/-!
## Raw executable source table

The decoder above produces a `BundledThreeLin`.  The following representation is the executable
one: it does not use `F₂`, a generic finite-type enumeration, or a proof-valued regularity test, so
its validity booleans can be evaluated from the input wire directly.
-/

namespace Raw

/-- A source table with Boolean right-hand sides and no proof fields. -/
structure SourceTable (n m : ℕ) where
  vars : Fin m → Fin n → Bool
  rhs : Fin m → Bool

/-- An explicit list of all coordinates of `Fin n`, avoiding a generic finite-type enumeration. -/
def finList : (n : ℕ) → List (Fin n)
  | 0 => []
  | n + 1 =>
      ⟨n, Nat.lt_succ_self n⟩ ::
        (finList n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Row-major source index, implemented by explicit arithmetic. -/
def sourceBitIndex {n m : ℕ} (e : Fin m) (j : Fin (n + 1)) : Fin (m * (n + 1)) := by
  refine ⟨e.val * (n + 1) + j.val, ?_⟩
  calc
    e.val * (n + 1) + j.val < e.val * (n + 1) + (n + 1) :=
      Nat.add_lt_add_left j.isLt _
    _ = (e.val + 1) * (n + 1) := by
      rw [Nat.add_mul]
      simp
    _ ≤ m * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt e.isLt)

/-- Decode one wire position into its row and within-row coordinate. -/
def sourceBitDecodeIndex {n m : ℕ} (q : Fin (m * (n + 1))) : Fin m × Fin (n + 1) := by
  have hq : q.val < (n + 1) * m := by
    simpa only [Nat.mul_comm] using q.isLt
  exact
    (⟨q.val / (n + 1), Nat.div_lt_of_lt_mul hq⟩,
      ⟨q.val % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩)

/-- The incidence bit for one row and variable coordinate. -/
def sourceVarBit {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) (e : Fin m) (i : Fin n) : Bool :=
  bits (sourceBitIndex e ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- One incidence row decoded from an explicit source wire. -/
def sourceEquationVars {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) (e : Fin m) : List (Fin n) :=
  (finList n).filter (sourceVarBit bits e)

/-- The Boolean right-hand side decoded from an explicit source wire. -/
def sourceEquationRhs {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) (e : Fin m) : Bool :=
  bits (sourceBitIndex e (Fin.last n))

/-- Decode the raw table without validating the source promises. -/
def sourceTableDecode {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) : SourceTable n m :=
  { vars := sourceVarBit bits, rhs := sourceEquationRhs bits }

/-- Encode a raw source table back into the explicit row-major wire. -/
def encodeSourceTable {n m : ℕ} (T : SourceTable n m) :
    Fin (m * (n + 1)) → Bool := fun q =>
  let e := q.val / (n + 1)
  let j := q.val % (n + 1)
  if he : e < m then
    if hj : j < n then
      T.vars ⟨e, he⟩ ⟨j, hj⟩
    else
      T.rhs ⟨e, he⟩
  else
    false

@[simp] theorem sourceBitIndex_div {n m : ℕ} (e : Fin m) (j : Fin (n + 1)) :
    (sourceBitIndex e j).val / (n + 1) = e.val := by
  change (e.val * (n + 1) + j.val) / (n + 1) = e.val
  rw [show e.val * (n + 1) + j.val = j.val + e.val * (n + 1) by
    rw [Nat.add_comm]]
  rw [show j.val + e.val * (n + 1) = j.val + (n + 1) * e.val by
    rw [Nat.mul_comm e.val (n + 1)]]
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_succ n), Nat.div_eq_of_lt j.isLt]
  simp

@[simp] theorem sourceBitIndex_mod {n m : ℕ} (e : Fin m) (j : Fin (n + 1)) :
    (sourceBitIndex e j).val % (n + 1) = j.val := by
  change (e.val * (n + 1) + j.val) % (n + 1) = j.val
  rw [show e.val * (n + 1) + j.val = j.val + e.val * (n + 1) by
    rw [Nat.add_comm]]
  rw [show j.val + e.val * (n + 1) = j.val + (n + 1) * e.val by
    rw [Nat.mul_comm e.val (n + 1)]]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

theorem encodeSourceTable_sourceBitIndex_var {n m : ℕ}
    (T : SourceTable n m) (e : Fin m) (i : Fin n) :
    encodeSourceTable T (sourceBitIndex e ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = T.vars e i := by
  simp [encodeSourceTable]

theorem encodeSourceTable_sourceBitIndex_rhs {n m : ℕ}
    (T : SourceTable n m) (e : Fin m) :
    encodeSourceTable T (sourceBitIndex e (Fin.last n)) = T.rhs e := by
  simp [encodeSourceTable]

theorem sourceTableDecode_encode {n m : ℕ} (T : SourceTable n m) :
    sourceTableDecode (encodeSourceTable T) = T := by
  cases T with
  | mk vars rhs =>
      change
        ({ vars := sourceVarBit (encodeSourceTable { vars := vars, rhs := rhs }),
            rhs := sourceEquationRhs (encodeSourceTable { vars := vars, rhs := rhs }) } :
          SourceTable n m) = { vars := vars, rhs := rhs }
      have hvars :
          sourceVarBit (encodeSourceTable { vars := vars, rhs := rhs }) = vars := by
        funext e i
        exact encodeSourceTable_sourceBitIndex_var ⟨vars, rhs⟩ e i
      have hrhs :
          sourceEquationRhs (encodeSourceTable { vars := vars, rhs := rhs }) = rhs := by
        funext e
        exact encodeSourceTable_sourceBitIndex_rhs ⟨vars, rhs⟩ e
      rw [hvars, hrhs]

/-- The number of variables marked in one raw source row. -/
def sourceRowVarCount {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) (e : Fin m) : ℕ :=
  (finList n).filter (sourceVarBit bits e) |>.length

/-- The number of variables shared by two raw source rows. -/
def sourceRowsShareCount {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) (e e' : Fin m) : ℕ :=
  (finList n).filter (fun i => sourceVarBit bits e i && sourceVarBit bits e' i) |>.length

/-- The number of source rows containing one variable coordinate. -/
def sourceVariableDegree {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) (i : Fin n) : ℕ :=
  (finList m).filter (fun e => sourceVarBit bits e i) |>.length

/-- The row-cardinality check for the raw source table. -/
def sourceCardValid? {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) : Bool :=
  (finList m).all (fun e => Nat.beq (sourceRowVarCount bits e) 3)

/-- The pairwise-thinness check for the raw source table. -/
def sourcePairwiseThin? {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) : Bool :=
  (finList m).all (fun e =>
    (finList m).all (fun e' =>
      if e.val == e'.val then true else Nat.ble (sourceRowsShareCount bits e e') 1))

/-- The degree-five check for the raw source table. -/
def sourceDegreeFive? {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) : Bool :=
  (finList n).all (fun i => Nat.beq (sourceVariableDegree bits i) 5)

/-- Decode only raw source wires whose three source promises all pass. -/
def decodeSourceTable? {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) : Option (SourceTable n m) := by
  exact if hcard : sourceCardValid? bits = true then
    if hthin : sourcePairwiseThin? bits = true then
      if hdegree : sourceDegreeFive? bits = true then
        some (sourceTableDecode bits)
      else none
    else none
  else none

theorem decodeSourceTable?_encode {n m : ℕ} (T : SourceTable n m)
    (hcard : sourceCardValid? (encodeSourceTable T) = true)
    (hthin : sourcePairwiseThin? (encodeSourceTable T) = true)
    (hdegree : sourceDegreeFive? (encodeSourceTable T) = true) :
    decodeSourceTable? (encodeSourceTable T) = some T := by
  unfold decodeSourceTable?
  rw [dite_eq_left hcard, dite_eq_left hthin, dite_eq_left hdegree]
  rw [sourceTableDecode_encode]

/-! ## Raw-to-semantic source representation -/

/-- Every coordinate occurs in the explicit `Fin` list. -/
theorem finList_mem (n : ℕ) (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ finList (n + 1)
        exact List.mem_cons.mpr (Or.inl rfl)
      · change (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ∈ finList (n + 1)
        exact List.mem_cons.mpr (Or.inr
          (List.mem_map.mpr ⟨j, ih j, rfl⟩))

/-- The explicit coordinate list has no duplicate entries. -/
theorem finList_nodup (n : ℕ) : (finList n).Nodup := by
  induction n with
  | zero => simp [finList]
  | succ n ih =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ?_⟩
      · intro h
        rcases List.mem_map.mp h with ⟨j, hmap⟩
        have hval := congrArg Fin.val hmap.2
        change j.val = n at hval
        exact (Nat.ne_of_lt j.isLt) hval
      · apply List.Nodup.map
        · intro j₁ j₂ h
          apply Fin.ext
          simpa using congrArg Fin.val h
        · exact ih

theorem finList_toFinset (n : ℕ) : (finList n).toFinset = Finset.univ := by
  ext i
  rw [List.mem_toFinset]
  constructor
  · intro hi
    simp
  · intro hi
    exact finList_mem n i

theorem finList_filter_toFinset {n : ℕ} (p : Fin n → Bool) :
    ((finList n).filter p).toFinset =
      (Finset.univ : Finset (Fin n)).filter (fun i => p i = true) := by
  rw [List.toFinset_filter, finList_toFinset]

/-- The semantic incidence finset represented by one raw source row. -/
def sourceTableVarsFinset {n m : ℕ} (T : SourceTable n m) (e : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => T.vars e i = true)

theorem sourceRowVarCount_sourceTableDecode {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) (e : Fin m) :
    sourceRowVarCount bits e =
      (sourceTableVarsFinset (sourceTableDecode bits) e).card := by
  have hnodup :
      ((finList n).filter (sourceVarBit bits e)).Nodup :=
    (finList_nodup n).filter _
  unfold sourceRowVarCount sourceTableVarsFinset sourceTableDecode
  rw [← List.toFinset_card_of_nodup hnodup, finList_filter_toFinset]

theorem sourceRowsShareCount_sourceTableDecode {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) (e e' : Fin m) :
    sourceRowsShareCount bits e e' =
      (sourceTableVarsFinset (sourceTableDecode bits) e ∩
        sourceTableVarsFinset (sourceTableDecode bits) e').card := by
  have hnodup :
      ((finList n).filter
        (fun i => sourceVarBit bits e i && sourceVarBit bits e' i)).Nodup :=
    (finList_nodup n).filter _
  unfold sourceRowsShareCount sourceTableVarsFinset sourceTableDecode
  rw [← List.toFinset_card_of_nodup hnodup, finList_filter_toFinset]
  congr 1
  ext i
  simp [Bool.and_eq_true]

theorem sourceVariableDegree_sourceTableDecode {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) (i : Fin n) :
    sourceVariableDegree bits i =
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset (sourceTableDecode bits) e)).card := by
  have hnodup :
      ((finList m).filter (fun e => sourceVarBit bits e i)).Nodup :=
    (finList_nodup m).filter _
  unfold sourceVariableDegree sourceTableVarsFinset sourceTableDecode
  rw [← List.toFinset_card_of_nodup hnodup, finList_filter_toFinset]
  congr 1
  ext e
  simp

theorem sourceCardValid_condition {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool)
    (hcard : sourceCardValid? bits = true) :
    ∀ e : Fin m,
      (sourceTableVarsFinset (sourceTableDecode bits) e).card = 3 := by
  have hall := (List.all_eq_true.mp hcard)
  intro e
  have hvalue : Nat.beq (sourceRowVarCount bits e) 3 = true :=
    hall e (finList_mem m e)
  have hcount : sourceRowVarCount bits e = 3 := by
    simpa using hvalue
  rw [sourceRowVarCount_sourceTableDecode] at hcount
  exact hcount

theorem sourcePairwiseThin_condition {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool)
    (hthin : sourcePairwiseThin? bits = true) :
    ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset (sourceTableDecode bits) e ∩
        sourceTableVarsFinset (sourceTableDecode bits) e').card ≤ 1 := by
  have hall := (List.all_eq_true.mp hthin)
  intro e e' hne
  have hinner := (List.all_eq_true.mp (hall e (finList_mem m e))) e'
    (finList_mem m e')
  have hneq : e.val ≠ e'.val := by
    intro heq
    apply hne
    exact Fin.ext heq
  have hle : sourceRowsShareCount bits e e' ≤ 1 := by
    simpa [hneq] using hinner
  rw [sourceRowsShareCount_sourceTableDecode] at hle
  exact hle

theorem sourceDegreeFive_condition {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool)
    (hdegree : sourceDegreeFive? bits = true) :
    ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset (sourceTableDecode bits) e)).card = 5 := by
  have hall := (List.all_eq_true.mp hdegree)
  intro i
  have hvalue : Nat.beq (sourceVariableDegree bits i) 5 = true :=
    hall i (finList_mem n i)
  have hdegree' : sourceVariableDegree bits i = 5 := by
    simpa using hvalue
  rw [sourceVariableDegree_sourceTableDecode] at hdegree'
  exact hdegree'

/-- Attach the `ThreeLin` proof field to a raw Boolean source table. -/
def sourceTableToThreeLin {n m : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3) :
    ThreeLin (Fin n) (Fin m) where
  vars := sourceTableVarsFinset T
  card_vars := hcard
  rhs := fun e => boolF2Equiv (T.rhs e)

/-- Convert a validated raw source table to the bundled regular source used by the KMS
construction. -/
def sourceTableToBundled {n m : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5) :
    BundledThreeLin := by
  let inst := sourceTableToThreeLin T hcard
  exact { n := n, m := m, inst := inst, regular := ⟨hthin, hdegree⟩ }

/-- The raw table obtained from a bundled regular source. -/
def sourceTableEncode (I : BundledThreeLin) : SourceTable I.n I.m :=
  { vars := fun e i => SourceEncoding.finsetBits (I.inst.vars e) i
    rhs := fun e => boolF2Equiv.symm (I.inst.rhs e) }

theorem sourceTableVarsFinset_encode (I : BundledThreeLin) (e : Fin I.m) :
    sourceTableVarsFinset (sourceTableEncode I) e = I.inst.vars e := by
  ext i
  simp [sourceTableVarsFinset, sourceTableEncode, SourceEncoding.finsetBits]

theorem sourceCardValid_encode (I : BundledThreeLin) :
    sourceCardValid? (encodeSourceTable (sourceTableEncode I)) = true := by
  apply List.all_eq_true.mpr
  intro e he
  have hcount := sourceRowVarCount_sourceTableDecode
    (encodeSourceTable (sourceTableEncode I)) e
  rw [sourceTableDecode_encode, sourceTableVarsFinset_encode,
    I.inst.card_vars e] at hcount
  simpa using hcount

theorem sourcePairwiseThin_encode (I : BundledThreeLin) :
    sourcePairwiseThin? (encodeSourceTable (sourceTableEncode I)) = true := by
  apply List.all_eq_true.mpr
  intro e he
  apply List.all_eq_true.mpr
  intro e' he'
  by_cases hEq : e = e'
  · subst e'
    simp
  · have hle : sourceRowsShareCount (encodeSourceTable (sourceTableEncode I)) e e' ≤ 1 := by
      rw [sourceRowsShareCount_sourceTableDecode, sourceTableDecode_encode,
        sourceTableVarsFinset_encode, sourceTableVarsFinset_encode]
      exact I.regular.thin e e' hEq
    have hval : e.val ≠ e'.val := by
      intro heq
      apply hEq
      exact Fin.ext heq
    simpa [hval] using hle

theorem sourceDegreeFive_encode (I : BundledThreeLin) :
    sourceDegreeFive? (encodeSourceTable (sourceTableEncode I)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hdegree := sourceVariableDegree_sourceTableDecode
    (encodeSourceTable (sourceTableEncode I)) i
  rw [sourceTableDecode_encode] at hdegree
  have hdegree_target :
      (Finset.univ.filter
        (fun e : Fin I.m => i ∈ sourceTableVarsFinset (sourceTableEncode I) e)).card = 5 := by
    simpa only [sourceTableVarsFinset_encode] using I.regular.degree i
  rw [hdegree_target] at hdegree
  simpa using hdegree

theorem sourceTableToBundled_encode (I : BundledThreeLin)
    (hcard : ∀ e : Fin I.m,
      (sourceTableVarsFinset (sourceTableEncode I) e).card = 3)
    (hthin : ∀ e e' : Fin I.m, e ≠ e' →
      (sourceTableVarsFinset (sourceTableEncode I) e ∩
        sourceTableVarsFinset (sourceTableEncode I) e').card ≤ 1)
    (hdegree : ∀ i : Fin I.n,
      (Finset.univ.filter
        (fun e : Fin I.m => i ∈ sourceTableVarsFinset (sourceTableEncode I) e)).card = 5) :
    sourceTableToBundled (sourceTableEncode I) hcard hthin hdegree = I := by
  have hvars : sourceTableVarsFinset (sourceTableEncode I) = I.inst.vars := by
    funext e
    exact sourceTableVarsFinset_encode I e
  have hinst : sourceTableToThreeLin (sourceTableEncode I) hcard = I.inst := by
    rw [DKKMS.ThreeLin.mk.injEq]
    exact ⟨hvars, by
      funext e
      simp [sourceTableToThreeLin, sourceTableEncode]⟩
  unfold sourceTableToBundled
  dsimp
  rw [DKKMS.BundledThreeLin.mk.injEq]
  exact ⟨rfl, rfl, heq_of_eq hinst⟩

/-- Parse a raw source wire into a `BundledThreeLin`, rejecting wires that fail one of the three
source promises. -/
def decodeBundledThreeLinFromRawBits? {n m : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) : Option BundledThreeLin := by
  exact if hcard : sourceCardValid? bits = true then
    let hcard' : ∀ e : Fin m,
        (sourceTableVarsFinset (sourceTableDecode bits) e).card = 3 :=
      sourceCardValid_condition bits hcard
    if hthin : sourcePairwiseThin? bits = true then
      let hthin' : ∀ e e' : Fin m, e ≠ e' →
          (sourceTableVarsFinset (sourceTableDecode bits) e ∩
            sourceTableVarsFinset (sourceTableDecode bits) e').card ≤ 1 :=
        sourcePairwiseThin_condition bits hthin
      if hdegree : sourceDegreeFive? bits = true then
        let hdegree' : ∀ i : Fin n,
            (Finset.univ.filter
              (fun e : Fin m => i ∈ sourceTableVarsFinset
                (sourceTableDecode bits) e)).card = 5 :=
          sourceDegreeFive_condition bits hdegree
        some (sourceTableToBundled (sourceTableDecode bits) hcard' hthin' hdegree')
      else none
    else none
  else none

@[simp] theorem decodeBundledThreeLinFromRawBits?_encode (I : BundledThreeLin) :
    decodeBundledThreeLinFromRawBits?
      (encodeSourceTable (sourceTableEncode I)) = some I := by
  have hcard : ∀ e : Fin I.m,
      (sourceTableVarsFinset (sourceTableEncode I) e).card = 3 := by
    intro e
    rw [sourceTableVarsFinset_encode]
    exact I.inst.card_vars e
  have hthin : ∀ e e' : Fin I.m, e ≠ e' →
      (sourceTableVarsFinset (sourceTableEncode I) e ∩
        sourceTableVarsFinset (sourceTableEncode I) e').card ≤ 1 := by
    intro e e' hne
    simpa only [sourceTableVarsFinset_encode] using I.regular.thin e e' hne
  have hdegree : ∀ i : Fin I.n,
      (Finset.univ.filter
        (fun e : Fin I.m => i ∈ sourceTableVarsFinset (sourceTableEncode I) e)).card = 5 := by
    intro i
    simpa only [sourceTableVarsFinset_encode] using I.regular.degree i
  unfold decodeBundledThreeLinFromRawBits?
  rw [dite_eq_left (sourceCardValid_encode I)]
  rw [dite_eq_left (sourcePairwiseThin_encode I)]
  rw [dite_eq_left (sourceDegreeFive_encode I)]
  simp only [sourceTableDecode_encode]
  congr 1
  apply sourceTableToBundled_encode

end Raw

end ExecutableSourceEncoding
end UniqueGames.KMS

namespace UniqueGames.KMS.ComputationalEncoding

open PCP.BGHSV05

/-- The left input word: `n` and `m` in unary, followed by the self-delimiting encoding of the
row-major source bit string. -/
def rawSourceThinInputWord {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) : List Bool :=
  universalUnaryNat n ++ universalUnaryNat m ++
    universalEncodeWord (List.ofFn bits)

/-- Decodes a left input word into `(n, m, source bits)`; `none` unless the word is exactly two
unary numbers followed by one self-delimiting word. -/
def rawSourceThinDecodeInput : List Bool → Option (ℕ × ℕ × List Bool)
  | bits =>
      match universalDecodeUnary bits with
      | none => none
      | some (n, rest₁) =>
          match universalDecodeUnary rest₁ with
          | none => none
          | some (m, rest₂) =>
              match universalDecodeWord rest₂ with
              | some (source, []) => some (n, m, source)
              | _ => none

theorem rawSourceThinInputWord_decodeInput {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceThinDecodeInput (rawSourceThinInputWord bits) =
      some (n, m, List.ofFn bits) := by
  simp only [rawSourceThinDecodeInput, rawSourceThinInputWord]
  have hassoc : universalUnaryNat n ++ universalUnaryNat m ++
      universalEncodeWord (List.ofFn bits) =
      universalUnaryNat n ++
        (universalUnaryNat m ++ universalEncodeWord (List.ofFn bits)) := by
    simp [List.append_assoc]
  rw [hassoc, universalDecodeUnary_unaryNat]
  simp only
  rw [universalDecodeUnary_unaryNat]
  simp only
  have hword := universalDecodeWord_encode (List.ofFn bits) []
  have hword' : universalDecodeWord (universalEncodeWord (List.ofFn bits)) =
      some (List.ofFn bits, []) := by
    simpa using hword
  rw [hword']

open DKKMS ExecutableSourceEncoding

noncomputable section

/-- Recover a fixed-size source bit function from a decoded list, using `false` outside the
declared row-major source width.  The total input map checks that no such padding is used. -/
def rawSourceBitsOfList (n m : ℕ) (source : List Bool) : SourceBitString n m :=
  fun i => source.getD i.val false

theorem rawSourceBitsOfList_ofFn {n m : ℕ}
    (bits : SourceBitString n m) :
    rawSourceBitsOfList n m (List.ofFn bits) = bits := by
  funext i
  simp [rawSourceBitsOfList, List.getD_eq_getElem?_getD, i.isLt]

/-- The self-delimiting source wire for a bundled regular `3`-Lin instance. -/
def bundledThreeLinInputWire (I : BundledThreeLin) : List Bool :=
  rawSourceThinInputWord (ExecutableSourceEncoding.encodeBundledThreeLinBits I)

/-- Parse a self-delimiting source wire, retaining only valid regular source tables. -/
def bundledThreeLinInputDecode (input : List Bool) : Option BundledThreeLin :=
  match rawSourceThinDecodeInput input with
  | some (n, m, source) =>
      if _hlength : source.length = m * (n + 1) then
        decodeBundledThreeLin? (rawSourceBitsOfList n m source)
      else none
  | none => none

theorem bundledThreeLinInputDecode_encode (I : BundledThreeLin) :
    bundledThreeLinInputDecode (bundledThreeLinInputWire I) = some I := by
  unfold bundledThreeLinInputDecode bundledThreeLinInputWire
  rw [rawSourceThinInputWord_decodeInput]
  simp only
  have hlength : (List.ofFn (ExecutableSourceEncoding.encodeBundledThreeLinBits I)).length =
      I.m * (I.n + 1) := by simp
  split
  · next h =>
      rw [rawSourceBitsOfList_ofFn]
      rw [decodeBundledThreeLin?_encode]
  · next h =>
      exact (h hlength).elim

/-- A concrete source `InstanceEncoding` for the self-delimiting row-major wire. -/
def bundledThreeLinInputEncoding : InstanceEncoding BundledThreeLin where
  encode := bundledThreeLinInputWire
  decode? := bundledThreeLinInputDecode
  decode?_encode := bundledThreeLinInputDecode_encode

end

end UniqueGames.KMS.ComputationalEncoding
