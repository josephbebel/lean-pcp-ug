import UniqueGames.KhotODonnell.Computable.Leaves
import UniqueGames.DKKMS.Weighted.UnaryVectorReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace UniqueGames.KhotODonnell

namespace RamMult

/-- The natural number one cube bit is stored as. -/
def bitNat (b : Bool) : ℕ := if b then 1 else 0

end RamMult

namespace RamInstance

/-- **The acceptance table is row-major.** -/
theorem accIndex (Q : DKKMS.MultWeightedGame) (e : Fin Q.nE) (x : Fin Q.sA) (y : Fin Q.sB) :
    ((finProdFinEquiv (e, finProdFinEquiv (x, y)) : Fin (Q.nE * (Q.sA * Q.sB))) : ℕ)
      = (e : ℕ) * (Q.sA * Q.sB) + ((x : ℕ) * Q.sB + (y : ℕ)) := by
  simp only [finProdFinEquiv_apply_val]
  ring

/-- Reading the acceptance table at the row-major offset returns the acceptance bit. -/
theorem accBits_getD (Q : DKKMS.MultWeightedGame) (e : Fin Q.nE) (x : Fin Q.sA) (y : Fin Q.sB) :
    Q.accBits.getD ((e : ℕ) * (Q.sA * Q.sB) + ((x : ℕ) * Q.sB + (y : ℕ))) false
      = Q.acc e x y := by
  have h := congrFun (congrFun (congrFun Q.decodeAcc_accBits e) x) y
  rw [DKKMS.MultWeightedGame.decodeAcc, DKKMS.bitAt, accIndex] at h
  exact h

/-- The row-major offset is inside the table. -/
theorem accIndex_lt (Q : DKKMS.MultWeightedGame) (e : Fin Q.nE) (x : Fin Q.sA) (y : Fin Q.sB) :
    (e : ℕ) * (Q.sA * Q.sB) + ((x : ℕ) * Q.sB + (y : ℕ)) < Q.nE * (Q.sA * Q.sB) := by
  rw [← accIndex]
  exact (finProdFinEquiv (e, finProdFinEquiv (x, y))).isLt

end RamInstance

namespace RamUnique

open scoped BigOperators
open ComputableLeaves (isUniqueGameB)
open RamMult (bitNat)

/-! ## §1  A permutation matrix is a matrix with unit row and column sums

Nothing in this section mentions the machine.  `isUniqueGameB_iff_counts` is the whole
mathematical content of the file. -/

/-- `∑ a, bitNat (p a) = 1` says exactly that `p` holds at one point. -/
theorem sum_bitNat_eq_one_iff {α : Type*} [Fintype α] (p : α → Bool) :
    (∑ a, bitNat (p a)) = 1 ↔ ∃! a, p a = true := by
  classical
  have hcard : (∑ a, bitNat (p a))
      = (Finset.univ.filter fun a => p a = true).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun a _ => by cases p a <;> simp [bitNat]
  rw [hcard, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have hmem : a ∈ Finset.univ.filter fun b => p b = true := by
      rw [ha]; exact Finset.mem_singleton_self a
    refine ⟨a, by simpa using hmem, fun b hb => ?_⟩
    have : b ∈ Finset.univ.filter fun c => p c = true := by simp [hb]
    rw [ha] at this
    simpa using this
  · rintro ⟨a, ha, hu⟩
    refine ⟨a, ?_⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hb => hu b hb, fun hb => hb ▸ ha⟩

/-- `Nat.card` of a subtype is `1` exactly when the predicate is uniquely satisfied.  Stated in
`Nat.card`, which takes no `Fintype` argument, so it matches on subtype structure alone. -/
theorem natCard_subtype_eq_one_iff {α : Type*} (p : α → Prop) :
    Nat.card {a // p a} = 1 ↔ ∃! a, p a := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hsub, ⟨a, ha⟩⟩
    exact ⟨a, ha, fun b hb => congrArg Subtype.val (hsub.elim ⟨b, hb⟩ ⟨a, ha⟩)⟩
  · rintro ⟨a, ha, hu⟩
    exact ⟨⟨fun x y => Subtype.ext ((hu _ x.2).trans (hu _ y.2).symm)⟩, ⟨⟨a, ha⟩⟩⟩

/-- **The unique-game test as a pair of uniqueness conditions.**  Each edge's acceptance matrix
must have exactly one accepting entry in every row *and* in every column. -/
theorem isUniqueGameB_iff_unique (Q : DKKMS.MultWeightedGame) :
    isUniqueGameB Q = true ↔
      ((∀ (e : Fin Q.nE) (x : Fin Q.sA), ∃! y : Fin Q.sB, Q.acc e x y = true) ∧
        (∀ (e : Fin Q.nE) (y : Fin Q.sB), ∃! x : Fin Q.sA, Q.acc e x y = true)) := by
  rw [isUniqueGameB, decide_eq_true_iff]
  constructor
  · intro h
    constructor
    · intro e x
      obtain ⟨f, hf, -⟩ := h e
      exact ⟨f x, (hf x (f x)).2 rfl, fun y hy => ((hf x y).1 hy).symm⟩
    · intro e y
      obtain ⟨f, hf, hcard⟩ := h e
      have := (natCard_subtype_eq_one_iff (fun σ : Fin Q.sA => f σ = y)).1 (hcard y)
      obtain ⟨x, hx, hu⟩ := this
      exact ⟨x, (hf x y).2 hx, fun x' hx' => hu x' ((hf x' y).1 hx')⟩
  · rintro ⟨hrow, hcol⟩ e
    choose f hf1 hf2 using fun x => hrow e x
    refine ⟨f, fun x y => ⟨fun hxy => (hf2 x y hxy).symm, fun hxy => hxy ▸ hf1 x⟩, fun y => ?_⟩
    rw [natCard_subtype_eq_one_iff]
    obtain ⟨x₀, hx₀, hu₀⟩ := hcol e y
    refine ⟨x₀, (hf2 x₀ y hx₀).symm, fun x hx => ?_⟩
    exact hu₀ x (hx ▸ hf1 x)

/-- **The unique-game test as two count conditions**, the form the machine computes. -/
theorem isUniqueGameB_iff_counts (Q : DKKMS.MultWeightedGame) :
    isUniqueGameB Q = true ↔
      ((∀ (e : Fin Q.nE) (x : Fin Q.sA), (∑ y, bitNat (Q.acc e x y)) = 1) ∧
        (∀ (e : Fin Q.nE) (y : Fin Q.sB), (∑ x, bitNat (Q.acc e x y)) = 1)) := by
  rw [isUniqueGameB_iff_unique]
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨fun e x => (sum_bitNat_eq_one_iff _).2 (hr e x),
      fun e y => (sum_bitNat_eq_one_iff (fun x => Q.acc e x y)).2 (hc e y)⟩
  · rintro ⟨hr, hc⟩
    exact ⟨fun e x => (sum_bitNat_eq_one_iff _).1 (hr e x),
      fun e y => (sum_bitNat_eq_one_iff (fun x => Q.acc e x y)).1 (hc e y)⟩

end RamUnique

namespace ComputableLeaves

open DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-- The acceptance table occupies the suffix after the eight paired fields. -/
def encodedAcceptanceTable (w : List Bool) : List Bool :=
  wirePairSuffix^[8] w

@[simp] theorem encodedAcceptanceTable_encode (Q : MultWeightedGame) :
    encodedAcceptanceTable Q.encode = Q.accBits := by
  simp [encodedAcceptanceTable, MultWeightedGame.encode, Function.iterate_succ_apply']

@[fun_prop] theorem encodedAcceptanceTable_computableInPolyTime :
    ComputableInPolyTime encodedAcceptanceTable encBits encBits :=
  unaryVectorSuffix_computableInPolyTime id' (const 8)

def encodedRightAlphabetSize (w : List Bool) : ℕ := unaryVectorEntry w 3

def encodedEdgeCount (w : List Bool) : ℕ := unaryVectorEntry w 4

@[simp] theorem encodedRightAlphabetSize_encode (Q : MultWeightedGame) :
    encodedRightAlphabetSize Q.encode = Q.sB := by
  simp [encodedRightAlphabetSize, MultWeightedGame.encode, unaryVectorEntry,
    Function.iterate_succ_apply', unary]

@[simp] theorem encodedEdgeCount_encode (Q : MultWeightedGame) :
    encodedEdgeCount Q.encode = Q.nE := by
  simp [encodedEdgeCount, MultWeightedGame.encode, unaryVectorEntry,
    Function.iterate_succ_apply', unary]

@[fun_prop] theorem encodedRightAlphabetSize_computableInPolyTime :
    ComputableInPolyTime encodedRightAlphabetSize encBits encUnary :=
  unaryVectorEntry_computableInPolyTime id' (const 3)

@[fun_prop] theorem encodedEdgeCount_computableInPolyTime :
    ComputableInPolyTime encodedEdgeCount encBits encUnary :=
  unaryVectorEntry_computableInPolyTime id' (const 4)

/-- Read the row-major acceptance bit at edge `e`, row `x` and column `y`. -/
def encodedAcceptanceBit (w : List Bool) (e x y : ℕ) : Bool :=
  (encodedAcceptanceTable w).getD
    (e * (MultWeightedGame.encodedLeftAlphabetSize w * encodedRightAlphabetSize w) +
      (x * encodedRightAlphabetSize w + y)) false

@[simp] theorem encodedAcceptanceBit_encode (Q : MultWeightedGame)
    (e : Fin Q.nE) (x : Fin Q.sA) (y : Fin Q.sB) :
    encodedAcceptanceBit Q.encode e x y = Q.acc e x y := by
  simp only [encodedAcceptanceBit, encodedAcceptanceTable_encode, encodedRightAlphabetSize_encode,
    MultWeightedGame.encodedLeftAlphabetSize_encode]
  exact RamInstance.accBits_getD Q e x y

theorem encodedAcceptanceBit_computableInPolyTime {A : Type} {enc : A ↪ List Bool}
    {w : A → List Bool} {e x y : A → ℕ}
    (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encUnary) (hx : ComputableInPolyTime x enc encUnary)
    (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun a => encodedAcceptanceBit (w a) (e a) (x a) (y a)) enc encBool := by
  have hA := MultWeightedGame.encodedLeftAlphabetSize_computableInPolyTime.comp hw
  have hB := encodedRightAlphabetSize_computableInPolyTime.comp hw
  exact bitsGetDWithInput (encodedAcceptanceTable_computableInPolyTime.comp hw)
    (unary_add' (unary_mul' he (unary_mul' hA hB)) (unary_add' (unary_mul' hx hB) hy)) false

theorem acceptanceLines_computableInPolyTime {lines width : List Bool → ℕ}
    {bit : List Bool → ℕ → ℕ → ℕ → Bool}
    (hlines : ComputableInPolyTime lines encBits encUnary)
    (hwidth : ComputableInPolyTime width encBits encUnary)
    (hbit : ComputableInPolyTime (fun p : ((List Bool × ℕ) × ℕ) × ℕ =>
      bit p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun w =>
      (List.range (encodedEdgeCount w)).all fun e =>
        (List.range (lines w)).all fun i =>
          (∑ j ∈ Finset.range (width w), RamMult.bitNat (bit w e i j)) == 1)
      encBits encBool := by
  let edge := encPair encBits encUnary
  let line := encPair edge encUnary
  have hword : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.1) line encBits :=
    (fst encBits encUnary).comp (fst edge encUnary)
  have hterm := hbit.ite' (const (encOut := encUnary) 1) (const 0)
  have hcount := sumRange_computableInPolyTime
    (f := fun (p : (List Bool × ℕ) × ℕ) j => RamMult.bitNat (bit p.1.1 p.1.2 p.2 j))
    (hwidth.comp hword) hterm
  have hunit := unary_beq' hcount (const 1)
  have hall := allWith hunit (id' (encIn := edge)) (range.comp (hlines.comp (fst encBits encUnary)))
  apply (allWith hall id' (range.comp encodedEdgeCount_computableInPolyTime)).of_enc_eq
  intro w
  simp [RamMult.bitNat]

/-- Check that each row and column on every encoded edge contains one accepting bit. -/
def encodedUniqueGame (w : List Bool) : Bool :=
  ((List.range (encodedEdgeCount w)).all fun e =>
    (List.range (MultWeightedGame.encodedLeftAlphabetSize w)).all fun x =>
      (∑ y ∈ Finset.range (encodedRightAlphabetSize w),
        RamMult.bitNat (encodedAcceptanceBit w e x y)) == 1) &&
  ((List.range (encodedEdgeCount w)).all fun e =>
    (List.range (encodedRightAlphabetSize w)).all fun y =>
      (∑ x ∈ Finset.range (MultWeightedGame.encodedLeftAlphabetSize w),
        RamMult.bitNat (encodedAcceptanceBit w e x y)) == 1)

@[simp] theorem encodedUniqueGame_encode (Q : MultWeightedGame) :
    encodedUniqueGame Q.encode = isUniqueGameB Q := by
  have row (e : Fin Q.nE) (x : Fin Q.sA) :
      (∑ y ∈ Finset.range Q.sB, RamMult.bitNat (encodedAcceptanceBit Q.encode e x y)) =
        ∑ y : Fin Q.sB, RamMult.bitNat (Q.acc e x y) := by
    rw [← Fin.sum_univ_eq_sum_range (fun y => RamMult.bitNat
      (encodedAcceptanceBit Q.encode e x y)) Q.sB]
    simp
  have col (e : Fin Q.nE) (y : Fin Q.sB) :
      (∑ x ∈ Finset.range Q.sA, RamMult.bitNat (encodedAcceptanceBit Q.encode e x y)) =
        ∑ x : Fin Q.sA, RamMult.bitNat (Q.acc e x y) := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => RamMult.bitNat
      (encodedAcceptanceBit Q.encode e x y)) Q.sA]
    simp
  rw [Bool.eq_iff_iff, RamUnique.isUniqueGameB_iff_counts]
  simp only [encodedUniqueGame, encodedEdgeCount_encode, encodedRightAlphabetSize_encode,
    MultWeightedGame.encodedLeftAlphabetSize_encode, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Nat.beq_eq_true_eq]
  exact ⟨fun ⟨hr, hc⟩ =>
    ⟨fun e x => (row e x).symm.trans (hr e e.isLt x x.isLt),
      fun e y => (col e y).symm.trans (hc e e.isLt y y.isLt)⟩,
    fun ⟨hr, hc⟩ =>
    ⟨fun e he x hx => (row ⟨e, he⟩ ⟨x, hx⟩).trans (hr ⟨e, he⟩ ⟨x, hx⟩),
      fun e he y hy => (col ⟨e, he⟩ ⟨y, hy⟩).trans (hc ⟨e, he⟩ ⟨y, hy⟩)⟩⟩

theorem encodedUniqueGame_computableInPolyTime :
    ComputableInPolyTime encodedUniqueGame encBits encBool := by
  let edge := encPair encBits encUnary
  let line := encPair edge encUnary
  have hp := fst line encUnary
  have he := (snd encBits encUnary).comp ((fst edge encUnary).comp hp)
  have hw := (fst encBits encUnary).comp ((fst edge encUnary).comp hp)
  have hi := (snd edge encUnary).comp hp
  have hj := snd line encUnary
  exact bool_and'
    (acceptanceLines_computableInPolyTime MultWeightedGame.encodedLeftAlphabetSize_computableInPolyTime
      encodedRightAlphabetSize_computableInPolyTime
      (encodedAcceptanceBit_computableInPolyTime hw he hi hj))
    (acceptanceLines_computableInPolyTime encodedRightAlphabetSize_computableInPolyTime
      MultWeightedGame.encodedLeftAlphabetSize_computableInPolyTime
      (encodedAcceptanceBit_computableInPolyTime hw he hj hi))

end ComputableLeaves

end UniqueGames.KhotODonnell
