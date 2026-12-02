import PCP.BGHSV05.Spec.Proposition72
import PCP.BGHSV05.Machine.Transducer.Circuit

/-! The source normalization tail on unframed data and certificate blocks. -/

namespace PCP.BGHSV05

/-- The number of repetitions of the source implicit word inside the complete word: `⌈T / K₀⌉`,
so that the repeated block dominates the appended choice word. -/
abbrev hatRepeatCount (T K0 : ℕ) : ℕ := repeatedInputCount T K0

/-- The length of the complete word: `⌈T/K₀⌉` copies of the source implicit word followed by the
nondeterministic choice word. -/
abbrev hatCompleteLength (T K0 : ℕ) : ℕ := hatRepeatCount T K0 * K0 + T

/-- **The list form of Proposition 7.2's consistency check**: every one of the `r` blocks of
length `K₀` agrees with the first. -/
def sourceBlocksConsistent (r K0 : ℕ) (y : List Bool) : Prop :=
  ∀ a < r, ∀ i < K0, y.getD (i + K0 * a) false = y.getD i false

instance sourceBlocksConsistent_decidable (r K0 : ℕ) (y : List Bool) :
    Decidable (sourceBlocksConsistent r K0 y) := by
  unfold sourceBlocksConsistent
  infer_instance

/-- The source control's emission tail, written as explicit parsing: the unary step tag, the payload
frame, the unary `K₀` tag, then one decidable block-consistency test. -/
def sourceEmitExplicit (input : List Bool) : List Bool :=
  match bghsv2DecodeUnary input with
  | none => []
  | some (T, rest) =>
      match bghsv2DecodeFrame rest with
      | none => []
      | some (msg, y) =>
          match bghsv2DecodeUnary msg with
          | none => []
          | some (K0, xs) =>
              if 0 < K0 ∧ 0 < hatRepeatCount T K0 ∧ hatCompleteLength T K0 = y.length ∧
                  sourceBlocksConsistent (hatRepeatCount T K0) K0 y then
                bghsv2Frame (xs ++ y.take K0) ++ y.drop (hatRepeatCount T K0 * K0)
              else []

/-- On a well-formed, consistent tail, the emitted word has the normalized verifier format. -/
theorem sourceEmitExplicit_of_consistent (T K : ℕ) (xs y : List Bool)
    (hK : 0 < K) (hr : 0 < hatRepeatCount T K) (hlen : hatCompleteLength T K = y.length)
    (hcons : sourceBlocksConsistent (hatRepeatCount T K) K y) :
    sourceEmitExplicit (bghsv2UnaryNat T ++
      (bghsv2Frame (bghsv2UnaryNat K ++ xs) ++ y)) =
      bghsv2Frame (xs ++ y.take K) ++ y.drop (hatRepeatCount T K * K) := by
  have hT : bghsv2DecodeUnary (bghsv2UnaryNat T ++
      (bghsv2Frame (bghsv2UnaryNat K ++ xs) ++ y)) =
      some (T, bghsv2Frame (bghsv2UnaryNat K ++ xs) ++ y) :=
    bghsv2DecodeUnary_eq_some_iff.mpr rfl
  have hf : bghsv2DecodeFrame (bghsv2Frame (bghsv2UnaryNat K ++ xs) ++ y) =
      some (bghsv2UnaryNat K ++ xs, y) := bghsv2DecodeFrame_eq_some_iff.mpr rfl
  have hu : bghsv2DecodeUnary (bghsv2UnaryNat K ++ xs) = some (K, xs) :=
    bghsv2DecodeUnary_eq_some_iff.mpr rfl
  simp only [sourceEmitExplicit, hT, hf, hu, hK, hr, hlen, hcons, and_self, ite_true]

/-- The repeated block is the first `K₀` cells. -/
theorem ofFn_repeatedInputBlock (r K0 T : ℕ) (hr : 0 < r) (v : Fin (r * K0 + T) → Bool) :
    List.ofFn (repeatedInputBlock r K0 T hr v) = (List.ofFn v).take K0 := by
  have hK0 : K0 ≤ r * K0 + T := by
    have : 1 * K0 ≤ r * K0 := Nat.mul_le_mul_right _ hr
    omega
  refine List.ext_getElem (by simp; omega) ?_
  intro k h₁ h₂
  have hk : k < K0 := by simpa using h₁
  rw [List.getElem_ofFn, List.getElem_take, List.getElem_ofFn]
  refine congrArg v (Fin.ext ?_)
  show ((finProdFinEquiv ((⟨0, hr⟩ : Fin r), (⟨k, hk⟩ : Fin K0)) : Fin (r * K0)) : ℕ) = k
  simp [finProdFinEquiv]

/-- The choice block is the last `T` cells. -/
theorem ofFn_repeatedInputChoiceBlock (r K0 T : ℕ) (v : Fin (r * K0 + T) → Bool) :
    List.ofFn (repeatedInputChoiceBlock r K0 T v) = (List.ofFn v).drop (r * K0) := by
  refine List.ext_getElem (by simp) ?_
  intro k h₁ h₂
  rw [List.getElem_ofFn, List.getElem_drop, List.getElem_ofFn]
  rfl

/-- Indexing a `List.ofFn` inside its range. -/
private theorem sourceGetD_ofFn {n : ℕ} (v : Fin n → Bool) {k : ℕ} (hk : k < n) :
    (List.ofFn v).getD k false = v ⟨k, hk⟩ := by
  have hk' : k < (List.ofFn v).length := by simpa using hk
  rw [List.getD_eq_getElem _ _ hk', List.getElem_ofFn]

/-- The consistency check is exactly the list-level one. -/
theorem repeatedInputConsistent_iff_blocks (r K0 T : ℕ) (hr : 0 < r)
    (v : Fin (r * K0 + T) → Bool) :
    repeatedInputConsistent r K0 T hr v ↔ sourceBlocksConsistent r K0 (List.ofFn v) := by
  have hbound : ∀ a < r, ∀ i < K0, i + K0 * a < r * K0 + T := by
    intro a ha i hi
    have : K0 * a + K0 ≤ K0 * r := by
      have := Nat.mul_le_mul_left K0 (Nat.succ_le_of_lt ha)
      omega
    have hcomm : K0 * r = r * K0 := Nat.mul_comm _ _
    omega
  have hK0lt : ∀ i < K0, i < r * K0 + T := fun i hi => by
    have := hbound 0 hr i hi
    omega
  have key : ∀ (a : Fin r) (i : Fin K0),
      v (Fin.castAdd T (finProdFinEquiv (a, i))) =
        (List.ofFn v).getD (i.val + K0 * a.val) false := by
    intro a i
    rw [sourceGetD_ofFn v (hbound a.val a.isLt i.val i.isLt)]
    exact congrArg v (Fin.ext (by simp [finProdFinEquiv]))
  have key0 : ∀ i : Fin K0,
      v (Fin.castAdd T (finProdFinEquiv ((⟨0, hr⟩ : Fin r), i))) =
        (List.ofFn v).getD i.val false := by
    intro i
    simpa using key ⟨0, hr⟩ i
  constructor
  · intro hcons a ha i hi
    have h := hcons ⟨a, ha⟩ ⟨i, hi⟩
    rw [← key ⟨a, ha⟩ ⟨i, hi⟩, ← key0 ⟨i, hi⟩]
    exact h
  · intro hcons a i
    have h := hcons a.val a.isLt i.val i.isLt
    rw [key a i, key0 i]
    exact h

theorem hatRepeatCount_pos {T K0 : ℕ} (hT : 0 < T) (hK0 : 0 < K0) :
    0 < hatRepeatCount T K0 := by
  rcases Nat.eq_zero_or_pos (hatRepeatCount T K0) with h | h
  · have hle := (repeatedInputCount_mul_bounds (T := T) hK0).1
    rw [show repeatedInputCount T K0 = hatRepeatCount T K0 from rfl, h] at hle
    omega
  · exact h

theorem hatCompleteLength_pos {T K0 : ℕ} (hT : 0 < T) : 0 < hatCompleteLength T K0 := by
  have : 0 < hatRepeatCount T K0 * K0 + T := by omega
  exact this

theorem hatCompleteLength_le {T K0 : ℕ} (hK0 : 0 < K0) :
    hatCompleteLength T K0 ≤ 2 * T + K0 := by
  have h := (repeatedInputCount_mul_bounds (T := T) hK0).2
  show hatRepeatCount T K0 * K0 + T ≤ 2 * T + K0
  show repeatedInputCount T K0 * K0 + T ≤ 2 * T + K0
  omega

/-- The length of the encoded hat message depends on the statement only through its length. -/
theorem bghsv2EncodeMessage_length (xs : List Bool) (T K : ℕ) :
    (bghsv2EncodeMessage xs T K).length =
      (2 * xs.length + 1) + (2 * (Computability.encodeNat T).length + 1) +
        (2 * (Computability.encodeNat K).length + 1) := by
  simp [bghsv2EncodeMessage, bghsv2Frame, bghsv2UnaryNat]
  omega

/-- The binary encoding of a positive binary numeral is no longer than the number it denotes. -/
private theorem length_encodePosNum_le (n : PosNum) :
    (Computability.encodePosNum n).length ≤ (n : ℕ) := by
  induction n with
  | one => simp [Computability.encodePosNum]
  | bit0 m ih =>
      have hm : 0 < (m : ℕ) := PosNum.cast_pos m
      have hcast : ((PosNum.bit0 m : PosNum) : ℕ) = 2 * (m : ℕ) := by
        push_cast
        ring
      rw [hcast]
      simp only [Computability.encodePosNum, List.length_cons]
      omega
  | bit1 m ih =>
      have hm : 0 < (m : ℕ) := PosNum.cast_pos m
      have hcast : ((PosNum.bit1 m : PosNum) : ℕ) = 2 * (m : ℕ) + 1 := by
        push_cast
        ring
      rw [hcast]
      simp only [Computability.encodePosNum, List.length_cons]
      omega

/-- The binary encoding of a natural number is no longer than the number itself. -/
theorem length_encodeNat_le (x : ℕ) : (Computability.encodeNat x).length ≤ x := by
  have h : (Computability.encodeNum (x : Num)).length ≤ ((x : Num) : ℕ) := by
    cases hx : (x : Num) with
    | zero => simp [Computability.encodeNum]
    | pos p => simpa [Computability.encodeNum] using length_encodePosNum_le p
  simpa [Computability.encodeNat] using h

end PCP.BGHSV05
