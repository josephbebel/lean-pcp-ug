import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import Mathlib.Tactic.Ring

/-! Stable least-significant-bit radix passes on native Frontier streams. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

abbrev RadixRecord (α : Type) := List Bool × α

def frontierRadixBucket {α : Type} (b : Bool) (q : ℕ × List (RadixRecord α)) :
    List (RadixRecord α) :=
  q.2.filter fun p => p.1.getD q.1 false == b

def frontierRadixPass {α : Type} (i : ℕ) (rs : List (RadixRecord α)) :
    List (RadixRecord α) :=
  frontierRadixBucket false (i, rs) ++ frontierRadixBucket true (i, rs)

theorem frontierRadixPass_perm {α : Type} (i : ℕ) (rs : List (RadixRecord α)) :
    (frontierRadixPass i rs).Perm rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases hr : r.1.getD i false <;>
      simp only [frontierRadixPass, frontierRadixBucket, List.filter_cons, hr]
    · simpa [frontierRadixPass, frontierRadixBucket] using ih.cons r
    · have h := (List.perm_middle (a := r)
        (l₁ := frontierRadixBucket false (i, rs))
        (l₂ := frontierRadixBucket true (i, rs))).trans (ih.cons r)
      simpa [frontierRadixBucket] using h

abbrev frontierRadixRecordEncoding {α : Type} (enc : α ↪ List Bool) :=
  encPair encBits enc

def frontierRadixWidth {α : Type} (enc : α ↪ List Bool) (q : ℕ × List (RadixRecord α)) : ℕ :=
  (encNat q.1).length + listMax (fun p => (frontierRadixRecordEncoding enc p).length) q.2

theorem frontierRadixLookup_truncate (w : List Bool) (i : ℕ) :
    w.getD (min i w.length) false = w.getD i false := by
  by_cases hi : i ≤ w.length
  · rw [Nat.min_eq_left hi]
  · rw [Nat.min_eq_right (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none le_rfl, List.getElem?_eq_none (by omega)]

theorem computableInPolyTime_frontierRadixTest {α : Type} (enc : α ↪ List Bool) (b : Bool) :
    ComputableInPolyTime (fun q : ℕ × RadixRecord α => q.2.1.getD q.1 false == b)
      (encPair encNat (frontierRadixRecordEncoding enc)) encBool := by
  open ComputableInPolyTime in
  let E := frontierRadixRecordEncoding enc
  have hi := ComputableInPolyTime.fst encNat E
  have hw := (ComputableInPolyTime.snd encNat E).fst'
  have hb := ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.length_bits.comp hw) hi
  have h := (ComputableInPolyTime.bitsGetDWithInput hw hb false).beq (ComputableInPolyTime.const b)
  exact h.of_enc_eq fun ⟨i, w, x⟩ => by
    simp only [Function.comp_apply, Nat.min_comm w.length i, frontierRadixLookup_truncate]

theorem frontierRadixBucket_stream {α : Type} (enc : α ↪ List Bool) (b : Bool)
    (i : ℕ) (rs : List (RadixRecord α)) :
    encList (frontierRadixRecordEncoding enc) (frontierRadixBucket b (i, rs)) =
      streamEmit (fun p : ℕ × RadixRecord α => p.1)
        (fun p => encList (frontierRadixRecordEncoding enc)
          (if p.2.1.getD p.1 false == b then [p.2] else [])) i rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [frontierRadixBucket, List.filter_cons, streamEmit]
    change encList _ (if r.1.getD i false == b then r :: frontierRadixBucket b (i, rs)
      else frontierRadixBucket b (i, rs)) = _
    rw [← ih]
    cases (r.1.getD i false == b) <;> simp [encList_cons, encList_nil]

theorem frontierRadixState_const {α : Type} (i : ℕ) (rs : List (RadixRecord α)) (j : ℕ) :
    streamState i (fun p : ℕ × RadixRecord α => p.1) rs j = i := by
  unfold streamState
  induction rs.take j with
  | nil => rfl
  | cons r rs ih => exact ih

def frontierRadixPassBudget {α : Type} (enc : α ↪ List Bool) (d : ℕ)
    (q : ℕ × List (RadixRecord α)) : ℕ :=
  (encList (frontierRadixRecordEncoding enc) q.2).length +
    (q.2.length + 1) * (frontierRadixWidth enc q + 1) ^ d

theorem computableInO_frontierRadixBucket {α : Type} (enc : α ↪ List Bool) (b : Bool) :
    ∃ d : ℕ, ComputableInO (frontierRadixBucket b)
      (encPair encNat (encList (frontierRadixRecordEncoding enc)))
      (encList (frontierRadixRecordEncoding enc))
      (frontierRadixPassBudget enc d) (frontierRadixPassBudget enc d) := by
  let E := frontierRadixRecordEncoding enc
  let In := encPair encNat (encList E)
  have htest := computableInPolyTime_frontierRadixTest enc b
  have hitem := ComputableInPolyTime.snd encNat E
  have hnext := ComputableInPolyTime.fst encNat E
  have hemit := htest.ite (hitem.cons' (ComputableInPolyTime.const []))
    (ComputableInPolyTime.const [])
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := In) Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := frontierRadixBucket b)
    (fun ⟨i, rs⟩ => frontierRadixBucket_stream enc b i rs)
    (lMax := frontierRadixWidth enc)
    (fun q j _ => by rw [frontierRadixState_const]; exact Nat.le_add_right _ _)
    (fun q j hj =>
      (le_listMax (f := fun p => (E p).length) (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  let D := d + 1
  let T := frontierRadixPassBudget enc D
  have hwidth (q : ℕ × List (RadixRecord α)) :
      frontierRadixWidth enc q + 1 ≤ (frontierRadixWidth enc q + 1) ^ D :=
    Nat.le_self_pow (by dsimp [D]; omega) _
  have hpow (q : ℕ × List (RadixRecord α)) :
      (frontierRadixWidth enc q + 1) ^ d ≤ (frontierRadixWidth enc q + 1) ^ D :=
    Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
  have hmul (q : ℕ × List (RadixRecord α)) :
      (frontierRadixWidth enc q + 1) ^ D ≤
        (q.2.length + 1) * (frontierRadixWidth enc q + 1) ^ D :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨D, ComputableInO.of_bounds h (3 * c + 1) (T := T) (S := T) ?_ ?_ ?_⟩
  · intro q
    have hm := Nat.mul_le_mul_left (q.2.length + 1) (hpow q)
    have hw := hwidth q
    have ho := hmul q
    have hi : q.1.bits.length ≤ frontierRadixWidth enc q := Nat.le_add_right _ _
    have ht : (In q).length + (q.2.length + 1) * (frontierRadixWidth enc q + 1) ^ d + 1 ≤
        3 * (T q + 1) := by
      unfold In T frontierRadixPassBudget
      simp only [length_encPair]
      dsimp [E]
      omega
    calc
      _ ≤ c * (3 * (T q + 1)) := Nat.mul_le_mul_left _ ht
      _ = (3 * c) * (T q + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · intro q
    have hp := (hpow q).trans (hmul q)
    exact Nat.mul_le_mul (by omega) (by unfold T frontierRadixPassBudget; omega)
  · intro q
    have hlen := length_encList_sublist E (List.filter_sublist
      (p := fun p : RadixRecord α => p.1.getD q.1 false == b) (l := q.2))
    have ht : (encList E q.2).length ≤ T q + 1 := by
      unfold T frontierRadixPassBudget
      dsimp [E]
      omega
    exact hlen.trans (ht.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem computableInO_frontierRadixPass {α : Type} (enc : α ↪ List Bool) :
    ∃ d : ℕ, ComputableInO (fun q : ℕ × List (RadixRecord α) => frontierRadixPass q.1 q.2)
      (encPair encNat (encList (frontierRadixRecordEncoding enc)))
      (encList (frontierRadixRecordEncoding enc))
      (frontierRadixPassBudget enc d) (frontierRadixPassBudget enc d) := by
  obtain ⟨d₀, h₀⟩ := computableInO_frontierRadixBucket enc false
  obtain ⟨d₁, h₁⟩ := computableInO_frontierRadixBucket enc true
  let d := max d₀ d₁ + 1
  have hb {e : ℕ} (he : e ≤ d) (q : ℕ × List (RadixRecord α)) :
      frontierRadixPassBudget enc e q ≤ frontierRadixPassBudget enc d q := by
    unfold frontierRadixPassBudget
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)) _
  refine ⟨d, ((h₀.mono_le (hb (by dsimp [d]; omega)) (hb (by dsimp [d]; omega))).append
    (h₁.mono_le (hb (by dsimp [d]; omega)) (hb (by dsimp [d]; omega)))
      (fun q => encList_append _ _ _)).mono 2 (fun _ => by omega) (fun _ => by omega)⟩

def frontierRadixStep {α : Type} (q : ℕ × List (RadixRecord α)) :
    ℕ × List (RadixRecord α) :=
  (q.1 + 1, frontierRadixPass q.1 q.2)

def frontierRadixSort {α : Type} (q : ℕ × List (RadixRecord α)) :
    List (RadixRecord α) :=
  (frontierRadixStep^[q.1] (0, q.2)).2

theorem frontierRadixStep_fst {α : Type} (q : ℕ × List (RadixRecord α)) (k : ℕ) :
    (frontierRadixStep^[k] q).1 = q.1 + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', frontierRadixStep, ih]; rfl

theorem frontierRadixStep_perm {α : Type} (q : ℕ × List (RadixRecord α)) (k : ℕ) :
    (frontierRadixStep^[k] q).2.Perm q.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', frontierRadixStep]
    exact (frontierRadixPass_perm _ _).trans ih

/-- The numeric value of the first k little-endian bits of a key, zero extended. -/
def frontierRadixKey (w : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => frontierRadixKey w k + if w.getD k false then 2 ^ k else 0

theorem frontierRadixKey_lt (w : List Bool) (k : ℕ) : frontierRadixKey w k < 2 ^ k := by
  induction k with
  | zero => simp [frontierRadixKey]
  | succ k ih =>
    rw [frontierRadixKey, pow_succ]
    split <;> omega

theorem frontierRadixKey_cons (b : Bool) (w : List Bool) (k : ℕ) :
    frontierRadixKey (b :: w) (k + 1) = Nat.bit b (frontierRadixKey w k) := by
  induction k with
  | zero => cases b <;> rfl
  | succ k ih =>
    rw [frontierRadixKey, List.getD_cons_succ, ih, frontierRadixKey, pow_succ]
    cases b <;> cases w.getD k false <;> simp [Nat.bit] <;> omega

theorem frontierRadixKey_eq_ofBits_take (w : List Bool) (k : ℕ) :
    frontierRadixKey w k = ofBits (w.take k) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | nil =>
      have h : ∀ i, frontierRadixKey [] i = 0 := by
        intro i
        induction i with
        | zero => rfl
        | succ i hi => simp [frontierRadixKey, hi]
      simp [h, ofBits]
    | cons b w => rw [frontierRadixKey_cons, ih]; rfl

theorem frontierRadixKey_eq_ofBits {w : List Bool} {k : ℕ} (hk : w.length ≤ k) :
    frontierRadixKey w k = ofBits w := by
  rw [frontierRadixKey_eq_ofBits_take, List.take_of_length_le hk]

theorem frontierRadixSort_succ {α : Type} (k : ℕ) (rs : List (RadixRecord α)) :
    frontierRadixSort (k + 1, rs) = frontierRadixPass k (frontierRadixSort (k, rs)) := by
  rw [frontierRadixSort, Function.iterate_succ_apply', frontierRadixStep, frontierRadixStep_fst]
  simp [frontierRadixSort]

/-- Stable sorting means the result is the keys' ascending buckets, with source order in each
bucket. This statement also specifies the behavior on short keys. -/
theorem frontierRadixSort_stable {α : Type} (k : ℕ) (rs : List (RadixRecord α)) :
    frontierRadixSort (k, rs) = (List.range (2 ^ k)).flatMap fun j =>
      rs.filter (fun p => frontierRadixKey p.1 k == j) := by
  induction k with
  | zero => simp [frontierRadixSort, frontierRadixKey]
  | succ k ih =>
    rw [frontierRadixSort_succ, ih, frontierRadixPass, frontierRadixBucket, frontierRadixBucket,
      pow_succ, Nat.mul_two, List.range_add, List.flatMap_append, List.flatMap_map]
    simp only [List.filter_flatMap, List.filter_filter]
    congr 1 <;> refine List.flatMap_congr fun j hj => List.filter_congr fun p _ => ?_
    · have hlt : j < 2 ^ k := List.mem_range.mp hj
      rw [frontierRadixKey]
      cases hb : p.1.getD k false
      · simp
      · have hne : frontierRadixKey p.1 k + 2 ^ k ≠ j := by omega
        simp [hne]
    · have hlt : j < 2 ^ k := List.mem_range.mp hj
      rw [frontierRadixKey]
      cases hb : p.1.getD k false
      · have hne : frontierRadixKey p.1 k ≠ 2 ^ k + j := by
          have := frontierRadixKey_lt p.1 k
          omega
        simp [hne]
      · simp [Nat.add_comm (2 ^ k) j]

abbrev frontierRadixInputEncoding {α : Type} (enc : α ↪ List Bool) :=
  encPair encNat (encList (frontierRadixRecordEncoding enc))

theorem frontierRadixPassBudget_width {α : Type} (enc : α ↪ List Bool) {d : ℕ} (hd : 0 < d)
    (q : ℕ × List (RadixRecord α)) :
    frontierRadixWidth enc q + 1 ≤ frontierRadixPassBudget enc d q :=
  ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans
    (Nat.le_add_left _ _)

theorem frontierRadixInputEncoding_bound {α : Type} (enc : α ↪ List Bool) {d : ℕ} (hd : 0 < d)
    (q : ℕ × List (RadixRecord α)) :
    (frontierRadixInputEncoding enc q).length ≤ 3 * frontierRadixPassBudget enc d q := by
  have hW := frontierRadixPassBudget_width enc hd q
  have hi : (encNat q.1).length ≤ frontierRadixWidth enc q := Nat.le_add_right _ _
  have hlist : (encList (frontierRadixRecordEncoding enc) q.2).length ≤
      frontierRadixPassBudget enc d q := Nat.le_add_right _ _
  rw [frontierRadixInputEncoding, length_encPair]
  omega

theorem computableInO_frontierRadixStep {α : Type} (enc : α ↪ List Bool) :
    ∃ d : ℕ, 2 ≤ d ∧ ComputableInO (frontierRadixStep (α := α))
      (frontierRadixInputEncoding enc) (frontierRadixInputEncoding enc)
      (frontierRadixPassBudget enc d) (frontierRadixPassBudget enc d) := by
  obtain ⟨e, hpass⟩ := computableInO_frontierRadixPass enc
  let d := e + 2
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hsucc := ComputableInO.natSucc.comp'
    (ComputableInO.fst encNat (encList (frontierRadixRecordEncoding enc)))
  have hpow (q : ℕ × List (RadixRecord α)) (i : ℕ) (hi : i ≤ d) :
      (frontierRadixWidth enc q + 1) ^ i ≤
        (frontierRadixWidth enc q + 1) ^ d := Nat.pow_le_pow_right (by omega) hi
  have hb (q : ℕ × List (RadixRecord α)) :
      frontierRadixPassBudget enc e q ≤ frontierRadixPassBudget enc d q := by
    unfold frontierRadixPassBudget
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hpow q e (by dsimp [d]; omega))) _
  have hwide (q : ℕ × List (RadixRecord α)) : (encNat q.1).length + 1 ≤
      frontierRadixWidth enc q + 1 := by unfold frontierRadixWidth; omega
  refine ⟨d, hd, ((hsucc.prod hpass).of_enc_eq fun _ => rfl).mono 5 (fun q => ?_) (fun q => ?_)⟩
  · have h₁ := frontierRadixInputEncoding_bound enc (by omega : 0 < d) q
    have h₂ := (Nat.pow_le_pow_left (hwide q) 2).trans (hpow q 2 hd)
    have h₃ : (frontierRadixWidth enc q + 1) ^ d ≤ frontierRadixPassBudget enc d q :=
      (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_left _ _)
    have h₄ := hb q
    change (frontierRadixInputEncoding enc q).length + ((encNat q.1).length + 1) ^ 2 +
      frontierRadixPassBudget enc e q ≤ _
    omega
  · have h₁ := frontierRadixInputEncoding_bound enc (by omega : 0 < d) q
    have h₂ := (hwide q).trans (frontierRadixPassBudget_width enc (by omega : 0 < d) q)
    have h₃ := hb q
    change (frontierRadixInputEncoding enc q).length + ((encNat q.1).length + 1) +
      frontierRadixPassBudget enc e q ≤ _
    omega

theorem frontierRadixPassBudget_iterate_le {α : Type} (enc : α ↪ List Bool) (d : ℕ)
    (q : ℕ × List (RadixRecord α)) {i : ℕ} (hi : i ≤ q.1) :
    frontierRadixPassBudget enc d (frontierRadixStep^[i] (0, q.2)) ≤
      frontierRadixPassBudget enc d q := by
  let r := frontierRadixStep^[i] (0, q.2)
  have hperm : r.2.Perm q.2 := frontierRadixStep_perm (0, q.2) i
  have hidx : r.1 = i := by simp [r, frontierRadixStep_fst]
  have hmax : frontierRadixWidth enc r ≤ frontierRadixWidth enc q := by
    unfold frontierRadixWidth
    apply Nat.add_le_add (length_encNat_mono (hidx ▸ hi))
    exact listMax_le fun a ha =>
      le_listMax (f := fun p => (frontierRadixRecordEncoding enc p).length) (hperm.mem_iff.mp ha)
  have hlen : (encList (frontierRadixRecordEncoding enc) r.2).length =
      (encList (frontierRadixRecordEncoding enc) q.2).length := by
    rw [length_encList, length_encList]
    exact (hperm.map _).sum_eq
  change frontierRadixPassBudget enc d r ≤ _
  unfold frontierRadixPassBudget
  rw [hlen, hperm.length_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hmax 1) _)) _

def frontierRadixSortBudget {α : Type} (enc : α ↪ List Bool) (d : ℕ)
    (q : ℕ × List (RadixRecord α)) : ℕ :=
  (q.1 + 1) * (frontierRadixPassBudget enc d q + 1)

/-- A native stable LSD sort with one streaming partition per bit. The length of the list
and its maximum record width bound each pass. -/
theorem computableInO_frontierRadixSort {α : Type} (enc : α ↪ List Bool) :
    ∃ d : ℕ, ComputableInO (frontierRadixSort (α := α))
      (frontierRadixInputEncoding enc) (encList (frontierRadixRecordEncoding enc))
      (frontierRadixSortBudget enc d) (frontierRadixSortBudget enc d) := by
  let E := frontierRadixRecordEncoding enc
  let I := frontierRadixInputEncoding enc
  obtain ⟨d, hd, hstep⟩ := computableInO_frontierRadixStep enc
  have hclock := ComputableInO.fst encNat (encList E)
  have hinit : ComputableInO (fun q : ℕ × List (RadixRecord α) => (0, q.2)) I I
      (fun q => (I q).length + (I q).length) (fun q => (I q).length + (I q).length) :=
    (ComputableInO.const (encIn := I) (encMid := encNat) 0).prod
      (ComputableInO.snd encNat (encList E))
  let R := frontierRadixPassBudget enc d
  let B := fun q : ℕ × List (RadixRecord α) => 3 * R q
  have hit := ComputableInO.iterate hclock hinit hstep (R := R) (Q := R) (B := B)
    (fun q _ hi => frontierRadixPassBudget_iterate_le enc d q hi)
    (fun q _ hi => frontierRadixPassBudget_iterate_le enc d q hi)
    (fun q _ hi => (frontierRadixInputEncoding_bound enc (by omega : 0 < d) _).trans
      (Nat.mul_le_mul_left _ (frontierRadixPassBudget_iterate_le enc d q hi)))
  have hIn (q : ℕ × List (RadixRecord α)) : (I q).length ≤ 3 * R q :=
    frontierRadixInputEncoding_bound enc (by omega) q
  have hB (q : ℕ × List (RadixRecord α)) : R q ≤ frontierRadixSortBudget enc d q :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨d, ((hit.snd').of_enc_eq fun _ => rfl).mono 14 (fun q => ?_) (fun q => ?_)⟩
  · have hb := hB q
    have hi := hIn q
    have hsize : ((encNat q.1).length + 1) ^ 2 ≤ R q := by
      have hW : (encNat q.1).length + 1 ≤ frontierRadixWidth enc q + 1 := by
        unfold frontierRadixWidth; omega
      have hp := (Nat.pow_le_pow_left hW 2).trans
        (Nat.pow_le_pow_right (by omega) hd)
      exact hp.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_left _ _))
    change (q.1.bits.length + 1) ^ 2 ≤ R q at hsize
    have hmul : (q.1 + 1) * (R q + B q + ((encNat q.1).length + 1) ^ 2) ≤
        5 * frontierRadixSortBudget enc d q := by
      calc
        _ ≤ (q.1 + 1) * (5 * (R q + 1)) := Nat.mul_le_mul_left _ (by dsimp [B]; omega)
        _ = _ := by unfold frontierRadixSortBudget; ring
    change (I q).length + ((I q).length + (I q).length) +
      (q.1 + 1) * (R q + B q + ((encNat q.1).length + 1) ^ 2) ≤ _
    omega
  · have hb := hB q
    have hi := hIn q
    have hwidth := frontierRadixPassBudget_width enc (by omega : 0 < d) q
    change frontierRadixWidth enc q + 1 ≤ R q at hwidth
    have hidx : (encNat q.1).length ≤ frontierRadixWidth enc q := Nat.le_add_right _ _
    change (I q).length + ((I q).length + (I q).length) + R q + B q + (encNat q.1).length ≤ _
    dsimp [B] at *
    omega

end PCP.BGHSV05
