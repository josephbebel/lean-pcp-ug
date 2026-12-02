import PCP.BGHSV05.Theorem25.SourceTail
import PCP.BGHSV05.EccStar.FrontierFraming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds

/-! Streaming the repeated block of source normalization. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM
open scoped BigOperators

def sourceRepeatWord (p : List Bool × ℕ) : List Bool :=
  (List.replicate p.2 p.1).flatten

def sourceRepeatBudget (p : List Bool × ℕ) : ℕ :=
  (p.2 + 1) * (p.1.length + 1)

theorem sourceRepeatWord_length (w : List Bool) (r : ℕ) :
    (sourceRepeatWord (w, r)).length = r * w.length := by
  simp [sourceRepeatWord, List.length_flatten]

/-- The unary clock and width pay for repetition, including malformed payloads. -/
theorem sourceRepeatBudget_hatRepeatCount (T K : ℕ) (w : List Bool) (hw : w.length ≤ K) :
    sourceRepeatBudget (w, hatRepeatCount T K) ≤ 2 * T + 3 * K + 1 := by
  have hprod : hatRepeatCount T K * K ≤ T + K := by
    change (T ⌈/⌉ K) * K ≤ T + K
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hcount : hatRepeatCount T K ≤ T + K := by
    by_cases h : K = 0
    · subst K
      simp [repeatedInputCount]
    · have hm := Nat.mul_le_mul_left (hatRepeatCount T K) (Nat.one_le_iff_ne_zero.mpr h)
      simpa only [Nat.mul_one] using hm.trans hprod
  unfold sourceRepeatBudget
  calc
    _ ≤ (hatRepeatCount T K + 1) * (K + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hw)
    _ = hatRepeatCount T K * K + hatRepeatCount T K + K + 1 := by ring
    _ ≤ _ := by omega

theorem sourceRepeatWord_getD (w : List Bool) (r a i : ℕ)
    (ha : a < r) (hi : i < w.length) :
    (sourceRepeatWord (w, r)).getD (i + w.length * a) false = w.getD i false := by
  induction r generalizing a with
  | zero => omega
  | succ r ih =>
    change (w ++ sourceRepeatWord (w, r)).getD (i + w.length * a) false = _
    cases a with
    | zero => simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
    | succ a =>
      have hidx : i + w.length * (a + 1) = w.length + (i + w.length * a) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hidx]
      have hp : w.length ≤ w.length + (i + w.length * a) := Nat.le_add_right _ _
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_right hp,
        Nat.add_sub_cancel_left] using ih a (by omega)

theorem sourceBlocksConsistent_iff_repeat (r K : ℕ) (y : List Bool)
    (hK : 0 < K) (hfit : r * K ≤ y.length) :
    sourceBlocksConsistent r K y ↔ y.take (r * K) = sourceRepeatWord (y.take K, r) := by
  by_cases hr : r = 0
  · simp [hr, sourceBlocksConsistent, sourceRepeatWord]
  have hwidth : K ≤ y.length := by
    have hmul : K ≤ r * K := by
      simpa using Nat.mul_le_mul_right K (Nat.one_le_iff_ne_zero.mpr hr)
    exact hmul.trans hfit
  have hl : (y.take K).length = K := by simp [List.length_take, Nat.min_eq_left hwidth]
  have ht : (y.take (r * K)).length = r * K := by simp [List.length_take, Nat.min_eq_left hfit]
  have hidx (a i : ℕ) (ha : a < r) (hi : i < K) : i + K * a < r * K := by
    have hm := Nat.mul_le_mul_left K (Nat.succ_le_of_lt ha)
    rw [Nat.mul_succ] at hm
    rw [Nat.mul_comm r K]
    omega
  have hc (a i : ℕ) (ha : a < r) (hi : i < K) :
      (sourceRepeatWord (y.take K, r)).getD (i + K * a) false = y.getD i false := by
    have he := sourceRepeatWord_getD (y.take K) r a i ha (by rwa [hl])
    simpa only [hl, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi] using he
  have hy (i : ℕ) (hi : i < r * K) : (y.take (r * K)).getD i false = y.getD i false := by
    simp [List.getD_eq_getElem?_getD, hi]
  constructor
  · intro h
    apply List.ext_getElem (by rw [ht, sourceRepeatWord_length, hl])
    intro j hj hrep
    have hj' : j < r * K := by simpa only [ht] using hj
    have ha : j / K < r := (Nat.div_lt_iff_lt_mul hK).mpr (by simpa [Nat.mul_comm] using hj')
    have hi := Nat.mod_lt j hK
    have he : j % K + K * (j / K) = j := Nat.mod_add_div j K
    have hcj := hc (j / K) (j % K) ha hi
    have hh := h (j / K) ha (j % K) hi
    rw [he] at hcj hh
    have hget := (hy j hj').trans (hh.trans hcj.symm)
    rwa [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hrep] at hget
  · intro h a ha i hi
    rw [← hy _ (hidx a i ha hi), h]
    exact hc a i ha hi

/-- Repetition costs the length of the emitted blocks plus the clock, with only one
block resident in workspace. -/
theorem computableInBigO_sourceRepeatWord :
    ComputableInBigO sourceRepeatWord (encPair encBits encUnary) encBits sourceRepeatBudget
      (fun p => p.1.length) := by
  have hid : ComputableInO (id : List Bool → List Bool) encBits encBits List.length List.length :=
    ComputableInO.id'
  obtain ⟨c, hc, _⟩ := hid
  obtain ⟨cf, hf⟩ := computableInTimeAndSpace_of_const
    (encIn := encBits) (encOut := encBits) ([] : List Bool)
  obtain ⟨d, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum hc hc hf
    (B := fun p => p.1.length)
    (Q := fun p => 2 * c * (p.1.length + 1))
    (R := fun p _ => (2 * c + 3) * (p.1.length + 1))
    (fun p i _ => by simp [encBits_apply, Function.iterate_id]; nlinarith)
    (fun p i _ => by simp [Function.iterate_id]; apply le_of_eq; ring)
    (fun p _ _ => by simp [encBits_apply])
  have heq : (fun x : List Bool × ℕ => ((List.range x.2).map (fun i => id (id^[i] x.1))).flatten ++
      Function.const (List Bool) [] (id^[x.2] x.1)) = sourceRepeatWord := by
    funext x
    simp [sourceRepeatWord, Function.iterate_id]
  rw [heq] at h
  refine ComputableInBigO.of_bounds h ⟨d * (cf + 2 * c + 6) + 1, fun p => ?_⟩
    ⟨d * (2 * c + 1), fun p => ?_⟩
  · simp only [sourceRepeatBudget, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
    have hclock : p.2 * (p.1.length + 1) ≤ (p.2 + 1) * (p.1.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hword : p.1.length + 1 ≤ (p.2 + 1) * (p.1.length + 1) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (p.1.length + 1) (Nat.succ_pos p.2)
    have hcopy := Nat.mul_le_mul_left (2 * c + 3) hclock
    have hfixed := Nat.mul_le_mul_left cf (show 1 ≤ (p.2 + 1) * (p.1.length + 1) by omega)
    have hin : cf + p.2 * ((2 * c + 3) * (p.1.length + 1)) + p.1.length + 1 ≤
        (cf + 2 * c + 6) * ((p.2 + 1) * (p.1.length + 1)) := by
      rw [show p.2 * ((2 * c + 3) * (p.1.length + 1)) =
        (2 * c + 3) * (p.2 * (p.1.length + 1)) by ring]
      calc
        _ = cf + (2 * c + 3) * (p.2 * (p.1.length + 1)) + (p.1.length + 1) := by omega
        _ ≤ cf * ((p.2 + 1) * (p.1.length + 1)) +
            (2 * c + 3) * ((p.2 + 1) * (p.1.length + 1)) +
            (p.2 + 1) * (p.1.length + 1) := by
              exact Nat.add_le_add (Nat.add_le_add (by simpa only [Nat.mul_one] using hfixed)
                hcopy) hword
        _ = (cf + 2 * c + 4) * ((p.2 + 1) * (p.1.length + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    exact (Nat.mul_le_mul_left d hin).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  · simp
    nlinarith

end PCP.BGHSV05
