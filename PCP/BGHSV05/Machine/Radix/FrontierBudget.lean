import PCP.BGHSV05.Machine.Radix.FrontierRecords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-! A uniform budget for sorting fixed-width raw evaluator records. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

theorem recordMapBudget_le {α : Type} (enc : α ↪ List Bool) (d : ℕ)
    (rs : List α) {B : ℕ} (hB : 1 ≤ B)
    (hw : ∀ r ∈ rs, (enc r).length + 1 ≤ B) :
    recordMapBudget enc d rs ≤
      3 * ((rs.length + 1) * B ^ (max d 1)) := by
  have hmax : listMax (fun r => (enc r).length) rs ≤ B - 1 :=
    listMax_le fun r hr => by have := hw r hr; omega
  have hn : (encList enc rs).length ≤ rs.length * (2 * (B - 1) + 1) :=
    length_encList_le enc rs fun r hr => by have := hw r hr; omega
  have hp : B ≤ B ^ (max d 1) :=
    Nat.le_self_pow (by omega) _
  have hlen : (encList enc rs).length ≤ 2 * ((rs.length + 1) * B ^ (max d 1)) := by
    calc
      _ ≤ rs.length * (2 * (B - 1) + 1) := hn
      _ ≤ (rs.length + 1) * (2 * (B ^ (max d 1))) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hcost : (rs.length + 1) * (listMax (fun r => (enc r).length) rs + 1) ^ d ≤
      (rs.length + 1) * B ^ (max d 1) := by
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hB (le_max_left _ _))
  unfold recordMapBudget
  omega

/-- The decoration, LSD passes and key removal cost a polynomial in the width
times the number of records. The degree depends only on the machine certificates. -/
theorem sortRawRecordsBudget_le (a b c w : ℕ) (rs : List (List Bool))
    (hw : ∀ r ∈ rs, r.length ≤ w) :
    sortRawRecordsBudget a b c (w, rs) ≤
      18 * ((rs.length + 1) * (4 * w + 5) ^ (max a (max b c) + 2)) := by
  let B := 4 * w + 5
  let D := max a (max b c) + 2
  let tagged := rs.map fun r => (r.reverse, r)
  let sorted := frontierRadixSort (w, tagged)
  let enc := frontierRadixRecordEncoding encBits
  let M := (rs.length + 1) * B ^ D
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hp (e : ℕ) (he : e ≤ D) : B ^ e ≤ B ^ D := Nat.pow_le_pow_right hB he
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hBD : B ≤ B ^ D := Nat.le_self_pow (by omega) _
  have ht : tagged.length = rs.length := List.length_map ..
  have hperm : sorted.Perm tagged := frontierRadixStep_perm (0, tagged) w
  have hs : sorted.length = rs.length := hperm.length_eq.trans ht
  have htag (r) (hr : r ∈ tagged) : (enc r).length ≤ 3 * w + 1 := by
    obtain ⟨word, hword, rfl⟩ := List.mem_map.mp hr
    have h := hw word hword
    simp only [enc, frontierRadixRecordEncoding, length_encPair, encBits_apply, List.length_reverse]
    omega
  have hsorted (r) (hr : r ∈ sorted) : (enc r).length + 1 ≤ B := by
    have := htag r (hperm.mem_iff.mp hr)
    dsimp [B]
    omega
  have hda : recordMapBudget encBits a rs ≤ 3 * M := by
    apply (recordMapBudget_le _ _ _ hB (fun r hr => ?_)).trans
    · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hp _ (by dsimp [D]; omega)))
    · have := hw r hr
      simp only [encBits_apply, B]
      omega
  have hdc : recordMapBudget enc c sorted ≤ 3 * M := by
    apply (recordMapBudget_le _ _ _ hB hsorted).trans
    rw [hs]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hp _ (by dsimp [D]; omega)))
  have hnat : (encNat w).length ≤ w + 1 := by
    exact (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self : w < 2 ^ w)).trans
      (Nat.le_succ w)
  have henc : (encPair encNat (encList encBits) (w, rs)).length ≤ 2 * M := by
    rw [length_encPair]
    have hraw := length_encList_le encBits rs (b := w) fun r hr => hw r hr
    have hsum : 2 * (encNat w).length + 1 + (encList encBits rs).length ≤
        2 * ((rs.length + 1) * B) := by
      calc
        _ ≤ 2 * (w + 1) + 1 + rs.length * (2 * w + 1) := by omega
        _ ≤ 2 * ((rs.length + 1) * B) := by
          have hmul := Nat.mul_le_mul_left rs.length (show 2 * w + 1 ≤ B by dsimp [B]; omega)
          rw [Nat.add_mul]
          dsimp [B] at *
          omega
    exact hsum.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBD))
  have hbase : frontierRadixWidth encBits (w, tagged) + 1 ≤ B := by
    have hh : listMax (fun r => (enc r).length) tagged ≤ 3 * w + 1 := listMax_le htag
    change (encNat w).length + listMax (fun r => (enc r).length) tagged + 1 ≤ B
    dsimp only [B]
    omega
  let H := (rs.length + 1) * B ^ (max b 1)
  have hinner : frontierRadixPassBudget encBits b (w, tagged) + 1 ≤ 5 * H := by
    have hlen := length_encList_le enc tagged htag
    rw [ht] at hlen
    have hPB : B ≤ B ^ (max b 1) := Nat.le_self_pow (by omega) _
    have hlist : (encList enc tagged).length ≤ 2 * H := by
      apply hlen.trans
      calc
        _ ≤ (rs.length + 1) * (2 * B ^ (max b 1)) :=
          Nat.mul_le_mul (by omega) (by dsimp [B] at *; omega)
        _ = _ := by unfold H; ring
    have hterm : (rs.length + 1) * (frontierRadixWidth encBits (w, tagged) + 1) ^ b ≤ H :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hbase _).trans
        (Nat.pow_le_pow_right hB (le_max_left _ _)))
    have hH : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by unfold H; positivity)
    unfold frontierRadixPassBudget
    change (encList enc tagged).length + (tagged.length + 1) * _ + 1 ≤ _
    rw [ht]
    omega
  have hsort : frontierRadixSortBudget encBits b (w, tagged) ≤ 5 * M := by
    calc
      _ ≤ B * (5 * H) := Nat.mul_le_mul (by dsimp [B]; omega) hinner
      _ = 5 * ((rs.length + 1) * B ^ (max b 1 + 1)) := by
        unfold H
        rw [pow_succ]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hp _ (by dsimp [D]; omega)))
  change (encPair encNat (encList encBits) (w, rs)).length +
    ((encPair encNat (encList encBits) (w, rs)).length + recordMapBudget encBits a rs) +
    frontierRadixSortBudget encBits b (w, tagged) + recordMapBudget enc c sorted ≤ 18 * M
  omega

end PCP.BGHSV05
