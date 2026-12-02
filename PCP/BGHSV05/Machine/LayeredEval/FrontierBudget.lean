import PCP.BGHSV05.Machine.LayeredEval.FrontierSortedApply
import PCP.BGHSV05.Machine.Radix.FrontierBudget

/-! Width-dependent bounds for the native record evaluation passes. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM LayerFetch

theorem applyInputEncoding_length (x : ApplyInput) :
    (applyInputEncoding x).length =
      4 * x.val.1 + 3 + (encList encBits x.val.2).length := by
  change (encPair applyStateEncoding (encList encBits) ((x.val.1, none), x.val.2)).length = _
  rw [length_encPair, applyStateEncoding, length_encPair, encUnary_apply,
    List.length_replicate, encOption_none]
  simp
  omega

theorem fetchInputEncoding_length_of_apply (x : ApplyInput) :
    (fetchInputEncoding ⟨((x.val.1, false), x.val.2), x.property⟩).length =
      4 * x.val.1 + 5 + (encList encBits x.val.2).length := by
  change (encPair (encPair encUnary encBool) (encList encBits)
    ((x.val.1, false), x.val.2)).length = _
  rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate]
  change 2 * (2 * x.val.1 + 1 + 1) + 1 + (encList encBits x.val.2).length = _
  omega

theorem frontierFinishLayerBudget_le (a b c d e K : ℕ) (x : ApplyInput) :
    frontierFinishLayerBudget a b c d e K x ≤
      48 * ((x.val.2.length + 1) *
        (12 * x.val.1 + 13 + K) ^ (max (max a (max b c) + 2) (max d e))) := by
  let w := x.val.1
  let n := x.val.2.length
  let B := 12 * w + 13 + K
  let D := max (max a (max b c) + 2) (max d e)
  let M := (n + 1) * B ^ D
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hD : D ≠ 0 := by dsimp [D]; omega
  have hPow (u v : ℕ) (hu : u ≤ B) (hv : v ≤ D) : u ^ v ≤ B ^ D :=
    (Nat.pow_le_pow_left hu _).trans (Nat.pow_le_pow_right hB hv)
  have hencoded (y : ApplyInput) (hw : y.val.1 = w) (hn : y.val.2.length ≤ n) :
      4 * y.val.1 + 5 + (encList encBits y.val.2).length ≤ M := by
    have hraw := length_encList_le encBits y.val.2 (b := 3 * w + 1) fun r hr => by
      simpa only [encBits_apply, y.property r hr, hw] using (le_rfl : 3 * w + 1 ≤ 3 * w + 1)
    have hlen : (encList encBits y.val.2).length ≤ n * B := by
      refine hraw.trans (Nat.mul_le_mul hn ?_)
      dsimp [B]
      omega
    calc
      _ ≤ (n + 1) * B := by rw [Nat.add_mul]; dsimp only [B] at *; omega
      _ ≤ M := Nat.mul_le_mul_left _ (Nat.le_self_pow hD _)
  have hsort (y : ApplyInput) (hw : y.val.1 = w) (hn : y.val.2.length ≤ n) :
      sortApplyInputBudget a b c y ≤ 21 * M := by
    have hlen := hencoded y hw hn
    have hraw := sortRawRecordsBudget_le a b c (3 * y.val.1 + 1) y.val.2
      (fun r hr => (y.property r hr).le)
    have hbound : (y.val.2.length + 1) * (4 * (3 * y.val.1 + 1) + 5) ^
        (max a (max b c) + 2) ≤ M := by
      exact Nat.mul_le_mul (by omega)
        (hPow _ _ (by dsimp [B]; omega) (le_max_left _ _))
    have hs := hraw.trans (Nat.mul_le_mul_left _ hbound)
    unfold sortApplyInputBudget
    rw [applyInputEncoding_length]
    omega
  have hfetch (y : ApplyInput) (hw : y.val.1 = w) (hn : y.val.2.length ≤ n) :
      fetchApplyInputBudget d y ≤ 4 * M := by
    have hlen := hencoded y hw hn
    have hterm : (y.val.2.length + 1) * (3 * y.val.1 + 3) ^ d ≤ M :=
      Nat.mul_le_mul (by omega) (hPow _ _ (by dsimp [B]; omega)
        ((le_max_left d e).trans (le_max_right _ _)))
    unfold fetchApplyInputBudget
    rw [applyInputEncoding_length, fetchInputEncoding_length_of_apply]
    omega
  have happly (y : ApplyInput) (hw : y.val.1 = w) (hn : y.val.2.length ≤ n) :
      (applyInputEncoding y).length + (y.val.2.length + 1) * (3 * y.val.1 + K + 2) ^ e ≤ 2 * M := by
    have hlen := hencoded y hw hn
    have hterm : (y.val.2.length + 1) * (3 * y.val.1 + K + 2) ^ e ≤ M :=
      Nat.mul_le_mul (by omega) (hPow _ _ (by dsimp [B]; omega)
        ((le_max_right d e).trans (le_max_right _ _)))
    rw [applyInputEncoding_length]
    omega
  have hsortLen (y : ApplyInput) : (sortApplyInput y).val.2.length = y.val.2.length := by
    change (sortRawRecords (3 * y.val.1 + 1, y.val.2)).length = _
    rw [sortRawRecords_eq_radixPasses _ y.property]
    exact (perm_radixPasses _ _ _).length_eq
  have hfetchLen (y : ApplyInput) : (fetchApplyInput y).val.2.length ≤ y.val.2.length :=
    length_fetchStream_le _ _ _
  have h1 := hsort x rfl (by rfl)
  have h2 := hfetch (sortApplyInput x) rfl ((hsortLen x).le)
  have h3len := (hfetchLen (sortApplyInput x)).trans (hsortLen x).le
  have h3 := hsort (fetchApplyInput (sortApplyInput x)) rfl h3len
  have h4 := happly (sortApplyInput (fetchApplyInput (sortApplyInput x))) rfl
    ((hsortLen _).le.trans h3len)
  let sorted := sortApplyInput (fetchApplyInput (sortApplyInput x))
  change sortApplyInputBudget a b c x + fetchApplyInputBudget d (sortApplyInput x) +
    sortApplyInputBudget a b c (fetchApplyInput (sortApplyInput x)) +
    (applyInputEncoding sorted).length + (sorted.val.2.length + 1) *
      (3 * sorted.val.1 + K + 2) ^ e ≤ 48 * M
  change (applyInputEncoding sorted).length + (sorted.val.2.length + 1) *
    (3 * sorted.val.1 + K + 2) ^ e ≤ 2 * M at h4
  omega

/-- The record evaluator has a uniform width-dependent time and charged-space bound. -/
theorem computableInO_frontierFinishLayer_width :
    ∃ D K : ℕ, ComputableInO frontierFinishLayer applyInputEncoding encBits
      (fun x => (x.val.2.length + 1) * (12 * x.val.1 + 13 + K) ^ D)
      (fun x => (x.val.2.length + 1) * (12 * x.val.1 + 13 + K) ^ D) := by
  obtain ⟨a, b, c, d, e, K, h⟩ := computableInO_frontierFinishLayer
  refine ⟨max (max a (max b c) + 2) (max d e), K, h.mono 48 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    exact (frontierFinishLayerBudget_le a b c d e K x).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- At the evaluator's chosen width, the record passes cost the local charge
times a power of the logarithm of the original request length. -/
theorem frontierFinishLayerBudget_at_bodyWidth (a b c d e K l : ℕ)
    (layer : List LayerGate) (v : List Bool) :
    frontierFinishLayerBudget a b c d e K
      (emitApplyInput (bodyWidth l, v, layer.map emitGateData)) ≤
      (144 * (49 + K) ^ (max (max a (max b c) + 2) (max d e))) *
        (layerCharge layer v *
          (Nat.log 2 (l + 1) + 1) ^ (max (max a (max b c) + 2) (max d e))) := by
  let x := emitApplyInput (bodyWidth l, v, layer.map emitGateData)
  let D := max (max a (max b c) + 2) (max d e)
  let L := Nat.log 2 (l + 1) + 1
  have hcount : x.val.2.length + 1 ≤ 3 * layerCharge layer v := by
    change (emitMergedData (bodyWidth l, v, layer.map emitGateData)).length + 1 ≤ _
    rw [← emitMerged_eq_data, length_emitMerged]
    have := sortRecords₁_le layer v
    omega
  have hb : 12 * x.val.1 + 13 + K ≤ (49 + K) * L := by
    change 12 * (Nat.log 2 (l + 1) + 3) + 13 + K ≤
      (49 + K) * (Nat.log 2 (l + 1) + 1)
    simp only [Nat.mul_add, Nat.mul_one]
    have hm := Nat.mul_le_mul_right (Nat.log 2 (l + 1)) (show 12 ≤ 49 + K by omega)
    omega
  calc
    _ ≤ 48 * ((x.val.2.length + 1) * (12 * x.val.1 + 13 + K) ^ D) :=
      frontierFinishLayerBudget_le _ _ _ _ _ _ _
    _ ≤ 48 * ((3 * layerCharge layer v) * ((49 + K) * L) ^ D) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hcount (Nat.pow_le_pow_left hb _))
    _ = _ := by rw [Nat.mul_pow]; ring

/-- The cumulative sorting, fetch, and apply budget is quasi-linear over the entire
evaluation, with the record width chosen once from the original request. -/
theorem frontierFinishProgramBudget_le (a b c d e K : ℕ)
    (program : LayeredProgram) (values : List Bool) :
    let l := (encodeRequest program values).length
    let D := max (max a (max b c) + 2) (max d e)
    layerRunCost (fun layer v => frontierFinishLayerBudget a b c d e K
      (emitApplyInput (bodyWidth l, v, layer.map emitGateData))) program values ≤
      432 * (49 + K) ^ D * l * (Nat.log 2 (l + 1) + 1) ^ D := by
  dsimp only
  let l := (encodeRequest program values).length
  let D := max (max a (max b c) + 2) (max d e)
  let L := (Nat.log 2 (l + 1) + 1) ^ D
  let F := 144 * (49 + K) ^ D * L
  have hlocal (layer : List LayerGate) (v : List Bool) :
      frontierFinishLayerBudget a b c d e K
        (emitApplyInput (bodyWidth l, v, layer.map emitGateData)) ≤ F * layerCharge layer v := by
    refine (frontierFinishLayerBudget_at_bodyWidth a b c d e K l layer v).trans (le_of_eq ?_)
    unfold F L D
    ring
  refine (layerRunCost_le_request_length _ F hlocal program values).trans (le_of_eq ?_)
  change F * (3 * l) = 432 * (49 + K) ^ D * l * L
  unfold F
  ring

end PCP.BGHSV05
