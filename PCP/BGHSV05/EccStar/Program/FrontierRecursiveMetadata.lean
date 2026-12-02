import PCP.BGHSV05.EccStar.Program.FrontierRecursiveRoute

/-! Compute recursive node counts by a bounded loop over per-level check sizes. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman

noncomputable def eccReductionANodeCount (D : StrongRecursiveData) (k : ℕ) : ℕ :=
  (D.encoderData.reductionA k).circuit.nNodes

noncomputable def eccReductionCNodeCount (D : StrongRecursiveData) (k : ℕ) : ℕ :=
  (D.encoderData.reductionC k).circuit.nNodes

noncomputable def eccRecursiveNodeCount (D : StrongRecursiveData) (k : ℕ) : ℕ :=
  (recursiveCircuit D.encoderData k).nNodes

noncomputable def eccRecursiveCountIncrement (D : StrongRecursiveData) (k : ℕ) : ℕ :=
  5 * messageLength D.n₀ (k + 1) + 2 * messageLength D.n₀ k +
    2 * blockLength D.n₀ k + eccReductionANodeCount D k + eccReductionCNodeCount D k

theorem eccRecursiveNodeCount_succ (D : StrongRecursiveData) (k : ℕ) :
    eccRecursiveNodeCount D (k + 1) =
      eccRecursiveNodeCount D k + eccRecursiveCountIncrement D k := by
  have hcast {a b c : ℕ} (h : b = c) (C : SharedBinaryEncoderCircuit a b) :
      (castOutputs h C).nNodes = C.nNodes := by cases h; rfl
  unfold eccRecursiveNodeCount
  rw [recursiveCircuit, hcast, recursiveStep_nNodes_arithmetic]
  unfold eccRecursiveCountIncrement eccReductionANodeCount eccReductionCNodeCount
  omega

theorem computableInPolyTime_messageLength_unary (n₀ : ℕ) :
    ComputableInPolyTime (messageLength n₀) encUnary encNat := by
  have hp : ComputableInDegree (fun k : ℕ => 2 ^ k) encUnary encNat 1 1 :=
    .of_transducer eccCoreAddressPowerT fun k => by
      rw [eccCoreAddressPowerT_run, encUnary_apply, List.length_replicate, encNat_apply,
        eccBits_two_pow]
  exact ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const n₀).prod
    hp.computableInPolyTime)

theorem computableInPolyTime_unarySucc : ComputableInPolyTime (fun k : ℕ => k + 1)
    encUnary encUnary := by
  have h : ComputableInDegree (fun k : ℕ => k + 1) encUnary encUnary 1 1 :=
    .unaryAdd (.id' (enc := encUnary)) (.const 1) (by decide) (by decide)
  exact h.computableInPolyTime

theorem computableInPolyTime_eccRecursiveCountIncrement (D : StrongRecursiveData)
    (ha : ComputableInPolyTime (eccReductionANodeCount D) encUnary encNat)
    (hc : ComputableInPolyTime (eccReductionCNodeCount D) encUnary encNat) :
    ComputableInPolyTime (eccRecursiveCountIncrement D) encUnary encNat := by
  have hm := computableInPolyTime_messageLength_unary D.n₀
  have hm' := hm.comp computableInPolyTime_unarySucc
  open ComputableInPolyTime in
  have h₁ := binary_mul.comp ((const 5).prod hm')
  have h₂ := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hm)
  have h₃ := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 8).prod hm)
  open ComputableInPolyTime in
  have h := binary_add' (binary_add' (binary_add' (binary_add' h₁ h₂) h₃) ha) hc
  refine h.of_enc_eq (g := eccRecursiveCountIncrement D) fun k => ?_
  congr 1
  simp [eccRecursiveCountIncrement, spielman_blockLength_eq_four_message, Function.comp_apply]
  omega

theorem length_encNat_add_le_sum (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  simp only [length_encNat_eq_size]
  apply Nat.size_le.mpr
  have ha : a < 2 ^ (a.size + b.size) :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b < 2 ^ (a.size + b.size) :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ]
  omega

abbrev recursiveCountStateEncoding := encPair encUnary encNat

noncomputable def eccRecursiveCountStep (D : StrongRecursiveData) (s : ℕ × ℕ) : ℕ × ℕ :=
  (s.1 + 1, s.2 + eccRecursiveCountIncrement D s.1)

noncomputable def eccRecursiveCountInit (D : StrongRecursiveData) : ℕ × ℕ :=
  (0, eccRecursiveNodeCount D 0)

theorem eccRecursiveCountStep_iterate (D : StrongRecursiveData) (j : ℕ) :
    ((eccRecursiveCountStep D)^[j]) (eccRecursiveCountInit D) =
      (j, eccRecursiveNodeCount D j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, eccRecursiveCountStep, eccRecursiveNodeCount_succ]

theorem eccRecursiveNodeCount_size_bound (D : StrongRecursiveData) {j k M : ℕ} (hj : j ≤ k)
    (hinc : ∀ t ≤ k, (encNat (eccRecursiveCountIncrement D t)).length ≤ M) :
    (encNat (eccRecursiveNodeCount D j)).length ≤
      (encNat (eccRecursiveNodeCount D 0)).length + j * (M + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [eccRecursiveNodeCount_succ]
    have h := length_encNat_add_le_sum (eccRecursiveNodeCount D j) (eccRecursiveCountIncrement D j)
    have hi := ih (by omega)
    have hp := hinc j (by omega)
    rw [Nat.succ_mul]
    omega

/-- The count loop uses unary level and binary running count, so the dense circuit
it measures is never allocated. -/
theorem computableInPolyTime_eccRecursiveNodeCount (D : StrongRecursiveData)
    (ha : ComputableInPolyTime (eccReductionANodeCount D) encUnary encNat)
    (hc : ComputableInPolyTime (eccReductionCNodeCount D) encUnary encNat) :
    ComputableInPolyTime (eccRecursiveNodeCount D) encUnary encNat := by
  let S := recursiveCountStateEncoding
  let inc := eccRecursiveCountIncrement D
  have hi := computableInPolyTime_eccRecursiveCountIncrement D ha hc
  have hlev := ComputableInPolyTime.fst encUnary encNat
  have hcount := ComputableInPolyTime.snd encUnary encNat
  have hstep : ComputableInPolyTime (eccRecursiveCountStep D) S S :=
    (computableInPolyTime_unarySucc.comp hlev).prod
      (ComputableInPolyTime.binary_add' hcount (hi.comp hlev))
  obtain ⟨C, d, h⟩ := hi.polyBounded_length.exists_le
  let B₀ := (encNat (eccRecursiveNodeCount D 0)).length
  let B : ℕ → ℕ := fun k => (C + B₀ + 4) * (k + 1) ^ (d + 1)
  have hbound : PolyBounded (fun k : ℕ => (encUnary k).length) B := by
    apply PolyBounded.of_forall_le (C + B₀ + 4) (d + 1)
    simp [B, encUnary_apply]
  have hstates (k j : ℕ) (hj : j ≤ k) :
      (S ((eccRecursiveCountStep D)^[j] (eccRecursiveCountInit D))).length ≤ B k := by
    have hinc (t : ℕ) (ht : t ≤ k) : (encNat (eccRecursiveCountIncrement D t)).length ≤
        C * (k + 1) ^ d := by
      exact (h t).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by
        simpa [encUnary_apply] using Nat.add_le_add_right ht 1) _))
    have hsz := eccRecursiveNodeCount_size_bound D hj hinc
    rw [eccRecursiveCountStep_iterate]
    change (encPair encUnary encNat (j, eccRecursiveNodeCount D j)).length ≤ _
    rw [length_encPair]
    simp only [encUnary_apply, List.length_replicate]
    have hmul := Nat.mul_le_mul_right (C * (k + 1) ^ d + 1) hj
    have hpow : 1 ≤ (k + 1) ^ d := Nat.pow_pos (Nat.succ_pos _)
    have hk := Nat.mul_le_mul_left (k + 1) hpow
    have hz := Nat.mul_le_mul_left B₀ hk
    unfold B
    rw [pow_succ]
    nlinarith
  have hn := (ComputableInDegree.id' (enc := encUnary)).computableInPolyTime
  have hinit : ComputableInPolyTime (fun _ : ℕ => eccRecursiveCountInit D) encUnary S :=
    ComputableInPolyTime.const _
  have hrun := ComputableInPolyTime.iterate hn hinit hstep hbound hstates
  refine hrun.snd'.of_enc_eq (g := eccRecursiveNodeCount D) fun k => ?_
  rw [eccRecursiveCountStep_iterate]

theorem computableInPolyTime_eccRecursiveLevelMetadata (D : StrongRecursiveData)
    (ha : ComputableInPolyTime (eccReductionANodeCount D) encUnary encNat)
    (hc : ComputableInPolyTime (eccReductionCNodeCount D) encUnary encNat) :
    ComputableInPolyTime (eccRecursiveLevelMetadata D) encUnary recursiveLevelMetadataEncoding := by
  have hm := computableInPolyTime_messageLength_unary D.n₀
  have hp := ComputableInO.unaryPred'.computableInPolyTime .self .self
  have hl := (computableInPolyTime_eccRecursiveNodeCount D ha hc).comp hp
  exact ((hm.comp hp).prod (hm.prod (ha.comp hp))).prod hl

end PCP.BGHSV05
