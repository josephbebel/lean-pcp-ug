import PCP.BGHSV05.EccStar.FrontierAdapter

/-! Native guarded scale and sweep clock for the live-program record producer. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.VariableLength

/-- The binary width of a positive scale supplies the logarithmic clock for both sweeps. -/
noncomputable def eccLiveSweepClock (D : StrongRecursiveData) (scale : ℕ) : ℕ :=
  scale.size * spielmanLevelDepth D + (circuitDepth D.base + 1)

theorem circuitDepth_le_eccLiveSweepClock (D : StrongRecursiveData) {scale : ℕ}
    (hs : 0 < scale) :
    circuitDepth (spielmanSystematicCircuit D scale) ≤ eccLiveSweepClock D scale := by
  rw [eccLiveSweepClock, eccSize_eq_succ_log2 hs.ne']
  have h := spielmanSystematicCircuit_depth_le_log D scale
  rw [← Nat.log2_eq_log_two] at h
  omega

theorem computableInO_eccLiveSweepClock (D : StrongRecursiveData) :
    ComputableInO (eccLiveSweepClock D) encNat encUnary
      (fun n => (encNat n).length) (fun n => (encNat n).length) := by
  have hbits : ComputableInDegree (fun n : ℕ => encNat n) encNat encBits 1 1 :=
    (ComputableInDegree.id' (enc := encNat)).of_enc_eq fun _ => rfl
  have hmeasure := hbits.inO_one.bitsLengthUnary'
  have hmul : ComputableInO (fun n : ℕ => n * spielmanLevelDepth D) encUnary encUnary
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa [Nat.mul_comm, encUnary_apply] using computableInO_eccUnaryMul (spielmanLevelDepth D)
  have hbase := (hmul.comp_linear hmeasure).computableInDegree .self .self le_rfl
  have hadd := ComputableInDegree.unaryAdd hbase
    (ComputableInDegree.const (circuitDepth D.base + 1))
    (show max 1 1 ≤ 1 by decide) (show max 1 1 ≤ 1 by decide)
  exact hadd.inO_one.of_enc_eq (g := eccLiveSweepClock D) (encC := encUnary) fun n => by
    rw [eccLiveSweepClock, ← length_encNat_eq_size]
    rfl

abbrev EccLiveProgramHeader := ℕ × ℕ
abbrev eccLiveProgramHeaderEncoding := encPair encNat encUnary

/-- Successful requests carry the binary scale and the unary sweep clock. -/
noncomputable def eccLiveProgramHeader? (D : StrongRecursiveData) (bits : List Bool) :
    Option EccLiveProgramHeader :=
  (eccAdapterHeader? D bits).map fun p => (p.2.2.1, eccLiveSweepClock D p.2.2.1)

theorem eccLiveProgramHeader?_some_iff (D : StrongRecursiveData) (bits : List Bool)
    (p : EccLiveProgramHeader) :
    eccLiveProgramHeader? D bits = some p ↔
      ∃ t u, bghsv2DecodeUnary bits = some (t, u) ∧ eccStarLength D u.length ≤ t ∧
        p = (dyadicScale u.length, eccLiveSweepClock D (dyadicScale u.length)) := by
  cases hd : bghsv2DecodeUnary bits with
  | none => simp [eccLiveProgramHeader?, eccAdapterHeader?, hd]
  | some x =>
    obtain ⟨t, u⟩ := x
    by_cases h : eccStarLength D u.length ≤ t <;>
      simp [eccLiveProgramHeader?, eccAdapterHeader?, hd, h, eq_comm]

theorem eccLiveProgramHeader_bounds (D : StrongRecursiveData) {bits : List Bool}
    {p : EccLiveProgramHeader} (hp : eccLiveProgramHeader? D bits = some p) :
    0 < p.1 ∧ p.1 ≤ bits.length ∧
      p.2 ≤ (spielmanLevelDepth D + circuitDepth D.base + 1) * (bits.length.log2 + 1) := by
  obtain ⟨t, u, hd, hfit, rfl⟩ := (eccLiveProgramHeader?_some_iff D bits p).mp hp
  have ht := congrArg List.length (bghsv2DecodeUnary_eq_some_iff.mp hd)
  simp [bghsv2UnaryNat] at ht
  have hN : dyadicScale u.length ≤ bits.length := by
    rw [eccStarLength_dyadic_eq] at hfit
    have hle : dyadicScale u.length ≤ 2 * (8 * D.n₀ + 1) * dyadicScale u.length :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨dyadicScale_pos _, hN, ?_⟩
  have hsize : (dyadicScale u.length).size ≤ bits.length.log2 + 1 := by
    rw [eccSize_eq_succ_log2 (dyadicScale_pos _).ne', Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.add_le_add_right (Nat.log_mono_right hN) _
  have hclock := Nat.mul_le_mul_right (spielmanLevelDepth D) hsize
  unfold eccLiveSweepClock
  nlinarith

theorem computableInO_eccLiveProgramHeader (D : StrongRecursiveData) :
    ComputableInO (eccLiveProgramHeader? D) encBits (encOption eccLiveProgramHeaderEncoding)
      List.length List.length := by
  have hscale := ((ComputableInO.snd encNat (encPair encNat (encPair encNat encNat))).snd').fst'
  have h := hscale.prod ((computableInO_eccLiveSweepClock D).comp_linear hscale)
  have hfields : ComputableInO (fun p : EccAdapterHeader => (p.2.2.1, eccLiveSweepClock D p.2.2.1))
      eccAdapterHeaderEncoding eccLiveProgramHeaderEncoding
      (fun p => (eccAdapterHeaderEncoding p).length) (fun p => (eccAdapterHeaderEncoding p).length) :=
    h.mono 2 (fun p => by unfold eccAdapterHeaderEncoding; omega)
      (fun p => by unfold eccAdapterHeaderEncoding; omega)
  have h := computableInO_eccAdapterHeader D
  have hh := hfields.comp_linear (h.optionGetD (0, 0, 0, 0))
  refine ((h.optionIsSome.ite (ComputableInO.some'.comp_linear hh)
    (ComputableInO.const none)).of_enc_eq (g := eccLiveProgramHeader? D)
      (encC := encOption eccLiveProgramHeaderEncoding) fun w => ?_).mono 2
    (fun w => ?_) (fun w => ?_)
  · cases hdec : eccAdapterHeader? D w <;> simp [eccLiveProgramHeader?, hdec, Function.comp_apply]
  all_goals simp only [encBits_apply]; split <;> omega

end PCP.BGHSV05
