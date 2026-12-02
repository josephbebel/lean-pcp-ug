import PCP.BGHSV05.EccStar.Program.FrontierSweep
import PCP.BGHSV05.Machine.Transducer.NodeCount

/-! Sparse space accounting for the native backward liveness sweep. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.VariableLength EccStarProgramMachine

noncomputable def eccLiveSweepState (D : StrongRecursiveData) (scale width rounds : ℕ) :
    LiveSweepInput ℕ :=
  (frontierLiveSweepRound (eccSparseNodeArgs D))^[rounds]
    ((scale, width), natOutputList (spielmanSystematicCircuit D scale))

theorem eccLiveSweepState_header (D : StrongRecursiveData) (scale width rounds : ℕ) :
    (eccLiveSweepState D scale width rounds).1 = (scale, width) := by
  induction rounds with
  | zero => rfl
  | succ j ih =>
    unfold eccLiveSweepState at *
    rw [Function.iterate_succ_apply']
    exact ih

theorem eccLiveSweepState_addresses (D : StrongRecursiveData) (scale width rounds : ℕ)
    (hw : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width) :
    (eccLiveSweepState D scale width rounds).2 = natSweepList (spielmanSystematicCircuit D scale) rounds := by
  apply frontierLiveSweepRound_ecc_iterate _ _ _ hw
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  exact i.isLt

theorem natSweepList_mem_lt {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (rounds : ℕ) {a : ℕ} (ha : a ∈ natSweepList C rounds) : a < C.nNodes := by
  cases rounds with
  | zero =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact i.isLt
  | succ k =>
    rw [← map_val_sweepList C k] at ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact i.isLt

theorem eccLiveSweepState_length_le (D : StrongRecursiveData) :
    ∃ c : ℕ, ∀ j width rounds,
      let scale := 2 ^ j
      (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width →
      (eccLiveSweepState D scale width rounds).2.length ≤ c * (scale + 1) := by
  obtain ⟨c, hc⟩ := exists_spielmanSystematicCircuit_liveCount_le D
  refine ⟨c + (8 * D.n₀ + 1), fun j width rounds => ?_⟩
  intro scale hw
  rw [eccLiveSweepState_addresses D scale width rounds hw]
  cases rounds with
  | zero =>
    simp only [natSweepList, Function.iterate_zero_apply, natOutputList, List.length_map, List.length_ofFn]
    change spielmanSystematicBlockLength D (2 ^ j) ≤ _
    rw [spielmanSystematicBlockLength_dyadic]
    have h := Nat.mul_le_mul_left (8 * D.n₀ + 1) (Nat.le_succ scale)
    exact h.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  | succ k =>
    exact (length_natSweepList_le _ k).trans ((hc scale).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

/-- At every round the sweep keeps at most a linear number of bounded-width
addresses, including the initial output seed list. -/
theorem eccLiveSweepState_encoded_length_le (D : StrongRecursiveData) :
    ∃ c : ℕ, ∀ j width rounds,
      let scale := 2 ^ j
      (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width →
      (encList encNat (eccLiveSweepState D scale width rounds).2).length ≤
        c * (scale + 1) * (2 * width + 1) := by
  obtain ⟨c, hc⟩ := eccLiveSweepState_length_le D
  refine ⟨c, fun j width rounds => ?_⟩
  intro scale hw
  refine (length_encList_le encNat _ (b := width) ?_).trans
    (Nat.mul_le_mul_right _ (hc j width rounds hw))
  intro a ha
  rw [eccLiveSweepState_addresses D scale width rounds hw] at ha
  exact (length_encNat_mono (natSweepList_mem_lt _ _ ha).le).trans hw

end PCP.BGHSV05
