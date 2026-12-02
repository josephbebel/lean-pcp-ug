import PCP.BGHSV05.EccStar.Program.FrontierSweepSize
import PCP.BGHSV05.EccStar.Program.FrontierClockLoop

/-! Iterate the sparse liveness round with a unary sweep clock. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

def liveSweepLoopEncoding {σ : Type} (enc : σ ↪ List Bool) :=
  encPair (liveSweepEncoding enc) liveSweepClockEncoding

def liveSweepLoop {σ : Type} (args : σ × ℕ → List ℕ) (p : LiveSweepInput σ × ℕ) :
    LiveSweepInput σ := (frontierLiveSweepRound args)^[p.2] p.1

/-- Compute a radix key width from the binary node count, in time linear in the
length of that count. The output is unary for the radix machine. -/
theorem computableInO_liveSweepKeyWidth :
    ComputableInO (fun n : ℕ => (encNat n).length) encNat encUnary
      (fun n => (encNat n).length) (fun n => (encNat n).length) := by
  have h : ComputableInDegree (fun n => encNat n) encNat encBits 1 1 :=
    (ComputableInDegree.id' (enc := encNat)).of_enc_eq fun _ => rfl
  exact h.inO_one.bitsLengthUnary'

noncomputable def liveSweepLoopBudget {σ : Type} (enc : σ ↪ List Bool) (args : σ × ℕ → List ℕ)
    (d e : ℕ) : LiveSweepInput σ × ℕ → ℕ :=
  clockedLoopBudget (liveSweepEncoding enc) (frontierLiveSweepRound args) (liveSweepRoundBudget enc args d e)

/-- The liveness loop pays the sum of the actual sparse rounds along the execution. -/
theorem computableInTimeAndSpace_liveSweepLoop {σ : Type} {enc : σ ↪ List Bool}
    {args : σ × ℕ → List ℕ} (hargs : ComputableInPolyTime args (encPair enc encNat) (encList encNat)) :
    ∃ d e C : ℕ, ComputableInTimeAndSpace (liveSweepLoop args) (liveSweepLoopEncoding enc)
      (liveSweepEncoding enc) (fun p => C * liveSweepLoopBudget enc args d e p)
      (fun p => C * liveSweepLoopBudget enc args d e p) := by
  obtain ⟨d, e, hround⟩ := computableInO_frontierLiveSweepRound hargs
  obtain ⟨C, h⟩ := computableInTimeAndSpace_clockedLoop hround
  exact ⟨d, e, C, h⟩

theorem liveSweepRoundBudget_width_le {σ : Type} (enc : σ ↪ List Bool)
    (args : σ × ℕ → List ℕ) (d e : ℕ) (p : LiveSweepInput σ)
    (hwidth : ∀ a ∈ p.2, (encNat a).length ≤ p.1.2)
    (hargs : ∀ a ∈ p.2, (args (p.1.1, a)).length ≤ 2 ∧
      ∀ b ∈ args (p.1.1, a), (encNat b).length ≤ p.1.2) :
    let A := (liveSweepHeaderEncoding enc p.1).length + p.1.2 + 1
    liveSweepRoundBudget enc args d e p ≤
      (53 + 3 * 5 ^ e) * ((p.2.length + 1) * A ^ (max d e + 2)) := by
  dsimp only
  let A := (liveSweepHeaderEncoding enc p.1).length + p.1.2 + 1
  let n := p.2.length + 1
  let D := max d e + 2
  let W := p.1.2 + 1
  let T := n * A ^ D
  have ha : 1 ≤ A := by unfold A; omega
  have hw : W ≤ A := by unfold W A; omega
  have hp (k : ℕ) (hk : k ≤ D) : A ^ k ≤ A ^ D := Nat.pow_le_pow_right ha hk
  have hbits := length_encList_le encNat p.2 hwidth
  have hb : (liveSweepEncoding enc p).length ≤ 2 * (n * A) := by
    simp only [liveSweepEncoding, length_encPair, n, A]
    nlinarith
  have hr : liveSweepWidth enc p + 1 ≤ A := by
    have h := listMax_le hwidth
    unfold liveSweepWidth A
    omega
  have hs : ∀ a ∈ liveSweepScatter args p, (encNat a).length ≤ p.1.2 := by
    intro a hm
    rcases List.mem_append.mp ((liveSweepScatter_mem args p a).mp hm) with h | h
    · exact hwidth a h
    · obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp h
      exact (hargs b hb).2 a ha
  have hn : (liveSweepScatter args p).length + 1 ≤ 3 * n := by
    have := liveSweepScatter_length p (fun a h => (hargs a h).1)
    unfold n
    omega
  have hsortInner : W * (16 * W + (5 * W) ^ e) ≤ (16 + 5 ^ e) * A ^ D := by
    have h₂ : W ^ 2 ≤ A ^ D :=
      (Nat.pow_le_pow_left hw _).trans (hp _ (by unfold D; omega))
    have he : W ^ (e + 1) ≤ A ^ D :=
      (Nat.pow_le_pow_left hw _).trans (hp _ (by unfold D; omega))
    calc
      _ = 16 * W ^ 2 + 5 ^ e * W ^ (e + 1) := by rw [Nat.mul_pow, pow_succ]; ring
      _ ≤ 16 * A ^ D + 5 ^ e * A ^ D := Nat.add_le_add
        (Nat.mul_le_mul_left _ h₂) (Nat.mul_le_mul_left _ he)
      _ = _ := by ring
  have hsort : liveSortDedupBudget e (liveSweepScattered args p) ≤ (48 + 3 * 5 ^ e) * T := by
    calc
      _ ≤ ((liveSweepScatter args p).length + 1) * (W * (16 * W + (5 * W) ^ e)) :=
        (liveSortDedupBudget_bound e (liveSweepScattered args p) hs).trans_eq (Nat.mul_assoc _ _ _)
      _ ≤ (3 * n) * ((16 + 5 ^ e) * A ^ D) := Nat.mul_le_mul hn hsortInner
      _ = _ := by unfold T; ring
  have hlin : n * A ≤ T := Nat.mul_le_mul_left _ (by
    simpa only [pow_one] using hp 1 (by unfold D; omega))
  have hscan : n * (liveSweepWidth enc p + 1) ^ d ≤ T :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hr _).trans (hp _ (by unfold D; omega)))
  have henc := hb.trans (Nat.mul_le_mul_left _ hlin)
  change liveSweepRoundBudget enc args d e p ≤ (53 + 3 * 5 ^ e) * T
  change (liveSweepEncoding enc p).length + ((liveSweepEncoding enc p).length +
    n * (liveSweepWidth enc p + 1) ^ d) + liveSortDedupBudget e (liveSweepScattered args p) ≤ _
  rw [show (53 + 3 * 5 ^ e) * T = 2 * T + (2 * T + T) + (48 + 3 * 5 ^ e) * T by ring]
  omega

open Codes.Spielman Codes.Spielman.VariableLength Codes.Spielman.SharedBinaryEncoderCircuit
  EccStarProgramMachine

theorem eccLiveSweepRoundBudget_le (D : StrongRecursiveData) (d e : ℕ) :
    ∃ C : ℕ, ∀ j width rounds,
      let scale := 2 ^ j
      (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width →
      liveSweepRoundBudget encNat (eccSparseNodeArgs D) d e (eccLiveSweepState D scale width rounds) ≤
        C * ((scale + 1) * (width + 1) ^ (max d e + 2)) := by
  obtain ⟨c, hc⟩ := eccLiveSweepState_length_le D
  let k := max d e + 2
  refine ⟨(53 + 3 * 5 ^ e) * ((c + 1) * 4 ^ k), fun j width rounds => ?_⟩
  intro scale hw
  let p := eccLiveSweepState D scale width rounds
  have hp : p.1 = (scale, width) := eccLiveSweepState_header D scale width rounds
  have hs : ∀ a ∈ p.2, (encNat a).length ≤ p.1.2 := by
    intro a ha
    rw [eccLiveSweepState_addresses D scale width rounds hw] at ha
    rw [hp]
    exact (length_encNat_mono (natSweepList_mem_lt _ _ ha).le).trans hw
  have harg : ∀ a ∈ p.2, (eccSparseNodeArgs D (p.1.1, a)).length ≤ 2 ∧
      ∀ b ∈ eccSparseNodeArgs D (p.1.1, a), (encNat b).length ≤ p.1.2 := by
    intro a _
    rw [hp]
    exact ⟨eccSparseNodeArgs_length _ _, fun b hb =>
      (length_encNat_mono (eccSparseNodeArgs_mem_lt D (scale, a) hb).le).trans hw⟩
  have hn : scale ≤ (spielmanSystematicCircuit D scale).nNodes := by
    change scale ≤ (parallel (wireCircuit (fun i : Fin scale => i)) (spielmanCircuit D scale)).nNodes
    rw [parallel_nNodes, wireCircuit_nNodes]
    omega
  have hscale := (length_encNat_mono hn).trans hw
  have hw' : (encNat width).length ≤ width := length_encNat_le_self _
  have hheader : (liveSweepHeaderEncoding encNat p.1).length + p.1.2 + 1 ≤ 4 * (width + 1) := by
    rw [hp]
    simp only [liveSweepHeaderEncoding, length_encPair]
    omega
  have hcount : p.2.length + 1 ≤ (c + 1) * (scale + 1) := by
    have h := hc j width rounds hw
    change p.2.length ≤ c * (scale + 1) at h
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add h (Nat.succ_le_succ (Nat.zero_le scale))
  calc
    _ ≤ (53 + 3 * 5 ^ e) * (p.2.length + 1) *
        ((liveSweepHeaderEncoding encNat p.1).length + p.1.2 + 1) ^ k :=
      (liveSweepRoundBudget_width_le encNat (eccSparseNodeArgs D) d e p hs harg).trans_eq
        (Nat.mul_assoc _ _ _).symm
    _ ≤ (53 + 3 * 5 ^ e) * ((c + 1) * (scale + 1)) * (4 * (width + 1)) ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hcount) (Nat.pow_le_pow_left hheader _)
    _ = _ := by rw [Nat.mul_pow]; ring

theorem liveSweepClockEncoding_length (clock : ℕ) : (liveSweepClockEncoding clock).length = clock := by
  induction clock with
  | zero => rfl
  | succ n ih =>
    change (encList encUnit (List.replicate (n + 1) ())).length = n + 1
    rw [List.replicate_succ, encList_cons, List.length_append, length_frame, encUnit_apply]
    change 1 + (liveSweepClockEncoding n).length = n + 1
    rw [ih, Nat.add_comm]

/-- Bound the compiled liveness sweep by its clock and its sparse state size. -/
theorem eccLiveSweepLoopBudget_le (D : StrongRecursiveData) (d e : ℕ) :
    ∃ C : ℕ, ∀ j width clock,
      let scale := 2 ^ j
      (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width →
      liveSweepLoopBudget encNat (eccSparseNodeArgs D) d e (eccLiveSweepState D scale width 0, clock) ≤
        C * ((clock + 1) * ((scale + 1) * (width + 1) ^ (max d e + 2))) := by
  obtain ⟨c, hc⟩ := eccLiveSweepRoundBudget_le D d e
  refine ⟨8 * c + 5, fun j width clock => ?_⟩
  intro scale hw
  let P := (scale + 1) * (width + 1) ^ (max d e + 2)
  let s := eccLiveSweepState D scale width 0
  let st i := (frontierLiveSweepRound (eccSparseNodeArgs D))^[i] s
  let E := liveSweepEncoding encNat
  let B := liveSweepRoundBudget encNat (eccSparseNodeArgs D) d e
  have hP : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by unfold P; positivity)
  have hcost (i : ℕ) : B (st i) ≤ c * P := hc j width i hw
  have hstate (i : ℕ) : (E (st i)).length ≤ c * P := by
    refine le_trans ?_ (hcost i)
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hsum : (∑ i ∈ Finset.range clock,
      (5 * (E (st i)).length + 2 * B (st i) + (E (st (i + 1))).length + 3)) ≤
      clock * (8 * (c * P) + 3) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range clock, (8 * (c * P) + 3) := by
        apply Finset.sum_le_sum
        intro i _
        have := hstate i
        have := hstate (i + 1)
        have := hcost i
        omega
      _ = _ := by simp
  have hwidth : (Finset.range (clock + 1)).sup (fun i => (E (st i)).length) ≤ c * P :=
    Finset.sup_le fun i _ => hstate i
  have hinput : (liveSweepLoopEncoding encNat (s, clock)).length ≤ 2 * (c * P) + 1 + clock := by
    have h := hstate 0
    change (E s).length ≤ c * P at h
    rw [liveSweepLoopEncoding, length_encPair]
    change 2 * (E s).length + 1 + (liveSweepClockEncoding clock).length ≤ _
    rw [liveSweepClockEncoding_length]
    omega
  change (liveSweepLoopEncoding encNat (s, clock)).length + _ + _ + 1 ≤ (8 * c + 5) * ((clock + 1) * P)
  have h₁ : clock ≤ clock * P := Nat.le_mul_of_pos_right _ hP
  have h₂ : clock * 3 ≤ clock * (3 * P) := Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ (2 * (c * P) + 1 + clock) + clock * (8 * (c * P) + 3) + c * P + 1 := by
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hinput hsum) hwidth) _
    _ ≤ _ := by nlinarith

end PCP.BGHSV05
