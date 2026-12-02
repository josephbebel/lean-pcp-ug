import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm

/-! Cumulative accounting for an evaluator that discards each layer after use. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Turing.MultiTapeTM.Internal.NativeCompiler

/-- Run a native callback on a stream of framed layers. The clock is charged at
the actual state and record at each round. -/
theorem computableInTimeAndSpace_foldLayerStream {α σ : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {next : σ × α → σ} {T S : σ × α → ℕ}
    (hnext : ComputableInO next (encPair encS encA) encS T S)
    (charge : (σ × List α) → ℕ → ℕ)
    (stateWidth : (σ × List α) → ℕ)
    (hcharge : ∀ x j (hj : j < x.2.length),
      let p := (streamState x.1 next x.2 j, x.2[j])
      T p + S p + (encS p.1).length +
        (encS (next p)).length + (encA p.2).length + 1 ≤ charge x j)
    (hstate : ∀ x j, j ≤ x.2.length →
      (encS (streamState x.1 next x.2 j)).length ≤ stateWidth x)
    (htoken : ∀ x j (hj : j < x.2.length), (encA x.2[j]).length ≤ stateWidth x) :
    ∃ c : ℕ, ComputableInTimeAndSpace
      (fun x => streamState x.1 next x.2 x.2.length) (encPair encS (encList encA)) encS
      (fun x => c * ((encPair encS (encList encA) x).length +
        (∑ j ∈ Finset.range x.2.length, charge x j) + stateWidth x + 1))
      (fun x => c * ((encPair encS (encList encA) x).length +
        (∑ j ∈ Finset.range x.2.length, charge x j) + stateWidth x + 1)) := by
  obtain ⟨c, hN, _⟩ := Internal.NormalForm.inO hnext
  obtain ⟨ce, he⟩ := computableInTimeAndSpace_of_const
    (encIn := encPair encS encA) (encOut := encUnit) ()
  obtain ⟨cf, hF, _⟩ := Internal.NormalForm.inO (ComputableInO.id' (encMid := encS))
  let C := c + (2 * ce + 2) + 1
  let total (x : σ × List α) := ∑ j ∈ Finset.range x.2.length, charge x j
  have hl (x : σ × List α) (j : ℕ) (hj : j < x.2.length) : charge x j ≤ total x := by
    exact Finset.single_le_sum (f := charge x) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  obtain ⟨k, h⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := fun x : σ × List α => streamState x.1 next x.2 x.2.length)
    (encIn := encPair encS (encList encA)) (encOut := encS)
    frameValueReader (fun a => frame (encA a)) (fun a => frame_ne_nil (encA a))
    (fun a rest => read_frameValueReader (encA a) rest)
    Prod.fst Prod.snd (fun x => by rw [encPair_apply]; rfl)
    hN he.computableTidilyInTimeAndSpace hF
    (fun x => by simp [encUnit_apply])
    (roundCost := fun x j => C * charge x j)
    (sMax := fun x => C * total x)
    (lMax := stateWidth)
    (fun x j hj => by
      have hlocal := hcharge x j hj
      rw [streamState_succ _ _ _ hj]
      dsimp only at hlocal ⊢
      let p := (streamState x.1 next x.2 j, x.2[j])
      change c * (T p + 1) + (2 * ce + 2) + (encS p.1).length +
        (encS (next p)).length + (encA p.2).length + 1 ≤ C * charge x j
      change T p + S p + (encS p.1).length + (encS (next p)).length +
        (encA p.2).length + 1 ≤ charge x j at hlocal
      have ht := Nat.mul_le_mul_left c (show T p + 1 ≤ charge x j by omega)
      have he := Nat.le_mul_of_pos_right (2 * ce + 2) (show 0 < charge x j by omega)
      rw [show C * charge x j =
        c * charge x j + (2 * ce + 2) * charge x j + charge x j by unfold C; ring]
      omega)
    (fun x j hj => by
      have hlocal := hcharge x j hj
      have htot := hl x j hj
      dsimp only at hlocal ⊢
      have hS : S (streamState x.1 next x.2 j, x.2[j]) + 1 ≤ total x := by omega
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left c hS) 0).trans
        (Nat.mul_le_mul_right _ (by unfold C; omega)))
    hstate htoken
  have hfinishBound (x : σ × List α) :
      cf * ((encS (streamState x.1 next x.2 x.2.length)).length + 1) +
        (encPair encS (encList encA) x).length + C * total x + stateWidth x + 1 ≤
        (C + cf + 2) * ((encPair encS (encList encA) x).length + total x + stateWidth x + 1) := by
    let I := (encPair encS (encList encA) x).length
    let W := I + total x + stateWidth x + 1
    change cf * ((encS (streamState x.1 next x.2 x.2.length)).length + 1) +
      I + C * total x + stateWidth x + 1 ≤ (C + cf + 2) * W
    have hbase : I + stateWidth x + 1 ≤ W := by unfold W; omega
    have h₁ := Nat.mul_le_mul_left C (show total x ≤ W by unfold W; omega)
    have h₂ := Nat.mul_le_mul_left cf (show
      (encS (streamState x.1 next x.2 x.2.length)).length + 1 ≤ W by
        have hs := hstate x x.2.length le_rfl
        unfold W
        omega)
    calc
      _ ≤ cf * W + C * W + W := by omega
      _ ≤ _ := by
        have h : (C + cf + 2) * W = cf * W + C * W + W + W := by ring
        rw [h]
        exact Nat.le_add_right _ _
  refine ⟨k * (C + cf + 2), h.computableInTimeAndSpace.mono (fun x => ?_) (fun x => ?_)⟩
  · rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [← Finset.mul_sum]
    exact hfinishBound x
  · rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    refine le_trans ?_ (hfinishBound x)
    omega

end PCP.BGHSV05
