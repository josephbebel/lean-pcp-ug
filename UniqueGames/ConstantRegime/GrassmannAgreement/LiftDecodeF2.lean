import UniqueGames.ConstantRegime.GrassmannAgreement.HighConsistencyDecodeF2
import UniqueGames.GrassmannAgreement.Plane.DecodeF2

/-!
# Lifting explained mass in the binary high-consistency route

This file formalizes the finite probability bookkeeping for lifting planar
decoding back up the Grassmann chain.

The geometric instantiation still has to provide the hyperplane sampler and the fact that two
distinct hyperplanes span the upper patch.  The theorem here proves the quantitative lift:

* if every unexplained upper patch has no pair of distinct good lower faces,
* if the diagonal probability of choosing the same lower face twice is at most `diag`,
* and if a random lower face is bad with mass at most `ε + μ`,

then the upper explained mass is at least `1 - 2(ε + μ)/(1 - diag)`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

section Avg

lemma nestedAvg_add {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    (f g : ∀ a, β a → ℝ) :
    Probability.avg (fun a : α => Probability.avg (fun b : β a => f a b + g a b)) =
      Probability.avg (fun a : α => Probability.avg (fun b : β a => f a b)) +
        Probability.avg (fun a : α => Probability.avg (fun b : β a => g a b)) := by
  calc
    Probability.avg (fun a : α => Probability.avg (fun b : β a => f a b + g a b))
        =
      Probability.avg (fun a : α =>
        Probability.avg (fun b : β a => f a b) + Probability.avg (fun b : β a => g a b)) := by
        apply Probability.avg_eq_of_const
        intro a
        exact finiteAvg_add (fun b : β a => f a b) (fun b : β a => g a b)
    _ =
      Probability.avg (fun a : α => Probability.avg (fun b : β a => f a b)) +
        Probability.avg (fun a : α => Probability.avg (fun b : β a => g a b)) := by
        exact finiteAvg_add
          (fun a : α => Probability.avg (fun b : β a => f a b))
          (fun a : α => Probability.avg (fun b : β a => g a b))

lemma facePairFailureAvg_eq_two_mul_faceFailureAvg
    {Upper : Type*} {Face : Upper → Type*}
    (W : Upper) [Fintype (Face W)] [Nonempty (Face W)]
    (Good : ∀ W, Face W → Prop) [∀ S, Decidable (Good W S)] :
    Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
      (if Good W S then (0 : ℝ) else 1) + (if Good W T then (0 : ℝ) else 1))) =
        2 * Probability.avg (fun S : Face W => if Good W S then (0 : ℝ) else 1) := by
  calc
    Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
      (if Good W S then (0 : ℝ) else 1) + (if Good W T then (0 : ℝ) else 1)))
        =
      Probability.avg (fun S : Face W =>
        (if Good W S then (0 : ℝ) else 1) +
          Probability.avg (fun T : Face W => if Good W T then (0 : ℝ) else 1)) := by
        apply Probability.avg_eq_of_const
        intro S
        rw [finiteAvg_add, finiteAvg_const]
    _ =
      Probability.avg (fun S : Face W => if Good W S then (0 : ℝ) else 1) +
        Probability.avg (fun _S : Face W =>
          Probability.avg (fun T : Face W => if Good W T then (0 : ℝ) else 1)) := by
        exact finiteAvg_add
          (fun S : Face W => if Good W S then (0 : ℝ) else 1)
          (fun _S : Face W =>
            Probability.avg (fun T : Face W => if Good W T then (0 : ℝ) else 1))
    _ =
      Probability.avg (fun S : Face W => if Good W S then (0 : ℝ) else 1) +
        Probability.avg (fun T : Face W => if Good W T then (0 : ℝ) else 1) := by
        rw [finiteAvg_const]
    _ = 2 * Probability.avg (fun S : Face W => if Good W S then (0 : ℝ) else 1) := by
        ring

lemma offDiagonalFacePairMass_eq_one_sub_diagonalFacePairMass
    {Upper : Type*} {Face : Upper → Type*}
    (W : Upper) [Fintype (Face W)] [Nonempty (Face W)] [DecidableEq (Face W)] :
    Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
      if S ≠ T then (1 : ℝ) else 0)) =
        1 - Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
          if S = T then (1 : ℝ) else 0)) := by
  calc
    Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
      if S ≠ T then (1 : ℝ) else 0))
        =
      Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
        1 - if S = T then (1 : ℝ) else 0)) := by
        apply Probability.avg_eq_of_const
        intro S
        apply Probability.avg_eq_of_const
        intro T
        by_cases hST : S = T <;> simp [hST]
    _ = 1 - Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
          if S = T then (1 : ℝ) else 0)) := by
        exact nestedAvg_one_sub
          (fun S : Face W => fun T : Face W => if S = T then (1 : ℝ) else 0)

end Avg

section Lift

lemma one_sub_diag_mul_unexplained_indicator_le_two_mul_faceFailureAvg
    {Upper : Type*} {Face : Upper → Type*}
    (W : Upper) [Fintype (Face W)] [Nonempty (Face W)] [DecidableEq (Face W)]
    (Explained : Upper → Prop) [DecidablePred Explained]
    (Good : ∀ W, Face W → Prop) [∀ S, Decidable (Good W S)]
    {diag : ℝ}
    (hdiagW :
      Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
        if S = T then (1 : ℝ) else 0)) ≤ diag)
    (hdiag_lt_one : diag < 1)
    (hpoint :
      ∀ S T : Face W, S ≠ T → Good W S → Good W T → Explained W) :
    (1 - diag) * (if Explained W then (0 : ℝ) else 1) ≤
      2 * Probability.avg (fun S : Face W => if Good W S then (0 : ℝ) else 1) := by
  by_cases hE : Explained W
  · have hbad_nonneg :
        0 ≤ Probability.avg (fun S : Face W => if Good W S then (0 : ℝ) else 1) := by
      exact Probability.avg_nonneg (fun S => by by_cases hS : Good W S <;> simp [hS])
    simp [hE]
    nlinarith
  · have hden_nonneg : 0 ≤ 1 - diag := by linarith
    have hoffdiag_lower :
        1 - diag ≤
          Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
            if S ≠ T then (1 : ℝ) else 0)) := by
      rw [offDiagonalFacePairMass_eq_one_sub_diagonalFacePairMass]
      linarith
    have hoffdiag_le_bad :
        Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
          if S ≠ T then (1 : ℝ) else 0)) ≤
            Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
              (if Good W S then (0 : ℝ) else 1) +
                (if Good W T then (0 : ℝ) else 1))) := by
      apply finiteAvg_le_of_forall_le
      intro S
      apply finiteAvg_le_of_forall_le
      intro T
      by_cases hST : S = T
      · by_cases hT : Good W T <;> simp [hST, hT]
      · by_cases hS : Good W S
        · by_cases hT : Good W T
          · have hEW : Explained W := hpoint S T hST hS hT
            exact False.elim (hE hEW)
          · simp [hST, hS, hT]
        · by_cases hT : Good W T <;> simp [hST, hS, hT]
    have hbad_eq :
        Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
          (if Good W S then (0 : ℝ) else 1) +
            (if Good W T then (0 : ℝ) else 1))) =
          2 * Probability.avg (fun S : Face W => if Good W S then (0 : ℝ) else 1) :=
      facePairFailureAvg_eq_two_mul_faceFailureAvg W Good
    have hmain :
        1 - diag ≤
          2 * Probability.avg (fun S : Face W => if Good W S then (0 : ℝ) else 1) := by
      calc
        1 - diag ≤
            Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
              if S ≠ T then (1 : ℝ) else 0)) := hoffdiag_lower
        _ ≤ Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
              (if Good W S then (0 : ℝ) else 1) +
                (if Good W T then (0 : ℝ) else 1))) := hoffdiag_le_bad
        _ = 2 * Probability.avg (fun S : Face W => if Good W S then (0 : ℝ) else 1) :=
            hbad_eq
    simp [hE]
    linarith

theorem liftExplainedMass_ge_one_sub_of_faceFailureMass
    {Upper : Type*} [Fintype Upper] [Nonempty Upper]
    {Face : Upper → Type*}
    [∀ W, Fintype (Face W)] [∀ W, Nonempty (Face W)] [∀ W, DecidableEq (Face W)]
    (Explained : Upper → Prop) [DecidablePred Explained]
    (Good : ∀ W, Face W → Prop) [∀ W S, Decidable (Good W S)]
    {diag δ : ℝ}
    (hdiag_lt_one : diag < 1)
    (hdiag :
      ∀ W,
        Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
          if S = T then (1 : ℝ) else 0)) ≤ diag)
    (hpoint :
      ∀ W (S T : Face W), S ≠ T → Good W S → Good W T → Explained W)
    (hfail :
      Probability.avg (fun W => Probability.avg (fun S : Face W =>
        if Good W S then (0 : ℝ) else 1)) ≤ δ) :
    1 - 2 * δ / (1 - diag) ≤
      Probability.avg (fun W => if Explained W then (1 : ℝ) else 0) := by
  have hden_pos : 0 < 1 - diag := by linarith
  have hpointwise :
      ∀ W,
        (1 - diag) * (if Explained W then (0 : ℝ) else 1) ≤
          2 * Probability.avg (fun S : Face W => if Good W S then (0 : ℝ) else 1) := by
    intro W
    exact one_sub_diag_mul_unexplained_indicator_le_two_mul_faceFailureAvg
      W Explained Good (hdiag W) hdiag_lt_one (hpoint W)
  have hmass :
      (1 - diag) *
          Probability.avg (fun W => if Explained W then (0 : ℝ) else 1) ≤
        2 * Probability.avg (fun W => Probability.avg (fun S : Face W =>
          if Good W S then (0 : ℝ) else 1)) := by
    have hle :
        Probability.avg (fun W =>
          (1 - diag) * (if Explained W then (0 : ℝ) else 1)) ≤
            Probability.avg (fun W =>
              2 * Probability.avg (fun S : Face W =>
                if Good W S then (0 : ℝ) else 1)) :=
      finiteAvg_le_of_forall_le hpointwise
    rw [finiteAvg_const_mul, finiteAvg_const_mul] at hle
    exact hle
  have hunexplained_le :
      Probability.avg (fun W => if Explained W then (0 : ℝ) else 1) ≤
        2 * δ / (1 - diag) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hexplained_eq :
      Probability.avg (fun W => if Explained W then (1 : ℝ) else 0) =
        1 - Probability.avg (fun W => if Explained W then (0 : ℝ) else 1) := by
    calc
      Probability.avg (fun W => if Explained W then (1 : ℝ) else 0)
          =
        Probability.avg (fun W => 1 - if Explained W then (0 : ℝ) else 1) := by
          apply Probability.avg_eq_of_const
          intro W
          by_cases hW : Explained W <;> simp [hW]
      _ = 1 - Probability.avg (fun W => if Explained W then (0 : ℝ) else 1) := by
          exact finiteAvg_one_sub
            (fun W => if Explained W then (0 : ℝ) else 1)
  rw [hexplained_eq]
  linarith

theorem liftExplainedMass_ge_one_sub_of_incidence_and_lowerFailure
    {Upper : Type*} [Fintype Upper] [Nonempty Upper]
    {Face : Upper → Type*}
    [∀ W, Fintype (Face W)] [∀ W, Nonempty (Face W)] [∀ W, DecidableEq (Face W)]
    (Explained : Upper → Prop) [DecidablePred Explained]
    (IncidenceGood LowerExplained : ∀ W, Face W → Prop)
    [∀ W S, Decidable (IncidenceGood W S)]
    [∀ W S, Decidable (LowerExplained W S)]
    {diag ε μ : ℝ}
    (hdiag_lt_one : diag < 1)
    (hdiag :
      ∀ W,
        Probability.avg (fun S : Face W => Probability.avg (fun T : Face W =>
          if S = T then (1 : ℝ) else 0)) ≤ diag)
    (hpoint :
      ∀ W (S T : Face W), S ≠ T →
        IncidenceGood W S → LowerExplained W S →
        IncidenceGood W T → LowerExplained W T → Explained W)
    (hIncFail :
      Probability.avg (fun W => Probability.avg (fun S : Face W =>
        if IncidenceGood W S then (0 : ℝ) else 1)) ≤ ε)
    (hLowerFail :
      Probability.avg (fun W => Probability.avg (fun S : Face W =>
        if LowerExplained W S then (0 : ℝ) else 1)) ≤ μ) :
    1 - highConsistencyLiftError diag ε μ ≤
      Probability.avg (fun W => if Explained W then (1 : ℝ) else 0) := by
  let Good : ∀ W, Face W → Prop := fun W S => IncidenceGood W S ∧ LowerExplained W S
  have hGoodFail :
      Probability.avg (fun W => Probability.avg (fun S : Face W =>
        if Good W S then (0 : ℝ) else 1)) ≤ ε + μ := by
    have hpointwise :
        ∀ W S,
          (if Good W S then (0 : ℝ) else 1) ≤
            (if IncidenceGood W S then (0 : ℝ) else 1) +
              (if LowerExplained W S then (0 : ℝ) else 1) := by
      intro W S
      by_cases hI : IncidenceGood W S <;>
        by_cases hL : LowerExplained W S <;>
          simp [Good, hI, hL]
    have hle :
        Probability.avg (fun W => Probability.avg (fun S : Face W =>
          if Good W S then (0 : ℝ) else 1)) ≤
            Probability.avg (fun W => Probability.avg (fun S : Face W =>
              (if IncidenceGood W S then (0 : ℝ) else 1) +
                (if LowerExplained W S then (0 : ℝ) else 1))) := by
      apply finiteAvg_le_of_forall_le
      intro W
      apply finiteAvg_le_of_forall_le
      intro S
      exact hpointwise W S
    have hsum :
        Probability.avg (fun W => Probability.avg (fun S : Face W =>
          (if IncidenceGood W S then (0 : ℝ) else 1) +
            (if LowerExplained W S then (0 : ℝ) else 1))) =
          Probability.avg (fun W => Probability.avg (fun S : Face W =>
            if IncidenceGood W S then (0 : ℝ) else 1)) +
            Probability.avg (fun W => Probability.avg (fun S : Face W =>
              if LowerExplained W S then (0 : ℝ) else 1)) := by
      exact nestedAvg_add
        (fun W S => if IncidenceGood W S then (0 : ℝ) else 1)
        (fun W S => if LowerExplained W S then (0 : ℝ) else 1)
    nlinarith
  have h :=
    liftExplainedMass_ge_one_sub_of_faceFailureMass
      Explained Good hdiag_lt_one hdiag
      (fun W S T hST hS hT => hpoint W S T hST hS.1 hS.2 hT.1 hT.2)
      hGoodFail
  simpa [highConsistencyLiftError] using h

end Lift

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
