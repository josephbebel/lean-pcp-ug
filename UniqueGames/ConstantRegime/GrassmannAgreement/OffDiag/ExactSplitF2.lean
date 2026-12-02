import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.DecompositionF2

/-!
# Exact diagonal/off-diagonal split

The existing off-diagonal decomposition gives the inequality needed for high-consistency
descent.  This file records the sharper finite identity available when the diagonal pairs always
accept.  In the binary hyperplane case this is the precise sampler relation

`independent mass = diagonal mass + off-diagonal probability * conditional off-diagonal mass`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section Generic

/--
If the diagonal always accepts, an independent pair test is exactly the sum of its diagonal
mass and its raw off-diagonal accepting mass.
-/
theorem facePairMass_eq_diagonal_add_offDiagonalRaw_of_diag
    {Patch : Type*} [Fintype Patch]
    {Face : Patch → Type*}
    [∀ W, Fintype (Face W)]
    [∀ W, DecidableEq (Face W)]
    (Consistent : ∀ W, Face W → Face W → Prop)
    [∀ W S T, Decidable (Consistent W S T)]
    (hdiag : ∀ W S, Consistent W S S) :
    Probability.avg (fun W : Patch =>
      Probability.avg (fun S : Face W =>
        Probability.avg (fun T : Face W =>
          if Consistent W S T then (1 : ℝ) else 0))) =
      Probability.avg (fun W : Patch =>
        Probability.avg (fun S : Face W =>
          Probability.avg (fun T : Face W =>
            if S = T then (1 : ℝ) else 0))) +
        Probability.avg (fun W : Patch =>
          Probability.avg (fun S : Face W =>
            Probability.avg (fun T : Face W =>
              if S ≠ T ∧ Consistent W S T then (1 : ℝ) else 0))) := by
  classical
  calc
    Probability.avg (fun W : Patch =>
      Probability.avg (fun S : Face W =>
        Probability.avg (fun T : Face W =>
          if Consistent W S T then (1 : ℝ) else 0)))
        =
      Probability.avg (fun W : Patch =>
        Probability.avg (fun S : Face W =>
          Probability.avg (fun T : Face W =>
            (if S = T then (1 : ℝ) else 0) +
              if S ≠ T ∧ Consistent W S T then (1 : ℝ) else 0))) := by
        apply Probability.avg_eq_of_const
        intro W
        apply Probability.avg_eq_of_const
        intro S
        apply Probability.avg_eq_of_const
        intro T
        by_cases hST : S = T
        · subst T
          simp [hdiag W S]
        · by_cases hC : Consistent W S T <;> simp [hST, hC]
    _ =
      Probability.avg (fun W : Patch =>
        Probability.avg (fun S : Face W =>
          Probability.avg (fun T : Face W =>
            if S = T then (1 : ℝ) else 0)) +
          Probability.avg (fun S : Face W =>
            Probability.avg (fun T : Face W =>
              if S ≠ T ∧ Consistent W S T then (1 : ℝ) else 0))) := by
        apply Probability.avg_eq_of_const
        intro W
        calc
          Probability.avg (fun S : Face W =>
              Probability.avg (fun T : Face W =>
                (if S = T then (1 : ℝ) else 0) +
                  if S ≠ T ∧ Consistent W S T then (1 : ℝ) else 0))
              =
            Probability.avg (fun S : Face W =>
              Probability.avg (fun T : Face W => if S = T then (1 : ℝ) else 0) +
                Probability.avg (fun T : Face W =>
                  if S ≠ T ∧ Consistent W S T then (1 : ℝ) else 0)) := by
              apply Probability.avg_eq_of_const
              intro S
              rw [finiteAvg_add]
          _ =
            Probability.avg (fun S : Face W =>
              Probability.avg (fun T : Face W => if S = T then (1 : ℝ) else 0)) +
              Probability.avg (fun S : Face W =>
                Probability.avg (fun T : Face W =>
                  if S ≠ T ∧ Consistent W S T then (1 : ℝ) else 0)) := by
              rw [finiteAvg_add]
    _ =
      Probability.avg (fun W : Patch =>
        Probability.avg (fun S : Face W =>
          Probability.avg (fun T : Face W =>
            if S = T then (1 : ℝ) else 0))) +
        Probability.avg (fun W : Patch =>
          Probability.avg (fun S : Face W =>
            Probability.avg (fun T : Face W =>
              if S ≠ T ∧ Consistent W S T then (1 : ℝ) else 0))) := by
        rw [finiteAvg_add]

/--
For one finite fiber, a diagonal-accepting independent pair test is exactly a convex
combination of the diagonal contribution and the conditional ordered-distinct-pair test.
-/
theorem allPairsIndicatorAvg_eq_inv_card_add_offDiag
    {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (hcard : 1 < Fintype.card α)
    (C : α → α → Prop) [∀ a b, Decidable (C a b)]
    (hdiag : ∀ a, C a a) :
    Probability.avg (fun a : α =>
      Probability.avg (fun b : α => if C a b then (1 : ℝ) else 0)) =
        1 / (Fintype.card α : ℝ) +
          (1 - 1 / (Fintype.card α : ℝ)) *
            Probability.avg (fun p : OrderedDistinctPair α =>
              if C p.1.1 p.1.2 then (1 : ℝ) else 0) := by
  classical
  have : Nonempty (OrderedDistinctPair α) := by
    rcases Fintype.exists_pair_of_one_lt_card hcard with ⟨a, b, hab⟩
    exact ⟨⟨(a, b), hab⟩⟩
  let m : ℝ := Probability.avg (fun p : OrderedDistinctPair α =>
    if C p.1.1 p.1.2 then (1 : ℝ) else 0)
  have hall_decomp :
      Probability.avg (fun a : α =>
        Probability.avg (fun b : α => if C a b then (1 : ℝ) else 0)) =
          Probability.avg (fun a : α =>
            Probability.avg (fun b : α => if a = b then (1 : ℝ) else 0)) +
            Probability.avg (fun a : α =>
              Probability.avg (fun b : α => if a ≠ b ∧ C a b then (1 : ℝ) else 0)) := by
    calc
      Probability.avg (fun a : α =>
          Probability.avg (fun b : α => if C a b then (1 : ℝ) else 0))
          =
        Probability.avg (fun a : α =>
          Probability.avg (fun b : α =>
            (if a = b then (1 : ℝ) else 0) +
              (if a ≠ b ∧ C a b then (1 : ℝ) else 0))) := by
          apply Probability.avg_eq_of_const
          intro a
          apply Probability.avg_eq_of_const
          intro b
          by_cases hab : a = b
          · subst b
            simp [hdiag]
          · by_cases hC : C a b <;> simp [hab, hC]
      _ =
        Probability.avg (fun a : α =>
          Probability.avg (fun b : α => if a = b then (1 : ℝ) else 0) +
            Probability.avg (fun b : α => if a ≠ b ∧ C a b then (1 : ℝ) else 0)) := by
          apply Probability.avg_eq_of_const
          intro a
          rw [finiteAvg_add]
      _ =
        Probability.avg (fun a : α =>
          Probability.avg (fun b : α => if a = b then (1 : ℝ) else 0)) +
          Probability.avg (fun a : α =>
            Probability.avg (fun b : α => if a ≠ b ∧ C a b then (1 : ℝ) else 0)) := by
          rw [finiteAvg_add]
  have hdiag_avg :
      Probability.avg (fun a : α =>
        Probability.avg (fun b : α => if a = b then (1 : ℝ) else 0)) =
          1 / (Fintype.card α : ℝ) :=
    avg_diagonal_indicator_eq_inv_card α
  have hoff := offDiagonalRawMass_eq_orderedDistinctPair_cardRatio_mul (α := α) hcard C
  have hratio :
      ((Fintype.card (OrderedDistinctPair α) : ℝ) / (Fintype.card α : ℝ) ^ 2) =
        1 - 1 / (Fintype.card α : ℝ) := by
    rw [orderedDistinctPair_card_eq]
    have hn_pos_nat : 0 < Fintype.card α := Fintype.card_pos
    have hle : Fintype.card α ≤ Fintype.card α * Fintype.card α := by
      nlinarith
    rw [Nat.cast_sub hle, Nat.cast_mul]
    have hn_ne : (Fintype.card α : ℝ) ≠ 0 := by
      positivity
    field_simp [hn_ne]
  calc
    Probability.avg (fun a : α =>
        Probability.avg (fun b : α => if C a b then (1 : ℝ) else 0))
        =
      Probability.avg (fun a : α =>
        Probability.avg (fun b : α => if a = b then (1 : ℝ) else 0)) +
        Probability.avg (fun a : α =>
          Probability.avg (fun b : α => if a ≠ b ∧ C a b then (1 : ℝ) else 0)) :=
        hall_decomp
    _ =
      1 / (Fintype.card α : ℝ) +
        ((Fintype.card (OrderedDistinctPair α) : ℝ) / (Fintype.card α : ℝ) ^ 2) *
          Probability.avg (fun p : OrderedDistinctPair α =>
            if C p.1.1 p.1.2 then (1 : ℝ) else 0) := by
        rw [hdiag_avg, hoff]
    _ =
      1 / (Fintype.card α : ℝ) +
        (1 - 1 / (Fintype.card α : ℝ)) *
          Probability.avg (fun p : OrderedDistinctPair α =>
            if C p.1.1 p.1.2 then (1 : ℝ) else 0) := by
        rw [hratio]

/--
Rearranged form of `allPairsIndicatorAvg_eq_inv_card_add_offDiag`: a lower bound on the
diagonal-inclusive pair test gives the corresponding lower bound on the conditional
ordered-distinct-pair test.
-/
theorem orderedDistinctPairIndicatorAvg_ge_of_allPairsIndicatorAvg_ge
    {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (hcard : 1 < Fintype.card α)
    (C : α → α → Prop) [∀ a b, Decidable (C a b)]
    (hdiag : ∀ a, C a a)
    {θ : ℝ}
    (hθ :
      θ ≤ Probability.avg (fun a : α =>
        Probability.avg (fun b : α => if C a b then (1 : ℝ) else 0))) :
    (θ - 1 / (Fintype.card α : ℝ)) /
        (1 - 1 / (Fintype.card α : ℝ)) ≤
      Probability.avg (fun p : OrderedDistinctPair α =>
        if C p.1.1 p.1.2 then (1 : ℝ) else 0) := by
  classical
  have hsplit := allPairsIndicatorAvg_eq_inv_card_add_offDiag hcard C hdiag
  let m : ℝ := Probability.avg (fun p : OrderedDistinctPair α =>
    if C p.1.1 p.1.2 then (1 : ℝ) else 0)
  have hden_pos : 0 < 1 - 1 / (Fintype.card α : ℝ) := by
    have hcard_real : (1 : ℝ) < Fintype.card α := by
      exact_mod_cast hcard
    have hcard_pos : (0 : ℝ) < Fintype.card α := by positivity
    have hinv_lt : 1 / (Fintype.card α : ℝ) < 1 := by
      rw [div_lt_iff₀ hcard_pos]
      linarith
    exact sub_pos.mpr hinv_lt
  have hmain :
      θ - 1 / (Fintype.card α : ℝ) ≤
        (1 - 1 / (Fintype.card α : ℝ)) * m := by
    dsimp [m]
    rw [hsplit] at hθ
    linarith
  change (θ - 1 / (Fintype.card α : ℝ)) /
      (1 - 1 / (Fintype.card α : ℝ)) ≤ m
  rw [div_le_iff₀ hden_pos]
  rw [mul_comm]
  exact hmain

end Generic

section ConcreteF2

variable {V : Type*} [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_offDiagExactSplit : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_offDiagExactSplit : NeZero 2 :=
  ⟨by decide⟩

/-- A Grassmann face functional is consistent with itself. -/
theorem grassmannFaceConsistent_refl
    {r k : ℕ}
    (g : ∀ S : GrassmannSubspace F2 V r, GrassmannFunctional F2 V S)
    (W : GrassmannSubspace F2 V k)
    (S : GrassmannFaceUnder F2 V (r := r) W) :
    grassmannFaceConsistent F2 V (r := r) (k := k) g W S S := by
  intro x hxS hxT
  congr

/--
For binary hyperplanes, face-consistency over independent face pairs is exactly the diagonal
mass plus the conditional off-diagonal sampler mass weighted by the probability of drawing two
distinct faces.
-/
theorem grassmann_faceConsistencyMass_eq_diagonalMass_add_offDiagSampler_F2
    {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [∀ W S T,
      Decidable (grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T)] :
    Probability.avg (fun W : GrassmannSubspace F2 V k =>
      Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
        Probability.avg (fun T : GrassmannFaceUnder F2 V (r := k - 1) W =>
          if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T then
            (1 : ℝ)
          else 0))) =
      grassmannDiagonalMass 2 k +
        (1 - grassmannDiagonalMass 2 k) *
          Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
            if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                s.patch s.faces.left s.faces.right then
              (1 : ℝ)
            else 0) := by
  classical
  have hsplit :=
    facePairMass_eq_diagonal_add_offDiagonalRaw_of_diag
      (Patch := GrassmannSubspace F2 V k)
      (Face := fun W : GrassmannSubspace F2 V k =>
        GrassmannFaceUnder F2 V (r := k - 1) W)
      (fun W S T => grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T)
      (fun W S => grassmannFaceConsistent_refl (V := V) (r := k - 1) (k := k) g W S)
  have hdiag :
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
          Probability.avg (fun T : GrassmannFaceUnder F2 V (r := k - 1) W =>
            if S = T then (1 : ℝ) else 0))) =
        grassmannDiagonalMass 2 k := by
    calc
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
          Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
            Probability.avg (fun T : GrassmannFaceUnder F2 V (r := k - 1) W =>
              if S = T then (1 : ℝ) else 0)))
          =
        Probability.avg (fun _W : GrassmannSubspace F2 V k =>
          1 / ((2 : ℝ) ^ k - 1)) := by
          apply Probability.avg_eq_of_const
          intro W
          exact grassmann_diagonal_mass_F2 V (le_trans (by norm_num : 1 ≤ 2) hk) W
      _ = 1 / ((2 : ℝ) ^ k - 1) := avg_const _
      _ = grassmannDiagonalMass 2 k := by
          norm_num [grassmannDiagonalMass]
  have hraw :=
    grassmann_offDiagonalRaw_eq_one_sub_diagonalMass_mul_offDiagSampler_F2
      (V := V) (k := k) hk g
  rw [hdiag, hraw] at hsplit
  exact hsplit

end ConcreteF2

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
