import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.UniformF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairFailureF2

/-!
# Diagonal/off-diagonal face-pair decomposition

This file isolates the first half of the `hdecomp` counting step: an independent pair of faces
is covered by the diagonal event plus the raw off-diagonal event.  In the binary hyperplane case,
the diagonal term is the paper scalar `grassmannDiagonalMass 2 k`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section Generic

/-- Independent face-pair consistency is bounded by diagonal mass plus raw off-diagonal mass. -/
theorem facePairMass_le_diagonal_add_offDiagonalRaw
    {Patch : Type*} [Fintype Patch]
    {Face : Patch → Type*}
    [∀ W, Fintype (Face W)]
    [∀ W, DecidableEq (Face W)]
    (Consistent : ∀ W, Face W → Face W → Prop)
    [∀ W S T, Decidable (Consistent W S T)] :
    Probability.avg (fun W : Patch =>
      Probability.avg (fun S : Face W =>
        Probability.avg (fun T : Face W =>
          if Consistent W S T then (1 : ℝ) else 0))) ≤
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
        ≤
      Probability.avg (fun W : Patch =>
        Probability.avg (fun S : Face W =>
          Probability.avg (fun T : Face W =>
            (if S = T then (1 : ℝ) else 0) +
              if S ≠ T ∧ Consistent W S T then (1 : ℝ) else 0))) := by
        apply finiteAvg_le_of_forall_le
        intro W
        apply finiteAvg_le_of_forall_le
        intro S
        apply finiteAvg_le_of_forall_le
        intro T
        by_cases hST : S = T
        · subst T
          by_cases hC : Consistent W S S <;> simp [hC]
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

end Generic

section GenericNormalization

/--
For one finite face fiber, the raw independent off-diagonal indicator is the conditional ordered
distinct-pair mass multiplied by the off-diagonal sampling probability.
-/
theorem offDiagonalRawMass_eq_orderedDistinctPair_cardRatio_mul
    {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (hcard : 1 < Fintype.card α)
    (C : α → α → Prop) [∀ S T, Decidable (C S T)] :
    Probability.avg (fun S : α =>
      Probability.avg (fun T : α => if S ≠ T ∧ C S T then (1 : ℝ) else 0)) =
      ((Fintype.card (OrderedDistinctPair α) : ℝ) / (Fintype.card α : ℝ) ^ 2) *
        Probability.avg (fun p : OrderedDistinctPair α =>
          if C p.1.1 p.1.2 then (1 : ℝ) else 0) := by
  classical
  have : Nonempty (OrderedDistinctPair α) := by
    rcases Fintype.exists_pair_of_one_lt_card hcard with ⟨S, T, hST⟩
    exact ⟨⟨(S, T), hST⟩⟩
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  have hpair_ne : (Fintype.card (OrderedDistinctPair α) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := OrderedDistinctPair α))
  have hsum :
      (∑ S : α, ∑ T : α, if S ≠ T ∧ C S T then (1 : ℝ) else 0) =
        ∑ p : OrderedDistinctPair α, if C p.1.1 p.1.2 then (1 : ℝ) else 0 := by
    calc
      (∑ S : α, ∑ T : α, if S ≠ T ∧ C S T then (1 : ℝ) else 0)
          =
        ∑ p : α × α, if p.1 ≠ p.2 ∧ C p.1 p.2 then (1 : ℝ) else 0 := by
          rw [Fintype.sum_prod_type]
      _ =
        ∑ p : α × α,
          if p.1 ≠ p.2 then (if C p.1 p.2 then (1 : ℝ) else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro p _hp
          by_cases hne : p.1 ≠ p.2 <;> by_cases hC : C p.1 p.2 <;> simp [hne, hC]
      _ =
        ∑ p : OrderedDistinctPair α, if C p.1.1 p.1.2 then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter]
          rw [← Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
            (f := fun p : α × α => if C p.1 p.2 then (1 : ℝ) else 0)
            (p := fun p : α × α => p.1 ≠ p.2)]
          simp [OrderedDistinctPair]
  have hsum_div :
      (∑ S : α, (∑ T : α, if S ≠ T ∧ C S T then (1 : ℝ) else 0) /
          (Fintype.card α : ℝ)) =
        (∑ S : α, ∑ T : α, if S ≠ T ∧ C S T then (1 : ℝ) else 0) /
          (Fintype.card α : ℝ) := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
  unfold Probability.avg
  rw [hsum_div, hsum]
  field_simp [hα_ne, hpair_ne]

end GenericNormalization

section ConcreteF2

variable {V : Type*} [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_offDiagDecomposition : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_offDiagDecomposition : NeZero 2 :=
  ⟨by decide⟩

/-- The binary off-diagonal sampling probability is exactly `1 - diagonalMass`. -/
lemma binaryOffDiagonalPairRatio_eq_one_sub_grassmannDiagonalMass
    {k : ℕ} (hk : 2 ≤ k) :
    (((2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1) : ℕ) : ℝ) /
        (((2 ^ k - 1 : ℕ) : ℝ) ^ 2) =
      1 - grassmannDiagonalMass 2 k := by
  classical
  let n : ℕ := 2 ^ k - 1
  have hn_gt : 1 < n := by
    simpa [n] using two_pow_sub_one_gt_one hk
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hn_pos
  have hn_le_mul : n ≤ n * n := by
    nth_rewrite 1 [← Nat.mul_one n]
    exact Nat.mul_le_mul_left n (by omega)
  have hnum :
      (((n * n - n : ℕ) : ℝ)) = (n : ℝ) ^ 2 - (n : ℝ) := by
    rw [Nat.cast_sub hn_le_mul, Nat.cast_mul]
    ring
  have hpow_one_le : 1 ≤ 2 ^ k :=
    Nat.succ_le_of_lt (Nat.pow_pos (by norm_num : 0 < 2))
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ k - 1 := by
    dsimp [n]
    rw [Nat.cast_sub hpow_one_le]
    norm_num
  have hdiag : grassmannDiagonalMass 2 k = 1 / (n : ℝ) := by
    unfold grassmannDiagonalMass
    rw [hn_cast]
    norm_num
  calc
    (((2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1) : ℕ) : ℝ) /
          (((2 ^ k - 1 : ℕ) : ℝ) ^ 2)
        = ((n : ℝ) ^ 2 - (n : ℝ)) / ((n : ℝ) ^ 2) := by
          simp [n, hnum]
    _ = 1 - 1 / (n : ℝ) := by
          field_simp [hn_ne]
    _ = 1 - grassmannDiagonalMass 2 k := by
          rw [hdiag]

/--
Binary hyperplane-face consistency mass is bounded by the exact diagonal scalar plus the raw
off-diagonal consistency mass.
-/
theorem grassmann_faceConsistencyMass_le_diagonalMass_add_offDiagonalRaw_F2
    {k : ℕ} (hk : 1 ≤ k)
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
          else 0))) ≤
      grassmannDiagonalMass 2 k +
        Probability.avg (fun W : GrassmannSubspace F2 V k =>
          Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
            Probability.avg (fun T : GrassmannFaceUnder F2 V (r := k - 1) W =>
              if S ≠ T ∧
                  grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T then
                (1 : ℝ)
              else 0))) := by
  classical
  have hgeneric :=
    facePairMass_le_diagonal_add_offDiagonalRaw
      (Patch := GrassmannSubspace F2 V k)
      (Face := fun W : GrassmannSubspace F2 V k =>
        GrassmannFaceUnder F2 V (r := k - 1) W)
      (fun W S T => grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T)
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
          exact grassmann_diagonal_mass_F2 V hk W
      _ = 1 / ((2 : ℝ) ^ k - 1) := avg_const _
      _ = grassmannDiagonalMass 2 k := by
          norm_num [grassmannDiagonalMass]
  rw [hdiag] at hgeneric
  exact hgeneric

/-- The explicit off-diagonal sampler average is the patch average of ordered distinct pairs. -/
theorem grassmann_offDiagSampler_faceConsistency_eq_avg_orderedDistinctPair_F2
    {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [∀ W S T,
      Decidable (grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T)] :
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
      if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
          s.patch s.faces.left s.faces.right then
        (1 : ℝ)
      else 0) =
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun p :
            OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
          if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
              W p.1.1 p.1.2 then
            (1 : ℝ)
          else 0)) := by
  classical
  let n : ℕ := 2 ^ k - 1
  let pairN : ℕ := n * n - n
  have hface_card :
      ∀ W : GrassmannSubspace F2 V k,
        Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) = n := by
    intro W
    exact grassmann_hyperplane_count_F2 V (le_trans (by norm_num : 1 ≤ 2) hk) W
  have hoffdiag_card :
      ∀ W : GrassmannSubspace F2 V k,
        Fintype.card (OffDiagFaces (𝔽 := F2) (V := V) k W) = pairN := by
    intro W
    have hpair :
        Fintype.card
            (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W)) =
          pairN := by
      rw [orderedDistinctPair_card_eq, hface_card W]
    calc
      Fintype.card (OffDiagFaces (𝔽 := F2) (V := V) k W)
          =
        Fintype.card
          (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W)) := by
            exact Fintype.card_congr
              (offDiagFacesEquivOrderedDistinctPair (𝔽 := F2) (V := V) W)
      _ = pairN := hpair
  have :
      ∀ W : GrassmannSubspace F2 V k,
        Nonempty (OffDiagFaces (𝔽 := F2) (V := V) k W) := by
    intro W
    exact offDiagFaces_nonempty_F2 (V := V) hk W
  calc
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
            s.patch s.faces.left s.faces.right then
          (1 : ℝ)
        else 0)
        =
      Probability.avg
        (fun s : Sigma (fun W : GrassmannSubspace F2 V k =>
          OffDiagFaces (𝔽 := F2) (V := V) k W) =>
            if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                s.1 s.2.left s.2.right then
              (1 : ℝ)
            else 0) := by
        rw [← avg_comp_equiv
          (GrassmannOffDiagSampler.equivSigma (𝔽 := F2) (V := V) k)
          (fun s : Sigma (fun W : GrassmannSubspace F2 V k =>
            OffDiagFaces (𝔽 := F2) (V := V) k W) =>
              if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                  s.1 s.2.left s.2.right then
                (1 : ℝ)
              else 0)]
        rfl
    _ =
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun faces : OffDiagFaces (𝔽 := F2) (V := V) k W =>
          if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
              W faces.left faces.right then
            (1 : ℝ)
          else 0)) := by
        exact avg_sigma_of_fiber_card_const
          (α := GrassmannSubspace F2 V k)
          (β := fun W : GrassmannSubspace F2 V k =>
            OffDiagFaces (𝔽 := F2) (V := V) k W)
          pairN hoffdiag_card
          (fun s : Sigma (fun W : GrassmannSubspace F2 V k =>
            OffDiagFaces (𝔽 := F2) (V := V) k W) =>
              if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                  s.1 s.2.left s.2.right then
                (1 : ℝ)
              else 0)
    _ =
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun p :
            OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
          if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
              W p.1.1 p.1.2 then
            (1 : ℝ)
          else 0)) := by
        apply Probability.avg_eq_of_const
        intro W
        rw [← avg_comp_equiv
          (offDiagFacesEquivOrderedDistinctPair (𝔽 := F2) (V := V) W)
          (fun p :
              OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
            if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                W p.1.1 p.1.2 then
              (1 : ℝ)
            else 0)]
        rfl

/-- Raw independent off-diagonal mass, normalized to ordered distinct pairs but before sampling. -/
theorem grassmann_offDiagonalRaw_eq_binaryPairRatio_mul_orderedDistinctPairAvg_F2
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
          if S ≠ T ∧
              grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T then
            (1 : ℝ)
          else 0))) =
      ((((2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1) : ℕ) : ℝ) /
          (((2 ^ k - 1 : ℕ) : ℝ) ^ 2)) *
        Probability.avg (fun W : GrassmannSubspace F2 V k =>
          Probability.avg (fun p :
              OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
            if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                W p.1.1 p.1.2 then
              (1 : ℝ)
            else 0)) := by
  classical
  let n : ℕ := 2 ^ k - 1
  let pairN : ℕ := n * n - n
  let ratio : ℝ := (pairN : ℝ) / ((n : ℝ) ^ 2)
  have hface_card :
      ∀ W : GrassmannSubspace F2 V k,
        Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) = n := by
    intro W
    exact grassmann_hyperplane_count_F2 V (le_trans (by norm_num : 1 ≤ 2) hk) W
  have hface_gt :
      ∀ W : GrassmannSubspace F2 V k,
        1 < Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) := by
    intro W
    rw [hface_card W]
    simpa [n] using two_pow_sub_one_gt_one hk
  have hraw_ratio :
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
          Probability.avg (fun T : GrassmannFaceUnder F2 V (r := k - 1) W =>
            if S ≠ T ∧
                grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T then
              (1 : ℝ)
            else 0))) =
        ratio *
          Probability.avg (fun W : GrassmannSubspace F2 V k =>
            Probability.avg (fun p :
                OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
              if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                  W p.1.1 p.1.2 then
                (1 : ℝ)
              else 0)) := by
    calc
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
          Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
            Probability.avg (fun T : GrassmannFaceUnder F2 V (r := k - 1) W =>
              if S ≠ T ∧
                  grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T then
                (1 : ℝ)
              else 0)))
          =
        Probability.avg (fun W : GrassmannSubspace F2 V k =>
          ratio *
            Probability.avg (fun p :
                OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
              if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                  W p.1.1 p.1.2 then
                (1 : ℝ)
              else 0)) := by
          apply Probability.avg_eq_of_const
          intro W
          have : Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W) := by
            rcases Fintype.exists_pair_of_one_lt_card (hface_gt W) with ⟨S, _T, _hST⟩
            exact ⟨S⟩
          have hpair_factor :
              ((Fintype.card
                    (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W)) :
                  ℝ) /
                  (Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) : ℝ) ^ 2) =
                ratio := by
            have hpair :
                Fintype.card
                    (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W)) =
                  pairN := by
              rw [orderedDistinctPair_card_eq, hface_card W]
            rw [hpair, hface_card W]
          calc
            Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
                Probability.avg (fun T : GrassmannFaceUnder F2 V (r := k - 1) W =>
                  if S ≠ T ∧
                      grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                          W S T then
                    (1 : ℝ)
                  else 0))
                =
              ((Fintype.card
                    (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W)) :
                  ℝ) /
                  (Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) : ℝ) ^ 2) *
                Probability.avg (fun p :
                    OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
                  if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                      W p.1.1 p.1.2 then
                    (1 : ℝ)
                  else 0) := by
                    exact offDiagonalRawMass_eq_orderedDistinctPair_cardRatio_mul
                      (α := GrassmannFaceUnder F2 V (r := k - 1) W)
                      (hface_gt W)
                      (fun S T =>
                        grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T)
            _ =
              ratio *
                Probability.avg (fun p :
                    OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
                  if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                      W p.1.1 p.1.2 then
                    (1 : ℝ)
                  else 0) := by
                    rw [hpair_factor]
      _ =
        ratio *
          Probability.avg (fun W : GrassmannSubspace F2 V k =>
            Probability.avg (fun p :
                OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
              if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                  W p.1.1 p.1.2 then
                (1 : ℝ)
              else 0)) := by
          rw [finiteAvg_const_mul]
  simpa [ratio, pairN, n] using hraw_ratio

/--
The raw off-diagonal part of the independent binary hyperplane-pair mass is exactly the
off-diagonal sampler mass multiplied by the probability of drawing distinct faces.
-/
theorem grassmann_offDiagonalRaw_eq_one_sub_diagonalMass_mul_offDiagSampler_F2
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
          if S ≠ T ∧
              grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T then
            (1 : ℝ)
          else 0))) =
      (1 - grassmannDiagonalMass 2 k) *
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
              s.patch s.faces.left s.faces.right then
            (1 : ℝ)
          else 0) := by
  classical
  calc
    Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
          Probability.avg (fun T : GrassmannFaceUnder F2 V (r := k - 1) W =>
            if S ≠ T ∧
                grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T then
              (1 : ℝ)
            else 0)))
        =
      ((((2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1) : ℕ) : ℝ) /
          (((2 ^ k - 1 : ℕ) : ℝ) ^ 2)) *
        Probability.avg (fun W : GrassmannSubspace F2 V k =>
          Probability.avg (fun p :
              OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
            if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                W p.1.1 p.1.2 then
              (1 : ℝ)
            else 0)) :=
        grassmann_offDiagonalRaw_eq_binaryPairRatio_mul_orderedDistinctPairAvg_F2
          (V := V) (k := k) hk g
    _ =
      ((((2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1) : ℕ) : ℝ) /
          (((2 ^ k - 1 : ℕ) : ℝ) ^ 2)) *
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
              s.patch s.faces.left s.faces.right then
            (1 : ℝ)
          else 0) := by
        rw [grassmann_offDiagSampler_faceConsistency_eq_avg_orderedDistinctPair_F2
          (V := V) (k := k) hk g]
    _ =
      (1 - grassmannDiagonalMass 2 k) *
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
              s.patch s.faces.left s.faces.right then
            (1 : ℝ)
          else 0) := by
        rw [binaryOffDiagonalPairRatio_eq_one_sub_grassmannDiagonalMass (k := k) hk]

/--
The full binary hyperplane `hdecomp` counting statement with the raw off-diagonal term normalized
to the explicit conditional off-diagonal sampler.
-/
theorem grassmann_faceConsistencyMass_le_diagonalMass_add_offDiagSampler_F2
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
          else 0))) ≤
      grassmannDiagonalMass 2 k +
        (1 - grassmannDiagonalMass 2 k) *
          Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
            if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                s.patch s.faces.left s.faces.right then
              (1 : ℝ)
            else 0) := by
  classical
  have hdecomp :=
    grassmann_faceConsistencyMass_le_diagonalMass_add_offDiagonalRaw_F2
      (V := V) (k := k) (le_trans (by norm_num : 1 ≤ 2) hk) g
  have hnorm :=
    grassmann_offDiagonalRaw_eq_one_sub_diagonalMass_mul_offDiagSampler_F2
      (V := V) (k := k) hk g
  rw [hnorm] at hdecomp
  exact hdecomp

end ConcreteF2

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
