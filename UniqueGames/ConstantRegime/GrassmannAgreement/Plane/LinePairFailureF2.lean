import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.LiftF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairF2

/-!
# Plane-line-pair incidence failure transfer

This file proves the first concrete sampler-transfer estimates for the planar endpoint:
sampling the first or second line from a uniform ordered pair of distinct lines in a binary plane
has the same incidence marginal as sampling a uniform line under a uniform plane.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section OrderedPairMarginals

theorem avg_sigma_of_fiber_card_const
    {α : Type*} {β : α → Type*}
    [Fintype α] [Nonempty α] [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)]
    (n : ℕ) (hcard : ∀ a, Fintype.card (β a) = n)
    (F : Sigma β → ℝ) :
    Probability.avg F = Probability.avg (fun a : α => Probability.avg (fun b : β a => F ⟨a, b⟩)) := by
  classical
  have hn_pos_nat : 0 < n := by
    rcases (inferInstance : Nonempty α) with ⟨a⟩
    rw [← hcard a]
    exact Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hn_pos_nat
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  have hcard_sigma :
      Fintype.card (Sigma β) = Fintype.card α * n := by
    rw [Fintype.card_sigma]
    calc
      (∑ a : α, Fintype.card (β a)) = ∑ _a : α, n := by
        apply Finset.sum_congr rfl
        intro a _ha
        exact hcard a
      _ = Fintype.card α * n := by
        simp
  have hinner :
      (∑ a : α, (∑ b : β a, F ⟨a, b⟩) / (Fintype.card (β a) : ℝ)) =
        ∑ a : α, (∑ b : β a, F ⟨a, b⟩) / (n : ℝ) := by
    apply Finset.sum_congr rfl
    intro a _ha
    rw [hcard a]
  unfold Probability.avg
  rw [Fintype.sum_sigma, hcard_sigma, Nat.cast_mul, hinner]
  field_simp [hn_ne, hα_ne]
  have hsum_div :
      (∑ x : α, (∑ b : β x, F ⟨x, b⟩) / (n : ℝ)) =
        (∑ x : α, ∑ b : β x, F ⟨x, b⟩) / (n : ℝ) := by
    calc
      (∑ x : α, (∑ b : β x, F ⟨x, b⟩) / (n : ℝ)) =
          ∑ x : α, (∑ b : β x, F ⟨x, b⟩) * (n : ℝ)⁻¹ := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [div_eq_mul_inv]
      _ = (∑ x : α, ∑ b : β x, F ⟨x, b⟩) * (n : ℝ)⁻¹ := by
            rw [Finset.sum_mul]
      _ = (∑ x : α, ∑ b : β x, F ⟨x, b⟩) / (n : ℝ) := by
            rw [div_eq_mul_inv]
  rw [hsum_div]
  rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hn_ne]

/-- Ordered distinct pairs are a sigma type over the first coordinate. -/
noncomputable def orderedDistinctPairEquivSigmaFst
    (α : Type*) [DecidableEq α] :
    OrderedDistinctPair α ≃ Sigma (fun a : α => {b : α // a ≠ b}) where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv p := by
    cases p
    rfl
  right_inv p := by
    cases p with
    | mk a b =>
        cases b
        rfl

/-- Ordered distinct pairs are a sigma type over the second coordinate. -/
noncomputable def orderedDistinctPairEquivSigmaSnd
    (α : Type*) [DecidableEq α] :
    OrderedDistinctPair α ≃ Sigma (fun b : α => {a : α // a ≠ b}) where
  toFun p := ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
  invFun p := ⟨(p.2.1, p.1), p.2.2⟩
  left_inv p := by
    cases p
    rfl
  right_inv p := by
    cases p with
    | mk a b =>
        cases b
        rfl

theorem subtype_ne_card_eq_pred
    (α : Type*) [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {b : α // a ≠ b} = Fintype.card α - 1 := by
  classical
  rw [Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter (fun b : α => a ≠ b)) = Finset.univ.erase a := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro h
      exact ⟨Ne.symm h, trivial⟩
    · intro h
      exact Ne.symm h.1
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

theorem subtype_ne_nonempty_of_one_lt_card
    (α : Type*) [Fintype α] [DecidableEq α]
    (hcard : 1 < Fintype.card α) (a : α) :
    Nonempty {b : α // a ≠ b} := by
  rcases Fintype.exists_ne_of_one_lt_card hcard a with ⟨b, hb⟩
  exact ⟨⟨b, hb.symm⟩⟩

/-- In a uniform ordered distinct pair, the first coordinate is uniform. -/
theorem avg_orderedDistinctPair_fst
    (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α]
    (hcard : 1 < Fintype.card α) (F : α → ℝ) :
    Probability.avg (fun p : OrderedDistinctPair α => F p.1.1) = Probability.avg F := by
  classical
  have : ∀ a : α, Nonempty {b : α // a ≠ b} :=
    fun a => subtype_ne_nonempty_of_one_lt_card α hcard a
  calc
    Probability.avg (fun p : OrderedDistinctPair α => F p.1.1)
        =
      Probability.avg (fun p : Sigma (fun a : α => {b : α // a ≠ b}) => F p.1) := by
        rw [← avg_comp_equiv (orderedDistinctPairEquivSigmaFst α)
          (fun p : Sigma (fun a : α => {b : α // a ≠ b}) => F p.1)]
        rfl
    _ = Probability.avg F := by
        exact avg_sigma_fst_of_fiber_card_const
          (Fintype.card α - 1)
          (fun a => subtype_ne_card_eq_pred α a) F

/-- In a uniform ordered distinct pair, the second coordinate is uniform. -/
theorem avg_orderedDistinctPair_snd
    (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α]
    (hcard : 1 < Fintype.card α) (F : α → ℝ) :
    Probability.avg (fun p : OrderedDistinctPair α => F p.1.2) = Probability.avg F := by
  classical
  have : ∀ a : α, Nonempty {b : α // b ≠ a} := by
    intro a
    rcases Fintype.exists_ne_of_one_lt_card hcard a with ⟨b, hb⟩
    exact ⟨⟨b, hb⟩⟩
  have hcard_fiber :
      ∀ a : α, Fintype.card {b : α // b ≠ a} = Fintype.card α - 1 := by
    intro a
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter (fun b : α => b ≠ a)) = Finset.univ.erase a := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨h, trivial⟩
      · intro h
        exact h.1
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  calc
    Probability.avg (fun p : OrderedDistinctPair α => F p.1.2)
        =
      Probability.avg (fun p : Sigma (fun a : α => {b : α // b ≠ a}) => F p.1) := by
        rw [← avg_comp_equiv (orderedDistinctPairEquivSigmaSnd α)
          (fun p : Sigma (fun a : α => {b : α // b ≠ a}) => F p.1)]
        rfl
    _ = Probability.avg F := by
        exact avg_sigma_fst_of_fiber_card_const
          (Fintype.card α - 1) hcard_fiber F

end OrderedPairMarginals

section PlaneLinePairMarginals

variable (V : Type*) [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_planeLinePairFailure : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeLinePairFailure : NeZero 2 :=
  ⟨by decide⟩

/-- The first sampled line from a binary `PlaneLinePair` has the uniform plane-line marginal. -/
theorem planeLinePair_line₁_uniform
    [Fintype (GrassmannSubspace F2 V 2)] [Nonempty (GrassmannSubspace F2 V 2)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      Nonempty (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)]
    (F : ∀ P : GrassmannSubspace F2 V 2,
      GrassmannFaceUnder F2 V (r := 1) P → ℝ) :
    Probability.avg (fun p : PlaneLinePair V => F p.plane p.line₁) =
      Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
        Probability.avg (fun L : GrassmannFaceUnder F2 V (r := 1) P => F P L)) := by
  classical
  calc
    Probability.avg (fun p : PlaneLinePair V => F p.plane p.line₁)
        =
      Probability.avg (fun p :
          Sigma (fun P : GrassmannSubspace F2 V 2 =>
            OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) =>
          F p.1 p.2.1.1) := by
        rw [← avg_comp_equiv (PlaneLinePair.equivSigma (V := V))
          (fun p :
            Sigma (fun P : GrassmannSubspace F2 V 2 =>
              OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) =>
            F p.1 p.2.1.1)]
        rfl
    _ =
      Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
        Probability.avg (fun L : GrassmannFaceUnder F2 V (r := 1) P => F P L)) := by
        have :
            ∀ P : GrassmannSubspace F2 V 2,
              Nonempty (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) := by
          intro P
          exact Fintype.card_pos_iff.mp (by
            rw [planeLinePair_fiber_card_eq_six V P]
            norm_num)
        calc
          Probability.avg (fun p :
              Sigma (fun P : GrassmannSubspace F2 V 2 =>
                OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) =>
              F p.1 p.2.1.1)
              =
            Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
              Probability.avg (fun q : OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P) =>
                F P q.1.1)) := by
              exact avg_sigma_of_fiber_card_const
                (α := GrassmannSubspace F2 V 2)
                (β := fun P : GrassmannSubspace F2 V 2 =>
                  OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P))
                6
                (fun P => planeLinePair_fiber_card_eq_six V P)
                (fun p => F p.1 p.2.1.1)
          _ =
            Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
              Probability.avg (fun L : GrassmannFaceUnder F2 V (r := 1) P => F P L)) := by
              apply Probability.avg_eq_of_const
              intro P
              exact avg_orderedDistinctPair_fst
                (GrassmannFaceUnder F2 V (r := 1) P) (by
                  rw [show Fintype.card (GrassmannFaceUnder F2 V (r := 1) P) = 3 by
                    have h := grassmann_hyperplane_count_F2 V (by norm_num) P
                    norm_num at h
                    exact h]
                  norm_num)
                (F P)

/-- The second sampled line from a binary `PlaneLinePair` has the uniform plane-line marginal. -/
theorem planeLinePair_line₂_uniform
    [Fintype (GrassmannSubspace F2 V 2)] [Nonempty (GrassmannSubspace F2 V 2)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      Nonempty (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)]
    (F : ∀ P : GrassmannSubspace F2 V 2,
      GrassmannFaceUnder F2 V (r := 1) P → ℝ) :
    Probability.avg (fun p : PlaneLinePair V => F p.plane p.line₂) =
      Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
        Probability.avg (fun L : GrassmannFaceUnder F2 V (r := 1) P => F P L)) := by
  classical
  calc
    Probability.avg (fun p : PlaneLinePair V => F p.plane p.line₂)
        =
      Probability.avg (fun p :
          Sigma (fun P : GrassmannSubspace F2 V 2 =>
            OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) =>
          F p.1 p.2.1.2) := by
        rw [← avg_comp_equiv (PlaneLinePair.equivSigma (V := V))
          (fun p :
            Sigma (fun P : GrassmannSubspace F2 V 2 =>
              OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) =>
            F p.1 p.2.1.2)]
        rfl
    _ =
      Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
        Probability.avg (fun L : GrassmannFaceUnder F2 V (r := 1) P => F P L)) := by
        have :
            ∀ P : GrassmannSubspace F2 V 2,
              Nonempty (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) := by
          intro P
          exact Fintype.card_pos_iff.mp (by
            rw [planeLinePair_fiber_card_eq_six V P]
            norm_num)
        calc
          Probability.avg (fun p :
              Sigma (fun P : GrassmannSubspace F2 V 2 =>
                OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) =>
              F p.1 p.2.1.2)
              =
            Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
              Probability.avg (fun q : OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P) =>
                F P q.1.2)) := by
              exact avg_sigma_of_fiber_card_const
                (α := GrassmannSubspace F2 V 2)
                (β := fun P : GrassmannSubspace F2 V 2 =>
                  OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P))
                6
                (fun P => planeLinePair_fiber_card_eq_six V P)
                (fun p => F p.1 p.2.1.2)
          _ =
            Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
              Probability.avg (fun L : GrassmannFaceUnder F2 V (r := 1) P => F P L)) := by
              apply Probability.avg_eq_of_const
              intro P
              exact avg_orderedDistinctPair_snd
                (GrassmannFaceUnder F2 V (r := 1) P) (by
                  rw [show Fintype.card (GrassmannFaceUnder F2 V (r := 1) P) = 3 by
                    have h := grassmann_hyperplane_count_F2 V (by norm_num) P
                    norm_num at h
                    exact h]
                  norm_num)
                (F P)

end PlaneLinePairMarginals

section PlaneLinePairLineMarginals

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

/-- The first line subspace from a binary `PlaneLinePair` is uniform on Grassmann lines. -/
theorem planeLinePair_line₁_subspace_uniform
    [Fintype (GrassmannSubspace F2 V 1)] [Nonempty (GrassmannSubspace F2 V 1)]
    [Fintype (GrassmannSubspace F2 V 2)] [Nonempty (GrassmannSubspace F2 V 2)]
    [∀ S : GrassmannSubspace F2 V 1,
      Fintype (GrassmannPatchOver F2 V (k := 2) S)]
    [∀ S : GrassmannSubspace F2 V 1,
      Nonempty (GrassmannPatchOver F2 V (k := 2) S)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      Nonempty (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)]
    (F : GrassmannSubspace F2 V 1 → ℝ) :
    Probability.avg (fun p : PlaneLinePair V => F p.line₁.1) = Probability.avg F := by
  classical
  let S₀ : GrassmannSubspace F2 V 1 := Classical.choice inferInstance
  let P₀ : GrassmannSubspace F2 V 2 := Classical.choice inferInstance
  rw [planeLinePair_line₁_uniform V (fun _P S => F S.1)]
  have hswap :
      Probability.avg (fun S : GrassmannSubspace F2 V 1 =>
        Probability.avg (fun _P : GrassmannPatchOver F2 V (k := 2) S => F S)) =
        Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
          Probability.avg (fun S : GrassmannFaceUnder F2 V (r := 1) P => F S.1)) :=
    grassmann_incidence_swap_of_finiteDimensional
      F2 V (by norm_num : 1 ≤ 2) S₀ P₀
      (fun S _P => F S)
  rw [← hswap]
  apply Probability.avg_eq_of_const
  intro S
  exact finiteAvg_const (F S)

/-- The second line subspace from a binary `PlaneLinePair` is uniform on Grassmann lines. -/
theorem planeLinePair_line₂_subspace_uniform
    [Fintype (GrassmannSubspace F2 V 1)] [Nonempty (GrassmannSubspace F2 V 1)]
    [Fintype (GrassmannSubspace F2 V 2)] [Nonempty (GrassmannSubspace F2 V 2)]
    [∀ S : GrassmannSubspace F2 V 1,
      Fintype (GrassmannPatchOver F2 V (k := 2) S)]
    [∀ S : GrassmannSubspace F2 V 1,
      Nonempty (GrassmannPatchOver F2 V (k := 2) S)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      Nonempty (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)]
    (F : GrassmannSubspace F2 V 1 → ℝ) :
    Probability.avg (fun p : PlaneLinePair V => F p.line₂.1) = Probability.avg F := by
  classical
  let S₀ : GrassmannSubspace F2 V 1 := Classical.choice inferInstance
  let P₀ : GrassmannSubspace F2 V 2 := Classical.choice inferInstance
  rw [planeLinePair_line₂_uniform V (fun _P S => F S.1)]
  have hswap :
      Probability.avg (fun S : GrassmannSubspace F2 V 1 =>
        Probability.avg (fun _P : GrassmannPatchOver F2 V (k := 2) S => F S)) =
        Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
          Probability.avg (fun S : GrassmannFaceUnder F2 V (r := 1) P => F S.1)) :=
    grassmann_incidence_swap_of_finiteDimensional
      F2 V (by norm_num : 1 ≤ 2) S₀ P₀
      (fun S _P => F S)
  rw [← hswap]
  apply Probability.avg_eq_of_const
  intro S
  exact finiteAvg_const (F S)

end PlaneLinePairLineMarginals

section PlaneLinePairFailure

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

/--
If plane-line incidence succeeds with probability at least `1 - ε`, then the first sampled line
in a uniform binary plane-line pair fails with probability at most `ε`.
-/
theorem planeLinePair_line₁_failure_le_of_incidenceAgreement
    [Fintype (GrassmannSubspace F2 V 1)] [Nonempty (GrassmannSubspace F2 V 1)]
    [Fintype (GrassmannSubspace F2 V 2)] [Nonempty (GrassmannSubspace F2 V 2)]
    [∀ S : GrassmannSubspace F2 V 1,
      Fintype (GrassmannPatchOver F2 V (k := 2) S)]
    [∀ S : GrassmannSubspace F2 V 1,
      Nonempty (GrassmannPatchOver F2 V (k := 2) S)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      Nonempty (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ S : GrassmannSubspace F2 V 1,
      DecidableEq (GrassmannFunctional F2 V S)]
    (f : ∀ P : GrassmannSubspace F2 V 2, GrassmannFunctional F2 V P)
    (g : ∀ S : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V S)
    [∀ P S, Decidable (grassmannGoodFace F2 V (r := 1) (k := 2) f g P S)]
    {ε : ℝ}
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 V (r := 1) f g) :
    Probability.avg (fun p : PlaneLinePair V =>
      if grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane p.line₁ then
        (0 : ℝ)
      else 1) ≤ ε := by
  classical
  rw [planeLinePair_line₁_uniform V
    (fun P S =>
      if grassmannGoodFace F2 V (r := 1) (k := 2) f g P S then (0 : ℝ)
      else 1)]
  simpa using
    (grassmannIncidenceFailureMass_le_of_incidenceAgreement_ge
      (V := V) (j := 2) f g hinc)

/--
If plane-line incidence succeeds with probability at least `1 - ε`, then the second sampled line
in a uniform binary plane-line pair fails with probability at most `ε`.
-/
theorem planeLinePair_line₂_failure_le_of_incidenceAgreement
    [Fintype (GrassmannSubspace F2 V 1)] [Nonempty (GrassmannSubspace F2 V 1)]
    [Fintype (GrassmannSubspace F2 V 2)] [Nonempty (GrassmannSubspace F2 V 2)]
    [∀ S : GrassmannSubspace F2 V 1,
      Fintype (GrassmannPatchOver F2 V (k := 2) S)]
    [∀ S : GrassmannSubspace F2 V 1,
      Nonempty (GrassmannPatchOver F2 V (k := 2) S)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      Nonempty (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ S : GrassmannSubspace F2 V 1,
      DecidableEq (GrassmannFunctional F2 V S)]
    (f : ∀ P : GrassmannSubspace F2 V 2, GrassmannFunctional F2 V P)
    (g : ∀ S : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V S)
    [∀ P S, Decidable (grassmannGoodFace F2 V (r := 1) (k := 2) f g P S)]
    {ε : ℝ}
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 V (r := 1) f g) :
    Probability.avg (fun p : PlaneLinePair V =>
      if grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane p.line₂ then
        (0 : ℝ)
      else 1) ≤ ε := by
  classical
  rw [planeLinePair_line₂_uniform V
    (fun P S =>
      if grassmannGoodFace F2 V (r := 1) (k := 2) f g P S then (0 : ℝ)
      else 1)]
  simpa using
    (grassmannIncidenceFailureMass_le_of_incidenceAgreement_ge
      (V := V) (j := 2) f g hinc)

end PlaneLinePairFailure

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
