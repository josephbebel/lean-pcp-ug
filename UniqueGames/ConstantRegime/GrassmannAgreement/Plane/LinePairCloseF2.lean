import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairFailureF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairPointsF2

/-!
# Plane-line-pair close-point transfer

This file proves the honest conditioning step from BLR closeness over all points to closeness on
the nonzero points sampled by a binary `PlaneLinePair`.  The sampled point on a line is a uniform
nonzero point, so passing from the all-point BLR average to this sampler costs the usual
conditioning factor.  We record the robust factor-`2` bound needed by downstream coarse endpoints.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section BinaryLinePoint

variable (V : Type*) [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_planeLinePairClose : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeLinePairClose : NeZero 2 :=
  ⟨by decide⟩

/-- Any nonzero point on a binary Grassmann line is the chosen line point. -/
theorem grassmannLinePoint_eq_of_mem
    (L : GrassmannSubspace F2 V 1) {x : V} (hx : x ≠ 0)
    (hxL : x ∈ (L : Submodule F2 V)) :
    grassmannLinePoint V L = x := by
  classical
  have : FiniteDimensional F2 (L : Submodule F2 V) :=
    FiniteDimensional.of_finrank_pos (by
      rw [L.finrank_eq]
      norm_num)
  let p : (L : Submodule F2 V) := grassmannLinePointSubtype V L
  let q : (L : Submodule F2 V) := ⟨x, hxL⟩
  rcases (finrank_eq_one_iff_of_nonzero'
      p (grassmannLinePointSubtype_ne_zero V L)).mp L.finrank_eq q with
    ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hq0 : q = 0 := by
      rw [← hc, hc0]
      simp
    exact hx (congrArg Subtype.val hq0)
  rcases zmod2_eq_zero_or_one c with hc0 | hc1
  · exact False.elim (hc_ne hc0)
  · have hq_eq_p : q = p := by
      rw [← hc, hc1]
      simp [p]
    exact (congrArg Subtype.val hq_eq_p).symm

/-- Binary Grassmann lines are equivalent to nonzero points via their unique nonzero point. -/
noncomputable def grassmannLineEquivNonzeroPoint :
    GrassmannSubspace F2 V 1 ≃ {x : V // x ≠ 0} where
  toFun L := ⟨grassmannLinePoint V L, grassmannLinePoint_ne_zero V L⟩
  invFun x := grassmannLineOfNonzero V x.1 x.2
  left_inv L := by
    exact (grassmannSubspace_one_eq_lineOfNonzero_of_mem V L
      (grassmannLinePoint_ne_zero V L) (grassmannLinePoint_mem V L)).symm
  right_inv x := by
    apply Subtype.ext
    exact grassmannLinePoint_eq_of_mem V
      (grassmannLineOfNonzero V x.1 x.2) x.2
      (mem_grassmannLineOfNonzero V x.1 x.2)

/-- Averaging a function of the chosen line point is averaging over nonzero points. -/
theorem avg_grassmannLinePoint_eq_avg_nonzero
    [Fintype (GrassmannSubspace F2 V 1)] [Fintype V] [DecidableEq V]
    (F : V → ℝ) :
    Probability.avg (fun L : GrassmannSubspace F2 V 1 => F (grassmannLinePoint V L)) =
      Probability.avg (fun x : {x : V // x ≠ 0} => F x.1) := by
  exact avg_comp_equiv (grassmannLineEquivNonzeroPoint V)
    (fun x : {x : V // x ≠ 0} => F x.1)

end BinaryLinePoint

section Conditioning

/-- The subtype of points different from a fixed point has cardinality `|α| - 1`. -/
theorem subtype_ne_right_card_eq_pred
    (α : Type*) [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  classical
  rw [Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter (fun x : α => x ≠ a)) = Finset.univ.erase a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro h
      exact ⟨h, trivial⟩
    · intro h
      exact h.1
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

/--
Conditioning an all-point average on `x ≠ a` costs at most a factor `2`, provided the summand at
`a` vanishes and the ambient type has at least two points.
-/
theorem avg_subtype_ne_le_two_mul_avg
    {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (hcard : 1 < Fintype.card α) (F : α → ℝ)
    (hF_nonneg : ∀ x, 0 ≤ F x) (hFa : F a = 0) :
    Probability.avg (fun x : {x : α // x ≠ a} => F x.1) ≤ 2 * Probability.avg F := by
  classical
  have hcard_sub :
      Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 :=
    subtype_ne_right_card_eq_pred α a
  have hsub_pos_nat : 0 < Fintype.card {x : α // x ≠ a} := by
    rw [hcard_sub]
    omega
  have hα_pos_nat : 0 < Fintype.card α := by omega
  have hsub_ne : (Fintype.card {x : α // x ≠ a} : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hsub_pos_nat
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hα_pos_nat
  have hcard_rel_nat :
      Fintype.card α ≤ 2 * Fintype.card {x : α // x ≠ a} := by
    rw [hcard_sub]
    omega
  have hcard_rel :
      (Fintype.card α : ℝ) ≤ 2 * (Fintype.card {x : α // x ≠ a} : ℝ) := by
    exact_mod_cast hcard_rel_nat
  have hsum_eq :
      (∑ x : {x : α // x ≠ a}, F x.1) = ∑ x : α, F x := by
    have h := Fintype.sum_eq_add_sum_subtype_ne (f := F) (a := a)
    rw [h, hFa, zero_add]
  have hsum_nonneg : 0 ≤ ∑ x : α, F x :=
    Finset.sum_nonneg (fun x _hx => hF_nonneg x)
  unfold Probability.avg
  rw [hsum_eq]
  field_simp [hsub_ne, hα_ne]
  nlinarith

/--
Exact conditioning identity for an all-point average whose summand vanishes at the conditioned-out
point.
-/
theorem avg_subtype_ne_eq_card_ratio_mul_avg
    {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (hcard : 1 < Fintype.card α) (F : α → ℝ) (hFa : F a = 0) :
    Probability.avg (fun x : {x : α // x ≠ a} => F x.1) =
      ((Fintype.card α : ℝ) / (Fintype.card {x : α // x ≠ a} : ℝ)) *
        Probability.avg F := by
  classical
  have hcard_sub :
      Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 :=
    subtype_ne_right_card_eq_pred α a
  have hsub_pos_nat : 0 < Fintype.card {x : α // x ≠ a} := by
    rw [hcard_sub]
    omega
  have hα_pos_nat : 0 < Fintype.card α := by omega
  have hsub_ne : (Fintype.card {x : α // x ≠ a} : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hsub_pos_nat
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hα_pos_nat
  have hsum_eq :
      (∑ x : {x : α // x ≠ a}, F x.1) = ∑ x : α, F x := by
    have h := Fintype.sum_eq_add_sum_subtype_ne (f := F) (a := a)
    rw [h, hFa, zero_add]
  unfold Probability.avg
  rw [hsum_eq]
  field_simp [hsub_ne, hα_ne]

/-- Failure mass form of BLR linear closeness. -/
theorem f2LinearCloseFailureMass_le_of_closeMass
    {X : Type*} [AddCommGroup X] [Fintype X] [Module F2 X]
    (G : X → F2) (F : X →ₗ[F2] F2) {δ : ℝ}
    (hclose : 1 - δ ≤ f2LinearCloseMass G F) :
    Probability.avg (fun x : X => if G x = F x then (0 : ℝ) else 1) ≤ δ := by
  classical
  have hfail_eq :
      Probability.avg (fun x : X => if G x = F x then (0 : ℝ) else 1) =
        1 - f2LinearCloseMass G F := by
    unfold f2LinearCloseMass
    calc
      Probability.avg (fun x : X => if G x = F x then (0 : ℝ) else 1)
          =
        Probability.avg (fun x : X => 1 - if G x = F x then (1 : ℝ) else 0) := by
          apply Probability.avg_eq_of_const
          intro x
          by_cases hx : G x = F x <;> simp [hx]
      _ = 1 - Probability.avg (fun x : X => if G x = F x then (1 : ℝ) else 0) :=
          finiteAvg_one_sub _
  rw [hfail_eq]
  linarith

/-- Closeness over all points transfers to the first sampled nonzero line point, with factor `2`. -/
theorem planeLinePair_point₁_close_failure_le_two_mul
    {X : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X]
    [Fintype X] [DecidableEq X]
    [Fintype (GrassmannSubspace F2 X 1)] [Nonempty (GrassmannSubspace F2 X 1)]
    [Fintype (GrassmannSubspace F2 X 2)] [Nonempty (GrassmannSubspace F2 X 2)]
    [∀ S : GrassmannSubspace F2 X 1,
      Fintype (GrassmannPatchOver F2 X (k := 2) S)]
    [∀ S : GrassmannSubspace F2 X 1,
      Nonempty (GrassmannPatchOver F2 X (k := 2) S)]
    [∀ P : GrassmannSubspace F2 X 2,
      Fintype (GrassmannFaceUnder F2 X (r := 1) P)]
    [∀ P : GrassmannSubspace F2 X 2,
      Nonempty (GrassmannFaceUnder F2 X (r := 1) P)]
    [∀ P : GrassmannSubspace F2 X 2,
      DecidableEq (GrassmannFaceUnder F2 X (r := 1) P)]
    (G : X → F2) (F : X →ₗ[F2] F2)
    {δ : ℝ} (hG0 : G 0 = 0)
    (hclose : 1 - δ ≤ f2LinearCloseMass G F) :
    Probability.avg (fun p : PlaneLinePair X =>
      if G p.point₁ = F p.point₁ then (0 : ℝ) else 1) ≤ 2 * δ := by
  classical
  have hcardX : 1 < Fintype.card X := by
    rcases (inferInstance : Nonempty (GrassmannSubspace F2 X 1)) with ⟨L⟩
    exact Fintype.one_lt_card_iff.mpr
      ⟨0, grassmannLinePoint X L, by
        exact (grassmannLinePoint_ne_zero X L).symm⟩
  change
    Probability.avg (fun p : PlaneLinePair X =>
      if G (grassmannLinePoint X p.line₁.1) = F (grassmannLinePoint X p.line₁.1) then
        (0 : ℝ)
      else 1) ≤ 2 * δ
  rw [planeLinePair_line₁_subspace_uniform
    (V := X)
    (fun L : GrassmannSubspace F2 X 1 =>
      if G (grassmannLinePoint X L) = F (grassmannLinePoint X L) then (0 : ℝ) else 1)]
  rw [avg_grassmannLinePoint_eq_avg_nonzero X
    (fun x => if G x = F x then (0 : ℝ) else 1)]
  have hcond :
      Probability.avg (fun x : {x : X // x ≠ 0} =>
        if G x.1 = F x.1 then (0 : ℝ) else 1) ≤
        2 * Probability.avg (fun x : X => if G x = F x then (0 : ℝ) else 1) :=
    avg_subtype_ne_le_two_mul_avg (0 : X) hcardX
      (fun x : X => if G x = F x then (0 : ℝ) else 1)
      (fun x => by
        by_cases hx : G x = F x <;> simp [hx])
      (by simp [hG0])
  have hfail := f2LinearCloseFailureMass_le_of_closeMass G F hclose
  nlinarith

/-- Closeness over all points transfers to the second sampled nonzero line point, with factor `2`. -/
theorem planeLinePair_point₂_close_failure_le_two_mul
    {X : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X]
    [Fintype X] [DecidableEq X]
    [Fintype (GrassmannSubspace F2 X 1)] [Nonempty (GrassmannSubspace F2 X 1)]
    [Fintype (GrassmannSubspace F2 X 2)] [Nonempty (GrassmannSubspace F2 X 2)]
    [∀ S : GrassmannSubspace F2 X 1,
      Fintype (GrassmannPatchOver F2 X (k := 2) S)]
    [∀ S : GrassmannSubspace F2 X 1,
      Nonempty (GrassmannPatchOver F2 X (k := 2) S)]
    [∀ P : GrassmannSubspace F2 X 2,
      Fintype (GrassmannFaceUnder F2 X (r := 1) P)]
    [∀ P : GrassmannSubspace F2 X 2,
      Nonempty (GrassmannFaceUnder F2 X (r := 1) P)]
    [∀ P : GrassmannSubspace F2 X 2,
      DecidableEq (GrassmannFaceUnder F2 X (r := 1) P)]
    (G : X → F2) (F : X →ₗ[F2] F2)
    {δ : ℝ} (hG0 : G 0 = 0)
    (hclose : 1 - δ ≤ f2LinearCloseMass G F) :
    Probability.avg (fun p : PlaneLinePair X =>
      if G p.point₂ = F p.point₂ then (0 : ℝ) else 1) ≤ 2 * δ := by
  classical
  have hcardX : 1 < Fintype.card X := by
    rcases (inferInstance : Nonempty (GrassmannSubspace F2 X 1)) with ⟨L⟩
    exact Fintype.one_lt_card_iff.mpr
      ⟨0, grassmannLinePoint X L, by
        exact (grassmannLinePoint_ne_zero X L).symm⟩
  change
    Probability.avg (fun p : PlaneLinePair X =>
      if G (grassmannLinePoint X p.line₂.1) = F (grassmannLinePoint X p.line₂.1) then
        (0 : ℝ)
      else 1) ≤ 2 * δ
  rw [planeLinePair_line₂_subspace_uniform
    (V := X)
    (fun L : GrassmannSubspace F2 X 1 =>
      if G (grassmannLinePoint X L) = F (grassmannLinePoint X L) then (0 : ℝ) else 1)]
  rw [avg_grassmannLinePoint_eq_avg_nonzero X
    (fun x => if G x = F x then (0 : ℝ) else 1)]
  have hcond :
      Probability.avg (fun x : {x : X // x ≠ 0} =>
        if G x.1 = F x.1 then (0 : ℝ) else 1) ≤
        2 * Probability.avg (fun x : X => if G x = F x then (0 : ℝ) else 1) :=
    avg_subtype_ne_le_two_mul_avg (0 : X) hcardX
      (fun x : X => if G x = F x then (0 : ℝ) else 1)
      (fun x => by
        by_cases hx : G x = F x <;> simp [hx])
      (by simp [hG0])
  have hfail := f2LinearCloseFailureMass_le_of_closeMass G F hclose
  nlinarith

end Conditioning

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
