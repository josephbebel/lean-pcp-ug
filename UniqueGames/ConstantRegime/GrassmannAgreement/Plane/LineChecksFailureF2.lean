import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LineChecksDecodeF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.NondegeneratePairF2

/-!
# Failure transfer for concrete point-pair BLR line checks

This file proves the distributional step left open by
`ConcretePlaneLineChecksDecodeF2`: the three concrete point-pair line checks have failure
probability bounded by the uniform plane-line incidence miss.  Degenerate BLR pairs contribute
zero failure, and nondegenerate point pairs are equivalent to binary `PlaneLinePair`s.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section GenericSubtypeAverage

/-- Nested uniform averages over a product are the uniform average over the product type. -/
theorem avg_avg_eq_avg_prod
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (F : α → β → ℝ) :
    Probability.avg (fun a : α => Probability.avg (fun b : β => F a b)) =
      Probability.avg (fun p : α × β => F p.1 p.2) := by
  classical
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  have hβ_ne : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := β))
  have hsum_div :
      (∑ a : α, (∑ b : β, F a b) / (Fintype.card β : ℝ)) =
        (∑ a : α, ∑ b : β, F a b) / (Fintype.card β : ℝ) := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
  unfold Probability.avg
  rw [hsum_div, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  field_simp [hα_ne, hβ_ne]

/--
If a nonnegative function vanishes outside a nonempty finite subtype, then its average over the
ambient type is bounded by its conditional average over the subtype.
-/
theorem avg_le_avg_subtype_of_zero_outside
    {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] [Nonempty {a : α // P a}]
    (F : α → ℝ)
    (hzero : ∀ a, ¬ P a → F a = 0)
    (hnonneg : ∀ a, 0 ≤ F a) :
    Probability.avg F ≤ Probability.avg (fun a : {a : α // P a} => F a.1) := by
  classical
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  have hsub_ne : (Fintype.card {a : α // P a} : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := {a : α // P a}))
  have hsum_eq :
      (∑ a : α, F a) = ∑ a : {a : α // P a}, F a.1 := by
    calc
      (∑ a : α, F a) =
          ∑ a : α, if P a then F a else 0 := by
            apply Finset.sum_congr rfl
            intro a _ha
            by_cases ha : P a
            · simp [ha]
            · simp [ha, hzero a ha]
      _ = ∑ a : {a : α // P a}, F a.1 := by
            rw [← Finset.sum_filter]
            rw [← Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
              (f := F) (p := P)]
            simp
  have hsum_nonneg : 0 ≤ ∑ a : {a : α // P a}, F a.1 :=
    Finset.sum_nonneg (fun a _ha => hnonneg a.1)
  have hcard_le :
      (Fintype.card {a : α // P a} : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast (Fintype.card_subtype_le P)
  have hmul :
      (∑ a : {a : α // P a}, F a.1) *
          (Fintype.card {a : α // P a} : ℝ) ≤
        (∑ a : {a : α // P a}, F a.1) * (Fintype.card α : ℝ) := by
    exact mul_le_mul_of_nonneg_left hcard_le hsum_nonneg
  unfold Probability.avg
  rw [hsum_eq]
  field_simp [hα_ne, hsub_ne]
  nlinarith

/-- Conditioning on nondegenerate BLR point pairs can only increase a nonnegative failure mass. -/
theorem avg_pair_le_avg_nondegenerateBLRPair
    (X : Type*) [AddCommGroup X] [Module F2 X] [Fintype X] [DecidableEq X]
    [Nonempty (NondegenerateBLRPair X)]
    (F : X → X → ℝ)
    (hdeg_zero : ∀ x y, BLRDegenerate X x y → F x y = 0)
    (hnonneg : ∀ x y, 0 ≤ F x y) :
    Probability.avg (fun x : X => Probability.avg (fun y : X => F x y)) ≤
      Probability.avg (fun p : NondegenerateBLRPair X => F p.1.1 p.1.2) := by
  classical
  rw [avg_avg_eq_avg_prod]
  exact avg_le_avg_subtype_of_zero_outside
    (P := fun p : X × X => ¬ BLRDegenerate X p.1 p.2)
    (F := fun p : X × X => F p.1 p.2)
    (by
      intro p hp
      exact hdeg_zero p.1 p.2 (not_not.mp hp))
    (fun p => hnonneg p.1 p.2)

end GenericSubtypeAverage

section ConcreteLineCheckFailure

variable {X : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X]
  [Fintype X] [DecidableEq X]

local instance instFactNatPrimeTwo_planeLineCheckFailure : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeLineCheckFailure : NeZero 2 :=
  ⟨by decide⟩

omit [FiniteDimensional F2 X] in
theorem planeBLRLineCheck_failure_zero_le_planeLinePair_line₁_failure
    [Fintype (GrassmannSubspace F2 X 2)]
    [∀ P : GrassmannSubspace F2 X 2,
      Fintype (GrassmannFaceUnder F2 X (r := 1) P)]
    (f : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P)
    (g : ∀ S : GrassmannSubspace F2 X 1, GrassmannFunctional F2 X S)
    [∀ P S, Decidable (grassmannGoodFace F2 X (r := 1) (k := 2) f g P S)]
    [∀ i x y, Decidable (planeBLRLineCheck X f g i x y)]
    [Nonempty (PlaneLinePair X)] :
    Probability.avg (fun x : X =>
      Probability.avg (fun y : X =>
        if planeBLRLineCheck X f g 0 x y then (0 : ℝ) else 1)) ≤
      Probability.avg (fun p : PlaneLinePair X =>
        if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₁ then
          (0 : ℝ)
        else 1) := by
  classical
  have : Nonempty (NondegenerateBLRPair X) := by
    rcases (inferInstance : Nonempty (PlaneLinePair X)) with ⟨p⟩
    exact ⟨NondegenerateBLRPair.ofPlaneLinePair (X := X) p⟩
  let F : X → X → ℝ :=
    fun x y => if planeBLRLineCheck X f g 0 x y then (0 : ℝ) else 1
  have hcond :
      Probability.avg (fun x : X => Probability.avg (fun y : X => F x y)) ≤
        Probability.avg (fun p : NondegenerateBLRPair X => F p.1.1 p.1.2) :=
    avg_pair_le_avg_nondegenerateBLRPair X F
      (by
        intro x y hdeg
        simp [F, planeBLRLineCheck, hdeg])
      (by
        intro x y
        by_cases h : planeBLRLineCheck X f g 0 x y <;> simp [F, h])
  have hnd :
      Probability.avg (fun p : NondegenerateBLRPair X => F p.1.1 p.1.2) =
        Probability.avg (fun p : PlaneLinePair X =>
          if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₁ then
            (0 : ℝ)
          else 1) := by
    calc
      Probability.avg (fun p : NondegenerateBLRPair X => F p.1.1 p.1.2)
          =
        Probability.avg (fun p : NondegenerateBLRPair X =>
          if grassmannGoodFace F2 X (r := 1) (k := 2) f g
              p.toPlaneLinePair.plane p.toPlaneLinePair.line₁ then
            (0 : ℝ)
          else 1) := by
            apply Probability.avg_eq_of_const
            intro p
            simp [F, planeBLRLineCheck, p.2, NondegenerateBLRPair.toPlaneLinePair]
            rfl
      _ =
        Probability.avg (fun p : PlaneLinePair X =>
          if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₁ then
            (0 : ℝ)
          else 1) :=
            NondegenerateBLRPair.avg_toPlaneLinePair
              (X := X)
              (fun p : PlaneLinePair X =>
                if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₁ then
                  (0 : ℝ)
                else 1)
  rwa [hnd] at hcond

omit [FiniteDimensional F2 X] in
theorem planeBLRLineCheck_failure_one_le_planeLinePair_line₂_failure
    [Fintype (GrassmannSubspace F2 X 2)]
    [∀ P : GrassmannSubspace F2 X 2,
      Fintype (GrassmannFaceUnder F2 X (r := 1) P)]
    (f : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P)
    (g : ∀ S : GrassmannSubspace F2 X 1, GrassmannFunctional F2 X S)
    [∀ P S, Decidable (grassmannGoodFace F2 X (r := 1) (k := 2) f g P S)]
    [∀ i x y, Decidable (planeBLRLineCheck X f g i x y)]
    [Nonempty (PlaneLinePair X)] :
    Probability.avg (fun x : X =>
      Probability.avg (fun y : X =>
        if planeBLRLineCheck X f g 1 x y then (0 : ℝ) else 1)) ≤
      Probability.avg (fun p : PlaneLinePair X =>
        if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₂ then
          (0 : ℝ)
        else 1) := by
  classical
  have : Nonempty (NondegenerateBLRPair X) := by
    rcases (inferInstance : Nonempty (PlaneLinePair X)) with ⟨p⟩
    exact ⟨NondegenerateBLRPair.ofPlaneLinePair (X := X) p⟩
  let F : X → X → ℝ :=
    fun x y => if planeBLRLineCheck X f g 1 x y then (0 : ℝ) else 1
  have hcond :
      Probability.avg (fun x : X => Probability.avg (fun y : X => F x y)) ≤
        Probability.avg (fun p : NondegenerateBLRPair X => F p.1.1 p.1.2) :=
    avg_pair_le_avg_nondegenerateBLRPair X F
      (by
        intro x y hdeg
        simp [F, planeBLRLineCheck, hdeg])
      (by
        intro x y
        by_cases h : planeBLRLineCheck X f g 1 x y <;> simp [F, h])
  have hnd :
      Probability.avg (fun p : NondegenerateBLRPair X => F p.1.1 p.1.2) =
        Probability.avg (fun p : PlaneLinePair X =>
          if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₂ then
            (0 : ℝ)
          else 1) := by
    calc
      Probability.avg (fun p : NondegenerateBLRPair X => F p.1.1 p.1.2)
          =
        Probability.avg (fun p : NondegenerateBLRPair X =>
          if grassmannGoodFace F2 X (r := 1) (k := 2) f g
              p.toPlaneLinePair.plane p.toPlaneLinePair.line₂ then
            (0 : ℝ)
          else 1) := by
            apply Probability.avg_eq_of_const
            intro p
            simp [F, planeBLRLineCheck, p.2, NondegenerateBLRPair.toPlaneLinePair]
            rfl
      _ =
        Probability.avg (fun p : PlaneLinePair X =>
          if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₂ then
            (0 : ℝ)
          else 1) :=
            NondegenerateBLRPair.avg_toPlaneLinePair
              (X := X)
              (fun p : PlaneLinePair X =>
                if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₂ then
                  (0 : ℝ)
                else 1)
  rwa [hnd] at hcond

omit [FiniteDimensional F2 X] in
theorem planeBLRLineCheck_failure_two_le_planeLinePair_sumLineFace_failure
    [Fintype (GrassmannSubspace F2 X 2)]
    [∀ P : GrassmannSubspace F2 X 2,
      Fintype (GrassmannFaceUnder F2 X (r := 1) P)]
    (f : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P)
    (g : ∀ S : GrassmannSubspace F2 X 1, GrassmannFunctional F2 X S)
    [∀ P S, Decidable (grassmannGoodFace F2 X (r := 1) (k := 2) f g P S)]
    [∀ i x y, Decidable (planeBLRLineCheck X f g i x y)]
    [Nonempty (PlaneLinePair X)] :
    Probability.avg (fun x : X =>
      Probability.avg (fun y : X =>
        if planeBLRLineCheck X f g 2 x y then (0 : ℝ) else 1)) ≤
      Probability.avg (fun p : PlaneLinePair X =>
        if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.sumLineFace then
          (0 : ℝ)
        else 1) := by
  classical
  have : Nonempty (NondegenerateBLRPair X) := by
    rcases (inferInstance : Nonempty (PlaneLinePair X)) with ⟨p⟩
    exact ⟨NondegenerateBLRPair.ofPlaneLinePair (X := X) p⟩
  let F : X → X → ℝ :=
    fun x y => if planeBLRLineCheck X f g 2 x y then (0 : ℝ) else 1
  have hcond :
      Probability.avg (fun x : X => Probability.avg (fun y : X => F x y)) ≤
        Probability.avg (fun p : NondegenerateBLRPair X => F p.1.1 p.1.2) :=
    avg_pair_le_avg_nondegenerateBLRPair X F
      (by
        intro x y hdeg
        simp [F, planeBLRLineCheck, hdeg])
      (by
        intro x y
        by_cases h : planeBLRLineCheck X f g 2 x y <;> simp [F, h])
  have hnd :
      Probability.avg (fun p : NondegenerateBLRPair X => F p.1.1 p.1.2) =
        Probability.avg (fun p : PlaneLinePair X =>
          if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.sumLineFace then
            (0 : ℝ)
          else 1) := by
    calc
      Probability.avg (fun p : NondegenerateBLRPair X => F p.1.1 p.1.2)
          =
        Probability.avg (fun p : NondegenerateBLRPair X =>
          if grassmannGoodFace F2 X (r := 1) (k := 2) f g
              p.toPlaneLinePair.plane p.toPlaneLinePair.sumLineFace then
            (0 : ℝ)
          else 1) := by
            apply Probability.avg_eq_of_const
            intro p
            simp [F, planeBLRLineCheck, p.2,
              NondegenerateBLRPair.toPlaneLinePair_sumLineFace]
      _ =
        Probability.avg (fun p : PlaneLinePair X =>
          if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.sumLineFace then
            (0 : ℝ)
          else 1) :=
            NondegenerateBLRPair.avg_toPlaneLinePair
              (X := X)
              (fun p : PlaneLinePair X =>
                if grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.sumLineFace then
                  (0 : ℝ)
                else 1)
  rwa [hnd] at hcond

/-- Every concrete point-pair line-check failure mass is bounded by incidence miss. -/
theorem planeBLRLineCheck_failure_le_of_incidenceAgreement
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
    [∀ S : GrassmannSubspace F2 X 1,
      DecidableEq (GrassmannFunctional F2 X S)]
    (f : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P)
    (g : ∀ S : GrassmannSubspace F2 X 1, GrassmannFunctional F2 X S)
    [∀ P S, Decidable (grassmannGoodFace F2 X (r := 1) (k := 2) f g P S)]
    [∀ i x y, Decidable (planeBLRLineCheck X f g i x y)]
    {ε : ℝ}
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 X (r := 1) f g)
    (i : Fin 3) :
    Probability.avg (fun x : X =>
      Probability.avg (fun y : X =>
        if planeBLRLineCheck X f g i x y then (0 : ℝ) else 1)) ≤ ε := by
  classical
  fin_cases i
  · exact le_trans
      (planeBLRLineCheck_failure_zero_le_planeLinePair_line₁_failure (X := X) f g)
      (planeLinePair_line₁_failure_le_of_incidenceAgreement (V := X) f g hinc)
  · exact le_trans
      (planeBLRLineCheck_failure_one_le_planeLinePair_line₂_failure (X := X) f g)
      (planeLinePair_line₂_failure_le_of_incidenceAgreement (V := X) f g hinc)
  · exact le_trans
      (planeBLRLineCheck_failure_two_le_planeLinePair_sumLineFace_failure (X := X) f g)
      (planeLinePair_sumLineFace_failure_le_of_incidenceAgreement (V := X) f g hinc)

end ConcreteLineCheckFailure

section ConcretePlaneDecode14

variable {V : Type*}
  [Fact (Nat.Prime 2)] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
  [Fintype (Module.Dual F2 V)] [DecidableEq (Module.Dual F2 V)]

local instance instNeZeroTwo_planeDecode14 : NeZero 2 :=
  ⟨by decide⟩

/--
Concrete high-consistency planar list decoder with the current honest `14ε` loss.

The three concrete point-pair BLR line-check failure bounds are now derived from the
plane-line incidence agreement supplied by plurality, so no extra `hblr_fail` hypotheses remain.
-/
theorem grassmannPlaneListDecode_highConsistency_F2_concrete_14
    [Fintype (GrassmannSubspace F2 (Module.Dual F2 V) 1)]
    [Nonempty (GrassmannSubspace F2 (Module.Dual F2 V) 1)]
    [Fintype (GrassmannSubspace F2 (Module.Dual F2 V) 2)]
    [Nonempty (GrassmannSubspace F2 (Module.Dual F2 V) 2)]
    [∀ S : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      Fintype (GrassmannPatchOver F2 (Module.Dual F2 V) (k := 2) S)]
    [∀ S : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      Nonempty (GrassmannPatchOver F2 (Module.Dual F2 V) (k := 2) S)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      Fintype (GrassmannFaceUnder F2 (Module.Dual F2 V) (r := 1) P)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      Nonempty (GrassmannFaceUnder F2 (Module.Dual F2 V) (r := 1) P)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      DecidableEq (GrassmannFaceUnder F2 (Module.Dual F2 V) (r := 1) P)]
    [∀ L : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      Fintype (GrassmannFunctional F2 (Module.Dual F2 V) L)]
    [∀ L : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      Nonempty (GrassmannFunctional F2 (Module.Dual F2 V) L)]
    [∀ L : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      DecidableEq (GrassmannFunctional F2 (Module.Dual F2 V) L)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      DecidableEq (GrassmannFunctional F2 (Module.Dual F2 V) P)]
    (B : Pairing (Module.Dual F2 V)) (hB : B.flip.Nondegenerate)
    (f : ∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      GrassmannFunctional F2 (Module.Dual F2 V) P)
    [∀ ell : Module.Dual F2 V →ₗ[F2] F2,
      DecidablePred
        (grassmannPatchExplainedByList f
          ({ell} : Finset (Module.Dual F2 V →ₗ[F2] F2)))]
    [∀ P S,
      Decidable
        (grassmannGoodFace F2 (Module.Dual F2 V) (r := 1) (k := 2)
          f (grassmannPlurality F2 (Module.Dual F2 V) f) P S)]
    [∀ i x y,
      Decidable
        (planeBLRLineCheck (Module.Dual F2 V) f
          (grassmannPlurality F2 (Module.Dual F2 V) f) i x y)]
    {ε : ℝ}
    (hpair : 1 - ε ≤
      grassmannPairAgreement F2 (Module.Dual F2 V) (r := 1) f) :
    ∃ v : V,
      1 - 14 * ε ≤
        grassmannPatchExplainedMass f
          ({dualEvalLinearF2 v} : Finset (Module.Dual F2 V →ₗ[F2] F2)) := by
  classical
  let X := Module.Dual F2 V
  let g : ∀ L : GrassmannSubspace F2 X 1, GrassmannFunctional F2 X L :=
    grassmannPlurality F2 X f
  have hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 X (r := 1) f g := by
    exact le_trans hpair
      (grassmannPlurality_incidenceAgreement_ge_pairAgreement F2 X f)
  have hblr_fail :
      ∀ i : Fin 3,
        Probability.avg (fun x : X =>
          Probability.avg (fun y : X =>
            if planeBLRLineCheck X f g i x y then (0 : ℝ) else 1)) ≤ ε := by
    intro i
    exact planeBLRLineCheck_failure_le_of_incidenceAgreement
      (X := X) f g hinc i
  exact exists_eval_explaining_planes_of_pairAgreement_and_planeBLRLineChecks_coarse
    (V := V) B hB f hblr_fail hpair

/--
Finite-dimensional wrapper for the concrete planar `14ε` decoder.  The ambient dimension
hypothesis supplies the nonempty line/plane Grassmannians and incidence fibers, so downstream
callers only need the functional decidability assumptions that appear in the theorem statement.
-/
theorem grassmannPlaneListDecode_highConsistency_F2_concrete_14_of_finiteDimensional
    [∀ L : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      DecidableEq (GrassmannFunctional F2 (Module.Dual F2 V) L)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      DecidableEq (GrassmannFunctional F2 (Module.Dual F2 V) P)]
    (hdim_two : 2 ≤ Module.finrank F2 (Module.Dual F2 V))
    (B : Pairing (Module.Dual F2 V)) (hB : B.flip.Nondegenerate)
    (f : ∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      GrassmannFunctional F2 (Module.Dual F2 V) P)
    [∀ ell : Module.Dual F2 V →ₗ[F2] F2,
      DecidablePred
        (grassmannPatchExplainedByList f
          ({ell} : Finset (Module.Dual F2 V →ₗ[F2] F2)))]
    {ε : ℝ}
    (hpair : 1 - ε ≤
      grassmannPairAgreement F2 (Module.Dual F2 V) (r := 1) f) :
    ∃ v : V,
      1 - 14 * ε ≤
        grassmannPatchExplainedMass f
          ({dualEvalLinearF2 v} : Finset (Module.Dual F2 V →ₗ[F2] F2)) := by
  classical
  let X := Module.Dual F2 V
  have hdim_one : 1 ≤ Module.finrank F2 X := le_trans (by norm_num) hdim_two
  have : Nonempty (GrassmannSubspace F2 X 1) :=
    nonempty_grassmannSubspace_of_le_finrank (𝔽 := F2) (V := X) hdim_one
  have : Nonempty (GrassmannSubspace F2 X 2) :=
    nonempty_grassmannSubspace_of_le_finrank (𝔽 := F2) (V := X) hdim_two
  have : ∀ S : GrassmannSubspace F2 X 1,
      Nonempty (GrassmannPatchOver F2 X (k := 2) S) := by
    intro S
    exact grassmannPatchOver_nonempty_of_le (𝔽 := F2) (V := X) S
      (by norm_num) hdim_two
  have : ∀ P : GrassmannSubspace F2 X 2,
      Nonempty (GrassmannFaceUnder F2 X (r := 1) P) := by
    intro P
    exact grassmannFaceUnder_nonempty_of_le (𝔽 := F2) (V := X) P (by norm_num)
  exact grassmannPlaneListDecode_highConsistency_F2_concrete_14
    (V := V) B hB f hpair

end ConcretePlaneDecode14

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
