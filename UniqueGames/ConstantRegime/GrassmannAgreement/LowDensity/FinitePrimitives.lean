import UniqueGames.GrassmannAgreement.LocalMajorityConsistency
import Mathlib.Analysis.Real.Sqrt
import Probability.Average.Lemmas

/-!
# Low-density finite primitives

This file collects the finite probability bookkeeping from the low-density Grassmann agreement
notes.  The statements are deliberately independent of the concrete Grassmann model: they are the
uniform-mass and equality-transport lemmas needed before the remaining low-density gluing theorem
is instantiated.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

/--
If we sample a patch and then a candidate from its nonempty candidate list, the mass of bad
candidate occurrences is at most the mass of patches that have some bad candidate.
-/
theorem nestedCandidateBadMass_le_patchBadMass
    {Patch : Type*} [Fintype Patch]
    (Cand : Patch → Type*) [∀ p, Fintype (Cand p)] [∀ p, Nonempty (Cand p)]
    (Bad : ∀ p, Cand p → Prop) [∀ p, DecidablePred (Bad p)] :
    Probability.avg (fun p : Patch =>
        Probability.avg (fun a : Cand p => if Bad p a then (1 : ℝ) else 0)) ≤
      Probability.avg (fun p : Patch =>
        if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0) := by
  classical
  apply finiteAvg_le_of_forall_le
  intro p
  by_cases hp : ∃ a : Cand p, Bad p a
  · exact finiteAvg_indicator_le_one (Bad p) |>.trans_eq (by simp [hp])
  · have hzero :
        (fun a : Cand p => if Bad p a then (1 : ℝ) else 0) =
          fun _ : Cand p => 0 := by
      funext a
      have ha : ¬ Bad p a := by
        intro hbad
        exact hp ⟨a, hbad⟩
      simp [ha]
    rw [hzero, finiteAvg_const]
    simp [hp]

/--
If every candidate list has size at most `M`, then uniform bad mass on the disjoint occurrence
space `Σ p, Cand p` is at most `M` times the uniform mass of patches with some bad candidate.

The nonempty-list hypothesis is the regularity condition converting the occurrence denominator
back to the patch denominator.
-/
theorem uniformOccurrenceBadMass_le_card_mul_patchBadMass
    {Patch : Type*} [Fintype Patch] [Nonempty Patch]
    (Cand : Patch → Type*) [∀ p, Fintype (Cand p)] [∀ p, Nonempty (Cand p)]
    {M : ℕ}
    (hcard : ∀ p, Fintype.card (Cand p) ≤ M)
    (Bad : ∀ p, Cand p → Prop) [∀ p, DecidablePred (Bad p)] :
    Probability.avg (fun x : Sigma Cand => if Bad x.1 x.2 then (1 : ℝ) else 0) ≤
      (M : ℝ) *
        Probability.avg (fun p : Patch =>
          if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0) := by
  classical
  have hsum_occ_le_patch :
      (∑ x : Sigma Cand, if Bad x.1 x.2 then (1 : ℝ) else 0) ≤
        ∑ x : Sigma Cand,
          if ∃ a : Cand x.1, Bad x.1 a then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : Bad x.1 x.2
    · have hp : ∃ a : Cand x.1, Bad x.1 a := ⟨x.2, hx⟩
      simp [hx, hp]
    · by_cases hp : ∃ a : Cand x.1, Bad x.1 a
      · simp [hx, hp]
      · simp [hx, hp]
  have hsum_sigma_patch :
      (∑ x : Sigma Cand,
          if ∃ a : Cand x.1, Bad x.1 a then (1 : ℝ) else 0) =
        ∑ p : Patch,
          (Fintype.card (Cand p) : ℝ) *
            (if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : ∃ a : Cand p, Bad p a
    · simp [hp]
    · simp [hp]
  have hsum_patch_card_le :
      (∑ p : Patch,
          (Fintype.card (Cand p) : ℝ) *
            (if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0)) ≤
        ∑ p : Patch,
          (M : ℝ) * (if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : ∃ a : Cand p, Bad p a
    · have hcard_real : (Fintype.card (Cand p) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hcard p
      simp [hp, hcard_real]
    · simp [hp]
  have hsum_occ_le :
      (∑ x : Sigma Cand, if Bad x.1 x.2 then (1 : ℝ) else 0) ≤
        (M : ℝ) *
          ∑ p : Patch, if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0 := by
    calc
      (∑ x : Sigma Cand, if Bad x.1 x.2 then (1 : ℝ) else 0)
          ≤ ∑ x : Sigma Cand,
              if ∃ a : Cand x.1, Bad x.1 a then (1 : ℝ) else 0 :=
            hsum_occ_le_patch
      _ = ∑ p : Patch,
          (Fintype.card (Cand p) : ℝ) *
            (if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0) :=
            hsum_sigma_patch
      _ ≤ ∑ p : Patch,
          (M : ℝ) * (if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0) :=
            hsum_patch_card_le
      _ = (M : ℝ) *
          ∑ p : Patch, if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
  have hcard_patch_le_sigma :
      Fintype.card Patch ≤ Fintype.card (Sigma Cand) := by
    rw [Fintype.card_sigma]
    calc
      Fintype.card Patch = ∑ _p : Patch, 1 := by
        simp
      _ ≤ ∑ p : Patch, Fintype.card (Cand p) := by
        apply Finset.sum_le_sum
        intro p _
        exact Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr inferInstance)
  have hpatch_card_pos : 0 < (Fintype.card Patch : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty Patch))
  have hsigma_card_nonneg : 0 ≤ (Fintype.card (Sigma Cand) : ℝ) := by
    positivity
  have hcard_real_le :
      (Fintype.card Patch : ℝ) ≤ (Fintype.card (Sigma Cand) : ℝ) := by
    exact_mod_cast hcard_patch_le_sigma
  have hnum_nonneg :
      0 ≤ (M : ℝ) *
        ∑ p : Patch, if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0 := by
    apply mul_nonneg
    · positivity
    · apply Finset.sum_nonneg
      intro p _
      by_cases hp : ∃ a : Cand p, Bad p a <;> simp [hp]
  unfold Probability.avg
  calc
    (∑ x : Sigma Cand, if Bad x.1 x.2 then (1 : ℝ) else 0) /
        (Fintype.card (Sigma Cand) : ℝ)
        ≤ ((M : ℝ) *
          ∑ p : Patch, if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0) /
            (Fintype.card (Sigma Cand) : ℝ) := by
          exact div_le_div_of_nonneg_right hsum_occ_le hsigma_card_nonneg
    _ ≤ ((M : ℝ) *
          ∑ p : Patch, if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0) /
            (Fintype.card Patch : ℝ) := by
          exact div_le_div_of_nonneg_left hnum_nonneg hpatch_card_pos hcard_real_le
    _ = (M : ℝ) *
        ((∑ p : Patch, if ∃ a : Cand p, Bad p a then (1 : ℝ) else 0) /
          (Fintype.card Patch : ℝ)) := by
          ring

/--
Two support witnesses through the same core restriction are mutually compatible at the core.

This is the finite equality-transport primitive used when a candidate on one patch has witnesses
on two neighboring patches via a shared lower-dimensional restriction.
-/
theorem supportWitnesses_compatible_of_common_core_restriction
    {Core A B B' : Type*} {rA : A → Core} {rB : B → Core} {rB' : B' → Core}
    {a : A} {b : B} {b' : B'}
    (hab : rA a = rB b) (hab' : rA a = rB' b') :
    rB b = rB' b' :=
  hab.symm.trans hab'

/-- Uniform mass of a finite predicate. -/
def finitePredicateMass {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] : ℝ :=
  Probability.avg fun x : α => if P x then (1 : ℝ) else 0

lemma finitePredicateMass_nonneg {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    0 ≤ finitePredicateMass P := by
  unfold finitePredicateMass
  exact finiteAvg_indicator_nonneg P

lemma finitePredicateMass_le_one {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    finitePredicateMass P ≤ 1 := by
  unfold finitePredicateMass
  exact finiteAvg_indicator_le_one P

lemma finitePredicateMass_mono {α : Type*} [Fintype α] [Nonempty α]
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, P x → Q x) :
    finitePredicateMass P ≤ finitePredicateMass Q := by
  unfold finitePredicateMass
  apply finiteAvg_le_of_forall_le
  intro x
  by_cases hP : P x
  · have hQ : Q x := hPQ x hP
    simp [hP, hQ]
  · by_cases hQ : Q x
    · simp [hP, hQ]
    · simp [hP, hQ]

/-- Unnormalized weighted mass of a finite event. -/
def finiteWeightedEventMass {α : Type*} [Fintype α]
    (w : α → ℝ) (Event : α → Prop) [DecidablePred Event] : ℝ :=
  ∑ a : α, if Event a then w a else 0

/-- Total unnormalized finite weight. -/
def finiteTotalWeight {α : Type*} [Fintype α] (w : α → ℝ) : ℝ :=
  ∑ a : α, w a

/-- Weighted mass is monotone for nonnegative weights. -/
theorem finiteWeightedEventMass_mono_of_nonneg
    {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    {Event₁ Event₂ : α → Prop} [DecidablePred Event₁] [DecidablePred Event₂]
    (hEvent : ∀ a, Event₁ a → Event₂ a) :
    finiteWeightedEventMass w Event₁ ≤ finiteWeightedEventMass w Event₂ := by
  classical
  unfold finiteWeightedEventMass
  apply Finset.sum_le_sum
  intro a _
  by_cases h₁ : Event₁ a
  · have h₂ : Event₂ a := hEvent a h₁
    simp [h₁, h₂]
  · by_cases h₂ : Event₂ a
    · simp [h₁, h₂, hw a]
    · simp [h₁, h₂]

/-- Weighted event mass is at most total weight for nonnegative weights. -/
theorem finiteWeightedEventMass_le_totalWeight_of_nonneg
    {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (Event : α → Prop) [DecidablePred Event] :
    finiteWeightedEventMass w Event ≤ finiteTotalWeight w := by
  classical
  unfold finiteWeightedEventMass finiteTotalWeight
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : Event a
  · simp [ha]
  · simp [ha, hw a]

/-- Weight of one fiber of a finite map. -/
def finiteWeightedFiberMass
    {Ω Target : Type*} [Fintype Ω] [DecidableEq Target]
    (w : Ω → ℝ) (π : Ω → Target) (y : Target) : ℝ :=
  finiteWeightedEventMass w (fun x : Ω => π x = y)

/-- Fiber mass is the filtered sum over the fiber. -/
theorem finiteWeightedFiberMass_eq_filter_sum
    {Ω Target : Type*} [Fintype Ω] [DecidableEq Target]
    (w : Ω → ℝ) (π : Ω → Target) (y : Target) :
    finiteWeightedFiberMass w π y =
      ((Finset.univ : Finset Ω).filter (fun x : Ω => π x = y)).sum w := by
  classical
  unfold finiteWeightedFiberMass finiteWeightedEventMass
  rw [← Finset.sum_filter]

/-- Nonnegative weights have nonnegative fiber masses. -/
theorem finiteWeightedFiberMass_nonneg_of_nonneg
    {Ω Target : Type*} [Fintype Ω] [DecidableEq Target]
    (w : Ω → ℝ) (π : Ω → Target) (y : Target)
    (hw : ∀ x, 0 ≤ w x) :
    0 ≤ finiteWeightedFiberMass w π y := by
  classical
  rw [finiteWeightedFiberMass_eq_filter_sum]
  apply Finset.sum_nonneg
  intro x _
  exact hw x

/-- A nonnegative atom contributes to its own fiber mass. -/
theorem finiteWeightedFiberMass_ge_atom_of_nonneg
    {Ω Target : Type*} [Fintype Ω] [DecidableEq Target]
    (w : Ω → ℝ) (π : Ω → Target)
    (hw : ∀ x, 0 ≤ w x)
    {x₀ : Ω} {y : Target} (hy : π x₀ = y) :
    w x₀ ≤ finiteWeightedFiberMass w π y := by
  classical
  rw [finiteWeightedFiberMass_eq_filter_sum]
  exact Finset.single_le_sum (fun x _ => hw x) (by simp [hy])

/-- Weighted mass of a pulled-back target event decomposes as the sum of its fiber masses. -/
theorem finiteWeightedEventMass_pullback_eq_sum_fiberMass
    {Ω Target : Type*} [Fintype Ω] [Fintype Target] [DecidableEq Target]
    (w : Ω → ℝ) (π : Ω → Target)
    (Event : Target → Prop) [DecidablePred Event] :
    finiteWeightedEventMass w (fun x : Ω => Event (π x)) =
      ∑ y : Target, if Event y then finiteWeightedFiberMass w π y else 0 := by
  classical
  unfold finiteWeightedEventMass finiteWeightedFiberMass
  calc
    (∑ x : Ω, if Event (π x) then w x else 0)
        = ∑ x : Ω, ∑ y : Target,
            if y = π x then (if Event y then w x else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_eq_single (π x)]
          · simp
          · intro y _ hy
            simp [hy]
          · intro hnot
            exact (hnot (Finset.mem_univ (π x))).elim
    _ = ∑ y : Target, ∑ x : Ω,
            if y = π x then (if Event y then w x else 0) else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ y : Target, if Event y then
            ∑ x : Ω, if π x = y then w x else 0
          else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : Event y
          · simp [hy, eq_comm]
          · simp [hy]

/-- The sum of all target fiber masses is the total source weight. -/
theorem sum_finiteWeightedFiberMass_eq_totalWeight
    {Ω Target : Type*} [Fintype Ω] [Fintype Target] [DecidableEq Target]
    (w : Ω → ℝ) (π : Ω → Target) :
    (∑ y : Target, finiteWeightedFiberMass w π y) = finiteTotalWeight w := by
  classical
  have hpull :=
    finiteWeightedEventMass_pullback_eq_sum_fiberMass
      (w := w) (π := π) (Event := fun _ : Target => True)
  simpa [finiteWeightedEventMass, finiteTotalWeight] using hpull.symm

/--
If every point in a fiber has weight at most `L` and the fiber has size at most `K`, then the
fiber mass is at most `K * L`.
-/
theorem finiteWeightedFiberMass_le_card_mul_of_fiber_bound
    {Ω Target : Type*} [Fintype Ω] [DecidableEq Target]
    (w : Ω → ℝ) (π : Ω → Target) (y : Target)
    {K L : ℝ}
    (hcard :
      (((Finset.univ : Finset Ω).filter (fun x : Ω => π x = y)).card : ℝ) ≤ K)
    (hL_nonneg : 0 ≤ L)
    (hw_bound : ∀ x : Ω, π x = y → w x ≤ L) :
    finiteWeightedFiberMass w π y ≤ K * L := by
  classical
  rw [finiteWeightedFiberMass_eq_filter_sum]
  let fiber : Finset Ω := (Finset.univ.filter (fun x : Ω => π x = y))
  have hsum_le : fiber.sum w ≤ fiber.sum (fun _x => L) := by
    apply Finset.sum_le_sum
    intro x hx
    exact hw_bound x ((Finset.mem_filter.mp hx).2)
  have hconst : fiber.sum (fun _x => L) = (fiber.card : ℝ) * L := by
    simp [nsmul_eq_mul]
  calc
    ((Finset.univ : Finset Ω).filter (fun x : Ω => π x = y)).sum w
        = fiber.sum w := rfl
    _ ≤ fiber.sum (fun _x => L) := hsum_le
    _ = (fiber.card : ℝ) * L := hconst
    _ ≤ K * L := mul_le_mul_of_nonneg_right hcard hL_nonneg

/--
If the weighted marginal of `π : Ω → Target` is pointwise dominated by `D` times the uniform
target measure, then every pulled-back target event has weighted mass at most `D` times its
uniform target mass.
-/
theorem finiteWeightedPullbackEventMass_le_domination_mul_uniformMass
    {Ω Target : Type*} [Fintype Ω] [Fintype Target] [Nonempty Target]
    [DecidableEq Target]
    (w : Ω → ℝ) (π : Ω → Target)
    (Event : Target → Prop) [DecidablePred Event]
    {D : ℝ}
    (hdom :
      ∀ y : Target,
        finiteWeightedFiberMass w π y ≤ D / (Fintype.card Target : ℝ)) :
    finiteWeightedEventMass w (fun x : Ω => Event (π x)) ≤
      D * finitePredicateMass Event := by
  classical
  have hcard_pos : 0 < (Fintype.card Target : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty Target))
  rw [finiteWeightedEventMass_pullback_eq_sum_fiberMass]
  calc
    (∑ y : Target, if Event y then finiteWeightedFiberMass w π y else 0)
        ≤ ∑ y : Target, if Event y then D / (Fintype.card Target : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro y _
          by_cases hy : Event y
          · simp [hy, hdom y]
          · simp [hy]
    _ = D * finitePredicateMass Event := by
          unfold finitePredicateMass Probability.avg
          calc
            (∑ y : Target, if Event y then D / (Fintype.card Target : ℝ) else 0)
                = ∑ y : Target,
                    (D / (Fintype.card Target : ℝ)) *
                      (if Event y then (1 : ℝ) else 0) := by
                  apply Finset.sum_congr rfl
                  intro y _
                  by_cases hy : Event y <;> simp [hy]
            _ = D * ((∑ y : Target, if Event y then (1 : ℝ) else 0) /
                  (Fintype.card Target : ℝ)) := by
                  rw [← Finset.mul_sum]
                  field_simp [ne_of_gt hcard_pos]

/-- A finite average is bounded above by some value in the finite family. -/
theorem exists_avg_le
    {α : Type*} [Fintype α] [Nonempty α] (x : α → ℝ) :
    ∃ a : α, Probability.avg x ≤ x a := by
  classical
  rcases Finset.exists_max_image
      (s := (Finset.univ : Finset α)) (f := x) (h := Finset.univ_nonempty) with
    ⟨a, _ha, hmax⟩
  refine ⟨a, ?_⟩
  have hpoint : ∀ b : α, x b ≤ x a := fun b => hmax b (Finset.mem_univ b)
  have havg : Probability.avg x ≤ Probability.avg (fun _ : α => x a) :=
    finiteAvg_le_of_forall_le hpoint
  rw [finiteAvg_const] at havg
  exact havg

/-- Finite Bhattacharyya overlap of two nonnegative weights. -/
def finiteBhattacharyya {C : Type*} [Fintype C] (μ ν : C → ℝ) : ℝ :=
  ∑ c : C, Real.sqrt (μ c * ν c)

/-- Finite Bhattacharyya overlap is symmetric. -/
theorem finiteBhattacharyya_comm {C : Type*} [Fintype C] (μ ν : C → ℝ) :
    finiteBhattacharyya μ ν = finiteBhattacharyya ν μ := by
  unfold finiteBhattacharyya
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_comm]

/--
Finite Hellinger identity.  For probability weights `μ` and `ν`, the squared `L^2` distance
between square roots is exactly `2 * (1 - finiteBhattacharyya μ ν)`.
-/
theorem sum_sq_sqrt_sub_eq_two_mul_one_sub_bhattacharyya
    {C : Type*} [Fintype C]
    (μ ν : C → ℝ)
    (hμ_nonneg : ∀ c : C, 0 ≤ μ c)
    (hν_nonneg : ∀ c : C, 0 ≤ ν c)
    (hμ_sum : (∑ c : C, μ c) = 1)
    (hν_sum : (∑ c : C, ν c) = 1) :
    (∑ c : C, (Real.sqrt (μ c) - Real.sqrt (ν c)) ^ 2) =
      2 * (1 - finiteBhattacharyya μ ν) := by
  classical
  unfold finiteBhattacharyya
  have hpoint :
      ∀ c : C,
        (Real.sqrt (μ c) - Real.sqrt (ν c)) ^ 2 =
          μ c + ν c - 2 * Real.sqrt (μ c * ν c) := by
    intro c
    calc
      (Real.sqrt (μ c) - Real.sqrt (ν c)) ^ 2
          = (Real.sqrt (μ c)) ^ 2 + (Real.sqrt (ν c)) ^ 2 -
              2 * (Real.sqrt (μ c) * Real.sqrt (ν c)) := by
            ring
      _ = μ c + ν c - 2 * Real.sqrt (μ c * ν c) := by
            rw [Real.sq_sqrt (hμ_nonneg c), Real.sq_sqrt (hν_nonneg c),
              ← Real.sqrt_mul (hμ_nonneg c) (ν c)]
  calc
    (∑ c : C, (Real.sqrt (μ c) - Real.sqrt (ν c)) ^ 2)
        = ∑ c : C, (μ c + ν c - 2 * Real.sqrt (μ c * ν c)) := by
          apply Finset.sum_congr rfl
          intro c _
          exact hpoint c
    _ = (∑ c : C, μ c) + (∑ c : C, ν c) -
        2 * (∑ c : C, Real.sqrt (μ c * ν c)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * (1 - ∑ c : C, Real.sqrt (μ c * ν c)) := by
          rw [hμ_sum, hν_sum]
          ring

/--
If a nonnegative target mass is at least `h` at a core and the other side puts at most `h / 4`
there, then the squared Hellinger gap at that core is at least `h / 4`.
-/
theorem sqrt_sub_sq_ge_quarter_of_ge_of_le_quarter
    {A B h : ℝ}
    (hh : 0 < h)
    (hA : h ≤ A)
    (hB : B ≤ h / 4) :
    h / 4 ≤ (Real.sqrt A - Real.sqrt B) ^ 2 := by
  have hh_nonneg : 0 ≤ h := le_of_lt hh
  have hA_nonneg : 0 ≤ A := hh_nonneg.trans hA
  have hsqrtA : Real.sqrt h ≤ Real.sqrt A := Real.sqrt_le_sqrt hA
  have hsqrtB : Real.sqrt B ≤ Real.sqrt h / 2 := by
    have hsqrt : Real.sqrt B ≤ Real.sqrt (h / 4) := Real.sqrt_le_sqrt hB
    have hsqrt_four : Real.sqrt (h / 4) = Real.sqrt h / 2 := by
      rw [Real.sqrt_div hh_nonneg 4]
      have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
        norm_num
      rw [hsqrt4]
    rw [hsqrt_four] at hsqrt
    exact hsqrt
  have hbase_nonneg : 0 ≤ Real.sqrt h / 2 := by
    positivity
  have hdiff_nonneg : 0 ≤ Real.sqrt A - Real.sqrt B := by
    linarith
  have hdiff : Real.sqrt h / 2 ≤ Real.sqrt A - Real.sqrt B := by
    linarith
  have hsquares :
      (Real.sqrt h / 2) ^ 2 ≤ (Real.sqrt A - Real.sqrt B) ^ 2 := by
    exact (sq_le_sq₀ hbase_nonneg hdiff_nonneg).mpr hdiff
  have hbase_sq : (Real.sqrt h / 2) ^ 2 = h / 4 := by
    rw [div_pow, Real.sq_sqrt hh_nonneg]
    norm_num
  rw [← hbase_sq]
  exact hsquares

/--
An unsupported heavy atom on one side forces a definite Bhattacharyya deficit after pushing both
sides to the common core.

The parameter `K` is a real upper bound on the compatible fiber size on the `B` side.  The
threshold `h / (4 * K)` is the support heaviness cutoff.
-/
theorem finiteWeightedFiber_unsupported_core_imp_bhattacharyya_deficit
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (ρA : A → C) (ρB : B → C)
    (μ : A → ℝ) (ν : B → ℝ)
    (hμ_nonneg : ∀ a, 0 ≤ μ a)
    (hν_nonneg : ∀ b, 0 ≤ ν b)
    (hμ_sum : finiteTotalWeight μ = 1)
    (hν_sum : finiteTotalWeight ν = 1)
    {K h : ℝ}
    (hK : 0 < K)
    (hh : 0 < h)
    (hfiber_card :
      ∀ c : C,
        (((Finset.univ : Finset B).filter (fun b : B => ρB b = c)).card : ℝ) ≤ K)
    {a₀ : A}
    (hheavy : h ≤ μ a₀)
    (hunsupported : ∀ b : B, ρB b = ρA a₀ → ν b ≤ h / (4 * K)) :
    h / 8 ≤
      1 -
        finiteBhattacharyya
          (fun c : C => finiteWeightedFiberMass μ ρA c)
          (fun c : C => finiteWeightedFiberMass ν ρB c) := by
  classical
  let μbar : C → ℝ := fun c : C => finiteWeightedFiberMass μ ρA c
  let νbar : C → ℝ := fun c : C => finiteWeightedFiberMass ν ρB c
  let c₀ : C := ρA a₀
  have hμbar_nonneg : ∀ c : C, 0 ≤ μbar c := by
    intro c
    exact finiteWeightedFiberMass_nonneg_of_nonneg μ ρA c hμ_nonneg
  have hνbar_nonneg : ∀ c : C, 0 ≤ νbar c := by
    intro c
    exact finiteWeightedFiberMass_nonneg_of_nonneg ν ρB c hν_nonneg
  have hμbar_sum : (∑ c : C, μbar c) = 1 := by
    dsimp [μbar]
    rw [sum_finiteWeightedFiberMass_eq_totalWeight]
    exact hμ_sum
  have hνbar_sum : (∑ c : C, νbar c) = 1 := by
    dsimp [νbar]
    rw [sum_finiteWeightedFiberMass_eq_totalWeight]
    exact hν_sum
  have hμc : h ≤ μbar c₀ := by
    dsimp [μbar, c₀]
    exact hheavy.trans
      (finiteWeightedFiberMass_ge_atom_of_nonneg μ ρA hμ_nonneg rfl)
  let ℓ : ℝ := h / (4 * K)
  have hℓ_nonneg : 0 ≤ ℓ := by
    dsimp [ℓ]
    positivity
  have hνc : νbar c₀ ≤ h / 4 := by
    have hle :
        finiteWeightedFiberMass ν ρB c₀ ≤ K * ℓ :=
      finiteWeightedFiberMass_le_card_mul_of_fiber_bound
        (w := ν) (π := ρB) (y := c₀)
        (hcard := hfiber_card c₀)
        (hL_nonneg := hℓ_nonneg)
        (hw_bound := fun b hb => hunsupported b hb)
    have hKℓ : K * ℓ = h / 4 := by
      dsimp [ℓ]
      field_simp [ne_of_gt hK]
    dsimp [νbar]
    exact hle.trans_eq hKℓ
  have hpoint :
      h / 4 ≤ (Real.sqrt (μbar c₀) - Real.sqrt (νbar c₀)) ^ 2 :=
    sqrt_sub_sq_ge_quarter_of_ge_of_le_quarter
      (hh := hh) (hA := hμc) (hB := hνc)
  have hsum_lower :
      h / 4 ≤
        ∑ c : C, (Real.sqrt (μbar c) - Real.sqrt (νbar c)) ^ 2 := by
    have hterm_le_sum :
        (Real.sqrt (μbar c₀) - Real.sqrt (νbar c₀)) ^ 2 ≤
          ∑ c : C, (Real.sqrt (μbar c) - Real.sqrt (νbar c)) ^ 2 := by
      exact Finset.single_le_sum
        (fun c _ => sq_nonneg (Real.sqrt (μbar c) - Real.sqrt (νbar c)))
        (Finset.mem_univ c₀)
    exact hpoint.trans hterm_le_sum
  have hid :
      (∑ c : C, (Real.sqrt (μbar c) - Real.sqrt (νbar c)) ^ 2) =
        2 * (1 - finiteBhattacharyya μbar νbar) :=
    sum_sq_sqrt_sub_eq_two_mul_one_sub_bhattacharyya
      μbar νbar hμbar_nonneg hνbar_nonneg hμbar_sum hνbar_sum
  have htwo :
      h / 4 ≤ 2 * (1 - finiteBhattacharyya μbar νbar) := by
    rw [← hid]
    exact hsum_lower
  dsimp [μbar, νbar] at htwo ⊢
  nlinarith

/--
Reverse-direction form of `finiteWeightedFiber_unsupported_core_imp_bhattacharyya_deficit`.
An unsupported heavy atom on the second side gives the same `h / 8` deficit.
-/
theorem finiteWeightedFiber_reverseUnsupported_core_imp_bhattacharyya_deficit
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (ρA : A → C) (ρB : B → C)
    (μ : A → ℝ) (ν : B → ℝ)
    (hμ_nonneg : ∀ a, 0 ≤ μ a)
    (hν_nonneg : ∀ b, 0 ≤ ν b)
    (hμ_sum : finiteTotalWeight μ = 1)
    (hν_sum : finiteTotalWeight ν = 1)
    {K h : ℝ}
    (hK : 0 < K)
    (hh : 0 < h)
    (hfiber_card :
      ∀ c : C,
        (((Finset.univ : Finset A).filter (fun a : A => ρA a = c)).card : ℝ) ≤ K)
    {b₀ : B}
    (hheavy : h ≤ ν b₀)
    (hunsupported : ∀ a : A, ρA a = ρB b₀ → μ a ≤ h / (4 * K)) :
    h / 8 ≤
      1 -
        finiteBhattacharyya
          (fun c : C => finiteWeightedFiberMass μ ρA c)
          (fun c : C => finiteWeightedFiberMass ν ρB c) := by
  classical
  have hswap :=
    finiteWeightedFiber_unsupported_core_imp_bhattacharyya_deficit
      (ρA := ρB) (ρB := ρA) (μ := ν) (ν := μ)
      (hμ_nonneg := hν_nonneg)
      (hν_nonneg := hμ_nonneg)
      (hμ_sum := hν_sum)
      (hν_sum := hμ_sum)
      (K := K) (h := h)
      (hK := hK)
      (hh := hh)
      (hfiber_card := hfiber_card)
      (a₀ := b₀)
      (hheavy := hheavy)
      (hunsupported := hunsupported)
  simpa [finiteBhattacharyya_comm] using hswap

/--
Two-sided unsupported-core form: if either side has an unsupported heavy atom, the common-core
Bhattacharyya overlap loses at least `h / 8`.  This records the no-extra-factor observation from
the low-density notes.
-/
theorem finiteWeightedFiber_eitherUnsupported_core_imp_bhattacharyya_deficit
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (ρA : A → C) (ρB : B → C)
    (μ : A → ℝ) (ν : B → ℝ)
    (hμ_nonneg : ∀ a, 0 ≤ μ a)
    (hν_nonneg : ∀ b, 0 ≤ ν b)
    (hμ_sum : finiteTotalWeight μ = 1)
    (hν_sum : finiteTotalWeight ν = 1)
    {K h : ℝ}
    (hK : 0 < K)
    (hh : 0 < h)
    (hfiberA_card :
      ∀ c : C,
        (((Finset.univ : Finset A).filter (fun a : A => ρA a = c)).card : ℝ) ≤ K)
    (hfiberB_card :
      ∀ c : C,
        (((Finset.univ : Finset B).filter (fun b : B => ρB b = c)).card : ℝ) ≤ K)
    (hfail :
      (∃ a₀ : A,
        h ≤ μ a₀ ∧ ∀ b : B, ρB b = ρA a₀ → ν b ≤ h / (4 * K)) ∨
      (∃ b₀ : B,
        h ≤ ν b₀ ∧ ∀ a : A, ρA a = ρB b₀ → μ a ≤ h / (4 * K))) :
    h / 8 ≤
      1 -
        finiteBhattacharyya
          (fun c : C => finiteWeightedFiberMass μ ρA c)
          (fun c : C => finiteWeightedFiberMass ν ρB c) := by
  classical
  rcases hfail with ⟨a₀, hheavy, hunsupported⟩ | ⟨b₀, hheavy, hunsupported⟩
  · exact finiteWeightedFiber_unsupported_core_imp_bhattacharyya_deficit
      (ρA := ρA) (ρB := ρB) (μ := μ) (ν := ν)
      (hμ_nonneg := hμ_nonneg)
      (hν_nonneg := hν_nonneg)
      (hμ_sum := hμ_sum)
      (hν_sum := hν_sum)
      (hK := hK)
      (hh := hh)
      (hfiber_card := hfiberB_card)
      (a₀ := a₀)
      (hheavy := hheavy)
      (hunsupported := hunsupported)
  · exact finiteWeightedFiber_reverseUnsupported_core_imp_bhattacharyya_deficit
      (ρA := ρA) (ρB := ρB) (μ := μ) (ν := ν)
      (hμ_nonneg := hμ_nonneg)
      (hν_nonneg := hν_nonneg)
      (hμ_sum := hμ_sum)
      (hν_sum := hν_sum)
      (hK := hK)
      (hh := hh)
      (hfiber_card := hfiberA_card)
      (b₀ := b₀)
      (hheavy := hheavy)
      (hunsupported := hunsupported)

/--
Two distinct coordinates of a uniform finite dependent product are independent.  This is the
counting primitive behind the deterministic selector reduction.
-/
theorem pi_eval_pair_indicator_avg_eq_inv_card_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]
    [∀ i, DecidableEq (β i)]
    {i j : ι} (hij : i ≠ j) (a : β i) (b : β j) :
    Probability.avg (fun f : ∀ x : ι, β x =>
        if f i = a ∧ f j = b then (1 : ℝ) else 0) =
      1 / ((Fintype.card (β i) : ℝ) * (Fintype.card (β j) : ℝ)) := by
  classical
  let RestIndex : Type _ := {x : ι // x ≠ i ∧ x ≠ j}
  let RestFns : Type _ := ∀ x : RestIndex, β x.1
  let fixedEquiv :
      {f : (∀ x : ι, β x) // f i = a ∧ f j = b} ≃ RestFns :=
  {
    toFun := fun f x => f.1 x.1
    invFun := fun g =>
      ⟨fun x =>
          if hi : x = i then
            by
              subst x
              exact a
          else if hj : x = j then
            by
              subst x
              exact b
          else
            g ⟨x, hi, hj⟩,
        by
          constructor
          · simp
          · have hji : j ≠ i := fun h => hij h.symm
            simp [hji]⟩
    left_inv := by
      intro f
      ext x
      by_cases hi : x = i
      · subst x
        simp [f.2.1]
      · by_cases hj : x = j
        · subst x
          have hji : j ≠ i := fun h => hij h.symm
          simp [hji, f.2.2]
        · simp [hi, hj]
    right_inv := by
      intro g
      ext x
      have hi : x.1 ≠ i := x.2.1
      have hj : x.1 ≠ j := x.2.2
      have hx : (⟨x.1, hi, hj⟩ : RestIndex) = x := by
        ext
        rfl
      simp [hi, hj]
      cases hx
      rfl
  }
  let fullEquiv : (∀ x : ι, β x) ≃ β i × β j × RestFns :=
  {
    toFun := fun f => (f i, f j, fun x : RestIndex => f x.1)
    invFun := fun data x =>
      if hi : x = i then
        by
          subst x
          exact data.1
      else if hj : x = j then
        by
          subst x
          exact data.2.1
      else
        data.2.2 ⟨x, hi, hj⟩
    left_inv := by
      intro f
      ext x
      by_cases hi : x = i
      · subst x
        simp
      · by_cases hj : x = j
        · subst x
          have hji : j ≠ i := fun h => hij h.symm
          simp [hji]
        · simp [hi, hj]
    right_inv := by
      intro data
      ext x
      · simp
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hji]
      · have hi : x.1 ≠ i := x.2.1
        have hj : x.1 ≠ j := x.2.2
        have hx : (⟨x.1, hi, hj⟩ : RestIndex) = x := by
          ext
          rfl
        simp [hi, hj]
        cases hx
        rfl
  }
  have hfilter_card :
      ((Finset.univ : Finset (∀ x : ι, β x)).filter
          (fun f => f i = a ∧ f j = b)).card =
        Fintype.card RestFns := by
    rw [← Fintype.card_subtype (p := fun f : ∀ x : ι, β x => f i = a ∧ f j = b)]
    exact Fintype.card_congr fixedEquiv
  have hfull_card :
      Fintype.card (∀ x : ι, β x) =
        Fintype.card (β i) * Fintype.card (β j) * Fintype.card RestFns := by
    calc
      Fintype.card (∀ x : ι, β x)
          = Fintype.card (β i × β j × RestFns) := Fintype.card_congr fullEquiv
      _ = Fintype.card (β i) * Fintype.card (β j) * Fintype.card RestFns := by
          simp [Fintype.card_prod, Nat.mul_assoc]
  have hci_ne : (Fintype.card (β i) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (β i) ≠ 0)
  have hcj_ne : (Fintype.card (β j) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (β j) ≠ 0)
  have hrest_ne : (Fintype.card RestFns : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card RestFns ≠ 0)
  rw [Probability.avg_dite_indicator (P := fun f : ∀ x : ι, β x => f i = a ∧ f j = b)]
  rw [hfilter_card, hfull_card]
  norm_num [Nat.cast_mul]
  field_simp [hci_ne, hcj_ne, hrest_ne]

/--
If every edge with list agreement has some compatible candidate pair, then one deterministic
selector realizes at least a `1 / M^2` fraction of that list-agreement mass.
-/
theorem exists_dependentSelector_pairAgreement_ge_listAgreement_div_sq
    {Patch Edge : Type*} [Fintype Patch] [DecidableEq Patch] [Fintype Edge] [Nonempty Edge]
    (left right : Edge → Patch)
    (hdistinct : ∀ e : Edge, left e ≠ right e)
    (Cand : Patch → Type*) [∀ p, Fintype (Cand p)] [∀ p, Nonempty (Cand p)]
    [∀ p, DecidableEq (Cand p)]
    {M : ℕ}
    (hcard : ∀ p : Patch, Fintype.card (Cand p) ≤ M)
    (R : ∀ e : Edge, Cand (left e) → Cand (right e) → Prop)
    [∀ e a b, Decidable (R e a b)] :
    ∃ f : ∀ p : Patch, Cand p,
      Probability.avg (fun e : Edge =>
          if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0) ≥
        Probability.avg (fun e : Edge =>
            if ∃ a : Cand (left e), ∃ b : Cand (right e), R e a b
            then (1 : ℝ) else 0) / (M : ℝ) ^ 2 := by
  classical
  let Selector : Type _ := ∀ p : Patch, Cand p
  let Good : Edge → Prop :=
    fun e => ∃ a : Cand (left e), ∃ b : Cand (right e), R e a b
  let c : ℝ := 1 / (M : ℝ) ^ 2
  have hMpos_nat : 0 < M := by
    rcases (inferInstance : Nonempty Edge) with ⟨e⟩
    exact lt_of_lt_of_le (Fintype.card_pos_iff.mpr inferInstance) (hcard (left e))
  have hMpos : 0 < (M : ℝ) := by
    exact_mod_cast hMpos_nat
  have hpoint :
      ∀ e : Edge,
        (if Good e then c else 0) ≤
          Probability.avg (fun f : Selector =>
            if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0) := by
    intro e
    by_cases hgood : Good e
    · have hgood_prop : Good e := hgood
      rcases hgood with ⟨a, b, hab⟩
      have hfixed_avg :=
        pi_eval_pair_indicator_avg_eq_inv_card_mul
          (β := Cand) (hdistinct e) a b
      have hfixed_le :
          Probability.avg (fun f : Selector =>
              if f (left e) = a ∧ f (right e) = b then (1 : ℝ) else 0) ≤
            Probability.avg (fun f : Selector =>
              if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0) := by
        apply finiteAvg_le_of_forall_le
        intro f
        by_cases hf : f (left e) = a ∧ f (right e) = b
        · have hR : R e (f (left e)) (f (right e)) := by
            rw [hf.1, hf.2]
            exact hab
          simp [hf, hab]
        · by_cases hR : R e (f (left e)) (f (right e))
          · simp [hf, hR]
          · simp [hf, hR]
      have hci_pos : 0 < (Fintype.card (Cand (left e)) : ℝ) := by
        exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
          0 < Fintype.card (Cand (left e)))
      have hcj_pos : 0 < (Fintype.card (Cand (right e)) : ℝ) := by
        exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
          0 < Fintype.card (Cand (right e)))
      have hci_le : (Fintype.card (Cand (left e)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hcard (left e)
      have hcj_le : (Fintype.card (Cand (right e)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hcard (right e)
      have hprod_le :
          (Fintype.card (Cand (left e)) : ℝ) *
              (Fintype.card (Cand (right e)) : ℝ) ≤
            (M : ℝ) ^ 2 := by
        nlinarith
      have hprod_pos :
          0 < (Fintype.card (Cand (left e)) : ℝ) *
              (Fintype.card (Cand (right e)) : ℝ) := by
        positivity
      have hM_sq_pos : 0 < (M : ℝ) ^ 2 := by
        positivity
      have hinv :
          c ≤ 1 /
            ((Fintype.card (Cand (left e)) : ℝ) *
              (Fintype.card (Cand (right e)) : ℝ)) := by
        dsimp [c]
        rw [div_le_div_iff₀ hM_sq_pos hprod_pos]
        nlinarith
      calc
        (if Good e then c else 0)
            = c := by simp [Good, hgood_prop]
        _ ≤ 1 /
            ((Fintype.card (Cand (left e)) : ℝ) *
              (Fintype.card (Cand (right e)) : ℝ)) := hinv
        _ = Probability.avg (fun f : Selector =>
              if f (left e) = a ∧ f (right e) = b then (1 : ℝ) else 0) :=
            hfixed_avg.symm
        _ ≤ Probability.avg (fun f : Selector =>
              if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0) :=
            hfixed_le
    · have hnonneg :
          0 ≤ Probability.avg (fun f : Selector =>
            if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0) := by
        exact finiteAvg_indicator_nonneg
          (fun f : Selector => R e (f (left e)) (f (right e)))
      simp [Good, hgood, hnonneg]
  have havg_edges :
      Probability.avg (fun e : Edge => if Good e then c else 0) ≤
        Probability.avg (fun e : Edge =>
          Probability.avg (fun f : Selector =>
            if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0)) :=
    finiteAvg_le_of_forall_le hpoint
  have hleft :
      Probability.avg (fun e : Edge => if Good e then c else 0) =
        c * Probability.avg (fun e : Edge => if Good e then (1 : ℝ) else 0) := by
    calc
      Probability.avg (fun e : Edge => if Good e then c else 0)
          = Probability.avg (fun e : Edge => c * (if Good e then (1 : ℝ) else 0)) := by
            apply Probability.avg_eq_of_const
            intro e
            by_cases he : Good e <;> simp [he, c]
      _ = c * Probability.avg (fun e : Edge => if Good e then (1 : ℝ) else 0) := by
            rw [Probability.avg_mul_left]
  have hcomm :
      Probability.avg (fun e : Edge =>
          Probability.avg (fun f : Selector =>
            if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0)) =
        Probability.avg (fun f : Selector =>
          Probability.avg (fun e : Edge =>
            if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0)) :=
    Probability.avg_avg_comm (fun e : Edge => fun f : Selector =>
      if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0)
  have havg_selectors :
      c * Probability.avg (fun e : Edge => if Good e then (1 : ℝ) else 0) ≤
        Probability.avg (fun f : Selector =>
          Probability.avg (fun e : Edge =>
            if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0)) := by
    rw [← hleft, ← hcomm]
    exact havg_edges
  obtain ⟨f, hf⟩ := exists_avg_le (fun f : Selector =>
    Probability.avg (fun e : Edge =>
      if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0))
  refine ⟨f, ?_⟩
  calc
    Probability.avg (fun e : Edge =>
        if ∃ a : Cand (left e), ∃ b : Cand (right e), R e a b
        then (1 : ℝ) else 0) / (M : ℝ) ^ 2
        = c * Probability.avg (fun e : Edge => if Good e then (1 : ℝ) else 0) := by
          dsimp [c, Good]
          ring
    _ ≤ Probability.avg (fun f : Selector =>
          Probability.avg (fun e : Edge =>
            if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0)) :=
          havg_selectors
    _ ≤ Probability.avg (fun e : Edge =>
          if R e (f (left e)) (f (right e)) then (1 : ℝ) else 0) := hf

/--
Reverse averaging: if a real-valued statistic is at most `1` everywhere, at most `t` outside a
good set, and has average at least `β`, then the good set has mass at least
`(β - t) / (1 - t)`.
-/
theorem predicateMass_ge_of_avg_ge_of_bad_le
    {α : Type*} [Fintype α] [Nonempty α]
    (x : α → ℝ) (Good : α → Prop) [DecidablePred Good]
    {β t : ℝ}
    (ht : t < 1)
    (hx_le_one : ∀ a, x a ≤ 1)
    (hbad : ∀ a, ¬ Good a → x a ≤ t)
    (havg : β ≤ Probability.avg x) :
    (β - t) / (1 - t) ≤
      Probability.avg (fun a : α => if Good a then (1 : ℝ) else 0) := by
  classical
  let ind : α → ℝ := fun a => if Good a then (1 : ℝ) else 0
  have hpoint : ∀ a, x a ≤ t + (1 - t) * ind a := by
    intro a
    by_cases ha : Good a
    · have htarget : t + (1 - t) * ind a = 1 := by
        simp [ind, ha]
      rw [htarget]
      exact hx_le_one a
    · have htarget : t + (1 - t) * ind a = t := by
        simp [ind, ha]
      rw [htarget]
      exact hbad a ha
  have havg_le :
      Probability.avg x ≤ Probability.avg (fun a : α => t + (1 - t) * ind a) :=
    finiteAvg_le_of_forall_le hpoint
  have haffine :
      Probability.avg (fun a : α => t + (1 - t) * ind a) =
        t + (1 - t) *
          Probability.avg (fun a : α => if Good a then (1 : ℝ) else 0) := by
    calc
      Probability.avg (fun a : α => t + (1 - t) * ind a)
          = Probability.avg (fun a : α => t + ind a * (1 - t)) := by
              apply Probability.avg_eq_of_const
              intro a
              ring
      _ = Probability.avg (fun _ : α => t) + Probability.avg (fun a : α => ind a * (1 - t)) := by
            rw [finiteAvg_add]
      _ = t + Probability.avg ind * (1 - t) := by
            rw [finiteAvg_const, finiteAvg_mul_const]
      _ = t + (1 - t) *
          Probability.avg (fun a : α => if Good a then (1 : ℝ) else 0) := by
            simp [ind]
            ring
  have hβ :
      β ≤ t + (1 - t) *
        Probability.avg (fun a : α => if Good a then (1 : ℝ) else 0) := by
    exact havg.trans (havg_le.trans_eq haffine)
  have hpos : 0 < 1 - t := by
    linarith
  rw [div_le_iff₀ hpos]
  nlinarith

/--
Incidence-count form of reverse averaging.

If every patch has exactly `N` faces and every bad patch has at most `L` good faces, then an
average good-face density lower bound forces a patch-good mass lower bound with threshold `L/N`.
-/
theorem predicateMass_ge_of_avg_incidenceDensity_ge_of_bad_face_card_le
    {Patch : Type*} [Fintype Patch] [Nonempty Patch]
    (Face : Patch → Type*) [∀ p, Fintype (Face p)] [∀ p, Nonempty (Face p)]
    [∀ p, DecidableEq (Face p)]
    (FaceGood : ∀ p, Face p → Prop) [∀ p, DecidablePred (FaceGood p)]
    (PatchGood : Patch → Prop) [DecidablePred PatchGood]
    {β : ℝ} {L N : ℕ}
    (hNpos : 0 < N)
    (hface_card : ∀ p : Patch, Fintype.card (Face p) = N)
    (hbad_card :
      ∀ p : Patch, ¬ PatchGood p →
        ((Finset.univ : Finset (Face p)).filter (FaceGood p)).card ≤ L)
    (hthreshold : (L : ℝ) / (N : ℝ) < 1)
    (havg : β ≤ Probability.avg (fun p : Patch => incidenceDensity Face FaceGood p)) :
    (β - (L : ℝ) / (N : ℝ)) / (1 - (L : ℝ) / (N : ℝ)) ≤
      Probability.avg (fun p : Patch => if PatchGood p then (1 : ℝ) else 0) := by
  classical
  apply predicateMass_ge_of_avg_ge_of_bad_le
    (x := fun p : Patch => incidenceDensity Face FaceGood p)
    (Good := PatchGood)
    (β := β)
    (t := (L : ℝ) / (N : ℝ))
  · exact hthreshold
  · exact incidenceDensity_le_one Face FaceGood
  · intro p hp
    unfold incidenceDensity
    rw [Probability.avg_dite_indicator]
    rw [hface_card p]
    have hnum : (((Finset.univ : Finset (Face p)).filter (FaceGood p)).card : ℝ) ≤
        (L : ℝ) := by
      exact_mod_cast hbad_card p hp
    exact div_le_div_of_nonneg_right hnum (by positivity)
  · exact havg

/--
Finite deficit conversion for the low-density cover route.

If a consistency score `V e` is bounded by `τ + (1 - τ) * H e`, its average is at least
`1 - ε`, and every cover-failing edge has Bhattacharyya deficit at least `h / 8`, then the
cover-failing edge mass is at most `8ε / (h(1 - τ))`.
-/
theorem coverFailureMass_le_of_consistency_bhattacharyya
    {Edge : Type*} [Fintype Edge] [Nonempty Edge]
    (V H : Edge → ℝ) (CoverFail : Edge → Prop) [DecidablePred CoverFail]
    {τ ε h : ℝ}
    (hτ : τ < 1)
    (hh : 0 < h)
    (hH_le_one : ∀ e, H e ≤ 1)
    (hVH : ∀ e, V e ≤ τ + (1 - τ) * H e)
    (havgV : 1 - ε ≤ Probability.avg V)
    (hfail : ∀ e, CoverFail e → h / 8 ≤ 1 - H e) :
    Probability.avg (fun e : Edge => if CoverFail e then (1 : ℝ) else 0) ≤
      8 * ε / (h * (1 - τ)) := by
  classical
  let failInd : Edge → ℝ := fun e => if CoverFail e then (1 : ℝ) else 0
  let deficit : Edge → ℝ := fun e => 1 - H e
  have hτpos : 0 < 1 - τ := by
    linarith
  have hdef_nonneg : ∀ e, 0 ≤ deficit e := by
    intro e
    dsimp [deficit]
    linarith [hH_le_one e]
  have hfail_point : ∀ e, failInd e * (h / 8) ≤ deficit e := by
    intro e
    by_cases he : CoverFail e
    · simp [failInd, deficit, he]
      exact hfail e he
    · simp [failInd, he, hdef_nonneg e]
  have hfail_avg :
      Probability.avg failInd * (h / 8) ≤ Probability.avg deficit := by
    have hle :
        Probability.avg (fun e : Edge => failInd e * (h / 8)) ≤ Probability.avg deficit :=
      finiteAvg_le_of_forall_le hfail_point
    rwa [finiteAvg_mul_const] at hle
  have hV_upper :
      Probability.avg V ≤ τ + (1 - τ) * Probability.avg H := by
    have hle :
        Probability.avg V ≤ Probability.avg (fun e : Edge => τ + (1 - τ) * H e) :=
      finiteAvg_le_of_forall_le hVH
    have haffine :
        Probability.avg (fun e : Edge => τ + (1 - τ) * H e) =
          τ + (1 - τ) * Probability.avg H := by
      calc
        Probability.avg (fun e : Edge => τ + (1 - τ) * H e)
            = Probability.avg (fun e : Edge => τ + H e * (1 - τ)) := by
                apply Probability.avg_eq_of_const
                intro e
                ring
        _ = Probability.avg (fun _ : Edge => τ) + Probability.avg (fun e : Edge => H e * (1 - τ)) := by
              rw [finiteAvg_add]
        _ = τ + Probability.avg H * (1 - τ) := by
              rw [finiteAvg_const, finiteAvg_mul_const]
        _ = τ + (1 - τ) * Probability.avg H := by
              ring
    exact hle.trans_eq haffine
  have hdef_avg :
      Probability.avg deficit = 1 - Probability.avg H := by
    calc
      Probability.avg deficit
          = Probability.avg (fun e : Edge => H e * (-1) + 1) := by
              apply Probability.avg_eq_of_const
              intro e
              dsimp [deficit]
              ring
      _ = Probability.avg (fun e : Edge => H e * (-1)) + Probability.avg (fun _ : Edge => 1) := by
            rw [finiteAvg_add]
      _ = Probability.avg H * (-1) + 1 := by
            rw [finiteAvg_mul_const, finiteAvg_const]
      _ = 1 - Probability.avg H := by
            ring
  have hdef_weighted : (1 - τ) * Probability.avg deficit ≤ ε := by
    rw [hdef_avg]
    nlinarith [havgV, hV_upper]
  have hcombined : (1 - τ) * (Probability.avg failInd * (h / 8)) ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_left hfail_avg (le_of_lt hτpos)
    exact hmul.trans hdef_weighted
  have hden_pos : 0 < h * (1 - τ) := mul_pos hh hτpos
  rw [le_div_iff₀ hden_pos]
  nlinarith

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
