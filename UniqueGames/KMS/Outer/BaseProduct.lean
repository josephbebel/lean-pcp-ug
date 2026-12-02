import UniqueGames.KMS.Outer.Repetition
import UniqueGames.KMS.Outer.Soundness
import Probability.FDist.Equiv

/-!
# One-equation factorization of the point-list payload law

For a fixed equation tuple `U`, the Khot–Minzer–Safra (KMS) outer verifier chooses, for each
equation `e ∈ U`, either to keep `e` whole or to single out one of its variables (with the
`β`-biased weights `stepWeight`), and then draws a uniform list of `q` points in the coordinate
space of the retained variables of `e`. This file shows that this law, `localPointPayloadDist`, is
the pushforward of the product over `e ∈ U` of the one-equation laws `singlePointPayloadDist`
(`localPointPayloadDist_eq_coordinateProduct_map`). The payload types stay indexed by the
retained variable sets; the only transport is the equivalence `coordinatePayloadEquiv` between
the sigma-type payload and its coordinatewise presentation.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open scoped BigOperators

open ConstantRegime
open DKKMS
open UniqueGames.DKKMS.ThreeLin Boolean

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-- The restriction that singles out `o` at the equation `e` and keeps every other equation
whole. -/
def singleRestriction (e : E) (o : Option ι) : Restriction ι E :=
  fun f => if f = e then o else none

omit [DecidableEq ι] [Fintype ι] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
@[simp] theorem singleRestriction_apply_self (e : E) (o : Option ι) :
    singleRestriction e o e = o := by
  simp [singleRestriction]

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem keptVars_single_eq
    {inst : ThreeLin ι E} {U : Finset E} (p : RestrictionType U)
    {e : E} (he : e ∈ U) :
      keptVars inst (toRestriction U p) e =
      keptVars inst (singleRestriction e (p e he)) e := by
  unfold keptVars
  rw [toRestriction_mem he]
  simp [singleRestriction]

/-- The local payload for one equation: its restriction choice and its local point list. -/
abbrev SinglePointPayload (inst : ThreeLin ι E) (q : ℕ) (e : E) :=
  Σ o : Option ι, PointAdvice ι q (keptVars inst (singleRestriction e o) e)

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The one-equation payload law: the restriction choice `o` with weight `stepWeight inst β e o`,
followed by a uniform list of `q` points in the coordinate space of the retained variables. -/
def singlePointPayloadDist
    (inst : ThreeLin ι E) (β : ℝ) (q : ℕ) (e : E)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Probability.FDist (SinglePointPayload inst q e) where
  p := fun z =>
    Real.toNNReal (stepWeight inst β e z.1) *
      (Probability.FDist.uniform
        (PointAdvice ι q (keptVars inst (singleRestriction e z.1) e))).p z.2
  mass_one := by
    classical
    apply NNReal.eq
    simp only [NNReal.coe_sum, NNReal.coe_mul]
    calc
      (∑ z : SinglePointPayload inst q e,
          (Real.toNNReal (stepWeight inst β e z.1) : ℝ) *
            ((Probability.FDist.uniform
              (PointAdvice ι q (keptVars inst (singleRestriction e z.1) e))).p z.2 : ℝ)) =
          ∑ o : Option ι,
            ∑ xs : PointAdvice ι q (keptVars inst (singleRestriction e o) e),
              (Real.toNNReal (stepWeight inst β e o) : ℝ) *
                ((Probability.FDist.uniform
                  (PointAdvice ι q (keptVars inst (singleRestriction e o) e))).p xs : ℝ) := by
        rw [Fintype.sum_sigma]
      _ = ∑ o : Option ι,
          (Real.toNNReal (stepWeight inst β e o) : ℝ) *
            ∑ xs : PointAdvice ι q (keptVars inst (singleRestriction e o) e),
              ((Probability.FDist.uniform
                (PointAdvice ι q (keptVars inst (singleRestriction e o) e))).p xs : ℝ) := by
        apply Finset.sum_congr rfl
        intro o _
        rw [Finset.mul_sum]
      _ = ∑ o : Option ι, (Real.toNNReal (stepWeight inst β e o) : ℝ) := by
        apply Finset.sum_congr rfl
        intro o _
        have hmass :=
          (Probability.FDist.uniform
            (PointAdvice ι q (keptVars inst (singleRestriction e o) e))).mass_one
        have hmassReal :
            (∑ xs : PointAdvice ι q (keptVars inst (singleRestriction e o) e),
              ((Probability.FDist.uniform
                (PointAdvice ι q (keptVars inst (singleRestriction e o) e))).p xs : ℝ)) = 1 := by
          exact_mod_cast hmass
        rw [hmassReal]
        ring
      _ = ∑ o : Option ι, stepWeight inst β e o := by
        apply Finset.sum_congr rfl
        intro o _
        rw [Real.coe_toNNReal _ (stepWeight_nonneg hβ0 hβ1 e o)]
      _ = 1 := sum_stepWeight inst β e

/-- The product of one-equation payloads over a fixed equation carrier. -/
abbrev CoordinatePointPayload (inst : ThreeLin ι E) (q : ℕ) (U : Finset E) :=
  ∀ e : (U : Set E), SinglePointPayload inst q e

/-- Repackage a coordinatewise payload as a dependent local payload `LocalPointPayload`. -/
def coordinatePayloadToLocal
    {inst : ThreeLin ι E} {q : ℕ} {U : Finset E}
    (z : CoordinatePointPayload inst q U) : LocalPointPayload inst q U := by
  let p : RestrictionType U := fun e he => (z ⟨e, he⟩).1
  refine ⟨p, fun e => ?_⟩
  have hkept : keptVars inst (toRestriction U p) e.1 =
      keptVars inst (singleRestriction e.1 (z e).1) e.1 := by
    simpa [p] using (keptVars_single_eq (inst := inst) p e.2)
  exact cast (congrArg (PointAdvice ι q) hkept.symm) (z e).2

/-- Recover the coordinatewise payload from a dependent local payload. -/
def localPayloadToCoordinate
    {inst : ThreeLin ι E} {q : ℕ} {U : Finset E}
    (z : LocalPointPayload inst q U) : CoordinatePointPayload inst q U :=
  fun e => by
    have hkept : keptVars inst (toRestriction U z.1) e.1 =
        keptVars inst (singleRestriction e.1 (z.1 e.1 e.2)) e.1 :=
      keptVars_single_eq (inst := inst) z.1 e.2
    exact ⟨z.1 e.1 e.2, cast (congrArg (PointAdvice ι q) hkept) (z.2 e)⟩

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem pointAdvice_cast_roundtrip
    {A B : Finset ι} {q : ℕ} (h : A = B)
    (x : PointAdvice ι q B) :
    cast (congrArg (PointAdvice ι q) h)
        (cast (congrArg (PointAdvice ι q) h.symm) x) = x := by
  cases h
  rfl

/-- Coordinatewise payloads over `U` are equivalent to dependent local payloads over `U`. -/
def coordinatePayloadEquiv
    {inst : ThreeLin ι E} {q : ℕ} {U : Finset E} :
    CoordinatePointPayload inst q U ≃ LocalPointPayload inst q U where
  toFun := coordinatePayloadToLocal
  invFun := localPayloadToCoordinate
  left_inv := by
    intro z
    funext e
    apply Sigma.ext
    · rfl
    · simp [coordinatePayloadToLocal, localPayloadToCoordinate]
  right_inv := by
    rintro ⟨p, xs⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      funext e
      let hkept : keptVars inst (toRestriction U p) e.1 =
          keptVars inst (singleRestriction e.1 (p e.1 e.2)) e.1 :=
        keptVars_single_eq (inst := inst) p e.2
      change cast (congrArg (PointAdvice ι q) hkept.symm)
          (cast (congrArg (PointAdvice ι q) hkept) (xs e)) = xs e
      exact pointAdvice_cast_roundtrip hkept.symm (xs e)

omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The fixed-tuple payload law is the pushforward of the product of the one-equation laws
under `coordinatePayloadEquiv`. -/
theorem localPointPayloadDist_eq_coordinateProduct_map
    (inst : ThreeLin ι E) (β : ℝ) (q : ℕ) (U : Finset E)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    localPointPayloadDist inst β q U hβ0 hβ1 =
      (Probability.FDist.pi
        (fun e : (U : Set E) =>
          singlePointPayloadDist inst β q e hβ0 hβ1)).map
        (coordinatePayloadEquiv (inst := inst) (q := q) (U := U)) := by
  apply Probability.FDist.ext
  intro z
  rw [Probability.FDist.map_equiv_apply]
  rw [Probability.FDist.pi_apply]
  apply NNReal.eq
  simp only [NNReal.coe_prod]
  simp only [localPointPayloadDist, singlePointPayloadDist,
    Probability.FDist.pi_apply, NNReal.coe_mul, NNReal.coe_prod]
  rw [Real.coe_toNNReal _ (restrictionWeight_nonneg hβ0 hβ1 U z.1)]
  have hweight :
      restrictionWeight inst β U z.1 =
        ∏ e : (U : Set E), stepWeight inst β e.1 (z.1 e.1 e.2) := by
    unfold restrictionWeight
    rw [← Finset.univ_eq_attach]
    rfl
  rw [hweight]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have hcoord :
      ((coordinatePayloadEquiv (inst := inst) (q := q) (U := U)).symm z e).1 =
        z.1 e.1 e.2 := by
    rfl
  have hkept : keptVars inst (toRestriction U z.1) e.1 =
      keptVars inst (singleRestriction e.1
        (((coordinatePayloadEquiv (inst := inst) (q := q) (U := U)).symm z e).1)) e.1 := by
    rw [hcoord]
    exact keptVars_single_eq (inst := inst) z.1 e.2
  have hstep : 0 ≤ stepWeight inst β e.1
      ((coordinatePayloadEquiv (inst := inst) (q := q) (U := U)).symm z e).1 :=
    stepWeight_nonneg hβ0 hβ1 e.1
      ((coordinatePayloadEquiv (inst := inst) (q := q) (U := U)).symm z e).1
  have hcardPointLocal := pointAdvice_card_eq_two_pow (ι := ι) q
    (keptVars inst (toRestriction U z.1) e.1)
  have hcardPoint := pointAdvice_card_eq_two_pow (ι := ι) q
    (keptVars inst
      (singleRestriction e.1
        ((coordinatePayloadEquiv (inst := inst) (q := q) (U := U)).symm z e).1)
      e.1)
  rw [Real.coe_toNNReal _ hstep]
  simp only [Probability.FDist.uniform_apply]
  rw [hcardPointLocal, hcardPoint, hkept, hcoord]

end OuterPoints
end UniqueGames.KMS
