import Invariance.Mossel.ARIT.ConnectedRelation
import Invariance.Mossel.Hypercontractivity.TensorPrefix
import Invariance.Mossel.Averaging.RWiseIndependence

/-!
# The conditional law of a finite relation

This file formalizes the normalization and pairwise-smoothness steps in the proof of Theorem 1.7 of
Mossel, "Gaussian bounds for noise correlation of functions". The uniform law on the tuple space
conditioned on a relation `R` is `relationLaw R`, and the ambient probability of `n + 1` independent
copies of the constraint `R` is `(|R| / |Omega|^|I|)^(n+1)` times the expectation under the
conditional law (`relationTensorRoleEvents_avg_eq_density_pow_mul_relationTensor_avg`).
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X Y I Omega : Type*}

universe u

/-- The pushforward weight at an image of an injective map is the source weight. -/
theorem pushForward_weight_image_of_injective
    [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : FiniteProbabilityMass X) (phi : X -> Y)
    (hphi : Function.Injective phi) (x : X) :
    (pushForward P phi).weight (phi x) = P.weight x := by
  classical
  change (∑ y : X, if phi y = phi x then P.weight y else 0) = P.weight x
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _hy hyx
    have hne : phi y ≠ phi x := fun h => hyx (hphi h)
    simp [hne]
  · simp

/-- The conditional uniform law on `R`, regarded as a mass on ambient tuples. -/
def relationLaw
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)] :
    FiniteProbabilityMass (I -> Omega) :=
  pushForward (relationPointMass R) (fun x : RelationPoint R => x.1)

/-- Exact atom formula for the ambient conditional relation law. -/
theorem relationLaw_weight
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (x : I -> Omega) :
    (relationLaw R).weight x =
      if R x then (Fintype.card (RelationPoint R) : Real)⁻¹ else 0 := by
  classical
  by_cases hx : R x
  · let xr : RelationPoint R := ⟨x, hx⟩
    have h := pushForward_weight_image_of_injective
      (relationPointMass R) (fun z : RelationPoint R => z.1)
      Subtype.val_injective xr
    simpa [relationLaw, relationPointMass_weight, hx] using h
  · simp only [relationLaw, pushForward, hx, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro y _hy
    have hne : y.1 ≠ x := by
      intro hyx
      apply hx
      simpa [hyx] using y.property
    simp [hne]

/-- Expectations under the ambient relation law are uniform relation-point averages. -/
theorem relationLaw_avg
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (f : (I -> Omega) -> Real) :
    (relationLaw R).avg f =
      (relationPointMass R).avg (fun x : RelationPoint R => f x.1) := by
  exact pushForward_avg (relationPointMass R)
    (fun x : RelationPoint R => x.1) f

/-- Joint law of two coordinates of a finite function-valued probability mass. -/
def coordinatePairMass
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (P : FiniteProbabilityMass (I -> Omega)) (i j : I) :
    FiniteProbabilityMass (Omega × Omega) :=
  pushForward P (fun x : I -> Omega => (x i, x j))

/-- A coordinate-pair product expectation is the corresponding source expectation. -/
theorem coordinatePairMass_pairAvg
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (P : FiniteProbabilityMass (I -> Omega)) (i j : I)
    (f g : Omega -> Real) :
    pairAvg (coordinatePairMass P i j) f g =
      P.avg (fun x : I -> Omega => f (x i) * g (x j)) := by
  unfold pairAvg coordinatePairMass
  rw [pushForward_avg]

/-- The left coordinate-pair marginal average is the original coordinate average. -/
theorem coordinatePairMass_marginalLeft_avg
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (P : FiniteProbabilityMass (I -> Omega)) (i j : I)
    (f : Omega -> Real) :
    (marginalLeft (coordinatePairMass P i j)).avg f = coordinateAvg P i f := by
  rw [marginalLeft_avg, coordinatePairMass, pushForward_avg]
  rfl

/-- The right coordinate-pair marginal average is the original coordinate average. -/
theorem coordinatePairMass_marginalRight_avg
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (P : FiniteProbabilityMass (I -> Omega)) (i j : I)
    (g : Omega -> Real) :
    (marginalRight (coordinatePairMass P i j)).avg g = coordinateAvg P j g := by
  rw [marginalRight_avg, coordinatePairMass, pushForward_avg]
  rfl

/-- Mossel's pairwise smoothness of a relation `R`: under the uniform law on `R`, every two
distinct coordinates are independent. -/
def relationPairwiseSmooth
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)] :
    Prop :=
  forall i j : I, i ≠ j -> pairwiseIndependent (coordinatePairMass (relationLaw R) i j)

/-- Pairwise coordinate independence gives functional two-wise independence. -/
theorem rWiseIndependentUpTo_two_of_coordinatePairwiseIndependent
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (P : FiniteProbabilityMass (I -> Omega))
    (hpair : forall i j : I, i ≠ j -> pairwiseIndependent (coordinatePairMass P i j)) :
    rWiseIndependentUpTo P 2 := by
  intro s hs F
  have hcard : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hcard with hzero | hone | htwo
  · have hsEmpty : s = ∅ := Finset.card_eq_zero.mp hzero
    subst s
    simp [FiniteProbabilityMass.avg_const]
  · rcases Finset.card_eq_one.mp hone with ⟨i, rfl⟩
    simp [coordinateAvg]
  · rcases Finset.card_eq_two.mp htwo with ⟨i, j, hij, rfl⟩
    have hfactor := pairAvg_eq_mul_marginal_avgs_of_pairwiseIndependent
      (hpair i j hij) (F i) (F j)
    rw [coordinatePairMass_pairAvg,
      coordinatePairMass_marginalLeft_avg,
      coordinatePairMass_marginalRight_avg] at hfactor
    simpa [hij] using hfactor

/-- Pairwise smoothness implies the two-wise functional independence hypothesis used in the
averaging argument. -/
theorem relationPairwiseSmooth.rWiseIndependentUpTo_two
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (hR : relationPairwiseSmooth R) :
    rWiseIndependentUpTo (relationLaw R) 2 :=
  rWiseIndependentUpTo_two_of_coordinatePairwiseIndependent (relationLaw R) hR

/-- Density of `R` inside its full tuple alphabet. -/
def relationDensity
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) : Real :=
  (Fintype.card (RelationPoint R) : Real) /
    (Fintype.card (I -> Omega) : Real)

/-- Uniform mass on the ambient tuple alphabet containing a nonempty relation. -/
def relationAmbientUniformMass
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [Nonempty (RelationPoint R)] :
    FiniteProbabilityMass (I -> Omega) := by
  letI : Nonempty (I -> Omega) :=
    ⟨(Classical.choice (inferInstance : Nonempty (RelationPoint R))).1⟩
  exact
    { weight := fun _ => (Fintype.card (I -> Omega) : Real)⁻¹
      nonneg := fun _ => by positivity
      total := by
        have hcard : (Fintype.card (I -> Omega) : Real) ≠ 0 := by
          exact_mod_cast (Fintype.card_ne_zero : Fintype.card (I -> Omega) ≠ 0)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ hcard }

@[simp]
theorem relationAmbientUniformMass_weight
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [Nonempty (RelationPoint R)]
    (x : I -> Omega) :
    (relationAmbientUniformMass R).weight x =
      (Fintype.card (I -> Omega) : Real)⁻¹ := rfl

/--
One-copy conditioning identity: restricting ambient uniform expectation to
`R` is its density times expectation under the conditional relation law.
-/
theorem relationAmbientUniformMass_avg_guard_eq_density_mul_relationLaw_avg
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (f : (I -> Omega) -> Real) :
    (relationAmbientUniformMass R).avg (fun x => if R x then f x else 0) =
      relationDensity R * (relationLaw R).avg f := by
  classical
  unfold Probability.FiniteProbabilityMass.avg relationDensity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _hx
  rw [relationAmbientUniformMass_weight, relationLaw_weight]
  by_cases hx : R x
  · simp only [hx, ↓reduceIte]
    have hAmbient : (Fintype.card (I -> Omega) : Real) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
    have hRelation : (Fintype.card (RelationPoint R) : Real) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (RelationPoint R) ≠ 0)
    field_simp
  · simp [hx]

/-- Boolean test that every coordinate of a right-associated tensor lies in `S`. -/
def tensorAll {Z : Type u} (S : Z -> Bool) :
    (n : Nat) -> NonemptyTensorPowerType Z n -> Bool
  | 0, x => S x
  | n + 1, x => S x.1 && tensorAll S n x.2

/--
Exact tensor conditioning.  If one restricted expectation is `c` times its
conditional expectation, then the same identity on `n + 1` independent copies
has factor `c ^ (n + 1)`.
-/
theorem tensorPowerMass_avg_tensorAll_eq_pow_mul
    {Z : Type u} [Fintype Z] (P Q : FiniteProbabilityMass Z)
    (S : Z -> Bool) (c : Real)
    (hbase : forall f : Z -> Real,
      P.avg (fun x => if S x then f x else 0) = c * Q.avg f) :
    forall (n : Nat) (F : NonemptyTensorPowerType Z n -> Real),
      (tensorPowerMass P n).avg
          (fun x => if tensorAll S n x then F x else 0) =
        c ^ (n + 1) * (tensorPowerMass Q n).avg F
  | 0, F => by
      simp only [Nat.zero_add, pow_one]
      change P.avg (fun x => if S x then F x else 0) = c * Q.avg F
      exact hbase F
  | n + 1, F => by
      let tailP := tensorPowerMass P n
      let tailQ := tensorPowerMass Q n
      have hprodQ :
          (Q.prod tailQ).avg
              (fun z : Z × NonemptyTensorPowerType Z n => F z) =
            Q.avg (fun x : Z => tailQ.avg (fun y => F (x, y))) :=
        Probability.FiniteProbabilityMass.prod_avg Q tailQ
          (fun x : Z => fun y : NonemptyTensorPowerType Z n => F (x, y))
      calc
        (tensorPowerMass P (n + 1)).avg
            (fun x => if tensorAll S (n + 1) x then F x else 0) =
          P.avg (fun x : Z =>
            tailP.avg (fun y : NonemptyTensorPowerType Z n =>
              if S x && tensorAll S n y then F (x, y) else 0)) := by
              change
                ((P.prod tailP).avg
                    (fun z : Z × NonemptyTensorPowerType Z n =>
                      if S z.1 && tensorAll S n z.2 then F z else 0)) = _
              exact Probability.FiniteProbabilityMass.prod_avg P tailP
                (fun x : Z => fun y : NonemptyTensorPowerType Z n =>
                  if S x && tensorAll S n y then F (x, y) else 0)
        _ = P.avg (fun x : Z =>
            if S x then c ^ (n + 1) * tailQ.avg (fun y => F (x, y)) else 0) := by
              refine congrArg (FiniteProbabilityMass.avg P) ?_
              funext x
              by_cases hx : S x
              · simpa [hx, tailP, tailQ] using
                  tensorPowerMass_avg_tensorAll_eq_pow_mul
                    P Q S c hbase n (fun y => F (x, y))
              · simp [hx, FiniteProbabilityMass.avg_const]
        _ = c * Q.avg (fun x : Z =>
            c ^ (n + 1) * tailQ.avg (fun y => F (x, y))) := hbase _
        _ = c * (c ^ (n + 1) *
            Q.avg (fun x : Z => tailQ.avg (fun y => F (x, y)))) := by
              congr 1
              unfold Probability.FiniteProbabilityMass.avg
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro x _hx
              ring
        _ = c ^ (n + 1 + 1) * (Q.prod tailQ).avg
            (fun z : Z × NonemptyTensorPowerType Z n => F z) := by
              rw [hprodQ]
              ring
        _ = c ^ (n + 1 + 1) * (tensorPowerMass Q (n + 1)).avg F := by
              rfl

/--
Tensor-event normalization: the ambient probability of `n + 1` independent relation constraints
is the relation density to the power `n + 1` times the expectation under the conditional relation
tensor law.
-/
theorem relationTensorEvent_avg_eq_density_pow_mul_relationTensor_avg
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (n : Nat) (F : NonemptyTensorPowerType (I -> Omega) n -> Real) :
    (tensorPowerMass (relationAmbientUniformMass R) n).avg
        (fun x => if tensorAll (fun y => decide (R y)) n x then F x else 0) =
      relationDensity R ^ (n + 1) *
        (tensorPowerMass (relationLaw R) n).avg F := by
  exact tensorPowerMass_avg_tensorAll_eq_pow_mul
    (relationAmbientUniformMass R) (relationLaw R) (fun y => decide (R y))
    (relationDensity R) (by
      intro f
      simpa using relationAmbientUniformMass_avg_guard_eq_density_mul_relationLaw_avg R f) n F

/-- Project every tuple-coordinate of a tensor word to one fixed role. -/
def tensorRoleProjection (i : I) :
    (n : Nat) ->
      NonemptyTensorPowerType (I -> Omega) n -> NonemptyTensorPowerType Omega n
  | 0, x => x i
  | n + 1, x => (x.1 i, tensorRoleProjection i n x.2)

/--
Role-event form of the normalization identity in the proof of Mossel's Theorem 1.7. The left side
keeps the complete relation guard and the joint product of all role events under the ambient
uniform law; the right side conditions every tensor position on `R` and has the factor
`(|R| / |Omega|^|I|)^(n+1)`.
-/
theorem relationTensorRoleEvents_avg_eq_density_pow_mul_relationTensor_avg
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R] [Nonempty (RelationPoint R)]
    (n : Nat) (A : I -> NonemptyTensorPowerType Omega n -> Bool) :
    (tensorPowerMass (relationAmbientUniformMass R) n).avg
        (fun x => if tensorAll (fun y => decide (R y)) n x then
          ∏ i : I, if A i (tensorRoleProjection i n x) then 1 else 0
        else 0) =
      relationDensity R ^ (n + 1) *
        (tensorPowerMass (relationLaw R) n).avg
          (fun x => ∏ i : I, if A i (tensorRoleProjection i n x) then 1 else 0) := by
  exact relationTensorEvent_avg_eq_density_pow_mul_relationTensor_avg R n _

end FiniteProbabilityMass

end

end Invariance.Mossel
