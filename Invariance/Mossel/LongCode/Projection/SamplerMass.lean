import Invariance.Mossel.LongCode.ProjectionBlock.Source
import UniqueGames.InfluenceList.Projection.LabelCoverSampler
import UniqueGames.LongCode.Variance

/-!
# The projection sampler as a finite correlated space

Defines the joint law `projectionLRJointMass` of one query pair `(x, y)` of the bipartite
projection long-code test, as a `FiniteProbabilityMass (X × Y)`, the form used by the finite
Majority-Is-Stablest (MIST) theorem. Its pair average is the projection-noise inner product
(`projectionLRPairAvg_eq_projectionNoiseAvg`) and its right marginal is uniform. Using the
invariance of the noise kernel under a global shift of the answers, every answer fiber of a folded
left table has mass `1/q` under the left marginal (`projectionLRFiberAvg_eq_inv`), although that
marginal need not be uniform.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability
open UniqueGames

noncomputable section

namespace FiniteProbabilityMass

/--
Joint law of the bipartite projection sampler for a fixed edge projection
`π : Fin RL → Fin RR`: sample `y` uniformly, then sample `x` from the
projection kernel over `y`.
-/
def projectionLRJointMass
    (q RL RR : ℕ) [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) :
    FiniteProbabilityMass (LongCodePoint q RL × LongCodePoint q RR) where
  weight xy :=
    (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ *
      longCodeProjectionKernelLR
        (q := q) (RL := RL) (RR := RR) ρ π xy.1 xy.2
  nonneg xy := by
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (longCodeProjectionKernelLR_nonneg_of_unitInterval
        (q := q) (RL := RL) (RR := RR) hρ π xy.1 xy.2)
  total := by
    classical
    let cY : ℝ := (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹
    have hcardY : (Fintype.card (LongCodePoint q RR) : ℝ) ≠ 0 := by
      exact_mod_cast
        (Fintype.card_ne_zero : Fintype.card (LongCodePoint q RR) ≠ 0)
    calc
      ∑ xy : LongCodePoint q RL × LongCodePoint q RR,
          (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ *
            longCodeProjectionKernelLR
              (q := q) (RL := RL) (RR := RR) ρ π xy.1 xy.2
          =
        ∑ x : LongCodePoint q RL, ∑ y : LongCodePoint q RR,
          cY *
            longCodeProjectionKernelLR
              (q := q) (RL := RL) (RR := RR) ρ π x y := by
          rw [Fintype.sum_prod_type]
      _ =
        ∑ y : LongCodePoint q RR, ∑ x : LongCodePoint q RL,
          cY *
            longCodeProjectionKernelLR
              (q := q) (RL := RL) (RR := RR) ρ π x y := by
          rw [Finset.sum_comm]
      _ = ∑ _y : LongCodePoint q RR, cY := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          rw [← Finset.mul_sum]
          rw [sum_longCodeProjectionKernelLR_eq_one
            (q := q) (RL := RL) (RR := RR) ρ π y]
          ring
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          dsimp [cY]
          field_simp [hcardY]

/-- `E[f(x) g(y)]` under the projection joint law. -/
def projectionLRPairAvg
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR)
    (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q RR) : ℝ :=
  pairAvg (projectionLRJointMass q RL RR ρ hρ π) f g

/--
The finite correlated-space pair average is exactly the projection-noise inner
product used by the long-code verifier.
-/
theorem projectionLRPairAvg_eq_projectionNoiseAvg
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR)
    (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q RR) :
    projectionLRPairAvg (q := q) (RL := RL) (RR := RR) ρ hρ π f g =
      Probability.avg fun y : LongCodePoint q RR =>
        longCodeProjectionNoiseLR
            (q := q) (RL := RL) (RR := RR) ρ π f y *
          g y := by
  classical
  let cY : ℝ := (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹
  calc
    projectionLRPairAvg (q := q) (RL := RL) (RR := RR) ρ hρ π f g
        =
      ∑ xy : LongCodePoint q RL × LongCodePoint q RR,
        cY *
          longCodeProjectionKernelLR
            (q := q) (RL := RL) (RR := RR) ρ π xy.1 xy.2 *
          (f xy.1 * g xy.2) := by
          rfl
    _ =
      ∑ y : LongCodePoint q RR, ∑ x : LongCodePoint q RL,
        cY *
          longCodeProjectionKernelLR
            (q := q) (RL := RL) (RR := RR) ρ π x y *
          (f x * g y) := by
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
    _ =
      ∑ y : LongCodePoint q RR,
        cY *
          ((∑ x : LongCodePoint q RL,
            longCodeProjectionKernelLR
              (q := q) (RL := RL) (RR := RR) ρ π x y * f x) *
            g y) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          calc
            ∑ x : LongCodePoint q RL,
                cY *
                  longCodeProjectionKernelLR
                    (q := q) (RL := RL) (RR := RR) ρ π x y *
                  (f x * g y)
                =
              cY *
                ∑ x : LongCodePoint q RL,
                  longCodeProjectionKernelLR
                    (q := q) (RL := RL) (RR := RR) ρ π x y *
                    f x * g y := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl ?_
                intro x _hx
                ring
            _ =
              cY *
                ((∑ x : LongCodePoint q RL,
                  longCodeProjectionKernelLR
                    (q := q) (RL := RL) (RR := RR) ρ π x y * f x) *
                  g y) := by
                rw [Finset.sum_mul]
    _ =
      Probability.avg fun y : LongCodePoint q RR =>
        longCodeProjectionNoiseLR
            (q := q) (RL := RL) (RR := RR) ρ π f y *
          g y := by
          let A : LongCodePoint q RR → ℝ :=
            fun y =>
              (∑ x : LongCodePoint q RL,
                longCodeProjectionKernelLR
                  (q := q) (RL := RL) (RR := RR) ρ π x y * f x) *
                g y
          change (∑ y : LongCodePoint q RR, cY * A y) =
            Probability.avg fun y : LongCodePoint q RR => A y
          unfold Probability.avg
          calc
            (∑ y : LongCodePoint q RR, cY * A y)
                =
              ∑ y : LongCodePoint q RR, A y * cY := by
                refine Finset.sum_congr rfl ?_
                intro y _hy
                ring
            _ = (∑ y : LongCodePoint q RR, A y) * cY := by
                rw [Finset.sum_mul]
            _ = (∑ y : LongCodePoint q RR, A y) /
                  (Fintype.card (LongCodePoint q RR) : ℝ) := by
                simp [cY, div_eq_mul_inv]

/-- The right endpoint of the projection sampler is exactly uniform. -/
theorem projectionLRJointMass_marginalRight_weight
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) (y : LongCodePoint q RR) :
    (marginalRight
      (projectionLRJointMass q RL RR ρ hρ π)).weight y =
      (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ := by
  classical
  unfold marginalRight projectionLRJointMass
  dsimp
  rw [← Finset.mul_sum]
  rw [sum_longCodeProjectionKernelLR_eq_one
    (q := q) (RL := RL) (RR := RR) ρ π y]
  ring

/-- Right-marginal expectation under the projection sampler is the usual long-code mean. -/
theorem projectionLRJointMass_marginalRight_avg_eq_longCodeMean
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR) (g : LongCodeRealFunc q RR) :
    (marginalRight
      (projectionLRJointMass q RL RR ρ hρ π)).avg g =
      longCodeMean g := by
  classical
  unfold Probability.FiniteProbabilityMass.avg longCodeMean Probability.avg
  calc
    ∑ y : LongCodePoint q RR,
        (marginalRight
          (projectionLRJointMass q RL RR ρ hρ π)).weight y * g y
        =
      ∑ y : LongCodePoint q RR,
        (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ * g y := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [projectionLRJointMass_marginalRight_weight
          (q := q) (RL := RL) (RR := RR) hρ π y]
    _ = (∑ y : LongCodePoint q RR, g y) /
        (Fintype.card (LongCodePoint q RR) : ℝ) := by
        calc
          ∑ y : LongCodePoint q RR,
              (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ * g y
              =
            ∑ y : LongCodePoint q RR,
              g y * (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl ?_
              intro y _hy
              ring
          _ = (∑ y : LongCodePoint q RR, g y) *
              (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ := by
              rw [Finset.sum_mul]
          _ = (∑ y : LongCodePoint q RR, g y) /
              (Fintype.card (LongCodePoint q RR) : ℝ) := by
              simp [div_eq_mul_inv]

/-- The one-coordinate q-ary noise kernel is invariant under a common output shift. -/
theorem longCodeCoordKernel_add_const
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (x y c : LongCodeValue q) :
    longCodeCoordKernel (q := q) ρ (x + c) (y + c) =
      longCodeCoordKernel (q := q) ρ x y := by
  by_cases hxy : y = x
  · simp [longCodeCoordKernel, hxy]
  · have hshift : y + c ≠ x + c := by
      intro h
      exact hxy (add_right_cancel h)
    simp [longCodeCoordKernel, hxy, hshift]

/-- Product q-ary noise is invariant under a common global output shift. -/
theorem longCodeKernel_add_const
    {q R : ℕ} [NeZero q] (ρ : ℝ)
    (x y : LongCodePoint q R) (c : LongCodeValue q) :
    longCodeKernel (q := q) (R := R) ρ
        (x + longCodeConstPoint (q := q) (R := R) c)
        (y + longCodeConstPoint (q := q) (R := R) c)
      =
    longCodeKernel (q := q) (R := R) ρ x y := by
  unfold longCodeKernel
  refine Finset.prod_congr rfl ?_
  intro i _hi
  exact longCodeCoordKernel_add_const (q := q) ρ (x i) (y i) c

/-- Projection centers commute with global output shifts. -/
theorem longCodeProjectionCenterLR_add_const
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (y : LongCodePoint q RR) (c : LongCodeValue q) :
    longCodeProjectionCenterLR (q := q) (RL := RL) (RR := RR) π
        (y + longCodeConstPoint (q := q) (R := RR) c)
      =
    longCodeProjectionCenterLR (q := q) (RL := RL) (RR := RR) π y +
      longCodeConstPoint (q := q) (R := RL) c := by
  funext i
  rfl

/-- Projection q-ary noise is invariant under a common global output shift. -/
theorem longCodeProjectionKernelLR_add_const
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (x : LongCodePoint q RL) (y : LongCodePoint q RR)
    (c : LongCodeValue q) :
    longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π
        (x + longCodeConstPoint (q := q) (R := RL) c)
        (y + longCodeConstPoint (q := q) (R := RR) c)
      =
    longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y := by
  unfold longCodeProjectionKernelLR
  rw [longCodeProjectionCenterLR_add_const]
  exact longCodeKernel_add_const (q := q) (R := RL) ρ
    (longCodeProjectionCenterLR (q := q) (RL := RL) (RR := RR) π y) x c

/-- Projection-noise images of folded fibers shift equivariantly. -/
theorem longCodeProjectionNoiseLR_fiber_shift_const
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    {F : LongCodeFunc q RL} (hF : LongCodeFolded F)
    (a c : LongCodeValue q) (y : LongCodePoint q RR) :
    longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
        (longCodeFiber F a)
        (y + longCodeConstPoint (q := q) (R := RR) c)
      =
    longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
        (longCodeFiber F (a - c)) y := by
  classical
  let Cx : LongCodePoint q RL := longCodeConstPoint (q := q) (R := RL) c
  let Cy : LongCodePoint q RR := longCodeConstPoint (q := q) (R := RR) c
  unfold longCodeProjectionNoiseLR
  calc
    ∑ x : LongCodePoint q RL,
        longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x (y + Cy) *
          longCodeFiber F a x
        =
      ∑ x : LongCodePoint q RL,
        longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π (x + Cx) (y + Cy) *
          longCodeFiber F a (x + Cx) := by
        exact
          (Fintype.sum_equiv
            (Equiv.addRight Cx)
            (fun x : LongCodePoint q RL =>
              longCodeProjectionKernelLR
                  (q := q) (RL := RL) (RR := RR) ρ π (x + Cx) (y + Cy) *
                longCodeFiber F a (x + Cx))
            (fun x : LongCodePoint q RL =>
              longCodeProjectionKernelLR
                  (q := q) (RL := RL) (RR := RR) ρ π x (y + Cy) *
                longCodeFiber F a x)
            (fun _ => rfl)).symm
    _ =
      ∑ x : LongCodePoint q RL,
        longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
          longCodeFiber F (a - c) x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [longCodeProjectionKernelLR_add_const
          (q := q) (RL := RL) (RR := RR) ρ π x y c]
        rw [longCodeFiber_shift (q := q) (R := RL) hF a c x]

/--
The mass of the answer fiber `{F = a}` under the left marginal of the projection sampler:
`E_y[(T_ρ^π 𝟙_{F = a})(y)]` with `y` uniform.
-/
def projectionLRFiberAvg
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (F : LongCodeFunc q RL) (a : LongCodeValue q) : ℝ :=
  Probability.avg fun y : LongCodePoint q RR =>
    longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
      (longCodeFiber F a) y

/-- Projected folded-fiber masses are invariant under answer-label shifts. -/
theorem projectionLRFiberAvg_shift
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    {F : LongCodeFunc q RL} (hF : LongCodeFolded F)
    (a c : LongCodeValue q) :
    projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F a =
      projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F (a - c) := by
  let Cy : LongCodePoint q RR := longCodeConstPoint (q := q) (R := RR) c
  unfold projectionLRFiberAvg
  have hperm :
      Probability.avg
          (fun y : LongCodePoint q RR =>
            longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
              (longCodeFiber F a) (y + Cy))
        =
      Probability.avg
          (fun y : LongCodePoint q RR =>
            longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
              (longCodeFiber F a) y) := by
    exact avg_equiv
      (Equiv.addRight Cy)
      (fun y : LongCodePoint q RR =>
        longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
          (longCodeFiber F a) (y + Cy))
      (fun y : LongCodePoint q RR =>
        longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
          (longCodeFiber F a) y)
      (fun _ => rfl)
  calc
    Probability.avg
        (fun y : LongCodePoint q RR =>
          longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
            (longCodeFiber F a) y)
        =
      Probability.avg
        (fun y : LongCodePoint q RR =>
          longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
            (longCodeFiber F a) (y + Cy)) := hperm.symm
    _ =
      Probability.avg
        (fun y : LongCodePoint q RR =>
          longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
            (longCodeFiber F (a - c)) y) := by
        apply avg_congr
        intro y
        exact longCodeProjectionNoiseLR_fiber_shift_const
          (q := q) (RL := RL) (RR := RR) ρ π hF a c y

/-- The projected masses of all answer fibers sum to one at every right query. -/
theorem sum_longCodeProjectionNoiseLR_fiber_eq_one
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (F : LongCodeFunc q RL) (y : LongCodePoint q RR) :
    ∑ a : LongCodeValue q,
      longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
        (longCodeFiber F a) y
      =
    1 := by
  classical
  unfold longCodeProjectionNoiseLR
  calc
    ∑ a : LongCodeValue q,
        ∑ x : LongCodePoint q RL,
          longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
            longCodeFiber F a x
        =
      ∑ x : LongCodePoint q RL,
        ∑ a : LongCodeValue q,
          longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
            longCodeFiber F a x := by
        rw [Finset.sum_comm]
    _ =
      ∑ x : LongCodePoint q RL,
        longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y *
          ∑ a : LongCodeValue q, longCodeFiber F a x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [← Finset.mul_sum]
    _ =
      ∑ x : LongCodePoint q RL,
        longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ π x y := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [sum_longCodeFiber_eq_one (q := q) (R := RL) F x]
        ring
    _ = 1 := by
        exact sum_longCodeProjectionKernelLR_eq_one
          (q := q) (RL := RL) (RR := RR) ρ π y

/--
Every answer fiber of a folded left table has mass `1/q` under the projection-sampler left marginal.
For many-to-one projections this marginal is not uniform, so the balance of `F` under the uniform
measure does not by itself give this.
-/
theorem projectionLRFiberAvg_eq_inv
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    {F : LongCodeFunc q RL} (hF : LongCodeFolded F)
    (a : LongCodeValue q) :
    projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F a = 1 / q := by
  classical
  have hall :
      ∀ a : LongCodeValue q,
        projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F a =
          projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F 0 := by
    intro a
    have h := projectionLRFiberAvg_shift
      (q := q) (RL := RL) (RR := RR) ρ π hF a a
    simpa using h
  have hsum_avg :
      ∑ a : LongCodeValue q,
        projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F a
        =
      1 := by
    unfold projectionLRFiberAvg
    calc
      ∑ a : LongCodeValue q,
          Probability.avg
            (fun y : LongCodePoint q RR =>
              longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
                (longCodeFiber F a) y)
          =
        Probability.avg
          (fun y : LongCodePoint q RR =>
            ∑ a : LongCodeValue q,
              longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
                (longCodeFiber F a) y) := by
          exact sum_avg_eq_avg_sum
            (f := fun a (y : LongCodePoint q RR) =>
              longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π
                (longCodeFiber F a) y)
      _ = Probability.avg (fun _ : LongCodePoint q RR => (1 : ℝ)) := by
          apply avg_congr
          intro y
          exact sum_longCodeProjectionNoiseLR_fiber_eq_one
            (q := q) (RL := RL) (RR := RR) ρ π F y
      _ = 1 := by
          simpa using (avg_const (α := LongCodePoint q RR) (c := (1 : ℝ)))
  have hconst :
      (q : ℝ) *
        projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F 0
        =
      1 := by
    calc
      (q : ℝ) *
          projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F 0
          =
        ∑ _a : LongCodeValue q,
          projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F 0 := by
          simp [LongCodeValue, ZMod.card, Finset.sum_const, nsmul_eq_mul]
      _ =
        ∑ a : LongCodeValue q,
          projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F a := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          exact (hall a).symm
      _ = 1 := hsum_avg
  have hq_ne : (q : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne q)
  have ha0 :
      projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F 0 = 1 / q := by
    field_simp [hq_ne] at hconst ⊢
    exact hconst
  rw [hall a, ha0]

/-- Left-marginal expectation of a folded fiber under the projection sampler is `1/q`. -/
theorem projectionLRJointMass_marginalLeft_avg_longCodeFiber_eq_inv
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR)
    {F : LongCodeFunc q RL} (hF : LongCodeFolded F)
    (a : LongCodeValue q) :
    (marginalLeft
      (projectionLRJointMass q RL RR ρ hρ π)).avg (longCodeFiber F a)
      =
    1 / q := by
  calc
    (marginalLeft
      (projectionLRJointMass q RL RR ρ hρ π)).avg (longCodeFiber F a)
        =
      pairAvg (projectionLRJointMass q RL RR ρ hρ π)
        (longCodeFiber F a) (fun _ : LongCodePoint q RR => (1 : ℝ)) := by
        rw [marginalLeft_avg]
        simp [pairAvg]
    _ =
      projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F a := by
        change
          projectionLRPairAvg (q := q) (RL := RL) (RR := RR) ρ hρ π
              (longCodeFiber F a) (fun _ : LongCodePoint q RR => (1 : ℝ))
            =
          projectionLRFiberAvg (q := q) (RL := RL) (RR := RR) ρ π F a
        rw [projectionLRPairAvg_eq_projectionNoiseAvg
          (q := q) (RL := RL) (RR := RR) hρ π
          (longCodeFiber F a) (fun _ : LongCodePoint q RR => (1 : ℝ))]
        simp [projectionLRFiberAvg]
    _ = 1 / q := by
        exact projectionLRFiberAvg_eq_inv
          (q := q) (RL := RL) (RR := RR) ρ π hF a

end FiniteProbabilityMass

end

end Invariance.Mossel
