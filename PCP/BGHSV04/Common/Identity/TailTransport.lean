import PCP.BGHSV04.Verifier.CommonView
import PCP.BGHSV04.Robustness.Claim82
import PCP.BGHSV04.Verifier.CarrierDistance
import PCP.BGHSV04.Common.UniformCarrier

/-!
# Averaging the identity test for the two-index verifier

The identity test of the algebraic verifier of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust
PCPs of Proximity*, §8.2, checks that the last-row constraint tables vanish along a random line.
This file computes the average distance of the identity-test view to the accepting views as an
average of `identityTestDistance` over layers, bits and points
(`algebraicTestFieldView_identityDistance_avg_eq`), shows that the average is unchanged when the
randomness is projected from a larger carrier, and derives the Claim 8.2 lower bound `1 - 9ε`
when the last-row tables are close to nonzero low-degree polynomials
(`algebraicTestFieldView_identityDistance_avg_ge_claim82`). For the two-index construction the
identity fiber is `Fin 0 → F`, a single point, so the remaining reindexing is
`(i, b, t) ≃ (i, b, x)`.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-- The identity test accepts a view if it is zero at every layer `i`, bit `b` and point `t`. -/
def algebraicIdentityAccepts
    {F : Type*} [Field F]
    {l : ℕ}
    (view : identityQuerySlot F l → F) : Prop :=
  ∀ i : Fin l, ∀ t : F,
    view (i, (0 : Fin 2), t) = 0 ∧
    view (i, (1 : Fin 2), t) = 0

set_option maxHeartbeats 5000000 in
/-- The average distance of the identity-test view to the accepting views equals the average of
`identityTestDistance` of the last-row constraint table over layers, bits and points. -/
theorem algebraicTestFieldView_identityDistance_avg_eq
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ}
    [Nonempty (identityQuerySlot F l)]
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F)) :
    Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
      distanceToCode
        {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
        (fun q : identityQuerySlot F l =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q))))) =
      Probability.avg (fun ib : Fin l × Fin 2 =>
        Probability.avg (fun x : Fin 1 → F =>
          identityTestDistance
            (fun y : Fin 1 → F => constraint ib.1 (Fin.last 1) ib.2 y) x)) := by
  classical
  let dIdentity : identityQuerySlot F l → ℝ := fun q =>
    identityTestDistance
      (fun x : Fin 1 → F => constraint q.1 (Fin.last 1) q.2.1 x)
      (fun _ => q.2.2)
  have hcode :
      {view : identityQuerySlot F l → F | algebraicIdentityAccepts view} =
        ({fun _ => 0} : Set (identityQuerySlot F l → F)) := by
    ext view
    constructor
    · intro hv
      funext q
      rcases q with ⟨i, b, t⟩
      have hb := hv i t
      refine Fin.cases ?_ (fun j => ?_) b
      · simpa using hb.1
      · have hj : j = 0 := Fin.eq_zero j
        subst j
        simpa using hb.2
    · intro hv
      rw [Set.mem_singleton_iff] at hv
      subst view
      intro i t
      exact ⟨rfl, rfl⟩
  have hfixed (r : AlgebraicTestRandom F Y l 0 h pivot) :
      distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (fun q : identityQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q)))) =
        Probability.avg dIdentity := by
    rw [hcode]
    have h := distanceToZeroCode_eq_avg_identityTestDistance
      (fun q : identityQuerySlot F l =>
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q))))
    calc
      _ = Probability.avg (fun q : identityQuerySlot F l =>
          identityTestDistance
            (fun q : identityQuerySlot F l =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q)))) q) := h
      _ = _ := by
        apply congrArg Probability.avg
        funext q
        rcases q with ⟨i, b, t⟩
        have hfiber : lastCoordinateFiberPoint r.identityFiber t =
            (fun _ : Fin 1 => t) := by
          funext j
          refine Fin.lastCases ?_ (fun k => ?_) j
          · rfl
          · exact Fin.elim0 k
        change identityTestDistance
            (fun x : Fin 1 → F => constraint i (Fin.last 1) b x)
            (lastCoordinateFiberPoint r.identityFiber t) =
          identityTestDistance
            (fun x : Fin 1 → F => constraint i (Fin.last 1) b x)
            (fun _ => t)
        rw [hfiber]
  let : Nonempty (Fin l) := by
    obtain ⟨q⟩ := (inferInstance : Nonempty (identityQuerySlot F l))
    exact ⟨q.1⟩
  let i₀ : Fin l := Classical.choice (inferInstance : Nonempty (Fin l))
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let zeroSample : zeroPropagationRandom F l 1 :=
    ⟨0, ⟨i₀, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) := by
    obtain ⟨line⟩ := (inferInstance :
      Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
    exact ⟨{
      lowLine := line
      edgeFiber := fun x => Fin.elim0 x
      zeroLine := zeroSample
      identityFiber := fun x => Fin.elim0 x
    }⟩
  have hsource :
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (fun q : identityQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q))))) =
        Probability.avg dIdentity := by
    calc
      _ = Probability.avg (fun _ : AlgebraicTestRandom F Y l 0 h pivot =>
          Probability.avg dIdentity) := by
        apply congrArg Probability.avg
        funext r
        exact hfixed r
      _ = Probability.avg dIdentity := by
        rw [Probability.avg_const]
  let eQuery : (Fin l × Fin 2) × F ≃ identityQuerySlot F l :=
    { toFun := fun p => (p.1.1, p.1.2, p.2)
      invFun := fun q => ((q.1, q.2.1), q.2.2)
      left_inv := by
        intro p
        rcases p with ⟨⟨i, b⟩, t⟩
        rfl
      right_inv := by
        intro q
        rcases q with ⟨i, b, t⟩
        rfl }
  let eOne : F ≃ (Fin 1 → F) :=
    { toFun := fun t => fun _ => t
      invFun := fun x => x 0
      left_inv := by
        intro t
        rfl
      right_inv := by
        intro x
        funext i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        rfl }
  let dAmbient : (Fin l × Fin 2) → (Fin 1 → F) → ℝ := fun ib x =>
    identityTestDistance
      (fun y : Fin 1 → F => constraint ib.1 (Fin.last 1) ib.2 y) x
  have hambient :
      Probability.avg dIdentity =
        Probability.avg (fun ib : Fin l × Fin 2 =>
          Probability.avg (fun x : Fin 1 → F => dAmbient ib x)) := by
    calc
      _ = Probability.avg (fun p : (Fin l × Fin 2) × F =>
          dIdentity (eQuery p)) := (Probability.avg_equiv eQuery dIdentity).symm
      _ = Probability.avg (fun ib : Fin l × Fin 2 =>
          Probability.avg (fun t : F => dIdentity (eQuery (ib, t)))) :=
        by
          simpa using
            (Probability.avg_prod_eq_avg_avg (fun ib t => dIdentity (eQuery (ib, t))))
      _ = Probability.avg (fun ib : Fin l × Fin 2 =>
          Probability.avg (fun x : Fin 1 → F => dAmbient ib x)) := by
        apply congrArg Probability.avg
        funext ib
        have he := Probability.avg_equiv eOne
          (fun x : Fin 1 → F => dAmbient ib x)
        simpa [dIdentity, dAmbient, eQuery, eOne] using he
  calc
    _ = Probability.avg dIdentity := hsource
    _ = Probability.avg (fun ib : Fin l × Fin 2 =>
          Probability.avg (fun x : Fin 1 → F => dAmbient ib x)) := hambient
    _ = _ := by
      rfl

/-- The average distance of one component `(i, b)` of the identity-test view to zero equals the
average over points of `identityTestDistance` of the last-row table
`constraint i (Fin.last 1) b`. -/
theorem algebraicTestFieldView_identityComponentDistance_avg_eq
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ}
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (i : Fin l) (b : Fin 2) :
    Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
      distanceToCode
        ({fun _ : F => 0} : Set (F → F))
        (fun t : F =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t)))))) =
      Probability.avg (fun x : Fin 1 → F =>
        identityTestDistance
          (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x) := by
  classical
  let eOne : F ≃ (Fin 1 → F) :=
    { toFun := fun t => fun _ => t
      invFun := fun x => x 0
      left_inv := by
        intro t
        rfl
      right_inv := by
        intro x
        funext j
        have hj : j = 0 := Fin.eq_zero j
        subst j
        rfl }
  have hvalue (r : AlgebraicTestRandom F Y l 0 h pivot) (t : F) :
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t)))) =
        constraint i (Fin.last 1) b (fun _ : Fin 1 => t) := by
    have hfiber : lastCoordinateFiberPoint r.identityFiber t =
        (fun _ : Fin 1 => t) := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rfl
      · exact Fin.elim0 k
    simp [algebraicTestFieldView, identityQueryFieldValue, bundledFieldOracle,
      constraintSlot, hfiber]
  have hfixed (r : AlgebraicTestRandom F Y l 0 h pivot) :
      distanceToCode
          ({fun _ : F => 0} : Set (F → F))
          (fun t : F =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t))))) =
        Probability.avg (fun x : Fin 1 → F =>
          identityTestDistance
            (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x) := by
    rw [distanceToZeroCode_eq_avg_identityTestDistance]
    calc
      _ = Probability.avg (fun t : F =>
          identityTestDistance
            (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) (fun _ => t)) := by
        apply congrArg Probability.avg
        funext t
        simp [identityTestDistance, hvalue r t]
      _ = Probability.avg (fun x : Fin 1 → F =>
          identityTestDistance
            (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x) := by
        simpa [eOne] using
          (Probability.avg_equiv eOne (fun x : Fin 1 → F =>
            identityTestDistance
              (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x))
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let zeroSample : zeroPropagationRandom F l 1 :=
    ⟨0, ⟨i, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) := by
    obtain ⟨line⟩ := (inferInstance :
      Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
    exact ⟨{
      lowLine := line
      edgeFiber := fun x => Fin.elim0 x
      zeroLine := zeroSample
      identityFiber := fun x => Fin.elim0 x
    }⟩
  calc
    _ = Probability.avg (fun _ : AlgebraicTestRandom F Y l 0 h pivot =>
        Probability.avg (fun x : Fin 1 → F =>
          identityTestDistance
            (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x)) := by
      apply congrArg Probability.avg
      funext r
      exact hfixed r
    _ = _ := by
      rw [Probability.avg_const]

/-- Projecting the randomness from a carrier with `L` layers to one with `l` layers does not change
the average distance of an identity-test component to zero. -/
theorem algebraicTestFieldView_identityComponentDistance_projected_avg_eq
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l L h H : ℕ}
    (hl : 0 < l) (hL : 0 < L)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (i : Fin l) (b : Fin 2) :
    Probability.avg (fun R : AlgebraicTestRandom F Y L 0 H pivot =>
      distanceToCode
        ({fun _ : F => 0} : Set (F → F))
        (fun t : F =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hl R)
            (Sum.inr (Sum.inr (Sum.inr (i, b, t)))))) =
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          ({fun _ : F => 0} : Set (F → F))
          (fun t : F =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t)))))) := by
  classical
  let eOne : F ≃ (Fin 1 → F) :=
    { toFun := fun t => fun _ => t
      invFun := fun x => x 0
      left_inv := by
        intro t
        rfl
      right_inv := by
        intro x
        funext j
        have hj : j = 0 := Fin.eq_zero j
        subst j
        rfl }
  have hvalue (R : AlgebraicTestRandom F Y L 0 H pivot) (t : F) :
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hl R)
          (Sum.inr (Sum.inr (Sum.inr (i, b, t)))) =
        constraint i (Fin.last 1) b (fun _ : Fin 1 => t) := by
    have hfiber :
        lastCoordinateFiberPoint
            (projectAlgebraicTestRandom (h := h) pivot hl R).identityFiber t =
          (fun _ : Fin 1 => t) := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rfl
      · exact Fin.elim0 k
    simp [algebraicTestFieldView, identityQueryFieldValue, bundledFieldOracle,
      constraintSlot, hfiber]
  have hfixedOuter (R : AlgebraicTestRandom F Y L 0 H pivot) :
      distanceToCode
          ({fun _ : F => 0} : Set (F → F))
          (fun t : F =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hl R)
              (Sum.inr (Sum.inr (Sum.inr (i, b, t))))) =
        Probability.avg (fun x : Fin 1 → F =>
          identityTestDistance
            (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x) := by
    rw [distanceToZeroCode_eq_avg_identityTestDistance]
    calc
      _ = Probability.avg (fun t : F =>
          identityTestDistance
            (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) (fun _ => t)) := by
        apply congrArg Probability.avg
        funext t
        simp [identityTestDistance, hvalue R t]
      _ = Probability.avg (fun x : Fin 1 → F =>
          identityTestDistance
            (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x) := by
        simpa [eOne] using
          (Probability.avg_equiv eOne (fun x : Fin 1 → F =>
            identityTestDistance
              (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x))
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let zeroSample : zeroPropagationRandom F l 1 :=
    ⟨0, ⟨i, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let zeroSampleOuter : zeroPropagationRandom F L 1 :=
    ⟨0, ⟨⟨0, hL⟩, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) := by
    obtain ⟨line⟩ := (inferInstance :
      Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
    exact ⟨{
      lowLine := line
      edgeFiber := fun x => Fin.elim0 x
      zeroLine := zeroSample
      identityFiber := fun x => Fin.elim0 x
    }⟩
  let : Nonempty (AlgebraicTestRandom F Y L 0 H pivot) := by
    obtain ⟨line⟩ := (inferInstance :
      Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
    exact ⟨{
      lowLine := line
      edgeFiber := fun x => Fin.elim0 x
      zeroLine := zeroSampleOuter
      identityFiber := fun x => Fin.elim0 x
    }⟩
  have houter :
      Probability.avg (fun R : AlgebraicTestRandom F Y L 0 H pivot =>
        distanceToCode
          ({fun _ : F => 0} : Set (F → F))
          (fun t : F =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hl R)
              (Sum.inr (Sum.inr (Sum.inr (i, b, t)))))) =
        Probability.avg (fun x : Fin 1 → F =>
          identityTestDistance
            (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x) := by
    calc
      _ = Probability.avg (fun _ : AlgebraicTestRandom F Y L 0 H pivot =>
          Probability.avg (fun x : Fin 1 → F =>
            identityTestDistance
              (fun y : Fin 1 → F => constraint i (Fin.last 1) b y) x)) := by
        apply congrArg Probability.avg
        funext R
        exact hfixedOuter R
      _ = _ := by
        rw [Probability.avg_const]
  exact houter.trans
    (algebraicTestFieldView_identityComponentDistance_avg_eq assignment constraint direction
      pivot nodes nextLayer gamma₀ gamma₁ i b).symm

set_option maxHeartbeats 12000000 in
/-- Projecting the randomness from a larger carrier does not change the average distance of the
identity-test view to the accepting views. -/
theorem algebraicTestFieldView_identityDistance_projected_avg_eq
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l L h H : ℕ}
    (hl : 0 < l) (hL : 0 < L)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F)) :
    Probability.avg (fun R : AlgebraicTestRandom F Y L 0 H pivot =>
      distanceToCode
        {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
        (fun q : identityQuerySlot F l =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hl R)
            (Sum.inr (Sum.inr (Sum.inr q))))) =
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (fun q : identityQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q))))) := by
  classical
  let : Nonempty (identityQuerySlot F l) := by
    exact ⟨(⟨0, hl⟩, 0, 0)⟩
  let dQuery : identityQuerySlot F l → ℝ := fun q =>
    identityTestDistance
      (fun y : Fin 1 → F => constraint q.1 (Fin.last 1) q.2.1 y)
      (fun _ => q.2.2)
  have hcode :
      {view : identityQuerySlot F l → F | algebraicIdentityAccepts view} =
        ({fun _ => 0} : Set (identityQuerySlot F l → F)) := by
    ext view
    constructor
    · intro hv
      funext q
      rcases q with ⟨i, b, t⟩
      have hb := hv i t
      refine Fin.cases ?_ (fun j => ?_) b
      · simpa using hb.1
      · have hj : j = 0 := Fin.eq_zero j
        subst j
        simpa using hb.2
    · intro hv
      rw [Set.mem_singleton_iff] at hv
      subst view
      intro i t
      exact ⟨rfl, rfl⟩
  have hfixed (r : AlgebraicTestRandom F Y l 0 h pivot) :
      distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (fun q : identityQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q)))) =
        Probability.avg dQuery := by
    rw [hcode]
    have hzero := distanceToZeroCode_eq_avg_identityTestDistance
      (fun q : identityQuerySlot F l =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q))))
    calc
      _ = Probability.avg (fun q : identityQuerySlot F l =>
          identityTestDistance
            (fun q : identityQuerySlot F l =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q)))) q) := hzero
      _ = Probability.avg dQuery := by
        apply congrArg Probability.avg
        funext q
        rcases q with ⟨i, b, t⟩
        have hfiber : lastCoordinateFiberPoint r.identityFiber t =
            (fun _ : Fin 1 => t) := by
          funext j
          refine Fin.lastCases ?_ (fun k => ?_) j
          · rfl
          · exact Fin.elim0 k
        change identityTestDistance
            (fun x : Fin 1 → F => constraint i (Fin.last 1) b x)
            (lastCoordinateFiberPoint r.identityFiber t) =
          identityTestDistance
            (fun x : Fin 1 → F => constraint i (Fin.last 1) b x)
            (fun _ => t)
        rw [hfiber]
  let dAmbient : (Fin l × Fin 2) → (Fin 1 → F) → ℝ := fun ib x =>
    identityTestDistance
      (fun y : Fin 1 → F => constraint ib.1 (Fin.last 1) ib.2 y) x
  let eQuery : (Fin l × Fin 2) × F ≃ identityQuerySlot F l :=
    { toFun := fun p => (p.1.1, p.1.2, p.2)
      invFun := fun q => ((q.1, q.2.1), q.2.2)
      left_inv := by
        intro p
        rcases p with ⟨⟨i, b⟩, t⟩
        rfl
      right_inv := by
        intro q
        rcases q with ⟨i, b, t⟩
        rfl }
  let eOne : F ≃ (Fin 1 → F) :=
    { toFun := fun t => fun _ => t
      invFun := fun x => x 0
      left_inv := by
        intro t
        rfl
      right_inv := by
        intro x
        funext i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        rfl }
  let : Nonempty (Fin l × Fin 2) :=
    ⟨(⟨0, hl⟩, 0)⟩
  have hambient : Probability.avg dQuery =
      Probability.avg (fun ib : Fin l × Fin 2 =>
        Probability.avg (fun x : Fin 1 → F => dAmbient ib x)) := by
    calc
      Probability.avg dQuery = Probability.avg (fun p : (Fin l × Fin 2) × F =>
          dQuery (eQuery p)) := (Probability.avg_equiv eQuery dQuery).symm
      _ = Probability.avg (fun ib : Fin l × Fin 2 =>
          Probability.avg (fun t : F => dQuery (eQuery (ib, t)))) := by
        simpa using Probability.avg_prod_eq_avg_avg
          (fun ib t => dQuery (eQuery (ib, t)))
      _ = Probability.avg (fun ib : Fin l × Fin 2 =>
          Probability.avg (fun x : Fin 1 → F => dAmbient ib x)) := by
        apply congrArg Probability.avg
        funext ib
        have he := Probability.avg_equiv eOne (fun x : Fin 1 → F => dAmbient ib x)
        simpa [dQuery, dAmbient, eQuery, eOne] using he
  have hinner := algebraicTestFieldView_identityDistance_avg_eq
    (l := l) (h := h) assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let i₀ : Fin L := ⟨0, hL⟩
  let zeroSample : zeroPropagationRandom F L 1 :=
    ⟨0, ⟨i₀, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot :=
    Classical.choice (inferInstance :
      Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
  let : Nonempty (AlgebraicTestRandom F Y L 0 H pivot) := by
    exact ⟨{
      lowLine := line
      edgeFiber := fun _ => 0
      zeroLine := zeroSample
      identityFiber := fun _ => 0 }⟩
  have houter : Probability.avg (fun R : AlgebraicTestRandom F Y L 0 H pivot =>
      distanceToCode
        {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
        (fun q : identityQuerySlot F l =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (projectAlgebraicTestRandom pivot hl R)
            (Sum.inr (Sum.inr (Sum.inr q))))) = Probability.avg dQuery := by
    calc
      _ = Probability.avg (fun _ : AlgebraicTestRandom F Y L 0 H pivot => Probability.avg dQuery) := by
        apply congrArg Probability.avg
        funext R
        exact hfixed (projectAlgebraicTestRandom pivot hl R)
      _ = Probability.avg dQuery := by rw [Probability.avg_const]
  exact houter.trans (hambient.trans hinner.symm)

set_option maxHeartbeats 5000000 in
/-- Claim 8.2 for the identity test: if every last-row table `constraint i (Fin.last 1) b` differs
from a nonzero polynomial of degree at most `d` with probability at most `8ε`, and
`d / |F| ≤ ε`, then the average distance of the identity-test view to the accepting views is at
least `1 - 9ε`. -/
theorem algebraicTestFieldView_identityDistance_avg_ge_claim82
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ}
    [Nonempty (identityQuerySlot F l)]
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (p : Fin l → Fin 2 → MvPolynomial (Fin 1) F)
    (hp : ∀ i b, p i b ≠ 0)
    (hdeg : ∀ i b, (p i b).totalDegree ≤ d)
    (hclose : ∀ i b, Probability.eventProb (fun x : Fin 1 → F =>
      constraint i (Fin.last 1) b x ≠ MvPolynomial.eval x (p i b)) ≤ 8 * ε)
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    1 - 9 * ε ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (fun q : identityQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q))))) := by
  let : Nonempty (Fin l × Fin 2) := by
    obtain ⟨q⟩ := (inferInstance : Nonempty (identityQuerySlot F l))
    exact ⟨(q.1, q.2.1)⟩
  rw [algebraicTestFieldView_identityDistance_avg_eq assignment constraint direction pivot nodes
    nextLayer gamma₀ gamma₁]
  have hpoint : ∀ ib : Fin l × Fin 2,
      1 - 9 * ε ≤ Probability.avg (fun x : Fin 1 → F =>
        identityTestDistance
          (fun y : Fin 1 → F => constraint ib.1 (Fin.last 1) ib.2 y) x) := by
    intro ib
    exact identityTest_expectedDistance_ge_claim82
      (p ib.1 ib.2)
      (fun x : Fin 1 → F => constraint ib.1 (Fin.last 1) ib.2 x)
      (hp ib.1 ib.2) (hdeg ib.1 ib.2) (by simpa using hclose ib.1 ib.2) hroot
  calc
    1 - 9 * ε = Probability.avg (fun _ : Fin l × Fin 2 => 1 - 9 * ε) := by
      rw [Probability.avg_const]
    _ ≤ Probability.avg (fun ib : Fin l × Fin 2 =>
        Probability.avg (fun x : Fin 1 → F =>
          identityTestDistance
            (fun y : Fin 1 → F =>
              constraint ib.1 (Fin.last 1) ib.2 y) x)) :=
      Probability.avg_le_avg hpoint

end

end
end PCP.BGHSV04
