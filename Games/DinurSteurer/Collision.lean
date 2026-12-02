import Probability.FDist.Disintegration
import Probability.FDist.Pi.Basic
import Games.Projection.Basic
import Games.DinurSteurer.ValueWitness

/-!
# The collision value of Dinur–Steurer

The first analytic step in Dinur–Steurer, *Analytical approach to parallel repetition*
(arXiv:1305.1979), is to replace a projection game's value by its *collision value* `‖G‖`, the
norm of its projection operator applied to the best Bob assignment.  This file defines the square
of the collision value for a `ProjectionGame` (`collisionValueSq`): condition the question
distribution on the left question, push a Bob label through the projection, and sum the squares of
the resulting Alice-label masses.  It proves Claim 2.3 of the paper in squared form,

`val(G)² ≤ collisionValueSq G ≤ val(G)`

(`value_sq_le_collisionValueSq`, `collisionValueSq_le_value`), and that randomized Bob
assignments do not exceed the deterministic maximum
(`randomizedCollisionSquareFor_le_collisionValueSq`).

The tensor relaxation and its approximation theorem are in `Games.DinurSteurer.Relaxation` and
`Games.DinurSteurer.CorrelatedSampling`.
-/

namespace Games.DinurSteurer

open scoped BigOperators

noncomputable section

section
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq Y]
variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

/-- The conditional mass of Alice's label after Bob uses the deterministic assignment `b`. -/
def collisionMass (G : ProjectionGame X Y A B) (b : Y → B) (x : X) (a : A) : ℝ := by
  classical
  exact
    ∑ y, ((G.q.condFst x).p y : ℝ) *
      (if G.proj x y (b y) = a then 1 else 0)

omit [DecidableEq Y] [Nonempty X] [Nonempty A] [Nonempty B] in
@[simp]
theorem collisionMass_nonneg (G : ProjectionGame X Y A B) (b : Y → B) (x : X) (a : A) :
    0 ≤ collisionMass G b x a := by
  classical
  unfold collisionMass
  positivity

omit [DecidableEq Y] [Nonempty X] [Nonempty A] [Nonempty B] in
theorem collisionMass_sum_eq_one (G : ProjectionGame X Y A B) (b : Y → B) (x : X) :
    ∑ a, collisionMass G b x a = 1 := by
  classical
  unfold collisionMass
  calc
    ∑ a, ∑ y, ((G.q.condFst x).p y : ℝ) *
        (if G.proj x y (b y) = a then 1 else 0) =
        ∑ y, ∑ a, ((G.q.condFst x).p y : ℝ) *
          (if G.proj x y (b y) = a then 1 else 0) := by
            rw [Finset.sum_comm]
    _ = ∑ y, ((G.q.condFst x).p y : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          rw [← Finset.mul_sum]
          simp
    _ = 1 := by
          exact_mod_cast (G.q.condFst x).mass_one

omit [DecidableEq Y] [Nonempty X] [Nonempty A] [Nonempty B] in
theorem collisionMass_le_one (G : ProjectionGame X Y A B) (b : Y → B) (x : X) (a : A) :
    collisionMass G b x a ≤ 1 := by
  classical
  have hsum := collisionMass_sum_eq_one G b x
  have hle : collisionMass G b x a ≤ ∑ a', collisionMass G b x a' :=
    Finset.single_le_sum (fun a' _ha' => collisionMass_nonneg G b x a')
      (Finset.mem_univ a)
  simpa [hsum] using hle

omit [DecidableEq Y] [Nonempty X] [Nonempty B] in
theorem collisionMass_sq_le_max (G : ProjectionGame X Y A B) (b : Y → B) (x : X) :
    ∑ a, (collisionMass G b x a) ^ 2 ≤
      ((Finset.univ : Finset A).image (collisionMass G b x)).max'
        (by
          rw [Finset.image_nonempty]
          exact Finset.univ_nonempty) := by
  classical
  let M : ℝ :=
    ((Finset.univ : Finset A).image (collisionMass G b x)).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)
  have hM : ∀ a, collisionMass G b x a ≤ M := by
    intro a
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
  have hterm : ∀ a, (collisionMass G b x a) ^ 2 ≤
      M * collisionMass G b x a := by
    intro a
    have hnonneg := collisionMass_nonneg G b x a
    have hMnonneg : 0 ≤ M := by
      dsimp [M]
      have hmem := Finset.max'_mem
        ((Finset.univ : Finset A).image (collisionMass G b x))
        (by
          rw [Finset.image_nonempty]
          exact Finset.univ_nonempty)
      rcases Finset.mem_image.mp hmem with ⟨a', _ha', ha'⟩
      rw [← ha']
      exact collisionMass_nonneg G b x a'
    nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr (hM a))]
  calc
    ∑ a, (collisionMass G b x a) ^ 2 ≤
        ∑ a, M * collisionMass G b x a :=
      Finset.sum_le_sum (fun a _ha => hterm a)
    _ = M := by
      rw [← Finset.mul_sum, collisionMass_sum_eq_one]
      simp

/-- The squared collision value of one deterministic Bob assignment. -/
def collisionSquareFor (G : ProjectionGame X Y A B) (b : Y → B) : ℝ :=
  ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
    ∑ a, (collisionMass G b x a) ^ 2

omit [DecidableEq Y] [Nonempty X] [Nonempty B] in
theorem collisionSquareFor_le_weighted_response
    (G : ProjectionGame X Y A B) (b : Y → B) (a : X → A)
    (hbest : ∀ x a', collisionMass G b x a' ≤ collisionMass G b x (a x)) :
    collisionSquareFor G b ≤
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) * collisionMass G b x (a x) := by
  classical
  unfold collisionSquareFor
  refine Finset.sum_le_sum ?_
  intro x _hx
  have hsquare : ∑ a', (collisionMass G b x a') ^ 2 ≤
      collisionMass G b x (a x) := by
    calc
      ∑ a', (collisionMass G b x a') ^ 2 ≤
          ((Finset.univ : Finset A).image (collisionMass G b x)).max'
            (by
              rw [Finset.image_nonempty]
              exact Finset.univ_nonempty) := collisionMass_sq_le_max G b x
      _ ≤ collisionMass G b x (a x) := by
        apply Finset.max'_le
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨a', _ha', rfl⟩
        exact hbest x a'
  exact mul_le_mul_of_nonneg_left hsquare (NNReal.coe_nonneg _)

omit [DecidableEq Y] [Nonempty X] [Nonempty A] [Nonempty B] in
theorem winProb_eq_leftMarginal_collisionMass
    (G : ProjectionGame X Y A B) (a : X → A) (b : Y → B) :
    G.winProb (a, b) =
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) * collisionMass G b x (a x) := by
  classical
  let κ : X → FDist Y := fun x => (G.q.condFst x)
  have hbind :
      (G.q.map Prod.fst).bind (fun x => (κ x).map fun y => (x, y)) = G.q := by
    exact FDist.bind_fst_condFst G.q
  calc
    G.winProb (a, b) =
        ((G.q.map Prod.fst).bind (fun x => (κ x).map fun y => (x, y))).prob
          (fun xy => G.wins xy.1 xy.2 (a xy.1) (b xy.2)) := by
            unfold ProjectionGame.winProb
            rw [hbind]
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ((κ x).map (fun y => (x, y))).prob
            (fun xy => G.wins xy.1 xy.2 (a xy.1) (b xy.2)) := by
            rw [FDist.prob_bind]
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) * collisionMass G b x (a x) := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [FDist.prob_map_preimage]
            change ((G.q.map Prod.fst).p x : ℝ) *
                (κ x).prob (fun y => G.wins x y (a x) (b y)) =
              ((G.q.map Prod.fst).p x : ℝ) * collisionMass G b x (a x)
            have hinner :
                (κ x).prob (fun y => G.wins x y (a x) (b y)) =
                  collisionMass G b x (a x) := by
              unfold FDist.prob FDist.probNNReal collisionMass
              rw [NNReal.coe_sum]
              refine Finset.sum_congr rfl ?_
              intro y _hy
              by_cases h : a x = G.proj x y (b y)
              · simp [κ, h, ProjectionGame.wins]
              · simp [h, eq_comm, ProjectionGame.wins]
            rw [hinner]

omit [DecidableEq Y] [Nonempty X] in
theorem collisionSquareFor_le_value_of_best_response
    (G : ProjectionGame X Y A B) (b : Y → B) (a : X → A)
    (hbest : ∀ x a', collisionMass G b x a' ≤ collisionMass G b x (a x)) :
    collisionSquareFor G b ≤ G.value := by
  calc
    collisionSquareFor G b ≤
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) * collisionMass G b x (a x) :=
      collisionSquareFor_le_weighted_response G b a hbest
    _ = G.winProb (a, b) := (winProb_eq_leftMarginal_collisionMass G a b).symm
    _ ≤ G.value := G.strategyValue_le_value (a, b)

omit [DecidableEq Y] [Nonempty X] [Nonempty B] in
theorem exists_best_collision_response
    (G : ProjectionGame X Y A B) (b : Y → B) (x : X) :
    ∃ a : A, ∀ a', collisionMass G b x a' ≤ collisionMass G b x a := by
  classical
  let S : Finset ℝ := (Finset.univ : Finset A).image (collisionMass G b x)
  have hS : S.Nonempty := by
    dsimp [S]
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  let M : ℝ := S.max' hS
  have hMmem : M ∈ S := by
    exact Finset.max'_mem S hS
  rcases Finset.mem_image.mp hMmem with ⟨a, _ha, haM⟩
  refine ⟨a, ?_⟩
  intro a'
  have ha' : collisionMass G b x a' ≤ M := by
    exact Finset.le_max' S (collisionMass G b x a')
      (Finset.mem_image.mpr ⟨a', Finset.mem_univ a', rfl⟩)
  exact ha'.trans_eq haM.symm

omit [DecidableEq Y] [Nonempty X] in
theorem collisionSquareFor_le_value
    (G : ProjectionGame X Y A B) (b : Y → B) :
    collisionSquareFor G b ≤ G.value := by
  let a : X → A := fun x => Classical.choose (exists_best_collision_response G b x)
  have hbest : ∀ x a', collisionMass G b x a' ≤ collisionMass G b x (a x) := by
    intro x a'
    exact Classical.choose_spec (exists_best_collision_response G b x) a'
  exact collisionSquareFor_le_value_of_best_response G b a hbest

/-- The square of the collision value: the maximum of `collisionSquareFor G b` over deterministic
Bob assignments `b`. -/
def collisionValueSq (G : ProjectionGame X Y A B) : ℝ := by
  classical
  exact
    ((Finset.univ : Finset (Y → B)).image (collisionSquareFor G)).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)

omit [Nonempty X] in
/-- **Claim 2.3 of Dinur–Steurer, upper half** (squared): `collisionValueSq G ≤ val(G)`. -/
theorem collisionValueSq_le_value
    (G : ProjectionGame X Y A B) :
    collisionValueSq G ≤ G.value := by
  classical
  unfold collisionValueSq
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨b, _hb, rfl⟩
  exact collisionSquareFor_le_value G b

/-- The conditional projected-label mass of a coordinatewise randomized Bob assignment. -/
def randomizedCollisionMass (G : ProjectionGame X Y A B) (κ : Y → FDist B)
    (x : X) (a : A) : ℝ := by
  classical
  exact
    ∑ y, ((G.q.condFst x).p y : ℝ) *
      ∑ b, ((κ y).p b : ℝ) *
        (if G.proj x y b = a then 1 else 0)

omit [DecidableEq Y] [Nonempty X] [Nonempty A] [Nonempty B] in
@[simp]
theorem randomizedCollisionMass_nonneg
    (G : ProjectionGame X Y A B) (κ : Y → FDist B) (x : X) (a : A) :
    0 ≤ randomizedCollisionMass G κ x a := by
  classical
  unfold randomizedCollisionMass
  positivity

omit [DecidableEq Y] [Nonempty X] [Nonempty A] [Nonempty B] in
theorem randomizedCollisionMass_sum_eq_one
    (G : ProjectionGame X Y A B) (κ : Y → FDist B) (x : X) :
    ∑ a, randomizedCollisionMass G κ x a = 1 := by
  classical
  unfold randomizedCollisionMass
  calc
    ∑ a, ∑ y, ((G.q.condFst x).p y : ℝ) *
        ∑ b, ((κ y).p b : ℝ) * (if G.proj x y b = a then 1 else 0) =
        ∑ y, ∑ a, ((G.q.condFst x).p y : ℝ) *
          ∑ b, ((κ y).p b : ℝ) * (if G.proj x y b = a then 1 else 0) := by
            rw [Finset.sum_comm]
    _ = ∑ y, ((G.q.condFst x).p y : ℝ) *
          ∑ b, ((κ y).p b : ℝ) *
            ∑ a, (if G.proj x y b = a then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          calc
            ∑ a, ((G.q.condFst x).p y : ℝ) *
                ∑ b, ((κ y).p b : ℝ) *
                  (if G.proj x y b = a then 1 else 0) =
                ((G.q.condFst x).p y : ℝ) *
                  ∑ a, ∑ b, ((κ y).p b : ℝ) *
                    (if G.proj x y b = a then 1 else 0) := by
                      rw [← Finset.mul_sum]
            _ = ((G.q.condFst x).p y : ℝ) *
                  ∑ b, ∑ a, ((κ y).p b : ℝ) *
                    (if G.proj x y b = a then 1 else 0) := by
                      congr 1
                      rw [Finset.sum_comm]
            _ = ((G.q.condFst x).p y : ℝ) *
                  ∑ b, ((κ y).p b : ℝ) *
                    ∑ a, (if G.proj x y b = a then 1 else 0) := by
                      refine congrArg (fun z : ℝ =>
                        ((G.q.condFst x).p y : ℝ) * z) ?_
                      refine Finset.sum_congr rfl ?_
                      intro b _hb
                      rw [Finset.mul_sum]
    _ = ∑ y, ((G.q.condFst x).p y : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          have hinner :
              ∑ b, ((κ y).p b : ℝ) *
                  ∑ a, (if G.proj x y b = a then 1 else 0) =
                ∑ b, ((κ y).p b : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro b _hb
            have hlabels :
                ∑ a, (if G.proj x y b = a then (1 : ℝ) else 0) = 1 := by
              simp
            rw [hlabels, mul_one]
          rw [hinner]
          have hκ : ∑ b, ((κ y).p b : ℝ) = 1 := by
            exact_mod_cast (κ y).mass_one
          rw [hκ, mul_one]
    _ = 1 := by
          exact_mod_cast (G.q.condFst x).mass_one

omit [DecidableEq Y] [Nonempty X] [Nonempty B] in
theorem randomizedCollisionMass_sq_le_max
    (G : ProjectionGame X Y A B) (κ : Y → FDist B) (x : X) :
    ∑ a, (randomizedCollisionMass G κ x a) ^ 2 ≤
      ((Finset.univ : Finset A).image (randomizedCollisionMass G κ x)).max'
        (by
          rw [Finset.image_nonempty]
          exact Finset.univ_nonempty) := by
  classical
  let M : ℝ :=
    ((Finset.univ : Finset A).image (randomizedCollisionMass G κ x)).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)
  have hM : ∀ a, randomizedCollisionMass G κ x a ≤ M := by
    intro a
    exact Finset.le_max' _ _
      (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
  have hterm : ∀ a, (randomizedCollisionMass G κ x a) ^ 2 ≤
      M * randomizedCollisionMass G κ x a := by
    intro a
    have hnonneg := randomizedCollisionMass_nonneg G κ x a
    have hMnonneg : 0 ≤ M := by
      dsimp [M]
      have hmem := Finset.max'_mem
        ((Finset.univ : Finset A).image (randomizedCollisionMass G κ x))
        (by
          rw [Finset.image_nonempty]
          exact Finset.univ_nonempty)
      rcases Finset.mem_image.mp hmem with ⟨a', _ha', ha'⟩
      rw [← ha']
      exact randomizedCollisionMass_nonneg G κ x a'
    nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr (hM a))]
  calc
    ∑ a, (randomizedCollisionMass G κ x a) ^ 2 ≤
        ∑ a, M * randomizedCollisionMass G κ x a :=
      Finset.sum_le_sum (fun a _ha => hterm a)
    _ = M := by
      rw [← Finset.mul_sum, randomizedCollisionMass_sum_eq_one]
      simp

/-- The squared collision value of one randomized Bob assignment. -/
def randomizedCollisionSquareFor (G : ProjectionGame X Y A B) (κ : Y → FDist B) : ℝ :=
  ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
    ∑ a, (randomizedCollisionMass G κ x a) ^ 2

omit [DecidableEq Y] [Nonempty X] [Nonempty B] in
theorem randomizedCollisionSquareFor_le_weighted_response
    (G : ProjectionGame X Y A B) (κ : Y → FDist B) (a : X → A)
    (hbest : ∀ x a', randomizedCollisionMass G κ x a' ≤
      randomizedCollisionMass G κ x (a x)) :
    randomizedCollisionSquareFor G κ ≤
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) * randomizedCollisionMass G κ x (a x) := by
  classical
  unfold randomizedCollisionSquareFor
  refine Finset.sum_le_sum ?_
  intro x _hx
  have hsquare : ∑ a', (randomizedCollisionMass G κ x a') ^ 2 ≤
      randomizedCollisionMass G κ x (a x) := by
    calc
      ∑ a', (randomizedCollisionMass G κ x a') ^ 2 ≤
          ((Finset.univ : Finset A).image (randomizedCollisionMass G κ x)).max'
            (by
              rw [Finset.image_nonempty]
              exact Finset.univ_nonempty) := randomizedCollisionMass_sq_le_max G κ x
      _ ≤ randomizedCollisionMass G κ x (a x) := by
        apply Finset.max'_le
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨a', _ha', rfl⟩
        exact hbest x a'
  exact mul_le_mul_of_nonneg_left hsquare (NNReal.coe_nonneg _)

omit [Nonempty Y] [Nonempty B] in
theorem pi_expected_indicator
    (κ : Y → FDist B) (y : Y) (E : B → Prop) [DecidablePred E] :
    ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * (if E (f y) then 1 else 0) =
      ∑ b, ((κ y).p b : ℝ) * (if E b then 1 else 0) := by
  classical
  have hprob := FDist.prob_map_preimage (FDist.pi κ) (fun f : Y → B => f y) E
  rw [FDist.pi_map_coord κ y] at hprob
  have hleft :
      ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * (if E (f y) then 1 else 0) =
        (FDist.pi κ).prob (fun f => E (f y)) := by
    unfold FDist.prob FDist.probNNReal
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl ?_
    intro f _hf
    by_cases h : E (f y) <;> simp [h]
  have hright :
      ∑ b, ((κ y).p b : ℝ) * (if E b then 1 else 0) = (κ y).prob E := by
    unfold FDist.prob FDist.probNNReal
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl ?_
    intro b _hb
    by_cases h : E b <;> simp [h]
  calc
    ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * (if E (f y) then 1 else 0) =
        (FDist.pi κ).prob (fun f => E (f y)) := hleft
    _ = (κ y).prob E := hprob.symm
    _ = ∑ b, ((κ y).p b : ℝ) * (if E b then 1 else 0) := hright.symm

omit [Nonempty X] [Nonempty A] [Nonempty B] in
theorem pi_expected_collisionMass
    (G : ProjectionGame X Y A B) (κ : Y → FDist B) (x : X) (a : A) :
    ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * collisionMass G f x a =
      randomizedCollisionMass G κ x a := by
  classical
  unfold collisionMass randomizedCollisionMass
  simp only [FDist.pi_apply]
  calc
    ∑ f : Y → B, (↑(∏ y, (κ y).p (f y)) : ℝ) *
          ∑ y, ((G.q.condFst x).p y : ℝ) *
            (if G.proj x y (f y) = a then 1 else 0) =
        ∑ y, ∑ f : Y → B, (↑(∏ y, (κ y).p (f y)) : ℝ) *
          (((G.q.condFst x).p y : ℝ) *
            (if G.proj x y (f y) = a then 1 else 0)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro y _hy
              rw [Finset.mul_sum]
    _ = ∑ y, ((G.q.condFst x).p y : ℝ) *
          ∑ f : Y → B, (↑(∏ y, (κ y).p (f y)) : ℝ) *
            (if G.proj x y (f y) = a then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          calc
            ∑ f : Y → B, (↑(∏ y, (κ y).p (f y)) : ℝ) *
                (((G.q.condFst x).p y : ℝ) *
                  (if G.proj x y (f y) = a then 1 else 0)) =
                ∑ f : Y → B, ((G.q.condFst x).p y : ℝ) *
                  ((↑(∏ y, (κ y).p (f y)) : ℝ) *
                    (if G.proj x y (f y) = a then 1 else 0)) := by
                      refine Finset.sum_congr rfl ?_
                      intro f _hf
                      ring
            _ = ((G.q.condFst x).p y : ℝ) *
                ∑ f : Y → B, (↑(∏ y, (κ y).p (f y)) : ℝ) *
                  (if G.proj x y (f y) = a then 1 else 0) := by
                      rw [Finset.mul_sum]
    _ = randomizedCollisionMass G κ x a := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          congr 1
          simpa only [FDist.pi_apply] using
            (pi_expected_indicator κ y (fun b => G.proj x y b = a))

omit [Nonempty X] [Nonempty A] [Nonempty B] in
theorem randomizedWeightedResponse_eq_piWinProb
    (G : ProjectionGame X Y A B) (κ : Y → FDist B) (a : X → A) :
    ∑ x, ((G.q.map Prod.fst).p x : ℝ) * randomizedCollisionMass G κ x (a x) =
      ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * G.winProb (a, f) := by
  classical
  calc
    ∑ x, ((G.q.map Prod.fst).p x : ℝ) * randomizedCollisionMass G κ x (a x) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * collisionMass G f x (a x) := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [pi_expected_collisionMass]
    _ = ∑ x, ∑ f : Y → B, ((G.q.map Prod.fst).p x : ℝ) *
          (((FDist.pi κ).p f : ℝ) * collisionMass G f x (a x)) := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [Finset.mul_sum]
    _ = ∑ f : Y → B, ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          (((FDist.pi κ).p f : ℝ) * collisionMass G f x (a x)) := by
            rw [Finset.sum_comm]
    _ = ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) *
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) * collisionMass G f x (a x) := by
            refine Finset.sum_congr rfl ?_
            intro f _hf
            calc
              ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
                    (((FDist.pi κ).p f : ℝ) * collisionMass G f x (a x)) =
                  ∑ x, ((FDist.pi κ).p f : ℝ) *
                    (((G.q.map Prod.fst).p x : ℝ) * collisionMass G f x (a x)) := by
                      refine Finset.sum_congr rfl ?_
                      intro x _hx
                      ring
              _ = ((FDist.pi κ).p f : ℝ) *
                    ∑ x, ((G.q.map Prod.fst).p x : ℝ) * collisionMass G f x (a x) := by
                      rw [Finset.mul_sum]
    _ = ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * G.winProb (a, f) := by
            refine Finset.sum_congr rfl ?_
            intro f _hf
            rw [winProb_eq_leftMarginal_collisionMass]

omit [DecidableEq Y] [Nonempty X] [Nonempty B] in
theorem exists_best_randomized_collision_response
    (G : ProjectionGame X Y A B) (κ : Y → FDist B) (x : X) :
    ∃ a : A, ∀ a', randomizedCollisionMass G κ x a' ≤
      randomizedCollisionMass G κ x a := by
  classical
  let S : Finset ℝ := (Finset.univ : Finset A).image (randomizedCollisionMass G κ x)
  have hS : S.Nonempty := by
    dsimp [S]
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  let M : ℝ := S.max' hS
  have hMmem : M ∈ S := by
    exact Finset.max'_mem S hS
  rcases Finset.mem_image.mp hMmem with ⟨a, _ha, haM⟩
  refine ⟨a, ?_⟩
  intro a'
  have ha' : randomizedCollisionMass G κ x a' ≤ M := by
    exact Finset.le_max' S (randomizedCollisionMass G κ x a')
      (Finset.mem_image.mpr ⟨a', Finset.mem_univ a', rfl⟩)
  exact ha'.trans_eq haM.symm

omit [Nonempty X] in
theorem randomizedCollisionSquareFor_le_value
    (G : ProjectionGame X Y A B) (κ : Y → FDist B) :
    randomizedCollisionSquareFor G κ ≤ G.value := by
  classical
  let a : X → A := fun x =>
    Classical.choose (exists_best_randomized_collision_response G κ x)
  have hbest : ∀ x a', randomizedCollisionMass G κ x a' ≤
      randomizedCollisionMass G κ x (a x) := by
    intro x a'
    exact Classical.choose_spec (exists_best_randomized_collision_response G κ x) a'
  calc
    randomizedCollisionSquareFor G κ ≤
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) * randomizedCollisionMass G κ x (a x) :=
      randomizedCollisionSquareFor_le_weighted_response G κ a hbest
    _ = ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * G.winProb (a, f) :=
      randomizedWeightedResponse_eq_piWinProb G κ a
    _ ≤ G.value := by
      exact G.randomized_strategies_do_not_help (FDist.pi κ)
        (fun _ : Y → B => a) (fun f => f)

omit [Nonempty X] in
theorem weighted_average_sq_le_weighted_square
    (μ : FDist X) (p : X → ℝ) :
    (∑ x, (μ.p x : ℝ) * p x) ^ 2 ≤
      ∑ x, (μ.p x : ℝ) * (p x) ^ 2 := by
  classical
  let f : X → ℝ := fun x => Real.sqrt (μ.p x : ℝ)
  let g : X → ℝ := fun x => Real.sqrt (μ.p x : ℝ) * p x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (s := (Finset.univ : Finset X)) (f := f) (g := g)
  have hf : ∑ x, f x * g x = ∑ x, (μ.p x : ℝ) * p x := by
    refine Finset.sum_congr rfl ?_
    intro x _hx
    dsimp [f, g]
    rw [← mul_assoc, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
  have hff : ∑ x, (f x) ^ 2 = ∑ x, (μ.p x : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro x _hx
    dsimp [f]
    exact Real.sq_sqrt (NNReal.coe_nonneg _)
  have hgg : ∑ x, (g x) ^ 2 = ∑ x, (μ.p x : ℝ) * (p x) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro x _hx
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
  rw [hf, hff, hgg] at hcs
  have hmass : ∑ x, (μ.p x : ℝ) = 1 := by
    exact_mod_cast μ.mass_one
  simpa [hmass] using hcs

omit [DecidableEq Y] [Nonempty X] [Nonempty A] [Nonempty B] in
theorem weighted_response_sq_le_collisionSquareFor
    (G : ProjectionGame X Y A B) (a : X → A) (b : Y → B) :
    ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        (collisionMass G b x (a x)) ^ 2 ≤ collisionSquareFor G b := by
  classical
  unfold collisionSquareFor
  refine Finset.sum_le_sum ?_
  intro x _hx
  have hsingle : (collisionMass G b x (a x)) ^ 2 ≤
      ∑ a', (collisionMass G b x a') ^ 2 := by
    exact Finset.single_le_sum (fun a' _ha' => sq_nonneg _) (Finset.mem_univ (a x))
  exact mul_le_mul_of_nonneg_left hsingle (NNReal.coe_nonneg _)

omit [Nonempty X] [Nonempty A] in
theorem collisionSquareFor_le_collisionValueSq
    (G : ProjectionGame X Y A B) (b : Y → B) :
    collisionSquareFor G b ≤ collisionValueSq G := by
  classical
  unfold collisionValueSq
  exact Finset.le_max' _ _
    (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)

omit [Nonempty X] [Nonempty A] in
/-- A randomized Bob assignment (independent across questions) has collision square at most the
deterministic maximum `collisionValueSq G`. -/
theorem randomizedCollisionSquareFor_le_collisionValueSq
    (G : ProjectionGame X Y A B) (κ : Y → FDist B) :
    randomizedCollisionSquareFor G κ ≤ collisionValueSq G := by
  classical
  have hjensen : ∀ x a,
      (randomizedCollisionMass G κ x a) ^ 2 ≤
        ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) *
          (collisionMass G f x a) ^ 2 := by
    intro x a
    rw [← pi_expected_collisionMass G κ x a]
    exact weighted_average_sq_le_weighted_square
      (FDist.pi κ) (fun f : Y → B => collisionMass G f x a)
  unfold randomizedCollisionSquareFor
  calc
    ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ a, (randomizedCollisionMass G κ x a) ^ 2 ≤
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ a, ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) *
            (collisionMass G f x a) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro x _hx
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun a _ha => hjensen x a))
        (NNReal.coe_nonneg _)
    _ = ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) *
          collisionSquareFor G f := by
      calc
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ a, ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) *
              (collisionMass G f x a) ^ 2 =
            ∑ x, ∑ a, ((G.q.map Prod.fst).p x : ℝ) *
              ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) *
                (collisionMass G f x a) ^ 2 := by
                  refine Finset.sum_congr rfl ?_
                  intro x _hx
                  rw [Finset.mul_sum]
        _ = ∑ x, ∑ a, ∑ f : Y → B,
              ((G.q.map Prod.fst).p x : ℝ) *
                (((FDist.pi κ).p f : ℝ) * (collisionMass G f x a) ^ 2) := by
                  refine Finset.sum_congr rfl ?_
                  intro x _hx
                  refine Finset.sum_congr rfl ?_
                  intro a _ha
                  rw [Finset.mul_sum]
        _ = ∑ x, ∑ f : Y → B, ∑ a,
              ((G.q.map Prod.fst).p x : ℝ) *
                (((FDist.pi κ).p f : ℝ) * (collisionMass G f x a) ^ 2) := by
                  refine Finset.sum_congr rfl ?_
                  intro x _hx
                  exact (Finset.sum_comm
                    (s := (Finset.univ : Finset A))
                    (t := (Finset.univ : Finset (Y → B)))
                    (f := fun a (f : Y → B) =>
                      ((G.q.map Prod.fst).p x : ℝ) *
                        (((FDist.pi κ).p f : ℝ) *
                          (collisionMass G f x a) ^ 2)))
        _ = ∑ f : Y → B, ∑ x, ∑ a,
              ((G.q.map Prod.fst).p x : ℝ) *
                (((FDist.pi κ).p f : ℝ) * (collisionMass G f x a) ^ 2) := by
                  exact (Finset.sum_comm
                    (s := (Finset.univ : Finset X))
                    (t := (Finset.univ : Finset (Y → B)))
                    (f := fun x (f : Y → B) =>
                      ∑ a, ((G.q.map Prod.fst).p x : ℝ) *
                        (((FDist.pi κ).p f : ℝ) *
                          (collisionMass G f x a) ^ 2)))
        _ = ∑ f : Y → B, ∑ x, ((FDist.pi κ).p f : ℝ) *
              (((G.q.map Prod.fst).p x : ℝ) *
                ∑ a, (collisionMass G f x a) ^ 2) := by
                  refine Finset.sum_congr rfl ?_
                  intro f _hf
                  refine Finset.sum_congr rfl ?_
                  intro x _hx
                  calc
                    ∑ a, ((G.q.map Prod.fst).p x : ℝ) *
                          (((FDist.pi κ).p f : ℝ) *
                            (collisionMass G f x a) ^ 2) =
                        ∑ a, ((FDist.pi κ).p f : ℝ) *
                          (((G.q.map Prod.fst).p x : ℝ) *
                            (collisionMass G f x a) ^ 2) := by
                              refine Finset.sum_congr rfl ?_
                              intro a _ha
                              ring
                    _ = ((FDist.pi κ).p f : ℝ) *
                          (((G.q.map Prod.fst).p x : ℝ) *
                            ∑ a, (collisionMass G f x a) ^ 2) := by
                              simp only [Finset.mul_sum]
        _ = ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) *
              collisionSquareFor G f := by
                  refine Finset.sum_congr rfl ?_
                  intro f _hf
                  unfold collisionSquareFor
                  rw [Finset.mul_sum]
    _ ≤ ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * collisionValueSq G := by
      refine Finset.sum_le_sum ?_
      intro f _hf
      exact mul_le_mul_of_nonneg_left
        (collisionSquareFor_le_collisionValueSq G f)
        (NNReal.coe_nonneg _)
    _ = collisionValueSq G := by
      calc
        ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * collisionValueSq G =
            ∑ f : Y → B, collisionValueSq G * ((FDist.pi κ).p f : ℝ) := by
              refine Finset.sum_congr rfl ?_
              intro f _hf
              ring
        _ = collisionValueSq G * ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) := by
              rw [Finset.mul_sum]
        _ = collisionValueSq G * 1 := by
              have hmass : ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) = 1 := by
                exact_mod_cast (FDist.pi κ).mass_one
              rw [hmass]
        _ = collisionValueSq G := by ring

omit [Nonempty X] in
/-- **Claim 2.3 of Dinur–Steurer, lower half** (squared): `val(G)² ≤ collisionValueSq G`. -/
theorem value_sq_le_collisionValueSq
    (G : ProjectionGame X Y A B) :
    (G.value) ^ 2 ≤ collisionValueSq G := by
  classical
  obtain ⟨σ, hσ⟩ := exists_strategy_attaining_value G
  rcases σ with ⟨a, b⟩
  have hwin := winProb_eq_leftMarginal_collisionMass G a b
  have havg := weighted_average_sq_le_weighted_square
    (G.q.map Prod.fst) (fun x => collisionMass G b x (a x))
  calc
    (G.value) ^ 2 = (G.winProb (a, b)) ^ 2 := by rw [hσ]
    _ = (∑ x, ((G.q.map Prod.fst).p x : ℝ) * collisionMass G b x (a x)) ^ 2 := by
      rw [hwin]
    _ ≤ ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        (collisionMass G b x (a x)) ^ 2 := havg
    _ ≤ collisionSquareFor G b := weighted_response_sq_le_collisionSquareFor G a b
    _ ≤ collisionValueSq G := collisionSquareFor_le_collisionValueSq G b

end

end

end Games.DinurSteurer
