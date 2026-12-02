import Probability.Average.Basic
import Probability.Average.Lemmas
import Probability.Average.Fubini

/-!
# TR18-006 Lemma 7.2: generic averaging/indicator helpers

Domain-independent finite-average and indicator-collapse lemmas used by the
Lemma 7.2 foliation-frontier development (`Lemma72.FoliationFrontier`).  None
of these mention `data`/`Basis26`; they are pure statements about
`Probability.avg`-nested finite averages and `ite`-indicators, split out here so that
iterating on the open reindex in `FoliationFrontier.lean` does not
re-elaborate them.
-/

noncomputable section

namespace Probability

/-- Generic Fubini block swap: a seven-fold nested finite average commutes
past a four-fold nested finite average.  This is `Probability.avg_avg_comm` applied
after flattening each block into a single average over its product type (via
`Probability.avg_prod_eq_avg_avg`), used to swap the seven physical Lemma 7.2 batch
averages past the four raw anchor/companion-point averages in
`avg_batches_fixedSemanticStaticRawSplitFiber_eq_avg_prefix_tails_kernels_raw`
below (step 1 of the genuine open reindex). -/
theorem avg_avg_comm_sevenBlock_fourBlock
    {A1 A2 A3 A4 A5 A6 A7 B1 B2 B3 B4 : Type*}
    [Fintype A1] [Fintype A2] [Fintype A3] [Fintype A4] [Fintype A5]
    [Fintype A6] [Fintype A7] [Fintype B1] [Fintype B2] [Fintype B3]
    [Fintype B4]
    [Nonempty A1] [Nonempty A2] [Nonempty A3] [Nonempty A4] [Nonempty A5]
    [Nonempty A6] [Nonempty A7] [Nonempty B1] [Nonempty B2] [Nonempty B3]
    [Nonempty B4]
    (f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → B1 → B2 → B3 → B4 → ℝ) :
    Probability.avg (fun a1 : A1 => Probability.avg (fun a2 : A2 => Probability.avg (fun a3 : A3 =>
      Probability.avg (fun a4 : A4 => Probability.avg (fun a5 : A5 => Probability.avg (fun a6 : A6 =>
        Probability.avg (fun a7 : A7 => Probability.avg (fun b1 : B1 => Probability.avg (fun b2 : B2 =>
          Probability.avg (fun b3 : B3 => Probability.avg (fun b4 : B4 =>
            f a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4))))))))))) =
      Probability.avg (fun b1 : B1 => Probability.avg (fun b2 : B2 => Probability.avg (fun b3 : B3 =>
        Probability.avg (fun b4 : B4 => Probability.avg (fun a1 : A1 => Probability.avg (fun a2 : A2 =>
          Probability.avg (fun a3 : A3 => Probability.avg (fun a4 : A4 => Probability.avg (fun a5 : A5 =>
            Probability.avg (fun a6 : A6 => Probability.avg (fun a7 : A7 =>
              f a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4))))))))))) := by
  classical
  have flatten7 : ∀ (G : A1 → A2 → A3 → A4 → A5 → A6 → A7 → ℝ),
      Probability.avg (fun a1 : A1 => Probability.avg (fun a2 : A2 => Probability.avg (fun a3 : A3 =>
        Probability.avg (fun a4 : A4 => Probability.avg (fun a5 : A5 => Probability.avg (fun a6 : A6 =>
          Probability.avg (fun a7 : A7 => G a1 a2 a3 a4 a5 a6 a7)))))))  =
      Probability.avg (fun a : A1 × A2 × A3 × A4 × A5 × A6 × A7 =>
        G a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) := by
    intro G
    simp only [← Probability.avg_prod_eq_avg_avg]
  have flatten4 : ∀ (H : B1 → B2 → B3 → B4 → ℝ),
      Probability.avg (fun b1 : B1 => Probability.avg (fun b2 : B2 => Probability.avg (fun b3 : B3 =>
        Probability.avg (fun b4 : B4 => H b1 b2 b3 b4)))) =
      Probability.avg (fun b : B1 × B2 × B3 × B4 => H b.1 b.2.1 b.2.2.1 b.2.2.2) := by
    intro H
    simp only [← Probability.avg_prod_eq_avg_avg]
  rw [flatten7 (fun a1 a2 a3 a4 a5 a6 a7 =>
    Probability.avg (fun b1 : B1 => Probability.avg (fun b2 : B2 => Probability.avg (fun b3 : B3 =>
      Probability.avg (fun b4 : B4 => f a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4)))))]
  rw [show (fun a : A1 × A2 × A3 × A4 × A5 × A6 × A7 =>
      Probability.avg (fun b1 : B1 => Probability.avg (fun b2 : B2 => Probability.avg (fun b3 : B3 =>
        Probability.avg (fun b4 : B4 =>
          f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2
            b1 b2 b3 b4))))) =
      (fun a : A1 × A2 × A3 × A4 × A5 × A6 × A7 =>
        Probability.avg (fun b : B1 × B2 × B3 × B4 =>
          f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2
            b.1 b.2.1 b.2.2.1 b.2.2.2)) from
    funext (fun a => flatten4 (fun b1 b2 b3 b4 =>
      f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2
        b1 b2 b3 b4))]
  rw [Probability.avg_avg_comm (fun (a : A1 × A2 × A3 × A4 × A5 × A6 × A7)
      (b : B1 × B2 × B3 × B4) =>
    f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2
      b.1 b.2.1 b.2.2.1 b.2.2.2)]
  rw [show (fun b : B1 × B2 × B3 × B4 =>
      Probability.avg (fun a : A1 × A2 × A3 × A4 × A5 × A6 × A7 =>
        f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2
          b.1 b.2.1 b.2.2.1 b.2.2.2)) =
      (fun b : B1 × B2 × B3 × B4 =>
        Probability.avg (fun a1 : A1 => Probability.avg (fun a2 : A2 => Probability.avg (fun a3 : A3 =>
          Probability.avg (fun a4 : A4 => Probability.avg (fun a5 : A5 => Probability.avg (fun a6 : A6 =>
            Probability.avg (fun a7 : A7 =>
              f a1 a2 a3 a4 a5 a6 a7 b.1 b.2.1 b.2.2.1 b.2.2.2)))))))) from
    funext (fun b => (flatten7 (fun a1 a2 a3 a4 a5 a6 a7 =>
      f a1 a2 a3 a4 a5 a6 a7 b.1 b.2.1 b.2.2.1 b.2.2.2)).symm)]
  rw [← flatten4 (fun b1 b2 b3 b4 =>
    Probability.avg (fun a1 : A1 => Probability.avg (fun a2 : A2 => Probability.avg (fun a3 : A3 =>
      Probability.avg (fun a4 : A4 => Probability.avg (fun a5 : A5 => Probability.avg (fun a6 : A6 =>
        Probability.avg (fun a7 : A7 =>
          f a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4))))))))]

/-- Pull a batch-independent scalar out of a seven-fold nested finite average.
This is `Probability.avg_mul_left` applied at each of the seven levels.  It is the
factoring step (step 1b) that isolates the seven physical Lemma 7.2 batch
averages of the four card-normalized semantic-static indicators as a single
scalar depending only on the four raw points, separated from the
batch-independent row-factor/kernel product `g`, in
`avg_batches_fixedSemanticStaticRawSplitFiber_eq_avg_prefix_tails_kernels_raw`
below. -/
theorem avg_sevenBlock_mul_left
    {A1 A2 A3 A4 A5 A6 A7 : Type*}
    [Fintype A1] [Fintype A2] [Fintype A3] [Fintype A4] [Fintype A5]
    [Fintype A6] [Fintype A7]
    (g : ℝ) (H : A1 → A2 → A3 → A4 → A5 → A6 → A7 → ℝ) :
    Probability.avg (fun a1 : A1 => Probability.avg (fun a2 : A2 => Probability.avg (fun a3 : A3 =>
      Probability.avg (fun a4 : A4 => Probability.avg (fun a5 : A5 => Probability.avg (fun a6 : A6 =>
        Probability.avg (fun a7 : A7 => g * H a1 a2 a3 a4 a5 a6 a7))))))) =
      g * Probability.avg (fun a1 : A1 => Probability.avg (fun a2 : A2 => Probability.avg (fun a3 : A3 =>
        Probability.avg (fun a4 : A4 => Probability.avg (fun a5 : A5 => Probability.avg (fun a6 : A6 =>
          Probability.avg (fun a7 : A7 => H a1 a2 a3 a4 a5 a6 a7))))))) := by
  simp only [Probability.avg_mul_left]

/-- Pull a scalar out of a two-fold nested finite average. -/
theorem avg_twoBlock_mul_left {A B : Type*} [Fintype A] [Fintype B]
    (g : ℝ) (H : A → B → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => g * H a b)) =
      g * Probability.avg (fun a : A => Probability.avg (fun b : B => H a b)) := by
  simp only [Probability.avg_mul_left]

/-- A two-fold nested average of a product of two factors depending on
*separate* variables splits as the product of the two one-variable averages.
Applied to the Lemma 7.2 batch kernel: the row-0 semantic static is built from
the shared batches together with `firstGamma` only, and the row-2 one from the
shared batches together with `thirdGamma` only, so conditionally on the five
shared batch coordinates the two rows' support indicators are independent. -/
theorem avg_avg_mul_of_indep {A B : Type*} [Fintype A] [Fintype B]
    (f : A → ℝ) (g : B → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => f a * g b)) =
      Probability.avg f * Probability.avg g := by
  simp only [Probability.avg_mul_left]
  rw [show (fun a : A => f a * Probability.avg g) = (fun a : A => Probability.avg g * f a) from
    funext fun a => mul_comm _ _, Probability.avg_mul_left, mul_comm]

/-- The average of the indicator that a uniform variable hits a prescribed
value is the reciprocal of the cardinality. -/
theorem avg_ite_eq_const {G : Type*} [Fintype G] [DecidableEq G] (c : G) :
    Probability.avg (fun g : G => if c = g then (1 : ℝ) else 0) =
      1 / (Fintype.card G : ℝ) := by
  classical
  unfold Probability.avg
  rw [Finset.sum_ite_eq]
  simp

/-- Averaging an equality indicator over *one* component of an equivalence into
a five-fold product, with the other four components held fixed, splits into the
four fixed-component indicators times `1 / card`.

This is the closed form of the Lemma 7.2 single-batch static factors: by
`MainTheorem.Eq30.staticAssignmentOfBatches` the batch-built semantic static is
literally `cleanKStaticBatchAssignmentEquiv.symm` applied to the five-tuple
`((((outer, gammaBar), psi), deltaP), deltaQ)`, so averaging the support
indicator over the `GammaBar` batch (the only batch that distinguishes the two
rows) leaves exactly the conditions that the prescribed static have the given
outer block, the given `Psi7b` component, and the given two private Delta
components -- each of which is `0` for the other row, which is what pins the
row-0 and row-2 statics to a common `outer` with vanishing foreign
components. -/
theorem avg_ite_eq_symm_prod5 {G X O P D Q : Type*} [Fintype G] [DecidableEq G]
    [DecidableEq X] [DecidableEq O] [DecidableEq P] [DecidableEq D]
    [DecidableEq Q]
    (e : X ≃ ((((O × G) × P) × D) × Q))
    (x : X) (o : O) (p : P) (d : D) (q : Q) :
    Probability.avg (fun g : G =>
        if x = e.symm ((((o, g), p), d), q) then (1 : ℝ) else 0) =
      (if (e x).1.1.1.1 = o then (1 : ℝ) else 0) *
            (if (e x).1.1.2 = p then (1 : ℝ) else 0) *
          (if (e x).1.2 = d then (1 : ℝ) else 0) *
        (if (e x).2 = q then (1 : ℝ) else 0) *
      (1 / (Fintype.card G : ℝ)) := by
  classical
  have hsplit : ∀ g : G,
      (if x = e.symm ((((o, g), p), d), q) then (1 : ℝ) else 0) =
        (if (e x).1.1.1.1 = o then (1 : ℝ) else 0) *
              (if (e x).1.1.2 = p then (1 : ℝ) else 0) *
            (if (e x).1.2 = d then (1 : ℝ) else 0) *
          (if (e x).2 = q then (1 : ℝ) else 0) *
        (if (e x).1.1.1.2 = g then (1 : ℝ) else 0) := by
    intro g
    simp only [Equiv.eq_symm_apply]
    by_cases h1 : (e x).1.1.1.1 = o <;> by_cases h2 : (e x).1.1.2 = p <;>
      by_cases h3 : (e x).1.2 = d <;> by_cases h4 : (e x).2 = q <;>
      by_cases h5 : (e x).1.1.1.2 = g <;>
      simp_all [Prod.ext_iff]
  simp only [hsplit]
  rw [Probability.avg_mul_left, avg_ite_eq_const]

/-- Two indicators testing the *same* unknown value `s` against two known
values `x` and `y` collapse: their product is the (known, `s`-independent)
indicator that `x = y`, times a single one of them.  Pointwise ingredient of
`fourIndicator_pairCollapse`. -/
theorem ite_eq_pair_collapse {X : Type*} [DecidableEq X] (x y s : X) :
    (if x = s then (1 : ℝ) else 0) * (if y = s then (1 : ℝ) else 0) =
      (if x = y then (1 : ℝ) else 0) * (if x = s then (1 : ℝ) else 0) := by
  by_cases hxy : x = y
  · subst y
    simp
  · by_cases hxs : x = s
    · subst s
      simp [eq_comm]
    · simp [hxy, hxs]

/-- The four card-normalized semantic-static indicators of the Lemma 7.2
frontier collapse onto a *pair* support condition.  The row-0 points `x1, x3`
are both tested against the batch-built static `s1` and the row-2 points
`x2, x4` against `s3`; the product is nonzero only when the two row-0 points
carry the *same* semantic static and likewise for row 2, and in that case
reduces to a single indicator per row.

The point is that the two extracted factors `[x1 = x3]` and `[x2 = x4]` are
independent of the batch coordinates, so they can be pulled out of the seven
batch averages, exposing the "each row's two raw points share a semantic
static" foliation that must be matched against the target side's
"statics share an adapted raw prefix" foliation. -/
theorem fourIndicator_pairCollapse {X : Type*} [DecidableEq X]
    (N : ℝ) (x1 x2 x3 x4 s1 s3 : X) :
    (N * (if x1 = s1 then (1 : ℝ) else 0)) *
        ((N * (if x2 = s3 then (1 : ℝ) else 0)) *
          ((N * (if x3 = s1 then (1 : ℝ) else 0)) *
            (N * (if x4 = s3 then (1 : ℝ) else 0)))) =
      (if x1 = x3 then (1 : ℝ) else 0) * (if x2 = x4 then (1 : ℝ) else 0) *
        (N * N * N * N *
          ((if x1 = s1 then (1 : ℝ) else 0) *
            (if x2 = s3 then (1 : ℝ) else 0))) := by
  calc
    (N * (if x1 = s1 then (1 : ℝ) else 0)) *
        ((N * (if x2 = s3 then (1 : ℝ) else 0)) *
          ((N * (if x3 = s1 then (1 : ℝ) else 0)) *
            (N * (if x4 = s3 then (1 : ℝ) else 0))))
        = N * N * N * N *
            (((if x1 = s1 then (1 : ℝ) else 0) * (if x3 = s1 then (1 : ℝ) else 0)) *
              ((if x2 = s3 then (1 : ℝ) else 0) *
                (if x4 = s3 then (1 : ℝ) else 0))) := by ring
    _ = N * N * N * N *
            (((if x1 = x3 then (1 : ℝ) else 0) * (if x1 = s1 then (1 : ℝ) else 0)) *
              ((if x2 = x4 then (1 : ℝ) else 0) *
                (if x2 = s3 then (1 : ℝ) else 0))) := by
        rw [ite_eq_pair_collapse x1 x3 s1, ite_eq_pair_collapse x2 x4 s3]
    _ = (if x1 = x3 then (1 : ℝ) else 0) * (if x2 = x4 then (1 : ℝ) else 0) *
          (N * N * N * N *
            ((if x1 = s1 then (1 : ℝ) else 0) *
              (if x2 = s3 then (1 : ℝ) else 0))) := by ring

/-- Pull a scalar out of a three-fold nested finite average. -/
theorem avg_threeBlock_mul_left {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (g : ℝ) (H : A → B → C → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C => g * H a b c))) =
      g * Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C => H a b c))) := by
  simp only [Probability.avg_mul_left]

/-- Pull a scalar out of a five-fold nested finite average. -/
theorem avg_fiveBlock_mul_left {A1 A2 A3 A4 A5 : Type*}
    [Fintype A1] [Fintype A2] [Fintype A3] [Fintype A4] [Fintype A5]
    (g : ℝ) (H : A1 → A2 → A3 → A4 → A5 → ℝ) :
    Probability.avg (fun a1 : A1 => Probability.avg (fun a2 : A2 => Probability.avg (fun a3 : A3 =>
      Probability.avg (fun a4 : A4 => Probability.avg (fun a5 : A5 => g * H a1 a2 a3 a4 a5))))) =
      g * Probability.avg (fun a1 : A1 => Probability.avg (fun a2 : A2 => Probability.avg (fun a3 : A3 =>
        Probability.avg (fun a4 : A4 => Probability.avg (fun a5 : A5 => H a1 a2 a3 a4 a5))))) := by
  simp only [Probability.avg_mul_left]

/-- A five-fold nested average of a product that splits as a joint
three-variable block times two independent single-variable factors splits
accordingly: the average of the three-variable block times the averages of
the two single-variable factors.  Pointwise ingredient for evaluating the
Lemma 7.2 frontier's five shared batch averages, where the outer-block pair
indicator depends on the first three batch variables jointly and the two
Delta-matching indicators each depend on exactly one of the remaining two. -/
theorem avg_avg_avg_avg_avg_split3_1_1 {A B C D E' : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E']
    (f : A → B → C → ℝ) (g : D → ℝ) (h : E' → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C =>
      Probability.avg (fun d : D => Probability.avg (fun e : E' =>
        f a b c * g d * h e))))) =
      Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C => f a b c))) *
        Probability.avg g * Probability.avg h := by
  classical
  have hde : ∀ v : ℝ,
      Probability.avg (fun d : D => Probability.avg (fun e : E' => v * g d * h e)) =
        v * (Probability.avg g * Probability.avg h) := by
    intro v
    have step1 : (fun d : D => Probability.avg (fun e : E' => v * g d * h e)) =
        (fun d : D => (v * g d) * Probability.avg h) := by
      funext d
      rw [show (fun e : E' => v * g d * h e) = (fun e : E' => (v * g d) * h e) from
        funext fun e => by ring]
      exact Probability.avg_mul_left (v * g d) h
    rw [step1]
    have step2 : (fun d : D => (v * g d) * Probability.avg h) =
        (fun d : D => (v * Probability.avg h) * g d) := funext fun d => by ring
    rw [step2, Probability.avg_mul_left]
    ring
  simp only [hde]
  have habc : Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C =>
      f a b c * (Probability.avg g * Probability.avg h)))) =
      Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C => f a b c))) *
        (Probability.avg g * Probability.avg h) := by
    have step : (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C =>
        f a b c * (Probability.avg g * Probability.avg h)))) =
        (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C =>
          (Probability.avg g * Probability.avg h) * f a b c))) := by
      funext a
      congr 1
      funext b
      congr 1
      funext c
      ring
    rw [step, avg_threeBlock_mul_left]
    ring
  rw [habc]
  ring

/-- Averaging an equality indicator over a jointly-bijective triple of
variables (via an equivalence onto the comparison type) gives the reciprocal
of the target's cardinality.  This is the JOINT (three-variable-together)
analogue of `avg_ite_eq_const`, obtained by flattening the triple average
into a single average over the domain of the equivalence and reindexing.

Note (see the discussion above
`avg_batches_fixedSemanticStaticRawSplitFiber_eq_avg_prefix_tails_kernels_raw`):
this is genuinely different from -- and true where -- the corresponding
claim for a *single* one of the three variables held fixed is FALSE: for
fixed `a`, the map `b ↦ e ((a, b), c)` (jointly in the other two) only hits
the fiber of `X` over `a`'s image, not all of `X`. -/
theorem avg_avg_avg_ite_eq_const_equiv {A B C X : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype X]
    [Nonempty A] [Nonempty B] [Nonempty C] [DecidableEq X]
    (e : ((A × B) × C) ≃ X) (x : X) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C =>
        if x = e ((a, b), c) then (1 : ℝ) else 0))) =
      1 / (Fintype.card X : ℝ) := by
  classical
  have flatten : Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C =>
      if x = e ((a, b), c) then (1 : ℝ) else 0))) =
      Probability.avg (fun p : (A × B) × C => if x = e p then (1 : ℝ) else 0) := by
    simp only [← Probability.avg_prod_eq_avg_avg]
    exact Probability.avg_equiv (Equiv.prodAssoc A B C).symm (fun p => if x = e p then (1 : ℝ) else 0)
  rw [flatten, Probability.avg_equiv e (fun y => if x = y then (1 : ℝ) else 0), avg_ite_eq_const x]

/-- Pointwise reassociation of the Lemma 7.2 frontier's eight card-normalized
component indicators (four per row) plus the two `GammaBar`-cardinality
factors and the four `simultaneousStaticIndex`-cardinality factors: the four
batch-independent factors (`I1b, I1d, I2b, I2c` -- the two rows' `Psi7b`
indicators and the two "other row's private Delta is zero" indicators) and
the two cardinality scalars collect into a single batch-independent scalar,
separated from the four factors (`I1a, I2a, I1c, I2d`) that actually depend
on the frontier's five shared batch variables. Pure commutative-ring
reassociation of opaque real factors -- `ring` does not need to know these
are `ite` expressions. -/
theorem frontier_eightFactor_reassoc
    (C I1a I1b I1c I1d G1 I2a I2b I2c I2d G2 : ℝ) :
    C * C * C * C *
        ((((I1a * I1b) * I1c) * I1d) * G1 * ((((I2a * I2b) * I2c) * I2d) * G2)) =
      (I1b * I1d * I2b * I2c * (C * C * C * C) * G1 * G2) *
        (I1a * I2a * I1c * I2d) := by
  ring

/-- Flatten a four-fold nested average into a single average over the
right-nested four-fold product, in ONE step.

This exists to be used instead of peeling `Probability.avg_prod_eq_avg_avg` three
times in a row.  Each separate peel forces the elaborator to re-derive the
`Fintype` instances for the intermediate products, and for the Lemma 7.2
live-tuple types `HVertex (termOneD1LiveIndex data) V` that instance search is
itself expensive enough to have to be routed through `Fintype.ofFinite` --
so stacking three peels inside nested `avg_comp_equiv` defeq checks is what
blows the heartbeat budget in
`avg_semanticConstrainedQuad_eq_avg_fullSharedPrefixPair_raw`.  Proving the
flatten once, here, at fixed generic types means the defeq check at the use
site unifies against a single precomputed instance chain. -/
theorem avg_avg_avg_avg_eq_avg_prod4 {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (f : A → B → C → D → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C =>
        Probability.avg (fun d : D => f a b c d)))) =
      Probability.avg (fun t : A × B × C × D => f t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  simp only [← Probability.avg_prod_eq_avg_avg]

/-- Flatten a five-fold nested average into a single average over the
right-nested five-fold product, in ONE step.  Same rationale as
`avg_avg_avg_avg_eq_avg_prod4`; this is the shape needed on the target side of
the Lemma 7.2 frontier, where the tuple is
`FullSharedPrefixPair e × Live × Live × Live × Live`. -/
theorem avg_avg_avg_avg_avg_eq_avg_prod5 {A B C D E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] [Nonempty E]
    (f : A → B → C → D → E → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C =>
        Probability.avg (fun d : D => Probability.avg (fun e : E => f a b c d e))))) =
      Probability.avg (fun t : A × B × C × D × E =>
        f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  simp only [← Probability.avg_prod_eq_avg_avg]

/-- `Probability.avg` is independent of which `Fintype` instance for its domain is
used, PROVED VIA `Subsingleton.elim` (a propositional bridge) rather than
relying on `Fintype` instances being *definitionally* equal.

This exists because two `Fintype α` instances for the same `α` that were
derived along genuinely different paths (e.g. one via ordinary `Pi.fintype`
automatic search, one via `Fintype.ofFinite`/`Finite.exists_...`, which is
`Classical.choice`-opaque) need NOT be syntactically/definitionally equal,
even though `Fintype` is a `Subsingleton` type (any two instances are
*propositionally* equal).  A `whnf`-based tactic (`rfl`, `congr`, `apply`
unification) trying to check such instances defeq can hang indefinitely
trying to reduce an opaque `Classical.choice` term -- confirmed in this
development to NOT be fixed by raising `maxHeartbeats` (tested up to 20x the
default with no progress, which is itself the diagnostic that this is a
genuine non-terminating unification, not mere slowness).  `subst`-ing the
`Subsingleton.elim` equality sidesteps the problem: it rewrites the instance
via the *proof term* structurally, without ever asking the kernel to reduce
or unify the two instance terms computationally. -/
theorem avg_eq_avg_of_fintype_irrel {α : Type*} {inst1 inst2 : Fintype α}
    {f g : α → ℝ} (hfg : ∀ a, f a = g a) :
    @Probability.avg α inst1 f = @Probability.avg α inst2 g := by
  have hinst : inst1 = inst2 := Subsingleton.elim _ _
  subst hinst
  exact Probability.avg_eq_of_const hfg

/-- Two independent TRIPLE-nested finite averages multiply into one six-fold
nested average of the pointwise product: the three-block analogue of
`avg_avg_mul_of_indep`.  Used in TR18-006 Lemma 7.2 phase C
(`postStep3RawFourPointAggregate_eq_roleCharacterNormalForm`) to re-nest the
K1/K3 row blocks -- each an independent triple `Probability.avg` over its own
`gammaBar`/live-pair variables -- into the single joint six-fold nested
average `roleCharacterNormalForm` uses, before applying the fixed-block
character identity pointwise. -/
theorem avg_avg_avg_mul_avg_avg_avg_of_indep
    {A B C D E F' : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F']
    (f : A → B → C → ℝ) (g : D → E → F' → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C => f a b c))) *
        Probability.avg (fun d : D =>
          Probability.avg (fun e : E => Probability.avg (fun f2 : F' => g d e f2))) =
      Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C =>
        Probability.avg (fun d : D => Probability.avg (fun e : E => Probability.avg (fun f2 : F' =>
          f a b c * g d e f2)))))) := by
  have hde : ∀ v : ℝ,
      Probability.avg (fun d : D => Probability.avg (fun e : E => Probability.avg (fun f2 : F' =>
        v * g d e f2))) =
        v *
          Probability.avg (fun d : D =>
            Probability.avg (fun e : E => Probability.avg (fun f2 : F' => g d e f2))) :=
    fun v => avg_threeBlock_mul_left v g
  simp only [hde]
  have habc :
      Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C =>
        f a b c *
          Probability.avg (fun d : D =>
            Probability.avg (fun e : E => Probability.avg (fun f2 : F' => g d e f2)))))) =
        Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C => f a b c))) *
          Probability.avg (fun d : D =>
            Probability.avg (fun e : E => Probability.avg (fun f2 : F' => g d e f2))) := by
    set G :=
      Probability.avg (fun d : D =>
        Probability.avg (fun e : E => Probability.avg (fun f2 : F' => g d e f2))) with hG
    have hcomm :
        (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C => f a b c * G))) =
          (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C => G * f a b c))) := by
      funext a
      congr 1
      funext b
      congr 1
      funext c
      ring
    rw [hcomm, avg_threeBlock_mul_left]
    ring
  rw [habc]

/-- A card-normalized indicator of a conjunction is the product of the two
card-normalized indicators of the conjuncts.  Cheap (one 4-way case split);
used to collapse a chain of `∧`-conditions into a product of `ite`s (or vice
versa) one conjunct at a time, which is far cheaper than a single combined
`by_cases`/`simp_all` case split over ALL conjuncts at once when there are
many of them (that combinatorial blow-up is what makes the naive approach
time out). -/
theorem ite_and_eq_mul_ite {P Q : Prop} [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℝ) else 0) =
      (if P then (1 : ℝ) else 0) * if Q then (1 : ℝ) else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

end Probability
