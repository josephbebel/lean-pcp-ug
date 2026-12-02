import UniqueGames.KMS.Outer.BaseProduct
import Games.General.Basic

/-!
# The one-coordinate point game of the KMS outer verifier

The Khot–Minzer–Safra (KMS) outer verifier asks the first prover about a tuple of `k` equations
and the second prover about the variables retained from them, both with the same list of `q`
advice points. This file defines the one-equation version `pointBaseGame` (one equation, one
restriction choice, one advice list) and compares the outer question law with the questions of its
`k`-fold parallel repetition, to which a parallel-repetition theorem for a fixed game applies.

On a fixed legitimate tuple, taken in its own order, the outer question law is exactly the
product of the one-equation question laws (`localPointPayloadDist_map_orderedQuestion_eq`).
The outer sample conditions `k` iid uniform equations on forming a legitimate tuple, so the
comparison with the repeated game loses the illegitimate mass and the conditioning denominator.

## Main results

* `unconditionedOrderedPointSampleDist_prob_orderedQuestion_le_baseGame`: without conditioning,
  the probability of any event on the questions is at most its probability in the repeated game
  plus the probability that the equations are not legitimate.
* `orderedPointSampleDist_prob_orderedQuestion_le_baseGame_div_legit`: the same bound divided by
  the probability of legitimacy, for the conditioned outer sample.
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

/-- Reindexing a dependent product distribution along a finite equivalence. -/
theorem pi_reindex_equiv_dependent
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {γ : α → Type*} [∀ i, Fintype (γ i)]
    (e : α ≃ β) (ν : ∀ i, Probability.FDist (γ i)) :
    (Probability.FDist.pi ν).map
        (fun xs : (∀ i, γ i) => fun j : β => xs (e.symm j)) =
      Probability.FDist.pi (fun j : β => ν (e.symm j)) := by
  classical
  apply Probability.FDist.ext
  intro ys
  let r : (∀ i, γ i) ≃ (∀ j, γ (e.symm j)) :=
    Equiv.piCongrLeft' γ e
  change ((Probability.FDist.pi ν).map r).p ys = _
  rw [Probability.FDist.map_equiv_apply]
  simp only [Probability.FDist.pi_apply]
  exact (Fintype.prod_equiv e.symm
    (fun j : β => (ν (e.symm j)).p (ys j))
    (fun i : α => (ν i).p (r.symm ys i))
    (by
      intro j
      dsimp [r]
      simp)).symm

/-- A coordinatewise pushforward of a dependent product distribution is the product of the
pushforwards. -/
theorem pi_map_dependent
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {α β : κ → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (ν : ∀ i, Probability.FDist (α i))
    (f : ∀ i, α i → β i) :
    (Probability.FDist.pi ν).map (fun xs i => f i (xs i)) =
      Probability.FDist.pi (fun i => (ν i).map (f i)) := by
  classical
  apply Probability.FDist.ext
  intro ys
  rw [Probability.FDist.map_apply]
  simp only [Probability.FDist.pi_apply, Probability.FDist.map_apply]
  unfold Probability.FDist.probNNReal
  change
    (∑ a : (∀ i, α i),
        if (fun i => f i (a i)) = ys then ∏ i, (ν i).p (a i) else 0) =
      ∏ i, ∑ b : α i, if f i b = ys i then (ν i).p b else 0
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl ?_
  intro xs _
  by_cases h : ∀ i, f i (xs i) = ys i
  · simp [h]
  · have hi : ∃ i, f i (xs i) ≠ ys i := not_forall.mp h
    obtain ⟨i, hi⟩ := hi
    have hfun : (fun i => f i (xs i)) ≠ ys := by
      intro hxy
      apply h
      intro j
      exact congrFun hxy j
    have hzero :
        (∏ i, if f i (xs i) = ys i then (ν i).p (xs i) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hfun, hzero]

/-- `n` iid samples from a mixture `ρ.bind κ` have the law of: `n` iid samples `es` from `ρ`,
then independent samples from `κ (es i)`. -/
theorem iid_bind_eq_bind_pi
    {E Q : Type*} [Fintype E] [Fintype Q]
    (ρ : Probability.FDist E)
    (κ : E → Probability.FDist Q) (n : ℕ) :
    Probability.FDist.iid (ρ.bind κ) n =
      (Probability.FDist.iid ρ n).bind
        (fun es : Fin n → E =>
          Probability.FDist.pi (fun i => κ (es i))) := by
  classical
  apply Probability.FDist.ext
  intro qs
  rw [Probability.FDist.iid_apply_pointwise (ρ.bind κ)]
  simp only [Probability.FDist.bind_apply]
  simp only [Probability.FDist.pi_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro es _
  rw [Probability.FDist.iid_apply_pointwise ρ es]
  rw [Finset.prod_mul_distrib]

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The map `i ↦ es i` from `Fin k` into the image of `es`. -/
def orderedImageLift
    {k : ℕ} (es : Fin k → E) (i : Fin k) :
    (Finset.univ.image es : Set E) :=
  ⟨es i, by
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- For a legitimate tuple `es` (whose image has `k` elements), the enumeration of its image in
the tuple's own order: the inverse of the bijection `orderedImageLift es`. -/
def orderedImageEnum
    {inst : ThreeLin ι E} {k : ℕ} (es : Fin k → E)
    (hU : Finset.univ.image es ∈ legitTuples inst k) :
    (Finset.univ.image es : Set E) ≃ Fin k := by
  let lift : Fin k → (Finset.univ.image es : Set E) := orderedImageLift es
  have hcard : (Finset.univ.image es).card = k :=
    card_of_mem_legitTuples hU
  have hcard' : (Finset.univ.image es).card =
      (Finset.univ : Finset (Fin k)).card := by
    simpa using hcard
  have hinj : Function.Injective lift := by
    intro i j hij
    have hvalue : es i = es j := congrArg Subtype.val hij
    have himage :=
      (Finset.card_image_iff (s := (Finset.univ : Finset (Fin k)))
        (f := es)).mp hcard'
    exact himage (Finset.mem_univ i) (Finset.mem_univ j) hvalue
  have hsurj : Function.Surjective lift := by
    intro x
    have hx : x.1 ∈ Finset.univ.image es := x.2
    rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  exact (Equiv.ofBijective lift ⟨hinj, hsurj⟩).symm

open Boolean
omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
@[simp] theorem orderedImageEnum_symm_apply
    {inst : ThreeLin ι E} {k : ℕ} (es : Fin k → E)
    (hU : Finset.univ.image es ∈ legitTuples inst k) (i : Fin k) :
    (orderedImageEnum es hU).symm i = orderedImageLift es i := by
  change orderedImageLift es i = orderedImageLift es i
  rfl

/-- The product payload indexed by an enumeration of a fixed equation carrier. -/
abbrev EnumPointPayload
    (inst : ThreeLin ι E) (q k : ℕ) (U : Finset E)
    (enum : (U : Set E) ≃ Fin k) :=
  ∀ i : Fin k, SinglePointPayload inst q (enum.symm i).1

/-- The enumerated coordinate product and the dependent local payload are equivalent. -/
def enumPayloadEquiv
    {inst : ThreeLin ι E} {q k : ℕ} {U : Finset E}
    (enum : (U : Set E) ≃ Fin k) :
    EnumPointPayload inst q k U enum ≃ LocalPointPayload inst q U where
  toFun :=
    (Equiv.piCongrLeft'
      (fun e : (U : Set E) => SinglePointPayload inst q e.1) enum).symm
      |>.trans (coordinatePayloadEquiv (inst := inst) (q := q) (U := U))
  invFun :=
    (coordinatePayloadEquiv (inst := inst) (q := q) (U := U)).symm.trans
      (Equiv.piCongrLeft'
        (fun e : (U : Set E) => SinglePointPayload inst q e.1) enum)
  left_inv := by
    intro z
    simp
  right_inv := by
    intro z
    simp

/-- The product law of the one-equation payload laws `singlePointPayloadDist`, in enumeration
order. -/
def enumPayloadDist
    (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ) (U : Finset E)
    (enum : (U : Set E) ≃ Fin k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Probability.FDist (EnumPointPayload inst q k U enum) :=
  Probability.FDist.pi (fun i : Fin k =>
    singlePointPayloadDist inst β q (enum.symm i).1 hβ0 hβ1)

/-- The first prover's question in the one-equation game: an equation and the list of `q` advice
points. -/
abbrev PointBaseLeftQuestion (ι E : Type*) (q : ℕ) := E × Advice ι q

/-- The second prover's question in the one-equation game: a set of retained variables and the
list of `q` advice points. -/
abbrev PointBaseRightQuestion (ι : Type*) (q : ℕ) := Finset ι × Advice ι q

/-- The two questions produced by one equation `e` and one payload `z`: `(e, advice)` for the first
prover and `(retained variables, advice)` for the second, with the same lifted advice. -/
def pointBaseQuestion
    {inst : ThreeLin ι E} (q : ℕ) (e : E) (z : SinglePointPayload inst q e) :
    PointBaseLeftQuestion ι E q × PointBaseRightQuestion ι q :=
  ((e, liftAdvice z.2),
    (keptVars inst (singleRestriction e z.1) e, liftAdvice z.2))

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The one-equation question distribution: a uniform equation, its restriction choice and
advice list drawn from `singlePointPayloadDist`, mapped to the two provers' questions. -/
def pointBaseQuestionDist
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Probability.FDist
      (PointBaseLeftQuestion ι E q × PointBaseRightQuestion ι q) :=
  (Probability.FDist.uniform E).bind (fun e =>
      (singlePointPayloadDist inst β q e hβ0 hβ1).map
      (pointBaseQuestion (inst := inst) q e))

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- `k` iid copies of the one-equation question law: `k` iid uniform equations, then independent
one-equation payload laws. -/
theorem iid_pointBaseQuestionDist_eq_bind_pi
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Probability.FDist.iid
        (pointBaseQuestionDist inst β q hβ0 hβ1) k =
      (Probability.FDist.iid (Probability.FDist.uniform E) k).bind
        (fun es : Fin k → E =>
          Probability.FDist.pi (fun i =>
            (singlePointPayloadDist inst β q (es i) hβ0 hβ1).map
              (pointBaseQuestion (inst := inst) q (es i)))) := by
  unfold pointBaseQuestionDist
  exact iid_bind_eq_bind_pi (Probability.FDist.uniform E)
    (fun e =>
      (singlePointPayloadDist inst β q e hβ0 hβ1).map
        (pointBaseQuestion (inst := inst) q e)) k

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The one-equation equation-versus-variable game with shared advice points: it accepts answers
`a, b ∈ Space ι` when they agree on the second prover's retained variables and `a` satisfies the
equation. -/
def pointBaseGame
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Games.Game
      (PointBaseLeftQuestion ι E q) (PointBaseRightQuestion ι q)
      (Space ι) (Space ι) :=
  { q := pointBaseQuestionDist inst β q hβ0 hβ1
    accept := fun x y a b =>
      (∀ i ∈ y.1, a i = b i) ∧ inst.Satisfies a x.1 }

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The question law of the `k`-fold parallel repetition of `pointBaseGame`: `k` iid uniform
equations, independent one-equation payloads, split into the two provers' question tuples. -/
theorem pointBaseGame_parallelRepeat_q_eq_bind_pi
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).q =
      ((Probability.FDist.iid (Probability.FDist.uniform E) k).bind
        (fun es : Fin k → E =>
          Probability.FDist.pi (fun i =>
            (singlePointPayloadDist inst β q (es i) hβ0 hβ1).map
              (pointBaseQuestion (inst := inst) q (es i))))).map
        (fun qs => ((fun i => (qs i).1), (fun i => (qs i).2))) := by
  change
    (Probability.FDist.iid
        (pointBaseQuestionDist inst β q hβ0 hβ1) k).map
        (fun qs => ((fun i => (qs i).1), (fun i => (qs i).2))) = _
  rw [iid_pointBaseQuestionDist_eq_bind_pi inst β q k hβ0 hβ1]

omit [Module.Finite F2 (Space ι)] in
@[simp] theorem pointBaseGame_accept_on_payload
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (e : E)
    (z : SinglePointPayload inst q e) (a b : Space ι) :
    (pointBaseGame inst β q hβ0 hβ1).accept
        (pointBaseQuestion (inst := inst) q e z).1
        (pointBaseQuestion (inst := inst) q e z).2 a b ↔
      pointsAccepts inst {e} (keptVars inst (singleRestriction e z.1) e) a b := by
  simp [pointBaseGame, pointBaseQuestion, pointsAccepts]

/-- Questions of the `k`-fold repeated one-equation game: a `k`-tuple of first-prover questions
and a `k`-tuple of second-prover questions. -/
abbrev EnumPointBaseQuestion
    (ι E : Type*) (q k : ℕ) :=
  (Fin k → PointBaseLeftQuestion ι E q) × (Fin k → PointBaseRightQuestion ι q)

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- Splits the coordinatewise questions of an enumerated payload into the two provers' question
tuples. -/
def enumPointBaseQuestion
    {inst : ThreeLin ι E} {q k : ℕ} {U : Finset E}
    (enum : (U : Set E) ≃ Fin k)
    (z : EnumPointPayload inst q k U enum) :
    EnumPointBaseQuestion ι E q k :=
  ((fun i => (pointBaseQuestion (inst := inst) q (enum.symm i).1 (z i)).1),
    (fun i => (pointBaseQuestion (inst := inst) q (enum.symm i).1 (z i)).2))

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The question law obtained from a fixed enumeration of an equation set `U`: the product of the
one-equation question laws in enumeration order, split into the two provers' tuples. -/
def enumPointBaseQuestionDist
    (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ) (U : Finset E)
    (enum : (U : Set E) ≃ Fin k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Probability.FDist (EnumPointBaseQuestion ι E q k) :=
  (Probability.FDist.pi (fun i : Fin k =>
      (singlePointPayloadDist inst β q (enum.symm i).1 hβ0 hβ1).map
        (pointBaseQuestion (inst := inst) q (enum.symm i).1))).map
    (fun qs =>
      ((fun i => (qs i).1), (fun i => (qs i).2)))

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- Mapping `enumPayloadDist` to questions gives `enumPointBaseQuestionDist`. -/
theorem enumPayloadDist_map_question_eq
    (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ) (U : Finset E)
    (enum : (U : Set E) ≃ Fin k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (enumPayloadDist inst β q k U enum hβ0 hβ1).map
        (enumPointBaseQuestion (inst := inst) enum) =
      enumPointBaseQuestionDist inst β q k U enum hβ0 hβ1 := by
  let ν : ∀ i : Fin k, Probability.FDist
      (SinglePointPayload inst q (enum.symm i).1) := fun i =>
    singlePointPayloadDist inst β q (enum.symm i).1 hβ0 hβ1
  let f : ∀ i : Fin k,
      SinglePointPayload inst q (enum.symm i).1 →
        PointBaseLeftQuestion ι E q × PointBaseRightQuestion ι q := fun i =>
    pointBaseQuestion (inst := inst) q (enum.symm i).1
  let split :
      (∀ i : Fin k,
          PointBaseLeftQuestion ι E q × PointBaseRightQuestion ι q) →
        EnumPointBaseQuestion ι E q k := fun qs =>
    ((fun i => (qs i).1), (fun i => (qs i).2))
  have hpi :
      (Probability.FDist.pi ν).map (fun z i => f i (z i)) =
        Probability.FDist.pi (fun i => (ν i).map (f i)) := by
    exact pi_map_dependent ν f
  change
    (enumPayloadDist inst β q k U enum hβ0 hβ1).map
        (split ∘ (fun z i => f i (z i))) =
      (Probability.FDist.pi (fun i => (ν i).map (f i))).map split
  rw [show enumPayloadDist inst β q k U enum hβ0 hβ1 =
      Probability.FDist.pi ν by rfl]
  rw [← hpi, Probability.FDist.map_map]
  congr 1

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- For a fixed equation set `U` with an enumeration, the payload law `localPointPayloadDist` is
the pushforward of the enumerated product `enumPayloadDist` of one-equation payload laws. -/
theorem localPointPayloadDist_eq_enumPayload_map
    (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ) (U : Finset E)
    (enum : (U : Set E) ≃ Fin k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    localPointPayloadDist inst β q U hβ0 hβ1 =
      (enumPayloadDist inst β q k U enum hβ0 hβ1).map
        (enumPayloadEquiv (inst := inst) (q := q) (U := U) enum) := by
  rw [localPointPayloadDist_eq_coordinateProduct_map inst β q U hβ0 hβ1]
  let ν : ∀ e : (U : Set E),
      Probability.FDist (SinglePointPayload inst q e.1) := fun e =>
    singlePointPayloadDist inst β q e.1 hβ0 hβ1
  let r : (∀ e : (U : Set E), SinglePointPayload inst q e.1) ≃
      EnumPointPayload inst q k U enum :=
    Equiv.piCongrLeft'
      (fun e : (U : Set E) => SinglePointPayload inst q e.1) enum
  have hpi :
      (Probability.FDist.pi ν).map r.toFun =
        Probability.FDist.pi (fun i : Fin k => ν (enum.symm i)) :=
    pi_reindex_equiv_dependent enum ν
  rw [show enumPayloadDist inst β q k U enum hβ0 hβ1 =
      Probability.FDist.pi (fun i : Fin k => ν (enum.symm i)) by
        rfl]
  rw [← hpi, Probability.FDist.map_map]
  congr 1
  funext xs
  symm
  change
    ((Equiv.piCongrLeft'
      (fun e : (U : Set E) => SinglePointPayload inst q e.1) enum).symm.trans
        (coordinatePayloadEquiv (inst := inst) (q := q) (U := U)))
        (r xs) = coordinatePayloadEquiv (inst := inst) (q := q) (U := U) xs
  simp [r]

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- View a dependent local payload in the coordinate order of a fixed enumeration. -/
def localPointQuestion
    {inst : ThreeLin ι E} {q k : ℕ} {U : Finset E}
    (enum : (U : Set E) ≃ Fin k)
    (z : LocalPointPayload inst q U) :
    EnumPointBaseQuestion ι E q k :=
  enumPointBaseQuestion enum
    ((enumPayloadEquiv (inst := inst) (q := q) (U := U) enum).symm z)

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The repeated-game questions of an outer sample: on a legitimate tuple, its payload read in the
tuple's own order; off the legitimate event, an arbitrary fixed value. -/
def orderedPointQuestion
    [Nonempty E] {inst : ThreeLin ι E} {q k : ℕ}
    (z : OrderedPointSample inst q k) :
    EnumPointBaseQuestion ι E q k :=
  if hU : Finset.univ.image z.1 ∈ legitTuples inst k then
    localPointQuestion (inst := inst) (orderedImageEnum z.1 hU) z.2
  else
    Classical.choice (inferInstance : Nonempty (EnumPointBaseQuestion ι E q k))

open Boolean
omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
@[simp] theorem orderedPointQuestion_on_legit
    [Nonempty E] {inst : ThreeLin ι E} {q k : ℕ}
    (es : Fin k → E) (z : LocalPointPayload inst q (Finset.univ.image es))
    (hU : Finset.univ.image es ∈ legitTuples inst k) :
    orderedPointQuestion (inst := inst) (⟨es, z⟩ : OrderedPointSample inst q k) =
      localPointQuestion (inst := inst) (orderedImageEnum es hU) z := by
  simp [orderedPointQuestion, hU]

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- For a fixed equation set with an enumeration, the payload law mapped to questions is
`enumPointBaseQuestionDist`. -/
theorem localPointPayloadDist_map_question_eq
    (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ) (U : Finset E)
    (enum : (U : Set E) ≃ Fin k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (localPointPayloadDist inst β q U hβ0 hβ1).map
        (localPointQuestion (inst := inst) enum) =
      enumPointBaseQuestionDist inst β q k U enum hβ0 hβ1 := by
  rw [localPointPayloadDist_eq_enumPayload_map inst β q k U enum hβ0 hβ1]
  rw [Probability.FDist.map_map]
  have hcomp :
      (fun z => localPointQuestion (inst := inst) enum
        ((enumPayloadEquiv (inst := inst) (q := q) (U := U) enum) z)) =
        enumPointBaseQuestion (inst := inst) enum := by
    funext z
    simp [localPointQuestion]
  rw [hcomp]
  exact enumPayloadDist_map_question_eq inst β q k U enum hβ0 hβ1

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- On a legitimate tuple `es`, the payload law on its image, read in the tuple's order, is the
product of the one-equation question laws of `es i`. -/
theorem localPointPayloadDist_map_orderedQuestion_eq
    (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ) (es : Fin k → E)
    (hU : Finset.univ.image es ∈ legitTuples inst k)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).map
        (localPointQuestion (inst := inst) (orderedImageEnum es hU)) =
      (Probability.FDist.pi (fun i : Fin k =>
        (singlePointPayloadDist inst β q (es i) hβ0 hβ1).map
          (pointBaseQuestion (inst := inst) q (es i)))).map
        (fun qs => ((fun i => (qs i).1), (fun i => (qs i).2))) := by
  rw [localPointPayloadDist_map_question_eq inst β q k
    (Finset.univ.image es) (orderedImageEnum es hU) hβ0 hβ1]
  unfold enumPointBaseQuestionDist
  have hcoord :
      (fun i : Fin k =>
        (singlePointPayloadDist inst β q
          ((orderedImageEnum es hU).symm i).1 hβ0 hβ1).map
          (pointBaseQuestion (inst := inst) q
            ((orderedImageEnum es hU).symm i).1)) =
        (fun i : Fin k =>
          (singlePointPayloadDist inst β q (es i) hβ0 hβ1).map
            (pointBaseQuestion (inst := inst) q (es i))) := by
    funext i
    rw [orderedImageEnum_symm_apply es hU i]
    rfl
  rw [hcoord]

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- For every event `P` on the repeated-game questions, its probability under the unconditioned
outer sample is at most its probability in the `k`-fold parallel repetition of `pointBaseGame`
plus the probability that `k` iid uniform equations do not form a legitimate tuple. -/
theorem unconditionedOrderedPointSampleDist_prob_orderedQuestion_le_baseGame
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (P : EnumPointBaseQuestion ι E q k → Prop) [DecidablePred P] :
    (unconditionedOrderedPointSampleDist inst β q k hβ0 hβ1).prob
        (fun z => P (orderedPointQuestion z)) ≤
      ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).q.prob P +
        (1 - (Probability.FDist.iid
          (Probability.FDist.uniform E) k).prob
            (fun es => Finset.univ.image es ∈ legitTuples inst k)) := by
  let μ : Probability.FDist (Fin k → E) :=
    Probability.FDist.iid (Probability.FDist.uniform E) k
  let split :
      (Fin k →
          (PointBaseLeftQuestion ι E q × PointBaseRightQuestion ι q)) →
        EnumPointBaseQuestion ι E q k := fun qs =>
    ((fun i => (qs i).1), (fun i => (qs i).2))
  let κ : (Fin k → E) →
      Probability.FDist
        (Fin k →
          (PointBaseLeftQuestion ι E q × PointBaseRightQuestion ι q)) := fun es =>
    Probability.FDist.pi (fun i =>
      (singlePointPayloadDist inst β q (es i) hβ0 hβ1).map
        (pointBaseQuestion (inst := inst) q (es i)))
  let κouter : (Fin k → E) →
      Probability.FDist (OrderedPointSample inst q k) := fun es =>
    (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).map
      (fun z => (⟨es, z⟩ : OrderedPointSample inst q k))
  let L : (Fin k → E) → Prop := fun es =>
    Finset.univ.image es ∈ legitTuples inst k
  have hunconditioned :
      unconditionedOrderedPointSampleDist inst β q k hβ0 hβ1 = μ.bind κouter := by
    rfl
  have hbaseq :
      ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).q =
        (μ.bind κ).map split := by
    simpa [μ, κ, split] using
      (pointBaseGame_parallelRepeat_q_eq_bind_pi inst β q k hβ0 hβ1)
  have houter :
      (unconditionedOrderedPointSampleDist inst β q k hβ0 hβ1).prob
          (fun z => P (orderedPointQuestion z)) =
        ∑ es : Fin k → E, (μ.p es : ℝ) *
          (κouter es).prob (fun z => P (orderedPointQuestion z)) := by
    rw [hunconditioned, Probability.FDist.prob_bind]
  have hbase :
      ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).q.prob P =
        ∑ es : Fin k → E, (μ.p es : ℝ) *
          (κ es).prob (fun qs => P (split qs)) := by
    rw [hbaseq, Probability.FDist.prob_map_preimage,
      Probability.FDist.prob_bind]
  have houter_coord (es : Fin k → E) :
      (κouter es).prob (fun z => P (orderedPointQuestion z)) =
        (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).prob
          (fun z => P
            (orderedPointQuestion (⟨es, z⟩ : OrderedPointSample inst q k))) := by
    dsimp [κouter]
    rw [Probability.FDist.prob_map_preimage]
  have hlegit_coord (es : Fin k → E) (hes : L es) :
      (κouter es).prob (fun z => P (orderedPointQuestion z)) =
        (κ es).prob (fun qs => P (split qs)) := by
    rw [houter_coord es]
    have hmap := localPointPayloadDist_map_orderedQuestion_eq
      inst β q k es hes hβ0 hβ1
    calc
      (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).prob
          (fun z => P
            (orderedPointQuestion (⟨es, z⟩ : OrderedPointSample inst q k))) =
          (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).prob
            (fun z => P
              (localPointQuestion (inst := inst) (orderedImageEnum es hes) z)) := by
        apply Probability.FDist.prob_congr
        intro z
        rw [orderedPointQuestion_on_legit es z hes]
      _ = ((localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).map
            (localPointQuestion (inst := inst) (orderedImageEnum es hes))).prob P := by
        rw [Probability.FDist.prob_map_preimage]
      _ = (κ es).prob (fun qs => P (split qs)) := by
        rw [hmap, Probability.FDist.prob_map_preimage]
  have hsum :
      (∑ es : Fin k → E, (μ.p es : ℝ) *
          (κouter es).prob (fun z => P (orderedPointQuestion z))) ≤
        (∑ es : Fin k → E, (μ.p es : ℝ) *
          (κ es).prob (fun qs => P (split qs))) +
          ∑ es : Fin k → E, if L es then 0 else (μ.p es : ℝ) := by
    calc
      (∑ es : Fin k → E, (μ.p es : ℝ) *
          (κouter es).prob (fun z => P (orderedPointQuestion z))) ≤
          ∑ es : Fin k → E,
            ((μ.p es : ℝ) * (κ es).prob (fun qs => P (split qs)) +
              if L es then 0 else (μ.p es : ℝ)) := by
        apply Finset.sum_le_sum
        intro es _
        by_cases hes : L es
        · rw [ite_eq_left hes, add_zero, hlegit_coord es hes]
        · rw [ite_eq_right hes]
          have houter_le :=
            (κouter es).prob_le_one (fun z => P (orderedPointQuestion z))
          have hbase_nonneg :=
            (κ es).prob_nonneg (fun qs => P (split qs))
          have hμ_nonneg : 0 ≤ (μ.p es : ℝ) := NNReal.coe_nonneg _
          have hmul :
              (μ.p es : ℝ) * (κouter es).prob
                  (fun z => P (orderedPointQuestion z)) ≤ (μ.p es : ℝ) := by
            simpa using mul_le_mul_of_nonneg_left houter_le hμ_nonneg
          have hbase_term :
              0 ≤ (μ.p es : ℝ) * (κ es).prob (fun qs => P (split qs)) :=
            mul_nonneg hμ_nonneg hbase_nonneg
          linarith
      _ = (∑ es : Fin k → E, (μ.p es : ℝ) *
          (κ es).prob (fun qs => P (split qs))) +
          ∑ es : Fin k → E, if L es then 0 else (μ.p es : ℝ) := by
        rw [Finset.sum_add_distrib]
  have hillegit :
      (∑ es : Fin k → E, if L es then 0 else (μ.p es : ℝ)) =
        1 - μ.prob L := by
    rw [← Probability.FDist.prob_not_eq_one_sub_prob μ L]
    unfold Probability.FDist.prob Probability.FDist.probNNReal
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro es _
    by_cases hes : L es <;> simp [hes]
  calc
    (unconditionedOrderedPointSampleDist inst β q k hβ0 hβ1).prob
          (fun z => P (orderedPointQuestion z)) =
        ∑ es : Fin k → E, (μ.p es : ℝ) *
          (κouter es).prob (fun z => P (orderedPointQuestion z)) := houter
    _ ≤ (∑ es : Fin k → E, (μ.p es : ℝ) *
          (κ es).prob (fun qs => P (split qs))) +
          ∑ es : Fin k → E, if L es then 0 else (μ.p es : ℝ) := hsum
    _ = ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).q.prob P +
          (1 - μ.prob L) := by
      rw [← hbase, hillegit]
    _ = ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).q.prob P +
          (1 - (Probability.FDist.iid
            (Probability.FDist.uniform E) k).prob
              (fun es => Finset.univ.image es ∈ legitTuples inst k)) := by
      rfl

omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- For the outer sample conditioned on legitimacy: the probability of an event `P` on the
questions is at most (its probability in the repeated game plus the illegitimate mass), divided
by the probability that `k` iid uniform equations form a legitimate tuple. -/
theorem orderedPointSampleDist_prob_orderedQuestion_le_baseGame_div_legit
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty)
    (P : EnumPointBaseQuestion ι E q k → Prop) [DecidablePred P] :
    (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob
        (fun z => P (orderedPointQuestion z)) ≤
      ((((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).q.prob P) +
        (1 - (Probability.FDist.iid
          (Probability.FDist.uniform E) k).prob
            (fun es => Finset.univ.image es ∈ legitTuples inst k))) /
        (Probability.FDist.iid (Probability.FDist.uniform E) k).prob
          (fun es => Finset.univ.image es ∈ legitTuples inst k) := by
  let μ : Probability.FDist (Fin k → E) :=
    Probability.FDist.iid (Probability.FDist.uniform E) k
  let L : (Fin k → E) → Prop := fun es =>
    Finset.univ.image es ∈ legitTuples inst k
  have hLnn : μ.probNNReal L ≠ 0 := by
    simpa [μ, L] using
      (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
        (inst := inst) (k := k) hlegit)
  have hLpos : 0 < μ.prob L := by
    unfold Probability.FDist.prob
    exact_mod_cast (pos_iff_ne_zero.mpr hLnn)
  have hcond := orderedPointSampleDist_prob_le_unconditioned_div_legit
    inst β q k hβ0 hβ1 hlegit (fun z => P (orderedPointQuestion z))
  have houter := unconditionedOrderedPointSampleDist_prob_orderedQuestion_le_baseGame
    inst β q k hβ0 hβ1 P
  calc
    (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob
          (fun z => P (orderedPointQuestion z)) ≤
        (unconditionedOrderedPointSampleDist inst β q k hβ0 hβ1).prob
            (fun z => P (orderedPointQuestion z)) /
          (Probability.FDist.iid
            (Probability.FDist.uniform E) k).prob
            (fun es => Finset.univ.image es ∈ legitTuples inst k) := hcond
    _ ≤ ((((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).q.prob P) +
        (1 - μ.prob L)) / μ.prob L := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hLpos)
      simpa [μ, L] using houter
    _ = ((((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).q.prob P) +
        (1 - (Probability.FDist.iid
          (Probability.FDist.uniform E) k).prob
            (fun es => Finset.univ.image es ∈ legitTuples inst k))) /
        (Probability.FDist.iid (Probability.FDist.uniform E) k).prob
          (fun es => Finset.univ.image es ∈ legitTuples inst k) := by
      rfl

end OuterPoints
end UniqueGames.KMS
