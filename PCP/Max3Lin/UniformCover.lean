import PCP.Max3Lin.Bit
import Probability.FDist.Prod

/-!
# Uniform covers of weighted MAX-3LIN instances

A weighted finite MAX-3LIN instance can be made uniform by duplicating constraints when its
constraint distribution is the pushforward of the uniform distribution on a finite cover.  This
file proves that the uniform instance on the cover has the same Boolean satisfaction probability
as the original for every assignment, hence the same Boolean optimum, and builds such a cover
from natural-number constraint multiplicities (`UniformConstraintCover.ofMultiplicity`).
-/

namespace PCP

open scoped BigOperators

noncomputable section

/--
The distribution on a finite type obtained by normalizing natural multiplicities `m`: an element
`a` has mass `m a / ∑ b, m b`.
-/
def multiplicityDist {α : Type*} [Fintype α] (m : α → ℕ) (hpos : ∃ a, 0 < m a) :
    Probability.FDist α := by
  classical
  refine
    { p := fun a => (m a : NNReal) / (∑ b, (m b : NNReal))
      mass_one := ?_ }
  have hden_pos : 0 < ∑ b, (m b : NNReal) := by
    rcases hpos with ⟨a, ha⟩
    exact lt_of_lt_of_le (by exact_mod_cast ha)
      (Finset.single_le_sum (fun b _ => zero_le (a := (m b : NNReal))) (Finset.mem_univ a))
  have hden_ne : (∑ b, (m b : NNReal)) ≠ 0 := ne_of_gt hden_pos
  rw [← Finset.sum_div]
  exact div_self hden_ne

@[simp]
theorem multiplicityDist_apply {α : Type*} [Fintype α]
    (m : α → ℕ) (hpos : ∃ a, 0 < m a) (a : α) :
    (multiplicityDist m hpos).p a = (m a : NNReal) / (∑ b, (m b : NNReal)) := by
  rfl

/-- The uniform distribution is the multiplicity distribution with one copy of each point. -/
theorem multiplicityDist_one_eq_uniform (α : Type*) [Fintype α] [Nonempty α] :
    multiplicityDist (fun _ : α => 1)
        (by
          rcases ‹Nonempty α› with ⟨a⟩
          exact ⟨a, by simp⟩) =
      Probability.FDist.uniform α := by
  classical
  ext a
  simp [multiplicityDist, Probability.FDist.uniform, Finset.sum_const, nsmul_eq_mul]

/-- Multiplicities pushed forward along a map. -/
def pushMultiplicity {α β : Type*} [Fintype α] [DecidableEq β]
    (m : α → ℕ) (f : α → β) (b : β) : ℕ :=
  ∑ a : α, if f a = b then m a else 0

/-- Positive source multiplicity gives positive pushed-forward multiplicity. -/
theorem pushMultiplicity_pos {α β : Type*} [Fintype α] [DecidableEq β]
    (m : α → ℕ) (hpos : ∃ a, 0 < m a) (f : α → β) :
    ∃ b, 0 < pushMultiplicity m f b := by
  classical
  rcases hpos with ⟨a, ha⟩
  refine ⟨f a, ?_⟩
  unfold pushMultiplicity
  have hle : m a ≤ ∑ a' : α, if f a' = f a then m a' else 0 := by
    simpa using
      (Finset.single_le_sum
        (fun a' _ => Nat.zero_le (if f a' = f a then m a' else 0))
        (Finset.mem_univ a))
  exact lt_of_lt_of_le ha hle

/-- Total pushed-forward multiplicity is the original total multiplicity. -/
theorem sum_pushMultiplicity_nat {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (m : α → ℕ) (f : α → β) :
    ∑ b : β, pushMultiplicity m f b = ∑ a : α, m a := by
  classical
  unfold pushMultiplicity
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _hb hb
    have hne : f a ≠ b := fun h => hb h.symm
    simp [hne]
  · intro hmem
    simp at hmem

/-- `NNReal` version of `sum_pushMultiplicity_nat`. -/
theorem sum_pushMultiplicity {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (m : α → ℕ) (f : α → β) :
    ∑ b : β, (pushMultiplicity m f b : NNReal) = ∑ a : α, (m a : NNReal) := by
  exact_mod_cast sum_pushMultiplicity_nat (m := m) (f := f)

/-- Multiplicity distributions commute with pushforward. -/
theorem multiplicityDist_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (m : α → ℕ) (hpos : ∃ a, 0 < m a) (f : α → β) :
    (multiplicityDist m hpos).map f =
      multiplicityDist (pushMultiplicity m f) (pushMultiplicity_pos m hpos f) := by
  classical
  apply Probability.FDist.ext
  intro b
  rw [Probability.FDist.map_apply, multiplicityDist_apply]
  unfold Probability.FDist.probNNReal
  rw [sum_pushMultiplicity (m := m) (f := f)]
  unfold pushMultiplicity
  simp [multiplicityDist]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases h : f a = b <;> simp [h]

/-- Product multiplicities for independent product distributions. -/
def prodMultiplicity {α β : Type*} (m : α → ℕ) (n : β → ℕ) (z : α × β) : ℕ :=
  m z.1 * n z.2

/-- Positive multiplicities on both factors give positive product multiplicity. -/
theorem prodMultiplicity_pos {α β : Type*}
    (m : α → ℕ) (n : β → ℕ) (hm : ∃ a, 0 < m a) (hn : ∃ b, 0 < n b) :
    ∃ z, 0 < prodMultiplicity m n z := by
  rcases hm with ⟨a, ha⟩
  rcases hn with ⟨b, hb⟩
  exact ⟨(a, b), Nat.mul_pos ha hb⟩

/-- Total product multiplicity factors as the product of total multiplicities. -/
theorem sum_prodMultiplicity {α β : Type*} [Fintype α] [Fintype β]
    (m : α → ℕ) (n : β → ℕ) :
    ∑ z : α × β, (prodMultiplicity m n z : NNReal) =
      (∑ a : α, (m a : NNReal)) * (∑ b : β, (n b : NNReal)) := by
  classical
  unfold prodMultiplicity
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _hb
  simp [Nat.cast_mul]

/-- Multiplicity distributions commute with independent products. -/
theorem multiplicityDist_prod {α β : Type*} [Fintype α] [Fintype β]
    (m : α → ℕ) (n : β → ℕ) (hm : ∃ a, 0 < m a) (hn : ∃ b, 0 < n b) :
    (multiplicityDist m hm).prod (multiplicityDist n hn) =
      multiplicityDist (prodMultiplicity m n) (prodMultiplicity_pos m n hm hn) := by
  classical
  apply Probability.FDist.ext
  intro z
  rw [Probability.FDist.prod_apply]
  rw [multiplicityDist_apply (m := m) (hpos := hm) z.1]
  rw [multiplicityDist_apply (m := n) (hpos := hn) z.2]
  rw [multiplicityDist_apply (m := prodMultiplicity m n)
    (hpos := prodMultiplicity_pos m n hm hn) z]
  rw [sum_prodMultiplicity]
  simp [prodMultiplicity, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- Positive total multiplicity gives a nonempty type of copied elements. -/
theorem sigmaFinNonemptyOfMultiplicityPos {α : Type*} (m : α → ℕ) (hpos : ∃ a, 0 < m a) :
    Nonempty (Sigma fun a : α => Fin (m a)) := by
  rcases hpos with ⟨a, ha⟩
  exact ⟨⟨a, ⟨0, ha⟩⟩⟩

/-- The subtype of copied elements satisfying `P` is equivalent to copying the subtype. -/
def sigmaFinSubtypeEquiv {α : Type*} (m : α → ℕ) (P : α → Prop) :
    {s : (Sigma fun a : α => Fin (m a)) // P s.1} ≃
      Sigma fun a : {a // P a} => Fin (m a.1) where
  toFun s := ⟨⟨s.1.1, s.2⟩, s.1.2⟩
  invFun s := ⟨⟨s.1.1, s.2⟩, s.1.2⟩
  left_inv s := by
    cases s with
    | mk val prop =>
        cases val
        rfl
  right_inv s := by
    cases s with
    | mk val fin =>
        cases val
        rfl

/-- Count copied elements whose base point satisfies a predicate. -/
theorem card_sigmaFin_filter_fst {α : Type*} [Fintype α]
    (m : α → ℕ) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun s : (Sigma fun a : α => Fin (m a)) => P s.1).card =
      ∑ a : α, if P a then m a else 0 := by
  classical
  rw [← Fintype.card_subtype]
  calc
    Fintype.card {s : (Sigma fun a : α => Fin (m a)) // P s.1}
        = Fintype.card (Sigma fun a : {a // P a} => Fin (m a.1)) :=
          Fintype.card_congr (sigmaFinSubtypeEquiv m P)
    _ = ∑ a : {a // P a}, m a.1 := by
          simp [Fintype.card_sigma]
    _ = ∑ a : α, if P a then m a else 0 := by
          simpa [Finset.sum_filter] using
            (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (f := m) (p := P))

/--
Uniformly sampling copied elements and forgetting the copy index gives the normalized
multiplicity distribution.
-/
theorem uniform_sigmaFin_fst_eq_multiplicityDist {α : Type*} [Fintype α] [DecidableEq α]
    (m : α → ℕ) (hpos : ∃ a, 0 < m a) :
    let : Nonempty (Sigma fun a : α => Fin (m a)) :=
      sigmaFinNonemptyOfMultiplicityPos m hpos
    (Probability.FDist.uniform (Sigma fun a : α => Fin (m a))).map Sigma.fst =
      multiplicityDist m hpos := by
  classical
  let : Nonempty (Sigma fun a : α => Fin (m a)) :=
    sigmaFinNonemptyOfMultiplicityPos m hpos
  ext a
  rw [Probability.FDist.map_apply]
  unfold Probability.FDist.probNNReal multiplicityDist Probability.FDist.uniform
  rw [Fintype.sum_sigma]
  simp [Fintype.card_sigma, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

namespace WeightedMax3Lin

open Probability

universe u v

variable {Var : Type u} [Fintype Var]

/--
An exact finite uniform cover of the constraint distribution of `I`: a nonempty finite type
`Cover` with a map `toConstraint` to the constraints of `I` such that the pushforward of the
uniform distribution on `Cover` is the weight distribution of `I`.

The typical instance is denominator clearing: the cover has one element for each copy of a
constraint and `toConstraint` forgets the copy index.
-/
structure UniformConstraintCover (I : WeightedMax3Lin Var) where
  Cover : Type v
  [coverFintype : Fintype Cover]
  [coverNonempty : Nonempty Cover]
  toConstraint : Cover → I.Constraint
  uniform_pushforward : (FDist.uniform Cover).map toConstraint = I.weight

attribute [instance] UniformConstraintCover.coverFintype
attribute [instance] UniformConstraintCover.coverNonempty

namespace UniformConstraintCover

variable {I : WeightedMax3Lin Var}

/-- The uniform MAX-3LIN instance obtained by pulling all literals back to the cover. -/
def toUniform (C : UniformConstraintCover.{u, v} I) : WeightedMax3Lin Var where
  Constraint := C.Cover
  constraintFintype := inferInstance
  weight := FDist.uniform C.Cover
  lit₁ := fun s => I.lit₁ (C.toConstraint s)
  lit₂ := fun s => I.lit₂ (C.toConstraint s)
  lit₃ := fun s => I.lit₃ (C.toConstraint s)
  rhs := fun s => I.rhs (C.toConstraint s)

@[simp]
theorem toUniform_bitAccepts
    (C : UniformConstraintCover.{u, v} I) (τ : Var → Bool) (s : C.Cover) :
    C.toUniform.bitAccepts τ s ↔ I.bitAccepts τ (C.toConstraint s) := by
  rfl

/-- Pulling constraints back to an exact uniform cover preserves every assignment value. -/
theorem toUniform_bitSatProb_eq
    (C : UniformConstraintCover.{u, v} I) (τ : Var → Bool) :
    C.toUniform.bitSatProb τ = I.bitSatProb τ := by
  classical
  unfold WeightedMax3Lin.bitSatProb
  rw [← C.uniform_pushforward]
  rw [FDist.prob_map_preimage]
  apply FDist.prob_congr
  intro s
  rfl

/-- Pulling constraints back to an exact uniform cover preserves the Boolean optimum. -/
theorem toUniform_bitValue_eq
    (C : UniformConstraintCover.{u, v} I) :
    C.toUniform.bitValue = I.bitValue := by
  classical
  unfold WeightedMax3Lin.bitValue
  apply le_antisymm
  · refine Finset.max'_le _ _ _ ?_
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨τ, hτ, rfl⟩
    rw [C.toUniform_bitSatProb_eq τ]
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨τ, hτ, rfl⟩)
  · refine Finset.max'_le _ _ _ ?_
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨τ, hτ, rfl⟩
    rw [← C.toUniform_bitSatProb_eq τ]
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨τ, hτ, rfl⟩)

/--
Build an exact uniform cover from natural constraint multiplicities whose normalized distribution
is the instance weight.
-/
def ofMultiplicity
    (I : WeightedMax3Lin Var) (m : I.Constraint → ℕ) (hpos : ∃ c, 0 < m c)
    (hweight : I.weight = multiplicityDist m hpos) :
    UniformConstraintCover.{u, v} I where
  Cover := Sigma fun c : I.Constraint => Fin (m c)
  coverFintype := inferInstance
  coverNonempty := sigmaFinNonemptyOfMultiplicityPos m hpos
  toConstraint := Sigma.fst
  uniform_pushforward := by
    classical
    let : Nonempty (Sigma fun c : I.Constraint => Fin (m c)) :=
      sigmaFinNonemptyOfMultiplicityPos m hpos
    rw [uniform_sigmaFin_fst_eq_multiplicityDist (m := m) (hpos := hpos), ← hweight]

end UniformConstraintCover

end WeightedMax3Lin

end

end PCP
