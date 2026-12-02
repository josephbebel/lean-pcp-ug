import UniqueGames.BKS.GrassmannTest.ChartIncidence
import UniqueGames.AffinePatch.CoreModel
import Probability.Average.Fubini

/-!
# Random surjective projections and the chart incidence estimate

This file proves the random-chart incidence estimate in the proof of Barak–Kothari–Steurer
(BKS) that soundness of the shortcode test implies soundness of the Grassmann test. Let `x` be a
linearly independent `(k+2)`-tuple in `V`; it presents two `(k+1)`-dimensional subspaces, the
span of its first `k+1` vectors and the span of its first `k` vectors together with the last one.
The main theorem, `randomSurjectiveProjection_twoEndpointFull_avg_ge_eighth`, says that a uniform
surjective linear map `V → U` onto a `(k+1)`-dimensional space maps both subspaces onto `U` with
probability at least `1/8`.

The proof starts from `projectedPairFull_avg_ge_eighth`, the same bound for uniform tuples in
`U`. A uniform linear map evaluates a fixed independent family to a uniform tuple
(`avg_linearMapEvalTuple`), and every map in the event is surjective, so conditioning on
surjectivity can only increase the probability.
-/

noncomputable section

namespace UniqueGames.BKS

open Boolean Boolean

/-- Split a function on `Fin (n+1)` into its prefix and last value. -/
def splitLastEquiv (n : ℕ) (U : Type*) :
    (Fin (n + 1) → U) ≃ (Fin n → U) × U where
  toFun v := (fun i => v i.castSucc, v (Fin.last n))
  invFun p := Fin.lastCases p.2 p.1
  left_inv v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    apply Prod.ext
    · funext i
      simp
    · simp

/-- Replace the last vector of a `(k+1)`-tuple by `p.2`, keeping its first `k` vectors. -/
def projectedSecondTuple {U : Type*} [AddCommGroup U] [Module F2 U]
    {k : ℕ} (p : (Fin (k + 1) → U) × U) : Fin (k + 1) → U :=
  Fin.lastCases p.2 (fun i : Fin k => p.1 i.castSucc)

/-- The span of the second endpoint tuple is the prefix span plus its last
vector. -/
theorem span_projectedSecondTuple_eq_sup
    {U : Type*} [AddCommGroup U] [Module F2 U]
    {k : ℕ} (p : (Fin (k + 1) → U) × U) :
    Submodule.span F2 (Set.range (projectedSecondTuple p)) =
      projectedPrefixSpan p.1 ⊔ Submodule.span F2 {p.2} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [projectedSecondTuple] using
        Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self (R := F2) p.2)
    · simp only [projectedSecondTuple, Fin.lastCases_castSucc]
      apply Submodule.mem_sup_left
      unfold projectedPrefixSpan
      exact Submodule.subset_span (Set.mem_range_self j)
  · apply sup_le
    · rw [projectedPrefixSpan, Submodule.span_le]
      rintro z ⟨i, rfl⟩
      exact Submodule.subset_span
        ⟨i.castSucc, by simp [projectedSecondTuple]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span
        ⟨Fin.last k, by simp [projectedSecondTuple]⟩

/-- In the projected-pair event, the tuple obtained by replacing the final
endpoint vector also spans the target. -/
theorem ProjectedPairFull.second_span_eq_top
    {U : Type*} [AddCommGroup U] [Module F2 U] [Finite U]
    {k : ℕ} (hrank : Module.finrank F2 U = k + 1)
    {p : (Fin (k + 1) → U) × U} (hp : ProjectedPairFull p) :
    Submodule.span F2 (Set.range (projectedSecondTuple p)) = ⊤ := by
  rw [span_projectedSecondTuple_eq_sup]
  apply Submodule.eq_top_of_finrank_eq
  rw [Submodule.finrank_sup_span_singleton hp.2,
    projectedPrefixSpan_finrank hrank p.1 hp.1, hrank]

/-- Evaluate a linear map on every member of a tuple. -/
def linearMapEvalTuple {I V U : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup U] [Module F2 U] (x : I → V) :
    (V →ₗ[F2] U) →ₗ[F2] (I → U) where
  toFun g i := g (x i)
  map_add' g h := by
    ext i
    exact LinearMap.add_apply g h (x i)
  map_smul' c g := by
    ext i
    exact LinearMap.smul_apply c g (x i)

set_option maxHeartbeats 800000 in
/-- Evaluation on a linearly independent family is onto the space of all
target tuples: prescribe the values on that family and extend it to a basis. -/
theorem linearMapEvalTuple_surjective_of_linearIndependent
    {I V U : Type*}
    [AddCommGroup V] [Module F2 V] [AddCommGroup U] [Module F2 U]
    {x : I → V} (hx : LinearIndependent F2 x) :
    Function.Surjective (linearMapEvalTuple (U := U) x) := by
  intro y
  let hs : LinearIndepOn F2 id (Set.range x) := hx.linearIndepOn_id
  let extSet : Set V := hs.extend (Set.subset_univ _)
  let J := {z : V // z ∈ extSet}
  let b : Module.Basis J F2 V := Module.Basis.extend hs
  let value : J → U := fun z =>
    if h : ∃ i : I, x i = b z then y (Classical.choose h) else 0
  let g : V →ₗ[F2] U := (b.constr F2) value
  refine ⟨g, ?_⟩
  funext i
  let zi : J :=
    ⟨x i, Module.Basis.subset_extend hs (Set.mem_range_self i)⟩
  have hbi : b zi = x i := by
    exact Module.Basis.extend_apply_self hs zi
  have hex : ∃ j : I, x j = b zi := ⟨i, hbi.symm⟩
  have hchoose : Classical.choose hex = i := by
    apply hx.injective
    exact (Classical.choose_spec hex).trans hbi
  change g (x i) = y i
  rw [← hbi,
    show g (b zi) = value zi from Module.Basis.constr_basis b F2 value zi]
  rw [show value zi = y (Classical.choose hex) by
    exact dite_eq_left hex]
  rw [hchoose]

set_option maxHeartbeats 800000 in
/-- Uniform linear maps evaluate uniformly on a fixed independent tuple. -/
theorem avg_linearMapEvalTuple
    {I V U : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]
    [AddCommGroup U] [Module F2 U] [Fintype U] [DecidableEq U]
    {x : I → V} (hx : LinearIndependent F2 x) (f : (I → U) → ℝ) :
    Probability.avg (fun g : V →ₗ[F2] U => f (linearMapEvalTuple x g)) =
      Probability.avg f := by
  classical
  let Φ := linearMapEvalTuple (U := U) x
  have hΦ : Function.Surjective Φ :=
    linearMapEvalTuple_surjective_of_linearIndependent hx
  let N := Nat.card (LinearMap.ker Φ)
  have hN : 0 < N := Nat.card_pos
  have hreg : ∀ y : I → U,
      Fintype.card {g : V →ₗ[F2] U // Φ g = y} = N := by
    intro y
    rw [Fintype.card_subtype]
    exact UniqueGames.AffineCoreModel.card_fiber_linearMap Φ hΦ y
  rw [Probability.avg_eq_avg_fiber_avg_of_fiber_card_const_pos Φ
    (fun g => f (Φ g)) hN hreg]
  apply Probability.avg_eq_of_const
  intro y
  calc
    Probability.avg (fun q : {g : V →ₗ[F2] U // Φ g = y} => f (Φ q.1)) =
        Probability.avg (fun _q : {g : V →ₗ[F2] U // Φ g = y} => f y) := by
      apply Probability.avg_eq_of_const
      intro q
      rw [q.2]
    _ = f y := by
      unfold Probability.avg
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : 0 < Fintype.card {g : V →ₗ[F2] U // Φ g = y} := by
        rw [hreg]
        exact hN
      have hne :
          (Fintype.card {g : V →ₗ[F2] U // Φ g = y} : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt hcard
      field_simp

/-- Before conditioning on surjectivity, a random linear projection makes the
two endpoint tuples full with probability at least `1/8`. -/
theorem allLinearMap_projectedPairFull_avg_ge_eighth
    {V U : Type*}
    [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]
    [AddCommGroup U] [Module F2 U] [Fintype U] [DecidableEq U]
    {k : ℕ} (hrank : Module.finrank F2 U = k + 1)
    (x : Fin (k + 2) → V) (hx : LinearIndependent F2 x) :
    1 / 8 ≤ Probability.avg (fun g : V →ₗ[F2] U =>
      if ProjectedPairFull
          (splitLastEquiv (k + 1) U (linearMapEvalTuple x g))
        then (1 : ℝ) else 0) := by
  calc
    1 / 8 ≤ Probability.avg (fun p : (Fin (k + 1) → U) × U =>
        if ProjectedPairFull p then (1 : ℝ) else 0) :=
      projectedPairFull_avg_ge_eighth hrank
    _ = Probability.avg (fun z : Fin (k + 2) → U =>
        if ProjectedPairFull (splitLastEquiv (k + 1) U z)
          then (1 : ℝ) else 0) :=
      (Probability.avg_equiv (splitLastEquiv (k + 1) U)
        (fun p => if ProjectedPairFull p then (1 : ℝ) else 0)).symm
    _ = Probability.avg (fun g : V →ₗ[F2] U =>
        if ProjectedPairFull
            (splitLastEquiv (k + 1) U (linearMapEvalTuple x g))
          then (1 : ℝ) else 0) :=
      (avg_linearMapEvalTuple hx
        (fun z => if ProjectedPairFull (splitLastEquiv (k + 1) U z)
          then (1 : ℝ) else 0)).symm

/-- The simultaneous-full-projection event forces the sampled linear map to
be surjective. -/
theorem surjective_of_projectedPairFull_eval
    {V U : Type*} [AddCommGroup V] [Module F2 V]
    [AddCommGroup U] [Module F2 U] {k : ℕ}
    (x : Fin (k + 2) → V) (g : V →ₗ[F2] U)
    (hgood : ProjectedPairFull
      (splitLastEquiv (k + 1) U (linearMapEvalTuple x g))) :
    Function.Surjective g := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  let p := splitLastEquiv (k + 1) U (linearMapEvalTuple x g)
  have hspan : Submodule.span F2 (Set.range p.1) = ⊤ := hgood.1
  rw [← hspan, Submodule.span_le]
  rintro y ⟨i, rfl⟩
  refine ⟨x i.castSucc, ?_⟩
  rfl

/-- Surjective linear coordinate projections, the part of a random basis
which determines whether a subspace lies in the associated BKS chart. -/
abbrev SurjectiveProjection (V U : Type*)
    [AddCommGroup V] [Module F2 V] [AddCommGroup U] [Module F2 U] :=
  {g : V →ₗ[F2] U // Function.Surjective g}

/-- Conditioning a uniform linear map on surjectivity cannot decrease the
projected-pair event, since that event itself implies surjectivity. -/
theorem randomSurjectiveProjection_pairFull_avg_ge_eighth
    {V U : Type*}
    [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]
    [AddCommGroup U] [Module F2 U] [Fintype U] [DecidableEq U]
    {k : ℕ} (hrank : Module.finrank F2 U = k + 1)
    (x : Fin (k + 2) → V) (hx : LinearIndependent F2 x) :
    1 / 8 ≤ Probability.avg (fun g : SurjectiveProjection V U =>
      if ProjectedPairFull
          (splitLastEquiv (k + 1) U (linearMapEvalTuple x g.1))
        then (1 : ℝ) else 0) := by
  classical
  let Good : (V →ₗ[F2] U) → Prop := fun g =>
    ProjectedPairFull
      (splitLastEquiv (k + 1) U (linearMapEvalTuple x g))
  have hsurj : ∀ g : V →ₗ[F2] U, Good g → Function.Surjective g := by
    intro g hg
    exact surjective_of_projectedPairFull_eval x g hg
  have hAll : 1 / 8 ≤ Probability.avg (fun g : V →ₗ[F2] U =>
      if Good g then (1 : ℝ) else 0) :=
    allLinearMap_projectedPairFull_avg_ge_eighth hrank x hx
  have hGoodExists : ∃ g : V →ₗ[F2] U, Good g := by
    by_contra hn
    push Not at hn
    have hz : Probability.avg (fun g : V →ₗ[F2] U =>
        if Good g then (1 : ℝ) else 0) = 0 := by
      unfold Probability.avg
      simp [hn]
    rw [hz] at hAll
    norm_num at hAll
  obtain ⟨g0, hg0⟩ := hGoodExists
  let S := SurjectiveProjection V U
  have hSne : Nonempty S := ⟨⟨g0, hsurj g0 hg0⟩⟩
  have hcardS : 0 < Fintype.card S := Fintype.card_pos_iff.mpr hSne
  let e : {g : V →ₗ[F2] U // Good g} ≃ {g : S // Good g.1} :=
    { toFun := fun g => ⟨⟨g.1, hsurj g.1 g.2⟩, g.2⟩
      invFun := fun g => ⟨g.1.1, g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hnum :
      (Finset.univ.filter (fun g : V →ₗ[F2] U => Good g)).card =
        (Finset.univ.filter (fun g : S => Good g.1)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr e
  rw [Probability.avg_dite_indicator] at hAll ⊢
  calc
    1 / 8 ≤
        ((Finset.univ.filter (fun g : V →ₗ[F2] U => Good g)).card : ℝ) /
          (Fintype.card (V →ₗ[F2] U) : ℝ) := hAll
    _ ≤ ((Finset.univ.filter (fun g : V →ₗ[F2] U => Good g)).card : ℝ) /
          (Fintype.card S : ℝ) := by
      apply div_le_div_of_nonneg_left
      · positivity
      · exact_mod_cast hcardS
      · exact_mod_cast (Fintype.card_subtype_le
          (fun g : V →ₗ[F2] U => Function.Surjective g))
    _ = ((Finset.univ.filter (fun g : S => Good g.1)).card : ℝ) /
          (Fintype.card S : ℝ) := by
      rw [hnum]

/-- The first endpoint subspace presented by an independent edge tuple. -/
def projectedPairFirstSubmodule {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (x : Fin (k + 2) → V) : Submodule F2 V :=
  Submodule.span F2 (Set.range (splitLastEquiv (k + 1) V x).1)

/-- The second endpoint subspace, sharing the first `k` tuple members with
`projectedPairFirstSubmodule`. -/
def projectedPairSecondSubmodule {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (x : Fin (k + 2) → V) : Submodule F2 V :=
  Submodule.span F2
    (Set.range (projectedSecondTuple (splitLastEquiv (k + 1) V x)))

/-- The image of the first endpoint subspace is spanned by the images of its vectors. -/
theorem map_projectedPairFirstSubmodule
    {V U : Type*} [AddCommGroup V] [Module F2 V]
    [AddCommGroup U] [Module F2 U] {k : ℕ}
    (x : Fin (k + 2) → V) (g : V →ₗ[F2] U) :
    Submodule.map g (projectedPairFirstSubmodule x) =
      Submodule.span F2 (Set.range
        (splitLastEquiv (k + 1) U (linearMapEvalTuple x g)).1) := by
  rw [projectedPairFirstSubmodule, Submodule.map_span, ← Set.range_comp]
  rfl

/-- The image of the second endpoint subspace is spanned by the images of its vectors. -/
theorem map_projectedPairSecondSubmodule
    {V U : Type*} [AddCommGroup V] [Module F2 V]
    [AddCommGroup U] [Module F2 U] {k : ℕ}
    (x : Fin (k + 2) → V) (g : V →ₗ[F2] U) :
    Submodule.map g (projectedPairSecondSubmodule x) =
      Submodule.span F2 (Set.range (projectedSecondTuple
        (splitLastEquiv (k + 1) U (linearMapEvalTuple x g)))) := by
  rw [projectedPairSecondSubmodule, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [projectedSecondTuple, splitLastEquiv, linearMapEvalTuple]

/-- **BKS finite random-chart incidence estimate.**  For the two endpoints
presented by an independent `(k+2)`-tuple, a uniform surjective projection to
a `(k+1)`-dimensional binary space maps both endpoints onto the full target
with probability at least `1/8 > 0.07`. -/
theorem randomSurjectiveProjection_twoEndpointFull_avg_ge_eighth
    {V U : Type*}
    [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]
    [AddCommGroup U] [Module F2 U] [Fintype U] [DecidableEq U]
    {k : ℕ} (hrank : Module.finrank F2 U = k + 1)
    (x : Fin (k + 2) → V) (hx : LinearIndependent F2 x) :
    1 / 8 ≤ Probability.avg (fun g : SurjectiveProjection V U =>
      if Submodule.map g.1 (projectedPairFirstSubmodule x) = ⊤ ∧
          Submodule.map g.1 (projectedPairSecondSubmodule x) = ⊤
        then (1 : ℝ) else 0) := by
  calc
    1 / 8 ≤ Probability.avg (fun g : SurjectiveProjection V U =>
        if ProjectedPairFull
            (splitLastEquiv (k + 1) U (linearMapEvalTuple x g.1))
          then (1 : ℝ) else 0) :=
      randomSurjectiveProjection_pairFull_avg_ge_eighth hrank x hx
    _ ≤ Probability.avg (fun g : SurjectiveProjection V U =>
        if Submodule.map g.1 (projectedPairFirstSubmodule x) = ⊤ ∧
            Submodule.map g.1 (projectedPairSecondSubmodule x) = ⊤
          then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro g
      by_cases hgood : ProjectedPairFull
          (splitLastEquiv (k + 1) U (linearMapEvalTuple x g.1))
      · have htarget :
            Submodule.map g.1 (projectedPairFirstSubmodule x) = ⊤ ∧
              Submodule.map g.1 (projectedPairSecondSubmodule x) = ⊤ := by
          constructor
          · rw [map_projectedPairFirstSubmodule]
            exact hgood.1
          · rw [map_projectedPairSecondSubmodule]
            exact hgood.second_span_eq_top hrank
        simp [hgood, htarget]
      · by_cases htarget :
            Submodule.map g.1 (projectedPairFirstSubmodule x) = ⊤ ∧
              Submodule.map g.1 (projectedPairSecondSubmodule x) = ⊤
        · simp [hgood, htarget]
        · simp [hgood, htarget]

end UniqueGames.BKS
