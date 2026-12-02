import Invariance.Mossel.Multilinear.Influence

/-!
# Coordinate permutations of multilinear polynomials

The one-coordinate replacement step of the invariance principle (Theorem 4.1 of Mossel,
"Gaussian bounds for noise correlation of functions", called CJ in Lean names) is proved for the
first coordinate; applying it to another coordinate requires reindexing the polynomial. This
file defines the reindexing `permuteCoords π` of a scalar or vector multilinear polynomial and
shows that it preserves degrees and the variance, maps the (degree-`≤ d`) influence of
coordinate `π i` to coordinate `i`, and commutes with taking the low-degree part.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

/-- The bijection `σ ↦ σ ∘ π⁻¹` of multi-indices induced by a permutation `π` of the
coordinates. -/
def multiIndexPermEquiv {n m : ℕ} (π : Equiv.Perm (Fin n)) :
    MultiIndex n m ≃ MultiIndex n m where
  toFun := fun σ i => σ (π.symm i)
  invFun := fun τ i => τ (π i)
  left_inv := by
    intro σ
    funext i
    simp
  right_inv := by
    intro τ
    funext i
    simp

@[simp] theorem multiIndexPermEquiv_apply {n m : ℕ}
    (π : Equiv.Perm (Fin n)) (σ : MultiIndex n m) (i : Fin n) :
    multiIndexPermEquiv π σ i = σ (π.symm i) := rfl

@[simp] theorem multiIndexPermEquiv_symm_apply {n m : ℕ}
    (π : Equiv.Perm (Fin n)) (σ : MultiIndex n m) (i : Fin n) :
    (multiIndexPermEquiv π).symm σ i = σ (π i) := rfl

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- The polynomial with coordinates reindexed by `π`: its coefficient at `σ` is the coefficient of
`Q` at `σ ∘ π⁻¹`. -/
def permuteCoords (π : Equiv.Perm (Fin n)) :
    MultilinearCoefficientModel n m where
  coeff σ := Q.coeff (multiIndexPermEquiv π σ)

@[simp] theorem permuteCoords_coeff
    (π : Equiv.Perm (Fin n)) (σ : MultiIndex n m) :
    (Q.permuteCoords π).coeff σ = Q.coeff (fun i => σ (π.symm i)) := rfl

@[simp] theorem permuteCoords_coeffSq
    (π : Equiv.Perm (Fin n)) (σ : MultiIndex n m) :
    (Q.permuteCoords π).coeffSq σ =
      Q.coeffSq (fun i => σ (π.symm i)) := by
  rfl

/-- The degree of `σ` in `Q.permuteCoords π` is the degree of `σ ∘ π⁻¹` in `Q`. -/
theorem degree_permuteCoords
    (π : Equiv.Perm (Fin n)) (σ : MultiIndex n m) :
    (Q.permuteCoords π).degree σ =
      Q.degree (fun i => σ (π.symm i)) := by
  unfold degree support
  refine Finset.card_bij
    (s := Finset.univ.filter fun i : Fin n => σ i ≠ 0)
    (t := Finset.univ.filter fun i : Fin n => σ (π.symm i) ≠ 0)
    (fun i _hi => π i) ?_ ?_ ?_
  · intro i hi
    simp at hi ⊢
    simpa using hi
  · intro i₁ _hi₁ i₂ _hi₂ h
    exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, ?_⟩
    · simp at hj ⊢
      simpa using hj
    · simp

theorem permuteCoords_zeroMultiIndex
    (π : Equiv.Perm (Fin n)) :
    (fun i : Fin n => zeroMultiIndex n m (π.symm i)) =
      zeroMultiIndex n m := by
  funext i
  rfl

/-- Coordinate permutation preserves variance. -/
theorem variance_permuteCoords
    (π : Equiv.Perm (Fin n)) :
    (Q.permuteCoords π).variance = Q.variance := by
  let e : MultiIndex n m ≃ MultiIndex n m := multiIndexPermEquiv π
  unfold variance
  calc
    (∑ σ : MultiIndex n m,
        if σ = zeroMultiIndex n m then 0 else (Q.permuteCoords π).coeffSq σ)
        =
      ∑ σ : MultiIndex n m,
        if e σ = zeroMultiIndex n m then 0 else Q.coeffSq (e σ) := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        have ezero : e (zeroMultiIndex n m) = zeroMultiIndex n m := by
          ext i
          simp [e, zeroMultiIndex]
        have hzero : σ = zeroMultiIndex n m ↔ e σ = zeroMultiIndex n m := by
          constructor
          · intro h
            rw [h, ezero]
          · intro h
            apply e.injective
            rw [h, ezero]
        by_cases hz : σ = zeroMultiIndex n m
        · have hperm :
              (fun i : Fin n => σ (π.symm i)) = zeroMultiIndex n m := by
            ext i
            simp [hz, zeroMultiIndex]
          simp [hz, ezero]
        · have hez : e σ ≠ zeroMultiIndex n m := by
            exact mt hzero.mpr hz
          have hperm :
              (fun i : Fin n => σ (π.symm i)) ≠ zeroMultiIndex n m := by
            intro hperm
            apply hz
            funext i
            have hcoord := congrFun hperm (π i)
            simpa [zeroMultiIndex] using hcoord
          simp [hz, hperm, e, permuteCoords, coeffSq, multiIndexPermEquiv]
    _ =
      ∑ τ : MultiIndex n m,
        if τ = zeroMultiIndex n m then 0 else Q.coeffSq τ := by
        exact e.sum_comp
          (fun τ : MultiIndex n m =>
            if τ = zeroMultiIndex n m then 0 else Q.coeffSq τ)

/--
Low-degree influence is transported by the coordinate permutation: the
influence of coordinate `i` after permutation is the original influence of
coordinate `π i`.
-/
theorem lowDegreeInfluence_permuteCoords
    (π : Equiv.Perm (Fin n)) (d : ℕ) (i : Fin n) :
    (Q.permuteCoords π).lowDegreeInfluence d i =
      Q.lowDegreeInfluence d (π i) := by
  let e : MultiIndex n m ≃ MultiIndex n m := multiIndexPermEquiv π
  unfold lowDegreeInfluence
  calc
    (∑ σ : MultiIndex n m,
        if (Q.permuteCoords π).degree σ ≤ d ∧ σ i ≠ 0 then
          (Q.permuteCoords π).coeffSq σ
        else 0)
        =
      ∑ σ : MultiIndex n m,
        if Q.degree (e σ) ≤ d ∧ (e σ) (π i) ≠ 0 then
          Q.coeffSq (e σ)
        else 0 := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        have hdeg :
            (Q.permuteCoords π).degree σ = Q.degree (e σ) := by
          exact Q.degree_permuteCoords π σ
        have hcoord : σ i = (e σ) (π i) := by
          simp [e]
        rw [hdeg, hcoord]
        rfl
    _ =
      ∑ τ : MultiIndex n m,
        if Q.degree τ ≤ d ∧ τ (π i) ≠ 0 then Q.coeffSq τ else 0 := by
        exact e.sum_comp
          (fun τ : MultiIndex n m =>
            if Q.degree τ ≤ d ∧ τ (π i) ≠ 0 then Q.coeffSq τ else 0)

/-- The influence of coordinate `i` after reindexing by `π` is the influence of coordinate `π i`
before. -/
theorem influence_permuteCoords
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (Q.permuteCoords π).influence i = Q.influence (π i) := by
  let e : MultiIndex n m ≃ MultiIndex n m := multiIndexPermEquiv π
  unfold influence
  calc
    (∑ σ : MultiIndex n m,
        if σ i ≠ 0 then (Q.permuteCoords π).coeffSq σ else 0)
        =
      ∑ σ : MultiIndex n m,
        if (e σ) (π i) ≠ 0 then Q.coeffSq (e σ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        have hcoord : σ i = (e σ) (π i) := by
          simp [e]
        rw [hcoord]
        rfl
    _ =
      ∑ τ : MultiIndex n m,
        if τ (π i) ≠ 0 then Q.coeffSq τ else 0 := by
        exact e.sum_comp
          (fun τ : MultiIndex n m =>
            if τ (π i) ≠ 0 then Q.coeffSq τ else 0)

theorem lowDegreePart_permuteCoords
    (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (Q.permuteCoords π).lowDegreePart d =
      (Q.lowDegreePart d).permuteCoords π := by
  apply ext_coeff
  intro σ
  change
    (if (Q.permuteCoords π).degree σ ≤ d then
        Q.coeff (multiIndexPermEquiv π σ)
      else 0)
      =
    (if Q.degree (multiIndexPermEquiv π σ) ≤ d then
        Q.coeff (multiIndexPermEquiv π σ)
      else 0)
  rw [Q.degree_permuteCoords π σ]
  simp [multiIndexPermEquiv]
  rfl

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- Reindex all components of a vector coefficient model by a coordinate permutation. -/
def permuteCoords (π : Equiv.Perm (Fin n)) :
    VectorMultilinearCoefficientModel n m k where
  coord j := (Q.coord j).permuteCoords π

@[simp] theorem permuteCoords_coord
    (π : Equiv.Perm (Fin n)) (j : Fin k) :
    (Q.permuteCoords π).coord j = (Q.coord j).permuteCoords π := rfl

theorem variance_permuteCoords
    (π : Equiv.Perm (Fin n)) :
    (Q.permuteCoords π).variance = Q.variance := by
  unfold variance permuteCoords
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).variance_permuteCoords π

theorem lowDegreeInfluence_permuteCoords
    (π : Equiv.Perm (Fin n)) (d : ℕ) (i : Fin n) :
    (Q.permuteCoords π).lowDegreeInfluence d i =
      Q.lowDegreeInfluence d (π i) := by
  unfold lowDegreeInfluence permuteCoords
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).lowDegreeInfluence_permuteCoords π d i

theorem influence_permuteCoords
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (Q.permuteCoords π).influence i = Q.influence (π i) := by
  unfold influence permuteCoords
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).influence_permuteCoords π i

theorem lowDegreePart_permuteCoords
    (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (Q.permuteCoords π).lowDegreePart d =
      (Q.lowDegreePart d).permuteCoords π := by
  apply ext_coord
  intro j
  exact (Q.coord j).lowDegreePart_permuteCoords π d

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
