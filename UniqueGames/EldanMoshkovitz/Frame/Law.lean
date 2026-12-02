import UniqueGames.EldanMoshkovitz.AnalyticSpecs
import Gaussian.Sphere.Haar

/-!
# The uniform frame law exists

`UniqueGames.EldanMoshkovitz.ConcentrationFinal` states Theorems 6.1 and 1.8 of Eldan–Moshkovitz,
*Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), for an arbitrary
measure `ν` on `Matrix (Fin m) (Fin n) ℝ` satisfying `IsUniformFrameLaw`: a probability measure,
`ν`-a.e. a co-isometry, and invariant under `A ↦ A Q` for orthogonal `Q`. A statement quantified
over such measures has content only if one exists. This file proves that one does, for every
`m ≤ n`:

`exists_isUniformFrameLaw : ∀ m n, m ≤ n → ∃ ν, IsUniformFrameLaw ν`

The witness is the law of `m` distinct rows of a Haar-random orthogonal matrix, that is, the
pushforward of `Matrix.orthogonalHaar n` (from `Gaussian.Sphere.Haar`) along row selection. This
is the uniform measure on the Stiefel manifold of orthonormal `m`-frames in `ℝⁿ`, whose row space
is a uniformly random `m`-dimensional subspace; for `m + 1 = n` it is a uniformly random
hyperplane, the case of Theorem 6.1.

Both properties follow directly:

* the rows of `Q ∈ O(n)` are orthonormal, so any `m` distinct rows of `Q` form a co-isometry (for
  every `Q`, not only almost every);
* row selection intertwines right multiplication on `O(n)` with right multiplication on
  rectangular matrices, so right invariance of `ν` follows from right invariance of Haar measure,
  `Matrix.orthogonalHaar_map_mul_right`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

variable {m n : ℕ}

/-! ## Row selection -/

/-- Select the rows indexed by `e` from a square matrix. -/
def selectRows (e : Fin m → Fin n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => Q (e i) j

/-- Row selection intertwines right multiplication: `sel (Q R) = (sel Q) R`. -/
lemma selectRows_mul (e : Fin m → Fin n) (Q R : Matrix (Fin n) (Fin n) ℝ) :
    selectRows e (Q * R) = selectRows e Q * R := by
  ext i j
  simp [selectRows, Matrix.mul_apply]

/-- Any `m` **distinct** rows of an orthogonal matrix form a co-isometry. -/
lemma isCoIsometry_selectRows {e : Fin m → Fin n} (he : Function.Injective e)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Q.transpose = 1) :
    IsCoIsometry (selectRows e Q) := by
  ext i i'
  have hQ' := congrFun (congrFun hQ (e i)) (e i')
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hQ' ⊢
  simp only [selectRows, Matrix.of_apply]
  rw [hQ']
  by_cases h : i = i'
  · subst h
    simp
  · have : e i ≠ e i' := fun hcon => h (he hcon)
    simp [this, h]

/-! ## Measurability -/

lemma measurable_selectRows (e : Fin m → Fin n) :
    Measurable (fun Q : Matrix.orthogonalGroup (Fin n) ℝ =>
      selectRows e (Q : Matrix (Fin n) (Fin n) ℝ)) := by
  refine Measurable.of_eval (fun i => Measurable.of_eval (fun j => ?_))
  exact ((measurable_pi_apply (e i)).comp measurable_subtype_coe).eval

/-! ## The uniform frame law -/

/-- The law of the rows indexed by `e` of a Haar-random orthogonal `n × n` matrix. For injective
`e` this is the uniform measure on the Stiefel manifold of orthonormal `m`-frames in `ℝⁿ`. -/
def uniformFrameLaw (e : Fin m → Fin n) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  (Matrix.orthogonalHaar n).map
    (fun Q : Matrix.orthogonalGroup (Fin n) ℝ => selectRows e (Q : Matrix (Fin n) (Fin n) ℝ))

instance isProbabilityMeasure_uniformFrameLaw (e : Fin m → Fin n) :
    IsProbabilityMeasure (uniformFrameLaw e) := by
  dsimp [uniformFrameLaw]
  infer_instance

/-- Almost every sample of the frame law is a co-isometry; the proof uses that the selected rows of
every orthogonal matrix form one. -/
lemma coisometry_uniformFrameLaw {e : Fin m → Fin n} (he : Function.Injective e) :
    ∀ᵐ A ∂(uniformFrameLaw e), IsCoIsometry A := by
  rw [uniformFrameLaw]
  refine (ae_map_iff (measurable_selectRows e).aemeasurable ?_).2 ?_
  · -- the set of co-isometries is measurable: it is the preimage of `{1}` under `A ↦ A Aᵀ`
    have hmeas : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ => A * A.transpose) := by
      refine Measurable.of_eval (fun i => Measurable.of_eval (fun i' => ?_))
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum _ (fun k _ =>
        (((measurable_pi_apply i).eval : Measurable fun A : Matrix (Fin m) (Fin n) ℝ => A i k).mul
          ((measurable_pi_apply i').eval :
            Measurable fun A : Matrix (Fin m) (Fin n) ℝ => A i' k)))
    exact hmeas (measurableSet_singleton (1 : Matrix (Fin m) (Fin m) ℝ))
  · refine Filter.Eventually.of_forall (fun Q => ?_)
    exact isCoIsometry_selectRows he
      ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2)

/-- The frame law is invariant under `A ↦ A Q` for orthogonal `Q`: row selection intertwines
right multiplication, and Haar measure on `O(n)` is right invariant. -/
lemma rightInvariant_uniformFrameLaw (e : Fin m → Fin n)
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : R * R.transpose = 1) :
    (uniformFrameLaw e).map (fun A => A * R) = uniformFrameLaw e := by
  set R' : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨R, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 hR⟩ with hR'
  have hmulR : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ => A * R) := by
    refine Measurable.of_eval (fun i => Measurable.of_eval (fun j => ?_))
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ (fun k _ =>
      (((measurable_pi_apply i).eval :
        Measurable fun A : Matrix (Fin m) (Fin n) ℝ => A i k).mul_const _))
  have hsel := measurable_selectRows (m := m) e
  have hmulR' : Measurable (fun Q : Matrix.orthogonalGroup (Fin n) ℝ => Q * R') :=
    measurable_mul_const R'
  calc (uniformFrameLaw e).map (fun A => A * R)
      = (Matrix.orthogonalHaar n).map
          ((fun A : Matrix (Fin m) (Fin n) ℝ => A * R) ∘
            (fun Q : Matrix.orthogonalGroup (Fin n) ℝ =>
              selectRows e (Q : Matrix (Fin n) (Fin n) ℝ))) := by
        rw [uniformFrameLaw, Measure.map_map hmulR hsel]
    _ = (Matrix.orthogonalHaar n).map
          ((fun Q : Matrix.orthogonalGroup (Fin n) ℝ =>
              selectRows e (Q : Matrix (Fin n) (Fin n) ℝ)) ∘
            (fun Q : Matrix.orthogonalGroup (Fin n) ℝ => Q * R')) := by
        have hfun : ((fun A : Matrix (Fin m) (Fin n) ℝ => A * R) ∘
            (fun Q : Matrix.orthogonalGroup (Fin n) ℝ =>
              selectRows e (Q : Matrix (Fin n) (Fin n) ℝ)))
            = ((fun Q : Matrix.orthogonalGroup (Fin n) ℝ =>
              selectRows e (Q : Matrix (Fin n) (Fin n) ℝ)) ∘
              (fun Q : Matrix.orthogonalGroup (Fin n) ℝ => Q * R')) := by
          funext Q
          simp only [Function.comp_apply, Submonoid.coe_mul, hR']
          exact (selectRows_mul e (Q : Matrix (Fin n) (Fin n) ℝ) R).symm
        rw [hfun]
    _ = ((Matrix.orthogonalHaar n).map (fun Q => Q * R')).map
          (fun Q : Matrix.orthogonalGroup (Fin n) ℝ =>
            selectRows e (Q : Matrix (Fin n) (Fin n) ℝ)) := by
        rw [Measure.map_map hsel hmulR']
    _ = uniformFrameLaw e := by
        rw [Matrix.orthogonalHaar_map_mul_right n R', uniformFrameLaw]

/-- **The uniform frame law satisfies `IsUniformFrameLaw`**, for injective `e`. -/
theorem isUniformFrameLaw_uniformFrameLaw {e : Fin m → Fin n} (he : Function.Injective e) :
    IsUniformFrameLaw (uniformFrameLaw e) where
  isProbabilityMeasure := isProbabilityMeasure_uniformFrameLaw e
  coisometry := coisometry_uniformFrameLaw he
  rightInvariant := rightInvariant_uniformFrameLaw e

/-- **`IsUniformFrameLaw` is satisfiable.** For every `m ≤ n` there is a measure on
`Matrix (Fin m) (Fin n) ℝ` satisfying it, the law of the first `m` rows of a Haar-random
orthogonal matrix. In particular the hypotheses of `concentration_second_moment` and
`concentration_degree_d` (which take `m + 1 = n`) can be met. -/
theorem exists_isUniformFrameLaw (m n : ℕ) (hmn : m ≤ n) :
    ∃ ν : Measure (Matrix (Fin m) (Fin n) ℝ), IsUniformFrameLaw ν :=
  ⟨uniformFrameLaw (fun i => ⟨i.1, lt_of_lt_of_le i.2 hmn⟩),
    isUniformFrameLaw_uniformFrameLaw (fun i i' h => by
      have hval : (i : ℕ) = (i' : ℕ) := by simpa using congrArg Fin.val h
      exact Fin.ext hval)⟩

end

end UniqueGames.EldanMoshkovitz
