import UniqueGames.EldanMoshkovitz.Restriction

/-!
# The restriction defect and its decomposition into Hermite levels

Theorem 6.1 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*
(ECCC TR20-093), is organised around the **restriction defect**

  `restrictionDefect d f A = (f|_V)^{≤ d} − (f^{≤ d})|_V`,

and its splitting into the **level defects** `levelDefect k f A = (f|_V)^{= k} − (f^{= k})|_V`,
one for each Hermite degree `k ≤ d`.  The paper proves its second-moment bound one degree at a
time and then takes a union bound; `restrictionDefect_eq_sum_levelDefect` and
`norm_restrictionDefect_le_sum_levelDefect` turn a per-`k` bound into a statement about the
whole degree-`≤ d` part.

The file also defines the exact-degree Hermite projections `levelProjL2 k` and the level
truncations `levelTruncMv k`, and describes the Hermite levels of a single level defect.
Restriction does not preserve Hermite degree, so the level-`k` defect has components at every
level `r ≤ k`: its top component is the difference of the two exact-`k` projections
(`levelProjL2_levelDefect`), and for `r < k` its `r`-component is minus the `r`-component of the
restricted source level (`levelProjL2_levelDefect_of_lt`).  `norm_sq_levelDefect_eq_top_add_lower`
is the resulting Parseval identity.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

noncomputable section

variable {m n : ℕ}

/-! ## The defect -/

/-- The **restriction defect** at `A`: `(f|_V)^{≤ d} − (f^{≤ d})|_V`, as an element of
`L²(γᵐ)`.  By `lowDegreeProjL2_restrict_sub_lowDegreeTrunc` it is equal to
`((f − f^{≤ d})|_V)^{≤ d}`: it is exactly the low-degree part of the restricted *high*-degree
part of `f`, and nothing else. -/
def restrictionDefect (d : ℕ) (f : (Fin n → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    (Fin m → ℝ) →₂[gaussianPi m] ℝ :=
  lowDegreeProjL2 d (hres.toLp (restrictFun A f))
    - mvL2 (restrictPoly A (lowDegreeTruncMv (n := n) d f))

/-- The defect is the low-degree part of the restricted high-degree part (a restatement of
`lowDegreeProjL2_restrict_sub_lowDegreeTrunc`). -/
theorem restrictionDefect_eq (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    restrictionDefect d f A hres
      = lowDegreeProjL2 d (hres.toLp (restrictFun A f)
          - mvL2 (restrictPoly A (lowDegreeTruncMv (n := n) d f))) :=
  lowDegreeProjL2_restrict_sub_lowDegreeTrunc d f hres

/-! ## Level decomposition of the defect

The paper's Theorem 6.1 is a statement about a **single** degree `k` (it bounds
`E_θ ‖b_k(f;θ) − b_k(f)‖²_{HS}`); Theorem 1.8 is obtained from it by applying it for every
`k ≤ d` and taking a union bound.  `lowDegreeProjL2` projects onto degree `≤ d`; this section
grades it by exact degree: the level projections `levelProjL2 k`, the level truncations
`levelTruncMv k`, the corresponding `levelDefect k`, and the two facts that make the union bound
possible —

* `restrictionDefect_eq_sum_levelDefect` : the degree-`≤ d` defect is the sum of the level
  defects for `k ≤ d`;
* `norm_restrictionDefect_le_sum_levelDefect` : hence its norm is at most the sum of theirs.

(The level defects are *not* mutually orthogonal — `(f^{=k})|_V` is a polynomial of degree `≤ k`,
not a homogeneous one — so the triangle inequality, not Pythagoras, is what applies to the
defect.  Pythagoras *does* apply to the projections themselves; that is
`norm_sq_lowDegreeProjL2_eq_sum_levels`.) -/

/-- The multi-indices of total degree **exactly** `k`. -/
def levelMultiIndexFinset (n k : ℕ) : Finset (Fin n → ℕ) :=
  (lowDegreeMultiIndexFinset n k).filter (fun α => Gaussian.multiDegree (n := n) α = k)

lemma mem_levelMultiIndexFinset_iff {k : ℕ} {α : Fin n → ℕ} :
    α ∈ levelMultiIndexFinset n k ↔ Gaussian.multiDegree (n := n) α = k := by
  classical
  constructor
  · intro hα
    exact (Finset.mem_filter.1 hα).2
  · intro hα
    refine Finset.mem_filter.2 ⟨?_, hα⟩
    exact mem_lowDegreeMultiIndexFinset_of_multiDegree_le (n := n) (d := k) hα.le

/-- The degree-`k` fibre of `lowDegreeMultiIndexFinset n d` is `levelMultiIndexFinset n k`
(for `k ≤ d`; and for `k > d` both sides are empty, which is why no hypothesis is needed). -/
lemma filter_lowDegreeMultiIndexFinset_eq_level (d k : ℕ) :
    (lowDegreeMultiIndexFinset n d).filter (fun α => Gaussian.multiDegree (n := n) α = k)
      = (levelMultiIndexFinset n k).filter (fun α => Gaussian.multiDegree (n := n) α ≤ d) := by
  classical
  ext α
  simp only [Finset.mem_filter, mem_levelMultiIndexFinset_iff]
  constructor
  · rintro ⟨hmem, hk⟩
    exact ⟨hk, multiDegree_le_of_mem_lowDegreeMultiIndexFinset (n := n) (d := d) hmem⟩
  · rintro ⟨hk, hle⟩
    exact ⟨mem_lowDegreeMultiIndexFinset_of_multiDegree_le (n := n) (d := d) hle, hk⟩

/-- Summing over `{|α| ≤ d}` is summing over the levels `k ≤ d`. -/
lemma sum_lowDegreeMultiIndexFinset_eq_sum_levels {M : Type*} [AddCommMonoid M] (d : ℕ)
    (F : (Fin n → ℕ) → M) :
    ∑ α ∈ lowDegreeMultiIndexFinset n d, F α
      = ∑ k ∈ Finset.range (d + 1), ∑ α ∈ levelMultiIndexFinset n k, F α := by
  classical
  have hmaps : ∀ α ∈ lowDegreeMultiIndexFinset n d,
      Gaussian.multiDegree (n := n) α ∈ Finset.range (d + 1) := by
    intro α hα
    exact Finset.mem_range.2
      (Nat.lt_succ_of_le (multiDegree_le_of_mem_lowDegreeMultiIndexFinset (n := n) (d := d) hα))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [filter_lowDegreeMultiIndexFinset_eq_level (n := n) d k]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  refine Finset.filter_true_of_mem (fun α hα => ?_)
  exact le_trans (le_of_eq (mem_levelMultiIndexFinset_iff.1 hα)) hkd

/-- The `L²(γⁿ)` orthogonal projection onto Hermite degree **exactly** `k`. -/
def levelProjL2 (k : ℕ) :
    ((Fin n → ℝ) →₂[gaussianPi n] ℝ) →ₗ[ℝ] ((Fin n → ℝ) →₂[gaussianPi n] ℝ) where
  toFun F :=
    ∑ α ∈ levelMultiIndexFinset n k, (⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ) • Gaussian.hermiteL2 (n := n) α
  map_add' F G := by
    classical
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c F := by
    classical
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro α _
    simp only [inner_smul_right, RingHom.id_apply, smul_smul]

lemma levelProjL2_apply (k : ℕ) (F : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    levelProjL2 (n := n) k F
      = ∑ α ∈ levelMultiIndexFinset n k,
          (⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ) • Gaussian.hermiteL2 (n := n) α := rfl

/-- The exact-`k` Hermite projection is idempotent. -/
lemma levelProjL2_idem (k : ℕ) (F : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    levelProjL2 (n := n) k (levelProjL2 (n := n) k F) = levelProjL2 (n := n) k F := by
  classical
  have hv : Orthonormal ℝ (Gaussian.hermiteL2 (n := n)) := Gaussian.hermiteL2_orthonormal (n := n)
  have hcoeff : ∀ β ∈ levelMultiIndexFinset n k,
      ⟪Gaussian.hermiteL2 (n := n) β, levelProjL2 (n := n) k F⟫_ℝ =
        ⟪Gaussian.hermiteL2 (n := n) β, F⟫_ℝ := by
    intro β hβ
    rw [levelProjL2_apply]
    simpa using
      (hv.inner_right_sum (l := fun α => ⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ)
        (s := levelMultiIndexFinset n k) (i := β) hβ)
  calc
    levelProjL2 (n := n) k (levelProjL2 (n := n) k F) =
        ∑ β ∈ levelMultiIndexFinset n k,
          (⟪Gaussian.hermiteL2 (n := n) β, levelProjL2 (n := n) k F⟫_ℝ) •
            Gaussian.hermiteL2 (n := n) β := rfl
    _ = ∑ β ∈ levelMultiIndexFinset n k,
          (⟪Gaussian.hermiteL2 (n := n) β, F⟫_ℝ) • Gaussian.hermiteL2 (n := n) β := by
      refine Finset.sum_congr rfl ?_
      intro β hβ
      rw [hcoeff β hβ]
    _ = levelProjL2 (n := n) k F := rfl

/-- **The low-degree projection is the sum of the level projections.** -/
theorem lowDegreeProjL2_eq_sum_levelProjL2 (d : ℕ) (F : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    lowDegreeProjL2 (n := n) d F = ∑ k ∈ Finset.range (d + 1), levelProjL2 (n := n) k F := by
  classical
  show (∑ α ∈ lowDegreeMultiIndexFinset n d,
      (⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ) • Gaussian.hermiteL2 (n := n) α) = _
  rw [sum_lowDegreeMultiIndexFinset_eq_sum_levels (n := n) d
    (fun α => (⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ) • Gaussian.hermiteL2 (n := n) α)]
  exact Finset.sum_congr rfl (fun k _ => rfl)

/-- Parseval at a single level. -/
lemma norm_sq_levelProjL2 (k : ℕ) (F : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    ‖levelProjL2 (n := n) k F‖ ^ 2
      = ∑ α ∈ levelMultiIndexFinset n k, (⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ) ^ 2 := by
  classical
  have hv : Orthonormal ℝ (Gaussian.hermiteL2 (n := n)) := Gaussian.hermiteL2_orthonormal (n := n)
  have h := hv.inner_sum (l₁ := fun α => ⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ)
      (l₂ := fun α => ⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ) (levelMultiIndexFinset n k)
  rw [levelProjL2_apply, ← real_inner_self_eq_norm_sq]
  simpa only [starRingEnd_apply, star_trivial, pow_two] using h

/-- **Pythagoras across the levels.** -/
theorem norm_sq_lowDegreeProjL2_eq_sum_levels (d : ℕ) (F : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    ‖lowDegreeProjL2 (n := n) d F‖ ^ 2
      = ∑ k ∈ Finset.range (d + 1), ‖levelProjL2 (n := n) k F‖ ^ 2 := by
  classical
  rw [norm_sq_lowDegreeProjL2, sum_lowDegreeMultiIndexFinset_eq_sum_levels (n := n) d
    (fun α => (⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ) ^ 2)]
  exact Finset.sum_congr rfl (fun k _ => (norm_sq_levelProjL2 (n := n) k F).symm)

/-! ### The level truncations as polynomials -/

/-- The degree-`= k` Hermite part of `f`, as a polynomial: `∑_{|α| = k} f̂(α) H_α`. -/
def levelTruncMv (k : ℕ) (f : (Fin n → ℝ) → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ levelMultiIndexFinset n k, Gaussian.hermiteCoeff (n := n) f α • hermiteNormalizedMv α

theorem totalDegree_levelTruncMv (k : ℕ) (f : (Fin n → ℝ) → ℝ) :
    (levelTruncMv (n := n) k f).totalDegree ≤ k := by
  refine MvPolynomial.totalDegree_finsetSum_le (fun α hα => ?_)
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  exact le_trans (totalDegree_hermiteNormalizedMv (n := n) α)
    (le_of_eq (mem_levelMultiIndexFinset_iff.1 hα))

/-- The degree-`k` ordinary homogeneous component of the level truncation, with the normalized
Hermite coefficients written as monomials. -/
lemma homogeneousComponent_levelTruncMv (k : ℕ) (f : (Fin n → ℝ) → ℝ) :
    MvPolynomial.homogeneousComponent k (levelTruncMv (n := n) k f) =
      ∑ α ∈ levelMultiIndexFinset n k,
        Gaussian.hermiteCoeff (n := n) f α •
          ((∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ))⁻¹ •
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1) := by
  rw [levelTruncMv]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl ?_
  intro α hα
  have hdeg : Gaussian.multiDegree (n := n) α = k := mem_levelMultiIndexFinset_iff.1 hα
  rw [← hdeg, homogeneousComponent_hermiteNormalizedMv]

theorem lowDegreeTruncMv_eq_sum_levelTruncMv (d : ℕ) (f : (Fin n → ℝ) → ℝ) :
    lowDegreeTruncMv (n := n) d f
      = ∑ k ∈ Finset.range (d + 1), levelTruncMv (n := n) k f :=
  sum_lowDegreeMultiIndexFinset_eq_sum_levels (n := n) d
    (fun α => Gaussian.hermiteCoeff (n := n) f α • hermiteNormalizedMv α)

/-! ### `mvL2` is additive

`mvL2 p = (memLp_mvEval p).toLp (mvEval p)` is additive because `mvEval` is and because
`MemLp.toLp_add` is definitional. -/

lemma mvL2_add (p q : MvPolynomial (Fin n) ℝ) : mvL2 (p + q) = mvL2 p + mvL2 q := by
  have hfun : mvEval (p + q) = mvEval p + mvEval q := by
    funext x
    simp [mvEval]
  calc mvL2 (p + q)
      = ((memLp_mvEval p).add (memLp_mvEval q)).toLp (mvEval p + mvEval q) :=
        MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (fun x => congrFun hfun x))
    _ = mvL2 p + mvL2 q := MemLp.toLp_add _ _

lemma mvL2_zero : mvL2 (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  have hfun : mvEval (0 : MvPolynomial (Fin n) ℝ) = 0 := by
    funext x
    simp [mvEval]
  calc mvL2 (0 : MvPolynomial (Fin n) ℝ)
      = (MemLp.zero : MemLp (0 : (Fin n → ℝ) → ℝ) 2 (gaussianPi n)).toLp 0 :=
        MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (fun x => congrFun hfun x))
    _ = 0 := MemLp.toLp_zero _

lemma mvL2_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin n) ℝ) :
    mvL2 (∑ i ∈ s, p i) = ∑ i ∈ s, mvL2 (p i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using mvL2_zero (n := n)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mvL2_add, ih]

/-- `restrictPoly A` is `MvPolynomial.aeval`, hence additive. -/
lemma restrictPoly_sum {ι : Type*} (A : Matrix (Fin m) (Fin n) ℝ) (s : Finset ι)
    (p : ι → MvPolynomial (Fin n) ℝ) :
    restrictPoly A (∑ i ∈ s, p i) = ∑ i ∈ s, restrictPoly A (p i) := by
  show MvPolynomial.aeval (coordForm A) (∑ i ∈ s, p i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => rfl)

/-! ### The level defects -/

/-- The **level-`k` restriction defect**: `(f|_V)^{= k} − (f^{= k})|_V`. -/
def levelDefect (k : ℕ) (f : (Fin n → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    (Fin m → ℝ) →₂[gaussianPi m] ℝ :=
  levelProjL2 k (hres.toLp (restrictFun A f))
    - mvL2 (restrictPoly A (levelTruncMv (n := n) k f))

/-- The top (degree-`k`) Hermite component of the level-`k` defect is the difference of the two
exact-`k` projections. -/
lemma levelProjL2_levelDefect (k : ℕ) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    levelProjL2 (n := m) k (levelDefect k f A hres) =
      levelProjL2 (n := m) k (hres.toLp (restrictFun A f)) -
        levelProjL2 (n := m) k
          (mvL2 (restrictPoly A (levelTruncMv (n := n) k f))) := by
  rw [levelDefect, map_sub, levelProjL2_idem]

/-! ### The lower levels of a level defect -/

/-- For `r < k`, the `r`-component of the level-`k` defect is the negative of the `r`-component
of the restricted source level `(f^{= k})|_V`.  The restriction of the source level can have
lower intrinsic Hermite components; this is the lower-leakage term that is absent from the
paper's top-component `Q_k`. -/
lemma levelProjL2_levelDefect_of_lt {r k : ℕ} (hrk : r < k)
    (f : (Fin n → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    levelProjL2 (n := m) r (levelDefect k f A hres) =
      -levelProjL2 (n := m) r
        (mvL2 (restrictPoly A (levelTruncMv (n := n) k f))) := by
  have hproj :
      levelProjL2 (n := m) r
        (levelProjL2 (n := m) k (hres.toLp (restrictFun A f))) = 0 := by
    rw [levelProjL2_apply]
    apply Finset.sum_eq_zero
    intro β hβ
    rw [levelProjL2_apply]
    rw [inner_sum]
    have hsum :
        (∑ i ∈ levelMultiIndexFinset m k,
          ⟪Gaussian.hermiteL2 (n := m) β, ⟪Gaussian.hermiteL2 (n := m) i,
            hres.toLp (restrictFun A f)⟫_ℝ • Gaussian.hermiteL2 (n := m) i⟫_ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro α hα
      have hdegβ : Gaussian.multiDegree (n := m) β = r :=
        mem_levelMultiIndexFinset_iff.1 hβ
      have hdegα : Gaussian.multiDegree (n := m) α = k :=
        mem_levelMultiIndexFinset_iff.1 hα
      have hneαβ : α ≠ β := by
        intro hab
        apply Nat.ne_of_lt hrk
        calc
          r = Gaussian.multiDegree (n := m) β := hdegβ.symm
          _ = Gaussian.multiDegree (n := m) α := congrArg (Gaussian.multiDegree (n := m)) hab.symm
          _ = k := hdegα
      have hinner :
          ⟪Gaussian.hermiteL2 (n := m) β, Gaussian.hermiteL2 (n := m) α⟫_ℝ = 0 := by
        exact (Gaussian.hermiteL2_orthonormal (n := m)).2 hneαβ.symm
      rw [real_inner_smul_right, hinner, mul_zero]
    rw [hsum, zero_smul]
  rw [levelDefect, map_sub, hproj]
  simp

/-! ### The triangular shape of restriction

Restriction lowers ordinary polynomial degree, but it does not preserve Hermite degree.  So the
level defect cannot be identified directly with the paper's `Q_k`; it is handled by a triangular
decomposition instead. The following vanishing statement records the part of that decomposition that
is exact: a restricted polynomial of degree at most `d` has no Hermite component above `d`.
-/

/-- A member of the degree-`≤ d` polynomial span has no Hermite component above `d`. -/
lemma levelProjL2_eq_zero_of_mem_lowDegreeSpan {r d : ℕ} (hdr : d < r)
    {F : (Fin m → ℝ) →₂[gaussianPi m] ℝ} (hF : F ∈ lowDegreeSpan m d) :
    levelProjL2 (n := m) r F = 0 := by
  classical
  rw [levelProjL2_apply]
  apply Finset.sum_eq_zero
  intro α hα
  have hαr : Gaussian.multiDegree (n := m) α = r :=
    mem_levelMultiIndexFinset_iff.1 hα
  have hαnot : ¬ Gaussian.multiDegree (n := m) α ≤ d := by
    rw [hαr]
    exact Nat.not_le_of_lt hdr
  have hinner : ⟪Gaussian.hermiteL2 (n := m) α, F⟫_ℝ = 0 := by
    rw [← lowDegreeProjL2_eq_self_of_mem hF]
    rw [inner_hermiteL2_lowDegreeProjL2]
    simp [hαnot]
  rw [hinner, zero_smul]

/-- The exact Hermite-`k` projection of a polynomial of ordinary degree at most `k` depends only
on its ordinary homogeneous degree-`k` component. -/
lemma levelProjL2_mvL2_eq_homogeneousComponent (k : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ k) :
    levelProjL2 (n := n) k (mvL2 p) =
      levelProjL2 (n := n) k (mvL2 (MvPolynomial.homogeneousComponent k p)) := by
  classical
  have hsum :
      (∑ i ∈ Finset.range (k + 1), MvPolynomial.homogeneousComponent i p) = p := by
    have hbase := MvPolynomial.sum_homogeneousComponent p
    have hsubset : Finset.range (p.totalDegree + 1) ⊆ Finset.range (k + 1) := by
      intro i hi
      exact Finset.mem_range.2
        (lt_of_lt_of_le (Finset.mem_range.1 hi) (Nat.succ_le_succ hp))
    have hzero : ∀ i ∈ Finset.range (k + 1),
        i ∉ Finset.range (p.totalDegree + 1) →
          MvPolynomial.homogeneousComponent i p = 0 := by
      intro i hi hnot
      apply MvPolynomial.homogeneousComponent_eq_zero
      exact Nat.lt_of_not_ge (by simpa using hnot)
    calc
      (∑ i ∈ Finset.range (k + 1), MvPolynomial.homogeneousComponent i p) =
          ∑ i ∈ Finset.range (p.totalDegree + 1),
            MvPolynomial.homogeneousComponent i p := by
        symm
        apply Finset.sum_subset hsubset
        intro i hi hnot
        exact hzero i hi hnot
      _ = p := hbase
  have hrem :
      p - MvPolynomial.homogeneousComponent k p =
        ∑ i ∈ Finset.range k, MvPolynomial.homogeneousComponent i p := by
    calc
      p - MvPolynomial.homogeneousComponent k p =
          (∑ i ∈ Finset.range (k + 1), MvPolynomial.homogeneousComponent i p) -
            MvPolynomial.homogeneousComponent k p := congrArg (fun q =>
              q - MvPolynomial.homogeneousComponent k p) hsum.symm
      _ = ∑ i ∈ Finset.range k, MvPolynomial.homogeneousComponent i p := by
        rw [Finset.sum_range_succ]
        abel
  have hzero :
      levelProjL2 (n := n) k
        (mvL2 (p - MvPolynomial.homogeneousComponent k p)) = 0 := by
    by_cases hk : k = 0
    · subst k
      rw [hrem, Finset.sum_range_zero, mvL2_zero, map_zero]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hremdeg :
          (p - MvPolynomial.homogeneousComponent k p).totalDegree ≤ k - 1 := by
        rw [hrem]
        apply MvPolynomial.totalDegree_finsetSum_le
        intro i hi
        have hil : i ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_range.1 hi)
        exact (MvPolynomial.homogeneousComponent_isHomogeneous i p).totalDegree_le.trans hil
      have hdk : k - 1 < k := Nat.sub_lt hkpos (by omega)
      exact levelProjL2_eq_zero_of_mem_lowDegreeSpan hdk
        (mvL2_mem_lowDegreeSpan hremdeg)
  have hpadd :
      p = MvPolynomial.homogeneousComponent k p +
        (p - MvPolynomial.homogeneousComponent k p) := by ring
  have hmvl2 :
      mvL2 p = mvL2 (MvPolynomial.homogeneousComponent k p) +
        mvL2 (p - MvPolynomial.homogeneousComponent k p) := by
    calc
      mvL2 p = mvL2 (MvPolynomial.homogeneousComponent k p +
          (p - MvPolynomial.homogeneousComponent k p)) := congrArg mvL2 hpadd
      _ = _ := mvL2_add _ _
  rw [hmvl2, map_add, hzero, add_zero]

/-- The restriction of `levelTruncMv k f` has no intrinsic Hermite component above `k`. -/
lemma levelProjL2_restrictPoly_levelTruncMv_eq_zero {r k : ℕ} (hkr : k < r)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) :
    levelProjL2 (n := m) r
        (mvL2 (restrictPoly A (levelTruncMv (n := n) k f))) = 0 := by
  apply levelProjL2_eq_zero_of_mem_lowDegreeSpan hkr
  apply mvL2_restrictPoly_mem_lowDegreeSpan
  exact totalDegree_levelTruncMv k f

/-- The exact-`k` projection itself is a polynomial of degree at most `k`. -/
lemma levelProjL2_mem_lowDegreeSpan (k : ℕ)
    (F : (Fin m → ℝ) →₂[gaussianPi m] ℝ) :
    levelProjL2 (n := m) k F ∈ lowDegreeSpan m k := by
  rw [levelProjL2_apply]
  apply Submodule.sum_mem
  intro α hα
  apply Submodule.smul_mem
  apply hermiteL2_mem_lowDegreeSpan
  exact (mem_levelMultiIndexFinset_iff.1 hα).le

/-- Every level defect is supported on target Hermite levels at most its source level. -/
lemma levelDefect_mem_lowDegreeSpan (k : ℕ) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    levelDefect k f A hres ∈ lowDegreeSpan m k := by
  apply Submodule.sub_mem
  · exact levelProjL2_mem_lowDegreeSpan k _
  · apply mvL2_restrictPoly_mem_lowDegreeSpan
    exact totalDegree_levelTruncMv k f

/-- Parseval for a level defect: since the level-`k` defect has degree at most `k`, its squared
norm is the sum of the squared norms of its Hermite components at levels `r ≤ k`.  Restriction
need not preserve Hermite degree, so the levels `r < k` can be nonzero. -/
theorem norm_sq_levelDefect_eq_sum_levels (k : ℕ) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ‖levelDefect k f A hres‖ ^ 2 =
      ∑ r ∈ Finset.range (k + 1),
        ‖levelProjL2 (n := m) r (levelDefect k f A hres)‖ ^ 2 := by
  have hmem := levelDefect_mem_lowDegreeSpan k f A hres
  calc
    ‖levelDefect k f A hres‖ ^ 2 =
        ‖lowDegreeProjL2 (n := m) k (levelDefect k f A hres)‖ ^ 2 := by
          rw [lowDegreeProjL2_eq_self_of_mem hmem]
    _ = ∑ r ∈ Finset.range (k + 1),
        ‖levelProjL2 (n := m) r (levelDefect k f A hres)‖ ^ 2 :=
      norm_sq_lowDegreeProjL2_eq_sum_levels k (levelDefect k f A hres)

/-- Parseval for a level defect, with the top component separated: the squared norm of the
level-`k` defect is the squared norm of its level-`k` component plus the squared norms of the
level-`r` components (`r < k`) of the restricted source level `(f^{= k})|_V`. -/
theorem norm_sq_levelDefect_eq_top_add_lower (k : ℕ) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ‖levelDefect k f A hres‖ ^ 2 =
      ‖levelProjL2 (n := m) k (levelDefect k f A hres)‖ ^ 2 +
        ∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2 := by
  rw [norm_sq_levelDefect_eq_sum_levels, Finset.sum_range_succ]
  have hlow :
      ∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r (levelDefect k f A hres)‖ ^ 2 =
        ∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [levelProjL2_levelDefect_of_lt (Finset.mem_range.1 hr) f A hres]
    rw [norm_neg]
  rw [hlow]
  ring

/-- **The degree-`≤ d` defect is the sum of the level defects.** -/
theorem restrictionDefect_eq_sum_levelDefect (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    restrictionDefect d f A hres
      = ∑ k ∈ Finset.range (d + 1), levelDefect k f A hres := by
  classical
  show lowDegreeProjL2 d (hres.toLp (restrictFun A f))
      - mvL2 (restrictPoly A (lowDegreeTruncMv (n := n) d f))
    = ∑ k ∈ Finset.range (d + 1),
        (levelProjL2 k (hres.toLp (restrictFun A f))
          - mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))
  rw [Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact lowDegreeProjL2_eq_sum_levelProjL2 (n := m) d (hres.toLp (restrictFun A f))
  · rw [lowDegreeTruncMv_eq_sum_levelTruncMv (n := n) d f, restrictPoly_sum, mvL2_sum]

/-- **The union-bound step**: the norm of the degree-`≤ d` defect is at most the sum of the
norms of the level defects.  Combined with a per-level version of Theorem 6.1 this is what
yields Theorem 1.8 for the whole degree-`≤ d` part. -/
theorem norm_restrictionDefect_le_sum_levelDefect (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ‖restrictionDefect d f A hres‖
      ≤ ∑ k ∈ Finset.range (d + 1), ‖levelDefect k f A hres‖ := by
  rw [restrictionDefect_eq_sum_levelDefect]
  exact norm_sum_le _ _

end

end UniqueGames.EldanMoshkovitz
