import Boolean.PBiased.ExtendedJunta
import UniqueGames.KMS.BiasedLongCode.FriedgutRounding
import Mathlib.Tactic

/-!
# KMS: covariance of influences and juntas under alphabet permutations

In the transitive-game argument of Khot–Minzer–Safra (KMS), the families attached to clouds joined
by 1-to-1 constraints agree up to a permutation of the common alphabet. This file defines the
induced action of a permutation on the Boolean cube and proves that coordinate influences,
average sensitivity, extended juntas and the threshold families commute with it. The last
theorem, `exists_equivariant_trace_data`, uses this to choose junta and trace data consistently
along a family of clouds that are permutation images of one cloud.
-/

open scoped BigOperators
open BigOperators Finset

namespace UniqueGames.KMS
namespace TransitiveColoring
open Boolean

open RussoMargulis
open FriedgutRounding

noncomputable section

/-- The Boolean-cube action induced by a permutation of color coordinates. -/
def permuteCube {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Boolean.BooleanCube n ≃ Boolean.BooleanCube n where
  toFun x := fun i => x (σ.symm i)
  invFun x := fun i => x (σ i)
  left_inv x := by
    funext i
    simp
  right_inv x := by
    funext i
    simp

@[simp] lemma permuteCube_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Boolean.BooleanCube n) (i : Fin n) :
    permuteCube σ x i = x (σ.symm i) := rfl

/-- The image of a family of points of the cube under the action `permuteCube σ`. -/
def permuteFamily {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (Boolean.BooleanCube n)) : Finset (Boolean.BooleanCube n) :=
  F.map (permuteCube σ).toEmbedding

lemma mem_image_perm_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (J : Finset (Fin n)) (i : Fin n) :
    i ∈ J.image σ ↔ σ.symm i ∈ J := by
  constructor
  · intro hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
    have hsymm : σ.symm i = j := by
      rw [← hji]
      simp
    simpa [hsymm] using hj
  · intro hi
    exact Finset.mem_image.mpr ⟨σ.symm i, hi, by simp⟩

/-- The bijection `i ↦ σ i` from the coordinates in `J` to the coordinates in `σ(J)`. -/
def insidePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n)) :
    cubeInsideIndex n J ≃ cubeInsideIndex n (J.image σ) where
  toFun i := ⟨σ i, by
    exact (mem_image_perm_iff σ J (σ i)).2 (by simp)⟩
  invFun i := ⟨σ.symm i, by
    exact (mem_image_perm_iff σ J i).1 i.property⟩
  left_inv i := by
    apply Subtype.ext
    simp
  right_inv i := by
    apply Subtype.ext
    simp

/-- The bijection `i ↦ σ i` from the coordinates outside `J` to the coordinates outside `σ(J)`. -/
def outsidePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n)) :
    cubeOutsideIndex n J ≃ cubeOutsideIndex n (J.image σ) where
  toFun i := ⟨σ i, by
    intro hi
    exact i.property (by
      simpa using (mem_image_perm_iff σ J (σ i)).1 hi)⟩
  invFun i := ⟨σ.symm i, by
    intro hi
    exact i.property ((mem_image_perm_iff σ J i).2 hi)⟩
  left_inv i := by
    apply Subtype.ext
    simp
  right_inv i := by
    apply Subtype.ext
    simp

/-- Boolean functions on `α` transported to Boolean functions on `β` along `e`. -/
def boolArrow {α β : Type*} (e : α ≃ β) :
    (α → Bool) ≃ (β → Bool) :=
  Equiv.arrowCongr e (Equiv.refl Bool)

/-- The action of `σ` on the split cube `{0,1}^J × {0,1}^{[n] ∖ J}`, mapping it to the split cube
for `σ(J)`. -/
def splitPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n)) :
    ((cubeInsideIndex n J → Bool) × (cubeOutsideIndex n J → Bool)) ≃
      ((cubeInsideIndex n (J.image σ) → Bool) ×
        (cubeOutsideIndex n (J.image σ) → Bool)) :=
  Equiv.prodCongr (boolArrow (insidePerm σ J))
    (boolArrow (outsidePerm σ J))

lemma cubeSplitEquiv_permute {n : ℕ} (σ : Equiv.Perm (Fin n))
    (J : Finset (Fin n)) (x : Boolean.BooleanCube n) :
    cubeSplitEquiv n (J.image σ) (permuteCube σ x) =
      splitPerm σ J (cubeSplitEquiv n J x) := by
  apply (cubeSplitEquiv n (J.image σ)).symm.injective
  rw [(cubeSplitEquiv n (J.image σ)).symm_apply_apply]
  funext i
  by_cases hi : i ∈ J.image σ
  · have hiJ : σ.symm i ∈ J := (mem_image_perm_iff σ J i).1 hi
    rw [cubeSplitEquiv_symm_apply_mem n (J.image σ)
      (a := (splitPerm σ J (cubeSplitEquiv n J x)).1)
      (b := (splitPerm σ J (cubeSplitEquiv n J x)).2) i hi]
    change x (σ.symm i) = _
    simpa [splitPerm, boolArrow, insidePerm] using
      (cubeSplitEquiv_symm_apply_mem n J
        (a := (cubeSplitEquiv n J x).1)
        (b := (cubeSplitEquiv n J x).2) (σ.symm i) hiJ)
  · have hiJ : σ.symm i ∉ J := by
      intro h
      exact hi ((mem_image_perm_iff σ J i).2 h)
    rw [cubeSplitEquiv_symm_apply_not_mem n (J.image σ)
      (a := (splitPerm σ J (cubeSplitEquiv n J x)).1)
      (b := (splitPerm σ J (cubeSplitEquiv n J x)).2) i hi]
    change x (σ.symm i) = _
    simpa [splitPerm, boolArrow, outsidePerm] using
      (cubeSplitEquiv_symm_apply_not_mem n J
        (a := (cubeSplitEquiv n J x).1)
        (b := (cubeSplitEquiv n J x).2) (σ.symm i) hiJ)

lemma cubeSplitFamily_permute {n : ℕ} (σ : Equiv.Perm (Fin n))
    (J : Finset (Fin n)) (F : Finset (Boolean.BooleanCube n)) :
    cubeSplitFamily n (J.image σ) (permuteFamily σ F) =
      (cubeSplitFamily n J F).map (splitPerm σ J).toEmbedding := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, hzy⟩ := Finset.mem_map.mp hz
    obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp hy
    have hxy' : permuteCube σ x = y := by simpa using hxy
    have hzy' : cubeSplitEquiv n (J.image σ) y = z := by
      simpa using hzy
    apply Finset.mem_map.mpr
    refine ⟨cubeSplitEquiv n J x, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    · calc
        splitPerm σ J (cubeSplitEquiv n J x) =
            cubeSplitEquiv n (J.image σ) (permuteCube σ x) :=
          (cubeSplitEquiv_permute σ J x).symm
        _ = cubeSplitEquiv n (J.image σ) y := by rw [hxy']
        _ = z := hzy'
  · intro hz
    obtain ⟨z₀, hz₀, hzz₀⟩ := Finset.mem_map.mp hz
    obtain ⟨x, hx, hxz₀⟩ := Finset.mem_map.mp hz₀
    have hxz₀' : cubeSplitEquiv n J x = z₀ := by
      simpa using hxz₀
    have hzz₀' : splitPerm σ J z₀ = z := by
      simpa using hzz₀
    apply Finset.mem_map.mpr
    refine ⟨permuteCube σ x, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    · calc
        cubeSplitEquiv n (J.image σ) (permuteCube σ x) =
            splitPerm σ J (cubeSplitEquiv n J x) :=
          cubeSplitEquiv_permute σ J x
        _ = splitPerm σ J z₀ := by rw [hxz₀']
        _ = z := hzz₀'

lemma cubeOutsideWeight_permute {n : ℕ} (σ : Equiv.Perm (Fin n))
    (J : Finset (Fin n)) (q : ℝ)
    (b : cubeOutsideIndex n J → Bool) :
    cubeOutsideWeight n (J.image σ) q
        ((boolArrow (outsidePerm σ J)) b) =
      cubeOutsideWeight n J q b := by
  unfold cubeOutsideWeight cubeBitWeight
  refine Fintype.prod_equiv (outsidePerm σ J).symm
    (fun i' : cubeOutsideIndex n (J.image σ) =>
      if (boolArrow (outsidePerm σ J) b) i' then q else 1 - q)
    (fun i : cubeOutsideIndex n J => if b i then q else 1 - q) ?_
  intro i'
  simp [boolArrow]

lemma cubeSplitFamilyBack_permute {n : ℕ} (σ : Equiv.Perm (Fin n))
    (J : Finset (Fin n))
    (T : Finset ((cubeInsideIndex n J → Bool) ×
      (cubeOutsideIndex n J → Bool))) :
    cubeSplitFamilyBack n (J.image σ)
        (T.map (splitPerm σ J).toEmbedding) =
      (cubeSplitFamilyBack n J T).map (permuteCube σ).toEmbedding := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨z₀, hz₀, hzz₀⟩ := Finset.mem_map.mp hz
    obtain ⟨z₁, hz₁, hz₀₁⟩ := Finset.mem_map.mp hz₀
    have hzz₀' : (cubeSplitEquiv n (J.image σ)).symm z₀ = z := by
      simpa using hzz₀
    have hz₀₁' : splitPerm σ J z₁ = z₀ := by
      simpa using hz₀₁
    apply Finset.mem_map.mpr
    refine ⟨(cubeSplitEquiv n J).symm z₁, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨z₁, hz₁, rfl⟩
    · have hback : cubeSplitEquiv n (J.image σ) z = z₀ := by
        rw [← hzz₀']
        simp
      have htarget : permuteCube σ ((cubeSplitEquiv n J).symm z₁) = z := by
        apply (cubeSplitEquiv n (J.image σ)).injective
        rw [cubeSplitEquiv_permute]
        simp only [Equiv.apply_symm_apply]
        rw [hback, hz₀₁']
      exact htarget
  · intro hz
    obtain ⟨y, hy, hzy⟩ := Finset.mem_map.mp hz
    obtain ⟨z₁, hz₁, hzy₁⟩ := Finset.mem_map.mp hy
    have hzy' : permuteCube σ y = z := by simpa using hzy
    have hzy₁' : (cubeSplitEquiv n J).symm z₁ = y := by
      simpa using hzy₁
    apply Finset.mem_map.mpr
    refine ⟨splitPerm σ J z₁, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨z₁, hz₁, rfl⟩
    · have htarget : cubeSplitEquiv n (J.image σ) z =
          splitPerm σ J z₁ := by
        rw [← hzy']
        rw [cubeSplitEquiv_permute]
        rw [← hzy₁']
        simp
      have htarget' := congrArg (cubeSplitEquiv n (J.image σ)).symm htarget
      simpa using htarget'.symm

lemma mem_permuteFamily_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (Boolean.BooleanCube n)) (x : Boolean.BooleanCube n) :
    permuteCube σ x ∈ permuteFamily σ F ↔ x ∈ F := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp hx
    have hyx : y = x := (permuteCube σ).injective hxy
    simpa [hyx] using hy
  · intro hx
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩

lemma permuteCube_flipCoord {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin n) (x : Boolean.BooleanCube n) :
    permuteCube σ (Boolean.flipCoord i x) =
      Boolean.flipCoord (σ i) (permuteCube σ x) := by
  funext j
  by_cases hji : j = σ i
  · subst j
    simp [permuteCube, Boolean.flipCoord]
  · have hsymi : σ.symm j ≠ i := by
      intro h
      apply hji
      rw [← σ.apply_symm_apply j, h]
    simp [permuteCube, Boolean.flipCoord, hji, hsymi]

lemma exactlyOneMembership_permute {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (Boolean.BooleanCube n)) (i : Fin n)
    (x : Boolean.BooleanCube n) :
    RussoMargulis.exactlyOneMembership (permuteFamily σ F)
        (permuteCube σ x)
        (Boolean.flipCoord (σ i) (permuteCube σ x)) ↔
      RussoMargulis.exactlyOneMembership F x (Boolean.flipCoord i x) := by
  rw [← permuteCube_flipCoord σ i x]
  simp only [RussoMargulis.exactlyOneMembership,
    mem_permuteFamily_iff]

lemma cubeWeight_permute {n : ℕ} (σ : Equiv.Perm (Fin n))
    (q : ℝ) (x : Boolean.BooleanCube n) :
    Boolean.MultilinearPoly.cubeWeight n q (permuteCube σ x) =
      Boolean.MultilinearPoly.cubeWeight n q x := by
  unfold Boolean.MultilinearPoly.cubeWeight
  exact Fintype.prod_equiv σ.symm
    (fun i : Fin n => if x (σ.symm i) then q else 1 - q)
    (fun i : Fin n => if x i then q else 1 - q) (by
      intro i
      rfl)

/-- Coordinate influence is transported along the matching permutation. -/
theorem coordinateInfluence_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (q : ℝ) (F : Finset (Boolean.BooleanCube n)) (i : Fin n) :
    coordinateInfluence n q (permuteFamily σ F) (σ i) =
      coordinateInfluence n q F i := by
  classical
  unfold coordinateInfluence
  refine Fintype.sum_equiv (permuteCube σ.symm)
    (fun x : Boolean.BooleanCube n =>
      if exactlyOneMembership (permuteFamily σ F) x
          (Boolean.flipCoord (σ i) x) then
        Boolean.MultilinearPoly.cubeWeight n q x else 0)
    (fun x : Boolean.BooleanCube n =>
      if exactlyOneMembership F x (Boolean.flipCoord i x) then
        Boolean.MultilinearPoly.cubeWeight n q x else 0) ?_
  intro x
  let y := permuteCube σ.symm x
  have hxy : permuteCube σ y = x := by
    funext j
    simp [y, permuteCube]
  have hmem : exactlyOneMembership (permuteFamily σ F) x
      (Boolean.flipCoord (σ i) x) ↔
      exactlyOneMembership F y (Boolean.flipCoord i y) := by
    simpa [hxy] using exactlyOneMembership_permute σ F i y
  have hweight : Boolean.MultilinearPoly.cubeWeight n q x =
      Boolean.MultilinearPoly.cubeWeight n q y := by
    simpa [hxy] using cubeWeight_permute σ q y
  change (if exactlyOneMembership (permuteFamily σ F)
      x (Boolean.flipCoord (σ i) x) then
        Boolean.MultilinearPoly.cubeWeight n q x else 0) =
    (if exactlyOneMembership F y (Boolean.flipCoord i y) then
        Boolean.MultilinearPoly.cubeWeight n q y else 0)
  rw [hmem, hweight]

/-- Average sensitivity is invariant under permuting the coordinates. -/
theorem averageSensitivity_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (q : ℝ) (F : Finset (Boolean.BooleanCube n)) :
    averageSensitivity n q (permuteFamily σ F) =
      averageSensitivity n q F := by
  classical
  unfold averageSensitivity
  refine Fintype.sum_equiv σ.symm
    (fun i : Fin n => coordinateInfluence n q (permuteFamily σ F) i)
    (fun i : Fin n => coordinateInfluence n q F i) ?_
  intro i
  simpa using coordinateInfluence_perm σ q F (σ.symm i)

lemma image_highInfluence_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (q τ : ℝ) (F : Finset (Boolean.BooleanCube n)) :
    (Finset.univ.filter (fun i =>
      τ ≤ coordinateInfluence n q F i)).image σ =
      Finset.univ.filter (fun i =>
      τ ≤ coordinateInfluence n q (permuteFamily σ F) i) := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [coordinateInfluence_perm σ q F j]
    exact Finset.mem_filter.mp hj |>.2
  · intro hi
    have hi' := Finset.mem_filter.mp hi |>.2
    refine Finset.mem_image.mpr ⟨σ.symm i, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← coordinateInfluence_perm σ q F (σ.symm i)]
      simpa using hi'
    · simp

/-- The extended junta of the permuted family at the permuted set `σ(J)` is the image under `σ`
of the extended junta of `F` at `J`. -/
theorem extendedJunta_perm_image_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (q τ : ℝ) (F : Finset (Boolean.BooleanCube n))
    (J : Finset (Fin n)) :
    (extendedJunta n q (permuteFamily σ F) (J.image σ) τ) =
      (extendedJunta n q F J τ).image σ := by
  classical
  unfold extendedJunta
  rw [Finset.image_union, image_highInfluence_eq]

lemma productFamily_mem_map_iff
    {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β']
    (eα : α ≃ α') (eβ : β ≃ β')
    (F : Finset (α × β)) (a' : α') (b' : β') :
    (a', b') ∈ F.map (Equiv.prodCongr eα eβ).toEmbedding ↔
      (eα.symm a', eβ.symm b') ∈ F := by
  classical
  constructor
  · intro h
    obtain ⟨z, hz, hmap⟩ := Finset.mem_map.mp h
    have hα : z.1 = eα.symm a' := by
      calc
        z.1 = eα.symm (eα z.1) := by simp
        _ = eα.symm a' := by
          rw [show eα z.1 = a' by
            simpa [Equiv.prodCongr] using congrArg Prod.fst hmap]
    have hβ : z.2 = eβ.symm b' := by
      calc
        z.2 = eβ.symm (eβ z.2) := by simp
        _ = eβ.symm b' := by
          rw [show eβ z.2 = b' by
            simpa [Equiv.prodCongr] using congrArg Prod.snd hmap]
    have hzpair : (z.1, z.2) ∈ F := by simpa using hz
    simpa [hα, hβ] using hzpair
  · intro h
    apply Finset.mem_map.mpr
    refine ⟨(eα.symm a', eβ.symm b'), h, ?_⟩
    simp [Equiv.prodCongr]

lemma extensionMass_map_equiv
    {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] [DecidableEq α] [DecidableEq α']
    [DecidableEq β] [DecidableEq β']
    (eα : α ≃ α') (eβ : β ≃ β')
    (w : β → ℝ) (w' : β' → ℝ)
    (F : Finset (α × β))
    (hweight : ∀ b' : β', w' b' = w (eβ.symm b')) (a : α) :
    extensionMass w' (F.map (Equiv.prodCongr eα eβ).toEmbedding) (eα a) =
      extensionMass w F a := by
  classical
  unfold extensionMass
  refine Fintype.sum_equiv eβ.symm
    (fun b' : β' =>
      productIndicator
        (F.map (Equiv.prodCongr eα eβ).toEmbedding) (eα a, b') * w' b')
    (fun b : β => productIndicator F (a, b) * w b) ?_
  intro b'
  have hmem := productFamily_mem_map_iff eα eβ F (eα a) b'
  rw [hweight b']
  by_cases hF : (a, eβ.symm b') ∈ F
  · have hF0 : (eα.symm (eα a), eβ.symm b') ∈ F := by
      simpa using hF
    have hF' : (eα a, b') ∈
        F.map (Equiv.prodCongr eα eβ).toEmbedding := hmem.mpr hF0
    simp only [productIndicator, hF', hF, ite_true]
  · have hF' : (eα a, b') ∉
        F.map (Equiv.prodCongr eα eβ).toEmbedding := by
      intro h'
      have hF0 := hmem.mp h'
      exact hF (by simpa using hF0)
    simp only [productIndicator, hF', hF, ite_false]

/-- Threshold families commute with relabelling both factors of a product by equivalences that
preserve the weights of the second factor. -/
theorem thresholdFamily_map_equiv
    {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] [DecidableEq α] [DecidableEq α']
    [DecidableEq β] [DecidableEq β']
    (eα : α ≃ α') (eβ : β ≃ β')
    (w : β → ℝ) (w' : β' → ℝ)
    (F : Finset (α × β)) (θ : ℝ)
    (hweight : ∀ b' : β', w' b' = w (eβ.symm b')) :
    thresholdFamily w'
        (F.map (Equiv.prodCongr eα eβ).toEmbedding) θ =
      (thresholdFamily w F θ).map (Equiv.prodCongr eα eβ).toEmbedding := by
  classical
  ext z
  rcases z with ⟨a', b'⟩
  constructor
  · intro hz
    have hmass := (thresholdFamily_mem w'
      (F.map (Equiv.prodCongr eα eβ).toEmbedding) θ a' b').1 hz
    have hmass' := extensionMass_map_equiv eα eβ w w' F hweight (eα.symm a')
    rw [eα.apply_symm_apply] at hmass'
    apply Finset.mem_map.mpr
    refine ⟨(eα.symm a', eβ.symm b'), ?_, ?_⟩
    · exact (thresholdFamily_mem w F θ (eα.symm a')
        (eβ.symm b')).2 (hmass' ▸ hmass)
    · simp [Equiv.prodCongr]
  · intro hz
    obtain ⟨z₀, hz₀, hmap⟩ := Finset.mem_map.mp hz
    rcases z₀ with ⟨a, b⟩
    have hmass := (thresholdFamily_mem w F θ a b).1 hz₀
    have hmass' := extensionMass_map_equiv eα eβ w w' F hweight a
    have htarget : θ < extensionMass w'
        (F.map (Equiv.prodCongr eα eβ).toEmbedding) (eα a) :=
      hmass' ▸ hmass
    rw [← hmap]
    exact (thresholdFamily_mem w'
      (F.map (Equiv.prodCongr eα eβ).toEmbedding) θ (eα a) (eβ b)).2
      htarget

/-- The threshold family of the permuted family at `σ(J)` is the image under `permuteCube σ` of
the threshold family of `F` at `J`. -/
theorem cubeThresholdFamily_permute {n : ℕ} (σ : Equiv.Perm (Fin n))
    (J : Finset (Fin n)) (q : ℝ)
    (F : Finset (Boolean.BooleanCube n)) (θ : ℝ) :
    cubeThresholdFamily n (J.image σ) q (permuteFamily σ F) θ =
      (cubeThresholdFamily n J q F θ).map (permuteCube σ).toEmbedding := by
  classical
  have hweight : ∀ b' : cubeOutsideIndex n (J.image σ) → Bool,
      cubeOutsideWeight n (J.image σ) q b' =
        cubeOutsideWeight n J q ((boolArrow (outsidePerm σ J)).symm b') := by
    intro b'
    let b := (boolArrow (outsidePerm σ J)).symm b'
    have h := cubeOutsideWeight_permute σ J q b
    simpa [b] using h
  have hthreshold := thresholdFamily_map_equiv
    (boolArrow (insidePerm σ J)) (boolArrow (outsidePerm σ J))
    (cubeOutsideWeight n J q)
    (cubeOutsideWeight n (J.image σ) q)
    (cubeSplitFamily n J F) θ hweight
  calc
    cubeThresholdFamily n (J.image σ) q (permuteFamily σ F) θ =
        cubeSplitFamilyBack n (J.image σ)
          (thresholdFamily (cubeOutsideWeight n (J.image σ) q)
            (cubeSplitFamily n (J.image σ) (permuteFamily σ F)) θ) := rfl
    _ = cubeSplitFamilyBack n (J.image σ)
          (thresholdFamily (cubeOutsideWeight n (J.image σ) q)
            ((cubeSplitFamily n J F).map (splitPerm σ J).toEmbedding) θ) := by
      rw [cubeSplitFamily_permute]
    _ = cubeSplitFamilyBack n (J.image σ)
          ((thresholdFamily (cubeOutsideWeight n J q)
            (cubeSplitFamily n J F) θ).map (splitPerm σ J).toEmbedding) := by
      rw [show splitPerm σ J =
        Equiv.prodCongr (boolArrow (insidePerm σ J))
          (boolArrow (outsidePerm σ J)) from rfl]
      rw [hthreshold]
    _ = (cubeSplitFamilyBack n J
          (thresholdFamily (cubeOutsideWeight n J q)
            (cubeSplitFamily n J F) θ)).map (permuteCube σ).toEmbedding :=
      cubeSplitFamilyBack_permute σ J _
    _ = (cubeThresholdFamily n J q F θ).map (permuteCube σ).toEmbedding := rfl

/-- Equivariant choice of trace data: if every family `F x` is the image of `F x₀` under
`permuteFamily (σ x)` and `a₀` lies in the `3/4`-threshold family of `F x₀` at `J₀`, then the sets
`J x = σ x (J₀)` and points `a x = permuteCube (σ x) a₀` satisfy, for every `x`: `a x` lies in the
`3/4`-threshold family of `F x` at `J x`, `J x` has the size of `J₀`, and the extended junta of
`F x` at `J x` is the `σ x`-image of the extended junta of `F x₀` at `J₀`. -/
theorem exists_equivariant_trace_data
    {α : Type*} {n : ℕ} (x₀ : α) (q τ : ℝ)
    (σ : α → Equiv.Perm (Fin n))
    (F : α → Finset (Boolean.BooleanCube n))
    (J₀ : Finset (Fin n)) (a₀ : Boolean.BooleanCube n)
    (hfamily : ∀ x, F x = permuteFamily (σ x) (F x₀))
    (ha₀ : a₀ ∈ cubeThresholdFamily n J₀ q (F x₀) (3 / 4 : ℝ)) :
    ∃ J : α → Finset (Fin n), ∃ a : α → Boolean.BooleanCube n,
      (∀ x, J x = J₀.image (σ x)) ∧
      (∀ x, a x = permuteCube (σ x) a₀) ∧
      (∀ x, a x ∈ cubeThresholdFamily n (J x) q (F x) (3 / 4 : ℝ)) ∧
      (∀ x, (J x).card = J₀.card) ∧
      (∀ x, extendedJunta n q (F x) (J x) τ =
        (extendedJunta n q (F x₀) J₀ τ).image (σ x)) := by
  refine ⟨fun x => J₀.image (σ x), fun x => permuteCube (σ x) a₀, ?_⟩
  refine ⟨fun x => rfl, fun x => rfl, ?_, ?_, ?_⟩
  · intro x
    have htransport := cubeThresholdFamily_permute (σ x) J₀ q (F x₀)
      (3 / 4 : ℝ)
    have hmem : permuteCube (σ x) a₀ ∈
        (cubeThresholdFamily n J₀ q (F x₀) (3 / 4 : ℝ)).map
          (permuteCube (σ x)).toEmbedding :=
      Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩
    rw [← htransport] at hmem
    rw [hfamily x]
    exact hmem
  · intro x
    exact Finset.card_image_of_injective J₀ (σ x).injective
  · intro x
    rw [hfamily x]
    exact extendedJunta_perm_image_eq (σ x) q τ (F x₀) J₀

end
end TransitiveColoring
end UniqueGames.KMS
