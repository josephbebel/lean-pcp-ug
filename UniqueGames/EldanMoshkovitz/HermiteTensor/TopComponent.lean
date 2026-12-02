import UniqueGames.EldanMoshkovitz.HermiteTensor.CoIsometry
import UniqueGames.EldanMoshkovitz.LevelDecomposition

/-!
# The top component of a restricted Hermite level

The coefficient identity for the top-level part of the restriction defect in Theorem 6.1 of
Eldan–Moshkovitz (ECCC TR20-093).  For a co-isometry `A`, the degree-`k` barycenter of the
restricted polynomial `restrictPoly A (levelTruncMv k f)` is the contraction
`applyRectTensor A (barycenter k f)` of the barycenter of `f` against the rows of `A`
(`barycenter_restrictPoly_levelTruncMv_eq_applyRectTensor`).  By Parseval, the level-`k`
component of `levelDefect k f A` then has squared norm
`(1/k!) ∑_J (b_k(f|_V)_J - (A · b_k(f))_J)²`.

Restricting a Hermite level is not homogeneous: the restriction of `f^{=k}` can have components
at lower Hermite levels.  Only the ordinary homogeneous degree-`k` component is transported
through the restriction, and the barycenter is recovered from it by Hermite orthogonality.
-/

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

variable {k n : ℕ}

lemma pow_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ℝ) (f : ι → ℕ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add, ih]

lemma prod_multIdx (I : Fin k → Fin n) (g : Fin n → ℝ) :
    (∏ i : Fin n, g i ^ multIdx I i) = ∏ j : Fin k, g (I j) := by
  classical
  unfold multIdx
  calc
    (∏ i : Fin n, g i ^ ∑ j : Fin k, if I j = i then 1 else 0) =
        ∏ i : Fin n, ∏ j : Fin k, g i ^ (if I j = i then 1 else 0) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact pow_sum_finset Finset.univ (g i) (fun j : Fin k =>
        if I j = i then 1 else 0)
    _ = ∏ j : Fin k, ∏ i : Fin n, g i ^ (if I j = i then 1 else 0) := by
      rw [Finset.prod_comm]
    _ = ∏ j : Fin k, g (I j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp

/-- The polynomial `∑_J (∏_j A_{J_j, I_j}) H_{multIdx J}` on `ℝᵐ`.  Its degree-`k` homogeneous
component equals that of the restriction of the Hermite polynomial `H_{multIdx I}`
(`homogeneousComponent_restrict_hermite_tuple_rect`). -/
def tensorPolyRect {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k → Fin n) : MvPolynomial (Fin m) ℝ :=
  ∑ J : Fin k → Fin m,
    (∏ j : Fin k, A (J j) (I j)) • hermiteMv (multIdx J)

lemma restrictPoly_monomial_tuple_rect {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin k → Fin n) :
    restrictPoly A (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (multIdx I)) 1) =
      ∑ J : Fin k → Fin m,
        (∏ j : Fin k, A (J j) (I j)) •
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (multIdx J)) 1 := by
  apply MvPolynomial.funext
  intro x
  simp only [restrictPoly, MvPolynomial.aeval_monomial, map_one, one_mul, map_sum]
  have hleft :
      (MvPolynomial.eval x)
          ((Finsupp.equivFunOnFinite.symm (multIdx I)).prod
            (fun i e => (coordForm A i) ^ e)) =
        ∏ i : Fin n, (MvPolynomial.eval x (coordForm A i)) ^ multIdx I i := by
    let u := Finsupp.equivFunOnFinite.symm (multIdx I)
    have hsupp : u.support ⊆ (Finset.univ : Finset (Fin n)) := by simp
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (coordForm A i) ^ (0 : ℕ) = 1 := by
      intro i hi
      simp
    rw [show u.prod (fun i e => (coordForm A i) ^ e) =
        ∏ i : Fin n, (coordForm A i) ^ u i by
      exact Finsupp.prod_of_support_subset u hsupp
        (fun i e => (coordForm A i) ^ e) hzero]
    simp only [map_prod, map_pow]
    have hu : ∀ i : Fin n, u i = multIdx I i := by
      intro i
      rfl
    simp_rw [hu]
  have hright :
      (∑ J : Fin k → Fin m,
        (MvPolynomial.eval x)
          ((∏ j : Fin k, A (J j) (I j)) •
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (multIdx J)) 1)) =
        ∑ J : Fin k → Fin m,
          (∏ j : Fin k, A (J j) (I j)) *
            (∏ i : Fin m, x i ^ multIdx J i) := by
    apply Finset.sum_congr rfl
    intro J hJ
    rw [MvPolynomial.smul_eval, MvPolynomial.eval_monomial]
    simp only [one_mul]
    let u := Finsupp.equivFunOnFinite.symm (multIdx J)
    have hsupp : u.support ⊆ (Finset.univ : Finset (Fin m)) := by simp
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        x i ^ (0 : ℕ) = 1 := by
      intro i hi
      simp
    rw [show u.prod (fun i e => (x i) ^ e) =
        ∏ i : Fin m, (x i) ^ u i by
      exact Finsupp.prod_of_support_subset u hsupp
        (fun i e => (x i) ^ e) hzero]
    have hu : ∀ i : Fin m, u i = multIdx J i := by
      intro i
      rfl
    simp_rw [hu]
  calc
    (MvPolynomial.eval x)
          ((Finsupp.equivFunOnFinite.symm (multIdx I)).prod
            (fun i e => (coordForm A i) ^ e)) =
        ∏ i : Fin n, (MvPolynomial.eval x (coordForm A i)) ^ multIdx I i := hleft
    _ = ∏ i : Fin n, (∑ a : Fin m, A a i * x a) ^ multIdx I i := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [eval_coordForm, embed_apply]
    _ = ∏ j : Fin k, ∑ a : Fin m, A a (I j) * x a := by
      exact prod_multIdx I (fun i => ∑ a : Fin m, A a i * x a)
    _ = ∑ J : Fin k → Fin m, ∏ j : Fin k, A (J j) (I j) * x (J j) := by
      symm
      exact sum_prod_over_pi (fun j a => A a (I j) * x a)
    _ = ∑ J : Fin k → Fin m,
          (∏ j : Fin k, A (J j) (I j)) *
            (∏ i : Fin m, x i ^ multIdx J i) := by
      apply Finset.sum_congr rfl
      intro J hJ
      rw [prod_multIdx]
      rw [Finset.prod_mul_distrib]
    _ = _ := hright.symm

lemma homogeneousComponent_restrict_hermite_tuple_rect {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin k → Fin n) :
    MvPolynomial.homogeneousComponent k
        (restrictPoly A (hermiteMv (multIdx I))) =
      MvPolynomial.homogeneousComponent k (tensorPolyRect A I) := by
  rw [homogeneousComponent_restrictPoly]
  have htopI : MvPolynomial.homogeneousComponent k (hermiteMv (multIdx I)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (multIdx I)) 1 := by
    simpa only [multiDegree_multIdx] using
      (homogeneousComponent_hermiteMv (n := n) (multIdx I))
  rw [htopI]
  rw [restrictPoly_monomial_tuple_rect]
  simp only [tensorPolyRect, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro J hJ
  have htopJ : MvPolynomial.homogeneousComponent k (hermiteMv (multIdx J)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (multIdx J)) 1 := by
    simpa only [multiDegree_multIdx] using
      (homogeneousComponent_hermiteMv (n := m) (multIdx J))
  rw [htopJ]

lemma inner_levelProj_eq (α : Fin n → ℕ) (F : (Fin n → ℝ) →₂[gaussianPi n] ℝ)
    (hα : Gaussian.multiDegree (n := n) α = k) :
    ⟪Gaussian.hermiteL2 (n := n) α, levelProjL2 (n := n) k F⟫_ℝ =
      ⟪Gaussian.hermiteL2 (n := n) α, F⟫_ℝ := by
  classical
  have hmem : α ∈ levelMultiIndexFinset n k :=
    mem_levelMultiIndexFinset_iff.2 hα
  rw [levelProjL2_apply]
  simpa using
    (Gaussian.hermiteL2_orthonormal (n := n)).inner_right_sum
      (l := fun β => ⟪Gaussian.hermiteL2 (n := n) β, F⟫_ℝ)
      (s := levelMultiIndexFinset n k) (i := α) hmem

lemma barycenter_eq_of_top_component_eq
    (p r : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ k) (hr : r.totalDegree ≤ k)
    (htop : MvPolynomial.homogeneousComponent k p =
      MvPolynomial.homogeneousComponent k r) :
    barycenter k (mvEval p) = barycenter k (mvEval r) := by
  have hproj : levelProjL2 (n := n) k (mvL2 p) =
      levelProjL2 (n := n) k (mvL2 r) := by
    rw [levelProjL2_mvL2_eq_homogeneousComponent k p hp,
      levelProjL2_mvL2_eq_homogeneousComponent k r hr, htop]
  funext I
  rw [barycenter_eq_hermiteCoeff_mul, barycenter_eq_hermiteCoeff_mul]
  have hα : Gaussian.multiDegree (n := n) (multIdx I) = k := multiDegree_multIdx I
  have hinner :
      ⟪Gaussian.hermiteL2 (n := n) (multIdx I), mvL2 p⟫_ℝ =
        ⟪Gaussian.hermiteL2 (n := n) (multIdx I), mvL2 r⟫_ℝ := by
    calc
      ⟪Gaussian.hermiteL2 (n := n) (multIdx I), mvL2 p⟫_ℝ =
          ⟪Gaussian.hermiteL2 (n := n) (multIdx I),
            levelProjL2 (n := n) k (mvL2 p)⟫_ℝ :=
        (inner_levelProj_eq (n := n) (k := k) (multIdx I) (mvL2 p) hα).symm
      _ = ⟪Gaussian.hermiteL2 (n := n) (multIdx I),
            levelProjL2 (n := n) k (mvL2 r)⟫_ℝ := congrArg
              (fun F => ⟪Gaussian.hermiteL2 (n := n) (multIdx I), F⟫_ℝ) hproj
      _ = ⟪Gaussian.hermiteL2 (n := n) (multIdx I), mvL2 r⟫_ℝ :=
        inner_levelProj_eq (n := n) (k := k) (multIdx I) (mvL2 r) hα
  have hcoeff : Gaussian.hermiteCoeff (n := n) (mvEval p) (multIdx I) =
      Gaussian.hermiteCoeff (n := n) (mvEval r) (multIdx I) := by
    rw [hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) (mvEval p)
      (memLp_mvEval p) (multIdx I),
      hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) (mvEval r)
        (memLp_mvEval r) (multIdx I)]
    exact hinner
  rw [hcoeff]

/-- The polynomial `(1/k!) ∑_I b_I H_{multIdx I}` whose degree-`k` barycenter is `b` when `b` is
symmetric; for `b = barycenter k f` it is `levelTruncMv k f`. -/
def tensorPolyOfBarycenter {n k : ℕ}
    (b : (Fin k → Fin n) → ℝ) : MvPolynomial (Fin n) ℝ :=
  (Nat.factorial k : ℝ)⁻¹ •
    ∑ I : Fin k → Fin n, b I • hermiteMv (multIdx I)

lemma mvEval_tensorPolyOfBarycenter {n k : ℕ}
    (b : (Fin k → Fin n) → ℝ) (x : Fin n → ℝ) :
    mvEval (tensorPolyOfBarycenter b) x =
      (Nat.factorial k : ℝ)⁻¹ *
        ∑ I : Fin k → Fin n, b I * hermiteTensorEntry x I := by
  classical
  simp only [tensorPolyOfBarycenter, mvEval, map_sum,
    MvPolynomial.smul_eval, hermiteTensorEntry]
  have h_eval (I : Fin k → Fin n) :
      (MvPolynomial.eval x) (hermiteMv (multIdx I)) =
        Gaussian.hermiteMulti (multIdx I) x := by
    exact congrFun (mvEval_hermiteMv (n := n) (multIdx I)) x
  simp_rw [h_eval]

lemma tensorPolyOfBarycenter_eq_levelTruncMv {n k : ℕ}
    (f : (Fin n → ℝ) → ℝ) :
    tensorPolyOfBarycenter (barycenter k f) = levelTruncMv (n := n) k f := by
  apply MvPolynomial.funext
  intro x
  change mvEval (tensorPolyOfBarycenter (barycenter k f)) x =
    mvEval (levelTruncMv (n := n) k f) x
  rw [mvEval_tensorPolyOfBarycenter]
  have hcomm :
      (∑ I : Fin k → Fin n, barycenter k f I * hermiteTensorEntry x I) =
        ∑ I : Fin k → Fin n, hermiteTensorEntry x I * barycenter k f I := by
    apply Finset.sum_congr rfl
    intro I hI
    ring
  rw [hcomm, hsInner_hermiteTensor_barycenter]
  field_simp

lemma homogeneousComponent_restrict_tensorPoly {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : (Fin k → Fin n) → ℝ) :
    MvPolynomial.homogeneousComponent k
        (restrictPoly A (tensorPolyOfBarycenter b)) =
      MvPolynomial.homogeneousComponent k
        (tensorPolyOfBarycenter (applyRectTensor A b)) := by
  rw [homogeneousComponent_restrictPoly]
  simp only [tensorPolyOfBarycenter, map_smul, map_sum]
  unfold restrictPoly
  rw [map_smul, map_sum]
  simp_rw [map_smul]
  have htuple (I : Fin k → Fin n) :
      (MvPolynomial.aeval (coordForm A))
          (MvPolynomial.homogeneousComponent k (hermiteMv (multIdx I))) =
        MvPolynomial.homogeneousComponent k (tensorPolyRect A I) := by
    change restrictPoly A
        (MvPolynomial.homogeneousComponent k (hermiteMv (multIdx I))) = _
    rw [← homogeneousComponent_restrictPoly]
    exact homogeneousComponent_restrict_hermite_tuple_rect A I
  simp_rw [htuple]
  simp only [tensorPolyRect, applyRectTensor]
  simp only [map_sum, map_smul]
  simp only [smul_sum, smul_smul]
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]

lemma hermiteCoeff_hermiteMulti {n : ℕ} (α β : Fin n → ℕ) :
    Gaussian.hermiteCoeff (n := n) (Gaussian.hermiteMulti (n := n) β) α =
      if α = β then ∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ) else 0 := by
  classical
  unfold Gaussian.hermiteCoeff
  rw [Gaussian.hermiteMulti_orthogonal]
  by_cases h : α = β
  · subst α
    simp only [↓reduceIte]
    have hpos : 0 < ∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ) :=
      Finset.prod_pos (fun i _ => Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _)))
    have hne : ∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ) ≠ 0 := ne_of_gt hpos
    have hsq := sq_prod_sqrt_factorial (n := n) β
    field_simp [hne]
    nlinarith
  · have h' : β ≠ α := Ne.symm h
    simp [h, h']

lemma hermiteCoeff_tensorPolyOfBarycenter {n k : ℕ}
    (b : (Fin k → Fin n) → ℝ) (α : Fin n → ℕ) :
    Gaussian.hermiteCoeff (n := n) (mvEval (tensorPolyOfBarycenter b)) α =
      (Nat.factorial k : ℝ)⁻¹ *
        ∑ I : Fin k → Fin n, b I *
          Gaussian.hermiteCoeff (n := n) (Gaussian.hermiteMulti (n := n) (multIdx I)) α := by
  classical
  have hfun : mvEval (tensorPolyOfBarycenter b) =
      fun x => (Nat.factorial k : ℝ)⁻¹ *
        ∑ I : Fin k → Fin n, b I * Gaussian.hermiteMulti (multIdx I) x := by
    funext x
    exact mvEval_tensorPolyOfBarycenter b x
  rw [hfun]
  have hconst (c : ℝ) (g : (Fin n → ℝ) → ℝ) :
      Gaussian.hermiteCoeff (n := n) (fun x => c * g x) α =
        c * Gaussian.hermiteCoeff (n := n) g α := by
    unfold Gaussian.hermiteCoeff
    change (∫ x, (c * g x) * Gaussian.hermiteMulti α x ∂(gaussianPi n)) /
        (∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)) = _
    rw [show (fun x : Fin n → ℝ => (c * g x) * Gaussian.hermiteMulti α x) =
        (fun x => c * (g x * Gaussian.hermiteMulti α x)) by
      funext x
      ring]
    rw [integral_const_mul]
    ring
  rw [hconst]
  have hsum :
      Gaussian.hermiteCoeff (n := n)
          (fun x => ∑ I : Fin k → Fin n, b I * Gaussian.hermiteMulti (multIdx I) x) α =
        ∑ I : Fin k → Fin n,
          Gaussian.hermiteCoeff (n := n) (fun x => b I * Gaussian.hermiteMulti (multIdx I) x) α := by
    unfold Gaussian.hermiteCoeff
    have hrewrite :
        (fun x : Fin n → ℝ =>
            (∑ I : Fin k → Fin n, b I * Gaussian.hermiteMulti (multIdx I) x) *
              Gaussian.hermiteMulti α x) =
          (fun x => ∑ I : Fin k → Fin n,
            (b I * Gaussian.hermiteMulti (multIdx I) x) * Gaussian.hermiteMulti α x) := by
      funext x
      rw [Finset.sum_mul]
    rw [hrewrite, integral_finsetSum]
    · simp only [div_eq_mul_inv, Finset.sum_mul]
    · intro I hI
      exact ((Gaussian.hermiteMulti_mul_integrable_gaussianPi (n := n) (multIdx I) α).const_mul (b I)).congr
        (Filter.Eventually.of_forall (fun x => by ring))
  rw [hsum]
  simp_rw [hconst]

lemma barycenter_tensorPolyOfBarycenter_of_fiber_constant {n k : ℕ}
    (b : (Fin k → Fin n) → ℝ)
    (hb : ∀ I J : Fin k → Fin n, multIdx I = multIdx J → b I = b J) :
    barycenter k (mvEval (tensorPolyOfBarycenter b)) = b := by
  funext I
  rw [barycenter_eq_hermiteCoeff_mul,
    hermiteCoeff_tensorPolyOfBarycenter,
    Finset.mul_sum]
  simp_rw [hermiteCoeff_hermiteMulti]
  let D : ℝ := ∏ i : Fin n, Real.sqrt ((multIdx I i).factorial : ℝ)
  let F : ℝ := (Nat.factorial k : ℝ)⁻¹
  have hsum :
      (∑ x : Fin k → Fin n,
        F * (b x * if multIdx I = multIdx x then D else 0)) =
        ∑ x ∈ (Finset.univ : Finset (Fin k → Fin n)).filter
          (fun x => multIdx x = multIdx I), F * (b x * D) := by
    calc
      (∑ x : Fin k → Fin n,
          F * (b x * if multIdx I = multIdx x then D else 0)) =
          ∑ x : Fin k → Fin n,
            if multIdx x = multIdx I then F * (b x * D) else 0 := by
              apply Finset.sum_congr rfl
              intro x hx
              by_cases h : multIdx x = multIdx I
              · simp [h]
              · have h' : ¬ multIdx I = multIdx x := fun h' => h h'.symm
                simp [h, h']
      _ = ∑ x ∈ (Finset.univ : Finset (Fin k → Fin n)).filter
          (fun x => multIdx x = multIdx I), F * (b x * D) := by
            exact (Finset.sum_filter (s := (Finset.univ : Finset (Fin k → Fin n)))
              (p := fun x => multIdx x = multIdx I)
              (f := fun x => F * (b x * D))).symm
  rw [show (∏ i : Fin n, Real.sqrt ((multIdx I i).factorial : ℝ)) = D by rfl]
  rw [show (Nat.factorial k : ℝ)⁻¹ = F by rfl]
  rw [hsum]
  have hfiber : ∀ x ∈ (Finset.univ : Finset (Fin k → Fin n)).filter
          (fun x => multIdx x = multIdx I),
      F * (b x * D) = F * (b I * D) := by
    intro x hx
    rw [← hb I x (Finset.mem_filter.1 hx).2.symm]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      ((Finset.univ : Finset (Fin k → Fin n)).filter
          (fun x => multIdx x = multIdx I)).card =
        Nat.multinomial Finset.univ (multIdx I) := by
    exact card_filter_multIdx_eq k n (multIdx I) (multiDegree_multIdx I)
  rw [hcard]
  dsimp [F, D]
  have hfact :
      (Nat.multinomial Finset.univ (multIdx I) : ℝ) *
          ∏ i : Fin n, ((multIdx I i).factorial : ℝ) =
        (Nat.factorial k : ℝ) := by
    have hnat : Nat.multinomial Finset.univ (multIdx I) *
          ∏ i : Fin n, (multIdx I i).factorial = Nat.factorial k := by
      rw [mul_comm, Nat.multinomial_spec]
      exact congrArg Nat.factorial (multiDegree_multIdx I)
    exact_mod_cast hnat
  have hsq := sq_prod_sqrt_factorial (n := n) (multIdx I)
  field_simp
  rw [hsq]
  calc
    (Nat.multinomial Finset.univ (multIdx I) : ℝ) * b I *
          ∏ i : Fin n, ((multIdx I i).factorial : ℝ) =
        ((Nat.multinomial Finset.univ (multIdx I) : ℝ) *
          ∏ i : Fin n, ((multIdx I i).factorial : ℝ)) * b I := by ring
    _ = (Nat.factorial k : ℝ) * b I := by rw [hfact]

lemma applyRectTensor_barycenter_eq_integral {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (J : Fin k → Fin m) :
    applyRectTensor A (barycenter k f) J =
      ∫ x, f x * hermiteTensorEntry (A *ᵥ x) J ∂(gaussianPi n) := by
  classical
  have hfi : ∀ I : Fin k → Fin n,
      Integrable (fun x => f x * hermiteTensorEntry x I) (gaussianPi n) := by
    intro I
    change Integrable (fun x => f x * Gaussian.hermiteMulti (multIdx I) x) (gaussianPi n)
    exact MeasureTheory.MemLp.integrable_mul (hf := hf)
      (hg := hermiteMulti_memLp_two_gaussianPi (n := n) (multIdx I))
  rw [applyRectTensor]
  calc
    (∑ I : Fin k → Fin n,
        barycenter k f I * ∏ j : Fin k, A (J j) (I j)) =
        ∑ I : Fin k → Fin n,
          (∫ x, f x * hermiteTensorEntry x I ∂(gaussianPi n)) *
            ∏ j : Fin k, A (J j) (I j) := by
      apply Finset.sum_congr rfl
      intro I hI
      rfl
    _ = ∑ I : Fin k → Fin n,
          ∫ x, (f x * hermiteTensorEntry x I) *
            ∏ j : Fin k, A (J j) (I j) ∂(gaussianPi n) := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [integral_mul_const]
    _ = ∫ x, ∑ I : Fin k → Fin n,
          (f x * hermiteTensorEntry x I) *
            ∏ j : Fin k, A (J j) (I j) ∂(gaussianPi n) := by
      rw [← integral_finsetSum]
      · intro I hI
        exact (hfi I).mul_const _
    _ = ∫ x, f x *
          (∑ I : Fin k → Fin n,
            hermiteTensorEntry x I * ∏ j : Fin k, A (J j) (I j)) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I hI
      ring
    _ = ∫ x, f x * hermiteTensorEntry (A *ᵥ x) J ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      have hentry := hermiteTensorEntry_mulVec (A := A) (k := k) hA x J
      rw [hentry]

lemma applyRectTensor_barycenter_fiber_constant {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)) :
    ∀ I J : Fin k → Fin m, multIdx I = multIdx J →
      applyRectTensor A (barycenter k f) I = applyRectTensor A (barycenter k f) J := by
  intro I J hIJ
  rw [applyRectTensor_barycenter_eq_integral A hA f hf I,
    applyRectTensor_barycenter_eq_integral A hA f hf J]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [hermiteTensorEntry, hIJ]

lemma totalDegree_tensorPolyOfBarycenter {n k : ℕ}
    (b : (Fin k → Fin n) → ℝ) :
    (tensorPolyOfBarycenter b).totalDegree ≤ k := by
  unfold tensorPolyOfBarycenter
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  apply MvPolynomial.totalDegree_finsetSum_le
  intro I hI
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  exact le_trans (totalDegree_hermiteMv (n := n) (multIdx I))
    (le_of_eq (multiDegree_multIdx I))

lemma barycenter_restrictPoly_levelTruncMv_eq_applyRectTensor {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)) :
    barycenter k (mvEval (restrictPoly A (levelTruncMv (n := n) k f))) =
      applyRectTensor A (barycenter k f) := by
  have htop :
      MvPolynomial.homogeneousComponent k
          (restrictPoly A (levelTruncMv (n := n) k f)) =
        MvPolynomial.homogeneousComponent k
          (tensorPolyOfBarycenter (applyRectTensor A (barycenter k f))) := by
    rw [← tensorPolyOfBarycenter_eq_levelTruncMv f]
    exact homogeneousComponent_restrict_tensorPoly A (barycenter k f)
  have hbar := barycenter_eq_of_top_component_eq
    (restrictPoly A (levelTruncMv (n := n) k f))
    (tensorPolyOfBarycenter (applyRectTensor A (barycenter k f)))
    ((totalDegree_restrictPoly A (levelTruncMv (n := n) k f)).trans
      (totalDegree_levelTruncMv k f))
    (totalDegree_tensorPolyOfBarycenter (applyRectTensor A (barycenter k f))) htop
  calc
    barycenter k (mvEval (restrictPoly A (levelTruncMv (n := n) k f))) =
        barycenter k
          (mvEval (tensorPolyOfBarycenter (applyRectTensor A (barycenter k f)))) := hbar
    _ = applyRectTensor A (barycenter k f) :=
      barycenter_tensorPolyOfBarycenter_of_fiber_constant
        (applyRectTensor A (barycenter k f))
        (applyRectTensor_barycenter_fiber_constant A hA f hf)

lemma barycenter_sub_of_memLp {m k : ℕ}
    (g h : (Fin m → ℝ) → ℝ) (hg : MemLp g 2 (gaussianPi m))
    (hh : MemLp h 2 (gaussianPi m)) :
    barycenter k (fun x => g x - h x) = barycenter k g - barycenter k h := by
  funext I
  have hgi : Integrable (fun x => g x * hermiteTensorEntry x I) (gaussianPi m) := by
    change Integrable (fun x => g x * Gaussian.hermiteMulti (multIdx I) x) (gaussianPi m)
    exact MeasureTheory.MemLp.integrable_mul (hf := hg)
      (hg := hermiteMulti_memLp_two_gaussianPi (n := m) (multIdx I))
  have hhi : Integrable (fun x => h x * hermiteTensorEntry x I) (gaussianPi m) := by
    change Integrable (fun x => h x * Gaussian.hermiteMulti (multIdx I) x) (gaussianPi m)
    exact MeasureTheory.MemLp.integrable_mul (hf := hh)
      (hg := hermiteMulti_memLp_two_gaussianPi (n := m) (multIdx I))
  change (∫ x, (g x - h x) * hermiteTensorEntry x I ∂(gaussianPi m)) = _
  rw [show (fun x => (g x - h x) * hermiteTensorEntry x I) =
      (fun x => g x * hermiteTensorEntry x I - h x * hermiteTensorEntry x I) by
        funext x
        ring]
  rw [integral_sub hgi hhi]
  rfl

/-- The level-`k` component of the level-`k` defect has squared norm
`(1/k!) ∑_J (b_k(f|_V)_J - (A · b_k(f))_J)²`, the normalized squared difference of
barycenters.  This identifies only the top level of `levelDefect k f A`, not its lower
levels. -/
lemma norm_sq_levelProjL2_levelDefect_eq_factorial_inv_sum {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ‖levelProjL2 (n := m) k (levelDefect k f A hres)‖ ^ 2 =
      (Nat.factorial k : ℝ)⁻¹ *
        ∑ J : Fin k → Fin m,
          (barycenter k (restrictFun A f) J -
            applyRectTensor A (barycenter k f) J) ^ 2 := by
  let p : MvPolynomial (Fin n) ℝ := levelTruncMv (n := n) k f
  let q : MvPolynomial (Fin m) ℝ := restrictPoly A p
  let g : (Fin m → ℝ) → ℝ := restrictFun A f
  let h : (Fin m → ℝ) → ℝ := mvEval q
  have hq : MemLp h 2 (gaussianPi m) := by
    exact memLp_mvEval q
  have hsub : MemLp (fun x => g x - h x) 2 (gaussianPi m) := hres.sub hq
  have hproj :
      levelProjL2 (n := m) k (hsub.toLp (fun x => g x - h x)) =
        levelProjL2 (n := m) k (hres.toLp g) -
          levelProjL2 (n := m) k (hq.toLp h) := by
    rw [← map_sub]
    congr 1
  have hparse := hsNormSqBarycenter_eq_factorial_mul_levelProj
    (n := m) k (fun x => g x - h x) hsub
  have hbar : barycenter k (fun x => g x - h x) = barycenter k g - barycenter k h :=
    barycenter_sub_of_memLp (k := k) g h hres hq
  have htop : barycenter k h = applyRectTensor A (barycenter k f) := by
    simpa [h, q, p] using
      (barycenter_restrictPoly_levelTruncMv_eq_applyRectTensor A hA f hf)
  have hsq :
      ‖levelProjL2 (n := m) k (hres.toLp g) -
          levelProjL2 (n := m) k (hq.toLp h)‖ ^ 2 =
        (Nat.factorial k : ℝ)⁻¹ * hsNormSqBarycenter k (fun x => g x - h x) := by
    rw [← hproj, hparse]
    field_simp
  calc
    ‖levelProjL2 (n := m) k (levelDefect k f A hres)‖ ^ 2 =
        ‖levelProjL2 (n := m) k (hres.toLp g) -
          levelProjL2 (n := m) k (hq.toLp h)‖ ^ 2 := by
      rw [levelProjL2_levelDefect]
      rfl
    _ = (Nat.factorial k : ℝ)⁻¹ * hsNormSqBarycenter k (fun x => g x - h x) := hsq
    _ = (Nat.factorial k : ℝ)⁻¹ *
        ∑ J : Fin k → Fin m,
          (barycenter k (restrictFun A f) J -
            applyRectTensor A (barycenter k f) J) ^ 2 := by
      rw [hsNormSqBarycenter, hbar, htop]
      simp only [g, sub_eq_add_neg]
      congr 1

end
end UniqueGames.EldanMoshkovitz
