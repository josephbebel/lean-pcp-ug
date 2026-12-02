import ForMathlib.Analysis.InnerProductSpace.QuadraticBound
import Slice.FKN.Spectrum.QuadraticAction

/-!
# The degree-two transposition spectrum modulo degree one

The real multislice Laplacian preserves the span of affine coordinate
functions and the span of all quadratic coordinate functions. On the
quadratic space orthogonal to the affine space, its Dirichlet form is at
least `2(n - 1)` times the squared Euclidean norm.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open WithLp

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

/-- The constant and one-coordinate functions in the counting-measure inner product. -/
def affineCoordinateSpan (κ : Fin c → ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Multislice n c κ)) :=
  Submodule.span ℝ (Set.insert (toLp 2 (fun _ : Multislice n c κ => (1 : ℝ)))
    (Set.range fun p : Fin n × Fin c => toLp 2 (coordIndicator p.1 p.2)))

/-- The affine functions and products of two coordinate indicators. -/
def quadraticCoordinateSpan (κ : Fin c → ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Multislice n c κ)) :=
  affineCoordinateSpan κ ⊔ Submodule.span ℝ (Set.range
    (fun p : (Fin n × Fin c) × (Fin n × Fin c) =>
      toLp 2 (coordIndicator p.1.1 p.1.2 * coordIndicator p.2.1 p.2.2)))

theorem const_mem_affineCoordinateSpan (a : ℝ) :
    toLp 2 (fun _ : Multislice n c κ => a) ∈ affineCoordinateSpan κ := by
  have h : toLp 2 (fun _ : Multislice n c κ => (1 : ℝ)) ∈ affineCoordinateSpan κ :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hconst : a • (fun _ : Multislice n c κ => (1 : ℝ)) = fun _ => a := by
    funext u
    simp [Pi.smul_apply]
  simpa only [← toLp_smul, hconst] using (affineCoordinateSpan κ).smul_mem a h

theorem coordIndicator_mem_affineCoordinateSpan (j : Fin n) (i : Fin c) :
    toLp 2 (coordIndicator (κ := κ) j i) ∈ affineCoordinateSpan κ :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self (j, i)))

theorem affineCoordinateSpan_le_quadraticCoordinateSpan :
    affineCoordinateSpan (n := n) κ ≤ quadraticCoordinateSpan κ :=
  le_sup_left

theorem coordIndicator_mul_mem_quadraticCoordinateSpan (j k : Fin n) (i l : Fin c) :
    toLp 2 (coordIndicator (κ := κ) j i * coordIndicator k l) ∈ quadraticCoordinateSpan κ :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self ((j, i), (k, l))))

theorem isDegreeOne_of_mem_affineCoordinateSpan {x : EuclideanSpace ℝ (Multislice n c κ)}
    (hx : x ∈ affineCoordinateSpan κ) : IsDegreeOne (ofLp x) := by
  unfold affineCoordinateSpan at hx
  refine Submodule.span_induction (p := fun x _ => IsDegreeOne (ofLp x)) ?_ ?_ ?_ ?_ hx
  · rintro _ (rfl | ⟨⟨j, i⟩, rfl⟩)
    · exact isPolyDegreeOne_const 1
    · exact isPolyDegreeOne_coordIndicator j i
  · exact isPolyDegreeOne_const 0
  · exact fun _ _ _ _ hx hy => hx.add hy
  · exact fun a _ _ hx => hx.smul a

theorem affineCoordinateSpan_eq_degreeOneSubspace :
    affineCoordinateSpan (n := n) κ = degreeOneSubspace n c κ := by
  apply le_antisymm
  · intro v hv
    exact isDegreeOne_of_mem_affineCoordinateSpan hv
  · intro v hv
    change IsDegreeOne (ofLp v) at hv
    obtain ⟨a, coeff, h⟩ := hv
    let e := WithLp.linearEquiv 2 ℝ (Multislice n c κ → ℝ)
    have heq : v = toLp 2 (fun _ => a) + ∑ p : Fin n × Fin c,
        coeff p.1 p.2 • toLp 2 (coordIndicator p.1 p.2) := by
      apply e.injective
      change ofLp v = e _
      rw [h, map_add, map_sum]
      funext u
      simp only [map_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type]
      rfl
    rw [heq]
    apply (affineCoordinateSpan κ).add_mem (const_mem_affineCoordinateSpan a)
    exact Submodule.sum_mem _ fun p _ =>
      (affineCoordinateSpan κ).smul_mem _ (coordIndicator_mem_affineCoordinateSpan p.1 p.2)

/-- The transposition Laplacian transported to Euclidean space. -/
def transpositionLaplacianLp (κ : Fin c → ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (Multislice n c κ)) :=
  let e := WithLp.linearEquiv 2 ℝ (Multislice n c κ → ℝ)
  e.symm.toLinearMap.comp ((transpositionLaplacian κ).comp e.toLinearMap)

@[simp]
theorem ofLp_transpositionLaplacianLp (x : EuclideanSpace ℝ (Multislice n c κ)) :
    ofLp (transpositionLaplacianLp κ x) = transpositionLaplacian κ (ofLp x) := rfl

theorem transpositionLaplacianLp_isSymmetric (hn : 2 ≤ n) (hsum : ∑ i, κ i = n) :
    (transpositionLaplacianLp (n := n) κ).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, ofLp_transpositionLaplacianLp, RCLike.inner_apply, conj_trivial,
    transpositionLaplacian_eq_average hn]
  have h := sum_mul_transpositionAverage_comm hn hsum (ofLp y) (ofLp x)
  let m : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2
  calc
    _ = m * ((∑ u, ofLp y u * ofLp x u) -
        ∑ u, ofLp y u * transpositionAverage (ofLp x) u) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      dsimp [m]
      ring
    _ = _ := by
      rw [h, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      dsimp [m]
      ring

theorem transpositionDirichletSum_eq_inner_Lp (hn : 2 ≤ n) (f : Multislice n c κ → ℝ) :
    transpositionDirichletSum f =
      ⟪toLp 2 f, transpositionLaplacianLp κ (toLp 2 f)⟫_ℝ := by
  rw [transpositionDirichletSum_eq_inner hn, PiLp.inner_apply]
  simp only [ofLp_transpositionLaplacianLp, RCLike.inner_apply, conj_trivial,
    transpositionLaplacian_eq_average hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem transpositionLaplacianLp_mem_affineCoordinateSpan (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Multislice n c κ)} (hx : x ∈ affineCoordinateSpan κ) :
    transpositionLaplacianLp κ x ∈ affineCoordinateSpan κ := by
  have hinv : affineCoordinateSpan (n := n) κ ≤
      (affineCoordinateSpan κ).comap (transpositionLaplacianLp κ) := by
    rw [affineCoordinateSpan, Submodule.span_le]
    rintro _ (rfl | ⟨⟨j, i⟩, rfl⟩)
    · change toLp 2 (transpositionLaplacian κ (fun _ : Multislice n c κ => 1)) ∈
        affineCoordinateSpan κ
      rw [transpositionLaplacian_const]
      exact Submodule.zero_mem _
    · change toLp 2 (transpositionLaplacian κ (coordIndicator j i)) ∈ affineCoordinateSpan κ
      rw [transpositionLaplacian_coordIndicator (κ := κ) hn, show
        (fun u : Multislice n c κ => (n : ℝ) * coordIndicator j i u - (κ i : ℝ)) =
        (n : ℝ) • coordIndicator j i - (fun _ => (κ i : ℝ)) from rfl, toLp_sub, toLp_smul]
      exact (affineCoordinateSpan κ).sub_mem
        ((affineCoordinateSpan κ).smul_mem n (coordIndicator_mem_affineCoordinateSpan j i))
        (const_mem_affineCoordinateSpan _)
  exact hinv hx

theorem coordIndicator_mul_same_mem_affineCoordinateSpan (j : Fin n) (i l : Fin c) :
    toLp 2 (coordIndicator (κ := κ) j i * coordIndicator j l) ∈ affineCoordinateSpan κ := by
  by_cases h : i = l
  · have heq : coordIndicator (κ := κ) j i * coordIndicator j l = coordIndicator j i :=
      funext fun u => by simp [coordIndicator_mul_same, h]
    rw [heq]
    exact coordIndicator_mem_affineCoordinateSpan j i
  · have heq : coordIndicator (κ := κ) j i * coordIndicator j l = 0 :=
      funext fun u => by simp [coordIndicator_mul_same, h]
    rw [heq]
    exact Submodule.zero_mem _

theorem transpositionLaplacianLp_pair_mod_affine (hn : 2 ≤ n)
    {j k : Fin n} (hjk : j ≠ k) (i l : Fin c) :
    transpositionLaplacianLp κ (toLp 2 (coordIndicator j i * coordIndicator k l)) -
      ((2 * (n : ℝ) - 1) • toLp 2 (coordIndicator j i * coordIndicator k l) -
        toLp 2 (coordIndicator k i * coordIndicator j l)) ∈ affineCoordinateSpan κ := by
  let a : ℝ := (if i = l then 1 else 0) - (κ l : ℝ)
  let b : ℝ := (if i = l then 1 else 0) - (κ i : ℝ)
  have heq : transpositionLaplacianLp κ (toLp 2 (coordIndicator j i * coordIndicator k l)) -
      ((2 * (n : ℝ) - 1) • toLp 2 (coordIndicator j i * coordIndicator k l) -
        toLp 2 (coordIndicator k i * coordIndicator j l)) =
      a • toLp 2 (coordIndicator j i) + b • toLp 2 (coordIndicator k l) := by
    apply ofLp_injective 2
    funext u
    simp only [ofLp_sub, ofLp_smul, ofLp_add, ofLp_transpositionLaplacianLp,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul,
      congrFun (transpositionLaplacian_coordIndicator_mul (κ := κ) hn hjk i l)]
    dsimp [a, b]
    ring
  rw [heq]
  exact (affineCoordinateSpan κ).add_mem
    ((affineCoordinateSpan κ).smul_mem a (coordIndicator_mem_affineCoordinateSpan j i))
    ((affineCoordinateSpan κ).smul_mem b (coordIndicator_mem_affineCoordinateSpan k l))

theorem transpositionLaplacianLp_mem_quadraticCoordinateSpan (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Multislice n c κ)} (hx : x ∈ quadraticCoordinateSpan κ) :
    transpositionLaplacianLp κ x ∈ quadraticCoordinateSpan κ := by
  have hle := affineCoordinateSpan_le_quadraticCoordinateSpan (κ := κ) (n := n)
  have hinv : quadraticCoordinateSpan (n := n) κ ≤
      (quadraticCoordinateSpan κ).comap (transpositionLaplacianLp κ) := by
    unfold quadraticCoordinateSpan
    apply sup_le
    · intro v hv
      exact hle (transpositionLaplacianLp_mem_affineCoordinateSpan hn hv)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨j, i⟩, ⟨k, l⟩⟩, rfl⟩
      change transpositionLaplacianLp κ _ ∈ quadraticCoordinateSpan κ
      by_cases hjk : j = k
      · subst k
        exact hle (transpositionLaplacianLp_mem_affineCoordinateSpan hn
          (coordIndicator_mul_same_mem_affineCoordinateSpan j i l))
      · have hmod := transpositionLaplacianLp_pair_mod_affine (κ := κ) hn hjk i l
        have hpair := (quadraticCoordinateSpan κ).sub_mem
          ((quadraticCoordinateSpan κ).smul_mem (2 * (n : ℝ) - 1)
            (coordIndicator_mul_mem_quadraticCoordinateSpan j k i l))
          (coordIndicator_mul_mem_quadraticCoordinateSpan k j i l)
        simpa only [sub_add_cancel] using (quadraticCoordinateSpan κ).add_mem (hle hmod) hpair
  exact hinv hx

/-- The product of the two spectral shifts sends degree two into degree one. -/
theorem transpositionLaplacianLp_quadratic_mem_affine (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Multislice n c κ)} (hx : x ∈ quadraticCoordinateSpan κ) :
    let T := transpositionLaplacianLp κ
    let y := T x - (2 * ((n : ℝ) - 1)) • x
    T y - (2 * (n : ℝ)) • y ∈ affineCoordinateSpan κ := by
  let E := EuclideanSpace ℝ (Multislice n c κ)
  let S := affineCoordinateSpan (n := n) κ
  let T : Module.End ℝ E := transpositionLaplacianLp κ
  let a : ℝ := 2 * ((n : ℝ) - 1)
  let b : ℝ := 2 * (n : ℝ)
  let U : Module.End ℝ E := T - a • LinearMap.id
  let V : Module.End ℝ E := T - b • LinearMap.id
  have hshift (z : E) (hz : z ∈ S) (d : ℝ) : T z - d • z ∈ S :=
    S.sub_mem (transpositionLaplacianLp_mem_affineCoordinateSpan hn hz) (S.smul_mem d hz)
  have hinv : quadraticCoordinateSpan (n := n) κ ≤ S.comap (V.comp U) := by
    unfold quadraticCoordinateSpan
    apply sup_le
    · intro z hz
      exact hshift _ (hshift z hz a) b
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨j, i⟩, ⟨k, l⟩⟩, rfl⟩
      by_cases hjk : j = k
      · subst k
        exact hshift _ (hshift _ (coordIndicator_mul_same_mem_affineCoordinateSpan j i l) a) b
      · let q : E := toLp 2 (coordIndicator j i * coordIndicator k l)
        let r : E := toLp 2 (coordIndicator k i * coordIndicator j l)
        have hq : T q - ((2 * (n : ℝ) - 1) • q - r) ∈ S :=
          transpositionLaplacianLp_pair_mod_affine hn hjk i l
        have hr : T r - ((2 * (n : ℝ) - 1) • r - q) ∈ S :=
          transpositionLaplacianLp_pair_mod_affine hn (Ne.symm hjk) i l
        have hU : U q - (q - r) ∈ S := by
          convert hq using 1
          simp only [U, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, a]
          module
        have hV : V (q - r) ∈ S := by
          convert S.sub_mem hq hr using 1
          simp only [V, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, b]
          module
        have hcomb : V (U q - (q - r)) + V (q - r) ∈ S :=
          S.add_mem (hshift _ hU b) hV
        change V (U q) ∈ S
        simpa only [map_sub, sub_add_cancel] using hcomb
  exact hinv hx

theorem quadraticCoordinateSpan_dirichlet_lower (hn : 2 ≤ n) (hsum : ∑ i, κ i = n)
    {f : Multislice n c κ → ℝ} (hf : toLp 2 f ∈ quadraticCoordinateSpan κ)
    (horth : toLp 2 f ∈ (affineCoordinateSpan κ)ᗮ) :
    (2 * ((n : ℝ) - 1)) * ∑ u, f u ^ 2 ≤ transpositionDirichletSum f := by
  have h := (transpositionLaplacianLp_isSymmetric hn hsum).mul_inner_self_le_of_quadratic_mem
    (fun _ hx => transpositionLaplacianLp_mem_affineCoordinateSpan hn hx) horth
    (show 2 * ((n : ℝ) - 1) < 2 * (n : ℝ) by linarith)
    (transpositionLaplacianLp_quadratic_mem_affine hn hf)
  rw [← transpositionDirichletSum_eq_inner_Lp hn] at h
  simpa only [PiLp.inner_apply, ofLp_toLp, RCLike.inner_apply, conj_trivial, pow_two] using h

end Slice.FKN
