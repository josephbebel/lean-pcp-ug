import Slice.FKN.Spectrum.HigherDegreeGap

/-!
# The quadratic layers of the multislice transposition Laplacian

The orthogonal complement of the quadratic coordinate functions has
Dirichlet coefficient at least `2n`. The quadratic functions
orthogonal to the affine functions split into the eigenspaces at
`2(n - 1)` and `2n`.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open WithLp

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

theorem mul_sum_sq_le_transpositionDirichletSum_of_quadratic_orthogonal
    (hn : 3 ≤ n) (hsum : ∑ i, κ i = n) (f : Multislice n c κ → ℝ)
    (hf : toLp 2 f ∈ (quadraticCoordinateSpan κ)ᗮ) :
    (2 * (n : ℝ)) * ∑ u, f u ^ 2 ≤ transpositionDirichletSum f := by
  cases n with
  | zero => omega
  | succ n =>
    have hn' : 2 ≤ n := by omega
    have h := mul_sum_sq_le_dirichlet_of_fiber_bound f (2 * ((n : ℝ) - 1)) (fun p i =>
      mul_sum_sq_le_transpositionDirichletSum_of_affine_orthogonal n (deleteColor κ i.val) hn'
        (sum_deleteColor i.val i.property hsum) _
        (coordinateFiber_mem_affineCoordinateSpan_orthogonal f hf p i))
    rw [Nat.cast_sub (by omega : 2 ≤ n + 1)] at h
    push_cast at h ⊢
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn'
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < n + 1 - 2 by linarith)).1
    convert h using 1
    ring

/-- An eigenvalue below `2n` can only occur within quadratic degree. -/
theorem eigenspace_transpositionLaplacianLp_le_quadratic_of_lt (hn : 3 ≤ n)
    (hsum : ∑ i, κ i = n) {a : ℝ} (ha : a < 2 * (n : ℝ)) :
    Module.End.eigenspace (transpositionLaplacianLp (n := n) κ) a ≤ quadraticCoordinateSpan κ := by
  let T := transpositionLaplacianLp (n := n) κ
  let Q := quadraticCoordinateSpan (n := n) κ
  have hs := transpositionLaplacianLp_isSymmetric (by omega : 2 ≤ n) hsum
  intro x hx
  have heig : T x = a • x := Module.End.mem_eigenspace_iff.1 hx
  let r := x - Q.starProjection x
  have hr : r ∈ Qᗮ := Q.sub_starProjection_mem_orthogonal x
  have hproj : T (Q.starProjection x) = a • Q.starProjection x := by
    have h := hs.starProjection_apply_comm_of_invariant
      (fun y hy => transpositionLaplacianLp_mem_quadraticCoordinateSpan (by omega) hy) x
    change Q.starProjection (T x) = T (Q.starProjection x) at h
    rw [heig, map_smul] at h
    exact h.symm
  have hreig : T r = a • r := by
    dsimp [r]
    rw [map_sub, heig, hproj, smul_sub]
  have h := mul_sum_sq_le_transpositionDirichletSum_of_quadratic_orthogonal hn hsum (ofLp r) hr
  rw [transpositionDirichletSum_eq_inner_Lp (by omega)] at h
  have hnorm : (∑ u, ofLp r u ^ 2) = ⟪r, r⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two]
  rw [hnorm] at h
  change (2 * (n : ℝ)) * ⟪r, r⟫_ℝ ≤ ⟪r, T r⟫_ℝ at h
  rw [hreig, real_inner_smul_right] at h
  have hz : ⟪r, r⟫_ℝ = 0 := by
    have hp : 0 < 2 * (n : ℝ) - a := sub_pos.2 ha
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hp) real_inner_self_nonneg
  have hx' : x = Q.starProjection x := sub_eq_zero.1 (inner_self_eq_zero.1 hz)
  rw [hx']
  exact Q.starProjection_apply_mem x

theorem transpositionLaplacianLp_eigen_orthogonal_affine (hn : 2 ≤ n)
    (hsum : ∑ i, κ i = n) {a : ℝ} (ha₀ : a ≠ 0) (han : a ≠ (n : ℝ))
    {x : EuclideanSpace ℝ (Multislice n c κ)} (hx : transpositionLaplacianLp κ x = a • x) :
    x ∈ (affineCoordinateSpan κ)ᗮ := by
  let T := transpositionLaplacianLp (n := n) κ
  let one : EuclideanSpace ℝ (Multislice n c κ) := toLp 2 (fun _ => 1)
  have hsym := transpositionLaplacianLp_isSymmetric hn hsum
  have hone : T one = 0 := by
    apply ofLp_injective 2
    exact transpositionLaplacian_const 1
  have hmean : ⟪x, one⟫_ℝ = 0 := by
    have h := hsym x one
    change ⟪T x, one⟫_ℝ = ⟪x, T one⟫_ℝ at h
    rw [hx, hone, inner_zero_right, real_inner_smul_left] at h
    exact (mul_eq_zero.1 h).resolve_left ha₀
  have hcoord (j : Fin n) (i : Fin c) : ⟪x, toLp 2 (coordIndicator j i)⟫_ℝ = 0 := by
    let g : EuclideanSpace ℝ (Multislice n c κ) := toLp 2 (coordIndicator j i)
    have hg : T g = (n : ℝ) • g - (κ i : ℝ) • one := by
      apply ofLp_injective 2
      change transpositionLaplacian κ (coordIndicator j i) =
        ofLp ((n : ℝ) • g - (κ i : ℝ) • one)
      rw [transpositionLaplacian_coordIndicator hn]
      funext u
      simp [g, one]
    have h := hsym x g
    change ⟪T x, g⟫_ℝ = ⟪x, T g⟫_ℝ at h
    rw [hx, hg, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hmean, mul_zero, sub_zero] at h
    have hzero : (a - (n : ℝ)) * ⟪x, g⟫_ℝ = 0 := by rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 han)
  rw [Submodule.mem_orthogonal']
  intro y hy
  unfold affineCoordinateSpan at hy
  refine Submodule.span_induction (p := fun y _ => ⟪x, y⟫_ℝ = 0) ?_ ?_ ?_ ?_ hy
  · rintro _ (rfl | ⟨⟨j, i⟩, rfl⟩)
    · exact hmean
    · exact hcoord j i
  · simp
  · intro y z _ _ hy hz
    simp [inner_add_right, hy, hz]
  · intro r y _ hy
    simp [real_inner_smul_right, hy]

/-- Below `2n`, the only possible Laplacian eigenvalues are the
constant, linear and symmetric quadratic eigenvalues. -/
theorem transpositionLaplacianLp_eigen_eq_of_lt (hn : 3 ≤ n) (hsum : ∑ i, κ i = n)
    {a : ℝ} (ha : a < 2 * (n : ℝ))
    {x : EuclideanSpace ℝ (Multislice n c κ)} (hx : x ≠ 0)
    (heig : transpositionLaplacianLp κ x = a • x) :
    a = 0 ∨ a = (n : ℝ) ∨ a = 2 * ((n : ℝ) - 1) := by
  by_cases ha₀ : a = 0
  · exact Or.inl ha₀
  by_cases han : a = (n : ℝ)
  · exact Or.inr (Or.inl han)
  right
  right
  have hQ := eigenspace_transpositionLaplacianLp_le_quadratic_of_lt hn hsum ha
    (Module.End.mem_eigenspace_iff.2 heig)
  have hA := transpositionLaplacianLp_eigen_orthogonal_affine (by omega) hsum ha₀ han heig
  have hy := (transpositionLaplacianLp_isSymmetric (by omega : 2 ≤ n) hsum).eq_smul_shift_of_quadratic_mem
    (fun y hy => transpositionLaplacianLp_mem_affineCoordinateSpan (by omega) hy) hA
    (transpositionLaplacianLp_quadratic_mem_affine (by omega) hQ)
  rw [heig, ← sub_smul, map_smul, heig, smul_comm (2 * (n : ℝ))] at hy
  have hz : (a - 2 * ((n : ℝ) - 1)) • ((a - 2 * (n : ℝ)) • x) = 0 := by
    rw [sub_smul a (2 * (n : ℝ)) x, smul_sub, hy, sub_self]
  have hinner : (a - 2 * (n : ℝ)) • x ≠ 0 := smul_ne_zero (sub_ne_zero.2 ha.ne) hx
  exact sub_eq_zero.1 ((smul_eq_zero.1 hz).resolve_right hinner)

/-- On the quadratic space orthogonal to degree one, the two spectral
components are orthogonal and have eigenvalues `2(n - 1)` and `2n`. -/
theorem exists_quadratic_eigen_decomposition (hn : 2 ≤ n) (hsum : ∑ i, κ i = n)
    {x : EuclideanSpace ℝ (Multislice n c κ)}
    (hQ : x ∈ quadraticCoordinateSpan κ) (hA : x ∈ (affineCoordinateSpan κ)ᗮ) :
    ∃ y z, x = y + z ∧
      y ∈ quadraticCoordinateSpan κ ⊓ (affineCoordinateSpan κ)ᗮ ∧
      z ∈ quadraticCoordinateSpan κ ⊓ (affineCoordinateSpan κ)ᗮ ∧
      transpositionLaplacianLp κ y = (2 * ((n : ℝ) - 1)) • y ∧
      transpositionLaplacianLp κ z = (2 * (n : ℝ)) • z ∧ ⟪y, z⟫_ℝ = 0 := by
  let T := transpositionLaplacianLp (n := n) κ
  let R := quadraticCoordinateSpan (n := n) κ ⊓ (affineCoordinateSpan κ)ᗮ
  let a : ℝ := 2 * ((n : ℝ) - 1)
  let b : ℝ := 2 * (n : ℝ)
  have hab : a < b := by dsimp [a, b]; linarith
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hs := transpositionLaplacianLp_isSymmetric hn hsum
  have hAinv := fun y hy => transpositionLaplacianLp_mem_affineCoordinateSpan (κ := κ) hn (x := y) hy
  have hx : x ∈ R := ⟨hQ, hA⟩
  let d := T x - a • x
  let z := (b - a)⁻¹ • d
  let y := x - z
  have hd : d ∈ R := R.sub_mem
    ⟨transpositionLaplacianLp_mem_quadraticCoordinateSpan hn hQ,
      hs.mem_orthogonal_of_invariant hAinv hA⟩ (R.smul_mem a hx)
  have heig : T d = b • d := hs.eq_smul_shift_of_quadratic_mem hAinv hA
    (transpositionLaplacianLp_quadratic_mem_affine hn hQ)
  have hz : T z = b • z := by
    dsimp [z]
    rw [map_smul, heig, smul_comm]
  have hfactor : (b - a) • z = d := by
    dsimp [z]
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hTx : T x = a • x + (b - a) • z := by rw [hfactor]; simp [d]
  have hy : T y = a • y := by
    dsimp only [y]
    rw [map_sub, hTx, hz]
    module
  refine ⟨y, z, (sub_add_cancel x z).symm, R.sub_mem hx (R.smul_mem _ hd), R.smul_mem _ hd, hy, hz, ?_⟩
  have h := hs y z
  change ⟪T y, z⟫_ℝ = ⟪y, T z⟫_ℝ at h
  rw [hy, hz, real_inner_smul_left y z a, real_inner_smul_right y z b] at h
  have hz' : (b - a) * ⟪y, z⟫_ℝ = 0 := by rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.1 hz').resolve_left hne

end Slice.FKN
