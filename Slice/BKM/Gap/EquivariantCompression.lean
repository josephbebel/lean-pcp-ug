import Slice.BKM.Gap.Compression

/-!
# The compression lemma for an arbitrary equivariant operator

`Slice.BKM.Gap.Compression` proves the compression lemma of Braverman–Khot–Lifshitz–Minzer
(BKLM), *An Invariance Principle for the Multi-slice, with Applications*, Section 3, for the BKM
walk operator. That argument uses only three properties of `walkE`: it commutes with the
coordinate action, it is symmetric, and it preserves each level space. This file proves the same
three statements for any operator with these properties (`exists_degenJunta_eigenvector_of_comm`,
`abs_eigenvalue_le_of_degenJunta_bound_of_comm`, `levelE_bound_of_comm`). The isoperimetric
comparison of `Slice.BKM.Gap.Isoperimetry` applies them to the transposition average.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators InnerProductSpace

/-- **Compression.** If `R` commutes with the coordinate action and `f ≠ 0` is an eigenvector of
`R` in the level-`k` space (`k ≥ 1`), then some nonzero completely degenerate `k`-coordinate junta
is an eigenvector of `R` with the same eigenvalue. This is BKLM's decomposition of low-degree
eigenvectors, for an arbitrary equivariant operator. -/
theorem exists_degenJunta_eigenvector_of_comm (n k : ℕ) (hk : 1 ≤ k)
    (R : FnSpace n →ₗ[ℝ] FnSpace n)
    (hcomm : ∀ (σ : Equiv.Perm (Fin (6 * n))) (v : FnSpace n), actE n σ (R v) = R (actE n σ v))
    (μ : ℝ) (f : FnSpace n) (hf : f ∈ levelE n k) (hf0 : f ≠ 0)
    (hfe : R f = μ • f) :
    ∃ (J : Finset (Fin (6 * n))) (g : FnSpace n),
      J.card = k ∧ g ∈ degenJuntaE n J k ∧ g ≠ 0 ∧ R g = μ • g := by
  classical
  set K : Submodule ℝ (FnSpace n) :=
    LinearMap.ker (R - μ • LinearMap.id) with hKdef
  have hmemK : ∀ w : FnSpace n, w ∈ K ↔ R w = μ • w := by
    intro w
    rw [hKdef, LinearMap.mem_ker]
    constructor
    · intro h
      have h' : R w - μ • w = 0 := h
      exact sub_eq_zero.mp h'
    · intro h
      show R w - μ • w = 0
      rw [h, sub_self]
  have hKinv : ∀ (τ : Equiv.Perm (Fin (6 * n))) (w : FnSpace n), w ∈ K → actE n τ w ∈ K := by
    intro τ w hw
    rw [hmemK] at hw ⊢
    rw [← hcomm, hw, map_smul]
  set S : Submodule ℝ (FnSpace n) := K ⊓ (lowDegE n (k - 1))ᗮ with hSdef
  have hSinv : ∀ (τ : Equiv.Perm (Fin (6 * n))) (w : FnSpace n), w ∈ S → actE n τ w ∈ S := by
    intro τ w hw
    exact ⟨hKinv τ w hw.1, actE_mem_orthogonal_lowDegE n τ (k - 1) w hw.2⟩
  have hfS : f ∈ lowDegE n k ⊓ S := ⟨hf.1, (hmemK f).mpr hfe, hf.2⟩
  have hmem := lowDegE_inf_le n k S hSinv hfS
  by_contra hcon
  push Not at hcon
  have hbot : ∀ J : {J : Finset (Fin (6 * n)) // J.card ≤ k}, juntaE n J.1 ⊓ S = ⊥ := by
    intro J
    rw [Submodule.eq_bot_iff]
    intro g hg
    by_contra hg0
    have hgJ : g ∈ juntaE n J.1 := hg.1
    have hgK : g ∈ K := hg.2.1
    have hgperp : g ∈ (lowDegE n (k - 1))ᗮ := hg.2.2
    have hcard : J.1.card = k := by
      by_contra hne
      have hlt : J.1.card ≤ k - 1 := by
        have := J.2
        omega
      have hglow : g ∈ lowDegE n (k - 1) := juntaE_le_lowDegE n hlt hgJ
      have hzero : ⟪g, g⟫_ℝ = 0 := hgperp g hglow
      exact hg0 (inner_self_eq_zero.mp hzero)
    exact hcon J.1 g hcard ⟨hgJ, hgperp⟩ hg0 ((hmemK g).mp hgK)
  have hsupbot :
      (⨆ J : {J : Finset (Fin (6 * n)) // J.card ≤ k}, (juntaE n J.1 ⊓ S)) = ⊥ := by
    rw [iSup_congr hbot, iSup_bot]
  rw [hsupbot] at hmem
  exact hf0 (Submodule.mem_bot ℝ |>.mp hmem)

/-- An eigenvalue of an equivariant operator `R` on the level-`k` space is bounded by any bound
valid on the degenerate `k`-coordinate juntas. -/
lemma abs_eigenvalue_le_of_degenJunta_bound_of_comm (n k : ℕ) (hk : 1 ≤ k)
    (R : FnSpace n →ₗ[ℝ] FnSpace n)
    (hcomm : ∀ (σ : Equiv.Perm (Fin (6 * n))) (v : FnSpace n), actE n σ (R v) = R (actE n σ v))
    (β : ℝ)
    (hβ : ∀ (J : Finset (Fin (6 * n))) (g : FnSpace n), J.card = k →
      g ∈ degenJuntaE n J k → |⟪g, R g⟫_ℝ| ≤ β * ‖g‖ ^ 2)
    (μ : ℝ) (v : FnSpace n) (hv : v ∈ levelE n k) (hv0 : v ≠ 0)
    (hve : R v = μ • v) : |μ| ≤ β := by
  obtain ⟨J, g, hJ, hg, hg0, hge⟩ :=
    exists_degenJunta_eigenvector_of_comm n k hk R hcomm μ v hv hv0 hve
  have h1 := hβ J g hJ hg
  have h2 : ⟪g, R g⟫_ℝ = μ * ‖g‖ ^ 2 := by
    rw [hge, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [h2, abs_mul] at h1
  have hgpos : 0 < ‖g‖ ^ 2 := by
    have : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
    positivity
  have habs : |‖g‖ ^ 2| = ‖g‖ ^ 2 := abs_of_pos hgpos
  rw [habs] at h1
  exact le_of_mul_le_mul_right (by linarith [h1]) hgpos

/-- **Compression for an equivariant symmetric operator.** Let `R` commute with the coordinate
action, be symmetric and preserve the level-`k` space (`k ≥ 1`). If `|⟪g, R g⟫| ≤ β ‖g‖²` for
every completely degenerate `k`-coordinate junta `g`, then the same bound holds on the whole
level-`k` space.

Every level-`k` eigenvector produces a degenerate `k`-junta eigenvector with the same eigenvalue
(`exists_degenJunta_eigenvector_of_comm`), and the extrema of the Rayleigh quotient on the level
space are attained at eigenvectors. -/
theorem levelE_bound_of_comm (n k : ℕ) (hk : 1 ≤ k)
    (R : FnSpace n →ₗ[ℝ] FnSpace n)
    (hcomm : ∀ (σ : Equiv.Perm (Fin (6 * n))) (v : FnSpace n), actE n σ (R v) = R (actE n σ v))
    (hsymm : (R : FnSpace n →ₗ[ℝ] FnSpace n).IsSymmetric)
    (hRlev : ∀ w ∈ levelE n k, R w ∈ levelE n k)
    (β : ℝ)
    (hβ : ∀ (J : Finset (Fin (6 * n))) (g : FnSpace n), J.card = k →
      g ∈ degenJuntaE n J k → |⟪g, R g⟫_ℝ| ≤ β * ‖g‖ ^ 2)
    (h : FnSpace n) (hh : h ∈ levelE n k) :
    |⟪h, R h⟫_ℝ| ≤ β * ‖h‖ ^ 2 := by
  classical
  by_cases hh0 : h = 0
  · subst hh0
    simp
  have hinv : ∀ w ∈ levelE n k, R w ∈ levelE n k := hRlev
  set A : levelE n k →ₗ[ℝ] levelE n k := (R).restrict hinv with hAdef
  have hAcoe : ∀ w : levelE n k, ((A w : FnSpace n)) = R (w : FnSpace n) :=
    fun w => rfl
  have hAsymm : A.IsSymmetric := by
    intro x y
    have := hsymm (x : FnSpace n) (y : FnSpace n)
    simpa [Submodule.coe_inner, hAcoe] using this
  set A' : levelE n k →L[ℝ] levelE n k := A.toContinuousLinearMap with hA'def
  have hA'coe : ∀ w : levelE n k, ((A' w : FnSpace n)) = R (w : FnSpace n) :=
    fun w => hAcoe w
  have hA'sa : IsSelfAdjoint A' := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have := hAsymm x y
    simpa [hA'def] using this
  set h' : levelE n k := ⟨h, hh⟩ with hh'def
  have hh'0 : h' ≠ 0 := by
    intro hc
    exact hh0 (congrArg Subtype.val hc)
  have hnorm0 : ‖h'‖ ≠ 0 := norm_ne_zero_iff.mpr hh'0
  have hnormeq : ‖h'‖ = ‖h‖ := rfl
  -- the extremum machinery on the sphere of the level space
  have hcompact : IsCompact (Metric.sphere (0 : levelE n k) ‖h'‖) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : levelE n k) ‖h'‖).Nonempty := ⟨h', by simp⟩
  have hcont : Continuous A'.reApplyInnerSelf := A'.reApplyInnerSelf_continuous
  -- the maximum and the minimum
  obtain ⟨vp, hvp_mem, hvp_max⟩ := hcompact.exists_isMaxOn hne hcont.continuousOn
  obtain ⟨vm, hvm_mem, hvm_min⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  have hvp_norm : ‖vp‖ = ‖h'‖ := by simpa using hvp_mem
  have hvm_norm : ‖vm‖ = ‖h'‖ := by simpa using hvm_mem
  have hvp0 : vp ≠ 0 := by
    intro hc
    rw [hc] at hvp_norm
    simp at hvp_norm
    exact hnorm0 hvp_norm.symm
  have hvm0 : vm ≠ 0 := by
    intro hc
    rw [hc] at hvm_norm
    simp at hvm_norm
    exact hnorm0 hvm_norm.symm
  -- each extremum is an eigenvector
  have hvp_eig : A' vp = A'.rayleighQuotient vp • vp := by
    refine hA'sa.eq_smul_self_of_isLocalExtrOn_real ?_
    refine Or.inr (IsMaxOn.isLocalMaxOn ?_)
    rw [hvp_norm]
    exact hvp_max
  have hvm_eig : A' vm = A'.rayleighQuotient vm • vm := by
    refine hA'sa.eq_smul_self_of_isLocalExtrOn_real ?_
    refine Or.inl (IsMinOn.isLocalMinOn ?_)
    rw [hvm_norm]
    exact hvm_min
  -- transfer the eigenvalue bounds
  have hbound : ∀ (v : levelE n k), v ≠ 0 → A' v = A'.rayleighQuotient v • v →
      |A'.rayleighQuotient v| ≤ β := by
    intro v hv0 hveig
    refine abs_eigenvalue_le_of_degenJunta_bound_of_comm n k hk R hcomm β hβ _
      (v : FnSpace n) v.2 ?_ ?_
    · intro hc
      exact hv0 (Subtype.ext hc)
    · have := congrArg (fun w : levelE n k => (w : FnSpace n)) hveig
      simpa [hA'coe] using this
  have hp := hbound vp hvp0 hvp_eig
  have hm := hbound vm hvm0 hvm_eig
  -- the Rayleigh quotient at `h'` lies between the two extreme values
  have hkey : A'.reApplyInnerSelf h' = ⟪h, R h⟫_ℝ := by
    show ⟪A' h', h'⟫_ℝ = _
    rw [real_inner_comm]
    simp only [Submodule.coe_inner, hA'coe]
    try rfl
  have hnormsq : (0 : ℝ) < ‖h'‖ ^ 2 := by
    have := hnorm0
    positivity
  have hup : ⟪h, R h⟫_ℝ ≤ A'.rayleighQuotient vp * ‖h‖ ^ 2 := by
    have hle : A'.reApplyInnerSelf h' ≤ A'.reApplyInnerSelf vp := hvp_max (by simp)
    have hval : A'.reApplyInnerSelf vp = A'.rayleighQuotient vp * ‖vp‖ ^ 2 := by
      unfold ContinuousLinearMap.rayleighQuotient
      field_simp
    rw [hkey] at hle
    rw [hval, hvp_norm, hnormeq] at hle
    exact hle
  have hlow : A'.rayleighQuotient vm * ‖h‖ ^ 2 ≤ ⟪h, R h⟫_ℝ := by
    have hle : A'.reApplyInnerSelf vm ≤ A'.reApplyInnerSelf h' := hvm_min (by simp)
    have hval : A'.reApplyInnerSelf vm = A'.rayleighQuotient vm * ‖vm‖ ^ 2 := by
      unfold ContinuousLinearMap.rayleighQuotient
      field_simp
    rw [hkey] at hle
    rw [hval, hvm_norm, hnormeq] at hle
    exact hle
  have hnormsq' : (0 : ℝ) ≤ ‖h‖ ^ 2 := by positivity
  have hp' : A'.rayleighQuotient vp ≤ β := le_trans (le_abs_self _) hp
  have hm' : -β ≤ A'.rayleighQuotient vm := by
    have := neg_abs_le (A'.rayleighQuotient vm)
    linarith [hm, this]
  rw [abs_le]
  constructor
  · nlinarith [hlow, hm', hnormsq']
  · nlinarith [hup, hp', hnormsq']

end Slice.BKM.Gap
