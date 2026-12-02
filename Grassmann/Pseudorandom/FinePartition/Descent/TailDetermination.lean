import Grassmann.Pseudorandom.FinePartition.Coordinates
import Grassmann.Pseudorandom.FinePartition.Wiring

/-!
# Lemma A.3: determination of the tail coordinates

Coordinate facts for the basis `wBasis` of a `TriangularPartition` (Lemma A.3 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC
TR18-006, Appendix A), which has two successive pivot blocks: A₈ = `{p_i + σ(q) : i ∈ Δ₁}` and
A₉ = `B₂ ∪ … ∪ B_m`, indexed by `Δ_{[2:m]}` (families of basis (19)).  The A₈ coefficient of
`x ∈ W` is its matched `Δ₁` `P`-coordinate (`a8Coeff_eq_pDeltaOne`).  Once the A₈
coefficients and the `Q`-tail coordinates (the `qBasis` coordinates at `Δ_{[2:m]}`) vanish, all
A₉ coefficients vanish (`a9Coeff_eq_zero_of_a8Coeff_qTail_eq_zero`); once the A₉ coefficients
vanish, so do the `Δ_{[2:m]}` `P`-coordinates (`pDeltaTail_eq_zero_of_a9Coeff_eq_zero`).  These
facts are used in the analysis of equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom.FinePartition

universe u v w

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- The A₈ coefficient of `x ∈ W` at `d ∈ Δ₁` equals the `pBasis` coordinate of the first
component of `x` at the matched index of `d`. -/
theorem a8Coeff_eq_pDeltaOne
    [FiniteDimensional K (P × Q)]
    {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (x : W) (d : H.delta1) :
    H.wBasis.repr x (Sum.inl (Sum.inl (Sum.inl d))) =
      H.pBasis.repr x.1.1 (delta1PIndex H d) := by
  classical
  let pRead : W →ₗ[K] K :=
    (Finsupp.lapply (delta1PIndex H d)).comp
      (H.pBasis.repr.toLinearMap.comp
        ((LinearMap.fst K P Q).domRestrict W))
  have hx := congrArg pRead (H.wBasis.sum_repr x)
  change pRead (∑ i, (H.wBasis.repr x) i • H.wBasis i) = pRead x at hx
  rw [map_sum] at hx
  simp only [map_smul] at hx
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type] at hx
  change _ = H.pBasis.repr x.1.1 (delta1PIndex H d) at hx
  simp only [pRead, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lapply_apply] at hx
  have hA8 (i : H.delta1) :
      H.pBasis.repr
          (((LinearMap.fst K P Q).domRestrict W)
            (H.wBasis (Sum.inl (Sum.inl (Sum.inl i)))))
          (delta1PIndex H d) =
        if i = d then 1 else 0 := by
    change H.pBasis.repr (a8PCoordinate H i) (delta1PIndex H d) = _
    rw [a8PCoordinate_repr]
    by_cases hid : i = d
    · subst i
      simp
    · have hindex : delta1PIndex H i ≠ delta1PIndex H d := by
        intro h
        have h' := congrArg H.partition h
        simp [delta1PIndex] at h'
        exact hid h'
      simp [hid, hindex]
  simp_rw [hA8] at hx
  have hA9 (j : H.deltaTail) :
      H.pBasis.repr
          (((LinearMap.fst K P Q).domRestrict W)
            (H.wBasis (Sum.inl (Sum.inl (Sum.inr j)))))
          (delta1PIndex H d) = 0 := by
    change H.pBasis.repr (a9PCorrection H j) (delta1PIndex H d) = 0
    apply a9PCorrection_repr_eq_zero_of_not_tailOmega H
    rintro ⟨slot, hslot⟩
    have h := congrArg H.partition hslot
    rcases slot with j | o | o <;>
      simp [tailOmegaPIndex, delta1PIndex] at h
  simp_rw [hA9] at hx
  have hA10 (o : H.omega1 ⊕ H.omega2) :
      H.pBasis.repr
          (((LinearMap.fst K P Q).domRestrict W)
            (H.wBasis (Sum.inl (Sum.inr o))))
          (delta1PIndex H d) = 0 := by
    change H.pBasis.repr (a10PCoordinate H o) (delta1PIndex H d) = 0
    rw [a10PCoordinate_repr]
    have hindex : a10PIndex H o ≠ delta1PIndex H d := by
      intro h
      have h' := congrArg H.partition h
      rcases o with o | o <;>
        simp [a10PIndex, delta1PIndex] at h'
    simp [hindex]
  simp_rw [hA10] at hx
  have hA11 (o : H.omega2) :
      H.pBasis.repr
          (((LinearMap.fst K P Q).domRestrict W) (H.wBasis (Sum.inr o)))
          (delta1PIndex H d) = 0 := by
    change H.pBasis.repr (a11PCoordinate H o) (delta1PIndex H d) = 0
    rw [a11PCoordinate_repr]
    rfl
  simp_rw [hA11] at hx
  simp at hx
  exact hx

/-- Under the A₁₀ support condition `a10QSupported`, if the A₈ coefficients of `x ∈ W` and
the `qBasis` coordinates of its second component at the `Δ_{[2:m]}` indices all vanish, then
every A₉ coefficient of `x` vanishes (by triangularity of the A₉ block). -/
theorem a9Coeff_eq_zero_of_a8Coeff_qTail_eq_zero
    [FiniteDimensional K (P × Q)]
    {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (hsupport : a10QSupported H) (x : W)
    (hA8 : ∀ i : H.delta1,
      H.wBasis.repr x (Sum.inl (Sum.inl (Sum.inl i))) = 0)
    (hQ : ∀ j : H.deltaTail,
      H.qBasis.repr x.1.2 (deltaTailQIndex H j) = 0) :
    ∀ j : H.deltaTail,
      H.wBasis.repr x (Sum.inl (Sum.inl (Sum.inr j))) = 0 := by
  classical
  intro j
  let qRead : W →ₗ[K] K :=
    (Finsupp.lapply (deltaTailQIndex H j)).comp
      (H.qBasis.repr.toLinearMap.comp
        ((LinearMap.snd K P Q).domRestrict W))
  have hx := congrArg qRead (H.wBasis.sum_repr x)
  change qRead (∑ i, (H.wBasis.repr x) i • H.wBasis i) = qRead x at hx
  rw [map_sum] at hx
  simp only [map_smul] at hx
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type] at hx
  change _ = H.qBasis.repr x.1.2 (deltaTailQIndex H j) at hx
  rw [hQ j] at hx
  simp only [qRead, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lapply_apply] at hx
  simp only [hA8, zero_smul, Finset.sum_const_zero, zero_add] at hx
  have hA9 (k : H.deltaTail) :
      H.qBasis.repr
          (((LinearMap.snd K P Q).domRestrict W)
            (H.wBasis (Sum.inl (Sum.inl (Sum.inr k)))))
          (deltaTailQIndex H j) = if k = j then 1 else 0 := by
    change H.qBasis.repr (a9QCoordinate H k) (deltaTailQIndex H j) = _
    rw [a9QCoordinate_repr]
    by_cases hkj : k = j
    · subst k
      simp
    · have hindex : deltaTailQIndex H k ≠ deltaTailQIndex H j := by
        intro h
        have h' := congrArg H.partition h
        simp [deltaTailQIndex] at h'
        exact hkj h'
      simp [hkj, hindex]
  simp_rw [hA9] at hx
  have hA10 (k : H.omega1 ⊕ H.omega2) :
      H.qBasis.repr
          (((LinearMap.snd K P Q).domRestrict W)
            (H.wBasis (Sum.inl (Sum.inr k))))
          (deltaTailQIndex H j) = 0 := by
    change H.qBasis.repr (a10QCorrection H k) (deltaTailQIndex H j) = 0
    apply a10QCorrection_repr_eq_zero_of_not_omega1 H hsupport
    rintro ⟨o, ho⟩
    have h := congrArg H.partition ho
    simp [omega1QIndex, deltaTailQIndex] at h
  simp_rw [hA10] at hx
  have hA11 (o : H.omega2) :
      H.qBasis.repr
          (((LinearMap.snd K P Q).domRestrict W) (H.wBasis (Sum.inr o)))
          (deltaTailQIndex H j) = 0 := by
    change H.qBasis.repr (a11QCoordinate H o) (deltaTailQIndex H j) = 0
    rw [a11QCoordinate_repr]
    have hindex : a11QIndex H o ≠ deltaTailQIndex H j := by
      intro h
      have h' := congrArg H.partition h
      simp [a11QIndex, deltaTailQIndex] at h'
    simp [hindex]
  simp_rw [hA11] at hx
  simp at hx
  exact hx

/-- If every A₉ coefficient of `x ∈ W` vanishes, then the `pBasis` coordinates of the first
component of `x` at the `Δ_{[2:m]}` indices vanish as well. -/
theorem pDeltaTail_eq_zero_of_a9Coeff_eq_zero
    [FiniteDimensional K (P × Q)]
    {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) (x : W)
    (hA9 : ∀ j : H.deltaTail,
      H.wBasis.repr x (Sum.inl (Sum.inl (Sum.inr j))) = 0) :
    ∀ j : H.deltaTail,
      H.pBasis.repr x.1.1 (tailOmegaPIndex H (Sum.inl j)) = 0 := by
  classical
  intro j
  let pRead : W →ₗ[K] K :=
    (Finsupp.lapply (tailOmegaPIndex H (Sum.inl j))).comp
      (H.pBasis.repr.toLinearMap.comp
        ((LinearMap.fst K P Q).domRestrict W))
  have hx := congrArg pRead (H.wBasis.sum_repr x)
  change pRead (∑ i, (H.wBasis.repr x) i • H.wBasis i) = pRead x at hx
  rw [map_sum] at hx
  simp only [map_smul] at hx
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type] at hx
  change _ = H.pBasis.repr x.1.1
    (tailOmegaPIndex H (Sum.inl j)) at hx
  simp only [pRead, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lapply_apply] at hx
  have hA8 (i : H.delta1) :
      H.pBasis.repr
          (((LinearMap.fst K P Q).domRestrict W)
            (H.wBasis (Sum.inl (Sum.inl (Sum.inl i)))))
          (tailOmegaPIndex H (Sum.inl j)) = 0 := by
    change H.pBasis.repr (a8PCoordinate H i)
      (tailOmegaPIndex H (Sum.inl j)) = 0
    rw [a8PCoordinate_repr]
    have hindex : delta1PIndex H i ≠
        tailOmegaPIndex H (Sum.inl j) := by
      intro h
      have h' := congrArg H.partition h
      simp [delta1PIndex, tailOmegaPIndex] at h'
    simp [hindex]
  simp_rw [hA8] at hx
  simp only [hA9, zero_smul, Finset.sum_const_zero] at hx
  have hA10 (k : H.omega1 ⊕ H.omega2) :
      H.pBasis.repr
          (((LinearMap.fst K P Q).domRestrict W)
            (H.wBasis (Sum.inl (Sum.inr k))))
          (tailOmegaPIndex H (Sum.inl j)) = 0 := by
    change H.pBasis.repr (a10PCoordinate H k)
      (tailOmegaPIndex H (Sum.inl j)) = 0
    rw [a10PCoordinate_repr]
    have hindex : a10PIndex H k ≠ tailOmegaPIndex H (Sum.inl j) := by
      intro h
      have h' := congrArg H.partition h
      rcases k with o | o <;>
        simp [a10PIndex, tailOmegaPIndex] at h'
    simp [hindex]
  simp_rw [hA10] at hx
  have hA11 (o : H.omega2) :
      H.pBasis.repr
          (((LinearMap.fst K P Q).domRestrict W) (H.wBasis (Sum.inr o)))
          (tailOmegaPIndex H (Sum.inl j)) = 0 := by
    change H.pBasis.repr (a11PCoordinate H o)
      (tailOmegaPIndex H (Sum.inl j)) = 0
    rw [a11PCoordinate_repr]
    rfl
  simp_rw [hA11] at hx
  simp at hx
  exact hx.symm

end Grassmann.Pseudorandom.FinePartition
