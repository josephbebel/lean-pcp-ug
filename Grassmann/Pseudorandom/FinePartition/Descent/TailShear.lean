import Grassmann.Pseudorandom.FinePartition.Descent.TailDetermination

/-!
# Lemma A.3: the tail shear

For a `TriangularPartition` of `W` (Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion*, ECCC TR18-006, Appendix A) satisfying
`a10QSupported`: once the coefficients of `x ∈ W` on the family A₈ = `{p_i + σ(q) : i ∈ Δ₁}` of
basis (19) vanish, its `Q`-tail coordinates (the `qBasis` coordinates at `Δ_{[2:m]}`) are exactly
its coefficients on the family A₉ = `B₂ ∪ … ∪ B_m`.  Consequently the `P`-tail coordinates of `x`
(the `pBasis` coordinates at `Δ_{[2:m]}`) are the image of its `Q`-tail coordinates under a fixed
linear map `deltaTailShear` (`pDeltaTail_eq_shear_qDeltaTail_of_a8Coeff_eq_zero`).
-/

noncomputable section

namespace Grassmann.Pseudorandom.FinePartition

universe u v w

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- Under `a10QSupported`, if the A₈ coefficients of `x ∈ W` vanish, then each A₉
coefficient of `x` equals the corresponding `Q`-tail coordinate of `x`. -/
theorem a9Coeff_eq_qDeltaTail_of_a8Coeff_eq_zero
    [FiniteDimensional K (P × Q)]
    {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (hsupport : a10QSupported H) (x : W)
    (hA8 : ∀ i : H.delta1,
      H.wBasis.repr x (Sum.inl (Sum.inl (Sum.inl i))) = 0) :
    ∀ j : H.deltaTail,
      H.wBasis.repr x (Sum.inl (Sum.inl (Sum.inr j))) =
        H.qBasis.repr x.1.2 (deltaTailQIndex H j) := by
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

/-- Each `P`-tail coordinate of `x ∈ W` is the sum over `k ∈ Δ_{[2:m]}` of the A₉ coefficient
of `x` at `k` times the same `P`-coordinate of the A₉ correction `a9PCorrection H k`. -/
theorem pDeltaTail_eq_sum_a9
    [FiniteDimensional K (P × Q)]
    {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) (x : W) :
    ∀ j : H.deltaTail,
      H.pBasis.repr x.1.1 (tailOmegaPIndex H (Sum.inl j)) =
        ∑ k : H.deltaTail,
          H.wBasis.repr x (Sum.inl (Sum.inl (Sum.inr k))) •
            H.pBasis.repr (a9PCorrection H k)
              (tailOmegaPIndex H (Sum.inl j)) := by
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

/-- The tail shear of Lemma A.3: the linear map on `deltaTail → K` whose matrix entry at
`(j, k)` is the `P`-tail coordinate at `j` of the A₉ correction `a9PCorrection H k`. -/
noncomputable def deltaTailShear
    [FiniteDimensional K (P × Q)]
    {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :
    (H.deltaTail → K) →ₗ[K] (H.deltaTail → K) :=
  Fintype.linearCombination K (fun k j =>
    H.pBasis.repr (a9PCorrection H k)
      (tailOmegaPIndex H (Sum.inl j)))

/-- Tail shear of Lemma A.3: under `a10QSupported`, if the A₈ coefficients of `x ∈ W` vanish,
then the `P`-tail coordinates of `x` are the image of its `Q`-tail coordinates under
`deltaTailShear H`. -/
theorem pDeltaTail_eq_shear_qDeltaTail_of_a8Coeff_eq_zero
    [FiniteDimensional K (P × Q)]
    {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (hsupport : a10QSupported H) (x : W)
    (hA8 : ∀ i : H.delta1,
      H.wBasis.repr x (Sum.inl (Sum.inl (Sum.inl i))) = 0) :
    (fun j : H.deltaTail =>
      H.pBasis.repr x.1.1 (tailOmegaPIndex H (Sum.inl j))) =
      deltaTailShear H (fun j : H.deltaTail =>
        H.qBasis.repr x.1.2 (deltaTailQIndex H j)) := by
  funext j
  rw [pDeltaTail_eq_sum_a9 H x j]
  simp only [deltaTailShear, Fintype.linearCombination_apply,
    Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [a9Coeff_eq_qDeltaTail_of_a8Coeff_eq_zero H hsupport x hA8 k]

end Grassmann.Pseudorandom.FinePartition
