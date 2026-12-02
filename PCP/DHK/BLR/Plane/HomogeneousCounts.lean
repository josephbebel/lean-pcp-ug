import PCP.DHK.BLR.Plane.Directions

/-!
# Counting homogeneous zero fibers in the BLR parameter plane

The zero fiber of a homogeneous word on `F^2` consists of the origin and whole
nonzero projective lines. This file computes its cardinality as
`1 + r * (|F| - 1)`, where `r` is the number of projective directions on which the word vanishes
(`zeroPlaneFiber_card`), and shows that pairs with zero determinant and all-zero additive
triples are accepted by the plane BLR test, for use in the folded BLR lower bound.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Projective directions on which a homogeneous plane word vanishes. -/
def zeroPlaneDirections (h : HadAmbient F 2 → F) : Finset (PlaneDirection F) :=
  Finset.univ.filter fun d => h (PlaneDirection.point d) = 0

/-- Number of projective directions on which a homogeneous plane word vanishes. -/
def zeroPlaneDirectionCount (h : HadAmbient F 2 → F) : ℕ :=
  (zeroPlaneDirections h).card

theorem mem_zeroPlaneDirections (h : HadAmbient F 2 → F) (d : PlaneDirection F) :
    d ∈ zeroPlaneDirections h ↔ h (PlaneDirection.point d) = 0 := by
  simp [zeroPlaneDirections]

omit [Fintype F] [DecidableEq F] in
/--
For a homogeneous word, vanishing is invariant under nonzero scalar movement
along a projective direction.
-/
theorem homogeneous_zero_smul_direction_iff
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h)
    (d : PlaneDirection F) (u : Fˣ) :
    h ((u : F) • PlaneDirection.point d) = 0 ↔
      h (PlaneDirection.point d) = 0 := by
  rw [hh (u : F) (PlaneDirection.point d)]
  constructor
  · intro hzero
    exact mul_eq_zero.mp hzero |>.resolve_left u.ne_zero
  · intro hzero
    rw [hzero, mul_zero]

/-- The zero-fiber predicate after decomposing a plane point into origin or direction data. -/
def zeroDirectionOption (h : HadAmbient F 2 → F) :
    Option (PlaneDirection F × Fˣ) → Prop
  | none => True
  | some du => du.1 ∈ zeroPlaneDirections h

theorem planeParam_zero_iff_zeroDirectionOption
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h) (t : HadPlaneParam F) :
    h t = 0 ↔
      zeroDirectionOption h ((planeParamZeroOrDirectionUnitEquiv (F := F)) t) := by
  classical
  cases ht : planeParamToZeroOrDirectionUnit (F := F) t with
  | none =>
      have ht_zero : t = 0 := by
        have hleft := (planeParamZeroOrDirectionUnitEquiv (F := F)).left_inv t
        unfold planeParamZeroOrDirectionUnitEquiv at hleft
        change zeroOrDirectionUnitToPlaneParam
            (planeParamToZeroOrDirectionUnit (F := F) t) = t at hleft
        rw [ht] at hleft
        exact hleft.symm
      constructor
      · intro _h
        simp [planeParamZeroOrDirectionUnitEquiv, ht, zeroDirectionOption]
      · intro _h
        rw [ht_zero]
        exact hh.zero
  | some du =>
      rcases du with ⟨d, u⟩
      have ht_decomp : t = (u : F) • PlaneDirection.point d := by
        have hleft := (planeParamZeroOrDirectionUnitEquiv (F := F)).left_inv t
        unfold planeParamZeroOrDirectionUnitEquiv at hleft
        change zeroOrDirectionUnitToPlaneParam
            (planeParamToZeroOrDirectionUnit (F := F) t) = t at hleft
        rw [ht] at hleft
        exact hleft.symm
      constructor
      · intro htzero
        have heq : (planeParamZeroOrDirectionUnitEquiv (F := F)) t = some (d, u) := ht
        rw [heq]
        change d ∈ zeroPlaneDirections h
        rw [mem_zeroPlaneDirections]
        rw [ht_decomp] at htzero
        exact (homogeneous_zero_smul_direction_iff hh d u).mp htzero
      · intro hd
        have heq : (planeParamZeroOrDirectionUnitEquiv (F := F)) t = some (d, u) := ht
        rw [heq] at hd
        change d ∈ zeroPlaneDirections h at hd
        rw [ht_decomp]
        exact (homogeneous_zero_smul_direction_iff hh d u).mpr
          ((mem_zeroPlaneDirections h d).mp hd)

/-- Transport the zero fiber through the origin-or-direction decomposition. -/
def zeroFiberEquivZeroDirectionOption
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h) :
    {t : HadPlaneParam F // h t = 0} ≃
      {o : Option (PlaneDirection F × Fˣ) // zeroDirectionOption h o} :=
  Equiv.subtypeEquiv (planeParamZeroOrDirectionUnitEquiv (F := F))
    (planeParam_zero_iff_zeroDirectionOption (F := F) hh)

/-- The zero-direction option subtype is the origin plus a zero direction and nonzero scalar. -/
def zeroDirectionOptionSubtypeEquiv (h : HadAmbient F 2 → F) :
    {o : Option (PlaneDirection F × Fˣ) // zeroDirectionOption h o} ≃
      Unit ⊕ ({d : PlaneDirection F // d ∈ zeroPlaneDirections h} × Fˣ) where
  toFun o := by
    cases o with
    | mk o ho =>
        cases o with
        | none => exact Sum.inl ()
        | some du => exact Sum.inr ((⟨du.1, ho⟩), du.2)
  invFun s := by
    cases s with
    | inl _ => exact ⟨none, trivial⟩
    | inr du => exact ⟨some (du.1.1, du.2), du.1.2⟩
  left_inv o := by
    cases o with
    | mk o ho =>
        cases o with
        | none => rfl
        | some du => rfl
  right_inv s := by
    cases s with
    | inl u =>
        cases u
        rfl
    | inr du =>
        rfl

/--
The zero fiber of a homogeneous word is the origin plus all nonzero scalars on
the zero projective directions.
-/
def zeroFiberEquivOriginSumDirections
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h) :
    {t : HadPlaneParam F // h t = 0} ≃
      Unit ⊕ ({d : PlaneDirection F // d ∈ zeroPlaneDirections h} × Fˣ) :=
  (zeroFiberEquivZeroDirectionOption (F := F) hh).trans
    (zeroDirectionOptionSubtypeEquiv (F := F) h)

/-- The zero fiber of a homogeneous plane word has `1 + r * (|F| - 1)` points, where `r` is the
number of projective directions on which the word vanishes. -/
theorem zeroPlaneFiber_card
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h) :
    Fintype.card {t : HadPlaneParam F // h t = 0} =
      1 + zeroPlaneDirectionCount h * (Fintype.card F - 1) := by
  classical
  calc
    Fintype.card {t : HadPlaneParam F // h t = 0}
        =
      Fintype.card
        (Unit ⊕ ({d : PlaneDirection F // d ∈ zeroPlaneDirections h} × Fˣ)) := by
        exact Fintype.card_congr (zeroFiberEquivOriginSumDirections (F := F) hh)
    _ =
      1 + Fintype.card ({d : PlaneDirection F // d ∈ zeroPlaneDirections h} × Fˣ) := by
        simp
    _ =
      1 + zeroPlaneDirectionCount h * Fintype.card Fˣ := by
        simp [zeroPlaneDirectionCount]
    _ =
      1 + zeroPlaneDirectionCount h * (Fintype.card F - 1) := by
        rw [Fintype.card_units]

/-- Difference between a plane word and a plane-linear candidate. -/
def planeLinearDiscrepancy
    (h : HadAmbient F 2 → F) (L : HadAmbient F 2 →ₗ[F] F) :
    HadAmbient F 2 → F :=
  fun t => h t - L t

omit [Fintype F] [DecidableEq F] in
theorem planeLinearDiscrepancy_homogeneous
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h)
    (L : HadAmbient F 2 →ₗ[F] F) :
    HomogeneousWord (planeLinearDiscrepancy h L) := by
  intro a t
  unfold planeLinearDiscrepancy
  rw [hh a t, map_smul]
  ring

/-- Number of projective directions where a plane word agrees with a linear candidate. -/
def planeLinearAgreementDirectionCount
    (h : HadAmbient F 2 → F) (L : HadAmbient F 2 →ₗ[F] F) : ℕ :=
  zeroPlaneDirectionCount (planeLinearDiscrepancy h L)

omit [Fintype F] [DecidableEq F] in
theorem HomogeneousWord.add_smul_self
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h)
    (a : F) (u : HadAmbient F 2) :
    h u + h (a • u) = h (u + a • u) := by
  calc
    h u + h (a • u) = (1 + a) * h u := by
      rw [hh a u]
      ring
    _ = h ((1 + a) • u) := by
      rw [hh (1 + a) u]
    _ = h (u + a • u) := by
      congr 1
      rw [add_smul, one_smul]

omit [Fintype F] [DecidableEq F] in
theorem planeParamDet_zero_exists_smul
    {u v : HadPlaneParam F} (hdet : planeParamDet u v = 0) :
    (∃ a : F, v = a • u) ∨ (∃ a : F, u = a • v) := by
  by_cases hu0 : u 0 = 0
  · by_cases hu1 : u 1 = 0
    · right
      refine ⟨0, ?_⟩
      rw [zero_smul]
      exact planeParam_eq_zero_of_coords_zero hu0 hu1
    · have hv0 : v 0 = 0 := by
        unfold planeParamDet at hdet
        rw [hu0, zero_mul, zero_sub] at hdet
        have hprod : u 1 * v 0 = 0 := neg_eq_zero.mp hdet
        exact mul_eq_zero.mp hprod |>.resolve_left hu1
      left
      refine ⟨v 1 / u 1, ?_⟩
      apply planeParam_ext
      · simp [hv0, hu0]
      · rw [Pi.smul_apply]
        simp [smul_eq_mul, div_eq_mul_inv, hu1]
  · left
    refine ⟨v 0 / u 0, ?_⟩
    have hv1 : v 1 = (v 0 / u 0) * u 1 := by
      unfold planeParamDet at hdet
      have hmain : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp hdet
      calc
        v 1 = ((u 0)⁻¹ * u 0) * v 1 := by
          rw [inv_mul_cancel₀ hu0, one_mul]
        _ = (u 0)⁻¹ * (u 0 * v 1) := by ring
        _ = (u 0)⁻¹ * (u 1 * v 0) := by rw [hmain]
        _ = (v 0 / u 0) * u 1 := by
          ring_nf
    apply planeParam_ext
    · rw [Pi.smul_apply]
      simp [smul_eq_mul, div_eq_mul_inv, hu0]
    · rw [Pi.smul_apply]
      simp [smul_eq_mul, hv1]

omit [Fintype F] [DecidableEq F] in
theorem homogeneous_planeBLR_accepts_of_det_zero
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h)
    {u v : HadPlaneParam F} (hdet : planeParamDet u v = 0) :
    h u + h v = h (u + v) := by
  rcases planeParamDet_zero_exists_smul (F := F) hdet with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact hh.add_smul_self a u
  · simpa [add_comm] using hh.add_smul_self a v

omit [Fintype F] [DecidableEq F] in
theorem homogeneous_planeBLR_accepts_of_three_zero
    {h : HadAmbient F 2 → F} {u v : HadPlaneParam F}
    (hu : h u = 0) (hv : h v = 0) (huv : h (u + v) = 0) :
    h u + h v = h (u + v) := by
  rw [hu, hv, huv, add_zero]

omit [DecidableEq F] in
/--
For a homogeneous plane word, the probability that a pair `(u, v)` has zero determinant or
that `h u`, `h v`, `h (u + v)` all vanish is at most the BLR acceptance probability.
-/
theorem degenerate_or_zeroTriple_eventProb_le_planeWordBLR
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h) :
    eventProb (fun uv : HadPlaneParam F × HadPlaneParam F =>
        planeParamDet uv.1 uv.2 = 0 ∨
          (h uv.1 = 0 ∧ h uv.2 = 0 ∧ h (uv.1 + uv.2) = 0)) ≤
      planeWordBLRAcceptProb (F := F) h := by
  unfold planeWordBLRAcceptProb globalBLRAcceptProb
  exact eventProb_mono fun uv huv =>
    huv.elim
      (fun hdet => homogeneous_planeBLR_accepts_of_det_zero (F := F) hh hdet)
      (fun hzero =>
        homogeneous_planeBLR_accepts_of_three_zero
          (F := F) hzero.1 hzero.2.1 hzero.2.2)

end HadLintest

end

end PCP.DHK
