import PCP.DHK.BLR.Plane.HomogeneousCounts

/-!
# Projective two-plane geometry for the folded BLR lower bound

This file develops the finite projective geometry used in the
Moshkovitz–Raz (MR) folded-BLR local lower bound. Two distinct
projective directions form a basis of the BLR parameter plane, and any third
distinct direction has nonzero coordinates in that basis. Those coordinates
produce many additive zero triples for a homogeneous word.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Determinant of the canonical representatives of two projective directions. -/
def directionDet (d e : PlaneDirection F) : F :=
  planeParamDet (PlaneDirection.point d) (PlaneDirection.point e)

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem directionDet_self (d : PlaneDirection F) :
    directionDet (F := F) d d = 0 := by
  cases d <;> simp [directionDet, PlaneDirection.point, planeParamDet]

omit [Fintype F] [DecidableEq F] in
/-- Canonical projective representatives are linearly independent exactly when the directions differ. -/
theorem directionDet_ne_zero_iff {d e : PlaneDirection F} :
    directionDet (F := F) d e ≠ 0 ↔ d ≠ e := by
  cases d with
  | none =>
      cases e with
      | none => simp [directionDet, PlaneDirection.point, planeParamDet]
      | some b => simp [directionDet, PlaneDirection.point, planeParamDet]
  | some a =>
      cases e with
      | none => simp [directionDet, PlaneDirection.point, planeParamDet]
      | some b =>
          constructor
          · intro hneq heq
            exact hneq (by
              cases heq
              simp [directionDet, PlaneDirection.point, planeParamDet])
          · intro hneq hzero
            apply hneq
            simp [directionDet, PlaneDirection.point, planeParamDet, sub_eq_zero] at hzero
            exact congrArg some hzero.symm

omit [Fintype F] [DecidableEq F] in
theorem directionDet_eq_zero_iff {d e : PlaneDirection F} :
    directionDet (F := F) d e = 0 ↔ d = e := by
  rw [← not_iff_not]
  simpa using (directionDet_ne_zero_iff (F := F) (d := d) (e := e))

omit [Fintype F] [DecidableEq F] in
/-- Cramer's-rule decomposition in a nondegenerate two-vector basis. -/
theorem planeParam_det_basis_decompose
    {p q x : HadPlaneParam F} (hdet : planeParamDet p q ≠ 0) :
    x =
      (planeParamDet x q / planeParamDet p q) • p +
        (planeParamDet p x / planeParamDet p q) • q := by
  apply planeParam_ext
  · have hdet' : q 1 * p 0 - q 0 * p 1 ≠ 0 := by
      simpa [planeParamDet, mul_comm, mul_left_comm, mul_assoc] using hdet
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, planeParamDet]
    field_simp [hdet']
    ring
  · have hdet' : q 1 * p 0 - q 0 * p 1 ≠ 0 := by
      simpa [planeParamDet, mul_comm, mul_left_comm, mul_assoc] using hdet
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, planeParamDet]
    field_simp [hdet']
    ring

/-- Left coordinate of `n` in the basis of directions `d,e`. -/
def directionBasisLeftCoeff (d e n : PlaneDirection F) : F :=
  directionDet (F := F) n e / directionDet (F := F) d e

/-- Right coordinate of `n` in the basis of directions `d,e`. -/
def directionBasisRightCoeff (d e n : PlaneDirection F) : F :=
  directionDet (F := F) d n / directionDet (F := F) d e

omit [Fintype F] [DecidableEq F] in
theorem directionBasis_decompose
    {d e n : PlaneDirection F} (hde : d ≠ e) :
    PlaneDirection.point n =
      directionBasisLeftCoeff (F := F) d e n • PlaneDirection.point d +
        directionBasisRightCoeff (F := F) d e n • PlaneDirection.point e := by
  unfold directionBasisLeftCoeff directionBasisRightCoeff directionDet
  exact planeParam_det_basis_decompose
    (F := F) (p := PlaneDirection.point d) (q := PlaneDirection.point e)
    (x := PlaneDirection.point n) ((directionDet_ne_zero_iff (F := F)).2 hde)

omit [Fintype F] [DecidableEq F] in
theorem directionBasisLeftCoeff_ne_zero
    {d e n : PlaneDirection F} (hde : d ≠ e) (hne : n ≠ e) :
    directionBasisLeftCoeff (F := F) d e n ≠ 0 := by
  unfold directionBasisLeftCoeff
  exact div_ne_zero ((directionDet_ne_zero_iff (F := F)).2 hne)
    ((directionDet_ne_zero_iff (F := F)).2 hde)

omit [Fintype F] [DecidableEq F] in
theorem directionBasisRightCoeff_ne_zero
    {d e n : PlaneDirection F} (hde : d ≠ e) (hdn : d ≠ n) :
    directionBasisRightCoeff (F := F) d e n ≠ 0 := by
  unfold directionBasisRightCoeff
  exact div_ne_zero ((directionDet_ne_zero_iff (F := F)).2 hdn)
    ((directionDet_ne_zero_iff (F := F)).2 hde)

omit [Fintype F] [DecidableEq F] in
/-- Nonzero scalar multiplication on a canonical direction representative is injective in the scalar. -/
theorem smul_direction_point_inj
    (d : PlaneDirection F) {a b : F}
    (h : a • PlaneDirection.point d = b • PlaneDirection.point d) :
    a = b := by
  cases d with
  | none =>
      have hcoord := congrFun h 1
      simpa [PlaneDirection.point, Pi.smul_apply, smul_eq_mul] using hcoord
  | some c =>
      have hcoord := congrFun h 0
      simpa [PlaneDirection.point, Pi.smul_apply, smul_eq_mul] using hcoord

omit [Fintype F] [DecidableEq F] in
/-- Scaling the Cramer decomposition by a common scalar. -/
theorem directionBasis_scaled_decompose
    {d e n : PlaneDirection F} (hde : d ≠ e) (t : F) :
    (t * directionBasisLeftCoeff (F := F) d e n) • PlaneDirection.point d +
        (t * directionBasisRightCoeff (F := F) d e n) • PlaneDirection.point e =
      t • PlaneDirection.point n := by
  calc
    (t * directionBasisLeftCoeff (F := F) d e n) • PlaneDirection.point d +
        (t * directionBasisRightCoeff (F := F) d e n) • PlaneDirection.point e
        =
      t • (directionBasisLeftCoeff (F := F) d e n • PlaneDirection.point d +
        directionBasisRightCoeff (F := F) d e n • PlaneDirection.point e) := by
        rw [smul_add]
        simp [mul_smul]
    _ = t • PlaneDirection.point n := by
        rw [← directionBasis_decompose (F := F) (d := d) (e := e) (n := n) hde]

omit [Fintype F] [DecidableEq F] in
theorem planeParamDet_smul_smul
    (a b : F) (u v : HadPlaneParam F) :
    planeParamDet (a • u) (b • v) = a * b * planeParamDet u v := by
  simp [planeParamDet, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype F] [DecidableEq F] in
theorem planeParamDet_zeroOrDirectionUnit_iff
    (ou ov : Option (PlaneDirection F × Fˣ)) :
    planeParamDet (zeroOrDirectionUnitToPlaneParam (F := F) ou)
        (zeroOrDirectionUnitToPlaneParam (F := F) ov) = 0 ↔
      match ou, ov with
      | none, _ => True
      | _, none => True
      | some du, some ev => du.1 = ev.1 := by
  cases ou with
  | none =>
      simp [zeroOrDirectionUnitToPlaneParam, planeParamDet]
  | some du =>
      cases ov with
      | none =>
          simp [zeroOrDirectionUnitToPlaneParam, planeParamDet]
      | some ev =>
          change
            planeParamDet ((du.2 : F) • PlaneDirection.point du.1)
                ((ev.2 : F) • PlaneDirection.point ev.1) = 0 ↔
              du.1 = ev.1
          rw [planeParamDet_smul_smul]
          have hscalar : ((du.2 : F) * (ev.2 : F)) ≠ 0 :=
            mul_ne_zero du.2.ne_zero ev.2.ne_zero
          rw [mul_eq_zero]
          simp [hscalar]
          simpa [directionDet] using
            (directionDet_eq_zero_iff (F := F) (d := du.1) (e := ev.1))

/--
Determinant-zero pairs in origin-or-direction coordinates: either the first
parameter is the origin, or the first is nonzero and the second is the origin
or lies on the same projective direction.
-/
def detZeroOptionPairEquiv :
    {ouv : Option (PlaneDirection F × Fˣ) × Option (PlaneDirection F × Fˣ) //
      planeParamDet (zeroOrDirectionUnitToPlaneParam (F := F) ouv.1)
        (zeroOrDirectionUnitToPlaneParam (F := F) ouv.2) = 0} ≃
      Option (PlaneDirection F × Fˣ) ⊕
        ((PlaneDirection F × Fˣ) × Option Fˣ) where
  toFun ouv := by
    rcases ouv with ⟨⟨ou, ov⟩, hdet⟩
    cases ou with
    | none => exact Sum.inl ov
    | some du =>
        cases ov with
        | none => exact Sum.inr (du, none)
        | some ev =>
            have hdir : du.1 = ev.1 := by
              simpa using
                (planeParamDet_zeroOrDirectionUnit_iff (F := F) (some du) (some ev)).mp hdet
            exact Sum.inr (du, some ev.2)
  invFun s := by
    cases s with
    | inl ov =>
        refine ⟨(none, ov), ?_⟩
        simp [zeroOrDirectionUnitToPlaneParam, planeParamDet]
    | inr duv =>
        rcases duv with ⟨du, ob⟩
        cases ob with
        | none =>
            refine ⟨(some du, none), ?_⟩
            simp [zeroOrDirectionUnitToPlaneParam, planeParamDet]
        | some b =>
            refine ⟨(some du, some (du.1, b)), ?_⟩
            rw [planeParamDet_zeroOrDirectionUnit_iff]
  left_inv ouv := by
    rcases ouv with ⟨⟨ou, ov⟩, hdet⟩
    cases ou with
    | none =>
        apply Subtype.ext
        rfl
    | some du =>
        cases ov with
        | none =>
            apply Subtype.ext
            rfl
        | some ev =>
            apply Subtype.ext
            have hdir : du.1 = ev.1 := by
              simpa using
                (planeParamDet_zeroOrDirectionUnit_iff (F := F) (some du) (some ev)).mp hdet
            rcases du with ⟨d, a⟩
            rcases ev with ⟨e, b⟩
            simp at hdir
            subst e
            rfl
  right_inv s := by
    cases s with
    | inl ov =>
        rfl
    | inr duv =>
        rcases duv with ⟨du, ob⟩
        cases ob <;> rfl

/-- Pairs of plane parameters with zero determinant, in origin-or-direction coordinates:
either the first parameter is the origin (`Option` of the second), or the first is `u • d`
for a direction `d` and a unit `u`, and the second is the origin or `v • d` for a unit `v`. -/
def planeParamDetZeroEquiv :
    {uv : HadPlaneParam F × HadPlaneParam F //
      planeParamDet uv.1 uv.2 = 0} ≃
      Option (PlaneDirection F × Fˣ) ⊕
        ((PlaneDirection F × Fˣ) × Option Fˣ) := by
  let e :
      HadPlaneParam F × HadPlaneParam F ≃
        Option (PlaneDirection F × Fˣ) × Option (PlaneDirection F × Fˣ) :=
    Equiv.prodCongr (planeParamZeroOrDirectionUnitEquiv (F := F))
      (planeParamZeroOrDirectionUnitEquiv (F := F))
  refine (Equiv.subtypeEquiv e ?_).trans (detZeroOptionPairEquiv (F := F))
  intro uv
  have hleft := (planeParamZeroOrDirectionUnitEquiv (F := F)).left_inv uv.1
  have hright := (planeParamZeroOrDirectionUnitEquiv (F := F)).left_inv uv.2
  change zeroOrDirectionUnitToPlaneParam
      ((planeParamZeroOrDirectionUnitEquiv (F := F)) uv.1) = uv.1 at hleft
  change zeroOrDirectionUnitToPlaneParam
      ((planeParamZeroOrDirectionUnitEquiv (F := F)) uv.2) = uv.2 at hright
  change planeParamDet uv.1 uv.2 = 0 ↔
    planeParamDet
      (zeroOrDirectionUnitToPlaneParam
        ((planeParamZeroOrDirectionUnitEquiv (F := F)) uv.1))
      (zeroOrDirectionUnitToPlaneParam
        ((planeParamZeroOrDirectionUnitEquiv (F := F)) uv.2)) = 0
  rw [hleft, hright]

theorem planeParamDet_zero_subtype_card :
    Fintype.card {uv : HadPlaneParam F × HadPlaneParam F //
      planeParamDet uv.1 uv.2 = 0} =
      Fintype.card F ^ (3 : ℕ) + Fintype.card F ^ (2 : ℕ) - Fintype.card F := by
  classical
  have hcard_dir :
      Fintype.card (PlaneDirection F × Fˣ) = Fintype.card F ^ (2 : ℕ) - 1 := by
    have hqpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr inferInstance
    have hq1 : 1 ≤ Fintype.card F := Nat.succ_le_of_lt hqpos
    simp [PlaneDirection, Fintype.card_units, pow_two]
    have hcast :
        (((Fintype.card F + 1) * (Fintype.card F - 1) : ℕ) : ℤ) =
          ((Fintype.card F * Fintype.card F - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by nlinarith)]
      rw [Nat.cast_mul, Nat.cast_sub hq1]
      push_cast
      ring
    exact_mod_cast hcast
  calc
    Fintype.card {uv : HadPlaneParam F × HadPlaneParam F //
        planeParamDet uv.1 uv.2 = 0}
        =
      Fintype.card
        (Option (PlaneDirection F × Fˣ) ⊕
          ((PlaneDirection F × Fˣ) × Option Fˣ)) := by
        exact Fintype.card_congr (planeParamDetZeroEquiv (F := F))
    _ =
      Fintype.card (Option (PlaneDirection F × Fˣ)) +
        Fintype.card ((PlaneDirection F × Fˣ) × Option Fˣ) := by
        rw [Fintype.card_sum]
    _ =
      Fintype.card F ^ (2 : ℕ) +
        (Fintype.card F ^ (2 : ℕ) - 1) * Fintype.card F := by
        have hcard_pos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr inferInstance
        have hcard_one : 1 ≤ Fintype.card F := Nat.succ_le_of_lt hcard_pos
        have hcard_sq_pos : 0 < Fintype.card F ^ (2 : ℕ) := pow_pos hcard_pos _
        have hcard_sq_one : 1 ≤ Fintype.card F ^ (2 : ℕ) :=
          Nat.succ_le_of_lt hcard_sq_pos
        simp [hcard_dir, Fintype.card_units]
        rw [Nat.sub_add_cancel hcard_sq_one, Nat.sub_add_cancel hcard_one]
    _ =
      Fintype.card F ^ (3 : ℕ) + Fintype.card F ^ (2 : ℕ) - Fintype.card F := by
        have hcard_pos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr inferInstance
        have hcard_one : 1 ≤ Fintype.card F := Nat.succ_le_of_lt hcard_pos
        have hcast :
            ((Fintype.card F ^ (2 : ℕ) +
                (Fintype.card F ^ (2 : ℕ) - 1) * Fintype.card F : ℕ) : ℤ) =
              ((Fintype.card F ^ (3 : ℕ) + Fintype.card F ^ (2 : ℕ) -
                  Fintype.card F : ℕ) : ℤ) := by
          rw [Nat.cast_sub]
          · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub]
            · push_cast
              ring
            · have hcard_sq_one : 1 ≤ Fintype.card F ^ (2 : ℕ) := by
                nlinarith
              exact hcard_sq_one
          · nlinarith
        exact_mod_cast hcast

/-- Ordered triples of pairwise-distinct elements of a finite type. -/
abbrev OrderedDistinctTriples (α : Type*) [DecidableEq α] :=
  {x : α × α × α // x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.2 ≠ x.2.1}

/--
Ordered distinct triples are equivalent to choosing the first point, then a
different second point, then a third point different from the first two.
-/
def orderedDistinctTriplesEquivSigma (α : Type*) [DecidableEq α] :
    OrderedDistinctTriples α ≃
      Σ a : α, Σ b : {b : α // a ≠ b}, {c : α // a ≠ c ∧ b.1 ≠ c} where
  toFun x :=
    ⟨x.1.1, ⟨⟨x.1.2.1, x.2.1⟩, ⟨x.1.2.2, x.2.2.1, x.2.2.2.symm⟩⟩⟩
  invFun y :=
    ⟨(y.1, y.2.1.1, y.2.2.1), ⟨y.2.1.2, y.2.2.2.1, y.2.2.2.2.symm⟩⟩
  left_inv x := by
    cases x with
    | mk x hx =>
        cases x
        rfl
  right_inv y := by
    rcases y with ⟨a, b, c⟩
    rfl

theorem card_ne_subtype {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // a ≠ x} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun x : α => a ≠ x) = (Finset.univ.erase a) := by
    ext x
    simp [ne_comm]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ a)]
  simp

theorem card_ne_and_ne_subtype
    {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    Fintype.card {x : α // a ≠ x ∧ b ≠ x} = Fintype.card α - 2 := by
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun x : α => a ≠ x ∧ b ≠ x) =
      (Finset.univ.erase a).erase b := by
    ext x
    simp [ne_comm]
    tauto
  rw [hfilter]
  have hbmem : b ∈ Finset.univ.erase a := by
    simp [hab.symm]
  rw [Finset.card_erase_of_mem hbmem]
  rw [Finset.card_erase_of_mem (Finset.mem_univ a)]
  simp
  omega

theorem orderedDistinctTriples_card
    (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (OrderedDistinctTriples α) =
      Fintype.card α * (Fintype.card α - 1) * (Fintype.card α - 2) := by
  classical
  calc
    Fintype.card (OrderedDistinctTriples α)
        =
      Fintype.card
        (Σ a : α, Σ b : {b : α // a ≠ b}, {c : α // a ≠ c ∧ b.1 ≠ c}) := by
        exact Fintype.card_congr (orderedDistinctTriplesEquivSigma α)
    _ =
      ∑ a : α, Fintype.card (Σ b : {b : α // a ≠ b}, {c : α // a ≠ c ∧ b.1 ≠ c}) := by
        rw [Fintype.card_sigma]
    _ = ∑ a : α, (Fintype.card α - 1) * (Fintype.card α - 2) := by
        apply Finset.sum_congr rfl
        intro a _ha
        calc
          Fintype.card (Σ b : {b : α // a ≠ b}, {c : α // a ≠ c ∧ b.1 ≠ c})
              =
            ∑ b : {b : α // a ≠ b}, Fintype.card {c : α // a ≠ c ∧ b.1 ≠ c} := by
              rw [Fintype.card_sigma]
          _ = ∑ _b : {b : α // a ≠ b}, (Fintype.card α - 2) := by
              apply Finset.sum_congr rfl
              intro b _hb
              exact card_ne_and_ne_subtype b.2
          _ = (Fintype.card α - 1) * (Fintype.card α - 2) := by
              rw [Finset.sum_const]
              change Fintype.card {b : α // a ≠ b} • (Fintype.card α - 2) =
                (Fintype.card α - 1) * (Fintype.card α - 2)
              rw [card_ne_subtype a]
              simp
    _ = Fintype.card α * (Fintype.card α - 1) * (Fintype.card α - 2) := by
        rw [Finset.sum_const]
        simp
        ring

/-- Ordered triples of pairwise-distinct zero projective directions. -/
abbrev ZeroDirectionTripleDomain (h : HadAmbient F 2 → F) :=
  OrderedDistinctTriples {d : PlaneDirection F // d ∈ zeroPlaneDirections h}

theorem zeroDirectionTripleDomain_card (h : HadAmbient F 2 → F) :
    Fintype.card (ZeroDirectionTripleDomain (F := F) h) =
      zeroPlaneDirectionCount h *
        (zeroPlaneDirectionCount h - 1) *
          (zeroPlaneDirectionCount h - 2) := by
  rw [orderedDistinctTriples_card]
  simp [zeroPlaneDirectionCount]

/--
Three pairwise-distinct zero projective directions yield at least one
injectively-parameterized family of additive all-zero BLR triples, indexed by
the nonzero common scalar.
-/
def zeroDirectionTripleUnitEmbedding
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h)
    {d e n : PlaneDirection F}
    (hd : d ∈ zeroPlaneDirections h) (he : e ∈ zeroPlaneDirections h)
    (hn : n ∈ zeroPlaneDirections h)
    (hde : d ≠ e) (hdn : d ≠ n) (hne : n ≠ e) :
    Fˣ ↪
      {uv : HadPlaneParam F × HadPlaneParam F //
        h uv.1 = 0 ∧ h uv.2 = 0 ∧ h (uv.1 + uv.2) = 0} where
  toFun t := by
    let α : Fˣ :=
      Units.mk0 (directionBasisLeftCoeff (F := F) d e n)
        (directionBasisLeftCoeff_ne_zero (F := F) hde hne)
    let β : Fˣ :=
      Units.mk0 (directionBasisRightCoeff (F := F) d e n)
        (directionBasisRightCoeff_ne_zero (F := F) hde hdn)
    refine ⟨(((t * α : Fˣ) : F) • PlaneDirection.point d,
        ((t * β : Fˣ) : F) • PlaneDirection.point e), ?_⟩
    have hdz : h (PlaneDirection.point d) = 0 := (mem_zeroPlaneDirections h d).mp hd
    have hez : h (PlaneDirection.point e) = 0 := (mem_zeroPlaneDirections h e).mp he
    have hnz : h (PlaneDirection.point n) = 0 := (mem_zeroPlaneDirections h n).mp hn
    constructor
    · exact (homogeneous_zero_smul_direction_iff (F := F) hh d (t * α)).mpr hdz
    constructor
    · exact (homogeneous_zero_smul_direction_iff (F := F) hh e (t * β)).mpr hez
    · have hsum :
          ((t * α : Fˣ) : F) • PlaneDirection.point d +
              ((t * β : Fˣ) : F) • PlaneDirection.point e =
            (t : F) • PlaneDirection.point n := by
        change
          ((t : F) * directionBasisLeftCoeff (F := F) d e n) • PlaneDirection.point d +
              ((t : F) * directionBasisRightCoeff (F := F) d e n) • PlaneDirection.point e =
            (t : F) • PlaneDirection.point n
        exact directionBasis_scaled_decompose (F := F) hde (t : F)
      rw [hsum]
      exact (homogeneous_zero_smul_direction_iff (F := F) hh n t).mpr hnz
  inj' := by
    intro t s hts
    let α : Fˣ :=
      Units.mk0 (directionBasisLeftCoeff (F := F) d e n)
        (directionBasisLeftCoeff_ne_zero (F := F) hde hne)
    have hfirst :
        ((t * α : Fˣ) : F) • PlaneDirection.point d =
          ((s * α : Fˣ) : F) • PlaneDirection.point d := by
      exact congrArg (fun uv => uv.1.1) hts
    have hscalar : ((t * α : Fˣ) : F) = ((s * α : Fˣ) : F) :=
      smul_direction_point_inj (F := F) d hfirst
    exact Units.ext (mul_right_cancel₀ α.ne_zero hscalar)

end HadLintest

end

end PCP.DHK
