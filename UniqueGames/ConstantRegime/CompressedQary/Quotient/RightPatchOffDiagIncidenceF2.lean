import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.InterWeightsF2
import UniqueGames.ConstantRegime.CompressedQary.Quotient.RightPatchOffDiagF2

/-!
# Incoming-incidence lift of the right quotient-patch off-diagonal sampler

The right quotient-patch off-diagonal key samples only the two concrete right quotient patches.
A right vertex observation also contains the incoming outer incidence.  This file adds the
right-vertex key obtained by sampling two incoming incidences at the same right vertex and one
quotient-patch off-diagonal key, then forgets it to the component-facing `RightInterPair`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- Averaging over an unused middle coordinate in a three-coordinate product. -/
theorem avg_prod_middle_ignore
    {α β γ : Type*} [Fintype α] [Fintype β] [Nonempty β] [Fintype γ]
    (F : α → γ → ℝ) :
    Probability.avg (fun p : α × β × γ => F p.1 p.2.2) =
      Probability.avg (fun p : α × γ => F p.1 p.2) := by
  let e : α × β × γ ≃ (α × γ) × β :=
  {
    toFun p := ((p.1, p.2.2), p.2.1)
    invFun p := (p.1.1, p.2, p.1.2)
    left_inv p := by
      rcases p with ⟨a, b, c⟩
      rfl
    right_inv p := by
      rcases p with ⟨⟨a, c⟩, b⟩
      rfl
  }
  calc
    Probability.avg (fun p : α × β × γ => F p.1 p.2.2)
        =
      Probability.avg (fun p : (α × γ) × β => F p.1.1 p.1.2) := by
        refine avg_equiv e
          (fun p : α × β × γ => F p.1 p.2.2)
          (fun p : (α × γ) × β => F p.1.1 p.1.2) ?_
        intro p
        rfl
    _ = Probability.avg (fun p : α × γ => F p.1 p.2) := by
        exact mixedGrassmann_avg_prod_ignore_right
          (α := α × γ) (β := β)
          (fun p : α × γ => F p.1 p.2)

/-- Uniform observation weights turn indicator sums into ordinary uniform averages. -/
theorem uniformObservationWeight_indicator_sum_eq_avg
    {α : Type*} [Fintype α] (pred : α → Prop) [DecidablePred pred] :
    (∑ x : α, if pred x then (uniformObservationWeight x : ℝ) else 0) =
      Probability.avg (fun x : α => if pred x then (1 : ℝ) else 0) := by
  unfold uniformObservationWeight Probability.avg
  rw [div_eq_mul_inv]
  calc
    (∑ x : α, if pred x then ((Fintype.card α : ℝ)⁻¹) else 0)
        =
      ∑ x : α, (if pred x then (1 : ℝ) else 0) * (Fintype.card α : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro x _hx
        by_cases hx : pred x <;> simp [hx]
    _ =
      (∑ x : α, if pred x then (1 : ℝ) else 0) *
        (Fintype.card α : ℝ)⁻¹ := by
        rw [Finset.sum_mul]

/-- The uniform average of the point indicator is the uniform observation weight of that point. -/
theorem avg_point_indicator_eq_uniformObservationWeight
    {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) :
    Probability.avg (fun x : α => if x = x₀ then (1 : ℝ) else 0) =
      (uniformObservationWeight x₀ : ℝ) := by
  unfold Probability.avg uniformObservationWeight
  rw [Finset.sum_eq_single x₀]
  · change (if x₀ = x₀ then (1 : ℝ) else 0) / (Fintype.card α : ℝ) =
      (Fintype.card α : ℝ)⁻¹
    simp [one_div]
  · intro x _hx hne
    simp [hne]
  · intro hmem
    simp at hmem

/-- Incoming outer incidences at a fixed right vertex. -/
abbrev RightIncomingIncidence (v : G.V) :=
  {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}

/--
Right-vertex staged off-diagonal key: two incoming incidences at `v`, together with the staged
right quotient-patch off-diagonal key on the right alphabet.
-/
structure RightVertexQuotientPatchOffDiagKey (v : G.V) where
  inc₁ : RightIncomingIncidence (G := G) v
  inc₂ : RightIncomingIncidence (G := G) v
  patchKey : RightQuotientPatchOffDiagKey G.b r

namespace RightVertexQuotientPatchOffDiagKey
open Boolean

/-- Product representation of the right-vertex staged key. -/
def equivProd (v : G.V) :
    RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v ≃
      RightIncomingIncidence (G := G) v ×
        RightIncomingIncidence (G := G) v ×
          RightQuotientPatchOffDiagKey G.b r where
  toFun key := (key.inc₁, key.inc₂, key.patchKey)
  invFun data :=
    { inc₁ := data.1
      inc₂ := data.2.1
      patchKey := data.2.2 }
  left_inv key := by
    cases key
    rfl
  right_inv data := by
    rcases data with ⟨inc₁, inc₂, patchKey⟩
    rfl

instance instFintype (v : G.V)
    [Fintype (RightQuotientPatchOffDiagKey G.b r)] :
    Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v) :=
  Fintype.ofEquiv _ (equivProd (G := G) (r := r) v).symm

/-- The first right observation patch seen by a right-vertex staged key. -/
def leftObservationPatch {v : G.V}
    (key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v) :
    RightObservationPatch (G := G) (r := r) v :=
  ⟨⟨key.inc₁.1.1, key.inc₁.1.2, key.patchKey.leftPatch⟩, key.inc₁.2⟩

/-- The second right observation patch seen by a right-vertex staged key. -/
def rightObservationPatch {v : G.V}
    (key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v) :
    RightObservationPatch (G := G) (r := r) v :=
  ⟨⟨key.inc₂.1.1, key.inc₂.1.2, key.patchKey.rightPatch⟩, key.inc₂.2⟩

@[simp]
theorem rightObsDualImage_leftObservationPatch {v : G.V}
    (key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v) :
    rightObsDualImage (G := G) (r := r) v key.leftObservationPatch =
      key.patchKey.leftPatch.dualImageF2 :=
  rfl

@[simp]
theorem rightObsDualImage_rightObservationPatch {v : G.V}
    (key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v) :
    rightObsDualImage (G := G) (r := r) v key.rightObservationPatch =
      key.patchKey.rightPatch.dualImageF2 :=
  rfl

/-- Forget a right-vertex staged key to the existing component-facing right inter-pair record. -/
def toRightInterPair {v : G.V}
    (key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v) :
    RightInterPair (G := G) (r := r) v where
  p₁ := key.leftObservationPatch
  p₂ := key.rightObservationPatch
  span := key.patchKey.span
  left_le_span := by
    rw [rightObsDualImage_leftObservationPatch]
    exact key.patchKey.left_le_span
  right_le_span := by
    rw [rightObsDualImage_rightObservationPatch]
    exact key.patchKey.right_le_span
  span_eq_sup := by
    rw [rightObsDualImage_leftObservationPatch, rightObsDualImage_rightObservationPatch]
    exact key.patchKey.span_eq_sup

/-- The first endpoint of the lifted right-vertex staged key is uniform on right observations. -/
theorem leftObservationPatch_avg_eq_rightObservationPatch_avg
    {v : G.V} (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    (F : RightObservationPatch (G := G) (r := r) v → ℝ) :
    Probability.avg (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
        F key.leftObservationPatch) =
      Probability.avg F := by
  classical
  let obsEquiv := rightVertexFiberEquiv (G := G) (r := r) v
  calc
    Probability.avg (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
        F key.leftObservationPatch)
        =
      Probability.avg
        (fun data : RightIncomingIncidence (G := G) v ×
            RightIncomingIncidence (G := G) v × RightQuotientPatchOffDiagKey G.b r =>
          F (obsEquiv.symm (data.1, data.2.2.leftPatch))) := by
        rw [← GrassmannAgreement.avg_comp_equiv
          (equivProd (G := G) (r := r) v)
          (fun data : RightIncomingIncidence (G := G) v ×
              RightIncomingIncidence (G := G) v × RightQuotientPatchOffDiagKey G.b r =>
            F (obsEquiv.symm (data.1, data.2.2.leftPatch)))]
        rfl
    _ =
      Probability.avg
        (fun data : RightIncomingIncidence (G := G) v ×
            RightQuotientPatchOffDiagKey G.b r =>
          F (obsEquiv.symm (data.1, data.2.leftPatch))) := by
        exact avg_prod_middle_ignore
          (α := RightIncomingIncidence (G := G) v)
          (β := RightIncomingIncidence (G := G) v)
          (γ := RightQuotientPatchOffDiagKey G.b r)
          (fun inc key => F (obsEquiv.symm (inc, key.leftPatch)))
    _ =
      Probability.avg
        (fun data : RightIncomingIncidence (G := G) v × QuotientPatch 2 G.b r =>
          F (obsEquiv.symm data)) := by
        calc
          Probability.avg
              (fun data : RightIncomingIncidence (G := G) v ×
                  RightQuotientPatchOffDiagKey G.b r =>
                F (obsEquiv.symm (data.1, data.2.leftPatch)))
              =
            Probability.avg (fun inc : RightIncomingIncidence (G := G) v =>
              Probability.avg (fun key : RightQuotientPatchOffDiagKey G.b r =>
                F (obsEquiv.symm (inc, key.leftPatch)))) := by
              exact mixedGrassmann_avg_prod_eq_avg_avg
                (fun (inc : RightIncomingIncidence (G := G) v)
                  (key : RightQuotientPatchOffDiagKey G.b r) =>
                  F (obsEquiv.symm (inc, key.leftPatch)))
          _ =
            Probability.avg (fun inc : RightIncomingIncidence (G := G) v =>
              Probability.avg (fun patch : QuotientPatch 2 G.b r =>
                F (obsEquiv.symm (inc, patch)))) := by
              apply Probability.avg_eq_of_const
              intro inc
              exact RightQuotientPatchOffDiagKey.leftPatch_avg_eq_quotientPatch_avg
                (m := G.b) (r := r) hr
                (fun patch : QuotientPatch 2 G.b r => F (obsEquiv.symm (inc, patch)))
          _ =
            Probability.avg
              (fun data : RightIncomingIncidence (G := G) v × QuotientPatch 2 G.b r =>
                F (obsEquiv.symm data)) := by
              exact (mixedGrassmann_avg_prod_eq_avg_avg
                (fun inc patch => F (obsEquiv.symm (inc, patch)))).symm
    _ = Probability.avg F := by
        exact GrassmannAgreement.avg_comp_equiv obsEquiv.symm F

/-- The second endpoint of the lifted right-vertex staged key is uniform on right observations. -/
theorem rightObservationPatch_avg_eq_rightObservationPatch_avg
    {v : G.V} (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    (F : RightObservationPatch (G := G) (r := r) v → ℝ) :
    Probability.avg (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
        F key.rightObservationPatch) =
      Probability.avg F := by
  classical
  let obsEquiv := rightVertexFiberEquiv (G := G) (r := r) v
  calc
    Probability.avg (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
        F key.rightObservationPatch)
        =
      Probability.avg
        (fun data : RightIncomingIncidence (G := G) v ×
            RightIncomingIncidence (G := G) v × RightQuotientPatchOffDiagKey G.b r =>
          F (obsEquiv.symm (data.2.1, data.2.2.rightPatch))) := by
        rw [← GrassmannAgreement.avg_comp_equiv
          (equivProd (G := G) (r := r) v)
          (fun data : RightIncomingIncidence (G := G) v ×
              RightIncomingIncidence (G := G) v × RightQuotientPatchOffDiagKey G.b r =>
            F (obsEquiv.symm (data.2.1, data.2.2.rightPatch)))]
        rfl
    _ =
      Probability.avg
        (fun data : RightIncomingIncidence (G := G) v ×
            RightQuotientPatchOffDiagKey G.b r =>
          F (obsEquiv.symm (data.1, data.2.rightPatch))) := by
        exact avg_prod_ignore_left
          (α := RightIncomingIncidence (G := G) v)
          (β := RightIncomingIncidence (G := G) v × RightQuotientPatchOffDiagKey G.b r)
          (fun data : RightIncomingIncidence (G := G) v ×
              RightQuotientPatchOffDiagKey G.b r =>
            F (obsEquiv.symm (data.1, data.2.rightPatch)))
    _ =
      Probability.avg
        (fun data : RightIncomingIncidence (G := G) v × QuotientPatch 2 G.b r =>
          F (obsEquiv.symm data)) := by
        calc
          Probability.avg
              (fun data : RightIncomingIncidence (G := G) v ×
                  RightQuotientPatchOffDiagKey G.b r =>
                F (obsEquiv.symm (data.1, data.2.rightPatch)))
              =
            Probability.avg (fun inc : RightIncomingIncidence (G := G) v =>
              Probability.avg (fun key : RightQuotientPatchOffDiagKey G.b r =>
                F (obsEquiv.symm (inc, key.rightPatch)))) := by
              exact mixedGrassmann_avg_prod_eq_avg_avg
                (fun (inc : RightIncomingIncidence (G := G) v)
                  (key : RightQuotientPatchOffDiagKey G.b r) =>
                  F (obsEquiv.symm (inc, key.rightPatch)))
          _ =
            Probability.avg (fun inc : RightIncomingIncidence (G := G) v =>
              Probability.avg (fun patch : QuotientPatch 2 G.b r =>
                F (obsEquiv.symm (inc, patch)))) := by
              apply Probability.avg_eq_of_const
              intro inc
              exact RightQuotientPatchOffDiagKey.rightPatch_avg_eq_quotientPatch_avg
                (m := G.b) (r := r) hr
                (fun patch : QuotientPatch 2 G.b r => F (obsEquiv.symm (inc, patch)))
          _ =
            Probability.avg
              (fun data : RightIncomingIncidence (G := G) v × QuotientPatch 2 G.b r =>
                F (obsEquiv.symm data)) := by
              exact (mixedGrassmann_avg_prod_eq_avg_avg
                (fun inc patch => F (obsEquiv.symm (inc, patch)))).symm
    _ = Probability.avg F := by
        exact GrassmannAgreement.avg_comp_equiv obsEquiv.symm F

/-- The first endpoint marginal of the lifted staged key in `RightInterStagedSampler` form. -/
theorem leftObservationPatch_marginal
    {v : G.V} (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    (patch : RightObservationPatch (G := G) (r := r) v) :
    (∑ key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v,
        if key.leftObservationPatch = patch then
          (uniformObservationWeight key : ℝ)
        else 0) =
      (uniformObservationWeight patch : ℝ) := by
  calc
    (∑ key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v,
        if key.leftObservationPatch = patch then
          (uniformObservationWeight key : ℝ)
        else 0)
        =
      Probability.avg (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
        if key.leftObservationPatch = patch then (1 : ℝ) else 0) := by
        exact uniformObservationWeight_indicator_sum_eq_avg
          (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
            key.leftObservationPatch = patch)
    _ =
      Probability.avg (fun p : RightObservationPatch (G := G) (r := r) v =>
        if p = patch then (1 : ℝ) else 0) := by
        exact leftObservationPatch_avg_eq_rightObservationPatch_avg
          (G := G) (r := r) (v := v) hr
          (fun p : RightObservationPatch (G := G) (r := r) v =>
            if p = patch then (1 : ℝ) else 0)
    _ = (uniformObservationWeight patch : ℝ) := by
        exact avg_point_indicator_eq_uniformObservationWeight patch

/-- The second endpoint marginal of the lifted staged key in `RightInterStagedSampler` form. -/
theorem rightObservationPatch_marginal
    {v : G.V} (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    (patch : RightObservationPatch (G := G) (r := r) v) :
    (∑ key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v,
        if key.rightObservationPatch = patch then
          (uniformObservationWeight key : ℝ)
        else 0) =
      (uniformObservationWeight patch : ℝ) := by
  calc
    (∑ key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v,
        if key.rightObservationPatch = patch then
          (uniformObservationWeight key : ℝ)
        else 0)
        =
      Probability.avg (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
        if key.rightObservationPatch = patch then (1 : ℝ) else 0) := by
        exact uniformObservationWeight_indicator_sum_eq_avg
          (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
            key.rightObservationPatch = patch)
    _ =
      Probability.avg (fun p : RightObservationPatch (G := G) (r := r) v =>
        if p = patch then (1 : ℝ) else 0) := by
        exact rightObservationPatch_avg_eq_rightObservationPatch_avg
          (G := G) (r := r) (v := v) hr
          (fun p : RightObservationPatch (G := G) (r := r) v =>
            if p = patch then (1 : ℝ) else 0)
    _ = (uniformObservationWeight patch : ℝ) := by
        exact avg_point_indicator_eq_uniformObservationWeight patch

/-- The lifted right quotient-patch off-diagonal sampler as a `RightInterStagedSampler`. -/
def toRightInterStagedSampler
    (v : G.V) (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    [Nonempty (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)] :
    RightInterStagedSampler (G := G) (r := r) v where
  Key := RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v
  fintypeKey := by infer_instance
  keyWeight := uniformObservationWeight
  p₁ := leftObservationPatch
  p₂ := rightObservationPatch
  span := fun key => key.patchKey.span
  left_le_span := fun key => by
    rw [rightObsDualImage_leftObservationPatch]
    exact key.patchKey.left_le_span
  right_le_span := fun key => by
    rw [rightObsDualImage_rightObservationPatch]
    exact key.patchKey.right_le_span
  span_eq_sup := fun key => by
    rw [rightObsDualImage_leftObservationPatch, rightObsDualImage_rightObservationPatch]
    exact key.patchKey.span_eq_sup
  keyWeight_sum := by
    exact uniformObservationWeight_sum_eq_one
  leftMarginal := by
    intro patch
    exact leftObservationPatch_marginal (G := G) (r := r) (v := v) hr patch
  rightMarginal := by
    intro patch
    exact rightObservationPatch_marginal (G := G) (r := r) (v := v) hr patch

end RightVertexQuotientPatchOffDiagKey

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
