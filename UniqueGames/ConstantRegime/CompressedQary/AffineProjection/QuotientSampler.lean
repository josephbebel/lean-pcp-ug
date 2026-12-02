import UniqueGames.ConstantRegime.CompressedQary.Core.AffineFiberCover
import UniqueGames.ConstantRegime.CompressedQary.Quotient.CompatibleEdgeMass
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.Outer
import UniqueGames.ConstantRegime.CompressedQary.Local.CrossDecoder

/-!
# Projection-compatible affine quotient sampler

This is the noise-free projection-compatible quotient sampler geometry.  A compressed edge
consists of an outer incidence `(u,k)` and a right quotient patch `P`.  The left patch is the
pullback quotient `P ∘ π_{u,k}` and the right patch is `P`; the quotient transport is therefore
the identity.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- A projection-compatible quotient edge over one affine-projection outer incidence. -/
structure AffineProjectionQuotientEdge
    {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D) (r : ℕ) where
  u : G.U
  k : Fin D
  patch : QuotientPatch q G.b r

namespace AffineProjectionQuotientEdge

variable {q D r : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Product representation separating outer incidences from right quotient patches. -/
def equivProd :
    AffineProjectionQuotientEdge G r ≃ (G.U × Fin D) × QuotientPatch q G.b r where
  toFun e := ((e.u, e.k), e.patch)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv e := by
    cases e
    rfl
  right_inv p := by
    cases p with
    | mk uk patch =>
        cases uk
        rfl

instance instFintype : Fintype (AffineProjectionQuotientEdge G r) :=
  Fintype.ofEquiv _ (equivProd (G := G) (r := r)).symm

/-- Left quotient patch `P ∘ π_{u,k}`. -/
def leftPatch (e : AffineProjectionQuotientEdge G r) : QuotientPatch q G.a r where
  data := e.patch.data.comp (G.proj e.u e.k).toMap
  surj := by
    intro y
    rcases e.patch.surj y with ⟨rightLabel, hright⟩
    rcases (G.proj e.u e.k).surjective rightLabel with ⟨leftLabel, hleft⟩
    refine ⟨leftLabel, ?_⟩
    rw [AffineMapData.comp_eval, hleft, hright]

/-- Right quotient patch. -/
def rightPatch (e : AffineProjectionQuotientEdge G r) : QuotientPatch q G.b r :=
  e.patch

/-- The local quotient-label transport is identity because both sides use the same quotient. -/
def transport (_e : AffineProjectionQuotientEdge G r) : Equiv.Perm (SmallLabelSpace q r) :=
  Equiv.refl _

@[simp]
theorem leftPatch_eval
    (e : AffineProjectionQuotientEdge G r)
    (x : AffineLabelSpace q G.a) :
    e.leftPatch.eval x = e.patch.eval ((G.proj e.u e.k).eval x) := by
  exact AffineMapData.comp_eval e.patch.data (G.proj e.u e.k).toMap x

@[simp]
theorem rightPatch_eval
    (e : AffineProjectionQuotientEdge G r)
    (x : AffineLabelSpace q G.b) :
    e.rightPatch.eval x = e.patch.eval x := rfl

@[simp]
theorem transport_apply
    (e : AffineProjectionQuotientEdge G r) (a : SmallLabelSpace q r) :
    e.transport a = a := rfl

/-- Honest outer satisfaction makes the endpoint quotient labels match. -/
theorem honestQuotientLabels_match
    (e : AffineProjectionQuotientEdge G r)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (hsat :
      labV (G.edgeVertex e.u e.k) = (G.proj e.u e.k).eval (labU e.u)) :
    e.leftPatch.eval (labU e.u) = e.patch.eval (labV (G.edgeVertex e.u e.k)) := by
  rw [leftPatch_eval, ← hsat]

/-- Left compatible fiber over a small quotient label. -/
def compatibleLeftFiber
    (e : AffineProjectionQuotientEdge G r) (a : SmallLabelSpace q r) :
    Finset (AffineLabelSpace q G.a) :=
  e.leftPatch.fiberFinset a

/-- Right compatible fiber over a small quotient label. -/
def compatibleRightFiber
    (e : AffineProjectionQuotientEdge G r) (a : SmallLabelSpace q r) :
    Finset (AffineLabelSpace q G.b) :=
  e.rightPatch.fiberFinset a

@[simp]
theorem mem_compatibleLeftFiber_iff
    (e : AffineProjectionQuotientEdge G r) (a : SmallLabelSpace q r)
    (lam : AffineLabelSpace q G.a) :
    lam ∈ e.compatibleLeftFiber a ↔ e.leftPatch.eval lam = a := by
  simp [compatibleLeftFiber]

@[simp]
theorem mem_compatibleRightFiber_iff
    (e : AffineProjectionQuotientEdge G r) (a : SmallLabelSpace q r)
    (lam : AffineLabelSpace q G.b) :
    lam ∈ e.compatibleRightFiber a ↔ e.rightPatch.eval lam = a := by
  simp [compatibleRightFiber]

/-- Exact density of the left compatible fiber. -/
theorem compatibleLeftFiber_density
    (e : AffineProjectionQuotientEdge G r) (a : SmallLabelSpace q r) :
    ((e.compatibleLeftFiber a).card : ℝ) /
        (Fintype.card (AffineLabelSpace q G.a) : ℝ) =
      1 / (Fintype.card (SmallLabelSpace q r) : ℝ) := by
  simpa [compatibleLeftFiber] using e.leftPatch.fiberFinset_density a

/-- Exact density of the right compatible fiber. -/
theorem compatibleRightFiber_density
    (e : AffineProjectionQuotientEdge G r) (a : SmallLabelSpace q r) :
    ((e.compatibleRightFiber a).card : ℝ) /
        (Fintype.card (AffineLabelSpace q G.b) : ℝ) =
      1 / (Fintype.card (SmallLabelSpace q r) : ℝ) := by
  simpa [compatibleRightFiber, rightPatch] using e.patch.fiberFinset_density a

/-- Honest quotient labels give the standard dictator local cross-acceptance. -/
theorem affineProjectionQuotientSampler_honest_local_cross_acceptance
    {R : ℕ}
    (e : AffineProjectionQuotientEdge G r)
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (ρ : ℝ)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (hsat :
      labV (G.edgeVertex e.u e.k) = (G.proj e.u e.k).eval (labU e.u)) :
    localQuotientCrossAcceptance (q := q) ιA e.transport ρ
        (localQuotientDictator (q := q) ιA (e.leftPatch.eval (labU e.u)))
        (localQuotientDictator (q := q) ιA (e.patch.eval (labV (G.edgeVertex e.u e.k))))
      =
    (1 / q : ℝ) + ρ * (1 - 1 / q) := by
  have hmatch := e.honestQuotientLabels_match labU labV hsat
  rw [← hmatch]
  simpa [transport] using
    localQuotientCrossAcceptance_honest_dictators_eq
      (q := q) ιA e.transport ρ (e.leftPatch.eval (labU e.u))

/-- Compressed quotient-edge weight from an outer incidence weight. -/
def compressedWeight (outerWeight : G.U → Fin D → NNReal)
    (e : AffineProjectionQuotientEdge G r) : NNReal :=
  outerWeight e.u e.k / (Fintype.card (QuotientPatch q G.b r) : NNReal)

/-- Compressed weights sum to the total outer incidence weight. -/
theorem compressedWeight_sum_eq_outerWeight_sum
    [Nonempty (QuotientPatch q G.b r)]
    (outerWeight : G.U → Fin D → NNReal) :
    (∑ e : AffineProjectionQuotientEdge G r,
        (compressedWeight (G := G) (r := r) outerWeight e : ℝ)) =
      ∑ uk : G.U × Fin D, (outerWeight uk.1 uk.2 : ℝ) := by
  classical
  let Q := QuotientPatch q G.b r
  have hQpos_nat : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr inferInstance
  have hQne : (Fintype.card Q : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hQpos_nat
  have hsum := Fintype.sum_equiv
    (equivProd (G := G) (r := r))
    (fun e : AffineProjectionQuotientEdge G r =>
      (compressedWeight (G := G) (r := r) outerWeight e : ℝ))
    (fun p : (G.U × Fin D) × Q =>
      (outerWeight p.1.1 p.1.2 : ℝ) / (Fintype.card Q : ℝ))
    (by
      intro e
      rcases e with ⟨u, k, patch⟩
      change
        (((outerWeight u k) / (Fintype.card (QuotientPatch q G.b r) : NNReal) :
            NNReal) : ℝ) =
          (outerWeight u k : ℝ) / (Fintype.card Q : ℝ)
      simp [Q, NNReal.coe_div])
  rw [hsum]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro uk _
  simp [Finset.sum_const, nsmul_eq_mul, Q]
  field_simp [hQne]

/-- Compressed weights have total mass one when the outer incidence weights do. -/
theorem affineProjectionQuotientSampler_weight_total_eq_one
    [Nonempty (QuotientPatch q G.b r)]
    (outerWeight : G.U → Fin D → NNReal)
    (houter :
      (∑ uk : G.U × Fin D, (outerWeight uk.1 uk.2 : ℝ)) = 1) :
    (∑ e : AffineProjectionQuotientEdge G r,
        (compressedWeight (G := G) (r := r) outerWeight e : ℝ)) = 1 := by
  rw [compressedWeight_sum_eq_outerWeight_sum (G := G) (r := r) outerWeight, houter]

/-- Compressed-edge weight mass over a fixed outer incidence. -/
def incidenceMarginal (outerWeight : G.U → Fin D → NNReal)
    (u : G.U) (k : Fin D) : ℝ := by
  classical
  exact
    ∑ e : AffineProjectionQuotientEdge G r,
      if e.u = u ∧ e.k = k then
        (compressedWeight (G := G) (r := r) outerWeight e : ℝ)
      else 0

/-- Exact outer-incidence marginal of the compressed quotient-edge weights. -/
theorem affineProjectionQuotientSampler_incidenceMarginal_eq
    [Nonempty (QuotientPatch q G.b r)]
    (outerWeight : G.U → Fin D → NNReal)
    (u : G.U) (k : Fin D) :
    incidenceMarginal (G := G) (r := r) outerWeight u k = (outerWeight u k : ℝ) := by
  classical
  let Q := QuotientPatch q G.b r
  have hQpos_nat : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr inferInstance
  have hQne : (Fintype.card Q : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hQpos_nat
  have hsum := Fintype.sum_equiv
    (equivProd (G := G) (r := r))
    (fun e : AffineProjectionQuotientEdge G r =>
      if e.u = u ∧ e.k = k then
        (compressedWeight (G := G) (r := r) outerWeight e : ℝ)
      else 0)
    (fun p : (G.U × Fin D) × Q =>
      if p.1 = (u, k) then
        (outerWeight u k : ℝ) / (Fintype.card Q : ℝ)
      else 0)
    (by
      intro e
      rcases e with ⟨u', k', patch'⟩
      change
        (if u' = u ∧ k' = k then
            (((outerWeight u' k') /
              (Fintype.card (QuotientPatch q G.b r) : NNReal) : NNReal) : ℝ)
          else 0) =
          if (u', k') = (u, k) then
            (outerWeight u k : ℝ) / (Fintype.card Q : ℝ)
          else 0
      by_cases hpair : (u', k') = (u, k)
      · cases hpair
        simp [Q, NNReal.coe_div]
      · have hconj : ¬(u' = u ∧ k' = k) := by
          rintro ⟨hu, hk⟩
          exact hpair (by rw [hu, hk])
        simp [hpair, hconj])
  unfold incidenceMarginal
  rw [hsum]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (u, k)]
  · simp [Finset.sum_const, nsmul_eq_mul]
    change (Fintype.card Q : ℝ) *
        ((outerWeight u k : ℝ) / (Fintype.card Q : ℝ)) = (outerWeight u k : ℝ)
    field_simp [hQne]
  · intro uk _ huk
    simp [huk]
  · intro hmem
    simp at hmem

/-- Canonical uniform weights on projection-compatible quotient edges. -/
def uniformEdgeWeight (_e : AffineProjectionQuotientEdge G r) : NNReal :=
  ⟨((Fintype.card (AffineProjectionQuotientEdge G r) : ℝ)⁻¹), by positivity⟩

/-- Under canonical uniform weights, weighted mass is the uniform average on quotient edges. -/
theorem uniformEdgeWeight_weightedMass_eq_avg
    (pred : AffineProjectionQuotientEdge G r → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r)) pred =
      Probability.avg (fun e : AffineProjectionQuotientEdge G r =>
        if pred e then (1 : ℝ) else 0) := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue uniformEdgeWeight Probability.avg
  have hleft :
      (∑ e : AffineProjectionQuotientEdge G r,
          (((Fintype.card (AffineProjectionQuotientEdge G r) : ℝ)⁻¹) : ℝ) *
            (if pred e then (1 : ℝ) else 0)) =
        (((Finset.univ : Finset (AffineProjectionQuotientEdge G r)).filter pred).card : ℝ) *
          (Fintype.card (AffineProjectionQuotientEdge G r) : ℝ)⁻¹ := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hright :
      (∑ e : AffineProjectionQuotientEdge G r, if pred e then (1 : ℝ) else 0) /
          (Fintype.card (AffineProjectionQuotientEdge G r) : ℝ) =
        (((Finset.univ : Finset (AffineProjectionQuotientEdge G r)).filter pred).card : ℝ) *
          (Fintype.card (AffineProjectionQuotientEdge G r) : ℝ)⁻¹ := by
    simp [div_eq_mul_inv]
  change (∑ e : AffineProjectionQuotientEdge G r,
          (((Fintype.card (AffineProjectionQuotientEdge G r) : ℝ)⁻¹) : ℝ) *
            (if pred e then (1 : ℝ) else 0)) =
        (∑ e : AffineProjectionQuotientEdge G r,
          if pred e then (1 : ℝ) else 0) /
          (Fintype.card (AffineProjectionQuotientEdge G r) : ℝ)
  rw [hleft, hright]

/-- Product representation separating outer incidences from quotient-patch choices. -/
def quotientOuterPatchEquiv :
    AffineProjectionQuotientEdge G r ≃ (G.U × Fin D) × QuotientPatch q G.b r :=
  equivProd

/-- Averaging over an unused nonempty product coordinate does not change a finite average. -/
theorem avg_prod_ignore_right {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (f : α → ℝ) :
    Probability.avg (fun p : α × β => f p.1) = Probability.avg f := by
  by_cases hα : Nonempty α
  · let := hα
    have hα0 : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hβ0 : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold Probability.avg
    rw [Fintype.sum_prod_type]
    simp [Fintype.card_prod, Finset.sum_const, nsmul_eq_mul]
    have hsum :
        (∑ x : α, (Fintype.card β : ℝ) * f x) =
          (Fintype.card β : ℝ) * ∑ x : α, f x := by
      exact (Finset.mul_sum (s := (Finset.univ : Finset α))
        (f := fun x => f x) (a := (Fintype.card β : ℝ))).symm
    rw [hsum]
    field_simp [hα0, hβ0]
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp [Probability.avg]

/-- Uniform quotient-edge averaging induces uniform averaging on the outer incidence marginal. -/
theorem quotientEdge_avg_eq_outer_avg
    [Nonempty (QuotientPatch q G.b r)]
    (pred : G.U → Fin D → Prop) [∀ u k, Decidable (pred u k)] :
    Probability.avg (fun e : AffineProjectionQuotientEdge G r =>
        if pred e.u e.k then (1 : ℝ) else 0) =
      Probability.avg (fun uk : G.U × Fin D => if pred uk.1 uk.2 then (1 : ℝ) else 0) := by
  classical
  have hEquiv :=
    avg_equiv
      (quotientOuterPatchEquiv (G := G) (r := r))
      (fun e : AffineProjectionQuotientEdge G r =>
        if pred e.u e.k then (1 : ℝ) else 0)
      (fun p : (G.U × Fin D) × QuotientPatch q G.b r =>
        if pred p.1.1 p.1.2 then (1 : ℝ) else 0)
      (by intro e; rfl)
  rw [hEquiv]
  exact avg_prod_ignore_right
    (fun uk : G.U × Fin D => if pred uk.1 uk.2 then (1 : ℝ) else 0)

/-- Exact outer-incidence marginal for canonical uniform quotient-edge weights. -/
theorem uniformEdgeWeight_incidenceMarginal_eq_outerUniform
    [Nonempty (QuotientPatch q G.b r)]
    (pred : G.U → Fin D → Prop) [∀ u k, Decidable (pred u k)] :
    CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
        (fun e : AffineProjectionQuotientEdge G r => pred e.u e.k) =
      Probability.avg (fun uk : G.U × Fin D => if pred uk.1 uk.2 then (1 : ℝ) else 0) := by
  rw [uniformEdgeWeight_weightedMass_eq_avg]
  exact quotientEdge_avg_eq_outer_avg (G := G) (r := r) pred

/--
Canonical uniform quotient-edge weights satisfy the Task-II marginal-domination hypothesis
exactly.
-/
theorem uniformEdgeWeight_incidenceMarginalDominated
    [Nonempty (QuotientPatch q G.b r)]
    (pred : G.U → Fin D → Prop) [∀ u k, Decidable (pred u k)] :
    CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
        (fun e : AffineProjectionQuotientEdge G r => pred e.u e.k) ≤
      Probability.avg (fun uk : G.U × Fin D => if pred uk.1 uk.2 then (1 : ℝ) else 0) := by
  exact le_of_eq (uniformEdgeWeight_incidenceMarginal_eq_outerUniform (G := G) (r := r) pred)

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
