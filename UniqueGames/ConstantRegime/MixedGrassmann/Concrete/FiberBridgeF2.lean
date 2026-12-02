import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.FiberPluralityF2

/-!
# Bridge from concrete fiber plurality to quotient-observation coherence

The dual-first same-fiber sampler is indexed by observed dual images.  After decomposing a vertex
observation into the sigma type of observed dual images and patches in that fiber, the fiber
coherence mass is exactly the ordinary representative coherence mass of the plurality
representative.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteFiberBridge :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteFiberBridge : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

theorem uniformObservationWeight_equiv
    {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (a : α) :
    uniformObservationWeight a = uniformObservationWeight (e a) := by
  unfold uniformObservationWeight
  apply Subtype.ext
  simp [Fintype.card_congr e]

theorem weightedMass_uniformObservationWeight_equiv_eventMass
    {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (Pred : β → Prop) [DecidablePred Pred] :
    CompatibleEdgeMass.weightedMass (fun a : α => uniformObservationWeight a)
        (fun a => Pred (e a)) =
      ∑ b : β, ((if Pred b then uniformObservationWeight b else 0 : NNReal) : ℝ) := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  exact Fintype.sum_equiv e
    (fun a : α =>
      (uniformObservationWeight a : ℝ) * (if Pred (e a) then 1 else 0))
    (fun b : β => ((if Pred b then uniformObservationWeight b else 0 : NNReal) : ℝ))
    (by
      intro a
      by_cases ha : Pred (e a)
      · simp [ha, uniformObservationWeight_equiv e a]
      · simp [ha])

theorem uniformObservationWeight_fullFiber_mul_conditionalMass_eq_fullMass
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (embed : β → α) (Pred : β → Prop) [DecidablePred Pred] :
    ((∑ b : β, uniformObservationWeight (embed b) : NNReal) : ℝ) *
        ((∑ b : β, if Pred b then uniformObservationWeight b else 0 : NNReal) : ℝ) =
      ∑ b : β, ((if Pred b then uniformObservationWeight (embed b) else 0 : NNReal) : ℝ) := by
  classical
  have hnβ : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hfull :
      ((∑ b : β, uniformObservationWeight (embed b) : NNReal) : ℝ) =
        (Fintype.card β : ℝ) * (Fintype.card α : ℝ)⁻¹ := by
    rw [NNReal.coe_sum]
    unfold uniformObservationWeight
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hcond :
      ((∑ b : β, if Pred b then uniformObservationWeight b else 0 : NNReal) : ℝ) =
        ((Finset.univ.filter Pred).card : ℝ) * (Fintype.card β : ℝ)⁻¹ := by
    rw [NNReal.coe_sum]
    rw [show
        (∑ b : β, ((if Pred b then uniformObservationWeight b else 0 : NNReal) : ℝ)) =
          ∑ b : β, if Pred b then (Fintype.card β : ℝ)⁻¹ else 0 by
      apply Finset.sum_congr rfl
      intro b _hb
      by_cases hb : Pred b
      · simp [hb, uniformObservationWeight]
        rfl
      · simp [hb]]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, Finset.card_filter]
    simp only [nsmul_eq_mul]
  have hevent :
      (∑ b : β, ((if Pred b then uniformObservationWeight (embed b) else 0 : NNReal) : ℝ)) =
        ((Finset.univ.filter Pred).card : ℝ) * (Fintype.card α : ℝ)⁻¹ := by
    rw [show
        (∑ b : β, ((if Pred b then uniformObservationWeight (embed b) else 0 : NNReal) : ℝ)) =
          ∑ b : β, if Pred b then (Fintype.card α : ℝ)⁻¹ else 0 by
      apply Finset.sum_congr rfl
      intro b _hb
      by_cases hb : Pred b
      · simp [hb, uniformObservationWeight]
        rfl
      · simp [hb]]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, Finset.card_filter]
    simp only [nsmul_eq_mul]
  rw [hfull, hcond, hevent]
  calc
    (Fintype.card β : ℝ) * (Fintype.card α : ℝ)⁻¹ *
        (((Finset.univ.filter Pred).card : ℝ) * (Fintype.card β : ℝ)⁻¹) =
      ((Finset.univ.filter Pred).card : ℝ) * (Fintype.card α : ℝ)⁻¹ *
        ((Fintype.card β : ℝ) * (Fintype.card β : ℝ)⁻¹) := by
      ring
    _ = ((Finset.univ.filter Pred).card : ℝ) * (Fintype.card α : ℝ)⁻¹ := by
      rw [mul_inv_cancel₀ hnβ]
      ring

theorem sigmaFiberWeight_mul_conditionalMass_eq_eventMass
    {ι : Type*} [Fintype ι]
    {Fiber : ι → Type*} [∀ i, Fintype (Fiber i)] [∀ i, Nonempty (Fiber i)]
    (Pred : (Σ i : ι, Fiber i) → Prop) [DecidablePred Pred] :
    (∑ i : ι,
        ((∑ x : Fiber i,
          uniformObservationWeight (⟨i, x⟩ : (Σ i : ι, Fiber i)) : NNReal) : ℝ) *
          ((∑ x : Fiber i,
            if Pred ⟨i, x⟩ then uniformObservationWeight x else 0 : NNReal) : ℝ)) =
      ∑ p : (Σ i : ι, Fiber i),
        ((if Pred p then uniformObservationWeight p else 0 : NNReal) : ℝ) := by
  classical
  have hfiber :
      ∀ i : ι,
        ((∑ x : Fiber i,
          uniformObservationWeight (⟨i, x⟩ : (Σ i : ι, Fiber i)) : NNReal) : ℝ) *
            ((∑ x : Fiber i,
              if Pred ⟨i, x⟩ then uniformObservationWeight x else 0 : NNReal) : ℝ) =
          ∑ x : Fiber i,
            ((if Pred ⟨i, x⟩ then
              uniformObservationWeight (⟨i, x⟩ : (Σ i : ι, Fiber i))
            else 0 : NNReal) : ℝ) := by
    intro i
    exact uniformObservationWeight_fullFiber_mul_conditionalMass_eq_fullMass
      (α := (Σ i : ι, Fiber i)) (β := Fiber i)
      (embed := fun x => (⟨i, x⟩ : (Σ i : ι, Fiber i)))
      (Pred := fun x => Pred ⟨i, x⟩)
  calc
    (∑ i : ι,
        ((∑ x : Fiber i,
          uniformObservationWeight (⟨i, x⟩ : (Σ i : ι, Fiber i)) : NNReal) : ℝ) *
          ((∑ x : Fiber i,
            if Pred ⟨i, x⟩ then uniformObservationWeight x else 0 : NNReal) : ℝ)) =
        ∑ i : ι, ∑ x : Fiber i,
          ((if Pred ⟨i, x⟩ then
            uniformObservationWeight (⟨i, x⟩ : (Σ i : ι, Fiber i))
          else 0 : NNReal) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact hfiber i
    _ = ∑ p : (Σ i : ι, Fiber i),
        ((if Pred p then uniformObservationWeight p else 0 : NNReal) : ℝ) := by
      rw [Fintype.sum_sigma]

abbrev LeftDualFiberSigma (u : G.U) :=
  Σ W : LeftDualFiber (G := G) (r := r) u,
    LeftDualFiberPatch (G := G) (r := r) u W

abbrev RightDualFiberSigma (v : G.V) :=
  Σ W : RightDualFiber (G := G) (r := r) v,
    RightDualFiberPatch (G := G) (r := r) v W

def leftFiberPluralitySigmaPred
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (p : LeftDualFiberSigma (G := G) (r := r) u) : Prop :=
  leftDualImagePatchFunctional (G := G) (r := r) u decoded p.1.W p.2 =
    leftDualImagePluralityFunctional (G := G) (r := r) u decoded p.1.W

def rightFiberPluralitySigmaPred
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (p : RightDualFiberSigma (G := G) (r := r) v) : Prop :=
  rightDualImagePatchFunctional (G := G) (r := r) v decoded p.1.W p.2 =
    rightDualImagePluralityFunctional (G := G) (r := r) v decoded p.1.W

def leftFiberPluralitySigmaMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) : ℝ :=
  ∑ p : LeftDualFiberSigma (G := G) (r := r) u,
    ((if leftFiberPluralitySigmaPred (G := G) (r := r) u decoded p then
      uniformObservationWeight p
    else 0 : NNReal) : ℝ)

def rightFiberPluralitySigmaMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) : ℝ :=
  ∑ p : RightDualFiberSigma (G := G) (r := r) v,
    ((if rightFiberPluralitySigmaPred (G := G) (r := r) v decoded p then
      uniformObservationWeight p
    else 0 : NNReal) : ℝ)

def leftFiberPluralitySigmaProductMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) : ℝ :=
  ∑ W : LeftDualFiber (G := G) (r := r) u,
    ((∑ p : LeftDualFiberPatch (G := G) (r := r) u W,
      uniformObservationWeight
        (⟨W, p⟩ : LeftDualFiberSigma (G := G) (r := r) u) : NNReal) : ℝ) *
      ((∑ p : LeftDualFiberPatch (G := G) (r := r) u W,
        if leftFiberPluralitySigmaPred (G := G) (r := r) u decoded ⟨W, p⟩ then
          uniformObservationWeight p
        else 0 : NNReal) : ℝ)

def rightFiberPluralitySigmaProductMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) : ℝ :=
  ∑ W : RightDualFiber (G := G) (r := r) v,
    ((∑ p : RightDualFiberPatch (G := G) (r := r) v W,
      uniformObservationWeight
        (⟨W, p⟩ : RightDualFiberSigma (G := G) (r := r) v) : NNReal) : ℝ) *
      ((∑ p : RightDualFiberPatch (G := G) (r := r) v W,
        if rightFiberPluralitySigmaPred (G := G) (r := r) v decoded ⟨W, p⟩ then
          uniformObservationWeight p
        else 0 : NNReal) : ℝ)

theorem leftFiberPluralityCoherenceMass_eq_sigmaProductMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    leftFiberPluralityCoherenceMass (G := G) (r := r) u decoded =
      leftFiberPluralitySigmaProductMass (G := G) (r := r) u decoded := by
  unfold leftFiberPluralityCoherenceMass leftFiberPluralitySigmaProductMass
    leftDualFiberWeight leftDualImageFunctionalMass leftFiberPluralitySigmaPred
  simp
  -- Residual goal differs only in which `Decidable` instance the elaborator picked.
  congr!

theorem rightFiberPluralityCoherenceMass_eq_sigmaProductMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    rightFiberPluralityCoherenceMass (G := G) (r := r) v decoded =
      rightFiberPluralitySigmaProductMass (G := G) (r := r) v decoded := by
  unfold rightFiberPluralityCoherenceMass rightFiberPluralitySigmaProductMass
    rightDualFiberWeight rightDualImageFunctionalMass rightFiberPluralitySigmaPred
  simp
  -- Residual goal differs only in which `Decidable` instance the elaborator picked.
  congr!

theorem leftFiberPluralitySigmaProductMass_eq_sigmaMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    leftFiberPluralitySigmaProductMass (G := G) (r := r) u decoded =
      leftFiberPluralitySigmaMass (G := G) (r := r) u decoded := by
  unfold leftFiberPluralitySigmaProductMass leftFiberPluralitySigmaMass
  exact sigmaFiberWeight_mul_conditionalMass_eq_eventMass
    (ι := LeftDualFiber (G := G) (r := r) u)
    (Fiber := fun W => LeftDualFiberPatch (G := G) (r := r) u W)
    (Pred := leftFiberPluralitySigmaPred (G := G) (r := r) u decoded)

theorem rightFiberPluralitySigmaProductMass_eq_sigmaMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    rightFiberPluralitySigmaProductMass (G := G) (r := r) v decoded =
      rightFiberPluralitySigmaMass (G := G) (r := r) v decoded := by
  unfold rightFiberPluralitySigmaProductMass rightFiberPluralitySigmaMass
  exact sigmaFiberWeight_mul_conditionalMass_eq_eventMass
    (ι := RightDualFiber (G := G) (r := r) v)
    (Fiber := fun W => RightDualFiberPatch (G := G) (r := r) v W)
    (Pred := rightFiberPluralitySigmaPred (G := G) (r := r) v decoded)

theorem leftFiberPluralityCoherenceMass_eq_sigmaMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    leftFiberPluralityCoherenceMass (G := G) (r := r) u decoded =
      leftFiberPluralitySigmaMass (G := G) (r := r) u decoded := by
  rw [leftFiberPluralityCoherenceMass_eq_sigmaProductMass,
    leftFiberPluralitySigmaProductMass_eq_sigmaMass]

theorem rightFiberPluralityCoherenceMass_eq_sigmaMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    rightFiberPluralityCoherenceMass (G := G) (r := r) v decoded =
      rightFiberPluralitySigmaMass (G := G) (r := r) v decoded := by
  rw [rightFiberPluralityCoherenceMass_eq_sigmaProductMass,
    rightFiberPluralitySigmaProductMass_eq_sigmaMass]

theorem leftFiberPluralitySigmaPred_equiv
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (p : LeftObservationPatch (G := G) (r := r) u) :
    leftFiberPluralitySigmaPred (G := G) (r := r) u decoded
        ((leftObservationPatchEquivSigmaDualFiber (G := G) (r := r) u) p) ↔
      leftObsFunctional (G := G) (r := r) u decoded p =
        leftFiberPluralityRepresentative (G := G) (r := r) u decoded
          (leftObsDualImage (G := G) (r := r) u p) := by
  dsimp [leftFiberPluralitySigmaPred, leftObservationPatchEquivSigmaDualFiber,
    leftFiberPluralityRepresentative, leftDualImagePatchFunctional]
  rfl

theorem rightFiberPluralitySigmaPred_equiv
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (p : RightObservationPatch (G := G) (r := r) v) :
    rightFiberPluralitySigmaPred (G := G) (r := r) v decoded
        ((rightObservationPatchEquivSigmaDualFiber (G := G) (r := r) v) p) ↔
      rightObsFunctional (G := G) (r := r) v decoded p =
        rightFiberPluralityRepresentative (G := G) (r := r) v decoded
          (rightObsDualImage (G := G) (r := r) v p) := by
  dsimp [rightFiberPluralitySigmaPred, rightObservationPatchEquivSigmaDualFiber,
    rightFiberPluralityRepresentative, rightDualImagePatchFunctional]
  rfl

theorem leftFiberPluralitySigmaMass_eq_weightedMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    leftFiberPluralitySigmaMass (G := G) (r := r) u decoded =
      CompatibleEdgeMass.weightedMass
        (fun p : LeftObservationPatch (G := G) (r := r) u => uniformObservationWeight p)
        (fun p =>
          leftFiberPluralitySigmaPred (G := G) (r := r) u decoded
            ((leftObservationPatchEquivSigmaDualFiber (G := G) (r := r) u) p)) := by
  unfold leftFiberPluralitySigmaMass
  symm
  exact weightedMass_uniformObservationWeight_equiv_eventMass
    (leftObservationPatchEquivSigmaDualFiber (G := G) (r := r) u)
    (leftFiberPluralitySigmaPred (G := G) (r := r) u decoded)

theorem rightFiberPluralitySigmaMass_eq_weightedMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    rightFiberPluralitySigmaMass (G := G) (r := r) v decoded =
      CompatibleEdgeMass.weightedMass
        (fun p : RightObservationPatch (G := G) (r := r) v => uniformObservationWeight p)
        (fun p =>
          rightFiberPluralitySigmaPred (G := G) (r := r) v decoded
            ((rightObservationPatchEquivSigmaDualFiber (G := G) (r := r) v) p)) := by
  unfold rightFiberPluralitySigmaMass
  symm
  exact weightedMass_uniformObservationWeight_equiv_eventMass
    (rightObservationPatchEquivSigmaDualFiber (G := G) (r := r) v)
    (rightFiberPluralitySigmaPred (G := G) (r := r) v decoded)

theorem leftFiberPluralityCoherenceMass_eq_weightedMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    leftFiberPluralityCoherenceMass (G := G) (r := r) u decoded =
      CompatibleEdgeMass.weightedMass
        (fun p : LeftObservationPatch (G := G) (r := r) u => uniformObservationWeight p)
        (fun p =>
          leftObsFunctional (G := G) (r := r) u decoded p =
            leftFiberPluralityRepresentative (G := G) (r := r) u decoded
              (leftObsDualImage (G := G) (r := r) u p)) := by
  rw [leftFiberPluralityCoherenceMass_eq_sigmaMass,
    leftFiberPluralitySigmaMass_eq_weightedMass]
  exact CompatibleEdgeMass.weightedMass_congr
    (fun p : LeftObservationPatch (G := G) (r := r) u => uniformObservationWeight p)
    (fun p => leftFiberPluralitySigmaPred_equiv (G := G) (r := r) u decoded p)

theorem rightFiberPluralityCoherenceMass_eq_weightedMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    rightFiberPluralityCoherenceMass (G := G) (r := r) v decoded =
      CompatibleEdgeMass.weightedMass
        (fun p : RightObservationPatch (G := G) (r := r) v => uniformObservationWeight p)
        (fun p =>
          rightObsFunctional (G := G) (r := r) v decoded p =
            rightFiberPluralityRepresentative (G := G) (r := r) v decoded
              (rightObsDualImage (G := G) (r := r) v p)) := by
  rw [rightFiberPluralityCoherenceMass_eq_sigmaMass,
    rightFiberPluralitySigmaMass_eq_weightedMass]
  exact CompatibleEdgeMass.weightedMass_congr
    (fun p : RightObservationPatch (G := G) (r := r) v => uniformObservationWeight p)
    (fun p => rightFiberPluralitySigmaPred_equiv (G := G) (r := r) v decoded p)

theorem leftFiberPluralityCoherenceMass_eq_representativeCoherenceMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ) :
    leftFiberPluralityCoherenceMass (G := G) (r := r) u decoded =
      (leftVertexObservation (G := G) (r := r) u decoded consistencyValue
        ).representativeCoherenceMass
          (leftFiberPluralityRepresentative (G := G) (r := r) u decoded) := by
  rw [leftFiberPluralityCoherenceMass_eq_weightedMass]
  rfl

theorem rightFiberPluralityCoherenceMass_eq_representativeCoherenceMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ) :
    rightFiberPluralityCoherenceMass (G := G) (r := r) v decoded =
      (rightVertexObservation (G := G) (r := r) v decoded consistencyValue
        ).representativeCoherenceMass
          (rightFiberPluralityRepresentative (G := G) (r := r) v decoded) := by
  rw [rightFiberPluralityCoherenceMass_eq_weightedMass]
  rfl

theorem leftFiberPluralityPairAgreement_le_representativeCoherenceMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ) :
    leftFiberPluralityPairAgreement (G := G) (r := r) u decoded ≤
      (leftVertexObservation (G := G) (r := r) u decoded consistencyValue
        ).representativeCoherenceMass
          (leftFiberPluralityRepresentative (G := G) (r := r) u decoded) := by
  rw [← leftFiberPluralityCoherenceMass_eq_representativeCoherenceMass
    (G := G) (r := r) u decoded consistencyValue]
  exact leftFiberPluralityPairAgreement_le_coherenceMass (G := G) (r := r) u decoded

theorem rightFiberPluralityPairAgreement_le_representativeCoherenceMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ) :
    rightFiberPluralityPairAgreement (G := G) (r := r) v decoded ≤
      (rightVertexObservation (G := G) (r := r) v decoded consistencyValue
        ).representativeCoherenceMass
          (rightFiberPluralityRepresentative (G := G) (r := r) v decoded) := by
  rw [← rightFiberPluralityCoherenceMass_eq_representativeCoherenceMass
    (G := G) (r := r) v decoded consistencyValue]
  exact rightFiberPluralityPairAgreement_le_coherenceMass (G := G) (r := r) v decoded

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
