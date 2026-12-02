import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.FiberPairWeightsF2
import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.FiberPluralityF2

/-!
# Concrete same-fiber agreement algebra

This file keeps the expensive dependent transports out of the component-facing weight file.
The component sampler remembers only a pair of patches and a same-dual proof; the canonical
dual-first sampler remembers the sampled dual image as well.  Agreement is kept extensional
(`AgreeOnInf`) on the ambient space, and dependent transport equality is recovered only through
a small generic lemma.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteFiberAgreement :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteFiberAgreement : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

theorem weightedMass_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (w : α → NNReal) (pred : α → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass w pred =
      CompatibleEdgeMass.weightedMass
        (fun b : β => w (e.symm b))
        (fun b : β => pred (e.symm b)) := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  exact Fintype.sum_equiv e
    (fun a : α => (w a : ℝ) * if pred a then (1 : ℝ) else 0)
    (fun b : β => (w (e.symm b) : ℝ) * if pred (e.symm b) then (1 : ℝ) else 0)
    (by intro a; simp)

theorem weightedMass_equiv_of {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (wα : α → NNReal) (wβ : β → NNReal)
    (predα : α → Prop) (predβ : β → Prop) [DecidablePred predα] [DecidablePred predβ]
    (hw : ∀ a, wα a = wβ (e a))
    (hpred : ∀ a, predα a ↔ predβ (e a)) :
    CompatibleEdgeMass.weightedMass wα predα =
      CompatibleEdgeMass.weightedMass wβ predβ := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  exact Fintype.sum_equiv e
    (fun a : α => (wα a : ℝ) * if predα a then (1 : ℝ) else 0)
    (fun b : β => (wβ b : ℝ) * if predβ b then (1 : ℝ) else 0)
    (by
      intro a
      rw [show (wα a : ℝ) = (wβ (e a) : ℝ) by
        exact congrArg (fun x : NNReal => (x : ℝ)) (hw a)]
      by_cases ha : predα a
      · have hb : predβ (e a) := (hpred a).1 ha
        simp [ha, hb]
      · have hb : ¬ predβ (e a) := fun hb => ha ((hpred a).2 hb)
        simp [ha, hb])

def finiteFiberLabelMass {α β : Type*} [Fintype α] [DecidableEq β]
    (label : α → β) (b : β) : ℝ :=
  ∑ x : α, ((if label x = b then uniformObservationWeight x else 0 : NNReal) : ℝ)

def finiteFiberCollisionMass {α β : Type*} [Fintype α] [DecidableEq β]
    (label : α → β) : ℝ :=
  ∑ x : α, ∑ y : α,
    (uniformObservationWeight x : ℝ) * (uniformObservationWeight y : ℝ) *
      if label x = label y then (1 : ℝ) else 0

theorem finiteFiberLabelMass_sq_sum_eq_collisionMass
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (label : α → β) :
    (∑ b : β, finiteFiberLabelMass label b ^ 2) =
      finiteFiberCollisionMass label := by
  classical
  unfold finiteFiberLabelMass finiteFiberCollisionMass
  calc
    (∑ b : β,
        (∑ x : α,
          ((if label x = b then uniformObservationWeight x else 0 : NNReal) : ℝ)) ^ 2)
        =
      ∑ b : β,
        (∑ x : α,
          ((if label x = b then uniformObservationWeight x else 0 : NNReal) : ℝ)) *
        (∑ y : α,
          ((if label y = b then uniformObservationWeight y else 0 : NNReal) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro b _hb
        ring
    _ =
      ∑ b : β, ∑ x : α, ∑ y : α,
        ((if label x = b then uniformObservationWeight x else 0 : NNReal) : ℝ) *
          ((if label y = b then uniformObservationWeight y else 0 : NNReal) : ℝ) := by
        apply Finset.sum_congr rfl
        intro b _hb
        rw [Finset.sum_mul_sum]
    _ =
      ∑ x : α, ∑ y : α, ∑ b : β,
        ((if label x = b then uniformObservationWeight x else 0 : NNReal) : ℝ) *
          ((if label y = b then uniformObservationWeight y else 0 : NNReal) : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _hx
        rw [Finset.sum_comm]
    _ =
      ∑ x : α, ∑ y : α,
        (uniformObservationWeight x : ℝ) * (uniformObservationWeight y : ℝ) *
          if label x = label y then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _hx
        apply Finset.sum_congr rfl
        intro y _hy
        by_cases hxy : label x = label y
        · rw [Finset.sum_eq_single (label x)]
          · simp [hxy]
          · intro b _hb hb
            have hxb : label x ≠ b := fun h => hb h.symm
            simp [hxb]
          · intro hmem
            simp at hmem
        · rw [Finset.sum_eq_zero]
          · simp [hxy]
          · intro b _hb
            by_cases hxb : label x = b
            · have hyb : label y ≠ b := by
                intro hyb
                exact hxy (hxb.trans hyb.symm)
              simp [hxb, hyb]
            · simp [hxb]

theorem sigmaFiberCollisionMass_eq_sum_sq
    {ι : Type*} [Fintype ι]
    {Fiber : ι → Type*} [∀ i, Fintype (Fiber i)]
    {Label : ι → Type*} [∀ i, Fintype (Label i)] [∀ i, DecidableEq (Label i)]
    (imageWeight : ι → NNReal)
    (label : ∀ i, Fiber i → Label i) :
    CompatibleEdgeMass.weightedMass
        (fun p : Σ i : ι, Fiber i × Fiber i =>
          imageWeight p.1 * uniformObservationWeight p.2.1 * uniformObservationWeight p.2.2)
        (fun p : Σ i : ι, Fiber i × Fiber i =>
          label p.1 p.2.1 = label p.1 p.2.2) =
      ∑ i : ι,
        (imageWeight i : ℝ) *
          ∑ b : Label i, finiteFiberLabelMass (label i) b ^ 2 := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : Fiber i, ∑ y : Fiber i,
        ((imageWeight i * uniformObservationWeight x * uniformObservationWeight y : NNReal) :
            ℝ) *
          if label i x = label i y then (1 : ℝ) else 0)
        =
      (imageWeight i : ℝ) *
        ∑ x : Fiber i, ∑ y : Fiber i,
          (uniformObservationWeight x : ℝ) * (uniformObservationWeight y : ℝ) *
            if label i x = label i y then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _hx
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _hy
        simp [NNReal.coe_mul]
        ring_nf
    _ =
      (imageWeight i : ℝ) * finiteFiberCollisionMass (label i) := by
        rfl
    _ =
      (imageWeight i : ℝ) *
        ∑ b : Label i, finiteFiberLabelMass (label i) b ^ 2 := by
        rw [finiteFiberLabelMass_sq_sum_eq_collisionMass]

theorem transported_functional_eq_iff_agreeOnInf
    {V : Type*} [AddCommGroup V] [Module F2 V] {r : ℕ}
    {S T W : GrassmannAgreement.GrassmannSubspace F2 V r}
    (hS : S = W) (hT : T = W)
    (f : GrassmannAgreement.GrassmannFunctional F2 V S)
    (g : GrassmannAgreement.GrassmannFunctional F2 V T) :
    Eq.ndrec
        (motive := fun W' => GrassmannAgreement.GrassmannFunctional F2 V W')
        f hS =
      Eq.ndrec
        (motive := fun W' => GrassmannAgreement.GrassmannFunctional F2 V W')
        g hT ↔
    GrassmannAgreement.GrassmannFunctional.AgreeOnInf f g := by
  cases hS
  cases hT
  constructor
  · intro h x hxS hxT
    have hx : (⟨x, hxS⟩ : (S : Submodule F2 V)) = ⟨x, hxT⟩ := Subtype.ext rfl
    rw [← hx]
    exact LinearMap.congr_fun h ⟨x, hxS⟩
  · intro h
    ext x
    exact h x.1 x.2 x.2

/-- Left patch functional transported to the sampled dual image of a dual-first fiber. -/
def leftDualFiberPatchFunctional
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (W : LeftDualFiber (G := G) (r := r) u)
    (p : LeftDualFiberPatch (G := G) (r := r) u W) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a)) W.W :=
  Eq.ndrec
    (motive := fun W' =>
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) W')
    (leftObsFunctional u decoded p.1) p.2

/-- Right patch functional transported to the sampled dual image of a dual-first fiber. -/
def rightDualFiberPatchFunctional
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (W : RightDualFiber (G := G) (r := r) v)
    (p : RightDualFiberPatch (G := G) (r := r) v W) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b)) W.W :=
  Eq.ndrec
    (motive := fun W' =>
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) W')
    (rightObsFunctional v decoded p.1) p.2

abbrev LeftFiberPairByDualSigma (u : G.U) :=
  Σ W : LeftDualFiber (G := G) (r := r) u,
    LeftDualFiberPatch (G := G) (r := r) u W ×
      LeftDualFiberPatch (G := G) (r := r) u W

abbrev RightFiberPairByDualSigma (v : G.V) :=
  Σ W : RightDualFiber (G := G) (r := r) v,
    RightDualFiberPatch (G := G) (r := r) v W ×
      RightDualFiberPatch (G := G) (r := r) v W

def leftFiberPairByDualSigmaWeight {u : G.U}
    (p : LeftFiberPairByDualSigma (G := G) (r := r) u) : NNReal :=
  leftDualFiberWeight (G := G) (r := r) p.1 *
    uniformObservationWeight p.2.1 * uniformObservationWeight p.2.2

def rightFiberPairByDualSigmaWeight {v : G.V}
    (p : RightFiberPairByDualSigma (G := G) (r := r) v) : NNReal :=
  rightDualFiberWeight (G := G) (r := r) p.1 *
    uniformObservationWeight p.2.1 * uniformObservationWeight p.2.2

def leftFiberPairByDualSigmaTransportAgree
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (p : LeftFiberPairByDualSigma (G := G) (r := r) u) : Prop :=
  leftDualFiberPatchFunctional (G := G) (r := r) u decoded p.1 p.2.1 =
    leftDualFiberPatchFunctional (G := G) (r := r) u decoded p.1 p.2.2

def rightFiberPairByDualSigmaTransportAgree
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (p : RightFiberPairByDualSigma (G := G) (r := r) v) : Prop :=
  rightDualFiberPatchFunctional (G := G) (r := r) v decoded p.1 p.2.1 =
    rightDualFiberPatchFunctional (G := G) (r := r) v decoded p.1 p.2.2

/-- `leftFiberPairByDualSigmaTransportAgree` is a `def`-wrapped equality of transported
patch functionals; instance resolution cannot see through the wrapper. -/
instance leftFiberPairByDualSigmaTransportAgree_decidablePred
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    DecidablePred (leftFiberPairByDualSigmaTransportAgree (G := G) (r := r) u decoded) :=
  fun p =>
    inferInstanceAs
      (Decidable
        (leftDualFiberPatchFunctional (G := G) (r := r) u decoded p.1 p.2.1 =
          leftDualFiberPatchFunctional (G := G) (r := r) u decoded p.1 p.2.2))

/-- `rightFiberPairByDualSigmaTransportAgree` is a `def`-wrapped equality of transported
patch functionals; instance resolution cannot see through the wrapper. -/
instance rightFiberPairByDualSigmaTransportAgree_decidablePred
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    DecidablePred (rightFiberPairByDualSigmaTransportAgree (G := G) (r := r) v decoded) :=
  fun p =>
    inferInstanceAs
      (Decidable
        (rightDualFiberPatchFunctional (G := G) (r := r) v decoded p.1 p.2.1 =
          rightDualFiberPatchFunctional (G := G) (r := r) v decoded p.1 p.2.2))

theorem leftDualFiberLabelMass_eq_dualImageFunctionalMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (W : LeftDualFiber (G := G) (r := r) u)
    (φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.a)) W.W) :
    finiteFiberLabelMass
        (leftDualFiberPatchFunctional (G := G) (r := r) u decoded W) φ =
      (leftDualImageFunctionalMass (G := G) (r := r) u decoded W.W φ : ℝ) := by
  unfold finiteFiberLabelMass leftDualImageFunctionalMass
    leftDualFiberPatchFunctional leftDualImagePatchFunctional
  rw [NNReal.coe_sum]
  -- The two sides differ only in which `Decidable`/`Fintype` instance the elaborator picked.
  congr!

theorem rightDualFiberLabelMass_eq_dualImageFunctionalMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (W : RightDualFiber (G := G) (r := r) v)
    (φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) W.W) :
    finiteFiberLabelMass
        (rightDualFiberPatchFunctional (G := G) (r := r) v decoded W) φ =
      (rightDualImageFunctionalMass (G := G) (r := r) v decoded W.W φ : ℝ) := by
  unfold finiteFiberLabelMass rightDualImageFunctionalMass
    rightDualFiberPatchFunctional rightDualImagePatchFunctional
  rw [NNReal.coe_sum]
  -- The two sides differ only in which `Decidable`/`Fintype` instance the elaborator picked.
  congr!

/-- Dual-first left same-fiber agreement stated in the explicitly sampled dual image. -/
def leftFiberPairByDualTransportAgree
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (p : LeftFiberPairByDual (G := G) (r := r) u) : Prop :=
  leftDualFiberPatchFunctional (G := G) (r := r) u decoded p.W p.p₁ =
    leftDualFiberPatchFunctional (G := G) (r := r) u decoded p.W p.p₂

/-- Dual-first right same-fiber agreement stated in the explicitly sampled dual image. -/
def rightFiberPairByDualTransportAgree
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (p : RightFiberPairByDual (G := G) (r := r) v) : Prop :=
  rightDualFiberPatchFunctional (G := G) (r := r) v decoded p.W p.p₁ =
    rightDualFiberPatchFunctional (G := G) (r := r) v decoded p.W p.p₂

theorem leftFiberPairByDualWeight_equivSigma
    (u : G.U) (p : LeftFiberPairByDual (G := G) (r := r) u) :
    leftFiberPairByDualWeight (G := G) (r := r) p =
      leftFiberPairByDualSigmaWeight (G := G) (r := r)
        ((LeftFiberPairByDual.equivSigma (G := G) (r := r) u) p) := by
  cases p
  rfl

theorem rightFiberPairByDualWeight_equivSigma
    (v : G.V) (p : RightFiberPairByDual (G := G) (r := r) v) :
    rightFiberPairByDualWeight (G := G) (r := r) p =
      rightFiberPairByDualSigmaWeight (G := G) (r := r)
        ((RightFiberPairByDual.equivSigma (G := G) (r := r) v) p) := by
  cases p
  rfl

theorem leftFiberPairByDualTransportAgree_equivSigma
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (p : LeftFiberPairByDual (G := G) (r := r) u) :
    leftFiberPairByDualTransportAgree (G := G) (r := r) u decoded p ↔
      leftFiberPairByDualSigmaTransportAgree (G := G) (r := r) u decoded
        ((LeftFiberPairByDual.equivSigma (G := G) (r := r) u) p) := by
  cases p
  rfl

theorem rightFiberPairByDualTransportAgree_equivSigma
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (p : RightFiberPairByDual (G := G) (r := r) v) :
    rightFiberPairByDualTransportAgree (G := G) (r := r) v decoded p ↔
      rightFiberPairByDualSigmaTransportAgree (G := G) (r := r) v decoded
        ((RightFiberPairByDual.equivSigma (G := G) (r := r) v) p) := by
  cases p
  rfl

theorem leftFiberPairByDual_transportAgree_iff_agree
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (p : LeftFiberPairByDual (G := G) (r := r) u) :
    leftFiberPairByDualTransportAgree (G := G) (r := r) u decoded p ↔
      leftFiberPairAgree (G := G) (r := r) decoded p.toFiberPair := by
  cases p with
  | mk W p₁ p₂ =>
      unfold leftFiberPairByDualTransportAgree leftDualFiberPatchFunctional
        leftFiberPairAgree LeftFiberPairByDual.toFiberPair
      exact transported_functional_eq_iff_agreeOnInf
        (hS := p₁.2)
        (hT := p₂.2)
        (f := leftObsFunctional (G := G) (r := r) u decoded p₁.1)
        (g := leftObsFunctional (G := G) (r := r) u decoded p₂.1)

theorem rightFiberPairByDual_transportAgree_iff_agree
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (p : RightFiberPairByDual (G := G) (r := r) v) :
    rightFiberPairByDualTransportAgree (G := G) (r := r) v decoded p ↔
      rightFiberPairAgree (G := G) (r := r) decoded p.toFiberPair := by
  cases p with
  | mk W p₁ p₂ =>
      unfold rightFiberPairByDualTransportAgree rightDualFiberPatchFunctional
        rightFiberPairAgree RightFiberPairByDual.toFiberPair
      exact transported_functional_eq_iff_agreeOnInf
        (hS := p₁.2)
        (hT := p₂.2)
        (f := rightObsFunctional (G := G) (r := r) v decoded p₁.1)
        (g := rightObsFunctional (G := G) (r := r) v decoded p₂.1)

theorem leftFiberPairByDualAgreement_eq_transportAgreement
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    leftFiberPairByDualAgreement (G := G) (r := r) decoded
        (leftFiberPairByDualWeight (G := G) (r := r)) =
      CompatibleEdgeMass.weightedMass
        (leftFiberPairByDualWeight (G := G) (r := r))
        (leftFiberPairByDualTransportAgree (G := G) (r := r) u decoded) := by
  unfold leftFiberPairByDualAgreement
  exact CompatibleEdgeMass.weightedMass_congr
    (leftFiberPairByDualWeight (G := G) (r := r))
    (fun p =>
      (leftFiberPairByDual_transportAgree_iff_agree
        (G := G) (r := r) u decoded p).symm)

theorem rightFiberPairByDualAgreement_eq_transportAgreement
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    rightFiberPairByDualAgreement (G := G) (r := r) decoded
        (rightFiberPairByDualWeight (G := G) (r := r)) =
      CompatibleEdgeMass.weightedMass
        (rightFiberPairByDualWeight (G := G) (r := r))
        (rightFiberPairByDualTransportAgree (G := G) (r := r) v decoded) := by
  unfold rightFiberPairByDualAgreement
  exact CompatibleEdgeMass.weightedMass_congr
    (rightFiberPairByDualWeight (G := G) (r := r))
    (fun p =>
      (rightFiberPairByDual_transportAgree_iff_agree
        (G := G) (r := r) v decoded p).symm)

theorem leftFiberPairByDualTransportAgreement_eq_sigmaCollision
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    CompatibleEdgeMass.weightedMass
        (leftFiberPairByDualWeight (G := G) (r := r))
        (leftFiberPairByDualTransportAgree (G := G) (r := r) u decoded) =
      CompatibleEdgeMass.weightedMass
        (leftFiberPairByDualSigmaWeight (G := G) (r := r))
        (leftFiberPairByDualSigmaTransportAgree (G := G) (r := r) u decoded) := by
  classical
  exact weightedMass_equiv_of
    (LeftFiberPairByDual.equivSigma (G := G) (r := r) u)
    (leftFiberPairByDualWeight (G := G) (r := r))
    (leftFiberPairByDualSigmaWeight (G := G) (r := r))
    (leftFiberPairByDualTransportAgree (G := G) (r := r) u decoded)
    (leftFiberPairByDualSigmaTransportAgree (G := G) (r := r) u decoded)
    (leftFiberPairByDualWeight_equivSigma (G := G) (r := r) u)
    (leftFiberPairByDualTransportAgree_equivSigma (G := G) (r := r) u decoded)

theorem rightFiberPairByDualTransportAgreement_eq_sigmaCollision
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    CompatibleEdgeMass.weightedMass
        (rightFiberPairByDualWeight (G := G) (r := r))
        (rightFiberPairByDualTransportAgree (G := G) (r := r) v decoded) =
      CompatibleEdgeMass.weightedMass
        (rightFiberPairByDualSigmaWeight (G := G) (r := r))
        (rightFiberPairByDualSigmaTransportAgree (G := G) (r := r) v decoded) := by
  classical
  exact weightedMass_equiv_of
    (RightFiberPairByDual.equivSigma (G := G) (r := r) v)
    (rightFiberPairByDualWeight (G := G) (r := r))
    (rightFiberPairByDualSigmaWeight (G := G) (r := r))
    (rightFiberPairByDualTransportAgree (G := G) (r := r) v decoded)
    (rightFiberPairByDualSigmaTransportAgree (G := G) (r := r) v decoded)
    (rightFiberPairByDualWeight_equivSigma (G := G) (r := r) v)
    (rightFiberPairByDualTransportAgree_equivSigma (G := G) (r := r) v decoded)

theorem leftFiberPairByDualSigmaAgreement_eq_sumSq
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    CompatibleEdgeMass.weightedMass
        (leftFiberPairByDualSigmaWeight (G := G) (r := r))
        (leftFiberPairByDualSigmaTransportAgree (G := G) (r := r) u decoded) =
      ∑ W : LeftDualFiber (G := G) (r := r) u,
        (leftDualFiberWeight (G := G) (r := r) W : ℝ) *
          ∑ φ : GrassmannAgreement.GrassmannFunctional F2
              (Module.Dual F2 (AffineLabelSpace 2 G.a)) W.W,
            finiteFiberLabelMass
              (leftDualFiberPatchFunctional (G := G) (r := r) u decoded W) φ ^ 2 := by
  unfold leftFiberPairByDualSigmaWeight leftFiberPairByDualSigmaTransportAgree
  exact sigmaFiberCollisionMass_eq_sum_sq
    (imageWeight := leftDualFiberWeight (G := G) (r := r))
    (label := fun W p =>
      leftDualFiberPatchFunctional (G := G) (r := r) u decoded W p)

theorem rightFiberPairByDualSigmaAgreement_eq_sumSq
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    CompatibleEdgeMass.weightedMass
        (rightFiberPairByDualSigmaWeight (G := G) (r := r))
        (rightFiberPairByDualSigmaTransportAgree (G := G) (r := r) v decoded) =
      ∑ W : RightDualFiber (G := G) (r := r) v,
        (rightDualFiberWeight (G := G) (r := r) W : ℝ) *
          ∑ φ : GrassmannAgreement.GrassmannFunctional F2
              (Module.Dual F2 (AffineLabelSpace 2 G.b)) W.W,
            finiteFiberLabelMass
              (rightDualFiberPatchFunctional (G := G) (r := r) v decoded W) φ ^ 2 := by
  unfold rightFiberPairByDualSigmaWeight rightFiberPairByDualSigmaTransportAgree
  exact sigmaFiberCollisionMass_eq_sum_sq
    (imageWeight := rightDualFiberWeight (G := G) (r := r))
    (label := fun W p =>
      rightDualFiberPatchFunctional (G := G) (r := r) v decoded W p)

theorem leftFiberPairByDualTransportAgreement_eq_pluralityPairAgreement
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    CompatibleEdgeMass.weightedMass
        (leftFiberPairByDualWeight (G := G) (r := r))
        (leftFiberPairByDualTransportAgree (G := G) (r := r) u decoded) =
      leftFiberPluralityPairAgreement (G := G) (r := r) u decoded := by
  classical
  rw [leftFiberPairByDualTransportAgreement_eq_sigmaCollision (G := G) (r := r) u decoded]
  rw [leftFiberPairByDualSigmaAgreement_eq_sumSq (G := G) (r := r) u decoded]
  unfold leftFiberPluralityPairAgreement
  apply Finset.sum_congr rfl
  intro W _hW
  apply congrArg (fun t : ℝ => (leftDualFiberWeight (G := G) (r := r) W : ℝ) * t)
  apply Finset.sum_congr rfl
  intro φ _hφ
  rw [leftDualFiberLabelMass_eq_dualImageFunctionalMass (G := G) (r := r) u decoded W φ]

theorem rightFiberPairByDualTransportAgreement_eq_pluralityPairAgreement
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    CompatibleEdgeMass.weightedMass
        (rightFiberPairByDualWeight (G := G) (r := r))
        (rightFiberPairByDualTransportAgree (G := G) (r := r) v decoded) =
      rightFiberPluralityPairAgreement (G := G) (r := r) v decoded := by
  classical
  rw [rightFiberPairByDualTransportAgreement_eq_sigmaCollision (G := G) (r := r) v decoded]
  rw [rightFiberPairByDualSigmaAgreement_eq_sumSq (G := G) (r := r) v decoded]
  unfold rightFiberPluralityPairAgreement
  apply Finset.sum_congr rfl
  intro W _hW
  apply congrArg (fun t : ℝ => (rightDualFiberWeight (G := G) (r := r) W : ℝ) * t)
  apply Finset.sum_congr rfl
  intro φ _hφ
  rw [rightDualFiberLabelMass_eq_dualImageFunctionalMass (G := G) (r := r) v decoded W φ]

theorem leftFiberPairByDualAgreement_eq_pluralityPairAgreement
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    leftFiberPairByDualAgreement (G := G) (r := r) decoded
        (leftFiberPairByDualWeight (G := G) (r := r)) =
      leftFiberPluralityPairAgreement (G := G) (r := r) u decoded := by
  rw [leftFiberPairByDualAgreement_eq_transportAgreement (G := G) (r := r) u decoded]
  rw [leftFiberPairByDualTransportAgreement_eq_pluralityPairAgreement
    (G := G) (r := r) u decoded]

theorem rightFiberPairByDualAgreement_eq_pluralityPairAgreement
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    rightFiberPairByDualAgreement (G := G) (r := r) decoded
        (rightFiberPairByDualWeight (G := G) (r := r)) =
      rightFiberPluralityPairAgreement (G := G) (r := r) v decoded := by
  rw [rightFiberPairByDualAgreement_eq_transportAgreement (G := G) (r := r) v decoded]
  rw [rightFiberPairByDualTransportAgreement_eq_pluralityPairAgreement
    (G := G) (r := r) v decoded]

theorem leftFiberPairAgreement_eq_pluralityPairAgreement
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    leftFiberPairAgreement (G := G) (r := r) decoded
        (leftFiberPairWeight (G := G) (r := r)) =
      leftFiberPluralityPairAgreement (G := G) (r := r) u decoded := by
  rw [leftFiberPairAgreement_eq_byDualAgreement (G := G) (r := r) u decoded]
  rw [leftFiberPairByDualAgreement_eq_pluralityPairAgreement (G := G) (r := r) u decoded]

theorem rightFiberPairAgreement_eq_pluralityPairAgreement
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    rightFiberPairAgreement (G := G) (r := r) decoded
        (rightFiberPairWeight (G := G) (r := r)) =
      rightFiberPluralityPairAgreement (G := G) (r := r) v decoded := by
  rw [rightFiberPairAgreement_eq_byDualAgreement (G := G) (r := r) v decoded]
  rw [rightFiberPairByDualAgreement_eq_pluralityPairAgreement (G := G) (r := r) v decoded]

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
