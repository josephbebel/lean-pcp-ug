import UniqueGames.ConstantRegime.Decoding.List

/-!
# UniqueGames.ConstantRegime.Decoding.DictatorMass

Direct decoding from Fourier mass on one dictator subspace.

This isolates the part of the list-decoding machinery used by the concrete triangle verifier:
once a folded proof has enough Fourier mass on a single dictator-frequency subspace `Lambda y`,
coset rounding on the orthogonal subgroup `R y` yields a quotient decoder with matching agreement.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section TensorDictatorMass

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "G1" => G n1 tailDims
local notation "W1" => W tailDims
local notation "V1'" => V1 n1

local instance instAddCommGroupG1DictatorMass : AddCommGroup G1 :=
  instAddCommGroupG (n1 := n1) (tailDims := tailDims)

abbrev instAddCommMonoidG1DictatorMass : AddCommMonoid G1 :=
  (instAddCommGroupG1DictatorMass (n1 := n1) (tailDims := tailDims)).toAddCommMonoid

local instance instFintypeG1DictatorMass : Fintype G1 :=
  instFintypeG (n1 := n1) (tailDims := tailDims)

local instance instDecidableEqG1DictatorMass : DecidableEq G1 :=
  instDecidableEqG (n1 := n1) (tailDims := tailDims)

local instance instModuleG1DictatorMass : Module F2 G1 :=
  instModuleG (n1 := n1) (tailDims := tailDims)

local instance instAddCommGroupW1DictatorMass : AddCommGroup W1 :=
  UniqueGames.instAddCommGroupTensor (dims := tailDims)

local instance instModuleW1DictatorMass : Module F2 W1 :=
  UniqueGames.instModuleTensor (dims := tailDims)

local instance instFintypeV1DictatorMass : Fintype V1' :=
  instFintypeV1 (n1 := n1)

local instance instDecidableEqV1DictatorMass : DecidableEq V1' := by
  classical
  infer_instance

local instance instNonemptyV1DictatorMass : Nonempty V1' :=
  ⟨0⟩

noncomputable abbrev dictatorMassPairing :
    @Pairing G1
      (instAddCommGroupG1DictatorMass (n1 := n1) (tailDims := tailDims))
      (instModuleG1DictatorMass (n1 := n1) (tailDims := tailDims)) := by
  change
    @Pairing (Tensor (n1 :: tailDims))
      (UniqueGames.instAddCommGroupTensor (dims := n1 :: tailDims))
      (UniqueGames.instModuleTensor (dims := n1 :: tailDims))
  exact tensorPairing n1 tailDims

local notation "Bt" => dictatorMassPairing (n1 := n1) (tailDims := tailDims)

noncomputable abbrev dictatorMassAnn (Rsub : AddSubgroup G1) : G1 → Prop :=
  @ann G1
    (instAddCommGroupG1DictatorMass (n1 := n1) (tailDims := tailDims))
    (instModuleG1DictatorMass (n1 := n1) (tailDims := tailDims))
    Bt Rsub

noncomputable abbrev dictatorMassFiberFourierMass
    (F : G1 → V1') (P : G1 → Prop) [DecidablePred P] : ℝ :=
  @fiberFourierMass G1 V1'
    (instAddCommGroupG1DictatorMass (n1 := n1) (tailDims := tailDims))
    (instFintypeG1DictatorMass (n1 := n1) (tailDims := tailDims))
    (instModuleG1DictatorMass (n1 := n1) (tailDims := tailDims))
    (instFintypeV1DictatorMass (n1 := n1))
    (instDecidableEqV1DictatorMass (n1 := n1))
    Bt F P inferInstance

noncomputable abbrev dictatorMassLambdaMass (F : G1 → V1') (y : W1) : ℝ :=
  @dictatorMassFiberFourierMass n1 tailDims F
    (fun r : G1 => r ∈ (Lambda (n1 := n1) (tailDims := tailDims) y : Set G1))
    (Classical.decPred _)

noncomputable abbrev dictatorMassAnnMass (F : G1 → V1') (Rsub : AddSubgroup G1) : ℝ :=
  @dictatorMassFiberFourierMass n1 tailDims F
    (dictatorMassAnn (n1 := n1) (tailDims := tailDims) Rsub)
    (Classical.decPred _)

abbrev dictatorMassPairingFlipNondegenerate : Prop :=
  @LinearMap.BilinForm.Nondegenerate F2 G1 (by infer_instance)
    (instAddCommMonoidG1DictatorMass (n1 := n1) (tailDims := tailDims))
    (instModuleG1DictatorMass (n1 := n1) (tailDims := tailDims))
    (@LinearMap.BilinForm.flip F2 G1 (by infer_instance)
      (instAddCommMonoidG1DictatorMass (n1 := n1) (tailDims := tailDims))
      (instModuleG1DictatorMass (n1 := n1) (tailDims := tailDims))
      Bt)

theorem dictatorMass_le_annMass
    (F : G1 → V1')
    (y : W1) :
    dictatorMassLambdaMass (n1 := n1) (tailDims := tailDims) F y
      ≤
    dictatorMassAnnMass (n1 := n1) (tailDims := tailDims) F
        (R (n1 := n1) (tailDims := tailDims) y).toAddSubgroup := by
  classical
  refine @fiberFourierMass_mono G1 V1'
    (instAddCommGroupG1DictatorMass (n1 := n1) (tailDims := tailDims))
    (instFintypeG1DictatorMass (n1 := n1) (tailDims := tailDims))
    (instModuleG1DictatorMass (n1 := n1) (tailDims := tailDims))
    (instFintypeV1DictatorMass (n1 := n1))
    (instDecidableEqV1DictatorMass (n1 := n1))
    Bt
    (fun r : G1 => r ∈ (Lambda (n1 := n1) (tailDims := tailDims) y : Set G1))
    (dictatorMassAnn (n1 := n1) (tailDims := tailDims)
      (R (n1 := n1) (tailDims := tailDims) y).toAddSubgroup)
    (Classical.decPred _) (Classical.decPred _) F ?_
  intro r hr z
  have hzmem : (z : G1) ∈ (R (n1 := n1) (tailDims := tailDims) y : Submodule F2 G1) := z.2
  have hzorth :
      ∀ n : G1, n ∈ Lambda (n1 := n1) (tailDims := tailDims) y →
        Bt n (z : G1) = 0 := by
    exact hzmem
  exact hzorth r hr

theorem exists_coset_decoder_of_dictator_mass
    (hB : dictatorMassPairingFlipNondegenerate (n1 := n1) (tailDims := tailDims))
    (F : G1 → V1')
    (y : W1)
    (η : ℝ)
    (hmass :
      η ≤
        dictatorMassLambdaMass (n1 := n1) (tailDims := tailDims) F y) :
    ∃ g : (G1 ⧸ (R (n1 := n1) (tailDims := tailDims) y).toAddSubgroup) → V1',
      cosetAgreeProb
          (R := (R (n1 := n1) (tailDims := tailDims) y).toAddSubgroup)
          (F := F) g
        ≥ η := by
  let Ry : AddSubgroup G1 := (R (n1 := n1) (tailDims := tailDims) y).toAddSubgroup
  have hmassAnn :
      η ≤ dictatorMassAnnMass (n1 := n1) (tailDims := tailDims) F Ry := by
    exact le_trans hmass (dictatorMass_le_annMass (n1 := n1) (tailDims := tailDims) (F := F) y)
  rcases @exists_coset_rounding G1 V1'
      (instAddCommGroupG1DictatorMass (n1 := n1) (tailDims := tailDims))
      (instFintypeG1DictatorMass (n1 := n1) (tailDims := tailDims))
      (instFintypeV1DictatorMass (n1 := n1))
      (instDecidableEqV1DictatorMass (n1 := n1))
      Ry F (instNonemptyV1DictatorMass (n1 := n1)) with ⟨g, hg_disagree⟩
  refine ⟨g, ?_⟩
  have hErr :
      (∑ a : V1', l2sq (fun x : G1 =>
        fiberIndicator F a x - P_R (R := Ry) (fiberIndicator F a) x))
        =
      1 - dictatorMassAnnMass (n1 := n1) (tailDims := tailDims) F Ry := by
    exact
      (@sum_l2sq_fiberIndicator_sub_P_R_eq_one_sub_fiberFourierMass G1 V1'
        (instAddCommGroupG1DictatorMass (n1 := n1) (tailDims := tailDims))
        (instFintypeG1DictatorMass (n1 := n1) (tailDims := tailDims))
        (instDecidableEqG1DictatorMass (n1 := n1) (tailDims := tailDims))
        (instModuleG1DictatorMass (n1 := n1) (tailDims := tailDims))
        (instFintypeV1DictatorMass (n1 := n1))
        (instDecidableEqV1DictatorMass (n1 := n1))
        Bt Ry F hB)
  have hdisagree :
      cosetDisagreeProb (R := Ry) (F := F) g
        ≤
      1 - η := by
    have hbound :
        1 - dictatorMassAnnMass (n1 := n1) (tailDims := tailDims) F Ry
          ≤
        1 - η := by
      linarith
    exact le_trans hg_disagree (by simpa [hErr] using hbound)
  have hagree_eq :
      cosetAgreeProb (R := Ry) (F := F) g
        =
      1 - cosetDisagreeProb (R := Ry) (F := F) g :=
    @cosetAgreeProb_eq_one_sub_cosetDisagreeProb G1 V1'
      (instAddCommGroupG1DictatorMass (n1 := n1) (tailDims := tailDims))
      (instFintypeG1DictatorMass (n1 := n1) (tailDims := tailDims))
      (instDecidableEqV1DictatorMass (n1 := n1))
      Ry F g
  linarith

end TensorDictatorMass

end

end UniqueGames.ConstantRegime
