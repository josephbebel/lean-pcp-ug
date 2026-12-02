import Invariance.Mossel.CJ.OrderedHybrid

/-!
# Step data along the ordered hybrid chain

For the Lindeberg chain of hybrid laws in the proof of Theorem 4.1 of Mossel, *Gaussian bounds
for noise correlation of functions* (the invariance principle, called CJ in Lean names), this file
constructs a `CJHybridProductStepData` (for the smooth truncation `truncSmoothApprox`) and a
`CJHybridProductSmoothStepData` (for the transition-clamp product smoothing) for each
replacement step. The step replacing coordinate `active` is identified with a head-coordinate
replacement by permuting `active` to the head of the tensor prefix. The main results,
`exists_orderedHybridZetaStepData_chain` and `exists_orderedHybridTransitionClampStepData_chain`,
produce the whole chain of hybrid expectations, from the source product law to the target one,
together with the step data for every coordinate.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

theorem orderedHybridZetaExpectation_end
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (lam : ℝ) :
    orderedHybridZetaExpectation Q PR PS ER ES d lam ((n + 1) + 1) =
      (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam
            ((Q.lowDegreePart d).tensorPrefixEval PS ES x)) := by
  unfold orderedHybridZetaExpectation
  apply FiniteProbabilityMass.tensorPrefixMass_avg_congr_on_fin
  · intro i
    exact orderedHybridProb_eq_target_of_lt PR PS i.isLt
  · intro x
    refine congrArg (truncSmoothApprox lam) ?_
    exact (Q.lowDegreePart d).tensorPrefixEval_congr_basis_on_fin
      (orderedHybridProb PR PS ((n + 1) + 1)) PS
      (orderedHybridEnsemble PR PS ER ES ((n + 1) + 1)) ES
      (fun i a x => by
        have hi : (i : ℕ) < (n + 1) + 1 := i.isLt
        simp [orderedHybridEnsemble, orderedHybridProb, hi]
        exact FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x)
      x

theorem orderedHybridProductExpectation_end
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (lam : ℝ) :
    orderedHybridProductExpectation Q PR PS ER ES d lam ((n + 1) + 1) =
      (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncProdSmoothApprox transitionSmoothClamp lam
            ((Q.lowDegreePart d).tensorPrefixEval PS ES x)) := by
  unfold orderedHybridProductExpectation
  apply FiniteProbabilityMass.tensorPrefixMass_avg_congr_on_fin
  · intro i
    exact orderedHybridProb_eq_target_of_lt PR PS i.isLt
  · intro x
    have heval :
        (Q.lowDegreePart d).tensorPrefixEval
            (orderedHybridProb PR PS ((n + 1) + 1))
            (orderedHybridEnsemble PR PS ER ES ((n + 1) + 1)) x =
          (Q.lowDegreePart d).tensorPrefixEval PS ES x :=
      (Q.lowDegreePart d).tensorPrefixEval_congr_basis_on_fin
        (orderedHybridProb PR PS ((n + 1) + 1)) PS
        (orderedHybridEnsemble PR PS ER ES ((n + 1) + 1)) ES
        (fun i a x => by
          have hi : (i : ℕ) < (n + 1) + 1 := i.isLt
          simp [orderedHybridEnsemble, orderedHybridProb, hi]
          exact FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x)
        x
    rw [heval]

theorem orderedHybridZetaExpectation_source_eq_permutedHead
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (lam : ℝ)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) (hπ : π 0 = active) :
    orderedHybridZetaExpectation Q PR PS ER ES d lam (active : ℕ) =
      let probR := headConsProb (PR active)
        (orderedHybridStepTailProb PR PS active π)
      (FiniteProbabilityMass.tensorPrefixMass
        (FiniteProbabilityMass.tensorPrefixPermuteProb π probR) (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam
            ((Q.lowDegreePart d).tensorPrefixEval
              (FiniteProbabilityMass.tensorPrefixPermuteProb π probR)
              (orderedHybridStepPermutedSourceEnsemble PR PS ER ES active π hπ) x)) := by
  unfold orderedHybridZetaExpectation
  apply FiniteProbabilityMass.tensorPrefixMass_avg_congr_on_fin
  · intro i
    exact (tensorPrefixPermuteProb_headCons_orderedHybrid_source
      PR PS active π hπ i).symm
  · intro x
    refine congrArg (truncSmoothApprox lam) ?_
    exact (Q.lowDegreePart d).tensorPrefixEval_congr_basis_on_fin
      (orderedHybridStepSourceProb PR PS (active : ℕ))
      (FiniteProbabilityMass.tensorPrefixPermuteProb π
        (headConsProb (PR active) (orderedHybridStepTailProb PR PS active π)))
      (orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ))
      (orderedHybridStepPermutedSourceEnsemble PR PS ER ES active π hπ)
      (fun i a x =>
        orderedHybridStepSourceEnsemble_basis_eq_permutedSourceEnsemble
          PR PS ER ES active π hπ i a x)
      x

theorem orderedHybridZetaExpectation_target_eq_permutedHead
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (lam : ℝ)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) (hπ : π 0 = active) :
    orderedHybridZetaExpectation Q PR PS ER ES d lam ((active : ℕ) + 1) =
      let probS := headConsProb (PS active)
        (orderedHybridStepTailProb PR PS active π)
      (FiniteProbabilityMass.tensorPrefixMass
        (FiniteProbabilityMass.tensorPrefixPermuteProb π probS) (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam
            ((Q.lowDegreePart d).tensorPrefixEval
              (FiniteProbabilityMass.tensorPrefixPermuteProb π probS)
              (orderedHybridStepPermutedTargetEnsemble PR PS ER ES active π hπ) x)) := by
  unfold orderedHybridZetaExpectation
  apply FiniteProbabilityMass.tensorPrefixMass_avg_congr_on_fin
  · intro i
    exact (tensorPrefixPermuteProb_headCons_orderedHybrid_target
      PR PS active π hπ i).symm
  · intro x
    refine congrArg (truncSmoothApprox lam) ?_
    exact (Q.lowDegreePart d).tensorPrefixEval_congr_basis_on_fin
      (orderedHybridStepTargetProb PR PS (active : ℕ))
      (FiniteProbabilityMass.tensorPrefixPermuteProb π
        (headConsProb (PS active) (orderedHybridStepTailProb PR PS active π)))
      (orderedHybridStepTargetEnsemble PR PS ER ES (active : ℕ))
      (orderedHybridStepPermutedTargetEnsemble PR PS ER ES active π hπ)
      (fun i a x =>
        orderedHybridStepTargetEnsemble_basis_eq_permutedTargetEnsemble
          PR PS ER ES active π hπ i a x)
      x

/--
The `CJHybridProductStepData` for the step of the ordered hybrid chain that replaces coordinate
`active`, for the smooth truncation `truncSmoothApprox lam`, with the active coordinate moved to
the head by `orderedHybridActiveSwap`.
-/
def orderedHybridZetaStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (α lam : ℝ)
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i) (ER i).basis (ES i).basis)
    (active : Fin ((n + 1) + 1)) :
    CJHybridProductStepData (Ω := Ω) Q d α lam
      (orderedHybridZetaExpectation Q PR PS ER ES d lam (active : ℕ))
      (orderedHybridZetaExpectation Q PR PS ER ES d lam ((active : ℕ) + 1))
      active where
  π := orderedHybridActiveSwap active
  active_eq := orderedHybridActiveSwap_zero active
  PR := PR active
  PS := PS active
  Ptail := orderedHybridStepTailProb PR PS active (orderedHybridActiveSwap active)
  ER0 := ER active
  ES0 := ES active
  Etail := orderedHybridStepTailEnsemble PR PS ER ES active
    (orderedHybridActiveSwap active)
  EorigR := orderedHybridStepPermutedSourceEnsemble PR PS ER ES active
    (orderedHybridActiveSwap active) (orderedHybridActiveSwap_zero active)
  EorigS := orderedHybridStepPermutedTargetEnsemble PR PS ER ES active
    (orderedHybridActiveSwap active) (orderedHybridActiveSwap_zero active)
  moment_match := hmatch active
  basisR := orderedHybridStepPermutedSourceEnsemble_basis PR PS ER ES active
    (orderedHybridActiveSwap active) (orderedHybridActiveSwap_zero active)
  basisS := orderedHybridStepPermutedTargetEnsemble_basis PR PS ER ES active
    (orderedHybridActiveSwap active) (orderedHybridActiveSwap_zero active)
  atomR0 := hatomR active
  atomS0 := hatomS active
  atomTail := orderedHybridStepTailProb_nonzeroAtomMassAtLeast PR PS
    hatomR hatomS active (orderedHybridActiveSwap active)
  source_eq := by
    exact orderedHybridZetaExpectation_source_eq_permutedHead
      Q PR PS ER ES d lam active (orderedHybridActiveSwap active)
      (orderedHybridActiveSwap_zero active)
  target_eq := by
    exact orderedHybridZetaExpectation_target_eq_permutedHead
      Q PR PS ER ES d lam active (orderedHybridActiveSwap active)
      (orderedHybridActiveSwap_zero active)

theorem orderedHybridProductExpectation_source_eq_permutedHead
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (lam : ℝ)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) (hπ : π 0 = active) :
    orderedHybridProductExpectation Q PR PS ER ES d lam (active : ℕ) =
      let probR := headConsProb (PR active)
        (orderedHybridStepTailProb PR PS active π)
      (FiniteProbabilityMass.tensorPrefixMass
        (FiniteProbabilityMass.tensorPrefixPermuteProb π probR) (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth (transitionSmoothClamp lam)
            ((Q.lowDegreePart d).tensorPrefixEval
              (FiniteProbabilityMass.tensorPrefixPermuteProb π probR)
              (orderedHybridStepPermutedSourceEnsemble PR PS ER ES active π hπ) x)) := by
  unfold orderedHybridProductExpectation
  apply FiniteProbabilityMass.tensorPrefixMass_avg_congr_on_fin
  · intro i
    exact (tensorPrefixPermuteProb_headCons_orderedHybrid_source
      PR PS active π hπ i).symm
  · intro x
    have heval :
        (Q.lowDegreePart d).tensorPrefixEval
            (orderedHybridStepSourceProb PR PS (active : ℕ))
            (orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ)) x =
          (Q.lowDegreePart d).tensorPrefixEval
            (FiniteProbabilityMass.tensorPrefixPermuteProb π
              (headConsProb (PR active) (orderedHybridStepTailProb PR PS active π)))
            (orderedHybridStepPermutedSourceEnsemble PR PS ER ES active π hπ) x :=
      (Q.lowDegreePart d).tensorPrefixEval_congr_basis_on_fin
        (orderedHybridStepSourceProb PR PS (active : ℕ))
        (FiniteProbabilityMass.tensorPrefixPermuteProb π
          (headConsProb (PR active) (orderedHybridStepTailProb PR PS active π)))
        (orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ))
        (orderedHybridStepPermutedSourceEnsemble PR PS ER ES active π hπ)
        (fun i a x =>
          orderedHybridStepSourceEnsemble_basis_eq_permutedSourceEnsemble
            PR PS ER ES active π hπ i a x)
        x
    rw [heval]
    rfl

theorem orderedHybridProductExpectation_target_eq_permutedHead
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (lam : ℝ)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) (hπ : π 0 = active) :
    orderedHybridProductExpectation Q PR PS ER ES d lam ((active : ℕ) + 1) =
      let probS := headConsProb (PS active)
        (orderedHybridStepTailProb PR PS active π)
      (FiniteProbabilityMass.tensorPrefixMass
        (FiniteProbabilityMass.tensorPrefixPermuteProb π probS) (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth (transitionSmoothClamp lam)
            ((Q.lowDegreePart d).tensorPrefixEval
              (FiniteProbabilityMass.tensorPrefixPermuteProb π probS)
              (orderedHybridStepPermutedTargetEnsemble PR PS ER ES active π hπ) x)) := by
  unfold orderedHybridProductExpectation
  apply FiniteProbabilityMass.tensorPrefixMass_avg_congr_on_fin
  · intro i
    exact (tensorPrefixPermuteProb_headCons_orderedHybrid_target
      PR PS active π hπ i).symm
  · intro x
    have heval :
        (Q.lowDegreePart d).tensorPrefixEval
            (orderedHybridStepTargetProb PR PS (active : ℕ))
            (orderedHybridStepTargetEnsemble PR PS ER ES (active : ℕ)) x =
          (Q.lowDegreePart d).tensorPrefixEval
            (FiniteProbabilityMass.tensorPrefixPermuteProb π
              (headConsProb (PS active) (orderedHybridStepTailProb PR PS active π)))
            (orderedHybridStepPermutedTargetEnsemble PR PS ER ES active π hπ) x :=
      (Q.lowDegreePart d).tensorPrefixEval_congr_basis_on_fin
        (orderedHybridStepTargetProb PR PS (active : ℕ))
        (FiniteProbabilityMass.tensorPrefixPermuteProb π
          (headConsProb (PS active) (orderedHybridStepTailProb PR PS active π)))
        (orderedHybridStepTargetEnsemble PR PS ER ES (active : ℕ))
        (orderedHybridStepPermutedTargetEnsemble PR PS ER ES active π hπ)
        (fun i a x =>
          orderedHybridStepTargetEnsemble_basis_eq_permutedTargetEnsemble
            PR PS ER ES active π hπ i a x)
        x
    rw [heval]
    rfl

/--
The `CJHybridProductSmoothStepData` for the step of the ordered hybrid chain that replaces
coordinate `active`, for the coordinatewise product smoothing with `transitionSmoothClamp lam`.
-/
def orderedHybridTransitionClampStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (α lam : ℝ)
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i) (ER i).basis (ES i).basis)
    (active : Fin ((n + 1) + 1)) :
    CJHybridProductSmoothStepData (Ω := Ω) Q d α (transitionSmoothClamp lam)
      (orderedHybridProductExpectation Q PR PS ER ES d lam (active : ℕ))
      (orderedHybridProductExpectation Q PR PS ER ES d lam ((active : ℕ) + 1))
      active where
  π := orderedHybridActiveSwap active
  active_eq := orderedHybridActiveSwap_zero active
  PR := PR active
  PS := PS active
  Ptail := orderedHybridStepTailProb PR PS active (orderedHybridActiveSwap active)
  ER0 := ER active
  ES0 := ES active
  Etail := orderedHybridStepTailEnsemble PR PS ER ES active
    (orderedHybridActiveSwap active)
  EorigR := orderedHybridStepPermutedSourceEnsemble PR PS ER ES active
    (orderedHybridActiveSwap active) (orderedHybridActiveSwap_zero active)
  EorigS := orderedHybridStepPermutedTargetEnsemble PR PS ER ES active
    (orderedHybridActiveSwap active) (orderedHybridActiveSwap_zero active)
  moment_match := hmatch active
  basisR := orderedHybridStepPermutedSourceEnsemble_basis PR PS ER ES active
    (orderedHybridActiveSwap active) (orderedHybridActiveSwap_zero active)
  basisS := orderedHybridStepPermutedTargetEnsemble_basis PR PS ER ES active
    (orderedHybridActiveSwap active) (orderedHybridActiveSwap_zero active)
  atomR0 := hatomR active
  atomS0 := hatomS active
  atomTail := orderedHybridStepTailProb_nonzeroAtomMassAtLeast PR PS
    hatomR hatomS active (orderedHybridActiveSwap active)
  source_eq := by
    exact orderedHybridProductExpectation_source_eq_permutedHead
      Q PR PS ER ES d lam active (orderedHybridActiveSwap active)
      (orderedHybridActiveSwap_zero active)
  target_eq := by
    exact orderedHybridProductExpectation_target_eq_permutedHead
      Q PR PS ER ES d lam active (orderedHybridActiveSwap active)
      (orderedHybridActiveSwap_zero active)

/--
If every coordinate law has all nonzero atoms of mass at least `α` and the source and target
ensembles match moments up to degree two, then there is a chain of values `E 0, …, E (n + 2)`
with `E 0` the expectation of `truncSmoothApprox lam` of the degree-`≤ d` part of `Q` under the
source product law, `E (n + 2)` the same under the target law, and a `CJHybridProductStepData`
for each step from `E i` to `E (i + 1)`.
-/
theorem exists_orderedHybridZetaStepData_chain
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (α lam : ℝ)
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i) (ER i).basis (ES i).basis) :
    ∃ E : ℕ → ℝ,
      E 0 =
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncSmoothApprox lam (Q.lowDegreeTensorPrefixEval PR ER d x)) ∧
      E ((n + 1) + 1) =
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncSmoothApprox lam (Q.lowDegreeTensorPrefixEval PS ES d x)) ∧
      ∀ i : Fin ((n + 1) + 1),
        Nonempty (CJHybridProductStepData (Ω := Ω) Q d α lam
          (E (i : ℕ)) (E ((i : ℕ) + 1)) i) := by
  let E : ℕ → ℝ := orderedHybridZetaExpectation Q PR PS ER ES d lam
  refine ⟨E, ?_, ?_, ?_⟩
  · dsimp [E]
    simp [VectorMultilinearCoefficientModel.lowDegreeTensorPrefixEval]
  · dsimp [E]
    rw [orderedHybridZetaExpectation_end]
    rfl
  · intro i
    exact ⟨orderedHybridZetaStepData Q PR PS ER ES d α lam
      hatomR hatomS hmatch i⟩

/--
The analogue of `exists_orderedHybridZetaStepData_chain` for the coordinatewise product smoothing
`truncProdSmoothApprox transitionSmoothClamp lam`: a chain of hybrid expectations from the source
to the target product law, with a `CJHybridProductSmoothStepData` for each step.
-/
theorem exists_orderedHybridTransitionClampStepData_chain
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (α lam : ℝ)
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i) (ER i).basis (ES i).basis) :
    ∃ E : ℕ → ℝ,
      E 0 =
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProdSmoothApprox transitionSmoothClamp lam
              (Q.lowDegreeTensorPrefixEval PR ER d x)) ∧
      E ((n + 1) + 1) =
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProdSmoothApprox transitionSmoothClamp lam
              (Q.lowDegreeTensorPrefixEval PS ES d x)) ∧
      ∀ i : Fin ((n + 1) + 1),
        Nonempty (CJHybridProductSmoothStepData (Ω := Ω) Q d α
          (transitionSmoothClamp lam) (E (i : ℕ)) (E ((i : ℕ) + 1)) i) := by
  let E : ℕ → ℝ := orderedHybridProductExpectation Q PR PS ER ES d lam
  refine ⟨E, ?_, ?_, ?_⟩
  · dsimp [E]
    simp [VectorMultilinearCoefficientModel.lowDegreeTensorPrefixEval]
  · dsimp [E]
    rw [orderedHybridProductExpectation_end]
    rfl
  · intro i
    exact ⟨orderedHybridTransitionClampStepData Q PR PS ER ES d α lam
      hatomR hatomS hmatch i⟩

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
