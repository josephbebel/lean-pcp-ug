import Grassmann.HGraph.BasisInvariant
import Probability.Average.Fubini

/-!
# Averaging pairs with a shared prefix

This file gives the exact finite Fubini reindexing from two assignments with a
common prefix and zero first kernel to a common prefix, two independent tails,
and the second kernel.
-/

noncomputable section

namespace Grassmann.Pseudorandom

/-- A pair of assignments with a common prefix and zero first kernel is
equivalent to a common prefix, two independent tails, and the second kernel. -/
noncomputable def sharedPrefixPairEquiv
    {S P T K : Type*} [Zero K]
    (e : S ≃ (P × T) × K) :
    ((P × T) × T) × K ≃
      { pair : S × S //
        (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 } := by
  let forward : ((P × T) × T) × K →
      { pair : S × S //
        (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 } :=
    fun x =>
      ⟨(e.symm (x.1.1, 0), e.symm ((x.1.1.1, x.1.2), x.2)), by simp⟩
  let backward :
      { pair : S × S //
        (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 } →
      ((P × T) × T) × K :=
    fun pair => (((e pair.1.1).1, (e pair.1.2).1.2), (e pair.1.2).2)
  exact
    { toFun := forward
      invFun := backward
      left_inv := by
        intro x
        simp [forward, backward]
      right_inv := by
        intro pair
        apply Subtype.ext
        rcases pair.2 with ⟨hzero, hpref⟩
        change (forward (backward pair)).1 = pair.1
        dsimp only [forward, backward]
        apply Prod.ext
        · apply e.injective
          rw [e.apply_symm_apply]
          apply Prod.ext
          · rfl
          · exact hzero.symm
        · apply e.injective
          rw [e.apply_symm_apply]
          apply Prod.ext
          · apply Prod.ext
            · exact hpref
            · rfl
          · rfl }

@[simp] theorem sharedPrefixPairEquiv_apply
    {S P T K : Type*} [Zero K] (e : S ≃ (P × T) × K)
    (x : ((P × T) × T) × K) :
    (sharedPrefixPairEquiv e x).1 =
      (e.symm (x.1.1, 0), e.symm ((x.1.1.1, x.1.2), x.2)) := by
  rfl

/-- Uniform averaging on a common-prefix pair is the iterated average over
the common prefix, the two independent tails, and the second kernel. -/
theorem avg_sharedPrefixPair_eq_independentTails
    {S P T K : Type*} [Fintype S] [Fintype P] [Fintype T] [Fintype K]
    [DecidableEq P] [DecidableEq K]
    [Nonempty P] [Nonempty T] [Nonempty K] [Zero K]
    (e : S ≃ (P × T) × K) (G : S → S → ℝ) :
    Probability.avg (fun pair : { pair : S × S //
        (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 } =>
      G pair.1.1 pair.1.2) =
      Probability.avg (fun pref : P =>
        Probability.avg (fun firstTail : T =>
          Probability.avg (fun thirdTail : T =>
            Probability.avg (fun kernel : K =>
              G (e.symm ((pref, firstTail), 0))
                (e.symm ((pref, thirdTail), kernel)))))) := by
  let pairEquiv := sharedPrefixPairEquiv e
  calc
    _ = Probability.avg (fun x : ((P × T) × T) × K =>
        G (pairEquiv x).1.1 (pairEquiv x).1.2) := by
          exact (avg_comp_equiv pairEquiv _).symm
    _ = Probability.avg (fun x : ((P × T) × T) × K =>
        G (e.symm (x.1.1, 0))
          (e.symm ((x.1.1.1, x.1.2), x.2))) := by
          apply Probability.avg_eq_of_const
          intro x
          simp [pairEquiv]
    _ = Probability.avg (fun first : (P × T) × T =>
          Probability.avg (fun kernel : K =>
            G (e.symm (first.1, 0))
              (e.symm ((first.1.1, first.2), kernel)))) := by
          exact Probability.avg_prod_eq_avg_avg
            (f := fun (first : (P × T) × T) (kernel : K) =>
              G (e.symm (first.1, 0))
                (e.symm ((first.1.1, first.2), kernel)))
    _ = Probability.avg (fun first : P × T =>
          Probability.avg (fun thirdTail : T =>
            Probability.avg (fun kernel : K =>
              G (e.symm (first, 0))
                (e.symm ((first.1, thirdTail), kernel))))) := by
          exact Probability.avg_prod_eq_avg_avg
            (f := fun (first : P × T) (thirdTail : T) =>
              Probability.avg (fun kernel : K =>
                G (e.symm (first, 0))
                  (e.symm ((first.1, thirdTail), kernel))))
    _ = _ := by
          exact Probability.avg_prod_eq_avg_avg
            (f := fun (pref : P) (firstTail : T) =>
              Probability.avg (fun thirdTail : T =>
                Probability.avg (fun kernel : K =>
                  G (e.symm ((pref, firstTail), 0))
                    (e.symm ((pref, thirdTail), kernel)))))

end Grassmann.Pseudorandom
