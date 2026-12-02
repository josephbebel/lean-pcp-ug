import PCP.MRTwoQuery.RMRRTreeReader
import PCP.MRTwoQuery.Section10.RMPathInterpolation

/-!
# Path interpolation when the target domain is a Reed-Muller code

In Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error", the §9.3 composed Reed-Muller
right reader (RM-RR) has `outer.params.depth = 2` (`Lemma93FinalRMRRConstructionOutput.depth_eq`),
and its target domain is a Reed-Muller code
(`outer.targetDomain = reedMullerFunctionDomain F w d d'`, the field
`Lemma95R2RMHadCodeDomainRealization.outerTargetDomain_eq_rmCode`).

The Def 7.5(5) per-leaf path-interpolation property `RMRRTreeReaderPathInterpolation` (in the
paper's Prop 18.4, "such exists since `depth_out ≤ d₁'`") then follows from the Reed-Muller
interpolation of `PCP.MRTwoQuery.Section10.RMPathInterpolation`: along each leaf path the two
ancestor points are distinct (they differ in some coordinate of `F^w`), so the affine codeword
`rmAffineInterp` (total degree `≤ 1 ≤ d'`) takes the two prescribed `na` values.
Transporting that codeword across the equality of domains gives the required
`outer.targetDomain.Decoded` interpolant.

The theorem `RMRRTreeReaderPathInterpolation_of_rmCode_depth2` has two hypotheses besides the
depth:
* `heq`, the identification of the outer target domain with the Reed-Muller code;
* `hdistinct`, the §10 geometric fact that along each leaf path the depth-0 and depth-1
  ancestor points, transported to `F^w`, differ in some coordinate.
-/

namespace PCP.MRTwoQuery
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/--
**Path interpolation for a Reed-Muller target domain at depth 2.**

Let `outer` be an RM-RR construction algorithm with `params.depth = 2` whose target domain
equals the Reed-Muller code `reedMullerFunctionDomain F w d d'`, with `1 ≤ d'`.  If the two
ancestor points along each leaf path differ in some coordinate after transport to `F^w`, then
the Def 7.5(5) property `RMRRTreeReaderPathInterpolation` holds.

This is the hypothesis `hInterp` of the Prop 18.4 reconstruction ("exists since
`depth_out ≤ d₁'`"): the interpolant is the affine Reed-Muller codeword through the two
distinct points, of total degree `≤ 1 ≤ d'`.
-/
theorem RMRRTreeReaderPathInterpolation_of_rmCode_depth2
    (outer : RMRRConstructionAlgorithm) (data : RMRRTreeReaderData outer)
    {w d d' : ℕ} {hdd' : d ≤ d'} (h1d' : 1 ≤ d')
    (hdepth : outer.params.depth = 2)
    (heq : outer.targetDomain = reedMullerFunctionDomain F w d d' hdd')
    (hdistinct :
      ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
        (a : (outer.instanceOf tuple).evalGraph.graph.A)
        (ξ : (outer.instanceOf tuple).evalGraph.graph.Omega),
        ∃ i : Fin w,
          (FunctionDomain.pointEquivOfEq heq
            (data.pointSpec tuple a (data.omegaToLeaf tuple a (data.readerOmega tuple ξ))
              ⟨0, by rw [hdepth]; exact Nat.zero_lt_two⟩)) i ≠
          (FunctionDomain.pointEquivOfEq heq
            (data.pointSpec tuple a (data.omegaToLeaf tuple a (data.readerOmega tuple ξ))
              ⟨1, by rw [hdepth]; exact Nat.one_lt_two⟩)) i) :
    RMRRTreeReaderPathInterpolation outer data := by
  classical
  intro tuple a na ξ
  -- abbreviations for the leaf and the two depth indices
  set leaf := data.omegaToLeaf tuple a (data.readerOmega tuple ξ) with hleaf
  set h0 : Fin outer.params.depth := ⟨0, by rw [hdepth]; exact Nat.zero_lt_two⟩ with hh0
  set h1 : Fin outer.params.depth := ⟨1, by rw [hdepth]; exact Nat.one_lt_two⟩ with hh1
  -- the two ancestor points transported into `F^w`
  set p := FunctionDomain.pointEquivOfEq heq (data.pointSpec tuple a leaf h0) with hp
  set q := FunctionDomain.pointEquivOfEq heq (data.pointSpec tuple a leaf h1) with hq
  -- the two prescribed node values transported into `F`
  set vp := FunctionDomain.valueEquivOfEq heq
    (na ((data.treeShape tuple a).nodeAt leaf
      ⟨0, by rw [data.treeShape_depth_eq tuple a, hdepth]; exact Nat.lt_succ_of_lt Nat.zero_lt_two⟩))
    with hvp
  set vq := FunctionDomain.valueEquivOfEq heq
    (na ((data.treeShape tuple a).nodeAt leaf
      ⟨1, by rw [data.treeShape_depth_eq tuple a, hdepth]; exact Nat.lt_succ_of_lt Nat.one_lt_two⟩))
    with hvq
  obtain ⟨i, hi⟩ := hdistinct tuple a ξ
  -- the affine interpolant as a Reed-Muller decoded message, transported back
  refine ⟨FunctionDomain.decodedEquivOfEq heq.symm (rmAffineDecoded hdd' h1d' p q i vp vq), ?_⟩
  intro h
  -- evaluate the transported decoded message at the original pointSpec
  rw [FunctionDomain.decodedEquivOfEq_apply heq.symm]
  rw [FunctionDomain.pointEquivOfEq_symm_symm]
  rw [FunctionDomain.valueEquivOfEq_symm]
  -- case-split on `h = 0` or `h = 1` (depth = 2)
  have hcases : (h : Fin outer.params.depth) = h0 ∨ (h : Fin outer.params.depth) = h1 := by
    have hlt : (h : ℕ) < 2 := by rw [← hdepth]; exact h.2
    interval_cases hval : (h : ℕ)
    · left; apply Fin.ext; simp [hh0, hval]
    · right; apply Fin.ext; simp [hh1, hval]
  rcases hcases with hc | hc
  · -- depth 0: evaluate at `p`, value `vp`
    rw [hc]
    show (FunctionDomain.valueEquivOfEq heq).symm
        ((rmAffineDecoded hdd' h1d' p q i vp vq).1
          (FunctionDomain.pointEquivOfEq heq (data.pointSpec tuple a leaf h0))) = _
    rw [← hp, rmAffineDecoded_eval_p hdd' h1d' p q i vp vq, hvp, Equiv.symm_apply_apply]
  · -- depth 1: evaluate at `q`, value `vq`
    rw [hc]
    show (FunctionDomain.valueEquivOfEq heq).symm
        ((rmAffineDecoded hdd' h1d' p q i vp vq).1
          (FunctionDomain.pointEquivOfEq heq (data.pointSpec tuple a leaf h1))) = _
    rw [← hq, rmAffineDecoded_eval_q hdd' h1d' p q i vp vq hi, hvq, Equiv.symm_apply_apply]

end

end
end PCP.MRTwoQuery
