import PCP.MRAlmostLinear.Algorithms

/-!
# Uniformity of balanced curve points under a random anchor

This module proves the curve-uniformity fact used for Lemma 7.1 of Moshkovitz–Raz,
*Sub-constant error probabilistically checkable proof of almost-linear size*: a curve
interpolating `k` fixed points and one uniformly random anchor point, evaluated at a scalar
outside the first `k` interpolation nodes (`ppcptoForcedScalars`), is a uniform point of `F^m`
(`balancedCurve_randomAnchor_eventProb_eq`). This is the random-anchor uniformity of
Proposition 4.1 of the paper, in the indexing used by Lemma 7.1.

Lemma 7.1 itself is `PCP.MRAlmostLinear.lemma71_balancing_curves`, stated existentially: the
paper's running-time claim for the greedy choice of anchors is not part of the statement.
-/

namespace PCP.MRAlmostLinear
section
open DHK

noncomputable section

open scoped BigOperators
open Probability

/-- The anchor scalar `t_{k+1}` is not among the first `k` forced scalars. -/
theorem ppcptoForcedScalars_notMem_last
    {F : Type*} [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) :
    scalars (Fin.last k) ∉ ppcptoForcedScalars scalars := by
  classical
  intro hmem
  unfold ppcptoForcedScalars at hmem
  rcases Finset.mem_image.mp hmem with ⟨j, _hj, hj⟩
  have hidx : Fin.castSucc j = Fin.last k := hscalars hj
  have hval := congrArg Fin.val hidx
  simp at hval
  omega

/--
For one fixed tuple of `k` points and one scalar outside the first `k` interpolation nodes, a
uniformly random anchor point makes the interpolated curve point uniform on `F^m`: every event
`E` has the same probability for the curve point as for a uniform point.

This is Proposition 4.1 with the nodes indexed as in Lemma 7.1: the sampled scalar avoids only
the first `k` nodes, so it may equal the anchor's scalar `scalars (Fin.last k)`.
-/
theorem balancedCurve_randomAnchor_eventProb_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (i : Fin N)
    (sampleScalar : {t : F // t ∉ ppcptoForcedScalars scalars})
    (E : (Fin m → F) → Prop) [DecidablePred E] :
    eventProb (fun anchorPoint : Fin m → F =>
      E
        (ppcptoInterpolatingCurve
          (Finset.univ : Finset (Fin (k + 1))) scalars
          (fun node =>
            if hnode : (node : ℕ) < k then tuplePoint i ⟨node, hnode⟩ else anchorPoint)
          sampleScalar.1)) =
      eventProb E := by
  classical
  let fixedPoint : Fin (k + 1) → Fin m → F :=
    fun node =>
      if hnode : (node : ℕ) < k then
        tuplePoint i ⟨node, hnode⟩
      else
        fun _ => 0
  have hnodePoint :
      ∀ anchorPoint : Fin m → F,
        (fun node : Fin (k + 1) =>
          if node = Fin.last k then anchorPoint else fixedPoint node) =
          (fun node : Fin (k + 1) =>
            if hnode : (node : ℕ) < k then tuplePoint i ⟨node, hnode⟩ else anchorPoint) := by
    intro anchorPoint
    funext node s
    by_cases hlast : node = Fin.last k
    · subst node
      simp [fixedPoint]
    · have hlt : (node : ℕ) < k := by
        have hle : (node : ℕ) ≤ k := Nat.le_of_lt_succ node.isLt
        have hne : (node : ℕ) ≠ k := by
          intro hval
          apply hlast
          exact Fin.ext hval
        omega
      simp [fixedPoint, hlast, hlt]
  have hcoord :
      Set.InjOn scalars (Finset.univ : Finset (Fin (k + 1))) := by
    intro a _ha b _hb hab
    exact hscalars hab
  have ht :
      ∀ node : Fin (k + 1), node ∈ (Finset.univ : Finset (Fin (k + 1))) →
        node ≠ Fin.last k → sampleScalar.1 ≠ scalars node := by
    intro node _hnode hneLast hsample
    have hlt : (node : ℕ) < k := by
      have hle : (node : ℕ) ≤ k := Nat.le_of_lt_succ node.isLt
      have hne : (node : ℕ) ≠ k := by
        intro hval
        apply hneLast
        exact Fin.ext hval
      omega
    have hforced : scalars node ∈ ppcptoForcedScalars scalars := by
      unfold ppcptoForcedScalars
      refine Finset.mem_image.mpr ?_
      refine ⟨⟨node, hlt⟩, Finset.mem_univ _, ?_⟩
      exact congrArg scalars (Fin.ext rfl)
    exact sampleScalar.2 (by simpa [hsample] using hforced)
  have hindexed :=
    PpcptoRandomCurve.randomAnchorCurve_eventProb_eq_indexed
      (K := F) (σ := Fin m)
      (nodes := (Finset.univ : Finset (Fin (k + 1))))
      (coord := scalars) (anchor := Fin.last k)
      (Finset.mem_univ _) hcoord ht fixedPoint E
  have hrewrite :
      (fun anchorPoint : Fin m → F =>
        E
          (ppcptoInterpolatingCurve
            (Finset.univ : Finset (Fin (k + 1))) scalars
            (fun node : Fin (k + 1) =>
              if hnode : (node : ℕ) < k then tuplePoint i ⟨node, hnode⟩ else anchorPoint)
            sampleScalar.1)) =
        (fun anchorPoint : Fin m → F =>
          E
            (ppcptoInterpolatingCurve
              (Finset.univ : Finset (Fin (k + 1))) scalars
              (fun node : Fin (k + 1) =>
                if node = Fin.last k then anchorPoint else fixedPoint node)
              sampleScalar.1)) := by
    funext anchorPoint
    congr 1
    rw [hnodePoint anchorPoint]
  rw [hrewrite]
  exact hindexed

end

end
end PCP.MRAlmostLinear
