import Grassmann.Pseudorandom.NormalForm.AmbientBasis

/-!
# The third-row diagonal invariant

In the normal form of §5 of Khot–Minzer–Safra (ECCC TR18-006), the third row displays the mixed
variables as sums `p_m + q_m`. This file proves the coordinate form of that display: every vector
of the third row space has equal coordinates at the matched form-(18) variables `p_m` and `q_m`,
first in the double quotient by the four-wise and first-three intersections
(`rowTwo_firstThree_repr_mixed_eq`) and then, through the two quotients of §5.1, in the original
space (`rowTwo_ambient_repr_mixed_eq`).
-/

namespace Grassmann.Pseudorandom
namespace NormalForm

open scoped BigOperators

open Boolean

noncomputable section

universe u

/--
The diagonal invariant of the third row `M₃` in the double quotient: every vector of the third
row has equal coordinates, in the basis `firstThreeBasis`, at the matched `p_m` and `q_m`
variables. On the generators, a mixed generator has coordinate `1` at both matched variables,
and the `a`, `u` and `w` generators have coordinate `0` at both.
-/
theorem rowTwo_firstThree_repr_mixed_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    {x :
      ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A}
    (hx : x ∈ NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    (firstThreeBasis
        A hnormal hPairDis hUsup).repr x
        (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) =
      (firstThreeBasis
        A hnormal hPairDis hUsup).repr x
        (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) := by
  classical
  let b :=
    firstThreeBasis
      A hnormal hPairDis hUsup
  have hxspan :
      x ∈ Submodule.span F2
        (Set.range (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U)) := by
    rwa [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq
      A hUsup]
  change b.repr x (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) =
    b.repr x (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi)
  refine Submodule.span_induction ?base ?zero ?add ?smul hxspan
  · rintro y ⟨j, rfl⟩
    rcases j with a | j
    · change b.repr
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
            (Sum.inl a))
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) =
        b.repr
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
            (Sum.inl a))
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi)
      have hbA :
          NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
              (Sum.inl a) =
            b (Sum.inl a) := by
        dsimp [b]
        exact
          (firstThreeBasis_apply
            A hnormal hPairDis hUsup (Sum.inl a)).symm
      rw [hbA]
      change b.repr (b (Sum.inl a))
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) =
        b.repr (b (Sum.inl a))
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi)
      simp [NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable,
        NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable]
    · rcases j with mj | pw
      · rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mixed_eq_fullVariable_add]
        have hbP :
            NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mj) =
              b (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mj) := by
          dsimp [b]
          exact
            (firstThreeBasis_apply
              A hnormal hPairDis hUsup
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mj)).symm
        have hbQ :
            NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mj) =
              b (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mj) := by
          dsimp [b]
          exact
            (firstThreeBasis_apply
              A hnormal hPairDis hUsup
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mj)).symm
        rw [hbP, hbQ]
        change b.repr
              (b (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mj) +
                b (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mj))
              (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) =
            b.repr
              (b (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mj) +
                b (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mj))
              (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi)
        by_cases h : mj = mi
        · subst mj
          simp [map_add, NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable,
            NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable]
        · simp [h, map_add,
            NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable,
            NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable]
      · rcases pw with pl | pr
        · rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureLeft_eq_fullVariable]
          have hbPL :
              NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
                  (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl) =
                b (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl) := by
            dsimp [b]
            exact
              (firstThreeBasis_apply
                A hnormal hPairDis hUsup
                  (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl)).symm
          rw [hbPL]
          change b.repr (b (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl))
              (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) =
            b.repr (b (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl))
              (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi)
          simp [
            NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable,
            NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable,
            NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable]
        · rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureRight_eq_fullVariable]
          have hbPR :
              NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
                  (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr) =
                b (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr) := by
            dsimp [b]
            exact
              (firstThreeBasis_apply
                A hnormal hPairDis hUsup
                  (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr)).symm
          rw [hbPR]
          change b.repr (b (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr))
              (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) =
            b.repr (b (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr))
              (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi)
          simp [
            NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable,
            NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable,
            NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable]
  · simp
  · intro x y hx hy hxeq hyeq
    simp [map_add, hxeq, hyeq]
  · intro a x hx hxeq
    simp [map_smul, hxeq]

/--
The diagonal invariant of the third row `M₃` in the original space: every vector of the third
row space has equal coordinates, in the basis `ambientBasis`, at the matched `p_m` and `q_m`
variables. It follows from `rowTwo_firstThree_repr_mixed_eq`, since `ambientBasis` restricts to
`firstThreeBasis` on these coordinates.
-/
theorem rowTwo_ambient_repr_mixed_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    {x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2}
    (hx : x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace)
    (mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    (ambientBasis
        A hnormal hPairDis hUsup).repr x
        (Sum.inl
          (Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi))) =
      (ambientBasis
        A hnormal hPairDis hUsup).repr x
        (Sum.inl
          (Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi))) := by
  rw [ambientBasis_repr_inl,
    ambientBasis_repr_inl]
  rw [fourwiseBasis_repr_inl,
    fourwiseBasis_repr_inl]
  apply rowTwo_firstThree_repr_mixed_eq
    A hnormal hPairDis hUsup
  change
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
        ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ x) ∈
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
  exact Submodule.mem_map_of_mem
    (show
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ x ∈
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2 from
      Submodule.mem_map_of_mem hx)


end
end NormalForm
end Grassmann.Pseudorandom
