import Grassmann.Pseudorandom.Basis26.FourthRow.A2Decomposition
import Grassmann.Pseudorandom.FinePartition.A2FamilySupport

/-!
# Support of the `σ(y_{Φ₁,Φ₅})` tail of equations (19)/(20)

In Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect expansion" (ECCC
TR18-006), equations (19)/(20) keep a `σ(y_{Φ₁,Φ₅})` tail on the family
`A₄ = {a_i + σ(y_{Φ₁,Φ₅}) : i ∈ Σ₄}`, and Step 1 of §5.5 does not absorb it into the `a`
pivots. `Basis26.FourthRow.a2SigmaYTail` is that tail in the displayed coordinates of Lemma A.2
(the seven-block decomposition of Appendix A, whose blocks are `A₁, …, A₇`).

This file determines which coordinates the tail can occupy:

* it is a pure `y` vector, so by `a2DisplayedCoordinateEquiv_pureY_support` (the Lemma A.2
  coordinate change maps each family to itself) it has no `a` coordinate, no `z` coordinate and
  no `z_{Ψ₇}` coordinate;
* the paper's index restriction to `Φ₁ ∪ Φ₅`, recorded as the `SevenBlockData` field
  `sigma4_mem`, also removes its `Y2` and `Y6` coordinates (the live copies `y_{Φ₂}` and
  `y_{Φ₆}`).

Consequently the tail vanishes on each of the six head pivots `A1, A2, A3, A4, Z5, Y6` (the
pivots `Basis26.FourthRow.headCleanPivot` of the first six Lemma A.2 blocks `A₁, …, A₆`, namely
`a_{Σ₁}, a_{Σ₂}, a_{Σ₃}, a_{Σ₄}, z_{Ψ₅}, y_{Φ₆}`), so the head part of the fourth-row display of
equation (29) is an identity matrix.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

section

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  (hnormal :
    ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (hUsup :
    NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
  (S : FinePartition.SevenBlockData A hPairDis)

/-- The `y₁` slot of the Lemma A.2 displayed index is the live copy `Y1 = y_{Φ₁}`. -/
theorem FinePartition.SevenBlockData.threeWayIndexEquiv_y1 (k : Fin S.n1) :
    S.threeWayIndexEquiv (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl k))))) =
      Sum.inl (cleanKAYZ_Y1Index k) := rfl

/-- The `y₂` slot of the Lemma A.2 displayed index is the live copy `Y2 = y_{Φ₂}`. -/
theorem FinePartition.SevenBlockData.threeWayIndexEquiv_y2 (k : Fin S.n2) :
    S.threeWayIndexEquiv (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr k))))) =
      Sum.inl (cleanKAYZ_Y2Index k) := rfl

/-- The `y₅` slot of the Lemma A.2 displayed index is the live copy `Y5 = y_{Φ₅}`. -/
theorem FinePartition.SevenBlockData.threeWayIndexEquiv_y5 (k : Fin S.n5) :
    S.threeWayIndexEquiv (Sum.inl (Sum.inr (Sum.inl (Sum.inr k)))) =
      Sum.inl (cleanKAYZ_Y5Index k) := rfl

/-- The `y₆` slot of the Lemma A.2 displayed index is the live copy `Y6 = y_{Φ₆}`. -/
theorem FinePartition.SevenBlockData.threeWayIndexEquiv_y6 (k : Fin S.n6) :
    S.threeWayIndexEquiv (Sum.inl (Sum.inr (Sum.inr k))) =
      Sum.inl (cleanKAYZ_Y6Index k) := rfl

/-- A pure `y` input has zero Lemma A.2 displayed coordinate at every index outside
the `y` family. -/
theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_pureY_apply_eq_zero
    (y : NormalForm.BlockCount.YIndex A →₀ F2)
    (c : CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7)
    (h : ∀ k, S.threeWayIndexEquiv (Sum.inl (Sum.inr k)) ≠ c) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup ((0, y), 0) c = 0 := by
  classical
  by_contra hne
  have hc :
      c ∈ ↑(S.a2DisplayedCoordinateEquiv A hnormal hUsup ((0, y), 0)).support := by
    simpa [Finsupp.mem_support_iff] using hne
  obtain ⟨k, hk⟩ :=
    S.a2DisplayedCoordinateEquiv_pureY_support A hnormal hUsup y hc
  exact h k hk

/-- A member of the paper's `Span(y_{Φ₁}, y_{Φ₅})` has no `Y2` coordinate in
the Lemma A.2 `y` basis. -/
theorem FinePartition.SevenBlockData.yCoordinateBasis_repr_apply_y2_eq_zero
    (y : NormalForm.BlockCount.YIndex A →₀ F2)
    (hy : y ∈ Submodule.span F2 (Set.range (Sum.elim S.y1 S.y5)))
    (k : Fin S.n2) :
    (S.yCoordinateBasis A hnormal hUsup).repr y
        (Sum.inl (Sum.inl (Sum.inr k))) = 0 := by
  classical
  have hker :
      Submodule.span F2 (Set.range (Sum.elim S.y1 S.y5)) ≤
        LinearMap.ker
          ((Finsupp.lapply (M := F2) (R := F2)
              (Sum.inl (Sum.inl (Sum.inr k)))).comp
            (S.yCoordinateBasis A hnormal hUsup).repr.toLinearMap) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    rcases t with t | t
    · have hrepr :
          (S.yCoordinateBasis A hnormal hUsup).repr (S.y1 t) =
            Finsupp.single (Sum.inl (Sum.inl (Sum.inl t))) 1 := by
        simpa [AppendixA2.yFamily] using
          S.yCoordinateBasis_repr_family A hnormal hUsup
            (Sum.inl (Sum.inl (Sum.inl t)))
      simp [LinearMap.mem_ker, hrepr, Finsupp.single_apply, Finsupp.lapply_apply]
    · have hrepr :
          (S.yCoordinateBasis A hnormal hUsup).repr (S.y5 t) =
            Finsupp.single (Sum.inl (Sum.inr t)) 1 := by
        simpa [AppendixA2.yFamily] using
          S.yCoordinateBasis_repr_family A hnormal hUsup (Sum.inl (Sum.inr t))
      simp [LinearMap.mem_ker, hrepr, Finsupp.single_apply, Finsupp.lapply_apply]
  simpa [Finsupp.lapply_apply] using hker hy

/-- A member of the paper's `Span(y_{Φ₁}, y_{Φ₅})` has no `Y6` coordinate in
the Lemma A.2 `y` basis. -/
theorem FinePartition.SevenBlockData.yCoordinateBasis_repr_apply_y6_eq_zero
    (y : NormalForm.BlockCount.YIndex A →₀ F2)
    (hy : y ∈ Submodule.span F2 (Set.range (Sum.elim S.y1 S.y5)))
    (k : Fin S.n6) :
    (S.yCoordinateBasis A hnormal hUsup).repr y (Sum.inr k) = 0 := by
  classical
  have hker :
      Submodule.span F2 (Set.range (Sum.elim S.y1 S.y5)) ≤
        LinearMap.ker
          ((Finsupp.lapply (M := F2) (R := F2) (Sum.inr k)).comp
            (S.yCoordinateBasis A hnormal hUsup).repr.toLinearMap) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    rcases t with t | t
    · have hrepr :
          (S.yCoordinateBasis A hnormal hUsup).repr (S.y1 t) =
            Finsupp.single (Sum.inl (Sum.inl (Sum.inl t))) 1 := by
        simpa [AppendixA2.yFamily] using
          S.yCoordinateBasis_repr_family A hnormal hUsup
            (Sum.inl (Sum.inl (Sum.inl t)))
      simp [LinearMap.mem_ker, hrepr, Finsupp.single_apply, Finsupp.lapply_apply]
    · have hrepr :
          (S.yCoordinateBasis A hnormal hUsup).repr (S.y5 t) =
            Finsupp.single (Sum.inl (Sum.inr t)) 1 := by
        simpa [AppendixA2.yFamily] using
          S.yCoordinateBasis_repr_family A hnormal hUsup (Sum.inl (Sum.inr t))
      simp [LinearMap.mem_ker, hrepr, Finsupp.single_apply, Finsupp.lapply_apply]
  simpa [Finsupp.lapply_apply] using hker hy

/-- The `σ(y_{Φ₁,Φ₅})` tail is a pure `y` vector, so it has no `z_{Ψ₇}`
coordinate. -/
theorem Basis26.FourthRow.a2SigmaYTail_apply_seventh
    (j : S.a2Index) (k : Fin S.n7) :
    Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j (Sum.inr k) = 0 := by
  rcases j with (((j | j) | j) | j) | ((j | j) | j)
  case inl.inr =>
    rw [Basis26.FourthRow.a2SigmaYTail]
    refine S.a2DisplayedCoordinateEquiv_pureY_apply_eq_zero A hnormal hUsup
      (S.sigma4 j) (Sum.inr k) ?_
    rintro (((m | m) | m) | m) <;> simp [S.threeWayIndexEquiv_y1,
      S.threeWayIndexEquiv_y2, S.threeWayIndexEquiv_y5, S.threeWayIndexEquiv_y6]
  all_goals simp [Basis26.FourthRow.a2SigmaYTail]

/-- The tail vanishes on the `A1` pivots, because it is a pure `y` vector and the Lemma A.2
coordinate change maps the `y` family to itself. The next three lemmas do the same for `A2`,
`A3` and `A4`. -/
theorem Basis26.FourthRow.a2SigmaYTail_apply_cleanA1
    (j : S.a2Index) (k : Fin S.n1) :
    Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j
        (Sum.inl (cleanKAYZ_A1Index k)) = 0 := by
  rcases j with (((j | j) | j) | j) | ((j | j) | j)
  case inl.inr =>
    rw [Basis26.FourthRow.a2SigmaYTail]
    refine S.a2DisplayedCoordinateEquiv_pureY_apply_eq_zero A hnormal hUsup
      (S.sigma4 j) _ ?_
    rintro (((m | m) | m) | m) <;>
      simp [S.threeWayIndexEquiv_y1, S.threeWayIndexEquiv_y2,
        S.threeWayIndexEquiv_y5, S.threeWayIndexEquiv_y6,
        cleanKAYZ_A1Index, cleanKAYZ_Y1Index, cleanKAYZ_Y2Index,
        cleanKAYZ_Y5Index, cleanKAYZ_Y6Index]
  all_goals simp [Basis26.FourthRow.a2SigmaYTail]

theorem Basis26.FourthRow.a2SigmaYTail_apply_cleanA2
    (j : S.a2Index) (k : Fin S.n2) :
    Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j
        (Sum.inl (cleanKAYZ_A2Index k)) = 0 := by
  rcases j with (((j | j) | j) | j) | ((j | j) | j)
  case inl.inr =>
    rw [Basis26.FourthRow.a2SigmaYTail]
    refine S.a2DisplayedCoordinateEquiv_pureY_apply_eq_zero A hnormal hUsup
      (S.sigma4 j) _ ?_
    rintro (((m | m) | m) | m) <;>
      simp [S.threeWayIndexEquiv_y1, S.threeWayIndexEquiv_y2,
        S.threeWayIndexEquiv_y5, S.threeWayIndexEquiv_y6,
        cleanKAYZ_A2Index, cleanKAYZ_Y1Index, cleanKAYZ_Y2Index,
        cleanKAYZ_Y5Index, cleanKAYZ_Y6Index]
  all_goals simp [Basis26.FourthRow.a2SigmaYTail]

theorem Basis26.FourthRow.a2SigmaYTail_apply_cleanA3
    (j : S.a2Index) (k : Fin S.n3) :
    Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j
        (Sum.inl (cleanKAYZ_A3Index k)) = 0 := by
  rcases j with (((j | j) | j) | j) | ((j | j) | j)
  case inl.inr =>
    rw [Basis26.FourthRow.a2SigmaYTail]
    refine S.a2DisplayedCoordinateEquiv_pureY_apply_eq_zero A hnormal hUsup
      (S.sigma4 j) _ ?_
    rintro (((m | m) | m) | m) <;>
      simp [S.threeWayIndexEquiv_y1, S.threeWayIndexEquiv_y2,
        S.threeWayIndexEquiv_y5, S.threeWayIndexEquiv_y6,
        cleanKAYZ_A3Index, cleanKAYZ_Y1Index, cleanKAYZ_Y2Index,
        cleanKAYZ_Y5Index, cleanKAYZ_Y6Index]
  all_goals simp [Basis26.FourthRow.a2SigmaYTail]

theorem Basis26.FourthRow.a2SigmaYTail_apply_cleanA4
    (j : S.a2Index) (k : Fin S.n4) :
    Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j
        (Sum.inl (cleanKAYZ_A4Index k)) = 0 := by
  rcases j with (((j | j) | j) | j) | ((j | j) | j)
  case inl.inr =>
    rw [Basis26.FourthRow.a2SigmaYTail]
    refine S.a2DisplayedCoordinateEquiv_pureY_apply_eq_zero A hnormal hUsup
      (S.sigma4 j) _ ?_
    rintro (((m | m) | m) | m) <;>
      simp [S.threeWayIndexEquiv_y1, S.threeWayIndexEquiv_y2,
        S.threeWayIndexEquiv_y5, S.threeWayIndexEquiv_y6,
        cleanKAYZ_A4Index, cleanKAYZ_Y1Index, cleanKAYZ_Y2Index,
        cleanKAYZ_Y5Index, cleanKAYZ_Y6Index]
  all_goals simp [Basis26.FourthRow.a2SigmaYTail]

/-- The tail vanishes on the `Z5` pivot, because it is a pure `y` vector. This is why the head
display of equation (29) uses `Z5`, not `Y5`, as the pivot of the fifth block: the paper's
`σ(y_{Φ₅})` tail does reach `Y5`. -/
theorem Basis26.FourthRow.a2SigmaYTail_apply_cleanZ5
    (j : S.a2Index) (k : Fin S.n5) :
    Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j
        (Sum.inl (cleanKAYZ_Z5Index k)) = 0 := by
  rcases j with (((j | j) | j) | j) | ((j | j) | j)
  case inl.inr =>
    rw [Basis26.FourthRow.a2SigmaYTail]
    refine S.a2DisplayedCoordinateEquiv_pureY_apply_eq_zero A hnormal hUsup
      (S.sigma4 j) _ ?_
    rintro (((m | m) | m) | m) <;>
      simp [S.threeWayIndexEquiv_y1, S.threeWayIndexEquiv_y2,
        S.threeWayIndexEquiv_y5, S.threeWayIndexEquiv_y6,
        cleanKAYZ_Z5Index, cleanKAYZ_Y1Index, cleanKAYZ_Y2Index,
        cleanKAYZ_Y5Index, cleanKAYZ_Y6Index]
  all_goals simp [Basis26.FourthRow.a2SigmaYTail]

/-- The tail vanishes on the `Y6` pivot. Being a pure `y` vector is not enough here; the index
restriction does it: the `SevenBlockData` field `sigma4_mem` says `sigma4 j ∈ Span(y₁, y₅)`, so
the tail has no `Φ₆` component. -/
theorem Basis26.FourthRow.a2SigmaYTail_apply_cleanY6
    (j : S.a2Index) (k : Fin S.n6) :
    Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j
        (Sum.inl (cleanKAYZ_Y6Index k)) = 0 := by
  rcases j with (((j | j) | j) | j) | ((j | j) | j)
  case inl.inr =>
    rw [Basis26.FourthRow.a2SigmaYTail]
    rw [show (Sum.inl (cleanKAYZ_Y6Index k) :
          CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7) =
        S.threeWayIndexEquiv (Sum.inl (Sum.inr (Sum.inr k))) from
      (FinePartition.SevenBlockData.threeWayIndexEquiv_y6 A S k).symm]
    rw [S.a2DisplayedCoordinateEquiv_apply_coord A hnormal hUsup,
      Equiv.symm_apply_apply]
    show ((S.yCoordinateBasis A hnormal hUsup).repr (S.sigma4 j)) (Sum.inr k) = 0
    exact S.yCoordinateBasis_repr_apply_y6_eq_zero A hnormal hUsup
      (S.sigma4 j) (S.sigma4_mem j) k
  all_goals simp [Basis26.FourthRow.a2SigmaYTail]

end

end Grassmann.Pseudorandom
