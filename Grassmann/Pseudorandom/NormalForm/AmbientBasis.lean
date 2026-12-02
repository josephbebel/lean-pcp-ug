import Grassmann.Pseudorandom.NormalForm.Blocks.Coordinates

/-!
# The ambient basis underlying basis (26)

This file constructs, by pulling back bases of quotients, the ambient basis underlying basis (26) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), Sections 5.1–5.2. The *fourwise intersection* is the intersection `RS₀ ⊓ RS₁ ⊓ RS₂ ⊓ RS₃`
of the four row spaces (the paper's common part `g` of §5.1), and the *fourwise quotient* is the
ambient space modulo it; the *first-three intersection* is the intersection of the images of the
first three row spaces in the fourwise quotient (its dimension is the count `rRows` of the §5.1
removed-row block), and the *first-three quotient* is the fourwise quotient modulo it. The form-(18)
variables (the `a, v, p, q, u, w, y, z` of display (18)) form a basis of the first-three quotient.

`fourwiseLift` and `fourwiseBasis` pull this form-(18) full-variable basis back to the fourwise
quotient and complete it by a basis of the first-three intersection; `ambientLift` and
`ambientBasis` pull that basis back to the original generated ambient space and complete it by
the common fourwise block. The file also proves the coordinate formulas for these bases
(`ambientBasis_repr_inl`, `fourwiseBasis_repr_inl`) and defines the first-three quotient basis
`firstThreeBasis`.
-/

namespace Grassmann.Pseudorandom
namespace NormalForm

open scoped BigOperators

open Boolean

noncomputable section

universe u

/--
Chosen representatives in the fourwise quotient of the full Section 5.2 form-(18) variable
basis of the first-three quotient.

This is the first pullback step in the construction of the ambient basis: the form-(18)
variables live in the first-three quotient, and this lift places them in the fourwise quotient
with the same image in the first-three quotient.
-/
noncomputable def fourwiseLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →
      ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  fun j =>
    (submoduleQuotientFamilyLift
      (⊤ : Submodule F2
        ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U)
      (by intro j; simp) j :
        ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A))

/--
The lift `fourwiseLift` maps to the given form-(18) variable in the first-three quotient.
-/
theorem fourwiseLift_mkQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) :
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
        (fourwiseLift A U j) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U j := by
  simpa [fourwiseLift]
    using
      (submoduleQuotientFamilyLift_mkQ
        (⊤ : Submodule F2
          ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U)
        (by intro j; simp) j)

/--
Basis of the fourwise quotient ambient obtained by pulling the Section 5.2
full-variable basis back across the first-three intersection and completing by
a basis of that intersection.
-/
noncomputable def fourwiseBasis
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
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Module.Basis
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
      F2
      ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) := by
  let E :=
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
      NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let N : Submodule F2 E :=
    NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  let q :=
    NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
  let lift :=
    fourwiseLift A U
  let kernel : Fin (Module.finrank F2 N) → E :=
    fun j => ((Module.finBasisOfFinrankEq F2 N rfl j : N) : E)
  have hlift : N.mkQ ∘ lift = q := by
    funext j
    exact fourwiseLift_mkQ
      A j
  have hliftLI : LinearIndependent F2 (N.mkQ ∘ lift) := by
    rw [hlift]
    exact NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableFamily_linearIndependent
      A hPairDis
  have hliftSpan :
      (Submodule.span F2 (Set.range lift)).map N.mkQ = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp, hlift]
    exact NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableSpan_eq_top
      A hnormal hUsup
  have hkernelLI : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact linearIndependent_submodule_basis_coe N (Module.finBasisOfFinrankEq F2 N rfl)
  have hkernelSpan : Submodule.span F2 (Set.range kernel) = N := by
    dsimp [kernel]
    exact span_submodule_basis_coe N (Module.finBasisOfFinrankEq F2 N rfl)
  simpa [E, N, lift, kernel] using
    NormalForm.PullbackBasis.quotientPullbackCompletionBasis N lift kernel
      hliftLI hliftSpan hkernelLI hkernelSpan



/--
Chosen representatives in the original generated ambient space of the vectors of
`fourwiseBasis`.
-/
noncomputable def ambientLift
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
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) →
      Fin (FullRowRankMap.fourRowSpaceDim A) → F2 :=
  fun j =>
    (submoduleQuotientFamilyLift
      (⊤ : Submodule F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
      (fourwiseBasis
        A hnormal hPairDis hUsup)
      (by intro j; simp) j :
        Fin (FullRowRankMap.fourRowSpaceDim A) → F2)

/--
The original-ambient lift has the prescribed fourwise-quotient coordinate.
-/
theorem ambientLift_mkQ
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
    (j :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) :
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
        (ambientLift
          A hnormal hPairDis hUsup j) =
      fourwiseBasis
        A hnormal hPairDis hUsup j := by
  simpa [ambientLift]
    using
      (submoduleQuotientFamilyLift_mkQ
        (⊤ : Submodule F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
        (fourwiseBasis
          A hnormal hPairDis hUsup)
        (by intro j; simp) j)

/--
Basis of the original generated ambient obtained by pulling the fourwise
quotient ambient basis back across the common fourwise intersection.

This is a Sections 5.1–5.2 basis decomposition of the ambient
`Fin (fourRowSpaceDim A) → F2`: form-(18) quotient variables, the first-three
intersection block, and the common fourwise block.  Section 5.5 refines
this basis by the shears of Steps 2 and 3 (which split the families `A₇` and `A₁₁`) into the
eq. (26) blocks.
-/
noncomputable def ambientBasis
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
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Module.Basis
      ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
      F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) := by
  let E := Fin (FullRowRankMap.fourRowSpaceDim A) → F2
  let N : Submodule F2 E :=
    NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let q :=
    fourwiseBasis
      A hnormal hPairDis hUsup
  let lift :=
    ambientLift
      A hnormal hPairDis hUsup
  let kernel : Fin (Module.finrank F2 N) → E :=
    fun j => ((Module.finBasisOfFinrankEq F2 N rfl j : N) : E)
  have hlift : N.mkQ ∘ lift = q := by
    funext j
    exact ambientLift_mkQ
      A hnormal hPairDis hUsup j
  have hliftLI : LinearIndependent F2 (N.mkQ ∘ lift) := by
    rw [hlift]
    exact (fourwiseBasis
      A hnormal hPairDis hUsup).linearIndependent
  have hliftSpan :
      (Submodule.span F2 (Set.range lift)).map N.mkQ = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp, hlift]
    exact (fourwiseBasis
      A hnormal hPairDis hUsup).span_eq
  have hkernelLI : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact linearIndependent_submodule_basis_coe N (Module.finBasisOfFinrankEq F2 N rfl)
  have hkernelSpan : Submodule.span F2 (Set.range kernel) = N := by
    dsimp [kernel]
    exact span_submodule_basis_coe N (Module.finBasisOfFinrankEq F2 N rfl)
  simpa [E, N, q, lift, kernel] using
    NormalForm.PullbackBasis.quotientPullbackCompletionBasis N lift kernel
      hliftLI hliftSpan hkernelLI hkernelSpan

/--
An outer `Sum.inl` coordinate in `ambientBasis` is the corresponding coordinate, in
`fourwiseBasis`, of the image in the fourwise quotient.
-/
theorem ambientBasis_repr_inl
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
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (j :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) :
    (ambientBasis
        A hnormal hPairDis hUsup).repr x (Sum.inl j) =
      (fourwiseBasis
        A hnormal hPairDis hUsup).repr
        ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ x) j := by
  classical
  let E := Fin (FullRowRankMap.fourRowSpaceDim A) → F2
  let N : Submodule F2 E :=
    NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let q :=
    fourwiseBasis
      A hnormal hPairDis hUsup
  let lift :=
    ambientLift
      A hnormal hPairDis hUsup
  let kernel : Fin (Module.finrank F2 N) → E :=
    fun j => ((Module.finBasisOfFinrankEq F2 N rfl j : N) : E)
  have hlift : N.mkQ ∘ lift = q := by
    funext j
    exact ambientLift_mkQ
      A hnormal hPairDis hUsup j
  have hliftLI : LinearIndependent F2 (N.mkQ ∘ lift) := by
    rw [hlift]
    exact (fourwiseBasis
      A hnormal hPairDis hUsup).linearIndependent
  have hliftSpan :
      (Submodule.span F2 (Set.range lift)).map N.mkQ = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp, hlift]
    exact (fourwiseBasis
      A hnormal hPairDis hUsup).span_eq
  have hkernelLI : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact linearIndependent_submodule_basis_coe N (Module.finBasisOfFinrankEq F2 N rfl)
  have hkernelSpan : Submodule.span F2 (Set.range kernel) = N := by
    dsimp [kernel]
    exact span_submodule_basis_coe N (Module.finBasisOfFinrankEq F2 N rfl)
  simpa [E, N, q, lift, kernel,
    ambientBasis] using
    NormalForm.PullbackBasis.quotientPullbackCompletionBasis_repr_inl_eq_basis_repr
      N lift kernel q hlift hliftLI hliftSpan hkernelLI hkernelSpan x j


/--
The generated full-variable family as a basis of the first-three quotient, when the complement
`U` is disjoint from the sum of the first two row spaces (`hPairDis`) and completes the core to
the third row space (`hUsup`). It is built from the linear independence and spanning theorems,
so that row-space coordinates can be stated in the first-three quotient.
-/
noncomputable def firstThreeBasis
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
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Module.Basis (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
      F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  Module.Basis.mk
    (NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableFamily_linearIndependent
      A hPairDis)
    (by
      change ⊤ ≤ NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U
      rw [NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableSpan_eq_top
        A hnormal hUsup])

theorem firstThreeBasis_apply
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
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) :
    firstThreeBasis
        A hnormal hPairDis hUsup j =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U j := by
  simp [firstThreeBasis,
    Module.Basis.mk_apply]

theorem fourwiseBasis_repr_inl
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
    (x :
      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) :
    (fourwiseBasis
        A hnormal hPairDis hUsup).repr x (Sum.inl j) =
      (firstThreeBasis
        A hnormal hPairDis hUsup).repr
        ((NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ x) j := by
  classical
  let E :=
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
      NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let N : Submodule F2 E :=
    NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  let qBasis :=
    firstThreeBasis
      A hnormal hPairDis hUsup
  let lift :=
    fourwiseLift A U
  let kernel : Fin (Module.finrank F2 N) → E :=
    fun j => ((Module.finBasisOfFinrankEq F2 N rfl j : N) : E)
  have hlift : N.mkQ ∘ lift = qBasis := by
    funext j
    rw [Function.comp_apply]
    calc
      N.mkQ (lift j) =
          NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U j := by
          exact fourwiseLift_mkQ
            A j
      _ = qBasis j := by
          dsimp [qBasis]
          rw [firstThreeBasis_apply]
  have hliftLI : LinearIndependent F2 (N.mkQ ∘ lift) := by
    rw [hlift]
    exact qBasis.linearIndependent
  have hliftSpan :
      (Submodule.span F2 (Set.range lift)).map N.mkQ = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp, hlift]
    exact qBasis.span_eq
  have hkernelLI : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact linearIndependent_submodule_basis_coe N (Module.finBasisOfFinrankEq F2 N rfl)
  have hkernelSpan : Submodule.span F2 (Set.range kernel) = N := by
    dsimp [kernel]
    exact span_submodule_basis_coe N (Module.finBasisOfFinrankEq F2 N rfl)
  simpa [E, N, qBasis, lift, kernel,
    fourwiseBasis] using
    NormalForm.PullbackBasis.quotientPullbackCompletionBasis_repr_inl_eq_basis_repr
      N lift kernel qBasis hlift hliftLI hliftSpan hkernelLI hkernelSpan x j

end
end NormalForm
end Grassmann.Pseudorandom
