import Grassmann.Pseudorandom.FourWise.Bounds
import Grassmann.Pseudorandom.FourWise.FourierExpansion
import Grassmann.Pseudorandom.FourWise.TermEstimate
import Grassmann.Pseudorandom.Average.AdditiveReindexing
import Grassmann.Pseudorandom.Average.Bookkeeping
import Grassmann.Pseudorandom.FinePartition.A7.Shear
import Grassmann.Pseudorandom.FinePartition.Step3.SingleCopyPQNamedCarrier
import Grassmann.Pseudorandom.Paper.Section4

/-!
# Lemmas 7.1 and 7.4: the four-wise dimension counts

Section 7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). Lemma 7.1: in the general four-wise case, the dimension `d` of
`⊕ rowspan(M_j)` is the sum of the sizes of the variable blocks of basis (26). The file also
proves Lemma 7.4 (`d₁ + i + d₂ + i = 2d`, where `d₁`, `d₂` are the dimensions in the bounds of
Lemmas 7.2 and 7.3) in several forms: with the Section 5.1 decompositions of the removed-row count
derived from the fact that each removed row lies in exactly three of the four row lists, and with
the Section 5.5 identity `|Ψ₇a| = |Δ₀'|` derived from two bases of the same image. Here Step 2 of
§5.5 splits the family `A₇ = {z_k : k ∈ Ψ₇}` of basis (19) along the linear map
`f : z_{Ψ₇} → p_{Δ₀}` read off its `p_{Δ₀}` components: `Ψ₇a` indexes lifts of a basis of
`range f`, `Δ₀'` the pivots `p_s` spanning it, and `Δ₀ = Δ₀' ∪ Δ₀''`. Finally the file reduces
the Term 1 bound of Lemma 7.2 to the shared-product estimate of Lemma A.5.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

/--
Lemma 7.1 of TR18-006: in the general four-wise case, the dimension `d` of `⊕ rowspan(M_j)` is
the sum of the sizes of the variable blocks listed in the paper.
-/
theorem Fourier.Section7.ambientDim_eq
    {g r v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ} :
    FourWiseGeneral.ambientDim g r v d0Left d0Right delta1 deltaTail omega1
        omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        psi7b =
      g + r + v +
        (2 * d0Left + 2 * d0Right + 2 * delta1 + 2 * deltaTail +
          2 * omega1 + 2 * omega2) +
        (gamma + gammaBar) + w +
        (3 * sigma1 + 2 * sigma2 + 2 * sigma3 + sigma4 + 2 * phi5 + phi6 +
          psi7a + psi7b) := by
  rfl

/--
Counting rows removed from three-wise intersections (Sections 5.1 and 7 of TR18-006).

If each removed row occurs in exactly three of the four row lists, then the decompositions
`|r| = |r(3)| + |r(1) \ r(3)|` and `|r| = |r(2)| + |r(4) \ r(2)|` hold.
-/
theorem NormalForm.threewiseRemovedRows_card_decompositions
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (R1 R2 R3 R4 : Finset ρ)
    (hexact : ∀ x : ρ,
      (if x ∈ R1 then 1 else 0) + (if x ∈ R2 then 1 else 0) +
          (if x ∈ R3 then 1 else 0) + (if x ∈ R4 then 1 else 0) =
        3) :
    Fintype.card ρ = R3.card + (R1 \ R3).card ∧
      Fintype.card ρ = R2.card + (R4 \ R2).card := by
  have hnot3_mem1 : ∀ x : ρ, x ∉ R3 → x ∈ R1 := by
    intro x hx3
    by_contra hx1
    have h := hexact x
    by_cases hx2 : x ∈ R2 <;> by_cases hx4 : x ∈ R4 <;>
      simp [hx1, hx2, hx3, hx4] at h
  have hnot2_mem4 : ∀ x : ρ, x ∉ R2 → x ∈ R4 := by
    intro x hx2
    by_contra hx4
    have h := hexact x
    by_cases hx1 : x ∈ R1 <;> by_cases hx3 : x ∈ R3 <;>
      simp [hx1, hx2, hx3, hx4] at h
  have hdis13 : Disjoint R3 (R1 \ R3) := by
    rw [Finset.disjoint_left]
    intro x hx3 hxsdiff
    exact (Finset.mem_sdiff.mp hxsdiff).2 hx3
  have hcover13 : R3 ∪ (R1 \ R3) = Finset.univ := by
    ext x
    by_cases hx3 : x ∈ R3
    · simp [hx3]
    · have hx1 := hnot3_mem1 x hx3
      simp [hx1, hx3]
  have hcard13 : Fintype.card ρ = R3.card + (R1 \ R3).card := by
    have hcard := congrArg Finset.card hcover13
    rw [Finset.card_union_of_disjoint hdis13, Finset.card_univ] at hcard
    exact hcard.symm
  have hdis24 : Disjoint R2 (R4 \ R2) := by
    rw [Finset.disjoint_left]
    intro x hx2 hxsdiff
    exact (Finset.mem_sdiff.mp hxsdiff).2 hx2
  have hcover24 : R2 ∪ (R4 \ R2) = Finset.univ := by
    ext x
    by_cases hx2 : x ∈ R2
    · simp [hx2]
    · have hx4 := hnot2_mem4 x hx2
      simp [hx2, hx4]
  have hcard24 : Fintype.card ρ = R2.card + (R4 \ R2).card := by
    have hcard := congrArg Finset.card hcover24
    rw [Finset.card_union_of_disjoint hdis24, Finset.card_univ] at hcard
    exact hcard.symm
  exact ⟨hcard13, hcard24⟩

/--
Lemma 7.4 of TR18-006: in the general four-wise case, if `rRows = r3 + r13`,
`rRows = r2 + r24` and `psi7a = d0Left`, the two term dimensions plus the two input row counts add
to twice the ambient dimension.
-/
theorem Fourier.Section7.term_dims_add_rows_eq_two_ambient
    {g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2 : ℕ}
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left) :
    FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2
        d0Right psi7a delta1 phi5 phi6 +
        FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
          d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w +
        FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
        FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
          omega2 w sigma1 sigma3 phi5 psi7a psi7b =
      2 *
        FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          psi7b := by
  exact FourWiseGeneral.term_dims_add_rows_eq_two_ambient hr13 hr24 hpsi

/--
Lemma 7.4 of TR18-006 with the removed rows given as a finite type `ρ`: if every removed row
appears in exactly three of the four row lists `R1, ..., R4`, the two decompositions of
`Fintype.card ρ` follow from `NormalForm.threewiseRemovedRows_card_decompositions`.
-/
theorem Fourier.Section7.term_dims_add_rows_eq_two_ambient_of_threewiseRemovedRows
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (R1 R2 R3 R4 : Finset ρ)
    (hexact : ∀ x : ρ,
      (if x ∈ R1 then 1 else 0) + (if x ∈ R2 then 1 else 0) +
          (if x ∈ R3 then 1 else 0) + (if x ∈ R4 then 1 else 0) =
        3)
    {g v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ}
    (hpsi : psi7a = d0Left) :
    FourWiseGeneral.termOneDim (R1 \ R3).card deltaTail omega1 omega2 v gammaBar
        sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 +
        FourWiseGeneral.thirdInputRows g R3.card sigma1 sigma2 sigma3 sigma4
          d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w +
        FourWiseGeneral.termTwoDim (R4 \ R2).card deltaTail omega1 omega2 gamma
          psi7b sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
        FourWiseGeneral.secondInputRows g R2.card v d0Left d0Right delta1 deltaTail
          omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b =
      2 *
        FourWiseGeneral.ambientDim g (Fintype.card ρ) v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b := by
  have hcards :=
    NormalForm.threewiseRemovedRows_card_decompositions R1 R2 R3 R4 hexact
  exact Fourier.Section7.term_dims_add_rows_eq_two_ambient hcards.1 hcards.2 hpsi

/--
Lemma 7.4 of TR18-006 in the paper's displayed form: when both input row-count expressions equal
the common level `i`, the two Cauchy–Schwarz dimensions satisfy `d₁ + i + d₂ + i = 2d`.
-/
theorem Fourier.Section7.term_dims_add_level_eq_two_ambient
    {i g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2 : ℕ}
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i) :
    FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2
        d0Right psi7a delta1 phi5 phi6 +
        i +
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
          i) =
      2 *
        FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          psi7b := by
  have hrows :=
    Fourier.Section7.term_dims_add_rows_eq_two_ambient
      (g := g) (rRows := rRows) (v := v) (d0Left := d0Left)
      (d0Right := d0Right) (delta1 := delta1) (deltaTail := deltaTail)
      (omega1 := omega1) (omega2 := omega2) (gamma := gamma)
      (gammaBar := gammaBar) (w := w) (sigma1 := sigma1) (sigma2 := sigma2)
      (sigma3 := sigma3) (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
      (psi7a := psi7a) (psi7b := psi7b) (r13 := r13) (r24 := r24)
      (r3 := r3) (r2 := r2) hr13 hr24 hpsi
  omega

/--
Lemma 7.4 of TR18-006 in displayed level-count form, with the removed-row decompositions derived
from the condition that every removed row lies in exactly three of the four row lists.
-/
theorem Fourier.Section7.term_dims_add_level_eq_two_ambient_of_threewiseRemovedRows
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (R1 R2 R3 R4 : Finset ρ)
    (hexact : ∀ x : ρ,
      (if x ∈ R1 then 1 else 0) + (if x ∈ R2 then 1 else 0) +
          (if x ∈ R3 then 1 else 0) + (if x ∈ R4 then 1 else 0) =
        3)
    {i g v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ}
    (hpsi : psi7a = d0Left)
    (hthird :
      FourWiseGeneral.thirdInputRows g R3.card sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g R2.card v d0Left d0Right delta1 deltaTail
        omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i) :
    FourWiseGeneral.termOneDim (R1 \ R3).card deltaTail omega1 omega2 v gammaBar
        sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 +
        i +
        (FourWiseGeneral.termTwoDim (R4 \ R2).card deltaTail omega1 omega2 gamma
          psi7b sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
          i) =
      2 *
        FourWiseGeneral.ambientDim g (Fintype.card ρ) v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b := by
  have hcards :=
    NormalForm.threewiseRemovedRows_card_decompositions R1 R2 R3 R4 hexact
  exact Fourier.Section7.term_dims_add_level_eq_two_ambient hcards.1 hcards.2 hpsi
    hthird hsecond

/--
Lemma 7.4 of TR18-006 with the identity `|Ψ₇a| = |Δ₀'|` of Section 5.5 derived from two bases of
the range of a linear map `f`, indexed by `Fin psi7a` and by `Fin d0Left` (in the application,
`f` is the Step 2 map `z_{Ψ₇} → p_{Δ₀}`).
-/
theorem Fourier.Section7.term_dims_add_rows_eq_two_ambient_of_A7GraphSplit
    {K Z P : Type*} [DivisionRing K] [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P]
    {g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2 : ℕ}
    (f : Z →ₗ[K] P)
    (imageBasis : Module.Basis (Fin psi7a) K (LinearMap.range f))
    (pivotBasis : Module.Basis (Fin d0Left) K (LinearMap.range f))
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24) :
    FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2
        d0Right psi7a delta1 phi5 phi6 +
        FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
          d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w +
        FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
        FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
          omega2 w sigma1 sigma3 phi5 psi7a psi7b =
      2 *
        FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          psi7b := by
  exact Fourier.Section7.term_dims_add_rows_eq_two_ambient hr13 hr24
    (FinePartition.GraphSplits.a7GraphSplit_card_eq_of_imagePivotBases f imageBasis
      pivotBasis)

/--
Lemma 7.4 of TR18-006 in displayed level-count form, again deriving `|Ψ₇a| = |Δ₀'|` from two bases
of the same range.
-/
theorem Fourier.Section7.term_dims_add_level_eq_two_ambient_of_A7GraphSplit
    {K Z P : Type*} [DivisionRing K] [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P]
    {i g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2 : ℕ}
    (f : Z →ₗ[K] P)
    (imageBasis : Module.Basis (Fin psi7a) K (LinearMap.range f))
    (pivotBasis : Module.Basis (Fin d0Left) K (LinearMap.range f))
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i) :
    FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2
        d0Right psi7a delta1 phi5 phi6 +
        i +
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
          i) =
      2 *
        FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          psi7b := by
  exact Fourier.Section7.term_dims_add_level_eq_two_ambient hr13 hr24
    (FinePartition.GraphSplits.a7GraphSplit_card_eq_of_imagePivotBases f imageBasis
      pivotBasis)
    hthird hsecond

/--
Lemma 7.4 of TR18-006 with both Section 5 inputs derived: the removed-row condition gives the two
row-count decompositions, and two bases of the same range give `|Ψ₇a| = |Δ₀'|`.
-/
theorem Fourier.Section7.term_dims_add_rows_eq_two_ambient_of_removedRows_A7GraphSplit
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (R1 R2 R3 R4 : Finset ρ)
    (hexact : ∀ x : ρ,
      (if x ∈ R1 then 1 else 0) + (if x ∈ R2 then 1 else 0) +
          (if x ∈ R3 then 1 else 0) + (if x ∈ R4 then 1 else 0) =
        3)
    {K Z P : Type*} [DivisionRing K] [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P]
    {g v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ}
    (f : Z →ₗ[K] P)
    (imageBasis : Module.Basis (Fin psi7a) K (LinearMap.range f))
    (pivotBasis : Module.Basis (Fin d0Left) K (LinearMap.range f)) :
    FourWiseGeneral.termOneDim (R1 \ R3).card deltaTail omega1 omega2 v gammaBar
        sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 +
        FourWiseGeneral.thirdInputRows g R3.card sigma1 sigma2 sigma3 sigma4
          d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w +
        FourWiseGeneral.termTwoDim (R4 \ R2).card deltaTail omega1 omega2 gamma
          psi7b sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
        FourWiseGeneral.secondInputRows g R2.card v d0Left d0Right delta1 deltaTail
          omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b =
      2 *
        FourWiseGeneral.ambientDim g (Fintype.card ρ) v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b := by
  have hcards :=
    NormalForm.threewiseRemovedRows_card_decompositions R1 R2 R3 R4 hexact
  exact Fourier.Section7.term_dims_add_rows_eq_two_ambient hcards.1 hcards.2
    (FinePartition.GraphSplits.a7GraphSplit_card_eq_of_imagePivotBases f imageBasis
      pivotBasis)

/--
Lemma 7.4 of TR18-006 in displayed level-count form, with both Section 5 inputs derived as in
`Fourier.Section7.term_dims_add_rows_eq_two_ambient_of_removedRows_A7GraphSplit`.
-/
theorem Fourier.Section7.term_dims_add_level_eq_two_ambient_of_removedRows_A7GraphSplit
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (R1 R2 R3 R4 : Finset ρ)
    (hexact : ∀ x : ρ,
      (if x ∈ R1 then 1 else 0) + (if x ∈ R2 then 1 else 0) +
          (if x ∈ R3 then 1 else 0) + (if x ∈ R4 then 1 else 0) =
        3)
    {K Z P : Type*} [DivisionRing K] [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P]
    {i g v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ}
    (f : Z →ₗ[K] P)
    (imageBasis : Module.Basis (Fin psi7a) K (LinearMap.range f))
    (pivotBasis : Module.Basis (Fin d0Left) K (LinearMap.range f))
    (hthird :
      FourWiseGeneral.thirdInputRows g R3.card sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g R2.card v d0Left d0Right delta1 deltaTail
        omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i) :
    FourWiseGeneral.termOneDim (R1 \ R3).card deltaTail omega1 omega2 v gammaBar
        sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 +
        i +
        (FourWiseGeneral.termTwoDim (R4 \ R2).card deltaTail omega1 omega2 gamma
          psi7b sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
          i) =
      2 *
        FourWiseGeneral.ambientDim g (Fintype.card ρ) v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b := by
  have hcards :=
    NormalForm.threewiseRemovedRows_card_decompositions R1 R2 R3 R4 hexact
  exact Fourier.Section7.term_dims_add_level_eq_two_ambient hcards.1 hcards.2
    (FinePartition.GraphSplits.a7GraphSplit_card_eq_of_imagePivotBases f imageBasis
      pivotBasis)
    hthird hsecond

/--
Term 1 bound of Lemma 7.2 of TR18-006, from the shared-product form of Lemma A.5. Suppose
`term1 ≤ E[lam(l, s) · psi(s, r)]` with `lam, psi ≥ 0`, the largest left-fiber average
`max_s E_l[lam(l, s)]` is at most the Lemma 3.20 bound with denominator `d₁ * ell`, and
`E[psi] ≤ l2Mass ≤ 2^(i²) η / 2^(i ell)`. Then `term1 ≤ termBound (7 i³) d₁ i ell η ε`.
-/
theorem Fourier.Section7.termOneBound_of_sharedProductReduction
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term1 l2Mass eta eps : ℝ}
    {i ell r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hlam_nonneg : ∀ l s, 0 ≤ lam l s)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r)
    (hterm : term1 ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s => Probability.avg (fun l : Left => lam l s))).max'
        (by
          obtain ⟨s⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l : Left => lam l s), by simp⟩) ≤
        lemma320FinalBound i
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
            sigma2 d0Right psi7a delta1 phi5 phi6 * ell) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
        i ell eta eps := by
  exact FourWiseScalar.term_le_termBound_of_le_sharedProduct_avg_maxFiber_lemma320_l2
    (lam := lam) (psi := psi)
    (d := FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
      sigma2 d0Right psi7a delta1 phi5 phi6)
    heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
Term 1 bound of Lemma 7.2 of TR18-006 with the second factor bounded by the squared average of
the Theorem 2.13 zoom-level table `theorem213ZoomLevelTable F idx`. Lemma 4.3 bounds that average
by `2^(i²) η / 2^(i l)` when the level-`i` Fourier mass of `F` is at most `η`, so no separate
`l2Mass` hypothesis is needed.
-/
theorem Fourier.Section7.termOneBound_of_sharedProductReduction_theorem213
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term1 eta eps : ℝ}
    {r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hlam_nonneg : ∀ l0 s, 0 ≤ lam l0 s)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r)
    (hterm : term1 ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s => Probability.avg (fun l0 : Left => lam l0 s))).max'
        (by
          obtain ⟨s⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l0 : Left => lam l0 s), by simp⟩) ≤
        lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
            sigma2 d0Right psi7a delta1 phi5 phi6 * l) eps)
    (hpsi_avg :
      Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    term1 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
        idx.1 l eta eps := by
  have heta : 0 ≤ eta := by
    have hmass_nonneg :
        0 ≤ Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
      apply Probability.avg_nonneg
      intro x
      exact sq_nonneg _
    exact hmass_nonneg.trans hFourierEta
  have hl2 :
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) ≤
        ((2 : ℝ) ^ (idx.1 ^ 2) * eta) / (2 : ℝ) ^ (idx.1 * l) := by
    have hraw :=
      Paper.Section4.lemma43_theorem213ZoomLevelTable_sq_avg_le_pow_mul_eta_div
        B hB hBasis idx hFourierEta
    simpa [pow_two] using hraw
  exact Fourier.Section7.termOneBound_of_sharedProductReduction
    (lam := lam) (psi := psi)
    (term1 := term1)
    (l2Mass := Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2))
    (eta := eta) (eps := eps)
    (i := idx.1) (ell := l)
    (r13 := r13) (deltaTail := deltaTail) (omega1 := omega1)
    (omega2 := omega2) (v := v) (gammaBar := gammaBar)
    (sigma1 := sigma1) (sigma2 := sigma2) (d0Right := d0Right)
    (psi7a := psi7a) (delta1 := delta1) (phi5 := phi5) (phi6 := phi6)
    heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2


end Grassmann.Pseudorandom
