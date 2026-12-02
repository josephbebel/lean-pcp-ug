import PCP.DHK.HadLintest.Linearity

/-!
# Homogeneous words and patching for the plane-vs-point test

The inverse theorem of Moshkovitz–Raz (MR) for the plane-vs-point linearity test is stated for
folded words, represented here by their homogeneous extension to the whole space
(`HomogeneousWord`: `f (a • x) = a * f x`). The list-decoding argument of
`PCP.DHK.HadLintest.Linearity` replaces points already explained by the heavy list with a filler
word. This file proves that the patched word is homogeneous when the word and the filler are
(`patchOutsideLinearList_homogeneous`), so that the folded inverse theorem
`FoldedLinTestInverseBLRContract` applies to it, and derives the list-decoding bound from the
folded inverse theorem.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} {m : ℕ} [Field F]

/-- The word `f` is homogeneous: `f (a • x) = a * f x` for every scalar `a` and point `x`. This
is how a folded Hadamard word is represented on the whole space. -/
def HomogeneousWord (f : HadAmbient F m → F) : Prop :=
  ∀ a : F, ∀ x : HadAmbient F m, f (a • x) = a * f x

/-- A homogeneous word vanishes at the origin. -/
theorem HomogeneousWord.zero {f : HadAmbient F m → F} (hf : HomogeneousWord f) :
    f 0 = 0 := by
  have h := hf 0 (0 : HadAmbient F m)
  simpa using h

/--
For a homogeneous word, being outside a linear candidate list is invariant
under nonzero scalar dilation.
-/
theorem outsideLinearValueList_smul_iff
    [Fintype F]
    {f : HadAmbient F m → F}
    (hf : HomogeneousWord f)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    {a : F} (ha : a ≠ 0) (x : HadAmbient F m) :
    outsideLinearValueList f candidates (a • x) ↔
      outsideLinearValueList f candidates x := by
  constructor
  · intro hout L hL heq
    apply hout L hL
    calc
      f (a • x) = a * f x := hf a x
      _ = a * L x := by rw [heq]
      _ = L (a • x) := by
        rw [map_smul]
        simp [smul_eq_mul]
  · intro hout L hL heq
    apply hout L hL
    have hmul : a * f x = a * L x := by
      calc
        a * f x = f (a • x) := by rw [hf a x]
        _ = L (a • x) := heq
        _ = a * L x := by
          rw [map_smul]
          simp [smul_eq_mul]
    exact mul_left_cancel₀ ha hmul

/-- The patch of two homogeneous words also vanishes at the origin. -/
theorem patchOutsideLinearList_zero_of_homogeneous
    [Fintype F]
    {f filler : HadAmbient F m → F}
    (hf : HomogeneousWord f) (hfill : HomogeneousWord filler)
    (candidates : Finset (HadAmbient F m →ₗ[F] F)) :
    patchOutsideLinearList f filler candidates 0 = 0 := by
  rcases patchOutsideLinearList_eq_f_or_filler f filler candidates
      (0 : HadAmbient F m) with hpatch | hpatch
  · rw [hpatch, hf.zero]
  · rw [hpatch, hfill.zero]

/--
The outside-list patch of a homogeneous word by a homogeneous filler is homogeneous.
-/
theorem patchOutsideLinearList_homogeneous
    [Fintype F]
    {f filler : HadAmbient F m → F}
    (hf : HomogeneousWord f) (hfill : HomogeneousWord filler)
    (candidates : Finset (HadAmbient F m →ₗ[F] F)) :
    HomogeneousWord (patchOutsideLinearList f filler candidates) := by
  intro a x
  by_cases ha : a = 0
  · subst a
    rw [zero_smul, zero_mul]
    exact patchOutsideLinearList_zero_of_homogeneous hf hfill candidates
  · have hout_iff :=
      outsideLinearValueList_smul_iff
        (F := F) (m := m) hf candidates ha x
    by_cases hout : outsideLinearValueList f candidates x
    · have hout_smul : outsideLinearValueList f candidates (a • x) :=
        hout_iff.mpr hout
      rw [patchOutsideLinearList_of_outside hout_smul,
        patchOutsideLinearList_of_outside hout, hf a x]
    · have hout_smul : ¬ outsideLinearValueList f candidates (a • x) := by
        intro h
        exact hout (hout_iff.mp h)
      rw [patchOutsideLinearList, patchOutsideLinearList]
      simp [hout, hout_smul, hfill a x]

/--
The inverse theorem for the plane-vs-point test on homogeneous words, as a hypothesis structure:
every homogeneous word `f` accepted with probability `p` by some oracle agrees with a linear map
on at least a `p³ - loss` fraction of points. This is the form stated in MR Appendix C;
`LinTestInverseBLRContract` asks for it for every word.
-/
structure FoldedLinTestInverseBLRContract
    (F : Type*) [Field F] [Fintype F] (m : ℕ) where
  loss : ℝ
  exists_linear :
    ∀ (f : HadAmbient F m → F) (A : LinTestOracle F m),
      HomogeneousWord f →
        ∃ L : HadAmbient F m →ₗ[F] F,
          linTestAcceptProb f A ^ (3 : ℕ) - loss ≤ linearAgreementProb f L

/-- The unrestricted inverse contract implies the folded one. -/
def FoldedLinTestInverseBLRContract.ofUnrestricted
    [Fintype F] (Inv : LinTestInverseBLRContract F m) :
    FoldedLinTestInverseBLRContract F m where
  loss := Inv.loss
  exists_linear := by
    intro f A _hf
    exact Inv.exists_linear f A

/--
The list-decoding reduction of
`linTestOutside_heavyLinearCandidates_prob_le_of_inverse_and_filler` from the folded inverse
theorem, for a homogeneous word and a homogeneous filler: the patched word is then homogeneous,
so the folded inverse theorem applies to it.
-/
theorem linTestOutside_heavyLinearCandidates_prob_le_of_folded_inverse_and_filler
    [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)] [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (Inv : FoldedLinTestInverseBLRContract F m)
    (Fill : HadamardFillerData F m)
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    {ε τ : ℝ}
    (hf : HomogeneousWord f)
    (hfill : HomogeneousWord Fill.filler)
    (hε_nonneg : 0 ≤ ε)
    (hheavy : τ ≤ ε ^ (3 : ℕ) - Inv.loss - Fill.agreementBound)
    (hcontra : Fill.agreementBound < ε ^ (3 : ℕ) - Inv.loss) :
    linTestOutsideListAcceptProb f A (heavyLinearCandidates f τ) ≤ ε := by
  classical
  by_contra hnot
  let candidates : Finset (HadAmbient F m →ₗ[F] F) := heavyLinearCandidates f τ
  let g : HadAmbient F m → F := patchOutsideLinearList f Fill.filler candidates
  have hg_hom : HomogeneousWord g :=
    patchOutsideLinearList_homogeneous hf hfill candidates
  have hout_gt :
      ε < linTestOutsideListAcceptProb f A candidates := not_le.mp hnot
  have hout_nonneg :
      0 ≤ linTestOutsideListAcceptProb f A candidates := eventProb_nonneg _
  have hout_cube_gt :
      ε ^ (3 : ℕ) < linTestOutsideListAcceptProb f A candidates ^ (3 : ℕ) :=
    cube_lt_cube_of_nonneg_lt hε_nonneg hout_gt
  have hout_le_gaccept :
      linTestOutsideListAcceptProb f A candidates ≤ linTestAcceptProb g A :=
    linTestOutsideListAcceptProb_le_patchedAcceptProb f Fill.filler A candidates
  have hgaccept_cube_ge :
      linTestOutsideListAcceptProb f A candidates ^ (3 : ℕ) ≤
        linTestAcceptProb g A ^ (3 : ℕ) :=
    cube_le_cube_of_nonneg_le hout_nonneg hout_le_gaccept
  rcases Inv.exists_linear g A hg_hom with ⟨L, hL⟩
  have hg_agree_gt :
      ε ^ (3 : ℕ) - Inv.loss < linearAgreementProb g L := by
    nlinarith
  have hg_le_f_add_fill :
      linearAgreementProb g L ≤ linearAgreementProb f L + linearAgreementProb Fill.filler L := by
    exact patched_linearAgreementProb_le_original_add_filler f Fill.filler candidates L
  have hfiller_le : linearAgreementProb Fill.filler L ≤ Fill.agreementBound :=
    Fill.agreement_le L
  have hheavy_L : τ ≤ linearAgreementProb f L := by
    nlinarith
  have hLmem : L ∈ candidates := (mem_heavyLinearCandidates f τ L).2 hheavy_L
  have hg_le_filler : linearAgreementProb g L ≤ linearAgreementProb Fill.filler L :=
    patched_linearAgreementProb_le_filler_of_heavy_mem f Fill.filler hLmem
  nlinarith

end HadLintest

end

end PCP.DHK
