import Hardness.ThreeLin.FrontierSource
import Hardness.ThreeLin.Regular.Gap
import Hardness.ThreeLin.RegularFP.FrontierSlots
import Hardness.ThreeLin.RegularFP.FrontierLabels

namespace Hardness.ThreeLin

open Cslib.Complexity Turing.MultiTapeTM UniqueGames.DKKMS Regular

/-- Replace the empty word by the encoded fallback, using the existing raw wire format. -/
theorem normRaw_computableInPolyTime :
    ComputableInPolyTime normRaw rawEncoding.embedding rawEncoding.embedding := by
  have htest := (ComputableInPolyTime.listIsEmpty' encBool).comp
    ComputableInPolyTime.bitsToList
  have hword : ComputableInPolyTime
      (fun w : List Bool => if w.isEmpty then RawThreeLin.encode rawFallback else w)
      encBits encBits :=
    ComputableInPolyTime.ite' htest (ComputableInPolyTime.const _) ComputableInPolyTime.id'
  apply (hword.comp RegFP.rawWord_computableInPolyTime).of_enc_eq
  intro J
  change RawThreeLin.encode (normRaw J) =
    (if (RawThreeLin.encode J).isEmpty then RawThreeLin.encode rawFallback
      else RawThreeLin.encode J)
  by_cases hJ : J = []
  · subst J
    rfl
  · have hne : RawThreeLin.encode J ≠ [] := by
      intro hz
      apply hJ
      exact rawEncoding.embedding.injective (show RawThreeLin.encode J =
        RawThreeLin.encode [] from hz)
    simp [normRaw, hJ, hne]

/-- The regular 3-Lin promise restricted to instances with at least one equation. -/
def regularThreeLinGap (ε s : ℝ) (hgap : s < 1 - ε) : PromiseProblem BundledThreeLin where
  yes := {I | 0 < I.m ∧ Gap3LinYes ε I}
  no := {I | 0 < I.m ∧ Gap3LinNo s I}
  disjoint := by
    refine Set.disjoint_left.mpr ?_
    intro I hyes hno
    obtain ⟨_, x, hx⟩ := hyes
    exact (not_le_of_gt hgap) (hx.trans (hno.2 x))

/-- A polynomial-time implementation of the numbered regularizer gives a Frontier promise
reduction with the soundness bound of its rotation family. -/
theorem regularThreeLinGap_reduces (E : Regular.ExpanderFamily) {ε : ℝ} (hε : 0 < ε)
    (hgap : regularizationSoundness E < 1 - ε)
    (hwriter : ComputableInPolyTime (regOut E)
      rawEncoding.embedding bundledThreeLinEncoding.embedding) :
    PromiseProblem.PolyTimeReducible rawEncoding.embedding bundledThreeLinEncoding.embedding
      (rawThreeLinGap ε (3 / 4)
        ((show (3 / 4 : ℝ) ≤ 24 / 25 by norm_num).trans_lt
          ((le_max_left _ _).trans_lt hgap)))
      (regularThreeLinGap ε (regularizationSoundness E) hgap) := by
  refine ⟨fun J => regOut E (normRaw J), hwriter.comp normRaw_computableInPolyTime, ?_, ?_⟩
  · intro J hJ
    have hP := regOut_presents E (normRaw J)
    exact ⟨presents_m_pos hP, presents_yes hP hε hJ⟩
  · intro J hJ
    have hP := regOut_presents E (normRaw J)
    exact ⟨presents_m_pos hP, presents_no hP hJ⟩

/-- A numbered expander rotation evaluator suffices for the raw-to-regular Frontier reduction.
The parser, numbering, and output writer are compiled from the rotation certificate. -/
theorem regularThreeLinGap_reduces_of_rotation (E : Regular.ExpanderFamily) {ε : ℝ} (hε : 0 < ε)
    (hgap : regularizationSoundness E < 1 - ε)
    (rotate : ℕ → ℕ × ℕ → ℕ × ℕ)
    (hrotate : ∀ (c : ℕ) (r : Fin c) (l : Fin E.degree),
      rotate c (r, l) = ((E.rot c (r, l)).1.val, (E.rot c (r, l)).2.val))
    (hcost : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => rotate p.1 p.2)
      (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary)) :
    PromiseProblem.PolyTimeReducible rawEncoding.embedding bundledThreeLinEncoding.embedding
      (rawThreeLinGap ε (3 / 4)
        ((show (3 / 4 : ℝ) ≤ 24 / 25 by norm_num).trans_lt
          ((le_max_left _ _).trans_lt hgap)))
      (regularThreeLinGap ε (regularizationSoundness E) hgap) :=
  regularThreeLinGap_reduces E hε hgap
    (RegFP.regOut_computableInPolyTime_of_rotation E
      (RegFP.rotNum_computableInPolyTime E rotate hrotate hcost))

/-- Compose the parity-system conversion with the regularizer under Frontier's encodings. -/
theorem parityToRegularThreeLinGap_reduces (E : Regular.ExpanderFamily) {ε : ℝ} (hε : 0 < ε)
    (hgap : regularizationSoundness E < 1 - ε)
    (hwriter : ComputableInPolyTime (regOut E)
      rawEncoding.embedding bundledThreeLinEncoding.embedding)
    (source : PromiseProblem (Cslib.Logic.PL.CSP Bool ℕ))
    (hyes : ∀ F ∈ source.yes, (∀ c ∈ F, c.scope.length = 3) ∧
      1 - ε ≤ 1 - F.unsatVal Cslib.Logic.PL.CSP.paritySem)
    (hno : ∀ F ∈ source.no, (∀ c ∈ F, c.scope.length = 3) ∧
      1 - F.unsatVal Cslib.Logic.PL.CSP.paritySem ≤ 3 / 4) :
    PromiseProblem.PolyTimeReducible (encCSP encBool encNat) bundledThreeLinEncoding.embedding
      source (regularThreeLinGap ε (regularizationSoundness E) hgap) := by
  have hraw : (3 / 4 : ℝ) < 1 - ε :=
    (show (3 / 4 : ℝ) ≤ 24 / 25 by norm_num).trans_lt ((le_max_left _ _).trans_lt hgap)
  exact (rawThreeLinGap_reduces hraw source hyes hno).trans
    (regularThreeLinGap_reduces E hε hgap hwriter)

/-- A certified typed Frontier rotation suffices for the parity-to-regular reduction. -/
theorem parityToRegularThreeLinGap_reduces_of_frontier {D : Type} [Fintype D] {d : ℕ}
    (hd : 0 < d) (label : D ≃ Fin d) (G : ∀ n, Cslib.RotationMap (Fin n) D)
    {μ ε : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hG : ∀ n, (G n).spectralExpansion ≤ μ) (hε : 0 < ε)
    (rotate : ℕ × ℕ × D → ℕ × D)
    (hrotate : ∀ (c : ℕ) (r : Fin c) (l : D),
      rotate (c, r, l) = (((G c).rot (r, l)).1.val, ((G c).rot (r, l)).2))
    (hcost : ComputableInPolyTime rotate
      (encPair encUnary (encPair encUnary (RegFP.numberedLabelEncoding label)))
      (encPair encUnary (RegFP.numberedLabelEncoding label)))
    (source : PromiseProblem (Cslib.Logic.PL.CSP Bool ℕ))
    (hyes : ∀ F ∈ source.yes, (∀ c ∈ F, c.scope.length = 3) ∧
      1 - ε ≤ 1 - F.unsatVal Cslib.Logic.PL.CSP.paritySem)
    (hno : ∀ F ∈ source.no, (∀ c ∈ F, c.scope.length = 3) ∧
      1 - F.unsatVal Cslib.Logic.PL.CSP.paritySem ≤ 3 / 4)
    (hgap : regularizationSoundness (Regular.ExpanderFamily.ofFrontierLabels hd label G
      hμ₀ hμ₁ hG) < 1 - ε) :
    PromiseProblem.PolyTimeReducible (encCSP encBool encNat) bundledThreeLinEncoding.embedding
      source (regularThreeLinGap ε _ hgap) := by
  exact parityToRegularThreeLinGap_reduces _ hε hgap
    (RegFP.regOut_computableInPolyTime_of_frontier hd label G hμ₀ hμ₁ hG rotate hrotate hcost)
    source hyes hno

end Hardness.ThreeLin
