import Hardness.ThreeLin.FrontierKMS
import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family

/-! This proof uses Frontier's arithmetic expander and Håstad theorem. Both imports
require the Lean 4.36.0 compatibility fix in Frontier's `Foundations.Data.Nat.Log`. -/

namespace Hardness.ThreeLin

open Cslib Cslib.Complexity Cslib.RotationMap Turing.MultiTapeTM UniqueGames.DKKMS

abbrev ArithmeticLabel := AffinePlaneFamilyLabel (ZMod 257) 257

noncomputable def arithmeticLabelNumbering : ArithmeticLabel ≃ Fin (Fintype.card ArithmeticLabel) :=
  Fintype.equivFin _

theorem arithmeticLabelCount_pos : 0 < Fintype.card ArithmeticLabel := by
  exact Fintype.card_pos

noncomputable def frontierArithmeticRegularizer : Regular.ExpanderFamily :=
  Regular.ExpanderFamily.ofFrontierLabels arithmeticLabelCount_pos arithmeticLabelNumbering
    arithmeticExpander (μ := 1 - 9 / (400 * (257 : ℝ) ^ 16))
    (by norm_num) (by norm_num) spectralExpansion_arithmeticExpander_le

theorem frontierArithmeticRegularizer_computableInPolyTime :
    ComputableInPolyTime (Regular.regOut frontierArithmeticRegularizer)
      rawEncoding.embedding bundledThreeLinEncoding.embedding :=
  RegFP.regOut_computableInPolyTime_of_frontier arithmeticLabelCount_pos arithmeticLabelNumbering
    arithmeticExpander (μ := 1 - 9 / (400 * (257 : ℝ) ^ 16))
    (by norm_num) (by norm_num) spectralExpansion_arithmeticExpander_le
    arithmeticExpanderRotate arithmeticExpanderRotate_eq
    (polytime_arithmeticExpanderRotate (RegFP.numberedLabelEncoding arithmeticLabelNumbering))

theorem exactThreeLin_npHard_at_threeQuarters {ε : ℝ} (hε : 0 < ε)
    (hraw : (3 / 4 : ℝ) < 1 - ε) :
    PromiseProblem.NPHard (encCSP encBool encNat) (GapExactThreeLin (1 - ε) (3 / 4)) := by
  have h := GapExactThreeLin_npHard hε (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 4 < 1 - ε by linarith)
  rwa [show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] at h

/-- The concrete regularized gap is NP-hard in the standard ThreeLin encoding. -/
theorem regularThreeLinGap_npHard {ε : ℝ} (hε : 0 < ε)
    (hgap : regularizationSoundness frontierArithmeticRegularizer < 1 - ε) :
    PromiseProblem.NPHard bundledThreeLinEncoding.embedding
      (regularThreeLinGap ε (regularizationSoundness frontierArithmeticRegularizer) hgap) := by
  have hraw : (3 / 4 : ℝ) < 1 - ε :=
    (show (3 / 4 : ℝ) ≤ 24 / 25 by norm_num).trans_lt ((le_max_left _ _).trans_lt hgap)
  apply (exactThreeLin_npHard_at_threeQuarters hε hraw).trans
  apply parityToRegularThreeLinGap_reduces _ hε hgap
    frontierArithmeticRegularizer_computableInPolyTime
  · intro F hF
    obtain ⟨hlen, hvalue⟩ := mem_yes_GapExactThreeLin.mp hF
    exact ⟨fun c hc => (hlen c hc).1, hvalue⟩
  · intro F hF
    obtain ⟨hlen, hvalue⟩ := (mem_no_GapExactThreeLin hraw).mp hF
    exact ⟨fun c hc => (hlen c hc).1, hvalue⟩

theorem regularKMSGap_npHard {ε : ℝ} (hε : 0 < ε)
    (hgap : regularizationSoundness frontierArithmeticRegularizer < 1 - ε) :
    PromiseProblem.NPHard UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputEncoding.embedding
      (regularKMSGap ε (regularizationSoundness frontierArithmeticRegularizer) hgap) := by
  have hraw : (3 / 4 : ℝ) < 1 - ε :=
    (show (3 / 4 : ℝ) ≤ 24 / 25 by norm_num).trans_lt ((le_max_left _ _).trans_lt hgap)
  apply regularKMSWire_npHard_of_parity _ hε hgap
    frontierArithmeticRegularizer_computableInPolyTime _
    (exactThreeLin_npHard_at_threeQuarters hε hraw)
  · intro F hF
    obtain ⟨hlen, hvalue⟩ := mem_yes_GapExactThreeLin.mp hF
    exact ⟨fun c hc => (hlen c hc).1, hvalue⟩
  · intro F hF
    obtain ⟨hlen, hvalue⟩ := (mem_no_GapExactThreeLin hraw).mp hF
    exact ⟨fun c hc => (hlen c hc).1, hvalue⟩

/-- The regular ThreeLin reduction for any Frontier NP language, with fixed soundness. -/
theorem gap3Lin_poly_of_mem_NP {S : Type} {enc : S ↪ List Bool} {L : Set S}
    (hL : L ∈ NP enc) :
    ∃ s : ℝ, 24 / 25 ≤ s ∧ s < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ f : S → BundledThreeLin, ComputableInPolyTime f enc bundledThreeLinEncoding.embedding ∧
        (∀ x ∈ L, 0 < (f x).m ∧ Gap3LinYes ε (f x)) ∧
        (∀ x ∉ L, 0 < (f x).m ∧ Gap3LinNo s (f x)) := by
  let s := regularizationSoundness frontierArithmeticRegularizer
  have hs : s < 1 := regularizationSoundness_lt_one _
  refine ⟨s, le_max_left _ _, hs, fun ε hε => ?_⟩
  let δ := min ε ((1 - s) / 2)
  have hδ : 0 < δ := lt_min hε (by linarith)
  have hδε : δ ≤ ε := min_le_left _ _
  have hgap : s < 1 - δ := by
    have hhalf : δ ≤ (1 - s) / 2 := min_le_right _ _
    linarith
  obtain ⟨f, hf, hy, hn⟩ := regularThreeLinGap_npHard hδ hgap enc L hL
  refine ⟨f, hf, ?_, fun x hx => hn hx⟩
  intro x hx
  obtain ⟨hm, a, ha⟩ := hy hx
  exact ⟨hm, a, (show 1 - ε ≤ 1 - δ by linarith).trans ha⟩

/-- The DKKMS regular gap interface for any Frontier NP language, with fixed soundness. -/
theorem gap3LinHardness_of_mem_NP {S : Type} {enc : S ↪ List Bool} {L : Set S}
    (hL : L ∈ NP enc) :
    ∃ s : ℝ, 24 / 25 ≤ s ∧ Gap3LinHardness (· ∈ L) (· ∉ L) s := by
  obtain ⟨s, hs, hs1, h⟩ := gap3Lin_poly_of_mem_NP hL
  refine ⟨s, hs, hs1, fun ε hε => ?_⟩
  obtain ⟨f, _, hy, hn⟩ := h ε hε
  exact ⟨f, fun x hx => (hy x hx).2, fun x hx => (hn x hx).2⟩

open UniqueGames.KMS.Reduction renaming Gap3LinYes → kmsYes, Gap3LinNo → kmsNo in
/-- The regular gap reduction in the KMS input encoding for any Frontier NP language. -/
theorem frontierRegularGap3LinHardnessPoly_of_mem_NP {S : Type} {enc : S ↪ List Bool}
    {L : Set S} (hL : L ∈ NP enc) :
    ∃ s : ℝ, 24 / 25 ≤ s ∧ s < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ f : S → BundledThreeLin, ComputableInPolyTime f enc
        UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputEncoding.embedding ∧
        (∀ x ∈ L, kmsYes ε (f x)) ∧ (∀ x ∉ L, kmsNo s (f x)) := by
  obtain ⟨s, hs, hs1, h⟩ := gap3Lin_poly_of_mem_NP hL
  refine ⟨s, hs, hs1, fun ε hε => ?_⟩
  obtain ⟨f, hf, hy, hn⟩ := h ε hε
  exact ⟨f, kmsInput_reencode_computableInPolyTime.comp hf,
    fun x hx => ⟨⟨(f x).regular, (hy x hx).1⟩, (hy x hx).2⟩,
    fun x hx => ⟨⟨(f x).regular, (hn x hx).1⟩, (hn x hx).2⟩⟩

end Hardness.ThreeLin
