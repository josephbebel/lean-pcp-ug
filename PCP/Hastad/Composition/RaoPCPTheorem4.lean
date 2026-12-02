import PCP.Hastad.PCPTheorem
import PCP.Hastad.Composition.RaoGapTheorem4
import PCP.Hastad.RaoCorollary6

/-!
# MAX-3LIN gap reductions from a fixed-gap projection-game reduction

Rao's Corollary 6 starts from a verifier with a fixed soundness gap and then applies parallel
repetition.  This module does the same for this library's weighted MAX-3LIN target: a reduction
from a decision problem to projection games with completeness `1 - β` and soundness `1 - ε`
(`SourceProjectionGameFixedGapCertificate`) is composed with `n`-fold parallel repetition and
the folded Håstad verifier, using Rao's Theorem 4 (which holds for every `n`), to give a MAX-3LIN
gap reduction with completeness `1 - κ` and soundness `1/2 + δ`
(`SourceWeightedMax3LINFixedGapTheorem`).  The `QuerySoundness` versions start from soundness
`1 - ε/q`, the soundness of the projection game obtained from a `q`-query verifier of soundness
`1 - ε`, and state the Rao hypothesis in the form `(1 - ε/(2q))^(α'εn/q)` of Rao's Corollary 6.
-/

namespace PCP.Hastad

noncomputable section

section

open Games.Rao

universe u w

namespace ProjectionGameBundle

/-- The weighted MAX-3LIN instance obtained from a bundled projection game by `n`-fold parallel
repetition followed by the folded Håstad reduction with noise `ρ`. -/
def repeatedFoldedMax3Lin
    (P : ProjectionGameBundle.{u}) (n : ℕ) (ρ : NNReal) (hρ : ρ ≤ 1) :
    WeightedMax3LinBundle.{u} where
  Var := FoldedQueryVar (Fin n → P.X) (Fin n → P.Y) (Fin n → P.A) (Fin n → P.B)
  varFintype := inferInstance
  I := Hastad.foldedMax3Lin (P.G.parallelRepeat n) ρ hρ

@[simp]
theorem repeatedFoldedMax3Lin_bitValue
    (P : ProjectionGameBundle.{u}) (n : ℕ) (ρ : NNReal) (hρ : ρ ≤ 1) :
    (P.repeatedFoldedMax3Lin n ρ hρ).bitValue =
      (Hastad.foldedMax3Lin (P.G.parallelRepeat n) ρ hρ).bitValue :=
  rfl

end ProjectionGameBundle

/-- A reduction from a decision problem `(Source, IsYes)` to projection games with a fixed gap:
YES instances map to games of value at least `1 - β` (`completeness`) and NO instances to games of
value at most `1 - ε` (`soundness`).  After `n` repetitions the YES value is at least
`(1 - β)^n`, and Rao's Theorem 4 bounds the NO value. -/
structure SourceProjectionGameFixedGapCertificate
    (Source : Type w) (IsYes : Source → Prop) (β ε : ℝ) where
  reduce : Source → ProjectionGameBundle.{u}
  completeness :
    ∀ φ : Source,
      IsYes φ → 1 - β ≤ (reduce φ).value
  soundness :
    ∀ φ : Source,
      ¬ IsYes φ → (reduce φ).value ≤ 1 - ε

namespace SourceProjectionGameFixedGapCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/-- The MAX-3LIN gap reduction obtained from a fixed-gap projection-game reduction by `n`-fold
repetition and the folded Håstad verifier, with the integral Theorem 4 exponent.  It has
completeness `1 - κ` and soundness `1/2 + δ`, provided `0 < ρ ≤ 1/2`, Rao's bound
`(1 - ε/2)^⌊αεn⌋` is at most `ρδ²` (`houter`), and `1 - κ ≤ 1/2 + (1/2 - ρ)(1 - β)^n`
(`hcomp`). -/
def toWeightedMax3LINFixedGapTheorem4
    (H : SourceProjectionGameFixedGapCertificate.{u, w} Source IsYes β ε)
    (n : ℕ)
    {κ δ : ℝ}
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hβnonneg : 0 ≤ 1 - β)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε)
    (houter :
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤
        (ρ : ℝ) * δ ^ 2)
    (hcomp :
      1 - κ ≤ 1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - β) ^ n) :
    SourceWeightedMax3LINFixedGapTheorem.{u, w} Source IsYes κ δ where
  reduce := fun φ => (H.reduce φ).repeatedFoldedMax3Lin n ρ hρ
  completenessValue := by
    intro φ hyes
    change
      1 - κ ≤
        (Hastad.foldedMax3Lin ((H.reduce φ).G.parallelRepeat n) ρ hρ).bitValue
    let P := H.reduce φ
    change 1 - κ ≤ (Hastad.foldedMax3Lin (P.G.parallelRepeat n) ρ hρ).bitValue
    have hyes_outer : 1 - β ≤ P.G.value :=
      H.completeness φ hyes
    exact hcomp.trans
      (foldedMax3Lin_parallelRepeat_bitValue_ge_repeated_completeness
        P.G ρ hρ hρhalf hβnonneg hyes_outer)
  soundnessValue := by
    intro φ hno
    change
      (Hastad.foldedMax3Lin ((H.reduce φ).G.parallelRepeat n) ρ hρ).bitValue ≤
        1 / 2 + δ
    let P := H.reduce φ
    change (Hastad.foldedMax3Lin (P.G.parallelRepeat n) ρ hρ).bitValue ≤ 1 / 2 + δ
    have hgap := foldedMax3Lin_parallelRepeat_bitGap_correct_theorem4
      P.G ρ hρ hρpos hρhalf hδ hε0 houter
    exact hgap.2 (H.soundness φ hno)

/-- `toWeightedMax3LINFixedGapTheorem4` with the real-exponent form of Rao's Theorem 4:
`houter` is `(1 - ε/2)^(α'εn) ≤ ρδ²` with `α' = raoTheorem4RealAlpha`. -/
def toWeightedMax3LINFixedGapTheorem4RealExp
    (H : SourceProjectionGameFixedGapCertificate.{u, w} Source IsYes β ε)
    (n : ℕ)
    {κ δ : ℝ}
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hβnonneg : 0 ≤ 1 - β)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε)
    (houter :
      (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) ≤
        (ρ : ℝ) * δ ^ 2)
    (hcomp :
      1 - κ ≤ 1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - β) ^ n) :
    SourceWeightedMax3LINFixedGapTheorem.{u, w} Source IsYes κ δ where
  reduce := fun φ => (H.reduce φ).repeatedFoldedMax3Lin n ρ hρ
  completenessValue := by
    intro φ hyes
    change
      1 - κ ≤
        (Hastad.foldedMax3Lin ((H.reduce φ).G.parallelRepeat n) ρ hρ).bitValue
    let P := H.reduce φ
    change 1 - κ ≤ (Hastad.foldedMax3Lin (P.G.parallelRepeat n) ρ hρ).bitValue
    have hyes_outer : 1 - β ≤ P.G.value :=
      H.completeness φ hyes
    exact hcomp.trans
      (foldedMax3Lin_parallelRepeat_bitValue_ge_repeated_completeness
        P.G ρ hρ hρhalf hβnonneg hyes_outer)
  soundnessValue := by
    intro φ hno
    change
      (Hastad.foldedMax3Lin ((H.reduce φ).G.parallelRepeat n) ρ hρ).bitValue ≤
        1 / 2 + δ
    let P := H.reduce φ
    change (Hastad.foldedMax3Lin (P.G.parallelRepeat n) ρ hρ).bitValue ≤ 1 / 2 + δ
    have hgap := foldedMax3Lin_parallelRepeat_bitGap_correct_theorem4_real_exp
      P.G ρ hρ hρpos hρhalf hδ hε0 houter
    exact hgap.2 (H.soundness φ hno)

/-- `toWeightedMax3LINFixedGapTheorem4` with the sharper real-exponent form of Rao's Theorem 4
(`Games.Rao.Theorem4Sharp`): `houter` is `(1 - ε/2)^(α'εn) ≤ ρδ²` with
`α' = raoTheorem4SharpRealAlpha`. -/
def toWeightedMax3LINFixedGapTheorem4SharpRealExp
    (H : SourceProjectionGameFixedGapCertificate.{u, w} Source IsYes β ε)
    (n : ℕ)
    {κ δ : ℝ}
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hβnonneg : 0 ≤ 1 - β)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε)
    (houter :
      (1 - ε / 2) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) ≤
        (ρ : ℝ) * δ ^ 2)
    (hcomp :
      1 - κ ≤ 1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - β) ^ n) :
    SourceWeightedMax3LINFixedGapTheorem.{u, w} Source IsYes κ δ where
  reduce := fun φ => (H.reduce φ).repeatedFoldedMax3Lin n ρ hρ
  completenessValue := by
    intro φ hyes
    change
      1 - κ ≤
        (Hastad.foldedMax3Lin ((H.reduce φ).G.parallelRepeat n) ρ hρ).bitValue
    let P := H.reduce φ
    change 1 - κ ≤ (Hastad.foldedMax3Lin (P.G.parallelRepeat n) ρ hρ).bitValue
    have hyes_outer : 1 - β ≤ P.G.value :=
      H.completeness φ hyes
    exact hcomp.trans
      (foldedMax3Lin_parallelRepeat_bitValue_ge_repeated_completeness
        P.G ρ hρ hρhalf hβnonneg hyes_outer)
  soundnessValue := by
    intro φ hno
    change
      (Hastad.foldedMax3Lin ((H.reduce φ).G.parallelRepeat n) ρ hρ).bitValue ≤
        1 / 2 + δ
    let P := H.reduce φ
    change (Hastad.foldedMax3Lin (P.G.parallelRepeat n) ρ hρ).bitValue ≤ 1 / 2 + δ
    have hgap := foldedMax3Lin_parallelRepeat_bitGap_correct_theorem4_sharp_real_exp
      P.G ρ hρ hρpos hρhalf hδ hε0 houter
    exact hgap.2 (H.soundness φ hno)

/-- For `0 < ε ≤ 1`, `ρ > 0` and `δ > 0` there is `n` with `(1 - ε/2)^(α'εn) ≤ ρδ²`
(`α' = raoTheorem4RealAlpha`). -/
theorem exists_repetition_count_for_hastad_outer_theorem4_real_exp
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) ≤ ρ * δ ^ 2 :=
  exists_raoTheorem4_real_repetition_count_for_hastad_outer hε0 hε1 hρ0 hδ0

/-- For `0 < ε`, `0 < q` with `ε/q ≤ 1`, `ρ > 0` and `δ > 0` there is `n` with
`(1 - ε/(2q))^(α'εn/q) ≤ ρδ²` (`α' = raoTheorem4RealAlpha`), the form of Rao's Corollary 6 for a
`q`-query verifier. -/
theorem exists_repetition_count_for_hastad_outer_theorem4_query_conservative
    {ε q ρ δ : ℝ}
    (hε0 : 0 < ε) (hq0 : 0 < q) (hεq1 : ε / q ≤ 1)
    (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / (2 * q)) ^ (raoTheorem4RealAlpha * ε * (n : ℝ) / q) ≤
        ρ * δ ^ 2 := by
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hεq0 : 0 < ε / q := by
    positivity
  rcases exists_repetition_count_for_hastad_outer_theorem4_real_exp
      hεq0 hεq1 hρ0 hδ0 with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  simpa [RaoCorollary6.soundnessBase_query_eq hqne,
    RaoCorollary6.realExponent_query_eq n hqne]
    using hn

/-- For `0 < ε ≤ 1`, `ρ > 0` and `δ > 0` there is `n` with `(1 - ε/2)^(α'εn) ≤ ρδ²`
(`α' = raoTheorem4SharpRealAlpha`). -/
theorem exists_repetition_count_for_hastad_outer_theorem4_sharp_real_exp
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / 2) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) ≤ ρ * δ ^ 2 :=
  exists_raoTheorem4Sharp_real_repetition_count_for_hastad_outer hε0 hε1 hρ0 hδ0

/-- For `0 < ε`, `0 < q` with `ε/q ≤ 1`, `ρ > 0` and `δ > 0` there is `n` with
`(1 - ε/(2q))^(α'εn/q) ≤ ρδ²` (`α' = raoTheorem4SharpRealAlpha`), the form of Rao's Corollary 6
for a `q`-query verifier. -/
theorem exists_repetition_count_for_hastad_outer_theorem4_query
    {ε q ρ δ : ℝ}
    (hε0 : 0 < ε) (hq0 : 0 < q) (hεq1 : ε / q ≤ 1)
    (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / (2 * q)) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ) / q) ≤
        ρ * δ ^ 2 := by
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hεq0 : 0 < ε / q := by
    positivity
  rcases exists_repetition_count_for_hastad_outer_theorem4_sharp_real_exp
      hεq0 hεq1 hρ0 hδ0 with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  simpa [RaoCorollary6.soundnessBase_query_eq hqne,
    RaoCorollary6.sharpRealExponent_query_eq n hqne]
    using hn

/-
The two `QuerySoundness` compositions below differ in the Rao constant:
`toWeightedMax3LINFixedGapTheorem4QuerySoundness` uses the sharper real-exponent Theorem 4,
`toWeightedMax3LINFixedGapTheorem4QuerySoundnessConservative` the original one.
-/

/-- The fixed-gap composition for a projection-game reduction of soundness `1 - ε/q` (as obtained
from a `q`-query verifier of soundness `1 - ε`), with the real-exponent Theorem 4 constant
`raoTheorem4RealAlpha`: the Rao hypothesis takes the form `(1 - ε/(2q))^(α'εn/q) ≤ ρδ²` of Rao's
Corollary 6. -/
def toWeightedMax3LINFixedGapTheorem4QuerySoundnessConservative
    (H : SourceProjectionGameFixedGapCertificate.{u, w} Source IsYes β (ε / q))
    (n : ℕ)
    {κ δ : ℝ}
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hβnonneg : 0 ≤ 1 - β)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε) (hq0 : 0 < q)
    (houter :
      (1 - ε / (2 * q)) ^ (raoTheorem4RealAlpha * ε * (n : ℝ) / q) ≤
        (ρ : ℝ) * δ ^ 2)
    (hcomp :
      1 - κ ≤ 1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - β) ^ n) :
    SourceWeightedMax3LINFixedGapTheorem.{u, w} Source IsYes κ δ := by
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hεq0 : 0 < ε / q := by
    positivity
  refine
    SourceProjectionGameFixedGapCertificate.toWeightedMax3LINFixedGapTheorem4RealExp
      H n ρ hρ hρpos hρhalf hβnonneg hδ hεq0 ?_ hcomp
  simpa [RaoCorollary6.soundnessBase_query_eq hqne,
    RaoCorollary6.realExponent_query_eq n hqne]
    using houter

/-- `toWeightedMax3LINFixedGapTheorem4QuerySoundnessConservative` with the sharper constant
`raoTheorem4SharpRealAlpha`. -/
def toWeightedMax3LINFixedGapTheorem4QuerySoundness
    (H : SourceProjectionGameFixedGapCertificate.{u, w} Source IsYes β (ε / q))
    (n : ℕ)
    {κ δ : ℝ}
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hβnonneg : 0 ≤ 1 - β)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε) (hq0 : 0 < q)
    (houter :
      (1 - ε / (2 * q)) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ) / q) ≤
        (ρ : ℝ) * δ ^ 2)
    (hcomp :
      1 - κ ≤ 1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - β) ^ n) :
    SourceWeightedMax3LINFixedGapTheorem.{u, w} Source IsYes κ δ := by
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hεq0 : 0 < ε / q := by
    positivity
  refine
    SourceProjectionGameFixedGapCertificate.toWeightedMax3LINFixedGapTheorem4SharpRealExp
      H n ρ hρ hρpos hρhalf hβnonneg hδ hεq0 ?_ hcomp
  simpa [RaoCorollary6.soundnessBase_query_eq hqne,
    RaoCorollary6.sharpRealExponent_query_eq n hqne]
    using houter

/-- For `0 < ε ≤ 1`, `ρ > 0` and `δ > 0` there is `n` with `(1 - ε/2)^⌊αεn⌋ ≤ ρδ²`
(`α = raoTheorem4Alpha`). -/
theorem exists_repetition_count_for_hastad_outer_theorem4
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤ ρ * δ ^ 2 :=
  exists_raoTheorem4_repetition_count_for_hastad_outer hε0 hε1 hρ0 hδ0

end SourceProjectionGameFixedGapCertificate

end

end

end PCP.Hastad
