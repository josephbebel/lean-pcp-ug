import UniqueGames.KMS.Reduction
import UniqueGames.KMS.Transitive.Encoding
import UniqueGames.KMS.Encoding.ReductionMap

/-!
# The Khot–Minzer–Safra reduction, stated over a complexity model

`UniqueGames.KMS.Reduction.kms_main_hardness_of_regularGap3Lin` concludes a
`UniqueGames.DKKMS.GapReduces` into the 2-to-2 game target.  Because
`UniqueGames.DKKMS.gapReduces_of_degenerate` shows that such a conclusion can be discharged by a
constant-style map, it does not by itself express the main theorem of Khot–Minzer–Safra (KMS),
which asserts a polynomial-time reduction.  This file states the conclusion over the
`InstanceEncoding` `transitiveGameEncoding` of the 2-to-2 target (module
`UniqueGames.KMS.Transitive.Encoding`); the Independent Set and Vertex Cover statements are
stated the same way in `Hardness.IndependentSetPoly`.

* `KmsTwoToTwoHardnessPoly` requires a CSLib Frontier polynomial-time certificate;
* `kmsTwoToTwoHardness_of_poly` shows that it implies the `GapReduces` form;

`KmsTwoToTwoHardnessPoly` is proved, from regular `Gap3Lin` hardness and the Grassmann hypothesis,
in `UniqueGames.KMS.Reduction.kmsTwoToTwoHardnessPoly_of_regularGap3LinPoly`, using the
polynomial-time computability of `explicitKmsTargetGame`.
-/

namespace UniqueGames.KMS
namespace Reduction

open DKKMS
open Turing.MultiTapeTM

noncomputable section

/-- The KMS 2-to-2 hardness conclusion, in the polynomial-time model.

For every `j ≥ 1` and `δ > 0` there is an exponent `ell ≥ ellMin` such that the source promise
problem reduces by a CSLib Frontier polynomial-time map to the 2-to-2 game gap
problem `(JDeltaYes ell δ, JDeltaNo ell j δ)`.  The paper's "for sufficiently small `ε`" is not
an existential here: it is supplied by the source hardness hypothesis
`RegularGap3LinHardnessPoly`, which quantifies `∀ ε > 0` and is instantiated at a suitable `ε`
inside the proof of `kmsTwoToTwoHardnessPoly_of_regularGap3LinPoly`. -/
def KmsTwoToTwoHardnessPoly {S : Type*} (enc : S ↪ List Bool)
    (srcYes srcNo : S → Prop) (ellMin : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ ell : ℕ, ellMin ≤ ell ∧
      ∃ f : S → TransitiveGame.BundledGame,
        ComputableInPolyTime f enc transitiveGameEncoding.embedding ∧
        (∀ x, srcYes x → JDeltaYes ell δ (f x)) ∧
        (∀ x, srcNo x → JDeltaNo ell j δ (f x))

/-- The polynomial-time form implies the form concluded by
`kms_main_hardness_of_regularGap3Lin`, so strengthening the statement loses nothing. -/
theorem kmsTwoToTwoHardness_of_poly {S : Type*} {enc : S ↪ List Bool}
    {srcYes srcNo : S → Prop} {ellMin : ℕ}
    (h : KmsTwoToTwoHardnessPoly enc srcYes srcNo ellMin) :
    ∀ j : ℕ, 1 ≤ j → ∀ δ : ℝ, 0 < δ →
      ∃ ell : ℕ, ellMin ≤ ell ∧
        GapReduces srcYes srcNo
          (fun G => JDeltaYes ell δ G) (fun G => JDeltaNo ell j δ G) := by
  intro j hj δ hδ
  obtain ⟨ell, hell, f, _, hy, hn⟩ := h j hj δ hδ
  exact ⟨ell, hell, f, hy, hn⟩


end

end Reduction

namespace ComputationalEncoding

open DKKMS

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- The explicitly indexed KMS target game is computable in the source and target wire encodings. -/
theorem explicitKmsTargetGame_computableInPolyTime
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) :
    ComputableInPolyTime (explicitKmsTargetGame (m₀ := m₀) (ell := ell) (k := k) hell)
      bundledThreeLinInputEncoding.embedding transitiveGameEncoding.embedding := by
  have hwire : ComputableInPolyTime bundledThreeLinInputWire
      bundledThreeLinInputEncoding.embedding encBits :=
    (id' (encIn := bundledThreeLinInputEncoding.embedding)).of_enc_eq (fun _ => rfl)
  apply ((frontierKmsEncodedReductionMap_computableInPolyTime m₀ ell k).comp hwire).of_enc_eq
  intro I
  change transitiveGameEncoding.encode (explicitKmsTargetGame hell I) =
    frontierKmsEncodedReductionMap m₀ ell k (bundledThreeLinInputWire I)
  rw [frontierKmsEncodedReductionMap_on_source]
  exact (explicitKmsEncodedReductionMap_on_source_eq_encode (m₀ := m₀) (k := k) hell I).symm


end ComputationalEncoding

end UniqueGames.KMS
