import Slice.LowDegreeTest.Lemma62.Claim67Restriction

/-!
# Supports of the Claim 6.7 restriction

This module applies Lemma 6.8 of TR26-152 to the ordered fixed-endpoint restriction of the
canonical mixed ballot polynomial: every monomial support of the restricted polynomial is a union
of a head support and an Anstee–Rónyai–Sali (ARS02) basis support on the residual slice.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The image of a source support under the variable map of the Claim 6.7 restriction
(`claim67_fixedEndpointSourceVariableMap`), dropping the variables fixed by `pset` and `qset`. -/
noncomputable def claim67_fixedEndpointMappedSupport
    {n₁ n₀ M : ℕ}
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (S : Finset (SourceVariable n₁ n₀)) :
    Finset (MixedSliceVariable n₁ M) :=
  S.filterMap
    (claim67_fixedEndpointSourceVariableMap pset qset hdisjoint hcard)
    (claim67_fixedEndpointSourceVariableMap_injective
      pset qset hdisjoint hcard)

lemma claim67_fixedEndpointMappedSupport_mixedSourceSupport
    {n₁ n₀ M : ℕ}
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (A : Finset (Fin n₁)) (T : ars02Supports (2 * n₀) n₀) :
    claim67_fixedEndpointMappedSupport pset qset hdisjoint hcard
        (mixedSourceSupport A T) =
      A.image (fun i => (Sum.inl i : MixedSliceVariable n₁ M)) ∪
        (reindexSupport (fixedEndpointResidual pset qset)
          (T.1 \ pset) hcard).image
            (fun i => (Sum.inr i : MixedSliceVariable n₁ M)) := by
  classical
  ext w
  cases w with
  | inl a =>
      simp [claim67_fixedEndpointMappedSupport,
        claim67_fixedEndpointSourceVariableMap, mixedSourceSupport,
        reindexSupport]
  | inr m =>
      simp [claim67_fixedEndpointMappedSupport,
        claim67_fixedEndpointSourceVariableMap, mixedSourceSupport,
        reindexSupport]
      constructor
      · rintro ⟨b, hbT, hbR, hbm⟩
        have hsub := congrArg
          ((fixedEndpointResidual pset qset).orderIsoOfFin hcard) hbm
        have hbeq :
            b = (fixedEndpointResidual pset qset).orderEmbOfFin hcard m := by
          simpa using congrArg Subtype.val hsub
        constructor
        · rw [← hbeq]
          exact hbT
        · rw [← hbeq]
          have hbnot : b ∉ pset ∪ qset := by
            simpa [fixedEndpointResidual] using hbR
          exact fun hbp => hbnot (Finset.mem_union_left qset hbp)
      · rintro ⟨hmT, hmP⟩
        have hmR :
            (fixedEndpointResidual pset qset).orderEmbOfFin hcard m ∈
              fixedEndpointResidual pset qset :=
          Finset.orderEmbOfFin_mem _ hcard m
        refine ⟨(fixedEndpointResidual pset qset).orderEmbOfFin hcard m,
          hmT, hmR, ?_⟩
        have harg :
            (⟨(fixedEndpointResidual pset qset).orderEmbOfFin hcard m,
                hmR⟩ : fixedEndpointResidual pset qset) =
              (fixedEndpointResidual pset qset).orderIsoOfFin hcard m := by
          apply Subtype.ext
          rfl
        rw [harg]
        exact ((fixedEndpointResidual pset qset).orderIsoOfFin
          hcard).symm_apply_apply m

/-- Suppose `p` has degree at most `d`, every coordinate outside the residual set
`fixedEndpointResidual pset qset` is less than `2 * n₀ - 2 * d`, and `d ≤ k`, `d ≤ M - k`. Then
every monomial support of the fixed-endpoint restriction of the canonical mixed ballot
polynomial of `p` has the form `A ∪ U`, with `A` a set of head variables and `U` an ARS02 basis
support in `ars02Supports M k`. This is the polynomial-level support-survival step of TR26-152, Lemma 6.8, used in Claim 6.7. -/
theorem claim67_fixedEndpointSourceSubstitutePolynomial_basis_supported
    {n₁ n₀ M k d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (h2d : 2 * d ≤ 2 * n₀)
    (hdeleted : ∀ i ∈ (fixedEndpointResidual pset qset)ᶜ,
      i.val < 2 * n₀ - 2 * d)
    (hdK : d ≤ k) (hdMK : d ≤ M - k)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) :
    ∀ t ∈ (claim67_fixedEndpointSourceSubstitutePolynomial
      pset qset hdisjoint hcard
      (mixedBallotPolynomial hN
        (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y)))).terms,
      ∃ (A : Finset (Fin n₁)) (U : ars02Supports M k),
        t.2 =
          A.image (fun i => (Sum.inl i : MixedSliceVariable n₁ M)) ∪
            U.1.image (fun i => (Sum.inr i : MixedSliceVariable n₁ M)) := by
  classical
  intro t ht
  change t ∈ (mixedBallotPolynomial hN
    (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y))).terms.flatMap
      (claim67_fixedEndpointSourceSubstituteTerm
        pset qset hdisjoint hcard) at ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  change u ∈
    ((Finset.univ : Finset
      (Finset (Fin n₁) × ars02Supports (2 * n₀) n₀)).filter
        (fun AT => mixedCoefficient hN
          (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y))
          AT.1 AT.2 ≠ 0)).toList.map
      (fun AT =>
        (mixedCoefficient hN
          (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y))
          AT.1 AT.2, mixedSourceSupport AT.1 AT.2)) at hu
  rcases List.mem_map.mp hu with ⟨AT, hAT, rfl⟩
  have hATmem : AT ∈
      (Finset.univ : Finset
        (Finset (Fin n₁) × ars02Supports (2 * n₀) n₀)).filter
          (fun BT => mixedCoefficient hN
            (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y))
            BT.1 BT.2 ≠ 0) :=
    Finset.mem_toList.mp hAT
  have hcoeff : mixedCoefficient hN
      (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y))
      AT.1 AT.2 ≠ 0 :=
    (Finset.mem_filter.mp hATmem).2
  have hdegree : AT.1.card + AT.2.1.card ≤ d :=
    claim67_mixedCoefficient_supported_of_groupPolynomial
      hN p hp AT.1 AT.2 hcoeff
  dsimp [claim67_fixedEndpointSourceSubstituteTerm] at htu
  by_cases hfalse : ∃ v ∈ mixedSourceSupport AT.1 AT.2,
      claim67_fixedEndpointSourceVariableFalse qset v
  · simp only [hfalse, ↓reduceIte] at htu
    simp at htu
  · simp only [hfalse, ↓reduceIte] at htu
    rcases List.mem_singleton.mp htu with rfl
    have hTq : Disjoint AT.2.1 qset := by
      rw [Finset.disjoint_left]
      intro i hiT hiq
      apply hfalse
      refine ⟨Sum.inr i, ?_, ?_⟩
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, hiT, rfl⟩)
      · exact hiq
    have hTsub : AT.2.1 \ pset ⊆
        fixedEndpointResidual pset qset := by
      intro i hi
      have hiT : i ∈ AT.2.1 := (Finset.mem_sdiff.mp hi).1
      have hip : i ∉ pset := (Finset.mem_sdiff.mp hi).2
      have hiq : i ∉ qset := by
        intro hiq
        exact (Finset.disjoint_left.mp hTq) hiT hiq
      simp [fixedEndpointResidual, hip, hiq]
    have hTcard : (AT.2.1 \ pset).card ≤ d := by
      calc
        (AT.2.1 \ pset).card ≤ AT.2.1.card :=
          Finset.card_le_card Finset.sdiff_subset
        _ ≤ d := by omega
    have hTballot : suffixBallotCondition (AT.2.1 \ pset) := by
      apply suffixBallotCondition_mono Finset.sdiff_subset
      exact ((mem_ars02Supports_iff AT.2.1).mp AT.2.2).2
    have hsupport : ars02Support (n := M) (k := k)
        (reindexSupport (fixedEndpointResidual pset qset)
          (AT.2.1 \ pset) hcard) :=
      ars02Support_restrict_to_compl
        (fixedEndpointResidual pset qset) (AT.2.1 \ pset) hcard
        h2d hdeleted hTsub hTcard hTballot hdK hdMK
    let U : ars02Supports M k :=
      ⟨reindexSupport (fixedEndpointResidual pset qset)
        (AT.2.1 \ pset) hcard,
        (mem_ars02Supports_iff _).mpr hsupport⟩
    refine ⟨AT.1, U, ?_⟩
    exact claim67_fixedEndpointMappedSupport_mixedSourceSupport
      pset qset hdisjoint hcard AT.1 AT.2

end

end Slice.LowDegreeTest
