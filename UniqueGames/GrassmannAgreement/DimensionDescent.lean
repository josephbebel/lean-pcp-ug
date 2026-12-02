import UniqueGames.GrassmannAgreement.Plurality

/-!
# Abstract dimension-descent inequalities

One step of Grassmann dimension descent has two ingredients:

1. plurality decoding together with incidence regularity gives local consistency on two faces
   of one patch (`local_consistency_mass_ge_pair_agreement_sq_of_regular_plurality`);
2. a diagonal decomposition of that local consistency mass converts it into pair agreement one
   dimension lower (`pairAgreement_descend_of_consistency_decomposition`).

This file proves both for abstract finite families of faces and patches, combines them
(`pairAgreement_descend_of_regular_plurality`, with variants in the clipped form `descentAlpha`
and with a factor-two loss), and proves the averaging bound `agreementCore_of_pairAgreement`.  The
Grassmann incidence regularity and diagonal-counting facts enter as hypotheses; their
Grassmann instances are in `UniqueGames.GrassmannAgreement.Concrete.Basic`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

/--
Local consistency after plurality decoding.  If the pair agreement is at least `θ ≥ 0`,
`plurality` maximizes the face value mass at every face (`hmax`), the incidence identity `hswap`
holds, and two good faces of a patch are always consistent (`hgood`), then two independent
uniform faces of a uniform patch are consistent with probability at least `θ²`.

`PatchOver` is the "face first, then a containing patch" sampler used for pair agreement;
`FaceUnder` is the "patch first, then a contained face" sampler used for local consistency.
The identity `hswap` equates the two ways of sampling an incidence; it holds when both fibers
have constant size (`finite_incidence_swap_of_regular`).
-/
theorem local_consistency_mass_ge_pair_agreement_sq_of_regular_plurality
    {Face Patch : Type*} [Fintype Face] [Nonempty Face] [Fintype Patch] [Nonempty Patch]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)] [∀ S, Nonempty (PatchOver S)]
    (FaceUnder : Patch → Type*) [∀ W, Fintype (FaceUnder W)] [∀ W, Nonempty (FaceUnder W)]
    (Value : Face → Type*) [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (plurality : ∀ S, Value S)
    (Good : ∀ W, FaceUnder W → Prop)
    [∀ W S, Decidable (Good W S)]
    (Consistent : ∀ W, FaceUnder W → FaceUnder W → Prop)
    [∀ W S T, Decidable (Consistent W S T)]
    {θ : ℝ}
    (hθ0 : 0 ≤ θ)
    (hpair : θ ≤ dependentPairAgreement PatchOver Value val)
    (hmax :
      ∀ S (v : Value S),
        faceValueMass PatchOver Value val S v ≤
          faceValueMass PatchOver Value val S (plurality S))
    (hswap :
      dependentIncidenceAgreement PatchOver Value val plurality =
        Probability.avg (fun W : Patch => incidenceDensity FaceUnder Good W))
    (hgood :
      ∀ W (S T : FaceUnder W), Good W S → Good W T → Consistent W S T) :
    θ ^ 2 ≤
      Probability.avg (fun W : Patch =>
        Probability.avg (fun S : FaceUnder W =>
          Probability.avg (fun T : FaceUnder W =>
            if Consistent W S T then (1 : ℝ) else 0))) := by
  have hpair_to_incidence :
      dependentPairAgreement PatchOver Value val ≤
        dependentIncidenceAgreement PatchOver Value val plurality :=
    plurality_incidence_agreement_ge_pair_agreement_of_max
      PatchOver Value val plurality hmax
  have hinc :
      θ ≤ Probability.avg (fun W : Patch => incidenceDensity FaceUnder Good W) := by
    rw [← hswap]
    exact le_trans hpair hpair_to_incidence
  exact finite_incidence_consistency_mass_ge_incidence_sq
    FaceUnder Good Consistent hθ0 hinc hgood

/--
The algebraic step of one-step dimension descent: if `α² ≤ localConsistencyMass ≤
diag + (1 − diag) · lowerPairAgreement` and `diag < 1`, then
`(α² − diag)/(1 − diag) ≤ lowerPairAgreement`.

In the Grassmann case, `diag` is the probability that two independent uniform hyperplanes of a
`k`-patch coincide, `localConsistencyMass` is sampled by choosing a `k`-patch and two of its
hyperplanes, and `lowerPairAgreement` is the pair agreement on `(k−1)`-patches.
-/
theorem pairAgreement_descend_of_consistency_decomposition
    {α diag localConsistencyMass lowerPairAgreement : ℝ}
    (hdiag_lt_one : diag < 1)
    (hlocal : α ^ 2 ≤ localConsistencyMass)
    (hdecomp :
      localConsistencyMass ≤ diag + (1 - diag) * lowerPairAgreement) :
    (α ^ 2 - diag) / (1 - diag) ≤ lowerPairAgreement := by
  have hden_pos : 0 < 1 - diag := by
    linarith
  rw [div_le_iff₀ hden_pos]
  nlinarith

/--
If `0 ≤ diag ≤ α²/2`, `diag < 1` and `(α² − diag)/(1 − diag) ≤ lowerPairAgreement`, then
`α²/2 ≤ lowerPairAgreement`.
-/
theorem pairAgreement_descend_half_of_diag_le
    {α diag lowerPairAgreement : ℝ}
    (hdiag_nonneg : 0 ≤ diag)
    (hdiag_lt_one : diag < 1)
    (hdiag_le : diag ≤ α ^ 2 / 2)
    (hdescend :
      (α ^ 2 - diag) / (1 - diag) ≤ lowerPairAgreement) :
    α ^ 2 / 2 ≤ lowerPairAgreement := by
  have hden_pos : 0 < 1 - diag := by
    linarith
  have hfirst :
      α ^ 2 / 2 ≤ (α ^ 2 - diag) / (1 - diag) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith [sq_nonneg α]
  exact le_trans hfirst hdescend

/--
The one-step descent bound clipped at zero, `max 0 ((α² − Δ)/(1 − Δ))`; iterated, it gives the
recursion `α_{j-1} = max 0 ((α_j² − Δ_j)/(1 − Δ_j))`.
-/
def descentAlpha (diag α : ℝ) : ℝ :=
  max 0 ((α ^ 2 - diag) / (1 - diag))

lemma descentAlpha_nonneg (diag α : ℝ) :
    0 ≤ descentAlpha diag α := by
  unfold descentAlpha
  exact le_max_left _ _

lemma descentAlpha_le_of_descend
    {diag α lowerPairAgreement : ℝ}
    (hlower_nonneg : 0 ≤ lowerPairAgreement)
    (hdescend : (α ^ 2 - diag) / (1 - diag) ≤ lowerPairAgreement) :
    descentAlpha diag α ≤ lowerPairAgreement := by
  unfold descentAlpha
  exact max_le hlower_nonneg hdescend

lemma half_le_descentAlpha_of_diag_le
    {diag α : ℝ}
    (hdiag_nonneg : 0 ≤ diag)
    (hdiag_lt_one : diag < 1)
    (hdiag_le : diag ≤ α ^ 2 / 2) :
    α ^ 2 / 2 ≤ descentAlpha diag α := by
  unfold descentAlpha
  apply le_max_of_le_right
  have hden_pos : 0 < 1 - diag := by
    linarith
  rw [le_div_iff₀ hden_pos]
  nlinarith [sq_nonneg α]

/--
Abstract dimension descent: under the hypotheses of
`local_consistency_mass_ge_pair_agreement_sq_of_regular_plurality` and the diagonal decomposition
`hdecomp`, pair agreement `θ` gives `(θ² − diag)/(1 − diag) ≤ lowerPairAgreement`.
-/
theorem pairAgreement_descend_of_regular_plurality
    {Face Patch : Type*} [Fintype Face] [Nonempty Face] [Fintype Patch] [Nonempty Patch]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)] [∀ S, Nonempty (PatchOver S)]
    (FaceUnder : Patch → Type*) [∀ W, Fintype (FaceUnder W)] [∀ W, Nonempty (FaceUnder W)]
    (Value : Face → Type*) [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (plurality : ∀ S, Value S)
    (Good : ∀ W, FaceUnder W → Prop)
    [∀ W S, Decidable (Good W S)]
    (Consistent : ∀ W, FaceUnder W → FaceUnder W → Prop)
    [∀ W S T, Decidable (Consistent W S T)]
    {θ diag lowerPairAgreement : ℝ}
    (hθ0 : 0 ≤ θ)
    (hdiag_lt_one : diag < 1)
    (hpair : θ ≤ dependentPairAgreement PatchOver Value val)
    (hmax :
      ∀ S (v : Value S),
        faceValueMass PatchOver Value val S v ≤
          faceValueMass PatchOver Value val S (plurality S))
    (hswap :
      dependentIncidenceAgreement PatchOver Value val plurality =
        Probability.avg (fun W : Patch => incidenceDensity FaceUnder Good W))
    (hgood :
      ∀ W (S T : FaceUnder W), Good W S → Good W T → Consistent W S T)
    (hdecomp :
      Probability.avg (fun W : Patch =>
        Probability.avg (fun S : FaceUnder W =>
          Probability.avg (fun T : FaceUnder W =>
            if Consistent W S T then (1 : ℝ) else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    (θ ^ 2 - diag) / (1 - diag) ≤ lowerPairAgreement := by
  have hlocal :
      θ ^ 2 ≤
        Probability.avg (fun W : Patch =>
          Probability.avg (fun S : FaceUnder W =>
            Probability.avg (fun T : FaceUnder W =>
              if Consistent W S T then (1 : ℝ) else 0))) :=
    local_consistency_mass_ge_pair_agreement_sq_of_regular_plurality
      PatchOver FaceUnder Value val plurality Good Consistent
      hθ0 hpair hmax hswap hgood
  exact pairAgreement_descend_of_consistency_decomposition hdiag_lt_one hlocal hdecomp

/--
Abstract dimension descent in the clipped form `descentAlpha diag θ ≤ lowerPairAgreement` (assuming
`0 ≤ lowerPairAgreement`), used when iterating.
-/
theorem descentAlpha_le_pairAgreement_of_regular_plurality
    {Face Patch : Type*} [Fintype Face] [Nonempty Face] [Fintype Patch] [Nonempty Patch]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)] [∀ S, Nonempty (PatchOver S)]
    (FaceUnder : Patch → Type*) [∀ W, Fintype (FaceUnder W)] [∀ W, Nonempty (FaceUnder W)]
    (Value : Face → Type*) [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (plurality : ∀ S, Value S)
    (Good : ∀ W, FaceUnder W → Prop)
    [∀ W S, Decidable (Good W S)]
    (Consistent : ∀ W, FaceUnder W → FaceUnder W → Prop)
    [∀ W S T, Decidable (Consistent W S T)]
    {θ diag lowerPairAgreement : ℝ}
    (hlower_nonneg : 0 ≤ lowerPairAgreement)
    (hθ0 : 0 ≤ θ)
    (hdiag_lt_one : diag < 1)
    (hpair : θ ≤ dependentPairAgreement PatchOver Value val)
    (hmax :
      ∀ S (v : Value S),
        faceValueMass PatchOver Value val S v ≤
          faceValueMass PatchOver Value val S (plurality S))
    (hswap :
      dependentIncidenceAgreement PatchOver Value val plurality =
        Probability.avg (fun W : Patch => incidenceDensity FaceUnder Good W))
    (hgood :
      ∀ W (S T : FaceUnder W), Good W S → Good W T → Consistent W S T)
    (hdecomp :
      Probability.avg (fun W : Patch =>
        Probability.avg (fun S : FaceUnder W =>
          Probability.avg (fun T : FaceUnder W =>
            if Consistent W S T then (1 : ℝ) else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    descentAlpha diag θ ≤ lowerPairAgreement := by
  have hdescend :
      (θ ^ 2 - diag) / (1 - diag) ≤ lowerPairAgreement :=
    pairAgreement_descend_of_regular_plurality
      PatchOver FaceUnder Value val plurality Good Consistent
      hθ0 hdiag_lt_one hpair hmax hswap hgood hdecomp
  exact descentAlpha_le_of_descend hlower_nonneg hdescend

/--
Abstract dimension descent losing a factor two: under the hypotheses of
`pairAgreement_descend_of_regular_plurality`, if also `0 ≤ diag ≤ θ²/2`, then
`θ²/2 ≤ lowerPairAgreement`.
-/
theorem pairAgreement_descend_half_of_regular_plurality
    {Face Patch : Type*} [Fintype Face] [Nonempty Face] [Fintype Patch] [Nonempty Patch]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)] [∀ S, Nonempty (PatchOver S)]
    (FaceUnder : Patch → Type*) [∀ W, Fintype (FaceUnder W)] [∀ W, Nonempty (FaceUnder W)]
    (Value : Face → Type*) [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (plurality : ∀ S, Value S)
    (Good : ∀ W, FaceUnder W → Prop)
    [∀ W S, Decidable (Good W S)]
    (Consistent : ∀ W, FaceUnder W → FaceUnder W → Prop)
    [∀ W S T, Decidable (Consistent W S T)]
    {θ diag lowerPairAgreement : ℝ}
    (hθ0 : 0 ≤ θ)
    (hdiag_nonneg : 0 ≤ diag)
    (hdiag_lt_one : diag < 1)
    (hdiag_le : diag ≤ θ ^ 2 / 2)
    (hpair : θ ≤ dependentPairAgreement PatchOver Value val)
    (hmax :
      ∀ S (v : Value S),
        faceValueMass PatchOver Value val S v ≤
          faceValueMass PatchOver Value val S (plurality S))
    (hswap :
      dependentIncidenceAgreement PatchOver Value val plurality =
        Probability.avg (fun W : Patch => incidenceDensity FaceUnder Good W))
    (hgood :
      ∀ W (S T : FaceUnder W), Good W S → Good W T → Consistent W S T)
    (hdecomp :
      Probability.avg (fun W : Patch =>
        Probability.avg (fun S : FaceUnder W =>
          Probability.avg (fun T : FaceUnder W =>
            if Consistent W S T then (1 : ℝ) else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    θ ^ 2 / 2 ≤ lowerPairAgreement := by
  have hdescend :
      (θ ^ 2 - diag) / (1 - diag) ≤ lowerPairAgreement :=
    pairAgreement_descend_of_regular_plurality
      PatchOver FaceUnder Value val plurality Good Consistent
      hθ0 hdiag_lt_one hpair hmax hswap hgood hdecomp
  exact pairAgreement_descend_half_of_diag_le
    hdiag_nonneg hdiag_lt_one hdiag_le hdescend

/--
Agreement-core extraction: if the average local agreement degree is at least `β > 0`, then
patches with local agreement degree at least `β / 2` have mass at least `β / 2`.
-/
theorem agreementCore_of_pairAgreement
    {Patch : Type*} [Fintype Patch] [Nonempty Patch]
    (Neighbor : Patch → Type*) [∀ W, Fintype (Neighbor W)] [∀ W, Nonempty (Neighbor W)]
    (Agree : ∀ W, Neighbor W → Prop) [∀ W N, Decidable (Agree W N)]
    {β : ℝ}
    (hβ0 : 0 < β)
    (hpair :
      β ≤ Probability.avg (fun W : Patch => incidenceDensity Neighbor Agree W)) :
    β / 2 ≤
      Probability.avg (fun W : Patch =>
        if β / 2 ≤ incidenceDensity Neighbor Agree W then (1 : ℝ) else 0) :=
  finite_incidence_many_patches_have_many_good_faces Neighbor Agree hβ0 hpair

end GrassmannAgreement

end

end
end UniqueGames
