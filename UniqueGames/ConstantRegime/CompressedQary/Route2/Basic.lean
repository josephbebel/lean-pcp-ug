import UniqueGames.ConstantRegime.CompressedQary.Incidence.TwoSidedStitching
import UniqueGames.ConstantRegime.CompressedQary.Local.CrossDecoder

/-!
# Route-2 incidence cross layer

This file packages the pieces needed by the q=2 Route-2 plan without touching the large
incidence/stitching files:

* a generic alignment lemma from a concrete `Games.Unique.UG` to a local compressed value, with the
  remaining pointwise deterministic-expansion obligation stated explicitly;
* the folded local cross incidence decoder obtained from `UsefulLocalCrossPairDecoder`;
* route-2 constant-gap budget lemmas for the q=2-style half-baseline regime.

The actual deterministic expansion of a sampled cross predicate into a table-label unique
constraint is intentionally not hidden here: it must supply the pointwise hypothesis in
`affineProjectionIncidenceCompressedUG_value_le_pairCompressedValue_of_sat_le_local`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

-- `Games.Unique.UG.sat` is a `def`-wrapped equality, so instance resolution cannot see it is decidable;
-- keep the `open scoped Classical` supplying the `Decidable` instance confined to this declaration.
open scoped Classical in
/-- Real-valued satisfaction indicator, kept local to avoid importing older route frontiers. -/
def route2UGSatIndicator
    {V Label E : Type*} [DecidableEq Label]
    (H : Games.Unique.UG V Label E) (ℓ : V → Label) (e : E) : ℝ :=
  if H.sat ℓ e then 1 else 0

lemma route2UGSatWeight_coe_eq_sum_weight_mul_satIndicator
    {V Label E : Type*} [Fintype V] [Fintype E] [DecidableEq Label]
    (H : Games.Unique.UG V Label E) (ℓ : V → Label) :
    (H.satWeight ℓ : ℝ) =
      ∑ e : E, (H.w e : ℝ) * route2UGSatIndicator H ℓ e := by
  classical
  unfold Games.Unique.UG.satWeight route2UGSatIndicator
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases hsat : H.sat ℓ e
  · simp [hsat]
  · simp [hsat]

/--
If each satisfied deterministic incidence-UG edge is pointwise accepted by a local value surface,
then the concrete UG value is bounded by the corresponding compressed local value.

This is the exact value-alignment bridge needed for soundness.  A concrete deterministic
expansion only has to prove the `hpoint` hypothesis for its chosen table permutation.
-/
theorem affineProjectionIncidenceCompressedUG_value_le_pairCompressedValue_of_sat_le_local
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        (AffineProjectionIncidenceTableLabel q r)
        (AffineProjectionIncidenceCompressedEdge G r))
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (tableMap :
      AffineProjectionIncidenceCompressedEdge G r →
        AffineProjectionIncidenceTableLabel q r → AffineProjectionIncidenceTableLabel q r)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        AffineProjectionIncidenceTableLabel q r)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hpoint :
      ∀ e : AffineProjectionIncidenceCompressedEdge G r,
        route2UGSatIndicator (affineProjectionIncidenceCompressedUG G w tableMap) ℓ e ≤
          Dloc.localValue e
            (ℓ (leftVertex e))
            (ℓ (rightVertex e))) :
    (affineProjectionIncidenceCompressedUG G w tableMap).val ℓ ≤
      Dloc.compressedValue w leftVertex rightVertex ℓ := by
  classical
  let H :=
    affineProjectionIncidenceCompressedUG
      (G := G) (r := r) w tableMap
  have htot : (H.tot : ℝ) = 1 := by
    dsimp [H, affineProjectionIncidenceCompressedUG, Games.Unique.UG.tot]
    rw [NNReal.coe_sum]
    exact hsum
  have hpos : 0 < (H.tot : ℝ) := by
    rw [htot]
    norm_num
  have hsum_le :
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) * route2UGSatIndicator H ℓ e) ≤
        ∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) *
            Dloc.localValue e (ℓ (leftVertex e)) (ℓ (rightVertex e)) := by
    refine Finset.sum_le_sum ?_
    intro e _
    exact mul_le_mul_of_nonneg_left (hpoint e) (NNReal.coe_nonneg (H.w e))
  calc
    (affineProjectionIncidenceCompressedUG G w tableMap).val ℓ
        =
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) * route2UGSatIndicator H ℓ e) / (H.tot : ℝ) := by
        rw [Games.Unique.UG.val_eq_div_of_tot_pos (G := H) (ℓ := ℓ) hpos]
        rw [route2UGSatWeight_coe_eq_sum_weight_mul_satIndicator]
    _ ≤
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) *
            Dloc.localValue e (ℓ (leftVertex e)) (ℓ (rightVertex e))) / (H.tot : ℝ) := by
        exact div_le_div_of_nonneg_right hsum_le (le_of_lt hpos)
    _ =
      Dloc.compressedValue w leftVertex rightVertex ℓ := by
        unfold SmallLocalPairListDecoder.compressedValue CompatibleEdgeMass.weightedValue
        change
          (∑ e : AffineProjectionIncidenceCompressedEdge G r,
              (w e : ℝ) *
                Dloc.localValue e (ℓ (leftVertex e)) (ℓ (rightVertex e))) /
              (H.tot : ℝ)
            =
          ∑ e : AffineProjectionIncidenceCompressedEdge G r,
              (w e : ℝ) *
                Dloc.localValue e (ℓ (leftVertex e)) (ℓ (rightVertex e))
        rw [htot, div_one]

/-- Folded local quotient tables, used by the useful local cross decoder. -/
abbrev FoldedLongCodeTable (q R : ℕ) [NeZero q] :=
  {t : LongCodeFunc q R // LongCodeFolded (q := q) (R := R) t}

/-- The incidence local cross value on folded quotient tables. -/
def incidenceFoldedCrossLocalValue
    (ιA : SmallLabelSpace q r ≃ Fin R) (ρ : ℝ)
    (_e : AffineProjectionIncidenceCompressedEdge G r)
    (t0 t1 : FoldedLongCodeTable q R) : ℝ :=
  localQuotientCrossAcceptance (q := q) ιA (Equiv.refl _) ρ t0.1 t1.1

/--
Instantiate the pair-list decoder on incidence edges from the useful folded local cross decoder.

The incidence transport is the identity on the common quotient-label space: the left quotient is
the pullback of the right quotient through the same outer incidence, so compatible decoded labels
are compared in the same `SmallLabelSpace q r`.
-/
def incidenceFoldedCrossPairListDecoder
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ) :
    SmallLocalPairListDecoder
      (SmallLabelSpace q r)
      (FoldedLongCodeTable q R)
      (AffineProjectionIncidenceCompressedEdge G r) where
  M :=
    Nat.ceil
      (Real.sqrt ((R : ℝ) * (Dcross.L : ℝ) * (1 - 1 / (q : ℝ))) / Dcross.κ) + 1
  M_pos := Nat.succ_pos _
  tau := Dcross.τ
  tau_nonneg := Dcross.τ_nonneg
  tau_lt_one := Dcross.τ_lt_one
  decode := fun t => Dcross.decode t.1
  decode_card := by
    intro t
    have hreal :
        ((Dcross.decode t.1).card : ℝ) ≤
          Real.sqrt ((R : ℝ) * (Dcross.L : ℝ) * (1 - 1 / (q : ℝ))) / Dcross.κ :=
      Dcross.decode_card t.1 t.2
    have hceil :
        ((Dcross.decode t.1).card : ℝ) ≤
          Nat.ceil
            (Real.sqrt ((R : ℝ) * (Dcross.L : ℝ) * (1 - 1 / (q : ℝ))) /
              Dcross.κ) :=
      le_trans hreal (Nat.le_ceil _)
    have hnat :
        (Dcross.decode t.1).card ≤
          Nat.ceil
            (Real.sqrt ((R : ℝ) * (Dcross.L : ℝ) * (1 - 1 / (q : ℝ))) /
              Dcross.κ) := by
      exact_mod_cast hceil
    exact Nat.le_trans hnat (Nat.le_succ _)
  theta := fun _ => Equiv.refl _
  localValue := incidenceFoldedCrossLocalValue (G := G) (r := r) ιA ρ
  localValue_nonneg := by
    intro e t0 t1
    exact localQuotientCrossAcceptance_nonneg
      (q := q) ιA (Equiv.refl _) ρ t0.1 t1.1 ⟨hρ0, hρ1⟩
  localValue_le_one := by
    intro e t0 t1
    exact localQuotientCrossAcceptance_le_one
      (q := q) ιA (Equiv.refl _) ρ t0.1 t1.1 ⟨hρ0, hρ1⟩
  sound := by
    intro e t0 t1
    simpa [incidenceFoldedCrossLocalValue] using
      Dcross.sound (Equiv.refl _) t0.1 t1.1 hρ0 hρ1 t0.2 t1.2

/-- Folded route-2 incidence soundness after two-sided stitching and ordinary outer soundness. -/
theorem incidenceFoldedCrossCompressedValue_le_tau_eta_outerSound_twoSided
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ η s : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (ℓ : AffineProjectionIncidenceVertex G r → FoldedLongCodeTable q R)
    (hη0 : 0 < η)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    [Nonempty (QuotientPatch q G.b r)]
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)] :
    (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross).compressedValue
        (uniformWeight (G := G) (r := r)) leftVertex rightVertex ℓ
      ≤
    Dcross.τ + (1 - Dcross.τ) *
      (η + ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s) := by
  let Dloc :=
    incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross
  have hvalue :=
    incidencePairDecoder_value_le_tau_eta_outerSound_twoSided
      (G := G) Dloc leftVertex rightVertex ℓ hη0 hOuter
  simpa [Dloc, incidenceFoldedCrossPairListDecoder] using hvalue

/-- Route-2 budget form: close the two-sided soundness expression against any target `σ`. -/
theorem incidencePairDecoder_value_le_sigma_twoSided_of_outerSound_budget
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    {η s σ : ℝ}
    (hη0 : 0 < η)
    (hbudget :
      Dloc.tau + (1 - Dloc.tau) *
        (η + ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s)
          ≤ σ)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    [Nonempty (QuotientPatch q G.b r)]
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)] :
    Dloc.compressedValue
      (uniformWeight (G := G) (r := r))
      left right ℓ ≤ σ := by
  exact le_trans
    (incidencePairDecoder_value_le_tau_eta_outerSound_twoSided
      (G := G) Dloc left right ℓ hη0 hOuter)
    hbudget

/-- Arithmetic for the q=2 route-2 half-baseline constant-gap budget. -/
theorem half_baseline_constant_gap_budget
    {τ η S γ : ℝ}
    (hγ : γ ≤ 1 / 16)
    (hτ : τ ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hS : S ≤ γ)
    (hτ0 : 0 ≤ τ)
    (hη0 : 0 ≤ η)
    (hS0 : 0 ≤ S) :
    τ + (1 - τ) * (η + S) ≤ 11 / 16 := by
  have hηS0 : 0 ≤ η + S := by
    nlinarith
  have hcoef_le_one : 1 - τ ≤ 1 := by
    nlinarith
  have hmul :
      (1 - τ) * (η + S) ≤ η + S := by
    simpa using mul_le_mul_of_nonneg_right hcoef_le_one hηS0
  have hηS : η + S ≤ 2 * γ := by
    nlinarith
  nlinarith

/--
Constant-gap route-2 soundness from a half-baseline local decoder and a small two-sided stitching
outer contribution.
-/
theorem incidencePairDecoder_value_le_eleven_sixteen_twoSided_of_half_baseline_budget
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    {η s γ : ℝ}
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dloc.tau ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    [Nonempty (QuotientPatch q G.b r)]
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)] :
    Dloc.compressedValue
      (uniformWeight (G := G) (r := r))
      left right ℓ ≤ 11 / 16 := by
  have hS0 :
      0 ≤
        ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s := by
    positivity
  have hbudget :
      Dloc.tau + (1 - Dloc.tau) *
        (η + ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s)
          ≤ 11 / 16 :=
    half_baseline_constant_gap_budget
      (τ := Dloc.tau) (η := η)
      (S :=
        ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s)
      (γ := γ)
      hγ hτ hη houterContribution Dloc.tau_nonneg hη0.le hS0
  exact incidencePairDecoder_value_le_sigma_twoSided_of_outerSound_budget
    (G := G) Dloc left right ℓ hη0 hbudget hOuter

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
