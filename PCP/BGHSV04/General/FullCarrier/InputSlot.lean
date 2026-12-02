import PCP.BGHSV04.Verifier.ProximityView
import PCP.BGHSV04.Claim85.InputDensity
import Probability.Average.GroupDensity

/-!
# The Proximity Test's input slot at general ambient dimension

The input slot `proximityInputSlot direction pivot line inputPoint` is the set of input locations
(embedded points `inputPoint i ∈ F^m`) that lie on a canonical line; the Proximity Test of §8.3 of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, reads the input there. At
ambient dimension one a canonical line is all of `F`, so the slot has exactly `K` elements
(`proximityInputSlot_card_dim_one` in `PCP.BGHSV04.Claim85.InputRepair`). For `m ≥ 2` this fails:
a random line through `F^m` meets only about `K / |F|^{m-1}` of the `K` input locations.

This file proves the identity that holds at every ambient dimension,

```
Nat.card (proximityInputSlot direction pivot line inputPoint) = |F| · ρ(line)
```

where `ρ(line) = finiteFieldLineEventDensity (inputLocationEvent inputPoint) …` is the density of
input locations along the line, together with the corresponding identities for the mismatch count
and for the Claim 8.5 input-repair distance. Combined with the Sampling Lemma (Appendix B.3,
`finiteFieldLineEventDensity_deviation_le_of_smallBias`), which says that `ρ(line)` is close to the
global density `K / |F|^m` for all but a small fraction of lines, it gives a lower bound on the
number of input locations on a random line
(`eventProb_proximityInputSlot_natCard_lt_le_of_smallBias`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open Probability Codes

noncomputable section

variable {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]

instance proximityInputSlot_finite {K n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F)) :
    Finite (proximityInputSlot direction pivot line assignmentPoint) := by
  unfold proximityInputSlot
  infer_instance

omit [Fintype F] [DecidableEq F] [Fintype Y] in
/-- A canonical line's parametrization is injective at every ambient dimension, provided the
direction is nonzero in its pivot coordinate. (The dimension-one version
`canonicalLinePoint_injective_dim_one` reads the coordinate `0`.) -/
theorem canonicalLinePoint_injective {n : ℕ}
    {direction : Y → (Fin (n + 1) → F)}
    {pivot : Y → Fin (n + 1)}
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0) :
    Function.Injective (canonicalLinePoint direction pivot line) := by
  intro t u htu
  have h0 := congrFun htu (pivot line.1)
  dsimp [canonicalLinePoint] at h0
  have hmul : (t - u) * direction line.1 (pivot line.1) = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_right hdir)

omit [Fintype F] [DecidableEq F] [Fintype Y] in
/-- The `finiteFieldLineEventDensity` parametrization of a canonical line agrees with
`canonicalLinePoint`, at every ambient dimension. -/
theorem canonicalLinePoint_eq_subfieldLineMap {n : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot) (t : F) :
    line.2.1 + subfieldLineMap (K := F) (F := F) (n + 1) (direction line.1) t =
      canonicalLinePoint direction pivot line t := by
  ext i
  simp [canonicalLinePoint, subfieldLineMap, Pi.smul_apply, Algebra.algebraMap_self]

/-- The Proximity Test's input slot on a canonical line has exactly `|F| · ρ(line)` elements, where
`ρ(line)` is the density of embedded input locations along that line. At `m = 1` every input
location lies on the line, `ρ = K / |F|`, and this reduces to `proximityInputSlot_card_dim_one`;
at `m ≥ 2` the right-hand side is the quantity the Sampling Lemma controls. -/
theorem proximityInputSlot_natCard_eq_lineDensity {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)}
    {pivot : Y → Fin (n + 1)}
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint) :
    (Nat.card (proximityInputSlot direction pivot line inputPoint) : ℝ) =
      (Fintype.card F : ℝ) *
        finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
          (line.1, line.2.1) := by
  classical
  let : Fintype (proximityInputSlot direction pivot line inputPoint) :=
    Fintype.ofFinite _
  let L := proximityInputSlot direction pivot line inputPoint
  have hlineinj : Function.Injective (canonicalLinePoint direction pivot line) :=
    canonicalLinePoint_injective line hdir
  have hpoint := canonicalLinePoint_eq_subfieldLineMap direction pivot line
  have hloc :
      (Finset.univ.filter (fun t : F =>
        inputLocationEvent inputPoint (canonicalLinePoint direction pivot line t))).card =
        Fintype.card L := by
    have himage :
        Finset.univ.filter (fun t : F =>
            inputLocationEvent inputPoint (canonicalLinePoint direction pivot line t)) =
          (Finset.univ : Finset L).image
            (proximityInputWitness (direction := direction) (pivot := pivot)
              (line := line) (assignmentPoint := inputPoint)) := by
      ext t
      constructor
      · intro ht
        rcases Finset.mem_filter.mp ht with ⟨_, ⟨i, hi⟩⟩
        let si : L := ⟨i, ⟨t, hi⟩⟩
        refine Finset.mem_image.mpr ⟨si, Finset.mem_univ _, ?_⟩
        exact hlineinj ((Classical.choose_spec si.2).symm.trans hi)
      · intro ht
        rcases Finset.mem_image.mp ht with ⟨si, _, hst⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ⟨si.1, ?_⟩⟩
        exact (Classical.choose_spec si.2).trans
          (congrArg (canonicalLinePoint direction pivot line) hst)
    rw [himage, Finset.card_image_of_injective _
      (proximityInputWitness_injective hinj)]
    simp [L]
  have hdensity :
      finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
          (line.1, line.2.1) =
        (Fintype.card L : ℝ) / (Fintype.card F : ℝ) := by
    unfold finiteFieldLineEventDensity
    simp_rw [hpoint]
    rw [show Probability.avg (fun t : F =>
        Agreement.propIndicator
          (inputLocationEvent inputPoint
            (canonicalLinePoint direction pivot line t))) =
        Probability.avg (fun t : F => if inputLocationEvent inputPoint
          (canonicalLinePoint direction pivot line t) then 1 else 0) by
          congr 1]
    rw [Probability.avg_indicator_eq_card_filter_div_card, hloc]
  have hF : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [hdensity, Nat.card_eq_fintype_card]
  field_simp
  rfl

/-- The input-mismatch density along a canonical line equals the number of mismatched input slots
on the line divided by `|F|` (the mismatch analogue of
`proximityInputSlot_natCard_eq_lineDensity`). -/
theorem finiteFieldLineEventDensity_inputMismatch_eq_natCard_ratio {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)}
    {pivot : Y → Fin (n + 1)}
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    (hinj : Function.Injective inputPoint)
    (actual corrected : Fin K → Fin 2) :
    finiteFieldLineEventDensity
        (inputMismatchEvent inputPoint actual corrected) direction (line.1, line.2.1) =
      ((Finset.univ.filter
        (fun i : proximityInputSlot direction pivot line inputPoint =>
          actual i.1 ≠ corrected i.1)).card : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let L := proximityInputSlot direction pivot line inputPoint
  have hpoint := canonicalLinePoint_eq_subfieldLineMap direction pivot line
  have hlineinj : Function.Injective (canonicalLinePoint direction pivot line) :=
    canonicalLinePoint_injective line hdir
  have himage :
      Finset.univ.filter (fun t : F =>
        inputMismatchEvent inputPoint actual corrected
          (canonicalLinePoint direction pivot line t)) =
        (Finset.univ.filter (fun i : L => actual i.1 ≠ corrected i.1)).image
          (proximityInputWitness (Y := Y) (K := K)
            (direction := direction) (pivot := pivot)
            (line := line) (assignmentPoint := inputPoint)) := by
    ext t
    constructor
    · intro ht
      rcases Finset.mem_filter.mp ht with ⟨_, ⟨i, hi, hneq⟩⟩
      let si : L := ⟨i, ⟨t, hi⟩⟩
      refine Finset.mem_image.mpr ⟨si, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hneq⟩, ?_⟩
      exact hlineinj ((Classical.choose_spec si.2).symm.trans hi)
    · intro ht
      rcases Finset.mem_image.mp ht with ⟨si, hsi, hst⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ⟨si.1, ?_, (Finset.mem_filter.mp hsi).2⟩⟩
      exact (Classical.choose_spec si.2).trans
        (congrArg (canonicalLinePoint direction pivot line) hst)
  unfold finiteFieldLineEventDensity
  simp_rw [hpoint]
  rw [show Probability.avg (fun t : F =>
      Agreement.propIndicator
        (inputMismatchEvent inputPoint actual corrected
          (canonicalLinePoint direction pivot line t))) =
      Probability.avg (fun t : F => if inputMismatchEvent inputPoint actual corrected
        (canonicalLinePoint direction pivot line t) then 1 else 0) by
        congr 1]
  rw [Probability.avg_indicator_eq_card_filter_div_card, himage]
  rw [Finset.card_image_of_injective _ (proximityInputWitness_injective hinj)]

/-- The §8.3 input-repair identity at general ambient dimension: the relative distance between
the input word and the corrected word, measured on the Proximity Test's input slot, equals the
Claim 8.5 input-repair cost of the line (mismatch density divided by location density).

This generalizes `relativeDistance_inputRestriction_eq_claim85InputRepairDistance`; the proof uses
only the injectivity of the line parametrization, not its surjectivity at `m = 1`. -/
theorem relativeDistance_proximityInputSlot_eq_claim85InputRepairDistance {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)}
    {pivot : Y → Fin (n + 1)}
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    (hinj : Function.Injective inputPoint)
    (actual corrected : Fin K → Fin 2) :
    relativeDistance
      (fun i : proximityInputSlot direction pivot line inputPoint => actual i.1)
      (fun i : proximityInputSlot direction pivot line inputPoint => corrected i.1) =
      claim85InputRepairDistance
        (fun s : canonicalLineCarrier (F := F) pivot =>
          finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
            (s.1, s.2.1))
        (fun s : canonicalLineCarrier (F := F) pivot =>
          finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint actual corrected) direction (s.1, s.2.1))
        line := by
  classical
  let L := proximityInputSlot direction pivot line inputPoint
  have hF : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hlocDensity :
      finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
          (line.1, line.2.1) =
        (Fintype.card L : ℝ) / (Fintype.card F : ℝ) := by
    have h := proximityInputSlot_natCard_eq_lineDensity line hdir inputPoint hinj
    have hcast : ((Fintype.card L : ℕ) : ℝ) = ((Nat.card L : ℕ) : ℝ) := by
      rw [Nat.card_eq_fintype_card]
    rw [eq_div_iff hF, hcast, h]
    ring
  have hmismatchDensity :=
    finiteFieldLineEventDensity_inputMismatch_eq_natCard_ratio
      line hdir inputPoint hinj actual corrected
  unfold claim85InputRepairDistance
  dsimp
  change relativeDistance (fun i : L => actual i.1) (fun i : L => corrected i.1) =
    if finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
        (line.1, line.2.1) = 0 then 0 else
      finiteFieldLineEventDensity (inputMismatchEvent inputPoint actual corrected)
          direction (line.1, line.2.1) /
        finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
          (line.1, line.2.1)
  rw [hlocDensity, hmismatchDensity]
  by_cases hL : Fintype.card L = 0
  · have huniv : (Finset.univ : Finset L).card = 0 := by
      simpa using hL
    have huniv' : (Finset.univ : Finset L) = ∅ := Finset.card_eq_zero.mp huniv
    simp [relativeDistance, hammingDistance, huniv']
  · unfold relativeDistance hammingDistance
    simp only [div_eq_zero_iff, Nat.cast_eq_zero, hL, hF, or_self, ite_false]
    field_simp
    congr 1

omit [Field F] in
/-- The global density of the embedded input locations in `F^{n+1}`. -/
theorem eventProb_inputLocationEvent_eq_pow {K n : ℕ}
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint) :
    eventProb (inputLocationEvent inputPoint) =
      (K : ℝ) / (Fintype.card F : ℝ) ^ (n + 1) := by
  classical
  rw [eventProb_inputLocationEvent_eq_card_ratio inputPoint hinj]
  simp

/-- Lower bound on the input slot of a random line (§8.3, via the Appendix B.3 Sampling Lemma).

For a `λ`-biased family of nonzero directions, if `419904 (1/|F| + λ) / (δ² K/|F|^{n+1}) ≤ δ/12`,
then at most a `δ/12` fraction of canonical lines meet fewer than `(1 - δ/648) · K / |F|^n` input
locations. -/
theorem eventProb_proximityInputSlot_natCard_lt_le_of_smallBias
    [Nonempty Y] {K n : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (lambda δ : ℝ) (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda) (hdelta : 0 < δ) (hK : 0 < K)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (δ ^ 2 * ((K : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ δ / 12) :
    eventProb (fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdirY) =>
        (Nat.card (proximityInputSlot direction
            (nonzeroDirectionPivot (F := F) direction hdirY) s inputPoint) : ℝ) <
          (1 - δ / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n)) ≤ δ / 12 := by
  classical
  have hglobal : eventProb (inputLocationEvent inputPoint) =
      (K : ℝ) / (Fintype.card F : ℝ) ^ (n + 1) :=
    eventProb_inputLocationEvent_eq_pow inputPoint hinj
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hmu : 0 < eventProb (inputLocationEvent inputPoint) := by
    rw [hglobal]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    positivity
  have hbad := claim85_canonical_input_mismatch_density_bad_probability_le_of_smallBias
    (F := F) (inputLocationEvent inputPoint) (inputLocationEvent inputPoint)
      direction hdirY lambda δ hsmall hlambda hdelta hmu (fun _ hx => hx)
      (by rw [hglobal]; exact hparam)
  refine le_trans (eventProb_mono ?_) hbad
  intro s hs
  have hdir : direction s.1 (nonzeroDirectionPivot (F := F) direction hdirY s.1) ≠ 0 :=
    nonzeroDirectionPivot_spec (F := F) direction hdirY s.1
  have hcard := proximityInputSlot_natCard_eq_lineDensity
    (direction := direction) (pivot := nonzeroDirectionPivot (F := F) direction hdirY)
    s hdir inputPoint hinj
  rw [hcard] at hs
  have hkey : (1 - δ / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n) =
      (Fintype.card F : ℝ) * (eventProb (inputLocationEvent inputPoint) -
        δ / 648 * eventProb (inputLocationEvent inputPoint)) := by
    rw [hglobal]
    field_simp
    ring
  rw [hkey] at hs
  exact lt_of_mul_lt_mul_left hs (le_of_lt hFpos)

end

end
end PCP.BGHSV04
