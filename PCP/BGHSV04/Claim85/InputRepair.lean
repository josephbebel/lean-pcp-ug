import PCP.BGHSV04.Claim85.InputDensity
import PCP.BGHSV04.Verifier.LocalAcceptingCode
import Probability.Average.GroupDensity

/-!
# Claim 8.5 input repair along lines in dimension one

The input-repair event of Claim 8.5 is measured on the whole sampled line, whereas the proximity
query of the short PCP reads only the input points lying on that line.  In dimension one a
nonzero direction makes the line parametrization injective and every input point lies on the
line, so the two finite counts agree exactly.  The file then turns the local repair event into
lower bounds on the distance of the proximity view from the set of accepted views
(`distanceToCode_ge_min_of_claim85LocalRepair`,
`explicitShortQueryWeightedDistance_ge_proximity_claim85`), and shows that for most lines the
repair event holds together with a lower bound on the line's mismatch density
(`commonTwoIndex_claim85_repair_event_with_mismatch_density`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open DHK
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutRoute Codes Probability

noncomputable section

/-- The index type of the assignment layers for the instance `X`: `Fin (5 · RouteDimension D)`,
where `D` is the input-padded translation of the circuit of `X`. -/
abbrev commonTwoIndexLayerIndex {n : ℕ} (X : CircuitValueInput n) :=
  Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))

theorem canonicalLinePoint_injective_dim_one
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {direction : Y → (Fin 1 → F)}
    {pivot : Y → Fin 1}
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0) :
    Function.Injective (canonicalLinePoint direction pivot line) := by
  intro t u htu
  have hpivot : pivot line.1 = 0 := Fin.eq_zero _
  have hdir0 : direction line.1 0 ≠ 0 := by
    simpa [hpivot] using hdir
  have h0 := congrFun htu 0
  dsimp [canonicalLinePoint] at h0
  have hmul : (t - u) * direction line.1 0 = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_right hdir0)

/-- **Every** input location lies on the sampled line, so the Proximity Test's input
slot is the full input domain: it has `K` elements at ambient dimension one.

Consequently the input case of §8.3 works with an input slot of size `K` rather than the much
smaller mismatch count: the two quantities the paper keeps apart are the *slot* density
`K / |F|` (how much of the local view is input) and the *relative distance* `≈ δ` on that slot. -/
theorem proximityInputSlot_card_dim_one
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {K : ℕ}
    {direction : Y → (Fin 1 → F)}
    {pivot : Y → Fin 1}
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (inputPoint : Fin K → (Fin 1 → F)) :
    Nat.card (proximityInputSlot (n := 0) direction pivot line inputPoint) = K := by
  have hall : ∀ i : Fin K, ∃ t : F,
      inputPoint i = canonicalLinePoint direction pivot line t := by
    intro i
    obtain ⟨t, ht⟩ :=
      canonicalLinePoint_surjective_dim_one direction pivot line hdir (inputPoint i)
    exact ⟨t, ht.symm⟩
  have hequiv : proximityInputSlot (n := 0) direction pivot line inputPoint ≃ Fin K :=
    { toFun := fun i => i.1
      invFun := fun i => ⟨i, hall i⟩
      left_inv := fun i => Subtype.ext rfl
      right_inv := fun i => rfl }
  rw [Nat.card_congr hequiv]
  simp

/-- The `rep`-repeated analogue of `proximityInputSlot_card_dim_one`: the repeated Proximity
input slot has exactly `rep * K` elements at ambient dimension one, since every one of the `K`
input locations lies on the sampled line and each carries `rep` independent copies. -/
theorem proximityInputSlotRep_card_dim_one (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {K : ℕ}
    {direction : Y → (Fin 1 → F)}
    {pivot : Y → Fin 1}
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (inputPoint : Fin K → (Fin 1 → F)) :
    Nat.card (proximityInputSlotRep (n := 0) rep direction pivot line inputPoint) = rep * K := by
  show Nat.card (Fin rep × proximityInputSlot (n := 0) direction pivot line inputPoint) = _
  rw [Nat.card_prod, proximityInputSlot_card_dim_one line hdir inputPoint]
  simp

theorem relativeDistance_inputRestriction_eq_claim85InputRepairDistance
    {F : Type} {Y : Type*} {K : ℕ} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {direction : Y → (Fin 1 → F)}
    {pivot : Y → Fin 1}
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (inputPoint : Fin K → (Fin 1 → F))
    [Fintype (proximityInputSlot (F := F) (Y := Y) (K := K) (n := 0)
      direction pivot line inputPoint)]
    (hinj : Function.Injective inputPoint)
    (actual corrected : Fin K → Fin 2) :
    relativeDistance
      (fun i : proximityInputSlot (F := F) (Y := Y) (K := K) (n := 0)
          direction pivot line inputPoint => actual i.1)
      (fun i : proximityInputSlot (F := F) (Y := Y) (K := K) (n := 0)
          direction pivot line inputPoint => corrected i.1) =
      claim85InputRepairDistance
        (fun s : canonicalLineCarrier (F := F) pivot =>
          finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
            (s.1, s.2.1))
        (fun s : canonicalLineCarrier (F := F) pivot =>
          finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint actual corrected) direction (s.1, s.2.1))
        line := by
  classical
  let L := proximityInputSlot (F := F) (Y := Y) (K := K) (n := 0)
    direction pivot line inputPoint
  have hpoint : ∀ t : F,
      line.2.1 + subfieldLineMap (K := F) (F := F) 1 (direction line.1) t =
        canonicalLinePoint direction pivot line t := by
    intro t
    ext i
    simp [canonicalLinePoint, subfieldLineMap, Pi.smul_apply, Algebra.algebraMap_self]
  have hlineinj : Function.Injective (canonicalLinePoint direction pivot line) :=
    canonicalLinePoint_injective_dim_one line hdir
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
  have hmismatch :
      (Finset.univ.filter (fun t : F =>
        inputMismatchEvent inputPoint actual corrected
          (canonicalLinePoint direction pivot line t))).card =
        (Finset.univ.filter (fun i : L => actual i.1 ≠ corrected i.1)).card := by
    have himage :
        Finset.univ.filter (fun t : F =>
            inputMismatchEvent inputPoint actual corrected
              (canonicalLinePoint direction pivot line t)) =
          (Finset.univ.filter (fun i : L => actual i.1 ≠ corrected i.1)).image
            (proximityInputWitness (direction := direction) (pivot := pivot)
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
    rw [himage, Finset.card_image_of_injective _
      (proximityInputWitness_injective hinj)]
  have hlocDensity :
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
    rw [Probability.avg_indicator_eq_card_filter_div_card]
    rw [hloc]
  have hmismatchDensity :
      finiteFieldLineEventDensity (inputMismatchEvent inputPoint actual corrected)
          direction (line.1, line.2.1) =
        ((Finset.univ.filter (fun i : L => actual i.1 ≠ corrected i.1)).card : ℝ) /
          (Fintype.card F : ℝ) := by
    unfold finiteFieldLineEventDensity
    simp_rw [hpoint]
    rw [show Probability.avg (fun t : F =>
        Agreement.propIndicator
          (inputMismatchEvent inputPoint actual corrected
            (canonicalLinePoint direction pivot line t))) =
        Probability.avg (fun t : F => if inputMismatchEvent inputPoint actual corrected
          (canonicalLinePoint direction pivot line t) then 1 else 0) by
          congr 1]
    rw [Probability.avg_indicator_eq_card_filter_div_card]
    rw [hmismatch]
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
    simp [Nat.cast_ne_zero.mpr hL]
    have hF : (Fintype.card F : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp [Nat.cast_ne_zero.mpr hL, hF]

theorem zmodTwoToBool_eq_of_structuredBasisCoordinateValue_eq_binaryFieldValue
    {F : Type} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (coordinate : Fin f) (z : F) (b : Fin 2)
    (hcoord : structuredBasisCoordinateValue basis coordinate z = binaryFieldValue b) :
    zmodTwoToBool (basis.repr z coordinate) = if b = 0 then false else true := by
  have hmap : algebraMap (ZMod 2) F (basis.repr z coordinate) =
      algebraMap (ZMod 2) F (if b = 0 then 0 else 1) := by
    simpa [structuredBasisCoordinateValue, binaryFieldValue] using hcoord
  have hrepr : basis.repr z coordinate = if b = 0 then 0 else 1 :=
    FaithfulSMul.algebraMap_injective (ZMod 2) F hmap
  rw [hrepr]
  fin_cases b <;> simp [zmodTwoToBool]

theorem structuredProximityAccepts_inputMismatch_subset_of_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {K answerBits f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (inputPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    [Fintype (proximityInputSlot (F := F) (Y := Y) direction pivot line inputPoint)]
    (view : proximityQuerySlot direction pivot line inputPoint → Fin (2 ^ answerBits))
    (word : Fin K → Fin (2 ^ answerBits))
    (actual : Fin K → Fin 2)
    (correctedWord : Fin K → Fin 2)
    (correctedPoly : Polynomial F)
    (p : Polynomial F)
    (hp : p = correctedPoly)
    (hinput : ∀ (i : proximityInputSlot direction pivot line inputPoint) (t : F),
      inputPoint i.1 = canonicalLinePoint direction pivot line t →
        ∃ b : Fin 2,
          structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
              binaryFieldValue b ∧
            view (Sum.inr i) = binarySymbolEncode hbits b)
    (hword : ∀ i : proximityInputSlot direction pivot line inputPoint,
      word i.1 = binarySymbolEncode hbits (actual i.1))
    (hcorrected : ∀ i : proximityInputSlot direction pivot line inputPoint,
      correctedWord i.1 =
        if zmodTwoToBool (basis.repr
          (correctedPoly.eval (proximityInputWitness i)) ⟨2, by omega⟩)
        then 1 else 0) :
    ∀ i : proximityInputSlot direction pivot line inputPoint,
      actual i.1 ≠ correctedWord i.1 → word i.1 ≠ view (Sum.inr i) := by
  intro i hneq hvieweq
  rcases hinput i (proximityInputWitness i) (Classical.choose_spec i.2) with
    ⟨b, hbcoord, hbview⟩
  rw [hp] at hbcoord
  have hbbool := zmodTwoToBool_eq_of_structuredBasisCoordinateValue_eq_binaryFieldValue
    basis ⟨2, by omega⟩ (correctedPoly.eval (proximityInputWitness i)) b hbcoord
  have henc : binarySymbolEncode hbits b =
      binarySymbolEncode hbits (correctedWord i.1) := by
    rw [hcorrected i, hbbool]
    fin_cases b <;> rfl
  apply hneq
  apply Fin.ext
  have hencActual : binarySymbolEncode hbits (actual i.1) =
      binarySymbolEncode hbits (correctedWord i.1) := by
    calc
      binarySymbolEncode hbits (actual i.1) = word i.1 := (hword i).symm
      _ = view (Sum.inr i) := hvieweq
      _ = binarySymbolEncode hbits (correctedWord i.1) := hbview.trans henc
  simpa [binarySymbolEncode] using congrArg Fin.val hencActual

theorem relativeDistance_proximityView_ge_inputRepair_of_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {K answerBits f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (inputPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    [Fintype (proximityInputSlot (F := F) (Y := Y) direction pivot line inputPoint)]
    (hinj : Function.Injective inputPoint)
    (view : proximityQuerySlot direction pivot line inputPoint → Fin (2 ^ answerBits))
    (word : Fin K → Fin (2 ^ answerBits))
    (actual : Fin K → Fin 2)
    (correctedWord : Fin K → Fin 2)
    (correctedPoly p : Polynomial F)
    (hp : p = correctedPoly)
    (hinput : ∀ (i : proximityInputSlot direction pivot line inputPoint) (t : F),
      inputPoint i.1 = canonicalLinePoint direction pivot line t →
        ∃ b : Fin 2,
          structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
              binaryFieldValue b ∧
            view (Sum.inr i) = binarySymbolEncode hbits b)
    (hword : ∀ i : proximityInputSlot direction pivot line inputPoint,
      word i.1 = binarySymbolEncode hbits (actual i.1))
    (hcorrected : ∀ i : proximityInputSlot direction pivot line inputPoint,
      correctedWord i.1 =
        if zmodTwoToBool (basis.repr
          (correctedPoly.eval (proximityInputWitness i)) ⟨2, by omega⟩)
        then 1 else 0) :
    claim85InputRepairDistance
        (fun s : canonicalLineCarrier (F := F) pivot =>
          finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
            (s.1, s.2.1))
        (fun s : canonicalLineCarrier (F := F) pivot =>
          finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint actual correctedWord) direction (s.1, s.2.1))
        line ≤
      relativeDistance
        (fun i : proximityInputSlot direction pivot line inputPoint => word i.1)
        (fun i : proximityInputSlot direction pivot line inputPoint => view (Sum.inr i)) := by
  classical
  let L := proximityInputSlot direction pivot line inputPoint
  have hsubset := structuredProximityAccepts_inputMismatch_subset_of_eq
    basis hh4 inputPoint hbits direction pivot line view word actual correctedWord
      correctedPoly p hp hinput hword hcorrected
  have hcard :
      (Finset.univ.filter (fun i : L => actual i.1 ≠ correctedWord i.1)).card ≤
        (Finset.univ.filter (fun i : L => word i.1 ≠ view (Sum.inr i))).card := by
    apply Finset.card_le_card
    intro i hi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hsubset i (Finset.mem_filter.mp hi).2⟩
  calc
    claim85InputRepairDistance
        (fun s : canonicalLineCarrier (F := F) pivot =>
          finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
            (s.1, s.2.1))
        (fun s : canonicalLineCarrier (F := F) pivot =>
          finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint actual correctedWord) direction (s.1, s.2.1))
        line = relativeDistance (fun i : L => actual i.1)
          (fun i : L => correctedWord i.1) := by
      symm
      exact relativeDistance_inputRestriction_eq_claim85InputRepairDistance
        line hdir inputPoint hinj actual correctedWord
    _ ≤ relativeDistance (fun i : L => word i.1)
          (fun i : L => view (Sum.inr i)) := by
      unfold relativeDistance hammingDistance
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem relativeDistance_proximityView_ge_polynomial_root_of_ne
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {Y : Type*} [Fintype Y]
    {K answerBits d : ℕ}
    {direction : Y → (Fin 1 → F)}
    {pivot : Y → Fin 1}
    {line : canonicalLineCarrier (F := F) pivot}
    {inputPoint : Fin K → (Fin 1 → F)}
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    [Fintype (proximityQuerySlot direction pivot line inputPoint)]
    [Nonempty (proximityQuerySlot direction pivot line inputPoint)]
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (view word : proximityQuerySlot direction pivot line inputPoint →
      Fin (2 ^ answerBits))
    (p q : Polynomial F)
    (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d) (hpq : p ≠ q)
    (hdecode : ∀ t : F,
      fieldSymbolDecode (view (Sum.inl t)) = some (p.eval t)) :
    ((Fintype.card F - d : ℕ) : ℝ) /
        (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) ≤
      relativeDistance
        (fun z => match z with
          | Sum.inl t => fieldSymbolEncode hcard (q.eval t)
          | Sum.inr i => word (Sum.inr i))
        view := by
  classical
  let C := proximityQuerySlot direction pivot line inputPoint
  let corrected : C → Fin (2 ^ answerBits) := fun z =>
    match z with
    | Sum.inl t => fieldSymbolEncode hcard (q.eval t)
    | Sum.inr i => word (Sum.inr i)
  have hpoly := polynomial_eval_hammingDistance_ge hpdeg hqdeg hpq
  let e : F ↪ C := ⟨Sum.inl, Sum.inl_injective⟩
  have hsubset :
      (Finset.univ.filter (fun t : F => p.eval t ≠ q.eval t)).map e ⊆
        (Finset.univ.filter (fun z : C => corrected z ≠ view z)) := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨t, ht, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro heq
    have hpenc : fieldSymbolEncode hcard (p.eval t) = view (Sum.inl t) :=
      fieldSymbolEncode_decode_of_some hcard (hdecode t)
    apply (Finset.mem_filter.mp ht).2
    apply (fieldSymbolEncode_injective hcard)
    calc
      fieldSymbolEncode hcard (p.eval t) = view (Sum.inl t) := hpenc
      _ = corrected (Sum.inl t) := heq.symm
      _ = fieldSymbolEncode hcard (q.eval t) := rfl
  have hham :
      hammingDistance (fun t : F => p.eval t) (fun t : F => q.eval t) ≤
        hammingDistance corrected view := by
    have hcard' := Finset.card_le_card hsubset
    simpa [hammingDistance, corrected, e] using hcard'
  unfold relativeDistance
  exact div_le_div_of_nonneg_right (by exact_mod_cast hpoly.trans hham)
    (Nat.cast_nonneg _)

theorem relativeDistance_word_eq_fieldCorrection_weighted
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {Y : Type*} [Fintype Y]
    {K answerBits : ℕ}
    {direction : Y → (Fin 1 → F)}
    {pivot : Y → Fin 1}
    {line : canonicalLineCarrier (F := F) pivot}
    {inputPoint : Fin K → (Fin 1 → F)}
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    [Fintype (proximityQuerySlot direction pivot line inputPoint)]
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (word : proximityQuerySlot direction pivot line inputPoint → Fin (2 ^ answerBits))
    (actual corrected : F → F)
    (hdecode : ∀ t : F,
      fieldSymbolDecode (word (Sum.inl t)) = some (actual t)) :
    relativeDistance word
        (fun z => match z with
          | Sum.inl t => fieldSymbolEncode hcard (corrected t)
          | Sum.inr i => word (Sum.inr i)) =
      (Fintype.card F : ℝ) /
          (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
        relativeDistance actual corrected := by
  classical
  let C := proximityQuerySlot direction pivot line inputPoint
  let reference : C → Fin (2 ^ answerBits) := fun z =>
    match z with
    | Sum.inl t => fieldSymbolEncode hcard (corrected t)
    | Sum.inr i => word (Sum.inr i)
  have heq (t : F) :
      (word (Sum.inl t) ≠ reference (Sum.inl t)) ↔ actual t ≠ corrected t := by
    constructor
    · intro hne heq'
      apply hne
      have hactual : fieldSymbolEncode hcard (actual t) = word (Sum.inl t) :=
        fieldSymbolEncode_decode_of_some hcard (hdecode t)
      calc
        word (Sum.inl t) = fieldSymbolEncode hcard (actual t) := hactual.symm
        _ = fieldSymbolEncode hcard (corrected t) := congrArg _ heq'
        _ = reference (Sum.inl t) := rfl
    · intro hne heq'
      apply hne
      have hactual : fieldSymbolEncode hcard (actual t) = word (Sum.inl t) :=
        fieldSymbolEncode_decode_of_some hcard (hdecode t)
      apply (fieldSymbolEncode_injective hcard)
      calc
        fieldSymbolEncode hcard (actual t) = word (Sum.inl t) := hactual
        _ = reference (Sum.inl t) := heq'
        _ = fieldSymbolEncode hcard (corrected t) := rfl
  have hfieldFilter :
      Finset.univ.filter (fun t : F => word (Sum.inl t) ≠ reference (Sum.inl t)) =
        Finset.univ.filter (fun t : F => actual t ≠ corrected t) := by
    ext t
    simp [heq]
  have hfieldHam :
      hammingDistance (fun t : F => word (Sum.inl t))
          (fun t : F => reference (Sum.inl t)) =
        hammingDistance actual corrected := by
    unfold hammingDistance
    rw [hfieldFilter]
  have hright :
      hammingDistance (fun i : proximityInputSlot direction pivot line inputPoint =>
          word (Sum.inr i))
        (fun i : proximityInputSlot direction pivot line inputPoint =>
          reference (Sum.inr i)) = 0 := by
    unfold hammingDistance
    simp [reference]
  have hsum := hammingDistance_sum_eq_add word reference
  have htotal :
      hammingDistance word reference =
        @hammingDistance (F ⊕ proximityInputSlot direction pivot line inputPoint)
          (Fin (2 ^ answerBits)) (instFintypeSum F
            (proximityInputSlot direction pivot line inputPoint)) _ word reference := by
    have huniv :
        (@Finset.univ (F ⊕ proximityInputSlot direction pivot line inputPoint)
            (instFintypeSum F (proximityInputSlot direction pivot line inputPoint))) =
          (@Finset.univ (F ⊕ proximityInputSlot direction pivot line inputPoint)
            (inferInstance : Fintype
              (proximityQuerySlot direction pivot line inputPoint))) := by
      ext z
      constructor
      · intro _
        exact @Finset.mem_univ _
          (inferInstance : Fintype
            (proximityQuerySlot direction pivot line inputPoint)) z
      · intro _
        exact @Finset.mem_univ _
          (instFintypeSum F (proximityInputSlot direction pivot line inputPoint)) z
    unfold hammingDistance
    rw [huniv]
    rfl
  have hnumCanonical :
      @hammingDistance (F ⊕ proximityInputSlot direction pivot line inputPoint)
          (Fin (2 ^ answerBits)) (instFintypeSum F
            (proximityInputSlot direction pivot line inputPoint)) _ word reference =
        hammingDistance actual corrected := by
    calc
      _ = hammingDistance (fun t : F => word (Sum.inl t))
            (fun t : F => reference (Sum.inl t)) +
              hammingDistance (fun i : proximityInputSlot direction pivot line inputPoint =>
                word (Sum.inr i))
                (fun i => reference (Sum.inr i)) := hsum.symm
      _ = hammingDistance actual corrected + 0 := by rw [hfieldHam, hright]
      _ = hammingDistance actual corrected := by simp
  have hnum :
      hammingDistance word reference = hammingDistance actual corrected := by
    exact htotal.trans hnumCanonical
  have hcardF : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcardC : (Fintype.card C : ℝ) ≠ 0 := by
    have hC : Nonempty C := ⟨Sum.inl 0⟩
    have hcardCpos : 0 < Fintype.card C := (Fintype.card_pos_iff).2 hC
    exact_mod_cast (Nat.ne_of_gt hcardCpos)
  change relativeDistance word reference = _
  unfold relativeDistance
  rw [hnum]
  field_simp [hcardF, hcardC]

theorem relativeDistance_proximityView_ge_half_of_fieldDistance
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {Y : Type*} [Fintype Y]
    {K answerBits : ℕ}
    {direction : Y → (Fin 1 → F)}
    {pivot : Y → Fin 1}
    {line : canonicalLineCarrier (F := F) pivot}
    {inputPoint : Fin K → (Fin 1 → F)}
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    [Fintype (proximityQuerySlot direction pivot line inputPoint)]
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (word view : proximityQuerySlot direction pivot line inputPoint → Fin (2 ^ answerBits))
    (actual : F → F)
    (p : Polynomial F)
    (hword : ∀ t : F,
      fieldSymbolDecode (word (Sum.inl t)) = some (actual t))
    (hview : ∀ t : F,
      fieldSymbolDecode (view (Sum.inl t)) = some (p.eval t))
    (hfield : (1 / 2 : ℝ) ≤
      relativeDistance actual (fun t : F => p.eval t)) :
    (Fintype.card F : ℝ) /
          (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
        (1 / 2 : ℝ) ≤ relativeDistance word view := by
  classical
  let C := proximityQuerySlot direction pivot line inputPoint
  let e : F ↪ C := ⟨Sum.inl, Sum.inl_injective⟩
  have hsubset :
      (Finset.univ.filter (fun t : F => actual t ≠ p.eval t)).map e ⊆
        (Finset.univ.filter (fun z : C => word z ≠ view z)) := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨t, ht, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro heq
    apply (Finset.mem_filter.mp ht).2
    apply (fieldSymbolEncode_injective hcard)
    have hword' : fieldSymbolEncode hcard (actual t) = word (Sum.inl t) :=
      fieldSymbolEncode_decode_of_some hcard (hword t)
    have hview' : fieldSymbolEncode hcard (p.eval t) = view (Sum.inl t) :=
      fieldSymbolEncode_decode_of_some hcard (hview t)
    calc
      fieldSymbolEncode hcard (actual t) = word (Sum.inl t) := hword'
      _ = view (Sum.inl t) := heq
      _ = fieldSymbolEncode hcard (p.eval t) := hview'.symm
  have hham :
      hammingDistance actual (fun t : F => p.eval t) ≤
        hammingDistance word view := by
    have hcard' := Finset.card_le_card hsubset
    simpa [hammingDistance, e] using hcard'
  have hcardFpos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hC : Nonempty C := ⟨Sum.inl 0⟩
  have hcardCpos : 0 < (Fintype.card C : ℝ) := by
    exact_mod_cast ((Fintype.card_pos_iff).2 hC)
  have hratio : 0 ≤ (Fintype.card F : ℝ) / (Fintype.card C : ℝ) := by
    positivity
  calc
    (Fintype.card F : ℝ) / (Fintype.card C : ℝ) * (1 / 2 : ℝ) ≤
        (Fintype.card F : ℝ) / (Fintype.card C : ℝ) *
          relativeDistance actual (fun t : F => p.eval t) :=
      mul_le_mul_of_nonneg_left hfield hratio
    _ = (hammingDistance actual (fun t : F => p.eval t) : ℝ) /
          (Fintype.card C : ℝ) := by
      unfold relativeDistance
      field_simp [ne_of_gt hcardFpos, ne_of_gt hcardCpos]
    _ ≤ (hammingDistance word view : ℝ) / (Fintype.card C : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hham) (le_of_lt hcardCpos)
    _ = relativeDistance word view := by
      rfl

theorem finiteFieldLineEventDensity_inputMismatch_eq_card_ratio
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {Y : Type*} [Fintype Y]
    {K : ℕ}
    {direction : Y → (Fin 1 → F)}
    {pivot : Y → Fin 1}
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (inputPoint : Fin K → (Fin 1 → F))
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
  have hpoint : ∀ t : F,
      line.2.1 + subfieldLineMap (K := F) (F := F) 1 (direction line.1) t =
        canonicalLinePoint direction pivot line t := by
    intro t
    ext i
    simp [canonicalLinePoint, subfieldLineMap, Pi.smul_apply, Algebra.algebraMap_self]
  have hlineinj : Function.Injective (canonicalLinePoint direction pivot line) :=
    canonicalLinePoint_injective_dim_one line hdir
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

theorem relativeDistance_proximityView_ge_mismatchDensity_of_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {K answerBits f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (inputPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    [Fintype (proximityQuerySlot direction pivot line inputPoint)]
    (hinj : Function.Injective inputPoint)
    (view : proximityQuerySlot direction pivot line inputPoint → Fin (2 ^ answerBits))
    (proximityWord : proximityQuerySlot direction pivot line inputPoint →
      Fin (2 ^ answerBits))
    (word : Fin K → Fin (2 ^ answerBits))
    (actual : Fin K → Fin 2)
    (correctedWord : Fin K → Fin 2)
    (correctedPoly p : Polynomial F)
    (hp : p = correctedPoly)
    (hinput : ∀ (i : proximityInputSlot direction pivot line inputPoint) (t : F),
      inputPoint i.1 = canonicalLinePoint direction pivot line t →
        ∃ b : Fin 2,
          structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
              binaryFieldValue b ∧
            view (Sum.inr i) = binarySymbolEncode hbits b)
    (hword : ∀ i : proximityInputSlot direction pivot line inputPoint,
      word i.1 = binarySymbolEncode hbits (actual i.1))
    (hinputWord : ∀ i : proximityInputSlot direction pivot line inputPoint,
      proximityWord (Sum.inr i) = word i.1)
    (hcorrected : ∀ i : proximityInputSlot direction pivot line inputPoint,
      correctedWord i.1 =
        if zmodTwoToBool (basis.repr
          (correctedPoly.eval (proximityInputWitness i)) ⟨2, by omega⟩)
        then 1 else 0) :
    (Fintype.card F : ℝ) /
          (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
        finiteFieldLineEventDensity
          (inputMismatchEvent inputPoint actual correctedWord) direction
          (line.1, line.2.1) ≤
      relativeDistance proximityWord view := by
  classical
  let L := proximityInputSlot direction pivot line inputPoint
  let C := proximityQuerySlot direction pivot line inputPoint
  have hsubset := structuredProximityAccepts_inputMismatch_subset_of_eq
    basis hh4 inputPoint hbits direction pivot line view word actual correctedWord
      correctedPoly p hp hinput hword hcorrected
  let e : L ↪ C := ⟨Sum.inr, Sum.inr_injective⟩
  have hsubsetFull :
      (Finset.univ.filter (fun i : L => actual i.1 ≠ correctedWord i.1)).map e ⊆
        (Finset.univ.filter (fun z : C => proximityWord z ≠ view z)) := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨i, hi, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change proximityWord (Sum.inr i) ≠ view (Sum.inr i)
    rw [hinputWord i]
    exact hsubset i (Finset.mem_filter.mp hi).2
  have hcard :
      (Finset.univ.filter (fun i : L => actual i.1 ≠ correctedWord i.1)).card ≤
        (Finset.univ.filter (fun z : C => proximityWord z ≠ view z)).card := by
    have hcard' := Finset.card_le_card hsubsetFull
    simpa [e] using hcard'
  have hdensity := finiteFieldLineEventDensity_inputMismatch_eq_card_ratio
    line hdir inputPoint hinj actual correctedWord
  have hcardFpos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hCpos : 0 < (Fintype.card C : ℝ) := by
    exact_mod_cast ((Fintype.card_pos_iff).2 (show Nonempty C from ⟨Sum.inl 0⟩))
  calc
    (Fintype.card F : ℝ) / (Fintype.card C : ℝ) *
          finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint actual correctedWord) direction
            (line.1, line.2.1) =
        ((Finset.univ.filter (fun i : L => actual i.1 ≠ correctedWord i.1)).card : ℝ) /
          (Fintype.card C : ℝ) := by
      rw [hdensity]
      field_simp [ne_of_gt hcardFpos]
      rfl
    _ ≤ (hammingDistance proximityWord view : ℝ) / (Fintype.card C : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hCpos)
    _ = relativeDistance proximityWord view := by
      unfold relativeDistance
      rfl

/-- On a line where the Claim 8.5 local repair event holds with threshold `τ`, every accepted
proximity view is far from the actual view: the distance to the accepted views is at least the
minimum of the input-slot fraction times `τ` and the line fraction times `1/2`. -/
theorem distanceToCode_ge_min_of_claim85LocalRepair
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {K answerBits f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (inputPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    [Fintype (proximityQuerySlot direction pivot line inputPoint)]
    [DecidableEq (proximityQuerySlot direction pivot line inputPoint)]
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (word : Fin K → Fin (2 ^ answerBits))
    (proximityWord : proximityQuerySlot direction pivot line inputPoint →
      Fin (2 ^ answerBits))
    (actual : Fin K → Fin 2)
    (correctedWord : Fin K → Fin 2)
    (actualField : F → F)
    (correctedPoly : Polynomial F)
    (d : ℕ) (τ : ℝ)
    (hcode : {view : proximityQuerySlot direction pivot line inputPoint →
        Fin (2 ^ answerBits) |
        structuredProximityAccepts basis hh4 inputPoint hbits d
          direction pivot line view}.Nonempty)
    (hdecode : ∀ t : F,
      fieldSymbolDecode (proximityWord (Sum.inl t)) = some (actualField t))
    (hword : ∀ i : proximityInputSlot direction pivot line inputPoint,
      word i.1 = binarySymbolEncode hbits (actual i.1))
    (hinputWord : ∀ i : proximityInputSlot direction pivot line inputPoint,
      proximityWord (Sum.inr i) = word i.1)
    (hcorrected : ∀ i : proximityInputSlot direction pivot line inputPoint,
      correctedWord i.1 =
        if zmodTwoToBool (basis.repr
          (correctedPoly.eval (proximityInputWitness i)) ⟨2, by omega⟩)
        then 1 else 0)
    (hrepair : claim85LocalRepairEvent
      (fun _ : canonicalLineCarrier (F := F) pivot => actualField)
      (fun _ => correctedPoly)
      (fun s : canonicalLineCarrier (F := F) pivot =>
        claim85InputRepairDistance
          (fun s : canonicalLineCarrier (F := F) pivot =>
            finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
            (s.1, s.2.1))
          (fun s : canonicalLineCarrier (F := F) pivot =>
            finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint actual correctedWord) direction
              (s.1, s.2.1)) s)
      d τ line) :
    min ((Fintype.card (proximityInputSlot direction pivot line inputPoint) : ℝ) /
      (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) * τ)
      ((Fintype.card F : ℝ) /
      (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
        (1 / 2 : ℝ)) ≤
      distanceToCode
        {view : proximityQuerySlot direction pivot line inputPoint →
            Fin (2 ^ answerBits) |
          structuredProximityAccepts basis hh4 inputPoint hbits d
            direction pivot line view}
        proximityWord := by
  classical
  let C : Set (proximityQuerySlot direction pivot line inputPoint →
      Fin (2 ^ answerBits)) :=
    {view | structuredProximityAccepts basis hh4 inputPoint hbits d
      direction pivot line view}
  let β : ℝ := (Fintype.card F : ℝ) /
    (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
      (1 / 2 : ℝ)
  let α : ℝ :=
    (Fintype.card (proximityInputSlot direction pivot line inputPoint) : ℝ) /
      (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) * τ
  have hqueryNonempty :
      Nonempty (proximityQuerySlot direction pivot line inputPoint) := ⟨Sum.inl 0⟩
  have hinputLift (view : proximityQuerySlot direction pivot line inputPoint →
      Fin (2 ^ answerBits)) :
      (Fintype.card (proximityInputSlot direction pivot line inputPoint) : ℝ) /
          (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
          relativeDistance
            (fun i : proximityInputSlot direction pivot line inputPoint => word i.1)
            (fun i => view (Sum.inr i)) ≤
        relativeDistance proximityWord view := by
    let L := proximityInputSlot direction pivot line inputPoint
    let e : L ↪ proximityQuerySlot direction pivot line inputPoint :=
      ⟨Sum.inr, Sum.inr_injective⟩
    have hsubset :
        (Finset.univ.filter (fun i : L => word i.1 ≠ view (Sum.inr i))).map e ⊆
          (Finset.univ.filter (fun z : proximityQuerySlot direction pivot line inputPoint =>
            proximityWord z ≠ view z)) := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨i, hi, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change proximityWord (Sum.inr i) ≠ view (Sum.inr i)
      rw [hinputWord i]
      exact (Finset.mem_filter.mp hi).2
    have hham :
        hammingDistance
            (fun i : L => word i.1) (fun i => view (Sum.inr i)) ≤
          hammingDistance proximityWord view := by
      have hcard' := Finset.card_le_card hsubset
      simpa [hammingDistance, e] using hcard'
    have hqueryPos :
        0 < (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) := by
      exact_mod_cast ((Fintype.card_pos_iff).2 hqueryNonempty)
    have hweight : 0 ≤
        (Fintype.card L : ℝ) /
          (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) := by
      positivity
    by_cases hLzero : Fintype.card L = 0
    · have hzeroWeight :
          (Fintype.card (proximityInputSlot direction pivot line inputPoint) : ℝ) = 0 := by
        exact_mod_cast hLzero
      rw [hzeroWeight]
      simpa using (relativeDistance_nonneg proximityWord view)
    · have hLpos : 0 < (Fintype.card L : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hLzero
      calc
        (Fintype.card L : ℝ) /
              (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
            relativeDistance
              (fun i : L => word i.1) (fun i => view (Sum.inr i)) =
            (hammingDistance (fun i : L => word i.1)
              (fun i => view (Sum.inr i)) : ℝ) /
              (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) := by
          unfold relativeDistance
          field_simp [ne_of_gt hLpos, ne_of_gt hqueryPos]
        _ ≤ (hammingDistance proximityWord view : ℝ) /
              (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hham) (le_of_lt hqueryPos)
        _ = relativeDistance proximityWord view := by
          rfl
  have hbranch : ∀ view ∈ C,
      α ≤ relativeDistance proximityWord view ∨
        β ≤ relativeDistance proximityWord view := by
    intro view hview
    rcases hview with ⟨p, hpdeg, hpdecode, hpinput⟩
    by_cases hp : p = correctedPoly
    · left
      have hinputDistance := relativeDistance_proximityView_ge_inputRepair_of_eq
        basis hh4 inputPoint hbits direction pivot line hdir hinj view word actual
        correctedWord correctedPoly p hp hpinput hword hcorrected
      have hτ : τ ≤ claim85InputRepairDistance
          (fun s : canonicalLineCarrier (F := F) pivot =>
            finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
              (s.1, s.2.1))
          (fun s : canonicalLineCarrier (F := F) pivot =>
            finiteFieldLineEventDensity
              (inputMismatchEvent inputPoint actual correctedWord) direction
                (s.1, s.2.1)) line := (hrepair p hpdeg).1 hp
      have hweight : 0 ≤
          (Fintype.card (proximityInputSlot direction pivot line inputPoint) : ℝ) /
            (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) := by
        positivity
      calc
        α ≤ (Fintype.card (proximityInputSlot direction pivot line inputPoint) : ℝ) /
              (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
            claim85InputRepairDistance
              (fun s : canonicalLineCarrier (F := F) pivot =>
                finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
                  (s.1, s.2.1))
              (fun s : canonicalLineCarrier (F := F) pivot =>
                finiteFieldLineEventDensity
                  (inputMismatchEvent inputPoint actual correctedWord) direction
                    (s.1, s.2.1)) line := by
          exact mul_le_mul_of_nonneg_left hτ hweight
        _ ≤ (Fintype.card (proximityInputSlot direction pivot line inputPoint) : ℝ) /
              (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
            relativeDistance
              (fun i : proximityInputSlot direction pivot line inputPoint => word i.1)
              (fun i => view (Sum.inr i)) := by
          exact mul_le_mul_of_nonneg_left hinputDistance hweight
        _ ≤ relativeDistance proximityWord view := hinputLift view
    · right
      have hhalf := (hrepair p hpdeg).2 hp
      exact (show β ≤ relativeDistance proximityWord view from
        relativeDistance_proximityView_ge_half_of_fieldDistance
          hcard proximityWord view actualField p hdecode hpdecode hhalf)
  have hforall : ∀ view ∈ C,
      min α β ≤ relativeDistance proximityWord view := by
    intro view hview
    rcases hbranch view hview with hτ | hβ
    · exact (min_le_left _ _).trans hτ
    · exact (min_le_right _ _).trans hβ
  have hmin := distanceToCode_ge_sub_relativeDistance_of_forall hcode
    (a := min α β) (r := proximityWord) (q := proximityWord) hforall
  simpa [C, α, β, relativeDistance, hammingDistance] using hmin

theorem distanceToCode_ge_min_of_claim85LocalRepair_mismatchDensity
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {K answerBits f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (inputPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    [Fintype (proximityQuerySlot direction pivot line inputPoint)]
    [DecidableEq (proximityQuerySlot direction pivot line inputPoint)]
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (word : Fin K → Fin (2 ^ answerBits))
    (proximityWord : proximityQuerySlot direction pivot line inputPoint →
      Fin (2 ^ answerBits))
    (actual : Fin K → Fin 2)
    (correctedWord : Fin K → Fin 2)
    (actualField : F → F)
    (correctedPoly : Polynomial F)
    (codeDegree repairDegree : ℕ) (τ : ℝ)
    (hcodeRepair : codeDegree ≤ repairDegree)
    (hcode : {view : proximityQuerySlot direction pivot line inputPoint →
        Fin (2 ^ answerBits) |
        structuredProximityAccepts basis hh4 inputPoint hbits codeDegree
          direction pivot line view}.Nonempty)
    (hdecode : ∀ t : F,
      fieldSymbolDecode (proximityWord (Sum.inl t)) = some (actualField t))
    (hword : ∀ i : proximityInputSlot direction pivot line inputPoint,
      word i.1 = binarySymbolEncode hbits (actual i.1))
    (hinputWord : ∀ i : proximityInputSlot direction pivot line inputPoint,
      proximityWord (Sum.inr i) = word i.1)
    (hcorrected : ∀ i : proximityInputSlot direction pivot line inputPoint,
      correctedWord i.1 =
        if zmodTwoToBool (basis.repr
          (correctedPoly.eval (proximityInputWitness i)) ⟨2, by omega⟩)
        then 1 else 0)
    (hrepair : claim85LocalRepairEvent
      (fun _ : canonicalLineCarrier (F := F) pivot => actualField)
      (fun _ => correctedPoly)
      (fun s : canonicalLineCarrier (F := F) pivot =>
        claim85InputRepairDistance
          (fun s : canonicalLineCarrier (F := F) pivot =>
            finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
            (s.1, s.2.1))
          (fun s : canonicalLineCarrier (F := F) pivot =>
            finiteFieldLineEventDensity
            (inputMismatchEvent inputPoint actual correctedWord) direction
              (s.1, s.2.1)) s)
      repairDegree τ line) :
    min
      ((Fintype.card F : ℝ) /
        (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
        finiteFieldLineEventDensity
          (inputMismatchEvent inputPoint actual correctedWord) direction
          (line.1, line.2.1))
      ((Fintype.card F : ℝ) /
        (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
        (1 / 2 : ℝ)) ≤
      distanceToCode
        {view : proximityQuerySlot direction pivot line inputPoint →
            Fin (2 ^ answerBits) |
          structuredProximityAccepts basis hh4 inputPoint hbits codeDegree
            direction pivot line view}
        proximityWord := by
  classical
  let C : Set (proximityQuerySlot direction pivot line inputPoint →
      Fin (2 ^ answerBits)) :=
    {view | structuredProximityAccepts basis hh4 inputPoint hbits codeDegree
      direction pivot line view}
  let α : ℝ :=
    (Fintype.card F : ℝ) /
      (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
      finiteFieldLineEventDensity
        (inputMismatchEvent inputPoint actual correctedWord) direction
        (line.1, line.2.1)
  let β : ℝ :=
    (Fintype.card F : ℝ) /
      (Fintype.card (proximityQuerySlot direction pivot line inputPoint) : ℝ) *
      (1 / 2 : ℝ)
  have hbranch : ∀ view ∈ C,
      α ≤ relativeDistance proximityWord view ∨
        β ≤ relativeDistance proximityWord view := by
    intro view hview
    rcases hview with ⟨p, hpdeg, hpdecode, hpinput⟩
    by_cases hp : p = correctedPoly
    · left
      exact relativeDistance_proximityView_ge_mismatchDensity_of_eq
        basis hh4 inputPoint hbits direction pivot line hdir hinj view proximityWord word
        actual correctedWord correctedPoly p hp hpinput hword hinputWord hcorrected
    · right
      exact relativeDistance_proximityView_ge_half_of_fieldDistance
        hcard proximityWord view actualField p hdecode hpdecode
          ((hrepair p (hpdeg.trans hcodeRepair)).2 hp)
  have hforall : ∀ view ∈ C,
      min α β ≤ relativeDistance proximityWord view := by
    intro view hview
    rcases hbranch view hview with hα | hβ
    · exact (min_le_left _ _).trans hα
    · exact (min_le_right _ _).trans hβ
  have hmin := distanceToCode_ge_sub_relativeDistance_of_forall hcode
    (a := min α β) (r := proximityWord) (q := proximityWord) hforall
  simpa [C, α, β, relativeDistance, hammingDistance] using hmin

set_option maxHeartbeats 1200000 in
theorem commonTwoIndexCorrectedInputWord_eq_canonicalLineRestriction_on_inputSlot
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F) :
    let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := PCP.BGHSV04.TwoIndex.FanoutRoute.RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let inputPoint : Fin n → (Fin (0 + 1) → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    ∀ (i : proximityInputSlot (Y := Y) (K := n) (n := 0)
        direction pivot line inputPoint) (t : F),
      inputPoint i.1 = canonicalLinePoint direction pivot line t →
      commonTwoIndexCorrectedInputWord basis hh4 X hXf A i.1 =
        if zmodTwoToBool (basis.repr
          ((canonicalLineRestriction line.2.1 (direction line.1)
            (A ⟨0, commonTwoIndexLayerPos X⟩)).eval t)
            ⟨2, by omega⟩)
        then 1 else 0 := by
  dsimp
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := PCP.BGHSV04.TwoIndex.FanoutRoute.RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let inputPoint : Fin n → (Fin (0 + 1) → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  intro i t hpoint
  let hNF := commonTwoIndexOneInputNodePerVar X
  have hgrid : commonTwoIndexInputPoint basis hBf hB X i.1 =
      fun q => structuredBinaryBlockNode basis hXf
        (twoIndexInputGrid D hNF i.1 q) := by
    simpa [commonTwoIndexInputPoint, D, hX, hXf, hNF] using
      (twoIndexInputLocation_gridPoint D basis hXf hNF i.1)
  rw [commonTwoIndexCorrectedInputWord]
  rw [canonicalLineRestriction_canonicalLinePoint_eval]
  rw [← hpoint, hgrid]

set_option maxHeartbeats 1200000 in
/-- The weighted distance of the short PCP's local view from acceptance, on a random string whose
low line satisfies the Claim 8.5 local repair event, is at least the proximity-query fraction of
the view times the minimum of `|F| / |proximity slot|` times the line's mismatch density and
`|F| / |proximity slot| · 1/2`. -/
theorem explicitShortQueryWeightedDistance_ge_proximity_claim85
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {Y : Type*} [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K f answerBits : ℕ}
    {assignmentDegree constraintDegree degreeBound repairDegree : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hdir : direction r.lowLine.1 (pivot r.lowLine.1) ≠ 0)
    (actual : Fin K → Fin 2)
    (correctedWord : Fin K → Fin 2)
    (correctedPoly : Polynomial F)
    (τ : ℝ)
    (hcodeRepair : degreeBound ≤ repairDegree)
    (hinput : ∀ i, input i = binarySymbolEncode hbits (actual i))
    (hcorrected : ∀ i : proximityInputSlot direction pivot r.lowLine assignmentPoint,
      correctedWord i.1 =
        if zmodTwoToBool (basis.repr
          (correctedPoly.eval (proximityInputWitness i)) ⟨2, by omega⟩)
        then 1 else 0)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s))
    (hrepair : claim85LocalRepairEvent
      (fun _ t => bundledFieldOracle assignment constraint
        (canonicalLinePoint direction pivot r.lowLine t) (assignmentSlot ⟨0, hl⟩))
      (fun _ => correctedPoly)
      (fun s => claim85InputRepairDistance
        (fun s => finiteFieldLineEventDensity
          (inputLocationEvent assignmentPoint) direction (s.1, s.2.1))
        (fun s => finiteFieldLineEventDensity
          (inputMismatchEvent assignmentPoint actual correctedWord) direction
            (s.1, s.2.1)) s)
      repairDegree τ r.lowLine) :
    letI : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
      shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
    letI : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
    letI : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
      shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
    letI : Fintype (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
    letI : DecidableEq (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
    letI : Nonempty (algebraicQuerySlot F l 0 H) :=
      ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
    letI : Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
      ⟨Sum.inl 0⟩
    (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
        (Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
      min
        ((Fintype.card F : ℝ) /
          (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          finiteFieldLineEventDensity (inputMismatchEvent assignmentPoint actual correctedWord)
            direction (r.lowLine.1, r.lowLine.2.1))
        ((Fintype.card F : ℝ) /
          (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          (1 / 2 : ℝ)) ≤
      explicitShortQueryWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
        edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ r
        input proofLocal := by
  classical
  let : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
  let : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
  let : Fintype (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : DecidableEq (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : Nonempty (algebraicQuerySlot F l 0 H) :=
    ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
  let : Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    ⟨Sum.inl 0⟩
  let localWord : (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) → Fin (2 ^ answerBits) :=
    fun q => combineProof input proofLocal
      (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q)
  let proxWord : proximityQuerySlot direction pivot r.lowLine assignmentPoint →
      Fin (2 ^ answerBits) := fun q => localWord (Sum.inr q)
  let actualField : F → F := fun t =>
    bundledFieldOracle assignment constraint
      (canonicalLinePoint direction pivot r.lowLine t) (assignmentSlot ⟨0, hl⟩)
  have hcode :
      {view : proximityQuerySlot direction pivot r.lowLine assignmentPoint →
          Fin (2 ^ answerBits) |
        structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
          direction pivot r.lowLine view}.Nonempty := by
    rcases structuredProximityAccepts_nonempty basis hh4 assignmentPoint hbits degreeBound
        direction pivot r.lowLine hcard with ⟨view, hview, _⟩
    exact ⟨view, hview⟩
  have hdecode : ∀ t : F, fieldSymbolDecode (proxWord (Sum.inl t)) =
      some (actualField t) := by
    intro t
    have hread := shortQueryCanonicalReadback_proximity_of_unbundled
      hcard hl assignmentPoint direction pivot nodes nextLayer gamma₀ gamma₁
      assignment constraint input proofLocal hencode r (Sum.inl t)
    rw [show proxWord (Sum.inl t) =
        combineProof input proofLocal
          (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes
            nextLayer gamma₀ gamma₁ r (Sum.inr (Sum.inl t))) by rfl]
    rw [hread]
    exact fieldSymbolDecode_encode hcard _
  have hinputWord : ∀ i : proximityInputSlot direction pivot r.lowLine assignmentPoint,
      proxWord (Sum.inr i) = input i.1 := by
    intro i
    have hread := shortQueryCanonicalReadback_proximity_of_unbundled
      hcard hl assignmentPoint direction pivot nodes nextLayer gamma₀ gamma₁
      assignment constraint input proofLocal hencode r (Sum.inr i)
    simpa [proxWord, localWord] using hread
  have hinput' : ∀ i : proximityInputSlot direction pivot r.lowLine assignmentPoint,
      input i.1 = binarySymbolEncode hbits (actual i.1) := by
    intro i
    exact hinput i.1
  have hline := distanceToCode_ge_min_of_claim85LocalRepair_mismatchDensity
    basis hh4 assignmentPoint hbits direction pivot r.lowLine hdir
      hinj hcard input proxWord actual correctedWord actualField correctedPoly
      (codeDegree := degreeBound) (repairDegree := repairDegree) (τ := τ)
        hcodeRepair hcode hdecode
      hinput' hinputWord hcorrected hrepair
  have hnonneg : 0 ≤
      (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) /
        (Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l 0 H → Fin (2 ^ answerBits) |
            algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          (fun q => localWord (Sum.inl q)) := by
    exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _)
  calc
    (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        min
          ((Fintype.card F : ℝ) /
            (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
            finiteFieldLineEventDensity (inputMismatchEvent assignmentPoint actual correctedWord)
              direction (r.lowLine.1, r.lowLine.2.1))
          ((Fintype.card F : ℝ) /
            (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
            (1 / 2 : ℝ)) ≤
        (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode
            {view : proximityQuerySlot direction pivot r.lowLine assignmentPoint →
                Fin (2 ^ answerBits) |
              structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
                direction pivot r.lowLine view}
            proxWord := by
      exact mul_le_mul_of_nonneg_left hline (by positivity)
    _ ≤
        (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode
            {view : algebraicQuerySlot F l 0 H → Fin (2 ^ answerBits) |
              algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ r view}
            (fun q => localWord (Sum.inl q)) +
        (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode
            {view : proximityQuerySlot direction pivot r.lowLine assignmentPoint →
                Fin (2 ^ answerBits) |
              structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
                direction pivot r.lowLine view}
            proxWord := le_add_of_nonneg_left hnonneg
    _ = explicitShortQueryWeightedDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
        edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ r
        input proofLocal := by
      rfl

theorem avg_queryCard_mul_distance_ge_of_good
    {Line : Type*} [Fintype Line] [Nonempty Line]
    {fieldCard algebraicCard : ℕ} {queryCard : Line → ℕ}
    {distance : Line → ℝ} {good : Line → Prop} {p m : ℝ}
    (hfieldCard : 0 < fieldCard)
    (hqueryCard : ∀ s, 0 < queryCard s)
    (hqueryBound : ∀ s, queryCard s ≤ 2 * fieldCard)
    (hdistance_nonneg : ∀ s, 0 ≤ distance s)
    (hdistance : ∀ s, good s →
      (fieldCard : ℝ) / (queryCard s : ℝ) * m ≤ distance s)
    (hm : 0 ≤ m)
    (hgood : p ≤ eventProb good) :
    (fieldCard : ℝ) * p * m ≤
      ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) *
        Probability.avg (fun s =>
          (queryCard s : ℝ) /
              ((algebraicCard + queryCard s : ℕ) : ℝ) * distance s) := by
  classical
  have hfieldCard' : 0 < (fieldCard : ℝ) := by
    exact_mod_cast hfieldCard
  let carrier : ℝ := ((algebraicCard + 2 * fieldCard : ℕ) : ℝ)
  let threshold : ℝ := (fieldCard : ℝ) / carrier * m
  have hcarrier : 0 < carrier := by
    dsimp [carrier]
    positivity
  have hthreshold : 0 ≤ threshold := by
    dsimp [threshold]
    positivity
  have hpoint : ∀ s,
      (if good s then threshold else 0) ≤
        (queryCard s : ℝ) /
            ((algebraicCard + queryCard s : ℕ) : ℝ) * distance s := by
    intro s
    have hquery : 0 < (queryCard s : ℝ) := by
      exact_mod_cast hqueryCard s
    have hqueryNat : 0 < queryCard s := hqueryCard s
    have hden : 0 < ((algebraicCard + queryCard s : ℕ) : ℝ) := by
      have hdenNat : 0 < algebraicCard + queryCard s := by
        omega
      exact_mod_cast hdenNat
    have hbound : (queryCard s : ℝ) ≤ 2 * (fieldCard : ℝ) := by
      exact_mod_cast hqueryBound s
    by_cases hs : good s
    · rw [ite_eq_left hs]
      have hden_le : ((algebraicCard + queryCard s : ℕ) : ℝ) ≤ carrier := by
        dsimp [carrier]
        norm_num [Nat.cast_add, Nat.cast_mul] at *
        linarith
      calc
        threshold =
            ((fieldCard : ℝ) * m) / carrier := by
              dsimp [threshold]
              ring
        _ ≤ ((fieldCard : ℝ) * m) /
            ((algebraicCard + queryCard s : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hfieldCard') hm)
            hden hden_le
        _ = (queryCard s : ℝ) /
            ((algebraicCard + queryCard s : ℕ) : ℝ) *
            ((fieldCard : ℝ) / (queryCard s : ℝ) * m) := by
          field_simp [ne_of_gt hquery, ne_of_gt hden]
        _ ≤ (queryCard s : ℝ) /
            ((algebraicCard + queryCard s : ℕ) : ℝ) * distance s :=
          mul_le_mul_of_nonneg_left (hdistance s hs) (by positivity)
    · rw [ite_eq_right hs]
      exact mul_nonneg (by positivity) (hdistance_nonneg s)
  have hindicator :
      Probability.avg (fun s => if good s then 1 else 0) = eventProb good := by
    unfold eventProb
    rfl
  have havgpoint :
      Probability.avg (fun s => if good s then threshold else 0) ≤
        Probability.avg (fun s =>
          (queryCard s : ℝ) /
              ((algebraicCard + queryCard s : ℕ) : ℝ) * distance s) :=
    Probability.avg_le_avg hpoint
  have havgthreshold :
      Probability.avg (fun s => if good s then threshold else 0) =
        threshold * eventProb good := by
    calc
      Probability.avg (fun s => if good s then threshold else 0) =
          Probability.avg (fun s => threshold * (if good s then 1 else 0)) := by
        apply congrArg Probability.avg
        funext s
        by_cases hs : good s <;> simp [hs]
      _ = threshold * Probability.avg (fun s => if good s then 1 else 0) := by
        rw [Probability.avg_mul_left]
      _ = threshold * eventProb good := by
        rw [hindicator]
  have havglower :
      threshold * p ≤
        Probability.avg (fun s =>
          (queryCard s : ℝ) /
              ((algebraicCard + queryCard s : ℕ) : ℝ) * distance s) := by
    calc
      threshold * p ≤ threshold * eventProb good :=
        mul_le_mul_of_nonneg_left hgood hthreshold
      _ = Probability.avg (fun s => if good s then threshold else 0) :=
        havgthreshold.symm
      _ ≤ Probability.avg (fun s =>
          (queryCard s : ℝ) /
              ((algebraicCard + queryCard s : ℕ) : ℝ) * distance s) :=
        havgpoint
  calc
    (fieldCard : ℝ) * p * m = carrier * (threshold * p) := by
      dsimp [threshold]
      field_simp [ne_of_gt hcarrier]
    _ ≤ carrier *
        Probability.avg (fun s =>
          (queryCard s : ℝ) /
              ((algebraicCard + queryCard s : ℕ) : ℝ) * distance s) :=
      mul_le_mul_of_nonneg_left havglower (le_of_lt hcarrier)
    _ = ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) *
      Probability.avg (fun s =>
        (queryCard s : ℝ) /
            ((algebraicCard + queryCard s : ℕ) : ℝ) * distance s) := by
      rfl

theorem avg_queryCard_mul_min_density_ge_of_good
    {Line : Type*} [Fintype Line] [Nonempty Line]
    {fieldCard algebraicCard : ℕ} {queryCard : Line → ℕ}
    {distance density : Line → ℝ} {good : Line → Prop} {p m : ℝ}
    (hfieldCard : 0 < fieldCard)
    (hqueryCard : ∀ s, 0 < queryCard s)
    (hqueryBound : ∀ s, queryCard s ≤ 2 * fieldCard)
    (hdistance_nonneg : ∀ s, 0 ≤ distance s)
    (hline : ∀ s, good s →
      min ((fieldCard : ℝ) / (queryCard s : ℝ) * density s)
          ((fieldCard : ℝ) / (queryCard s : ℝ) * (1 / 2 : ℝ)) ≤ distance s)
    (hdensity : ∀ s, good s → p ≤ density s)
    (hm : 0 ≤ m)
    (hmp : m ≤ p)
    (hmhalf : m ≤ (1 / 2 : ℝ))
    (hgood : p ≤ eventProb good) :
    (fieldCard : ℝ) * p * m ≤
      ((algebraicCard + 2 * fieldCard : ℕ) : ℝ) *
        Probability.avg (fun s =>
          (queryCard s : ℝ) /
              ((algebraicCard + queryCard s : ℕ) : ℝ) * distance s) := by
  apply avg_queryCard_mul_distance_ge_of_good
    hfieldCard hqueryCard hqueryBound hdistance_nonneg ?_ hm hgood
  intro s hs
  have hcoef : 0 ≤ (fieldCard : ℝ) / (queryCard s : ℝ) := by
    positivity
  have hmp' : m ≤ density s := hmp.trans (hdensity s hs)
  have hleft :
      (fieldCard : ℝ) / (queryCard s : ℝ) * m ≤
        (fieldCard : ℝ) / (queryCard s : ℝ) * density s :=
    mul_le_mul_of_nonneg_left hmp' hcoef
  have hright :
      (fieldCard : ℝ) / (queryCard s : ℝ) * m ≤
        (fieldCard : ℝ) / (queryCard s : ℝ) * (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hmhalf hcoef
  exact (le_min hleft hright).trans (hline s hs)

theorem eventProb_and_not_ge_sub
    {Line : Type*} [Fintype Line]
    {good bad : Line → Prop} {pGood pBad : ℝ}
    (hgood : pGood ≤ eventProb good)
    (hbad : eventProb bad ≤ pBad) :
    pGood - pBad ≤ eventProb (fun s => good s ∧ ¬ bad s) := by
  have hcover : ∀ s, good s →
      (good s ∧ ¬ bad s) ∨ bad s := by
    intro s hs
    by_cases hb : bad s
    · exact Or.inr hb
    · exact Or.inl ⟨hs, hb⟩
  have hgood' : eventProb good ≤
      eventProb (fun s => (good s ∧ ¬ bad s) ∨ bad s) :=
    Probability.eventProb_mono hcover
  have hor := Probability.eventProb_or_le
    (fun s => good s ∧ ¬ bad s) bad
  linarith

set_option maxHeartbeats 1200000 in
/-- For the common two-index verifier, with probability at least `1 - samplingDelta / 3` over a
random line, the Claim 8.5 local repair event holds and the line's mismatch density is at least
the global mismatch density minus `samplingDelta / 648` times the input density. -/
theorem commonTwoIndex_claim85_repair_event_with_mismatch_density
    {n B f repairDegree : ℕ} {ε samplingDelta inputFarDelta lambda : ℝ}
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hn : 0 < n)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (A : commonTwoIndexLayerIndex X → MvPolynomial (Fin 1) F)
    (assignment : commonTwoIndexLayerIndex X → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (hdir : ∀ y : Y, direction y ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hdegreeA : (A ⟨0, commonTwoIndexLayerPos X⟩).totalDegree ≤ repairDegree)
    (hcloseA : relativeDistance (assignment ⟨0, commonTwoIndexLayerPos X⟩)
      (fun x => MvPolynomial.eval x (A ⟨0, commonTwoIndexLayerPos X⟩)) < 8 * ε)
    (hinput : commonTwoIndexInputFar basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) W inputFarDelta
      (commonTwoIndexLayerPos X) A)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcard : repairDegree + 1 ≤ Fintype.card F)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 *
          Probability.eventProb (inputLocationEvent
            (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) :
    let zeroLayer : commonTwoIndexLayerIndex X :=
      ⟨0, commonTwoIndexLayerPos X⟩
    let inputPoint := commonTwoIndexInputPoint basis hBf hB X
    let inputEvent := inputLocationEvent inputPoint
    let mismatchEvent :=
      commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A
    let correctedPoly : PCP.BGHSV04.canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir) → Polynomial F :=
      fun s => canonicalLineRestriction s.2.1 (direction s.1)
        (A zeroLayer)
    1 - samplingDelta / 3 ≤
      Probability.eventProb (fun s : PCP.BGHSV04.canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdir) =>
        claim85LocalRepairEvent
          (fun _ t => assignment zeroLayer
            (s.2.1 + subfieldLineMap (K := F) (F := F) 1
              (direction s.1) t))
          correctedPoly
          (claim85InputRepairDistance
            (fun s => finiteFieldLineEventDensity inputEvent direction
              (s.1, s.2.1))
            (fun s => finiteFieldLineEventDensity mismatchEvent direction
              (s.1, s.2.1)))
          repairDegree (inputFarDelta - samplingDelta / 324) s ∧
        ¬ (finiteFieldLineEventDensity mismatchEvent direction
            (s.1, s.2.1) <
          Probability.eventProb mismatchEvent -
            samplingDelta / 648 * Probability.eventProb inputEvent)) := by
  classical
  dsimp
  let zeroLayer : commonTwoIndexLayerIndex X :=
    ⟨0, commonTwoIndexLayerPos X⟩
  let inputPoint := commonTwoIndexInputPoint basis hBf hB X
  let inputEvent := inputLocationEvent inputPoint
  let mismatchEvent :=
    commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A
  let correctedPoly : PCP.BGHSV04.canonicalLineCarrier (F := F)
      (nonzeroDirectionPivot (F := F) direction hdir) → Polynomial F :=
    fun s => canonicalLineRestriction s.2.1 (direction s.1) (A zeroLayer)
  have hmu : 0 < Probability.eventProb inputEvent := by
    rw [eventProb_inputLocationEvent_eq_card_ratio inputPoint
      (commonTwoIndexInputPoint_injective basis hBf hB X)]
    have hncard : 0 < Fintype.card (Fin n) := by
      exact Fintype.card_pos_iff.mpr ⟨⟨0, hn⟩⟩
    have hΩcard : 0 < Fintype.card (Fin 1 → F) := by
      exact Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
    positivity
  have hsub : ∀ x, mismatchEvent x → inputEvent x := by
    intro x hx
    exact commonTwoIndexInputMismatchEvent_le_inputLocationEvent
      basis hBf hB hh4 X W A hx
  have hparamCard := hparam
  rw [commonTwoIndex_inputLocationEvent_prob basis hBf hB X] at hparamCard
  have hrepair :=
    commonTwoIndex_claim85_inputRepair
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (lambda := lambda) basis hh4 hBf hB hn X W A assignment direction hdir hsmall
      hlambda hsamplingDelta hdegreeA hcloseA hinput hε hinput_lt hinput_le_one
      hdegree_param hcard hparamCard hproof_param
  have hbad :=
    claim85_canonical_input_mismatch_density_bad_probability_le_of_smallBias
      (F := F) inputEvent mismatchEvent direction hdir lambda samplingDelta hsmall
      (le_of_lt hlambda) hsamplingDelta hmu hsub (by
        simpa [inputEvent] using hparam)
  have hcombined := eventProb_and_not_ge_sub
    (pGood := 1 - samplingDelta / 4) (pBad := samplingDelta / 12)
    hrepair hbad
  convert hcombined using 1; ring

/-- If every element of a nonempty set `C` is `α`-far from `word` or `β`-far from `reference`,
and `word` is `η`-close to `reference`, then `word` is at distance at least `min α (β - η)`
from `C`. -/
theorem distanceToCode_ge_min_of_two_relativeDistance_branches
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    {C : Set (Index → Alphabet)} {word reference : Index → Alphabet}
    {α β η : ℝ} (hC : C.Nonempty)
    (hbranch : ∀ v ∈ C,
      α ≤ relativeDistance word v ∨ β ≤ relativeDistance reference v)
    (href : relativeDistance word reference ≤ η) :
    min α (β - η) ≤ distanceToCode C word := by
  have hforall : ∀ v ∈ C, min α (β - η) ≤ relativeDistance word v := by
    intro v hv
    rcases hbranch v hv with hα | hβ
    · exact (min_le_left _ _).trans hα
    · have htri := hammingDistance_sub_le
        (x := reference) (y := word) (z := v)
      have htri' : relativeDistance reference v ≤
          relativeDistance reference word + relativeDistance word v := by
        unfold relativeDistance at *
        have hnum : (hammingDistance reference v : ℝ) ≤
            hammingDistance reference word + hammingDistance word v := by
          exact_mod_cast htri
        calc
          _ ≤ (hammingDistance reference word + hammingDistance word v : ℝ) /
              (Fintype.card Index : ℝ) :=
            div_le_div_of_nonneg_right hnum (by positivity)
          _ = (hammingDistance reference word : ℝ) /
              (Fintype.card Index : ℝ) +
                (hammingDistance word v : ℝ) /
                  (Fintype.card Index : ℝ) := by ring
      have hsymm : relativeDistance reference word = relativeDistance word reference := by
        unfold relativeDistance
        congr 1
        simp [hammingDistance, ne_comm]
      have hβ : β - η ≤ relativeDistance word v := by
        linarith [hβ, htri', href, hsymm]
      exact (min_le_right _ _).trans hβ
  have hdist := distanceToCode_ge_sub_relativeDistance_of_forall hC
    (a := min α (β - η)) (r := word) (q := word) hforall
  simpa [relativeDistance, hammingDistance] using hdist

end
end
end PCP.BGHSV04
