import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Completeness

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Soundness

NO-side model for the mixed-slice compressed gadget.

The existing mixed-UG soundness theorem is stated for oracle-induced labelings.  A compressed
gadget labeling is already a labeling of query vertices, so this file records the exact conversion:
view a query-vertex labeling as an oracle, then apply the one-third mixed-UG decoding theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Reinterpret an arbitrary query-vertex labeling as a mixed-tester oracle. -/
def oracleOfQVertexLabeling
    {n r : ℕ} {V Label : Type}
    (ℓ : Slice.UniqueTester.QVertex n r V → Label) :
    Slice.UniqueTester.Oracle n r V Label :=
  fun v S i => ℓ (v, i, S)

@[simp]
theorem labelingOfOracle_oracleOfQVertexLabeling
    {n r : ℕ} {V Label : Type}
    (ℓ : Slice.UniqueTester.QVertex n r V → Label) :
    Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label)
        (oracleOfQVertexLabeling (n := n) (r := r) (V := V) (Label := Label) ℓ)
      =
    ℓ := by
  funext x
  rcases x with ⟨v, i, S⟩
  rfl

/--
High value for the one-third mixed-slice compressed game decodes to a coordinate outer labeling
with value at least `1 - 9 * eps`.
-/
theorem compressed_gadget_mixed_slice_soundness_model
    {n r : ℕ} {V Label E : Type}
    [Fintype Label] [DecidableEq Label] [Nonempty Label] [Fintype E]
    {eps : ℝ}
    (hr : 0 < r) (hrn : r ≤ n)
    (ℓ : Slice.UniqueTester.QVertex n r V → Label)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ))
    (hVal :
      (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          constr w).val ℓ
        ≥
      1 - eps) :
    ∃ i : Fin n,
      (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val
          (Slice.UniqueTester.coordLabeling (n := n) (V := V) (Label := Label)
            (Slice.UniqueTester.pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label)
              (oracleOfQVertexLabeling (n := n) (r := r) (V := V) (Label := Label) ℓ)) i)
        ≥
      1 - 9 * eps := by
  let A : Slice.UniqueTester.Oracle n r V Label :=
    oracleOfQVertexLabeling (n := n) (r := r) (V := V) (Label := Label) ℓ
  have hValA :
      (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          constr w).val
          (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label) A)
        ≥
      1 - eps := by
    simpa [A] using hVal
  exact
    UniqueGames.mixedUG_decode_soundness_oneThird (n := n) (r := r) (V := V) (Label := Label)
      (E := E) (eps := eps) hr hrn A constr w hposW hValA

/--
Contrapositive form: if every outer labeling has value below `1 - 9 * eps`, then no compressed
mixed-slice labeling has value at least `1 - eps`.
-/
theorem compressed_gadget_mixed_slice_no_high_value_of_outer_soundness
    {n r : ℕ} {V Label E : Type}
    [Fintype Label] [DecidableEq Label] [Nonempty Label] [Fintype E]
    {eps : ℝ}
    (hr : 0 < r) (hrn : r ≤ n)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ))
    (houter :
      ∀ lab : V → Label,
        (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val lab < 1 - 9 * eps) :
    ∀ ℓ : Slice.UniqueTester.QVertex n r V → Label,
      ¬
        (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
            (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
            (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
            (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
            constr w).val ℓ
          ≥
        1 - eps := by
  intro ℓ hVal
  rcases
      compressed_gadget_mixed_slice_soundness_model (n := n) (r := r) (V := V)
        (Label := Label) (E := E) (eps := eps) hr hrn ℓ constr w hposW hVal with
    ⟨i, hi⟩
  exact
    not_le_of_gt
      (houter
        (Slice.UniqueTester.coordLabeling (n := n) (V := V) (Label := Label)
          (Slice.UniqueTester.pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label)
            (oracleOfQVertexLabeling (n := n) (r := r) (V := V) (Label := Label) ℓ)) i))
      hi

/--
All-values one-third mixed-slice soundness.  If every outer labeling has value at most `ν`, then
every compressed mixed-slice labeling has value at most `(2 + ν) / 3`.
-/
theorem compressed_gadget_mixed_slice_soundness_two_thirds_of_outer_soundness
    {n r : ℕ} {V Label E : Type}
    [Fintype V] [DecidableEq V]
    [Fintype Label] [DecidableEq Label] [Nonempty Label]
    [Fintype E]
    {ν : ℝ}
    (hr : 0 < r) (hrn : r ≤ n)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ))
    (houter :
      ∀ lab : V → Label,
        (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val lab ≤ ν) :
    ∀ ℓ : Slice.UniqueTester.QVertex n r V → Label,
      (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          constr w).val ℓ
        ≤
      (2 + ν) / 3 := by
  classical
  intro ℓ
  let p : NNReal := ⟨(1 / 3 : ℝ), by positivity⟩
  let A : Slice.UniqueTester.Oracle n r V Label :=
    oracleOfQVertexLabeling (n := n) (r := r) (V := V) (Label := Label) ℓ
  let decoded : ℝ :=
    Slice.liftedVal (n := n) (V := V) (Label := Label) (E := E)
      (Slice.UniqueTester.pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A)
      constr w
  let edge : ℝ :=
    Slice.UniqueTester.acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
      A constr w
  let consU : ℝ :=
    Slice.UniqueTester.consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
      A constr w
  let consV : ℝ :=
    Slice.UniqueTester.consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
      A constr w
  have hpSum : p + p + p = 1 := by
    apply Subtype.ext
    change (1 / 3 : ℝ) + (1 / 3 : ℝ) + (1 / 3 : ℝ) = (1 : ℝ)
    norm_num
  have hmix :
      (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
          p p p constr w).val ℓ
        =
      Slice.UniqueTester.accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (p : ℝ) (p : ℝ) (p : ℝ) A constr w := by
    calc
      (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
          p p p constr w).val ℓ
          =
        (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
          p p p constr w).val
          (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label) A) := by
          simp [A]
      _ =
        Slice.UniqueTester.accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (p : ℝ) (p : ℝ) (p : ℝ) A constr w := by
          exact
            Slice.UniqueTester.mixUG_val_eq_accMixAvg (n := n) (r := r) (V := V)
              (Label := Label) (E := E) hr hrn hpSum A constr w hposW
  have hdecodedBase :
      decoded ≥ edge - Slice.UniqueTester.defectAvg (n := n) (r := r) (V := V) (Label := Label)
        (E := E) A constr w := by
    dsimp [decoded, edge]
    exact
      Slice.UniqueTester.val_pluralityDecodeOracle_ge_acceptAvg_sub_defectAvg
        (n := n) (r := r) (V := V) (Label := Label) (E := E)
        hr hrn A constr w hposW
  have hdef :
      Slice.UniqueTester.defectAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
          A constr w
        =
      (1 - consU) + (1 - consV) := by
    dsimp [consU, consV]
    exact
      Slice.UniqueTester.defectAvg_eq_one_sub_consUAvg_add_one_sub_consVAvg_of_pos
        (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w hposW
  have hedge :
      edge ≤ decoded + (1 - consU) + (1 - consV) := by
    rw [hdef] at hdecodedBase
    linarith
  have hdecodedEq :
      decoded =
        Probability.avg (fun i : Fin n =>
          (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val
            (Slice.UniqueTester.coordLabeling (n := n) (V := V) (Label := Label)
              (Slice.UniqueTester.pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) i)) := by
    dsimp [decoded]
    exact
      Slice.UniqueTester.newTester_val_eq_avg_outerUG_val_coordLabeling
        (n := n) (r := r) (V := V) (Label := Label) (E := E)
        hr hrn
        (Slice.UniqueTester.pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A)
        constr w hposW
  have hdecodedLe : decoded ≤ ν := by
    rw [hdecodedEq]
    unfold Probability.avg
    have hn_pos : 0 < n := lt_of_lt_of_le hr hrn
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    have hsum :
        (∑ i : Fin n,
          (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val
            (Slice.UniqueTester.coordLabeling (n := n) (V := V) (Label := Label)
              (Slice.UniqueTester.pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) i))
          ≤
        ∑ _i : Fin n, ν := by
      refine Finset.sum_le_sum ?_
      intro i _hi
      exact
        houter
          (Slice.UniqueTester.coordLabeling (n := n) (V := V) (Label := Label)
            (Slice.UniqueTester.pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) i)
    have hden_nonneg : 0 ≤ (Fintype.card (Fin n) : ℝ) := by
      exact Nat.cast_nonneg _
    have hdiv := div_le_div_of_nonneg_right hsum hden_nonneg
    have hconst :
        (∑ _i : Fin n, ν) / (Fintype.card (Fin n) : ℝ) = ν := by
      have hn_ne : (n : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt hn_pos
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      field_simp [hn_ne]
    exact hdiv.trans_eq hconst
  have hacc :
      Slice.UniqueTester.accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (p : ℝ) (p : ℝ) (p : ℝ) A constr w
        ≤
      (2 + ν) / 3 := by
    have hEdgeLe : edge ≤ ν + (1 - consU) + (1 - consV) := by
      linarith
    dsimp [Slice.UniqueTester.accMixAvg, edge, consU, consV, p] at hEdgeLe ⊢
    change
      (1 / 3 : ℝ) * edge + (1 / 3 : ℝ) * consU + (1 / 3 : ℝ) * consV
        ≤
      (2 + ν) / 3
    linarith
  simpa [p] using hmix.trans_le hacc

/--
Exact self-consistency baseline for the one-third mixed-slice gadget.  A labeling induced by a
single outer labeling satisfies both consistency tests perfectly, so its mixed value is
`2 / 3` plus one third of the outer value.  This records the intrinsic two-thirds barrier for
using this agreement gadget directly as a small-soundness inner verifier.
-/
theorem mixedSlice_oneThird_selfConsistency_baseline
    {n r : ℕ} {V Label E : Type}
    [Fintype Label] [DecidableEq Label] [Nonempty Label] [Fintype E]
    (hr : 0 < r) (hrn : r ≤ n)
    (ℓ : V → Label)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ)) :
    (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
        (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
        (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
        constr w).val
        (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label)
          (Slice.UniqueTester.oracleOfLabeling (n := n) (r := r) ℓ))
      =
    (2 + (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val ℓ) / 3 := by
  let p : NNReal := ⟨(1 / 3 : ℝ), by positivity⟩
  have hpSum : p + p + p = 1 := by
    apply Subtype.ext
    change (1 / 3 : ℝ) + (1 / 3 : ℝ) + (1 / 3 : ℝ) = (1 : ℝ)
    norm_num
  have hbase :=
    UniqueGames.mixedUG_completeness (n := n) (r := r) (V := V) (Label := Label)
      (E := E) (pEdge := p) (pU := p) (pV := p) hr hrn hpSum ℓ constr w hposW
  calc
    (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
        (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
        (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
        constr w).val
        (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label)
          (Slice.UniqueTester.oracleOfLabeling (n := n) (r := r) ℓ))
        =
      (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
        p p p constr w).val
        (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label)
          (Slice.UniqueTester.oracleOfLabeling (n := n) (r := r) ℓ)) := by
        rfl
    _ =
      (p : ℝ) * (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val ℓ + (p : ℝ) + (p : ℝ) :=
        hbase
    _ = (2 + (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val ℓ) / 3 := by
        change
          (1 / 3 : ℝ) * (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val ℓ
              + (1 / 3 : ℝ) + (1 / 3 : ℝ)
            =
          (2 + (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val ℓ) / 3
        ring

/--
Build the one-third mixed-slice compressed gap instance from outer completeness and a strict outer
soundness threshold.  The parameter `epsSound` is the mixed-tester decoding loss parameter:
outer value below `1 - 9 * epsSound` rules out compressed value at least `1 - epsSound`.
-/
def longCodeCompressedMixedSliceOneThirdGapInstance_of_outerUG_value_one_and_soundness
    {p : Prop} {ε δ epsSound : ℝ} {n r : ℕ}
    {V Label E : Type}
    [Fintype V] [DecidableEq V]
    [Fintype Label] [DecidableEq Label] [Nonempty Label]
    [Fintype E]
    (hε : 0 < ε)
    (hr : 0 < r) (hrn : r ≤ n)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ))
    (hδ : 1 - epsSound ≤ δ)
    (hpToOuter :
      p →
        ∃ ℓ : V → Label,
          (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val ℓ = 1)
    (hnoToOuterSound :
      ¬ p →
        ∀ lab : V → Label,
          (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val lab < 1 - 9 * epsSound) :
    LongCodeCompressedMixedSliceGapInstance p ε δ := by
  classical
  let oneThird : NNReal := ⟨(1 / 3 : ℝ), by positivity⟩
  have hsum : oneThird + oneThird + oneThird = 1 := by
    apply Subtype.ext
    change (1 / 3 : ℝ) + (1 / 3 : ℝ) + (1 / 3 : ℝ) = (1 : ℝ)
    norm_num
  refine
    longCodeCompressedMixedSliceGapInstance_of_outerUG_value_one
      (p := p) (ε := ε) (δ := δ) (n := n) (r := r) (V := V) (Label := Label)
      (E := E) hε hr hrn (pEdge := oneThird) (pU := oneThird) (pV := oneThird)
      hsum constr w hposW hpToOuter ?_
  intro hno ℓ
  have hnotHigh :
      ¬
        (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
            oneThird oneThird oneThird constr w).val ℓ
          ≥
        1 - epsSound := by
    simpa [oneThird] using
      compressed_gadget_mixed_slice_no_high_value_of_outer_soundness
        (n := n) (r := r) (V := V) (Label := Label) (E := E) (eps := epsSound)
        hr hrn constr w hposW (hnoToOuterSound hno) ℓ
  have hlt :
      (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
          oneThird oneThird oneThird constr w).val ℓ
        <
      1 - epsSound :=
    lt_of_not_ge hnotHigh
  exact (le_of_lt hlt).trans hδ

end

end UniqueGames.ConstantRegime
