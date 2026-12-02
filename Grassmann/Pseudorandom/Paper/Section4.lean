import Grassmann.Pseudorandom.ThreeWise.PairwiseZoomLevel
import Grassmann.Pseudorandom.ThreeWise.ZoomLevel
import Grassmann.Pseudorandom.ThreeWise.FourierExpansion
import Grassmann.Pseudorandom.ThreeRow.Dimensions
import Grassmann.Pseudorandom.ThreeRow.Uniformity
import Grassmann.Pseudorandom.Expansion.Theorem213

/-!
# Section 4 of Khot–Minzer–Safra: pairwise and three-wise estimates

Numbered statements for Section 4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006, cited below as TR18-006): the pairwise estimates of
Lemmas 4.1–4.3 for recursive zoom levels, also specialized to the zoom-level table of Theorem
2.13; the vanishing of three-wise correlations with a fresh block (Lemma 4.5); the Fourier
expansion of §4.2; and Theorem 4.4 for three-wise correlations in the normal form of Lemma 4.6.
The normal form of Lemma 4.6 itself is constructed in the `Grassmann.Pseudorandom.ThreeRow`
modules and is not restated here.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

/--
TR18-006 Lemma 4.1: distinct `i`-row spaces give zero pairwise correlation for
recursive zoom levels.
-/
theorem Paper.Section4.avg_zoomLevel_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F)
    (A C : FullRowRankMap (Fin i) (Fin (i + n))) (hrow : A.rowSpace ≠ C.rowSpace) :
    Probability.avg (fun x : HVertex (Fin (i + n)) V =>
        zoomLevel i n F
            (tupleLinearMapAction
              (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x) *
          zoomLevel i n F
            (tupleLinearMapAction
              (C : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) =
      0 := by
  exact FullRowRankMap.avg_zoomLevel_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
    B hB hF A C hrow

/--
TR18-006 Lemma 4.2: the square norm of a zoom level after any full-row-rank
matrix action is the beta ratio times the ambient Fourier-level norm.
-/
theorem Paper.Section4.avg_zoomLevel_tupleLinearMapAction_sq_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F)
    (A : FullRowRankMap (Fin i) (Fin (i + n))) :
    Probability.avg (fun x : HVertex (Fin (i + n)) V =>
        (zoomLevel i n F
          (tupleLinearMapAction
            (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) ^ 2) =
      ((beta i i : ℝ) / (beta i (i + n) : ℝ)) *
        Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel B F i x) ^ 2) := by
  exact
    FullRowRankMap.avg_zoomLevel_tupleLinearMapAction_sq_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
      B hB hF A

/--
TR18-006 Lemma 4.3: the intrinsic small-space zoom-level norm is bounded by the
paper's coarse beta-ratio estimate.
-/
theorem Paper.Section4.avg_zoomLevel_sq_le_pow_mul_avg_fourierLevel_sq_div
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hn : 0 < n) (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F) :
    Probability.avg (fun y : HVertex (Fin i) V => (zoomLevel i n F y) ^ 2) ≤
      (((2 : ℝ) ^ (i * i) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel B F i x) ^ 2)) /
        (2 : ℝ) ^ (i * (i + n))) := by
  exact FullRowRankMap.avg_zoomLevel_sq_le_pow_mul_avg_fourierLevel_sq_div
    hn B hB hF

/--
TR18-006 Lemma 4.2 for the zoom-level table of Theorem 2.13. The tuple length is recast from `l`
to `idx.1 + (l - idx.1)` to apply Lemma 4.2, and the resulting Fourier-level norm is transported
back to length `l`.
-/
theorem Paper.Section4.theorem213ZoomLevelTable_sq_avg_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1)) :
    Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) =
      ((beta idx.1 idx.1 : ℝ) / (beta idx.1 l : ℝ)) *
        Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
  let hLen : idx.1 + (l - idx.1) = l :=
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp idx.2)
  let G : HVertex (Fin (idx.1 + (l - idx.1))) V → ℝ :=
    recastTupleFunction hLen F
  have hzoom :
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (zoomLevel idx.1 (l - idx.1) G z) ^ 2) =
        ((beta idx.1 idx.1 : ℝ) / (beta idx.1 (idx.1 + (l - idx.1)) : ℝ)) *
          Probability.avg (fun x : HVertex (Fin (idx.1 + (l - idx.1))) V =>
            (fourierLevel B G idx.1 x) ^ 2) := by
    exact FullRowRankMap.avg_zoomLevel_sq_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
      B hB (F := G) (recastTupleFunction_basisInvariant hLen hBasis)
  have hrecast :
      Probability.avg (fun x : HVertex (Fin (idx.1 + (l - idx.1))) V =>
          (fourierLevel B G idx.1 x) ^ 2) =
        Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
    dsimp [G]
    rw [fourierLevel_recastTupleFunction hLen B F]
    change Probability.avg
        (recastTupleFunction hLen
          (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)) =
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)
    exact avg_recastTupleFunction hLen
      (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)
  rw [hrecast] at hzoom
  simpa [theorem213ZoomLevelTable, G, hLen] using hzoom

/--
TR18-006 Lemma 4.2 specialized to the Theorem 2.13 zoom-level table after an
arbitrary full-row-rank tuple action.
-/
theorem Paper.Section4.theorem213ZoomLevelTable_tupleLinearMapAction_sq_avg_eq_beta_mul_fourierLevel_sq
    {l d : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (C : FullRowRankMap (Fin idx.1) (Fin d)) :
    Probability.avg (fun y : HVertex (Fin d) V =>
        (theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((C : FullRowRankMap (Fin idx.1) (Fin d)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) y)) ^ 2) =
      ((beta idx.1 idx.1 : ℝ) / (beta idx.1 l : ℝ)) *
        Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
  rw [FullRowRankMap.avg_tupleLinearMapAction C
    (fun z : HVertex (Fin idx.1) V => (theorem213ZoomLevelTable F idx z) ^ 2)]
  exact
    Paper.Section4.theorem213ZoomLevelTable_sq_avg_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
      B hB hBasis idx

/--
TR18-006 Lemma 4.3 for the zoom-level table of Theorem 2.13. It holds for every `idx`; when
`idx.1 = l` the beta ratio is `1`.
-/
theorem Paper.Section4.theorem213ZoomLevelTable_sq_avg_le_pow_mul_avg_fourierLevel_sq_div
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1)) :
    Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) ≤
      (((2 : ℝ) ^ (idx.1 * idx.1) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)) /
        (2 : ℝ) ^ (idx.1 * l)) := by
  let eta : ℝ :=
    Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)
  have heta : 0 ≤ eta := by
    dsimp [eta]
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  have hratio :
      (beta idx.1 idx.1 : ℝ) / (beta idx.1 l : ℝ) ≤
        (2 : ℝ) ^ (idx.1 * idx.1) / (2 : ℝ) ^ (idx.1 * l) := by
    have hle : idx.1 ≤ l := Nat.lt_succ_iff.mp idx.2
    by_cases hlt : idx.1 < l
    · exact real_beta_self_div_beta_le_pow_ratio hlt
    · have hli : l ≤ idx.1 := Nat.le_of_not_gt hlt
      have hidx : idx.1 = l := le_antisymm hle hli
      have hbeta_pos : 0 < (beta idx.1 idx.1 : ℝ) := by
        exact_mod_cast beta_pos_of_le le_rfl
      have hpow_pos : 0 < (2 : ℝ) ^ (idx.1 * idx.1) := by positivity
      have hbeta_den_nat : beta idx.1 l = beta idx.1 idx.1 :=
        congrArg (fun n => beta idx.1 n) hidx.symm
      have hbeta_den : (beta idx.1 l : ℝ) = (beta idx.1 idx.1 : ℝ) := by
        exact_mod_cast hbeta_den_nat
      have hpow_den :
          (2 : ℝ) ^ (idx.1 * l) = (2 : ℝ) ^ (idx.1 * idx.1) := by
        congr 1
        exact congrArg (fun n => idx.1 * n) hidx.symm
      rw [hbeta_den, hpow_den]
      rw [div_self (ne_of_gt hbeta_pos), div_self (ne_of_gt hpow_pos)]
  rw [
    Paper.Section4.theorem213ZoomLevelTable_sq_avg_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
      B hB hBasis idx]
  calc
    ((beta idx.1 idx.1 : ℝ) / (beta idx.1 l : ℝ)) * eta ≤
        ((2 : ℝ) ^ (idx.1 * idx.1) / (2 : ℝ) ^ (idx.1 * l)) * eta :=
      mul_le_mul_of_nonneg_right hratio heta
    _ = ((2 : ℝ) ^ (idx.1 * idx.1) * eta) /
        (2 : ℝ) ^ (idx.1 * l) := by
      ring

/--
TR18-006 Lemma 4.3 specialized to the Theorem 2.13 zoom-level table after an
arbitrary full-row-rank tuple action.
-/
theorem Paper.Section4.theorem213ZoomLevelTable_tupleLinearMapAction_sq_avg_le_pow_mul_avg_fourierLevel_sq_div
    {l d : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (C : FullRowRankMap (Fin idx.1) (Fin d)) :
    Probability.avg (fun y : HVertex (Fin d) V =>
        (theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((C : FullRowRankMap (Fin idx.1) (Fin d)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) y)) ^ 2) ≤
      (((2 : ℝ) ^ (idx.1 * idx.1) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)) /
        (2 : ℝ) ^ (idx.1 * l)) := by
  rw [FullRowRankMap.avg_tupleLinearMapAction C
    (fun z : HVertex (Fin idx.1) V => (theorem213ZoomLevelTable F idx z) ^ 2)]
  exact Paper.Section4.theorem213ZoomLevelTable_sq_avg_le_pow_mul_avg_fourierLevel_sq_div
    B hB hBasis idx

/--
TR18-006 Lemma 4.3 for the Theorem 2.13 table with the level-`idx.1`
Fourier mass replaced by any upper bound `eta`.
-/
theorem Paper.Section4.lemma43_theorem213ZoomLevelTable_sq_avg_le_pow_mul_eta_div
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    {eta : ℝ}
    (heta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta) :
    Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) ≤
      (((2 : ℝ) ^ (idx.1 * idx.1) * eta) / (2 : ℝ) ^ (idx.1 * l)) := by
  have hbase :=
    Paper.Section4.theorem213ZoomLevelTable_sq_avg_le_pow_mul_avg_fourierLevel_sq_div
      B hB hBasis idx
  have hnum :
      (2 : ℝ) ^ (idx.1 * idx.1) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤
        (2 : ℝ) ^ (idx.1 * idx.1) * eta :=
    mul_le_mul_of_nonneg_left heta (by positivity)
  exact hbase.trans (div_le_div_of_nonneg_right hnum (by positivity))

/--
TR18-006 Lemma 4.3 for the Theorem 2.13 table after an arbitrary full-row-rank
tuple action, with the level-`idx.1` Fourier mass replaced by any upper bound
`eta`.
-/
theorem Paper.Section4.lemma43_theorem213ZoomLevelTable_tupleLinearMapAction_sq_avg_le_pow_mul_eta_div
    {l d : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (C : FullRowRankMap (Fin idx.1) (Fin d)) {eta : ℝ}
    (heta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta) :
    Probability.avg (fun y : HVertex (Fin d) V =>
        (theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((C : FullRowRankMap (Fin idx.1) (Fin d)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) y)) ^ 2) ≤
      (((2 : ℝ) ^ (idx.1 * idx.1) * eta) / (2 : ℝ) ^ (idx.1 * l)) := by
  rw [FullRowRankMap.avg_tupleLinearMapAction C
    (fun z : HVertex (Fin idx.1) V => (theorem213ZoomLevelTable F idx z) ^ 2)]
  exact Paper.Section4.lemma43_theorem213ZoomLevelTable_sq_avg_le_pow_mul_eta_div
    B hB hBasis idx heta

/--
TR18-006 Lemma 4.5 in normal-form coordinates: a fresh positive block in one
zoom-level factor makes the triple correlation vanish.
-/
theorem Paper.Section4.lemma45_avg_avg_mul_mul_zoomLevel_append_eq_zero_of_fresh_block
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t) {F : HVertex (Fin ((s + t) + n)) V → ℝ}
    (hF : BasisInvariant F) (f₁ f₂ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          f₁ b * f₂ b * zoomLevel (s + t) n F (Fin.append b w))) =
      0 := by
  exact avg_avg_mul_mul_zoomLevel_append_eq_zero_of_fresh_block ht hF f₁ f₂

/--
TR18-006 Lemma 4.5, symmetric normal-form version with the fresh zoom-level
factor in the first product position.
-/
theorem Paper.Section4.lemma45_avg_avg_zoomLevel_append_mul_mul_eq_zero_of_fresh_block
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t) {F : HVertex (Fin ((s + t) + n)) V → ℝ}
    (hF : BasisInvariant F) (f₂ f₃ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          zoomLevel (s + t) n F (Fin.append b w) * f₂ b * f₃ b)) =
      0 := by
  exact avg_avg_zoomLevel_append_mul_mul_eq_zero_of_fresh_block ht hF f₂ f₃

/--
TR18-006 Lemma 4.5, symmetric normal-form version with the fresh zoom-level
factor in the middle product position.
-/
theorem Paper.Section4.lemma45_avg_avg_mul_zoomLevel_append_mul_eq_zero_of_fresh_block
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t) {F : HVertex (Fin ((s + t) + n)) V → ℝ}
    (hF : BasisInvariant F) (f₁ f₃ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          f₁ b * zoomLevel (s + t) n F (Fin.append b w) * f₃ b)) =
      0 := by
  exact avg_avg_mul_zoomLevel_append_mul_eq_zero_of_fresh_block ht hF f₁ f₃

/--
TR18-006 Section 4.2 Fourier expansion of the Lemma 4.6 three-wise normal form.
-/
theorem Paper.Section4.threewise_fourierExpansion_eq_convolution
    {n m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (H₂ : HVertex (Fin (m + (n + m))) V → ℝ)
    (H₁ : HVertex (Fin (0 + (n + (m + m)))) V → ℝ) :
    Probability.avg (fun w : HVertex (Fin m) V =>
      Probability.avg (fun y : HVertex (Fin n) V =>
        Probability.avg (fun p : HVertex (Fin m) V =>
          Probability.avg (fun z : HVertex (Fin n) V =>
            Probability.avg (fun q : HVertex (Fin m) V =>
              H₂ (Fin.append w (Fin.append y p)) *
                H₂ (Fin.append w (Fin.append z q)) *
                  H₁ (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                    (Fin.append (fun j => y j + z j) (Fin.append p q)))))))) =
      ∑ T₀ : Fin n → V, ∑ W₀ : Fin m → V, ∑ P₀ : Fin m → V, ∑ Q₀ : Fin m → V,
        fourierCoeff B H₂ (Fin.append W₀ (Fin.append T₀ P₀)) *
          fourierCoeff B H₂ (Fin.append W₀ (Fin.append T₀ Q₀)) *
            fourierCoeff B H₁
              (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                (Fin.append T₀ (Fin.append P₀ Q₀))) := by
  exact ThreeWiseScalar.avg_threewise_fourierExpansion_eq_convolution B hB H₂ H₁

/--
TR18-006 Theorem 4.4 in the normal form of Lemma 4.6. Let `0 < tail` and `s + 2m + n ≤ r`. If
`F₂` and `F₁` are basis invariant, the level-`(s + 2m + n)` Fourier mass of `F₂` is at most
`eta`, and `F₁` is `0/1`-valued and `(s + n + 2m, ε)`-pseudorandom, then the average over the
common prefix `g` of the absolute
three-wise normal-form correlation is at most
`2^(3r³ + r²) · eta · √ε / 2^((2(s + 2m + n) - s - m)(s + 2m + n + tail))`.
-/
theorem Paper.Section4.theorem44_avg_abs_threewiseZoomNormalFormAverage_le_power
    {s n m tail r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (htail : 0 < tail) (hir : s + (m + (n + m)) ≤ r)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F₂ : HVertex (Fin ((s + (m + (n + m))) + tail)) V → ℝ}
    (hF₂ : BasisInvariant F₂)
    {F₁ : HVertex (Fin ((s + (0 + (n + (m + m)))) + tail)) V → ℝ}
    (hF₁ : BasisInvariant F₁)
    {eta eps : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin ((s + (m + (n + m))) + tail)) V =>
      (fourierLevel B F₂ (s + (m + (n + m))) x) ^ 2) ≤ eta)
    (hpr : HPseudorandom F₁ (s + (0 + (n + (m + m)))) eps)
    (h01 : ∀ x, F₁ x = 0 ∨ F₁ x = 1) :
    Probability.avg (fun g : HVertex (Fin s) V =>
        |ThreeWiseScalar.threewiseZoomNormalFormAverage F₂ F₁ g|) ≤
      ((2 : ℝ) ^ (3 * r ^ 3 + r ^ 2) * eta * √eps) /
        (2 : ℝ) ^
          ((2 * (s + (m + (n + m))) - s - m) *
            ((s + (m + (n + m))) + tail)) := by
  exact ThreeWiseScalar.avg_abs_threewiseZoomNormalFormAverage_le_power
    htail hir B hB hF₂ hF₁ heta hpr h01

/--
TR18-006 Theorem 4.4 in the normal form of Lemma 4.6, with the absolute value outside the
average over the common prefix; same hypotheses and bound as
`theorem44_avg_abs_threewiseZoomNormalFormAverage_le_power`.
-/
theorem Paper.Section4.theorem44_abs_avg_threewiseZoomNormalFormAverage_le_power
    {s n m tail r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (htail : 0 < tail) (hir : s + (m + (n + m)) ≤ r)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F₂ : HVertex (Fin ((s + (m + (n + m))) + tail)) V → ℝ}
    (hF₂ : BasisInvariant F₂)
    {F₁ : HVertex (Fin ((s + (0 + (n + (m + m)))) + tail)) V → ℝ}
    (hF₁ : BasisInvariant F₁)
    {eta eps : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin ((s + (m + (n + m))) + tail)) V =>
      (fourierLevel B F₂ (s + (m + (n + m))) x) ^ 2) ≤ eta)
    (hpr : HPseudorandom F₁ (s + (0 + (n + (m + m)))) eps)
    (h01 : ∀ x, F₁ x = 0 ∨ F₁ x = 1) :
    |Probability.avg (fun g : HVertex (Fin s) V =>
        ThreeWiseScalar.threewiseZoomNormalFormAverage F₂ F₁ g)| ≤
      ((2 : ℝ) ^ (3 * r ^ 3 + r ^ 2) * eta * √eps) /
        (2 : ℝ) ^
          ((2 * (s + (m + (n + m))) - s - m) *
            ((s + (m + (n + m))) + tail)) := by
  exact ThreeWiseScalar.abs_avg_threewiseZoomNormalFormAverage_le_power
    htail hir B hB hF₂ hF₁ heta hpr h01

end Grassmann.Pseudorandom
