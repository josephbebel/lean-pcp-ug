import Grassmann.Pseudorandom.Theorem215.Boundary.FourRowSpaceSpanBridge

/-!
# Reduction of the local correlation and `L²` masses of the zoom factors

For Theorem 2.15 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), this file reduces the local correlation bound to a bound on the
generated-span correlation, bounds the four-correlation by Cauchy–Schwarz over the pairs
`(1,3)` and `(4,2)`, and computes the `L²` masses of the zoom-level factors (Lemmas 4.2 and 4.3
for the Theorem 2.13 zoom-level table). When the two coefficient maps of a pair have
complementary projections, these give the pair bound `pairTermBound i i l η ε` directly.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/--
The Theorem 2.15 local bound follows from the same bound for the generated-span correlation.
-/
theorem MainTheorem.Boundary.levelCorrelation_bound_of_generatedSpanCorrelation_bound
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    {eta eps : ℝ}
    (hgenerated :
      |MainTheorem.Boundary.generatedSpanCorrelation F idx A| ≤
        ((2 : ℝ) ^ (7 * idx.1 ^ 3) * eta * eps) /
          (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    |MainTheorem.Boundary.levelCorrelation F idx A| ≤
      ((2 : ℝ) ^ (7 * idx.1 ^ 3) * eta * eps) /
        (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
  rw [MainTheorem.Boundary.levelCorrelation_eq_generatedSpanCorrelation F idx A]
  exact hgenerated

/--
Cauchy–Schwarz for the common-ambient four-correlation: its absolute value is at most
`√(pair mass (1,3)) · √(pair mass (4,2))` (zero-based: the pairs `(0,2)` and `(3,1)`).
-/
theorem MainTheorem.Boundary.commonAmbientCorrelation_abs_le_pairL2
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) :
    |MainTheorem.Boundary.commonAmbientCorrelation F idx C| ≤
      Real.sqrt (MainTheorem.Boundary.commonAmbientPairSqMass F idx C 0 2) *
        Real.sqrt (MainTheorem.Boundary.commonAmbientPairSqMass F idx C 3 1) := by
  let f : HVertex (Fin d) V → ℝ :=
    fun y =>
      CommonAmbient.Factor.commonAmbientFactor F idx C 0 y *
        CommonAmbient.Factor.commonAmbientFactor F idx C 2 y
  let g : HVertex (Fin d) V → ℝ :=
    fun y =>
      CommonAmbient.Factor.commonAmbientFactor F idx C 3 y *
        CommonAmbient.Factor.commonAmbientFactor F idx C 1 y
  have hpoint :
      (fun y : HVertex (Fin d) V =>
          ∏ s : Fin 4, CommonAmbient.Factor.commonAmbientFactor F idx C s y) =
        fun y => f y * g y := by
    funext y
    dsimp [f, g]
    rw [MainTheorem.Boundary.fin4_product_eq_explicit]
    ring
  unfold MainTheorem.Boundary.commonAmbientCorrelation
  rw [hpoint]
  dsimp [MainTheorem.Boundary.commonAmbientPairSqMass, f, g]
  exact abs_avg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq f g

/--
Cauchy–Schwarz for the generated-coordinate four-correlation: its absolute value is at most
`√(pair mass (1,3)) · √(pair mass (4,2))`. This is the final step of the Fourier argument of
Sections 6 and 7.
-/
theorem MainTheorem.Boundary.generatedSpanCorrelation_abs_le_pairL2
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) :
    |MainTheorem.Boundary.generatedSpanCorrelation F idx A| ≤
      Real.sqrt (MainTheorem.Boundary.generatedSpanPairSqMass F idx A 0 2) *
        Real.sqrt (MainTheorem.Boundary.generatedSpanPairSqMass F idx A 3 1) := by
  let f : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V → ℝ :=
    fun y =>
      MainTheorem.Boundary.generatedSpanFactor F idx A 0 y *
        MainTheorem.Boundary.generatedSpanFactor F idx A 2 y
  let g : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V → ℝ :=
    fun y =>
      MainTheorem.Boundary.generatedSpanFactor F idx A 3 y *
        MainTheorem.Boundary.generatedSpanFactor F idx A 1 y
  have hpoint :
      (fun y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
          ∏ s : Fin 4, MainTheorem.Boundary.generatedSpanFactor F idx A s y) =
        fun y => f y * g y := by
    funext y
    dsimp [f, g]
    rw [MainTheorem.Boundary.fin4_product_eq_explicit]
    ring
  unfold MainTheorem.Boundary.generatedSpanCorrelation
  rw [hpoint]
  dsimp [MainTheorem.Boundary.generatedSpanPairSqMass, f, g]
  exact abs_avg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq f g

/--
For a full-row-rank map `C` into `F₂^d`, the average over `V^d` of the squared zoom-level table
evaluated along `C` equals the average of the squared zoom-level table over `V^idx`.
-/
theorem MainTheorem.Boundary.theorem213ZoomLevelTable_tupleLinearMapAction_sq_avg_eq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : FullRowRankMap (Fin idx.1) (Fin d)) :
    Probability.avg (fun y : HVertex (Fin d) V =>
        (theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((C : FullRowRankMap (Fin idx.1) (Fin d)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) y)) ^ 2) =
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  exact FullRowRankMap.avg_tupleLinearMapAction C
    (fun z : HVertex (Fin idx.1) V => (theorem213ZoomLevelTable F idx z) ^ 2)

/--
Each generated-coordinate factor has the same `L²` mass as the zoom-level table itself, because
its factor map is full-row-rank.
-/
theorem MainTheorem.Boundary.generatedSpanFactor_sq_avg_eq
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4) :
    Probability.avg (fun y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
        (MainTheorem.Boundary.generatedSpanFactor F idx A s y) ^ 2) =
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  exact MainTheorem.Boundary.theorem213ZoomLevelTable_tupleLinearMapAction_sq_avg_eq
    F idx (FullRowRankMap.fourRowSpaceFactorMap A s)

/--
Each common-ambient factor has the same `L²` mass as the zoom-level table itself, because its map
`C s` is full-row-rank.
-/
theorem MainTheorem.Boundary.commonAmbientFactor_sq_avg_eq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4) :
    Probability.avg (fun y : HVertex (Fin d) V =>
        (CommonAmbient.Factor.commonAmbientFactor F idx C s y) ^ 2) =
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  exact MainTheorem.Boundary.theorem213ZoomLevelTable_tupleLinearMapAction_sq_avg_eq
    F idx (C s)

/--
The `L²` mass of the Theorem 2.13 zoom-level table: Lemma 4.2 of TR18-006 gives
`E[(zoom table)²] = (β(i,i) / β(i,l)) · E[(F^{=i})²]` for basis-invariant `F`. The proof applies
the lemma to `F` recast on `Fin (i + (l - i))` coordinates and transports back.
-/
theorem MainTheorem.Boundary.theorem213ZoomLevelTable_sq_avg_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
    {l : ℕ} {V : Type v}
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
The `L²` mass of the zoom-level table along any full-row-rank map, in terms of the level-`idx.1`
Fourier mass of `F`.
-/
theorem MainTheorem.Boundary.theorem213ZoomLevelTable_tupleLinearMapAction_sq_avg_eq_beta_mul_fourierLevel_sq
    {l d : ℕ} {V : Type v}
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
  rw [MainTheorem.Boundary.theorem213ZoomLevelTable_tupleLinearMapAction_sq_avg_eq
    F idx C]
  exact
    MainTheorem.Boundary.theorem213ZoomLevelTable_sq_avg_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
      B hB hBasis idx

/--
The `L²` mass of one generated-coordinate factor, in terms of the level-`idx.1` Fourier mass of
`F`.
-/
theorem MainTheorem.Boundary.generatedSpanFactor_sq_avg_eq_beta_mul_fourierLevel_sq
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4) :
    Probability.avg (fun y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
        (MainTheorem.Boundary.generatedSpanFactor F idx A s y) ^ 2) =
      ((beta idx.1 idx.1 : ℝ) / (beta idx.1 l : ℝ)) *
        Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
  rw [MainTheorem.Boundary.generatedSpanFactor_sq_avg_eq F idx A s]
  exact
    MainTheorem.Boundary.theorem213ZoomLevelTable_sq_avg_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
      B hB hBasis idx

/--
The `L²` mass of one common-ambient factor, in terms of the level-`idx.1` Fourier mass of `F`.
-/
theorem MainTheorem.Boundary.commonAmbientFactor_sq_avg_eq_beta_mul_fourierLevel_sq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4) :
    Probability.avg (fun y : HVertex (Fin d) V =>
        (CommonAmbient.Factor.commonAmbientFactor F idx C s y) ^ 2) =
      ((beta idx.1 idx.1 : ℝ) / (beta idx.1 l : ℝ)) *
        Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
  rw [MainTheorem.Boundary.commonAmbientFactor_sq_avg_eq F idx C s]
  exact
    MainTheorem.Boundary.theorem213ZoomLevelTable_sq_avg_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
      B hB hBasis idx

/--
If the coefficient maps of the factors `s` and `t` have complementary projections, the
generated-coordinate pair-square mass equals `((β(i,i) / β(i,l)) · E[(F^{=i})²])²`.
-/
theorem MainTheorem.Boundary.generatedSpanPairSqMass_eq_beta_mul_fourierLevel_sq_sq_of_projections
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s t : Fin 4)
    (L : (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2] (Fin idx.1 → F2))
    (R : (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2] (Fin idx.1 → F2))
    (hLA : L.comp (MainTheorem.Boundary.generatedSpanCoeffMap A s) = LinearMap.id)
    (hLC : L.comp (MainTheorem.Boundary.generatedSpanCoeffMap A t) = 0)
    (hRA : R.comp (MainTheorem.Boundary.generatedSpanCoeffMap A s) = 0)
    (hRC : R.comp (MainTheorem.Boundary.generatedSpanCoeffMap A t) = LinearMap.id) :
    MainTheorem.Boundary.generatedSpanPairSqMass F idx A s t =
      (((beta idx.1 idx.1 : ℝ) / (beta idx.1 l : ℝ)) *
        MainTheorem.Boundary.fourierLevelSqMass B F idx) ^ 2 := by
  rw [MainTheorem.Boundary.generatedSpanPairSqMass_eq_zoomLevel_sq_avg_sq_of_projections
    B hB F idx A s t L R hLA hLC hRA hRC]
  rw [
    MainTheorem.Boundary.theorem213ZoomLevelTable_sq_avg_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
      B hB hBasis idx]
  rfl

/--
If the coefficient maps of the factors `s` and `t` have complementary projections, the
common-ambient pair-square mass equals `((β(i,i) / β(i,l)) · E[(F^{=i})²])²`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_beta_mul_fourierLevel_sq_sq_of_projections
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (L : (Fin d → F2) →ₗ[F2] (Fin idx.1 → F2))
    (R : (Fin d → F2) →ₗ[F2] (Fin idx.1 → F2))
    (hLA : L.comp (MainTheorem.Boundary.commonAmbientCoeffMap C s) = LinearMap.id)
    (hLC : L.comp (MainTheorem.Boundary.commonAmbientCoeffMap C t) = 0)
    (hRA : R.comp (MainTheorem.Boundary.commonAmbientCoeffMap C s) = 0)
    (hRC : R.comp (MainTheorem.Boundary.commonAmbientCoeffMap C t) = LinearMap.id) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      (((beta idx.1 idx.1 : ℝ) / (beta idx.1 l : ℝ)) *
        MainTheorem.Boundary.fourierLevelSqMass B F idx) ^ 2 := by
  rw [MainTheorem.Boundary.commonAmbientPairSqMass_eq_zoomLevel_sq_avg_sq_of_projections
    B hB F idx C s t L R hLA hLC hRA hRC]
  rw [
    MainTheorem.Boundary.theorem213ZoomLevelTable_sq_avg_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
      B hB hBasis idx]
  rfl

/--
The Lemma 4.3 beta-ratio bound `β(i,i) / β(i,l) ≤ 2^(i²) / 2^(i l)` for `i ≤ l`.

The case `i < l` is `real_beta_self_div_beta_le_pow_ratio`; when `i = l`, both ratios are one.
-/
theorem real_beta_self_div_beta_le_pow_ratio_of_le {i l : ℕ} (h : i ≤ l) :
    (beta i i : ℝ) / (beta i l : ℝ) ≤
      (2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l) := by
  by_cases hlt : i < l
  · exact real_beta_self_div_beta_le_pow_ratio hlt
  · have hli : l ≤ i := Nat.le_of_not_gt hlt
    have hil : i = l := le_antisymm h hli
    subst l
    have hbeta_pos : 0 < (beta i i : ℝ) := by
      exact_mod_cast beta_pos_of_le le_rfl
    have hpow_pos : 0 < (2 : ℝ) ^ (i * i) := by positivity
    rw [div_self (ne_of_gt hbeta_pos), div_self (ne_of_gt hpow_pos)]

/--
For `i ≤ l` and `0 ≤ η ≤ ε`, the square `((β(i,i) / β(i,l)) · η)²` is at most
`pairTermBound i i l η ε`, the Theorem 2.15 pair bound with `d = i`.
-/
theorem MainTheorem.Boundary.beta_mul_eta_sq_le_pairTermBound_self
    {i l : ℕ} {eta eps : ℝ} (hil : i ≤ l)
    (heta : 0 ≤ eta) (heps : 0 ≤ eps) (heta_eps : eta ≤ eps) :
    (((beta i i : ℝ) / (beta i l : ℝ)) * eta) ^ 2 ≤
      MainTheorem.Boundary.pairTermBound i i l eta eps := by
  let ratio : ℝ := (beta i i : ℝ) / (beta i l : ℝ)
  have hbeta_num_pos : 0 < (beta i i : ℝ) := by
    exact_mod_cast beta_pos_of_le le_rfl
  have hbeta_den_pos : 0 < (beta i l : ℝ) := by
    exact_mod_cast beta_pos_of_le hil
  have hratio_nonneg : 0 ≤ ratio := by
    dsimp [ratio]
    exact div_nonneg (le_of_lt hbeta_num_pos) (le_of_lt hbeta_den_pos)
  have hdenom_nonneg : 0 ≤ (2 : ℝ) ^ (i * l) := by positivity
  have hratio_pow :
      ratio ≤ (2 : ℝ) ^ (i ^ 2) / (2 : ℝ) ^ (i * l) := by
    dsimp [ratio]
    simpa [pow_two] using real_beta_self_div_beta_le_pow_ratio_of_le hil
  have hi_sq_le_six_cube : i ^ 2 ≤ 6 * i ^ 3 := by
    by_cases hi : i = 0
    · subst i
      norm_num
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi
      nlinarith [Nat.succ_le_of_lt hi_pos]
  have hpow_le :
      (2 : ℝ) ^ (i ^ 2) / (2 : ℝ) ^ (i * l) ≤
        (2 : ℝ) ^ (6 * i ^ 3) / (2 : ℝ) ^ (i * l) := by
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi_sq_le_six_cube)
      hdenom_nonneg
  have hl2 :
      ratio * eta ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * l) := by
    calc
      ratio * eta ≤ ((2 : ℝ) ^ (i ^ 2) / (2 : ℝ) ^ (i * l)) * eta :=
        mul_le_mul_of_nonneg_right hratio_pow heta
      _ = ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * l) := by
        ring
  have hbase :
      ratio * eta ≤ ((2 : ℝ) ^ (6 * i ^ 3) * eps) / (2 : ℝ) ^ (i * l) := by
    calc
      ratio * eta ≤ ((2 : ℝ) ^ (i ^ 2) / (2 : ℝ) ^ (i * l)) * eta :=
        mul_le_mul_of_nonneg_right hratio_pow heta
      _ ≤ ((2 : ℝ) ^ (i ^ 2) / (2 : ℝ) ^ (i * l)) * eps :=
        mul_le_mul_of_nonneg_left heta_eps
          (div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (i ^ 2)) hdenom_nonneg)
      _ ≤ ((2 : ℝ) ^ (6 * i ^ 3) / (2 : ℝ) ^ (i * l)) * eps :=
        mul_le_mul_of_nonneg_right hpow_le heps
      _ = ((2 : ℝ) ^ (6 * i ^ 3) * eps) / (2 : ℝ) ^ (i * l) := by
        ring
  have hprod :=
    FourWiseScalar.mul_le_termBound_of_le_lemma320Bound_of_le_l2Bound
      (d := i) (i := i) (ell := l)
      (baseMass := ratio * eta) (l2Mass := ratio * eta)
      heta heps (mul_nonneg hratio_nonneg heta) hbase hl2
  calc
    (ratio * eta) ^ 2 = (ratio * eta) * (ratio * eta) := by ring
    _ ≤ MainTheorem.Boundary.pairTermBound i i l eta eps := hprod

/--
If the coefficient maps of the factors `s` and `t` have complementary projections and `F` is a
`0/1`-valued, basis-invariant, `(r, ε)`-pseudorandom function, the generated-coordinate
pair-square mass is at most `pairTermBound i i l η ε` with `η` the level-`i` Fourier mass.
-/
theorem MainTheorem.Boundary.generatedSpanPairSqMass_le_pairTermBound_self_of_projections
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) {eps : ℝ} (hpr : HPseudorandom F r eps)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s t : Fin 4)
    (L : (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2] (Fin idx.1 → F2))
    (R : (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2] (Fin idx.1 → F2))
    (hLA : L.comp (MainTheorem.Boundary.generatedSpanCoeffMap A s) = LinearMap.id)
    (hLC : L.comp (MainTheorem.Boundary.generatedSpanCoeffMap A t) = 0)
    (hRA : R.comp (MainTheorem.Boundary.generatedSpanCoeffMap A s) = 0)
    (hRC : R.comp (MainTheorem.Boundary.generatedSpanCoeffMap A t) = LinearMap.id) :
    MainTheorem.Boundary.generatedSpanPairSqMass F idx A s t ≤
      MainTheorem.Boundary.pairTermBound idx.1 idx.1 l
        (MainTheorem.Boundary.fourierLevelSqMass B F idx) eps := by
  have heta : 0 ≤ MainTheorem.Boundary.fourierLevelSqMass B F idx :=
    MainTheorem.Boundary.fourierLevelSqMass_nonneg B F idx
  have heta_eps :
      MainTheorem.Boundary.fourierLevelSqMass B F idx ≤ eps :=
    MainTheorem.Boundary.fourierLevelSqMass_le_eps_of_pseudorandom
      B hB h01 idx hpr
  have heps : 0 ≤ eps := heta.trans heta_eps
  rw [MainTheorem.Boundary.generatedSpanPairSqMass_eq_beta_mul_fourierLevel_sq_sq_of_projections
    B hB hBasis idx A s t L R hLA hLC hRA hRC]
  exact MainTheorem.Boundary.beta_mul_eta_sq_le_pairTermBound_self
    (Nat.lt_succ_iff.mp idx.2) heta heps heta_eps

/--
The common-ambient version of
`MainTheorem.Boundary.generatedSpanPairSqMass_le_pairTermBound_self_of_projections`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_le_pairTermBound_self_of_projections
    {l d r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) {eps : ℝ} (hpr : HPseudorandom F r eps)
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (L : (Fin d → F2) →ₗ[F2] (Fin idx.1 → F2))
    (R : (Fin d → F2) →ₗ[F2] (Fin idx.1 → F2))
    (hLA : L.comp (MainTheorem.Boundary.commonAmbientCoeffMap C s) = LinearMap.id)
    (hLC : L.comp (MainTheorem.Boundary.commonAmbientCoeffMap C t) = 0)
    (hRA : R.comp (MainTheorem.Boundary.commonAmbientCoeffMap C s) = 0)
    (hRC : R.comp (MainTheorem.Boundary.commonAmbientCoeffMap C t) = LinearMap.id) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1 idx.1 l
        (MainTheorem.Boundary.fourierLevelSqMass B F idx) eps := by
  have heta : 0 ≤ MainTheorem.Boundary.fourierLevelSqMass B F idx :=
    MainTheorem.Boundary.fourierLevelSqMass_nonneg B F idx
  have heta_eps :
      MainTheorem.Boundary.fourierLevelSqMass B F idx ≤ eps :=
    MainTheorem.Boundary.fourierLevelSqMass_le_eps_of_pseudorandom
      B hB h01 idx hpr
  have heps : 0 ≤ eps := heta.trans heta_eps
  rw [MainTheorem.Boundary.commonAmbientPairSqMass_eq_beta_mul_fourierLevel_sq_sq_of_projections
    B hB hBasis idx C s t L R hLA hLC hRA hRC]
  exact MainTheorem.Boundary.beta_mul_eta_sq_le_pairTermBound_self
    (Nat.lt_succ_iff.mp idx.2) heta heps heta_eps

/--
Lemma 4.3 of TR18-006 for the Theorem 2.13 zoom-level table:
`E[(zoom table)²] ≤ 2^(i²) E[(F^{=i})²] / 2^(i l)` for basis-invariant `F`.
-/
theorem MainTheorem.Boundary.theorem213ZoomLevelTable_sq_avg_le_pow_mul_avg_fourierLevel_sq_div
    {l : ℕ} {V : Type v}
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
        (2 : ℝ) ^ (idx.1 * idx.1) / (2 : ℝ) ^ (idx.1 * l) :=
    real_beta_self_div_beta_le_pow_ratio_of_le (Nat.lt_succ_iff.mp idx.2)
  rw [
    MainTheorem.Boundary.theorem213ZoomLevelTable_sq_avg_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
      B hB hBasis idx]
  calc
    ((beta idx.1 idx.1 : ℝ) / (beta idx.1 l : ℝ)) * eta ≤
        ((2 : ℝ) ^ (idx.1 * idx.1) / (2 : ℝ) ^ (idx.1 * l)) * eta :=
      mul_le_mul_of_nonneg_right hratio heta
    _ = ((2 : ℝ) ^ (idx.1 * idx.1) * eta) /
        (2 : ℝ) ^ (idx.1 * l) := by
      ring



end Grassmann.Pseudorandom
