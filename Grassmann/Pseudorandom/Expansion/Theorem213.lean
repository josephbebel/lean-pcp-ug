import Grassmann.Pseudorandom.Expansion.LiftFourthMoment
import Grassmann.Pseudorandom.Expansion.FourthMomentSandwich
import Grassmann.Pseudorandom.Zoom.Lemma313

/-!
# Theorem 2.13 of Khot–Minzer–Safra from the four-correlation bound

Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), Theorem 2.13 bounds the squared mass of the rank-`i` Fourier level of a Boolean
function `F` by `2^(7r³+3) · ε^(1/4) · μ(F)`. This file derives it from the two sides of the
paper's Equation (2): a four-map correlation bound (the form of Theorem 2.15) for a function `f`
whose averaged lift is the Fourier level gives an upper bound on the fourth moment of that level,
and the fourth-moment sandwich `fourierLevel_mass_le_coarse_of_fourthMoment_upper` turns it into
the mass bound.

## Main results

* `fourierLevel_mass_le_coarse_of_averageLift_correlation_bound_total`: the bound for any `f`
  whose averaged lift is the rank-`i` Fourier level, with no positivity assumption on `μ(F)`.
* `fourierLevel_mass_le_coarse_of_zoomLevel_levelCorrelation_bound_total`: the same with
  `f = theorem213ZoomLevelTable F idx`, the zoom-level table of Lemma 3.13, and the correlation
  constant `2^(7i³)` at the level `i` itself.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

/-- A nonnegative Boolean-valued function with zero average vanishes pointwise. -/
theorem eq_zero_of_avg_eq_zero_of_forall_eq_zero_or_one
    {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ)
    (hF : ∀ x, F x = 0 ∨ F x = 1) (havg : Probability.avg F = 0) :
    ∀ x, F x = 0 := by
  classical
  have hsum : (∑ x : α, F x) = 0 := by
    unfold Probability.avg at havg
    have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
    exact (div_eq_zero_iff.mp havg).resolve_right hcard_ne
  have hnonneg : ∀ x, 0 ≤ F x := by
    intro x
    rcases hF x with hx | hx <;> simp [hx]
  intro x
  have hx_le_sum : F x ≤ ∑ y : α, F y :=
    Finset.single_le_sum (fun y _ => hnonneg y) (Finset.mem_univ x)
  rw [hsum] at hx_le_sum
  exact le_antisymm hx_le_sum (hnonneg x)

/-- If a source function vanishes pointwise, all of its Fourier coefficients vanish. -/
theorem fourierCoeff_eq_zero_of_forall_eq_zero
    {ι : Type*} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (F : HVertex ι V → ℝ) (hzero : ∀ x, F x = 0) (T : ι → V) :
    fourierCoeff B F T = 0 := by
  unfold fourierCoeff Probability.avg
  simp [hzero]

/-- Zero density for a Boolean source forces every Fourier-level squared mass to vanish. -/
theorem avg_fourierLevel_sq_eq_zero_of_boolean_avg_eq_zero
    {ι : Type*} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (F : HVertex ι V → ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1) (i : ℕ)
    (havg : Probability.avg F = 0) :
    Probability.avg (fun x : HVertex ι V => (fourierLevel B F i x) ^ 2) = 0 := by
  classical
  have hzero : ∀ x : HVertex ι V, F x = 0 :=
    eq_zero_of_avg_eq_zero_of_forall_eq_zero_or_one F hF havg
  have hlevel_zero : ∀ x : HVertex ι V, fourierLevel B F i x = 0 := by
    intro x
    rw [fourierLevel_apply]
    apply Finset.sum_eq_zero
    intro T _
    rw [fourierCoeff_eq_zero_of_forall_eq_zero B F hzero T.1]
    ring
  unfold Probability.avg
  simp [hlevel_zero]

/--
The zoom-level table of `F` at level `i = idx.1`: the function `zoomLevel i (l - i)` applied to
`F`, with the tuple length recast from `l` to `i + (l - i)`. By Lemma 3.13 its averaged lift is
the rank-`i` Fourier level of `F` (`averageLift_theorem213ZoomLevelTable_eq_fourierLevel`).
-/
def theorem213ZoomLevelTable {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1)) :
    HVertex (Fin idx.1) V → ℝ :=
  zoomLevel idx.1 (l - idx.1)
    (recastTupleFunction (Nat.add_sub_of_le (Nat.lt_succ_iff.mp idx.2)) F)

@[simp] theorem theorem213ZoomLevelTable_zero_apply {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) {idx : Fin (l + 1)} (hidx : idx.1 = 0)
    (x : HVertex (Fin idx.1) V) :
    theorem213ZoomLevelTable F idx x = Probability.avg F := by
  cases idx with
  | mk val hval =>
      simp only at hidx
      subst val
      simp [theorem213ZoomLevelTable, avg_recastTupleFunction]

/--
Lemma 3.13 of Khot–Minzer–Safra for the zoom-level table: for a basis-invariant `F` and an
orthogonal pairing `B`, the averaged lift of `theorem213ZoomLevelTable F idx` equals the rank-`idx`
Fourier level of `F`.
-/
theorem averageLift_theorem213ZoomLevelTable_eq_fourierLevel
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1)) :
    FullRowRankMap.averageLift (κ := Fin idx.1) (ι := Fin l) (V := V)
        (theorem213ZoomLevelTable F idx) =
      fourierLevel B F idx.1 := by
  let hLen : idx.1 + (l - idx.1) = l :=
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp idx.2)
  let G : HVertex (Fin (idx.1 + (l - idx.1))) V → ℝ :=
    recastTupleFunction hLen F
  let f : HVertex (Fin idx.1) V → ℝ := zoomLevel idx.1 (l - idx.1) G
  have hraw :
      FullRowRankMap.averageLift
          (κ := Fin idx.1) (ι := Fin (idx.1 + (l - idx.1))) (V := V) f =
        fourierLevel B G idx.1 := by
    exact averageLift_zoomLevel_eq_fourierLevel B hB
      (recastTupleFunction_basisInvariant hLen hBasis)
  have htarget :
      FullRowRankMap.averageLift
          (κ := Fin idx.1) (ι := Fin (idx.1 + (l - idx.1))) (V := V) f =
        recastTupleFunction hLen
          (FullRowRankMap.averageLift (κ := Fin idx.1) (ι := Fin l) (V := V) f) := by
    exact averageLift_recastTupleFunction_target hLen f
  rw [htarget] at hraw
  rw [fourierLevel_recastTupleFunction hLen B F] at hraw
  have hcancel := congrArg
    (fun H : HVertex (Fin (idx.1 + (l - idx.1))) V → ℝ =>
      recastTupleFunction hLen.symm H) hraw
  dsimp [f, G, theorem213ZoomLevelTable] at hcancel ⊢
  rw [recastTupleFunction_recastTupleFunction] at hcancel
  rw [recastTupleFunction_recastTupleFunction] at hcancel
  simp at hcancel
  exact hcancel

/--
Theorem 2.13 of Khot–Minzer–Safra for positive density, from a correlation bound. Let `F` be
Boolean with `0 < μ(F)`, `i = idx.1 ≤ r`, and suppose the rank-`i` Fourier level of `F` is the
averaged lift of `f`. If for every quadruple `A` of full-row-rank maps the correlation
`|E ∏ₛ f(Aₛ x)|` is at most `2^(7r³) · η · ε / 2^(fourRowSpaceDim A · l)`, where `η` is the
squared mass of the level, then `η ≤ 2^(7r³+3) · ε^(1/4) · μ(F)`.
-/
theorem fourierLevel_mass_le_coarse_of_averageLift_correlation_bound
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (f : HVertex (Fin idx.1) V → ℝ)
    (hlevel :
      fourierLevel B F idx.1 =
        FullRowRankMap.averageLift (κ := Fin idx.1) (ι := Fin l) (V := V) f)
    (hir : idx.1 ≤ r) {ε : ℝ} (hδpos : 0 < Probability.avg F) (hε : 0 ≤ ε)
    (hcorr : ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        ((2 : ℝ) ^ (7 * r ^ 3) *
            Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
              ε) /
          (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤
      (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε) * Probability.avg F := by
  let η : ℝ := Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)
  have hη : 0 ≤ η := by
    dsimp [η]
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  have hcorr' : ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        ((2 : ℝ) ^ (7 * r ^ 3) * η * ε) /
          (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
    intro A
    simpa [η] using hcorr A
  have hupperLift :=
    FullRowRankMap.avg_averageLift_pow_four_le_paper_constant_of_forall_abs
      (i := idx.1) (l := l) (r := r) (V := V) f hir hη hε hcorr'
  have hupper :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 4) ≤
        (2 : ℝ) ^ (25 * r ^ 3) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
            ε := by
    calc
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 4)
          = Probability.avg (fun x : HVertex (Fin l) V =>
              (FullRowRankMap.averageLift (κ := Fin idx.1) (ι := Fin l) (V := V) f x) ^
                4) := by
            simp [hlevel]
      _ ≤ (2 : ℝ) ^ (25 * r ^ 3) *
            Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
              ε := by
            simpa [η] using hupperLift
  let idxF : Fin (Fintype.card (Fin l) + 1) := ⟨idx.1, by simpa using idx.2⟩
  have hupperF :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idxF.1 x) ^ 4) ≤
        (2 : ℝ) ^ (25 * r ^ 3) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idxF.1 x) ^ 2) *
            ε := by
    simpa [idxF] using hupper
  simpa [idxF] using
    fourierLevel_mass_le_coarse_of_fourthMoment_upper B hB F hF idxF r hδpos hε hupperF

/--
Theorem 2.13 of Khot–Minzer–Safra from a correlation bound, without the assumption `0 < μ(F)` of
`fourierLevel_mass_le_coarse_of_averageLift_correlation_bound`. When `μ(F) = 0` the Boolean
function vanishes pointwise, so every Fourier level has mass zero.
-/
theorem fourierLevel_mass_le_coarse_of_averageLift_correlation_bound_total
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (f : HVertex (Fin idx.1) V → ℝ)
    (hlevel :
      fourierLevel B F idx.1 =
        FullRowRankMap.averageLift (κ := Fin idx.1) (ι := Fin l) (V := V) f)
    (hir : idx.1 ≤ r) {ε : ℝ} (hε : 0 ≤ ε)
    (hcorr : ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        ((2 : ℝ) ^ (7 * r ^ 3) *
            Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
              ε) /
          (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤
      (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε) * Probability.avg F := by
  have hδ_nonneg : 0 ≤ Probability.avg F := by
    apply Probability.avg_nonneg
    intro x
    rcases hF x with hx | hx <;> simp [hx]
  by_cases hδ_zero : Probability.avg F = 0
  · have hmass :
        Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) = 0 :=
      avg_fourierLevel_sq_eq_zero_of_boolean_avg_eq_zero B F hF idx.1 hδ_zero
    rw [hmass, hδ_zero]
    simp
  · have hδpos : 0 < Probability.avg F := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ_zero)
    exact fourierLevel_mass_le_coarse_of_averageLift_correlation_bound
      B hB F hF idx f hlevel hir hδpos hε hcorr

/--
Theorem 2.13 of Khot–Minzer–Safra for the zoom-level table: for basis-invariant Boolean `F`, the
correlation bound of Theorem 2.15 for `theorem213ZoomLevelTable F idx` (with constant `2^(7r³)`)
gives `η ≤ 2^(7r³+3) · ε^(1/4) · μ(F)`. Lemma 3.13 supplies the averaged-lift representation.
-/
theorem fourierLevel_mass_le_coarse_of_zoomLevel_correlation_bound_total
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (hir : idx.1 ≤ r) {ε : ℝ} (hε : 0 ≤ ε)
    (hcorr : ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        ((2 : ℝ) ^ (7 * r ^ 3) *
            Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
              ε) /
          (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤
      (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε) * Probability.avg F := by
  exact fourierLevel_mass_le_coarse_of_averageLift_correlation_bound_total
    B hB F hF idx (theorem213ZoomLevelTable F idx)
    (averageLift_theorem213ZoomLevelTable_eq_fourierLevel B hB hBasis idx).symm
    hir hε hcorr

/--
Theorem 2.13 of Khot–Minzer–Safra for the zoom-level table, with the correlation bound assumed
at the level's own constant `2^(7i³)`, `i = idx.1`. Since `i ≤ r`, this implies the hypothesis of
`fourierLevel_mass_le_coarse_of_zoomLevel_correlation_bound_total`, which gives the conclusion
`η ≤ 2^(7r³+3) · ε^(1/4) · μ(F)`.
-/
theorem fourierLevel_mass_le_coarse_of_zoomLevel_levelCorrelation_bound_total
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (hir : idx.1 ≤ r) {ε : ℝ} (hε : 0 ≤ ε)
    (hcorr : ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
            Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
              ε) /
          (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤
      (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε) * Probability.avg F := by
  let η : ℝ := Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)
  have hη : 0 ≤ η := by
    dsimp [η]
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  have hexp : 7 * idx.1 ^ 3 ≤ 7 * r ^ 3 :=
    Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hir 3)
  have hpow : (2 : ℝ) ^ (7 * idx.1 ^ 3) ≤ (2 : ℝ) ^ (7 * r ^ 3) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hmass : 0 ≤ η * ε := mul_nonneg hη hε
  have hcorrRank : ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        ((2 : ℝ) ^ (7 * r ^ 3) *
            Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
              ε) /
          (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
    intro A
    have hnum :
        (2 : ℝ) ^ (7 * idx.1 ^ 3) * η * ε ≤
          (2 : ℝ) ^ (7 * r ^ 3) * η * ε := by
      calc
        (2 : ℝ) ^ (7 * idx.1 ^ 3) * η * ε =
            (2 : ℝ) ^ (7 * idx.1 ^ 3) * (η * ε) := by
              ring
        _ ≤ (2 : ℝ) ^ (7 * r ^ 3) * (η * ε) :=
              mul_le_mul_of_nonneg_right hpow hmass
        _ = (2 : ℝ) ^ (7 * r ^ 3) * η * ε := by
              ring
    have hden_nonneg :
        0 ≤ (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) :=
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    exact (hcorr A).trans (by
      simpa [η] using div_le_div_of_nonneg_right hnum hden_nonneg)
  exact fourierLevel_mass_le_coarse_of_zoomLevel_correlation_bound_total
    B hB F hBasis hF idx hir hε hcorrRank

end Grassmann.Pseudorandom
