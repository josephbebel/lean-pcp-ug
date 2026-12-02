import Invariance.FKMW.Cutoff.MixtureBound
import Invariance.FKMW.Cutoff.Mass.Positivity
import Invariance.FKMW.Centering.Basic

namespace Invariance.FKMW

open scoped BigOperators
open Real

section
open Slice Probability Boolean

open CutoffBump StandardizedWeight SliceCutoffMixture

variable {n r : ℕ} [DecidableEq (Fin n)]

/-!
# Cutoff ratio bound

The step "divide by `E[φ(S)]`" in the cutoff argument of the proof of the invariance theorem of
Filmus–Kindler–Mossel–Wimmer: the cutoff-mixture inequality `|a - c b| ≤ B b` of
`Invariance.FKMW.Cutoff.MixtureBound` becomes the ratio bound `|a/b - c| ≤ B` when `0 < b`.
Here `a = E_p[ψ(f) φ(S)]`, `b = E_p[φ(S)]` and `c` is the slice average of `ψ(f)`.
-/

/-- The cutoff ratio bound, under the auxiliary hypotheses `0 < d` and `(avg f)² ≤ 1`: the cube
ratio `E_p[ψ(f) · φσ(S)] / E_p[φσ(S)]` differs from the slice average of `ψ(f)` by at most
`σ · s · C · √(...)`, where `s = √(p(1-p)n)`, `C` is the Lipschitz constant of `ψ`, and the
square root is the similar-slices step constant. -/
theorem abs_cutoff_ratio_sub_sliceAvg_le_triBump_harmonicExtensionBool
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) (hd_pos : 0 < d)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1)
    :
    |(cubeMeanP n p (fun x =>
          ψ (harmonicExtensionBool f x) *
            CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) /
        cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x))) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x))|
      ≤
      σ * StandardizedWeight.s n p *
        (C *
          Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance to avoid definitional-equality issues
  -- when reusing lemmas that were proved under `instDecidableEqFin`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let g : (Fin n → Bool) → ℝ := fun x => ψ (harmonicExtensionBool f x)
  let φ : ℝ → ℝ := CutoffBump.triBump σ
  let s : ℝ := StandardizedWeight.s n p
  let stepConst : ℝ :=
    C *
      Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
        ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))
  have hEφ_pos :
      0 < cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) := by
    exact Invariance.FKMW.cubeMeanP_triBump_SBool_pos (n := n) (r := r) (hrn := hrn)
      (p := p) hp_pos hp_lt_one (σ := σ) hσ_pos
  have hmix :
      |cubeMeanP n p (fun x => g x * φ (StandardizedWeight.SBool n r p x)) -
          (sliceAvgBool n r g) * cubeMeanP n p (fun x => φ (StandardizedWeight.SBool n r p x))|
        ≤ (σ * s * stepConst) *
          cubeMeanP n p (fun x => φ (StandardizedWeight.SBool n r p x)) := by
    -- This is the cutoff-mixture bound of `Invariance.FKMW.Cutoff.MixtureBound`, with the
    -- `let`-binders aligned.
    simpa [g, φ, s, stepConst] using
      (abs_cutoff_mixture_sub_le_triBump_harmonicExtensionBool
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large) (hd_pos := hd_pos)
        (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ := hψ)
        (hVar := hVar) (hMean := hMean)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one))
  -- Divide by `E[φ(S)]`.
  have hdiv :=
    SliceCutoffMixture.abs_sub_div_le_of_abs_sub_mul_le
      (a := cubeMeanP n p (fun x => g x * φ (StandardizedWeight.SBool n r p x)))
      (b := cubeMeanP n p (fun x => φ (StandardizedWeight.SBool n r p x)))
      (c := sliceAvgBool n r g)
      (B := σ * s * stepConst) hEφ_pos hmix
  -- The conclusion is just `hdiv` with the `let`-definitions expanded and
  -- multiplication regrouped.
  simpa [g, φ, s, stepConst, abs_sub_comm, mul_assoc, mul_left_comm, mul_comm] using hdiv

/-- The cutoff ratio bound of `abs_cutoff_ratio_sub_sliceAvg_le_triBump_harmonicExtensionBool`
without the hypotheses `0 < d` and `(avg f)² ≤ 1`, matching the paper's theorem, which assumes
only `Var[f] ≤ 1` together with the degree hypotheses. The case `d = 0` is direct (then `f` is
constant and the ratio is exact); otherwise `f` is centered and `ψ` translated, which leaves the
left-hand side unchanged. -/
theorem abs_cutoff_ratio_sub_sliceAvg_le_triBump_harmonicExtensionBool_noExtra
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1)
    :
    |(cubeMeanP n p (fun x =>
          ψ (harmonicExtensionBool f x) *
            CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) /
        cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x))) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x))|
      ≤
      σ * StandardizedWeight.s n p *
        (C *
          Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
  classical
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
  -- Normalize the `DecidableEq (Fin n)` instance to avoid definitional-equality issues.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  -- `d = 0` case: `hdeg` forces `f` to be constant, so the ratio is exact and the LHS is 0.
  by_cases hd0 : d = 0
  · subst hd0
    have hr_pos : 0 < r := by
      -- derive `0 < r` from `0 < p = r/n` (if `r = 0` then `p = 0`)
      have hr0 : r ≠ 0 := by
        intro hr0
        have hp0 : p = 0 := by
          rw [hp, hr0]
          simp
        have : (0 : ℝ) < 0 := by simp [hp0] at hp_pos
        exact (lt_irrefl (0 : ℝ)) this
      exact Nat.pos_of_ne_zero hr0
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hr_lt_n : r < n := by
      have hdiv : (r : ℝ) / (n : ℝ) < 1 := by
        -- `hp_lt_one` is for `p`; rewrite with `hp`
        simpa [hp] using hp_lt_one
      have hrR : (r : ℝ) < (n : ℝ) := (div_lt_one hn_posR).1 hdiv
      exact_mod_cast hrR
    have hdeg_pos : ∀ s : ℕ, 0 < s → degreeProj s f = 0 := by
      intro s hs
      have : (0 : ℕ) < s := hs
      -- with `d = 0`, the hypothesis is exactly `0 < s`
      simpa using (hdeg s (by simpa using hs))
    have hf_const :
        f = fun _ => avg f :=
      slice_eq_const_avg_of_degreeProj_eq_zero_pos (n := n) (r := r) (hr := hr_pos)
        (hrn := hr_lt_n) f hdeg_pos
    set c : ℝ := avg f
    have hf_const' : f = fun _ => c := by simpa [c] using hf_const
    have hharm :
        harmonicExtension (n := n) (r := r) f = fun _ => c := by
      rw [hf_const']
      simpa using (harmonicExtension_const (n := n) (r := r) (hrn := hrn) c)
    -- Both `sliceAvgBool` and the cube ratio evaluate to `ψ c`.
    have hslice :
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) = ψ c := by
      have hfun :
          (fun x : Fin n → Bool => ψ (harmonicExtensionBool f x)) = fun _ => ψ c := by
        funext x
        simp [harmonicExtensionBool, hharm]
      simpa [hfun] using (sliceAvgBool_const (n := n) (k := r) (c := ψ c) hrn)
    have hratio :
        (cubeMeanP n p (fun x =>
            ψ (harmonicExtensionBool f x) * triBump σ (SBool n r p x)) /
          cubeMeanP n p (fun x => triBump σ (SBool n r p x))) = ψ c := by
      have hn :
          cubeMeanP n p (fun x => triBump σ (SBool n r p x)) ≠ 0 := by
        have hpos :
            0 < cubeMeanP n p (fun x => triBump σ (SBool n r p x)) :=
          Invariance.FKMW.cubeMeanP_triBump_SBool_pos (n := n) (r := r) (hrn := hrn)
            (p := p) hp_pos hp_lt_one (σ := σ) hσ_pos
        exact ne_of_gt hpos
      -- the numerator is `ψ c * denom`
      have :
          cubeMeanP n p (fun x =>
              ψ (harmonicExtensionBool f x) * triBump σ (SBool n r p x)) =
            (ψ c) * cubeMeanP n p (fun x => triBump σ (SBool n r p x)) := by
        -- Pull the constant `ψ c` out of the cube mean.
        classical
        -- Reassociate so the factor `ψ c` is leftmost, then use `Finset.mul_sum`.
        simp [cubeMeanP, harmonicExtensionBool, hharm, mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]
      -- Divide both sides by the (nonzero) denominator.
      calc
        cubeMeanP n p (fun x =>
              ψ (harmonicExtensionBool f x) * triBump σ (SBool n r p x)) /
            cubeMeanP n p (fun x => triBump σ (SBool n r p x))
            =
            ((ψ c) * cubeMeanP n p (fun x => triBump σ (SBool n r p x))) /
              cubeMeanP n p (fun x => triBump σ (SBool n r p x)) := by
              rw [this]
        _ = ψ c := by
              field_simp [hn]
    have hlhs : |(cubeMeanP n p (fun x =>
            ψ (harmonicExtensionBool f x) * triBump σ (SBool n r p x)) /
          cubeMeanP n p (fun x => triBump σ (SBool n r p x))) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x))| = 0 := by
      -- rewrite both terms to `ψ c`
      rw [hratio, hslice]
      simp
    -- Rewrite the LHS to `0` and use nonnegativity of the RHS.
    rw [hlhs]
    have h1 : 0 ≤ σ * StandardizedWeight.s n p := by
      refine mul_nonneg (le_of_lt hσ_pos) ?_
      -- `s n p` is a square root, hence nonnegative.
      simpa [StandardizedWeight.s_def] using
        (Real.sqrt_nonneg (p * (1 - p) * (n : ℝ)))
    have h2 :
        0 ≤ C *
          Real.sqrt
            ((plikeScalarFactor n p 0 * 0 / (p * (1 - p))) *
              ((1 + 4 * (0 ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
      exact mul_nonneg (le_of_lt hC_pos) (Real.sqrt_nonneg _)
    have : 0 ≤ (σ * StandardizedWeight.s n p) *
        (C *
          Real.sqrt
            ((plikeScalarFactor n p 0 * 0 / (p * (1 - p))) *
              ((1 + 4 * (0 ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))) :=
      mul_nonneg h1 h2
    simp [mul_assoc]
  -- `d > 0` case: center `f` and translate `ψ` to discharge the mean hypothesis.
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    let μ : ℝ := avg f
    let f0 : Slice n r → ℝ := fun S => f S - μ
    let ψμ : ℝ → ℝ := fun t => ψ (t + μ)
    have hψμ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψμ := by
      simpa [ψμ] using (LipschitzWith.add_const_right (C := ⟨C, le_of_lt hC_pos⟩) hψ μ)
    have hdeg0 : ∀ s : ℕ, d < s → degreeProj s f0 = 0 := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hd_pos (Nat.le_of_lt hs)
      have hproj_add :
          degreeProj s f0 =
            degreeProj s f + degreeProj s (fun _ : Slice n r => (-μ)) := by
        -- NOTE: `simp [f0]` leaves the goal as `(fun S => f S - μ)^{=s}`, while
        -- `degreeProj_map_add` speaks about the (definitionally equal, but not
        -- simp-normal) `Pi.add` form `f + fun _ => -μ`; bridge them by `funext`.
        have hfun : f0 = f + (fun _ : Slice n r => (-μ)) := by
          funext S; simp [f0, sub_eq_add_neg]
        rw [hfun]
        exact degreeProj_map_add (n := n) (r := r) (d := s) f (fun _ : Slice n r => (-μ))
      have hdeg_const : degreeProj s (fun _ : Slice n r => (-μ)) = 0 := by
        -- constants have only degree 0 component
        have hr_pos : 0 < r := by
          have hr0 : r ≠ 0 := by
            intro hr0
            have hp0 : p = 0 := by
              rw [hp, hr0]
              simp
            have : (0 : ℝ) < 0 := by simp [hp0] at hp_pos
            exact (lt_irrefl (0 : ℝ)) this
          exact Nat.pos_of_ne_zero hr0
        have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have hr_lt_n : r < n := by
          have hdiv : (r : ℝ) / (n : ℝ) < 1 := by simpa [hp] using hp_lt_one
          have hrR : (r : ℝ) < (n : ℝ) := (div_lt_one hn_posR).1 hdiv
          exact_mod_cast hrR
        simpa using
          (degreeProj_const_eq_zero_of_pos (n := n) (r := r) (s := s) hr_pos hr_lt_n hs_pos (-μ))
      rw [hproj_add, hdeg s hs, hdeg_const]
      simp
    have havg0 : avg f0 = 0 := by
      simp [f0, μ, avg_sub_const]
    have hVar0 : avg (fun S : Slice n r => f0 S ^ 2) - (avg f0) ^ 2 ≤ 1 := by
      have hsq :
          avg (fun S : Slice n r => (f0 S) ^ 2) =
            avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 := by
        simpa [f0, μ] using (avg_sq_sub_avg_eq_var (α := Slice n r) f)
      simpa [havg0, hsq] using hVar
    have hMean0 : (avg f0) ^ 2 ≤ 1 := by
      simp [havg0]
    -- Pointwise equality after centering: `ψμ (heBool f0) = ψ (heBool f)`.
    have hhe0 :
        harmonicExtension (n := n) (r := r) f0 =
          fun x => harmonicExtension (n := n) (r := r) f x - μ := by
      simpa [f0, μ] using (harmonicExtension_sub_const (n := n) (r := r) (hrn := hrn) f μ)
    have hxψ :
        ∀ x : Fin n → Bool, ψμ (harmonicExtensionBool f0 x) = ψ (harmonicExtensionBool f x) := by
      intro x
      have hx : harmonicExtensionBool f0 x = harmonicExtensionBool f x - μ := by
        simpa [harmonicExtensionBool] using congrArg (fun h => h (boolToReal x)) hhe0
      simp [ψμ, hx, sub_eq_add_neg, add_left_comm, add_comm]
    have hmain :=
      abs_cutoff_ratio_sub_sliceAvg_le_triBump_harmonicExtensionBool
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f0) (d := d) (hd := hd) (hdeg := hdeg0)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large) (hd_pos := hd_pos)
        (ψ := ψμ) (C := C) (hC_pos := hC_pos) (hψ := hψμ)
        (hVar := hVar0) (hMean := hMean0)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one)
    -- Rewrite the numerator and slice average back to the uncentered forms using `hxψ`.
    -- (We rewrite under `cubeMeanP`/`sliceAvgBool` by unfolding them.)
    simpa [cubeMeanP, sliceAvgBool, hxψ, mul_assoc, mul_left_comm, mul_comm] using hmain

end

end Invariance.FKMW
