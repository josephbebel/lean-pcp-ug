import Gaussian.RobustBorell.TimeReversal.SmallS.Paper
import Gaussian.RobustBorell.TimeReversal.SetFinish

/-!
# Small-`s` synchronization followed by set time reversal

Combines two steps of the time-reversal argument of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*:

* `small_s_synchronization_paper` (the small-`s` synchronization proposition), giving `L²`
  closeness of `P_t 1_A` and `P_t 1_B` at a fixed time `t` from closeness of `P_t 1_A` and
  `P_{t+s} 1_B` plus a lower bound on the cross term `E[1_A · P_t 1_{A'}]`; and
* `symmDiff_bound_of_l2Dist_smoothed_indicators` (the time-reversal proposition for sets),
  turning a single global `L²` closeness estimate at time `t` into a symmetric-difference bound.

The output uses the explicit uniform constant `8` from the time-reversal step.

## Main results

* `symmDiff_bound_of_small_s_synchronization_paper_uniform`: the bound with a constant `C(t)`
  chosen before the sets.
* `symmDiff_bound_of_smallS_Csync`: the same bound with the explicit constant `smallS_Csync t`.
* `symmDiff_bound_of_small_s_synchronization_paper`: the bound for fixed sets.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-! ## The uniform-constant form -/

/-- Small-`s` synchronization followed by set time reversal, with the constant uniform in the
sets: for every `t > 0` there is `C = C(t) > 0` such that for all measurable `A, A'` of
Gaussian measure in `(0,1)`, all parallel halfspaces `B, B'` with `γ(B) = γ(A)` and
`γ(B') = γ(A')`, `s > 0` and `ε₁, ε₂ ≥ 0`, if `‖P_t 1_A - P_{t+s} 1_B‖₂ ≤ ε₁` and
`E[1_A P_t 1_{A'}] ≥ E[1_B P_t 1_{B'}] - ε₂`, then with
`η = C (ε₁ + ε₂) / (I(γ(A)) I(γ(A')))^C` (`I` the Gaussian isoperimetric profile),
`γ(A Δ B) ≤ 8 max(η, (e^{2t} - 1)^{1/4} √η)`.

This is the quantifier order of the paper's small-`s` synchronization proposition,
`∀ t > 0, ∃ C(t) > 0, ∀ A, A', B, B', ...`. -/
theorem symmDiff_bound_of_small_s_synchronization_paper_uniform
    (t : ℝ) (ht : 0 < t) :
    ∃ Csync : ℝ, 0 < Csync ∧
      ∀ (A A' B B' : Set (Fin n → ℝ)),
        (hA : MeasurableSet A) →
        (hA' : MeasurableSet A') →
        (hB : IsHalfspace B) →
        (hB' : IsHalfspace B') →
        (hAμ : gaussianMeasure' n A ∈ Set.Ioo (0 : ℝ) 1) →
        (hA'μ : gaussianMeasure' n A' ∈ Set.Ioo (0 : ℝ) 1) →
        ∀ (s : ℝ), 0 < s →
          ∀ (ε₁ ε₂ : ℝ), 0 ≤ ε₁ → 0 ≤ ε₂ →
            (hvol : gaussianMeasure' n A = gaussianMeasure' n B) →
            (hvol' : gaussianMeasure' n A' = gaussianMeasure' n B') →
            (hparallel :
              ∃ (a : Fin n → ℝ) (b c : ℝ),
                B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
                B' = {x | ∑ i : Fin n, a i * x i ≥ c}) →
            (hclose :
              l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
                (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ ε₁) →
            (hcross :
              gaussianMean n (fun x => gaussianIndicator (n := n) A x *
                ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A') x) ≥
                gaussianMean n (fun x => gaussianIndicator (n := n) B x *
                  ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x) - ε₂) →
            gaussianMeasure' n (symmDiff A B) ≤
              8 *
                max
                  (Csync * (ε₁ + ε₂) /
                    ((gaussianIsoProfile (gaussianMeasure' n A) *
                        gaussianIsoProfile (gaussianMeasure' n A')) ^ Csync))
                  ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
                    Real.sqrt
                      (Csync * (ε₁ + ε₂) /
                        ((gaussianIsoProfile (gaussianMeasure' n A) *
                            gaussianIsoProfile (gaussianMeasure' n A')) ^ Csync))) := by
  classical
  let Csync : ℝ := small_s_synchronization_paper_C t
  have hCsync_pos : 0 < Csync := by
    simpa [Csync] using (small_s_synchronization_paper_C_pos (t := t))
  have hsync := small_s_synchronization_paper_bound (n := n) t ht
  refine ⟨Csync, hCsync_pos, ?_⟩
  intro A A' B B' hA hA' hB hB' hAμ hA'μ s hs ε₁ ε₂ hε₁ hε₂ hvol hvol' hparallel hclose hcross

  have hPt_close :=
    hsync A A' B B' hA hA' hB hB' hAμ hA'μ s hs ε₁ ε₂ hε₁ hε₂ hvol hvol' hparallel hclose hcross

  set εAB : ℝ :=
      Csync * (ε₁ + ε₂) /
        ((gaussianIsoProfile (gaussianMeasure' n A) *
            gaussianIsoProfile (gaussianMeasure' n A')) ^ Csync) with hεAB_def

  have h_close_AB :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) ≤ εAB := by
    simpa [εAB, hεAB_def] using hPt_close

  have hTR :=
    symmDiff_bound_of_l2Dist_smoothed_indicators (n := n)
      (A := A) (B := B) hA hB t ht εAB h_close_AB

  simpa [εAB, hεAB_def] using hTR

/-! ## A fixed choice `Csync(t)` (the paper's `C(t)`) -/

/-- The constant `C(t)` of the small-`s` synchronization proposition, fixed as the explicit
function `small_s_synchronization_paper_C t` so that later statements can use a function of `t`
instead of an existential witness. -/
noncomputable abbrev smallS_Csync (t : ℝ) : ℝ :=
  small_s_synchronization_paper_C t

lemma smallS_Csync_pos (t : ℝ) : 0 < smallS_Csync t := by
  simpa [smallS_Csync] using (small_s_synchronization_paper_C_pos (t := t))

/-- The quantity `η = C(t) (ε₁ + ε₂) / (I(μA) I(μA'))^{C(t)}` that bounds the `L²` distance
`‖P_t 1_A - P_t 1_B‖₂` after small-`s` synchronization; here `I = gaussianIsoProfile`,
`C(t) = smallS_Csync t`, and `μA`, `μA'` are the Gaussian measures of `A`, `A'`. -/
noncomputable abbrev smallSSetWitness
    (t μA μA' ε₁ ε₂ : ℝ) : ℝ :=
  smallS_Csync t * (ε₁ + ε₂) /
    ((gaussianIsoProfile μA * gaussianIsoProfile μA') ^ (smallS_Csync t))

/-- `smallSSetWitness` at `μA = μA' = 1/2`. -/
noncomputable abbrev smallSSetWitnessMeanHalf
    (t ε₁ ε₂ : ℝ) : ℝ :=
  smallSSetWitness t (1 / 2 : ℝ) (1 / 2 : ℝ) ε₁ ε₂

lemma symmDiff_bound_of_smallS_Csync
    (t : ℝ) (ht : 0 < t)
    (A A' B B' : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hB : IsHalfspace B) (hB' : IsHalfspace B')
    (hAμ : gaussianMeasure' n A ∈ Set.Ioo (0 : ℝ) 1)
    (hA'μ : gaussianMeasure' n A' ∈ Set.Ioo (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hvol : gaussianMeasure' n A = gaussianMeasure' n B)
    (hvol' : gaussianMeasure' n A' = gaussianMeasure' n B')
    (hparallel :
      ∃ (a : Fin n → ℝ) (b c : ℝ),
        B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
        B' = {x | ∑ i : Fin n, a i * x i ≥ c})
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ ε₁)
    (hcross :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A') x) ≥
        gaussianMean n (fun x => gaussianIndicator (n := n) B x *
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x) - ε₂) :
    gaussianMeasure' n (symmDiff A B) ≤
      8 *
        max
          (smallS_Csync t * (ε₁ + ε₂) /
            ((gaussianIsoProfile (gaussianMeasure' n A) *
                gaussianIsoProfile (gaussianMeasure' n A')) ^ (smallS_Csync t)))
          ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
            Real.sqrt
              (smallS_Csync t * (ε₁ + ε₂) /
                ((gaussianIsoProfile (gaussianMeasure' n A) *
                    gaussianIsoProfile (gaussianMeasure' n A')) ^ (smallS_Csync t)))) := by
  classical
  have hPt_close :=
    small_s_synchronization_paper_bound (n := n) t ht
      A A' B B' hA hA' hB hB' hAμ hA'μ s hs ε₁ ε₂ hε₁ hε₂ hvol hvol' hparallel hclose hcross

  set εAB : ℝ :=
      smallS_Csync t * (ε₁ + ε₂) /
        ((gaussianIsoProfile (gaussianMeasure' n A) *
            gaussianIsoProfile (gaussianMeasure' n A')) ^ (smallS_Csync t)) with hεAB_def

  have h_close_AB :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) ≤ εAB := by
    simpa [εAB, hεAB_def, smallS_Csync] using hPt_close

  have hTR :=
    symmDiff_bound_of_l2Dist_smoothed_indicators (n := n)
      (A := A) (B := B) hA hB t ht εAB h_close_AB

  simpa [εAB, hεAB_def, smallS_Csync] using hTR

lemma symmDiff_bound_of_smallSSetWitness
    (t : ℝ) (ht : 0 < t)
    (A A' B B' : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hB : IsHalfspace B) (hB' : IsHalfspace B')
    {μA μA' : ℝ}
    (hAμ : gaussianMeasure' n A = μA)
    (hA'μ : gaussianMeasure' n A' = μA')
    (hμA : μA ∈ Set.Ioo (0 : ℝ) 1)
    (hμA' : μA' ∈ Set.Ioo (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hvol : gaussianMeasure' n A = gaussianMeasure' n B)
    (hvol' : gaussianMeasure' n A' = gaussianMeasure' n B')
    (hparallel :
      ∃ (a : Fin n → ℝ) (b c : ℝ),
        B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
        B' = {x | ∑ i : Fin n, a i * x i ≥ c})
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ ε₁)
    (hcross :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A') x) ≥
        gaussianMean n (fun x => gaussianIndicator (n := n) B x *
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x) - ε₂) :
    gaussianMeasure' n (symmDiff A B) ≤
      8 * max
        (smallSSetWitness t μA μA' ε₁ ε₂)
        ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt (smallSSetWitness t μA μA' ε₁ ε₂)) := by
  have h :=
    symmDiff_bound_of_smallS_Csync (n := n) (t := t) ht
      (A := A) (A' := A') (B := B) (B' := B')
      hA hA' hB hB'
      (by simpa [hAμ] using hμA)
      (by simpa [hA'μ] using hμA')
      s hs ε₁ ε₂ hε₁ hε₂ hvol hvol' hparallel hclose hcross
  simpa [smallSSetWitness, hAμ, hA'μ] using h

lemma symmDiff_bound_of_smallSSetWitness_self
    (t : ℝ) (ht : 0 < t)
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hB : IsHalfspace B)
    {μ : ℝ}
    (hAμ : gaussianMeasure' n A = μ)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hvol : gaussianMeasure' n A = gaussianMeasure' n B)
    (hparallel :
      ∃ (a : Fin n → ℝ) (b c : ℝ),
        B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
        B = {x | ∑ i : Fin n, a i * x i ≥ c})
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ ε₁)
    (hcross :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) ≥
        gaussianMean n (fun x => gaussianIndicator (n := n) B x *
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x) - ε₂) :
    gaussianMeasure' n (symmDiff A B) ≤
      8 * max
        (smallSSetWitness t μ μ ε₁ ε₂)
        ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt (smallSSetWitness t μ μ ε₁ ε₂)) := by
  have h :=
    symmDiff_bound_of_smallSSetWitness (n := n) (t := t) ht
      (A := A) (A' := A) (B := B) (B' := B)
      hA hA hB hB hAμ hAμ hμ hμ
      s hs ε₁ ε₂ hε₁ hε₂ hvol hvol hparallel hclose hcross
  simpa using h

lemma symmDiff_bound_of_smallS_Csync_self_meanHalf
    (t : ℝ) (ht : 0 < t)
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hB : IsHalfspace B)
    (hAμ : gaussianMeasure' n A = (1 / 2 : ℝ))
    (s : ℝ) (hs : 0 < s)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hvol : gaussianMeasure' n A = gaussianMeasure' n B)
    (hparallel :
      ∃ (a : Fin n → ℝ) (b c : ℝ),
        B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
        B = {x | ∑ i : Fin n, a i * x i ≥ c})
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ ε₁)
    (hcross :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) ≥
        gaussianMean n (fun x => gaussianIndicator (n := n) B x *
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x) - ε₂) :
    gaussianMeasure' n (symmDiff A B) ≤
      8 *
        max
          (smallS_Csync t * (ε₁ + ε₂) /
            ((gaussianIsoProfile (1 / 2 : ℝ) *
                gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t)))
          ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
            Real.sqrt
              (smallS_Csync t * (ε₁ + ε₂) /
                ((gaussianIsoProfile (1 / 2 : ℝ) *
                    gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t)))) := by
  have hAμIoo : gaussianMeasure' n A ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hAμ]
    norm_num
  have h :=
    symmDiff_bound_of_smallSSetWitness_self (n := n) (t := t) ht
      (A := A) (B := B) hA hB (μ := (1 / 2 : ℝ))
      hAμ (by norm_num) s hs ε₁ ε₂ hε₁ hε₂ hvol hparallel hclose hcross
  simpa [hAμ] using h

lemma symmDiff_bound_of_smallS_Csync_self_meanHalf_named
    (t : ℝ) (ht : 0 < t)
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hB : IsHalfspace B)
    (hAμ : gaussianMeasure' n A = (1 / 2 : ℝ))
    (s : ℝ) (hs : 0 < s)
    (ε₁ ε₂ εAB : ℝ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hvol : gaussianMeasure' n A = gaussianMeasure' n B)
    (hparallel :
      ∃ (a : Fin n → ℝ) (b c : ℝ),
        B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
        B = {x | ∑ i : Fin n, a i * x i ≥ c})
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ ε₁)
    (hcross :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) ≥
        gaussianMean n (fun x => gaussianIndicator (n := n) B x *
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x) - ε₂)
    (hεAB :
      εAB =
        smallS_Csync t * (ε₁ + ε₂) /
          ((gaussianIsoProfile (1 / 2 : ℝ) *
              gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t))) :
    gaussianMeasure' n (symmDiff A B) ≤
      8 *
        max εAB
          ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
            Real.sqrt εAB) := by
  subst εAB
  exact symmDiff_bound_of_smallS_Csync_self_meanHalf (n := n) (t := t) ht
    (A := A) (B := B) (hA := hA) (hB := hB) (hAμ := hAμ)
    (s := s) hs (ε₁ := ε₁) (ε₂ := ε₂) hε₁ hε₂ (hvol := hvol)
    (hparallel := hparallel) (hclose := hclose) (hcross := hcross)

lemma symmDiff_bound_of_smallSSetWitnessMeanHalf
    (t : ℝ) (ht : 0 < t)
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hB : IsHalfspace B)
    (hAμ : gaussianMeasure' n A = (1 / 2 : ℝ))
    (s : ℝ) (hs : 0 < s)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hvol : gaussianMeasure' n A = gaussianMeasure' n B)
    (hparallel :
      ∃ (a : Fin n → ℝ) (b c : ℝ),
        B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
        B = {x | ∑ i : Fin n, a i * x i ≥ c})
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ ε₁)
    (hcross :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) ≥
        gaussianMean n (fun x => gaussianIndicator (n := n) B x *
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x) - ε₂) :
    gaussianMeasure' n (symmDiff A B) ≤
      8 *
        max (smallSSetWitnessMeanHalf t ε₁ ε₂)
          ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
            Real.sqrt (smallSSetWitnessMeanHalf t ε₁ ε₂)) := by
  exact symmDiff_bound_of_smallS_Csync_self_meanHalf_named (n := n) (t := t) ht
    (A := A) (B := B) (hA := hA) (hB := hB) (hAμ := hAμ)
    (s := s) hs (ε₁ := ε₁) (ε₂ := ε₂) (εAB := smallSSetWitnessMeanHalf t ε₁ ε₂)
    hε₁ hε₂ (hvol := hvol) (hparallel := hparallel) (hclose := hclose) (hcross := hcross)
    (by
      simp [smallSSetWitnessMeanHalf, smallSSetWitness, one_div])

/-- Small-`s` synchronization followed by set time reversal, for fixed sets: under the
hypotheses of `symmDiff_bound_of_small_s_synchronization_paper_uniform`, there is `C > 0` with
`γ(A Δ B) ≤ 8 max(η, (e^{2t} - 1)^{1/4} √η)`, where
`η = C (ε₁ + ε₂) / (I(γ(A)) I(γ(A')))^C`. -/
theorem symmDiff_bound_of_small_s_synchronization_paper
    (A A' B B' : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hA' : MeasurableSet A')
    (hB : IsHalfspace B)
    (hB' : IsHalfspace B')
    (hAμ : gaussianMeasure' n A ∈ Set.Ioo (0 : ℝ) 1)
    (hA'μ : gaussianMeasure' n A' ∈ Set.Ioo (0 : ℝ) 1)
    (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hvol : gaussianMeasure' n A = gaussianMeasure' n B)
    (hvol' : gaussianMeasure' n A' = gaussianMeasure' n B')
    (hparallel :
      ∃ (a : Fin n → ℝ) (b c : ℝ),
        B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
        B' = {x | ∑ i : Fin n, a i * x i ≥ c})
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ ε₁)
    (hcross :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A') x) ≥
        gaussianMean n (fun x => gaussianIndicator (n := n) B x *
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x) - ε₂) :
    ∃ Csync : ℝ, 0 < Csync ∧
      gaussianMeasure' n (symmDiff A B) ≤
        8 *
          max
            (Csync * (ε₁ + ε₂) /
              ((gaussianIsoProfile (gaussianMeasure' n A) *
                  gaussianIsoProfile (gaussianMeasure' n A')) ^ Csync))
            ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
              Real.sqrt
                (Csync * (ε₁ + ε₂) /
                  ((gaussianIsoProfile (gaussianMeasure' n A) *
                      gaussianIsoProfile (gaussianMeasure' n A')) ^ Csync))) := by
  classical
  obtain ⟨Csync, hCsync_pos, hsync⟩ := small_s_synchronization_paper (n := n) t ht
  have hPt_close :=
    hsync A A' B B' hA hA' hB hB' hAμ hA'μ s hs ε₁ ε₂ hε₁ hε₂ hvol hvol' hparallel hclose hcross

  refine ⟨Csync, hCsync_pos, ?_⟩
  set εAB : ℝ :=
      Csync * (ε₁ + ε₂) /
        ((gaussianIsoProfile (gaussianMeasure' n A) *
            gaussianIsoProfile (gaussianMeasure' n A')) ^ Csync) with hεAB_def

  have h_close_AB :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) ≤ εAB := by
    simpa [εAB, hεAB_def] using hPt_close

  have hTR :=
    symmDiff_bound_of_l2Dist_smoothed_indicators (n := n)
      (A := A) (B := B) hA hB t ht εAB h_close_AB

  simpa [εAB, hεAB_def] using hTR

end

end Gaussian.RobustBorell
