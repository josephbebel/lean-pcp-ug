import UniqueGames.InfluenceList.MomentBounds
import UniqueGames.LongCodeMOO.RealChain.Ensemble.Basic
import UniqueGames.LongCodeMOO.RealChain.IndexSplit

/-!
# `L² → L⁴` hypercontractivity of the q-ary noise operator

On a finite set `Ω` with the uniform measure, the one-coordinate noise operator

`h ↦ 𝔼 h + θ (h - 𝔼 h)`

satisfies `𝔼 |T h|⁴ ≤ (𝔼 h²)²` whenever `θ ≥ 0` is small enough in terms of `|Ω|`
(`UniformQaryTheta24Bound`; `uniformCenteredNoise_fourthMoment_le_secondMoment_sq`). The file then
shows that `L² → L⁴` contractions tensorize over finite products
(`finiteProductTensorOp_l2ToL4Contraction`), and deduces the same bound for the q-ary long-code
noise operator `T_θ` on `[q]^R` for every `R` (`longCodeNoise_qaryHypercontractive24_anyLength`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The mean of `h` under the uniform measure on `Ω`. -/
def uniformMean {Ω : Type*} [Fintype Ω] (h : Ω → ℝ) : ℝ :=
  Probability.avg h

/-- The centered function `h - 𝔼 h`. -/
def uniformCentered {Ω : Type*} [Fintype Ω] (h : Ω → ℝ) : Ω → ℝ :=
  fun x => h x - uniformMean h

/-- The variance `𝔼 (h - 𝔼 h)²` of `h` under the uniform measure. -/
def uniformCenteredSecondMoment {Ω : Type*} [Fintype Ω] (h : Ω → ℝ) : ℝ :=
  Probability.avg fun x => (uniformCentered h x) ^ (2 : ℕ)

/-- The one-coordinate noise operator `h ↦ 𝔼 h + θ (h - 𝔼 h)` on functions of a finite uniform
space. -/
def uniformCenteredNoise {Ω : Type*} [Fintype Ω] (θ : ℝ) (h : Ω → ℝ) : Ω → ℝ :=
  fun x => uniformMean h + θ * uniformCentered h x

/-- Conditions on `θ` under which the one-coordinate noise operator on a space of size `card` is an
`L² → L⁴` contraction: `θ ≥ 0`, `6 θ² ≤ 1`, `2 θ³ √card ≤ 1/2` and `θ⁴ card ≤ 1/2`. -/
def UniformQaryTheta24Bound (card θ : ℝ) : Prop :=
  0 ≤ θ ∧
    6 * θ ^ (2 : ℕ) ≤ 1 ∧
    2 * θ ^ (3 : ℕ) * Real.sqrt card ≤ 1 / 2 ∧
    θ ^ (4 : ℕ) * card ≤ 1 / 2

lemma real_abs_pow_four (x : ℝ) :
    |x| ^ (4 : ℕ) = x ^ (4 : ℕ) := by
  rw [show |x| ^ (4 : ℕ) = (|x| ^ (2 : ℕ)) ^ (2 : ℕ) by ring]
  rw [sq_abs]
  ring

lemma uniformCentered_avg_eq_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) :
    Probability.avg (uniformCentered h) = 0 := by
  rw [show uniformCentered h = fun x : Ω => h x - (fun _ : Ω => uniformMean h) x by rfl]
  rw [Probability.avg_sub]
  rw [avg_const]
  simp [uniformMean]

lemma abs_uniform_avg_le_avg_abs
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) :
    |Probability.avg h| ≤ Probability.avg (fun x : Ω => |h x|) := by
  classical
  unfold Probability.avg
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos
  have hcard_nonneg : 0 ≤ (Fintype.card Ω : ℝ) := le_of_lt hcard_pos
  calc
    |(∑ x : Ω, h x) / (Fintype.card Ω : ℝ)|
        = |∑ x : Ω, h x| / (Fintype.card Ω : ℝ) := by
          rw [abs_div, abs_of_nonneg hcard_nonneg]
    _ ≤ (∑ x : Ω, |h x|) / (Fintype.card Ω : ℝ) := by
          exact div_le_div_of_nonneg_right
            (by
              simpa using
                (Finset.abs_sum_le_sum_abs h (Finset.univ : Finset Ω)))
            hcard_nonneg

lemma uniformCenteredSecondMoment_nonneg
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) :
    0 ≤ uniformCenteredSecondMoment h := by
  unfold uniformCenteredSecondMoment
  exact Probability.avg_nonneg fun x => sq_nonneg (uniformCentered h x)

lemma uniformCentered_pointwise_sq_le_card_mul_secondMoment
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) (x : Ω) :
    (uniformCentered h x) ^ (2 : ℕ)
      ≤ (Fintype.card Ω : ℝ) * uniformCenteredSecondMoment h := by
  classical
  let u : Ω → ℝ := uniformCentered h
  let S : ℝ := ∑ y : Ω, u y ^ (2 : ℕ)
  have hsingle : u x ^ (2 : ℕ) ≤ S := by
    exact Finset.single_le_sum
      (fun y _hy => sq_nonneg (u y))
      (Finset.mem_univ x)
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hS :
      S = (Fintype.card Ω : ℝ) * uniformCenteredSecondMoment h := by
    unfold uniformCenteredSecondMoment Probability.avg S u
    field_simp [hcard_ne]
  simpa [u, S, hS] using hsingle

lemma uniformCentered_abs_le_sqrt_card_mul_secondMoment
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) (x : Ω) :
    |uniformCentered h x|
      ≤ Real.sqrt ((Fintype.card Ω : ℝ) * uniformCenteredSecondMoment h) := by
  have hnonneg :
      0 ≤ (Fintype.card Ω : ℝ) * uniformCenteredSecondMoment h := by
    exact mul_nonneg (by positivity) (uniformCenteredSecondMoment_nonneg h)
  have hsq :
      (uniformCentered h x) ^ (2 : ℕ)
        ≤ (Real.sqrt ((Fintype.card Ω : ℝ) * uniformCenteredSecondMoment h)) ^ (2 : ℕ) := by
    rw [show (Real.sqrt ((Fintype.card Ω : ℝ) * uniformCenteredSecondMoment h)) ^ (2 : ℕ) =
        (Fintype.card Ω : ℝ) * uniformCenteredSecondMoment h by
      rw [pow_two, ← sq, Real.sq_sqrt hnonneg]]
    exact uniformCentered_pointwise_sq_le_card_mul_secondMoment h x
  have habs := sq_le_sq.mp hsq
  simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using habs

lemma uniformCentered_absThirdMoment_le_card_sqrt
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) :
    Probability.avg (fun x : Ω => |uniformCentered h x| ^ (3 : ℕ))
      ≤
    Real.sqrt (Fintype.card Ω : ℝ) *
      uniformCenteredSecondMoment h *
      Real.sqrt (uniformCenteredSecondMoment h) := by
  let s : ℝ := uniformCenteredSecondMoment h
  have hs : 0 ≤ s := uniformCenteredSecondMoment_nonneg h
  have hcard_nonneg : 0 ≤ (Fintype.card Ω : ℝ) := by positivity
  have hpoint :
      ∀ x : Ω,
        |uniformCentered h x| ^ (3 : ℕ)
          ≤
        (Real.sqrt (Fintype.card Ω : ℝ) * Real.sqrt s) *
          (uniformCentered h x) ^ (2 : ℕ) := by
    intro x
    have hbound :
        |uniformCentered h x|
          ≤ Real.sqrt (Fintype.card Ω : ℝ) * Real.sqrt s := by
      calc
        |uniformCentered h x|
            ≤ Real.sqrt ((Fintype.card Ω : ℝ) * s) := by
              simpa [s] using uniformCentered_abs_le_sqrt_card_mul_secondMoment h x
        _ = Real.sqrt (Fintype.card Ω : ℝ) * Real.sqrt s := by
              rw [Real.sqrt_mul hcard_nonneg s]
    calc
      |uniformCentered h x| ^ (3 : ℕ)
          = |uniformCentered h x| * (uniformCentered h x) ^ (2 : ℕ) := by
              rw [show |uniformCentered h x| ^ (3 : ℕ) =
                |uniformCentered h x| * |uniformCentered h x| ^ (2 : ℕ) by ring]
              rw [sq_abs]
      _ ≤
          (Real.sqrt (Fintype.card Ω : ℝ) * Real.sqrt s) *
            (uniformCentered h x) ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
  calc
    Probability.avg (fun x : Ω => |uniformCentered h x| ^ (3 : ℕ))
        ≤
      Probability.avg (fun x : Ω =>
        (Real.sqrt (Fintype.card Ω : ℝ) * Real.sqrt s) *
          (uniformCentered h x) ^ (2 : ℕ)) := by
        exact Slice.avg_le_avg_of_mono fun x _ => hpoint x
    _ =
      (Real.sqrt (Fintype.card Ω : ℝ) * Real.sqrt s) *
        uniformCenteredSecondMoment h := by
        simpa [s, uniformCenteredSecondMoment] using
          (Probability.avg_mul_left
            (Real.sqrt (Fintype.card Ω : ℝ) * Real.sqrt s)
            (fun x : Ω => (uniformCentered h x) ^ (2 : ℕ)))
    _ =
      Real.sqrt (Fintype.card Ω : ℝ) *
        uniformCenteredSecondMoment h *
        Real.sqrt (uniformCenteredSecondMoment h) := by
        ring

lemma uniformCentered_fourthMoment_le_card_mul_second_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) :
    Probability.avg (fun x : Ω => (uniformCentered h x) ^ (4 : ℕ))
      ≤
    (Fintype.card Ω : ℝ) *
      (uniformCenteredSecondMoment h) ^ (2 : ℕ) := by
  have hbase :=
    uniformFourthAbsMoment_le_card_mul_secondMoment_sq (uniformCentered h)
  have hrewrite :
      Probability.avg (fun x : Ω => |uniformCentered h x| ^ (4 : ℕ))
        =
      Probability.avg (fun x : Ω => (uniformCentered h x) ^ (4 : ℕ)) := by
    exact Probability.avg_eq_of_const fun x => real_abs_pow_four (uniformCentered h x)
  simpa [uniformCenteredSecondMoment, hrewrite] using hbase

lemma two_abs_mul_s_mul_sqrt_le_sq_add_sq
    (m s : ℝ) (hs : 0 ≤ s) :
    2 * |m| * s * Real.sqrt s ≤ m ^ (2 : ℕ) * s + s ^ (2 : ℕ) := by
  have hsq : 0 ≤ (|m| - Real.sqrt s) ^ (2 : ℕ) := sq_nonneg _
  have habs_sq : |m| ^ (2 : ℕ) = m ^ (2 : ℕ) := sq_abs m
  have hcore : 2 * |m| * Real.sqrt s ≤ m ^ (2 : ℕ) + s := by
    nlinarith [Real.sq_sqrt hs, hsq, habs_sq]
  have hmul := mul_le_mul_of_nonneg_right hcore hs
  nlinarith

lemma centeredNoise_fourth_expansion
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (θ : ℝ) (h : Ω → ℝ) :
    Probability.avg (fun x : Ω => |uniformCenteredNoise θ h x| ^ (4 : ℕ))
      =
    uniformMean h ^ (4 : ℕ)
      + 6 * uniformMean h ^ (2 : ℕ) * θ ^ (2 : ℕ) * uniformCenteredSecondMoment h
      + 4 * uniformMean h * θ ^ (3 : ℕ) *
          Probability.avg (fun x : Ω => (uniformCentered h x) ^ (3 : ℕ))
      + θ ^ (4 : ℕ) *
          Probability.avg (fun x : Ω => (uniformCentered h x) ^ (4 : ℕ)) := by
  let m : ℝ := uniformMean h
  let u : Ω → ℝ := uniformCentered h
  let s : ℝ := uniformCenteredSecondMoment h
  have hu_avg : Probability.avg u = 0 := by
    simpa [u] using uniformCentered_avg_eq_zero h
  have hpoint :
      (fun x : Ω => |uniformCenteredNoise θ h x| ^ (4 : ℕ))
        =
      fun x : Ω =>
        m ^ (4 : ℕ)
          + 4 * m ^ (3 : ℕ) * θ * u x
          + 6 * m ^ (2 : ℕ) * θ ^ (2 : ℕ) * (u x) ^ (2 : ℕ)
          + 4 * m * θ ^ (3 : ℕ) * (u x) ^ (3 : ℕ)
          + θ ^ (4 : ℕ) * (u x) ^ (4 : ℕ) := by
    funext x
    simp [uniformCenteredNoise, m, u, real_abs_pow_four]
    ring
  rw [hpoint]
  rw [Probability.avg_add]
  rw [Probability.avg_add]
  rw [Probability.avg_add]
  rw [Probability.avg_add]
  rw [avg_const]
  rw [Probability.avg_mul_left]
  rw [Probability.avg_mul_left]
  rw [Probability.avg_mul_left]
  rw [Probability.avg_mul_left]
  simp [hu_avg, u, m, uniformCenteredSecondMoment]

/-- Under `UniformQaryTheta24Bound`, the noisy function satisfies
`𝔼 |𝔼 h + θ (h - 𝔼 h)|⁴ ≤ ((𝔼 h)² + Var h)²`. -/
theorem uniformCenteredNoise_fourthMoment_le_meanSq_add_variance_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (Fintype.card Ω : ℝ) θ)
    (h : Ω → ℝ) :
    Probability.avg (fun x : Ω => |uniformCenteredNoise θ h x| ^ (4 : ℕ))
      ≤
    (uniformMean h ^ (2 : ℕ) + uniformCenteredSecondMoment h) ^ (2 : ℕ) := by
  rcases hθ with ⟨hθ0, hθ2, hθ3, hθ4⟩
  let m : ℝ := uniformMean h
  let s : ℝ := uniformCenteredSecondMoment h
  have hs : 0 ≤ s := uniformCenteredSecondMoment_nonneg h
  have hcard_nonneg : 0 ≤ (Fintype.card Ω : ℝ) := by positivity
  have hsqr_card_nonneg : 0 ≤ Real.sqrt (Fintype.card Ω : ℝ) := Real.sqrt_nonneg _
  have hθ3_nonneg : 0 ≤ θ ^ (3 : ℕ) := pow_nonneg hθ0 _
  have hthird_abs :
      |Probability.avg (fun x : Ω => (uniformCentered h x) ^ (3 : ℕ))|
        ≤
      Real.sqrt (Fintype.card Ω : ℝ) * s * Real.sqrt s := by
    calc
      |Probability.avg (fun x : Ω => (uniformCentered h x) ^ (3 : ℕ))|
          ≤ Probability.avg (fun x : Ω => |(uniformCentered h x) ^ (3 : ℕ)|) := by
            exact abs_uniform_avg_le_avg_abs _
      _ =
        Probability.avg (fun x : Ω => |uniformCentered h x| ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro x
          rw [abs_pow]
      _ ≤
        Real.sqrt (Fintype.card Ω : ℝ) * s * Real.sqrt s := by
          simpa [s] using uniformCentered_absThirdMoment_le_card_sqrt h
  have hthird_term :
      4 * m * θ ^ (3 : ℕ) *
          Probability.avg (fun x : Ω => (uniformCentered h x) ^ (3 : ℕ))
        ≤
      (1 / 2) * (m ^ (2 : ℕ) * s + s ^ (2 : ℕ)) := by
    have habs_term :
        4 * m * θ ^ (3 : ℕ) *
            Probability.avg (fun x : Ω => (uniformCentered h x) ^ (3 : ℕ))
          ≤
        4 * |m| * θ ^ (3 : ℕ) *
          (Real.sqrt (Fintype.card Ω : ℝ) * s * Real.sqrt s) := by
      calc
        4 * m * θ ^ (3 : ℕ) *
            Probability.avg (fun x : Ω => (uniformCentered h x) ^ (3 : ℕ))
            ≤
          |4 * m * θ ^ (3 : ℕ) *
            Probability.avg (fun x : Ω => (uniformCentered h x) ^ (3 : ℕ))| := by
            exact le_abs_self _
        _ =
          4 * |m| * θ ^ (3 : ℕ) *
            |Probability.avg (fun x : Ω => (uniformCentered h x) ^ (3 : ℕ))| := by
            rw [abs_mul, abs_mul, abs_mul]
            simp [abs_of_nonneg hθ3_nonneg]
        _ ≤
          4 * |m| * θ ^ (3 : ℕ) *
            (Real.sqrt (Fintype.card Ω : ℝ) * s * Real.sqrt s) := by
            gcongr
    have hcore :=
      two_abs_mul_s_mul_sqrt_le_sq_add_sq m s hs
    have hmul :
        2 * θ ^ (3 : ℕ) * Real.sqrt (Fintype.card Ω : ℝ) *
            (2 * |m| * s * Real.sqrt s)
          ≤
        2 * θ ^ (3 : ℕ) * Real.sqrt (Fintype.card Ω : ℝ) *
          (m ^ (2 : ℕ) * s + s ^ (2 : ℕ)) := by
      exact mul_le_mul_of_nonneg_left hcore
        (mul_nonneg (mul_nonneg (by norm_num) hθ3_nonneg) hsqr_card_nonneg)
    have hcoef :
        2 * θ ^ (3 : ℕ) * Real.sqrt (Fintype.card Ω : ℝ) *
          (m ^ (2 : ℕ) * s + s ^ (2 : ℕ))
        ≤
        (1 / 2) * (m ^ (2 : ℕ) * s + s ^ (2 : ℕ)) := by
      have hsum_nonneg : 0 ≤ m ^ (2 : ℕ) * s + s ^ (2 : ℕ) := by
        nlinarith [sq_nonneg m, hs, sq_nonneg s]
      exact mul_le_mul_of_nonneg_right hθ3 hsum_nonneg
    calc
      4 * m * θ ^ (3 : ℕ) *
          Probability.avg (fun x : Ω => (uniformCentered h x) ^ (3 : ℕ))
        ≤
      4 * |m| * θ ^ (3 : ℕ) *
          (Real.sqrt (Fintype.card Ω : ℝ) * s * Real.sqrt s) := habs_term
      _ =
      2 * θ ^ (3 : ℕ) * Real.sqrt (Fintype.card Ω : ℝ) *
          (2 * |m| * s * Real.sqrt s) := by ring
      _ ≤
      2 * θ ^ (3 : ℕ) * Real.sqrt (Fintype.card Ω : ℝ) *
          (m ^ (2 : ℕ) * s + s ^ (2 : ℕ)) := hmul
      _ ≤
      (1 / 2) * (m ^ (2 : ℕ) * s + s ^ (2 : ℕ)) := hcoef
  have hfourth :
      θ ^ (4 : ℕ) *
          Probability.avg (fun x : Ω => (uniformCentered h x) ^ (4 : ℕ))
        ≤
      (1 / 2) * s ^ (2 : ℕ) := by
    have hbase :
        Probability.avg (fun x : Ω => (uniformCentered h x) ^ (4 : ℕ))
          ≤
        (Fintype.card Ω : ℝ) * s ^ (2 : ℕ) := by
      simpa [s] using uniformCentered_fourthMoment_le_card_mul_second_sq h
    calc
      θ ^ (4 : ℕ) *
          Probability.avg (fun x : Ω => (uniformCentered h x) ^ (4 : ℕ))
        ≤
      θ ^ (4 : ℕ) * ((Fintype.card Ω : ℝ) * s ^ (2 : ℕ)) := by
        exact mul_le_mul_of_nonneg_left hbase (pow_nonneg hθ0 _)
      _ =
      (θ ^ (4 : ℕ) * (Fintype.card Ω : ℝ)) * s ^ (2 : ℕ) := by ring
      _ ≤
      (1 / 2) * s ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_right hθ4 (sq_nonneg s)
  have hsecond :
      6 * m ^ (2 : ℕ) * θ ^ (2 : ℕ) * s
        ≤ m ^ (2 : ℕ) * s := by
    have hms_nonneg : 0 ≤ m ^ (2 : ℕ) * s := by
      exact mul_nonneg (sq_nonneg m) hs
    calc
      6 * m ^ (2 : ℕ) * θ ^ (2 : ℕ) * s
          = (6 * θ ^ (2 : ℕ)) * (m ^ (2 : ℕ) * s) := by ring
      _ ≤ 1 * (m ^ (2 : ℕ) * s) :=
          mul_le_mul_of_nonneg_right hθ2 hms_nonneg
      _ = m ^ (2 : ℕ) * s := by ring
  rw [centeredNoise_fourth_expansion (θ := θ) (h := h)]
  calc
    m ^ (4 : ℕ)
        + 6 * m ^ (2 : ℕ) * θ ^ (2 : ℕ) * s
        + 4 * m * θ ^ (3 : ℕ) *
            Probability.avg (fun x : Ω => (uniformCentered h x) ^ (3 : ℕ))
        + θ ^ (4 : ℕ) *
            Probability.avg (fun x : Ω => (uniformCentered h x) ^ (4 : ℕ))
      ≤
    m ^ (4 : ℕ)
        + m ^ (2 : ℕ) * s
        + (1 / 2) * (m ^ (2 : ℕ) * s + s ^ (2 : ℕ))
        + (1 / 2) * s ^ (2 : ℕ) := by
        linarith
    _ ≤
    (m ^ (2 : ℕ) + s) ^ (2 : ℕ) := by
        ring_nf
        nlinarith [sq_nonneg m, hs, sq_nonneg s]

lemma uniformMean_sq_add_centeredSecondMoment_eq_secondMoment
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) :
    uniformMean h ^ (2 : ℕ) + uniformCenteredSecondMoment h =
      Probability.avg (fun x : Ω => h x ^ (2 : ℕ)) := by
  let m : ℝ := uniformMean h
  have hcenter :
      (fun x : Ω => (uniformCentered h x) ^ (2 : ℕ))
        =
      fun x : Ω => h x ^ (2 : ℕ) - (2 * m) * h x + m ^ (2 : ℕ) := by
    funext x
    simp [uniformCentered, m]
    ring
  have hmean : Probability.avg h = m := by
    rfl
  unfold uniformCenteredSecondMoment
  rw [hcenter]
  rw [Probability.avg_add]
  rw [Probability.avg_sub]
  rw [Probability.avg_mul_left]
  rw [avg_const]
  rw [hmean]
  ring

/-- Under `UniformQaryTheta24Bound`, the one-coordinate noise operator is an `L² → L⁴` contraction:
`𝔼 |T h|⁴ ≤ (𝔼 h²)²`. -/
theorem uniformCenteredNoise_fourthMoment_le_secondMoment_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (Fintype.card Ω : ℝ) θ)
    (h : Ω → ℝ) :
    Probability.avg (fun x : Ω => |uniformCenteredNoise θ h x| ^ (4 : ℕ))
      ≤
    (Probability.avg (fun x : Ω => h x ^ (2 : ℕ))) ^ (2 : ℕ) := by
  simpa [uniformMean_sq_add_centeredSecondMoment_eq_secondMoment h] using
    uniformCenteredNoise_fourthMoment_le_meanSq_add_variance_sq
      (Ω := Ω) (θ := θ) hθ h

/--
The bound `𝔼 |T h|⁴ ≤ ((𝔼 h)² + Var h)²` on the q-ary alphabet `LongCodeValue q`, where the
conditions on `θ` are stated with `card = q`.
-/
theorem longCodeValueCenteredNoise_fourthMoment_le_meanSq_add_variance_sq
    {q : ℕ} [NeZero q] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (h : LongCodeValue q → ℝ) :
    Probability.avg (fun a : LongCodeValue q => |uniformCenteredNoise θ h a| ^ (4 : ℕ))
      ≤
    (uniformMean h ^ (2 : ℕ) + uniformCenteredSecondMoment h) ^ (2 : ℕ) := by
  have hcard : (Fintype.card (LongCodeValue q) : ℝ) = q := by
    simp [LongCodeValue]
  exact
    uniformCenteredNoise_fourthMoment_le_meanSq_add_variance_sq
      (Ω := LongCodeValue q) (θ := θ)
      (by simpa [hcard] using hθ) h

theorem longCodeValueCenteredNoise_fourthMoment_le_secondMoment_sq
    {q : ℕ} [NeZero q] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (h : LongCodeValue q → ℝ) :
    Probability.avg (fun a : LongCodeValue q => |uniformCenteredNoise θ h a| ^ (4 : ℕ))
      ≤
    (Probability.avg (fun a : LongCodeValue q => h a ^ (2 : ℕ))) ^ (2 : ℕ) := by
  have hcard : (Fintype.card (LongCodeValue q) : ℝ) = q := by
    simp [LongCodeValue]
  exact
    uniformCenteredNoise_fourthMoment_le_secondMoment_sq
      (Ω := LongCodeValue q) (θ := θ)
      (by simpa [hcard] using hθ) h

lemma longCodeCoordKernel_apply_sum_eq_uniformCenteredNoise
    {q : ℕ} [NeZero q] (θ : ℝ)
    (x : LongCodeValue q) (h : LongCodeValue q → ℝ) :
    (∑ y : LongCodeValue q, longCodeCoordKernel (q := q) θ x y * h y)
      =
    uniformCenteredNoise θ h x := by
  classical
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hcard : (Fintype.card (LongCodeValue q) : ℝ) = q := by
    simp [LongCodeValue]
  have hkernel :
      ∀ y : LongCodeValue q,
        longCodeCoordKernel (q := q) θ x y =
          θ * (if y = x then 1 else 0 : ℝ) + (1 - θ) / q := by
    intro y
    by_cases hyx : y = x
    · simp [longCodeCoordKernel, hyx]
    · simp [longCodeCoordKernel, hyx]
  have hsingle :
      (∑ y : LongCodeValue q, (if y = x then 1 else 0 : ℝ) * h y) = h x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _hy hyx
      simp [hyx]
    · intro hx
      exact False.elim (hx (Finset.mem_univ x))
  calc
    (∑ y : LongCodeValue q, longCodeCoordKernel (q := q) θ x y * h y)
        =
      ∑ y : LongCodeValue q,
        (θ * (if y = x then 1 else 0 : ℝ) + (1 - θ) / q) * h y := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [hkernel y]
    _ =
      θ * h x + ((1 - θ) / q) * ∑ y : LongCodeValue q, h y := by
        rw [show
            (∑ y : LongCodeValue q,
              (θ * (if y = x then 1 else 0 : ℝ) + (1 - θ) / q) * h y)
              =
            (∑ y : LongCodeValue q,
              θ * ((if y = x then 1 else 0 : ℝ) * h y)) +
              ∑ y : LongCodeValue q, ((1 - θ) / q) * h y by
          simp_rw [add_mul]
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro y _hy
          ring]
        rw [← Finset.mul_sum]
        rw [← Finset.mul_sum]
        rw [hsingle]
    _ =
      uniformCenteredNoise θ h x := by
        unfold uniformCenteredNoise uniformCentered uniformMean Probability.avg
        rw [hcard]
        field_simp [hq_ne]
        ring

/-- The one-coordinate long-code cube is canonically the alphabet itself. -/
def longCodePointOneEquivValue (q : ℕ) [NeZero q] :
    LongCodePoint q 1 ≃ LongCodeValue q where
  toFun x := x 0
  invFun a := fun _ => a
  left_inv x := by
    funext i
    fin_cases i
    rfl
  right_inv a := rfl

lemma longCodeNoise_one_eq_uniformCenteredNoise
    {q : ℕ} [NeZero q] (θ : ℝ)
    (F : LongCodeRealFunc q 1) (x : LongCodePoint q 1) :
    longCodeNoise (q := q) (R := 1) θ F x =
      uniformCenteredNoise θ
        (fun a : LongCodeValue q => F ((longCodePointOneEquivValue q).symm a))
        ((longCodePointOneEquivValue q) x) := by
  classical
  let e := longCodePointOneEquivValue q
  have hsum :
      (∑ y : LongCodePoint q 1,
          longCodeKernel (q := q) (R := 1) θ x y * F y)
        =
      ∑ a : LongCodeValue q,
        longCodeCoordKernel (q := q) θ (e x) a * F (e.symm a) := by
    exact Fintype.sum_equiv e
      (fun y : LongCodePoint q 1 =>
        longCodeKernel (q := q) (R := 1) θ x y * F y)
      (fun a : LongCodeValue q =>
        longCodeCoordKernel (q := q) θ (e x) a * F (e.symm a))
      (by
        intro y
        have hy : (fun _ : Fin 1 => y 0) = y := by
          funext i
          fin_cases i
          rfl
        simp [longCodeKernel, e, longCodePointOneEquivValue, hy])
  unfold longCodeNoise
  rw [hsum]
  exact longCodeCoordKernel_apply_sum_eq_uniformCenteredNoise
    (q := q) θ (e x)
    (fun a : LongCodeValue q => F (e.symm a))

/-- The long-code noise operator `T_θ` on `[q]^1` is an `L² → L⁴` contraction under
`UniformQaryTheta24Bound q θ`. -/
theorem longCodeNoise_one_qaryHypercontractive24
    {q : ℕ} [NeZero q] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (F : LongCodeRealFunc q 1) :
    Probability.avg (fun x : LongCodePoint q 1 =>
        |longCodeNoise (q := q) (R := 1) θ F x| ^ (4 : ℕ))
      ≤
    (Probability.avg (fun x : LongCodePoint q 1 => F x ^ (2 : ℕ))) ^ (2 : ℕ) := by
  classical
  let e := longCodePointOneEquivValue q
  let h : LongCodeValue q → ℝ := fun a => F (e.symm a)
  have hleft :
      Probability.avg (fun x : LongCodePoint q 1 =>
          |longCodeNoise (q := q) (R := 1) θ F x| ^ (4 : ℕ))
        =
      Probability.avg (fun a : LongCodeValue q =>
        |uniformCenteredNoise θ h a| ^ (4 : ℕ)) := by
    exact avg_equiv e
      (fun x : LongCodePoint q 1 =>
        |longCodeNoise (q := q) (R := 1) θ F x| ^ (4 : ℕ))
      (fun a : LongCodeValue q =>
        |uniformCenteredNoise θ h a| ^ (4 : ℕ))
      (by
        intro x
        simp [h, longCodeNoise_one_eq_uniformCenteredNoise (q := q) θ F x, e])
  have hright :
      Probability.avg (fun x : LongCodePoint q 1 => F x ^ (2 : ℕ))
        =
      Probability.avg (fun a : LongCodeValue q => h a ^ (2 : ℕ)) := by
    exact avg_equiv e
      (fun x : LongCodePoint q 1 => F x ^ (2 : ℕ))
      (fun a : LongCodeValue q => h a ^ (2 : ℕ))
      (by
        intro x
        simp [h, e])
  rw [hleft, hright]
  exact longCodeValueCenteredNoise_fourthMoment_le_secondMoment_sq
    (q := q) hθ h

/-- Commutation of finite uniform averages over a product. -/
lemma finite_avg_avg_comm
    {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    Probability.avg (fun a : α => Probability.avg (fun b : β => f a b)) =
      Probability.avg (fun b : β => Probability.avg (fun a : α => f a b)) := by
  calc
    Probability.avg (fun a : α => Probability.avg (fun b : β => f a b))
        = Probability.avg (fun p : α × β => f p.1 p.2) := by
          exact avg_avg_eq_avg_prod f
    _ = Probability.avg (fun p : β × α => f p.2 p.1) := by
          exact avg_equiv (Equiv.prodComm α β)
            (fun p : α × β => f p.1 p.2)
            (fun p : β × α => f p.2 p.1)
            (fun p => rfl)
    _ = Probability.avg (fun b : β => Probability.avg (fun a : α => f a b)) := by
          exact (avg_avg_eq_avg_prod (fun b : β => fun a : α => f a b)).symm

/-- Cauchy-Schwarz for finite uniform averages. -/
lemma finite_avg_cauchy_schwarz
    {β : Type*} [Fintype β] [Nonempty β] (u v : β → ℝ) :
    Probability.avg (fun b : β => u b * v b)
      ≤ Real.sqrt (Probability.avg (fun b : β => (u b) ^ (2 : ℕ))) *
        Real.sqrt (Probability.avg (fun b : β => (v b) ^ (2 : ℕ))) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card β := by
    exact_mod_cast Fintype.card_pos
  have hcard_nonneg : 0 ≤ (Fintype.card β : ℝ) := le_of_lt hcard_pos
  have hcard_ne : (Fintype.card β : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsqrt_card_ne : Real.sqrt (Fintype.card β : ℝ) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.mpr hcard_pos)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset β)) u v
  unfold Probability.avg
  calc
    (∑ b : β, u b * v b) / (Fintype.card β : ℝ)
        ≤ (Real.sqrt (∑ b : β, u b ^ (2 : ℕ)) * Real.sqrt (∑ b : β, v b ^ (2 : ℕ))) /
            (Fintype.card β : ℝ) := by
          exact div_le_div_of_nonneg_right hcs hcard_nonneg
    _ = Real.sqrt ((∑ b : β, u b ^ (2 : ℕ)) / (Fintype.card β : ℝ)) *
        Real.sqrt ((∑ b : β, v b ^ (2 : ℕ)) / (Fintype.card β : ℝ)) := by
          rw [Real.sqrt_div (Finset.sum_nonneg (fun b _ => sq_nonneg (u b))) (Fintype.card β : ℝ)]
          rw [Real.sqrt_div (Finset.sum_nonneg (fun b _ => sq_nonneg (v b))) (Fintype.card β : ℝ)]
          have hsqrt_sq : Real.sqrt (Fintype.card β : ℝ) ^ (2 : ℕ) = Fintype.card β := by
            simp [Real.sq_sqrt hcard_nonneg]
          field_simp [hcard_ne, hsqrt_card_ne]
          rw [hsqrt_sq]

/--
The finite mixed-norm step used in tensorizing `2 → 4` hypercontractivity:
`L⁴_y L²_x ≤ L²_x L⁴_y`, written in squared form.
-/
lemma finite_mixed_norm_minkowski_sq
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (u : α → β → ℝ) :
    Probability.avg (fun b : β => (Probability.avg (fun a : α => u a b)) ^ (2 : ℕ))
      ≤
    (Probability.avg (fun a : α =>
      Real.sqrt (Probability.avg (fun b : β => (u a b) ^ (2 : ℕ))))) ^ (2 : ℕ) := by
  classical
  let s : α → ℝ := fun a => Real.sqrt (Probability.avg (fun b : β => (u a b) ^ (2 : ℕ)))
  have hleft :
      Probability.avg (fun b : β => (Probability.avg (fun a : α => u a b)) ^ (2 : ℕ))
        =
      Probability.avg (fun a : α => Probability.avg (fun a' : α =>
        Probability.avg (fun b : β => u a b * u a' b))) := by
    calc
      Probability.avg (fun b : β => (Probability.avg (fun a : α => u a b)) ^ (2 : ℕ))
          = Probability.avg (fun b : β =>
              Probability.avg (fun p : α × α => u p.1 b * u p.2 b)) := by
            refine Probability.avg_eq_of_const ?_
            intro b
            rw [avg_prod_separable (fun a : α => u a b) (fun a : α => u a b)]
            ring
      _ = Probability.avg (fun p : α × α =>
            Probability.avg (fun b : β => u p.1 b * u p.2 b)) := by
            exact finite_avg_avg_comm (fun b : β => fun p : α × α => u p.1 b * u p.2 b)
      _ = Probability.avg (fun a : α => Probability.avg (fun a' : α =>
            Probability.avg (fun b : β => u a b * u a' b))) := by
            exact (avg_avg_eq_avg_prod (fun a : α => fun a' : α =>
              Probability.avg (fun b : β => u a b * u a' b))).symm
  have hpoint :
      ∀ a a' : α,
        Probability.avg (fun b : β => u a b * u a' b)
          ≤ s a * s a' := by
    intro a a'
    exact finite_avg_cauchy_schwarz (fun b => u a b) (fun b => u a' b)
  have hright :
      Probability.avg (fun a : α => Probability.avg (fun a' : α =>
        Probability.avg (fun b : β => u a b * u a' b)))
      ≤
      Probability.avg (fun a : α => Probability.avg (fun a' : α => s a * s a')) := by
    exact Slice.avg_le_avg_of_mono fun a _ =>
      Slice.avg_le_avg_of_mono fun a' _ => hpoint a a'
  have hsquare :
      Probability.avg (fun a : α => Probability.avg (fun a' : α => s a * s a'))
      = (Probability.avg s) ^ (2 : ℕ) := by
    calc
      Probability.avg (fun a : α => Probability.avg (fun a' : α => s a * s a'))
          = Probability.avg (fun p : α × α => s p.1 * s p.2) := by
            exact avg_avg_eq_avg_prod (fun a : α => fun a' : α => s a * s a')
      _ = Probability.avg s * Probability.avg s := by
            exact avg_prod_separable s s
      _ = (Probability.avg s) ^ (2 : ℕ) := by ring
  calc
    Probability.avg (fun b : β => (Probability.avg (fun a : α => u a b)) ^ (2 : ℕ))
      = Probability.avg (fun a : α => Probability.avg (fun a' : α =>
        Probability.avg (fun b : β => u a b * u a' b))) := hleft
    _ ≤ Probability.avg (fun a : α => Probability.avg (fun a' : α => s a * s a')) := hright
    _ = (Probability.avg s) ^ (2 : ℕ) := hsquare
    _ = (Probability.avg (fun a : α =>
      Real.sqrt (Probability.avg (fun b : β => (u a b) ^ (2 : ℕ))))) ^ (2 : ℕ) := rfl

/-- `T` is an `L² → L⁴` contraction for the uniform measure on `α`, in fourth-moment form:
`𝔼 |T f|⁴ ≤ (𝔼 f²)²` for every `f`. -/
def FiniteL2ToL4Contraction
    {α : Type*} [Fintype α] (T : (α → ℝ) → α → ℝ) : Prop :=
  ∀ f : α → ℝ,
    Probability.avg (fun x : α => |T f x| ^ (4 : ℕ))
      ≤ (Probability.avg (fun x : α => f x ^ (2 : ℕ))) ^ (2 : ℕ)

/-- The tensor product `SX ⊗ SY` of operators on functions of `α` and of `β`, acting on functions
of `α × β` by applying `SY` in the second coordinate and then `SX` in the first. -/
def finiteProductTensorOp
    {α β : Type*} [Fintype α] [Fintype β]
    (SX : (α → ℝ) → α → ℝ) (SY : (β → ℝ) → β → ℝ)
    (F : α × β → ℝ) : α × β → ℝ :=
  fun p => SX (fun x : α => SY (fun y : β => F (x, y)) p.2) p.1

/-- `L² → L⁴` contractions tensorize: if `SX` and `SY` are `L² → L⁴` contractions, so is
`finiteProductTensorOp SX SY`. -/
theorem finiteProductTensorOp_l2ToL4Contraction
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {SX : (α → ℝ) → α → ℝ} {SY : (β → ℝ) → β → ℝ}
    (hX : FiniteL2ToL4Contraction SX)
    (hY : FiniteL2ToL4Contraction SY) :
    FiniteL2ToL4Contraction (finiteProductTensorOp SX SY) := by
  classical
  intro F
  let G : α → β → ℝ := fun x y => SY (fun y' : β => F (x, y')) y
  let H : β → α → ℝ := fun y x => SX (fun x' : α => G x' y) x
  have hleft :
      Probability.avg (fun p : α × β =>
          |finiteProductTensorOp SX SY F p| ^ (4 : ℕ))
        =
      Probability.avg (fun y : β => Probability.avg (fun x : α => |H y x| ^ (4 : ℕ))) := by
    calc
      Probability.avg (fun p : α × β =>
          |finiteProductTensorOp SX SY F p| ^ (4 : ℕ))
          =
        Probability.avg (fun x : α => Probability.avg (fun y : β =>
          |H y x| ^ (4 : ℕ))) := by
          exact (avg_avg_eq_avg_prod (fun x : α => fun y : β =>
            |H y x| ^ (4 : ℕ))).symm
      _ = Probability.avg (fun y : β => Probability.avg (fun x : α =>
            |H y x| ^ (4 : ℕ))) := by
            exact finite_avg_avg_comm (fun x : α => fun y : β =>
              |H y x| ^ (4 : ℕ))
  have hXavg :
      Probability.avg (fun y : β => Probability.avg (fun x : α => |H y x| ^ (4 : ℕ)))
        ≤
      Probability.avg (fun y : β =>
        (Probability.avg (fun x : α => G x y ^ (2 : ℕ))) ^ (2 : ℕ)) := by
    exact Slice.avg_le_avg_of_mono fun y _ => hX (fun x : α => G x y)
  have hmixed :
      Probability.avg (fun y : β =>
        (Probability.avg (fun x : α => G x y ^ (2 : ℕ))) ^ (2 : ℕ))
        ≤
      (Probability.avg (fun x : α =>
        Real.sqrt (Probability.avg (fun y : β =>
          (G x y ^ (2 : ℕ)) ^ (2 : ℕ))))) ^ (2 : ℕ) := by
    exact finite_mixed_norm_minkowski_sq (fun x : α => fun y : β => G x y ^ (2 : ℕ))
  have hsqrt_point :
      ∀ x : α,
        Real.sqrt (Probability.avg (fun y : β => (G x y ^ (2 : ℕ)) ^ (2 : ℕ)))
          ≤ Probability.avg (fun y : β => F (x, y) ^ (2 : ℕ)) := by
    intro x
    have hrewrite :
        Probability.avg (fun y : β => (G x y ^ (2 : ℕ)) ^ (2 : ℕ))
          =
        Probability.avg (fun y : β => |G x y| ^ (4 : ℕ)) := by
      refine Probability.avg_eq_of_const ?_
      intro y
      rw [real_abs_pow_four]
      ring
    have hYx := hY (fun y : β => F (x, y))
    have hsecond_nonneg :
        0 ≤ Probability.avg (fun y : β => F (x, y) ^ (2 : ℕ)) := by
      exact Probability.avg_nonneg fun y => sq_nonneg (F (x, y))
    calc
      Real.sqrt (Probability.avg (fun y : β => (G x y ^ (2 : ℕ)) ^ (2 : ℕ)))
          = Real.sqrt (Probability.avg (fun y : β => |G x y| ^ (4 : ℕ))) := by
            rw [hrewrite]
      _ ≤ Real.sqrt ((Probability.avg (fun y : β => F (x, y) ^ (2 : ℕ))) ^ (2 : ℕ)) := by
            exact Real.sqrt_le_sqrt hYx
      _ = Probability.avg (fun y : β => F (x, y) ^ (2 : ℕ)) := by
            rw [Real.sqrt_sq hsecond_nonneg]
  have havg_sqrt :
      Probability.avg (fun x : α =>
        Real.sqrt (Probability.avg (fun y : β =>
          (G x y ^ (2 : ℕ)) ^ (2 : ℕ))))
        ≤
      Probability.avg (fun x : α => Probability.avg (fun y : β => F (x, y) ^ (2 : ℕ))) := by
    exact Slice.avg_le_avg_of_mono fun x _ => hsqrt_point x
  have hsqrt_avg_nonneg :
      0 ≤ Probability.avg (fun x : α =>
        Real.sqrt (Probability.avg (fun y : β =>
          (G x y ^ (2 : ℕ)) ^ (2 : ℕ)))) := by
    exact Probability.avg_nonneg fun x => Real.sqrt_nonneg _
  have htarget_avg_nonneg :
      0 ≤ Probability.avg (fun x : α => Probability.avg (fun y : β => F (x, y) ^ (2 : ℕ))) := by
    exact Probability.avg_nonneg fun x =>
      Probability.avg_nonneg fun y => sq_nonneg (F (x, y))
  have hsquare :
      (Probability.avg (fun x : α =>
        Real.sqrt (Probability.avg (fun y : β =>
          (G x y ^ (2 : ℕ)) ^ (2 : ℕ))))) ^ (2 : ℕ)
        ≤
      (Probability.avg (fun x : α => Probability.avg (fun y : β => F (x, y) ^ (2 : ℕ)))) ^ (2 : ℕ) := by
    rw [pow_two, pow_two]
    exact mul_le_mul havg_sqrt havg_sqrt hsqrt_avg_nonneg htarget_avg_nonneg
  have hproduct_second :
      Probability.avg (fun x : α => Probability.avg (fun y : β => F (x, y) ^ (2 : ℕ)))
        =
      Probability.avg (fun p : α × β => F p ^ (2 : ℕ)) := by
    exact avg_avg_eq_avg_prod (fun x : α => fun y : β => F (x, y) ^ (2 : ℕ))
  calc
    Probability.avg (fun p : α × β =>
        |finiteProductTensorOp SX SY F p| ^ (4 : ℕ))
      = Probability.avg (fun y : β => Probability.avg (fun x : α => |H y x| ^ (4 : ℕ))) := hleft
    _ ≤ Probability.avg (fun y : β =>
        (Probability.avg (fun x : α => G x y ^ (2 : ℕ))) ^ (2 : ℕ)) := hXavg
    _ ≤ (Probability.avg (fun x : α =>
        Real.sqrt (Probability.avg (fun y : β =>
          (G x y ^ (2 : ℕ)) ^ (2 : ℕ))))) ^ (2 : ℕ) := hmixed
    _ ≤ (Probability.avg (fun x : α => Probability.avg (fun y : β => F (x, y) ^ (2 : ℕ)))) ^ (2 : ℕ) :=
        hsquare
    _ = (Probability.avg (fun p : α × β => F p ^ (2 : ℕ))) ^ (2 : ℕ) := by
        rw [hproduct_second]

/-- Splitting off the coordinate `k` factors the long-code product noise kernel into the
one-coordinate kernel times the kernel on the remaining coordinates. -/
lemma longCodeKernel_insertAt
    {q R : ℕ} [NeZero q] (θ : ℝ)
    (k : Fin (R + 1))
    (a b : LongCodeValue q)
    (x y : LongCodePoint q R) :
    longCodeKernel (q := q) (R := R + 1) θ
        (longCodePointInsertAt (q := q) k a x)
        (longCodePointInsertAt (q := q) k b y)
      =
    longCodeCoordKernel (q := q) θ a b *
      longCodeKernel (q := q) (R := R) θ x y := by
  unfold longCodeKernel
  rw [Fin.prod_univ_succAbove
    (fun i : Fin (R + 1) =>
      longCodeCoordKernel (q := q) θ
        (longCodePointInsertAt (q := q) k a x i)
        (longCodePointInsertAt (q := q) k b y i)) k]
  simp [longCodePointInsertAt]

/--
After splitting off one coordinate, the long-code product noise operator is the tensor product of
the one-coordinate noise operator `uniformCenteredNoise θ` and the noise operator on the remaining
coordinates.
-/
lemma longCodeNoise_insertAt_eq_tensorOp
    {q R : ℕ} [NeZero q] (θ : ℝ)
    (k : Fin (R + 1))
    (F : LongCodeRealFunc q (R + 1))
    (a : LongCodeValue q) (x : LongCodePoint q R) :
    longCodeNoise (q := q) (R := R + 1) θ F
        (longCodePointInsertAt (q := q) k a x)
      =
    finiteProductTensorOp
      (uniformCenteredNoise (Ω := LongCodeValue q) θ)
      (fun H : LongCodePoint q R → ℝ =>
        longCodeNoise (q := q) (R := R) θ H)
      (fun p : LongCodeValue q × LongCodePoint q R =>
        F (longCodePointInsertAt (q := q) k p.1 p.2))
      (a, x) := by
  classical
  let Fsplit : LongCodeValue q × LongCodePoint q R → ℝ :=
    fun p => F (longCodePointInsertAt (q := q) k p.1 p.2)
  have hsplit_sum :
      (∑ p : LongCodeValue q × LongCodePoint q R,
          (longCodeCoordKernel (q := q) θ a p.1 *
              longCodeKernel (q := q) (R := R) θ x p.2) *
            Fsplit p)
        =
      ∑ b : LongCodeValue q,
        longCodeCoordKernel (q := q) θ a b *
          (∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) θ x y *
              Fsplit (b, y)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro b _hb
    calc
      (∑ y, longCodeCoordKernel (q := q) θ a (b, y).1 *
          longCodeKernel (q := q) (R := R) θ x (b, y).2 * Fsplit (b, y))
        =
      ∑ y : LongCodePoint q R,
          longCodeCoordKernel (q := q) θ a b *
            (longCodeKernel (q := q) (R := R) θ x y * Fsplit (b, y)) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          ring
      _ =
      longCodeCoordKernel (q := q) θ a b *
        (∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) θ x y * Fsplit (b, y)) := by
          rw [Finset.mul_sum]
  calc
    longCodeNoise (q := q) (R := R + 1) θ F
        (longCodePointInsertAt (q := q) k a x)
      =
    ∑ z : LongCodePoint q (R + 1),
        longCodeKernel (q := q) (R := R + 1) θ
          (longCodePointInsertAt (q := q) k a x) z * F z := by
        rfl
    _ =
    ∑ p : LongCodeValue q × LongCodePoint q R,
        longCodeKernel (q := q) (R := R + 1) θ
          (longCodePointInsertAt (q := q) k a x)
          (longCodePointInsertAt (q := q) k p.1 p.2) *
          F (longCodePointInsertAt (q := q) k p.1 p.2) := by
        exact sum_longCodePoint_eq_sum_split_active
          (q := q) (R := R) k
          (fun z : LongCodePoint q (R + 1) =>
            longCodeKernel (q := q) (R := R + 1) θ
              (longCodePointInsertAt (q := q) k a x) z * F z)
    _ =
    ∑ p : LongCodeValue q × LongCodePoint q R,
        (longCodeCoordKernel (q := q) θ a p.1 *
            longCodeKernel (q := q) (R := R) θ x p.2) *
          Fsplit p := by
        refine Finset.sum_congr rfl ?_
        intro p _hp
        rw [longCodeKernel_insertAt (q := q) (R := R) θ k a p.1 x p.2]
    _ =
    ∑ b : LongCodeValue q,
      longCodeCoordKernel (q := q) θ a b *
        (∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) θ x y *
            Fsplit (b, y)) := hsplit_sum
    _ =
    uniformCenteredNoise (Ω := LongCodeValue q) θ
      (fun b : LongCodeValue q =>
        longCodeNoise (q := q) (R := R) θ
          (fun y : LongCodePoint q R => Fsplit (b, y)) x) a := by
        exact longCodeCoordKernel_apply_sum_eq_uniformCenteredNoise
          (q := q) θ a
          (fun b : LongCodeValue q =>
            longCodeNoise (q := q) (R := R) θ
              (fun y : LongCodePoint q R => Fsplit (b, y)) x)
    _ =
    finiteProductTensorOp
      (uniformCenteredNoise (Ω := LongCodeValue q) θ)
      (fun H : LongCodePoint q R → ℝ =>
        longCodeNoise (q := q) (R := R) θ H)
      Fsplit
      (a, x) := by
        rfl

/-- The case `R = 0` of the `L² → L⁴` bound for the long-code noise operator. -/
theorem longCodeNoise_qaryHypercontractive24_zero
    {q : ℕ} [NeZero q] (θ : ℝ)
    (F : LongCodeRealFunc q 0) :
    Probability.avg (fun x : LongCodePoint q 0 =>
        |longCodeNoise (q := q) (R := 0) θ F x| ^ (4 : ℕ))
      ≤
    (Probability.avg (fun x : LongCodePoint q 0 => F x ^ (2 : ℕ))) ^ (2 : ℕ) := by
  classical
  have hleft :
      Probability.avg (fun x : LongCodePoint q 0 =>
          |longCodeNoise (q := q) (R := 0) θ F x| ^ (4 : ℕ))
        =
      F default ^ (4 : ℕ) := by
    calc
      Probability.avg (fun x : LongCodePoint q 0 =>
          |longCodeNoise (q := q) (R := 0) θ F x| ^ (4 : ℕ))
        =
      Probability.avg (fun _ : LongCodePoint q 0 => F default ^ (4 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro x
          have hnoise :
              longCodeNoise (q := q) (R := 0) θ F x = F default := by
            unfold longCodeNoise
            rw [Finset.sum_eq_single default]
            · have hx : x = default := Subsingleton.elim x default
              simp [longCodeKernel, hx]
            · intro y _hy hy
              exact False.elim (hy (Subsingleton.elim y default))
            · intro hnot
              exact False.elim (hnot (Finset.mem_univ default))
          rw [hnoise]
          rw [real_abs_pow_four]
      _ = F default ^ (4 : ℕ) := by
          exact avg_const _
  have hright :
      Probability.avg (fun x : LongCodePoint q 0 => F x ^ (2 : ℕ))
        =
      F default ^ (2 : ℕ) := by
    calc
      Probability.avg (fun x : LongCodePoint q 0 => F x ^ (2 : ℕ))
        =
      Probability.avg (fun _ : LongCodePoint q 0 => F default ^ (2 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro x
          rw [Subsingleton.elim x default]
      _ = F default ^ (2 : ℕ) := by
          exact avg_const _
  rw [hleft, hright]
  change F default ^ (4 : ℕ) ≤ (F default ^ (2 : ℕ)) ^ (2 : ℕ)
  rw [show (F default ^ (2 : ℕ)) ^ (2 : ℕ) = F default ^ (4 : ℕ) by ring]

/-- The induction step of the `L² → L⁴` bound for the long-code noise operator: the bound on
`[q]^R` implies the bound on `[q]^(R+1)`. -/
theorem longCodeNoise_qaryHypercontractive24_succ
    {q R : ℕ} [NeZero q] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (htail :
      ∀ H : LongCodeRealFunc q R,
        Probability.avg (fun x : LongCodePoint q R =>
            |longCodeNoise (q := q) (R := R) θ H x| ^ (4 : ℕ))
          ≤
        (Probability.avg (fun x : LongCodePoint q R => H x ^ (2 : ℕ))) ^ (2 : ℕ))
    (F : LongCodeRealFunc q (R + 1)) :
    Probability.avg (fun x : LongCodePoint q (R + 1) =>
        |longCodeNoise (q := q) (R := R + 1) θ F x| ^ (4 : ℕ))
      ≤
    (Probability.avg (fun x : LongCodePoint q (R + 1) => F x ^ (2 : ℕ))) ^ (2 : ℕ) := by
  classical
  let k : Fin (R + 1) := 0
  let Fsplit : LongCodeValue q × LongCodePoint q R → ℝ :=
    fun p => F (longCodePointInsertAt (q := q) k p.1 p.2)
  have : Nonempty (LongCodePoint q R) := ⟨fun _ => 0⟩
  have hcoord :
      FiniteL2ToL4Contraction
        (uniformCenteredNoise (Ω := LongCodeValue q) θ) := by
    intro h
    exact longCodeValueCenteredNoise_fourthMoment_le_secondMoment_sq
      (q := q) hθ h
  have htail_contract :
      FiniteL2ToL4Contraction
        (fun H : LongCodePoint q R → ℝ =>
          longCodeNoise (q := q) (R := R) θ H) := by
    intro H
    exact htail H
  have hprod :=
    finiteProductTensorOp_l2ToL4Contraction
      (α := LongCodeValue q) (β := LongCodePoint q R)
      (SX := uniformCenteredNoise (Ω := LongCodeValue q) θ)
      (SY := fun H : LongCodePoint q R → ℝ =>
        longCodeNoise (q := q) (R := R) θ H)
      hcoord htail_contract Fsplit
  have hleft :
      Probability.avg (fun x : LongCodePoint q (R + 1) =>
          |longCodeNoise (q := q) (R := R + 1) θ F x| ^ (4 : ℕ))
        =
      Probability.avg (fun p : LongCodeValue q × LongCodePoint q R =>
          |finiteProductTensorOp
            (uniformCenteredNoise (Ω := LongCodeValue q) θ)
            (fun H : LongCodePoint q R → ℝ =>
              longCodeNoise (q := q) (R := R) θ H)
            Fsplit p| ^ (4 : ℕ)) := by
    rw [avg_longCodePoint_eq_avg_split_active (q := q) (R := R) k]
    refine Probability.avg_eq_of_const ?_
    intro p
    rw [longCodeNoise_insertAt_eq_tensorOp
      (q := q) (R := R) θ k F p.1 p.2]
  have hright :
      Probability.avg (fun x : LongCodePoint q (R + 1) => F x ^ (2 : ℕ))
        =
      Probability.avg (fun p : LongCodeValue q × LongCodePoint q R =>
        Fsplit p ^ (2 : ℕ)) := by
    rw [avg_longCodePoint_eq_avg_split_active (q := q) (R := R) k]
  calc
    Probability.avg (fun x : LongCodePoint q (R + 1) =>
        |longCodeNoise (q := q) (R := R + 1) θ F x| ^ (4 : ℕ))
      =
    Probability.avg (fun p : LongCodeValue q × LongCodePoint q R =>
        |finiteProductTensorOp
          (uniformCenteredNoise (Ω := LongCodeValue q) θ)
          (fun H : LongCodePoint q R → ℝ =>
            longCodeNoise (q := q) (R := R) θ H)
          Fsplit p| ^ (4 : ℕ)) := hleft
    _ ≤ (Probability.avg (fun p : LongCodeValue q × LongCodePoint q R =>
        Fsplit p ^ (2 : ℕ))) ^ (2 : ℕ) := hprod
    _ = (Probability.avg (fun x : LongCodePoint q (R + 1) => F x ^ (2 : ℕ))) ^ (2 : ℕ) := by
        rw [hright]

/-- `L² → L⁴` hypercontractivity of the q-ary long-code noise operator: under
`UniformQaryTheta24Bound q θ`, every `F : [q]^R → ℝ` satisfies `𝔼 |T_θ F|⁴ ≤ (𝔼 F²)²`. -/
theorem longCodeNoise_qaryHypercontractive24_anyLength
    {q R : ℕ} [NeZero q] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (F : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        |longCodeNoise (q := q) (R := R) θ F x| ^ (4 : ℕ))
      ≤
    (Probability.avg (fun x : LongCodePoint q R => F x ^ (2 : ℕ))) ^ (2 : ℕ) := by
  induction R with
  | zero =>
      exact longCodeNoise_qaryHypercontractive24_zero (q := q) θ F
  | succ R ih =>
      exact longCodeNoise_qaryHypercontractive24_succ (q := q) (R := R) hθ ih F

end

end
end UniqueGames
