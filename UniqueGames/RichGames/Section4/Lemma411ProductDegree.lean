import UniqueGames.RichGames.Section4.Lemma411Hypercontractive

/-!
# The degree-`2d` product step for Lemma 4.11

The eighth-moment part of the `m`-ary hypercontractive estimate in Lemma 4.11 of
Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141), needs the Fourier support fact
that the product of two degree-`d` functions has degree at most `2d`.  This file proves that fact
for the long-code Fourier projection and then applies the degree-`2d` bound
`lowDegreePartReal_fourth_moment_le` to the square `(f^{≤d})²`, giving the eighth-moment bound
`lowDegreePartReal_eighth_moment_le`.
-/

namespace UniqueGames.RichGames

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Long-code characters multiply by adding their frequencies. -/
theorem longCodeChar_mul
    {q R : ℕ} [NeZero q] (α β x : LongCodePoint q R) :
    longCodeChar (q := q) (R := R) α x * longCodeChar (q := q) (R := R) β x =
      longCodeChar (q := q) (R := R) (α + β) x := by
  rw [longCodeChar_eq_stdAddChar_sum, longCodeChar_eq_stdAddChar_sum,
    longCodeChar_eq_stdAddChar_sum]
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp [Finset.sum_add_distrib, add_mul]

/-- The Fourier degree is subadditive under frequency addition. -/
theorem longCodeDegree_add_le
    {q R : ℕ} [NeZero q] (α β : LongCodePoint q R) :
    longCodeDegree (q := q) (α + β) ≤
      longCodeDegree (q := q) α + longCodeDegree (q := q) β := by
  classical
  have hsub : longCodeSupport (q := q) (α + β) ⊆
      longCodeSupport (q := q) α ∪ longCodeSupport (q := q) β := by
    intro i hi
    by_contra hnot
    have hα : α i = 0 := by
      by_contra hα
      apply hnot
      simp [longCodeSupport, hα]
    have hβ : β i = 0 := by
      by_contra hβ
      apply hnot
      simp [longCodeSupport, hβ]
    have hi' : i ∉ longCodeSupport (q := q) (α + β) := by
      simp [longCodeSupport, hα, hβ]
    exact hi' hi
  calc
    longCodeDegree (q := q) (α + β) =
        (longCodeSupport (q := q) (α + β)).card := rfl
    _ ≤ (longCodeSupport (q := q) α ∪ longCodeSupport (q := q) β).card :=
      Finset.card_le_card hsub
    _ ≤ (longCodeSupport (q := q) α).card +
        (longCodeSupport (q := q) β).card := Finset.card_union_le _ _

/-- A square of a degree-`d` Fourier projection has no coefficient above degree `2d`. -/
theorem longCodeFourierCoeff_lowDegreePartC_mul_sq_eq_zero
    {q R d : ℕ} [NeZero q] (f : LongCodeComplexFunc q R)
    (β : LongCodePoint q R) (hβ : 2 * d < longCodeDegree (q := q) β) :
    longCodeFourierCoeff (q := q) (R := R)
        (fun x => longCodeLowDegreePartC (q := q) (R := R) d f x ^ 2) β = 0 := by
  classical
  let S : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d
  have hprod (x : LongCodePoint q R) :
      longCodeLowDegreePartC (q := q) (R := R) d f x ^ 2 =
        ∑ α ∈ S, (∑ γ ∈ S,
          (longCodeFourierCoeff (q := q) (R := R) f α *
              longCodeFourierCoeff (q := q) (R := R) f γ) *
            longCodeChar (q := q) (R := R) (α + γ) x) := by
    unfold longCodeLowDegreePartC
    change
      (∑ α ∈ S,
          longCodeFourierCoeff (q := q) (R := R) f α *
            longCodeChar (q := q) (R := R) α x) ^ 2 = _
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro α hα
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro γ hγ
    calc
      (longCodeFourierCoeff (q := q) (R := R) f α *
          longCodeChar (q := q) (R := R) α x) *
          (longCodeFourierCoeff (q := q) (R := R) f γ *
            longCodeChar (q := q) (R := R) γ x) =
          (longCodeFourierCoeff (q := q) (R := R) f α *
            longCodeFourierCoeff (q := q) (R := R) f γ) *
            (longCodeChar (q := q) (R := R) α x *
              longCodeChar (q := q) (R := R) γ x) := by ring
      _ = (longCodeFourierCoeff (q := q) (R := R) f α *
            longCodeFourierCoeff (q := q) (R := R) f γ) *
            longCodeChar (q := q) (R := R) (α + γ) x := by
          rw [longCodeChar_mul]
  have horth (α γ : LongCodePoint q R) :
      (Fintype.card (LongCodePoint q R) : ℂ)⁻¹ *
          ∑ x : LongCodePoint q R,
            longCodeChar (q := q) (R := R) (α + γ) x *
              conj (longCodeChar (q := q) (R := R) β x) =
        if α + γ = β then 1 else 0 := by
    simpa [div_eq_mul_inv, mul_comm] using
      (avg_longCodeChar_mul_conj_eq_ite (q := q) (R := R) (α + γ) β)
  unfold longCodeFourierCoeff
  simp_rw [hprod]
  change (Fintype.card (LongCodePoint q R) : ℂ)⁻¹ *
      ∑ x ∈ (Finset.univ : Finset (LongCodePoint q R)),
        (∑ α ∈ S, ∑ γ ∈ S,
          (longCodeFourierCoeff (q := q) (R := R) f α *
              longCodeFourierCoeff (q := q) (R := R) f γ) *
            longCodeChar (q := q) (R := R) (α + γ) x) *
          conj (longCodeChar (q := q) (R := R) β x) = 0
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (LongCodePoint q R))) (t := S)]
  have hswap :
      (∑ α ∈ S, ∑ x : LongCodePoint q R, ∑ γ ∈ S,
          (longCodeFourierCoeff (q := q) (R := R) f α *
              longCodeFourierCoeff (q := q) (R := R) f γ) *
            longCodeChar (q := q) (R := R) (α + γ) x *
              conj (longCodeChar (q := q) (R := R) β x)) =
        ∑ α ∈ S, ∑ γ ∈ S, ∑ x : LongCodePoint q R,
          (longCodeFourierCoeff (q := q) (R := R) f α *
              longCodeFourierCoeff (q := q) (R := R) f γ) *
            longCodeChar (q := q) (R := R) (α + γ) x *
              conj (longCodeChar (q := q) (R := R) β x) := by
    refine Finset.sum_congr rfl ?_
    intro α hα
    rw [Finset.sum_comm (s := (Finset.univ : Finset (LongCodePoint q R))) (t := S)]
  rw [hswap]
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero ?_
  intro α hα
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero ?_
  intro γ hγ
  have hfactor :
      ∑ x : LongCodePoint q R,
          (longCodeFourierCoeff (q := q) (R := R) f α *
              longCodeFourierCoeff (q := q) (R := R) f γ) *
            longCodeChar (q := q) (R := R) (α + γ) x *
              conj (longCodeChar (q := q) (R := R) β x) =
        (longCodeFourierCoeff (q := q) (R := R) f α *
          longCodeFourierCoeff (q := q) (R := R) f γ) *
          ∑ x : LongCodePoint q R,
            longCodeChar (q := q) (R := R) (α + γ) x *
              conj (longCodeChar (q := q) (R := R) β x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x hx
    ring
  rw [hfactor]
  have hαd : longCodeDegree (q := q) α ≤ d := (Finset.mem_filter.1 hα).2
  have hγd : longCodeDegree (q := q) γ ≤ d := (Finset.mem_filter.1 hγ).2
  have hne : α + γ ≠ β := by
    intro heq
    have hsum : longCodeDegree (q := q) (α + γ) ≤ 2 * d := by
      calc
        longCodeDegree (q := q) (α + γ) ≤
            longCodeDegree (q := q) α + longCodeDegree (q := q) γ :=
          longCodeDegree_add_le α γ
        _ ≤ d + d := Nat.add_le_add hαd hγd
        _ = 2 * d := by omega
    have hβ' : longCodeDegree (q := q) β ≤ 2 * d := by
      rw [← heq]
      exact hsum
    omega
  calc
    _ = (longCodeFourierCoeff (q := q) (R := R) f α *
          longCodeFourierCoeff (q := q) (R := R) f γ) *
        ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹ *
          ∑ x : LongCodePoint q R,
            longCodeChar (q := q) (R := R) (α + γ) x *
              conj (longCodeChar (q := q) (R := R) β x)) := by ring
    _ = (longCodeFourierCoeff (q := q) (R := R) f α *
          longCodeFourierCoeff (q := q) (R := R) f γ) *
        (if α + γ = β then 1 else 0) := by rw [horth α γ]
    _ = 0 := by simp [hne]

/-- The square of a degree-`d` Fourier projection is fixed by the degree-`2d` projection. -/
theorem longCodeLowDegreePartC_mul_sq_eq_self
    {q R d : ℕ} [NeZero q] (f : LongCodeComplexFunc q R) :
    longCodeLowDegreePartC (q := q) (R := R) (2 * d)
        (fun x => longCodeLowDegreePartC (q := q) (R := R) d f x ^ 2) =
      (fun x => longCodeLowDegreePartC (q := q) (R := R) d f x ^ 2) := by
  funext x
  have hhigh : longCodeHighDegreePartC (q := q) (R := R) (2 * d)
        (fun x => longCodeLowDegreePartC (q := q) (R := R) d f x ^ 2) x = 0 := by
    unfold longCodeHighDegreePartC
    refine Finset.sum_eq_zero ?_
    intro β hβ
    have hβ' : 2 * d < longCodeDegree (q := q) β :=
      (Finset.mem_filter.1 hβ).2
    rw [longCodeFourierCoeff_lowDegreePartC_mul_sq_eq_zero f β hβ']
    simp
  have hsplit := longCodeLowDegreePartC_add_highDegreePartC (q := q) (R := R)
    (2 * d) (fun x => longCodeLowDegreePartC (q := q) (R := R) d f x ^ 2) x
  rw [hhigh, add_zero] at hsplit
  exact hsplit

/-- The real square of `f^{≤d}` is fixed by the real degree-`2d` projection. -/
theorem lowDegreePartReal_mul_sq_eq_self
    {q R d : ℕ} [NeZero q] (f : LongCodeRealFunc q R) :
    lowDegreePartReal (q := q) (R := R) (2 * d)
        (fun x => lowDegreePartReal (q := q) (R := R) d f x ^ 2) =
      (fun x => lowDegreePartReal (q := q) (R := R) d f x ^ 2) := by
  let g : LongCodeRealFunc q R := fun x => lowDegreePartReal d f x ^ 2
  have hC : longCodeComplexify g =
      (fun x => longCodeLowDegreePartC (q := q) (R := R) d
        (longCodeComplexify f) x ^ 2) := by
    funext x
    dsimp [g, longCodeComplexify]
    rw [← lowDegreePartReal_coe (q := q) (R := R) d f x]
    norm_num
  have hproj := longCodeLowDegreePartC_mul_sq_eq_self
    (q := q) (R := R) (d := d) (longCodeComplexify f)
  funext x
  have hcast := lowDegreePartReal_coe (q := q) (R := R) (2 * d) g x
  rw [hC] at hcast
  rw [hproj] at hcast
  change ((lowDegreePartReal (q := q) (R := R) (2 * d) g x : ℝ) : ℂ) =
    longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify f) x ^ 2 at hcast
  rw [← lowDegreePartReal_coe (q := q) (R := R) d f x] at hcast
  have hreal := congrArg Complex.re hcast
  have hsq : (((lowDegreePartReal (q := q) (R := R) d f x : ℝ) : ℂ) ^ 2).re =
      lowDegreePartReal (q := q) (R := R) d f x ^ 2 := by
    norm_num [pow_two, Complex.mul_re]
  rw [hsq] at hreal
  simpa [g] using hreal

/-- **The eighth-moment bound used in Lemma 4.11.**  If `θ > 0` satisfies
`UniformQaryTheta24Bound q θ`, then
`E[(f^{≤d})⁸] ≤ (θ^{-4d})² · ((θ^{-2d})² · E[(f^{≤d})²]²)²`: the fourth-moment bound at degree
`2d` applied to `(f^{≤d})²`, followed by the one at degree `d`. -/
theorem lowDegreePartReal_eighth_moment_le
    {q R d : ℕ} [NeZero q] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ) (hθpos : 0 < θ)
    (f : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        (lowDegreePartReal d f x) ^ 8) ≤
      (θ⁻¹ ^ (4 * d)) ^ 2 *
        ((θ⁻¹ ^ (2 * d)) ^ 2 *
          (Probability.avg (fun x : LongCodePoint q R =>
            (lowDegreePartReal d f x) ^ 2)) ^ 2) ^ 2 := by
  let g : LongCodeRealFunc q R := fun x => lowDegreePartReal d f x ^ 2
  have h4 := lowDegreePartReal_fourth_moment_le (m := q) (R := R) (d := 2 * d)
    hθ hθpos g
  rw [lowDegreePartReal_mul_sq_eq_self (q := q) (R := R) (d := d) f] at h4
  have h4f := lowDegreePartReal_fourth_moment_le (m := q) (R := R) (d := d)
    hθ hθpos f
  dsimp [g] at h4
  have hmoment : Probability.avg (fun x : LongCodePoint q R =>
      lowDegreePartReal d f x ^ 4) =
      Probability.avg (fun x : LongCodePoint q R =>
        (lowDegreePartReal d f x ^ 2) ^ 2) := by
    congr 1
    funext x
    ring
  have h8 : Probability.avg (fun x : LongCodePoint q R =>
      lowDegreePartReal d f x ^ 8) ≤
      (θ⁻¹ ^ (4 * d)) ^ 2 *
        (Probability.avg (fun x : LongCodePoint q R =>
          lowDegreePartReal d f x ^ 4)) ^ 2 := by
    calc
      Probability.avg (fun x : LongCodePoint q R => lowDegreePartReal d f x ^ 8) =
          Probability.avg (fun x : LongCodePoint q R =>
            (lowDegreePartReal d f x ^ 2) ^ 4) := by
              congr 1
              funext x
              ring
      _ ≤ (θ⁻¹ ^ (2 * (2 * d))) ^ 2 *
          (Probability.avg (fun x : LongCodePoint q R =>
            (lowDegreePartReal d f x ^ 2) ^ 2)) ^ 2 := h4
      _ = (θ⁻¹ ^ (4 * d)) ^ 2 *
          (Probability.avg (fun x : LongCodePoint q R =>
            lowDegreePartReal d f x ^ 4)) ^ 2 := by
              rw [show 2 * (2 * d) = 4 * d by omega, hmoment]
  have h4nonneg : 0 ≤ Probability.avg (fun x : LongCodePoint q R =>
      lowDegreePartReal d f x ^ 4) :=
    Probability.avg_nonneg (fun x => by positivity)
  have hboundnonneg : 0 ≤ (θ⁻¹ ^ (2 * d)) ^ 2 *
      (Probability.avg (fun x : LongCodePoint q R =>
        lowDegreePartReal d f x ^ 2)) ^ 2 := by positivity
  have h4sq : (Probability.avg (fun x : LongCodePoint q R =>
      lowDegreePartReal d f x ^ 4)) ^ 2 ≤
      ((θ⁻¹ ^ (2 * d)) ^ 2 *
        (Probability.avg (fun x : LongCodePoint q R =>
          lowDegreePartReal d f x ^ 2)) ^ 2) ^ 2 := by
    nlinarith [h4f]
  calc
    Probability.avg (fun x : LongCodePoint q R => lowDegreePartReal d f x ^ 8) ≤
        (θ⁻¹ ^ (4 * d)) ^ 2 *
          (Probability.avg (fun x : LongCodePoint q R =>
            lowDegreePartReal d f x ^ 4)) ^ 2 := h8
    _ ≤ (θ⁻¹ ^ (4 * d)) ^ 2 *
        ((θ⁻¹ ^ (2 * d)) ^ 2 *
          (Probability.avg (fun x : LongCodePoint q R =>
            lowDegreePartReal d f x ^ 2)) ^ 2) ^ 2 := by
      gcongr

end

end UniqueGames.RichGames
