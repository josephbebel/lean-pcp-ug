import UniqueGames.RichGames.Section4.LowDegreeReal
import UniqueGames.RichGames.Analytic
/-!
# Averaging outside a retained set of coordinates

This file defines the conditional average `E[f | L]` that keeps the coordinates in `L` and
averages the others (`longCodeRetainAverage`), and shows that its Fourier expansion keeps exactly
the characters supported in `L`. Consequently the energy of the residual `f - E[f | L]` is at
most the Fourier mass of `f` above degree `d` plus the degree-`≤ d` influences of `f` outside
`L` (`avg_sq_sub_retainAverage_le`). Finally, on a restriction fibre disjoint from `L`, the
normalized residual `(f - g + 1)/2` has a quarter of the influence of `f`
(`longCodeInfluence_restrict_retainedResidual`).

These are the ingredients of `badRestriction_smallRegime`, the case of Lemma 3.1 of
Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141) for `n` below a threshold, where
`L` is the set of coordinates with large low-degree influence.
-/

open Finset
open scoped BigOperators ComplexConjugate
open Boolean
noncomputable section
namespace UniqueGames.RichGames
variable {m R : ℕ} [NeZero m]

/-- The conditional average `E[f | L]`: `x ↦ E_y[f(z)]` with `z_i = x_i` for `i ∈ L` and
`z_i = y_i` otherwise, `y` uniform. -/
def longCodeRetainAverage (L : Finset (Fin R)) (f : LongCodeRealFunc m R) :
    LongCodeRealFunc m R :=
  fun x => Probability.avg (fun y : LongCodePoint m R => f (fun i => if i ∈ L then x i else y i))

/-- Averaging a character over the coordinates outside `L` gives `χ_α(x)` if the support of `α` is
contained in `L`, and `0` otherwise. -/
theorem avg_longCodeChar_retain (L : Finset (Fin R)) (α x : LongCodePoint m R) :
    (∑ y : LongCodePoint m R,
      longCodeChar α (fun i => if i ∈ L then x i else y i)) /
      (Fintype.card (LongCodePoint m R) : ℂ) =
    if longCodeSupport α ⊆ L then longCodeChar α x else 0 := by
  classical
  let a : LongCodePoint m R := fun i => if i ∈ L then α i else 0
  let b : LongCodePoint m R := fun i => if i ∈ L then 0 else α i
  have hsplit (y : LongCodePoint m R) :
      longCodeChar α (fun i => if i ∈ L then x i else y i) =
      longCodeChar a x * longCodeChar b y := by
    simp only [longCodeChar_eq_stdAddChar_sum]
    rw [← AddChar.map_add_eq_mul, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    dsimp [a, b]
    split_ifs <;> simp
  have hb : b = 0 ↔ longCodeSupport α ⊆ L := by
    constructor
    · intro h i hi
      by_contra hn
      have hz := congrFun h i
      have ha : α i ≠ 0 := (mem_filter.mp hi).2
      exact ha (by simpa [b, hn] using hz)
    · intro h
      funext i
      by_cases hi : i ∈ L
      · simp [b, hi]
      · have hz : α i = 0 := by
          by_contra ha
          exact hi (h (mem_filter.mpr ⟨mem_univ _, ha⟩))
        simp [b, hi, hz]
  simp_rw [hsplit]
  rw [← mul_sum]
  have hsum : ∑ y : LongCodePoint m R, longCodeChar b y =
      if b = 0 then (Fintype.card (LongCodePoint m R) : ℂ) else 0 := by
    unfold longCodeChar
    rw [sum_stdLinearAddCharPi_eq_ite]
    split_ifs <;> simp
  rw [hsum]
  by_cases h : longCodeSupport α ⊆ L
  · have ha : a = α := by
      funext i
      by_cases hi : i ∈ L
      · simp [a, hi]
      · have hz : α i = 0 := by
          by_contra ha
          exact hi (h (mem_filter.mpr ⟨mem_univ _, ha⟩))
        simp [a, hi, hz]
    simp [hb.mpr h, h, ha]
  · have hb0 : b ≠ 0 := fun hb0 => h (hb.mp hb0)
    simp [hb0, h]

/-- The Fourier expansion of `E[f | L]`: the sum of `f̂(α) χ_α` over the `α` supported in `L`. -/
theorem longCodeRetainAverage_eq_fourier (L : Finset (Fin R)) (f : LongCodeRealFunc m R)
    (x : LongCodePoint m R) :
    (longCodeRetainAverage L f x : ℂ) =
      ∑ α ∈ univ.filter (fun α : LongCodePoint m R => longCodeSupport α ⊆ L),
        longCodeFourierCoeffReal f α * longCodeChar α x := by
  classical
  have heval (y : LongCodePoint m R) :
      (f (fun i => if i ∈ L then x i else y i) : ℂ) =
      ∑ α : LongCodePoint m R, longCodeFourierCoeffReal f α *
        longCodeChar α (fun i => if i ∈ L then x i else y i) :=
    (longCodeFourier_inversion (longCodeComplexify f) _).symm
  change ((Probability.avg (fun y : LongCodePoint m R =>
    f (fun i => if i ∈ L then x i else y i))) : ℂ) = _
  simp only [Probability.avg]
  push_cast
  simp_rw [heval]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_filter]
  rw [sum_div]
  apply sum_congr rfl
  intro α hα
  have hc := avg_longCodeChar_retain L α x
  calc
    _ = longCodeFourierCoeffReal f α *
        ((∑ y : LongCodePoint m R,
          longCodeChar α (fun i => if i ∈ L then x i else y i)) /
          (Fintype.card (LongCodePoint m R) : ℂ)) := by ring
    _ = _ := by rw [hc]; split_ifs <;> simp

/-- The Fourier coefficients of `E[f | L]` are those of `f` on characters supported in `L`, and
`0` elsewhere. -/
theorem longCodeFourierCoeffReal_retainAverage (L : Finset (Fin R)) (f : LongCodeRealFunc m R)
    (β : LongCodePoint m R) :
    longCodeFourierCoeffReal (longCodeRetainAverage L f) β =
      if longCodeSupport β ⊆ L then longCodeFourierCoeffReal f β else 0 := by
  classical
  change (Fintype.card (LongCodePoint m R) : ℂ)⁻¹ *
    ∑ x : LongCodePoint m R, (longCodeRetainAverage L f x : ℂ) * conj (longCodeChar β x) = _
  simp_rw [longCodeRetainAverage_eq_fourier, sum_mul, mul_assoc]
  rw [sum_comm, mul_sum]
  have hortho (α : LongCodePoint m R) :
      (Fintype.card (LongCodePoint m R) : ℂ)⁻¹ *
        ∑ x, longCodeFourierCoeffReal f α *
          (longCodeChar α x * conj (longCodeChar β x)) =
        if α = β then longCodeFourierCoeffReal f α else 0 := by
    rw [← mul_sum]
    calc
      _ = longCodeFourierCoeffReal f α *
          ((∑ x, longCodeChar α x * conj (longCodeChar β x)) /
            (Fintype.card (LongCodePoint m R) : ℂ)) := by ring
      _ = _ := by rw [avg_longCodeChar_mul_conj_eq_ite]; split_ifs <;> simp
  simp_rw [hortho]
  simp

/-- The energy of the residual `f - E[f | L]` is the Fourier mass of `f` on characters whose
support is not contained in `L`. -/
theorem avg_sq_sub_retainAverage (L : Finset (Fin R)) (f : LongCodeRealFunc m R) :
    Probability.avg (fun x => (f x - longCodeRetainAverage L f x) ^ 2) =
      ∑ α ∈ univ.filter (fun α : LongCodePoint m R => ¬ longCodeSupport α ⊆ L),
        Complex.normSq (longCodeFourierCoeffReal f α) := by
  classical
  let u : LongCodeRealFunc m R := fun x => f x - longCodeRetainAverage L f x
  have hc (α : LongCodePoint m R) : longCodeFourierCoeffReal u α =
      if longCodeSupport α ⊆ L then 0 else longCodeFourierCoeffReal f α := by
    have hsub : longCodeFourierCoeffReal u α =
        longCodeFourierCoeffReal f α - longCodeFourierCoeffReal (longCodeRetainAverage L f) α := by
      simp [longCodeFourierCoeffReal, longCodeFourierCoeff, longCodeComplexify,
        u, sub_mul, sum_sub_distrib, mul_sub]
    rw [hsub, longCodeFourierCoeffReal_retainAverage]
    split_ifs <;> simp
  have hpar := longCodeParseval (longCodeComplexify u) (longCodeComplexify u)
  have hleft : (Fintype.card (LongCodePoint m R) : ℂ)⁻¹ *
      ∑ x, longCodeComplexify u x * conj (longCodeComplexify u x) =
      (Probability.avg (fun x => (u x) ^ 2) : ℂ) := by
    simp [Probability.avg, longCodeComplexify, div_eq_mul_inv, pow_two, mul_comm]
  rw [hleft] at hpar
  have hright : ∑ α : LongCodePoint m R,
      longCodeFourierCoeffReal u α * conj (longCodeFourierCoeffReal u α) =
      ((∑ α : LongCodePoint m R,
        Complex.normSq (longCodeFourierCoeffReal u α)) : ℝ) := by
    simp [Complex.mul_conj]
  rw [hright] at hpar
  have hreal : Probability.avg (fun x => (u x) ^ 2) =
      ∑ α : LongCodePoint m R, Complex.normSq (longCodeFourierCoeffReal u α) :=
    Complex.ofReal_injective hpar
  rw [hreal, sum_filter]
  apply sum_congr rfl
  intro α hα
  rw [hc]
  split_ifs <;> simp_all

/-- The energy of the residual `f - E[f | L]` is at most the Fourier mass of `f` above degree `d`
plus the sum of the degree-`≤ d` influences of `f` at the coordinates outside `L`. Characters of
degree above `d` are counted once, in the tail, rather than once per coordinate. -/
theorem avg_sq_sub_retainAverage_le (L : Finset (Fin R)) (d : ℕ) (f : LongCodeRealFunc m R) :
    Probability.avg (fun x => (f x - longCodeRetainAverage L f x) ^ 2) ≤
      longCodeHighDegreeFourierMass d f +
        ∑ i ∈ univ.filter (fun i : Fin R => i ∉ L), longCodeLowDegreeInfluence d f i := by
  classical
  rw [avg_sq_sub_retainAverage]
  unfold longCodeHighDegreeFourierMass longCodeLowDegreeInfluence
  simp only [sum_filter]
  have hswap :
      (∑ i : Fin R, if i ∉ L then
        ∑ α : LongCodePoint m R, if α i ≠ 0 ∧ longCodeDegree α ≤ d then
          Complex.normSq (longCodeFourierCoeffReal f α) else 0
        else 0) =
      ∑ α : LongCodePoint m R, ∑ i : Fin R, if i ∉ L then
        (if α i ≠ 0 ∧ longCodeDegree α ≤ d then
          Complex.normSq (longCodeFourierCoeffReal f α) else 0) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    by_cases hiL : i ∈ L <;> simp [hiL]
  rw [hswap, ← sum_add_distrib]
  apply sum_le_sum
  intro α hα
  let c := Complex.normSq (longCodeFourierCoeffReal f α)
  have hc : 0 ≤ c := Complex.normSq_nonneg _
  by_cases hL : longCodeSupport α ⊆ L
  · simp only [hL, not_true_eq_false, ite_false]
    positivity
  · simp only [hL, not_false_eq_true, ite_true]
    by_cases hd : d < longCodeDegree α
    · simp only [hd, ite_true]
      exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => by positivity))
    · have hdeg : longCodeDegree α ≤ d := by omega
      obtain ⟨i, hi, hiL⟩ := Finset.not_subset.mp hL
      have hai : α i ≠ 0 := (mem_filter.mp hi).2
      simp only [hd, ite_false, zero_add]
      have hsum := Finset.single_le_sum
        (f := fun j : Fin R => if j ∉ L then
          (if α j ≠ 0 ∧ longCodeDegree α ≤ d then c else 0) else 0)
        (s := univ) (fun _ _ => by positivity) (mem_univ i)
      rw [ite_eq_left hiL, ite_eq_left ⟨hai, hdeg⟩] at hsum
      exact hsum

/-- If `g` depends only on the coordinates in `L` and the fibre `π⁻¹(j)` avoids `L`, then the
influence at `j` of the restriction of `(f - g + 1)/2` along `π` is a quarter of that of `f`. -/
theorem longCodeInfluence_restrict_retainedResidual {n : ℕ} (f g : LongCodeRealFunc m (2 * n))
    (L : Finset (Fin (2 * n)))
    (hg : ∀ x y, (∀ i ∈ L, x i = y i) → g x = g y)
    (π : TwoToOne (Fin (2 * n)) (Fin n)) (j : Fin n)
    (hj : ∀ i ∈ L, π.1 i ≠ j) :
    longCodeInfluence (restrict (fun z => (f z - g z + 1) / 2) π) j =
      longCodeInfluence (restrict f π) j / 4 := by
  have heq (x : LongCodePoint m n) (s : ZMod m) :
      g (pullback π.1 x) = g (pullback π.1 (x + unitShift j s)) := by
    apply hg
    intro i hi
    simp [pullback, unitShift, hj i hi]
  have h := expected_sq_unitShift_eq (restrict (fun z => (f z - g z + 1) / 2) π) j
  have hf := expected_sq_unitShift_eq (restrict f π) j
  have hpt (x : LongCodePoint m n) (s : ZMod m) :
      (restrict (fun z => (f z - g z + 1) / 2) π x -
        restrict (fun z => (f z - g z + 1) / 2) π (x + unitShift j s)) ^ 2 =
      (restrict f π x - restrict f π (x + unitShift j s)) ^ 2 / 4 := by
    simp only [UniqueGames.RichGames.restrict]
    rw [← heq]
    ring
  simp_rw [hpt] at h
  simp only [← sum_div] at h
  rw [div_right_comm] at h
  rw [hf] at h
  linarith

end UniqueGames.RichGames
