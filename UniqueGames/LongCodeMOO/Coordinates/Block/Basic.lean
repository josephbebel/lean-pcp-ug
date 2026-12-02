import UniqueGames.LongCodeMOO.Coordinates.LowDegreeProjection

/-!
# Splitting the low-degree part along one coordinate

Fourier bookkeeping for the Lindeberg proof of the invariance principle of Mossel, O'Donnell
and Oleszkiewicz (MOO) on `[q]^R`:

* the degree-`≤ d` part of `h` is the sum of the part whose characters do not involve
  coordinate `i` and the part whose characters do (`longCodeLowDegreeCoordFreePartC_add_block`);
* the squared `L²` norm of the latter is the low-degree influence of `i`
  (`longCodeLowDegreeCoordBlockC_l2_eq_real`).
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The degree-`≤ d` part of `h` along coordinate `i`: `∑ ĥ(α) χ_α` over the characters `α` of
degree at most `d` with `α i ≠ 0`. -/
def longCodeLowDegreeCoordBlockC
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeComplexFunc q R) : LongCodeComplexFunc q R :=
  fun x =>
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d))
      (fun α =>
      longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x
      )

/-- The degree-`≤ d` part of `h` free of coordinate `i`: `∑ ĥ(α) χ_α` over the characters `α`
of degree at most `d` with `α i = 0`. -/
def longCodeLowDegreeCoordFreePartC
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeComplexFunc q R) : LongCodeComplexFunc q R :=
  fun x =>
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => α i = 0 ∧ longCodeDegree (q := q) α ≤ d))
      (fun α =>
      longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x
      )

/-- The degree-`≤ d` part of `h` is the sum of its parts free of and along coordinate `i`. -/
theorem longCodeLowDegreeCoordFreePartC_add_block
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeComplexFunc q R) (x : LongCodePoint q R) :
    longCodeLowDegreeCoordFreePartC (q := q) (R := R) d i h x +
      longCodeLowDegreeCoordBlockC (q := q) (R := R) d i h x
      =
    longCodeLowDegreePartC (q := q) (R := R) d h x := by
  unfold longCodeLowDegreeCoordFreePartC longCodeLowDegreeCoordBlockC longCodeLowDegreePartC
  simpa [Finset.filter_filter, and_left_comm, and_assoc, and_comm, ne_eq] using
    (Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))
      (p := fun α : LongCodePoint q R => α i = 0)
      (f := fun α => longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x))

/-- The Fourier coefficients of the part along coordinate `i` are those of `h` on the characters
with `β i ≠ 0` and degree at most `d`, and `0` elsewhere. -/
theorem longCodeFourierCoeff_lowDegreeCoordBlockC
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeComplexFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R)
      (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i h) β
      =
    if β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d then
      longCodeFourierCoeff (q := q) (R := R) h β
    else 0 := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d
  unfold longCodeFourierCoeff longCodeLowDegreeCoordBlockC
  have hswap :
      Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
                (fun α =>
                  longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
              conj (longCodeChar (q := q) β x))
        =
      Finset.sum s
        (fun α =>
          longCodeFourierCoeff (q := q) (R := R) h α *
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x))) := by
    calc
      Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
                (fun α =>
                  longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
              conj (longCodeChar (q := q) β x))
          =
        Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
              (fun α =>
                (longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
                  conj (longCodeChar (q := q) β x))) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            rw [Finset.sum_mul]
      _ =
        Finset.sum s
          (fun α =>
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                (longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
                  conj (longCodeChar (q := q) β x))) := by
            rw [Finset.sum_comm]
      _ = _ := by
            refine Finset.sum_congr rfl ?_
            intro α hα
            simp_rw [mul_assoc]
            rw [Finset.mul_sum]
  rw [hswap]
  have hscale :
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum s
            (fun α =>
              longCodeFourierCoeff (q := q) (R := R) h α *
                Finset.sum Finset.univ
                  (fun x : LongCodePoint q R =>
                    longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))
        =
      Finset.sum s
        (fun α =>
          longCodeFourierCoeff (q := q) (R := R) h α *
            (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
              Finset.sum Finset.univ
                (fun x : LongCodePoint q R =>
                  longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α hα
    ring
  rw [hscale]
  have havg (α : LongCodePoint q R) :
      (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum Finset.univ
            (fun x : LongCodePoint q R =>
              longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))
        =
      if α = β then 1 else 0 := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (avg_longCodeChar_mul_conj_eq_ite (q := q) (R := R) α β)
  simp_rw [havg]
  by_cases hβ : β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d
  · rw [Finset.sum_eq_single β]
    · simp [hβ, longCodeFourierCoeff]
    · intro α hα hαβ
      have : α ≠ β := hαβ
      simp [this]
    · have : β ∈ s := by
        simp [s, hβ]
      simp [s, this]
  · have hnot :
        β ∉ s := by
          simp [s, hβ]
    rw [Finset.sum_eq_zero]
    · simp [hβ]
    · intro α hα
      have : α ≠ β := by
        intro hEq
        subst hEq
        exact hnot hα
      simp [this]

/-- For real `h`, the squared `L²` norm of the degree-`≤ d` part along coordinate `i` is the
low-degree influence `Inf_i^{≤ d}(h)`. -/
theorem longCodeLowDegreeCoordBlockC_l2_eq_real
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x *
            conj
              (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x)
      =
    longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  unfold longCodeLowDegreeInfluence longCodeFourierCoeffReal
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x *
            conj
              (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x)
      =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R)
          (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α *
        conj
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α) := by
          exact longCodeParseval (q := q) (R := R)
            (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h))
            (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h))
    _ =
      ((∑ α : LongCodePoint q R,
        Complex.normSq
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α)) : ℂ) := by
          refine Finset.sum_congr rfl ?_
          intro α hα
          rw [Complex.mul_conj]
    _ =
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d))
        (fun α =>
          Complex.normSq (longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α)) := by
          have hsum :
              ∑ α : LongCodePoint q R,
                Complex.normSq
                  (longCodeFourierCoeff (q := q) (R := R)
                    (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α)
                =
              Finset.sum
                (Finset.univ.filter
                  (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d))
                (fun α => Complex.normSq (longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α)) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl ?_
                  intro α hα
                  by_cases hdeg : α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d
                  · simp [longCodeFourierCoeff_lowDegreeCoordBlockC, hdeg, Complex.normSq]
                  · simp [longCodeFourierCoeff_lowDegreeCoordBlockC, hdeg]
          exact_mod_cast hsum
    _ =
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d))
        (fun α =>
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          rfl

end

end
end UniqueGames
