import UniqueGames.LongCode.Influence

/-!
# Permutation covariance of long-code Fourier data

Permutation covariance for long-code Fourier coefficients and low-degree influences.

Permuting the coordinates of a function permutes its Fourier frequencies, preserves their degree,
and transports low-degree influences along the permutation
(`longCodeFourierCoeffReal_permute`, `longCodeLowDegreeInfluence_permute`).
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The real function `x ↦ h (π · x)`, where `π · x` is the point `j ↦ x (π⁻¹ j)` given by
`longCodePermutePoint`. -/
def longCodePermuteRealFunc
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R)) (h : LongCodeRealFunc q R) :
    LongCodeRealFunc q R :=
  fun x => h (longCodePermutePoint (q := q) (R := R) π x)

theorem longCodePermuteRealFunc_nonneg
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (h : LongCodeRealFunc q R)
    (hh0 : ∀ x : LongCodePoint q R, 0 ≤ h x) :
    ∀ x : LongCodePoint q R,
      0 ≤ longCodePermuteRealFunc (q := q) (R := R) π h x := by
  intro x
  exact hh0 _

theorem longCodePermuteRealFunc_le_one
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (h : LongCodeRealFunc q R)
    (hh1 : ∀ x : LongCodePoint q R, h x ≤ 1) :
    ∀ x : LongCodePoint q R,
      longCodePermuteRealFunc (q := q) (R := R) π h x ≤ 1 := by
  intro x
  exact hh1 _

theorem longCodePermuteRealFunc_mem_unitInterval
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (h : LongCodeRealFunc q R)
    (hh0 : ∀ x : LongCodePoint q R, 0 ≤ h x)
    (hh1 : ∀ x : LongCodePoint q R, h x ≤ 1) :
    ∀ x : LongCodePoint q R,
      longCodePermuteRealFunc (q := q) (R := R) π h x ∈ Set.Icc (0 : ℝ) 1 := by
  intro x
  exact ⟨longCodePermuteRealFunc_nonneg (q := q) (R := R) π h hh0 x,
    longCodePermuteRealFunc_le_one (q := q) (R := R) π h hh1 x⟩

/-- The frequency `α ∘ π`, i.e. `i ↦ α (π i)`; it is how a coordinate permutation acts on
Fourier frequencies. -/
def longCodePermuteFreq
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R)) (α : LongCodePoint q R) :
    LongCodePoint q R :=
  fun i => α (π i)

theorem longCodePermuteFreq_bijective
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R)) :
    Function.Bijective (longCodePermuteFreq (q := q) (R := R) π) := by
  constructor
  · intro α β hEq
    funext i
    have := congrArg (fun f => f (π.symm i)) hEq
    simpa [longCodePermuteFreq] using this
  · intro α
    refine ⟨longCodePermuteFreq (q := q) (R := R) π.symm α, ?_⟩
    funext i
    simp [longCodePermuteFreq]

theorem longCodeChar_perm
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (α x : LongCodePoint q R) :
    longCodeChar (q := q) (R := R) α (longCodePermutePoint (q := q) (R := R) π x)
      =
    longCodeChar (q := q) (R := R) (longCodePermuteFreq (q := q) π α) x := by
  rw [longCodeChar_eq_stdAddChar_sum, longCodeChar_eq_stdAddChar_sum]
  congr 1
  calc
    ∑ i : Fin R, α i * longCodePermutePoint (q := q) (R := R) π x i
      =
    ∑ i : Fin R, α i * x (π.symm i) := by
        simp [longCodePermutePoint]
    _ = ∑ j : Fin R, α (π j) * x j := by
        rw [Fintype.sum_equiv π.symm
          (fun i : Fin R => α i * x (π.symm i))
          (fun j : Fin R => α (π j) * x j)]
        intro j
        simp
    _ =
    ∑ j : Fin R, longCodePermuteFreq (q := q) π α j * x j := by
        simp [longCodePermuteFreq]

@[simp] theorem longCodePermuteFreq_apply
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (α : LongCodePoint q R) (i : Fin R) :
    longCodePermuteFreq (q := q) π α i = α (π i) := by
  rfl

theorem longCodeDegree_permuteFreq
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (α : LongCodePoint q R) :
    longCodeDegree (q := q) (R := R) (longCodePermuteFreq (q := q) π α)
      =
    longCodeDegree (q := q) (R := R) α := by
  unfold longCodeDegree longCodeSupport longCodePermuteFreq
  classical
  refine Finset.card_bij (fun i hi => π i) ?_ ?_ ?_
  · intro i hi
    simp at hi ⊢
    simpa using hi
  · intro i₁ hi₁ i₂ hi₂ hEq
    simpa using congrArg π.symm hEq
  · intro i hi
    refine ⟨π.symm i, ?_, by simp⟩
    simp at hi ⊢
    simpa using hi

/-- The Fourier coefficient of the permuted function `x ↦ h (π · x)` at `α` is the coefficient of
`h` at `α ∘ π⁻¹`. -/
theorem longCodeFourierCoeffReal_permute
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (h : LongCodeRealFunc q R) (α : LongCodePoint q R) :
    longCodeFourierCoeffReal (q := q) (R := R) (longCodePermuteRealFunc (q := q) (R := R) π h) α
      =
    longCodeFourierCoeffReal (q := q) (R := R) h (longCodePermuteFreq (q := q) π.symm α) := by
  unfold longCodeFourierCoeffReal longCodeFourierCoeff longCodeComplexify longCodePermuteRealFunc
  apply congrArg (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * ·)
  exact Fintype.sum_bijective
    (longCodePointPermEquiv (q := q) (R := R) π)
    (longCodePointPermEquiv (q := q) (R := R) π).bijective
    (fun x =>
      (h (longCodePermutePoint (q := q) (R := R) π x) : ℂ) *
        conj (longCodeChar (q := q) (R := R) α x))
    (fun x =>
      (h x : ℂ) *
        conj (longCodeChar (q := q) (R := R) (longCodePermuteFreq (q := q) π.symm α) x))
    (fun x => by
      change
        (h (longCodePermutePoint (q := q) (R := R) π x) : ℂ) *
            conj (longCodeChar (q := q) (R := R) α x)
          =
        (h (longCodePermutePoint (q := q) (R := R) π x) : ℂ) *
            conj
              (longCodeChar (q := q) (R := R) (longCodePermuteFreq (q := q) π.symm α)
                (longCodePermutePoint (q := q) (R := R) π x))
      rw [show
          longCodeChar (q := q) (R := R)
              (longCodePermuteFreq (q := q) π.symm α)
              (longCodePermutePoint (q := q) (R := R) π x)
            =
          longCodeChar (q := q) (R := R) α x by
          calc
            longCodeChar (q := q) (R := R)
                (longCodePermuteFreq (q := q) π.symm α)
                (longCodePermutePoint (q := q) (R := R) π x)
              =
            longCodeChar (q := q) (R := R) α
                (longCodePermutePoint (q := q) (R := R) π.symm
                  (longCodePermutePoint (q := q) (R := R) π x)) := by
                  simpa using
                    (longCodeChar_perm (q := q) (R := R) π.symm α
                      (longCodePermutePoint (q := q) (R := R) π x)).symm
            _ = longCodeChar (q := q) (R := R) α x := by
                  congr
                  funext i
                  simp [longCodePermutePoint]])

/-- The degree-`≤ L` influence of coordinate `i` on `x ↦ h (π · x)` equals the degree-`≤ L`
influence of coordinate `π i` on `h`. -/
theorem longCodeLowDegreeInfluence_permute
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (L : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodePermuteRealFunc (q := q) (R := R) π h) i
      =
    longCodeLowDegreeInfluence (q := q) (R := R) L h (π i) := by
  unfold longCodeLowDegreeInfluence
  classical
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L)
  let t : Finset (LongCodePoint q R) :=
    Finset.univ.filter (fun α : LongCodePoint q R => α (π i) ≠ 0 ∧ longCodeDegree (q := q) α ≤ L)
  show Finset.sum s
      (fun α =>
        Complex.normSq
          (longCodeFourierCoeffReal (q := q) (R := R)
            (longCodePermuteRealFunc (q := q) (R := R) π h) α))
    =
    Finset.sum t
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
  refine Finset.sum_bijective
    (longCodePermuteFreq (q := q) (R := R) π.symm)
    (longCodePermuteFreq_bijective (q := q) (R := R) π.symm)
    ?_ ?_
  · intro α
    constructor
    · intro hα
      simp [s, t, longCodePermuteFreq, longCodeDegree_permuteFreq] at hα ⊢
      constructor
      · simpa using hα.1
      · simpa using hα.2
    · intro hα
      simp [s, t, longCodePermuteFreq, longCodeDegree_permuteFreq] at hα ⊢
      constructor
      · simpa using hα.1
      · simpa using hα.2
  · intro α hα
    simp [longCodeFourierCoeffReal_permute]

end

end
end UniqueGames
