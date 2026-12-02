import UniqueGames.LongCode.Fourier

/-!
# UniqueGames.ConstantRegime.LongCode.LinearFormStability

Exact noise stability for folded linear forms on the `q`-ary long-code cube.

This file formalizes the long-code linear-form stability theorem C1.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open AddChar

noncomputable section

/-- Scalar additive character attached to a long-code linear form. -/
def longCodeLinearFormChar
    {q R r : ℕ} [NeZero q]
    (coord : Fin r → Fin R) (coeff : Fin r → LongCodeValue q) (t : LongCodeValue q) :
    LongCodeComplexFunc q R :=
  fun x => ZMod.stdAddChar (N := q) (t * longCodeLinearForm (q := q) coord coeff x)

/-- Fourier frequency associated to the scalar character `x ↦ ψ(t * L(x))`. -/
def longCodeLinearFormFreq
    {q R r : ℕ} [NeZero q]
    (coord : Fin r → Fin R) (coeff : Fin r → LongCodeValue q) (t : LongCodeValue q) :
    LongCodePoint q R :=
  fun i => ∑ s : Fin r, if coord s = i then t * coeff s else 0

@[simp] theorem longCodeLinearFormFreq_apply_coord
    {q R r : ℕ} [NeZero q]
    {coord : Fin r → Fin R} (hcoord : Function.Injective coord)
    (coeff : Fin r → LongCodeValue q) (t : LongCodeValue q) (s : Fin r) :
    longCodeLinearFormFreq (q := q) coord coeff t (coord s) = t * coeff s := by
  unfold longCodeLinearFormFreq
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    have hsne : coord s' ≠ coord s := by
      intro hEq
      exact hs' (hcoord hEq)
    simp [hsne]
  · simp

@[simp] theorem longCodeLinearFormFreq_apply_of_not_mem_range
    {q R r : ℕ} [NeZero q]
    (coord : Fin r → Fin R) (coeff : Fin r → LongCodeValue q) (t : LongCodeValue q)
    {i : Fin R} (hi : i ∉ Finset.univ.image coord) :
    longCodeLinearFormFreq (q := q) coord coeff t i = 0 := by
  unfold longCodeLinearFormFreq
  refine Finset.sum_eq_zero ?_
  intro s hs
  have hne : coord s ≠ i := by
    intro hEq
    exact hi (Finset.mem_image.mpr ⟨s, hs, hEq⟩)
  simp [hne]

theorem longCodeChar_linearFormFreq_eq
    {q R r : ℕ} [NeZero q]
    (coord : Fin r → Fin R) (coeff : Fin r → LongCodeValue q)
    (t : LongCodeValue q) (x : LongCodePoint q R) :
    longCodeChar (q := q) (R := R) (longCodeLinearFormFreq (q := q) coord coeff t) x
      =
    ZMod.stdAddChar (N := q) (t * longCodeLinearForm (q := q) coord coeff x) := by
  rw [longCodeChar_eq_stdAddChar_sum]
  congr 1
  calc
    ∑ i : Fin R, longCodeLinearFormFreq (q := q) coord coeff t i * x i
      =
    ∑ i : Fin R, ∑ s : Fin r, (if coord s = i then t * coeff s else 0) * x i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        unfold longCodeLinearFormFreq
        rw [Finset.sum_mul]
  _ = ∑ s : Fin r, ∑ i : Fin R, (if coord s = i then t * coeff s else 0) * x i := by
        rw [Finset.sum_comm]
  _ = ∑ s : Fin r, t * coeff s * x (coord s) := by
        refine Finset.sum_congr rfl ?_
        intro s hs
        rw [Finset.sum_eq_single (coord s)]
        · simp
        · intro i _ his
          have hsi : coord s ≠ i := fun h => his h.symm
          simp [hsi]
        · simp
  _ = ∑ s : Fin r, t * (coeff s * x (coord s)) := by
        refine Finset.sum_congr rfl ?_
        intro s hs
        ring
  _ = t * ∑ s : Fin r, coeff s * x (coord s) := by
        rw [← Finset.mul_sum]
  _ = t * longCodeLinearForm (q := q) coord coeff x := by
        rfl

@[simp] theorem longCodeLinearFormChar_eq_longCodeChar
    {q R r : ℕ} [NeZero q]
    (coord : Fin r → Fin R) (coeff : Fin r → LongCodeValue q)
    (t : LongCodeValue q) :
    longCodeLinearFormChar (q := q) coord coeff t
      =
    longCodeChar (q := q) (R := R) (longCodeLinearFormFreq (q := q) coord coeff t) := by
  funext x
  symm
  exact longCodeChar_linearFormFreq_eq (q := q) coord coeff t x

/-- Under injective coordinates and nonzero coefficients, the associated character frequency has
support exactly the chosen coordinates whenever `t ≠ 0`. -/
theorem longCodeSupport_linearFormFreq_eq_image
    {q R r : ℕ} [NeZero q] [Fact q.Prime]
    {coord : Fin r → Fin R} (hcoord : Function.Injective coord)
    {coeff : Fin r → LongCodeValue q}
    (hcoeff : ∀ s : Fin r, coeff s ≠ 0)
    {t : LongCodeValue q} (ht : t ≠ 0) :
    longCodeSupport (q := q) (R := R) (longCodeLinearFormFreq (q := q) coord coeff t)
      =
    Finset.univ.image coord := by
  ext i
  simp [longCodeSupport]
  constructor
  · intro hi
    by_contra hi'
    have hiNot : i ∉ Finset.univ.image coord := by
      simpa using hi'
    rw [longCodeLinearFormFreq_apply_of_not_mem_range (q := q) coord coeff t hiNot] at hi
    exact hi rfl
  · intro hi
    rcases hi with ⟨s, hs⟩
    rw [← hs, longCodeLinearFormFreq_apply_coord (q := q) hcoord coeff t s]
    exact mul_ne_zero ht (hcoeff s)

theorem longCodeDegree_linearFormFreq
    {q R r : ℕ} [NeZero q] [Fact q.Prime]
    {coord : Fin r → Fin R} (hcoord : Function.Injective coord)
    {coeff : Fin r → LongCodeValue q}
    (hcoeff : ∀ s : Fin r, coeff s ≠ 0)
    {t : LongCodeValue q} (ht : t ≠ 0) :
    longCodeDegree (q := q) (R := R) (longCodeLinearFormFreq (q := q) coord coeff t) = r := by
  rw [longCodeDegree, longCodeSupport_linearFormFreq_eq_image (q := q) hcoord hcoeff ht]
  simpa using Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin r))) hcoord

theorem longCodeNoiseC_linearFormChar_eq
    {q R r : ℕ} [NeZero q] [Fact q.Prime]
    (ρ : ℝ)
    {coord : Fin r → Fin R} (hcoord : Function.Injective coord)
    {coeff : Fin r → LongCodeValue q}
    (hcoeff : ∀ s : Fin r, coeff s ≠ 0)
    {t : LongCodeValue q} (ht : t ≠ 0)
    (x : LongCodePoint q R) :
    longCodeNoiseC (q := q) (R := R) ρ (longCodeLinearFormChar (q := q) coord coeff t) x
      =
    ((ρ : ℂ) ^ r) * longCodeLinearFormChar (q := q) coord coeff t x := by
  rw [longCodeLinearFormChar_eq_longCodeChar (q := q) coord coeff t]
  rw [longCodeNoiseC_char_eq (q := q) (R := R) ρ
    (longCodeLinearFormFreq (q := q) coord coeff t) x]
  rw [longCodeDegree_linearFormFreq (q := q) hcoord hcoeff ht]

theorem longCodeLinearFormChar_zero
    {q R r : ℕ} [NeZero q]
    (coord : Fin r → Fin R) (coeff : Fin r → LongCodeValue q) :
    longCodeLinearFormChar (q := q) coord coeff 0 = 1 := by
  funext x
  simp [longCodeLinearFormChar]

theorem longCodeLinearFormChar_mul_neg
    {q R r : ℕ} [NeZero q]
    (coord : Fin r → Fin R) (coeff : Fin r → LongCodeValue q)
    (t : LongCodeValue q) (x : LongCodePoint q R) :
    longCodeLinearFormChar (q := q) coord coeff t x *
        longCodeLinearFormChar (q := q) coord coeff (-t) x
      =
    1 := by
  unfold longCodeLinearFormChar
  rw [← AddChar.map_add_eq_mul]
  simp

theorem longCodeEqIndicator_eq_charAverage
    {q : ℕ} [NeZero q] (a b : LongCodeValue q) :
    ((if a = b then 1 else 0 : ℂ))
      =
    ((q : ℂ)⁻¹) *
      ∑ t : LongCodeValue q, ZMod.stdAddChar (N := q) (t * a) * ZMod.stdAddChar (N := q) (-t * b) := by
  have hq_ne_nat : q ≠ 0 := NeZero.ne q
  have hq_ne : (q : ℂ) ≠ 0 := by
    exact_mod_cast hq_ne_nat
  have hsum :
      ∑ t : LongCodeValue q, ZMod.stdAddChar (N := q) ((a - b) * t)
        =
      if a - b = 0 then q else 0 := by
    simpa [mul_comm] using sum_stdAddChar_mul_eq_ite (q := q) (a - b)
  calc
    ((if a = b then 1 else 0 : ℂ))
      =
    ((q : ℂ)⁻¹) *
      ∑ t : LongCodeValue q, ZMod.stdAddChar (N := q) ((a - b) * t) := by
        by_cases hab : a = b
        · simp [hab, hq_ne]
        · have hz : a - b ≠ 0 := sub_ne_zero.mpr hab
          simp [hab, hz, hsum]
    _ =
    ((q : ℂ)⁻¹) *
      ∑ t : LongCodeValue q, ZMod.stdAddChar (N := q) (t * a) * ZMod.stdAddChar (N := q) (-t * b) := by
        congr 2
        ext t
        rw [show (a - b) * t = t * a + (-t * b) by ring]
        rw [AddChar.map_add_eq_mul]

end

end UniqueGames.ConstantRegime
