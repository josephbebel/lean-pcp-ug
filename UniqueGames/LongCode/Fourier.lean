import UniqueGames.LongCode.LinearForms
import Boolean.FiniteGroup.ZModPiOrthogonality
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Characters and noise eigenvalues on the `q`-ary long-code cube

Basic Fourier facts for the `q`-ary long-code cube `(ZMod q)^R`:

* the additive characters `χ_α(x) = ω^{∑ α_i x_i}` (`longCodeChar`),
* their orthogonality (`avg_longCodeChar_mul_conj_eq_ite`),
* the eigenvalue formula `T_ρ χ_α = ρ^{|α|} χ_α` for the product noise operator, where `|α|` is
  the number of nonzero coordinates of `α` (`longCodeNoiseC_char_eq`).
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators
open scoped ComplexConjugate
open AddChar

noncomputable section

/-- A complex-valued function on the long-code cube `(ZMod q)^R`. -/
abbrev LongCodeComplexFunc (q R : ℕ) [NeZero q] :=
  LongCodePoint q R → ℂ

/-- The product `ρ`-noise operator `T_ρ` acting on complex-valued functions. -/
def longCodeNoiseC
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeComplexFunc q R) : LongCodeComplexFunc q R :=
  fun x => ∑ y : LongCodePoint q R, (longCodeKernel (q := q) (R := R) ρ x y : ℂ) * h y

/-- The additive character `χ_α(x) = ∏_i ω^{α_i x_i}` of `(ZMod q)^R`, with `ω = e^{2πi/q}`. -/
def longCodeChar
    {q R : ℕ} [NeZero q] (α : LongCodePoint q R) : LongCodeComplexFunc q R :=
  stdLinearAddCharPi (q := q) (ι := Fin R) α

/-- The support `{i | α i ≠ 0}` of a character index `α`. -/
def longCodeSupport
    {q R : ℕ} [NeZero q] (α : LongCodePoint q R) : Finset (Fin R) :=
  Finset.univ.filter fun i => α i ≠ 0

/-- The degree `|α|` of a character index: the size of its support. -/
def longCodeDegree
    {q R : ℕ} [NeZero q] (α : LongCodePoint q R) : ℕ :=
  (longCodeSupport (q := q) α).card

/-- The additive character `a ↦ ω^{r a}` of `ZMod q`. -/
def longCodeMulChar
    {q : ℕ} [NeZero q] (r : ZMod q) : AddChar (ZMod q) ℂ where
  toFun a := ZMod.stdAddChar (N := q) (r * a)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp [mul_add, AddChar.map_add_eq_mul]

@[simp] theorem longCodeMulChar_apply
    {q : ℕ} [NeZero q] (r a : ZMod q) :
    longCodeMulChar (q := q) r a = ZMod.stdAddChar (N := q) (r * a) := by
  rfl

theorem stdAddChar_sum_eq_prod
    {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (f : ι → ZMod q) :
    ZMod.stdAddChar (N := q) (∑ i, f i) = ∏ i, ZMod.stdAddChar (N := q) (f i) := by
  classical
  refine Finset.induction_on (s := (Finset.univ : Finset ι)) ?_ ?_
  · simp
  · intro i s hi hs
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, hs]

theorem longCodeMulChar_eq_one_iff
    {q : ℕ} [NeZero q] (r : ZMod q) :
    longCodeMulChar (q := q) r = 1 ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    have hone : ZMod.stdAddChar (N := q) r = 1 := by
      simpa using congrArg (fun f => f 1) h
    have hzero :=
      (AddChar.IsPrimitive.zmod_char_eq_one_iff (n := q)
        (hψ := ZMod.isPrimitive_stdAddChar q) (a := r)).1 hone
    exact hr hzero
  · intro hr
    ext a
    simp [longCodeMulChar, hr]

theorem sum_longCodeMulChar_eq_ite
    {q : ℕ} [NeZero q] (r : ZMod q) :
    ∑ a : ZMod q, longCodeMulChar (q := q) r a = if r = 0 then q else 0 := by
  by_cases hr : r = 0
  · simp [hr, longCodeMulChar]
  · rw [ite_eq_right hr]
    have hsum : ∑ a : ZMod q, longCodeMulChar (q := q) r a = (0 : ℂ) :=
      AddChar.sum_eq_zero_of_ne_one (by
        intro h
        exact hr ((longCodeMulChar_eq_one_iff (q := q) r).1 h))
    exact hsum.trans (by norm_num)

theorem sum_stdAddChar_mul_eq_ite
    {q : ℕ} [NeZero q] (r : ZMod q) :
    ∑ a : ZMod q, ZMod.stdAddChar (N := q) (r * a) = if r = 0 then q else 0 := by
  simpa [longCodeMulChar] using sum_longCodeMulChar_eq_ite (q := q) r

theorem sum_longCodeCoordKernel_mul_char
    {q : ℕ} [NeZero q] (ρ : ℝ) (x r : ZMod q) :
    ∑ a : ZMod q,
      (longCodeCoordKernel (q := q) ρ x a : ℂ) * ZMod.stdAddChar (N := q) (r * a)
      =
    if r = 0 then 1 else (ρ : ℂ) * ZMod.stdAddChar (N := q) (r * x) := by
  by_cases hr : r = 0
  · subst hr
    have hsum : ∑ a : ZMod q, (longCodeCoordKernel (q := q) ρ x a : ℂ) = 1 := by
      exact_mod_cast sum_longCodeCoordKernel_eq_one (q := q) ρ x
    simpa using hsum
  · have hsplit :
      Finset.sum Finset.univ
        (fun a : ZMod q =>
          (longCodeCoordKernel (q := q) ρ x a : ℂ) * ZMod.stdAddChar (N := q) (r * a))
        =
      ((longCodeCoordKernel (q := q) ρ x x : ℂ) * ZMod.stdAddChar (N := q) (r * x)) +
        Finset.sum (Finset.univ.erase x)
          (fun a : ZMod q =>
            (longCodeCoordKernel (q := q) ρ x a : ℂ) * ZMod.stdAddChar (N := q) (r * a)) := by
            simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, add_sub_cancel]
    rw [hsplit]
    have hrest :
        Finset.sum (Finset.univ.erase x)
          (fun a : ZMod q =>
            (longCodeCoordKernel (q := q) ρ x a : ℂ) * ZMod.stdAddChar (N := q) (r * a))
          =
        (((1 - ρ) / q : ℝ) : ℂ) *
          Finset.sum (Finset.univ.erase x) (fun a : ZMod q => ZMod.stdAddChar (N := q) (r * a)) := by
            calc
              Finset.sum (Finset.univ.erase x)
                  (fun a : ZMod q =>
                    (longCodeCoordKernel (q := q) ρ x a : ℂ) * ZMod.stdAddChar (N := q) (r * a))
                =
              Finset.sum (Finset.univ.erase x)
                (fun a : ZMod q =>
                  ((((1 - ρ) / q : ℝ) : ℂ)) * ZMod.stdAddChar (N := q) (r * a)) := by
                    refine Finset.sum_congr rfl ?_
                    intro a ha
                    have hax : a ≠ x := (Finset.mem_erase.mp ha).1
                    simp [longCodeCoordKernel, hax]
              _ = (((1 - ρ) / q : ℝ) : ℂ) *
                  Finset.sum (Finset.univ.erase x) (fun a : ZMod q => ZMod.stdAddChar (N := q) (r * a)) := by
                    rw [Finset.mul_sum]
    rw [hrest]
    have hsumErase :
        Finset.sum (Finset.univ.erase x) (fun a : ZMod q => ZMod.stdAddChar (N := q) (r * a))
          =
        (∑ a : ZMod q, ZMod.stdAddChar (N := q) (r * a)) - ZMod.stdAddChar (N := q) (r * x) := by
          simp [sub_eq_add_neg, add_comm]
    rw [hsumErase, sum_stdAddChar_mul_eq_ite (q := q) r, ite_eq_right hr]
    simp [longCodeCoordKernel]
    ring_nf
    simp [hr]

theorem sum_longCodeKernel_mul_char_eq_prod
    {q R : ℕ} [NeZero q] (ρ : ℝ) (x α : LongCodePoint q R) :
    ∑ y : LongCodePoint q R,
      (longCodeKernel (q := q) (R := R) ρ x y : ℂ) * longCodeChar (q := q) α y
      =
    ∏ i : Fin R,
      ∑ a : LongCodeValue q,
        (longCodeCoordKernel (q := q) ρ (x i) a : ℂ) *
          ZMod.stdAddChar (N := q) (α i * a) := by
  calc
    ∑ y : LongCodePoint q R,
        (longCodeKernel (q := q) (R := R) ρ x y : ℂ) * longCodeChar (q := q) α y
      =
    ∑ y : LongCodePoint q R,
        ∏ i : Fin R,
          ((longCodeCoordKernel (q := q) ρ (x i) (y i) : ℂ) *
            ZMod.stdAddChar (N := q) (α i * y i)) := by
          refine Finset.sum_congr rfl ?_
          intro y hy
          simp [longCodeKernel, longCodeChar, stdLinearAddCharPi, Finset.prod_mul_distrib]
    _ =
      ∏ i : Fin R,
        ∑ a : LongCodeValue q,
          (longCodeCoordKernel (q := q) ρ (x i) a : ℂ) *
            ZMod.stdAddChar (N := q) (α i * a) := by
          simpa using
            (Finset.prod_univ_sum
              (t := fun _ : Fin R => (Finset.univ : Finset (LongCodeValue q)))
              (f := fun i a =>
                (longCodeCoordKernel (q := q) ρ (x i) a : ℂ) *
                  ZMod.stdAddChar (N := q) (α i * a))).symm

theorem longCodeChar_mul_conj_eq_subChar
    {q R : ℕ} [NeZero q] (α β x : LongCodePoint q R) :
    longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)
      =
    longCodeChar (q := q) (α - β) x := by
  have hswap :
      ∀ r z : LongCodePoint q R,
        longCodeChar (q := q) r z =
          stdLinearAddCharPi (q := q) (ι := Fin R) z r := by
    intro r z
    simp [longCodeChar, stdLinearAddCharPi, mul_comm]
  rw [hswap α x, hswap β x, hswap (α - β) x]
  rw [show conj ((stdLinearAddCharPi (q := q) (ι := Fin R) x) β)
        = ((stdLinearAddCharPi (q := q) (ι := Fin R) x) β)⁻¹ by
        rw [← inv_apply_eq_conj]]
  rw [← div_eq_mul_inv]
  simpa using
    (AddChar.map_sub_eq_div (ψ := stdLinearAddCharPi (q := q) (ι := Fin R) x) α β).symm

/-- Orthogonality of characters: `avg_x χ_α(x) conj (χ_β(x)) = [α = β]`. -/
theorem avg_longCodeChar_mul_conj_eq_ite
    {q R : ℕ} [NeZero q] (α β : LongCodePoint q R) :
    ((∑ x : LongCodePoint q R,
        longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)) : ℂ) /
      (Fintype.card (LongCodePoint q R) : ℂ)
      =
    if α = β then 1 else 0 := by
  rw [show (∑ x : LongCodePoint q R,
      longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x))
      =
    ∑ x : LongCodePoint q R, longCodeChar (q := q) (α - β) x by
      refine Finset.sum_congr rfl ?_
      intro x hx
      exact longCodeChar_mul_conj_eq_subChar (q := q) α β x]
  unfold longCodeChar
  rw [sum_stdLinearAddCharPi_eq_ite (q := q) (ι := Fin R) (r := α - β)]
  by_cases h : α = β
  · simp [h]
  · have hsub : α - β ≠ 0 := by
      intro h0
      exact h (sub_eq_zero.mp h0)
    simp [h, hsub]

theorem longCodeChar_eq_stdAddChar_sum
    {q R : ℕ} [NeZero q] (α x : LongCodePoint q R) :
    longCodeChar (q := q) α x
      =
    ZMod.stdAddChar (N := q) (∑ i : Fin R, α i * x i) := by
  unfold longCodeChar
  simp [stdLinearAddCharPi, stdAddChar_sum_eq_prod]

/-- Characters are eigenfunctions of the noise operator: `T_ρ χ_α = ρ^{|α|} χ_α`. -/
theorem longCodeNoiseC_char_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (α x : LongCodePoint q R) :
    longCodeNoiseC (q := q) (R := R) ρ (longCodeChar (q := q) α) x
      =
    ((ρ : ℂ) ^ longCodeDegree (q := q) α) * longCodeChar (q := q) α x := by
  unfold longCodeNoiseC
  rw [sum_longCodeKernel_mul_char_eq_prod (q := q) (R := R) ρ x α]
  let S : Finset (Fin R) := longCodeSupport (q := q) α
  have hcoord :
      ∀ i : Fin R,
        Finset.sum Finset.univ
          (fun a : LongCodeValue q =>
            (longCodeCoordKernel (q := q) ρ (x i) a : ℂ) * ZMod.stdAddChar (N := q) (α i * a))
          =
        if i ∈ S then (ρ : ℂ) * ZMod.stdAddChar (N := q) (α i * x i) else 1 := by
    intro i
    by_cases hi : α i = 0
    · have : i ∉ S := by simp [S, longCodeSupport, hi]
      simpa [S, longCodeSupport, hi, this] using
        (sum_longCodeCoordKernel_mul_char (q := q) ρ (x i) (α i))
    · have : i ∈ S := by simp [S, longCodeSupport, hi]
      simpa [S, longCodeSupport, hi, this] using
        (sum_longCodeCoordKernel_mul_char (q := q) ρ (x i) (α i))
  calc
    Finset.prod Finset.univ
      (fun i : Fin R =>
        Finset.sum Finset.univ
          (fun a : LongCodeValue q =>
            (longCodeCoordKernel (q := q) ρ (x i) a : ℂ) * ZMod.stdAddChar (N := q) (α i * a)))
      =
    Finset.prod Finset.univ
      (fun i : Fin R => if i ∈ S then (ρ : ℂ) * ZMod.stdAddChar (N := q) (α i * x i) else 1) := by
          refine Finset.prod_congr rfl ?_
          intro i hi
          rw [hcoord i]
    _ = Finset.prod S (fun i : Fin R => (ρ : ℂ) * ZMod.stdAddChar (N := q) (α i * x i)) := by
          simp
    _ = (Finset.prod S (fun _ : Fin R => (ρ : ℂ))) *
          Finset.prod S (fun i : Fin R => ZMod.stdAddChar (N := q) (α i * x i)) := by
          rw [Finset.prod_mul_distrib]
    _ = ((ρ : ℂ) ^ S.card) * Finset.prod S (fun i : Fin R => ZMod.stdAddChar (N := q) (α i * x i)) := by
          simp
    _ = ((ρ : ℂ) ^ longCodeDegree (q := q) α) * longCodeChar (q := q) α x := by
          congr 1
          unfold longCodeChar
          calc
            Finset.prod S (fun i : Fin R => ZMod.stdAddChar (N := q) (α i * x i))
              = Finset.prod Finset.univ
                  (fun i : Fin R => if i ∈ S then ZMod.stdAddChar (N := q) (α i * x i) else 1) := by
                  simp
            _ = Finset.prod Finset.univ (fun i : Fin R => ZMod.stdAddChar (N := q) (α i * x i)) := by
                  refine Finset.prod_congr rfl ?_
                  intro i hi
                  by_cases hiS : i ∈ S
                  · simp [hiS]
                  · have hz : α i = 0 := by
                      simp [S, longCodeSupport] at hiS
                      exact hiS
                    simp [hiS, hz]
            _ = longCodeChar (q := q) α x := by
                  simp [longCodeChar, stdLinearAddCharPi]

end

end
end UniqueGames
