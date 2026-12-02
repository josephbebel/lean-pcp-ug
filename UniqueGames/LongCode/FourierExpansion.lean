import UniqueGames.LongCode.Fourier

/-!
# Fourier expansion on the `q`-ary long-code cube

Fourier coefficients, Fourier inversion (`longCodeFourier_inversion`) and Parseval's identity
(`longCodeParseval`) for complex functions on `(ZMod q)^R`, derived from the character
orthogonality of `UniqueGames.LongCode.Fourier`.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The Fourier coefficient `ĥ(α) = avg_x h(x) conj (χ_α(x))`. -/
def longCodeFourierCoeff
    {q R : ℕ} [NeZero q]
    (h : LongCodeComplexFunc q R) (α : LongCodePoint q R) : ℂ :=
  ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
    ∑ x : LongCodePoint q R, h x * conj (longCodeChar (q := q) (R := R) α x)

theorem longCodeChar_apply_sub
    {q R : ℕ} [NeZero q]
    (α x z : LongCodePoint q R) :
    longCodeChar (q := q) (R := R) α x *
        conj (longCodeChar (q := q) (R := R) α z)
      =
    longCodeChar (q := q) (R := R) α (x - z) := by
  unfold longCodeChar
  rw [show conj ((stdLinearAddCharPi (q := q) (ι := Fin R) α) z)
        = ((stdLinearAddCharPi (q := q) (ι := Fin R) α) z)⁻¹ by
        rw [(AddChar.inv_apply_eq_conj (ψ := stdLinearAddCharPi (q := q) (ι := Fin R) α) z).symm]]
  rw [← div_eq_mul_inv]
  symm
  exact AddChar.map_sub_eq_div (ψ := stdLinearAddCharPi (q := q) (ι := Fin R) α) x z

theorem longCodeChar_eq_stdLinearAddCharPi_swap
    {q R : ℕ} [NeZero q]
    (α x : LongCodePoint q R) :
    longCodeChar (q := q) (R := R) α x
      =
    stdLinearAddCharPi (q := q) (ι := Fin R) x α := by
  simp [longCodeChar, stdLinearAddCharPi, mul_comm]

theorem sum_longCodeChar_conj_mul_eq_ite
    {q R : ℕ} [NeZero q]
    (x z : LongCodePoint q R) :
    ∑ α : LongCodePoint q R,
      longCodeChar (q := q) (R := R) α x *
        conj (longCodeChar (q := q) (R := R) α z)
      =
    if x = z then Fintype.card (LongCodePoint q R) else 0 := by
  rw [show (∑ α : LongCodePoint q R,
      longCodeChar (q := q) (R := R) α x *
        conj (longCodeChar (q := q) (R := R) α z))
      =
    ∑ α : LongCodePoint q R,
      stdLinearAddCharPi (q := q) (ι := Fin R) (x - z) α by
        refine Finset.sum_congr rfl ?_
        intro α hα
        rw [longCodeChar_apply_sub, longCodeChar_eq_stdLinearAddCharPi_swap]]
  rw [sum_stdLinearAddCharPi_eq_ite (q := q) (ι := Fin R) (r := x - z)]
  by_cases hxz : x = z
  · simp [hxz]
  · have hsub : x - z ≠ 0 := by
      intro h0
      exact hxz (sub_eq_zero.mp h0)
    simp [hxz, hsub]

/-- Fourier inversion: `h = ∑_α ĥ(α) χ_α`. -/
theorem longCodeFourier_inversion
    {q R : ℕ} [NeZero q]
    (h : LongCodeComplexFunc q R) (x : LongCodePoint q R) :
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) h α *
        longCodeChar (q := q) (R := R) α x
      =
    h x := by
  have hcard_ne_nat : Fintype.card (LongCodePoint q R) ≠ 0 := by
    exact Fintype.card_ne_zero
  have hcard_ne : (Fintype.card (LongCodePoint q R) : ℂ) ≠ 0 := by
    exact_mod_cast hcard_ne_nat
  unfold longCodeFourierCoeff
  calc
    ∑ α : LongCodePoint q R,
        (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          ∑ z : LongCodePoint q R,
            h z * conj (longCodeChar (q := q) (R := R) α z)) *
          longCodeChar (q := q) (R := R) α x
      =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      ∑ α : LongCodePoint q R,
        ∑ z : LongCodePoint q R,
          h z *
            (conj (longCodeChar (q := q) (R := R) α z) *
              longCodeChar (q := q) (R := R) α x) := by
          have hstepα :
              ∀ α : LongCodePoint q R,
                (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                  ∑ z : LongCodePoint q R,
                    h z * conj (longCodeChar (q := q) (R := R) α z)) *
                  longCodeChar (q := q) (R := R) α x
                =
                ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                  ∑ z : LongCodePoint q R,
                    h z *
                      (conj (longCodeChar (q := q) (R := R) α z) *
                        longCodeChar (q := q) (R := R) α x) := by
                intro α
                rw [mul_assoc, Finset.sum_mul]
                refine congrArg (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * ·) ?_
                refine Finset.sum_congr rfl ?_
                intro z hz
                ring
          have hstep :
              ∑ α : LongCodePoint q R,
                  (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                    ∑ z : LongCodePoint q R,
                      h z * conj (longCodeChar (q := q) (R := R) α z)) *
                    longCodeChar (q := q) (R := R) α x
                =
              ∑ α : LongCodePoint q R,
                ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                  ∑ z : LongCodePoint q R,
                    h z *
                      (conj (longCodeChar (q := q) (R := R) α z) *
                        longCodeChar (q := q) (R := R) α x) := by
                refine Finset.sum_congr rfl ?_
                intro α hα
                exact hstepα α
          rw [hstep, ← Finset.mul_sum]
    _ =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      ∑ z : LongCodePoint q R,
        ∑ α : LongCodePoint q R,
          h z *
            (conj (longCodeChar (q := q) (R := R) α z) *
              longCodeChar (q := q) (R := R) α x) := by
          rw [Finset.sum_comm]
    _ =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      ∑ z : LongCodePoint q R,
        h z *
          ∑ α : LongCodePoint q R,
            longCodeChar (q := q) (R := R) α x *
              conj (longCodeChar (q := q) (R := R) α z) := by
          refine congrArg (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * ·) ?_
          refine Finset.sum_congr rfl ?_
          intro z hz
          rw [← Finset.mul_sum]
          refine congrArg (h z * ·) ?_
          refine Finset.sum_congr rfl ?_
          intro α hα
          ring
    _ =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      ∑ z : LongCodePoint q R, h z * (if x = z then Fintype.card (LongCodePoint q R) else 0) := by
          refine congrArg (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * ·) ?_
          refine Finset.sum_congr rfl ?_
          intro z hz
          rw [sum_longCodeChar_conj_mul_eq_ite (q := q) (R := R) x z]
    _ =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      (h x * Fintype.card (LongCodePoint q R)) := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro z hz hzx
            rw [ite_eq_right (by simpa [eq_comm] using hzx)]
            simp
          · simp
    _ = h x := by
          field_simp [hcard_ne]

/-- Parseval's identity: `avg_x h(x) conj (g(x)) = ∑_α ĥ(α) conj (ĝ(α))`. -/
theorem longCodeParseval
    {q R : ℕ} [NeZero q]
    (h g : LongCodeComplexFunc q R) :
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R, h x * conj (g x)
      =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) h α *
        conj (longCodeFourierCoeff (q := q) (R := R) g α) := by
  have hconjCoeff :
      ∀ α : LongCodePoint q R,
        conj (longCodeFourierCoeff (q := q) (R := R) g α)
          =
        ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          ∑ x : LongCodePoint q R,
            longCodeChar (q := q) (R := R) α x * conj (g x) := by
    intro α
    simp [longCodeFourierCoeff, mul_comm]
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      ∑ x : LongCodePoint q R, h x * conj (g x)
      =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      ∑ x : LongCodePoint q R,
        (∑ α : LongCodePoint q R,
          longCodeFourierCoeff (q := q) (R := R) h α *
            longCodeChar (q := q) (R := R) α x) * conj (g x) := by
          refine congrArg (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * ·) ?_
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [longCodeFourier_inversion (q := q) (R := R) h x]
    _ =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      ∑ x : LongCodePoint q R,
        ∑ α : LongCodePoint q R,
          longCodeFourierCoeff (q := q) (R := R) h α *
            (longCodeChar (q := q) (R := R) α x * conj (g x)) := by
          refine congrArg (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * ·) ?_
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro α hα
          ring
    _ =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      ∑ α : LongCodePoint q R,
        ∑ x : LongCodePoint q R,
          longCodeFourierCoeff (q := q) (R := R) h α *
            (longCodeChar (q := q) (R := R) α x * conj (g x)) := by
          rw [Finset.sum_comm]
    _ =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) h α *
        conj (longCodeFourierCoeff (q := q) (R := R) g α) := by
          have hstep :
              ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                ∑ α : LongCodePoint q R,
                  ∑ x : LongCodePoint q R,
                    longCodeFourierCoeff (q := q) (R := R) h α *
                      (longCodeChar (q := q) (R := R) α x * conj (g x))
                =
              ∑ α : LongCodePoint q R,
                ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                  ∑ x : LongCodePoint q R,
                    longCodeFourierCoeff (q := q) (R := R) h α *
                      (longCodeChar (q := q) (R := R) α x * conj (g x)) := by
                rw [← Finset.mul_sum]
          rw [hstep]
          refine Finset.sum_congr rfl ?_
          intro α hα
          have hαstep :
              ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                ∑ x : LongCodePoint q R,
                  longCodeFourierCoeff (q := q) (R := R) h α *
                    (longCodeChar (q := q) (R := R) α x * conj (g x))
              =
              longCodeFourierCoeff (q := q) (R := R) h α *
                conj (longCodeFourierCoeff (q := q) (R := R) g α) := by
                rw [hconjCoeff α]
                rw [← Finset.mul_sum]
                ring
          exact hαstep

end

end
end UniqueGames
