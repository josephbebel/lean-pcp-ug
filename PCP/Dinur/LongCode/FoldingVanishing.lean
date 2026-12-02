import PCP.Dinur.LongCode.Tester

/-!
# Folding-vanishing lemmas for the Long-Code Test (Dinur, Appendix B)

Appendix B of Dinur, *The PCP theorem by gap amplification*, observes that, because the
queried word `A` is *folded*, its Fourier coefficients `Â_α` vanish whenever

* **(i)** `|α|` is even, or
* **(ii)** there is some `i ∈ α` with `ψ(i) = 1` (i.e. `i` does *not* satisfy `ψ`;
  in the Lean Bool convention `ψ i = false`, since `signOf true = −1` and `true` means
  "satisfies").

The argument partitions the cube `{±1}^n` into pairs `(f, f')`
on which the summand `A(f)·χ_α(f)` cancels:

* for (i), `f' = −f` (here `negInput`): `χ_α(−f) = (−1)^{|α|} χ_α(f) = χ_α(f)` when
  `|α|` even, but `A(−f) = −A(f)` by folding-over-true, so the pair sums to `0`;
* for (ii), `f' = f + e_i` (here `flipAt i`): `χ_α(f+e_i) = −χ_α(f)` since `i ∈ α`,
  but `A(f+e_i) = A(f)` because folding-over-`ψ` makes `A` insensitive to coordinate
  `i` when `ψ(i) = false`, so the pair sums to `0`.

These generalize the `|α| = 0` mean-vanishing `sum_signOf_eq_zero_of_foldedTrue`.

The Fourier coefficient is taken at index type `I := Fin s → Bool` (the points `[n]`
of the long code), with cube points `f : LongCodeInput s = (Fin s → Bool) → Bool`.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators
open Boolean.CubeFourier

/-- The analyst's `±1`-valued word: `signA A f = signOf (A f)`, a real function on the
cube `LongCodeInput s = (Fin s → Bool) → Bool`. -/
noncomputable def signA {s : ℕ} (A : LongCodeWord s) : LongCodeInput s → ℝ :=
  fun f => signOf (A f)

@[simp] theorem signA_apply {s : ℕ} (A : LongCodeWord s) (f : LongCodeInput s) :
    signA A f = signOf (A f) := rfl

/-- The Appendix-B Fourier coefficient `Â_α = 𝔼_f[A(f)·χ_α(f)]`, taken with
coordinate index `I = Fin s → Bool` on the cube `LongCodeInput s`. -/
noncomputable def Acoeff {s : ℕ} (A : LongCodeWord s) (α : Finset (Fin s → Bool)) : ℝ :=
  fourierCoeff (signA A) α

/-! ### Involution helpers: the action of `−f` and `f + e_i` on `χ_α` -/

theorem signOf_not (b : Bool) : signOf (! b) = - signOf b := by
  cases b <;> simp [signOf]

/-- `χ_α(−f) = (−1)^{|α|} χ_α(f)` (case (i)). -/
theorem chi_negInput {s : ℕ} (α : Finset (Fin s → Bool)) (f : LongCodeInput s) :
    chiB α (negInput f) = (-1) ^ α.card * chiB α f := by
  classical
  rw [chiB_apply, chiB_apply]
  rw [show (∏ i ∈ α, signOf (negInput f i)) = ∏ i ∈ α, ((-1) * signOf (f i)) from
    Finset.prod_congr rfl (fun i _ => by rw [negInput]; rw [signOf_not]; ring)]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- `χ_α(f + e_i) = −χ_α(f)` when `i ∈ α` (case (ii)).  Flipping
the value at the single coordinate `i ∈ α` flips exactly one `±1` factor. -/
theorem chi_flipAt_mem {s : ℕ} {α : Finset (Fin s → Bool)} {i : Fin s → Bool}
    (hi : i ∈ α) (f : LongCodeInput s) :
    chiB α (flipAt i f) = - chiB α f := by
  classical
  rw [chiB_apply, chiB_apply]
  -- split the product over α at the element i
  rw [← Finset.prod_erase_mul α _ hi, ← Finset.prod_erase_mul α _ hi]
  rw [flipAt_self, signOf_not]
  rw [show (∏ x ∈ α.erase i, signOf (flipAt i f x)) = ∏ x ∈ α.erase i, signOf (f x) from
    Finset.prod_congr rfl (fun x hx => by
      rw [flipAt_other f (Finset.ne_of_mem_erase hx)])]
  ring

/-! ### A generic involution-cancellation lemma for Fourier coefficients

Both vanishing cases reduce to: a value-level involution `T` on the cube under which
the summand `signA A f · χ_α(f)` flips sign.  We extract that once. -/

/-- If `T` is an involution on `LongCodeInput s` under which the summand
`signA A f · χ_α(f)` is negated, then the Fourier coefficient `Â_α` is `0`. -/
theorem Acoeff_eq_zero_of_summand_neg {s : ℕ} (A : LongCodeWord s)
    (α : Finset (Fin s → Bool)) (T : LongCodeInput s → LongCodeInput s)
    (hT : Function.Involutive T)
    (hflip : ∀ f, signA A (T f) * chiB α (T f) = - (signA A f * chiB α f)) :
    Acoeff A α = 0 := by
  classical
  unfold Acoeff fourierCoeff expect
  have hsum : (∑ f : LongCodeInput s, signA A f * chiB α f) = 0 := by
    have hreindex : (∑ f : LongCodeInput s, signA A (T f) * chiB α (T f))
        = ∑ f : LongCodeInput s, signA A f * chiB α f := by
      apply Finset.sum_bijective T hT.bijective
      · intro f; simp
      · intro f _; rfl
    have hneg : (∑ f : LongCodeInput s, signA A (T f) * chiB α (T f))
        = - ∑ f : LongCodeInput s, signA A f * chiB α f := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun f _ => hflip f)
    rw [hreindex] at hneg
    linarith [hneg]
  rw [hsum]; simp

/-! ### Case (i): even degree vanishes -/

/-- **Folding-vanishing, case (i)**: if `A` is folded over
true and `|α|` is even, then `Â_α = 0`.  Pair each `f` with `−f`: `χ_α` is unchanged
(even) but `A` flips sign. -/
theorem Acoeff_eq_zero_of_foldedTrue_even {s : ℕ} {A : LongCodeWord s}
    (hA : FoldedTrue A) {α : Finset (Fin s → Bool)} (hα : Even α.card) :
    Acoeff A α = 0 := by
  apply Acoeff_eq_zero_of_summand_neg A α negInput negInput_involutive
  intro f
  have hsign : signA A (negInput f) = - signA A f := by
    simp only [signA_apply, hA f, signOf_not]
  have hchi : chiB α (negInput f) = chiB α f := by
    rw [chi_negInput, hα.neg_one_pow, one_mul]
  rw [hsign, hchi]; ring

/-! ### Case (ii): a `ψ`-incompatible coordinate vanishes

Bool convention: `ψ(i) = 1 ⇔ "false"/does-not-satisfy`, which in the
Lean encoding (`ψ i = true ⇔ satisfies`) is `ψ i = false`.  When `ψ i = false`, the
pointwise AND `f ∧ ψ` is insensitive to coordinate `i` (it is `false` there regardless
of `f i`), so folding-over-`ψ` gives `A (flipAt i f) = A f`. -/

/-- If `ψ i = false`, flipping `f` at coordinate `i` does not change `f ∧ ψ`. -/
theorem andPsi_flipAt_eq {s : ℕ} {ψ : LongCodeInput s} {i : Fin s → Bool}
    (hψi : ψ i = false) (f : LongCodeInput s) :
    andPsi ψ (flipAt i f) = andPsi ψ f := by
  funext x
  by_cases hx : x = i
  · subst hx; simp [andPsi, hψi]
  · simp [andPsi, flipAt_other f hx]

/-- If `A` is folded over `ψ` and `ψ i = false`, then `A` is insensitive to coordinate
`i`: `A (flipAt i f) = A f`. -/
theorem A_flipAt_eq_of_foldedPsi {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s}
    (hA : FoldedPsi ψ A) {i : Fin s → Bool} (hψi : ψ i = false) (f : LongCodeInput s) :
    A (flipAt i f) = A f := by
  rw [hA (flipAt i f), andPsi_flipAt_eq hψi, ← hA f]

/-- **Folding-vanishing, case (ii)**: if `A` is folded over
`ψ` and there is `i ∈ α` with `ψ i = false` (`= ψ(i)=1`, does not satisfy), then
`Â_α = 0`.  Pair each `f` with `f + e_i = flipAt i f`: `χ_α` flips sign (`i ∈ α`) but
`A` is unchanged. -/
theorem Acoeff_eq_zero_of_foldedPsi_incompat {s : ℕ} {ψ : LongCodeInput s}
    {A : LongCodeWord s} (hA : FoldedPsi ψ A) {α : Finset (Fin s → Bool)}
    {i : Fin s → Bool} (hi : i ∈ α) (hψi : ψ i = false) :
    Acoeff A α = 0 := by
  apply Acoeff_eq_zero_of_summand_neg A α (flipAt i) (flipAt_involutive i)
  intro f
  have hsign : signA A (flipAt i f) = signA A f := by
    simp only [signA_apply, A_flipAt_eq_of_foldedPsi hA hψi f]
  have hchi : chiB α (flipAt i f) = - chiB α f := chi_flipAt_mem hi f
  rw [hsign, hchi]; ring

/-- **Combined folding-vanishing**: under folding, every
even-degree or `ψ`-incompatible Fourier coefficient vanishes. -/
theorem Acoeff_eq_zero_of_folded {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s}
    (hF : Folded ψ A) {α : Finset (Fin s → Bool)}
    (h : Even α.card ∨ ∃ i ∈ α, ψ i = false) :
    Acoeff A α = 0 := by
  rcases h with hev | ⟨i, hi, hψi⟩
  · exact Acoeff_eq_zero_of_foldedTrue_even hF.1 hev
  · exact Acoeff_eq_zero_of_foldedPsi_incompat hF.2 hi hψi

/-- The empty coefficient `Â_∅ = 0` (mean vanishing), a special case of (i). -/
theorem Acoeff_empty_eq_zero {s : ℕ} {A : LongCodeWord s} (hA : FoldedTrue A) :
    Acoeff A ∅ = 0 :=
  Acoeff_eq_zero_of_foldedTrue_even hA (by simp)

end LongCode
end
end PCP.Dinur
