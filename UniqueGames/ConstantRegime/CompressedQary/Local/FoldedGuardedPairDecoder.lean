import UniqueGames.ConstantRegime.CompressedQary.Local.CrossDecoder

/-!
# Folded guarded local pair-list decoder

The non-folded Fourier overlap/mass bounds are the wrong target (a non-folded long-code table can
carry an output-shift bias that defeats the `1/q` baseline).  The proven Fourier statements are
*folded* statements.  This file packages the proven folded `UsefulLocalCrossPairDecoder` into a
**guarded** `SmallLocalPairListDecoder A (LongCodeFunc q R) Edge` whose `decode`/`localValue` are the
real folded ones on `LongCodeFolded` tables and harmless (`∅` / `0`) off them.

Soundness then holds for *all* tables — folded: the proven folded soundness; non-folded: the local
value is `0 ≤ τ + (1−τ)·𝟙[…]`.  This keeps the existing downstream `SmallLocalPairListDecoder`
interface while avoiding any false non-folded claim.  On the actual auxiliary verifier tables (which
are always folded) the guarded decoder agrees with the true folded decoder.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators Classical

noncomputable section

namespace UsefulLocalCrossPairDecoder

variable {q R : ℕ} [NeZero q]
variable {A : Type*} [Fintype A] [DecidableEq A]
variable {ιA : A ≃ Fin R} {ρ : ℝ}

/--
**Guarded all-table decoder.** Package the proven folded `UsefulLocalCrossPairDecoder` into a
`SmallLocalPairListDecoder` over `LongCodeFunc q R`: real on folded tables, harmless off them. -/
def toGuardedSmallLocalPairListDecoder
    (D : UsefulLocalCrossPairDecoder q R A ιA ρ)
    {Edge : Type*} (theta : Edge → Equiv.Perm A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    SmallLocalPairListDecoder A (LongCodeFunc q R) Edge where
  M := Nat.ceil (Real.sqrt ((R : ℝ) * D.L * (1 - 1 / q)) / D.κ) + 1
  M_pos := Nat.succ_pos _
  tau := D.τ
  tau_nonneg := D.τ_nonneg
  tau_lt_one := D.τ_lt_one
  decode := fun t => if LongCodeFolded t then D.decode t else ∅
  decode_card := by
    intro t
    by_cases ht : LongCodeFolded t
    · rw [ite_eq_left ht]
      have hc := D.decode_card t ht
      have hnat :
          (D.decode t).card ≤ Nat.ceil (Real.sqrt ((R : ℝ) * D.L * (1 - 1 / q)) / D.κ) := by
        exact_mod_cast le_trans hc (Nat.le_ceil _)
      omega
    · rw [ite_eq_right ht]; simp
  theta := theta
  localValue := fun e t0 t1 =>
    if LongCodeFolded t0 ∧ LongCodeFolded t1 then
      localQuotientCrossAcceptance (q := q) ιA (theta e) ρ t0 t1
    else 0
  localValue_nonneg := by
    intro e t0 t1
    by_cases h : LongCodeFolded t0 ∧ LongCodeFolded t1
    · rw [ite_eq_left h]
      exact localQuotientCrossAcceptance_nonneg (q := q) ιA (theta e) ρ t0 t1 ⟨hρ0, hρ1⟩
    · rw [ite_eq_right h]
  localValue_le_one := by
    intro e t0 t1
    by_cases h : LongCodeFolded t0 ∧ LongCodeFolded t1
    · rw [ite_eq_left h]
      exact localQuotientCrossAcceptance_le_one (q := q) ιA (theta e) ρ t0 t1 ⟨hρ0, hρ1⟩
    · rw [ite_eq_right h]; norm_num
  sound := by
    intro e t0 t1
    by_cases h : LongCodeFolded t0 ∧ LongCodeFolded t1
    · rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2]
      exact D.sound (theta e) t0 t1 hρ0 hρ1 h.1 h.2
    · rw [ite_eq_right h]
      split_ifs <;> nlinarith [D.τ_nonneg, D.τ_lt_one]

/-- On a folded table the guarded decoder agrees with the underlying folded decoder. -/
@[simp]
theorem toGuarded_decode_of_folded
    (D : UsefulLocalCrossPairDecoder q R A ιA ρ)
    {Edge : Type*} (theta : Edge → Equiv.Perm A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {t : LongCodeFunc q R} (ht : LongCodeFolded t) :
    (D.toGuardedSmallLocalPairListDecoder theta hρ0 hρ1).decode t = D.decode t := by
  show (if LongCodeFolded t then D.decode t else ∅) = D.decode t
  rw [ite_eq_left ht]

/-- On folded tables the guarded local value is the true folded cross-acceptance. -/
@[simp]
theorem toGuarded_localValue_of_folded
    (D : UsefulLocalCrossPairDecoder q R A ιA ρ)
    {Edge : Type*} (theta : Edge → Equiv.Perm A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {e : Edge} {t0 t1 : LongCodeFunc q R}
    (ht0 : LongCodeFolded t0) (ht1 : LongCodeFolded t1) :
    (D.toGuardedSmallLocalPairListDecoder theta hρ0 hρ1).localValue e t0 t1
      = localQuotientCrossAcceptance (q := q) ιA (theta e) ρ t0 t1 := by
  show (if LongCodeFolded t0 ∧ LongCodeFolded t1 then
      localQuotientCrossAcceptance (q := q) ιA (theta e) ρ t0 t1 else 0)
    = localQuotientCrossAcceptance (q := q) ιA (theta e) ρ t0 t1
  rw [ite_eq_left ⟨ht0, ht1⟩]

/-- The guarded decoder's transport is the given edge transport. -/
@[simp]
theorem toGuarded_theta
    (D : UsefulLocalCrossPairDecoder q R A ιA ρ)
    {Edge : Type*} (theta : Edge → Equiv.Perm A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (D.toGuardedSmallLocalPairListDecoder theta hρ0 hρ1).theta = theta := rfl

/-- The guarded decoder's threshold is the underlying folded decoder's `τ`. -/
@[simp]
theorem toGuarded_tau
    (D : UsefulLocalCrossPairDecoder q R A ιA ρ)
    {Edge : Type*} (theta : Edge → Equiv.Perm A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (D.toGuardedSmallLocalPairListDecoder theta hρ0 hρ1).tau = D.τ := rfl

end UsefulLocalCrossPairDecoder

end

end UniqueGames.ConstantRegime
