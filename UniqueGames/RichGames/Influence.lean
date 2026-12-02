import UniqueGames.LongCodeMOO.Zeta.Truncation

/-!
# Influences as expected squared differences (TR19-141 Lemma 2.4)

Reference: Braverman–Khot–Minzer, *On Rich 2-to-1 Games*, ECCC TR19-141, Definition 2.3 and
Lemma 2.4.

The paper defines the influence of a coordinate by

`I_i[f] = E_x[(f(x) - E_{s ∈ [m]}[f(x + s e_i)])²]`

and its Lemma 2.4 sandwiches the *expected squared difference* between `I_i[f]` and `4 I_i[f]`:

`(1/4) E_{x,s}[(f(x) - f(x + s e_i))²] ≤ I_i[f] ≤ E_{x,s}[(f(x) - f(x + s e_i))²]`.

Here the `m`-ary Fourier analysis of `UniqueGames.LongCode` is used instead, and it gives the
**exact identity**

`E_{x,s}[(f(x) - f(x + s e_i))²] = 2 · I_i[f]`

(`expected_sq_unitShift_eq`), which implies both halves of Lemma 2.4
(`influence_le_expected_sq_unitShift`, `expected_sq_unitShift_le`).  The reason the paper only
gets a sandwich is that its proof is the probabilistic one (Cauchy–Schwarz on
`u² + v² ≥ (u+v)²/2`); on the Fourier side the two sides are equal, because
`E_s[χ_α(s e_i)] = 1_{α_i = 0}`.

`longCodeInfluence` is the full influence `I_i[f] = ∑_{α_i ≠ 0} |f̂(α)|²`, realized as the
degree-`R` low-degree influence `longCodeLowDegreeInfluence` (every character on `[m]^R` has degree
at most `R`).
-/

namespace UniqueGames.RichGames

open Finset
open scoped BigOperators ComplexConjugate
open Boolean

noncomputable section

/-! ## The full influence -/

/-- The (full) influence of a coordinate, as the degree-`R` low-degree influence: every character
has degree at most `R`, so this is `I_i[f] = ∑_{α_i ≠ 0} |f̂(α)|²`. -/
def longCodeInfluence {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) (i : Fin R) : ℝ :=
  longCodeLowDegreeInfluence (q := q) (R := R) R h i

/-- Every character on `[q]^R` has degree at most `R`. -/
theorem longCodeDegree_le {q R : ℕ} [NeZero q] (α : LongCodePoint q R) :
    longCodeDegree (q := q) α ≤ R := by
  classical
  have := Finset.card_filter_le (Finset.univ : Finset (Fin R)) fun i => α i ≠ 0
  simpa [longCodeDegree, longCodeSupport] using this

/-- The full influence, with the (vacuous) degree constraint removed. -/
theorem longCodeInfluence_eq {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeInfluence h i
      = ∑ α ∈ univ.filter fun α : LongCodePoint q R => α i ≠ 0,
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
  classical
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext α
  simp [longCodeDegree_le α]

theorem longCodeInfluence_nonneg {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) (i : Fin R) :
    0 ≤ longCodeInfluence h i := by
  classical
  rw [longCodeInfluence_eq]
  exact Finset.sum_nonneg fun α _ => Complex.normSq_nonneg _

/-! ## The unit shift `s · e_i` -/

/-- `s · e_i`: the point of `[q]^R` whose `i`-th coordinate is `s` and whose other coordinates
vanish.  The paper writes `s e_i`. -/
def unitShift {q R : ℕ} [NeZero q] (i : Fin R) (s : ZMod q) : LongCodePoint q R :=
  Pi.single i s

@[simp] theorem unitShift_apply {q R : ℕ} [NeZero q] (i : Fin R) (s : ZMod q) (j : Fin R) :
    unitShift (q := q) (R := R) i s j = if j = i then s else 0 :=
  Pi.single_apply _ _ _

@[simp] theorem unitShift_self {q R : ℕ} [NeZero q] (i : Fin R) (s : ZMod q) :
    unitShift (q := q) (R := R) i s i = s := by simp

theorem unitShift_of_ne {q R : ℕ} [NeZero q] {i j : Fin R} (s : ZMod q) (h : j ≠ i) :
    unitShift (q := q) (R := R) i s j = 0 := by simp [h]

@[simp] theorem unitShift_zero {q R : ℕ} [NeZero q] (i : Fin R) :
    unitShift (q := q) (R := R) i 0 = 0 := by
  funext j; simp [unitShift]

/-! ## Characters on a unit shift -/

/-- A character evaluated on a unit shift collapses to a single `ZMod q` character. -/
theorem longCodeChar_unitShift {q R : ℕ} [NeZero q] (α : LongCodePoint q R) (i : Fin R)
    (s : ZMod q) :
    longCodeChar (q := q) (R := R) α (unitShift i s) = ZMod.stdAddChar (N := q) (α i * s) := by
  classical
  have hoff : ∀ j ∈ (univ : Finset (Fin R)), j ≠ i →
      ZMod.stdAddChar (N := q) (α j * unitShift (q := q) (R := R) i s j) = 1 := by
    intro j _ hj
    rw [unitShift_of_ne s hj, mul_zero]
    simp
  rw [longCodeChar, stdLinearAddCharPi_apply,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ i) hoff, unitShift_self]

/-- **The orthogonality that drives Lemma 2.4**: averaging a character over the unit shifts in
coordinate `i` detects whether `α_i = 0`. -/
theorem sum_longCodeChar_unitShift {q R : ℕ} [NeZero q] (α : LongCodePoint q R) (i : Fin R) :
    (∑ s : ZMod q, longCodeChar (q := q) (R := R) α (unitShift i s))
      = if α i = 0 then (q : ℂ) else 0 := by
  classical
  have hrw : ∀ s : ZMod q, longCodeChar (q := q) (R := R) α (unitShift i s)
      = longCodeMulChar (q := q) (α i) s := fun s => by
    rw [longCodeChar_unitShift, longCodeMulChar_apply]
  rw [Finset.sum_congr rfl fun s _ => hrw s]
  by_cases hi : α i = 0
  · have : ∀ s : ZMod q, longCodeMulChar (q := q) (α i) s = 1 := by
      intro s; rw [longCodeMulChar_apply, hi, zero_mul]; simp
    rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_const, Finset.card_univ, ZMod.card]
    simp [hi]
  · have hne : longCodeMulChar (q := q) (α i) ≠ 1 :=
      fun h => hi ((longCodeMulChar_eq_one_iff (q := q) (α i)).1 h)
    rw [AddChar.sum_eq_zero_of_ne_one hne]
    simp [hi]

/-! ## The Fourier coefficients of a translate -/

/-- Translating the argument multiplies the Fourier coefficient by the character. -/
theorem longCodeFourierCoeff_translate {q R : ℕ} [NeZero q] (h : LongCodeComplexFunc q R)
    (w α : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R) (fun x => h (x + w)) α
      = longCodeChar (q := q) (R := R) α w * longCodeFourierCoeff (q := q) (R := R) h α := by
  classical
  have hunit : ∀ v : LongCodePoint q R,
      longCodeChar (q := q) (R := R) α v * conj (longCodeChar (q := q) (R := R) α v) = 1 := by
    intro v
    rw [longCodeChar_apply_sub, sub_self]
    simp [longCodeChar]
  unfold longCodeFourierCoeff
  have hre : (∑ x : LongCodePoint q R,
        h (x + w) * conj (longCodeChar (q := q) (R := R) α x))
      = ∑ y : LongCodePoint q R,
        h y * (conj (longCodeChar (q := q) (R := R) α y)
          * longCodeChar (q := q) (R := R) α w) := by
    refine Fintype.sum_equiv (Equiv.addRight w) _ _ ?_
    intro x
    have hx : (Equiv.addRight w) x = x + w := rfl
    rw [hx]
    congr 1
    have hadd : longCodeChar (q := q) (R := R) α (x + w)
        = longCodeChar (q := q) (R := R) α x * longCodeChar (q := q) (R := R) α w := by
      simpa [longCodeChar] using
        AddChar.map_add_eq_mul (ψ := stdLinearAddCharPi (q := q) (ι := Fin R) α) x w
    rw [hadd, map_mul, mul_assoc, mul_comm (conj (longCodeChar (q := q) (R := R) α w)),
      hunit w, mul_one]
  rw [hre]
  have : (∑ y : LongCodePoint q R,
        h y * (conj (longCodeChar (q := q) (R := R) α y)
          * longCodeChar (q := q) (R := R) α w))
      = longCodeChar (q := q) (R := R) α w
        * ∑ y : LongCodePoint q R, h y * conj (longCodeChar (q := q) (R := R) α y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [this]
  ring

/-! ## The correlation of `h` with its translate -/

/-- `∑_z h(z) · h(z + w) = N · ∑_α |ĥ(α)|² · conj(χ_α(w))`, the Fourier expansion of the
autocorrelation of `h` at the shift `w`. -/
theorem sum_mul_translate_eq {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R)
    (w : LongCodePoint q R) :
    ((∑ z : LongCodePoint q R, h z * h (z + w) : ℝ) : ℂ)
      = (Fintype.card (LongCodePoint q R) : ℂ)
        * ∑ α : LongCodePoint q R,
            (Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) : ℂ)
              * conj (longCodeChar (q := q) (R := R) α w) := by
  classical
  have hcard : (Fintype.card (LongCodePoint q R) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (LongCodePoint q R) ≠ 0)
  set H : LongCodeComplexFunc q R := longCodeComplexify h with hH
  set G : LongCodeComplexFunc q R := fun x => H (x + w) with hG
  have hpars := longCodeParseval (q := q) (R := R) H G
  have hGcoeff : ∀ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) G α
        = longCodeChar (q := q) (R := R) α w
          * longCodeFourierCoeff (q := q) (R := R) H α := fun α =>
    longCodeFourierCoeff_translate H w α
  have hlhs : (∑ x : LongCodePoint q R, H x * conj (G x))
      = ((∑ z : LongCodePoint q R, h z * h (z + w) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hH, hG, longCodeComplexify]
  rw [hlhs] at hpars
  have hrhs : (∑ α : LongCodePoint q R,
        longCodeFourierCoeff (q := q) (R := R) H α
          * conj (longCodeFourierCoeff (q := q) (R := R) G α))
      = ∑ α : LongCodePoint q R,
          (Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) : ℂ)
            * conj (longCodeChar (q := q) (R := R) α w) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hGcoeff α, map_mul]
    have hns : (Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) : ℂ)
        = longCodeFourierCoeff (q := q) (R := R) H α
          * conj (longCodeFourierCoeff (q := q) (R := R) H α) := by
      rw [Complex.mul_conj]
    rw [hns]
    ring
  rw [hrhs] at hpars
  field_simp at hpars
  exact hpars

/-- The squared `L²` norm, on the Fourier side (`w = 0` in `sum_mul_translate_eq`). -/
theorem sum_sq_eq {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) :
    (∑ z : LongCodePoint q R, h z ^ 2)
      = (Fintype.card (LongCodePoint q R) : ℝ)
        * ∑ α : LongCodePoint q R,
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
  classical
  have h0 := sum_mul_translate_eq h 0
  have hchar : ∀ α : LongCodePoint q R, longCodeChar (q := q) (R := R) α 0 = 1 := by
    intro α
    simp [longCodeChar]
  simp only [add_zero, hchar, map_one, mul_one] at h0
  have hlhs : (∑ z : LongCodePoint q R, h z * h z) = ∑ z : LongCodePoint q R, h z ^ 2 :=
    Finset.sum_congr rfl fun z _ => by ring
  rw [hlhs] at h0
  exact_mod_cast h0

/-- Translation preserves the `L²` norm. -/
theorem sum_sq_translate {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R)
    (w : LongCodePoint q R) :
    (∑ z : LongCodePoint q R, h (z + w) ^ 2) = ∑ z : LongCodePoint q R, h z ^ 2 :=
  Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ => rfl

/-! ## Lemma 2.4 -/

/-- **TR19-141 Lemma 2.4, as an exact identity.**

`∑_{z, s} (h(z) - h(z + s e_i))² = 2 q N · I_i[h]`, where `N = q^R` is the size of the domain.
Dividing by `q N` this reads `E_{z, s}[(h(z) - h(z + s e_i))²] = 2 I_i[h]`.

The paper's Lemma 2.4 only claims `I_i[h] ≤ E ≤ 4 I_i[h]`; the Fourier proof gives equality with
the constant `2`, which lies in that range. -/
theorem sum_sq_unitShift_eq {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) (i : Fin R) :
    (∑ z : LongCodePoint q R, ∑ s : ZMod q, (h z - h (z + unitShift i s)) ^ 2)
      = 2 * (q : ℝ) * (Fintype.card (LongCodePoint q R) : ℝ) * longCodeInfluence h i := by
  classical
  set N : ℝ := (Fintype.card (LongCodePoint q R) : ℝ) with hN
  set c : LongCodePoint q R → ℝ :=
    fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) with hc
  -- expand the square
  have hexpand : (∑ z : LongCodePoint q R, ∑ s : ZMod q, (h z - h (z + unitShift i s)) ^ 2)
      = ∑ s : ZMod q, ((∑ z : LongCodePoint q R, h z ^ 2)
          - 2 * (∑ z : LongCodePoint q R, h z * h (z + unitShift i s))
          + ∑ z : LongCodePoint q R, h (z + unitShift i s) ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  -- the two `L²` terms
  have hL2 : ∀ s : ZMod q,
      (∑ z : LongCodePoint q R, h (z + unitShift i s) ^ 2)
        = ∑ z : LongCodePoint q R, h z ^ 2 := fun s => sum_sq_translate h _
  have hsq : (∑ z : LongCodePoint q R, h z ^ 2) = N * ∑ α : LongCodePoint q R, c α := sum_sq_eq h
  -- the correlation terms, summed over `s`
  have hcorrC : ((∑ s : ZMod q, ∑ z : LongCodePoint q R, h z * h (z + unitShift i s) : ℝ) : ℂ)
      = (N : ℂ) * (q : ℂ) * ∑ α ∈ univ.filter fun α : LongCodePoint q R => α i = 0, (c α : ℂ) := by
    rw [Complex.ofReal_sum]
    have hstep : ∀ s : ZMod q,
        ((∑ z : LongCodePoint q R, h z * h (z + unitShift i s) : ℝ) : ℂ)
          = (N : ℂ) * ∑ α : LongCodePoint q R,
              (c α : ℂ) * conj (longCodeChar (q := q) (R := R) α (unitShift i s)) := fun s => by
      rw [sum_mul_translate_eq h (unitShift i s)]
      norm_cast
    calc (∑ s : ZMod q, ((∑ z : LongCodePoint q R, h z * h (z + unitShift i s) : ℝ) : ℂ))
        = ∑ s : ZMod q, (N : ℂ) * ∑ α : LongCodePoint q R,
              (c α : ℂ) * conj (longCodeChar (q := q) (R := R) α (unitShift i s)) := by
          exact Finset.sum_congr rfl fun s _ => hstep s
      _ = (N : ℂ) * ∑ α : LongCodePoint q R, (c α : ℂ)
              * conj (∑ s : ZMod q, longCodeChar (q := q) (R := R) α (unitShift i s)) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_sum, Finset.mul_sum]
      _ = (N : ℂ) * (q : ℂ)
            * ∑ α ∈ univ.filter fun α : LongCodePoint q R => α i = 0, (c α : ℂ) := by
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [sum_longCodeChar_unitShift]
          by_cases hα : α i = 0
          · simp [hα]
            ring
          · simp [hα]
  have hcorr : (∑ s : ZMod q, ∑ z : LongCodePoint q R, h z * h (z + unitShift i s))
      = N * (q : ℝ) * ∑ α ∈ univ.filter fun α : LongCodePoint q R => α i = 0, c α := by
    have := hcorrC
    push_cast at this
    exact_mod_cast this
  -- split the Fourier mass at `i`
  have hsplit : (∑ α : LongCodePoint q R, c α)
      = (∑ α ∈ univ.filter fun α : LongCodePoint q R => α i = 0, c α)
        + ∑ α ∈ univ.filter fun α : LongCodePoint q R => α i ≠ 0, c α := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun α : LongCodePoint q R => α i = 0) c]
  have hinf : longCodeInfluence h i
      = ∑ α ∈ univ.filter fun α : LongCodePoint q R => α i ≠ 0, c α :=
    longCodeInfluence_eq h i
  rw [hexpand]
  have hqcard : (Finset.univ : Finset (ZMod q)).card = q := by
    rw [Finset.card_univ, ZMod.card]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hqcard, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun s (_ : s ∈ (univ : Finset (ZMod q))) => hL2 s, Finset.sum_const,
    hqcard, nsmul_eq_mul, ← Finset.mul_sum, hcorr, hsq, hinf, hsplit]
  ring

/-- **TR19-141 Lemma 2.4**, averaged form: `E_{z,s}[(h(z) - h(z + s e_i))²] = 2 I_i[h]`. -/
theorem expected_sq_unitShift_eq {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) (i : Fin R) :
    (∑ z : LongCodePoint q R, ∑ s : ZMod q, (h z - h (z + unitShift i s)) ^ 2)
        / ((q : ℝ) * (Fintype.card (LongCodePoint q R) : ℝ))
      = 2 * longCodeInfluence h i := by
  have hq : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hN : (0 : ℝ) < (Fintype.card (LongCodePoint q R) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [sum_sq_unitShift_eq h i, eq_comm, eq_div_iff (by positivity)]
  ring

/-- **TR19-141 Lemma 2.4, upper half**: `I_i[h] ≤ E_{z,s}[(h(z) - h(z + s e_i))²]`. -/
theorem influence_le_expected_sq_unitShift {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R)
    (i : Fin R) :
    longCodeInfluence h i
      ≤ (∑ z : LongCodePoint q R, ∑ s : ZMod q, (h z - h (z + unitShift i s)) ^ 2)
          / ((q : ℝ) * (Fintype.card (LongCodePoint q R) : ℝ)) := by
  rw [expected_sq_unitShift_eq h i]
  have := longCodeInfluence_nonneg h i
  linarith

/-- **TR19-141 Lemma 2.4, lower half**: `E_{z,s}[(h(z) - h(z + s e_i))²] ≤ 4 I_i[h]`. -/
theorem expected_sq_unitShift_le {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) (i : Fin R) :
    (∑ z : LongCodePoint q R, ∑ s : ZMod q, (h z - h (z + unitShift i s)) ^ 2)
        / ((q : ℝ) * (Fintype.card (LongCodePoint q R) : ℝ))
      ≤ 4 * longCodeInfluence h i := by
  rw [expected_sq_unitShift_eq h i]
  have := longCodeInfluence_nonneg h i
  linarith

end

end UniqueGames.RichGames
