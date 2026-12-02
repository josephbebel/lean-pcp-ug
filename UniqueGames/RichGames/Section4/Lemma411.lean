import UniqueGames.RichGames.Influence
import Probability.Average.IndicatorHolder

/-!
# §4.4: the influences of `f` and of its truncation `g = f^{≤d} · 1_E` (Lemma 4.11)

Reference: M. Braverman, S. Khot and D. Minzer, *On Rich 2-to-1 Games*, ECCC TR19-141,
Lemma 4.11.

The paper's Lemma 4.11 reads

`I_i[g] ≤ C(m) · I_i^{≤d}[f] + C(d,m) · n^{-3/8}`,   `g = f^{≤d} · 1_E`,

and its boundary term is proved by `(4, 4/3)`-Hölder together with the `m`-ary hypercontractive
Theorem 2.1, which is what makes the constant depend on `d` (it is `(7m)^d`).

The dependence on `d` can be avoided.  Writing `f = u + v` with `u = f^{≤d}` and `v = f^{>d}`,
the elementary bound `u² ≤ 2f² + 2v²` gives

`E[(f^{≤d})² · 1_{∂E}] ≤ 2 μ(∂E) + 2 ‖f^{>d}‖₂²`

with absolute constants, without hypercontractivity.  This is `avg_sq_shiftBoundary_le` below,
and `influence_truncate_le_of_decomp` is the resulting form of Lemma 4.11. The file also proves
the paper's `(4, 4/3)`-Hölder step, `avg_sq_set_pow_four_le`.

Nothing in this file is specific to the roughly-balanced set: `E` is an arbitrary subset and the
decomposition `f = u + v` is arbitrary, so the statements apply to `E` = the
`K`-roughly-balanced points and `u = f^{≤d}`.  The one input from §2.1 is the exact form of
Lemma 2.4 (`expected_sq_unitShift_eq`), which lets the truncation be analysed pointwise.
-/

namespace UniqueGames.RichGames

open Finset
open scoped BigOperators

noncomputable section

variable {m : ℕ} [NeZero m]

/-! ## Averages: monotonicity and the measure of a set -/

theorem avg_le_avg {α : Type*} [Fintype α] {a b : α → ℝ} (h : ∀ x, a x ≤ b x) :
    Probability.avg a ≤ Probability.avg b := by
  classical
  have h1 : (∑ x : α, a x) ≤ ∑ x : α, b x := Finset.sum_le_sum fun x _ => h x
  have hnn : (0 : ℝ) ≤ ((Fintype.card α : ℝ))⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_right h1 hnn
  show (∑ x : α, a x) / (Fintype.card α : ℝ) ≤ (∑ x : α, b x) / (Fintype.card α : ℝ)
  simpa [div_eq_mul_inv] using this

theorem avg_indicator {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Probability.avg (fun x => if x ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  show (∑ x : α, if x ∈ S then (1 : ℝ) else 0) / (Fintype.card α : ℝ)
      = (S.card : ℝ) / (Fintype.card α : ℝ)
  congr 1
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ## The shift boundary of a set -/

/-- The `i`-th **shift boundary** of `E ⊆ [m]^R`: the points `z` for which some shift `z + s·e_i`
crosses `E`.  This is the paper's `∂E`, made coordinate-wise. -/
def shiftBoundary {R : ℕ} (E : Finset (LongCodePoint m R)) (i : Fin R) :
    Finset (LongCodePoint m R) :=
  Finset.univ.filter fun z => ∃ s : ZMod m, ¬ (z ∈ E ↔ z + unitShift i s ∈ E)

theorem mem_shiftBoundary {R : ℕ} {E : Finset (LongCodePoint m R)} {i : Fin R}
    {z : LongCodePoint m R} :
    z ∈ shiftBoundary E i ↔ ∃ s : ZMod m, ¬ (z ∈ E ↔ z + unitShift i s ∈ E) := by
  simp [shiftBoundary]

theorem add_unitShift_neg {R : ℕ} (z : LongCodePoint m R) (i : Fin R) (s : ZMod m) :
    z + unitShift i s + unitShift i (-s) = z := by
  funext j
  by_cases hj : j = i <;> simp [unitShift,  hj]

/-- Both endpoints of a crossing pair lie in the shift boundary. -/
theorem mem_shiftBoundary_pair {R : ℕ} {E : Finset (LongCodePoint m R)} {i : Fin R}
    {z : LongCodePoint m R} {s : ZMod m} (h : ¬ (z ∈ E ↔ z + unitShift i s ∈ E)) :
    z ∈ shiftBoundary E i ∧ z + unitShift i s ∈ shiftBoundary E i := by
  refine ⟨mem_shiftBoundary.mpr ⟨s, h⟩, mem_shiftBoundary.mpr ⟨-s, ?_⟩⟩
  rw [add_unitShift_neg z i s]
  exact fun hc => h hc.symm

/-! ## The pointwise inequality behind Lemma 4.11 -/

/-- Truncating `u` to `E` changes a difference by at most the two boundary squares. -/
theorem sq_sub_truncate_le {R : ℕ} (u : LongCodeRealFunc m R)
    (E : Finset (LongCodePoint m R)) (z w : LongCodePoint m R) :
    ((if z ∈ E then u z else 0) - (if w ∈ E then u w else 0)) ^ 2
      ≤ 2 * (u z - u w) ^ 2
        + (if (z ∈ E ↔ w ∈ E) then 0 else 2 * u z ^ 2 + 2 * u w ^ 2) := by
  classical
  by_cases hz : z ∈ E <;> by_cases hw : w ∈ E <;>
    simp only [hz, hw,   iff_true, iff_false,
      not_true_eq_false, not_false_eq_true, ite_eq_left, ite_eq_right] <;>
    nlinarith [sq_nonneg (u z - u w), sq_nonneg (u z + u w), sq_nonneg (u z), sq_nonneg (u w)]

/-! ## Lemma 4.11, boundary form -/

/-- The crossing term of `sq_sub_truncate_le`, summed over shifts, is at most twice the boundary
mass of `u²`. -/
theorem sum_cross_le_shiftBoundary {R : ℕ} (u : LongCodeRealFunc m R)
    (E : Finset (LongCodePoint m R)) (i : Fin R) :
    (∑ z : LongCodePoint m R, ∑ s : ZMod m,
        (if (z ∈ E ↔ z + unitShift i s ∈ E) then (0 : ℝ)
          else 2 * u z ^ 2 + 2 * u (z + unitShift i s) ^ 2))
      ≤ 4 * (m : ℝ) *
          ∑ z : LongCodePoint m R, (if z ∈ shiftBoundary E i then u z ^ 2 else 0) := by
  classical
  set b : LongCodePoint m R → ℝ :=
    fun z => if z ∈ shiftBoundary E i then u z ^ 2 else 0 with hb
  have hbnonneg : ∀ z, 0 ≤ b z := by
    intro z; by_cases hz : z ∈ shiftBoundary E i <;> simp [hb, hz, sq_nonneg]
  -- pointwise: the crossing term is dominated by `2 b z + 2 b (z + s e_i)`
  have hpt : ∀ (z : LongCodePoint m R) (s : ZMod m),
      (if (z ∈ E ↔ z + unitShift i s ∈ E) then (0 : ℝ)
        else 2 * u z ^ 2 + 2 * u (z + unitShift i s) ^ 2)
        ≤ 2 * b z + 2 * b (z + unitShift i s) := by
    intro z s
    by_cases hcross : (z ∈ E ↔ z + unitShift i s ∈ E)
    · simp only [hcross, ite_true]
      have := hbnonneg z
      have := hbnonneg (z + unitShift i s)
      linarith
    · obtain ⟨h1, h2⟩ := mem_shiftBoundary_pair (E := E) (i := i) (z := z) (s := s) hcross
      simp only [hcross, ite_false, hb, h1, h2, ite_true]
      linarith
  have hstep :
      (∑ z : LongCodePoint m R, ∑ s : ZMod m,
          (if (z ∈ E ↔ z + unitShift i s ∈ E) then (0 : ℝ)
            else 2 * u z ^ 2 + 2 * u (z + unitShift i s) ^ 2))
        ≤ ∑ z : LongCodePoint m R, ∑ s : ZMod m, (2 * b z + 2 * b (z + unitShift i s)) :=
    Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun s _ => hpt z s
  refine le_trans hstep (le_of_eq ?_)
  -- both halves of the right-hand side are `2 m ∑ b`
  have hswap :
      (∑ z : LongCodePoint m R, ∑ s : ZMod m, (2 * b z + 2 * b (z + unitShift i s)))
        = (∑ z : LongCodePoint m R, ∑ _s : ZMod m, 2 * b z)
          + ∑ s : ZMod m, ∑ z : LongCodePoint m R, 2 * b (z + unitShift i s) := by
    simp only [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  have hshift : ∀ s : ZMod m,
      (∑ z : LongCodePoint m R, 2 * b (z + unitShift i s))
        = ∑ z : LongCodePoint m R, 2 * b z :=
    fun s => Fintype.sum_equiv (Equiv.addRight (unitShift (q := m) (R := R) i s)) _ _
      fun z => rfl
  rw [hswap]
  rw [Finset.sum_congr rfl fun s (_ : s ∈ (Finset.univ : Finset (ZMod m))) => hshift s]
  have hcard : (Fintype.card (ZMod m) : ℝ) = (m : ℝ) := by simp [ZMod.card]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard, ← Finset.mul_sum]
  ring

/-- **`TR19-141` Lemma 4.11, boundary form.**  Truncating `u` to `E` costs, in each coordinate,
twice the influence of `u` plus twice the `u²`-mass of the shift boundary of `E`.

No hypercontractivity is used and the constants are absolute. -/
theorem influence_truncate_le {R : ℕ} (u : LongCodeRealFunc m R)
    (E : Finset (LongCodePoint m R)) (i : Fin R) :
    longCodeInfluence (fun z => if z ∈ E then u z else 0) i
      ≤ 2 * longCodeInfluence u i
        + 2 * Probability.avg (fun z => if z ∈ shiftBoundary E i then u z ^ 2 else 0) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card (LongCodePoint m R) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  -- the two exact identities of Lemma 2.4
  have hgid := sum_sq_unitShift_eq (q := m) (R := R) (fun z => if z ∈ E then u z else 0) i
  have huid := sum_sq_unitShift_eq (q := m) (R := R) u i
  have hcross := sum_cross_le_shiftBoundary u E i
  -- the pointwise bound, summed
  have hsum :
      (∑ z : LongCodePoint m R, ∑ s : ZMod m,
          ((if z ∈ E then u z else 0)
            - (if z + unitShift i s ∈ E then u (z + unitShift i s) else 0)) ^ 2)
        ≤ 2 * (∑ z : LongCodePoint m R, ∑ s : ZMod m,
              (u z - u (z + unitShift i s)) ^ 2)
          + ∑ z : LongCodePoint m R, ∑ s : ZMod m,
              (if (z ∈ E ↔ z + unitShift i s ∈ E) then (0 : ℝ)
                else 2 * u z ^ 2 + 2 * u (z + unitShift i s) ^ 2) := by
    have hle :
        (∑ z : LongCodePoint m R, ∑ s : ZMod m,
            ((if z ∈ E then u z else 0)
              - (if z + unitShift i s ∈ E then u (z + unitShift i s) else 0)) ^ 2)
          ≤ ∑ z : LongCodePoint m R, ∑ s : ZMod m,
              (2 * (u z - u (z + unitShift i s)) ^ 2
                + (if (z ∈ E ↔ z + unitShift i s ∈ E) then (0 : ℝ)
                    else 2 * u z ^ 2 + 2 * u (z + unitShift i s) ^ 2)) :=
      Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun s _ =>
        sq_sub_truncate_le u E z (z + unitShift i s)
    refine le_trans hle (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hkey : 2 * (m : ℝ) * (Fintype.card (LongCodePoint m R) : ℝ) *
        longCodeInfluence (fun z => if z ∈ E then u z else 0) i
      ≤ 4 * (m : ℝ) * (Fintype.card (LongCodePoint m R) : ℝ) * longCodeInfluence u i
        + 4 * (m : ℝ) *
            ∑ z : LongCodePoint m R, (if z ∈ shiftBoundary E i then u z ^ 2 else 0) := by
    rw [← hgid]
    refine le_trans hsum ?_
    rw [huid]
    linarith [hcross]
  have hexp : 2 * (m : ℝ) * (Fintype.card (LongCodePoint m R) : ℝ) *
        (2 * longCodeInfluence u i
          + 2 * ((∑ z : LongCodePoint m R, (if z ∈ shiftBoundary E i then u z ^ 2 else 0))
              / (Fintype.card (LongCodePoint m R) : ℝ)))
      = 4 * (m : ℝ) * (Fintype.card (LongCodePoint m R) : ℝ) * longCodeInfluence u i
        + 4 * (m : ℝ) *
            ∑ z : LongCodePoint m R, (if z ∈ shiftBoundary E i then u z ^ 2 else 0) := by
    field_simp
    ring
  have havg : Probability.avg (fun z => if z ∈ shiftBoundary E i then u z ^ 2 else 0)
      = (∑ z : LongCodePoint m R, (if z ∈ shiftBoundary E i then u z ^ 2 else 0))
        / (Fintype.card (LongCodePoint m R) : ℝ) := rfl
  rw [havg]
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * (m : ℝ) * (Fintype.card (LongCodePoint m R) : ℝ) by positivity)
  rw [hexp]
  exact hkey

/-! ## Lemma 4.11, `d`-free form -/

/-- **The boundary term, without hypercontractivity.**  If `f` is `[0,1]`-valued and `u = f - v`,
then the `u²`-mass of any set `S` is at most twice its measure plus twice `‖v‖₂²`.

Applied with `u = f^{≤d}`, `v = f^{>d}` and `S = ∂E`, this replaces the paper's
`C(d,m) · n^{-3/8}` (which comes from `(4, 4/3)`-Hölder plus the `m`-ary Theorem 2.1) by
`2 μ(∂E) + 2 γ`, with absolute constants and no dependence on `d`. -/
theorem avg_sq_shiftBoundary_le {R : ℕ} (f u v : LongCodeRealFunc m R)
    (S : Finset (LongCodePoint m R))
    (hdec : ∀ z, u z = f z - v z) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    Probability.avg (fun z => if z ∈ S then u z ^ 2 else 0)
      ≤ 2 * ((S.card : ℝ) / (Fintype.card (LongCodePoint m R) : ℝ))
        + 2 * Probability.avg (fun z => v z ^ 2) := by
  classical
  have hpt : ∀ z, (if z ∈ S then u z ^ 2 else 0)
      ≤ 2 * (if z ∈ S then (1 : ℝ) else 0) + 2 * v z ^ 2 := by
    intro z
    have hu : u z ^ 2 ≤ 2 * f z ^ 2 + 2 * v z ^ 2 := by
      rw [hdec z]
      nlinarith [sq_nonneg (f z + v z)]
    have hf1 : f z ^ 2 ≤ 1 := by
      have h0 := (hf z).1
      have h1 := (hf z).2
      nlinarith
    by_cases hz : z ∈ S
    · simp only [hz, ite_true]
      nlinarith [sq_nonneg (v z)]
    · simp only [hz, ite_false]
      nlinarith [sq_nonneg (v z)]
  have hmono := avg_le_avg (a := fun z => if z ∈ S then u z ^ 2 else 0)
    (b := fun z => 2 * (if z ∈ S then (1 : ℝ) else 0) + 2 * v z ^ 2) hpt
  refine le_trans hmono (le_of_eq ?_)
  show (∑ z : LongCodePoint m R,
      (2 * (if z ∈ S then (1 : ℝ) else 0) + 2 * v z ^ 2))
        / (Fintype.card (LongCodePoint m R) : ℝ)
      = 2 * ((S.card : ℝ) / (Fintype.card (LongCodePoint m R) : ℝ))
        + 2 * ((∑ z : LongCodePoint m R, v z ^ 2)
          / (Fintype.card (LongCodePoint m R) : ℝ))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-! ## Lemma 4.11, the `(4, 4/3)` boundary Hölder fold -/

/-- **The `(4, 4/3)` Hölder step of Lemma 4.11.**  For any `u` and `S`,
`(E[u² · 1_S])⁴ ≤ μ(S)³ · E[u⁸]`. The hypercontractive bound on the eighth moment of a
low-degree function is `lowDegreePartReal_eighth_moment_le`. -/
theorem avg_sq_set_pow_four_le {R : ℕ} (u : LongCodeRealFunc m R)
    (S : Finset (LongCodePoint m R)) :
    Probability.avg (fun z => if z ∈ S then u z ^ 2 else 0) ^ 4 ≤
      ((S.card : ℝ) / (Fintype.card (LongCodePoint m R) : ℝ)) ^ 3 *
        Probability.avg (fun z => u z ^ 8) := by
  have h := Probability.avg_boolIndicator_mul_pow_four_le
    (S := fun z : LongCodePoint m R => decide (z ∈ S))
    (h := fun z : LongCodePoint m R => u z ^ 2)
  have hind : Probability.boolIndicator (fun z : LongCodePoint m R => decide (z ∈ S)) =
      fun z => if z ∈ S then (1 : ℝ) else 0 := by
    funext z
    simp [Probability.boolIndicator]
  have hden : Probability.avg (Probability.boolIndicator
      (fun z : LongCodePoint m R => decide (z ∈ S))) =
      (S.card : ℝ) / (Fintype.card (LongCodePoint m R) : ℝ) := by
    rw [hind, avg_indicator]
  rw [hden] at h
  have hpow : (fun z : LongCodePoint m R => (u z ^ 2) ^ 4) =
      fun z => u z ^ 8 := by
    funext z
    ring
  rw [hpow] at h
  simpa [hind, ite_mul] using h

/-- **`TR19-141` Lemma 4.11, `d`-free.**  For `f : [m]^R → [0,1]` split as `f = u + v` (in the
application `u = f^{≤d}`, `v = f^{>d}`) and any `E`, the truncation `g = u · 1_E` satisfies

`I_i[g] ≤ 2 I_i[u] + 4 μ(∂_i E) + 4 ‖v‖₂²`.

The paper's version is `I_i[g] ≤ C(m) I_i^{≤d}[f] + C(d,m) n^{-3/8}` with `C(d,m) = (7m)^d`; here
every constant is absolute, `‖v‖₂² = ‖f^{>d}‖₂²` is the `γ` that §4.5 already controls, and the
`n^{-3/8}` is replaced by the measure of the boundary. -/
theorem influence_truncate_le_of_decomp {R : ℕ} (f u v : LongCodeRealFunc m R)
    (E : Finset (LongCodePoint m R)) (i : Fin R)
    (hdec : ∀ z, u z = f z - v z) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    longCodeInfluence (fun z => if z ∈ E then u z else 0) i
      ≤ 2 * longCodeInfluence u i
        + 4 * (((shiftBoundary E i).card : ℝ)
            / (Fintype.card (LongCodePoint m R) : ℝ))
        + 4 * Probability.avg (fun z => v z ^ 2) := by
  have h1 := influence_truncate_le u E i
  have h2 := avg_sq_shiftBoundary_le f u v (shiftBoundary E i) hdec hf
  linarith

end

end UniqueGames.RichGames
