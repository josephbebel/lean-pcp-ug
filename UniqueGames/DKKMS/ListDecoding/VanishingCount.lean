import Grassmann.Counting.Containment
import UniqueGames.DKKMS.AgreementTest.Assignment
import Probability.Average.Lemmas

/-!
# How often a functional vanishes on a random `ℓ`-space

The bound on the list length in the list size bound for global functions (the second Lemma
"List size bound" of §3.4 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the
2-to-1 Games Conjecture?*; `agreementListCard_le` in
`UniqueGames.DKKMS.ListDecoding.AgreementList`) is a second-moment count.  Its one geometric input
is this: for a nonzero functional `φ`, the `ℓ`-spaces on which `φ` vanishes are at most a
`2^{-ℓ}` fraction of all of them (`card_vanishing_mul_pow_le`, `avg_vanishing_le`).

That follows from the hyperplane count: such an `L` is exactly an `ℓ`-space inside
`ker φ`, which is a hyperplane, and `pow_mul_grCard_pred_le` is the statement that passing to a
hyperplane costs a factor `2^ℓ`.

The bound is what makes the list short: two distinct global functions on the list restrict
equally to `L` only when their difference vanishes there, so the off-diagonal terms of the second
moment are each at most `2^{-ℓ}` (`avg_indicator_mul_le`).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

omit [Finite V] in
/-- A nonzero functional has a hyperplane kernel. -/
theorem finrank_ker_succ_eq {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) :
    Module.finrank F2 (LinearMap.ker φ) + 1 = Module.finrank F2 V := by
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hle : Module.finrank F2 (LinearMap.range φ) ≤ Module.finrank F2 F2 :=
    Submodule.finrank_le _
  have hone : Module.finrank F2 F2 = 1 := Module.finrank_self F2
  have hne : LinearMap.range φ ≠ ⊥ := fun h => hφ (LinearMap.range_eq_bot.1 h)
  have hnz : Module.finrank F2 (LinearMap.range φ) ≠ 0 := fun h =>
    hne (Submodule.finrank_eq_zero.1 h)
  omega

omit [Module.Finite F2 V] in
/-- Vanishing on `L` is exactly `L ≤ ker φ`. -/
theorem mem_zoom_ker_iff {φ : V →ₗ[F2] F2} {L : GrVertex ell V} :
    L ∈ zoom ell (⊥ : Submodule F2 V) (LinearMap.ker φ)
      ↔ ∀ x ∈ (L : Submodule F2 V), φ x = 0 := by
  rw [mem_zoom]
  constructor
  · rintro ⟨-, hL⟩ x hx
    exact (LinearMap.mem_ker).1 (hL hx)
  · intro h
    exact ⟨bot_le, fun x hx => (LinearMap.mem_ker).2 (h x hx)⟩

/-- **A nonzero functional vanishes on at most a `2^{-ℓ}` fraction of the `ℓ`-spaces.** -/
theorem card_vanishing_mul_pow_le {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) (ell : ℕ) :
    (zoom ell (⊥ : Submodule F2 V) (LinearMap.ker φ)).card * 2 ^ ell
      ≤ (zoom ell (⊥ : Submodule F2 V) (⊤ : Submodule F2 V)).card := by
  rw [card_zoom_bot, card_zoom_bot, finrank_top]
  have hk : Module.finrank F2 (LinearMap.ker φ) = Module.finrank F2 V - 1 := by
    have := finrank_ker_succ_eq hφ
    omega
  rw [hk, mul_comm]
  exact pow_mul_grCard_pred_le ell (Module.finrank F2 V)

/-! ## The averaged form

`globalAgreement` is a `Probability.avg` over all of `GrVertex ell V`, so that is the shape the
second moment needs.
-/

omit [Module.Finite F2 V] in
theorem zoom_bot_top_eq_univ (ell : ℕ) :
    zoom ell (⊥ : Submodule F2 V) (⊤ : Submodule F2 V) = Finset.univ := by
  ext L
  simp only [Finset.mem_univ, iff_true]
  exact mem_zoom.2 ⟨bot_le, le_top⟩

open Boolean Grassmann
open Classical in
/-- **`Pr_L[φ|_L = 0] ≤ 2^{-ℓ}` for `φ ≠ 0`**, in the `Probability.avg` form the second
moment uses. -/
theorem avg_vanishing_le {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) :
    Probability.avg (fun L : GrVertex ell V =>
        if ∀ x ∈ (L : Submodule F2 V), φ x = 0 then (1 : ℝ) else 0)
      ≤ (2 : ℝ) ^ (-(ell : ℤ)) := by
  classical
  have hfilter : (Finset.univ.filter fun L : GrVertex ell V =>
      ∀ x ∈ (L : Submodule F2 V), φ x = 0)
      = zoom ell (⊥ : Submodule F2 V) (LinearMap.ker φ) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_zoom_ker_iff.symm
  have hsum : (∑ L : GrVertex ell V,
      if ∀ x ∈ (L : Submodule F2 V), φ x = 0 then (1 : ℝ) else 0)
      = ((zoom ell (⊥ : Submodule F2 V) (LinearMap.ker φ)).card : ℝ) := by
    rw [Finset.sum_boole, hfilter]
  have hcount := card_vanishing_mul_pow_le hφ ell
  rw [zoom_bot_top_eq_univ, Finset.card_univ] at hcount
  have hzpow : (2 : ℝ) ^ (-(ell : ℤ)) = 1 / 2 ^ ell := by
    rw [zpow_neg, zpow_natCast, one_div]
  rw [Probability.avg, hsum, hzpow]
  rcases Nat.eq_zero_or_pos (Fintype.card (GrVertex ell V)) with h0 | hpos
  · have hz : (zoom ell (⊥ : Submodule F2 V) (LinearMap.ker φ)).card = 0 := by
      rw [h0] at hcount
      have h2 : (2 : ℕ) ^ ell ≠ 0 := by positivity
      rcases Nat.mul_eq_zero.1 (Nat.le_zero.1 hcount) with h | h
      · exact h
      · exact absurd h h2
    rw [h0, hz]
    simp only [Nat.cast_zero, zero_div]
    positivity
  · have hcR : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by exact_mod_cast hpos
    rw [div_le_div_iff₀ hcR (by positivity), one_mul]
    have := (Nat.cast_le (α := ℝ)).2 hcount
    push_cast at this
    linarith

/-! ## The off-diagonal term of the second moment

Two distinct global functions restrict alike only where their difference vanishes, so the
product of their agreement indicators averages to at most `2^{-ℓ}`.  This bounds the
off-diagonal terms in the second-moment argument of `agreementListCard_le`.
-/

open Boolean Grassmann
open Classical in
/-- **Distinct global functions rarely restrict alike.**  For `g ≠ h`, the fraction of
`ℓ`-spaces `L` on which the table `F` equals both `g|_L` and `h|_L` is at most `2^{-ℓ}`. -/
theorem avg_indicator_mul_le {F : Assignment ell V} {g h : V →ₗ[F2] F2} (hgh : g ≠ h) :
    Probability.avg (fun L : GrVertex ell V =>
        (if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0)
          * (if F L = globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0))
      ≤ (2 : ℝ) ^ (-(ell : ℤ)) := by
  classical
  refine le_trans (Probability.avg_le_avg ?_) (avg_vanishing_le (φ := g - h) (sub_ne_zero.2 hgh))
  intro L
  by_cases hg : F L = globalRes g (L : Submodule F2 V)
  · by_cases hh : F L = globalRes h (L : Submodule F2 V)
    · -- both agree, so `g` and `h` agree on `L` and the difference vanishes there
      have hzero : ∀ x ∈ (L : Submodule F2 V), (g - h) x = 0 := by
        intro x hx
        have heq : globalRes g (L : Submodule F2 V) = globalRes h (L : Submodule F2 V) := by
          rw [← hg, hh]
        have hx2 := congrArg (fun u : LocalFun (L : Submodule F2 V) => u ⟨x, hx⟩) heq
        simp only [globalRes, LinearMap.comp_apply, Submodule.subtype_apply] at hx2
        rw [LinearMap.sub_apply, hx2, sub_self]
      rw [ite_eq_left hg, ite_eq_left hh, mul_one, ite_eq_left hzero]
    · rw [ite_eq_right hh, mul_zero]
      split <;> norm_num
  · rw [ite_eq_right hg, zero_mul]
    split <;> norm_num

end UniqueGames.DKKMS
