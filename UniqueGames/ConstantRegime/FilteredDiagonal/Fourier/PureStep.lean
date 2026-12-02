import UniqueGames.ConstantRegime.FilteredDiagonal.General.Basic
import Boolean.FiniteGroup.ZModOrthogonality
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.PureStep

Exact one-frequency averages for the pure-step part of the filtered-diagonal gadget.

The key theorem here is the scalar character average

`E_z[ ψ(a * ∏ z_t) ] = filteredDiagC q d`

for a nonzero coefficient `a`, where the tuple `z` has length `d - 1`. This is the first genuine
general-`q,d` operator calculation.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open AddChar

noncomputable section

/-- Product of the coordinates of a `ZMod q` tuple. -/
def filteredDiagCoordProduct {q n : ℕ} [NeZero q] (z : Fin n → ZMod q) : ZMod q :=
  ∏ i, z i

@[simp] theorem filteredDiagCoordProduct_zero
    {q : ℕ} [NeZero q] :
    filteredDiagCoordProduct (q := q) (n := 0) (fun i => nomatch i) = 1 := by
  simp [filteredDiagCoordProduct]

@[simp] theorem filteredDiagCoordProduct_cons
    {q n : ℕ} [NeZero q]
    (x : ZMod q) (z : Fin n → ZMod q) :
    filteredDiagCoordProduct (q := q) (n := n + 1) (Fin.cons x z)
      =
    x * filteredDiagCoordProduct (q := q) (n := n) z := by
  simp [filteredDiagCoordProduct]

theorem sum_stdAddChar_mul_coordProduct_eq_zero
    {q : ℕ} [NeZero q] [Fact q.Prime]
    {a : ZMod q}
    (ha : a ≠ 0) :
    ∑ z : Fin 1 → ZMod q,
      ZMod.stdAddChar (N := q) (a * filteredDiagCoordProduct (q := q) (n := 1) z) = 0 := by
  simpa [filteredDiagCoordProduct, stdLinearAddChar] using
    (sum_stdLinearAddChar_eq_zero_of_ne_zero
      (q := q) (m := 1) (r := Fin.cons a (fun i => nomatch i))
      (by
        intro h
        exact ha (congrArg (fun f => f 0) h)))

theorem sum_stdAddChar_mul_coordProduct_eq
    {q n : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    :
    ∀ {a : ZMod q},
      a ≠ 0 →
        ∑ z : Fin (n + 1) → ZMod q,
          ZMod.stdAddChar (N := q) (a * filteredDiagCoordProduct (q := q) (n := n + 1) z)
          =
        (q : ℂ) ^ (n + 1) * filteredDiagC q (n + 2) := by
  induction' n with n ihn
  · intro a ha
    rw [sum_stdAddChar_mul_coordProduct_eq_zero ha]
    rw [filteredDiagC]
    norm_num
  · intro a ha
    let e : ZMod q × (Fin (n + 1) → ZMod q) ≃ (Fin (n + 2) → ZMod q) :=
      Fin.consEquiv fun _ : Fin (n + 2) => ZMod q
    calc
      ∑ z : Fin (n + 2) → ZMod q,
          ZMod.stdAddChar (N := q) (a * filteredDiagCoordProduct (q := q) (n := n + 2) z)
        =
      ∑ u : ZMod q × (Fin (n + 1) → ZMod q),
          ZMod.stdAddChar (N := q) (a * filteredDiagCoordProduct (q := q) (n := n + 2) (e u)) := by
            simpa using (Equiv.sum_comp e
              (g := fun z : Fin (n + 2) → ZMod q =>
                ZMod.stdAddChar (N := q) (a * filteredDiagCoordProduct (q := q) (n := n + 2) z))).symm
      _ =
      ∑ x : ZMod q,
        ∑ z : Fin (n + 1) → ZMod q,
          ZMod.stdAddChar (N := q)
            ((a * x) * filteredDiagCoordProduct (q := q) (n := n + 1) z) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl ?_
              intro x hx
              refine Finset.sum_congr rfl ?_
              intro z hz
              change
                ZMod.stdAddChar (N := q)
                    (a * filteredDiagCoordProduct (q := q) (n := n + 2) (Fin.cons x z))
                  =
                ZMod.stdAddChar (N := q)
                    ((a * x) * filteredDiagCoordProduct (q := q) (n := n + 1) z)
              simp [filteredDiagCoordProduct_cons, mul_assoc]
      _ =
      ∑ x : ZMod q,
        if x = 0 then (q : ℂ) ^ (n + 1)
        else (q : ℂ) ^ (n + 1) * filteredDiagC q (n + 2) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              by_cases hx0 : x = 0
              · subst hx0
                simp
              · have hax : a * x ≠ 0 := mul_ne_zero ha hx0
                simpa [hx0] using (ihn hax)
      _ = (q : ℂ) ^ (n + 2) * filteredDiagC q (n + 3) := by
        let A : ℂ := (q : ℂ) ^ (n + 1)
        let B : ℂ := (q : ℂ) ^ (n + 1) * filteredDiagC q (n + 2)
        have hsplit :
            ∑ x : ZMod q, (if x = 0 then A else B)
              =
            A + (((Fintype.card (ZMod q) - 1 : ℕ) : ℂ) * B) := by
          classical
          have hsplitfun :
              (fun x : ZMod q => if x = 0 then A else B)
                =
              fun x : ZMod q => (if x = 0 then A else 0) + (if x = 0 then 0 else B) := by
            funext x
            by_cases hx : x = 0 <;> simp [hx]
          rw [hsplitfun, Finset.sum_add_distrib, Fintype.sum_ite_eq']
          have hsumAll : Finset.sum Finset.univ (fun _ : ZMod q => B)
              = (((Fintype.card (ZMod q)) : ℕ) : ℂ) * B := by
            simp [B]
          have hsumB :
              Finset.sum Finset.univ (fun x : ZMod q => if x = 0 then (0 : ℂ) else B)
                =
              (((Fintype.card (ZMod q) - 1 : ℕ) : ℂ) * B) := by
            calc
              Finset.sum Finset.univ (fun x : ZMod q => if x = 0 then (0 : ℂ) else B)
                =
              Finset.sum Finset.univ (fun _ : ZMod q => B)
                  - Finset.sum Finset.univ (fun x : ZMod q => if x = 0 then B else 0) := by
                    rw [← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl ?_
                    intro x hx
                    by_cases hx0 : x = 0 <;> simp [hx0]
              _ = (((Fintype.card (ZMod q)) : ℕ) : ℂ) * B - B := by
                    rw [hsumAll, Fintype.sum_ite_eq']
              _ = ((((Fintype.card (ZMod q)) : ℕ) : ℂ) - 1) * B := by
                    ring
              _ = (((Fintype.card (ZMod q) - 1 : ℕ) : ℂ) * B) := by
                    have hq1 : 1 ≤ Fintype.card (ZMod q) := by
                      simpa using Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
                    rw [Nat.cast_sub hq1]
                    norm_num
          simp [A, B, hsumB]
        rw [hsplit]
        have hqCard : Fintype.card (ZMod q) = q := by simp
        rw [hqCard]
        have hq0 : (q : ℂ) ≠ 0 := by
          exact_mod_cast (show q ≠ 0 by omega)
        have hrec :
            (q : ℂ) ^ (n + 1)
              + (((q - 1 : ℕ) : ℂ) * ((q : ℂ) ^ (n + 1) * filteredDiagC q (n + 2)))
              =
            (q : ℂ) ^ (n + 2) * filteredDiagC q (n + 3) := by
          have hscalar :
              (1 : ℂ) + (((q - 1 : ℕ) : ℂ) * filteredDiagC q (n + 2))
                =
              (q : ℂ) * filteredDiagC q (n + 3) := by
            have hq0r : (q : ℝ) ≠ 0 := by
              exact_mod_cast (show q ≠ 0 by omega)
            have hq1 : 1 ≤ q := by
              omega
            have hqsub : (((q - 1 : ℕ) : ℝ)) = (q : ℝ) - 1 := by
              rw [Nat.cast_sub hq1]
              norm_num
            let s : ℝ := (((q : ℝ) - 1) / q)
            have hs : (q : ℝ) * s = (q : ℝ) - 1 := by
              unfold s
              field_simp [hq0r]
            have hsPow : (q : ℝ) * s ^ (n + 1) = ((q : ℝ) - 1) * s ^ n := by
              rw [pow_succ]
              calc
                (q : ℝ) * (s ^ n * s) = ((q : ℝ) * s ^ n) * s := by ring
                _ = s ^ n * ((q : ℝ) * s) := by ring
                _ = s ^ n * ((q : ℝ) - 1) := by rw [hs]
                _ = ((q : ℝ) - 1) * s ^ n := by ring
            have hscalarR :
                (1 : ℝ) + (((q - 1 : ℕ) : ℝ) * filteredDiagC q (n + 2))
                  =
                (q : ℝ) * filteredDiagC q (n + 3) := by
              rw [filteredDiagC, filteredDiagC, hqsub]
              calc
                1 + ((q : ℝ) - 1) * (1 - s ^ n)
                  = (q : ℝ) - ((q : ℝ) - 1) * s ^ n := by ring
                _ = (q : ℝ) - ((q : ℝ) * s ^ (n + 1)) := by rw [hsPow]
                _ = (q : ℝ) * (1 - s ^ (n + 1)) := by ring
            exact_mod_cast hscalarR
          calc
            (q : ℂ) ^ (n + 1)
                + (((q - 1 : ℕ) : ℂ) * ((q : ℂ) ^ (n + 1) * filteredDiagC q (n + 2)))
              =
            (q : ℂ) ^ (n + 1) *
                ((1 : ℂ) + (((q - 1 : ℕ) : ℂ) * filteredDiagC q (n + 2))) := by
                  ring
            _ = (q : ℂ) ^ (n + 1) * ((q : ℂ) * filteredDiagC q (n + 3)) := by
                  rw [hscalar]
            _ = (q : ℂ) ^ (n + 2) * filteredDiagC q (n + 3) := by
                  simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]
        simpa [A, B] using hrec

theorem avg_stdAddChar_mul_coordProduct_eq_filteredDiagC
    {q n : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    {a : ZMod q}
    (ha : a ≠ 0) :
    (∑ z : Fin (n + 1) → ZMod q,
        ZMod.stdAddChar (N := q) (a * filteredDiagCoordProduct (q := q) (n := n + 1) z))
        / (Fintype.card (Fin (n + 1) → ZMod q) : ℂ)
      =
    filteredDiagC q (n + 2) := by
  rw [sum_stdAddChar_mul_coordProduct_eq (q := q) (n := n) hq ha, card_fun_zmod]
  have hq0 : (q : ℂ) ≠ 0 := by
    exact_mod_cast (show q ≠ 0 by omega)
  have hpow : ((q : ℂ) ^ (n + 1)) ≠ 0 := by exact pow_ne_zero _ hq0
  field_simp [hq0, hpow]
  simp [mul_comm]

end

end UniqueGames.ConstantRegime
