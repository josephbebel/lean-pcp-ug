import UniqueGames.Walk.Powering
import UniqueGames.Walk.CollisionBias
import UniqueGames.Walk.Mixed

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# ConstantRegime: collision probabilities from convolution (axioms-free)

This file provides small, reusable lemmas used in the `C_j` component analysis:

* `wavg (conv μ ν) f` is an iterated expectation over independent samples from `μ` and `ν`,
* for a map `f`, the collision probability of the pushforward distribution equals
  `𝔼[1_{f(X)=f(Y)}]`,
* in characteristic `2`, the event `L(X+Y)=0` is the same as `L(X)=L(Y)`.

All lemmas are purely finite-sum algebra.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section WavgConv

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem wavg_conv_eq_wavg_wavg (μ ν : G → NNReal) (f : G → ℝ) :
    wavg (μ := conv (G := G) μ ν) f
      =
    wavg (μ := μ) (fun a : G => wavg (μ := ν) (fun b : G => f (a + b))) := by
  classical
  unfold wavg conv
  -- Coerce the convolution sum, distribute, then swap sums.
  have hswap :
      (∑ x : G, (∑ a : G, (μ a : ℝ) * (ν (x - a) : ℝ)) * f x)
        =
      ∑ a : G, ∑ x : G, (μ a : ℝ) * ((ν (x - a) : ℝ) * f x) := by
    calc
      (∑ x : G, (∑ a : G, (μ a : ℝ) * (ν (x - a) : ℝ)) * f x)
          =
        ∑ x : G, ∑ a : G, ((μ a : ℝ) * (ν (x - a) : ℝ)) * f x := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          -- `(∑ a, g a) * t = ∑ a, g a * t`.
          simpa using
            (Finset.sum_mul (s := (Finset.univ : Finset G))
              (f := fun a : G => (μ a : ℝ) * (ν (x - a) : ℝ)) (a := f x))
      _ =
        ∑ a : G, ∑ x : G, ((μ a : ℝ) * (ν (x - a) : ℝ)) * f x := by
          simpa using
            (Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset G))
              (f := fun x a => ((μ a : ℝ) * (ν (x - a) : ℝ)) * f x))
      _ =
        ∑ a : G, ∑ x : G, (μ a : ℝ) * ((ν (x - a) : ℝ) * f x) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          refine Finset.sum_congr rfl ?_
          intro x _hx
          simp [mul_assoc]
  -- Translation of the inner `x`-sum.
  have htrans (a : G) :
      (∑ x : G, (ν (x - a) : ℝ) * f x) = ∑ b : G, (ν b : ℝ) * f (b + a) := by
    -- Reindex `x` as `b + a`.
    have :=
      (Equiv.sum_comp (Equiv.addRight a) (g := fun x : G => (ν (x - a) : ℝ) * f x)).symm
    -- Evaluate `x - a` at `x = b + a`.
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  -- Finish.
  calc
    (∑ x : G, ((∑ a : G, μ a * ν (x - a) : NNReal) : ℝ) * f x)
        =
      ∑ x : G, (∑ a : G, (μ a : ℝ) * (ν (x - a) : ℝ)) * f x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        simp
    _ =
      ∑ a : G, ∑ x : G, (μ a : ℝ) * ((ν (x - a) : ℝ) * f x) := hswap
    _ =
      ∑ a : G, (μ a : ℝ) * ∑ x : G, (ν (x - a) : ℝ) * f x := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        -- Pull out the constant factor `μ a` from the inner sum.
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (Finset.mul_sum (s := (Finset.univ : Finset G))
            (f := fun x : G => (ν (x - a) : ℝ) * f x) (a := (μ a : ℝ))).symm
    _ =
      ∑ a : G, (μ a : ℝ) * ∑ b : G, (ν b : ℝ) * f (b + a) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        exact congrArg (fun t : ℝ => (μ a : ℝ) * t) (htrans a)
    _ =
      ∑ a : G, (μ a : ℝ) * ∑ b : G, (ν b : ℝ) * f (a + b) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine congrArg (fun t => (μ a : ℝ) * t) ?_
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simp [add_comm]
    _ = wavg (μ := μ) (fun a : G => wavg (μ := ν) (fun b : G => f (a + b))) := by
        simp [wavg]

end WavgConv

section CollisionPushforward

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

theorem collisionProb_pushforward_eq_wavg_wavg (μ : A → NNReal) (f : A → B) :
    collisionProb (μ := pushforward (μ := μ) f)
      =
    wavg (μ := μ) (fun a : A =>
      wavg (μ := μ) (fun a' : A => if f a = f a' then (1 : ℝ) else 0)) := by
  classical
  -- Expand the collision probability and the pushforward, then rearrange.
  unfold collisionProb pushforward wavg
  -- Expand the square.
  simp only [pow_two]
  -- The goal is now a standard `∑_b ∑_a ∑_a' ...` computation.
  -- We proceed by converting both sides to the same triple sum.
  -- LHS:
  --   ∑ b, (∑ a, if f a=b then μ a else 0) * (∑ a', if f a'=b then μ a' else 0)
  -- = ∑ a ∑ a' μ a * μ a' * (∑ b, if f a=b ∧ f a'=b then 1 else 0)
  -- = ∑ a ∑ a' μ a * μ a' * if f a = f a' then 1 else 0.
  have hinner :
      ∀ a a' : A,
        (∑ b : B,
            ((if f a = b then μ a else 0 : NNReal) : ℝ) *
              ((if f a' = b then μ a' else 0 : NNReal) : ℝ))
          =
        (μ a : ℝ) * (μ a' : ℝ) * (if f a = f a' then (1 : ℝ) else 0) := by
    intro a a'
    by_cases hfa : f a = f a'
    · -- Only `b = f a` contributes.
      have hsummand :
          ∀ b : B,
            ((if f a = b then μ a else 0 : NNReal) : ℝ) *
                ((if f a' = b then μ a' else 0 : NNReal) : ℝ)
              =
            if f a = b then (μ a : ℝ) * (μ a' : ℝ) else 0 := by
        intro b
        by_cases hb : f a = b
        · have hb' : f a' = b := by
            simpa [hfa] using hb
          have :
              ((if f a = b then μ a else 0 : NNReal) : ℝ) *
                  ((if f a' = b then μ a' else 0 : NNReal) : ℝ)
                =
              (μ a : ℝ) * (μ a' : ℝ) := by
            simp [hb, hb']
          simpa [hb] using this
        · simp [hb]
      calc
        (∑ b : B,
            ((if f a = b then μ a else 0 : NNReal) : ℝ) *
              ((if f a' = b then μ a' else 0 : NNReal) : ℝ))
            =
          ∑ b : B, if f a = b then (μ a : ℝ) * (μ a' : ℝ) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro b _hb
            simp [hsummand b]
        _ = (μ a : ℝ) * (μ a' : ℝ) := by
            simp
        _ = (μ a : ℝ) * (μ a' : ℝ) * (if f a = f a' then (1 : ℝ) else 0) := by
            simp only [hfa, ↓reduceIte, mul_one]
    · -- If `f a ≠ f a'`, then every term is `0`.
      have : (∑ b : B,
          ((if f a = b then μ a else 0 : NNReal) : ℝ) *
            ((if f a' = b then μ a' else 0 : NNReal) : ℝ))
          = 0 := by
        refine Finset.sum_eq_zero ?_
        intro b _hb
        by_cases hb1 : f a = b
        · have hb2 : f a' ≠ b := by
            intro hb2
            apply hfa
            exact hb1.trans hb2.symm
          simp [hb1, hb2]
        · simp [hb1]
      simp [hfa, this]
  -- Now rearrange the LHS into a double sum using `hinner`.
  -- Start from the definition, then swap the `b` and `a` sums twice.
  calc
    (∑ b : B, (↑(∑ a : A, if f a = b then μ a else 0) : ℝ) *
        (↑(∑ a' : A, if f a' = b then μ a' else 0) : ℝ))
        =
      ∑ b : B, ∑ a : A, ∑ a' : A,
        ((if f a = b then μ a else 0 : NNReal) : ℝ) *
          ((if f a' = b then μ a' else 0 : NNReal) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro b _hb
      -- Expand the product of sums using `sum_mul_sum`.
      simp only [NNReal.coe_sum, Finset.sum_mul_sum]
    _ =
      ∑ a : A, ∑ b : B, ∑ a' : A,
        ((if f a = b then μ a else 0 : NNReal) : ℝ) *
          ((if f a' = b then μ a' else 0 : NNReal) : ℝ) := by
      -- Swap the outer `b` and `a` sums.
      simpa using
        (Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset A))
          (f := fun b a => ∑ a' : A,
            ((if f a = b then μ a else 0 : NNReal) : ℝ) *
              ((if f a' = b then μ a' else 0 : NNReal) : ℝ)))
    _ =
      ∑ a : A, ∑ a' : A, ∑ b : B,
        ((if f a = b then μ a else 0 : NNReal) : ℝ) *
          ((if f a' = b then μ a' else 0 : NNReal) : ℝ) := by
      -- For each fixed `a`, swap the inner `b` and `a'` sums.
      refine Finset.sum_congr rfl ?_
      intro a _ha
      simpa using
        (Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset A))
          (f := fun b a' =>
            ((if f a = b then μ a else 0 : NNReal) : ℝ) *
              ((if f a' = b then μ a' else 0 : NNReal) : ℝ)))
    _ =
      ∑ a : A, ∑ a' : A, (μ a : ℝ) * (μ a' : ℝ) * (if f a = f a' then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro a _ha
      refine Finset.sum_congr rfl ?_
      intro a' _ha'
      simp [hinner a a']
    _ =
      ∑ a : A, (μ a : ℝ) * ∑ a' : A, (μ a' : ℝ) * (if f a = f a' then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro a _ha
      -- Pull `μ a` out of the inner sum.
      simp only [mul_ite, mul_one, mul_zero, Finset.mul_sum]

end CollisionPushforward

section Char2

variable {U V : Type*} [AddCommGroup U] [Fintype U] [DecidableEq U] [Module F2 U]
variable {W : Type*} [AddCommGroup W] [Module F2 W]

lemma add_eq_zero_iff_eq_of_char2 (x y : W) : x + y = 0 ↔ x = y := by
  constructor
  · intro hxy
    have : x = -y := (add_eq_zero_iff_eq_neg).1 hxy
    simpa [ZModModule.neg_eq_self] using this
  · intro hxy
    have : x = -y := by
      simp only [hxy, ZModModule.neg_eq_self]
    exact (add_eq_zero_iff_eq_neg).2 this

end Char2

section ConvCollision

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] [Module F2 H]

omit [Fintype H] in
lemma indicator_add_eq_zero_eq_indicator_eq (x y : H) :
    (if x + y = 0 then (1 : ℝ) else 0) = if x = y then (1 : ℝ) else 0 := by
  classical
  by_cases h : x = y
  · subst h
    -- In an `F₂`-module, `x + x = 0`.
    have hx : x + x = 0 := by
      calc
        x + x = (1 : F2) • x + (1 : F2) • x := by simp
        _ = ((1 : F2) + (1 : F2)) • x := by
          symm
          simp only [add_smul, one_smul]
        _ = (0 : F2) • x := by
          have h11 : ((1 : F2) + (1 : F2)) = 0 := by decide
          simp [h11]
        _ = 0 := by simp
    simp [hx]
  · have hne : x + y ≠ 0 := by
      intro hxy
      apply h
      exact (add_eq_zero_iff_eq_of_char2 (x := x) (y := y)).1 hxy
    simp [h, hne]

theorem wavg_conv_indicator_eq_zero_eq_collisionProb_pushforward (μ : G → NNReal) (f : G → H)
    (hadd : ∀ x y : G, f (x + y) = f x + f y) :
    wavg (μ := conv (G := G) μ μ) (fun z : G => if f z = 0 then (1 : ℝ) else 0)
      =
    collisionProb (μ := pushforward (μ := μ) f) := by
  classical
  -- Congruence lemma for `wavg` (keeps terms small).
  have wavg_congr (μ' : G → NNReal) {g₁ g₂ : G → ℝ}
      (hg : ∀ a : G, g₁ a = g₂ a) :
      wavg (μ := μ') g₁ = wavg (μ := μ') g₂ := by
    unfold wavg
    refine Finset.sum_congr rfl ?_
    intro a _ha
    simp [hg a]
  -- Expand convolution as an iterated expectation.
  have hconv :=
    wavg_conv_eq_wavg_wavg (G := G) (μ := μ) (ν := μ)
      (f := fun z : G => if f z = 0 then (1 : ℝ) else 0)
  -- Use the convolution identity, then rewrite the inner indicator pointwise.
  rw [hconv]
  have hinner (x : G) :
      wavg (μ := μ) (fun y : G => if f (x + y) = 0 then (1 : ℝ) else 0)
        =
      wavg (μ := μ) (fun y : G => if f x = f y then (1 : ℝ) else 0) := by
    refine wavg_congr (μ' := μ) ?_
    intro y
    have hf : f (x + y) = f x + f y := hadd x y
    -- `f (x+y)=0` becomes `f x + f y = 0`, and in char `2` that is equivalent to `f x = f y`.
    simpa [hf] using (indicator_add_eq_zero_eq_indicator_eq (x := f x) (y := f y))
  -- Replace the outer integrand using `hinner`.
  have : wavg (μ := μ) (fun x : G => wavg (μ := μ) (fun y : G => if f (x + y) = 0 then (1 : ℝ) else 0))
        =
      wavg (μ := μ) (fun x : G => wavg (μ := μ) (fun y : G => if f x = f y then (1 : ℝ) else 0)) := by
    refine wavg_congr (μ' := μ) ?_
    intro x
    simpa using hinner x
  rw [this]
  -- Now apply the pushforward collision identity.
  symm
  exact collisionProb_pushforward_eq_wavg_wavg (μ := μ) (f := f)

end ConvCollision

end

end UniqueGames.ConstantRegime
