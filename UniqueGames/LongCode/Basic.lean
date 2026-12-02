import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Probability.Average.Basic

/-!
# Folded `q`-ary long codes: basic definitions

Elementary definitions for the `q`-ary long-code test and its first cloud identities:

* functions on `(Fin R → ZMod q)` and folding (`LongCodeFolded`),
* fiber indicators (`longCodeFiber`),
* the coordinatewise `ρ`-noise kernel and the noise operator (`longCodeNoise`),
* the one-cloud acceptance probability and its expression as a sum of fiber noise stabilities
  (`longCodeAcceptance_eq_sum_inner_fiber_noise`),
* dictators, which are folded, permutation covariant, and accept with probability
  `ρ + (1 - ρ) / q` (`longCodeAcceptance_dictator_eq`).

The Fourier and influence theory is developed in `UniqueGames.LongCode.Fourier` and the modules
importing it.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- A point of the long-code domain `(ZMod q)^R`. -/
abbrev LongCodePoint (q R : ℕ) [NeZero q] := Fin R → ZMod q

/-- A long-code value in `ZMod q`. -/
abbrev LongCodeValue (q : ℕ) [NeZero q] := ZMod q

/-- A `q`-ary long-code table: a function `(ZMod q)^R → ZMod q`. -/
abbrev LongCodeFunc (q R : ℕ) [NeZero q] :=
  LongCodePoint q R → LongCodeValue q

/-- A real-valued function on the long-code domain `(ZMod q)^R`. -/
abbrev LongCodeRealFunc (q R : ℕ) [NeZero q] :=
  LongCodePoint q R → ℝ

/-- The constant point `(c, …, c)` of `(ZMod q)^R`. -/
def longCodeConstPoint {q R : ℕ} [NeZero q] (c : LongCodeValue q) :
    LongCodePoint q R :=
  fun _ => c

/-- `F` is folded: `F (x + (c, …, c)) = F x + c` for all `x` and `c`. -/
def LongCodeFolded {q R : ℕ} [NeZero q] (F : LongCodeFunc q R) : Prop :=
  ∀ x c, F (x + longCodeConstPoint (q := q) (R := R) c) = F x + c

/-- The indicator function of the fiber `F⁻¹(a)`. -/
def longCodeFiber {q R : ℕ} [NeZero q]
    (F : LongCodeFunc q R) (a : LongCodeValue q) : LongCodeRealFunc q R :=
  fun x => if F x = a then 1 else 0

/-- The action of a permutation `π` of the coordinates: `(π • x) j = x (π⁻¹ j)`. -/
def longCodePermutePoint {q R : ℕ} [NeZero q]
    (π : Equiv.Perm (Fin R)) : LongCodePoint q R → LongCodePoint q R :=
  fun x j => x (π.symm j)

@[simp] lemma longCodePermutePoint_add_const {q R : ℕ} [NeZero q]
    (π : Equiv.Perm (Fin R)) (x : LongCodePoint q R) (c : LongCodeValue q) :
    longCodePermutePoint (q := q) (R := R) π
        (x + longCodeConstPoint (q := q) (R := R) c) =
      longCodePermutePoint (q := q) (R := R) π x +
        longCodeConstPoint (q := q) (R := R) c := by
  ext j
  simp [longCodePermutePoint, longCodeConstPoint]

/-- The dictator function `x ↦ x i`: the honest long-code encoding of the label `i`. -/
def longCodeDictator {q R : ℕ} [NeZero q] (i : Fin R) : LongCodeFunc q R :=
  fun x => x i

/-- Coordinatewise `ρ`-noise kernel on `ZMod q`. -/
def longCodeCoordKernel {q : ℕ} [NeZero q]
    (ρ : ℝ) (x y : LongCodeValue q) : ℝ :=
  if y = x then ρ + (1 - ρ) / q else (1 - ρ) / q

/-- Product `ρ`-noise kernel on the `q`-ary cube. -/
def longCodeKernel {q R : ℕ} [NeZero q]
    (ρ : ℝ) (x y : LongCodePoint q R) : ℝ :=
  ∏ i, longCodeCoordKernel (q := q) ρ (x i) (y i)

/-- Noise operator attached to the product kernel. -/
def longCodeNoise {q R : ℕ} [NeZero q]
    (ρ : ℝ) (h : LongCodeRealFunc q R) : LongCodeRealFunc q R :=
  fun x => ∑ y : LongCodePoint q R, longCodeKernel (q := q) ρ x y * h y

/-- Uniform inner product on the long-code cube. -/
def longCodeInner {q R : ℕ} [NeZero q]
    (f g : LongCodeRealFunc q R) : ℝ :=
  Probability.avg (fun x : LongCodePoint q R => f x * g x)

/-- The one-cloud acceptance probability: the probability, for `x` uniform and `y` drawn from
the product `ρ`-noise kernel around `x`, that `F x = F y`. -/
def longCodeAcceptance {q R : ℕ} [NeZero q]
    (ρ : ℝ) (F : LongCodeFunc q R) : ℝ :=
  Probability.avg fun x : LongCodePoint q R =>
    ∑ y : LongCodePoint q R,
      longCodeKernel (q := q) ρ x y * if F x = F y then 1 else 0

theorem avg_congr
    {α : Type*} [Fintype α] {f g : α → ℝ}
    (hfg : ∀ x, f x = g x) :
    Probability.avg f = Probability.avg g := by
  unfold Probability.avg
  simp [hfg]

theorem avg_const
    {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    Probability.avg (fun _ : α => c) = c := by
  unfold Probability.avg
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp [Fintype.card_ne_zero]

theorem avg_equiv
    {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : α → ℝ) (g : β → ℝ) (hfg : ∀ x, f x = g (e x)) :
    Probability.avg f = Probability.avg g := by
  unfold Probability.avg
  have hsum := Fintype.sum_equiv e f g hfg
  rw [hsum]
  simp [Fintype.card_congr e]

theorem sum_avg_eq_avg_sum
    {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    ∑ a, Probability.avg (fun x => f a x) = Probability.avg (fun x => ∑ a, f a x) := by
  classical
  calc
    ∑ a, Probability.avg (fun x => f a x)
        = ∑ a, (∑ x, f a x) * (Fintype.card β : ℝ)⁻¹ := by
            simp [Probability.avg, div_eq_mul_inv]
    _ = (∑ x, ∑ a, f a x) * (Fintype.card β : ℝ)⁻¹ := by
          rw [← Finset.sum_mul]
          congr 1
          exact Finset.sum_comm
    _ = Probability.avg (fun x => ∑ a, f a x) := by
          simp [Probability.avg, div_eq_mul_inv]

theorem sum_longCodeFiber_eq_one
    {q R : ℕ} [NeZero q] (F : LongCodeFunc q R) (x : LongCodePoint q R) :
    ∑ a : LongCodeValue q, longCodeFiber F a x = 1 := by
  classical
  rw [Finset.sum_eq_single (F x)]
  · simp [longCodeFiber]
  · intro a _ ha
    simp [longCodeFiber]
    simpa [eq_comm] using ha
  · intro h
    simp at h

theorem longCodeFiber_shift
    {q R : ℕ} [NeZero q] {F : LongCodeFunc q R}
    (hF : LongCodeFolded F) (a c : LongCodeValue q) (x : LongCodePoint q R) :
    longCodeFiber F a (x + longCodeConstPoint (q := q) (R := R) c) =
      longCodeFiber F (a - c) x := by
  unfold longCodeFiber
  rw [hF]
  by_cases hxa : F x = a - c
  · have hxadd : F x + c = a := by
      calc
        F x + c = (a - c) + c := by simp [hxa]
        _ = a := by abel
    rw [ite_eq_left hxadd, ite_eq_left hxa]
  · have hxadd : F x + c ≠ a := by
      intro hEq
      apply hxa
      calc
        F x = (F x + c) - c := by abel
        _ = a - c := by simp [hEq]
    simp [hxadd, hxa]

theorem sum_longCodeCoordKernel_eq_one
    {q : ℕ} [NeZero q] (ρ : ℝ) (x : LongCodeValue q) :
    ∑ y : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y = 1 := by
  classical
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hx : x ∈ (Finset.univ : Finset (LongCodeValue q)) := by simp
  have hsplit :
      ∑ y : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y =
        (Finset.univ.erase x).sum (fun y : LongCodeValue q =>
          longCodeCoordKernel (q := q) ρ x y) +
        longCodeCoordKernel (q := q) ρ x x := by
    simp [add_comm]
  have hrest :
      ((Finset.univ.erase x).sum (fun y : LongCodeValue q =>
        longCodeCoordKernel (q := q) ρ x y)) =
        (((Finset.univ.erase x).card : ℕ) : ℝ) * ((1 - ρ) / q) := by
    calc
      ((Finset.univ.erase x).sum fun y : LongCodeValue q =>
          longCodeCoordKernel (q := q) ρ x y)
          =
        ((Finset.univ.erase x).sum fun _ : LongCodeValue q => ((1 - ρ) / q)) := by
            refine Finset.sum_congr rfl ?_
            intro y hy
            have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
            simp [longCodeCoordKernel, hyx]
      _ = (((Finset.univ.erase x).card : ℕ) : ℝ) * ((1 - ρ) / q) := by
            simp
  have hcardNat : (Finset.univ.erase x).card = q - 1 := by
    simp [ZMod.card]
  have hcard : (((Finset.univ.erase x).card : ℕ) : ℝ) = (q : ℝ) - 1 := by
    have hq_one : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_neZero q)
    calc
      (((Finset.univ.erase x).card : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcardNat
      _ = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hq_one]
        norm_num
  calc
    ∑ y : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y
        = (((Finset.univ.erase x).card : ℕ) : ℝ) * ((1 - ρ) / q) +
            longCodeCoordKernel (q := q) ρ x x := by
              rw [hsplit, hrest]
    _ = ((q : ℝ) - 1) * ((1 - ρ) / q) + longCodeCoordKernel (q := q) ρ x x := by
          rw [hcard]
    _ = 1 := by
          simp [longCodeCoordKernel]
          field_simp [hq_ne]
          ring

theorem sum_longCodeKernel_eq_one
    {q R : ℕ} [NeZero q] (ρ : ℝ) (x : LongCodePoint q R) :
    ∑ y : LongCodePoint q R, longCodeKernel (q := q) ρ x y = 1 := by
  classical
  calc
    ∑ y : LongCodePoint q R, longCodeKernel (q := q) ρ x y
        = ∏ i : Fin R, ∑ a : LongCodeValue q, longCodeCoordKernel (q := q) ρ (x i) a := by
            simpa [longCodeKernel] using
              (Finset.prod_univ_sum
                (t := fun _ : Fin R => (Finset.univ : Finset (LongCodeValue q)))
                (f := fun i a => longCodeCoordKernel (q := q) ρ (x i) a)).symm
    _ = ∏ _ : Fin R, (1 : ℝ) := by
          congr with i
          exact sum_longCodeCoordKernel_eq_one (q := q) ρ (x i)
    _ = 1 := by simp

theorem avg_longCodeFiber_eq_inv
    {q R : ℕ} [NeZero q] {F : LongCodeFunc q R}
    (hF : LongCodeFolded F) (a : LongCodeValue q) :
    Probability.avg (longCodeFiber F a) = 1 / q := by
  classical
  have hshift_sum :
      ∀ a c : LongCodeValue q,
        ∑ x : LongCodePoint q R, longCodeFiber F a x
          =
        ∑ x : LongCodePoint q R, longCodeFiber F (a - c) x := by
    intro a c
    have hperm :
        ∑ x : LongCodePoint q R,
          longCodeFiber F a (x + longCodeConstPoint (q := q) (R := R) c)
          =
        ∑ x : LongCodePoint q R, longCodeFiber F a x := by
      simpa using
        (Fintype.sum_equiv
          (Equiv.addRight (longCodeConstPoint (q := q) (R := R) c))
          (fun x : LongCodePoint q R =>
            longCodeFiber F a (x + longCodeConstPoint (q := q) (R := R) c))
          (fun x : LongCodePoint q R => longCodeFiber F a x)
          (fun _ => rfl))
    calc
      ∑ x : LongCodePoint q R, longCodeFiber F a x
          =
        ∑ x : LongCodePoint q R,
          longCodeFiber F a (x + longCodeConstPoint (q := q) (R := R) c) := by
            exact hperm.symm
      _ = ∑ x : LongCodePoint q R, longCodeFiber F (a - c) x := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            exact longCodeFiber_shift (q := q) (R := R) hF a c x
  have hall :
      ∀ a : LongCodeValue q,
        Probability.avg (longCodeFiber F a) = Probability.avg (longCodeFiber F 0) := by
    intro a
    unfold Probability.avg
    have := hshift_sum a a
    simpa using congrArg (fun t : ℝ => t / (Fintype.card (LongCodePoint q R) : ℝ)) this
  have hsum_avg :
      ∑ a : LongCodeValue q, Probability.avg (longCodeFiber F a) = 1 := by
    calc
      ∑ a : LongCodeValue q, Probability.avg (longCodeFiber F a)
          = Probability.avg (fun x : LongCodePoint q R =>
              ∑ a : LongCodeValue q, longCodeFiber F a x) := by
              simpa using
                sum_avg_eq_avg_sum
                  (f := fun a (x : LongCodePoint q R) => longCodeFiber F a x)
      _ = Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
            apply avg_congr
            intro x
            exact sum_longCodeFiber_eq_one (q := q) (R := R) F x
      _ = 1 := by
            have hcard_pos_nat : 0 < Fintype.card (LongCodePoint q R) := by
              exact Fintype.card_pos_iff.mpr inferInstance
            have hcard_pos : (0 : ℝ) < Fintype.card (LongCodePoint q R) := by
              exact_mod_cast hcard_pos_nat
            have hcard_ne : (Fintype.card (LongCodePoint q R) : ℝ) ≠ 0 := ne_of_gt hcard_pos
            unfold Probability.avg
            rw [show (∑ x : LongCodePoint q R, (1 : ℝ)) =
              (Fintype.card (LongCodePoint q R) : ℝ) by simp]
            field_simp [hcard_ne]
  have hconst :
      (q : ℝ) * Probability.avg (longCodeFiber F 0) = 1 := by
    calc
      (q : ℝ) * Probability.avg (longCodeFiber F 0)
          = ∑ a : LongCodeValue q, Probability.avg (longCodeFiber F a) := by
              simp [hall, ZMod.card]
      _ = 1 := hsum_avg
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  apply (eq_div_iff hq_ne).2
  calc
    Probability.avg (longCodeFiber F a) * q = Probability.avg (longCodeFiber F 0) * q := by
      simp [hall a]
    _ = 1 := by
      simpa [mul_comm] using hconst

theorem longCodeEqIndicator_eq_sum_fibers
    {q R : ℕ} [NeZero q] (F : LongCodeFunc q R)
    (x y : LongCodePoint q R) :
    (if F x = F y then 1 else 0 : ℝ)
      =
    ∑ a : LongCodeValue q, longCodeFiber F a x * longCodeFiber F a y := by
  classical
  by_cases hxy : F x = F y
  · rw [ite_eq_left hxy]
    rw [Finset.sum_eq_single (F x)]
    · simp [longCodeFiber, hxy]
    · intro a _ ha
      by_cases hya : F y = a
      · exfalso
        apply ha
        calc
          a = F y := hya.symm
          _ = F x := hxy.symm
      · simp [longCodeFiber, hya]
    · intro h
      simp at h
  · rw [ite_eq_right hxy]
    rw [Finset.sum_eq_zero]
    intro a _
    by_cases hxa : F x = a
    · have hya : F y ≠ a := by
        intro hya
        apply hxy
        simp [hxa, hya]
      simp [longCodeFiber, hxa, hya]
    · simp [longCodeFiber, hxa]

/-- The acceptance probability is the sum over values `a` of the noise stabilities
`⟨1_{F = a}, T_ρ 1_{F = a}⟩` of the fiber indicators. -/
theorem longCodeAcceptance_eq_sum_inner_fiber_noise
    {q R : ℕ} [NeZero q] (ρ : ℝ) (F : LongCodeFunc q R) :
    longCodeAcceptance (q := q) (R := R) ρ F
      =
    ∑ a : LongCodeValue q,
      longCodeInner (q := q) (R := R) (longCodeFiber F a)
        (longCodeNoise (q := q) (R := R) ρ (longCodeFiber F a)) := by
  classical
  unfold longCodeAcceptance longCodeInner longCodeNoise
  calc
    longCodeAcceptance (q := q) (R := R) ρ F
        =
      Probability.avg (fun x : LongCodePoint q R =>
        ∑ a : LongCodeValue q,
          longCodeFiber F a x *
            longCodeNoise (q := q) (R := R) ρ (longCodeFiber F a) x) := by
            apply avg_congr
            intro x
            calc
              ∑ y : LongCodePoint q R,
                  longCodeKernel (q := q) ρ x y * (if F x = F y then 1 else 0 : ℝ)
                  =
                ∑ y : LongCodePoint q R,
                  longCodeKernel (q := q) ρ x y *
                    ∑ a : LongCodeValue q, longCodeFiber F a x * longCodeFiber F a y := by
                      refine Finset.sum_congr rfl ?_
                      intro y hy
                      rw [longCodeEqIndicator_eq_sum_fibers]
              _ =
                ∑ a : LongCodeValue q,
                  longCodeFiber F a x *
                    ∑ y : LongCodePoint q R,
                      longCodeKernel (q := q) ρ x y * longCodeFiber F a y := by
                        calc
                          ∑ y : LongCodePoint q R,
                              longCodeKernel (q := q) ρ x y *
                                ∑ a : LongCodeValue q, longCodeFiber F a x * longCodeFiber F a y
                              =
                            ∑ y : LongCodePoint q R,
                              ∑ a : LongCodeValue q,
                                longCodeKernel (q := q) ρ x y *
                                  (longCodeFiber F a x * longCodeFiber F a y) := by
                                    refine Finset.sum_congr rfl ?_
                                    intro y hy
                                    rw [Finset.mul_sum]
                          _ =
                            ∑ a : LongCodeValue q,
                              ∑ y : LongCodePoint q R,
                                longCodeKernel (q := q) ρ x y *
                                  (longCodeFiber F a x * longCodeFiber F a y) := by
                                    rw [Finset.sum_comm]
                          _ =
                            ∑ a : LongCodeValue q,
                              longCodeFiber F a x *
                                ∑ y : LongCodePoint q R,
                                  longCodeKernel (q := q) ρ x y * longCodeFiber F a y := by
                                    refine Finset.sum_congr rfl ?_
                                    intro a ha
                                    calc
                                      ∑ y : LongCodePoint q R,
                                          longCodeKernel (q := q) ρ x y *
                                            (longCodeFiber F a x * longCodeFiber F a y)
                                          =
                                        ∑ y : LongCodePoint q R,
                                          longCodeFiber F a x *
                                            (longCodeKernel (q := q) ρ x y * longCodeFiber F a y) := by
                                              refine Finset.sum_congr rfl ?_
                                              intro y hy
                                              ring
                                      _ =
                                        longCodeFiber F a x *
                                          ∑ y : LongCodePoint q R,
                                            longCodeKernel (q := q) ρ x y * longCodeFiber F a y := by
                                              rw [Finset.mul_sum]
              _ = ∑ a : LongCodeValue q,
                    longCodeFiber F a x *
                      longCodeNoise (q := q) (R := R) ρ (longCodeFiber F a) x := by
                        rfl
    _ = ∑ a : LongCodeValue q,
          longCodeInner (q := q) (R := R) (longCodeFiber F a)
            (longCodeNoise (q := q) (R := R) ρ (longCodeFiber F a)) := by
            symm
            simpa [longCodeInner] using
              sum_avg_eq_avg_sum
                (f := fun a (x : LongCodePoint q R) =>
                  longCodeFiber F a x *
                    longCodeNoise (q := q) (R := R) ρ (longCodeFiber F a) x)

/-- Dictators are folded. -/
theorem longCodeDictator_folded
    {q R : ℕ} [NeZero q] (i : Fin R) :
    LongCodeFolded (q := q) (R := R) (longCodeDictator (q := q) (R := R) i) := by
  intro x c
  simp [longCodeDictator, longCodeConstPoint]

/-- Dictators are covariant under coordinate permutations. -/
theorem longCodeDictator_covariant
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R)) (i : Fin R)
    (x : LongCodePoint q R) :
    longCodeDictator (q := q) (R := R) (π i) (longCodePermutePoint (q := q) (R := R) π x)
      =
    longCodeDictator (q := q) (R := R) i x := by
  simp [longCodeDictator, longCodePermutePoint]

theorem sum_longCodeKernel_mul_singleFiber
    {q R : ℕ} [NeZero q] (ρ : ℝ) (x : LongCodePoint q R)
    (i : Fin R) (a : LongCodeValue q) :
    ∑ y : LongCodePoint q R,
      longCodeKernel (q := q) (R := R) ρ x y *
        (if y i = a then 1 else 0 : ℝ)
      =
    longCodeCoordKernel (q := q) ρ (x i) a := by
  classical
  have hpoint :
      ∀ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) ρ x y *
          (if y i = a then 1 else 0 : ℝ)
          =
        ∏ j : Fin R,
          if j = i then
            longCodeCoordKernel (q := q) ρ (x j) (y j) * (if y j = a then 1 else 0 : ℝ)
          else
                longCodeCoordKernel (q := q) ρ (x j) (y j) := by
    intro y
    by_cases hya : y i = a
    · calc
        longCodeKernel (q := q) (R := R) ρ x y * (if y i = a then 1 else 0 : ℝ)
            = ∏ j : Fin R, longCodeCoordKernel (q := q) ρ (x j) (y j) := by
                simp [longCodeKernel, hya]
        _ = ∏ j : Fin R,
              if j = i then
                longCodeCoordKernel (q := q) ρ (x j) (y j) * (if y j = a then 1 else 0 : ℝ)
              else
                longCodeCoordKernel (q := q) ρ (x j) (y j) := by
                  refine Finset.prod_congr rfl ?_
                  intro j hj
                  by_cases hji : j = i
                  · subst hji
                    simp [hya]
                  · simp [hji]
    · have hz :
          (∏ j : Fin R,
              if j = i then
                longCodeCoordKernel (q := q) ρ (x j) (y j) * (if y j = a then 1 else 0 : ℝ)
              else
                longCodeCoordKernel (q := q) ρ (x j) (y j)) = 0 := by
        rw [Finset.prod_eq_zero_iff]
        exact ⟨i, by simp, by simp [hya]⟩
      calc
        longCodeKernel (q := q) (R := R) ρ x y * (if y i = a then 1 else 0 : ℝ) = 0 := by
          simp [longCodeKernel, hya]
        _ = ∏ j : Fin R,
              if j = i then
                longCodeCoordKernel (q := q) ρ (x j) (y j) * (if y j = a then 1 else 0 : ℝ)
              else
                longCodeCoordKernel (q := q) ρ (x j) (y j) := by
                  symm
                  exact hz
  calc
    ∑ y : LongCodePoint q R,
      longCodeKernel (q := q) (R := R) ρ x y *
        (if y i = a then 1 else 0 : ℝ)
        =
      ∑ y : LongCodePoint q R,
        ∏ j : Fin R,
          if j = i then
            longCodeCoordKernel (q := q) ρ (x j) (y j) * (if y j = a then 1 else 0 : ℝ)
          else
            longCodeCoordKernel (q := q) ρ (x j) (y j) := by
            refine Finset.sum_congr rfl ?_
            intro y hy
            exact hpoint y
    _ =
      ∏ j : Fin R,
        ∑ b : LongCodeValue q,
          if j = i then
            longCodeCoordKernel (q := q) ρ (x j) b * (if b = a then 1 else 0 : ℝ)
          else
            longCodeCoordKernel (q := q) ρ (x j) b := by
            simpa using
              (Finset.prod_univ_sum
                (t := fun _ : Fin R => (Finset.univ : Finset (LongCodeValue q)))
                (f := fun j b =>
                  if j = i then
                    longCodeCoordKernel (q := q) ρ (x j) b * (if b = a then 1 else 0 : ℝ)
                  else
                    longCodeCoordKernel (q := q) ρ (x j) b)).symm
    _ =
      ∏ j : Fin R, (if j = i then longCodeCoordKernel (q := q) ρ (x j) a else 1) := by
          refine Finset.prod_congr rfl ?_
          intro j hj
          by_cases hji : j = i
          · subst hji
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba
              simp [hba]
            · intro h
              simp at h
          · simp [hji, sum_longCodeCoordKernel_eq_one]
    _ = longCodeCoordKernel (q := q) ρ (x i) a := by
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hji
            simp [hji]
          · simp

/-- A dictator passes the one-cloud test with probability `ρ + (1 - ρ) / q`. -/
theorem longCodeAcceptance_dictator_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (i : Fin R) :
    longCodeAcceptance (q := q) (R := R) ρ (longCodeDictator (q := q) (R := R) i)
      =
    ρ + (1 - ρ) / q := by
  classical
  unfold longCodeAcceptance Probability.avg
  calc
    (∑ x : LongCodePoint q R,
      ∑ y : LongCodePoint q R,
        longCodeKernel (q := q) ρ x y *
          if longCodeDictator (q := q) (R := R) i x =
              longCodeDictator (q := q) (R := R) i y then 1 else 0) /
        (Fintype.card (LongCodePoint q R) : ℝ)
        =
      (∑ x : LongCodePoint q R,
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) ρ x y * (if y i = x i then 1 else 0 : ℝ)) /
        (Fintype.card (LongCodePoint q R) : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro x hx
          refine Finset.sum_congr rfl ?_
          intro y hy
          by_cases hxy : x i = y i <;> simp [longCodeDictator, eq_comm, hxy]
    _ =
      (∑ x : LongCodePoint q R,
        longCodeCoordKernel (q := q) ρ (x i) (x i)) /
        (Fintype.card (LongCodePoint q R) : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro x hx
          simpa using sum_longCodeKernel_mul_singleFiber (q := q) (R := R) ρ x i (x i)
    _ = ρ + (1 - ρ) / q := by
          have hsum :
              (∑ x : LongCodePoint q R, longCodeCoordKernel (q := q) ρ (x i) (x i))
                =
              ∑ x : LongCodePoint q R, (ρ + (1 - ρ) / q) := by
                refine Finset.sum_congr rfl ?_
                intro x hx
                simp [longCodeCoordKernel]
          rw [hsum]
          have hq_pos : (0 : ℝ) < q := by
            exact_mod_cast Nat.pos_of_neZero q
          have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
          have hpow_ne : ((q : ℝ) ^ R) ≠ 0 := pow_ne_zero R hq_ne
          simp [LongCodePoint, ZMod.card]
          field_simp [hpow_ne, hq_ne]

end

end
end UniqueGames
