import Grassmann.Graph.Interval
import Grassmann.Graph.NeighborChart

/-!
# The stay probability of the interval subgraph factorizes

Khot, Minzer and Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), Section 1, compute the expansion of the interval subgraph `Gr_{k,ℓ}[A,B]` of
Definition 1.6 by observing that a random neighbour `L' = T ⊕ Span(x)` of a vertex `L` of the
interval stays in the interval exactly when `A ⊆ T` and `x ∈ B`, and that these two events are
independent with probabilities `2^{-a}` and `2^{-b}` "up to an error `O(2^{-ℓ})`".

In the chart `(b, y)` of a neighbour, `grNeighborSubmodule L b y = ker b ⊕ Span(y)`, both
conditions are literal: `A ⊆ T` becomes `A ≤ ker b` and `x ∈ B` becomes `y ∈ B`. The exact stay
probability is `grStayProb` (`sum_grChart_stay_eq`), and the two bounds of Fact 1.7
(`grStayProb_le_inv_two_pow`, `inv_two_pow_mul_le_grStayProb`) make the paper's `2^{-(a+b)}`
and its error term precise.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-! ## Real powers of two

Elementary comparisons of powers of two in `ℝ`, used by the two bounds below.
-/

theorem one_le_two_pow_real (n : ℕ) : (1 : ℝ) ≤ 2 ^ n :=
  one_le_pow₀ (by norm_num)

theorem one_lt_two_pow_real {n : ℕ} (hn : 0 < n) : (1 : ℝ) < 2 ^ n :=
  one_lt_pow₀ (by norm_num) (by omega)

theorem two_pow_lt_two_pow_real {m n : ℕ} (h : m < n) : (2 : ℝ) ^ m < 2 ^ n :=
  pow_lt_pow_right₀ (by norm_num) h

theorem two_pow_sub_one_pos {n : ℕ} (hn : 0 < n) : (0 : ℝ) < 2 ^ n - 1 := by
  have := one_lt_two_pow_real hn
  linarith

theorem two_pow_sub_two_pow_pos {m n : ℕ} (h : m < n) : (0 : ℝ) < 2 ^ n - 2 ^ m := by
  have := two_pow_lt_two_pow_real h
  linarith

/-! ## The exact stay probability -/

/-- **The exact stay probability of the Definition 1.6 sampler.**  Here `a = dim A`,
`b = codim B`, and `k` is the ambient dimension; the paper's `2^{-(a+b)}` is this quantity
with the `±1` and `±2^ell` corrections dropped. -/
def grStayProb (a b ell k : ℕ) : ℝ :=
  (((2 : ℝ) ^ (ell - a) - 1) / ((2 : ℝ) ^ ell - 1)) *
    (((2 : ℝ) ^ (k - b) - 2 ^ ell) / ((2 : ℝ) ^ k - 2 ^ ell))

/-! ### The hyperplane factor

The probability that the random hyperplane `T ⊆ L` contains `A`, exactly
`(2^t - 1) / (2^(a+t) - 1)` with `ell = a + t`.
-/

theorem stay_hyperplane_le (a : ℕ) {t : ℕ} (ht : 0 < t) :
    ((2 : ℝ) ^ t - 1) / ((2 : ℝ) ^ (a + t) - 1) ≤ ((2 : ℝ) ^ a)⁻¹ := by
  have hat : (0 : ℝ) < 2 ^ (a + t) - 1 := two_pow_sub_one_pos (by omega)
  have hapos : (0 : ℝ) < 2 ^ a := by positivity
  have ha : (1 : ℝ) ≤ 2 ^ a := one_le_two_pow_real a
  have hsplit : (2 : ℝ) ^ (a + t) = 2 ^ a * 2 ^ t := pow_add 2 a t
  have hexpand : ((2 : ℝ) ^ t - 1) * 2 ^ a = 2 ^ (a + t) - 2 ^ a := by
    rw [hsplit]; ring
  rw [inv_eq_one_div, div_le_div_iff₀ hat hapos, hexpand, one_mul]
  linarith

theorem le_stay_hyperplane (a : ℕ) {t : ℕ} (ht : 0 < t) :
    ((2 : ℝ) ^ a)⁻¹ * (1 - ((2 : ℝ) ^ t)⁻¹) ≤ ((2 : ℝ) ^ t - 1) / ((2 : ℝ) ^ (a + t) - 1) := by
  have hat : (0 : ℝ) < 2 ^ (a + t) - 1 := two_pow_sub_one_pos (by omega)
  have hnum : (0 : ℝ) ≤ 2 ^ t - 1 := le_of_lt (two_pow_sub_one_pos ht)
  have hkey : ((2 : ℝ) ^ a)⁻¹ * (1 - ((2 : ℝ) ^ t)⁻¹) =
      ((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ (a + t) := by
    rw [pow_add]
    have h1 : (2 : ℝ) ^ a ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
    field_simp
  rw [hkey]
  gcongr
  linarith

/-! ### The point factor

The probability that the random point `x ∉ L` lies in `B`, exactly
`(2^(ell+s) - 2^ell) / (2^(b+ell+s) - 2^ell)` with `finrank B = ell + s` and
`k = b + ell + s`.
-/

theorem stay_point_le (b ell : ℕ) {s : ℕ} (hs : 0 < s) :
    ((2 : ℝ) ^ (ell + s) - 2 ^ ell) / ((2 : ℝ) ^ (b + ell + s) - 2 ^ ell) ≤
      ((2 : ℝ) ^ b)⁻¹ := by
  have hden : (0 : ℝ) < 2 ^ (b + ell + s) - 2 ^ ell := two_pow_sub_two_pow_pos (by omega)
  have hbpos : (0 : ℝ) < 2 ^ b := by positivity
  have hle : (2 : ℝ) ^ ell ≤ 2 ^ (b + ell) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (2 : ℝ) ^ (b + ell + s) = 2 ^ b * 2 ^ (ell + s) := by
    rw [← pow_add, add_assoc]
  have h2 : (2 : ℝ) ^ (b + ell) = 2 ^ b * 2 ^ ell := pow_add 2 b ell
  have hexpand : ((2 : ℝ) ^ (ell + s) - 2 ^ ell) * 2 ^ b = 2 ^ (b + ell + s) - 2 ^ (b + ell) := by
    rw [h1, h2]; ring
  rw [inv_eq_one_div, div_le_div_iff₀ hden hbpos, hexpand, one_mul]
  linarith

theorem le_stay_point (b ell : ℕ) {s : ℕ} (hs : 0 < s) :
    ((2 : ℝ) ^ b)⁻¹ * (1 - ((2 : ℝ) ^ s)⁻¹) ≤
      ((2 : ℝ) ^ (ell + s) - 2 ^ ell) / ((2 : ℝ) ^ (b + ell + s) - 2 ^ ell) := by
  have hden : (0 : ℝ) < 2 ^ (b + ell + s) - 2 ^ ell := two_pow_sub_two_pow_pos (by omega)
  have hnum : (0 : ℝ) ≤ 2 ^ (ell + s) - 2 ^ ell :=
    le_of_lt (two_pow_sub_two_pow_pos (by omega))
  have hkey : ((2 : ℝ) ^ b)⁻¹ * (1 - ((2 : ℝ) ^ s)⁻¹) =
      ((2 : ℝ) ^ (ell + s) - 2 ^ ell) / (2 : ℝ) ^ (b + ell + s) := by
    have e1 : (2 : ℝ) ^ (ell + s) = 2 ^ ell * 2 ^ s := pow_add 2 ell s
    have e2 : (2 : ℝ) ^ (b + ell + s) = 2 ^ b * (2 ^ ell * 2 ^ s) := by
      rw [show b + ell + s = b + (ell + s) by omega, pow_add, e1]
    have h1 : (2 : ℝ) ^ b ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ ell ≠ 0 := by positivity
    rw [e1, e2]
    field_simp
  rw [hkey]
  gcongr
  have : (0 : ℝ) < 2 ^ ell := by positivity
  linarith

/-! ### The two bounds of Fact 1.7 -/

/-- The stay probability is at most `2^{-(a+b)}`, with no error term.  The paper states
equality up to `O(2^{-ℓ})`; this upper bound is the direction Fact 1.7 needs. -/
theorem grStayProb_le_inv_two_pow {a b t s : ℕ} (hell : ell = a + t) (hs : 0 < t)
    (hk : 0 < s) :
    grStayProb a b ell (b + ell + s) ≤ ((2 : ℝ) ^ (a + b))⁻¹ := by
  subst hell
  have hea : a + t - a = t := by omega
  have heb : b + (a + t) + s - b = a + t + s := by omega
  have hden2 : (0 : ℝ) < 2 ^ (b + (a + t) + s) - 2 ^ (a + t) :=
    two_pow_sub_two_pow_pos (by omega)
  have hnum2 : (0 : ℝ) ≤ 2 ^ (a + t + s) - 2 ^ (a + t) :=
    le_of_lt (two_pow_sub_two_pow_pos (by omega))
  have hrhs : ((2 : ℝ) ^ (a + b))⁻¹ = ((2 : ℝ) ^ a)⁻¹ * ((2 : ℝ) ^ b)⁻¹ := by
    rw [pow_add, mul_inv]
  rw [grStayProb, hea, heb, hrhs]
  exact mul_le_mul (stay_hyperplane_le a hs) (stay_point_le b (a + t) hk)
    (div_nonneg hnum2 (le_of_lt hden2)) (by positivity)

/-- The stay probability is at least the paper's `2^{-(a+b)}` up to the two multiplicative
error factors that the paper writes as `O(2^{-ℓ})`. -/
theorem inv_two_pow_mul_le_grStayProb {a b t s : ℕ} (hell : ell = a + t) (hs : 0 < t)
    (hk : 0 < s) :
    ((2 : ℝ) ^ (a + b))⁻¹ * (1 - ((2 : ℝ) ^ t)⁻¹) * (1 - ((2 : ℝ) ^ s)⁻¹) ≤
      grStayProb a b ell (b + ell + s) := by
  subst hell
  have hea : a + t - a = t := by omega
  have heb : b + (a + t) + s - b = a + t + s := by omega
  have hf2 : (0 : ℝ) ≤ 1 - ((2 : ℝ) ^ s)⁻¹ := by
    have hpos : (0 : ℝ) < 2 ^ s := by positivity
    have := one_lt_two_pow_real hk
    have hinv : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hpos]
      linarith
    linarith
  have hprod : ((2 : ℝ) ^ (a + b))⁻¹ * (1 - ((2 : ℝ) ^ t)⁻¹) * (1 - ((2 : ℝ) ^ s)⁻¹) =
      (((2 : ℝ) ^ a)⁻¹ * (1 - ((2 : ℝ) ^ t)⁻¹)) * (((2 : ℝ) ^ b)⁻¹ * (1 - ((2 : ℝ) ^ s)⁻¹)) := by
    rw [pow_add, mul_inv]
    ring
  rw [grStayProb, hea, heb, hprod]
  refine mul_le_mul (le_stay_hyperplane a hs) (le_stay_point b (a + t) hk)
    (mul_nonneg (by positivity) hf2) ?_
  exact div_nonneg (le_of_lt (two_pow_sub_one_pos hs))
    (le_of_lt (two_pow_sub_one_pos (by omega)))

/-! ## The factorized chart count -/

section Sampler

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **The Definition 1.6 stay condition, factorized.**  A charted neighbour of a vertex of
the interval stays in the interval exactly when the hyperplane contains `A` and the point
lies in `B`. -/
theorem grNeighborVertex_mem_grSlice_iff {A B : Submodule F2 V} {L : GrVertex ell V}
    (hA : A ≤ (L : Submodule F2 V)) (hB : (L : Submodule F2 V) ≤ B)
    {b : (L : Submodule F2 V) →ₗ[F2] F2} (hb : b ≠ 0) {y : V}
    (hy : y ∉ (L : Submodule F2 V)) :
    grNeighborVertex L b hy ∈ grSlice ell A B ↔
      (A ≤ Submodule.map (L : Submodule F2 V).subtype (LinearMap.ker b)) ∧ y ∈ B := by
  rw [mem_grSlice, grNeighborVertex_coe, le_grNeighborSubmodule_iff b hy hA,
    grNeighborSubmodule_le_iff hb hB]

/-- The charts of `L` that stay inside `Gr[A,B]` are in bijection with the product of the
admissible functionals (`A ≤ ker b`) and the admissible points (`y ∈ B`, `y ∉ L`).  This is the
independence the paper asserts. -/
def grChartStayEquiv {A B : Submodule F2 V} {L : GrVertex ell V}
    (hA : A ≤ (L : Submodule F2 V)) (hB : (L : Submodule F2 V) ≤ B) :
    { p : GrChart L // p.vertex ∈ grSlice ell A B } ≃
      { b : (L : Submodule F2 V) →ₗ[F2] F2 //
          b ≠ 0 ∧ A ≤ Submodule.map (L : Submodule F2 V).subtype (LinearMap.ker b) } ×
        { y : V // y ∉ (L : Submodule F2 V) ∧ y ∈ B } where
  toFun p :=
    (⟨p.1.beta, p.1.beta_ne_zero,
        ((grNeighborVertex_mem_grSlice_iff hA hB p.1.beta_ne_zero p.1.point_notMem).1 p.2).1⟩,
      ⟨p.1.point, p.1.point_notMem,
        ((grNeighborVertex_mem_grSlice_iff hA hB p.1.beta_ne_zero p.1.point_notMem).1 p.2).2⟩)
  invFun q :=
    ⟨⟨(q.1.1, q.2.1), q.1.2.1, q.2.2.1⟩,
      (grNeighborVertex_mem_grSlice_iff hA hB q.1.2.1 q.2.2.1).2 ⟨q.1.2.2, q.2.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Splitting a finite type along a predicate, in `Nat.card` form. -/
theorem card_not_add_card {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card { x : α // ¬ p x } + Nat.card { x : α // p x } = Nat.card α := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum] at h
  omega

omit [DecidableEq V] in
/-- The points of `B` outside `L`, counted without truncated subtraction. -/
theorem card_notMem_mem_add {L B : Submodule F2 V} (hLB : L ≤ B) :
    Nat.card { y : V // y ∉ L ∧ y ∈ B } + 2 ^ Module.finrank F2 L =
      2 ^ Module.finrank F2 B := by
  classical
  have e : { y : V // y ∉ L ∧ y ∈ B } ≃
      { z : B // ¬ (z ∈ Submodule.comap B.subtype L) } :=
    { toFun := fun y => ⟨⟨y.1, y.2.2⟩, fun h => y.2.1 h⟩
      invFun := fun z => ⟨z.1.1, z.2, z.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hL : Nat.card { z : B // z ∈ Submodule.comap B.subtype L } =
      2 ^ Module.finrank F2 L := by
    rw [show Nat.card { z : B // z ∈ Submodule.comap B.subtype L } =
        Nat.card (Submodule.comap B.subtype L) from rfl, card_eq_two_pow_finrank]
    congr 1
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hLB)
  have hB : Nat.card B = 2 ^ Module.finrank F2 B := card_eq_two_pow_finrank
  have hsplit := card_not_add_card (α := B) (fun z => z ∈ Submodule.comap B.subtype L)
  rw [Nat.card_congr e]
  omega

omit [DecidableEq V] in
/-- The number of charts of `L` that stay inside `Gr[A,B]`, written with `ell = a + t` and
`finrank B = ell + s`. -/
theorem card_grChart_stay_eq {A B : Submodule F2 V} {L : GrVertex ell V}
    (hA : A ≤ (L : Submodule F2 V)) (hB : (L : Submodule F2 V) ≤ B)
    {a t s : ℕ} (ha : Module.finrank F2 A = a) (hell : ell = a + t)
    (hBrank : Module.finrank F2 B = ell + s) :
    (Finset.univ.filter fun p : GrChart L => p.vertex ∈ grSlice ell A B).card =
      (2 ^ t - 1) * (2 ^ (ell + s) - 2 ^ ell) := by
  classical
  have hfilter : (Finset.univ.filter fun p : GrChart L => p.vertex ∈ grSlice ell A B).card =
      Nat.card { p : GrChart L // p.vertex ∈ grSlice ell A B } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpoints := card_notMem_mem_add hB
  rw [L.2, hBrank] at hpoints
  rw [hfilter, Nat.card_congr (grChartStayEquiv hA hB), Nat.card_prod,
    card_nonzero_dual_annihilating hA ha (by rw [L.2, hell])]
  congr 1
  omega

omit [DecidableEq V] in
/-- **Conditional uniformity of the Definition 1.6 sampler.**  The chart count of
`card_grChart_stay_eq`, expressed as the exact probability `grStayProb`. -/
theorem sum_grChart_stay_eq {A B : Submodule F2 V} {L : GrVertex ell V}
    (hA : A ≤ (L : Submodule F2 V)) (hB : (L : Submodule F2 V) ≤ B)
    {a b t s m : ℕ} (ha : Module.finrank F2 A = a) (hell : ell = a + t)
    (hBrank : Module.finrank F2 B = ell + s) (hb : submoduleCodim B = b)
    (hk : Module.finrank F2 V = ell + m) :
    ((Finset.univ.filter fun p : GrChart L => p.vertex ∈ grSlice ell A B).card : ℝ) =
      grStayProb a b ell (ell + m) * (Fintype.card (GrChart L) : ℝ) := by
  classical
  have hsm : s ≤ m := by
    have := Submodule.finrank_le B
    omega
  have hbm : b = m - s := by
    rw [← hb, submoduleCodim, hk, hBrank]
    omega
  have hea : ell - a = t := by omega
  have heb : ell + m - b = ell + s := by omega
  rw [card_grChart_stay_eq hA hB ha hell hBrank, card_grChart hk L, grStayProb, hea, heb]
  have hp1 : (1 : ℝ) ≤ 2 ^ t := one_le_two_pow_real t
  have hp2 : (1 : ℝ) ≤ 2 ^ ell := one_le_two_pow_real ell
  have hp3 : (2 : ℝ) ^ ell ≤ 2 ^ (ell + s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp4 : (2 : ℝ) ^ ell ≤ 2 ^ (ell + m) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hn1 : (1 : ℕ) ≤ 2 ^ t := Nat.one_le_two_pow
  have hn2 : (1 : ℕ) ≤ 2 ^ ell := Nat.one_le_two_pow
  have hn3 : (2 : ℕ) ^ ell ≤ 2 ^ (ell + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn4 : (2 : ℕ) ^ ell ≤ 2 ^ (ell + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  push_cast [Nat.cast_sub hn1, Nat.cast_sub hn2, Nat.cast_sub hn3, Nat.cast_sub hn4]
  rcases Nat.eq_zero_or_pos ell with hell0 | hellpos
  · have ht0 : (2 : ℝ) ^ t - 1 = 0 := by
      rw [show t = 0 by omega]
      norm_num
    rw [ht0]
    ring
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hs0 : (2 : ℝ) ^ (ell + s) - 2 ^ ell = 0 := by
      rw [show s = 0 by omega, Nat.add_zero]
      ring
    rw [hs0]
    ring
  have hd1 : (2 : ℝ) ^ ell - 1 ≠ 0 := ne_of_gt (two_pow_sub_one_pos hellpos)
  have hd2 : (2 : ℝ) ^ (ell + m) - 2 ^ ell ≠ 0 :=
    ne_of_gt (two_pow_sub_two_pow_pos (by omega))
  field_simp

end Sampler

end Grassmann
