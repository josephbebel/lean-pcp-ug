import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Two

/-!
# Quasirandom bipartite patterns of prescribed density — the single-block field kernel

This file is a *polynomial-size* variant of `Boolean.Regularity.Quasirandom`.  Both files supply
the same combinatorial ingredient — an explicit family of `0/1` bipartite patterns of prescribed
density that are close, in **cut norm**, to the constant pattern of the same density — but they
differ in the size of the pattern.

`Boolean.Regularity.Quasirandom` puts the `L` independent bilinear forms on a *product* of `L`
copies of `Fin r → Bool`, so the vertex set has `(2 ^ r) ^ L = 2 ^ (r · L)` elements: with `r` and
`L` both `Θ(log n)` this is quasipolynomial in the instance size.  Here the `L` forms live on a
**single** finite field `F` of characteristic two, so the vertex set has `|F|` elements and `|F|`
alone buys the error:

    relative cut-norm error ≤ 2 ^ L / √|F| .

Since `2 ^ L` and `1 / θ` are polynomial in the instance size, so is the `|F|` one needs.

## The construction

Fix a `FieldKernel L`: a finite field `F` of characteristic two, a nonzero additive functional
`phi : F → Bool`, and `alpha : Fin L → F` whose nonempty subset sums are nonzero (e.g. the first
`L` vectors of a `ZMod 2`-basis).  Put

* `chi u = (-1) ^ phi u` — a real character: `chi (u + v) = chi u * chi v`, `|chi u| = 1`,
  and `∑ u, chi u = 0`;
* `alphaS S = ∑ j ∈ S, alpha j`, so `alphaS S ≠ 0` whenever `S` is nonempty;
* `ker S a b = chi (a * alphaS S * b)`, which factors as `∏ j ∈ S, chi (a * alpha j * b)`.

The level-`j` bits are `bits a b j = phi (a * alpha j * b)`, and for a set `D` of bit patterns the
bipartite pattern is `ind D a b = if bits a b ∈ D then 1 else 0`, of density `D.card / 2 ^ L`.

## The main results

* `sq_bilinear_ker_le` — the cut-norm decay of a single nonempty character:
  `(∑ a, ∑ b, x a * y b * ker S a b) ^ 2 ≤ |F| ^ 3` for `|x| , |y| ≤ 1`.
* `abs_sum_ind_sub_density_le` — the cut-norm statement for `ind D`, with error
  `2 ^ L * |F| ^ 2 / √|F|`.
* `abs_card_ind_sub_le` — the `x = y = 1` specialization, controlling the number of edges.
* `exists_fieldKernel` — for every `L ≤ k` with `0 < k` there is a `FieldKernel L` of cardinality
  exactly `2 ^ k`, built from `GaloisField 2 k`.

Everything is elementary: orthogonality of additive characters, Cauchy–Schwarz, and counting.
-/

namespace Boolean.QuasirandomField

open scoped BigOperators

noncomputable section

/-! ## The data -/

/-- The data of a single-block quasirandom kernel with `L` levels: a finite field of
characteristic two, a nonzero additive `Bool`-valued functional, and `L` elements whose nonempty
subset sums are nonzero. -/
structure FieldKernel (L : ℕ) where
  /-- The underlying field. -/
  Carrier : Type
  [fieldInst : Field Carrier]
  [fintypeInst : Fintype Carrier]
  [decEqInst : DecidableEq Carrier]
  /-- The field has characteristic two. -/
  add_self : ∀ x : Carrier, x + x = 0
  /-- A `Bool`-valued additive functional; `phi u = true` means "`chi u = -1`". -/
  phi : Carrier → Bool
  /-- `phi` is additive. -/
  phi_add : ∀ u v : Carrier, phi (u + v) = (phi u != phi v)
  /-- `phi` is not identically zero. -/
  phi_nontrivial : ∃ u : Carrier, phi u = true
  /-- The `L` levels. -/
  alpha : Fin L → Carrier
  /-- Any nonempty subset sum of the levels is nonzero (`ZMod 2`-linear independence). -/
  alpha_sum_ne_zero : ∀ S : Finset (Fin L), S.Nonempty → ∑ j ∈ S, alpha j ≠ 0

attribute [instance] FieldKernel.fieldInst FieldKernel.fintypeInst FieldKernel.decEqInst

variable {L : ℕ}

/-- The number of vertices on each side, as a real number. -/
def fieldCard (κ : FieldKernel L) : ℝ := (Fintype.card κ.Carrier : ℝ)

lemma fieldCard_pos (κ : FieldKernel L) : 0 < fieldCard κ := by
  have h : 0 < Fintype.card κ.Carrier := Fintype.card_pos
  rw [fieldCard]
  exact_mod_cast h

lemma fieldCard_nonneg (κ : FieldKernel L) : 0 ≤ fieldCard κ := (fieldCard_pos κ).le

lemma sum_const_field (κ : FieldKernel L) (c : ℝ) :
    ∑ _a : κ.Carrier, c = fieldCard κ * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, fieldCard]

/-- `sum_const_field` phrased with `Fintype.card`. -/
lemma sum_const_card (κ : FieldKernel L) (c : ℝ) :
    ∑ _a : κ.Carrier, c = (Fintype.card κ.Carrier : ℝ) * c := sum_const_field κ c

/-- The field is nonempty, so its cardinality is a positive real. -/
lemma card_pos_real (κ : FieldKernel L) : (0 : ℝ) < (Fintype.card κ.Carrier : ℝ) :=
  fieldCard_pos κ

/-! ## The character -/

/-- A `Bool`-level identity: the `±1` coding records the sign. -/
lemma decide_bool (p : Bool) : p = decide ((if p then (-1 : ℝ) else 1) < 0) := by
  cases p <;> norm_num

/-- A `Bool`-level identity: `(1 + ε·s)/2` is the equality indicator. -/
lemma half_bool (p q : Bool) :
    (1 + (if q then (-1 : ℝ) else 1) * (if p then (-1 : ℝ) else 1)) / 2
      = if p = q then (1 : ℝ) else 0 := by
  cases p <;> cases q <;> norm_num

/-- The real character attached to `phi`. -/
def chi (κ : FieldKernel L) (u : κ.Carrier) : ℝ := if κ.phi u then -1 else 1

lemma chi_eq_one_or (κ : FieldKernel L) (u : κ.Carrier) : chi κ u = 1 ∨ chi κ u = -1 := by
  unfold chi; split
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma abs_chi (κ : FieldKernel L) (u : κ.Carrier) : |chi κ u| = 1 := by
  rcases chi_eq_one_or κ u with h | h <;> rw [h] <;> norm_num

/-- **`chi` is multiplicative on sums.** -/
lemma chi_add (κ : FieldKernel L) (u v : κ.Carrier) :
    chi κ (u + v) = chi κ u * chi κ v := by
  simp only [chi, κ.phi_add u v]
  cases h1 : κ.phi u <;> cases h2 : κ.phi v <;> norm_num

lemma phi_zero (κ : FieldKernel L) : κ.phi 0 = false := by
  have h := κ.phi_add 0 0
  rw [add_zero] at h
  cases h2 : κ.phi 0 <;> simp [h2] at h ⊢

lemma chi_zero (κ : FieldKernel L) : chi κ 0 = 1 := by
  simp [chi, phi_zero]

/-- **Orthogonality of `chi` against the trivial character.** -/
lemma sum_chi (κ : FieldKernel L) : ∑ u : κ.Carrier, chi κ u = 0 := by
  obtain ⟨u0, hu0⟩ := κ.phi_nontrivial
  have hchiu0 : chi κ u0 = -1 := by simp [chi, hu0]
  have hbij : ∑ u : κ.Carrier, chi κ (u + u0) = ∑ u : κ.Carrier, chi κ u :=
    Fintype.sum_equiv (Equiv.addRight u0) _ _ (fun _ => rfl)
  have h2 : ∑ u : κ.Carrier, chi κ (u + u0) = - ∑ u : κ.Carrier, chi κ u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [chi_add, hchiu0]; ring
  rw [h2] at hbij
  linarith

/-- For `d ≠ 0`, `∑_a chi(a · d) = 0`, since `a ↦ a · d` is a bijection of the field. -/
lemma sum_chi_mul (κ : FieldKernel L) {d : κ.Carrier} (hd : d ≠ 0) :
    ∑ a : κ.Carrier, chi κ (a * d) = 0 := by
  have h : ∑ a : κ.Carrier, chi κ (a * d) = ∑ u : κ.Carrier, chi κ u :=
    Fintype.sum_equiv (Equiv.mulRight₀ d hd) _ _ (fun _ => rfl)
  rw [h, sum_chi]

/-- `chi` turns a finite sum into a finite product. -/
lemma chi_sum {ι : Type*} (κ : FieldKernel L) (s : Finset ι) (f : ι → κ.Carrier) :
    chi κ (∑ j ∈ s, f j) = ∏ j ∈ s, chi κ (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [chi_zero]
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, chi_add, ih]

/-! ## The kernel -/

/-- The level combination attached to a set `S` of levels. -/
def alphaS (κ : FieldKernel L) (S : Finset (Fin L)) : κ.Carrier := ∑ j ∈ S, κ.alpha j

lemma alphaS_ne_zero (κ : FieldKernel L) {S : Finset (Fin L)} (hS : S.Nonempty) :
    alphaS κ S ≠ 0 := κ.alpha_sum_ne_zero S hS

@[simp] lemma alphaS_empty (κ : FieldKernel L) : alphaS κ ∅ = 0 := by simp [alphaS]

/-- The character of a set `S` of levels. -/
def ker (κ : FieldKernel L) (S : Finset (Fin L)) (a b : κ.Carrier) : ℝ :=
  chi κ (a * alphaS κ S * b)

@[simp] lemma ker_empty (κ : FieldKernel L) (a b : κ.Carrier) : ker κ ∅ a b = 1 := by
  simp [ker, chi_zero]

lemma abs_ker (κ : FieldKernel L) (S : Finset (Fin L)) (a b : κ.Carrier) :
    |ker κ S a b| = 1 := abs_chi κ _

/-- The kernel factors into its levels. -/
lemma ker_eq_prod (κ : FieldKernel L) (S : Finset (Fin L)) (a b : κ.Carrier) :
    ker κ S a b = ∏ j ∈ S, chi κ (a * κ.alpha j * b) := by
  have h : a * alphaS κ S * b = ∑ j ∈ S, a * κ.alpha j * b := by
    rw [alphaS, Finset.mul_sum, Finset.sum_mul]
  rw [ker, h, chi_sum]

/-! ## Orthogonality -/

/-- In characteristic two, `b + b' = 0` exactly when `b = b'`. -/
lemma add_eq_zero_iff_eq (κ : FieldKernel L) (b b' : κ.Carrier) :
    b + b' = 0 ↔ b = b' := by
  constructor
  · intro h
    have h2 : b = -b' := by linear_combination (norm := ring_nf) h
    rw [h2, neg_eq_of_add_eq_zero_left (κ.add_self b')]
  · rintro rfl; exact κ.add_self b

lemma ker_mul_ker (κ : FieldKernel L) (S : Finset (Fin L)) (a b b' : κ.Carrier) :
    ker κ S a b * ker κ S a b' = chi κ (a * (alphaS κ S * (b + b'))) := by
  rw [ker, ker, ← chi_add]
  congr 1
  ring

/-- **Orthogonality of the kernels.**  For nonempty `S`,
`∑_a ker S a b · ker S a b' = |F| · [b = b']`. -/
lemma sum_ker_mul (κ : FieldKernel L) {S : Finset (Fin L)} (hS : S.Nonempty) (b b' : κ.Carrier) :
    ∑ a : κ.Carrier, ker κ S a b * ker κ S a b'
      = fieldCard κ * (if b = b' then 1 else 0) := by
  classical
  simp only [ker_mul_ker]
  by_cases hbb : b = b'
  · subst hbb
    have hone : ∀ a : κ.Carrier, chi κ (a * (alphaS κ S * (b + b))) = 1 := by
      intro a; rw [κ.add_self b, mul_zero, mul_zero, chi_zero]
    rw [Finset.sum_congr rfl fun a _ => hone a, sum_const_field, mul_one]
    simp
  · have hne : b + b' ≠ 0 := fun h => hbb ((add_eq_zero_iff_eq κ b b').mp h)
    have hd : alphaS κ S * (b + b') ≠ 0 := mul_ne_zero (alphaS_ne_zero κ hS) hne
    have hz : ∑ a : κ.Carrier, chi κ (a * (alphaS κ S * (b + b'))) = 0 := sum_chi_mul κ hd
    rw [hz]
    simp [hbb]

/-! ## The Cauchy–Schwarz bound -/

lemma sq_sum_ker_eq (κ : FieldKernel L) (S : Finset (Fin L)) (y : κ.Carrier → ℝ)
    (a : κ.Carrier) :
    (∑ b, y b * ker κ S a b) ^ 2
      = ∑ b : κ.Carrier, ∑ b' : κ.Carrier, y b * y b' * (ker κ S a b * ker κ S a b') := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring

lemma sum_sq_sum_ker (κ : FieldKernel L) {S : Finset (Fin L)} (hS : S.Nonempty)
    (y : κ.Carrier → ℝ) :
    ∑ a : κ.Carrier, (∑ b, y b * ker κ S a b) ^ 2
      = fieldCard κ * ∑ b : κ.Carrier, y b ^ 2 := by
  classical
  simp only [sq_sum_ker_eq]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  have hstep : ∀ b' : κ.Carrier,
      (∑ a : κ.Carrier, y b * y b' * (ker κ S a b * ker κ S a b'))
        = y b * y b' * (fieldCard κ * (if b = b' then 1 else 0)) := by
    intro b'
    rw [← Finset.mul_sum, sum_ker_mul κ hS]
  rw [Finset.sum_congr rfl fun b' _ => hstep b']
  have h2 : ∀ b' : κ.Carrier, y b * y b' * (fieldCard κ * (if b = b' then 1 else 0))
      = fieldCard κ * (y b ^ 2) * (if b = b' then 1 else 0) := by
    intro b'
    by_cases h : b = b'
    · subst h; ring
    · simp [h]
  rw [Finset.sum_congr rfl fun b' _ => h2 b', ← Finset.mul_sum]
  simp

lemma sum_sq_le_fieldCard (κ : FieldKernel L) (x : κ.Carrier → ℝ) (hx : ∀ a, |x a| ≤ 1) :
    ∑ a : κ.Carrier, x a ^ 2 ≤ fieldCard κ := by
  calc ∑ a : κ.Carrier, x a ^ 2 ≤ ∑ _a : κ.Carrier, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hx a)
    _ = fieldCard κ := by rw [sum_const_field, mul_one]

lemma sum_sq_sum_ker_le (κ : FieldKernel L) {S : Finset (Fin L)} (hS : S.Nonempty)
    (y : κ.Carrier → ℝ) (hy : ∀ b, |y b| ≤ 1) :
    ∑ a : κ.Carrier, (∑ b, y b * ker κ S a b) ^ 2 ≤ fieldCard κ ^ 2 := by
  rw [sum_sq_sum_ker κ hS]
  calc fieldCard κ * ∑ b : κ.Carrier, y b ^ 2
      ≤ fieldCard κ * fieldCard κ :=
        mul_le_mul_of_nonneg_left (sum_sq_le_fieldCard κ y hy) (fieldCard_nonneg κ)
    _ = fieldCard κ ^ 2 := by ring

/-- **The cut-norm decay of a single nonempty character.** -/
theorem sq_bilinear_ker_le (κ : FieldKernel L) {S : Finset (Fin L)} (hS : S.Nonempty)
    (x y : κ.Carrier → ℝ) (hx : ∀ a, |x a| ≤ 1) (hy : ∀ b, |y b| ≤ 1) :
    (∑ a, ∑ b, x a * y b * ker κ S a b) ^ 2 ≤ (Fintype.card κ.Carrier : ℝ) ^ 3 := by
  have hrw : ∀ a : κ.Carrier, ∑ b, x a * y b * ker κ S a b = x a * ∑ b, y b * ker κ S a b := by
    intro a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hgoal : (∑ a, ∑ b, x a * y b * ker κ S a b)
      = ∑ a : κ.Carrier, x a * (∑ b, y b * ker κ S a b) := Finset.sum_congr rfl fun a _ => hrw a
  rw [hgoal]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun a => ∑ b, y b * ker κ S a b)
  refine hCS.trans ?_
  have hA : ∑ a : κ.Carrier, x a ^ 2 ≤ fieldCard κ := sum_sq_le_fieldCard κ x hx
  have hB : ∑ a : κ.Carrier, (∑ b, y b * ker κ S a b) ^ 2 ≤ fieldCard κ ^ 2 :=
    sum_sq_sum_ker_le κ hS y hy
  have hBnn : (0 : ℝ) ≤ ∑ a : κ.Carrier, (∑ b, y b * ker κ S a b) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  calc (∑ a : κ.Carrier, x a ^ 2) * ∑ a : κ.Carrier, (∑ b, y b * ker κ S a b) ^ 2
      ≤ fieldCard κ * fieldCard κ ^ 2 :=
        mul_le_mul hA hB hBnn (fieldCard_nonneg κ)
    _ = (Fintype.card κ.Carrier : ℝ) ^ 3 := by rw [fieldCard]; ring

/-! ## Prescribed density from a set of bit patterns -/

/-- The vector of level bits. -/
def bits (κ : FieldKernel L) (a b : κ.Carrier) : Fin L → Bool :=
  fun j => κ.phi (a * κ.alpha j * b)

/-- The level bits record the sign of the level characters. -/
lemma bits_eq_decide (κ : FieldKernel L) (a b : κ.Carrier) :
    bits κ a b = fun j => decide (chi κ (a * κ.alpha j * b) < 0) := by
  funext j
  simp only [bits, chi]
  exact decide_bool _

/-- The bipartite pattern cut out by a set `D` of bit patterns. -/
def ind (κ : FieldKernel L) (D : Finset (Fin L → Bool)) (a b : κ.Carrier) : ℝ :=
  if bits κ a b ∈ D then 1 else 0

lemma ind_eq_zero_or_one (κ : FieldKernel L) (D : Finset (Fin L → Bool)) (a b : κ.Carrier) :
    ind κ D a b = 0 ∨ ind κ D a b = 1 := by
  unfold ind; split
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma ind_nonneg (κ : FieldKernel L) (D : Finset (Fin L → Bool)) (a b : κ.Carrier) :
    0 ≤ ind κ D a b := by
  rcases ind_eq_zero_or_one κ D a b with h | h <;> simp [h]

lemma ind_le_one (κ : FieldKernel L) (D : Finset (Fin L → Bool)) (a b : κ.Carrier) :
    ind κ D a b ≤ 1 := by
  rcases ind_eq_zero_or_one κ D a b with h | h <;> simp [h]

lemma bits_symm (κ : FieldKernel L) (a b : κ.Carrier) : bits κ a b = bits κ b a := by
  funext j; simp only [bits]; ring_nf

/-- The pattern is symmetric, so it also describes a graph on a single copy of the field. -/
lemma ind_symm (κ : FieldKernel L) (D : Finset (Fin L → Bool)) (a b : κ.Carrier) :
    ind κ D a b = ind κ D b a := by
  rw [ind, ind, bits_symm]

/-- **Every density of the form `m / 2 ^ L` is realizable.** -/
lemma exists_card_eq (L : ℕ) {m : ℕ} (hm : m ≤ 2 ^ L) :
    ∃ D : Finset (Fin L → Bool), D.card = m := by
  have hcard : ((Finset.univ : Finset (Fin L → Bool))).card = 2 ^ L := by
    simp [Finset.card_univ]
  obtain ⟨D, -, hD⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin L → Bool)))
    (n := m) (by rw [hcard]; exact hm)
  exact ⟨D, hD⟩

/-! ## The Walsh expansion -/

/-- The `±1` coding of a bit pattern. -/
def eps (z : Fin L → Bool) (j : Fin L) : ℝ := if z j then -1 else 1

lemma abs_eps (z : Fin L → Bool) (j : Fin L) : |eps z j| = 1 := by
  unfold eps; split <;> norm_num

lemma abs_prod_eps (z : Fin L → Bool) (S : Finset (Fin L)) :
    |∏ j ∈ S, eps z j| = 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun j _ => abs_eps z j

/-- The one-coordinate identity behind the expansion: `(1 + ε·s)/2` is the equality indicator. -/
lemma half_one_add_eps_mul_chi (κ : FieldKernel L) (z : Fin L → Bool) (a b : κ.Carrier)
    (j : Fin L) :
    (1 + eps z j * chi κ (a * κ.alpha j * b)) / 2 = if bits κ a b j = z j then (1 : ℝ) else 0 := by
  simp only [bits, chi, eps]
  exact half_bool _ _

lemma prod_half_eq_indicator (κ : FieldKernel L) (z : Fin L → Bool) (a b : κ.Carrier) :
    ∏ j, ((1 + eps z j * chi κ (a * κ.alpha j * b)) / 2)
      = if bits κ a b = z then (1 : ℝ) else 0 := by
  rw [Finset.prod_congr rfl fun j _ => half_one_add_eps_mul_chi κ z a b j, Finset.prod_boole]
  simp [funext_iff]

/-- Expanding the product over subsets turns it into a Walsh expansion. -/
lemma prod_one_add_eps_ker (κ : FieldKernel L) (z : Fin L → Bool) (a b : κ.Carrier) :
    ∏ j, (1 + eps z j * chi κ (a * κ.alpha j * b))
      = ∑ S : Finset (Fin L), (∏ j ∈ S, eps z j) * ker κ S a b := by
  classical
  have h1 : ∀ j : Fin L, (1 : ℝ) + eps z j * chi κ (a * κ.alpha j * b)
      = eps z j * chi κ (a * κ.alpha j * b) + 1 := fun _ => by ring
  rw [Finset.prod_congr rfl fun j _ => h1 j,
    Finset.prod_add (fun j => eps z j * chi κ (a * κ.alpha j * b)) (fun _ => (1 : ℝ))
      Finset.univ, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, ker_eq_prod]

/-- **The pointwise Walsh expansion of a single bit-pattern indicator.** -/
lemma indicator_eq_expansion (κ : FieldKernel L) (z : Fin L → Bool) (a b : κ.Carrier) :
    (if bits κ a b = z then (1 : ℝ) else 0)
      = (2 ^ L : ℝ)⁻¹ * ∑ S : Finset (Fin L), (∏ j ∈ S, eps z j) * ker κ S a b := by
  rw [← prod_half_eq_indicator κ z a b, ← prod_one_add_eps_ker κ z a b, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **The pointwise Walsh expansion of `ind D`.** -/
lemma ind_eq_expansion (κ : FieldKernel L) (D : Finset (Fin L → Bool)) (a b : κ.Carrier) :
    ind κ D a b
      = (2 ^ L : ℝ)⁻¹ * ∑ z ∈ D, ∑ S : Finset (Fin L), (∏ j ∈ S, eps z j) * ker κ S a b := by
  classical
  have h : ind κ D a b = ∑ z ∈ D, (if bits κ a b = z then (1 : ℝ) else 0) := by
    rw [Finset.sum_ite_eq]; rfl
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => indicator_eq_expansion κ z a b

/-! ## The bilinear form and its linearity -/

/-- The bilinear form whose smallness is the cut-norm statement. -/
def bilForm (κ : FieldKernel L) (x y : κ.Carrier → ℝ) (f : κ.Carrier → κ.Carrier → ℝ) : ℝ :=
  ∑ a, ∑ b, x a * y b * f a b

lemma bilForm_smul (κ : FieldKernel L) (x y : κ.Carrier → ℝ) (c : ℝ)
    (f : κ.Carrier → κ.Carrier → ℝ) :
    bilForm κ x y (fun a b => c * f a b) = c * bilForm κ x y f := by
  simp only [bilForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma bilForm_sum {ι : Type*} (κ : FieldKernel L) (x y : κ.Carrier → ℝ) (s : Finset ι)
    (f : ι → κ.Carrier → κ.Carrier → ℝ) :
    bilForm κ x y (fun a b => ∑ i ∈ s, f i a b) = ∑ i ∈ s, bilForm κ x y (f i) := by
  simp only [bilForm]
  have h : ∀ a b : κ.Carrier, x a * y b * (∑ i ∈ s, f i a b)
      = ∑ i ∈ s, x a * y b * f i a b := fun a b => by rw [Finset.mul_sum]
  simp only [h]
  have h2 : ∀ a : κ.Carrier, (∑ b : κ.Carrier, ∑ i ∈ s, x a * y b * f i a b)
      = ∑ i ∈ s, ∑ b : κ.Carrier, x a * y b * f i a b := fun _ => Finset.sum_comm
  simp only [h2]
  exact Finset.sum_comm

lemma bilForm_one (κ : FieldKernel L) (x y : κ.Carrier → ℝ) :
    bilForm κ x y (fun _ _ => (1 : ℝ)) = (∑ a, x a) * (∑ b, y b) := by
  simp only [bilForm, mul_one]
  rw [Finset.sum_mul_sum]

/-- The Walsh expansion of the bilinear form of `ind D`. -/
lemma bilForm_ind (κ : FieldKernel L) (D : Finset (Fin L → Bool)) (x y : κ.Carrier → ℝ) :
    bilForm κ x y (ind κ D)
      = (2 ^ L : ℝ)⁻¹ * ∑ z ∈ D, ∑ S : Finset (Fin L),
          (∏ j ∈ S, eps z j) * bilForm κ x y (ker κ S) := by
  classical
  have hfun : (ind κ D : κ.Carrier → κ.Carrier → ℝ) = fun a b => (2 ^ L : ℝ)⁻¹ *
      ∑ z ∈ D, ∑ S : Finset (Fin L), (∏ j ∈ S, eps z j) * ker κ S a b := by
    funext a b; exact ind_eq_expansion κ D a b
  rw [hfun, bilForm_smul, bilForm_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [bilForm_sum]
  exact Finset.sum_congr rfl fun S _ => bilForm_smul κ x y _ (ker κ S)

/-! ## The cut-norm bound for `ind D` -/

/-- `sq_bilinear_ker_le` in unsquared form. -/
lemma abs_bilForm_ker_le (κ : FieldKernel L) {S : Finset (Fin L)} (hS : S.Nonempty)
    (x y : κ.Carrier → ℝ) (hx : ∀ a, |x a| ≤ 1) (hy : ∀ b, |y b| ≤ 1) :
    |bilForm κ x y (ker κ S)|
      ≤ (Fintype.card κ.Carrier : ℝ) ^ 2 / Real.sqrt (Fintype.card κ.Carrier) := by
  have hcpos : (0 : ℝ) < (Fintype.card κ.Carrier : ℝ) := fieldCard_pos κ
  have hT : (bilForm κ x y (ker κ S)) ^ 2 ≤ (Fintype.card κ.Carrier : ℝ) ^ 3 :=
    sq_bilinear_ker_le κ hS x y hx hy
  have hsq : Real.sqrt (Fintype.card κ.Carrier : ℝ) ^ 2 = (Fintype.card κ.Carrier : ℝ) :=
    Real.sq_sqrt hcpos.le
  have hC : ((Fintype.card κ.Carrier : ℝ) ^ 2 / Real.sqrt (Fintype.card κ.Carrier)) ^ 2
      = (Fintype.card κ.Carrier : ℝ) ^ 3 := by
    rw [div_pow, hsq]
    field_simp
  have h2 := Real.sqrt_le_sqrt (hT.trans_eq hC.symm)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ (Fintype.card κ.Carrier : ℝ) ^ 2
      / Real.sqrt (Fintype.card κ.Carrier) by positivity)] at h2

/-- Every nonempty-character contribution attached to a single bit pattern `z` is small. -/
lemma abs_sum_erase_le (κ : FieldKernel L) (x y : κ.Carrier → ℝ) (hx : ∀ a, |x a| ≤ 1)
    (hy : ∀ b, |y b| ≤ 1) (z : Fin L → Bool) :
    |∑ S ∈ Finset.univ.erase (∅ : Finset (Fin L)),
        (∏ j ∈ S, eps z j) * bilForm κ x y (ker κ S)|
      ≤ (2 : ℝ) ^ L * ((Fintype.card κ.Carrier : ℝ) ^ 2
          / Real.sqrt (Fintype.card κ.Carrier)) := by
  classical
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin L)),
      |(∏ j ∈ S, eps z j) * bilForm κ x y (ker κ S)|
        ≤ (Fintype.card κ.Carrier : ℝ) ^ 2 / Real.sqrt (Fintype.card κ.Carrier) := by
    intro S hSmem
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hSmem)
    rw [abs_mul, abs_prod_eps, one_mul]
    exact abs_bilForm_ker_le κ hSne x y hx hy
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (∅ : Finset (Fin L))).card : ℝ) ≤ 2 ^ L := by
    have h : (Finset.univ.erase (∅ : Finset (Fin L))).card ≤ 2 ^ L := by
      calc (Finset.univ.erase (∅ : Finset (Fin L))).card
          ≤ (Finset.univ : Finset (Finset (Fin L))).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
        _ = 2 ^ L := by simp [Finset.card_univ, Fintype.card_finset]
    exact_mod_cast h
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- The Walsh expansion of `bilForm x y (ind D)` with the constant (`S = ∅`) term split off. -/
lemma bilForm_ind_split (κ : FieldKernel L) (D : Finset (Fin L → Bool)) (x y : κ.Carrier → ℝ) :
    bilForm κ x y (ind κ D)
      = (D.card / (2 ^ L : ℝ)) * (∑ a, x a) * (∑ b, y b)
        + (2 ^ L : ℝ)⁻¹ * ∑ z ∈ D, ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin L)),
            (∏ j ∈ S, eps z j) * bilForm κ x y (ker κ S) := by
  classical
  have hker0 : (ker κ (∅ : Finset (Fin L)) : κ.Carrier → κ.Carrier → ℝ) = fun _ _ => (1 : ℝ) := by
    funext a b; exact ker_empty κ a b
  have hsplit : ∀ z : Fin L → Bool,
      (∑ S : Finset (Fin L), (∏ j ∈ S, eps z j) * bilForm κ x y (ker κ S))
        = (∑ a, x a) * (∑ b, y b)
          + ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin L)),
              (∏ j ∈ S, eps z j) * bilForm κ x y (ker κ S) := by
    intro z
    rw [← Finset.add_sum_erase Finset.univ
      (fun S => (∏ j ∈ S, eps z j) * bilForm κ x y (ker κ S))
      (Finset.mem_univ (∅ : Finset (Fin L)))]
    congr 1
    rw [hker0, bilForm_one, Finset.prod_empty, one_mul]
  rw [bilForm_ind, Finset.sum_congr rfl fun z _ => hsplit z, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_add]
  ring

/-- **The main cut-norm statement.**  The `0/1` pattern `ind D` on `F × F` is, in cut norm, within
`2 ^ L * |F| ^ 2 / √|F|` of the constant pattern of density `D.card / 2 ^ L`.  Since `|F|` is the
number of vertices on each side, the relative error is `2 ^ L / √|F|`. -/
theorem abs_sum_ind_sub_density_le (κ : FieldKernel L) (D : Finset (Fin L → Bool))
    (x y : κ.Carrier → ℝ) (hx : ∀ a, |x a| ≤ 1) (hy : ∀ b, |y b| ≤ 1) :
    |(∑ a, ∑ b, x a * y b * ind κ D a b)
        - (D.card / (2 ^ L : ℝ)) * (∑ a, x a) * (∑ b, y b)|
      ≤ (2 ^ L : ℝ) * (Fintype.card κ.Carrier : ℝ) ^ 2
          / Real.sqrt (Fintype.card κ.Carrier) := by
  classical
  have hexp : (∑ a, ∑ b, x a * y b * ind κ D a b)
      - (D.card / (2 ^ L : ℝ)) * (∑ a, x a) * (∑ b, y b)
      = (2 ^ L : ℝ)⁻¹ * ∑ z ∈ D, ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin L)),
          (∏ j ∈ S, eps z j) * bilForm κ x y (ker κ S) := by
    have h := bilForm_ind_split κ D x y
    have h2 : bilForm κ x y (ind κ D) = ∑ a, ∑ b, x a * y b * ind κ D a b := rfl
    rw [h2] at h
    linarith
  rw [hexp, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (2 ^ L : ℝ)⁻¹ by positivity)]
  have hR : |∑ z ∈ D, ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin L)),
      (∏ j ∈ S, eps z j) * bilForm κ x y (ker κ S)|
      ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ L * ((Fintype.card κ.Carrier : ℝ) ^ 2
          / Real.sqrt (Fintype.card κ.Carrier))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => abs_sum_erase_le κ x y hx hy z).trans ?_
    rw [nsmul_eq_mul]
    have hDcard : (D.card : ℝ) ≤ 2 ^ L := by
      have h : D.card ≤ 2 ^ L := by
        calc D.card ≤ (Finset.univ : Finset (Fin L → Bool)).card := Finset.card_le_univ D
          _ = 2 ^ L := by simp [Finset.card_univ]
      exact_mod_cast h
    exact mul_le_mul_of_nonneg_right hDcard (by positivity)
  refine (mul_le_mul_of_nonneg_left hR (by positivity)).trans ?_
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hs : (0 : ℝ) < Real.sqrt (Fintype.card κ.Carrier) :=
    Real.sqrt_pos.mpr (fieldCard_pos κ)
  refine le_of_eq ?_
  field_simp

/-- **The edge-count specialization** (`x = y = 1`). -/
theorem abs_card_ind_sub_le (κ : FieldKernel L) (D : Finset (Fin L → Bool)) :
    |(∑ a : κ.Carrier, ∑ b : κ.Carrier, ind κ D a b)
        - (D.card / (2 ^ L : ℝ)) * (Fintype.card κ.Carrier : ℝ) ^ 2|
      ≤ (2 ^ L : ℝ) * (Fintype.card κ.Carrier : ℝ) ^ 2
          / Real.sqrt (Fintype.card κ.Carrier) := by
  have h := abs_sum_ind_sub_density_le κ D (fun _ => 1) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num)
  have hone : (∑ _a : κ.Carrier, (1 : ℝ)) = (Fintype.card κ.Carrier : ℝ) := by
    rw [sum_const_field, mul_one]; rfl
  simp only [one_mul, hone] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  ring

/-! ## Existence of field kernels

A `FieldKernel L` of any prescribed two-power cardinality `2 ^ k` with `L ≤ k` exists: take
`GaloisField 2 k`, a `ZMod 2`-basis `B` of it, `phi := B.coord 0`, and `alpha j := B j`.
-/

/-- A `ZMod 2`-level identity behind the additivity of the functional built from a basis coordinate.
-/
lemma zmod_two_decide_add (a b : ZMod 2) :
    decide (a + b = 1) = (decide (a = 1) != decide (b = 1)) := by
  revert a b; decide

/-- The coordinate functional of a `ZMod 2`-basis, read as a `Bool`. -/
def basisPhi {k : ℕ} {F : Type} [Field F] [Module (ZMod 2) F]
    (B : Module.Basis (Fin k) (ZMod 2) F) (i : Fin k) (u : F) : Bool :=
  decide (B.coord i u = 1)

lemma basisPhi_add {k : ℕ} {F : Type} [Field F] [Module (ZMod 2) F]
    (B : Module.Basis (Fin k) (ZMod 2) F) (i : Fin k) (u v : F) :
    basisPhi B i (u + v) = (basisPhi B i u != basisPhi B i v) := by
  simp only [basisPhi, map_add]
  exact zmod_two_decide_add _ _

lemma basisPhi_self {k : ℕ} {F : Type} [Field F] [Module (ZMod 2) F]
    (B : Module.Basis (Fin k) (ZMod 2) F) (i : Fin k) : basisPhi B i (B i) = true := by
  simp [basisPhi, Module.Basis.coord_apply]

/-- Nonempty subset sums of distinct basis vectors are nonzero. -/
lemma basis_sum_ne_zero {k L : ℕ} {F : Type} [Field F] [Module (ZMod 2) F]
    (B : Module.Basis (Fin k) (ZMod 2) F) (hLk : L ≤ k) (S : Finset (Fin L)) (hS : S.Nonempty) :
    ∑ j ∈ S, B (Fin.castLE hLk j) ≠ 0 := by
  classical
  obtain ⟨j0, hj0⟩ := hS
  intro hzero
  have hpt : ∀ j ∈ S, B.repr (B (Fin.castLE hLk j)) (Fin.castLE hLk j0)
      = if j = j0 then (1 : ZMod 2) else 0 := by
    intro j _
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : j = j0
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right]
      exact fun hc => h (Fin.castLE_injective hLk hc.symm)
  have hrepr : B.repr (∑ j ∈ S, B (Fin.castLE hLk j)) (Fin.castLE hLk j0) = 1 := by
    rw [map_sum, Finset.sum_apply', Finset.sum_congr rfl hpt, Finset.sum_ite_eq' S j0]
    simp [hj0]
  rw [hzero] at hrepr
  simp at hrepr

/-- **A `FieldKernel L` of cardinality exactly `2 ^ k` exists whenever `L ≤ k` and `0 < k`.**

The cardinality `2 ^ k` can be chosen as large as the error bound requires, and the number of
levels `L` is only required to be at most `k`. -/
theorem exists_fieldKernel (L k : ℕ) (hLk : L ≤ k) (hk : 0 < k) :
    ∃ κ : FieldKernel L, Fintype.card κ.Carrier = 2 ^ k := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 k) = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k hk.ne'
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 k) = k :=
    GaloisField.finrank (p := 2) (n := k) hk.ne'
  let B : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 k) hfr
  refine ⟨{ Carrier := GaloisField 2 k
            add_self := fun x => CharTwo.add_self_eq_zero x
            phi := basisPhi B ⟨0, hk⟩
            phi_add := basisPhi_add B ⟨0, hk⟩
            phi_nontrivial := ⟨B ⟨0, hk⟩, basisPhi_self B ⟨0, hk⟩⟩
            alpha := fun j => B (Fin.castLE hLk j)
            alpha_sum_ne_zero := basis_sum_ne_zero B hLk }, hcard⟩

end

end Boolean.QuasirandomField
