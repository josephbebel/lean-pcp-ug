import Boolean.KindlerSafra.Main

/-!
# Kindler–Safra for `A`-valued functions: basic constants and pointwise facts

Yuval Filmus's note *A simple proof of the Kindler–Safra theorem* (2022) proves the Kindler–Safra
theorem for functions with values in a finite set `A ⊂ ℝ`. This file collects the `A`-dependent
ingredients:

* `sepConst A` (the note's `M`): `1 ≤ sepConst A * (a - a')²` for distinct `a, a' ∈ A`, so every
  difference `a - a'` is `0` or has square `≥ 1 / sepConst A`;
* `bndConst A`: `a² ≤ bndConst A` for `a ∈ A`, so `E f² ≤ bndConst A` for `A`-valued `f`;
* `pointwise_ineq_A`: `(b-β)² ≤ 4M(b-β)⁴ + 9β²` whenever `b = 0` or `1 ≤ M b²`
  (the pointwise inequality of Lemma 3.1);
* `exists_atom_mass`: an `A`-valued `u` puts mass `≥ 1/|A|` on some value;
* `nearestIn A r` / `roundTo A g`: rounding to a nearest element of `A`, with
  `(f - roundTo A g)² ≤ 4 (f - g)²` for `A`-valued `f`.
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-! ### The separation and bound constants of `A` -/

/-- The note's `M = max_{0 ≠ b ∈ A - A} 1/b²`, replaced by the (larger) sum
`1 + ∑_{a ≠ a'} 1/(a - a')²`. -/
def sepConst (A : Finset ℝ) : ℝ :=
  1 + ∑ a ∈ A, ∑ a' ∈ A, if a = a' then 0 else 1 / (a - a') ^ 2

theorem sepConst_inner_nonneg (A : Finset ℝ) (a : ℝ) :
    0 ≤ ∑ a' ∈ A, (if a = a' then 0 else 1 / (a - a') ^ 2 : ℝ) :=
  Finset.sum_nonneg fun a' _ => by split_ifs <;> positivity

theorem sepConst_pos (A : Finset ℝ) : 0 < sepConst A := by
  unfold sepConst
  have : 0 ≤ ∑ a ∈ A, ∑ a' ∈ A, (if a = a' then 0 else 1 / (a - a') ^ 2 : ℝ) :=
    Finset.sum_nonneg fun a _ => sepConst_inner_nonneg A a
  linarith

/-- Distinct elements of `A` are `sepConst A`-separated. -/
theorem eq_or_one_le_sepConst_mul {A : Finset ℝ} {a a' : ℝ} (ha : a ∈ A) (ha' : a' ∈ A) :
    a = a' ∨ 1 ≤ sepConst A * (a - a') ^ 2 := by
  by_cases h : a = a'
  · exact Or.inl h
  right
  have hd : 0 < (a - a') ^ 2 := by
    have : a - a' ≠ 0 := sub_ne_zero.mpr h
    positivity
  have h1 : 1 / (a - a') ^ 2 ≤ ∑ a' ∈ A, (if a = a' then 0 else 1 / (a - a') ^ 2 : ℝ) := by
    have := Finset.single_le_sum (f := fun a'' => (if a = a'' then 0 else 1 / (a - a'') ^ 2 : ℝ))
      (fun a'' _ => by split_ifs <;> positivity) ha'
    simpa [h] using this
  have h2 : ∑ a' ∈ A, (if a = a' then 0 else 1 / (a - a') ^ 2 : ℝ) ≤
      ∑ a ∈ A, ∑ a' ∈ A, (if a = a' then 0 else 1 / (a - a') ^ 2 : ℝ) :=
    Finset.single_le_sum (f := fun a => ∑ a' ∈ A, (if a = a' then 0 else 1 / (a - a') ^ 2 : ℝ))
      (fun a _ => sepConst_inner_nonneg A a) ha
  have h3 : 1 / (a - a') ^ 2 ≤ sepConst A := by unfold sepConst; linarith
  rw [div_le_iff₀ hd] at h3
  linarith

/-- A bound for the squares of the elements of `A`. -/
def bndConst (A : Finset ℝ) : ℝ := ∑ a ∈ A, a ^ 2

theorem bndConst_nonneg (A : Finset ℝ) : 0 ≤ bndConst A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_bndConst {A : Finset ℝ} {a : ℝ} (ha : a ∈ A) : a ^ 2 ≤ bndConst A :=
  Finset.single_le_sum (f := fun a => a ^ 2) (fun _ _ => sq_nonneg _) ha

theorem expect_sq_le_bndConst (hp0 : 0 < p) (hp1 : p < 1) {A : Finset ℝ}
    {f : Finset (Fin n) → ℝ} (hf : ∀ x, f x ∈ A) :
    Boolean.Friedgut.expect p (fun x => f x ^ 2) ≤ bndConst A := by
  unfold Boolean.Friedgut.expect
  calc ∑ x, pointMass p x * f x ^ 2 ≤ ∑ x, pointMass p x * bndConst A :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (sq_le_bndConst (hf x)) (pointMass_pos hp0 hp1 x).le
    _ = bndConst A := by rw [← Finset.sum_mul, sum_pointMass, one_mul]

/-! ### Separated-valued functions -/

/-- `h` takes values that are `0` or have square `≥ 1/M` (the note's `B`-valued functions with
`M = max_{0 ≠ b ∈ B} 1/b²`). -/
def IsSepValued (M : ℝ) (h : Finset (Fin n) → ℝ) : Prop := ∀ x, h x = 0 ∨ 1 ≤ M * h x ^ 2

theorem isSepValued_deriv' {A : Finset ℝ} {f : Finset (Fin n) → ℝ} (hf : ∀ x, f x ∈ A)
    (i : Fin n) : IsSepValued (sepConst A) (deriv' i f) := by
  intro x
  unfold deriv'
  rcases eq_or_one_le_sepConst_mul (hf (insert i x)) (hf (x.erase i)) with h | h
  · left; rw [h, sub_self]
  · right; exact h

/-- Distinct elements `a ≠ a'` of `A` satisfy `1 ≤ sepConst A * (a - a')²`. -/
theorem one_le_sepConst_mul_of_ne {A : Finset ℝ} {a a' : ℝ} (ha : a ∈ A) (ha' : a' ∈ A)
    (hne : a ≠ a') : 1 ≤ sepConst A * (a - a') ^ 2 :=
  (eq_or_one_le_sepConst_mul ha ha').resolve_left hne

/-! ### The pointwise inequality of Lemma 3.1 -/

/-- For `b = 0` or `1 ≤ M b²`: `(b-β)² ≤ 4M(b-β)⁴ + 9β²`. -/
theorem pointwise_ineq_A {M : ℝ} (hM : 0 ≤ M) (b β : ℝ) (hb : b = 0 ∨ 1 ≤ M * b ^ 2) :
    (b - β) ^ 2 ≤ 4 * M * (b - β) ^ 4 + 9 * β ^ 2 := by
  rcases hb with rfl | hb
  · nlinarith [sq_nonneg β, pow_two_nonneg (β ^ 2), mul_nonneg hM (pow_two_nonneg (β ^ 2))]
  by_cases hβ : 4 * β ^ 2 ≤ b ^ 2
  · -- `(b - β)² ≥ b²/4`, hence `1 ≤ 4 M (b - β)²`
    have h1 : b ^ 2 ≤ 4 * (b - β) ^ 2 := by
      nlinarith [sq_nonneg (b - 2 * β), sq_nonneg (b + 2 * β), sq_nonneg β, sq_abs b,
        sq_abs β, abs_nonneg b, abs_nonneg β]
    have h2 : 1 ≤ 4 * M * (b - β) ^ 2 := by nlinarith
    have h3 : 0 ≤ (b - β) ^ 2 := sq_nonneg _
    have : (b - β) ^ 2 * 1 ≤ (b - β) ^ 2 * (4 * M * (b - β) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 h3
    nlinarith [sq_nonneg β]
  · push Not at hβ
    have h1 : (b - β) ^ 2 ≤ 9 * β ^ 2 := by nlinarith [sq_nonneg (b + 2 * β)]
    have h2 : 0 ≤ 4 * M * (b - β) ^ 4 := by positivity
    linarith

/-! ### An atom of mass `≥ 1/|A|` -/

theorem sum_mass_eq_one {A : Finset ℝ} {u : Finset (Fin n) → ℝ} (hu : ∀ x, u x ∈ A) :
    ∑ a ∈ A, Boolean.Friedgut.expect p (fun x => if u x = a then 1 else 0) = 1 := by
  unfold Boolean.Friedgut.expect
  rw [Finset.sum_comm]
  calc ∑ x, ∑ a ∈ A, pointMass p x * (if u x = a then (1 : ℝ) else 0)
      = ∑ x, pointMass p x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum]
        simp [Finset.sum_ite_eq, hu x]
    _ = 1 := sum_pointMass p

/-- An `A`-valued function puts mass at least `1/|A|` on some value in `A`. -/
theorem exists_atom_mass {A : Finset ℝ} {u : Finset (Fin n) → ℝ} (hu : ∀ x, u x ∈ A) :
    ∃ v ∈ A, 1 / (A.card : ℝ) ≤ Boolean.Friedgut.expect p (fun x => if u x = v then 1 else 0) := by
  have hA : A.Nonempty := ⟨u ∅, hu ∅⟩
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  refine Finset.exists_le_of_sum_le hA ?_
  rw [sum_mass_eq_one hu, Finset.sum_const, nsmul_eq_mul]
  field_simp
  exact le_rfl

/-! ### Rounding to the nearest element of `A` -/

/-- A nearest element of `A` to `r` (`r` itself if `A = ∅`). -/
def nearestIn (A : Finset ℝ) (r : ℝ) : ℝ :=
  if h : A.Nonempty then (A.exists_min_image (fun a => |r - a|) h).choose else r

theorem nearestIn_mem {A : Finset ℝ} (hA : A.Nonempty) (r : ℝ) : nearestIn A r ∈ A := by
  unfold nearestIn
  split
  · exact (A.exists_min_image (fun a => |r - a|) hA).choose_spec.1
  · contradiction

theorem abs_sub_nearestIn_le {A : Finset ℝ} (r : ℝ) {a : ℝ} (ha : a ∈ A) :
    |r - nearestIn A r| ≤ |r - a| := by
  have hA : A.Nonempty := ⟨a, ha⟩
  unfold nearestIn
  split
  · exact (A.exists_min_image (fun a => |r - a|) hA).choose_spec.2 a ha
  · contradiction

/-- Round `g` pointwise to a nearest element of `A`. -/
def roundTo (A : Finset ℝ) (g : Finset (Fin n) → ℝ) (x : Finset (Fin n)) : ℝ :=
  nearestIn A (g x)

theorem roundTo_mem {A : Finset ℝ} (hA : A.Nonempty) (g : Finset (Fin n) → ℝ)
    (x : Finset (Fin n)) : roundTo A g x ∈ A :=
  nearestIn_mem hA _

theorem dependsOn_roundTo (A : Finset ℝ) {J : Finset (Fin n)} {g : Finset (Fin n) → ℝ}
    (hg : Boolean.Friedgut.DependsOn J g) : Boolean.Friedgut.DependsOn J (roundTo A g) := by
  intro x y hxy; simp only [roundTo, hg x y hxy]

/-- `|f - round g| ≤ |f - g| + |g - round g| ≤ 2 |f - g|` for `A`-valued `f`. -/
theorem sq_sub_roundTo_le {A : Finset ℝ} {f : Finset (Fin n) → ℝ} (hf : ∀ x, f x ∈ A)
    (g : Finset (Fin n) → ℝ) (x : Finset (Fin n)) :
    (f x - roundTo A g x) ^ 2 ≤ 4 * (f x - g x) ^ 2 := by
  have h1 : |g x - roundTo A g x| ≤ |g x - f x| := abs_sub_nearestIn_le (g x) (hf x)
  have h2 : |f x - roundTo A g x| ≤ 2 * |f x - g x| := by
    calc |f x - roundTo A g x| = |(f x - g x) + (g x - roundTo A g x)| := by ring_nf
      _ ≤ |f x - g x| + |g x - roundTo A g x| := abs_add_le _ _
      _ ≤ |f x - g x| + |g x - f x| := by linarith
      _ = 2 * |f x - g x| := by rw [abs_sub_comm (g x)]; ring
  have h3 : 0 ≤ |f x - roundTo A g x| := abs_nonneg _
  calc (f x - roundTo A g x) ^ 2 = |f x - roundTo A g x| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * |f x - g x|) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ = 4 * (f x - g x) ^ 2 := by rw [mul_pow, sq_abs]; norm_num

end

end
end Boolean.KindlerSafra
