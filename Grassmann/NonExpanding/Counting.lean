import Grassmann.NonExpanding.GaussianBinomial
import Grassmann.Counting.GrCardLower
import Grassmann.Graph.Interval

/-!
# Gaussian binomial coefficients count subspaces

`Grassmann.NonExpanding.gauss2` is defined by the Pascal recurrence of Definition 2.10 of
Dinur–Khot–Kindler–Minzer–Safra, *On Non-Optimally Expanding Sets in Grassmann Graphs*, which
is all that Facts 2.11, 2.12 and the eigenvalue arithmetic need.  The paper also uses `[k i]`
as a *count* (the number of `i`-dimensional subspaces of a `k`-dimensional `F₂`-space)
throughout Appendix B and in Theorem 2.16's dimension claim.  This file identifies the two.

Subspaces are counted in `Grassmann.Counting.GrCard`: `Grassmann.grCard n ℓ` is the number of
`ℓ`-spaces of an `n`-dimensional space, and `Grassmann.grCard_mul_pow_sub_one` is the incidence
recursion

`grCard n ℓ · (2^ℓ - 1) = (2^n - 1) · grCard (n-1) (ℓ-1)`,

proved there by double counting the pairs `(v, L)` with `0 ≠ v ∈ L`.  Since `gauss2` satisfies
the same recursion (`gauss2_mul_pow_sub_one`) and both agree at `ℓ = 0`, they are equal.

The identification turns `Grassmann.pow_le_grCard` into a statement about `gauss2`:
`2^{p(t-p)} ≤ [t p]`.  Together with `gauss2_le_two_pow_tight`'s `[t p] ≤ 2^{p(t-p)+p}`, this
determines the Gaussian coefficient up to a factor `2^p`, which is what the `β` estimates of
Claim 2.18 and the weight bound for Lemma A.4 (`gauss2_weight_le`) need.  The file also counts
the interval `{M : A ≤ M ≤ B, dim M = t}` (`card_grSlice_eq_gauss2`).
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

/-- The only `0`-dimensional subspace is `⊥`, so `[n 0] = 1` as a count. -/
theorem card_grVertex_zero (n : ℕ) : Grassmann.grCard n 0 = 1 := by
  have hsub : Subsingleton (GrVertex 0 (Fin n → F2)) :=
    ⟨fun a b => Subtype.ext (by
      rw [Submodule.finrank_eq_zero.mp a.2, Submodule.finrank_eq_zero.mp b.2])⟩
  have hne : Nonempty (GrVertex 0 (Fin n → F2)) := ⟨⟨⊥, by simp⟩⟩
  rw [Grassmann.grCard]
  exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩

/-- **`gauss2` is `Grassmann.grCard`.**  Induction on `ℓ`, with `n` free: both are `1` at `ℓ = 0`
and `0` at `n = 0 < ℓ`, and both satisfy the incidence recursion, whose factor `2^ℓ - 1` is
nonzero and so may be cancelled. -/
theorem grCard_eq_gauss2 : ∀ (ell n : ℕ), Grassmann.grCard n ell = gauss2 n ell := by
  intro ell
  induction ell with
  | zero => intro n; rw [card_grVertex_zero, gauss2_zero_right]
  | succ ell ih =>
    intro n
    match n with
    | 0 => rw [Grassmann.grCard_eq_zero (by omega), gauss2_zero_succ]
    | (k + 1) =>
      have hpos : 0 < 2 ^ (ell + 1) - 1 := by
        have : 2 ^ 1 ≤ 2 ^ (ell + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp only [pow_one] at this
        omega
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      have h1 := Grassmann.grCard_mul_pow_sub_one (k + 1) (ell + 1) (by omega)
      have h2 := gauss2_mul_pow_sub_one k ell
      simp only [Nat.add_sub_cancel] at h1
      rw [h1, h2, ih k]

/-- Every `k`-dimensional `F₂`-space has exactly `[k i]` `i`-dimensional subspaces.

Stated with `Nat.card`, which needs no `Fintype` instance; convert with
`Nat.card_eq_fintype_card` where a `Fintype.card` is wanted. -/
theorem card_grVertex_eq_gauss2 {V : Type u} [AddCommGroup V] [Module F2 V]
    [Module.Finite F2 V] (i : ℕ) :
    Nat.card (GrVertex i V) = gauss2 (Module.finrank F2 V) i := by
  rw [Grassmann.card_grVertex_eq_grCard (n := Module.finrank F2 V) rfl, grCard_eq_gauss2]

/-- **The sharp lower bound.**  `2^{p(t-p)} ≤ [t p]` for `p ≤ t`.

This is `Grassmann.pow_le_grCard`, read through `grCard_eq_gauss2`.  With
`gauss2_le_two_pow_tight` it brackets `[t p]` between `2^{p(t-p)}` and `2^{p(t-p)+p}`. -/
theorem two_pow_le_gauss2 {t p : ℕ} (h : p ≤ t) : 2 ^ (p * (t - p)) ≤ gauss2 t p := by
  have hg := Grassmann.pow_le_grCard p t h
  rwa [grCard_eq_gauss2] at hg

/-- Example of the bracketing: `F₂^4` has `35` planes, and
`2^{2·2} = 16 ≤ 35 ≤ 64 = 2^{2·2+2}`. -/
example : gauss2 4 2 = 35 ∧ 2 ^ (2 * (4 - 2)) ≤ gauss2 4 2
    ∧ gauss2 4 2 ≤ 2 ^ (2 * (4 - 2) + 2) := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## The interval count

`grSlice t A B` is the set of `t`-spaces between `A` and `B`.  Its size depends only on the
two dimensions, and that uniformity is what makes the zoom-in tower property (Claim 2.7) and
Proposition B.1 work.  The interval subgraph's ambient is `B ⧸ A`, of dimension
`dim B - dim A` (`finrank_intervalAmbient`), so the count is `[dim B - dim A, t - dim A]`. -/

section IntervalCount

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V]

/-- The interval ambient `B ⧸ A` has dimension `dim B - dim A`. -/
theorem finrank_intervalAmbient_eq {A B : Submodule F2 V} (hAB : A ≤ B) :
    Module.finrank F2 (intervalAmbient A B)
      = Module.finrank F2 B - Module.finrank F2 A := by
  have hfa := finrank_intervalAmbient hAB
  unfold grCoorder submoduleCodim at hfa
  have hA : Module.finrank F2 A ≤ Module.finrank F2 B := Submodule.finrank_mono hAB
  have hB : Module.finrank F2 B ≤ Module.finrank F2 V := Submodule.finrank_le B
  omega

/-- **The interval count.**  `#{M : A ≤ M ≤ B, dim M = t} = [dim B - dim A, t - dim A]`.

The point for Claim 2.7 is that this does not mention `B` beyond its dimension, so the
number of `q'`-spaces between `Q` and `L` is the same for every `ℓ`-space `L ⊇ Q`. -/
theorem card_grSlice_eq_gauss2 {A B : Submodule F2 V} (hAB : A ≤ B) {t : ℕ}
    (ht : Module.finrank F2 A ≤ t) :
    (grSlice t A B).card
      = gauss2 (Module.finrank F2 B - Module.finrank F2 A) (t - Module.finrank F2 A) := by
  classical
  rw [card_grSlice_eq_card_grVertex hAB rfl (by omega : t = Module.finrank F2 A
      + (t - Module.finrank F2 A)),
    ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2, finrank_intervalAmbient_eq hAB]

end IntervalCount

/-- `[t p] / [t' p'] ≤ 2^{p(t-p)+p - p'(t'-p')}`, stated multiplicatively so no division or
subtraction of exponents is needed.

Upper-bound the numerator with `gauss2_le_two_pow_tight`, lower-bound the denominator with
`two_pow_le_gauss2`.  This is what controls Claim 2.18's `β`, where the ambient `k` appears in
both a numerator and a denominator and must cancel. -/
theorem gauss2_mul_two_pow_le {t p t' p' : ℕ} (hp' : p' ≤ t') :
    gauss2 t p * 2 ^ (p' * (t' - p')) ≤ 2 ^ (p * (t - p) + p) * gauss2 t' p' :=
  le_trans (Nat.mul_le_mul_right _ (gauss2_le_two_pow_tight t p))
    (Nat.mul_le_mul_left _ (two_pow_le_gauss2 hp'))

/-- The same bracketing in `ℝ`, as a ratio.  `[t' p'] > 0` needs `p' ≤ t'`. -/
theorem gauss2_div_le {t p t' p' : ℕ} (hp' : p' ≤ t') :
    (gauss2 t p : ℝ) / (gauss2 t' p' : ℝ)
      ≤ (2 : ℝ) ^ (p * (t - p) + p) / (2 : ℝ) ^ (p' * (t' - p')) := by
  have hpos : (0 : ℝ) < (gauss2 t' p' : ℝ) := by
    exact_mod_cast gauss2_pos hp'
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (p' * (t' - p')) := by positivity
  rw [div_le_div_iff₀ hpos hpow]
  exact_mod_cast gauss2_mul_two_pow_le (t := t) (p := p) hp'

/-- **The ratio in Claim 2.18's `β` bound, with the surplus kept.**

The parameters are subtraction-free: with `ℓ = i + a`, `k = ℓ + m`, `i = j + b`, `j = r + c`,
`r = d + e` and `g = a - c - e`, the three Gaussian coefficients `[k-D, ℓ-D]`, `[k-r, i-r]` and
`[k-j, ℓ-j]` (where `D = i + j - d`) become the ones below.

Bracketing the two numerators above and the denominator below leaves a surplus of exactly
`2^{e·m}`, which is kept on the left.  Two consequences:

* the ambient `m = k - ℓ` cancels, so the bound is uniform in `k`; this is
  `gauss2_beta_ratio`, the `e ≥ 0` form, used for Claim 2.18's first bullet;
* at `e ≥ 1` (i.e. `d < r`) the surplus is a factor of at least `2^m`, which gives Claim 2.18's
  second bullet its `2^{-k}`. -/
theorem gauss2_beta_ratio_pow (g c e b m : ℕ) :
    gauss2 (g + m) g * gauss2 (g + c + e + m + b + c) (b + c) * 2 ^ (e * m)
      ≤ 2 ^ (g + (b + c) * (g + c + e) + (b + c))
          * gauss2 (g + c + e + m + b) (g + c + e + b) := by
  have h1 : gauss2 (g + m) g ≤ 2 ^ (g * m + g) := by
    have h := gauss2_le_two_pow_tight (g + m) g
    rwa [show g + m - g = m from by omega] at h
  have h2 : gauss2 (g + c + e + m + b + c) (b + c)
      ≤ 2 ^ ((b + c) * (g + c + e + m) + (b + c)) := by
    have h := gauss2_le_two_pow_tight (g + c + e + m + b + c) (b + c)
    rwa [show g + c + e + m + b + c - (b + c) = g + c + e + m from by omega] at h
  have h3 : 2 ^ ((g + c + e + b) * m)
      ≤ gauss2 (g + c + e + m + b) (g + c + e + b) := by
    have h := two_pow_le_gauss2 (t := g + c + e + m + b) (p := g + c + e + b) (by omega)
    rwa [show g + c + e + m + b - (g + c + e + b) = m from by omega] at h
  calc gauss2 (g + m) g * gauss2 (g + c + e + m + b + c) (b + c) * 2 ^ (e * m)
      ≤ 2 ^ (g * m + g) * 2 ^ ((b + c) * (g + c + e + m) + (b + c)) * 2 ^ (e * m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = 2 ^ (g * m + g + ((b + c) * (g + c + e + m) + (b + c)) + e * m) := by
        rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (g + (b + c) * (g + c + e) + (b + c) + (g + c + e + b) * m) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        nlinarith
    _ = 2 ^ (g + (b + c) * (g + c + e) + (b + c)) * 2 ^ ((g + c + e + b) * m) := by
        rw [← pow_add]
    _ ≤ 2 ^ (g + (b + c) * (g + c + e) + (b + c))
          * gauss2 (g + c + e + m + b) (g + c + e + b) := Nat.mul_le_mul_left _ h3

/-- The `e ≥ 0` reading of `gauss2_beta_ratio_pow`: drop the surplus `2^{e·m} ≥ 1`. -/
theorem gauss2_beta_ratio (g c e b m : ℕ) :
    gauss2 (g + m) g * gauss2 (g + c + e + m + b + c) (b + c)
      ≤ 2 ^ (g + (b + c) * (g + c + e) + (b + c))
          * gauss2 (g + c + e + m + b) (g + c + e + b) :=
  le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (e * m)))
    (gauss2_beta_ratio_pow g c e b m)

/-! ### The weight estimate Lemma A.4 turns on

Zooming a level-`j` lift on an `i`-space with `i ≥ j` splits the `j`-spaces by
`d = dim(L_j ∩ L_i)`, and the group `d` carries weight

`[i d] · [k-d, j-d] · [k-a, ℓ-a] / [k-i, ℓ-i]`,  `a = i + j - d`.

Unlike Claim 2.18's regime (`zoom < level`) this weight *exceeds* `1` — it is about
`2^{(j-d)(ℓ-j)}` — so it cannot be absorbed the way `β_r` is.  What saves Lemma A.4 is that
it is still only `2^{O(ℓ²)}`, small against the `2^{-k}` the fibre bound supplies.
-/

/-- **The weight bound.**  `[i d]·[k-d, j-d]·[k-a, ℓ-a] ≤ 2^{2ℓ²+2ℓ}·[k-i, ℓ-i]` for
`a = i+j-d ≤ ℓ`.

Both factors are read off the bracketing `2^{p(t-p)} ≤ [t p] ≤ 2^{p(t-p)+p}`: the exponents
telescope because `(ℓ-a) + (j-d) = ℓ-i` exactly. -/
theorem gauss2_weight_le {k ell i j d : ℕ} (hdj : d < j) (hji : j ≤ i) (hil : i ≤ ell)
    (hlk : ell ≤ k) (ha : i + j - d ≤ ell) :
    gauss2 i d * gauss2 (k - d) (j - d) * gauss2 (k - (i + j - d)) (ell - (i + j - d))
      ≤ 2 ^ (2 * ell * ell + 2 * ell) * gauss2 (k - i) (ell - i) := by
  have hid : d ≤ i := by omega
  have h1 : gauss2 i d ≤ 2 ^ (ell * ell) := by
    refine le_trans (gauss2_le_two_pow i d) (Nat.pow_le_pow_right (by omega) ?_)
    have : i - d ≤ ell := by omega
    exact Nat.mul_le_mul hil this
  have h2 : gauss2 (k - d) (j - d)
      ≤ 2 ^ ((j - d) * (k - j) + (j - d)) := by
    have h := gauss2_le_two_pow_tight (k - d) (j - d)
    rwa [show k - d - (j - d) = k - j from by omega] at h
  have h3 : gauss2 (k - (i + j - d)) (ell - (i + j - d))
      ≤ 2 ^ ((ell - (i + j - d)) * (k - ell) + (ell - (i + j - d))) := by
    have h := gauss2_le_two_pow_tight (k - (i + j - d)) (ell - (i + j - d))
    rwa [show k - (i + j - d) - (ell - (i + j - d)) = k - ell from by omega] at h
  have h4 : 2 ^ ((ell - i) * (k - ell)) ≤ gauss2 (k - i) (ell - i) := by
    have h := two_pow_le_gauss2 (t := k - i) (p := ell - i) (by omega)
    rwa [show k - i - (ell - i) = k - ell from by omega] at h
  -- The exponent identity `(ℓ-a) + (j-d) = ℓ-i`, `a = i+j-d`.
  have hsplit : (ell - i) * (k - ell)
      = (ell - (i + j - d)) * (k - ell) + (j - d) * (k - ell) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hkj : (j - d) * (k - j) = (j - d) * (k - ell) + (j - d) * (ell - j) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  -- Multiply the three upper bounds and compare exponents.
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ h4)
  rw [← pow_add, ← pow_add, ← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  rw [hkj, hsplit]
  have hje : (j - d) * (ell - j) ≤ ell * ell :=
    Nat.mul_le_mul (by omega) (by omega)
  have hdouble : 2 * ell * ell = ell * ell + ell * ell := by ring
  have hjd : j - d ≤ ell := by omega
  have hea : ell - (i + j - d) ≤ ell := by omega
  omega

end Grassmann.NonExpanding
