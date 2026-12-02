import Grassmann.Counting.GrCard

/-!
# The hyperplane density estimate behind DKKMS Section 3

`Grassmann.Counting.GrCard` proves the *primal* incidence recursion, obtained by double counting
pairs `(v, L)` with `0 ≠ v ∈ L`:

```
grCard n ℓ · (2^ℓ - 1) = (2^n - 1) · grCard (n-1) (ℓ-1) .
```

Both counterexamples of Section 3 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of
the 2-to-1 Games Conjecture?", need the *dual* recursion instead, obtained by double counting
pairs `(L, H)` with `L ⊆ H` and `H` a hyperplane:

```
grCard n ℓ · (2^{n-ℓ} - 1) = (2^n - 1) · grCard (n-1) ℓ .            (`grCard_dual_incidence`)
```

Its content is the estimate both counterexamples (`UniqueGames.DKKMS.zoomIn_counterexample`,
`UniqueGames.DKKMS.hyperplane_counterexample`) rest on: an `ℓ`-space drawn uniformly from
`Gr(X,ℓ)` lies inside a fixed hyperplane with probability `(2^{n-ℓ}-1)/(2^n-1) ≤ 2·2^{-ℓ}`
(`grCard_hyperplane_le`, `density_hyperplane_le`). Section 3.1 uses it for the kernels
`ker(f_x - g)` (`density_below_ker`), Section 3.2 for the hyperplanes `W_i` seen inside a zoom
window (`density_zoom_below_le`).

The two recursions are different statements: the primal one lowers `ℓ` and drops the ambient
dimension by one, the dual one keeps `ℓ` and drops the ambient dimension by one. Neither follows
from the other without a closed formula for `grCard`, which is not formalized here.

## Contents

* `grCard_pos`, `grCard_le_two_pow_mul_counterexample`: positivity and the coarse bound
  `grCard n q ≤ 2^{nq}`;
* `card_grVertex_mul_hyperplanes`: the double count, in an arbitrary ambient space;
* `grCard_dual_incidence`: the recursion;
* `grCard_le_pow_mul_hyperplane`: the matching lower bound `grCard n ℓ ≤ 2^{ℓ+1} · grCard (n-1) ℓ`;
* `grCard_hyperplane_le`: `grCard (n-1) ℓ · 2^ℓ ≤ 2 · grCard n ℓ`, valid for all `n, ℓ`;
* `density_hyperplane_le`: the real-valued form `grCard (n-1) ℓ / grCard n ℓ ≤ 2/2^ℓ`;
* `grCard_codim_le` / `density_codim_le`: the iterate, for a subspace of codimension `c`;
* `density_below_hyperplane`, `density_below_codim`, `density_below_ker`,
  `density_zoom_below_le`, `density_zoom_below_codim_le`,
  `one_third_le_extension_density_below_hyperplane`: the shapes in which Section 3 uses it.
-/

noncomputable section

namespace Grassmann


open scoped BigOperators
open Boolean

universe u

/-! ## Positivity and a coarse upper bound for `grCard`

The complementary vanishing result `grCard_eq_zero` is supplied by `Grassmann.Counting.GrCard`.
-/

/-- `[n choose ℓ]_2 > 0` for `ℓ ≤ n`. -/
theorem grCard_pos {n ell : ℕ} (h : ell ≤ n) : 0 < grCard n ell := by
  have hne : Nonempty (GrVertex ell (Fin n → F2)) := by
    refine grVertex_nonempty ?_
    rw [Module.finrank_fin_fun]
    exact h
  rw [grCard]
  exact Nat.card_pos

/-- The number of `q`-spaces in `F₂^n` is at most the number `2^(nq)` of ordered `q`-tuples
of ambient vectors.  This coarse bound is used when union-bounding simultaneously over all
zoom-in spaces in the random fallback table of DKKMS Section 3.2. -/
theorem grCard_le_two_pow_mul_counterexample (n q : ℕ) : grCard n q ≤ 2 ^ (n * q) := by
  induction q generalizing n with
  | zero => simp [grCard_zero]
  | succ q ih =>
      by_cases hqn : q + 1 ≤ n
      · have hrec := grCard_mul_pow_sub_one n (q + 1) (by omega)
        have hfactor : 1 ≤ 2 ^ (q + 1) - 1 := by
          have : 2 ≤ 2 ^ (q + 1) := by
            calc
              2 = 2 ^ (1 : ℕ) := by norm_num
              _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hexp : n + (n - 1) * q ≤ n * (q + 1) := by
          have hmul : (n - 1) * q ≤ n * q :=
            Nat.mul_le_mul_right q (Nat.sub_le n 1)
          rw [mul_add]
          omega
        calc
          grCard n (q + 1) ≤ grCard n (q + 1) * (2 ^ (q + 1) - 1) :=
            Nat.le_mul_of_pos_right _ hfactor
          _ = (2 ^ n - 1) * grCard (n - 1) q := hrec
          _ ≤ 2 ^ n * 2 ^ ((n - 1) * q) :=
            Nat.mul_le_mul (Nat.sub_le _ _) (ih (n - 1))
          _ = 2 ^ (n + (n - 1) * q) := by rw [← pow_add]
          _ ≤ 2 ^ (n * (q + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
      · rw [grCard_eq_zero (by omega)]
        positivity

/-! ## The dual double count -/

section DualCount

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell n : ℕ}

open Boolean
open Classical in
/-- The hyperplanes through a fixed `ℓ`-space form the zoom window `Zoom[L, X]` at dimension
`n-1`, so there are `2^{n-ℓ} - 1` of them: one for each nonzero functional on `X/L`. -/
theorem card_hyperplanes_above (L : GrVertex ell V) (hn : Module.finrank F2 V = n)
    (hell : ell < n) :
    (Finset.univ.filter fun H : GrVertex (n - 1) V =>
      (L : Submodule F2 V) ≤ (H : Submodule F2 V)).card = 2 ^ (n - ell) - 1 := by
  classical
  have hz : zoom (n - 1) (L : Submodule F2 V) ⊤
      = Finset.univ.filter fun H : GrVertex (n - 1) V =>
        (L : Submodule F2 V) ≤ (H : Submodule F2 V) := by
    ext H
    rw [mem_zoom, Finset.mem_filter]
    simp
  have htop : Module.finrank F2 (⊤ : Submodule F2 V) = n := by
    rw [finrank_top, hn]
  have hcard := card_zoom_eq_grCard (ell := n - 1) (q := ell)
    (Q := (L : Submodule F2 V)) (W := (⊤ : Submodule F2 V)) le_top L.2 (by omega)
  rw [hz] at hcard
  rw [hcard, htop]
  have hsub : n - 1 - ell = n - ell - 1 := by omega
  rw [hsub, grCard_pred (n - ell) (by omega)]

open Boolean
open Classical in
/-- The `ℓ`-spaces inside a fixed hyperplane are the `ℓ`-spaces of that hyperplane, so there are
`grCard (n-1) ℓ` of them. -/
theorem card_below_hyperplane (H : GrVertex (n - 1) V) :
    (Finset.univ.filter fun L : GrVertex ell V =>
      (L : Submodule F2 V) ≤ (H : Submodule F2 V)).card = grCard (n - 1) ell := by
  classical
  have hz : zoom ell (⊥ : Submodule F2 V) (H : Submodule F2 V)
      = Finset.univ.filter fun L : GrVertex ell V =>
        (L : Submodule F2 V) ≤ (H : Submodule F2 V) := by
    ext L
    rw [mem_zoom, Finset.mem_filter]
    simp
  have hcard := card_zoom_bot (ell := ell) (H : Submodule F2 V)
  rw [hz] at hcard
  rw [hcard, H.2]

open Boolean
open Classical in
/-- **The dual incidence double count.**  Counting the pairs `(L, H)` with `L ⊆ H`, `dim L = ℓ`
and `H` a hyperplane, in the two orders. -/
theorem card_grVertex_mul_hyperplanes (hn : Module.finrank F2 V = n) (hell : ell < n) :
    Nat.card (GrVertex ell V) * (2 ^ (n - ell) - 1) = (2 ^ n - 1) * grCard (n - 1) ell := by
  classical
  have hcomm : ∑ L : GrVertex ell V, ∑ H : GrVertex (n - 1) V,
        (if (L : Submodule F2 V) ≤ (H : Submodule F2 V) then 1 else 0)
      = ∑ H : GrVertex (n - 1) V, ∑ L : GrVertex ell V,
        (if (L : Submodule F2 V) ≤ (H : Submodule F2 V) then 1 else 0) := Finset.sum_comm
  have hrow : ∀ L : GrVertex ell V,
      (∑ H : GrVertex (n - 1) V,
        if (L : Submodule F2 V) ≤ (H : Submodule F2 V) then 1 else 0) = 2 ^ (n - ell) - 1 := by
    intro L
    rw [← Finset.card_filter]
    exact card_hyperplanes_above L hn hell
  have hcol : ∀ H : GrVertex (n - 1) V,
      (∑ L : GrVertex ell V,
        if (L : Submodule F2 V) ≤ (H : Submodule F2 V) then 1 else 0) = grCard (n - 1) ell := by
    intro H
    rw [← Finset.card_filter]
    exact card_below_hyperplane H
  have hhyp : Nat.card (GrVertex (n - 1) V) = 2 ^ n - 1 := by
    rw [card_grVertex_eq_grCard hn, grCard_pred n (by omega)]
  rw [Finset.sum_congr rfl fun L _ => hrow L, Finset.sum_congr rfl fun H _ => hcol H,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hhyp] at hcomm
  simpa [mul_comm] using hcomm

end DualCount

/-- **The dual recursion for `grCard`.**  The number of pairs `L ⊆ H` with `dim L = ℓ` and `H` a
hyperplane, counted in the two orders. -/
theorem grCard_dual_incidence (n ell : ℕ) (hell : ell < n) :
    grCard n ell * (2 ^ (n - ell) - 1) = (2 ^ n - 1) * grCard (n - 1) ell := by
  have hfr : Module.finrank F2 (Fin n → F2) = n := Module.finrank_fin_fun F2
  rw [grCard, ← card_grVertex_mul_hyperplanes (V := Fin n → F2) hfr hell]

/-- **The matching lower hyperplane-density estimate.**  When `ell < n`, a fixed hyperplane
contains at least a `2^(-(ell+1))` share of all `ell`-spaces.  This is the lower estimate used
for the one-hyperplane term in the inclusion–exclusion of DKKMS Section 3.2. -/
theorem grCard_le_pow_mul_hyperplane (n ell : ℕ) (hell : ell < n) :
    grCard n ell ≤ 2 ^ (ell + 1) * grCard (n - 1) ell := by
  have hfactor : 2 ^ (ell + 1) * 2 ^ (n - ell) = 2 ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hsmall : 2 ^ (ell + 1) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnumeric : 2 ^ n - 1 ≤ 2 ^ (ell + 1) * (2 ^ (n - ell) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, hfactor, pow_succ]
    omega
  have hmul : grCard n ell * (2 ^ (n - ell) - 1) ≤
      (2 ^ (ell + 1) * grCard (n - 1) ell) * (2 ^ (n - ell) - 1) := by
    rw [grCard_dual_incidence n ell hell]
    calc
      (2 ^ n - 1) * grCard (n - 1) ell
          ≤ (2 ^ (ell + 1) * (2 ^ (n - ell) - 1)) * grCard (n - 1) ell :=
        Nat.mul_le_mul_right _ hnumeric
      _ = (2 ^ (ell + 1) * grCard (n - 1) ell) * (2 ^ (n - ell) - 1) := by ring
  have hpos : 0 < 2 ^ (n - ell) - 1 := by
    have htwo : 2 ≤ 2 ^ (n - ell) := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n - ell) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **The hyperplane density bound, integral form.**  `grCard (n-1) ℓ · 2^ℓ ≤ 2 · grCard n ℓ`:
an `ℓ`-space lies inside a fixed hyperplane with probability at most `2·2^{-ℓ}`.

The factor `2` replaces the exact `(2^{n-ℓ}-1)/(2^n-1)` and is what makes the statement hold at
*every* `n` and `ℓ`, including the degenerate ranges (`ℓ ≥ n`, where the left side is `0` except
in the doubly degenerate case `n = ℓ = 0`). -/
theorem grCard_hyperplane_le (n ell : ℕ) : grCard (n - 1) ell * 2 ^ ell ≤ 2 * grCard n ell := by
  rcases Nat.lt_or_ge (n - 1) ell with hbig | hsmall
  · rw [grCard_eq_zero hbig]
    simp
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : ell = 0 := by omega
      subst this
      simp [grCard_zero]
    · have hell : ell < n := by omega
      have hpos : 0 < 2 ^ n - 1 := by
        have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        simp only [pow_one] at this
        omega
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      have hrec := grCard_dual_incidence n ell hell
      have hstep : (2 ^ (n - ell) - 1) * 2 ^ ell ≤ 2 ^ n := by
        calc (2 ^ (n - ell) - 1) * 2 ^ ell ≤ 2 ^ (n - ell) * 2 ^ ell := by
              exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = 2 ^ n := by rw [← pow_add]; congr 1; omega
      have hhalf : 2 ^ n ≤ 2 * (2 ^ n - 1) := by
        have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        simp only [pow_one] at this
        omega
      calc grCard (n - 1) ell * 2 ^ ell * (2 ^ n - 1)
          = (2 ^ n - 1) * grCard (n - 1) ell * 2 ^ ell := by ring
        _ = grCard n ell * (2 ^ (n - ell) - 1) * 2 ^ ell := by rw [hrec]
        _ = grCard n ell * ((2 ^ (n - ell) - 1) * 2 ^ ell) := by ring
        _ ≤ grCard n ell * 2 ^ n := Nat.mul_le_mul_left _ hstep
        _ ≤ grCard n ell * (2 * (2 ^ n - 1)) := Nat.mul_le_mul_left _ hhalf
        _ = 2 * grCard n ell * (2 ^ n - 1) := by ring

/-- **The hyperplane density bound, real form.**  A uniform `ℓ`-space lies inside a fixed
hyperplane of an `n`-dimensional space with probability at most `2/2^ℓ`. -/
theorem density_hyperplane_le {n ell : ℕ} (hell : ell ≤ n) :
    (grCard (n - 1) ell : ℝ) / grCard n ell ≤ 2 / 2 ^ ell := by
  have hpos : (0 : ℝ) < (grCard n ell : ℝ) := by
    exact_mod_cast grCard_pos hell
  rw [div_le_div_iff₀ hpos (by positivity)]
  have h := (Nat.cast_le (α := ℝ)).2 (grCard_hyperplane_le n ell)
  push_cast at h
  linarith

/-! ## Iterating: subspaces of codimension `c` -/

/-- **The codimension-`c` density bound, integral form.**  Iterating `grCard_hyperplane_le`:
`grCard (n-c) ℓ · 2^{cℓ} ≤ 2^c · grCard n ℓ`.

This is what the inclusion–exclusion of Section 3.2 needs: the events `E_i = {L ⊆ W_i}` have
`Pr[E_i] ≈ 2^{-ℓ}` (the case `c = 1`) and `Pr[E_i ∧ E_j] ≈ 2^{-2ℓ}` (the case `c = 2`, since
`W_i ⊓ W_j` has codimension `2` when the hyperplanes are in general position). -/
theorem grCard_codim_le (c n ell : ℕ) :
    grCard (n - c) ell * 2 ^ (c * ell) ≤ 2 ^ c * grCard n ell := by
  induction c with
  | zero => simp
  | succ c ih =>
      have hstep : grCard (n - (c + 1)) ell * 2 ^ ell ≤ 2 * grCard (n - c) ell := by
        have hsub : n - (c + 1) = n - c - 1 := by omega
        rw [hsub]
        exact grCard_hyperplane_le (n - c) ell
      calc grCard (n - (c + 1)) ell * 2 ^ ((c + 1) * ell)
          = grCard (n - (c + 1)) ell * 2 ^ ell * 2 ^ (c * ell) := by
            rw [mul_assoc, ← pow_add]
            congr 2
            ring
        _ ≤ 2 * grCard (n - c) ell * 2 ^ (c * ell) := Nat.mul_le_mul_right _ hstep
        _ = 2 * (grCard (n - c) ell * 2 ^ (c * ell)) := by ring
        _ ≤ 2 * (2 ^ c * grCard n ell) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (c + 1) * grCard n ell := by ring

/-- **The codimension-`c` density bound, real form.**  For `ℓ ≤ n`,
`grCard (n-c) ℓ / grCard n ℓ ≤ 2^c / 2^{cℓ}`. -/
theorem density_codim_le {c n ell : ℕ} (hell : ell ≤ n) :
    (grCard (n - c) ell : ℝ) / grCard n ell ≤ 2 ^ c / 2 ^ (c * ell) := by
  have hpos : (0 : ℝ) < (grCard n ell : ℝ) := by
    exact_mod_cast grCard_pos hell
  rw [div_le_div_iff₀ hpos (by positivity)]
  have h := (Nat.cast_le (α := ℝ)).2 (grCard_codim_le c n ell)
  push_cast at h
  linarith

/-! ## The shapes Section 3 uses -/

section Applications

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell n q : ℕ}

/-- Density of `ℓ`-spaces inside a fixed hyperplane, bounded by `2 / 2^ℓ`.
This estimate is used by `UniqueGames.DKKMS.zoomIn_counterexample` (DKKMS Section 3.1). -/
theorem density_below_hyperplane {H : Submodule F2 V} (hn : Module.finrank F2 V = n)
    (hH : Module.finrank F2 H + 1 = n) (hell : ell ≤ n) :
    ((zoom ell ⊥ H).card : ℝ) / Nat.card (GrVertex ell V) ≤ 2 / 2 ^ ell := by
  have hz : (zoom ell (⊥ : Submodule F2 V) H).card = grCard (n - 1) ell := by
    rw [card_zoom_bot H ell]
    congr 1
    omega
  rw [hz, card_grVertex_eq_grCard hn]
  exact density_hyperplane_le hell

/-- **A test-fiber estimate for DKKMS Section 3.2.**  If an `(ell-1)`-space `Lp` lies in a
hyperplane `H`, at least one third of its `ell`-dimensional extensions remain in `H`.  In quotient
coordinates the ratio is `(2^(n-ell)-1)/(2^(n-ell+1)-1)`. -/
theorem one_third_le_extension_density_below_hyperplane
    {Lp H : Submodule F2 V} (hn : Module.finrank F2 V = n)
    (hH : Module.finrank F2 H + 1 = n) (hLp : Module.finrank F2 Lp = ell - 1)
    (hLpH : Lp ≤ H) (hell : 1 ≤ ell) (helln : ell < n) :
    (1 : ℝ) / 3 ≤ ((zoom ell Lp H).card : ℝ) / (zoom ell Lp ⊤).card := by
  have hin : (zoom ell Lp H).card = grCard (n - ell) 1 := by
    rw [card_zoom_eq_grCard hLpH hLp (by omega)]
    have hdim : Module.finrank F2 H - (ell - 1) = n - ell := by omega
    have hstep : ell - (ell - 1) = 1 := by omega
    rw [hdim, hstep]
  have hout : (zoom ell Lp ⊤).card = grCard (n - ell + 1) 1 := by
    rw [card_zoom_eq_grCard le_top hLp (by omega)]
    rw [finrank_top, hn]
    congr 2 <;> omega
  rw [hin, hout, grCard_one, grCard_one, Grassmann.Counting.cast_two_pow_sub_one, Grassmann.Counting.cast_two_pow_sub_one]
  have hpow : (2 : ℝ) ^ (n - ell + 1) = 2 * 2 ^ (n - ell) := by
    rw [pow_succ]
    ring
  have htwo : (2 : ℝ) ≤ 2 ^ (n - ell) := by
    calc
      (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (n - ell) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hden : (0 : ℝ) < 2 ^ (n - ell + 1) - 1 := by
    rw [hpow]
    nlinarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden]
  rw [hpow]
  nlinarith

/-- **The density of `ℓ`-spaces inside a fixed subspace of codimension `c`.**  The intersection
`W_{i₁} ⊓ … ⊓ W_{i_c}` of `c` hyperplanes in general position is such a subspace, which is how
Section 3.2's inclusion–exclusion uses this. -/
theorem density_below_codim {H : Submodule F2 V} {c : ℕ} (hn : Module.finrank F2 V = n)
    (hH : Module.finrank F2 H + c = n) (hell : ell ≤ n) :
    ((zoom ell ⊥ H).card : ℝ) / Nat.card (GrVertex ell V) ≤ 2 ^ c / 2 ^ (c * ell) := by
  have hz : (zoom ell (⊥ : Submodule F2 V) H).card = grCard (n - c) ell := by
    rw [card_zoom_bot H ell]
    congr 1
    omega
  rw [hz, card_grVertex_eq_grCard hn]
  exact density_codim_le hell

omit [Finite V] in
/-- A nonzero functional has a kernel of codimension one. -/
theorem _root_.Grassmann.Counting.finrank_ker_add_one {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) :
    Module.finrank F2 (LinearMap.ker φ) + 1 = Module.finrank F2 V := by
  have hne : LinearMap.range φ ≠ ⊥ := fun h => hφ (LinearMap.range_eq_bot.1 h)
  have h0 : Module.finrank F2 (LinearMap.range φ) ≠ 0 :=
    fun h => hne (Submodule.finrank_eq_zero.1 h)
  have hle : Module.finrank F2 (LinearMap.range φ) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range φ)
  have := LinearMap.finrank_range_add_finrank_ker φ
  omega

/-- **The density of `ℓ`-spaces annihilated by a nonzero functional.**  The form Section 3.1
needs: agreement with a global `g` forces `L ⊆ ker(f_x - g)`, and that kernel is a hyperplane
whenever `f_x ≠ g`. -/
theorem density_below_ker {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) (hn : Module.finrank F2 V = n)
    (hell : ell ≤ n) :
    ((zoom ell ⊥ (LinearMap.ker φ)).card : ℝ) / Nat.card (GrVertex ell V) ≤ 2 / 2 ^ ell := by
  refine density_below_hyperplane hn ?_ hell
  rw [Grassmann.Counting.finrank_ker_add_one hφ, hn]

/-- Density of `ℓ`-spaces inside a hyperplane after a zoom-in, used by
`UniqueGames.DKKMS.hyperplane_counterexample` (DKKMS Section 3.2).  After zooming in on a
`q`-dimensional `Q ⊆ H`, the window `Zoom[Q,X]` is a Grassmannian of dimension `ℓ-q` in a space
of dimension `n-q`, and `H/Q` is a hyperplane of it. -/
theorem density_zoom_below_le {Q H : Submodule F2 V} (hQH : Q ≤ H)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell) (hn : Module.finrank F2 V = n)
    (hH : Module.finrank F2 H + 1 = n) (hell : ell ≤ n) :
    ((zoom ell Q H).card : ℝ) / (zoom ell Q ⊤).card ≤ 2 / 2 ^ (ell - q) := by
  have htop : Module.finrank F2 (⊤ : Submodule F2 V) = n := by rw [finrank_top, hn]
  have h1 : (zoom ell Q H).card = grCard (n - q - 1) (ell - q) := by
    rw [card_zoom_eq_grCard hQH hQ hq]
    congr 1
    omega
  have h2 : (zoom ell Q (⊤ : Submodule F2 V)).card = grCard (n - q) (ell - q) := by
    rw [card_zoom_eq_grCard le_top hQ hq, htop]
  rw [h1, h2]
  have hsub : n - q - 1 = n - q - 1 := rfl
  have := density_hyperplane_le (n := n - q) (ell := ell - q) (by omega)
  simpa [hsub] using this

/-- **The zoom-relative codimension-`c` estimate.**  After quotienting by a `q`-space `Q`, a
codimension-`c` ambient subspace containing `Q` still has codimension `c`; hence its share of
`Zoom[Q,X]` is at most `2^c / 2^(c*(ell-q))`. -/
theorem density_zoom_below_codim_le {Q H : Submodule F2 V} {c : ℕ} (hQH : Q ≤ H)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell) (hn : Module.finrank F2 V = n)
    (hH : Module.finrank F2 H + c = n) (hell : ell ≤ n) :
    ((zoom ell Q H).card : ℝ) / (zoom ell Q ⊤).card ≤
      2 ^ c / 2 ^ (c * (ell - q)) := by
  have htop : Module.finrank F2 (⊤ : Submodule F2 V) = n := by rw [finrank_top, hn]
  have h1 : (zoom ell Q H).card = grCard (n - q - c) (ell - q) := by
    rw [card_zoom_eq_grCard hQH hQ hq]
    congr 1
    omega
  have h2 : (zoom ell Q (⊤ : Submodule F2 V)).card = grCard (n - q) (ell - q) := by
    rw [card_zoom_eq_grCard le_top hQ hq, htop]
  rw [h1, h2]
  have := density_codim_le (c := c) (n := n - q) (ell := ell - q) (by omega)
  simpa only [Nat.sub_sub] using this

end Applications

end Grassmann
