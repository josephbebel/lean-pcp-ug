import Grassmann.Graph.ZoomWindow

/-!
# Counting `ℓ`-dimensional subspaces over `F₂`

A uniformly sampled ℓ-dimensional subspace meets a fixed h-dimensional subspace
nontrivially with probability at most `2^{h+ℓ+1}/2^n`, for `1 ≤ ℓ ≤ n = dim X`.
The proof uses the incidence recursion

```
grCard n ℓ · (2^ℓ - 1) = (2^n - 1) · grCard (n-1) (ℓ-1)
```

obtained by double counting pairs `(v, L)` with `0 ≠ v ∈ L`. A union bound over
the nonzero vectors of H then gives the intersection estimate.

`grCard n ℓ` counts subspaces in the model `Fin n → F₂`.
`Grassmann.Counting.GaussianBinom` identifies it with `Grassmann.Affine.LinFlat.gaussianBinom`
and relates the corresponding quotient-window counts. This module supplies the
incidence arithmetic and union bounds without needing a closed product formula. They are used in
Sections 3, 4.2 and 5.2 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the
2-to-1 Games Conjecture?", and in Khot–Minzer–Safra, "On Independent Sets, 2-to-2 Games and
Grassmann Graphs".

## Contents

* `grCard_eq_zero`: there are no `ℓ`-spaces when `ℓ` exceeds the ambient dimension;
* `grVertexCongr` / `card_grVertex_eq_grCard`: the Grassmannian cardinality depends only on the
  dimension;
* `card_through_vector`: `#{L ∈ Gr(V,ℓ) : v ∈ L} = grCard (n-1) (ℓ-1)` for `v ≠ 0`;
* `grCard_mul_pow_sub_one`: the recursion above;
* `card_meets_le`: the union bound `#{L : L ⊓ H ≠ ⊥} ≤ (2^h - 1)·grCard (n-1) (ℓ-1)`;
* `card_meets_mul_le`: the same, cleared of denominators against `grCard n ℓ`;
* `density_meets_le`, `density_meets_le_exact`: the probability bounds `≤ 2^{h+ℓ+1}/2^n` and
  `≤ 2^{h+ℓ}/2^n`;
* `grVertexBelowEquiv`, `card_zoom_eq_grCard`: the `ℓ`-spaces inside a subspace, and the size
  of a zoom window `Zoom[Q, W]`;
* `grCard_zero`, `grCard_one`, `grCard_pred`: the values `[n choose 0]₂`, `[n choose 1]₂`,
  `[n choose n-1]₂`;
* `card_meetsWithin_le`, `density_meetsWithin_le`, `density_meetsWithin_le_exact`: the union
  bounds relative to a subspace `W`;
* `card_meets_above_le`: the count of bad `ℓ`-spaces one dimension above a fixed subspace.
-/

noncomputable section

namespace Grassmann


open scoped BigOperators
open Boolean

universe u u'

/-! ## The Grassmannian cardinality depends only on the dimension -/

section Congr

variable {V : Type u} {W : Type u'} [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W]

/-- A linear equivalence carries `ℓ`-spaces to `ℓ`-spaces, bijectively. -/
def grVertexCongr (e : V ≃ₗ[F2] W) (ell : ℕ) : GrVertex ell V ≃ GrVertex ell W :=
  (Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv fun L => by
    show Module.finrank F2 L = ell ↔ Module.finrank F2 (Submodule.map (e : V →ₗ[F2] W) L) = ell
    rw [e.finrank_map_eq]

/-- Linearly equivalent spaces have equally many `ℓ`-spaces. -/
theorem card_grVertex_congr (e : V ≃ₗ[F2] W) (ell : ℕ) :
    Nat.card (GrVertex ell V) = Nat.card (GrVertex ell W) :=
  Nat.card_congr (grVertexCongr e ell)

end Congr

/-- **`grCard n ℓ`**: the number of `ℓ`-dimensional subspaces of an `n`-dimensional `F₂`-space,
i.e. the Gaussian binomial coefficient `[n choose ℓ]_2`.  It is pinned to the model `Fin n → F₂`;
`card_grVertex_eq_grCard` says every `n`-dimensional space gives the same number. -/
def grCard (n ell : ℕ) : ℕ := Nat.card (GrVertex ell (Fin n → F2))

/-- There is no `ℓ`-dimensional subspace of an `n`-dimensional space when `ℓ > n`. -/
theorem grCard_eq_zero {n ell : ℕ} (h : n < ell) : grCard n ell = 0 := by
  have hempty : IsEmpty (GrVertex ell (Fin n → F2)) := by
    refine ⟨fun L => ?_⟩
    have h1 : Module.finrank F2 (L : Submodule F2 (Fin n → F2))
        ≤ Module.finrank F2 (Fin n → F2) := Submodule.finrank_le _
    rw [L.2, Module.finrank_fin_fun] at h1
    omega
  rw [grCard]
  exact @Nat.card_of_isEmpty _ hempty

section Model

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Module.Finite F2 V]

/-- Any space of dimension `n` has `grCard n ℓ` subspaces of dimension `ℓ`. -/
theorem card_grVertex_eq_grCard {n ell : ℕ} (hn : Module.finrank F2 V = n) :
    Nat.card (GrVertex ell V) = grCard n ell := by
  have hfr : Module.finrank F2 V = Module.finrank F2 (Fin n → F2) := by
    rw [hn, Module.finrank_fin_fun]
  exact card_grVertex_congr (LinearEquiv.ofFinrankEq V (Fin n → F2) hfr) ell

end Model

/-! ## Spaces through a fixed nonzero vector -/

section Through

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell n : ℕ}

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- The `ℓ`-spaces containing a fixed vector `v` are exactly the zoom window `Zoom[⟨v⟩, X]`. -/
theorem zoom_span_singleton_eq (v : V) (ell : ℕ) :
    zoom ell (Submodule.span F2 {v}) ⊤
      = Finset.univ.filter fun L : GrVertex ell V => v ∈ (L : Submodule F2 V) := by
  classical
  ext L
  rw [mem_zoom, Finset.mem_filter]
  simp [Submodule.span_singleton_le_iff_mem]

open Boolean
open Classical in
/-- **The count of `ℓ`-spaces through a fixed nonzero vector.**  Quotienting by `⟨v⟩` turns them
into the `(ℓ-1)`-spaces of an `(n-1)`-dimensional space, so the count is `grCard (n-1) (ℓ-1)`;
in particular it does not depend on `v`. That independence is what makes the double count
`card_grVertex_mul_pow_sub_one` work. -/
theorem card_through_vector {v : V} (hv : v ≠ 0) (hell : 1 ≤ ell)
    (hn : Module.finrank F2 V = n) :
    (Finset.univ.filter fun L : GrVertex ell V => v ∈ (L : Submodule F2 V)).card
      = grCard (n - 1) (ell - 1) := by
  classical
  set Q : Submodule F2 V := Submodule.span F2 {v} with hQ
  have hQrank : Module.finrank F2 Q = 1 := by
    rw [hQ]
    exact finrank_span_singleton hv
  have hcard := card_zoom (ell := ell) (q := 1) Q ⊤ le_top hQrank hell
  rw [zoom_span_singleton_eq v ell] at hcard
  rw [hcard]
  -- the constraint `K ≤ map Q.mkQ ⊤` is vacuous
  have htop : Submodule.map Q.mkQ (⊤ : Submodule F2 V) = ⊤ := by
    rw [Submodule.map_top, Submodule.range_mkQ]
  have hsub : Nat.card {K : GrVertex (ell - 1) (V ⧸ Q) //
      (K : Submodule F2 (V ⧸ Q)) ≤ Submodule.map Q.mkQ ⊤}
      = Nat.card (GrVertex (ell - 1) (V ⧸ Q)) := by
    refine Nat.card_congr (Equiv.subtypeUnivEquiv fun K => ?_)
    rw [htop]
    exact le_top
  rw [hsub]
  refine card_grVertex_eq_grCard ?_
  have := Submodule.finrank_quotient_add_finrank (R := F2) Q
  omega

end Through

/-! ## The double count -/

section DoubleCount

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [Module.Finite F2 V]
variable {ell n : ℕ}

omit [Module.Finite F2 V] in
/-- The number of elements of a subspace of dimension `d` is `2^d`. -/
theorem card_submodule_eq (P : Submodule F2 V) :
    Nat.card P = 2 ^ Module.finrank F2 P := by
  classical
  have : Fintype.card P = Fintype.card F2 ^ Module.finrank F2 P :=
    Module.card_eq_pow_finrank (K := F2) (V := P)
  rw [Nat.card_eq_fintype_card, this, ZMod.card]

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- A subspace `P` has `2^(dim P) - 1` nonzero vectors, counted as a `Finset` of `V`. -/
theorem card_filter_mem_erase_zero (P : Submodule F2 V) :
    ((Finset.univ.filter fun v : V => v ∈ P).erase 0).card = 2 ^ Module.finrank F2 P - 1 := by
  classical
  have hmem : (0 : V) ∈ Finset.univ.filter fun v : V => v ∈ P := by
    simp
  rw [Finset.card_erase_of_mem hmem]
  congr 1
  rw [← Fintype.card_subtype]
  rw [← Nat.card_eq_fintype_card (α := {v : V // v ∈ P}), card_submodule_eq P]

/-- **The incidence double count.**  Counting pairs `(v, L)` with `0 ≠ v ∈ L` in the two orders
gives `|Gr(V,ℓ)| · (2^ℓ - 1) = (2^n - 1) · grCard (n-1) (ℓ-1)`. -/
theorem card_grVertex_mul_pow_sub_one (hell : 1 ≤ ell) (hn : Module.finrank F2 V = n) :
    Nat.card (GrVertex ell V) * (2 ^ ell - 1) = (2 ^ n - 1) * grCard (n - 1) (ell - 1) := by
  classical
  set S : Finset V := (Finset.univ.filter fun v : V => v ∈ (⊤ : Submodule F2 V)).erase 0 with hS
  have hScard : S.card = 2 ^ n - 1 := by
    rw [hS, card_filter_mem_erase_zero (⊤ : Submodule F2 V)]
    simp [hn]
  have hmemS : ∀ v : V, v ∈ S ↔ v ≠ 0 := by
    intro v; simp [hS]
  -- the two ways of counting the incidence indicator
  have hcomm : ∑ L : GrVertex ell V, ∑ v ∈ S,
        (if v ∈ (L : Submodule F2 V) then 1 else 0)
      = ∑ v ∈ S, ∑ L : GrVertex ell V,
        (if v ∈ (L : Submodule F2 V) then 1 else 0) := Finset.sum_comm
  -- row sums: `L` has `2^ℓ - 1` nonzero vectors
  have hrow : ∀ L : GrVertex ell V,
      (∑ v ∈ S, if v ∈ (L : Submodule F2 V) then 1 else 0) = 2 ^ ell - 1 := by
    intro L
    rw [← Finset.card_filter]
    have : S.filter (fun v => v ∈ (L : Submodule F2 V))
        = (Finset.univ.filter fun v : V => v ∈ (L : Submodule F2 V)).erase 0 := by
      ext v; simp [hS, and_comm]
    rw [this, card_filter_mem_erase_zero, L.2]
  -- column sums: each nonzero `v` lies in `grCard (n-1) (ℓ-1)` spaces
  have hcol : ∀ v ∈ S, (∑ L : GrVertex ell V, if v ∈ (L : Submodule F2 V) then 1 else 0)
      = grCard (n - 1) (ell - 1) := by
    intro v hv
    rw [← Finset.card_filter]
    exact card_through_vector ((hmemS v).1 hv) hell hn
  rw [Finset.sum_congr rfl fun L _ => hrow L, Finset.sum_congr rfl hcol,
    Finset.sum_const, Finset.sum_const, hScard, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hcomm
  simpa [mul_comm] using hcomm

/-- **The recursion for `grCard`.**  Holds for every `n` and every `ℓ ≥ 1`, including the
degenerate ranges: for `ℓ > n` both sides are `0`, and for `n = 0` both sides are `0`. -/
theorem grCard_mul_pow_sub_one (n ell : ℕ) (hell : 1 ≤ ell) :
    grCard n ell * (2 ^ ell - 1) = (2 ^ n - 1) * grCard (n - 1) (ell - 1) := by
  have hfr : Module.finrank F2 (Fin n → F2) = n := Module.finrank_fin_fun F2
  rw [grCard, ← card_grVertex_mul_pow_sub_one (V := Fin n → F2) hell hfr]

end DoubleCount

/-! ## The union bound: a random `ℓ`-space misses a fixed `h`-space -/

section Meets

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [Module.Finite F2 V]
variable {ell n h : ℕ}

open Boolean
open Classical in
/-- The `ℓ`-spaces that meet `H` nontrivially: the bad event of DKKMS Sections 3.1, 3.2 and
4.2. -/
def meetsSet (ell : ℕ) (H : Submodule F2 V) : Finset (GrVertex ell V) :=
  Finset.univ.filter fun L => (L : Submodule F2 V) ⊓ H ≠ ⊥

omit [Module.Finite F2 V] in
theorem mem_meetsSet {H : Submodule F2 V} {L : GrVertex ell V} :
    L ∈ meetsSet ell H ↔ (L : Submodule F2 V) ⊓ H ≠ ⊥ := by
  classical
  rw [meetsSet, Finset.mem_filter]
  exact ⟨fun hx => hx.2, fun hx => ⟨Finset.mem_univ _, hx⟩⟩

omit [Module.Finite F2 V] in
/-- An `ℓ`-space meeting `H` contains a *nonzero* vector of `H`. -/
theorem exists_mem_of_mem_meetsSet {H : Submodule F2 V} {L : GrVertex ell V}
    (hL : L ∈ meetsSet ell H) :
    ∃ v : V, v ≠ 0 ∧ v ∈ H ∧ v ∈ (L : Submodule F2 V) := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (mem_meetsSet.1 hL)
  exact ⟨v, hv0, hv.2, hv.1⟩

/-- **The union bound.**  Every bad `L` passes through one of the `2^h - 1` nonzero vectors of
`H`, and each such vector lies in `grCard (n-1) (ℓ-1)` spaces. -/
theorem card_meets_le {H : Submodule F2 V} (hH : Module.finrank F2 H = h) (hell : 1 ≤ ell)
    (hn : Module.finrank F2 V = n) :
    (meetsSet ell H).card ≤ (2 ^ h - 1) * grCard (n - 1) (ell - 1) := by
  classical
  set S : Finset V := (Finset.univ.filter fun v : V => v ∈ H).erase 0 with hS
  have hScard : S.card = 2 ^ h - 1 := by
    rw [hS, card_filter_mem_erase_zero H, hH]
  have hsub : meetsSet ell H ⊆
      S.biUnion fun v => Finset.univ.filter fun L : GrVertex ell V => v ∈ (L : Submodule F2 V) := by
    intro L hL
    obtain ⟨v, hv0, hvH, hvL⟩ := exists_mem_of_mem_meetsSet hL
    refine Finset.mem_biUnion.2 ⟨v, ?_, ?_⟩
    · simp [hS, hv0, hvH]
    · simp [hvL]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hterm : ∀ v ∈ S,
      (Finset.univ.filter fun L : GrVertex ell V => v ∈ (L : Submodule F2 V)).card
        = grCard (n - 1) (ell - 1) := by
    intro v hv
    have hv0 : v ≠ 0 := by simpa [hS] using (Finset.mem_erase.1 hv).1
    exact card_through_vector hv0 hell hn
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hScard]
  simp

/-- **The union bound, cleared of denominators.**  Multiplying `card_meets_le` by `2^n - 1` and
using the recursion turns `grCard (n-1) (ℓ-1)` into `grCard n ℓ`:

`#bad · (2^n - 1) ≤ (2^h - 1) · (2^ℓ - 1) · |Gr(V,ℓ)|`.

Dividing, this is the familiar `Pr[L ⊓ H ≠ 0] ≤ (2^h-1)(2^ℓ-1)/(2^n-1)`. -/
theorem card_meets_mul_le {H : Submodule F2 V} (hH : Module.finrank F2 H = h) (hell : 1 ≤ ell)
    (hn : Module.finrank F2 V = n) :
    (meetsSet ell H).card * (2 ^ n - 1)
      ≤ (2 ^ h - 1) * ((2 ^ ell - 1) * Nat.card (GrVertex ell V)) := by
  have h1 := Nat.mul_le_mul_right (2 ^ n - 1) (card_meets_le hH hell hn)
  refine h1.trans (le_of_eq ?_)
  have h2 := card_grVertex_mul_pow_sub_one (V := V) hell hn
  calc (2 ^ h - 1) * grCard (n - 1) (ell - 1) * (2 ^ n - 1)
      = (2 ^ h - 1) * ((2 ^ n - 1) * grCard (n - 1) (ell - 1)) := by ring
    _ = (2 ^ h - 1) * (Nat.card (GrVertex ell V) * (2 ^ ell - 1)) := by rw [h2]
    _ = (2 ^ h - 1) * ((2 ^ ell - 1) * Nat.card (GrVertex ell V)) := by ring

/-! ### The real-valued probability bound -/

end Meets

/-- The arithmetic core of `density_meets_le`, isolated so that the `nlinarith` calls are small.
Read `x = 2^h`, `y = 2^ℓ`, `z = 2^n`, `A = #bad`, `N = |Gr(V,ℓ)|`: from
`A(z-1) ≤ (x-1)(y-1)N` and `z ≥ 2` one gets `Az ≤ 2xyN`, the factor `2` coming from
`z - 1 ≥ z/2`. -/
theorem density_bound_arith {A N x y z : ℝ} (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 2 ≤ z)
    (hkey : A * (z - 1) ≤ (x - 1) * ((y - 1) * N)) :
    A * z ≤ 2 * (x * (y * N)) := by
  have h1 : A * (z / 2) ≤ A * (z - 1) := by nlinarith
  have h2 : (x - 1) * ((y - 1) * N) ≤ x * (y * N) := by nlinarith
  linarith

/-- The same cleared-denominator estimate without the factor `2`, when the bad mass is
bounded by the total mass: from `A(z-1) ≤ (x-1)(y-1)N` and `A ≤ N` one gets `Az ≤ xyN`.
This is the arithmetic behind `density_meets_le_exact`. -/
theorem density_bound_arith_exact {A N x y z : ℝ} (hN : 0 ≤ N) (hAN : A ≤ N)
    (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hkey : A * (z - 1) ≤ (x - 1) * ((y - 1) * N)) :
    A * z ≤ x * (y * N) := by
  have hsum : 0 ≤ x + y - 2 := by linarith
  have hprod : 0 ≤ (x + y - 2) * N := mul_nonneg hsum hN
  calc
    A * z = A * (z - 1) + A := by ring
    _ ≤ (x - 1) * ((y - 1) * N) + N := add_le_add hkey hAN
    _ = x * (y * N) - (x + y - 2) * N := by ring
    _ ≤ x * (y * N) := sub_le_self _ hprod

section Meets

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [Module.Finite F2 V]
variable {ell n h : ℕ}

/-- Casting `(2^m - 1 : ℕ)` into `ℝ`. -/
theorem _root_.Grassmann.Counting.cast_two_pow_sub_one (m : ℕ) : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  ring

/-- **`Pr[L ⊓ H ≠ 0] ≤ 2^{h+ℓ+1}/2^n`** for a uniform `L ∈ Gr(V,ℓ)`.

The incidence union bound gives `(2^h-1)(2^ℓ-1)/(2^n-1)` as an upper bound
(`card_meets_mul_le`); the stated form loses a factor `2` by replacing `2^n - 1` with `2^n/2`,
which is what makes it usable without case analysis.

The hypotheses `1 ≤ ℓ ≤ n` support the double-counting proof and ensure the quotient
is a probability over a nonempty Grassmannian. The displayed inequality also holds
in the degenerate ranges: at `ℓ = 0` the numerator is zero, and at `ℓ > n` the
Grassmannian is empty and the quotient is `0/0 = 0`. -/
theorem density_meets_le {H : Submodule F2 V} (hH : Module.finrank F2 H = h) (hell : 1 ≤ ell)
    (helln : ell ≤ n) (hn : Module.finrank F2 V = n) :
    ((meetsSet ell H).card : ℝ) / Nat.card (GrVertex ell V) ≤ 2 ^ (h + ell + 1) / 2 ^ n := by
  classical
  have hn1 : 1 ≤ n := le_trans hell helln
  have hne : Nonempty (GrVertex ell V) := grVertex_nonempty (by rw [hn]; exact helln)
  have hNpos : 0 < Nat.card (GrVertex ell V) := Nat.card_pos
  have hNp : (0 : ℝ) < (Nat.card (GrVertex ell V) : ℝ) := by exact_mod_cast hNpos
  -- cast the integral inequality
  have hcast : ((meetsSet ell H).card : ℝ) * ((2 : ℝ) ^ n - 1)
      ≤ ((2 : ℝ) ^ h - 1) * (((2 : ℝ) ^ ell - 1) * (Nat.card (GrVertex ell V) : ℝ)) := by
    have h0 := (Nat.cast_le (α := ℝ)).2 (card_meets_mul_le hH hell hn)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Grassmann.Counting.cast_two_pow_sub_one, Grassmann.Counting.cast_two_pow_sub_one,
      Grassmann.Counting.cast_two_pow_sub_one] at h0
    exact h0
  have hz : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn1
  have hx : (1 : ℝ) ≤ (2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
  have hy : (1 : ℝ) ≤ (2 : ℝ) ^ ell := one_le_pow₀ (by norm_num)
  have hmain := density_bound_arith (A := ((meetsSet ell H).card : ℝ))
    (N := (Nat.card (GrVertex ell V) : ℝ)) (x := (2 : ℝ) ^ h) (y := (2 : ℝ) ^ ell)
    (z := (2 : ℝ) ^ n) (by positivity) hNp.le hx hy hz hcast
  rw [div_le_div_iff₀ hNp (by positivity)]
  calc ((meetsSet ell H).card : ℝ) * (2 : ℝ) ^ n
      ≤ 2 * ((2 : ℝ) ^ h * ((2 : ℝ) ^ ell * (Nat.card (GrVertex ell V) : ℝ))) := hmain
    _ = (2 : ℝ) ^ (h + ell + 1) * (Nat.card (GrVertex ell V) : ℝ) := by
        rw [pow_add, pow_add, pow_one]; ring

/-- **`Pr[L ⊓ H ≠ 0] ≤ 2^{h+ℓ}/2^n`** for a uniform `L ∈ Gr(V,ℓ)`, assuming `1 ≤ ℓ ≤ n`.

This keeps the exact `2^n - 1` denominator from `card_meets_mul_le`; the extra factor `2` in
`density_meets_le` comes from replacing that denominator by `2^n/2`. -/
theorem density_meets_le_exact {H : Submodule F2 V} (hH : Module.finrank F2 H = h)
    (hell : 1 ≤ ell) (helln : ell ≤ n) (hn : Module.finrank F2 V = n) :
    ((meetsSet ell H).card : ℝ) / Nat.card (GrVertex ell V) ≤ 2 ^ (h + ell) / 2 ^ n := by
  classical
  have hne : Nonempty (GrVertex ell V) := grVertex_nonempty (by rw [hn]; exact helln)
  have hNpos : 0 < Nat.card (GrVertex ell V) := Nat.card_pos
  have hNp : (0 : ℝ) < (Nat.card (GrVertex ell V) : ℝ) := by exact_mod_cast hNpos
  have hcast : ((meetsSet ell H).card : ℝ) * ((2 : ℝ) ^ n - 1)
      ≤ ((2 : ℝ) ^ h - 1) * (((2 : ℝ) ^ ell - 1) *
        (Nat.card (GrVertex ell V) : ℝ)) := by
    have h0 := (Nat.cast_le (α := ℝ)).2 (card_meets_mul_le hH hell hn)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Grassmann.Counting.cast_two_pow_sub_one,
      Grassmann.Counting.cast_two_pow_sub_one, Grassmann.Counting.cast_two_pow_sub_one] at h0
    exact h0
  have hANnat : (meetsSet ell H).card ≤ Nat.card (GrVertex ell V) := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have hAN : ((meetsSet ell H).card : ℝ) ≤
      (Nat.card (GrVertex ell V) : ℝ) := by
    exact_mod_cast hANnat
  have hmain := density_bound_arith_exact
    (A := ((meetsSet ell H).card : ℝ))
    (N := (Nat.card (GrVertex ell V) : ℝ))
    (x := (2 : ℝ) ^ h) (y := (2 : ℝ) ^ ell) (z := (2 : ℝ) ^ n)
    (by positivity) hAN
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hcast
  rw [div_le_iff₀ hNp]
  calc
    ((meetsSet ell H).card : ℝ) ≤
        (2 : ℝ) ^ h * ((2 : ℝ) ^ ell *
          (Nat.card (GrVertex ell V) : ℝ)) / (2 : ℝ) ^ n := by
      apply (le_div_iff₀ (by positivity)).2
      simpa [mul_assoc] using hmain
    _ = (2 : ℝ) ^ (h + ell) / 2 ^ n *
        (Nat.card (GrVertex ell V) : ℝ) := by
      rw [pow_add]
      ring

end Meets

/-! ## `ℓ`-spaces inside a fixed subspace

Everything above is stated for the whole ambient space. The applications need it *relative* to a
zoom window, because DKKMS draws its subspaces inside `X_U` or `X_V`. The link is the
observation that the `ℓ`-spaces contained in `W` are exactly the `ℓ`-spaces of `W`.
-/

section Below

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-- **The `ℓ`-spaces of `V` contained in `W`, as the `ℓ`-spaces of `W`.**  Both directions are
`Submodule.map`/`Submodule.comap` along `W.subtype`; the dimension is preserved because
`W.subtype` is injective. -/
def grVertexBelowEquiv (W : Submodule F2 V) (ell : ℕ) :
    GrVertex ell (W : Type u) ≃ {L : GrVertex ell V // (L : Submodule F2 V) ≤ W} where
  toFun K := ⟨⟨Submodule.map W.subtype (K : Submodule F2 W), by
      show Module.finrank F2 (Submodule.map W.subtype (K : Submodule F2 W)) = ell
      rw [Submodule.finrank_map_subtype_eq]; exact K.2⟩, Submodule.map_subtype_le _ _⟩
  invFun L := ⟨Submodule.comap W.subtype (L.1 : Submodule F2 V), by
      show Module.finrank F2 (Submodule.comap W.subtype (L.1 : Submodule F2 V)) = ell
      rw [(Submodule.comapSubtypeEquivOfLe L.2).finrank_eq]; exact L.1.2⟩
  left_inv K := Subtype.ext (Submodule.comap_map_eq_of_injective W.injective_subtype _)
  right_inv L := Subtype.ext (Subtype.ext (by
      show Submodule.map W.subtype (Submodule.comap W.subtype (L.1 : Submodule F2 V)) = _
      rw [Submodule.map_comap_subtype, inf_eq_right.2 L.2]))

end Below

/-! ## Counting a zoom window -/

section ZoomCount

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell q : ℕ}

omit [Finite V] in
/-- The dimension of the image of `W` in `V/Q`, for `Q ≤ W`. -/
theorem _root_.Grassmann.Counting.finrank_map_mkQ {Q W : Submodule F2 V} (hQW : Q ≤ W) :
    Module.finrank F2 (Submodule.map Q.mkQ W) + Module.finrank F2 Q = Module.finrank F2 W := by
  have hcomap : Submodule.comap Q.mkQ (Submodule.map Q.mkQ W) = W := by
    rw [Submodule.comap_map_mkQ, sup_eq_right.2 hQW]
  have := Grassmann.Counting.finrank_comap_mkQ Q (Submodule.map Q.mkQ W)
  rw [hcomap] at this
  omega

/-- **`|Zoom[Q,W]| = grCard (dim W - q) (ℓ - q)`**, for `Q ≤ W` of dimension `q ≤ ℓ`.  The zoom
correspondence of `Grassmann.Graph.ZoomWindow` turns the window into the full Grassmannian of
`W/Q`. -/
theorem card_zoom_eq_grCard {Q W : Submodule F2 V} (hQW : Q ≤ W)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell) :
    (zoom ell Q W).card = grCard (Module.finrank F2 W - q) (ell - q) := by
  classical
  rw [card_zoom Q W hQW hQ hq]
  rw [Nat.card_congr (grVertexBelowEquiv (Submodule.map Q.mkQ W) (ell - q)).symm]
  refine card_grVertex_eq_grCard ?_
  have := Grassmann.Counting.finrank_map_mkQ hQW
  omega

/-- `|Gr(W,ℓ)|` read inside the ambient space. -/
theorem card_zoom_bot (W : Submodule F2 V) (ell : ℕ) :
    (zoom ell ⊥ W).card = grCard (Module.finrank F2 W) ell := by
  have h := card_zoom_eq_grCard (ell := ell) (q := 0) (Q := (⊥ : Submodule F2 V)) (W := W)
    bot_le (by simp) (Nat.zero_le _)
  simpa using h

end ZoomCount

/-! ## Degenerate values of `grCard` -/

/-- `[n choose 0]_2 = 1`: the only `0`-dimensional subspace is `⊥`. -/
theorem grCard_zero (n : ℕ) : grCard n 0 = 1 := by
  have hsub : Subsingleton (GrVertex 0 (Fin n → F2)) := by
    refine ⟨fun L K => GrVertex.ext ?_⟩
    rw [Submodule.finrank_eq_zero.1 L.2, Submodule.finrank_eq_zero.1 K.2]
  have hne : Nonempty (GrVertex 0 (Fin n → F2)) := ⟨⟨⊥, finrank_bot F2 _⟩⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨hsub, hne⟩

/-- `[n choose 1]_2 = 2^n - 1`: the lines are the nonzero vectors up to scalars, and over `F₂`
there are no nontrivial scalars. -/
theorem grCard_one (n : ℕ) : grCard n 1 = 2 ^ n - 1 := by
  have h := grCard_mul_pow_sub_one n 1 le_rfl
  simpa [grCard_zero] using h

/-- **`[n choose n-1]_2 = 2^n - 1` for `n ≥ 1`**: an `n`-dimensional `F₂`-space has `2^n - 1`
hyperplanes, one for each nonzero functional.  Proved by induction from the incidence recursion
`grCard_mul_pow_sub_one` rather than through the dual space. The step cancels the factor
`2^{n-1} - 1`, which is why the induction has to start at `n = 1`.

At `n = 0` the statement is false (`grCard 0 0 = 1`, while `2^0 - 1 = 0`); `grCard_pred_le`
below holds at every `n`. -/
theorem grCard_pred (n : ℕ) (hn : 1 ≤ n) : grCard n (n - 1) = 2 ^ n - 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simpa using grCard_zero 1
      · have hrec := grCard_mul_pow_sub_one (m + 1) m hm
        simp only [Nat.add_sub_cancel] at hrec
        rw [ih hm] at hrec
        have hpos : 0 < 2 ^ m - 1 := by
          have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          omega
        simpa using Nat.eq_of_mul_eq_mul_right hpos hrec

/-- The number of hyperplanes of an `n`-dimensional space is at most `2^n`, for every `n`. This is
the form of `grCard_pred` used in the union bound of the auxiliary lemma of DKKMS Section 5.2. -/
theorem grCard_pred_le (n : ℕ) : grCard n (n - 1) ≤ 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simpa using (grCard_zero 0).le
  · rw [grCard_pred n hn]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-! ## The relative union bound -/

section MeetsWithin

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [Module.Finite F2 V]
variable {ell n h : ℕ}

open Boolean
open Classical in
/-- The `ℓ`-spaces inside `W` that meet `H` nontrivially. -/
def meetsWithin (ell : ℕ) (W H : Submodule F2 V) : Finset (GrVertex ell V) :=
  (zoom ell ⊥ W).filter fun L => (L : Submodule F2 V) ⊓ H ≠ ⊥

open Boolean
omit [Module.Finite F2 V] in
open Classical in
theorem mem_meetsWithin {W H : Submodule F2 V} {L : GrVertex ell V} :
    L ∈ meetsWithin ell W H ↔
      ((L : Submodule F2 V) ≤ W ∧ (L : Submodule F2 V) ⊓ H ≠ ⊥) := by
  classical
  rw [meetsWithin, Finset.mem_filter, mem_zoom]
  exact ⟨fun hx => ⟨hx.1.2, hx.2⟩, fun hx => ⟨⟨bot_le, hx.1⟩, hx.2⟩⟩

open Boolean
open Classical in
/-- **The union bound inside a window.**  A bad `L ≤ W` passes through a nonzero vector of
`H ⊓ W` — note it is the *intersection* that counts, which is exactly why the applications need
`dim (H ⊓ W)` and not `dim H`. -/
theorem card_meetsWithin_le {W H : Submodule F2 V} (hh : Module.finrank F2 ↥(H ⊓ W) = h)
    (hell : 1 ≤ ell) :
    (meetsWithin ell W H).card ≤ (2 ^ h - 1) * grCard (Module.finrank F2 W - 1) (ell - 1) := by
  classical
  set S : Finset V := (Finset.univ.filter fun v : V => v ∈ H ⊓ W).erase 0 with hS
  have hScard : S.card = 2 ^ h - 1 := by
    rw [hS, card_filter_mem_erase_zero (H ⊓ W), hh]
  have hsub : meetsWithin ell W H ⊆ S.biUnion fun v => zoom ell (Submodule.span F2 {v}) W := by
    intro L hL
    rw [mem_meetsWithin] at hL
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hL.2
    obtain ⟨hvL, hvH⟩ := Submodule.mem_inf.1 hv
    refine Finset.mem_biUnion.2 ⟨v, ?_, ?_⟩
    · rw [hS, Finset.mem_erase, Finset.mem_filter]
      exact ⟨hv0, Finset.mem_univ _, Submodule.mem_inf.2 ⟨hvH, hL.1 hvL⟩⟩
    · exact mem_zoom.2 ⟨(Submodule.span_singleton_le_iff_mem v _).2 hvL, hL.1⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hterm : ∀ v ∈ S, (zoom ell (Submodule.span F2 {v}) W).card
      = grCard (Module.finrank F2 W - 1) (ell - 1) := by
    intro v hv
    rw [hS, Finset.mem_erase, Finset.mem_filter] at hv
    refine card_zoom_eq_grCard ?_ (finrank_span_singleton hv.1) hell
    exact (Submodule.span_singleton_le_iff_mem v _).2 (Submodule.mem_inf.1 hv.2.2).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hScard]
  simp

/-- **The relative probability bound.**  For `L` uniform in `Gr(W,ℓ)`,
`Pr[L ⊓ H ≠ 0] ≤ 2^{h+ℓ+1}/2^{dim W}` with `h = dim (H ⊓ W)`.

Both `1 ≤ ℓ` and `ℓ ≤ dim W` are needed: without the first the double count degenerates, and
without the second the window is empty and the ratio is the meaningless `0/0`. -/
theorem density_meetsWithin_le {W H : Submodule F2 V} (hh : Module.finrank F2 ↥(H ⊓ W) = h)
    (hell : 1 ≤ ell) (helln : ell ≤ Module.finrank F2 W) :
    ((meetsWithin ell W H).card : ℝ) / (zoom ell ⊥ W).card
      ≤ 2 ^ (h + ell + 1) / 2 ^ (Module.finrank F2 W) := by
  classical
  set w := Module.finrank F2 W with hw
  have hw1 : 1 ≤ w := le_trans hell helln
  -- the window is nonempty
  have hzne : (zoom ell (⊥ : Submodule F2 V) W).Nonempty :=
    zoom_nonempty bot_le (by simp) helln
  have hZpos : (0 : ℝ) < ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hzne
  have hZ : (zoom ell (⊥ : Submodule F2 V) W).card = grCard w ell := card_zoom_bot W ell
  -- clear denominators against the recursion
  have hkey : (meetsWithin ell W H).card * (2 ^ w - 1)
      ≤ (2 ^ h - 1) * ((2 ^ ell - 1) * (zoom ell (⊥ : Submodule F2 V) W).card) := by
    refine (Nat.mul_le_mul_right _ (card_meetsWithin_le hh hell)).trans (le_of_eq ?_)
    have hrec := grCard_mul_pow_sub_one w ell hell
    rw [hZ]
    calc (2 ^ h - 1) * grCard (w - 1) (ell - 1) * (2 ^ w - 1)
        = (2 ^ h - 1) * ((2 ^ w - 1) * grCard (w - 1) (ell - 1)) := by ring
      _ = (2 ^ h - 1) * (grCard w ell * (2 ^ ell - 1)) := by rw [hrec]
      _ = (2 ^ h - 1) * ((2 ^ ell - 1) * grCard w ell) := by ring
  have hcast : ((meetsWithin ell W H).card : ℝ) * ((2 : ℝ) ^ w - 1)
      ≤ ((2 : ℝ) ^ h - 1) * (((2 : ℝ) ^ ell - 1) *
        ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ)) := by
    have h0 := (Nat.cast_le (α := ℝ)).2 hkey
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Grassmann.Counting.cast_two_pow_sub_one, Grassmann.Counting.cast_two_pow_sub_one,
      Grassmann.Counting.cast_two_pow_sub_one] at h0
    exact h0
  have hz : (2 : ℝ) ≤ (2 : ℝ) ^ w := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hw1
  have hmain := density_bound_arith (A := ((meetsWithin ell W H).card : ℝ))
    (N := ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ)) (x := (2 : ℝ) ^ h) (y := (2 : ℝ) ^ ell)
    (z := (2 : ℝ) ^ w) (by positivity) hZpos.le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num)) hz hcast
  rw [div_le_div_iff₀ hZpos (by positivity)]
  calc ((meetsWithin ell W H).card : ℝ) * (2 : ℝ) ^ w
      ≤ 2 * ((2 : ℝ) ^ h * ((2 : ℝ) ^ ell *
          ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ))) := hmain
    _ = (2 : ℝ) ^ (h + ell + 1) * ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ) := by
        rw [pow_add, pow_add, pow_one]; ring

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- No `0`-dimensional space meets anything: `Gr(W,0) = {⊥}`. -/
theorem meetsWithin_zero (W H : Submodule F2 V) : meetsWithin 0 W H = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun L hL => ?_
  have hbot : (L : Submodule F2 V) = ⊥ := Submodule.finrank_eq_zero.1 L.2
  exact (mem_meetsWithin.1 hL).2 (by rw [hbot, bot_inf_eq])

/-- `density_meetsWithin_le` with the hypothesis `1 ≤ ℓ` removed: at `ℓ = 0` the window is the
singleton `{⊥}` and the bad set is empty, so the bound holds trivially.  This is the form used in
the `A`-side estimate of DKKMS Section 4.2, where the dimension `ℓ - 1` can be `0`. -/
theorem density_meetsWithin_le' {W H : Submodule F2 V} (hh : Module.finrank F2 ↥(H ⊓ W) = h)
    (helln : ell ≤ Module.finrank F2 W) :
    ((meetsWithin ell W H).card : ℝ) / (zoom ell ⊥ W).card
      ≤ 2 ^ (h + ell + 1) / 2 ^ (Module.finrank F2 W) := by
  rcases Nat.eq_zero_or_pos ell with hz | hpos
  · subst hz
    rw [meetsWithin_zero]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · exact density_meetsWithin_le hh hpos helln

/-- **The relative probability bound without the factor `2`.**  For `L` uniform in `Gr(W,ℓ)` with
`ℓ ≤ dim W`, `Pr[L ⊓ H ≠ 0] ≤ 2^{h+ℓ}/2^{dim W}` with `h = dim (H ⊓ W)`. It gives the
exceptional-mass estimate `UniqueGames.KMS.OuterPoints.blockNontransverseMass_le` of
Khot–Minzer–Safra. -/
theorem density_meetsWithin_le_exact {W H : Submodule F2 V}
    (hh : Module.finrank F2 ↥(H ⊓ W) = h)
    (helln : ell ≤ Module.finrank F2 W) :
    ((meetsWithin ell W H).card : ℝ) / (zoom ell ⊥ W).card
      ≤ 2 ^ (h + ell) / 2 ^ (Module.finrank F2 W) := by
  classical
  rcases Nat.eq_zero_or_pos ell with hz | hpos
  · subst hz
    rw [meetsWithin_zero]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hzne : (zoom ell (⊥ : Submodule F2 V) W).Nonempty :=
      zoom_nonempty bot_le (by simp) helln
    have hZpos : (0 : ℝ) <
        ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 hzne
    have hcast : ((meetsWithin ell W H).card : ℝ) *
          ((2 : ℝ) ^ Module.finrank F2 W - 1)
        ≤ ((2 : ℝ) ^ h - 1) * (((2 : ℝ) ^ ell - 1) *
          ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ)) := by
      have hkey : (meetsWithin ell W H).card *
            (2 ^ Module.finrank F2 W - 1)
          ≤ (2 ^ h - 1) * ((2 ^ ell - 1) *
            (zoom ell (⊥ : Submodule F2 V) W).card) := by
        refine (Nat.mul_le_mul_right _ (card_meetsWithin_le hh hpos)).trans
          (le_of_eq ?_)
        rw [card_zoom_bot]
        have hrec := grCard_mul_pow_sub_one
          (Module.finrank F2 W) ell hpos
        calc
          (2 ^ h - 1) * grCard (Module.finrank F2 W - 1) (ell - 1) *
              (2 ^ Module.finrank F2 W - 1) =
              (2 ^ h - 1) * ((2 ^ Module.finrank F2 W - 1) *
                grCard (Module.finrank F2 W - 1) (ell - 1)) := by ring
          _ = (2 ^ h - 1) * (grCard (Module.finrank F2 W) ell *
                (2 ^ ell - 1)) := by rw [hrec]
          _ = (2 ^ h - 1) * ((2 ^ ell - 1) *
                grCard (Module.finrank F2 W) ell) := by ring
      have h0 := (Nat.cast_le (α := ℝ)).2 hkey
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Grassmann.Counting.cast_two_pow_sub_one,
        Grassmann.Counting.cast_two_pow_sub_one, Grassmann.Counting.cast_two_pow_sub_one] at h0
      exact h0
    have hANnat : (meetsWithin ell W H).card ≤
        (zoom ell (⊥ : Submodule F2 V) W).card := by
      exact Finset.card_filter_le _ _
    have hAN : ((meetsWithin ell W H).card : ℝ) ≤
        ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ) := by
      exact_mod_cast hANnat
    have hmain := density_bound_arith_exact
      (A := ((meetsWithin ell W H).card : ℝ))
      (N := ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ))
      (x := (2 : ℝ) ^ h) (y := (2 : ℝ) ^ ell)
      (z := (2 : ℝ) ^ Module.finrank F2 W)
      (by positivity) hAN
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hcast
    rw [div_le_iff₀ hZpos]
    calc
      ((meetsWithin ell W H).card : ℝ) ≤
          (2 : ℝ) ^ h * ((2 : ℝ) ^ ell *
            ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ)) /
              (2 : ℝ) ^ Module.finrank F2 W := by
        apply (le_div_iff₀ (by positivity)).2
        simpa [mul_assoc] using hmain
      _ = (2 : ℝ) ^ (h + ell) /
            2 ^ Module.finrank F2 W *
              ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ) := by
        rw [pow_add]
        ring

end MeetsWithin

/-! ## One step up: the spaces above a fixed `L'` -/

section Above

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [Module.Finite F2 V]
variable {ell q h : ℕ}

open Boolean
open Classical in
/-- **A bad `L` one dimension above `Q` is determined by a nonzero vector of `H`.**

If `Q ⊓ H = ⊥` and `dim L = dim Q + 1`, then any `0 ≠ v ∈ L ⊓ H` lies outside `Q`, so
`L = Q ⊔ ⟨v⟩`: the map "bad `L` ↦ some witness `v`" is injective, and there are only `2^h - 1`
possible witnesses.  This is the second of the two cases in the `A`-side estimate of Section 4.2:
once `L'` misses `H_U`, only `2^k - 1` of the `L ⊇ L'` can hit it. -/
theorem card_meets_above_le {Q W H : Submodule F2 V} (hQH : Q ⊓ H = ⊥)
    (hH : Module.finrank F2 H = h) (hQ : Module.finrank F2 Q = q) (hell : ell = q + 1) :
    ((zoom ell Q W).filter fun L : GrVertex ell V =>
      (L : Submodule F2 V) ⊓ H ≠ ⊥).card ≤ 2 ^ h - 1 := by
  classical
  set bad := (zoom ell Q W).filter fun L : GrVertex ell V => (L : Submodule F2 V) ⊓ H ≠ ⊥
    with hbad
  set S : Finset V := (Finset.univ.filter fun v : V => v ∈ H).erase 0 with hS
  have hScard : S.card = 2 ^ h - 1 := by rw [hS, card_filter_mem_erase_zero H, hH]
  -- a witness for each bad `L`
  have hex : ∀ L ∈ bad, ∃ v : V, v ≠ 0 ∧ v ∈ H ∧ v ∈ (L : Submodule F2 V) := by
    intro L hL
    rw [hbad, Finset.mem_filter] at hL
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hL.2
    obtain ⟨hvL, hvH⟩ := Submodule.mem_inf.1 hv
    exact ⟨v, hv0, hvH, hvL⟩
  set pick : GrVertex ell V → V := fun L =>
    if hx : ∃ v : V, v ≠ 0 ∧ v ∈ H ∧ v ∈ (L : Submodule F2 V) then hx.choose else 0 with hpick
  have hspec : ∀ L ∈ bad, pick L ≠ 0 ∧ pick L ∈ H ∧ pick L ∈ (L : Submodule F2 V) := by
    intro L hL
    have hx := hex L hL
    have hpl : pick L = hx.choose := dite_eq_left hx
    rw [hpl]
    exact hx.choose_spec
  -- and the witness determines `L`
  have hdet : ∀ L ∈ bad, (L : Submodule F2 V) = Q ⊔ Submodule.span F2 {pick L} := by
    intro L hL
    obtain ⟨hne, hHm, hLm⟩ := hspec L hL
    have hQL : Q ≤ (L : Submodule F2 V) := by
      rw [hbad, Finset.mem_filter] at hL
      exact (mem_zoom.1 hL.1).1
    have hle : Q ⊔ Submodule.span F2 {pick L} ≤ (L : Submodule F2 V) :=
      sup_le hQL ((Submodule.span_singleton_le_iff_mem _ _).2 hLm)
    -- `pick L ∉ Q`, so the sup has dimension `q + 1 = ℓ`
    have hnotQ : pick L ∉ Q := by
      intro hc
      exact hne (by
        have : pick L ∈ Q ⊓ H := Submodule.mem_inf.2 ⟨hc, hHm⟩
        rwa [hQH, Submodule.mem_bot] at this)
    have hdim : Module.finrank F2 (Q ⊔ Submodule.span F2 {pick L} : Submodule F2 V) = ell := by
      rw [hell, ← hQ]
      exact Submodule.finrank_sup_span_singleton hnotQ
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, L.2])).symm
  refine le_trans (Finset.card_le_card_of_injOn pick (fun L hL => ?_) (fun L₁ h₁ L₂ h₂ he => ?_))
    (le_of_eq hScard)
  · obtain ⟨hne, hHm, _⟩ := hspec L (Finset.mem_coe.1 hL)
    rw [Finset.mem_coe, hS, Finset.mem_erase, Finset.mem_filter]
    exact ⟨hne, Finset.mem_univ _, hHm⟩
  · exact GrVertex.ext (by
      rw [hdet L₁ (Finset.mem_coe.1 h₁), hdet L₂ (Finset.mem_coe.1 h₂), he])

end Above

end Grassmann
