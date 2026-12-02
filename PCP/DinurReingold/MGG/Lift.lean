import PCP.DinurReingold.MGG.Fourier
import PCP.DinurReingold.Codes.Tanner

/-!
# A simple, loop-free, 8-regular expander: the `ZMod 5`-lift of MGG

This file builds a simple, loop-free, 8-regular lift of the Margulis–Gabber–Galil graph and
proves its spectral bound from the MGG bound of `PCP.DinurReingold.MGG.Fourier`. The labels
(3.1)–(3.2) and (4.1)–(4.5) in the docstrings below number the steps of the argument.

The standard Margulis–Gabber–Galil object is naturally a *multigraph*: the affine
permutations have fixed points (e.g. `H₀`, `H₀⁻¹`, `V₀`, `V₀⁻¹` all fix `(0,0)`), so
the labelled 8-regular structure has self-loops and repeated arcs.  We therefore lift to
```
Ṽ_m = (ZMod m) × (ZMod m) × (ZMod 5)
```
and shift the new `ZMod 5` coordinate by `+1, +1, −1, −1, +2, +2, −2, −2` along the
eight generators.  The resulting graph `G̃_m` is a *simple, loop-free,
exactly 8-regular* graph on `5m²` vertices, for every `m ≥ 2`.

## Simplicity

* `nbr` — the eight neighbours of `(x,y,z)`, exactly formula (3.1);
* `zshift` — the `ZMod 5` shifts `(1,1,−1,−1,2,2,−2,−2)`;
* `lbl` — the label involution `0↔2, 1↔3, 4↔6, 5↔7` pairing each generator with its
  inverse;
* `nbr_lbl_nbr` — symmetry: `nbr (lbl i) (nbr i v) = v`;
* `nbr_ne_self` — no loops (the `ZMod 5` shift is never `0`);
* `nbr_inj` — for `m ≥ 2` the eight neighbours are pairwise distinct;
* `liftGraph` — the resulting `TannerCode.RegularGraph (LVtx m) (LVtx m × Fin 4) 8`,
  i.e. loop-free (`fst_ne_snd`) and exactly `8`-regular (bijective ordered
  incidence).

## The spectral bound

The five `ZMod 5`-character fibres are invariant, and on the `t`-th fibre the
adjacency operator is the *phased* MGG operator
`A_t = ζ^t(H₀+H₁) + ζ^{−t}(H₀⁻¹+H₁⁻¹) + ζ^{2t}(V₀+V₁) + ζ^{−2t}(V₀⁻¹+V₁⁻¹)`.
Since the whole proof of (2.11) begins by taking absolute values, the unit phases
are invisible, and `PCP.DinurReingold.MGG.abs_inn_AopPh_le` applies to each fibre.  The only
extra ingredient is the constant vector inside each `t ≠ 0` fibre, whose eigenvalue
is `4(cos(2πt/5) + cos(4πt/5)) = −2`, normalized `1/4 < 5√2/8`.
-/

open scoped BigOperators ComplexConjugate
open Finset

namespace PCP.DinurReingold
section
namespace MGGLift

noncomputable section

variable {m : ℕ}

/-! ## §3. The lift and its simplicity -/

/-- The lifted vertex set `Ṽ_m = (ZMod m) × (ZMod m) × (ZMod 5)`. -/
abbrev LVtx (m : ℕ) : Type := ZMod m × ZMod m × ZMod 5

/-- The eight `ZMod 5`-shifts of (3.1): `+1, +1, −1, −1, +2, +2, −2, −2`. -/
def zshift (i : Fin 8) : ZMod 5 := ![1, 1, -1, -1, 2, 2, -2, -2] i

/-- **The eight neighbours (3.1).**  From `(x,y,z)`:
```
(x+2y,   y, z+1)   (x+2y+1,   y, z+1)
(x-2y,   y, z-1)   (x-2y-1,   y, z-1)
(x, y+2x,   z+2)   (x, y+2x+1,   z+2)
(x, y-2x,   z-2)   (x, y-2x-1,   z-2)
```
-/
def nbr (i : Fin 8) (v : LVtx m) : LVtx m :=
  ![ (v.1 + 2 * v.2.1, v.2.1, v.2.2 + 1),
     (v.1 + 2 * v.2.1 + 1, v.2.1, v.2.2 + 1),
     (v.1 - 2 * v.2.1, v.2.1, v.2.2 - 1),
     (v.1 - 2 * v.2.1 - 1, v.2.1, v.2.2 - 1),
     (v.1, v.2.1 + 2 * v.1, v.2.2 + 2),
     (v.1, v.2.1 + 2 * v.1 + 1, v.2.2 + 2),
     (v.1, v.2.1 - 2 * v.1, v.2.2 - 2),
     (v.1, v.2.1 - 2 * v.1 - 1, v.2.2 - 2) ] i

/-- The label involution pairing each generator with its inverse:
`0↔2` (`H₀`/`H₀⁻¹`), `1↔3` (`H₁`/`H₁⁻¹`), `4↔6` (`V₀`/`V₀⁻¹`), `5↔7` (`V₁`/`V₁⁻¹`). -/
def lbl : Fin 8 → Fin 8 := ![2, 3, 0, 1, 6, 7, 4, 5]

@[simp] lemma lbl_lbl (i : Fin 8) : lbl (lbl i) = i := by fin_cases i <;> rfl

lemma lbl_involutive : Function.Involutive lbl := lbl_lbl

/-- **Symmetry.**  Applying the paired inverse generator returns
to the starting vertex, so adjacency is symmetric. -/
lemma nbr_lbl_nbr (i : Fin 8) (v : LVtx m) : nbr (lbl i) (nbr i v) = v := by
  obtain ⟨x, y, z⟩ := v
  fin_cases i <;> simp [nbr, lbl, Prod.ext_iff] <;> try ring

/-- The third coordinate of the `i`-th neighbour is shifted by `zshift i`. -/
lemma nbr_zcoord (i : Fin 8) (v : LVtx m) : (nbr i v).2.2 = v.2.2 + zshift i := by
  obtain ⟨x, y, z⟩ := v
  fin_cases i <;> simp [nbr, zshift] <;> ring

/-- The four shift values `1, −1, 2, −2` are all nonzero in `ZMod 5`. -/
lemma zshift_ne_zero (i : Fin 8) : zshift i ≠ 0 := by fin_cases i <;> decide

/-- **No loops.**  The third coordinate changes by one of
`1, −1, 2, −2`, all nonzero in `ZMod 5`. -/
lemma nbr_ne_self (i : Fin 8) (v : LVtx m) : nbr i v ≠ v := by
  intro h
  have hz := nbr_zcoord i v
  rw [h] at hz
  exact zshift_ne_zero i (by simpa using hz.symm)


/-- **Pairwise distinctness.**  For `m ≥ 2` the eight
neighbours of any vertex are pairwise distinct: the four shift classes `{±1, ±2}` are
distinct in `ZMod 5`, so labels from different classes give different third
coordinates; and within a class the two neighbours differ by exactly `1` in the `x`-
or `y`-coordinate, which is nonzero because `m ≥ 2`. -/
lemma nbr_inj (hm : 2 ≤ m) (v : LVtx m) {i j : Fin 8} (h : nbr i v = nbr j v) : i = j := by
  have : Fact (1 < m) := ⟨hm⟩
  have h1 : (1 : ZMod m) ≠ 0 := one_ne_zero
  have hz : zshift i = zshift j := by
    have hi := nbr_zcoord i v
    have hj := nbr_zcoord j v
    rw [h, hj] at hi
    exact (add_left_cancel hi).symm
  obtain ⟨x, y, z⟩ := v
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | (exfalso; revert hz; decide)
      | (exfalso; simp [nbr, Prod.ext_iff, h1] at h <;> exact h1 (by linear_combination h))

/-- The eight neighbours of `v`, as a `Finset` of size exactly `8`. -/
lemma card_image_nbr (hm : 2 ≤ m) [NeZero m] (v : LVtx m) :
    ((Finset.univ : Finset (Fin 8)).image (fun i => nbr i v)).card = 8 := by
  rw [Finset.card_image_of_injective _ (fun i j hij => nbr_inj hm v hij)]
  simp

/-! ## §3.1 The graph as a `TannerCode.RegularGraph`

The edge index type is `Ṽ_m × Fin 4`: an edge is a vertex together with one of the
*four* "positive" generators `H₀, H₁, V₀, V₁` (labels `0,1,4,5`).  Every edge of the
graph arises exactly once this way, because the `ZMod 5`-shift of a positive
generator lies in `{1,2}` while that of a negative generator lies in `{3,4}`. -/

/-- The four "positive" generator labels `H₀, H₁, V₀, V₁`. -/
def posLbl : Fin 4 → Fin 8 := ![0, 1, 4, 5]

variable [NeZero m]

/-- The ordered incidence enumeration at `v`: the first four entries are the edges
`(v, i)` leaving `v` along a positive generator, the last four the edges arriving at
`v`, i.e. `(nbr (lbl (posLbl i)) v, i)`. -/
def incidentMap (v : LVtx m) :
    Fin 4 ⊕ Fin 4 →
      {e : LVtx m × Fin 4 // e.1 = v ∨ nbr (posLbl e.2) e.1 = v}
  | Sum.inl i => ⟨(v, i), Or.inl rfl⟩
  | Sum.inr i => ⟨(nbr (lbl (posLbl i)) v, i), Or.inr (by
      have h := nbr_lbl_nbr (lbl (posLbl i)) v
      rwa [lbl_lbl] at h)⟩

omit [NeZero m] in
lemma incidentMap_bijective (v : LVtx m) :
    Function.Bijective (incidentMap (m := m) v) := by
  constructor
  · rintro (i | i) (j | j) hij <;>
      simp only [incidentMap, Subtype.mk.injEq, Prod.mk.injEq] at hij
    · exact congrArg Sum.inl hij.2
    · exact absurd hij.1.symm (nbr_ne_self (lbl (posLbl j)) v)
    · exact absurd hij.1 (nbr_ne_self (lbl (posLbl i)) v)
    · exact congrArg Sum.inr hij.2
  · rintro ⟨⟨w, i⟩, hw⟩
    rcases hw with hw | hw
    · have hwv : w = v := hw
      subst hwv
      exact ⟨Sum.inl i, rfl⟩
    · refine ⟨Sum.inr i, Subtype.ext ?_⟩
      have h := nbr_lbl_nbr (posLbl i) w
      rw [hw] at h
      show ((nbr (lbl (posLbl i)) v, i) : LVtx m × Fin 4) = (w, i)
      rw [h]

/-- **The simple, loop-free, 8-regular lift `G̃_m`** (3.2), as a
`TannerCode.RegularGraph`: an edge index type `E`,
endpoint maps with `fst e ≠ snd e` (no loops), and a *bijective* ordered incidence
`Fin 8 ≃ {e // e touches v}` (exact `8`-regularity). -/
def liftGraph :
    TannerCode.RegularGraph (LVtx m) (LVtx m × Fin 4) 8 where
  fst e := e.1
  snd e := nbr (posLbl e.2) e.1
  fst_ne_snd e h := nbr_ne_self (posLbl e.2) e.1 h.symm
  incident v :=
    (finSumFinEquiv (m := 4) (n := 4)).symm.trans
      (Equiv.ofBijective _ (incidentMap_bijective v))

@[simp] lemma liftGraph_fst (e : LVtx m × Fin 4) :
    (liftGraph (m := m)).fst e = e.1 := rfl

@[simp] lemma liftGraph_snd (e : LVtx m × Fin 4) :
    (liftGraph (m := m)).snd e = nbr (posLbl e.2) e.1 := rfl

omit [NeZero m] in
/-- The `ZMod 5`-shifts of the four positive generators are `1, 1, 2, 2`; no two of
them sum to `0` in `ZMod 5`.  This is what rules out an edge being traversed in both
directions by two *positive* labels, i.e. what makes the edge indexing exact. -/
lemma pos_zshift_add_ne_zero (i j : Fin 4) :
    zshift (posLbl i) + zshift (posLbl j) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> decide

omit [NeZero m] in
lemma posLbl_injective : Function.Injective posLbl := by decide

omit [NeZero m] in
/-- **Simplicity (3.2)**: distinct edge indices give distinct *unordered*
endpoint pairs.  Together with `fst_ne_snd` (no loops) this says `G̃_m` really is a
simple graph, not just a labelled multigraph. -/
theorem liftGraph_no_parallel (hm : 2 ≤ m) (e f : LVtx m × Fin 4)
    (h : (e.1 = f.1 ∧ nbr (posLbl e.2) e.1 = nbr (posLbl f.2) f.1)
       ∨ (e.1 = nbr (posLbl f.2) f.1 ∧ nbr (posLbl e.2) e.1 = f.1)) : e = f := by
  obtain ⟨v, i⟩ := e
  obtain ⟨w, j⟩ := f
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h1
    exact Prod.ext rfl (posLbl_injective (nbr_inj hm v h2))
  · exfalso
    simp only at h1 h2
    have hz1 : v.2.2 = w.2.2 + zshift (posLbl j) := by
      rw [h1, nbr_zcoord]
    have hz2 : w.2.2 = v.2.2 + zshift (posLbl i) := by
      rw [← h2, nbr_zcoord]
    rw [hz2] at hz1
    refine pos_zshift_add_ne_zero i j ?_
    have : v.2.2 + (zshift (posLbl i) + zshift (posLbl j)) = v.2.2 + 0 := by
      rw [add_zero, ← add_assoc, ← hz1]
    exact add_left_cancel this

/-- The vertex count is `5m²`. -/
lemma card_LVtx : Fintype.card (LVtx m) = 5 * m ^ 2 := by
  simp [LVtx, Fintype.card_prod, ZMod.card]
  ring


/-! ## §4. The spectral bound for the lift

`ζ = exp(2πi/5)` is `PCP.DinurReingold.MGG.ch` at modulus `5`.  Fourier-decomposing only
the new coordinate, `f(x,y,z) = ∑_{t ∈ ZMod 5} g_t(x,y)·ζ^{tz}`, the five character
fibres are invariant, and on the `t`-th one the adjacency operator is the phased MGG
operator `A_t = MGG.AopPh ζ^t ζ^{2t}` — this is `LAop_fibEmb` below, which is (4.1).
Since `|ζ^t| = |ζ^{2t}| = 1`, `MGG.abs_inn_AopPh_le` (4.3) applies verbatim. -/

/-- The adjacency operator of `G̃_m`: sum over the eight neighbours (3.1). -/
def LAop (f : LVtx m → ℂ) : LVtx m → ℂ := fun v => ∑ i : Fin 8, f (nbr i v)

/-- The unnormalized Hermitian inner product on `Ṽ_m`. -/
def Linn (f g : LVtx m → ℂ) : ℂ := ∑ v : LVtx m, conj (f v) * g v

/-- `‖f‖² = ∑_v |f v|²` on `Ṽ_m`. -/
def Lnrm2 (f : LVtx m → ℂ) : ℝ := ∑ v : LVtx m, ‖f v‖ ^ 2

/-- The `t`-th `ZMod 5`-character fibre embedding `g ↦ ((x,y,z) ↦ g(x,y)·ζ^{tz})`. -/
def fibEmb (t : ZMod 5) (g : MGG.Vtx m → ℂ) : LVtx m → ℂ :=
  fun v => g (v.1, v.2.1) * MGG.ch (t * v.2.2)

omit [NeZero m] in
/-- **(4.1) — the fibres are invariant and carry the phased MGG operator.**
On the `t`-th `ZMod 5`-character fibre, the lift's adjacency operator acts as
`A_t = ζ^t(H₀+H₁) + ζ^{−t}(H₀⁻¹+H₁⁻¹) + ζ^{2t}(V₀+V₁) + ζ^{−2t}(V₀⁻¹+V₁⁻¹)`. -/
lemma LAop_fibEmb (t : ZMod 5) (g : MGG.Vtx m → ℂ) (v : LVtx m) :
    LAop (fibEmb t g) v
      = fibEmb t (MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) g) v := by
  obtain ⟨x, y, z⟩ := v
  have e1 : MGG.ch (t * (z + 1)) = MGG.ch t * MGG.ch (t * z) := by
    rw [← MGG.ch_add]; congr 1; ring
  have e2 : MGG.ch (t * (z - 1)) = conj (MGG.ch t) * MGG.ch (t * z) := by
    rw [← MGG.ch_neg, ← MGG.ch_add]; congr 1; ring
  have e3 : MGG.ch (t * (z + 2)) = MGG.ch (2 * t) * MGG.ch (t * z) := by
    rw [← MGG.ch_add]; congr 1; ring
  have e4 : MGG.ch (t * (z - 2)) = conj (MGG.ch (2 * t)) * MGG.ch (t * z) := by
    rw [← MGG.ch_neg, ← MGG.ch_add]; congr 1; ring
  simp only [LAop, Fin.sum_univ_eight, fibEmb, nbr, MGG.AopPh, MGG.QopPh, MGG.QstarPh,
    MGG.genH0, MGG.genH1, MGG.genV0, MGG.genV1, MGG.shearX_apply, MGG.shearX_symm_apply,
    MGG.shearY_apply, MGG.shearY_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, add_zero, sub_zero]
  rw [e1, e2, e3, e4]
  ring

/-- The two phases `ζ^t` and `ζ^{2t}` are unit complex numbers. -/
lemma norm_ch5 (a : ZMod 5) : ‖MGG.ch a‖ = 1 := MGG.abs_ch a

/-- The sum of the four nontrivial fifth roots of unity `ζ^t, ζ^{-t}, ζ^{2t}, ζ^{-2t}`
is `−1` for `t ≠ 0` (they are exactly the four nontrivial fifth roots). -/
lemma phase_sum_eq_neg_one {t : ZMod 5} (ht : t ≠ 0) :
    MGG.ch t + conj (MGG.ch t) + MGG.ch (2 * t) + conj (MGG.ch (2 * t)) = -1 := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hsum := MGG.sum_ch_mul (m := 5) t
  rw [ite_eq_right ht] at hsum
  have huniv : (Finset.univ : Finset (ZMod 5))
      = insert 0 (insert 1 (insert 2 (insert 3 {4}))) := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hsum
  have c1 : MGG.ch ((1 : ZMod 5) * t) = MGG.ch t := by norm_num
  have c0 : MGG.ch ((0 : ZMod 5) * t) = 1 := by rw [zero_mul, MGG.ch_zero]
  have c4 : MGG.ch ((4 : ZMod 5) * t) = conj (MGG.ch t) := by
    rw [← MGG.ch_neg]; congr 1; linear_combination t * h5
  have c3 : MGG.ch ((3 : ZMod 5) * t) = conj (MGG.ch (2 * t)) := by
    rw [← MGG.ch_neg]; congr 1; linear_combination t * h5
  rw [c0, c1, c3, c4] at hsum
  linear_combination hsum

omit [NeZero m] in
/-- **(4.4)** — the constant vector inside the `t`-th fibre (`t ≠ 0`) has eigenvalue
`2(ζ^t + ζ^{-t} + ζ^{2t} + ζ^{-2t}) = 4(cos(2πt/5) + cos(4πt/5)) = −2`, so its
normalized absolute eigenvalue is only `2/8 = 1/4 < 5√2/8`. -/
lemma AopPh_const_eigenvalue {t : ZMod 5} (ht : t ≠ 0) (p : MGG.Vtx m) :
    MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) (fun _ => (1 : ℂ)) p = -2 := by
  have h := phase_sum_eq_neg_one ht
  show MGG.ch t * (1 + 1) + MGG.ch (2 * t) * (1 + 1)
      + (conj (MGG.ch t) * (1 + 1) + conj (MGG.ch (2 * t)) * (1 + 1)) = -2
  linear_combination 2 * h

/-! ### §4.5 assembly: the five-fibre energy decomposition -/

/-- The `t`-th inverse-Fourier fibre component of `f`, as a function on the base
`Vtx m = ZMod m × ZMod m`: `g_t(x,y) = (1/5) ∑_z f(x,y,z) ζ^{−tz}`. -/
def fiberComp (f : LVtx m → ℂ) (t : ZMod 5) : MGG.Vtx m → ℂ :=
  fun p => (1 / 5 : ℂ) * ∑ z : ZMod 5, f (p.1, p.2, z) * MGG.ch (-(t * z))

omit [NeZero m] in
/-- Picking out a single `ZMod 5` coordinate via character orthogonality: only the
`z' = z` term of `∑_{z'} f(z')·∑_t ζ^{t(z−z')}` survives, with value `5·f(z)`. -/
lemma sum_ch5_single (f : ZMod 5 → ℂ) (z : ZMod 5) :
    (∑ z' : ZMod 5, f z' * ∑ t : ZMod 5, MGG.ch (t * (z - z'))) = 5 * f z := by
  have hstep : ∀ z' : ZMod 5,
      f z' * (∑ t : ZMod 5, MGG.ch (t * (z - z'))) = if z' = z then (5 : ℂ) * f z' else 0 := by
    intro z'
    rw [MGG.sum_ch_mul (m := 5)]
    by_cases h : z' = z
    · rw [ite_eq_left h, ite_eq_left (sub_eq_zero.mpr h.symm)]; ring
    · simp [ite_eq_right h, sub_ne_zero.mpr (Ne.symm h)]
  simp only [hstep]
  rw [Finset.sum_ite_eq' Finset.univ z (fun z' => (5 : ℂ) * f z')]
  simp

omit [NeZero m] in
/-- **Fourier inversion on the `ZMod 5` coordinate.**  `f` is recovered from its five
fibre components via `f(x,y,z) = ∑_t g_t(x,y)·ζ^{tz}`. -/
lemma fibEmb_fiberComp_sum (f : LVtx m → ℂ) (v : LVtx m) :
    (∑ t : ZMod 5, fibEmb t (fiberComp f t) v) = f v := by
  obtain ⟨x, y, z⟩ := v
  have step1 : (∑ t : ZMod 5, fibEmb t (fiberComp f t) (x, y, z))
      = (1 / 5 : ℂ) * ∑ z' : ZMod 5, f (x, y, z') * ∑ t : ZMod 5, MGG.ch (t * (z - z')) := by
    simp only [fibEmb, fiberComp, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← MGG.ch_add]
    congr 1
    ring
  rw [step1, sum_ch5_single]
  ring

/-- **Five-fibre energy pairing.**  For any two families of base
functions `a, b : ZMod 5 → (Vtx m → ℂ)`, the unnormalized inner product of their
fibre-embedded sums equals `5` times the sum of the fibrewise inner products —
character orthogonality on `ZMod 5` kills all the cross (`t ≠ s`) terms. -/
lemma Linn_fibEmb_sum (a b : ZMod 5 → (MGG.Vtx m → ℂ)) :
    Linn (fun v => ∑ t : ZMod 5, fibEmb t (a t) v) (fun v => ∑ t : ZMod 5, fibEmb t (b t) v)
      = 5 * ∑ t : ZMod 5, MGG.inn (a t) (b t) := by
  have hpt : ∀ v : LVtx m,
      conj (∑ t : ZMod 5, fibEmb t (a t) v) * (∑ s : ZMod 5, fibEmb s (b s) v)
        = ∑ t : ZMod 5, ∑ s : ZMod 5,
            conj (a t (v.1, v.2.1)) * b s (v.1, v.2.1) * MGG.ch ((s - t) * v.2.2) := by
    intro v
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    have hh : conj (fibEmb t (a t) v) * fibEmb s (b s) v
        = conj (a t (v.1, v.2.1)) * b s (v.1, v.2.1)
            * (MGG.ch (-(t * v.2.2)) * MGG.ch (s * v.2.2)) := by
      simp only [fibEmb, map_mul, ← MGG.ch_neg]; ring
    rw [hh, ← MGG.ch_add, show -(t * v.2.2) + s * v.2.2 = (s - t) * v.2.2 from by ring]
  have step1 : Linn (fun v => ∑ t : ZMod 5, fibEmb t (a t) v) (fun v => ∑ t : ZMod 5, fibEmb t (b t) v)
      = ∑ t : ZMod 5, ∑ s : ZMod 5, ∑ v : LVtx m,
          conj (a t (v.1, v.2.1)) * b s (v.1, v.2.1) * MGG.ch ((s - t) * v.2.2) := by
    simp only [Linn]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
  have hz : ∀ t s : ZMod 5, (∑ z : ZMod 5, MGG.ch ((s - t) * z)) = if s = t then (5 : ℂ) else 0 := by
    intro t s
    have hsum : (∑ z : ZMod 5, MGG.ch (z * (s - t))) = if s - t = 0 then ((5 : ℕ) : ℂ) else 0 :=
      MGG.sum_ch_mul (m := 5) (s - t)
    have heq : (∑ z : ZMod 5, MGG.ch ((s - t) * z)) = ∑ z : ZMod 5, MGG.ch (z * (s - t)) :=
      Finset.sum_congr rfl fun z _ => by rw [mul_comm]
    rw [heq, hsum]
    by_cases h : s = t
    · simp [h]
    · rw [ite_eq_right (sub_ne_zero.mpr h), ite_eq_right h]
  have step2 : ∀ t s : ZMod 5,
      (∑ v : LVtx m, conj (a t (v.1, v.2.1)) * b s (v.1, v.2.1) * MGG.ch ((s - t) * v.2.2))
        = (if s = t then (5 : ℂ) else 0) * MGG.inn (a t) (b s) := by
    intro t s
    simp only [MGG.inn]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, hz t s]
    ring
  rw [step1]
  simp_rw [step2]
  have step3 : ∀ t : ZMod 5, (∑ s : ZMod 5, (if s = t then (5 : ℂ) else 0) * MGG.inn (a t) (b s))
      = 5 * MGG.inn (a t) (b t) := by
    intro t
    have : ∀ s : ZMod 5, (if s = t then (5 : ℂ) else 0) * MGG.inn (a t) (b s)
        = if s = t then 5 * MGG.inn (a t) (b t) else 0 := by
      intro s
      by_cases h : s = t
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right h]; ring
    simp only [this]
    rw [Finset.sum_ite_eq' Finset.univ t (fun _ => 5 * MGG.inn (a t) (b t))]
    simp
  simp_rw [step3]
  rw [Finset.mul_sum]

/-- `⟨f,f⟩ = ‖f‖²` (as a complex number cast from the real `Lnrm2`), on `Ṽ_m`. -/
lemma Linn_self_eq_Lnrm2 (f : LVtx m → ℂ) : Linn f f = ((Lnrm2 f : ℝ) : ℂ) := by
  simp only [Linn, Lnrm2]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by rw [Complex.conj_mul']

/-- `⟨g,g⟩ = ‖g‖²` (as a complex number cast from the real `MGG.nrm2`), on `Vtx m`. -/
lemma MGG_inn_self_eq_nrm2 (g : MGG.Vtx m → ℂ) : MGG.inn g g = ((MGG.nrm2 g : ℝ) : ℂ) := by
  simp only [MGG.inn, MGG.nrm2]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by rw [Complex.conj_mul']

/-- **Five-fibre norm decomposition**: `‖f‖² = 5·∑_t ‖g_t‖²`. -/
lemma Lnrm2_fiber_decomp (f : LVtx m → ℂ) :
    Lnrm2 f = 5 * ∑ t : ZMod 5, MGG.nrm2 (fiberComp f t) := by
  have hf' : f = fun v => ∑ t : ZMod 5, fibEmb t (fiberComp f t) v :=
    funext fun v => (fibEmb_fiberComp_sum f v).symm
  have hpair := Linn_fibEmb_sum (fiberComp f) (fiberComp f)
  rw [← hf'] at hpair
  rw [Linn_self_eq_Lnrm2] at hpair
  simp_rw [MGG_inn_self_eq_nrm2] at hpair
  have hpair' : ((Lnrm2 f : ℝ) : ℂ)
      = ((5 * ∑ t : ZMod 5, MGG.nrm2 (fiberComp f t) : ℝ) : ℂ) := by
    push_cast
    exact hpair
  exact_mod_cast hpair'

omit [NeZero m] in
/-- **Five-fibre operator decomposition**: `Ãf` decomposes fibrewise,
 `A_t = MGG.AopPh ζ^t ζ^{2t}`. -/
lemma LAop_fiberComp_sum (f : LVtx m → ℂ) (v : LVtx m) :
    LAop f v = ∑ t : ZMod 5, fibEmb t (MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) (fiberComp f t)) v := by
  have step : LAop f v = ∑ t : ZMod 5, LAop (fibEmb t (fiberComp f t)) v := by
    simp only [LAop]
    have hi : ∀ i : Fin 8, f (nbr i v) = ∑ t : ZMod 5, fibEmb t (fiberComp f t) (nbr i v) :=
      fun i => (fibEmb_fiberComp_sum f (nbr i v)).symm
    simp_rw [hi]
    rw [Finset.sum_comm]
  rw [step]
  exact Finset.sum_congr rfl fun t _ => LAop_fibEmb t (fiberComp f t) v

omit [NeZero m] in
/-- **(4.4), constant-`c` version.**  On a `t ≠ 0` fibre, `A_t` sends the constant
function `c` to `−2c`. -/
lemma AopPh_const_eigenvalue' {t : ZMod 5} (ht : t ≠ 0) (c : ℂ) (p : MGG.Vtx m) :
    MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) (fun _ => c) p = -2 * c := by
  have h := phase_sum_eq_neg_one ht
  show MGG.ch t * (c + c) + MGG.ch (2 * t) * (c + c)
      + (conj (MGG.ch t) * (c + c) + conj (MGG.ch (2 * t)) * (c + c)) = -2 * c
  linear_combination (2 * c) * h

/-- **Mean/mean-zero orthogonality under `AopPh`.**  If `h` is mean-zero then so is
`A_{α,β} h`, hence the constant function `1` is orthogonal to `A_{α,β} h`. -/
lemma inn_const_AopPh (α β : ℂ) (h : MGG.Vtx m → ℂ) (hh : ∑ x : MGG.Vtx m, h x = 0) :
    MGG.inn (fun _ => (1 : ℂ)) (MGG.AopPh α β h) = 0 := by
  have e1 : ∑ x : MGG.Vtx m, h (MGG.genH0 x) = 0 := (Equiv.sum_comp MGG.genH0 h).trans hh
  have e2 : ∑ x : MGG.Vtx m, h (MGG.genH1 x) = 0 := (Equiv.sum_comp MGG.genH1 h).trans hh
  have e3 : ∑ x : MGG.Vtx m, h (MGG.genV0 x) = 0 := (Equiv.sum_comp MGG.genV0 h).trans hh
  have e4 : ∑ x : MGG.Vtx m, h (MGG.genV1 x) = 0 := (Equiv.sum_comp MGG.genV1 h).trans hh
  have e5 : ∑ x : MGG.Vtx m, h (MGG.genH0.symm x) = 0 := (Equiv.sum_comp MGG.genH0.symm h).trans hh
  have e6 : ∑ x : MGG.Vtx m, h (MGG.genH1.symm x) = 0 := (Equiv.sum_comp MGG.genH1.symm h).trans hh
  have e7 : ∑ x : MGG.Vtx m, h (MGG.genV0.symm x) = 0 := (Equiv.sum_comp MGG.genV0.symm h).trans hh
  have e8 : ∑ x : MGG.Vtx m, h (MGG.genV1.symm x) = 0 := (Equiv.sum_comp MGG.genV1.symm h).trans hh
  have expand : ∀ x : MGG.Vtx m, conj (1 : ℂ) * MGG.AopPh α β h x
      = α * h (MGG.genH0 x) + α * h (MGG.genH1 x) + β * h (MGG.genV0 x) + β * h (MGG.genV1 x)
        + conj α * h (MGG.genH0.symm x) + conj α * h (MGG.genH1.symm x)
        + conj β * h (MGG.genV0.symm x) + conj β * h (MGG.genV1.symm x) := by
    intro x
    show conj (1 : ℂ) * (MGG.QopPh α β h x + MGG.QstarPh α β h x) = _
    show conj (1 : ℂ) * ((α * (h (MGG.genH0 x) + h (MGG.genH1 x))
          + β * (h (MGG.genV0 x) + h (MGG.genV1 x)))
        + (conj α * (h (MGG.genH0.symm x) + h (MGG.genH1.symm x))
          + conj β * (h (MGG.genV0.symm x) + h (MGG.genV1.symm x)))) = _
    rw [map_one, one_mul]
    ring
  simp only [MGG.inn]
  simp_rw [expand]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2, e3, e4, e5, e6, e7, e8, mul_zero,
    add_zero]

/-- `∑_x (A_{α,β}h)(x) = 0` whenever `h` is mean-zero: the `⟨1,·⟩`-form of
`inn_const_AopPh`. -/
lemma sum_AopPh_zero_of_sum_zero (α β : ℂ) (h : MGG.Vtx m → ℂ)
    (hh : ∑ x : MGG.Vtx m, h x = 0) :
    ∑ x : MGG.Vtx m, MGG.AopPh α β h x = 0 := by
  have h0 := inn_const_AopPh α β h hh
  simp only [MGG.inn, map_one, one_mul] at h0
  exact h0

/-- A constant function on the left is orthogonal to any mean-zero function. -/
lemma inn_const_left_eq_zero (c : ℂ) (F : MGG.Vtx m → ℂ) (hF : ∑ x : MGG.Vtx m, F x = 0) :
    MGG.inn (fun _ : MGG.Vtx m => c) F = 0 := by
  simp only [MGG.inn]
  rw [← Finset.mul_sum, hF, mul_zero]

/-- A constant function on the right is orthogonal to any mean-zero function. -/
lemma inn_right_const_eq_zero (c : ℂ) (F : MGG.Vtx m → ℂ) (hF : ∑ x : MGG.Vtx m, F x = 0) :
    MGG.inn F (fun _ : MGG.Vtx m => c) = 0 := by
  simp only [MGG.inn]
  rw [← Finset.sum_mul]
  have hconj0 : (∑ x : MGG.Vtx m, conj (F x)) = 0 := by
    have h2 := congrArg (starRingEnd ℂ) hF
    rwa [map_sum, map_zero] at h2
  rw [hconj0, zero_mul]

/-- Sesquilinearity of `MGG.inn` in both arguments, expanded on sums of two functions. -/
lemma MGG_inn_add_add (f1 f2 g1 g2 : MGG.Vtx m → ℂ) :
    MGG.inn (f1 + f2) (g1 + g2)
      = MGG.inn f1 g1 + MGG.inn f1 g2 + MGG.inn f2 g1 + MGG.inn f2 g2 := by
  simp only [MGG.inn, Pi.add_apply, map_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **Fiber bound, `t ≠ 0` case (general — no mean-zero hypothesis on `g` is needed).**
Splitting `g = c·𝟙 + h` with `h` mean-zero: the eigenvalue `−2` on the constant part
contributes `2·card·‖c‖²` (dominated since `2 ≤ 5√2`), and `MGG.abs_inn_AopPh_le`
bounds the mean-zero part by `5√2·‖h‖²`; together with the matching Pythagorean split
`‖g‖² = card·‖c‖² + ‖h‖²` this gives the same `5√2`-bound for `g` itself. -/
lemma fiber_bound_ne_zero {t : ZMod 5} (ht : t ≠ 0) (g : MGG.Vtx m → ℂ) :
    ‖MGG.inn g (MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) g)‖
      ≤ 5 * Real.sqrt 2 * MGG.nrm2 g := by
  set c : ℂ := (1 / (Fintype.card (MGG.Vtx m) : ℂ)) * ∑ x : MGG.Vtx m, g x with hc_def
  set h : MGG.Vtx m → ℂ := fun x => g x - c with hh_def
  have hcard_ne : (Fintype.card (MGG.Vtx m) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum_h : ∑ x : MGG.Vtx m, h x = 0 := by
    have hsplit : ∑ x : MGG.Vtx m, h x
        = (∑ x : MGG.Vtx m, g x) - (Fintype.card (MGG.Vtx m) : ℂ) * c := by
      simp only [hh_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsplit, hc_def]; field_simp; ring
  have hg_eq : g = (fun _ => c) + h := by
    funext x; simp only [hh_def, Pi.add_apply]; ring
  set α := MGG.ch t with hα_def
  set β := MGG.ch (2 * t) with hβ_def
  have hα1 : ‖α‖ = 1 := norm_ch5 t
  have hβ1 : ‖β‖ = 1 := norm_ch5 (2 * t)
  have hAg : MGG.AopPh α β g = (fun _ => (-2 : ℂ) * c) + MGG.AopPh α β h := by
    funext x
    have hx : MGG.AopPh α β g x = MGG.AopPh α β (fun _ => c) x + MGG.AopPh α β h x := by
      conv_lhs => rw [hg_eq]
      simp only [MGG.AopPh, MGG.QopPh, MGG.QstarPh, Pi.add_apply]
      ring
    rw [hx, AopPh_const_eigenvalue' ht c x]
    simp only [Pi.add_apply]
  have hsum_Ah : ∑ x : MGG.Vtx m, MGG.AopPh α β h x = 0 :=
    sum_AopPh_zero_of_sum_zero α β h hsum_h
  have hcross1 : MGG.inn (fun _ : MGG.Vtx m => c) (MGG.AopPh α β h) = 0 :=
    inn_const_left_eq_zero c _ hsum_Ah
  have hcross2 : MGG.inn h (fun _ : MGG.Vtx m => (-2 : ℂ) * c) = 0 :=
    inn_right_const_eq_zero _ h hsum_h
  have hconst_inn : MGG.inn (fun _ : MGG.Vtx m => c) (fun _ : MGG.Vtx m => (-2 : ℂ) * c)
      = -2 * (Fintype.card (MGG.Vtx m) : ℂ) * (conj c * c) := by
    simp only [MGG.inn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hinn_g : MGG.inn g (MGG.AopPh α β g)
      = -2 * (Fintype.card (MGG.Vtx m) : ℂ) * (conj c * c) + MGG.inn h (MGG.AopPh α β h) := by
    conv_lhs => rw [hAg, hg_eq]
    rw [MGG_inn_add_add, hconst_inn, hcross1, hcross2]
    ring
  have hnrm2_g : MGG.inn g g
      = (Fintype.card (MGG.Vtx m) : ℂ) * (conj c * c) + MGG.inn h h := by
    conv_lhs => rw [hg_eq]
    rw [MGG_inn_add_add]
    have e1 : MGG.inn (fun _ : MGG.Vtx m => c) (fun _ : MGG.Vtx m => c)
        = (Fintype.card (MGG.Vtx m) : ℂ) * (conj c * c) := by
      simp only [MGG.inn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e2 : MGG.inn (fun _ : MGG.Vtx m => c) h = 0 := inn_const_left_eq_zero c h hsum_h
    have e3 : MGG.inn h (fun _ : MGG.Vtx m => c) = 0 := inn_right_const_eq_zero c h hsum_h
    rw [e1, e2, e3]; ring
  have hcc : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Complex.conj_mul' c
  have hnrm2_g' : MGG.nrm2 g = (Fintype.card (MGG.Vtx m) : ℝ) * ‖c‖ ^ 2 + MGG.nrm2 h := by
    have hL := MGG_inn_self_eq_nrm2 g
    have hR := MGG_inn_self_eq_nrm2 h
    rw [hL, hR, hcc] at hnrm2_g
    have hcast : ((MGG.nrm2 g : ℝ) : ℂ)
        = (((Fintype.card (MGG.Vtx m) : ℝ) * ‖c‖ ^ 2 + MGG.nrm2 h : ℝ) : ℂ) := by
      push_cast; rw [hnrm2_g]; push_cast; ring
    exact_mod_cast hcast
  have hbound_h : ‖MGG.inn h (MGG.AopPh α β h)‖ ≤ 5 * Real.sqrt 2 * MGG.nrm2 h :=
    MGG.abs_inn_AopPh_le hα1 hβ1 h hsum_h
  have hbound_const : ‖(-2 : ℂ) * (Fintype.card (MGG.Vtx m) : ℂ) * (conj c * c)‖
      = 2 * (Fintype.card (MGG.Vtx m) : ℝ) * ‖c‖ ^ 2 := by
    rw [hcc, show (-2 : ℂ) * (Fintype.card (MGG.Vtx m) : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)
        = ((-2 * (Fintype.card (MGG.Vtx m) : ℝ) * ‖c‖ ^ 2 : ℝ) : ℂ) from by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by
        have : (0 : ℝ) ≤ (Fintype.card (MGG.Vtx m) : ℝ) := Nat.cast_nonneg _
        nlinarith [sq_nonneg ‖c‖])]
    ring
  have h2sqrt2 : (2 : ℝ) ≤ 5 * Real.sqrt 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  rw [hinn_g]
  calc ‖(-2 : ℂ) * (Fintype.card (MGG.Vtx m) : ℂ) * (conj c * c) + MGG.inn h (MGG.AopPh α β h)‖
      ≤ ‖(-2 : ℂ) * (Fintype.card (MGG.Vtx m) : ℂ) * (conj c * c)‖
          + ‖MGG.inn h (MGG.AopPh α β h)‖ := norm_add_le _ _
    _ ≤ 2 * (Fintype.card (MGG.Vtx m) : ℝ) * ‖c‖ ^ 2 + 5 * Real.sqrt 2 * MGG.nrm2 h := by
        rw [hbound_const]; linarith
    _ ≤ 5 * Real.sqrt 2 * ((Fintype.card (MGG.Vtx m) : ℝ) * ‖c‖ ^ 2 + MGG.nrm2 h) := by
        have hcard0 : (0 : ℝ) ≤ (Fintype.card (MGG.Vtx m) : ℝ) := Nat.cast_nonneg _
        have hprod0 : (0 : ℝ) ≤ (Fintype.card (MGG.Vtx m) : ℝ) * ‖c‖ ^ 2 :=
          mul_nonneg hcard0 (sq_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_right h2sqrt2 hprod0]
    _ = 5 * Real.sqrt 2 * MGG.nrm2 g := by rw [hnrm2_g']

/-- **(4.5) — the spectral bound for the lift.**  For every mean-zero `f` on `Ṽ_m`,
`|⟨f, Ãf⟩| ≤ 5√2·‖f‖²`; since the degree is `8`, the normalized bound is
`θ(G̃_m) ≤ 5√2/8`.

The proof assembles the five-fibre decomposition: `f` splits into its five `ZMod 5`-
character fibre components `g_t = fiberComp f t` (`fibEmb_fiberComp_sum`), which turns
`⟨f, Ãf⟩` into `5·∑_t ⟨g_t, A_t g_t⟩` (`Linn_fibEmb_sum` + `LAop_fiberComp_sum`) and
`‖f‖²` into `5·∑_t ‖g_t‖²` (`Lnrm2_fiber_decomp`).  Each fibre term is then bounded by
`5√2·‖g_t‖²`: the `t = 0` fibre is mean-zero because `f` is (`hf`), so
`MGG.abs_inn_AopPh_le` applies directly; each `t ≠ 0` fibre is bounded unconditionally
by `fiber_bound_ne_zero`, via the constant/mean-zero split (4.4)/(4.3).

`PCP.DinurReingold.TannerCode.SpectralWitness` is phrased in terms of the *eigenvalue list* of
the adjacency matrix (top eigenvalue `D` on the all-ones vector, all others `≤ θ·D` in absolute
value), whereas this theorem is the numerical-radius form on mean-zero vectors. The conversion is
`CodeAssembly.nonempty_spectralWitness_liftGraph`. -/
theorem liftGraph_spectral_bound (f : LVtx m → ℂ) (hf : ∑ v : LVtx m, f v = 0) :
    ‖Linn f (LAop f)‖ ≤ 5 * Real.sqrt 2 * Lnrm2 f := by
  set g : ZMod 5 → (MGG.Vtx m → ℂ) := fiberComp f with hg_def
  have hLAop_eq : LAop f
      = fun v => ∑ t : ZMod 5, fibEmb t (MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) (g t)) v :=
    funext fun v => LAop_fiberComp_sum f v
  have hf_eq : f = fun v => ∑ t : ZMod 5, fibEmb t (g t) v :=
    funext fun v => (fibEmb_fiberComp_sum f v).symm
  have hpair : Linn f (LAop f)
      = 5 * ∑ t : ZMod 5, MGG.inn (g t) (MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) (g t)) := by
    conv_lhs => rw [hLAop_eq, hf_eq]
    exact Linn_fibEmb_sum g (fun t => MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) (g t))
  have hg0 : ∑ x : MGG.Vtx m, g 0 x = 0 := by
    have heq : ∑ x : MGG.Vtx m, g 0 x = (1 / 5 : ℂ) * ∑ v : LVtx m, f v := by
      simp only [hg_def, fiberComp, zero_mul, neg_zero, MGG.ch_zero, mul_one]
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    rw [heq, hf, mul_zero]
  have hfiber_bound : ∀ t : ZMod 5,
      ‖MGG.inn (g t) (MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) (g t))‖
        ≤ 5 * Real.sqrt 2 * MGG.nrm2 (g t) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [mul_zero]
      exact MGG.abs_inn_AopPh_le (norm_ch5 0) (norm_ch5 0) (g 0) hg0
    · exact fiber_bound_ne_zero ht (g t)
  have hsum_bound : ‖∑ t : ZMod 5, MGG.inn (g t) (MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) (g t))‖
      ≤ ∑ t : ZMod 5, 5 * Real.sqrt 2 * MGG.nrm2 (g t) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => hfiber_bound t)
  rw [hpair, Lnrm2_fiber_decomp]
  calc ‖(5 : ℂ) * ∑ t : ZMod 5, MGG.inn (g t) (MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) (g t))‖
      = 5 * ‖∑ t : ZMod 5, MGG.inn (g t) (MGG.AopPh (MGG.ch t) (MGG.ch (2 * t)) (g t))‖ := by
        rw [norm_mul]; norm_num
    _ ≤ 5 * ∑ t : ZMod 5, 5 * Real.sqrt 2 * MGG.nrm2 (g t) := by
        have : (0:ℝ) ≤ 5 := by norm_num
        nlinarith [hsum_bound]
    _ = 5 * Real.sqrt 2 * (5 * ∑ t : ZMod 5, MGG.nrm2 (g t)) := by
        rw [← Finset.mul_sum]; ring

/-! ## Existence of the lift -/

/-- **A loop-free `8`-regular graph on `5m²` vertices.** For every `m ≥ 2` there is a
`TannerCode.RegularGraph` on `5m²` vertices, exactly `8`-regular (a *bijective* ordered incidence
`Fin 8 ≃ {e // e touches v}`) with no self-loops (`fst_ne_snd`). This is all the statement
records; the witness is `liftGraph`, which moreover

* is *simple*: distinct edges have distinct unordered endpoint pairs
  (`liftGraph_no_parallel`), and the eight neighbours of each vertex are pairwise
  distinct (`nbr_inj`);
* has its eight neighbours given by the explicit formula (3.1) (`liftGraph_snd`
  together with `nbr`);
* satisfies the normalized spectral bound `θ ≤ 5√2/8` on mean-zero vectors
  (`liftGraph_spectral_bound`, which combines the five-fibre decomposition (4.5) with the
  MGG spectral estimate of `PCP.DinurReingold.MGG`). -/
theorem exists_simple_eightRegular_expander (m : ℕ) (hm : 2 ≤ m) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (G : TannerCode.RegularGraph V E 8),
      Fintype.card V = 5 * m ^ 2 ∧ (∀ e : E, G.fst e ≠ G.snd e) := by
  have : NeZero m := ⟨by omega⟩
  exact ⟨LVtx m, LVtx m × Fin 4, inferInstance, inferInstance, inferInstance, inferInstance,
    liftGraph, card_LVtx, liftGraph.fst_ne_snd⟩

end

end MGGLift
end
end PCP.DinurReingold
