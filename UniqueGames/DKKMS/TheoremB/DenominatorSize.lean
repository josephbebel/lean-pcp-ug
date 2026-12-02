import UniqueGames.DKKMS.TheoremB.Presentation

/-!
# The common denominator of the weights of the DKKMS reduction

Theorem B (the polynomial-time presentation of the reduction of Dinur–Khot–Kindler–Minzer–Safra
(DKKMS), "Towards a proof of the 2-to-1 Games Conjecture?") needs the lcm of the denominators of
the emitted game's weights to be polynomially bounded in the source length, because
`multWeightedGameEncoding` writes the multiplicities `mult` in unary
(`UniqueGames.DKKMS.MultPresentation.lcm_den_le_of_gapReducesPoly`).  This file bounds that
quantity for the first step of the reduction, `ThreeLin.foldedGame` (§§1–7), carries a common
scale through the remaining steps (§8), shows that the squaring step defeats a polynomial bound
of this kind (§9), and bounds the size fields of the emitted game (§10).

## The folded game

`edgeWeight` is `|𝒰|⁻¹ * restrictionWeight * |zoomB|⁻¹ * |zoomA|⁻¹`, and `restrictionWeight` is a
product over the `k` coordinates of `U` of `stepWeight`s taking the values `1-β`, `β/3`, `0`.  So a
naive denominator for one `edgeWeight` is `|𝒰| · (3·den β)^k · |zoomB| · |zoomA|`, and
`foldedGame` then divides by `goodMass`, which could in principle square it.

* **The division does not enlarge the denominator.**  `isScaledInt_normalize` (§2): if every
  member of a nonnegative family is an integer multiple of `1/D`, and one divides the family by its
  sum over any subset, the result is an integer multiple of `1/N` with `N = D · (that sum)`.  When
  the family sums to at most `1`, as `edgeWeight` does, `N ≤ D`: the numerator and the normalizer
  share the denominator `D`, and it cancels.
* **The factor `(3·den β)^k` remains, but it is a constant.**  `k`, `ell` and `β` are chosen
  before the instance in `weightedMainResultOn`: there `k := max (max k₀ (ell+3)) n` where `n`
  comes from `pow_unbounded_of_one_lt` applied to `δ`, not from the instance; instances with
  `k^3 > I.n` fail `NonDegenerate` and are sent to fixed fallback games.  So `(3·den β)^k` depends
  only on the target parameters `s`, `δ`.

`flatDen inst b ell k = |𝒰| · (3b)^k · windowDen inst ell k` is a common denominator for every
weight of `foldedGame` (§4, §5), where `b` is any common denominator of `β`.  Of its three factors:

* `|𝒰| = |legitTuples inst k| ≤ |E|^k` (`card_legitTuples_le`) is polynomial in the instance size
  at fixed `k`;
* `(3b)^k` is a constant;
* `windowDen inst ell k`, the lcm over the support of `|zoomB| · |zoomA|`, is a constant: the two
  zoom windows lie in spaces of dimension at most `3k` (a legitimate `k`-tuple has exactly `3k`
  variables), so `card_zoomA_le` and `card_zoomB_le` (§7) bound both by `2 ^ (3kℓ)`, and
  `windowDen ∣ lcm{1,…,2^{3kℓ}}²` (`windowDen_dvd_lcmUpTo_sq`).

So `lcm_den_foldedGame_le_pow` bounds the lcm of the weight denominators of `G_folded` by
`|E|^k · (3b)^k · lcm{1,…,2^{3kℓ}}²`, a degree-`k` polynomial in the instance size times a
constant of the target parameters.

## The later steps

The later steps (the reindexing in `foldedBundled`, `squareGame`, `splitGame`, and
`addPerfectMass` with padding `appendixPaddingMass`) change the weights again.  §8 carries a scale
through them; the resulting bound is not polynomial because of `squareGame`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace DenominatorSize
open Grassmann

/-! ## §1  Integrality over a scale

`IsScaledInt D x` says `x` is an integer multiple of `1/D`, i.e. `D` is a denominator for `x`.
For `D = 0` it holds for every `x`; statements below that need it to mean something assume
`0 < D`. -/

/-- `IsScaledInt D x`: `D * x` is an integer, i.e. `D` is a denominator for `x`. -/
def IsScaledInt (D : ℕ) (x : ℝ) : Prop := ∃ a : ℤ, (D : ℝ) * x = (a : ℝ)

namespace IsScaledInt

theorem zero (D : ℕ) : IsScaledInt D 0 := ⟨0, by simp⟩

theorem one : IsScaledInt 1 1 := ⟨1, by simp⟩

theorem add {D : ℕ} {x y : ℝ} (hx : IsScaledInt D x) (hy : IsScaledInt D y) :
    IsScaledInt D (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b, ?_⟩
  push_cast
  rw [mul_add, ha, hb]

theorem mul {D D' : ℕ} {x y : ℝ} (hx : IsScaledInt D x) (hy : IsScaledInt D' y) :
    IsScaledInt (D * D') (x * y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a * b, ?_⟩
  push_cast
  calc (D : ℝ) * (D' : ℝ) * (x * y) = ((D : ℝ) * x) * ((D' : ℝ) * y) := by ring
    _ = (a : ℝ) * (b : ℝ) := by rw [ha, hb]

/-- A denominator may always be enlarged to a multiple of itself. -/
theorem mono {D D' : ℕ} {x : ℝ} (hdvd : D ∣ D') (hx : IsScaledInt D x) : IsScaledInt D' x := by
  obtain ⟨c, rfl⟩ := hdvd
  obtain ⟨a, ha⟩ := hx
  refine ⟨c * a, ?_⟩
  push_cast
  calc (D : ℝ) * (c : ℝ) * x = (c : ℝ) * ((D : ℝ) * x) := by ring
    _ = (c : ℝ) * (a : ℝ) := by rw [ha]

theorem ite {D : ℕ} {x : ℝ} (p : Prop) [Decidable p] (hx : IsScaledInt D x) :
    IsScaledInt D (if p then x else 0) := by
  split
  · exact hx
  · exact zero D

/-- The reciprocal of a natural number has that number as a denominator. -/
theorem inv_natCast (n : ℕ) : IsScaledInt n ((n : ℝ)⁻¹) := by
  by_cases hn : n = 0
  · exact ⟨0, by simp [hn]⟩
  · exact ⟨1, by rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn)]; simp⟩

theorem sum {α : Type*} {D : ℕ} {s : Finset α} {f : α → ℝ}
    (h : ∀ i ∈ s, IsScaledInt D (f i)) : IsScaledInt D (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsScaledInt D) (fun _ _ ha hb => ha.add hb) (zero D) h

theorem prod {α : Type*} {D : ℕ} {s : Finset α} {f : α → ℝ}
    (h : ∀ i ∈ s, IsScaledInt D (f i)) : IsScaledInt (D ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end IsScaledInt

/-! ### Relation to `Rat.den` -/

/-- If `0 < D`, `D * x` is an integer and `x` is the real image of `r : ℚ`, then `r.den ∣ D`. -/
theorem den_dvd_of_isScaledInt {D : ℕ} (hD : 0 < D) {r : ℚ} {x : ℝ} (hx : ((r : ℚ) : ℝ) = x)
    (h : IsScaledInt D x) : r.den ∣ D := by
  obtain ⟨a, ha⟩ := h
  have hDne : ((D : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  have hq : (D : ℚ) * r = (a : ℚ) := by
    have : ((((D : ℚ) * r : ℚ)) : ℝ) = (((a : ℤ) : ℚ) : ℝ) := by
      push_cast
      rw [hx]
      exact_mod_cast ha
    exact_mod_cast this
  have hr : r = ((a : ℤ) : ℚ) / ((D : ℤ) : ℚ) := by
    field_simp at hq ⊢
    push_cast
    linarith [hq]
  have hdvd := Rat.den_dvd (a : ℤ) ((D : ℕ) : ℤ)
  rw [Rat.divInt_eq_div, ← hr] at hdvd
  exact_mod_cast hdvd

/-- The lcm of the denominators of a rational-valued weight family is at most any positive common
scale.  This is the quantity bounded in
`UniqueGames.DKKMS.MultPresentation.lcm_den_le_of_gapReducesPoly`. -/
theorem lcm_den_dvd_of_isScaledInt {α : Type*} [Fintype α] {D : ℕ} (hD : 0 < D)
    {w : α → ℝ} {r : α → ℚ} (hr : ∀ a, ((r a : ℚ) : ℝ) = w a)
    (h : ∀ a, IsScaledInt D (w a)) :
    (Finset.univ.lcm fun a => (r a).den) ∣ D :=
  Finset.lcm_dvd fun a _ => den_dvd_of_isScaledInt hD (hr a) (h a)

theorem lcm_den_le_of_isScaledInt {α : Type*} [Fintype α] {D : ℕ} (hD : 0 < D)
    {w : α → ℝ} {r : α → ℚ} (hr : ∀ a, ((r a : ℚ) : ℝ) = w a)
    (h : ∀ a, IsScaledInt D (w a)) :
    (Finset.univ.lcm fun a => (r a).den) ≤ D :=
  Nat.le_of_dvd hD (lcm_den_dvd_of_isScaledInt hD hr h)

/-- A real `x ∈ ratReals` has the denominator of its rational as a scale.  This provides the
hypothesis on `β` in §3 for the rational parameters of
`UniqueGames.DKKMS.TheoremB.RationalWeights`. -/
theorem isScaledInt_den_of_mem_ratReals {x : ℝ} (hx : x ∈ ratReals) :
    IsScaledInt (MultPresentation.ratOf hx).den x := by
  refine ⟨(MultPresentation.ratOf hx).num, ?_⟩
  have hc : ((MultPresentation.ratOf hx : ℚ) : ℝ) = x := MultPresentation.ratOf_cast hx
  have hq := Rat.den_mul_eq_num (MultPresentation.ratOf hx)
  have hr : ((MultPresentation.ratOf hx).den : ℝ) * ((MultPresentation.ratOf hx : ℚ) : ℝ)
      = ((MultPresentation.ratOf hx).num : ℝ) := by exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) hq
  rw [hc] at hr
  exact hr

/-! ## §2  Normalizing does not enlarge the denominator

`foldedGame` divides `edgeWeight` by `goodMass`, which is itself a sum of `edgeWeight`s.  Because
the numerator and the normalizer share the scale `D`, it cancels: the quotient has scale
`N = D · goodMass`, and `goodMass ≤ 1` gives `N ≤ D`. -/

/-- **The normalization lemma.**  If every `w a` has scale `D > 0` and `∑_{a ∈ s} w a > 0`, then
`N = D · ∑_{a ∈ s} w a` is a positive natural number and every `w a / ∑_{a ∈ s} w a` has scale
`N`. -/
theorem isScaledInt_normalize {α : Type*} {D : ℕ} {w : α → ℝ} {s : Finset α}
    (hD : 0 < D) (hw : ∀ a, IsScaledInt D (w a)) (hpos : 0 < ∑ a ∈ s, w a) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) = (D : ℝ) * ∑ a ∈ s, w a ∧
      ∀ a, IsScaledInt N (w a / ∑ a ∈ s, w a) := by
  classical
  obtain ⟨M, hM⟩ : IsScaledInt D (∑ a ∈ s, w a) := IsScaledInt.sum fun a _ => hw a
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hMpos : (0 : ℝ) < (M : ℝ) := by rw [← hM]; positivity
  have hMnat : 0 < M := by exact_mod_cast hMpos
  have hne : (∑ a ∈ s, w a) ≠ 0 := ne_of_gt hpos
  have hMcast : ((M.toNat : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hMnat.le
  refine ⟨M.toNat, by omega, ?_, ?_⟩
  · rw [hMcast]
    exact hM.symm
  · intro a
    obtain ⟨c, hc⟩ := hw a
    refine ⟨c, ?_⟩
    rw [hMcast]
    calc (M : ℝ) * (w a / ∑ a ∈ s, w a)
        = ((D : ℝ) * ∑ a ∈ s, w a) * (w a / ∑ a ∈ s, w a) := by rw [hM]
      _ = (D : ℝ) * w a := by field_simp
      _ = (c : ℝ) := hc

/-- The scale produced by `isScaledInt_normalize` is no larger than the one it started from, as
soon as the family sums to at most `1`. -/
theorem normalize_le {α : Type*} {D N : ℕ} {w : α → ℝ} {s : Finset α}
    (hN : (N : ℝ) = (D : ℝ) * ∑ a ∈ s, w a) (hle : ∑ a ∈ s, w a ≤ 1) : N ≤ D := by
  have h : (N : ℝ) ≤ (D : ℝ) := by
    rw [hN]
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  exact_mod_cast h

/-! ### An example for §2

The family `1/2, 1/3, 1/6` has common scale `6`, and normalizing by the sum over `{0,1}` (which is
`5/6`) gives a family of common scale `5`.  This is below `6` and not a divisor of it, so the
normalized family is not `6`-integral: normalization does change the denominator, and §2 says only
that it does not make it larger. -/

theorem normalize_example :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) = (6 : ℕ) * ∑ a ∈ ({0, 1} : Finset (Fin 3)),
        (![(1 : ℝ) / 2, 1 / 3, 1 / 6]) a ∧
      ∀ a, IsScaledInt N ((![(1 : ℝ) / 2, 1 / 3, 1 / 6]) a /
        ∑ a ∈ ({0, 1} : Finset (Fin 3)), (![(1 : ℝ) / 2, 1 / 3, 1 / 6]) a) := by
  refine isScaledInt_normalize (by norm_num) (fun a => ?_) ?_
  · fin_cases a
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · norm_num [Finset.sum_pair]

/-! ## §3  The `β`-biased product

`stepWeight` takes the three values `1-β`, `β/3`, `0`, so `3b` is a scale for it whenever `b` is
one for `β`; `restrictionWeight` is a product of `|U| = k` of them, so `(3b)^k` is a scale for it.
This factor remains in the scale; it is a constant because `k` and `β` are fixed before the
instance (see the module docstring). -/

open Boolean Boolean UniqueGames.DKKMS.ThreeLin Boolean

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {β : ℝ} {b ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem isScaledInt_stepWeight (hβ : IsScaledInt b β) (inst : ThreeLin ι E) (e : E)
    (o : Option ι) : IsScaledInt (3 * b) (stepWeight inst β e o) := by
  obtain ⟨a, ha⟩ := hβ
  cases o with
  | none =>
      refine ⟨3 * b - 3 * a, ?_⟩
      rw [stepWeight_none]
      push_cast
      linear_combination (-3 : ℝ) * ha
  | some i =>
      rw [stepWeight_some]
      refine IsScaledInt.ite _ ⟨a, ?_⟩
      push_cast
      linear_combination ha

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- If `b` is a scale for `β`, then `(3b)^{|U|}` is a scale for `restrictionWeight inst β U p`. -/
theorem isScaledInt_restrictionWeight (hβ : IsScaledInt b β) (inst : ThreeLin ι E)
    (U : Finset E) (p : ∀ e ∈ U, Option ι) :
    IsScaledInt ((3 * b) ^ U.card) (restrictionWeight inst β U p) := by
  have h := IsScaledInt.prod (D := 3 * b) (s := U.attach)
    (f := fun e : {x // x ∈ U} => stepWeight inst β e.1 (p e.1 e.2))
    (fun e _ => isScaledInt_stepWeight hβ inst _ _)
  rwa [Finset.card_attach] at h

/-! ## §4  A scale for the flat edge weight

The two uniform subspace steps contribute `|zoomB|⁻¹` and `|zoomA|⁻¹`, and the windows vary with
the edge, so a *common* scale needs their lcm.  `windowDen` is that lcm, taken over the support of
the edge distribution (off the support the weight is `0` and needs no scale). -/

open Boolean
open Classical in
/-- The lcm over the support of the product of the two zoom-window sizes. -/
def windowDen (inst : ThreeLin ι E) (ell k : ℕ) : ℕ :=
  (edgeSupport inst ell k).lcm fun x =>
    (zoomB inst ell x.1.1 x.1.2).card * (zoomA inst ell x.1.1 x.2.1).card

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem zoomCard_mul_dvd_windowDen {x : EdgeIndex ι E ell} (hx : x ∈ edgeSupport inst ell k) :
    (zoomB inst ell x.1.1 x.1.2).card * (zoomA inst ell x.1.1 x.2.1).card
      ∣ windowDen inst ell k :=
  Finset.dvd_lcm hx

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem windowDen_pos (inst : ThreeLin ι E) (ell k : ℕ) : 0 < windowDen inst ell k := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  obtain ⟨x, hx, hzero⟩ := Finset.lcm_eq_zero_iff.1 h
  rw [edgeSupport, Finset.mem_filter] at hx
  rcases Nat.mul_eq_zero.1 hzero with h1 | h1
  · exact absurd (Finset.card_eq_zero.1 h1) (Finset.ne_empty_of_mem hx.2.1)
  · exact absurd (Finset.card_eq_zero.1 h1) (Finset.ne_empty_of_mem hx.2.2)

/-- A common scale for every flat edge weight on the support: the number of legitimate tuples,
times the scale `(3b)^k` of the `β`-product (§3), times `windowDen`. -/
def flatDen (inst : ThreeLin ι E) (b ell k : ℕ) : ℕ :=
  (legitTuples inst k).card * (3 * b) ^ k * windowDen inst ell k

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem flatDen_pos (hne : (legitTuples inst k).Nonempty) (hb : 0 < b) :
    0 < flatDen inst b ell k :=
  Nat.mul_pos (Nat.mul_pos (Finset.card_pos.2 hne) (pow_pos (by omega) k))
    (windowDen_pos inst ell k)

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- If `b` is a scale for `β`, `flatDen inst b ell k` is a scale for `edgeWeight` at every edge of
the support. -/
theorem isScaledInt_edgeWeight (hβ : IsScaledInt b β) {x : EdgeIndex ι E ell}
    (hx : x ∈ edgeSupport inst ell k) :
    IsScaledInt (flatDen inst b ell k) (edgeWeight inst β ell k x) := by
  have hU : x.1.1.card = k :=
    card_of_mem_legitTuples (mem_legitTuples_of_mem_edgeSupport hx)
  have h1 : IsScaledInt ((legitTuples inst k).card) (((legitTuples inst k).card : ℝ)⁻¹) :=
    IsScaledInt.inv_natCast _
  have h2 : IsScaledInt ((3 * b) ^ k) (restrictionWeight inst β x.1.1 x.1.2) := by
    have h := isScaledInt_restrictionWeight hβ inst x.1.1 x.1.2
    rwa [hU] at h
  refine IsScaledInt.mono ?_
    (?_ : IsScaledInt ((legitTuples inst k).card * (3 * b) ^ k *
      ((zoomB inst ell x.1.1 x.1.2).card * (zoomA inst ell x.1.1 x.2.1).card)) _)
  · exact mul_dvd_mul_left _ (zoomCard_mul_dvd_windowDen hx)
  · rw [edgeWeight]
    exact (h1.mul h2).mul
      ((IsScaledInt.ite _ (IsScaledInt.inv_natCast _)).mul
        (IsScaledInt.ite _ (IsScaledInt.inv_natCast _)))

/-! ## §5  The folded game

§2 applied to `foldedGame`: its weight is `edgeWeight / goodMass`, and `goodMass` is the sum of the
same `edgeWeight`s over the good edges. -/

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem goodMass_le_one (h0 : 0 ≤ β) (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty)
    (hell : ell ≤ k) : goodMass inst β ell k ≤ 1 := by
  have hsum := goodMass_add_badMass (inst := inst) (β := β) (ell := ell) (k := k) h0 h1 hne hell
  have hbad : 0 ≤ ∑ x ∈ badEdges inst ell k, edgeWeight inst β ell k x :=
    Finset.sum_nonneg fun x _ => edgeWeight_nonneg h0 h1 k x
  linarith

open Classical in
/-- If `b > 0` is a scale for `β ∈ [0, 1]`, there is one `N` with `0 < N ≤ flatDen inst b ell k`
that is a scale for every weight of `G_folded`. -/
theorem exists_scale_foldedGame (hβ : IsScaledInt b β) (hb : 0 < b)
    (hthin : inst.PairwiseThin) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) :
    ∃ N : ℕ, 0 < N ∧ N ≤ flatDen inst b ell k ∧
      ∀ x : GoodEdge inst ell k,
        IsScaledInt N ((foldedGame hthin β h0 h1 hne hell hlk).weight x) := by
  have hDpos : 0 < flatDen inst b ell k := flatDen_pos hne hb
  have hw : ∀ x : GoodEdge inst ell k,
      IsScaledInt (flatDen inst b ell k) (edgeWeight inst β ell k x.1) := fun x =>
    isScaledInt_edgeWeight hβ (goodEdges_subset (inst := inst) (ell := ell) (k := k) x.2)
  have hsum : ∑ x ∈ validGoodEdges inst ell k, edgeWeight inst β ell k x.1
      = goodMass inst β ell k := sum_edgeWeight_validGoodEdges inst β ell k
  have hpos : 0 < ∑ x ∈ validGoodEdges inst ell k, edgeWeight inst β ell k x.1 := by
    rw [hsum]; exact goodMass_pos h0 h1 hne hell hlk
  obtain ⟨N, hNpos, hNeq, hN⟩ := isScaledInt_normalize hDpos hw hpos
  refine ⟨N, hNpos, ?_, ?_⟩
  · refine normalize_le hNeq ?_
    rw [hsum]
    exact goodMass_le_one h0 h1 hne hell
  · intro x
    have h := hN x
    rw [hsum] at h
    exact h

theorem exists_rat_of_isScaledInt {D : ℕ} (hD : 0 < D) {x : ℝ} (h : IsScaledInt D x) :
    ∃ q : ℚ, ((q : ℚ) : ℝ) = x := by
  obtain ⟨a, ha⟩ := h
  have hDne : ((D : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  refine ⟨(a : ℚ) / (D : ℚ), ?_⟩
  push_cast
  field_simp
  linarith [ha]

open Classical in
/-- If `β` has a positive scale `b`, every weight of `G_folded` is the real image of a rational, so
the rational weight vector that the lcm statements take as input exists. -/
theorem exists_rat_foldedGame_weights (hβ : IsScaledInt b β) (hb : 0 < b)
    (hthin : inst.PairwiseThin) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) :
    ∃ r : GoodEdge inst ell k → ℚ,
      ∀ x, ((r x : ℚ) : ℝ) = (foldedGame hthin β h0 h1 hne hell hlk).weight x := by
  obtain ⟨N, hNpos, _, hN⟩ := exists_scale_foldedGame hβ hb hthin h0 h1 hne hell hlk
  choose r hr using fun x => exists_rat_of_isScaledInt hNpos (hN x)
  exact ⟨r, hr⟩

open Boolean
open Classical in
/-- The lcm of the denominators of the weights of `G_folded` is at most `flatDen inst b ell k`.
This is the quantity that `UniqueGames.DKKMS.MultPresentation.lcm_den_le_of_gapReducesPoly`
requires to be polynomially bounded. -/
theorem lcm_den_foldedGame_le (hβ : IsScaledInt b β) (hb : 0 < b)
    (hthin : inst.PairwiseThin) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (r : GoodEdge inst ell k → ℚ)
    (hr : ∀ x, ((r x : ℚ) : ℝ) = (foldedGame hthin β h0 h1 hne hell hlk).weight x) :
    (Finset.univ.lcm fun x => (r x).den) ≤ flatDen inst b ell k := by
  obtain ⟨N, hNpos, hNle, hN⟩ := exists_scale_foldedGame hβ hb hthin h0 h1 hne hell hlk
  exact le_trans (lcm_den_le_of_isScaledInt hNpos hr hN) hNle

/-! ## §6  The three factors

`(3b)^k` is a constant: `k` and `β` are chosen before the instance in `weightedMainResultOn`.
`|𝒰|` is polynomial (`card_legitTuples_le`).  `windowDen` is bounded in §7. -/

omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- At most `|E|^k` legitimate tuples: `𝒰` is a set of `k`-subsets of `E`. -/
theorem card_legitTuples_le (inst : ThreeLin ι E) (k : ℕ) :
    (legitTuples inst k).card ≤ (Fintype.card E) ^ k := by
  classical
  calc (legitTuples inst k).card
      ≤ ((Finset.univ : Finset E).powersetCard k).card := Finset.card_filter_le _ _
    _ = (Fintype.card E).choose k := by rw [Finset.card_powersetCard, Finset.card_univ]
    _ ≤ (Fintype.card E) ^ k := Nat.choose_le_pow _ _

/-- `lcm {1, …, M}`: a common multiple of every positive natural at most `M`. -/
def lcmUpTo (M : ℕ) : ℕ := (Finset.Icc 1 M).lcm id

theorem lcmUpTo_pos (M : ℕ) : 0 < lcmUpTo M := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  obtain ⟨n, hn, hz⟩ := Finset.lcm_eq_zero_iff.1 h
  have : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  simp only [id] at hz
  omega

theorem dvd_lcmUpTo {n M : ℕ} (h1 : 0 < n) (h2 : n ≤ M) : n ∣ lcmUpTo M :=
  Finset.dvd_lcm (Finset.mem_Icc.2 ⟨h1, h2⟩)

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- If both zoom windows have at most `M` elements at every edge of the support, `windowDen`
divides `lcm{1,…,M}²`. -/
theorem windowDen_dvd_lcmUpTo_sq {M : ℕ}
    (hM : ∀ x ∈ edgeSupport inst ell k,
      (zoomB inst ell x.1.1 x.1.2).card ≤ M ∧ (zoomA inst ell x.1.1 x.2.1).card ≤ M) :
    windowDen inst ell k ∣ (lcmUpTo M) ^ 2 := by
  refine Finset.lcm_dvd fun x hx => ?_
  have hmem := hx
  rw [edgeSupport, Finset.mem_filter] at hmem
  have hB : 0 < (zoomB inst ell x.1.1 x.1.2).card :=
    Finset.card_pos.2 ⟨_, hmem.2.1⟩
  have hA : 0 < (zoomA inst ell x.1.1 x.2.1).card :=
    Finset.card_pos.2 ⟨_, hmem.2.2⟩
  rw [pow_two]
  exact mul_dvd_mul (dvd_lcmUpTo hB (hM x hx).1) (dvd_lcmUpTo hA (hM x hx).2)

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- If both zoom windows have at most `M` elements at every edge of the support, then
`flatDen inst b ell k ≤ |E|^k · (3b)^k · lcm{1,…,M}²`.  At fixed `k`, `b` and `M` this is a
polynomial in `|E|` of degree `k`. -/
theorem flatDen_le {M : ℕ}
    (hM : ∀ x ∈ edgeSupport inst ell k,
      (zoomB inst ell x.1.1 x.1.2).card ≤ M ∧ (zoomA inst ell x.1.1 x.2.1).card ≤ M) :
    flatDen inst b ell k ≤ (Fintype.card E) ^ k * (3 * b) ^ k * (lcmUpTo M) ^ 2 := by
  refine Nat.mul_le_mul (Nat.mul_le_mul (card_legitTuples_le inst k) le_rfl) ?_
  exact Nat.le_of_dvd (pow_pos (lcmUpTo_pos M) 2) (windowDen_dvd_lcmUpTo_sq hM)

/-! ## §7  The zoom-window count

`windowDen` is the lcm of the products of the two window sizes, and the windows are Grassmannian
slices inside spaces of dimension at most `3k`:
`zoomA inst ell U Lp = zoom ell Lp (inst.varSpace U)`, where `varSpace U` is spanned by the
variables of the `k` equations of `U`, three each (`ThreeLin.finrank_varSpace`); and
`zoomB inst ell U p = zoom (ell-1) ⊥ (coordSpace (restrVars inst U p))`, where
`restrVars inst U p` is contained in those same variables.  The number of
`ell`-dimensional subspaces of a `d`-dimensional `F2`-space is at most `2 ^ (d · ell)`
(`UniqueGames.DKKMS.grCard_le_two_pow_mul`), so `2 ^ (3kℓ)` bounds both.

The right-hand sides mention only `k` and `ell`, both fixed before the instance, so the bound of §6
is polynomial. -/

/-- A zoom window has at most `2 ^ (dim W · ℓ)` members, for any `Q`: forgetting `Q` only enlarges
the window, and `Zoom[⊥,W] = Gr(W,ℓ)` has `grCard (dim W) ℓ ≤ 2 ^ (dim W · ℓ)` members. -/
theorem card_zoom_le_two_pow {V : Type*} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] (ell : ℕ) (Q W : Submodule F2 V) :
    (zoom ell Q W).card ≤ 2 ^ (Module.finrank F2 W * ell) :=
  calc (zoom ell Q W).card ≤ (zoom ell (⊥ : Submodule F2 V) W).card :=
        Finset.card_le_card fun _ hL => mem_zoom.2 ⟨bot_le, (mem_zoom.1 hL).2⟩
    _ = grCard (Module.finrank F2 W) ell := card_zoom_bot W ell
    _ ≤ 2 ^ (Module.finrank F2 W * ell) := grCard_le_two_pow_mul _ _

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- On the support, `zoomA` has at most `2 ^ (3kℓ)` members: it is a window inside
`X_U = varSpace U`, which for a legitimate `k`-tuple has dimension exactly `3k`
(`ThreeLin.finrank_varSpace`). -/
theorem card_zoomA_le {x : EdgeIndex ι E ell} (hx : x ∈ edgeSupport inst ell k) :
    (zoomA inst ell x.1.1 x.2.1).card ≤ 2 ^ (3 * k * ell) := by
  have hmem := mem_legitTuples_of_mem_edgeSupport hx
  have hrank : Module.finrank F2 (inst.varSpace x.1.1) = 3 * k := by
    rw [finrank_varSpace (legit_of_mem_legitTuples hmem), card_of_mem_legitTuples hmem]
  have h := card_zoom_le_two_pow ell (x.2.1 : Submodule F2 (Space ι)) (inst.varSpace x.1.1)
  rw [hrank] at h
  simpa only [zoomA] using h

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- On the support, `zoomB` has at most `2 ^ (3kℓ)` members: it is a window inside
`X_V = coordSpace (restrVars inst U p)`, and at most three variables survive from each of the `k`
equations of `U` (`ThreeLin.card_restrictVars_le`), so `dim X_V ≤ 3k`. -/
theorem card_zoomB_le {x : EdgeIndex ι E ell} (hx : x ∈ edgeSupport inst ell k) :
    (zoomB inst ell x.1.1 x.1.2).card ≤ 2 ^ (3 * k * ell) := by
  have hmem := mem_legitTuples_of_mem_edgeSupport hx
  have hV : (restrVars inst x.1.1 x.1.2).card ≤ 3 * k := by
    have h := card_restrictVars_le (inst := inst) x.1.1 (toRestriction x.1.1 x.1.2)
    rw [card_of_mem_legitTuples hmem] at h
    simpa only [restrVars] using h
  have h := card_zoom_le_two_pow (ell - 1) (⊥ : Submodule F2 (Space ι))
    (coordSpace (restrVars inst x.1.1 x.1.2))
  rw [finrank_coordSpace] at h
  refine le_trans (by simpa only [zoomB] using h) (Nat.pow_le_pow_right (by norm_num) ?_)
  exact Nat.mul_le_mul hV (Nat.sub_le ell 1)

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `flatDen inst b ell k ≤ |E|^k · (3b)^k · lcm{1,…,2^{3kℓ}}²`.  The factors other than `|E|^k`
mention only `k`, `b` and `ell`, which are fixed before the instance in `weightedMainResultOn`. -/
theorem flatDen_le_pow :
    flatDen inst b ell k
      ≤ (Fintype.card E) ^ k * (3 * b) ^ k * (lcmUpTo (2 ^ (3 * k * ell))) ^ 2 :=
  flatDen_le fun _ hx => ⟨card_zoomB_le hx, card_zoomA_le hx⟩

open Classical in
/-- **The bound for `G_folded`.**  If `b > 0` is a scale for `β ∈ [0, 1]`, the lcm of the
denominators of the weights of the folded game is at most `|E|^k · (3b)^k · lcm{1,…,2^{3kℓ}}²`: a
polynomial of degree `k` in the size of the source instance, times a factor depending only on `k`,
`ell` and `b`. -/
theorem lcm_den_foldedGame_le_pow (hβ : IsScaledInt b β) (hb : 0 < b)
    (hthin : inst.PairwiseThin) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (r : GoodEdge inst ell k → ℚ)
    (hr : ∀ x, ((r x : ℚ) : ℝ) = (foldedGame hthin β h0 h1 hne hell hlk).weight x) :
    (Finset.univ.lcm fun x => (r x).den)
      ≤ (Fintype.card E) ^ k * (3 * b) ^ k * (lcmUpTo (2 ^ (3 * k * ell))) ^ 2 :=
  le_trans (lcm_den_foldedGame_le hβ hb hthin h0 h1 hne hell hlk r hr) flatDen_le_pow

/-! ## §8  The later steps of the reduction

§§4–7 bound `ThreeLin.foldedGame`.  The game that
`UniqueGames.DKKMS.SaturableChain.weightedCorollaryUG_present` produces is that game pushed through

```
foldedGame ─constAlphabet, reindexVertices→ foldedBundled
           ─squareGame→ ─splitGame→ ─addPerfectMass (appendixPaddingMass 2δ)→ ─reindexVertices→
           convertedBundled
```

or, in the degenerate cases, one of three explicit fallback games.  This section carries a common
scale along each of those arrows.

* `constAlphabet` and `reindexVertices` precompose the weight function with an equivalence, so a
  scale survives unchanged (`isScaledInt_reindexVertices`).
* `splitGame` halves every weight: scale `2N`.  `addPerfectMass η` replaces `w` by `(1-η)w` and
  adds one edge of weight `η`: scale `d·N` for any scale `d` of `η`, and `η` is an explicit rational
  function of the target parameter `δ` (`appendixPaddingMass_ratCast`), hence a constant.
* `squareGame` is the expensive step, and not only because it multiplies two weights.
  `pairWeight G p = w(e₁)·w(e₂) / rightMass(right e₁)` divides by the mass of the right vertex, and
  that normalizer differs from one right vertex to another.  Writing `w = a/D`, the masses are
  `A_b/D` with natural numbers `A_b` summing to `D` (only `A_b ≤ D`, `rightMass_le_one`, is used
  below), and the quotients are `a₁a₂/(D·A_b)`; a common denominator must therefore contain
  `lcm_b A_b`.  From `A_b ≤ D` alone one gets only `lcm_b A_b ∣ lcm{1,…,D}`, and
  `lcm{1,…,D} = e^{(1+o(1))D}`.  Even the sharp bound, Landau's function
  `g(D) = e^{(1+o(1))√(D log D)}`, is super-polynomial.

So the composite bound below is not polynomial, and the loss is at the squaring step, not at the
folded game.  `hasScale_convertedBundled` gives scale `d · 2 · D² · lcm{1,…,D}` from a source scale
`D`; with `D` polynomial in the instance size (§7), the factor `lcm{1,…,D}` is exponential.

* This is an upper bound, not a lower bound: it does not show that the actual lcm is large, only
  that this argument does not bound it polynomially.  A finer argument would have to use the
  arithmetic of the right-vertex masses `A_b` of `G_folded`.
* The standard remedy is to round the weights to polynomial precision before squaring, which
  changes the value by `o(1)` and gives every `A_b` a common denominator by construction.

`UniqueGames.DKKMS.TheoremB.RoundedSquare` adds that rounding step.  Rounding the edge weights to
a common denominator `1/N` is not enough: it leaves `pairWeight = a₁a₂/(N·A_b)` and the factor
`lcm_b A_b`.  The rounding has to be two-level, matching the structure of `pairWeight`: round the
right-vertex marginal to denominator `M` and each fibre's conditional distribution to denominator
`K`, and take the weight to be their product.  `RoundedSquare.isScaledInt_pairWeight_roundedGame`
then gives scale `M·K²` with no lcm, and `RoundedSquare.exists_rounded_unique` carries out the
whole conversion at padding `δ + η`, where `η` is the `ℓ¹` cost of the rounding.  This file does
not bound the `lcm_b A_b` of `G_folded` itself; the rounded reduction does not need it. -/

/-- `HasScale G N`: `N` is positive and `N · weight e` is an integer at every edge index of `G`. -/
def HasScale (G : WeightedBundledGame) (N : ℕ) : Prop :=
  0 < N ∧ ∀ e : Fin G.nE, IsScaledInt N (G.game.weight e)

theorem HasScale.pos {G : WeightedBundledGame} {N : ℕ} (h : HasScale G N) : 0 < N := h.1

theorem HasScale.mono {G : WeightedBundledGame} {N N' : ℕ} (h : HasScale G N) (hdvd : N ∣ N')
    (hN' : 0 < N') : HasScale G N' :=
  ⟨hN', fun e => IsScaledInt.mono hdvd (h.2 e)⟩

/-- The lcm of the weight denominators of a bundled game is at most any scale `N` of it.  This is
the quantity bounded in `UniqueGames.DKKMS.MultPresentation.lcm_den_le_of_gapReducesPoly`. -/
theorem lcm_den_le_of_hasScale {G : WeightedBundledGame} {N : ℕ} (h : HasScale G N)
    (r : Fin G.nE → ℚ) (hr : ∀ e, ((r e : ℚ) : ℝ) = G.game.weight e) :
    (Finset.univ.lcm fun e => (r e).den) ≤ N :=
  lcm_den_le_of_isScaledInt h.1 hr h.2

/-! ### §8.1  A rational's denominator is a scale -/

/-- The denominator of a rational is a scale for its real image. -/
theorem isScaledInt_den {q : ℚ} {x : ℝ} (h : ((q : ℚ) : ℝ) = x) : IsScaledInt q.den x := by
  refine ⟨q.num, ?_⟩
  rw [← h]
  exact_mod_cast congrArg (fun r : ℚ => (r : ℝ)) (Rat.den_mul_eq_num q)

/-- `appendixPaddingMass` at a rational argument is the image of an explicit rational. -/
theorem appendixPaddingMass_ratCast (q : ℚ) :
    appendixPaddingMass ((q : ℚ) : ℝ) = ((2 * q / (1 + 2 * q) : ℚ) : ℝ) := by
  rw [appendixPaddingMass]
  push_cast
  ring

/-- A scale for the appendix padding mass at a rational padding parameter `q`, depending only on
`q`.  Since `δ` is fixed before the instance (`exists_rat_padding`), this scale is a constant. -/
theorem isScaledInt_appendixPaddingMass (q : ℚ) :
    IsScaledInt (2 * q / (1 + 2 * q) : ℚ).den (appendixPaddingMass ((q : ℚ) : ℝ)) :=
  isScaledInt_den (appendixPaddingMass_ratCast q).symm

/-! ### §8.2  Dividing by a positive scaled quantity -/

/-- **The division lemma.**  If `x` has scale `D₁`, and `S ∈ (0, 1]` has scale `D > 0`, then `x / S`
has scale `D₁ · M` for some `M` with `0 < M ≤ D`.  This is `isScaledInt_normalize` with the
numerator's scale separate from the normalizer's. -/
theorem isScaledInt_div {D₁ D : ℕ} {x S : ℝ} (hD : 0 < D)
    (hx : IsScaledInt D₁ x) (hS : IsScaledInt D S) (hSpos : 0 < S) (hS1 : S ≤ 1) :
    ∃ M : ℕ, 0 < M ∧ M ≤ D ∧ IsScaledInt (D₁ * M) (x / S) := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨c, hc⟩ := hx
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hapos : (0 : ℝ) < (a : ℝ) := by rw [← ha]; positivity
  have haD : (a : ℝ) ≤ (D : ℝ) := by
    rw [← ha]
    nlinarith
  have hanat : 0 < a := by exact_mod_cast hapos
  have hcast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hanat.le
  refine ⟨a.toNat, by omega, ?_, ⟨(D : ℤ) * c, ?_⟩⟩
  · have : ((a.toNat : ℕ) : ℝ) ≤ ((D : ℕ) : ℝ) := by rw [hcast]; exact haD
    exact_mod_cast this
  · push_cast
    rw [hcast]
    calc (D₁ : ℝ) * (a : ℝ) * (x / S) = ((D : ℝ) * S) * ((D₁ : ℝ) * x) / S := by
          rw [← ha]; ring
      _ = (D : ℝ) * ((D₁ : ℝ) * x) := by field_simp
      _ = (D : ℝ) * (c : ℝ) := by rw [hc]

/-! ### §8.3  Reindexing does not change the weights -/

section Package

variable {A B Ed A' B' Ed' : Type*} {sA sB N : ℕ}

/-- `reindexVertices` precomposes the weight function with an equivalence, so every scale
survives. -/
theorem isScaledInt_reindexVertices
    (G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB))
    (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed)
    (h : ∀ e, IsScaledInt N (G.weight e)) (e' : Ed') :
    IsScaledInt N ((G.reindexVertices eA eB eE).weight e') := h _

end Package

/-! ### §8.4  The three conversion steps -/

section Convert

variable {A B Ed LA LB : Type*}
variable [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
variable [DecidableEq A] [DecidableEq B] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB]

open WeightedTwoToOneSquare

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- A scale for the weights is a scale for the right-vertex masses. -/
theorem isScaledInt_rightMass {N : ℕ} (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hw : ∀ e, IsScaledInt N (G.weight e)) (b : B) : IsScaledInt N (rightMass G b) :=
  IsScaledInt.sum fun e _ => hw e

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- The right-vertex masses are a partition of the total mass `1`, so each is at most `1`. -/
theorem rightMass_le_one (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (b : B) :
    rightMass G b ≤ 1 := by
  rw [← G.weight_total]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e he _ => ?_
  exact G.weight_nonneg e he

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- A common scale for the squared game: if every weight of `G` has scale `D > 0`, every
`pairWeight G p` has scale `D · D · lcm{1,…,D}`.  The `lcm{1,…,D}` factor comes from dividing by a
different right-vertex mass at each edge; see the §8 preamble. -/
theorem isScaledInt_pairWeight {D : ℕ} (hD : 0 < D)
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hw : ∀ e, IsScaledInt D (G.weight e)) (p : SquareEdge G) :
    IsScaledInt (D * D * lcmUpTo D) (pairWeight G p) := by
  rw [pairWeight]
  rcases eq_or_lt_of_le (rightMass_nonneg G (G.right p.1.1)) with h0 | hpos
  · rw [← h0, div_zero]
    exact IsScaledInt.zero _
  · obtain ⟨M, hMpos, hMD, hM⟩ := isScaledInt_div hD ((hw _).mul (hw _))
      (isScaledInt_rightMass G hw (G.right p.1.1)) hpos (rightMass_le_one G _)
    exact IsScaledInt.mono (mul_dvd_mul_left (D * D) (dvd_lcmUpTo hMpos hMD)) hM

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem isScaledInt_squareGame {D : ℕ} (hD : 0 < D)
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (hG : G.IsDTo1 2)
    (hw : ∀ e, IsScaledInt D (G.weight e)) (p : SquareEdge G) :
    IsScaledInt (D * D * lcmUpTo D) ((squareGame G hG).weight p) :=
  isScaledInt_pairWeight hD G hw p

end Convert

section Split

variable {A B Ed Label : Type*} [DecidableEq Ed] {N d : ℕ}

omit [DecidableEq Ed] in
/-- Splitting halves every weight. -/
theorem isScaledInt_splitGame
    (G : WeightedGame A B Ed (fun _ => Label) (fun _ => Label)) (h : G.TwoToTwoSplit)
    (hw : ∀ e, IsScaledInt N (G.weight e)) (ei : Ed × Fin 2) :
    IsScaledInt (2 * N) ((WeightedGame.TwoToTwoSplit.splitGame G h).weight ei) := by
  obtain ⟨a, ha⟩ := hw ei.1
  refine ⟨a, ?_⟩
  show ((2 * N : ℕ) : ℝ) * (G.weight ei.1 / 2) = (a : ℝ)
  push_cast
  rw [← ha]
  ring

/-- Padding scales the old weights by `1 - η` and adds one edge of weight `η`. -/
theorem isScaledInt_addPerfectMass
    (G : WeightedGame A B Ed (fun _ => Label) (fun _ => Label)) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη : IsScaledInt d η)
    (hw : ∀ e, IsScaledInt N (G.weight e)) (e : Ed ⊕ Unit) :
    IsScaledInt (d * N) ((G.addPerfectMass η hη0 hη1).weight e) := by
  have hone : IsScaledInt d (1 - η) := by
    obtain ⟨a, ha⟩ := hη
    exact ⟨(d : ℤ) - a, by push_cast; rw [mul_sub, ha, mul_one]⟩
  have hpad : IsScaledInt (d * N) η := IsScaledInt.mono ⟨N, rfl⟩ hη
  cases e with
  | inl e => exact hone.mul (hw e)
  | inr u => exact hpad

end Split

/-! ### §8.5  The composite -/

open WeightedTwoToOneSquare WeightedUnique

open Classical in
/-- `foldedBundled` has a scale `N ≤ flatDen inst b ell k`: it only renames the folded game, so
the scale of §5 carries over unchanged. -/
theorem exists_scale_foldedBundled (hβ : IsScaledInt b β) (hb : 0 < b)
    (hthin : inst.PairwiseThin) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) :
    ∃ N : ℕ, N ≤ flatDen inst b ell k ∧ HasScale (foldedBundled hthin h0 h1 hne hell hlk) N := by
  obtain ⟨N, hNpos, hNle, hN⟩ := exists_scale_foldedGame hβ hb hthin h0 h1 hne hell hlk
  exact ⟨N, hNle, hNpos, fun e => hN _⟩

open Classical in
/-- A scale for the game the conversion emits.  From a source scale `D` and a scale `d` for the
padding mass, `convertedBundled` has scale `d · (2 · D² · lcm{1,…,D})`.

The factor `lcm{1,…,D}` comes from the per-right-vertex normalization of the squaring step and is
not polynomial in `D`; see the §8 preamble. -/
theorem hasScale_convertedBundled {G : WeightedBundledGame} (hG : G.IsDTo1 2)
    {D d : ℕ} (hD : 0 < D) (hd : 0 < d) (hGs : HasScale G D)
    {δ : ℝ} (hδ : 0 ≤ δ) (hη : IsScaledInt d (appendixPaddingMass (2 * δ))) :
    HasScale (convertedBundled G hG δ hδ) (d * (2 * (D * D * lcmUpTo D))) := by
  have hposS : 0 < D * D * lcmUpTo D :=
    Nat.mul_pos (Nat.mul_pos hD hD) (lcmUpTo_pos D)
  refine ⟨Nat.mul_pos hd (Nat.mul_pos two_pos hposS), fun e => ?_⟩
  have hsq := isScaledInt_squareGame hD G.game hG hGs.2
  have hsp := isScaledInt_splitGame (squareGame G.game hG)
    (squareGame_twoToTwoSplit G.game hG) hsq
  exact isScaledInt_addPerfectMass _ (appendixPaddingMass_nonneg (by linarith))
    (appendixPaddingMass_le_one (by linarith)) hη hsp _

/-! ### §8.6  The fallback games -/

theorem hasScale_trivialWeightedBundledGame : HasScale trivialWeightedBundledGame 1 :=
  ⟨one_pos, fun _ => ⟨1, by
    show ((1 : ℕ) : ℝ) * (1 : ℝ) = ((1 : ℤ) : ℝ)
    norm_num⟩⟩

theorem hasScale_perfectProjectionBundledGame (m : ℕ) [NeZero m] :
    HasScale (perfectProjectionBundledGame m) 1 :=
  ⟨one_pos, fun _ => ⟨1, by
    show ((1 : ℕ) : ℝ) * (1 : ℝ) = ((1 : ℤ) : ℝ)
    norm_num⟩⟩

theorem hasScale_cyclicProjectionBundledGame (m : ℕ) [NeZero m] (hm : 0 < m) :
    HasScale (cyclicProjectionBundledGame m) m :=
  ⟨hm, fun _ => IsScaledInt.inv_natCast m⟩

open Classical in
/-- `uniqueReduction` at a rational padding parameter `q` has scale `d · (2 · D² · lcm{1,…,D})`.  In
the degenerate case the emitted game is `trivialWeightedBundledGame`, whose only weight is `1`. -/
theorem hasScale_uniqueReduction {G : WeightedBundledGame} {D d : ℕ} (hD : 0 < D) (hd : 0 < d)
    (hGs : HasScale G D) {q : ℚ} (hq : 0 ≤ (q : ℝ))
    (hd' : IsScaledInt d (appendixPaddingMass (2 * (q : ℝ)))) :
    HasScale (WeightedUnique.uniqueReduction ((q : ℚ) : ℝ) hq G)
      (d * (2 * (D * D * lcmUpTo D))) := by
  have hposS : 0 < D * D * lcmUpTo D :=
    Nat.mul_pos (Nat.mul_pos hD hD) (lcmUpTo_pos D)
  have hpos : 0 < d * (2 * (D * D * lcmUpTo D)) :=
    Nat.mul_pos hd (Nat.mul_pos two_pos hposS)
  rw [WeightedUnique.uniqueReduction]
  split
  · exact hasScale_convertedBundled ‹_› hD hd hGs hq hd'
  · exact hasScale_trivialWeightedBundledGame.mono (one_dvd _) hpos

/-! ### §8.7  The composite bound for the main case -/

theorem lcmUpTo_dvd_lcmUpTo {M M' : ℕ} (h : M ≤ M') : lcmUpTo M ∣ lcmUpTo M' :=
  Finset.lcm_dvd fun _n hn =>
    dvd_lcmUpTo (Finset.mem_Icc.1 hn).1 ((Finset.mem_Icc.1 hn).2.trans h)

theorem lcmUpTo_le_lcmUpTo {M M' : ℕ} (h : M ≤ M') : lcmUpTo M ≤ lcmUpTo M' :=
  Nat.le_of_dvd (lcmUpTo_pos M') (lcmUpTo_dvd_lcmUpTo h)

/-- The scale of §8.5 for the converted game is monotone in the source scale. -/
theorem convertScale_le {d N M : ℕ} (h : N ≤ M) :
    d * (2 * (N * N * lcmUpTo N)) ≤ d * (2 * (M * M * lcmUpTo M)) := by
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  exact Nat.mul_le_mul (Nat.mul_le_mul h h) (lcmUpTo_le_lcmUpTo h)

/-- The padding mass that `uniqueReduction` inserts at a rational parameter `q` has a scale
depending only on `q`. -/
theorem isScaledInt_padding_ratCast (q : ℚ) :
    IsScaledInt (2 * (2 * q) / (1 + 2 * (2 * q)) : ℚ).den
      (appendixPaddingMass (2 * ((q : ℚ) : ℝ))) := by
  have h : (2 : ℝ) * ((q : ℚ) : ℝ) = (((2 * q : ℚ)) : ℝ) := by push_cast; ring
  rw [h]
  exact isScaledInt_appendixPaddingMass (2 * q)

open Classical in
/-- **The composite scale in the main case.**  `G_folded`, reindexed and pushed through the
2-to-2-to-Unique conversion at a rational padding parameter `q`, has scale
`den(4q/(1+4q)) · 2 · N² · lcm{1,…,N}` for some `N ≤ flatDen`. -/
theorem exists_scale_uniqueReduction_foldedBundled (hβ : IsScaledInt b β) (hb : 0 < b)
    (hthin : inst.PairwiseThin) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    {q : ℚ} (hq : 0 ≤ ((q : ℚ) : ℝ)) :
    ∃ N : ℕ, N ≤ flatDen inst b ell k ∧
      HasScale (WeightedUnique.uniqueReduction ((q : ℚ) : ℝ) hq
          (foldedBundled hthin h0 h1 hne hell hlk))
        ((2 * (2 * q) / (1 + 2 * (2 * q)) : ℚ).den * (2 * (N * N * lcmUpTo N))) := by
  obtain ⟨N, hNle, hN⟩ := exists_scale_foldedBundled hβ hb hthin h0 h1 hne hell hlk
  exact ⟨N, hNle, hasScale_uniqueReduction hN.1 (2 * (2 * q) / (1 + 2 * (2 * q)) : ℚ).pos hN hq
    (isScaledInt_padding_ratCast q)⟩

open Classical in
/-- **The bound in the main case.**  The lcm of the denominators of the weights of the emitted
Unique Game is at most `den(4q/(1+4q)) · 2 · D² · lcm{1,…,D}` with `D = flatDen inst b ell k`, which
is at most `|E|^k · (3b)^k · lcm{1,…,2^{3kℓ}}²` by `flatDen_le_pow`.

`D` and `D²` are polynomial in the instance size times a constant of the target parameters, but
`lcm{1,…,D} = e^{(1+o(1))D}` is not.  So this bound is not polynomial, and the excess comes from the
per-right-vertex normalization of `squareGame`; see the §8 preamble. -/
theorem lcm_den_uniqueReduction_foldedBundled_le (hβ : IsScaledInt b β) (hb : 0 < b)
    (hthin : inst.PairwiseThin) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    {q : ℚ} (hq : 0 ≤ ((q : ℚ) : ℝ))
    (r : Fin (WeightedUnique.uniqueReduction ((q : ℚ) : ℝ) hq
      (foldedBundled hthin h0 h1 hne hell hlk)).nE → ℚ)
    (hr : ∀ e, ((r e : ℚ) : ℝ) = (WeightedUnique.uniqueReduction ((q : ℚ) : ℝ) hq
      (foldedBundled hthin h0 h1 hne hell hlk)).game.weight e) :
    (Finset.univ.lcm fun e => (r e).den)
      ≤ (2 * (2 * q) / (1 + 2 * (2 * q)) : ℚ).den *
          (2 * (flatDen inst b ell k * flatDen inst b ell k *
            lcmUpTo (flatDen inst b ell k))) := by
  obtain ⟨N, hNle, hN⟩ :=
    exists_scale_uniqueReduction_foldedBundled hβ hb hthin h0 h1 hne hell hlk hq
  exact le_trans (lcm_den_le_of_hasScale hN r hr) (convertScale_le hNle)

/-! ## §9  Which right-vertex masses would make squaring polynomial

§8 leaves one obstruction.  Writing the source weights as `w = a/D` and putting
`A_b = D · rightMass b`, the weights of `squareGame` are `a₁a₂/(D·A_b)`, so a common denominator
must contain `lcm_b A_b`, and §8 only uses `A_b ≤ D`, i.e. `lcm_b A_b ∣ lcm{1,…,D}`.

This section proves three things.

* **§9.1, a sufficient condition.**  If every `A_b` with `A_b ≠ 0` divides one number `M`, the
  squared weights have scale `D · M` (`isScaledInt_pairWeight_of_rightMassDvd`), with no lcm.  In
  particular if the game is right-regular (all nonzero right-vertex masses equal to one `A ≤ D`),
  the scale is `D·A ≤ D²`.
* **§9.2, no argument about `squareGame` alone can give it.**  For every profile of positive
  integers `A₀,…,A_{m-1}` there is a `2`-to-`1` weighted game with uniform weights `1/D`,
  `D = ∑ A_i`, whose right-vertex masses are exactly `A_i/D`, and every scale for its square is
  divisible by `D·A_i` for every `i` (`massProfileGame_scale_dvd`).  The profile `(2,3)` forces
  `30` where `D² = 25` (`massProfileGame_two_three_no_small_scale`), and the profile `1,2,…,m`
  forces `D · lcm{1,…,m}` with `D = m(m+1)/2` (`stairProfileGame_scale_dvd`).  This is `lcmUpTo` at
  argument about `√(2D)`, hence super-polynomial in `D` by Chebyshev's estimate (which is not
  formalized here).  So the lcm factor of `isScaledInt_pairWeight` cannot be removed by an argument
  about the general shape of `squareGame`; an improvement must use the arithmetic of the specific
  game.
* **§9.3, the game being squared is not right-regular.**  `foldedBundled` has right vertices of
  mass `0` (`BVertex`s whose variable set is larger than the `3k` variables a `k`-tuple can retain)
  alongside right vertices of positive mass, so its right masses are not all equal
  (`not_rightMassConst_foldedBundled`).

§9.3 refutes literal right-regularity, not equality of all nonzero masses, and gives no lower
bound on the actual `lcm_b A_b`.  Only right vertices of nonzero mass enter `pairWeight`.  Their
masses are `P[V]·(good fraction)/|Gr(X_V,ℓ-1)|` and vary with `V` because `P[V]` does (a restriction
leaving all `k` equations unrestricted has mass `(1-β)^k`, one restricting a single equation
`(1-β)^{k-1}β/3`), so they are not expected to coincide either.  This file does not bound their lcm.

`UniqueGames.DKKMS.TheoremB.RoundedSquare` adds a two-level rounding step before `squareGame`
(see the §8 preamble).  The `A_b` of the rounded game are the numerators of the rounded marginal,
which share the denominator `M` by construction, so the bound on `lcm_b A_b` for `G_folded` itself
is not needed. -/

/-! ### §9.1  A condition that removes the lcm factor -/

section RightMassScale

variable {A B Ed LA LB : Type*}
variable [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
variable [DecidableEq A] [DecidableEq B] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB]

open WeightedTwoToOneSquare

omit [Fintype A] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- The right-vertex masses sum to the total mass `1`. -/
theorem sum_rightMass (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) :
    ∑ b : B, rightMass G b = 1 := by
  classical
  rw [← G.weight_total]
  exact Finset.sum_fiberwise G.edges G.right G.weight

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- No edge lands on `b`, so `b` carries no mass. -/
theorem rightMass_eq_zero (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (b : B)
    (h : ∀ e ∈ G.edges, G.right e ≠ b) : rightMass G b = 0 :=
  Finset.sum_eq_zero fun e he => absurd (Finset.mem_filter.1 he).2 (h e (Finset.mem_filter.1 he).1)

omit [Fintype A] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- A right vertex of mass `0` rules out right-regularity: the masses sum to `1`, so they cannot
all equal a mass that vanishes. -/
theorem not_rightMass_const_of_eq_zero (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    {b₀ : B} (h0 : rightMass G b₀ = 0) : ¬ ∀ b b' : B, rightMass G b = rightMass G b' := by
  intro h
  have hz : ∑ b : B, rightMass G b = 0 :=
    Finset.sum_eq_zero fun b _ => (h b b₀).trans h0
  rw [sum_rightMass] at hz
  exact one_ne_zero hz

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- **The squaring step without the lcm.**  If every weight of `G` has scale `D > 0` and every
nonzero right-vertex mass is `A_b/D` with `A_b ∣ M`, then `D · M` is a scale for the squared
weights.

The hypothesis is not known for the games of the reduction, and §9.3 shows that its strongest form
(right-regularity) fails for them. -/
theorem isScaledInt_pairWeight_of_rightMassDvd {D M : ℕ} (hD : 0 < D)
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hw : ∀ e, IsScaledInt D (G.weight e))
    (hmass : ∀ b : B, rightMass G b ≠ 0 →
      ∃ Ab : ℕ, 0 < Ab ∧ Ab ∣ M ∧ (D : ℝ) * rightMass G b = (Ab : ℝ))
    (p : SquareEdge G) : IsScaledInt (D * M) (pairWeight G p) := by
  rw [pairWeight]
  by_cases h0 : rightMass G (G.right p.1.1) = 0
  · rw [h0, div_zero]
    exact IsScaledInt.zero _
  obtain ⟨Ab, hAbpos, ⟨t, ht⟩, hAb⟩ := hmass _ h0
  obtain ⟨a₁, ha₁⟩ := hw p.1.1
  obtain ⟨a₂, ha₂⟩ := hw p.2.1
  have hAbR : ((Ab : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hAbpos.ne'
  have hDR : ((D : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  refine ⟨(t : ℤ) * a₁ * a₂, ?_⟩
  have hS : rightMass G (G.right p.1.1) = (Ab : ℝ) / (D : ℝ) := by
    field_simp
    linarith [hAb]
  have hw1 : G.weight p.1.1 = (a₁ : ℝ) / (D : ℝ) := by
    field_simp
    linarith [ha₁]
  have hw2 : G.weight p.2.1 = (a₂ : ℝ) / (D : ℝ) := by
    field_simp
    linarith [ha₂]
  rw [hS, hw1, hw2, ht]
  push_cast
  field_simp

end RightMassScale

open WeightedTwoToOneSquare WeightedUnique in
/-- The scale of the conversion under the §9.1 condition: the bound of
`hasScale_convertedBundled` with `lcm{1,…,D}` replaced by any `M` that all nonzero right-vertex
masses divide.  For a right-regular game `M` can be the common `A ≤ D`, and the composite scale
becomes `d · 2 · D · M ≤ d · 2 · D²`.

Nothing here establishes the hypothesis, and §9.3 shows that its strongest form fails for the game
of the reduction. -/
theorem hasScale_convertedBundled_of_rightMassDvd {G : WeightedBundledGame} (hG : G.IsDTo1 2)
    {D d M : ℕ} (hD : 0 < D) (hd : 0 < d) (hM : 0 < M) (hGs : HasScale G D)
    (hmass : ∀ b : Fin G.nB, rightMass G.game b ≠ 0 →
      ∃ Ab : ℕ, 0 < Ab ∧ Ab ∣ M ∧ (D : ℝ) * rightMass G.game b = (Ab : ℝ))
    {δ : ℝ} (hδ : 0 ≤ δ) (hη : IsScaledInt d (appendixPaddingMass (2 * δ))) :
    HasScale (convertedBundled G hG δ hδ) (d * (2 * (D * M))) := by
  refine ⟨Nat.mul_pos hd (Nat.mul_pos two_pos (Nat.mul_pos hD hM)), fun e => ?_⟩
  have hsq : ∀ p, IsScaledInt (D * M) ((squareGame G.game hG).weight p) := fun p =>
    isScaledInt_pairWeight_of_rightMassDvd hD G.game hGs.2 hmass p
  have hsp := isScaledInt_splitGame (squareGame G.game hG)
    (squareGame_twoToTwoSplit G.game hG) hsq
  exact isScaledInt_addPerfectMass _ (appendixPaddingMass_nonneg (by linarith))
    (appendixPaddingMass_le_one (by linarith)) hη hsp _

/-! ### §9.2  The condition fails for games of general shape

`massProfileGame A` realizes any profile of right-vertex masses `A_i / ∑A_j` by a `2`-to-`1`
weighted game with uniform weights: right vertex `i` carries `A i` parallel edges of weight `1/D`.
Its squared weights are `1/(D·A_i)`, so every scale is divisible by every `D·A_i`, hence by
`D · lcm_i A_i`.  Taking the `A_i` pairwise coprime makes that product as large as one likes
relative to `D`; the two-vertex profile `(2,3)` already exceeds `D²`. -/

section Profile

open WeightedTwoToOneSquare

/-- The edge index of the mass-profile game: `A i` parallel edges above the right vertex `i`. -/
abbrev ProfileEdge {m : ℕ} (A : Fin m → ℕ) : Type := Σ i : Fin m, Fin (A i)

variable {m : ℕ} {A : Fin m → ℕ}

theorem card_profileEdge (A : Fin m → ℕ) : Fintype.card (ProfileEdge A) = ∑ i, A i := by
  simp [ProfileEdge]

/-- A weighted game with prescribed right-vertex masses: `A i` parallel edges of weight `1/D` above
right vertex `i`, with `D = ∑ A i`, so `rightMass i = A i / D`.  There is one left vertex, the
alphabets are `Fin 2` (left) and `Fin 1` (right), and every constraint accepts every pair, which
makes the game `2`-to-`1`. -/
def massProfileGame (A : Fin m → ℕ) (hD : 0 < ∑ i, A i) :
    WeightedGame Unit (Fin m) (ProfileEdge A) (fun _ => Fin 2) (fun _ => Fin 1) where
  edges := Finset.univ
  weight _ := ((∑ i, A i : ℕ) : ℝ)⁻¹
  left _ := ()
  right e := e.1
  accepts _ _ _ := True
  weight_nonneg _ _ := by positivity
  weight_total := by
    have hD' : ((∑ i, A i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_profileEdge]
    field_simp

@[simp] theorem massProfileGame_weight (hD : 0 < ∑ i, A i) (e : ProfileEdge A) :
    (massProfileGame A hD).weight e = ((∑ i, A i : ℕ) : ℝ)⁻¹ := rfl

@[simp] theorem massProfileGame_right (hD : 0 < ∑ i, A i) (e : ProfileEdge A) :
    (massProfileGame A hD).right e = e.1 := rfl

/-- The mass-profile game's constraints are `2`-to-`1`: over a one-element right alphabet the
vacuous constraint has both left labels in the single fibre. -/
theorem massProfileGame_isDTo1 (hD : 0 < ∑ i, A i) : (massProfileGame A hD).IsDTo1 2 := by
  intro e _
  refine ⟨fun _ => (0 : Fin 1), fun σ σ' => iff_of_true trivial (Subsingleton.elim _ _),
    fun σ' => ?_⟩
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : Fin 2 => Subsingleton.elim (0 : Fin 1) σ'),
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem card_incident_massProfileGame (hD : 0 < ∑ i, A i) (b : Fin m) :
    (incident (massProfileGame A hD) b).card = A b := by
  classical
  have h : incident (massProfileGame A hD) b
      = Finset.univ.map ⟨fun x : Fin (A b) => (⟨b, x⟩ : ProfileEdge A), fun x y hxy => by
          simpa using hxy⟩ := by
    ext e
    constructor
    · intro he
      have he1 : e.1 = b := (Finset.mem_filter.1 he).2
      obtain ⟨i, x⟩ := e
      cases he1
      exact Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩
    · intro he
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The right-vertex masses of `massProfileGame A` are `A b / ∑ A i`. -/
theorem massProfileGame_rightMass (hD : 0 < ∑ i, A i) (b : Fin m) :
    rightMass (massProfileGame A hD) b = (A b : ℝ) / ((∑ i, A i : ℕ) : ℝ) := by
  simp only [rightMass, massProfileGame_weight, Finset.sum_const, nsmul_eq_mul,
    card_incident_massProfileGame]
  rw [div_eq_mul_inv]

/-- If every `A i` is positive, the squared weights of `massProfileGame A` are `1/(D·A_i)`, with
`D = ∑ A i` and `i` the common right endpoint. -/
theorem massProfileGame_pairWeight (hA : ∀ i, 0 < A i) (hD : 0 < ∑ i, A i)
    (p : SquareEdge (massProfileGame A hD)) :
    pairWeight (massProfileGame A hD) p = (((∑ i, A i) * A p.1.1.1 : ℕ) : ℝ)⁻¹ := by
  have hDR : ((∑ i, A i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  have hAR : ((A p.1.1.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hA _).ne'
  rw [pairWeight, massProfileGame_rightMass, massProfileGame_weight, massProfileGame_weight]
  show ((∑ i, A i : ℕ) : ℝ)⁻¹ * ((∑ i, A i : ℕ) : ℝ)⁻¹
      / ((A p.1.1.1 : ℝ) / ((∑ i, A i : ℕ) : ℝ)) = _
  push_cast
  field_simp

/-- A scale for `1/n` is a multiple of `n`. -/
theorem dvd_of_isScaledInt_inv {n N : ℕ} (hn : 0 < n) (h : IsScaledInt N ((n : ℝ)⁻¹)) :
    n ∣ N := by
  obtain ⟨a, ha⟩ := h
  have hnR : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hR : ((N : ℕ) : ℝ) = (a : ℝ) * ((n : ℕ) : ℝ) := by
    field_simp at ha
    linarith
  have hz : (N : ℤ) = (n : ℤ) * a := by exact_mod_cast (by linarith [hR] : ((N : ℕ) : ℝ)
    = ((n : ℕ) : ℝ) * (a : ℝ))
  exact Int.ofNat_dvd.1 ⟨a, hz⟩

/-- If every `A i` is positive, every scale for the squared mass-profile game is divisible by
`D · A_i` for every `i`, with `D = ∑ A j`.  Choosing a profile with a large lcm shows that no
scale polynomial in `D` works for all such games. -/
theorem massProfileGame_scale_dvd (hA : ∀ i, 0 < A i) (hD : 0 < ∑ i, A i) {N : ℕ}
    (h : ∀ p, IsScaledInt N (pairWeight (massProfileGame A hD) p)) (i : Fin m) :
    (∑ j, A j) * A i ∣ N := by
  classical
  refine dvd_of_isScaledInt_inv (Nat.mul_pos hD (hA i)) ?_
  set e : ProfileEdge A := ⟨i, ⟨0, hA i⟩⟩ with he_def
  have he : e ∈ (massProfileGame A hD).edges := Finset.mem_univ _
  have hinc : e ∈ incident (massProfileGame A hD) ((massProfileGame A hD).right e) :=
    Finset.mem_filter.2 ⟨he, rfl⟩
  have hp := h ⟨⟨e, he⟩, ⟨e, hinc⟩⟩
  rwa [massProfileGame_pairWeight hA] at hp

/-- The profile `(2,3)` has `D = 5`; every positive scale for the squared game is divisible by
`lcm(10,15) = 30`, so exceeds `D² = 25`.  So the lcm factor of `isScaledInt_pairWeight` cannot be
removed by an argument about `squareGame` alone. -/
theorem massProfileGame_two_three_no_small_scale
    (hD : 0 < ∑ i, (![2, 3] : Fin 2 → ℕ) i) {N : ℕ} (hN : 0 < N)
    (h : ∀ p, IsScaledInt N (pairWeight (massProfileGame ![2, 3] hD) p)) : 25 < N := by
  have hA : ∀ i, 0 < (![2, 3] : Fin 2 → ℕ) i := by decide
  have h0 := massProfileGame_scale_dvd hA hD h 0
  have h1 := massProfileGame_scale_dvd hA hD h 1
  norm_num [Fin.sum_univ_two] at h0 h1
  have hlcm : Nat.lcm 10 15 ∣ N := Nat.lcm_dvd h0 h1
  have h30 : (30 : ℕ) ∣ N := by norm_num at hlcm; exact hlcm
  have := Nat.le_of_dvd hN h30
  omega

/-! #### The lcm is attained, not only `D²`

The profile `1,2,…,m` has right-vertex masses `i/D` with `D = m(m+1)/2`, and every scale for the
squared game is divisible by `D · lcm{1,…,m}`, the function `lcmUpTo` of the §8 bound evaluated at
about `√(2D)` rather than `D`.  Since `lcm{1,…,m} = e^{(1+o(1))m}` (Chebyshev; not formalized
here), that is super-polynomial in `D`.  So no bound polynomial in the source scale holds for
`squareGame` in general. -/

/-- The lcm of the profile `1,2,…,m` is `lcmUpTo m`. -/
theorem lcm_stairProfile (m : ℕ) :
    (Finset.univ.lcm fun i : Fin m => (i : ℕ) + 1) = lcmUpTo m := by
  classical
  have himg : ((Finset.univ : Finset (Fin m)).image fun i : Fin m => (i : ℕ) + 1)
      = Finset.Icc 1 m := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), i.2⟩
    · intro hn
      exact ⟨⟨n - 1, by omega⟩, by simp only []; omega⟩
  rw [lcmUpTo, ← himg, Finset.lcm_image]
  rfl

/-- For the profile `1,2,…,m` (`0 < m`), every scale for the squared game is divisible by
`D · lcm{1,…,m}`, with `D = ∑_{i<m}(i+1) = m(m+1)/2`. -/
theorem stairProfileGame_scale_dvd {m : ℕ} (hm : 0 < m)
    (hD : 0 < ∑ i : Fin m, ((i : ℕ) + 1)) {N : ℕ}
    (h : ∀ p, IsScaledInt N (pairWeight (massProfileGame (fun i : Fin m => (i : ℕ) + 1) hD) p)) :
    (∑ i : Fin m, ((i : ℕ) + 1)) * lcmUpTo m ∣ N := by
  classical
  have hA : ∀ i : Fin m, 0 < (i : ℕ) + 1 := fun _ => Nat.succ_pos _
  have hdvd : ∀ i : Fin m, (∑ j : Fin m, ((j : ℕ) + 1)) * ((i : ℕ) + 1) ∣ N :=
    fun i => massProfileGame_scale_dvd hA hD h i
  obtain ⟨N', rfl⟩ : (∑ j : Fin m, ((j : ℕ) + 1)) ∣ N := by
    simpa using hdvd ⟨0, hm⟩
  refine Nat.mul_dvd_mul_left _ ?_
  rw [← lcm_stairProfile]
  exact Finset.lcm_dvd fun i _ => (Nat.mul_dvd_mul_iff_left hD).1 (hdvd i)

/-- The stair profile's total, in closed form: `D = m(m+1)/2`. -/
theorem two_mul_sum_stairProfile (m : ℕ) :
    2 * (∑ i : Fin m, ((i : ℕ) + 1)) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hexp : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      rw [hexp, ← ih]
      ring

end Profile

/-! ### §9.3  The game being squared is not right-regular

The right vertices of `G_folded` are the pairs `b = (V, L')` with `L' ∈ Gr(X_V, ℓ-1)`, ranging over
all `V : Finset ι`.  The `V` of an edge is `restrictVars U c` for a legitimate `k`-tuple `U`, so it
retains at most three variables from each of the `k` equations of `U`: `|V| ≤ 3k`
(`ThreeLin.card_restrictVars_le`).  A `B`-vertex with a larger variable set is the endpoint of no
edge and carries mass `0`, while the masses sum to `1`, so they are not all equal. -/

section NotRegular

open UniqueGames.DKKMS.WeightedTwoToOneSquare Boolean

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The right endpoint of a good edge has at most `3k` variables: its variable set is
`restrictVars U c` for a legitimate `k`-tuple `U`. -/
theorem card_bVertexOf_V_le {x : EdgeIndex ι E ell} (hx : x ∈ goodEdges inst ell k) :
    (bVertexOf hx).V.card ≤ 3 * k := by
  have hmem := mem_legitTuples_of_mem_edgeSupport (mem_goodEdges.1 hx).1
  have h := card_restrictVars_le (inst := inst) x.1.1 (toRestriction x.1.1 x.1.2)
  rw [card_of_mem_legitTuples hmem] at h
  exact h

/-- Reindexing the vertices moves the zero right-masses along the equivalence. -/
theorem rightMass_reindexVertices_eq_zero {A B Ed A' B' Ed' : Type*} {sA sB : ℕ}
    [DecidableEq B']
    (G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB))
    (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed) (b' : B')
    (h : ∀ e ∈ G.edges, G.right e ≠ eB b') :
    rightMass (G.reindexVertices eA eB eE) b' = 0 := by
  refine rightMass_eq_zero _ _ fun e' he' => ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he'
  show eB.symm (G.right (eE (eE.symm e))) ≠ b'
  rw [Equiv.apply_symm_apply]
  intro hcon
  exact h e he (by rw [← hcon, Equiv.apply_symm_apply])

open Classical in
/-- A `B`-vertex with more than `3k` variables carries no mass in `foldedBundled`. -/
theorem rightMass_foldedBundled_eq_zero (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    {b₀ : BVertex ι ell} (hb₀ : 3 * k < b₀.V.card) :
    rightMass (foldedBundled hthin h0 h1 hne hell hlk).game (bVertexEquivFin b₀) = 0 := by
  rw [foldedBundled_game (β := β)]
  refine rightMass_reindexVertices_eq_zero _ _ _ _ _ fun x _ hcon => ?_
  have hx : bVertexOf x.2 = b₀ := bVertexEquivFin.symm_apply_apply b₀ ▸ hcon
  have hcard := card_bVertexOf_V_le (inst := inst) (ell := ell) (k := k) x.2
  rw [hx] at hcard
  omega

open Boolean
open Classical in
/-- **`foldedBundled` is not right-regular.**  If some `B`-vertex has more than `3k` variables, the
right-vertex masses of `foldedBundled` are not all equal, so the strongest form of the §9.1
condition fails.

`exists_wide_bVertex` provides such a vertex whenever the `3`-Lin instance has more than `3k`
variables; since `k` is fixed before the instance, this holds for every large enough instance. -/
theorem not_rightMassConst_foldedBundled (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    {b₀ : BVertex ι ell} (hb₀ : 3 * k < b₀.V.card) :
    ¬ ∀ j j' : Fin (foldedBundled hthin h0 h1 hne hell hlk).nB,
        rightMass (foldedBundled hthin h0 h1 hne hell hlk).game j
          = rightMass (foldedBundled hthin h0 h1 hne hell hlk).game j' :=
  not_rightMass_const_of_eq_zero _
    (rightMass_foldedBundled_eq_zero (β := β) hthin h0 h1 hne hell hlk hb₀)

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- An instance with more than `3k` variables (and at least `ℓ-1`) has a `B`-vertex with more than
`3k` variables: `V` is the whole variable set and the subspace is `X_S` for an `(ℓ-1)`-element set
`S` of variables. -/
theorem exists_wide_bVertex (hk : 3 * k < Fintype.card ι) (hell : ell - 1 ≤ Fintype.card ι) :
    ∃ b : BVertex ι ell, 3 * k < b.V.card := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (show ell - 1 ≤ (Finset.univ : Finset ι).card by rwa [Finset.card_univ])
  refine ⟨{ V := Finset.univ
            L := coordSpace S
            finrank_L := by rw [finrank_coordSpace, hS]
            L_le := fun v _ i hi => absurd (Finset.mem_univ i) hi }, ?_⟩
  rwa [Finset.card_univ]

end NotRegular

/-! ## §10  The size of the emitted game

§§1–9 bound the weights.  This section bounds the size fields `nE`, `nA`, `nB`, which a
`GapReducesPoly` into `multWeightedGameEncoding` also needs: `MultWeightedGame.encode` writes all
five size fields in unary (`UniqueGames.KhotODonnell.sizes_le_length_multEncode` gives
`2·(nA+nB+sA+sB+nE) ≤ |encode Q|`), so each must be polynomially bounded in the source length, as
`∑ mult` must be.

Every bound in this section is polynomial at fixed `k` and `ell`.  This is the relevant notion
because `k` and `ell` are chosen before the instance in `UniqueGames.DKKMS.weightedMainResultOn`
(they are defined from `ℓ₀`, `t`, `k₀`, `n`, none of which depends on the instance).  A bound of
the form `|E|^k` would not be polynomial if `k` could grow with the instance. -/

/-! ### §10.1  The restriction count

`restrictionFinset inst U = U.pi (fun _ => univ)` over `Option ι`, with no validity filter, so the
count is exactly `(|ι|+1)^{|U|}`.  (The valid restrictions, those naming a variable of their own
equation, number only `4^{|U|}`; `validGoodEdges` restricts to them, `goodEdges` does not.) -/

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The restrictions of `U` number exactly `(|ι|+1)^{|U|}`. -/
theorem card_restrictionFinset (inst : ThreeLin ι E) (U : Finset E) :
    (restrictionFinset inst U).card = (Fintype.card ι + 1) ^ U.card := by
  classical
  rw [restrictionFinset, Finset.card_pi]
  simp [Finset.prod_const, Fintype.card_option]

/-! ### §10.2  The two windows at a legitimate tuple

`card_zoomA_le` and `card_zoomB_le` (§7) are stated at a point of `edgeSupport`.  The edge count
needs the same bound at every `(U, p)` of the index set, in the support or not, so these are the
same proofs from `U ∈ legitTuples` alone. -/

open Grassmann Boolean
omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `zoomA` has at most `2 ^ (3kℓ)` members at every legitimate tuple. -/
theorem card_zoomA_le_of_mem_legitTuples {U : Finset E} (hU : U ∈ legitTuples inst k)
    (Lp : GrVertex (ell - 1) (Space ι)) :
    (zoomA inst ell U Lp).card ≤ 2 ^ (3 * k * ell) := by
  have hrank : Module.finrank F2 (inst.varSpace U) = 3 * k := by
    rw [finrank_varSpace (legit_of_mem_legitTuples hU), card_of_mem_legitTuples hU]
  have h := card_zoom_le_two_pow ell (Lp : Submodule F2 (Space ι)) (inst.varSpace U)
  rw [hrank] at h
  simpa only [zoomA] using h

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `zoomB` has at most `2 ^ (3kℓ)` members at every legitimate tuple. -/
theorem card_zoomB_le_of_mem_legitTuples {U : Finset E} (hU : U ∈ legitTuples inst k)
    (p : ∀ e ∈ U, Option ι) :
    (zoomB inst ell U p).card ≤ 2 ^ (3 * k * ell) := by
  have hV : (restrVars inst U p).card ≤ 3 * k := by
    have h := card_restrictVars_le (inst := inst) U (toRestriction U p)
    rw [card_of_mem_legitTuples hU] at h
    simpa only [restrVars] using h
  have h := card_zoom_le_two_pow (ell - 1) (⊥ : Submodule F2 (Space ι))
    (coordSpace (restrVars inst U p))
  rw [finrank_coordSpace] at h
  refine le_trans (by simpa only [zoomB] using h) (Nat.pow_le_pow_right (by norm_num) ?_)
  exact Nat.mul_le_mul hV (Nat.sub_le ell 1)

/-! ### §10.3  A nested-window count

`edgeSupport` is a filter of `S ×ˢ univ` by a condition of the form "the first component lies in a
window depending on the base point, and the second lies in a window depending on the base point
and the first component".  The naive product bound `|S| · |Gr(ℓ-1)| · |Gr(ℓ)|` would be exponential
in `|ι|`, since the full Grassmannians of `Space ι` are, while the two windows are not. -/

open Boolean
open Classical in
/-- If `f a` has at most `M` elements for `a ∈ S` and `g a b` at most `N` for `a ∈ S` and all `b`,
then the triples `(a, b, c)` with `a ∈ S`, `b ∈ f a`, `c ∈ g a b` number at most `|S| · M · N`. -/
theorem card_filter_nested_le {α₀ β₀ γ₀ : Type*} [Fintype β₀] [Fintype γ₀]
    (S : Finset α₀) (f : α₀ → Finset β₀) (g : α₀ → β₀ → Finset γ₀) {M N : ℕ}
    (hf : ∀ a ∈ S, (f a).card ≤ M) (hg : ∀ a ∈ S, ∀ b : β₀, (g a b).card ≤ N) :
    ((S ×ˢ (Finset.univ : Finset (β₀ × γ₀))).filter
        (fun x => x.2.1 ∈ f x.1 ∧ x.2.2 ∈ g x.1 x.2.1)).card ≤ S.card * (M * N) := by
  classical
  rw [Finset.card_filter, Finset.sum_product]
  refine le_trans (Finset.sum_le_sum fun a ha => ?_)
    (le_of_eq (by rw [Finset.sum_const, smul_eq_mul]))
  have hinner : ∀ b : β₀,
      (∑ c : γ₀, if b ∈ f a ∧ c ∈ g a b then (1 : ℕ) else 0)
        = if b ∈ f a then (g a b).card else 0 := by
    intro b
    by_cases hb : b ∈ f a
    · simp only [hb, true_and, ite_true]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]
    · simp [hb]
  calc (∑ y : β₀ × γ₀, if y.1 ∈ f a ∧ y.2 ∈ g a y.1 then (1 : ℕ) else 0)
      = ∑ b : β₀, ∑ c : γ₀, (if b ∈ f a ∧ c ∈ g a b then (1 : ℕ) else 0) :=
        Fintype.sum_prod_type _
    _ = ∑ b : β₀, (if b ∈ f a then (g a b).card else 0) :=
        Finset.sum_congr rfl fun b _ => hinner b
    _ = ∑ b ∈ f a, (g a b).card := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ _b ∈ f a, N := Finset.sum_le_sum fun b _ => hg a ha b
    _ = (f a).card * N := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ M * N := Nat.mul_le_mul_right _ (hf a ha)

/-! ### §10.4  The edge count of `G_folded` -/

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The pairs (legitimate tuple, restriction) number at most `|E|^k · (|ι|+1)^k`. -/
theorem card_sigma_restrictionFinset_le (inst : ThreeLin ι E) (k : ℕ) :
    ((legitTuples inst k).sigma fun U => restrictionFinset inst U).card
      ≤ (Fintype.card E) ^ k * (Fintype.card ι + 1) ^ k := by
  classical
  rw [Finset.card_sigma]
  calc ∑ U ∈ legitTuples inst k, (restrictionFinset inst U).card
      = ∑ _U ∈ legitTuples inst k, (Fintype.card ι + 1) ^ k := by
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [card_restrictionFinset, card_of_mem_legitTuples hU]
    _ = (legitTuples inst k).card * (Fintype.card ι + 1) ^ k := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Fintype.card E) ^ k * (Fintype.card ι + 1) ^ k :=
        Nat.mul_le_mul_right _ (card_legitTuples_le inst k)

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The support of the flat edge distribution has at most `|E|^k · (|ι|+1)^k · 2^{6kℓ}` elements:
`|E|^k` tuples, `(|ι|+1)^k` restrictions of each, and at most `2^{3kℓ} · 2^{3kℓ}` subspace pairs
above each of those. -/
theorem card_edgeSupport_le (inst : ThreeLin ι E) (ell k : ℕ) :
    (edgeSupport inst ell k).card
      ≤ (Fintype.card E) ^ k * (Fintype.card ι + 1) ^ k * 2 ^ (6 * k * ell) := by
  classical
  have h := card_filter_nested_le
    (S := (legitTuples inst k).sigma fun U => restrictionFinset inst U)
    (f := fun a => zoomB inst ell a.1 a.2)
    (g := fun a Lp => zoomA inst ell a.1 Lp)
    (M := 2 ^ (3 * k * ell)) (N := 2 ^ (3 * k * ell))
    (fun a ha => card_zoomB_le_of_mem_legitTuples (Finset.mem_sigma.1 ha).1 _)
    (fun a ha b => card_zoomA_le_of_mem_legitTuples (Finset.mem_sigma.1 ha).1 _)
  have hpow : (2 : ℕ) ^ (3 * k * ell) * 2 ^ (3 * k * ell) = 2 ^ (6 * k * ell) := by
    rw [← pow_add]
    congr 1
    ring
  rw [hpow] at h
  refine le_trans (le_trans (le_of_eq ?_) h) ?_
  · rw [edgeSupport, edgeIndexSet]
  · exact Nat.mul_le_mul_right _ (card_sigma_restrictionFinset_le inst k)

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The good edges number at most `|E|^k · (|ι|+1)^k · 2^{6kℓ}`. -/
theorem card_goodEdges_le (inst : ThreeLin ι E) (ell k : ℕ) :
    (goodEdges inst ell k).card
      ≤ (Fintype.card E) ^ k * (Fintype.card ι + 1) ^ k * 2 ^ (6 * k * ell) :=
  le_trans (Finset.card_le_card goodEdges_subset) (card_edgeSupport_le inst ell k)

open Boolean
open Classical in
/-- The edge count of `foldedBundled` is at most `|E|^k · (|ι|+1)^k · 2^{6kℓ}`; it is the number of
good flat edges.

At fixed `k` and `ell` this is a polynomial of degree `2k` in the two sizes of the source instance,
which by `UniqueGames.DKKMS.three_mul_m_eq_five_mul_n` are within a constant factor of each other,
hence of `BundledThreeLin.encode_length`. -/
theorem foldedBundled_nE_le (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) :
    (foldedBundled hthin h0 h1 hne hell hlk).nE
      ≤ (Fintype.card E) ^ k * (Fintype.card ι + 1) ^ k * 2 ^ (6 * k * ell) := by
  classical
  have hcard : (foldedBundled hthin h0 h1 hne hell hlk).nE = (goodEdges inst ell k).card := by
    show Fintype.card (GoodEdge inst ell k) = _
    rw [← Nat.card_eq_fintype_card, Nat.card_eq_finsetCard]
  rw [hcard]
  exact card_goodEdges_le inst ell k

/-! ### §10.5  The `B` side of `G_folded` is exponential

`BVertex ι ell` has an unconstrained field `V : Finset ι`, so the number of `B`-vertices is
exponential in the number of variables: every `V ⊇ S` gives a distinct vertex, for `S` any fixed
`(ℓ-1)`-element set.  These are the vertices of §9.3 (`rightMass_foldedBundled_eq_zero`: all but
those with `|V| ≤ 3k` are the endpoint of no edge).

This affects `foldedBundled` itself but not the emitted Unique Game: `convertedBundled` sets both
of its vertex counts from the source's `nA` (`convertedBundled_nB_eq` below), not from its `nB`. -/

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `2^{|ι| - (ℓ-1)} ≤ Nat.card (BVertex ι ell)` when `ℓ - 1 ≤ |ι|`.  Fix an `(ℓ-1)`-element
`S`; then `T ↦ (T ∪ S, X_S)` is injective on the subsets of `Sᶜ`. -/
theorem two_pow_le_card_bVertex (hell : ell - 1 ≤ Fintype.card ι) :
    2 ^ (Fintype.card ι - (ell - 1)) ≤ Nat.card (BVertex ι ell) := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (show ell - 1 ≤ (Finset.univ : Finset ι).card by rwa [Finset.card_univ])
  have : Fintype (BVertex ι ell) := Fintype.ofFinite _
  set F : Finset ι → BVertex ι ell := fun T =>
    { V := T ∪ S
      L := coordSpace S
      finrank_L := by rw [finrank_coordSpace, hS]
      L_le := by
        intro v hv
        rw [mem_coordSpace] at hv ⊢
        exact fun i hi => hv i fun h => hi (Finset.mem_union_right _ h) } with hF
  have hinj : Set.InjOn F ↑(Sᶜ.powerset) := by
    intro T₁ h₁ T₂ h₂ h
    have hsub₁ : T₁ ⊆ Sᶜ := Finset.mem_powerset.1 h₁
    have hsub₂ : T₂ ⊆ Sᶜ := Finset.mem_powerset.1 h₂
    have hunion : T₁ ∪ S = T₂ ∪ S := congrArg BVertex.V h
    ext i
    constructor
    · intro hi
      have : i ∈ T₂ ∪ S := hunion ▸ Finset.mem_union_left _ hi
      rcases Finset.mem_union.1 this with h' | h'
      · exact h'
      · exact absurd h' (Finset.mem_compl.1 (hsub₁ hi))
    · intro hi
      have : i ∈ T₁ ∪ S := hunion ▸ Finset.mem_union_left _ hi
      rcases Finset.mem_union.1 this with h' | h'
      · exact h'
      · exact absurd h' (Finset.mem_compl.1 (hsub₂ hi))
  calc 2 ^ (Fintype.card ι - (ell - 1))
      = (Sᶜ.powerset).card := by rw [Finset.card_powerset, Finset.card_compl, hS]
    _ ≤ (Finset.univ : Finset (BVertex ι ell)).card :=
        Finset.card_le_card_of_injOn F (fun a _ => Finset.mem_univ _) hinj
    _ = Nat.card (BVertex ι ell) := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- At `ell = 1` the `(ℓ-1)`-dimensional subspace is `⊥`, so there is a `B`-vertex for every
`V : Finset ι`: at least `2^{|ι|}` of them. -/
theorem two_pow_le_card_bVertex_one : 2 ^ Fintype.card ι ≤ Nat.card (BVertex ι 1) := by
  simpa using two_pow_le_card_bVertex (ι := ι) (ell := 1) (Nat.zero_le _)

open Classical in
/-- `foldedBundled.nB` is `Nat.card (BVertex ι ell)`, by definition. -/
theorem foldedBundled_nB_eq (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) :
    (foldedBundled hthin h0 h1 hne hell hlk).nB = Nat.card (BVertex ι ell) := rfl

open Classical in
/-- The right vertex count of `foldedBundled` is at least `2^{|ι| - (ℓ-1)}`, exponential in the
number of variables when `ell` is fixed before the instance.  So `foldedBundled` itself could not be
encoded with a unary size field in polynomial length. -/
theorem two_pow_le_foldedBundled_nB (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (hcard : ell - 1 ≤ Fintype.card ι) :
    2 ^ (Fintype.card ι - (ell - 1)) ≤ (foldedBundled hthin h0 h1 hne hell hlk).nB := by
  rw [foldedBundled_nB_eq (β := β)]
  exact two_pow_le_card_bVertex hcard

/-! ### §10.6  The vertex and edge counts of the converted game

`convertedBundled` indexes both sides by `Option (Fin G.nA)`: the padded, split square of a
`2`-to-`1` game has the same vertex set on both sides, the source's `A` side plus one padding
vertex.  So the source's `nB`, exponential by §10.5, does not affect the output, and the only
vertex count that matters is the source's `nA`. -/

section Emitted

open WeightedTwoToOneSquare WeightedUnique

@[simp] theorem convertedBundled_nA_eq (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) : (convertedBundled G hG δ hδ).nA = G.nA + 1 := by
  simp [convertedBundled]

@[simp] theorem convertedBundled_nB_eq (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) : (convertedBundled G hG δ hδ).nB = G.nA + 1 := by
  simp [convertedBundled]

/-- A `SquareEdge` is an ordered pair of edges with a common right endpoint, so there are at most
`nE²` of them. -/
theorem card_squareEdge_le (G : WeightedBundledGame) :
    Fintype.card (SquareEdge G.game) ≤ G.nE * G.nE := by
  classical
  have hle : G.game.edges.card ≤ G.nE := by
    simpa using Finset.card_le_univ G.game.edges
  calc Fintype.card (SquareEdge G.game)
      = ∑ _e : ↑G.game.edges, Fintype.card ↑(incident G.game (G.game.right _e.1)) :=
        Fintype.card_sigma
    _ ≤ ∑ _e : ↑G.game.edges, G.game.edges.card := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Fintype.card_coe]
        exact Finset.card_le_card (Finset.filter_subset _ _)
    _ = G.game.edges.card * G.game.edges.card := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe]
    _ ≤ G.nE * G.nE := Nat.mul_le_mul hle hle

/-- The edge count of `convertedBundled G` is at most `2 · nE² + 1`: `ConvertedEdge` is two copies
of the square (the split into two matchings) plus one padding edge. -/
theorem convertedBundled_nE_le (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (convertedBundled G hG δ hδ).nE ≤ 2 * (G.nE * G.nE) + 1 := by
  classical
  have hc : (convertedBundled G hG δ hδ).nE
      = Fintype.card (SquareEdge G.game) * 2 + 1 := by
    show Fintype.card (ConvertedEdge G) = _
    simp [ConvertedEdge]
  rw [hc]
  have := card_squareEdge_le G
  omega

end Emitted

/-! ### §10.6′  The size fields of the emitted game -/

section Composite

open WeightedTwoToOneSquare WeightedUnique

open Classical in
/-- The edge count of the emitted Unique Game is at most `2 · (|E|^k · (|ι|+1)^k · 2^{6kℓ})² + 1`,
a polynomial of degree `4k` in the two sizes of the source instance at fixed `k`, `ell`. -/
theorem convertedBundled_foldedBundled_nE_le (hthin : inst.PairwiseThin) {β : ℝ}
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k)
    (hlk : ell + 2 < k) (hG : (foldedBundled hthin h0 h1 hne hell hlk).IsDTo1 2)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (convertedBundled (foldedBundled hthin h0 h1 hne hell hlk) hG δ hδ).nE
      ≤ 2 * (((Fintype.card E) ^ k * (Fintype.card ι + 1) ^ k * 2 ^ (6 * k * ell)) *
              ((Fintype.card E) ^ k * (Fintype.card ι + 1) ^ k * 2 ^ (6 * k * ell))) + 1 := by
  refine le_trans (convertedBundled_nE_le _ hG δ hδ) ?_
  have h := foldedBundled_nE_le (β := β) hthin h0 h1 hne hell hlk
  exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul h h))

open Classical in
/-- The left vertex count of the emitted Unique Game is the number of classes of the folded game's
`A` side plus one (`convertedBundled_foldedBundled_nB_eq` gives the same for the right side); the
exponential `B` count of §10.5 does not enter. -/
theorem convertedBundled_foldedBundled_nA_eq (hthin : inst.PairwiseThin) {β : ℝ}
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k)
    (hlk : ell + 2 < k) (hG : (foldedBundled hthin h0 h1 hne hell hlk).IsDTo1 2)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (convertedBundled (foldedBundled hthin h0 h1 hne hell hlk) hG δ hδ).nA
      = Nat.card (FoldedVertex hthin k ell) + 1 :=
  convertedBundled_nA_eq _ hG δ hδ

open Classical in
theorem convertedBundled_foldedBundled_nB_eq (hthin : inst.PairwiseThin) {β : ℝ}
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k)
    (hlk : ell + 2 < k) (hG : (foldedBundled hthin h0 h1 hne hell hlk).IsDTo1 2)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (convertedBundled (foldedBundled hthin h0 h1 hne hell hlk) hG δ hδ).nB
      = Nat.card (FoldedVertex hthin k ell) + 1 :=
  convertedBundled_nB_eq _ hG δ hδ

open Boolean
open Classical in
/-- Both alphabets of the emitted Unique Game have size `2^ell`, a constant since `ell` is fixed
before the instance in `weightedMainResultOn`. -/
theorem convertedBundled_foldedBundled_sA_eq (hthin : inst.PairwiseThin) {β : ℝ}
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k)
    (hlk : ell + 2 < k) (hG : (foldedBundled hthin h0 h1 hne hell hlk).IsDTo1 2)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (convertedBundled (foldedBundled hthin h0 h1 hne hell hlk) hG δ hδ).sA = 2 ^ ell
      ∧ (convertedBundled (foldedBundled hthin h0 h1 hne hell hlk) hG δ hδ).sB = 2 ^ ell :=
  ⟨rfl, rfl⟩

end Composite

/-! ### §10.7  The last size field: `nA`

Combining §10.4 and §10.6: for the emitted Unique Game `convertedBundled (foldedBundled …) …`,

* `nE ≤ 2·(|E|^k · (|ι|+1)^k · 2^{6kℓ})² + 1`, polynomial at fixed `k`, `ell`;
* `sA = sB = 2^ell`, a constant of the target parameters;
* `nA = nB = Nat.card (FoldedVertex hthin k ell) + 1`.

The last is bounded in `UniqueGames.DKKMS.TheoremB.FoldedVertexCount`:

```
Nat.card (FoldedVertex hthin k ell) ≤ |E|^k · 2^{3kℓ}
```

(`FoldedVertexCount.card_foldedVertex_le_poly`, and
`FoldedVertexCount.convertedBundled_foldedBundled_nA_le` for the emitted field), a degree-`k`
polynomial in the source instance size at fixed `k`, `ell`, by the argument of §10.4.

That bound uses the field `card_U : U.card = k` of `AVertex`, the left vertices of the reduction.
The paper's `𝒰` is a set of `k`-tuples, and every edge of `goodEdges` has `|U| = k`
(`card_of_mem_legitTuples`).  Without that field the `A` side would contain a vertex for every
variable-disjoint set of equations satisfying condition (b), of any size, that admits an
`ℓ`-dimensional `L`, and `FoldedVertexCount.two_pow_le_card_foldedVertex` shows those give
`2^{|U|-ℓ}` distinct classes.  With it, the tuple lies in `legitTuples inst k`
(`FoldedVertexCount.aVertex_mem_legitTuples`) and the count above follows.

So every field written by the unary encoding of `UniqueGames.KhotODonnell.Machine.Encoding` is
polynomially bounded.

The bound `card_foldedVertex_le` below is exponential; `FoldedVertexCount.card_foldedVertex_le_poly`
is the polynomial one. -/

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The class map is surjective, so there are no more classes than `A`-vertices. -/
theorem card_foldedVertex_le_card_aVertex (hthin : inst.PairwiseThin) (ell : ℕ) :
    Nat.card (FoldedVertex hthin k ell) ≤ Nat.card (AVertex inst k ell) :=
  Nat.card_le_card_of_surjective (fun a => FoldedVertex.mk a) Quotient.exists_rep

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- An `AVertex` is determined by its tuple and its subspace, the remaining fields being
propositions. -/
theorem aVertex_injective (inst : ThreeLin ι E) (ell : ℕ) :
    Function.Injective fun a : AVertex inst k ell => (a.U, a.L) := by
  intro a b h
  obtain ⟨U₁, c₁, l₁, lb₁, L₁, f₁, le₁, i₁⟩ := a
  obtain ⟨U₂, c₂, l₂, lb₂, L₂, f₂, le₂, i₂⟩ := b
  simp only [Prod.mk.injEq] at h
  obtain ⟨hU, hL⟩ := h
  subst hU
  subst hL
  rfl

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- An exponential upper bound on the `A` side: at most `2^{|E|}` tuples times the number of
subspaces of the ambient space.  `FoldedVertexCount.card_foldedVertex_le_poly` is the polynomial
bound. -/
theorem card_foldedVertex_le (hthin : inst.PairwiseThin) (ell : ℕ) :
    Nat.card (FoldedVertex hthin k ell)
      ≤ 2 ^ (Fintype.card E) * Nat.card (Submodule F2 (Space ι)) := by
  classical
  refine le_trans (card_foldedVertex_le_card_aVertex hthin ell) ?_
  have : Finite (Submodule F2 (Space ι)) :=
    Finite.of_injective (fun p : Submodule F2 (Space ι) => (p : Set (Space ι)))
      SetLike.coe_injective
  have h := Nat.card_le_card_of_injective _ (aVertex_injective (k := k) inst ell)
  refine le_trans h (le_of_eq ?_)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Finset E), Fintype.card_finset]

end DenominatorSize

end UniqueGames.DKKMS
