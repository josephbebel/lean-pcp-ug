import UniqueGames.DKKMS.TheoremB.DenominatorSize
import UniqueGames.DKKMS.Machine.Round.Arith

/-!
# The folded game's weights as one integer ratio

`roundDist_ratio` (`UniqueGames.DKKMS.Machine.Round.Arith`) turns the rounding into `Nat` division
provided the weights on a fibre are presented as `a x / d` with `a` and `d` naturals.  This file
supplies such a presentation for the source game.  It is not the minimal scale, but it is
computable.

`foldedGame`'s weight is `edgeWeight x / goodMass` with `goodMass = ∑ edgeWeight` over the kept
edges, so multiplying numerator and denominator by `flatDen` gives

```
weight x = flatNum x / ∑ y ∈ validGoodEdges, flatNum y
```

with `flatNum x = flatDen · edgeWeight x` a natural number on the support (`isScaledInt_edgeWeight`,
plus nonnegativity).  The denominator is the total of the good-edge numerators
(`foldedGame_weight_ratio`).  The reduced scale of `exists_scale_foldedGame` is not needed: at a
fixed rounding scale, `roundDist` gives the same result for every exact representation of the
rational weight.

`sum_foldedGame_weight_ratio` is the same statement for an arbitrary sub-`Finset` of edges, which
is what `margOf` needs: `rightMass` is a sum over a fibre, and a sum of ratios over a common
denominator is a ratio over that denominator.

`flatNum` is defined by a floor, so `flatNum_eq_mul` gives a floor-free form on the support:

```
flatNum x = restrictionNum (U, p) · windowQuot x
```

a product over the `k` coordinates of `U` times one `Nat` division that is exact by
`zoomCard_mul_dvd_windowDen`.  `restrictionNum_prod` then removes the remaining floor:

```
restrictionNum (U, p) = ∏ e ∈ U.attach, stepNum e (p e)
stepNum e none     = 3b − 3·betaNum
stepNum e (some i) = if i ∈ inst.vars e then betaNum else 0
```

Here `b` and `betaNum` are constants of the reduction (`β` is a fixed rational parameter, not a
function of the instance), so the restriction numerator is a product of powers of two fixed numbers,
cut off by the membership test `i ∈ inst.vars e`.

## Implementation notes

The rounding itself uses the exact-rational commands of `Complexity.RAM.Structured.Rat`
(`ratMulCmd` followed by `ratFloorCmd` computes `a·N/d`).  These occupy the registers `R₁₂ … R₂₃`,
the same window as the DKKMS registers; the commands the rounding uses leave `candBaseVar` intact,
so a caller saves the few registers a call overwrites into scratch slots
(`UniqueGames.DKKMS.Machine.Round.RatSave`) instead of relocating either register set.

`roundDist_ratio` works at any presentation `w = a/d`, so the program may choose `d`:

* **The denominator is the accumulated total.**  `d` occurs only at the marginal level: `condOf`
  divides by `fibreNum b`, and `condWeight_ratio` shows the two `d`s cancel there.  The marginal
  level's `d` is `∑_b fibreNum b`, the running sum of the totals of the counting pass, so there is
  no separate denominator to compute; `roundTotalAddr` holds a sum, not a scale.
* **The window lcm is computed, not bounded.**  `windowDen_dvd_lcmUpTo_sq` bounds `windowDen` by
  `lcmUpTo(2^{3kℓ})²`, a constant of the target parameters, but its bit length is of order
  `2^{3kℓ}` (since `log lcm{1,…,N} ≍ N`), and every cost contains a `valueWidth vb` factor.  The
  program instead computes the lcm of the records' window values, `|records|` Euclid iterations on
  numbers below `2^{6kℓ}`, with `divmodCmd` supplying the `%`.

The window sizes are counted in `UniqueGames.DKKMS.Machine.Numerator.ZoomCard`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace DenominatorSize

open Boolean Boolean UniqueGames.DKKMS.ThreeLin Boolean

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {β : ℝ} {b ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-! ## §1  The numerator -/

open Boolean
open Classical in
/-- **The flat edge weight's numerator at the scale `flatDen`**: `⌊flatDen · edgeWeight x⌋`.  On
the support the floor is exact (`flatNum_cast`); off the support it is not used. -/
def flatNum (inst : ThreeLin ι E) (β : ℝ) (b ell k : ℕ) (x : EdgeIndex ι E ell) : ℕ :=
  ⌊(flatDen inst b ell k : ℝ) * edgeWeight inst β ell k x⌋₊

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **On the support the floor is exact**: `flatNum x = flatDen · edgeWeight x` as reals.
`isScaledInt_edgeWeight` gives an integer, and the weight and the scale are nonnegative. -/
theorem flatNum_cast (hβ : IsScaledInt b β) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {x : EdgeIndex ι E ell} (hx : x ∈ edgeSupport inst ell k) :
    ((flatNum inst β b ell k x : ℕ) : ℝ)
      = (flatDen inst b ell k : ℝ) * edgeWeight inst β ell k x := by
  obtain ⟨a, ha⟩ := isScaledInt_edgeWeight (b := b) hβ hx
  have hnn : (0 : ℝ) ≤ (a : ℝ) := by
    rw [← ha]
    exact mul_nonneg (Nat.cast_nonneg _) (edgeWeight_nonneg h0 h1 k x)
  have ha0 : 0 ≤ a := by exact_mod_cast hnn
  have hcast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha0
  simp only [flatNum, ha]
  rw [← hcast, Nat.floor_natCast]

/-! ## §1.5  The numerator, factored

`flatNum` is defined by a floor.  This section gives its closed form on the support: the
restriction's own numerator times the window quotient, both of them `Nat`.  It matches the
program's structure: a product over the `k` coordinates of `U`, then one division that is exact by
`zoomCard_mul_dvd_windowDen`. -/

open Boolean
open Classical in
/-- **The window quotient**: `windowDen` divided by this edge's own two window sizes.  Exact on the
support. -/
def windowQuot (inst : ThreeLin ι E) (ell k : ℕ) (x : EdgeIndex ι E ell) : ℕ :=
  windowDen inst ell k
    / ((zoomB inst ell x.1.1 x.1.2).card * (zoomA inst ell x.1.1 x.2.1).card)

/-- **The restriction's numerator**, `⌊(3b)^{|U|} · restrictionWeight⌋`, at its own scale
`(3b)^{|U|}`. -/
def restrictionNum (inst : ThreeLin ι E) (β : ℝ) (b : ℕ) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) : ℕ :=
  ⌊((3 * b) ^ U.card : ℝ) * restrictionWeight inst β U p⌋₊

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The restriction's floor is exact**: `restrictionNum = (3b)^{|U|} · restrictionWeight` as
reals. -/
theorem restrictionNum_cast (hβ : IsScaledInt b β) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (U : Finset E) (p : ∀ e ∈ U, Option ι) :
    ((restrictionNum inst β b U p : ℕ) : ℝ)
      = ((3 * b) ^ U.card : ℝ) * restrictionWeight inst β U p := by
  obtain ⟨a, ha⟩ := isScaledInt_restrictionWeight (b := b) hβ inst U p
  have hcast : (((3 * b) ^ U.card : ℕ) : ℝ) = ((3 * b) ^ U.card : ℝ) := by push_cast; ring
  rw [hcast] at ha
  have hnn : (0 : ℝ) ≤ (a : ℝ) := by
    rw [← ha]
    exact mul_nonneg (by positivity) (restrictionWeight_nonneg h0 h1 U p)
  have ha0 : 0 ≤ a := by exact_mod_cast hnn
  have htn : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha0
  simp only [restrictionNum, ha]
  rw [← htn, Nat.floor_natCast]

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The window quotient is exact on the support**: `windowQuot · |zoomB| · |zoomA| = windowDen`. -/
theorem windowQuot_mul (inst : ThreeLin ι E) (ell k : ℕ) {x : EdgeIndex ι E ell}
    (hx : x ∈ edgeSupport inst ell k) :
    windowQuot inst ell k x
        * ((zoomB inst ell x.1.1 x.1.2).card * (zoomA inst ell x.1.1 x.2.1).card)
      = windowDen inst ell k :=
  Nat.div_mul_cancel (zoomCard_mul_dvd_windowDen hx)

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The flat numerator, factored**: on the support, `flatNum x = restrictionNum · windowQuot x`,
a product over the `k` coordinates of `U` times one exact division, with no real number and no
floor on the right. -/
theorem flatNum_eq_mul (hβ : IsScaledInt b β) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {x : EdgeIndex ι E ell} (hx : x ∈ edgeSupport inst ell k) :
    flatNum inst β b ell k x
      = restrictionNum inst β b x.1.1 x.1.2 * windowQuot inst ell k x := by
  obtain ⟨hB, hA⟩ : x.2.1 ∈ zoomB inst ell x.1.1 x.1.2
      ∧ x.2.2 ∈ zoomA inst ell x.1.1 x.2.1 := (Finset.mem_filter.1 hx).2
  have hcard : x.1.1.card = k :=
    card_of_mem_legitTuples (mem_legitTuples_of_mem_edgeSupport hx)
  -- the three cardinalities that must not vanish
  have hUpos : 0 < (legitTuples inst k).card :=
    Finset.card_pos.2 ⟨x.1.1, mem_legitTuples_of_mem_edgeSupport hx⟩
  have hBpos : 0 < (zoomB inst ell x.1.1 x.1.2).card := Finset.card_pos.2 ⟨_, hB⟩
  have hApos : 0 < (zoomA inst ell x.1.1 x.2.1).card := Finset.card_pos.2 ⟨_, hA⟩
  have hU' : ((legitTuples inst k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hB' : ((zoomB inst ell x.1.1 x.1.2).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hA' : ((zoomA inst ell x.1.1 x.2.1).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the window identity, in ℝ
  have hwq : ((windowQuot inst ell k x : ℕ) : ℝ)
      * (((zoomB inst ell x.1.1 x.1.2).card : ℕ) : ℝ)
        * (((zoomA inst ell x.1.1 x.2.1).card : ℕ) : ℝ)
      = ((windowDen inst ell k : ℕ) : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (windowQuot_mul inst ell k hx)
    push_cast at h ⊢
    linarith [h]
  have hrn := restrictionNum_cast (b := b) (inst := inst) hβ h0 h1 x.1.1 x.1.2
  rw [hcard] at hrn
  have hfn := flatNum_cast (b := b) hβ h0 h1 hx
  have : ((flatNum inst β b ell k x : ℕ) : ℝ)
      = ((restrictionNum inst β b x.1.1 x.1.2 * windowQuot inst ell k x : ℕ) : ℝ) := by
    rw [hfn, flatDen, edgeWeight, ite_eq_left hB, ite_eq_left hA]
    push_cast
    field_simp
    nlinarith [hrn, hwq]
  exact_mod_cast this

/-! ## §1.6  The restriction numerator as a product of two constants

`restrictionNum` is still defined by a floor.  This section removes it: each coordinate
contributes one of `3b − 3·betaNum`, `betaNum` and `0`, and `b` and `betaNum` are constants of the
reduction (`β` is a fixed rational parameter, not a function of the instance), so the restriction
numerator is a product of powers of two fixed numbers, cut off by the indicator `i ∈ inst.vars e`. -/

/-- **`β`'s numerator at the scale `b`**: `⌊b · β⌋`, equal to `b · β` when `IsScaledInt b β`. -/
def betaNum (β : ℝ) (b : ℕ) : ℕ := ⌊(b : ℝ) * β⌋₊

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem betaNum_cast (hβ : IsScaledInt b β) (h0 : 0 ≤ β) :
    ((betaNum β b : ℕ) : ℝ) = (b : ℝ) * β := by
  obtain ⟨a, ha⟩ := hβ
  have hnn : (0 : ℝ) ≤ (a : ℝ) := by rw [← ha]; exact mul_nonneg (Nat.cast_nonneg _) h0
  have ha0 : 0 ≤ a := by exact_mod_cast hnn
  have htn : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha0
  simp only [betaNum, ha]
  rw [← htn, Nat.floor_natCast]

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **`β ≤ 1` bounds its numerator by the denominator**, which is what makes the `none` branch's
truncated subtraction the right one. -/
theorem betaNum_le (hβ : IsScaledInt b β) (h0 : 0 ≤ β) (h1 : β ≤ 1) : betaNum β b ≤ b := by
  have hc := betaNum_cast (b := b) hβ h0
  have : ((betaNum β b : ℕ) : ℝ) ≤ (b : ℝ) := by
    rw [hc]
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  exact_mod_cast this

/-- **One coordinate's numerator** at the scale `3b`: `3b − 3·betaNum` for a whole equation,
`betaNum` for a singled-out variable of the equation, and `0` for a variable outside it. -/
def stepNum (inst : ThreeLin ι E) (β : ℝ) (b : ℕ) (e : E) : Option ι → ℕ
  | none => 3 * b - 3 * betaNum β b
  | some i => if i ∈ inst.vars e then betaNum β b else 0

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **One coordinate's numerator is exactly `3b` times its step weight.** -/
theorem stepNum_cast (hβ : IsScaledInt b β) (h0 : 0 ≤ β) (h1 : β ≤ 1) (e : E) (o : Option ι) :
    ((stepNum inst β b e o : ℕ) : ℝ) = ((3 * b : ℕ) : ℝ) * stepWeight inst β e o := by
  have hbn := betaNum_cast (b := b) hβ h0
  have hble := betaNum_le (b := b) hβ h0 h1
  cases o with
  | none =>
      have hsub : ((3 * b - 3 * betaNum β b : ℕ) : ℝ)
          = (3 * b : ℝ) - (3 * betaNum β b : ℝ) := by
        have : 3 * betaNum β b ≤ 3 * b := by omega
        push_cast [Nat.cast_sub this]
        ring
      simp only [stepNum, stepWeight_none]
      rw [hsub]
      push_cast
      rw [hbn]
      ring
  | some i =>
      simp only [stepNum, stepWeight_some]
      split_ifs with h
      · push_cast
        rw [hbn]
        ring
      · push_cast
        ring

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The restriction numerator is the product of its coordinates' numerators.**  One loop over the
`k` coordinates of `U`, multiplying by one of two constants. -/
theorem restrictionNum_prod (hβ : IsScaledInt b β) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (U : Finset E) (p : ∀ e ∈ U, Option ι) :
    restrictionNum inst β b U p = ∏ e ∈ U.attach, stepNum inst β b e.1 (p e.1 e.2) := by
  have hcast : ((∏ e ∈ U.attach, stepNum inst β b e.1 (p e.1 e.2) : ℕ) : ℝ)
      = ((3 * b) ^ U.card : ℝ) * restrictionWeight inst β U p := by
    push_cast
    rw [restrictionWeight]
    rw [show ((3 : ℝ) * (b : ℝ)) ^ U.card = ∏ _e ∈ U.attach, ((3 : ℝ) * (b : ℝ)) by
      rw [Finset.prod_const, Finset.card_attach]]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    have h := stepNum_cast (inst := inst) (b := b) hβ h0 h1 e.1 (p e.1 e.2)
    push_cast at h
    exact h
  have h := (restrictionNum_cast (b := b) (inst := inst) hβ h0 h1 U p).trans hcast.symm
  exact_mod_cast h

/-! ## §2  The game's weights, as one ratio -/

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The denominator**: the good-edge numerator total, which is `flatDen · goodMass`. -/
theorem sum_flatNum_validGoodEdges (hβ : IsScaledInt b β) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    ((∑ y ∈ validGoodEdges inst ell k, flatNum inst β b ell k y.1 : ℕ) : ℝ)
      = (flatDen inst b ell k : ℝ) * goodMass inst β ell k := by
  push_cast
  rw [← sum_edgeWeight_validGoodEdges inst β ell k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ =>
    flatNum_cast hβ h0 h1 (goodEdges_subset (inst := inst) (ell := ell) (k := k) y.2)

open Classical in
/-- **Every folded weight is one integer over one integer**: `flatNum x / ∑ flatNum` over the
valid good edges.  The denominator does not depend on the edge, so a single `divmodCmd` divisor
serves the whole pass. -/
theorem foldedGame_weight_ratio (hβ : IsScaledInt b β) (hb : 0 < b) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {hthin : inst.PairwiseThin} (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k)
    (hlk : ell + 2 < k) (x : GoodEdge inst ell k) :
    (foldedGame hthin β h0 h1 hne hell hlk).weight x
      = ((flatNum inst β b ell k x.1 : ℕ) : ℝ)
        / ((∑ y ∈ validGoodEdges inst ell k, flatNum inst β b ell k y.1 : ℕ) : ℝ) := by
  have hD : (0 : ℝ) < (flatDen inst b ell k : ℝ) := by
    exact_mod_cast flatDen_pos (inst := inst) (ell := ell) hne hb
  rw [foldedGame_weight, sum_flatNum_validGoodEdges hβ h0 h1,
    flatNum_cast hβ h0 h1 (goodEdges_subset (inst := inst) (ell := ell) (k := k) x.2),
    mul_div_mul_left _ _ (ne_of_gt hD)]

open Classical in
/-- **Any sum of folded weights is a ratio over the same denominator.**  `margOf` rounds
`rightMass`, which is a sum over a fibre; this is why one denominator serves both levels of the
rounding. -/
theorem sum_foldedGame_weight_ratio (hβ : IsScaledInt b β) (hb : 0 < b) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {hthin : inst.PairwiseThin} (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k)
    (hlk : ell + 2 < k) (s : Finset (GoodEdge inst ell k)) :
    ∑ x ∈ s, (foldedGame hthin β h0 h1 hne hell hlk).weight x
      = ((∑ x ∈ s, flatNum inst β b ell k x.1 : ℕ) : ℝ)
        / ((∑ y ∈ validGoodEdges inst ell k, flatNum inst β b ell k y.1 : ℕ) : ℝ) := by
  rw [Finset.sum_congr rfl fun x (_ : x ∈ s) =>
    foldedGame_weight_ratio (b := b) hβ hb h0 h1 (hthin := hthin) hne hell hlk x,
    ← Finset.sum_div]
  push_cast
  rfl

end DenominatorSize

end UniqueGames.DKKMS

end
