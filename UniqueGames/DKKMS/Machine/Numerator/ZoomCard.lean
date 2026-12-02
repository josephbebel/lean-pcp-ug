import UniqueGames.DKKMS.Machine.Numerator.WeightRatio

/-!
# Closed forms for the two zoom-window sizes

This file belongs to the polynomial-time implementation of the reduction of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS, *Towards a proof of the 2-to-1 Games Conjecture?*) as a
RAM program ("the machine"). The edge weight `flatNum` factors as `restrictionNum · windowQuot`
(`flatNum_eq_mul`), and `windowQuot` is `windowDen` divided by the product of the two zoom-window
cardinalities. This file computes both cardinalities in closed form: each is a Gaussian binomial
over `F₂`, and the second is a single power of two minus one:

```
|zoomB inst ℓ U p|  = grCard |restrVars inst U p| (ℓ − 1)
|zoomA inst ℓ U L'| = grCard (3k − (ℓ − 1)) 1  =  2 ^ (3k − ℓ + 1) − 1
```

The proofs use `card_zoom_bot` and `card_zoom_eq_grCard`, the fact that `zoomA`'s ambient space
`varSpace U` has dimension `3k` for a legitimate `k`-tuple (`finrank_varSpace`), and `grCard_one`.

Consequently the program computing the edge weights needs only two counts, `|restrVars|` and `k`,
and no enumeration of subspaces. `zoomA`'s formula needs `L' ≤ X_U`, which on the edge support
follows from `L' ∈ zoomB` and the validity of the restriction; an invalid restriction has
`stepNum = 0` at the offending coordinate, so its numerator is `0` whatever the windows are.

## Main results

* `card_zoomB_eq`, `card_zoomA_eq_of_mem`: the two window sizes;
* `grIter`, `grIter_eq`: the Gaussian binomial as an iteration of powers, multiplications and
  exact divisions;
* `card_restrVars_eq`: `|restrVars| = 2 · #{e ∈ U : p e = none} + |U|` on a legitimate tuple;
* `windowCardProd_machine`: the product of the two window sizes in terms of these counts.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace DenominatorSize
open Grassmann

open Boolean Grassmann Boolean Grassmann UniqueGames.DKKMS.ThreeLin Boolean Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-! ## §1  The first window -/

omit [Fintype E] [Fintype (Space ι)] in
/-- `zoomB` has `grCard |restrVars inst U p| (ℓ − 1)` elements. Its base is `⊥`, so
`card_zoom_bot` applies with no hypothesis, and `finrank_coordSpace` turns the dimension into a
cardinality. -/
theorem card_zoomB_eq (inst : ThreeLin ι E) (ell : ℕ) (U : Finset E) (p : ∀ e ∈ U, Option ι) :
    (zoomB inst ell U p).card = grCard (restrVars inst U p).card (ell - 1) := by
  simp only [zoomB]
  rw [card_zoom_bot, finrank_coordSpace]

/-! ## §2  The second window -/

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- On a legitimate tuple `U` of size `k` and for `L' ≤ X_U` of dimension `ℓ − 1` (with `1 ≤ ℓ`),
`zoomA` has `2^(3k − (ℓ − 1)) − 1` elements. `X_U` has dimension `3k`, one dimension is left to
choose above `L'`, and over `F₂` a space of dimension `m` has `2^m − 1` lines. -/
theorem card_zoomA_eq_of_le {U : Finset E} (hU : inst.Legit U) (hk : U.card = k)
    (hell : 1 ≤ ell) {Lp : GrVertex (ell - 1) (Space ι)}
    (hLp : (Lp : Submodule F2 (Space ι)) ≤ inst.varSpace U) :
    (zoomA inst ell U Lp).card = 2 ^ (3 * k - (ell - 1)) - 1 := by
  have hrank : Module.finrank F2 (inst.varSpace U) = 3 * k := by
    rw [finrank_varSpace hU, hk]
  have hone : ell - (ell - 1) = 1 := by omega
  simp only [zoomA]
  rw [card_zoom_eq_grCard hLp Lp.2 (by omega), hrank, hone, grCard_one]

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- A point `L'` of the first window lies in `X_U` when the restriction is valid: `L' ∈ zoomB` puts
`L'` inside `X_V`, and a valid restriction keeps only variables of `U`'s own equations, so
`X_V ≤ X_U`. -/
theorem le_varSpace_of_mem_zoomB {U : Finset E} {p : ∀ e ∈ U, Option ι}
    (hvalid : inst.ValidRestriction U (toRestriction U p))
    {Lp : GrVertex (ell - 1) (Space ι)} (hmem : Lp ∈ zoomB inst ell U p) :
    (Lp : Submodule F2 (Space ι)) ≤ inst.varSpace U :=
  le_trans (mem_zoom.1 hmem).2 (coordSpace_restrictVars_le hvalid)

omit [Fintype E] [Fintype (Space ι)] in
/-- At a point `L'` of the first window, with a valid restriction on a legitimate tuple of size
`k`, `zoomA` has `2^(3k − (ℓ − 1)) − 1` elements. -/
theorem card_zoomA_eq_of_mem {U : Finset E} {p : ∀ e ∈ U, Option ι}
    (hU : inst.Legit U) (hk : U.card = k) (hell : 1 ≤ ell)
    (hvalid : inst.ValidRestriction U (toRestriction U p))
    {Lp : GrVertex (ell - 1) (Space ι)} (hmem : Lp ∈ zoomB inst ell U p) :
    (zoomA inst ell U Lp).card = 2 ^ (3 * k - (ell - 1)) - 1 :=
  card_zoomA_eq_of_le hU hk hell (le_varSpace_of_mem_zoomB hvalid hmem)

/-! ## §3  The product `windowQuot` divides -/

open Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- At an edge of the support with a valid restriction and `1 ≤ ℓ`, the product of the two window
sizes is `grCard |restrVars| (ℓ − 1) · (2^(3k − (ℓ − 1)) − 1)`. This is the number by which
`windowQuot` divides `windowDen`. -/
theorem windowCardProd_eq {x : EdgeIndex ι E ell} (hx : x ∈ edgeSupport inst ell k)
    (hell : 1 ≤ ell)
    (hvalid : inst.ValidRestriction x.1.1 (toRestriction x.1.1 x.1.2)) :
    (zoomB inst ell x.1.1 x.1.2).card * (zoomA inst ell x.1.1 x.2.1).card
      = grCard (restrVars inst x.1.1 x.1.2).card (ell - 1) * (2 ^ (3 * k - (ell - 1)) - 1) := by
  have hmem := mem_legitTuples_of_mem_edgeSupport hx
  have hB : x.2.1 ∈ zoomB inst ell x.1.1 x.1.2 := (Finset.mem_filter.1 hx).2.1
  rw [card_zoomB_eq,
    card_zoomA_eq_of_mem (legit_of_mem_legitTuples hmem) (card_of_mem_legitTuples hmem)
      hell hvalid hB]

/-! ## §4  The Gaussian binomial as an iteration

`grCard` is `Nat.card` of a Grassmannian, which a program cannot evaluate directly. The incidence
recursion `grCard_mul_pow_sub_one` gives an iteration of `ℓ` steps, each a power, a multiplication
and an exact division, starting from `grCard m 0 = 1`. Both indices move together, so the
iteration is indexed by the codimension `m = n − ℓ`, which stays fixed.
-/

/-- The Gaussian binomial `[m + j choose j]₂`, computed by iterating
`x ↦ (2^(m+j+1) − 1) · x / (2^(j+1) − 1)` from `1` (see `grIter_eq`). -/
def grIter (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => (2 ^ (m + j + 1) - 1) * grIter m j / (2 ^ (j + 1) - 1)

@[simp] theorem grIter_zero (m : ℕ) : grIter m 0 = 1 := rfl

theorem grIter_succ (m j : ℕ) :
    grIter m (j + 1) = (2 ^ (m + j + 1) - 1) * grIter m j / (2 ^ (j + 1) - 1) := rfl

/-- One step of the recursion with the division performed:
`grCard (n+1) (j+1) = (2^(n+1) − 1) · grCard n j / (2^(j+1) − 1)`. The divisor `2^(j+1) − 1` is
positive, so the incidence identity can be divided through. -/
theorem grCard_succ_succ (n j : ℕ) :
    grCard (n + 1) (j + 1) = (2 ^ (n + 1) - 1) * grCard n j / (2 ^ (j + 1) - 1) := by
  have h := grCard_mul_pow_sub_one (n + 1) (j + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  have hpos : 0 < 2 ^ (j + 1) - 1 := by
    have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [pow_one] at h2
    omega
  rw [← h]
  exact (Nat.mul_div_cancel _ hpos).symm

/-- The iteration computes the Gaussian binomial: `grIter m j = grCard (m + j) j`. -/
theorem grIter_eq (m j : ℕ) : grIter m j = grCard (m + j) j := by
  induction j with
  | zero => simp only [grIter_zero, Nat.add_zero, grCard_zero]
  | succ j ih =>
      have hmj : m + (j + 1) = m + j + 1 := by omega
      rw [grIter_succ, ih, hmj, grCard_succ_succ]

/-- Every Gaussian binomial `grCard n ℓ` with `ℓ ≤ n` equals `grIter (n − ℓ) ℓ`. -/
theorem grCard_eq_grIter {n ell : ℕ} (h : ell ≤ n) : grCard n ell = grIter (n - ell) ell := by
  rw [grIter_eq]
  congr 1
  omega

/-! ## §5  The first window's dimension is a count over the tuple

`zoomB`'s Gaussian binomial is indexed by `|restrVars|`, which can also be computed without set
operations. On a legitimate tuple the sets `vars e` are pairwise disjoint, so the retained sets are
disjoint and the size of the union is the sum of the parts: three variables at an unrestricted
coordinate and one at a restricted one. `card_restrictVars_eq` gives the identity

```
|restrVars inst U p| = 2 · #{e ∈ U : p e = none} + k
```

so the program needs one loop counting the `none`s over the `k` coordinates. -/

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- On a legitimate tuple with a valid restriction,
`|restrVars inst U p| = 2 · #{e ∈ U : p e = none} + |U|`. -/
theorem card_restrVars_eq {U : Finset E} (hU : inst.Legit U) {p : ∀ e ∈ U, Option ι}
    (hvalid : inst.ValidRestriction U (toRestriction U p)) :
    (restrVars inst U p).card
      = 2 * (U.filter (fun e => toRestriction U p e = none)).card + U.card := by
  classical
  have h := card_restrictVars_eq hU hvalid
  simpa only [restrVars, wholeSet] using h

omit [Fintype E] [Fintype (Space ι)] in
/-- On a legitimate tuple of size `k` with a valid restriction, `zoomB` has
`grCard (2 · #{e ∈ U : p e = none} + k) (ℓ − 1)` elements. -/
theorem card_zoomB_eq_count {U : Finset E} (hU : inst.Legit U) (hk : U.card = k)
    {p : ∀ e ∈ U, Option ι}
    (hvalid : inst.ValidRestriction U (toRestriction U p)) :
    (zoomB inst ell U p).card
      = grCard (2 * (U.filter (fun e => toRestriction U p e = none)).card + k) (ell - 1) := by
  rw [card_zoomB_eq, card_restrVars_eq hU hvalid, hk]

/-! ## §6  The window product in terms of the program's counts

Combining §3, §4 and §5: at an edge of the support the number by which `windowQuot` divides is

```
grIter (2·#{e ∈ U : p e = none} + k − (ℓ−1)) (ℓ−1) · (2 ^ (3k − (ℓ−1)) − 1)
```

That is, a count, a Gaussian-binomial iteration, a power and a multiplication, each computed by a
loop of the machine (`UniqueGames.DKKMS.Machine.Loops.RankScan`,
`UniqueGames.DKKMS.Machine.Loops.GrCard`, `UniqueGames.DKKMS.Machine.Loops.ProdScan`). The pass
that fills the window values of each record is checked against this statement. -/

open Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- At an edge of the support, `ℓ − 1 ≤ |restrVars|`: the window point `L'` of dimension `ℓ − 1`
lies in the coordinate space of `restrVars`. This is the hypothesis `grCard_eq_grIter` needs. -/
theorem ell_sub_one_le_card_restrVars {x : EdgeIndex ι E ell} (hx : x ∈ edgeSupport inst ell k) :
    ell - 1 ≤ (restrVars inst x.1.1 x.1.2).card := by
  have hB : x.2.1 ∈ zoomB inst ell x.1.1 x.1.2 := (Finset.mem_filter.1 hx).2.1
  have hle : (x.2.1 : Submodule F2 (Space ι))
      ≤ coordSpace (restrVars inst x.1.1 x.1.2) := (mem_zoom.1 hB).2
  have hmono := Submodule.finrank_mono hle
  rw [x.2.1.2, finrank_coordSpace] at hmono
  exact hmono

omit [Fintype (Space ι)] in
open Classical in
/-- At an edge of the support with a valid restriction and `1 ≤ ℓ`, the product of the two window
sizes is `grIter (2 · #{e ∈ U : p e = none} + k − (ℓ − 1)) (ℓ − 1) · (2^(3k − (ℓ − 1)) − 1)`. -/
theorem windowCardProd_machine {x : EdgeIndex ι E ell} (hx : x ∈ edgeSupport inst ell k)
    (hell : 1 ≤ ell)
    (hvalid : inst.ValidRestriction x.1.1 (toRestriction x.1.1 x.1.2)) :
    (zoomB inst ell x.1.1 x.1.2).card * (zoomA inst ell x.1.1 x.2.1).card
      = grIter (2 * (x.1.1.filter (fun e => toRestriction x.1.1 x.1.2 e = none)).card + k
          - (ell - 1)) (ell - 1)
        * (2 ^ (3 * k - (ell - 1)) - 1) := by
  have hmem := mem_legitTuples_of_mem_edgeSupport hx
  have hU := legit_of_mem_legitTuples hmem
  have hk := card_of_mem_legitTuples hmem
  have hle := ell_sub_one_le_card_restrVars hx
  rw [windowCardProd_eq hx hell hvalid, grCard_eq_grIter hle,
    card_restrVars_eq hU hvalid, hk]

end DenominatorSize

end UniqueGames.DKKMS

end
