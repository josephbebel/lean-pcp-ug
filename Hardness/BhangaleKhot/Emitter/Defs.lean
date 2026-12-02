import Hardness.BhangaleKhot.Emitter.Local
import Hardness.BhangaleKhot.SplitMult.Defs
import UniqueGames.DKKMS.Statements

/-!
# The folded-game emitter: the presentation `foldedMult`

`foldedMult Pa I` presents the folded game `ThreeLin.foldedGame` of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS) of a regular `3`-Lin instance `I` as a
`MultWeightedGame` whose `A`-alphabet is `2^ℓ` coordinate vectors (`ℓ = e + 1`) and whose
`B`-alphabet is `2^{ℓ-1}` coordinate vectors, in the shape `XorPairShape` expected by the
Bhangale–Khot split.

## Layout

All indices are natural numbers; the instance is read through `bitV` (the incidence table) and
`rhsV` (the right-hand sides), exactly the two tables `bundledThreeLinEncoding` writes.

* A **tuple index** `t < m^k` names the equations `eqOf t j = t / m^j % m`, `j < k`; it is
  *valid* (`validT`) when the equations increase, their `3k` variables are distinct and the tuple
  satisfies `LegitB`.  Valid tuple indices are exactly the sorted legitimate tuples.
* A **slot** `s < 3k` of a tuple is the `(s % 3)`-th variable (in increasing order) of its
  `(s / 3)`-th equation (`slotVar`).  Local vectors `F₂^{3k}` live on the slots.
* Subspaces of `F₂^{3k}` are named by **codes**: `grOf (3k) d c` is the `c`-th `d`-dimensional
  subspace in a fixed enumeration `Fintype.equivFin`.  The enumeration is a choice, but a choice of
  a *finite* object independent of the instance: every quantity below that depends on it is a
  function of constant-size data, hence a finite table, hence polynomial-time
  (`Complexity.ite_mem_finset_mem_FP`).
* A **restriction code** `r < 4^k` has digits `rdig r j ∈ {0,1,2,3}`: keep the `j`-th equation
  (`0`) or single out its variable `rdig r j - 1`.
* **A-slot** `a = t * NA + c`, **B-slot** `b = (t * 4^k + r) * NB + c'`, **edge slot**
  `q = b * NA + c`.

The left endpoint of an edge is its A-slot's **class number**: the number of class-first A-slots
below the first A-slot of its class, the class relation being tested locally (`foldLoc`) on the
equality pattern of the two tuples' variables.  Right endpoints are numbered the same way with the
B-vertex equality `beqLoc`.  The constraint at an edge is read off the *anchors* (first members)
of its two classes by the local affine map (`accM`, `accρ`).
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS

open scoped BigOperators
open Boolean Grassmann

/-! ## Parameters -/

/-- The emitter's constant parameters: tuple length `k`, `ℓ = e + 1`, and `β = bn / bd`. -/
structure Params where
  /-- tuple length -/
  k : ℕ
  /-- `ℓ - 1` -/
  e : ℕ
  /-- numerator of `β` -/
  bn : ℕ
  /-- denominator of `β` -/
  bd : ℕ

/-! ## Searching and counting on `ℕ` -/

/-- The least `i < n` with `p i`, or `n`. -/
def ffind (n : ℕ) (p : ℕ → Bool) : ℕ := ((List.range n).filter p).headD n

/-- The number of `i < n` with `p i`. -/
def countBelow (n : ℕ) (p : ℕ → Bool) : ℕ := ((List.range n).filter p).length

/-! ## The local model -/

/-- The number of `d'`-dimensional subspaces of `F₂^d`. -/
def NG (d d' : ℕ) : ℕ := Fintype.card (GrVertex d' (Fin d → F2))

/-- The `c`-th `d'`-dimensional subspace of `F₂^d` (`⊥` out of range). -/
def grOf (d d' c : ℕ) : Submodule F2 (Fin d → F2) :=
  if h : c < NG d d' then ((Fintype.equivFin (GrVertex d' (Fin d → F2))).symm ⟨c, h⟩).1 else ⊥

/-- `d'` vectors spanning `W` — a basis when `dim W = d'`, zero otherwise. -/
def bvecs {d : ℕ} (W : Submodule F2 (Fin d → F2)) (d' : ℕ) : Fin d' → (Fin d → F2) :=
  if h : Module.finrank F2 W = d' then fun i => (Module.finBasisOfFinrankEq F2 W h i : Fin d → F2)
  else 0

/-- The indicator of the three slots of the `j`-th equation. -/
def blkVec (k j : ℕ) : Fin (3 * k) → F2 := fun s => if (s : ℕ) / 3 = j then 1 else 0

/-- The local equation space `H = span {x_e}`. -/
def Hloc (k : ℕ) : Submodule F2 (Fin (3 * k) → F2) :=
  Submodule.span F2 (Set.range fun j : Fin k => blkVec k j)

/-- Digit `j` of a restriction code. -/
def rdig (r j : ℕ) : ℕ := r / 4 ^ j % 4

/-- Is slot `s` kept by the restriction `r`? -/
abbrev Vmask (r : ℕ) (s : ℕ) : Prop := rdig r (s / 3) = 0 ∨ rdig r (s / 3) = s % 3 + 1

/-- `X_V` in local coordinates. -/
def XV (k r : ℕ) : Submodule F2 (Fin (3 * k) → F2) where
  carrier := {x | ∀ s : Fin (3 * k), ¬ Vmask r s → x s = 0}
  add_mem' {x y} hx hy s hs := by simp [hx s hs, hy s hs]
  zero_mem' _ _ := rfl
  smul_mem' c x hx s hs := by simp [hx s hs]

/-- The number of kept variables. -/
def vcard (k r : ℕ) : ℕ := ∑ j ∈ Finset.range k, if rdig r j = 0 then 3 else 1

/-- Index of slot `t` of block `u` in a joint list of `B` blocks. -/
def bidx {k B : ℕ} (u : ℕ) (hu : u < B) (t : Fin (3 * k)) : Fin (3 * k * B) :=
  ⟨u * (3 * k) + t, by
    have := t.2
    have : u * (3 * k) + 3 * k ≤ 3 * k * B := by nlinarith
    omega⟩

/-- The local map of block `u` of a joint equality pattern. -/
def blkMap {k B : ℕ} (P : Fin (3 * k * B) → Fin (3 * k * B) → Bool) (u : ℕ) (hu : u < B) :
    (Fin (3 * k) → F2) →ₗ[F2] (Fin (3 * k * B) → F2) :=
  patMap fun s t => P s (bidx u hu t)

section Local

variable (Pa : Params)

/-- Number of `A`-codes: `ℓ`-dimensional subspaces of `F₂^{3k}`. -/
def NA : ℕ := NG (3 * Pa.k) (Pa.e + 1)
/-- Number of `B`-codes: `(ℓ-1)`-dimensional subspaces of `F₂^{3k}`. -/
def NB : ℕ := NG (3 * Pa.k) Pa.e
/-- Number of restriction codes. -/
def NR : ℕ := 4 ^ Pa.k

/-- An `A`-code is good: `L ∩ H = 0`. -/
def goodA (c : ℕ) : Prop := c < NA Pa ∧ grOf (3 * Pa.k) (Pa.e + 1) c ⊓ Hloc Pa.k = ⊥

/-- A `B`-code is good for the restriction `r`: `L' ⊆ X_V`. -/
def goodB (r c' : ℕ) : Prop := c' < NB Pa ∧ grOf (3 * Pa.k) Pa.e c' ≤ XV Pa.k r

/-- An edge's two codes are nested: `L' ⊆ L`. -/
def goodE (c' c : ℕ) : Prop := grOf (3 * Pa.k) Pa.e c' ≤ grOf (3 * Pa.k) (Pa.e + 1) c

/-- **The folding relation, locally**: `L₀ + H₀ + H₁ = L₁ + H₀ + H₁` on the joint pattern of two
tuples (block `0` carries code `c₀`, block `1` carries `c₁`). -/
def foldLoc (P : Fin (3 * Pa.k * 2) → Fin (3 * Pa.k * 2) → Bool) (c₀ c₁ : ℕ) : Prop :=
  (grOf (3 * Pa.k) (Pa.e + 1) c₀).map (blkMap P 0 (by norm_num)) ⊔
      (Hloc Pa.k).map (blkMap P 0 (by norm_num)) ⊔ (Hloc Pa.k).map (blkMap P 1 (by norm_num))
    = (grOf (3 * Pa.k) (Pa.e + 1) c₁).map (blkMap P 1 (by norm_num)) ⊔
      (Hloc Pa.k).map (blkMap P 0 (by norm_num)) ⊔ (Hloc Pa.k).map (blkMap P 1 (by norm_num))

/-- **Equality of `B`-vertices, locally**: the kept variables agree and the two `L'` agree. -/
def beqLoc (P : Fin (3 * Pa.k * 2) → Fin (3 * Pa.k * 2) → Bool) (r₀ c₀ r₁ c₁ : ℕ) : Prop :=
  (∀ s : Fin (3 * Pa.k), Vmask r₀ s →
      ∃ t : Fin (3 * Pa.k), Vmask r₁ t ∧ P (bidx 0 (by norm_num) s) (bidx 1 (by norm_num) t)) ∧
    (∀ t : Fin (3 * Pa.k), Vmask r₁ t →
      ∃ s : Fin (3 * Pa.k), Vmask r₀ s ∧ P (bidx 0 (by norm_num) s) (bidx 1 (by norm_num) t)) ∧
    (grOf (3 * Pa.k) Pa.e c₀).map (blkMap P 0 (by norm_num))
      = (grOf (3 * Pa.k) Pa.e c₁).map (blkMap P 1 (by norm_num))

/-- The local decomposition problem at an edge: `w` writes the `s`-th basis vector of the
B-anchor's code (block `2`) as a combination of the A-anchor's code basis (block `0`) plus vectors
of the two equation spaces (blocks `0` and `1`), all read through the joint pattern `P`. -/
def AccDecomp (P : Fin (3 * Pa.k * 3) → Fin (3 * Pa.k * 3) → Bool) (cA cB : ℕ) (s : Fin Pa.e)
    (w : (Fin (Pa.e + 1) → F2) × (Fin Pa.k → F2) × (Fin Pa.k → F2)) : Prop :=
  blkMap P 2 (by norm_num) (bvecs (grOf (3 * Pa.k) Pa.e cB) Pa.e s)
    = ∑ i, w.1 i • blkMap P 0 (by norm_num) (bvecs (grOf (3 * Pa.k) (Pa.e + 1) cA) (Pa.e + 1) i)
      + ∑ j, w.2.1 j • blkMap P 0 (by norm_num) (blkVec Pa.k j)
      + ∑ j, w.2.2 j • blkMap P 1 (by norm_num) (blkVec Pa.k j)

open Boolean
open Classical in
/-- The chosen decomposition (zero when there is none). -/
def accW (P : Fin (3 * Pa.k * 3) → Fin (3 * Pa.k * 3) → Bool) (cA cB : ℕ) (s : Fin Pa.e) :
    (Fin (Pa.e + 1) → F2) × (Fin Pa.k → F2) × (Fin Pa.k → F2) :=
  if h : ∃ w, AccDecomp Pa P cA cB s w then h.choose else 0

/-- The linear part of the raw local constraint. -/
def accMraw (P : Fin (3 * Pa.k * 3) → Fin (3 * Pa.k * 3) → Bool) (cA cB : ℕ) :
    (Fin (Pa.e + 1) → F2) →ₗ[F2] (Fin Pa.e → F2) where
  toFun v s := ∑ i, (accW Pa P cA cB s).1 i * v i
  map_add' v w := by
    funext s
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The constant part of the raw local constraint: the right-hand sides read on the two equation
space components. -/
def accρraw (P : Fin (3 * Pa.k * 3) → Fin (3 * Pa.k * 3) → Bool) (cA cB : ℕ)
    (ρA ρQ : Fin Pa.k → F2) : Fin Pa.e → F2 :=
  fun s => ∑ j, (accW Pa P cA cB s).2.1 j * ρA j + ∑ j, (accW Pa P cA cB s).2.2 j * ρQ j

/-- The default constraint: drop coordinate `0`. -/
def accMdef : (Fin (Pa.e + 1) → F2) →ₗ[F2] (Fin Pa.e → F2) where
  toFun v s := v s.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem accMdef_surjective : Function.Surjective (accMdef Pa) := by
  intro w
  exact ⟨Fin.cons 0 w, by funext s; simp [accMdef]⟩

open Boolean
open Classical in
/-- **The local constraint**, linear part: the raw map when it is onto (always, on a valid edge
slot, by `accMraw_surjective`), the default otherwise, so that every emitted constraint is
`2`-to-`1` with xor fibres. -/
def accM (P : Fin (3 * Pa.k * 3) → Fin (3 * Pa.k * 3) → Bool) (cA cB : ℕ) :
    (Fin (Pa.e + 1) → F2) →ₗ[F2] (Fin Pa.e → F2) :=
  if Function.Surjective (accMraw Pa P cA cB) then accMraw Pa P cA cB else accMdef Pa

open Boolean
open Classical in
/-- **The local constraint**, constant part. -/
def accρ (P : Fin (3 * Pa.k * 3) → Fin (3 * Pa.k * 3) → Bool) (cA cB : ℕ)
    (ρA ρQ : Fin Pa.k → F2) : Fin Pa.e → F2 :=
  if Function.Surjective (accMraw Pa P cA cB) then accρraw Pa P cA cB ρA ρQ else 0

theorem accM_surjective (P : Fin (3 * Pa.k * 3) → Fin (3 * Pa.k * 3) → Bool) (cA cB : ℕ) :
    Function.Surjective (accM Pa P cA cB) := by
  unfold accM
  split_ifs with h
  · exact h
  · exact accMdef_surjective Pa

/-- The product `∏_{k ≤ d ≤ 3k} NG d (ℓ-1)` of the numbers of `(ℓ-1)`-dimensional subspaces of
`F₂^d`, over all possible sizes `d = |V|` of a kept variable set. -/
def gprod : ℕ := ∏ d ∈ Finset.Icc Pa.k (3 * Pa.k), NG d Pa.e

/-- **The local multiplicity** of an edge with restriction code `r`:
`(Π_j num_j) · gprod / |Gr(X_V, ℓ-1)|`, with `num_j = 3(bd - bn)` (keep) or `bn` (single out). -/
def multLoc (r : ℕ) : ℕ :=
  (∏ j ∈ Finset.range Pa.k, if rdig r j = 0 then 3 * (Pa.bd - Pa.bn) else Pa.bn) *
    (gprod Pa / NG (vcard Pa.k r) Pa.e)

end Local

/-! ## Reading the instance -/

section Instance

variable (I : BundledThreeLin)

/-- The incidence table: does variable `i` occur in equation `e`? -/
def bitV (e i : ℕ) : Bool :=
  if h : e < I.m ∧ i < I.n then decide ((⟨i, h.2⟩ : Fin I.n) ∈ I.inst.vars ⟨e, h.1⟩) else false

/-- The right-hand side of equation `e` (`0` out of range). -/
def rhsV (e : ℕ) : F2 := if h : e < I.m then I.inst.rhs ⟨e, h⟩ else 0

/-- The first variable of `e`. -/
def var0 (e : ℕ) : ℕ := ffind I.n (bitV I e)
/-- The second variable of `e`. -/
def var1 (e : ℕ) : ℕ := ffind I.n (fun i => bitV I e i && decide (var0 I e < i))
/-- The third variable of `e`. -/
def var2 (e : ℕ) : ℕ := ffind I.n (fun i => bitV I e i && decide (var1 I e < i))

/-- The `s`-th variable of `e`, `s < 3`. -/
def varOf (e s : ℕ) : ℕ := if s = 0 then var0 I e else if s = 1 then var1 I e else var2 I e

/-- The `j`-th equation of the tuple index `t`. -/
def eqOf (t j : ℕ) : ℕ := t / I.m ^ j % I.m

/-- The variable at slot `s` of the tuple index `t`. -/
def slotVar (t s : ℕ) : ℕ := varOf I (eqOf I t (s / 3)) (s % 3)

/-- The variable at joint position `x` of a list of tuple indices. -/
def jointVar (k : ℕ) (ts : List ℕ) (x : ℕ) : ℕ := slotVar I (ts.getD (x / (3 * k)) 0) (x % (3 * k))

/-- The equality pattern of the variables of `B` tuple indices. -/
def pat (k : ℕ) (ts : List ℕ) (B : ℕ) : Fin (3 * k * B) → Fin (3 * k * B) → Bool :=
  fun x y => decide (jointVar I k ts x = jointVar I k ts y)

/-- The equations increase. -/
def incr (k t : ℕ) : Bool := (List.range (k - 1)).all fun j => decide (eqOf I t j < eqOf I t (j + 1))

/-- The `3k` variables are distinct. -/
def distinctV (k t : ℕ) : Bool :=
  (List.range (3 * k)).all fun s => (List.range (3 * k)).all fun s' =>
    decide (s = s') || decide (slotVar I t s ≠ slotVar I t s')

/-- `LegitB`: no equation of the instance contains two variables of different equations of the
tuple. -/
def legitBV (k t : ℕ) : Bool :=
  (List.range (3 * k)).all fun s => (List.range (3 * k)).all fun s' =>
    decide (s / 3 = s' / 3) || (List.range I.m).all fun f =>
      !(bitV I f (slotVar I t s) && bitV I f (slotVar I t s'))

/-- A valid tuple index: a sorted legitimate tuple. -/
def validT (k t : ℕ) : Bool :=
  decide (t < I.m ^ k) && incr I k t && distinctV I k t && legitBV I k t

/-- The right-hand sides of a tuple's equations. -/
def rhsVec (k t : ℕ) : Fin k → F2 := fun j => rhsV I (eqOf I t j)

end Instance

/-! ## Slots, classes and the game -/

section Game

variable (Pa : Params) (I : BundledThreeLin)

/-- Number of tuple indices. -/
def NT : ℕ := I.m ^ Pa.k
/-- Number of A-slots. -/
def nAS : ℕ := NT Pa I * NA Pa
/-- Number of B-slots. -/
def nBS : ℕ := NT Pa I * NR Pa * NB Pa
/-- Number of edge slots. -/
def nE : ℕ := nBS Pa I * NA Pa

/-- The tuple of an A-slot. -/
def aT (a : ℕ) : ℕ := a / NA Pa
/-- The code of an A-slot. -/
def aC (a : ℕ) : ℕ := a % NA Pa
/-- The tuple of a B-slot. -/
def bT (b : ℕ) : ℕ := b / (NR Pa * NB Pa)
/-- The restriction of a B-slot. -/
def bR (b : ℕ) : ℕ := b / NB Pa % NR Pa
/-- The code of a B-slot. -/
def bC (b : ℕ) : ℕ := b % NB Pa
/-- The B-slot of an edge slot. -/
def qB (q : ℕ) : ℕ := q / NA Pa
/-- The A-code of an edge slot. -/
def qC (q : ℕ) : ℕ := q % NA Pa
/-- The A-slot of an edge slot. -/
def qA (q : ℕ) : ℕ := bT Pa (qB Pa q) * NA Pa + qC Pa q

open Classical in
/-- A valid A-slot: a valid tuple with a good code. -/
def validA (a : ℕ) : Bool := validT I Pa.k (aT Pa a) && decide (goodA Pa (aC Pa a))

open Classical in
/-- The folding relation between two A-slots, tested locally. -/
def foldA (a' a : ℕ) : Bool :=
  decide (foldLoc Pa (pat I Pa.k [aT Pa a', aT Pa a] 2) (aC Pa a') (aC Pa a))

/-- The first valid A-slot related to `a`. -/
def repA (a : ℕ) : ℕ := ffind (nAS Pa I) fun a' => validA Pa I a' && foldA Pa I a' a

/-- `a` is the first member of its class. -/
def isFirstA (a : ℕ) : Bool := validA Pa I a && decide (repA Pa I a = a)

/-- The class number of an A-slot. -/
def clsA (a : ℕ) : ℕ := countBelow (repA Pa I a) (isFirstA Pa I)

/-- The number of A-classes. -/
def numA : ℕ := countBelow (nAS Pa I) (isFirstA Pa I)

open Classical in
/-- A valid B-slot. -/
def validB (b : ℕ) : Bool := validT I Pa.k (bT Pa b) && decide (goodB Pa (bR Pa b) (bC Pa b))

open Classical in
/-- Equality of the B-vertices of two B-slots, tested locally. -/
def beqB (b' b : ℕ) : Bool :=
  decide (beqLoc Pa (pat I Pa.k [bT Pa b', bT Pa b] 2) (bR Pa b') (bC Pa b') (bR Pa b) (bC Pa b))

/-- The first valid B-slot with the same B-vertex. -/
def repB (b : ℕ) : ℕ := ffind (nBS Pa I) fun b' => validB Pa I b' && beqB Pa I b' b

/-- `b` is the first B-slot of its B-vertex. -/
def isFirstB (b : ℕ) : Bool := validB Pa I b && decide (repB Pa I b = b)

/-- The B-class number of a B-slot. -/
def clsB (b : ℕ) : ℕ := countBelow (repB Pa I b) (isFirstB Pa I)

/-- The number of B-classes. -/
def numB : ℕ := countBelow (nBS Pa I) (isFirstB Pa I)

open Boolean
open Classical in
/-- A valid edge slot: valid B-slot, good A-code, nested codes. -/
def validE (q : ℕ) : Bool :=
  validB Pa I (qB Pa q) && decide (goodA Pa (qC Pa q)) &&
    decide (goodE Pa (bC Pa (qB Pa q)) (qC Pa q))

/-- The multiplicity of an edge slot. -/
def multE (q : ℕ) : ℕ := if validE Pa I q then multLoc Pa (bR Pa (qB Pa q)) else 0

/-- The A-anchor of an edge slot. -/
def ancA (q : ℕ) : ℕ := repA Pa I (qA Pa q)
/-- The B-anchor of an edge slot. -/
def ancB (q : ℕ) : ℕ := repB Pa I (qB Pa q)

/-- The joint pattern of the A-anchor's, the edge's and the B-anchor's tuples. -/
def accPat (q : ℕ) : Fin (3 * Pa.k * 3) → Fin (3 * Pa.k * 3) → Bool :=
  pat I Pa.k [aT Pa (ancA Pa I q), bT Pa (qB Pa q), bT Pa (ancB Pa I q)] 3

/-- The emitted constraint at an edge slot, as an affine map of coordinate vectors. -/
def accFn (q : ℕ) (v : Fin (Pa.e + 1) → F2) : Fin Pa.e → F2 :=
  accM Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q)) v +
    accρ Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q))
      (rhsVec I Pa.k (aT Pa (ancA Pa I q))) (rhsVec I Pa.k (bT Pa (qB Pa q)))

/-- The number of A-vertices of the presentation. -/
def nAv : ℕ := max (numA Pa I) 1
/-- The number of B-vertices of the presentation. -/
def nBv : ℕ := max (numB Pa I) 1

theorem nAv_pos : 0 < nAv Pa I := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
theorem nBv_pos : 0 < nBv Pa I := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

/-- **The presentation**, given that the total multiplicity is positive: A-vertices are the
A-class numbers, B-vertices the B-class numbers, edges the edge slots with multiplicity `multE`,
and the constraint at `q` accepts `(σ, j)` when `accFn q σ = j` in coordinates. -/
def foldedCore (h : 0 < ∑ q : Fin (nE Pa I), multE Pa I q) : MultWeightedGame where
  nA := nAv Pa I
  nB := nBv Pa I
  sA := 2 ^ (Pa.e + 1)
  sB := 2 ^ Pa.e
  nE := nE Pa I
  leftIdx q := (if validE Pa I q then clsA Pa I (qA Pa q) else 0) % nAv Pa I
  rightIdx q := (if validE Pa I q then clsB Pa I (qB Pa q) else 0) % nBv Pa I
  mult q := multE Pa I q
  acc q σ j := decide (accFn Pa I q (lv σ) = lv j)
  leftIdx_lt _ := Nat.mod_lt _ (nAv_pos Pa I)
  rightIdx_lt _ := Nat.mod_lt _ (nBv_pos Pa I)
  total_pos := h

/-- The fallback game used when the total multiplicity vanishes: one edge with the default
constraint `accMdef`. By `total_pos`, it is not used when `Good Pa` holds and the instance has a
legitimate `k`-tuple. -/
def fallbackCore : MultWeightedGame where
  nA := 1
  nB := 1
  sA := 2 ^ (Pa.e + 1)
  sB := 2 ^ Pa.e
  nE := 1
  leftIdx _ := 0
  rightIdx _ := 0
  mult _ := 1
  acc _ σ j := decide (accMdef Pa (lv σ) = lv j)
  leftIdx_lt _ := Nat.zero_lt_one
  rightIdx_lt _ := Nat.zero_lt_one
  total_pos := by simp

open Classical in
/-- **The folded-game emitter's output**: `foldedCore` when the total multiplicity is positive,
`fallbackCore` otherwise. -/
def foldedMult : MultWeightedGame :=
  if h : 0 < ∑ q : Fin (nE Pa I), multE Pa I q then foldedCore Pa I h else fallbackCore Pa

end Game

end Hardness.BhangaleKhot.Poly.FE
