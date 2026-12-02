import PCP.BGHSV04.General.Zero.Readback
import PCP.BGHSV04.Verifier.ZeroLadder
import PCP.BGHSV04.Fanout.BlockPadding

/-!
# The general-`m` physical query carrier: two Zero-Propagation lines

`bundledPhysicalAlgebraicQuerySlot F h = F ⊕ ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F))`
(module `PCP.BGHSV04.Bundle.Physical.Verifier`) gives the Zero-Propagation test a *single*
line `F ⊕ Fin h`: both sides of Equation (4) — the previous stage `P^{(b)}_{i,j}` and the current
stage `P^{(b)}_{i,j+1}` — are read at the same physical point.  That is correct only at ambient
dimension one, where Equation (5)'s cyclic shift `S` is the identity.

For `m ≥ 2` the two stages are stored one rotation apart, so the Zero Propagation Test of §8.2 has
the verifier query `Π` along **both** `L` and `S^{-1}(L)`, exactly as the Edge-Consistency Test of
§8.2 does (formalized in `PCP.BGHSV04.Bundle.Physical.Edge`).  This file enlarges the physical
carrier accordingly:

```
bundledPhysicalGeneralQuerySlot F h = F ⊕ ((Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F))
```

so the Zero-Propagation summand is the *logical* index
`zeroPropagationQueryIndex F h = (Fin 2 × F) ⊕ Fin h`, its `Fin 2` selecting the physical line.
The query count grows from `5|F| + h` to `6|F| + h`, and Theorem 3.1's `n^{1/m}` bound from
`(6·2^c)^m·…` to `(7·2^c)^m·…`.

`bundledPhysicalGeneralZeroView_eq_paper` is the main consequence: for the honest bundled oracle
the three query families of `zeroPropagationQueryAccepts` are the restrictions of `P^{(b)}_{i,j}`
and `P^{(b)}_{i,j+1}` to **one common axis-parallel line**, for every component `i` simultaneously.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- **The general-`m` physical query carrier.**  Identical to
`bundledPhysicalAlgebraicQuerySlot` except that the Zero-Propagation summand carries the two-line
flag: `F ⊕ Fin h` becomes `zeroPropagationQueryIndex F h = (Fin 2 × F) ⊕ Fin h`. -/
abbrev bundledPhysicalGeneralQuerySlot (F : Type*) (h : ℕ) :=
  F ⊕ ((Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F))

/-- The number `6|F| + h` of queries of the general-`m` physical carrier
(`bundledPhysicalGeneralQueryCount_eq`). -/
abbrev bundledPhysicalGeneralQueryCount (F : Type*) [Fintype F] (h : ℕ) :=
  Fintype.card (bundledPhysicalGeneralQuerySlot F h)

/-- **The general-`m` bundled physical query count is `6|F| + h`.**

The six `|F|` summands are: the Low-Degree line, the two Edge-Consistency lines `L` and `S^{-1}(L)`,
the two Zero-Propagation lines `L` and `S^{-1}(L)`, and the Identity fiber; the `h` is the
interpolation-node block.  Exactly one line more than the `m = 1` count
`bundledPhysicalAlgebraicQueryCount_eq`, and still independent of the layer count `l`, the number
of stages, and the ambient dimension. -/
theorem bundledPhysicalGeneralQueryCount_eq
    (F : Type*) [Fintype F] (h : ℕ) :
    bundledPhysicalGeneralQueryCount F h = 6 * Fintype.card F + h := by
  simp only [bundledPhysicalGeneralQueryCount, bundledPhysicalGeneralQuerySlot,
    zeroPropagationQueryIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem bundledPhysicalGeneralQueryCount_pos
    (F : Type*) [Fintype F] [Nonempty F] (h : ℕ) :
    0 < bundledPhysicalGeneralQueryCount F h := by
  rw [bundledPhysicalGeneralQueryCount_eq]
  have hF : 0 < Fintype.card F := Fintype.card_pos
  omega

/-- **Theorem 3.1's `n^{1/m}` query bound for the two-line carrier.**

The analogue of `bundledPhysicalAlgebraicQueryCount_pow_lt_of_blockHeight` for the carrier whose
Zero-Propagation summand has two lines: the constant `6` becomes `7`, and the `n^{1/m}` shape is
unchanged. -/
theorem bundledPhysicalGeneralQueryCount_pow_lt_of_blockHeight
    {m c n : ℕ} (hm : 0 < m) (F : Type*) [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + c)) :
    bundledPhysicalGeneralQueryCount F (blockHeight m n) ^ m <
      (7 * 2 ^ c) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
  have hhF : blockHeight m n ≤ Fintype.card F := by
    rw [hF]
    calc blockHeight m n ≤ 2 ^ blockHeight m n := Nat.le_of_lt (Nat.lt_two_pow_self)
      _ ≤ 2 ^ (blockHeight m n + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : bundledPhysicalGeneralQueryCount F (blockHeight m n) ≤ 7 * Fintype.card F := by
    rw [bundledPhysicalGeneralQueryCount_eq]
    omega
  have hpow : bundledPhysicalGeneralQueryCount F (blockHeight m n) ^ m ≤
      (7 * Fintype.card F) ^ m := Nat.pow_le_pow_left hq m
  have hcard : (7 * Fintype.card F) ^ m = (7 * 2 ^ c) ^ m * (2 ^ blockHeight m n) ^ m := by
    rw [hF, ← Nat.mul_pow]
    congr 1
    rw [pow_add]
    ring
  have hblock : (2 ^ blockHeight m n) ^ m < 2 ^ m * (5 * (3 * n + 19)) :=
    pow_blockHeight_pow_lt hm n
  have hpos : 0 < (7 * 2 ^ c) ^ m := Nat.pow_pos (by positivity)
  calc bundledPhysicalGeneralQueryCount F (blockHeight m n) ^ m
      ≤ (7 * Fintype.card F) ^ m := hpow
    _ = (7 * 2 ^ c) ^ m * (2 ^ blockHeight m n) ^ m := hcard
    _ < (7 * 2 ^ c) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by gcongr

/-- **The general-`m` random tape.**

`AlgebraicTestRandom` samples the Zero-Propagation line as an `axisLineBase F (n+1) j` free in the
sampled *stage* coordinate `j`.  At `m ≥ 2` the Zero-Propagation line must instead be
first-axis parallel and every stage must be checked on it (see `bundledPhysicalGeneralPoint`), so
the general-`m` tape carries a first-axis base of its own.  The `AlgebraicTestRandom.zeroLine`
component is retained because the *logical* four-test predicate `algebraicTestFieldAccepts` is
keyed on it; it only selects which single `(i, j, b)` that predicate's own zero clause looks
at, while `bundledPhysicalGeneralZeroPropagationAccepts` covers all of them. -/
abbrev GeneralTestRandom (F Y : Type*) [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    (l n h : ℕ) (pivot : Y → Fin (n + 1)) :=
  AlgebraicTestRandom F Y l n h pivot × axisLineBase F (n + 1) (0 : Fin (n + 1))

/-- The ambient point represented by a general-`m` physical query occurrence.

Two differences from `bundledPhysicalAlgebraicPoint`, both in the Zero-Propagation part:

* the flag selects between the sampled line `L` (side `1`, the previous stage) and its image
  `S^{-1}(L)` (side `0`, the current stage), the interpolation-node reads belonging to the previous
  stage and hence to `L`; and
* **the sampled line is the *first*-axis-parallel line** `axisLinePoint 0 zeroBase`, not
  `AlgebraicTestRandom.zeroLine`'s line free in the *stage* coordinate `j`.

The second point is forced, and is invisible at ambient dimension one: see
`bundledPhysicalZeroLine_firstAxis_interpolation` below.  Equation (7) (§8.2) reads
the stage pair `(j, j+1)` at the common point `S^{j+⌊i/h⌋}(x)`, so the interpolation variable is
`(S^{j}x)_j = x₀` — the *zeroth* coordinate of the sampled point, for every stage `j` at once.  A
line free in coordinate `j` would make that variable constant. -/
def bundledPhysicalGeneralPoint
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (q : bundledPhysicalGeneralQuerySlot F h) : Fin (n + 1) → F :=
  match q with
  | Sum.inl t => canonicalLinePoint direction pivot r.lowLine t
  | Sum.inr (Sum.inl q) => bundledPhysicalAlgebraicEdgePoint r.edgeFiber q
  | Sum.inr (Sum.inr (Sum.inl q)) =>
      match q with
      | Sum.inl ⟨side, t⟩ =>
          bundledPhysicalZeroLinePoint side
            (axisLinePoint (0 : Fin (n + 1)) zeroBase t)
      | Sum.inr k =>
          bundledPhysicalZeroLinePoint (1 : Fin 2)
            (axisLinePoint (0 : Fin (n + 1)) zeroBase (nodes k))
  | Sum.inr (Sum.inr (Sum.inr t)) =>
      lastCoordinateFiberPoint r.identityFiber t

/-- The proof-table position of a general-`m` physical query occurrence. -/
def bundledPhysicalGeneralQueryPosition
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (q : bundledPhysicalGeneralQuerySlot F h) :
    Fin (bundledProofLength F (n + 1)) :=
  bundledProofPosition
    (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase q)

/-- The general-`m` §8.2 Robust Zero Propagation Test on the two-line physical carrier.

Compare `bundledPhysicalAlgebraicZeroPropagationAccepts`: there both stage families are read at
`Sum.inl t`, the single physical point, and only the sampled stage `r.zeroLine.1` is checked.  Here
the previous stage is read on `L` (side `1`) and the current stage on `S^{-1}(L)` (side `0`), and
the check is run for *every* component `i`, *every* stage `c` and *every* bit `b` on the same
physical reads. This is what the paper's Zero Propagation Test prescribes ("For `i = 0,…,l-1`,
`j = 1,…,m`, and `b ∈ {0,1}`"), and it keeps the certified mass of the Zero-Propagation part
`Θ(1)` rather than `Θ(1/(lm))`.

Quantifying over all stages `c` on one line is possible only because the line is first-axis
parallel; see `bundledPhysicalGeneralPoint`. -/
def bundledPhysicalGeneralZeroPropagationAccepts
    {F : Type*} [Field F] [Fintype F]
    {l n h : ℕ}
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (view : zeroPropagationQueryIndex F h → bundledProofAlphabet F l (n + 1)) : Prop :=
  ∀ (i : Fin l) (c : Fin (n + 1)) (b : Fin 2),
    zeroPropagationQueryAccepts constraintDegree nodes
      (fun t : F => view (Sum.inl ((1 : Fin 2), t))
        (constraintSlot i c.castSucc b))
      (fun t : F => view (Sum.inl ((0 : Fin 2), t))
        (constraintSlot i c.succ b))
      (fun k : Fin h => view (Sum.inr k)
        (constraintSlot i c.castSucc b))

/-- The paper's conjugated stage polynomial `Q_{i,j} = P_{i,j} \circ S^{\lfloor i/h \rfloor}` of
Equation (6) (§8.2).

§6.3 runs the zero-propagation ladder not on the `P_{i,j}` themselves but on these conjugates:
`S(H^m) = H^m`, so `P_{i,0}` vanishes on `H^m` iff `Q_{i,0}` does, and it is the conjugated family
that satisfies Equation (4) coordinate by coordinate against the *bundled* reads.  Conjugating is
what makes the interpolation variable of stage `j` equal to the zeroth coordinate of the sampled
point for **every** `j` at once. -/
def bundledConjugatedStage
    {F : Type*} [Field F] {l n : ℕ} (shiftHeight : ℕ)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (i : Fin l) (b : Fin 2) (j : Fin (n + 2)) (x : Fin (n + 1) → F) : F :=
  constraint i j b (rightCyclicShiftIterate (i.val / shiftHeight) x)

/-- On the first-axis-parallel line, `S^c` carries the line point at parameter `s` to
`Function.update (S^c base) c s`.  Both facts the interpolation identity needs — that the shifted
point's `c`-th coordinate is the line parameter, and that changing the parameter is the same as
updating the `c`-th coordinate — are corollaries. -/
theorem rightCyclicShiftIterate_firstAxisLinePoint
    {F : Type*} [Field F] {n : ℕ} (c : Fin (n + 1))
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1))) (s : F) :
    rightCyclicShiftIterate c.val (axisLinePoint (0 : Fin (n + 1)) zeroBase s) =
      Function.update (rightCyclicShiftIterate c.val zeroBase.1) c s := by
  have hrot : (finRotate (n + 1))^[c.val] (0 : Fin (n + 1)) = c := by
    have h := finRotate_iterate_zero (m := n + 1) (Nat.succ_pos n) c.val
    have hzero : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = (0 : Fin (n + 1)) := rfl
    rw [hzero] at h
    rw [h]
    exact Fin.ext (Nat.mod_eq_of_lt c.isLt)
  rw [show axisLinePoint (0 : Fin (n + 1)) zeroBase s
        = Function.update zeroBase.1 (0 : Fin (n + 1)) s from rfl,
    rightCyclicShiftIterate_update c.val zeroBase.1 (0 : Fin (n + 1)) s, hrot]

/-- **The general-`m` Zero-Propagation interpolation identity, Equation (7).**

Against the honest bundled oracle of Equation (5) at shift height `shiftHeight`, the two-line
carrier's side-`0` read (current stage `c + 1`, on `S^{-1}(L)`) is the `|H|`-term interpolation of
its side-`1` reads (previous stage `c`, on `L`) at the interpolation nodes, with the *line
parameter* as the interpolation variable.  This is the third conjunct of
`zeroPropagationQueryAccepts`, and it is the exact content of the paper's Equation (7).

Two features of the general-`m` carrier are used here and both are invisible at `m = 1`:

* the current stage must be read on `S^{-1}(L)`, which is what puts the two stages at the common
  ambient point `S^{c + ⌊i/h⌋}(x)` (`bundledPhysicalZeroLine_fieldOracle_eq_paper`); and
* the sampled line must be **first-axis** parallel, because the Equation-(4) coordinate of the
  conjugated stage pair `(c, c+1)` is `c`, and `S^{c}` carries the zeroth coordinate — and only the
  zeroth coordinate — to the `c`-th one.  A line free in coordinate `c` (which is what
  `AlgebraicTestRandom.zeroLine` samples, correctly at `m = 1` where `Fin 1` collapses the two)
  would leave the interpolation variable constant. -/
theorem bundledPhysicalZeroLine_firstAxis_interpolation
    {F : Type*} [Field F] {l n h shiftHeight : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (nodes : Fin h → F)
    (i : Fin l) (c : Fin (n + 1)) (b : Fin 2)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (hrel : ZeroPropagationRelation nodes c
      (bundledConjugatedStage shiftHeight constraint i b c.castSucc)
      (bundledConjugatedStage shiftHeight constraint i b c.succ))
    (t : F) :
    bundledPhysicalFieldOracle shiftHeight assignment constraint
        (bundledPhysicalZeroLinePoint (0 : Fin 2)
          (axisLinePoint (0 : Fin (n + 1)) zeroBase t))
        (constraintSlot i c.succ b) =
      ∑ k : Fin h,
        bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalZeroLinePoint (1 : Fin 2)
            (axisLinePoint (0 : Fin (n + 1)) zeroBase (nodes k)))
          (constraintSlot i c.castSucc b) * t ^ (k : ℕ) := by
  classical
  set w : F → (Fin (n + 1) → F) := fun s =>
    Function.update (rightCyclicShiftIterate c.val zeroBase.1) c s with hw
  have hshift : ∀ s : F,
      rightCyclicShiftIterate c.val (axisLinePoint (0 : Fin (n + 1)) zeroBase s) = w s := by
    intro s
    exact rightCyclicShiftIterate_firstAxisLinePoint c zeroBase s
  -- the honest reads, on both sides, in terms of the conjugated stage at `w s`
  have hread : ∀ (side : Fin 2) (s : F),
      bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalZeroLinePoint side (axisLinePoint (0 : Fin (n + 1)) zeroBase s))
          (constraintSlot i (bundledPhysicalZeroStage side c) b) =
        bundledConjugatedStage shiftHeight constraint i b
          (bundledPhysicalZeroStage side c) (w s) := by
    intro side s
    rw [bundledPhysicalZeroLine_fieldOracle_eq_paper (h := shiftHeight) assignment constraint i c b
      side (axisLinePoint (0 : Fin (n + 1)) zeroBase s)]
    unfold bundledConjugatedStage
    congr 1
    rw [← hshift s]
    change (rightCyclicShift (F := F))^[c.val + i.val / shiftHeight] _ =
      (rightCyclicShift (F := F))^[i.val / shiftHeight]
        ((rightCyclicShift (F := F))^[c.val] _)
    rw [Nat.add_comm c.val (i.val / shiftHeight), Function.iterate_add_apply]
  have h0 := hread (0 : Fin 2) t
  have hstage0 : bundledPhysicalZeroStage (0 : Fin 2) c = c.succ := rfl
  have hstage1 : bundledPhysicalZeroStage (1 : Fin 2) c = c.castSucc := rfl
  rw [hstage0] at h0
  rw [h0, hrel (w t)]
  have hcoord : (w t) c = t := by rw [hw]; simp
  rw [hcoord]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hk := hread (1 : Fin 2) (nodes k)
  rw [hstage1] at hk
  rw [hk]
  congr 2
  rw [hw]
  simp [Function.update_idem]

/-- **Canonical completeness of the general-`m` Zero-Propagation test.**

If the conjugated stage family of Equation (6) satisfies Equation (4) at every component, stage and
bit — which is exactly what the honest AS-CktSAT prover supplies — and each stage restricted to the
sampled line and its `S^{-1}` image is a low-degree univariate, then the honest bundled oracle
passes the all-`(i, c, b)` Zero-Propagation check on the two-line carrier.

Its fourth conjunct (the interpolation-node reads *are* the previous stage's values at the nodes)
is definitional: the carrier reads the nodes on the same line `L`, at side `1`. -/
theorem bundledPhysicalGeneralZeroPropagation_accepts_of_relation
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h shiftHeight constraintDegree : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (hdeg : ∀ (i : Fin l) (j : Fin (n + 2)) (b side : Fin 2),
      lowDegreeLineAccepts constraintDegree
        (fun t : F => bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalZeroLinePoint side (axisLinePoint (0 : Fin (n + 1)) zeroBase t))
          (constraintSlot i j b)))
    (hrel : ∀ (i : Fin l) (c : Fin (n + 1)) (b : Fin 2),
      ZeroPropagationRelation nodes c
        (bundledConjugatedStage shiftHeight constraint i b c.castSucc)
        (bundledConjugatedStage shiftHeight constraint i b c.succ)) :
    bundledPhysicalGeneralZeroPropagationAccepts constraintDegree nodes
      (fun q => bundledPhysicalFieldOracle shiftHeight assignment constraint
        (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase
          (Sum.inr (Sum.inr (Sum.inl q))))) := by
  intro i c b
  refine ⟨hdeg i c.castSucc b (1 : Fin 2), hdeg i c.succ b (0 : Fin 2), ?_, fun _ => rfl⟩
  intro t
  exact bundledPhysicalZeroLine_firstAxis_interpolation assignment constraint nodes i c b
    zeroBase (hrel i c b) t

/-- **The `m`-round ladder, in the form the general-`m` verifier uses** (§6.3).

Applying `zeroPropagation_ladder` to the conjugated stage family of Equation (6): if every stage
pair satisfies Equation (4) and the Identity Test has forced the terminal stage `P_{i,m}` to vanish
identically, then the initial stage `P_{i,0} ∘ S^{⌊i/h⌋}` vanishes on `H^m` — and since
`S(H^m) = H^m`, so does `P_{i,0}` itself.

This connects the abstract ladder of `PCP.BGHSV04.Verifier.ZeroLadder` to the constraint
tables. -/
theorem bundledConjugatedStage_zero_on_nodeTail_of_terminal_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n h shiftHeight : ℕ}
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (nodes : Fin h → F) (hh : h ≤ Fintype.card F)
    (i : Fin l) (b : Fin 2)
    (hrel : ∀ c : Fin (n + 1),
      ZeroPropagationRelation nodes c
        (bundledConjugatedStage shiftHeight constraint i b c.castSucc)
        (bundledConjugatedStage shiftHeight constraint i b c.succ))
    (hterminal : ∀ x : Fin (n + 1) → F, constraint i (Fin.last (n + 1)) b x = 0) :
    ∀ x ∈ nodeTailSet (m := n + 1) nodes 0,
      bundledConjugatedStage shiftHeight constraint i b (0 : Fin (n + 2)) x = 0 := by
  classical
  set P : ℕ → (Fin (n + 1) → F) → F := fun j =>
    bundledConjugatedStage shiftHeight constraint i b (Fin.ofNat (n + 2) j) with hP
  have hladder := zeroPropagation_ladder (m := n + 1) (nodes := nodes) hh P ?_
  · have hzero : ∀ x, P (n + 1) x = 0 := by
      intro x
      have hlast : (Fin.ofNat (n + 2) (n + 1)) = Fin.last (n + 1) := by
        apply Fin.ext
        simp [Fin.val_last]
      rw [hP]
      simp only [hlast]
      exact hterminal _
    have h0 : P 0 = bundledConjugatedStage shiftHeight constraint i b (0 : Fin (n + 2)) := by
      rw [hP]
      congr 1
    rw [← h0]
    exact hladder.mp hzero
  · intro c
    have hcast : (Fin.ofNat (n + 2) c.val) = c.castSucc := by
      apply Fin.ext
      simp
    have hsucc : (Fin.ofNat (n + 2) (c.val + 1)) = c.succ := by
      apply Fin.ext
      simp [Fin.val_succ, Nat.mod_eq_of_lt (Nat.succ_lt_succ c.isLt)]
    rw [hP]
    simp only [hcast, hsucc]
    exact hrel c

/-- Project the logical algebraic query view from whole physical bundle answers on the two-line
carrier.  The Low-Degree, Edge and Identity parts are read exactly as in
`bundledPhysicalAlgebraicFieldView`; the Zero-Propagation part forwards its own `Fin 2` flag
to the physical carrier. -/
def bundledPhysicalGeneralFieldView
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : bundledPhysicalGeneralQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (q : algebraicQuerySlot F l n h) : F :=
  match q with
  | Sum.inl q =>
      match q with
      | Sum.inl ⟨i, t⟩ => view (Sum.inl t) (assignmentSlot i)
      | Sum.inr ⟨i, j, b, t⟩ => view (Sum.inl t) (constraintSlot i j b)
  | Sum.inr (Sum.inl ⟨i, k, t⟩) =>
      view (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i t k)))
        (bundledPhysicalAlgebraicEdgeSlot nextLayer i k)
  | Sum.inr (Sum.inr (Sum.inl q)) =>
      match q with
      | Sum.inl ⟨side, t⟩ =>
          view (Sum.inr (Sum.inr (Sum.inl (Sum.inl (side, t)))))
            (constraintSlot r.zeroLine.2.1
              (bundledPhysicalZeroStage side r.zeroLine.1) r.zeroLine.2.2.1)
      | Sum.inr k =>
          view (Sum.inr (Sum.inr (Sum.inl (Sum.inr k))))
            (constraintSlot r.zeroLine.2.1 r.zeroLine.1.castSucc r.zeroLine.2.2.1)
  | Sum.inr (Sum.inr (Sum.inr ⟨i, b, t⟩)) =>
      view (Sum.inr (Sum.inr (Sum.inr t)))
        (constraintSlot i (Fin.last (n + 1)) b)

/-- The general-`m` field view obtained from the canonical bundled proof oracle at shift height
`shiftHeight` (the paper's `h = log|H|` of Equation (5), which the `m = 1` chain could take to be
anything because `S` was the identity there). -/
def bundledPhysicalGeneralCanonicalFieldView
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (shiftHeight : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1))) :
    algebraicQuerySlot F l n h → F :=
  bundledPhysicalGeneralFieldView pivot nextLayer edgeFlag edgeNudge r
    (fun q => bundledPhysicalFieldOracle shiftHeight assignment constraint
      (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase q))

/-- **The general-`m` logical four-test predicate.**

`algebraicTestFieldAccepts` (`PCP.BGHSV04.Verifier.BinaryPredicate`) evaluates the
Edge-Consistency rule at the *unshifted* fiber point `lastCoordinateFiberPoint r.edgeFiber t`.  That
is correct only at ambient dimension one.  At `m ≥ 2` the five bundled Edge reads are the paper's
`P_{i,0}^{(0)}, P_{i,0}^{(1)}, Ã_i, Ã_{i+1}, Ã_{i+1} ∘ Γ̃_{i,1}` evaluated at
`S^{⌊i/h⌋+1}(x)` (`bundledPhysicalEdgeFieldViewLast_eq_paper`
in `PCP.BGHSV04.General.Edge.Readback`), so the well-formedness rule of Equation (3) must be
taken at *that* point: `Γ̃_{i,1}` and the gate polynomial both depend on it.

This predicate is `algebraicTestFieldAccepts` with that one correction.  The remaining four clauses
are unchanged: the two Low-Degree clauses and the Identity clause are pointwise assertions about the
view alone, and the Zero-Propagation clause is subsumed by the stronger all-`(i, c, b)`
`bundledPhysicalGeneralZeroPropagationAccepts`, which `bundledPhysicalGeneralBinaryAccepts`
conjoins separately.

The exponent is `⌊i/h⌋ + 1`, not the paper's `⌊i/h⌋`, because
`AlgebraicTestRandom.edgeFiber` samples a *last*-axis-parallel line where the paper samples a
first-axis one; the two conventions differ by the global relabeling `Π ↦ Π ∘ S`
(`finRotate_iterate_last`, `bundledPhysicalFieldOracle_precomp_shift`). Both are valid: `S` is a
bijection, so the `S^{⌊i/h⌋+1}`-images of the last-axis lines again partition `F^m`. -/
def generalAlgebraicTestFieldAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : algebraicQuerySlot F l n h → F) : Prop :=
  (∀ i : Fin l,
    lowDegreeLineAccepts assignmentDegree
      (fun t : F => view (Sum.inl (Sum.inl (i, t))))) ∧
  (∀ i : Fin l, ∀ j : Fin (n + 2), ∀ b : Fin 2,
    lowDegreeLineAccepts constraintDegree
      (fun t : F => view (Sum.inl (Sum.inr (i, j, b, t))))) ∧
  (∀ i : Fin l, ∀ t : F,
    edgeConsistencyAccepts edgeRule₀ edgeRule₁
      (fun k : Fin 5 => view (Sum.inr (Sum.inl (i, k, t))))
      (i, rightCyclicShiftIterate (i.1 / shiftHeight + 1)
        (lastCoordinateFiberPoint r.edgeFiber t))) ∧
  (∀ i : Fin l, ∀ t : F,
    view (Sum.inr (Sum.inr (Sum.inr (i, (0 : Fin 2), t)))) = 0 ∧
    view (Sum.inr (Sum.inr (Sum.inr (i, (1 : Fin 2), t)))) = 0)

/-- The decoded bundled local predicate on the two-line carrier: the four algebraic tests read off
the reconstructed logical view, conjoined with the all-component Zero-Propagation check. -/
def bundledPhysicalGeneralBinaryAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (answers : bundledPhysicalGeneralQuerySlot F h →
      Fin (2 ^ bundleBits)) : Prop :=
  ∃ bundleView : bundledPhysicalGeneralQuerySlot F h →
      bundledProofAlphabet F l (n + 1),
    (∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1)) (answers q) =
      some (bundleView q)) ∧
    (generalAlgebraicTestFieldAccepts pivot shiftHeight assignmentDegree constraintDegree
      edgeRule₀ edgeRule₁ r
      (bundledPhysicalGeneralFieldView pivot nextLayer edgeFlag edgeNudge r bundleView) ∧
      bundledPhysicalGeneralZeroPropagationAccepts constraintDegree nodes
        (fun q => bundleView (Sum.inr (Sum.inr (Sum.inl q)))))

/-- Canonical whole-symbol answers satisfy the general-`m` physical binary predicate whenever the
decoded field view satisfies the four algebraic tests and the all-component zero-propagation
check. -/
theorem bundledPhysicalGeneralBinaryAccepts_canonical
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (hfield : generalAlgebraicTestFieldAccepts pivot shiftHeight assignmentDegree constraintDegree
      edgeRule₀ edgeRule₁ r
      (bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
        edgeFlag edgeNudge assignment constraint r zeroBase))
    (hzero : bundledPhysicalGeneralZeroPropagationAccepts constraintDegree nodes
      (fun q => bundledPhysicalFieldOracle shiftHeight assignment constraint
        (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase
          (Sum.inr (Sum.inr (Sum.inl q)))))) :
    bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
      (fun q => fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase q))) := by
  refine ⟨_, ?_, hfield, hzero⟩
  intro q
  exact fieldSymbolDecode_encode hcard _

/-- **The general-`m` Identity clause, at the canonical bundled oracle.**

The Identity Test reads the terminal constraint slot at one point of a random line.  By
`bundledPhysicalFieldOracle_constraintSlot_last` (which uses only `S^m = id`) the stored exponent
`m + ⌊i/h⌋` collapses to `⌊i/h⌋`, so the read is the paper's `P^{(b)}_{i,m}` at
`S^{⌊i/h⌋}(x)` — and a canonical bundle has `P^{(b)}_{i,m} ≡ 0`, so the clause holds at every
ambient dimension.  This is the Identity conjunct of `generalAlgebraicTestFieldAccepts` for the
canonical view; it is the only one of the four whose proof is unaffected by Equation (5)'s shift,
precisely because the assertion is pointwise vanishing. -/
theorem bundledPhysicalGeneralIdentity_accepts_of_terminal_zero
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (hterminal : ∀ (i : Fin l) (b : Fin 2) (x : Fin (n + 1) → F),
      constraint i (Fin.last (n + 1)) b x = 0) :
    ∀ (i : Fin l) (t : F),
      bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
          edgeFlag edgeNudge assignment constraint r zeroBase
          (Sum.inr (Sum.inr (Sum.inr (i, (0 : Fin 2), t)))) = 0 ∧
      bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
          edgeFlag edgeNudge assignment constraint r zeroBase
          (Sum.inr (Sum.inr (Sum.inr (i, (1 : Fin 2), t)))) = 0 := by
  intro i t
  constructor
  · show bundledPhysicalFieldOracle shiftHeight assignment constraint
        (lastCoordinateFiberPoint r.identityFiber t)
        (constraintSlot i (Fin.last (n + 1)) (0 : Fin 2)) = 0
    rw [bundledPhysicalFieldOracle_constraintSlot_last]
    exact hterminal i 0 _
  · show bundledPhysicalFieldOracle shiftHeight assignment constraint
        (lastCoordinateFiberPoint r.identityFiber t)
        (constraintSlot i (Fin.last (n + 1)) (1 : Fin 2)) = 0
    rw [bundledPhysicalFieldOracle_constraintSlot_last]
    exact hterminal i 1 _

/-- **The general-`m` bundled physical algebraic verifier.**

Identical in shape to `bundledPhysicalAlgebraicVerifier` but over the two-line carrier, and with
Equation (5)'s shift height `shiftHeight` an explicit parameter rather than the ambient dimension
(the two agree only when `S` is the identity, i.e. at `m = 1`).  Its query count is
`6|F| + h`, bounded by `bundledPhysicalGeneralQueryCount_pow_lt_of_blockHeight`. -/
def bundledPhysicalGeneralVerifier
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
    PCP.QueryPCPVerifier Unit
      (bundledProofLength F (n + 1)) bundleBits
      (bundledPhysicalGeneralQueryCount F h)
      (GeneralTestRandom F Y l n h pivot) where
  query := fun _ r q =>
    bundledPhysicalGeneralQueryPosition direction pivot nodes r.1 r.2
      ((Fintype.equivFin (bundledPhysicalGeneralQuerySlot F h)).symm q)
  acceptLocal := fun _ r answers =>
    bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r.1
      (fun q => answers (Fintype.equivFin
        (bundledPhysicalGeneralQuerySlot F h) q))
  validProof := fun _ proof =>
    proof = bundledPhysicalBinaryProof hcard shiftHeight assignment constraint

/-- Readback of one general-`m` physical query from the canonical bundled binary proof. -/
theorem bundledPhysicalGeneralBinaryProof_query_readback
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (q : bundledPhysicalGeneralQuerySlot F h) :
    bundledPhysicalBinaryProof hcard shiftHeight assignment constraint
        (bundledPhysicalGeneralQueryPosition direction pivot nodes r zeroBase q) =
      fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase q)) :=
  bundledPhysicalBinaryProof_at hcard shiftHeight assignment constraint
    (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase q)

end

end
end PCP.BGHSV04
