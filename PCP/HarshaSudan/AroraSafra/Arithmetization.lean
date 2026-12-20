import PCP.HarshaSudan.AroraSafra.CircuitVerifier
import PCP.HarshaSudan.Encoded.Cube.WireLocation
import PCP.HarshaSudan.AroraSafra.ThreeCNF
import PCP.HarshaSudan.AnswerEncoding
import PCP.Polynomial.Arithmetization

/-!
# Arithmetizing a decision circuit into Arora–Safra's §4.2.1 clause data

The module `PCP.HarshaSudan.AroraSafra.CircuitVerifier` builds the circuit verifier `V₂` out of an
`ArithCircuit F m N h k`, whose fields — `chiHat`, `sHat`, `points`, the affine readers
`wcoord`/`mcoord` — describe the input formula.  This file constructs that data for actual
formulas: it pads a 3CNF certificate onto a cube and arithmetizes it as in Arora–Safra's §4.2.1.
`exists_cubeCircuit_block_harith_honest_of_threeCNF` proves Arora–Sudan's §B.2 soundness
condition and constructs an honest valid proof for every accepting answer tuple.

## The variable index type

The general results of module `PCP.HarshaSudan.AroraSafra.Verifier` —
`algebraicClausePoly_eq_zero_iff`, `algebraicClausePoly_vanishesOn_grid`,
`exists_algebraicClausePoly_certificate` — are stated over an arbitrary variable index type `ι`,
with `points : κ → (Fin 3 → ι) → (Fin N → F)`.  That is the right level: Arora–Safra's variables
are `{1,…,n}`, identified with a cube `H^{m_v}`, and `N = 4m_v`.

Indexing the variables instead by `ι := Fin m → F`, the whole ambient space of the global
oracle, with the two laws unrestricted,

* `points_mem : ∀ c v i, points c v i ∈ H`, and
* `wcoord_eval : ∀ c v j, (fun i => eval (points c v) (wcoord j i)) = v j`,

is contradictory (Section 1).  Such a `wcoord_eval` makes `v ↦ points c v` injective
(`ArithCircuit.injective_of_ambient_wcoord_eval`), so with `points_mem` one gets `|F|^{3m} ≤ |H|^N`
(`ArithCircuit.card_pow_le_of_ambient`) — i.e. `N ≳ 3m`.  But the certificate block has `N + N`
variables and `ArithCircuit.Split` (the padding step of `exists_validProof_of_satisfying`) forces
`N + N ≤ m` (`ArithCircuit.Split.two_mul_le`).  Together these give

  `ArithCircuit.eq_zero_of_split_of_ambient : m = 0 ∧ N = 0`.

So with ambient indexing `Split` would be unsatisfiable on every non-degenerate instance, and
`ArithCircuit.exists_validProof_of_satisfying` — the construction of the honest oracle — would be
vacuous.  `ArithCircuit` therefore has a variable index type of its own, with `wcoord_eval` asked
only at variable locations (`varLoc : Var → (Fin m → F)`), as in `algebraicClausePoly_eq_zero_iff`.
Section 7 exhibits a non-degenerate instance at the Arora–Safra parameters (`m_v`
variable-address digits, `Var = Clause = H^{m_v}`, `N = 4m_v`, global `m = 2N + 1`), with its
`Split`, and shows that no ambient `pts` exists there (`cubeCircuit_no_ambient_points`).

## What this file builds

Fix a cube `H ⊆ F` and a variable-address dimension `m_v`; take both the variable type and the
clause type to be the cube `Addr = H^{m_v}` itself (padding a 3CNF into that shape is
`exists_cubeThreeCNF`), and `N = 4 m_v` with the four `m_v`-blocks holding the clause address and
the three variable addresses.  Then:

* `cubePoint` — Arora–Safra's identification of a clause and a variable triple with a cube point,
  with `cubePoint_mem`, `cubePoint_injective` and `exists_cubePoint` (the surjectivity that
  `exists_certificate` and `algebraicClausePoly_vanishesOn_grid` take as the hypothesis `hcover`);
* `chiHat`/`sHat` — the degree-`N(|H|−1)` extensions, by Reed–Muller grid interpolation
  (`PCP.DHK.ReedMuller.LDE.gridInterpolation`, through module `PCP.Polynomial.Arithmetization`),
  with their degree bounds and the two evaluation laws `eval_chiHat`/`eval_sHat`;
* `wcoord` — the assignment readers, a single variable each, hence affine, with `eval_wcoord`;
* `cubeArithmetization` — all of this data together, in exactly the shape
  `algebraicClausePoly_eq_zero_iff` takes;
* `sat_of_clausePoly_vanishing` — the soundness half of the link: `g_A` vanishing on the cube
  forces the Boolean assignment read off the oracle to satisfy every clause.

The proof uses `exists_cubeThreeCNF` to pad a formula and `cubeCircuit` to assemble the
non-degenerate `ArithCircuit` with its split and block layout. The certificate size enters
through the variable and clause counts, which must fit inside the cube.
-/

namespace PCP.HarshaSudan
section
namespace AroraSafra

open scoped BigOperators

noncomputable section

/-! ## 1. `ArithCircuit`'s variable index type

The lemmas of this section prove the obstruction described in the module docstring: variables
indexed by the ambient oracle space, with an unrestricted `wcoord_eval`, are incompatible with
`Split`.  The ambient indexing appears as a hypothesis on a map `pts`.
`cubeCircuit_no_ambient_points` (§7) shows the hypothesis is unsatisfiable on the instance
`cubeCircuit` built there.
-/

namespace ArithCircuit

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m N h k : ℕ}

/-! ### Ambient indexing is contradictory

Ambient indexing means `points : Clause → (Fin 3 → (Fin m → F)) → (Fin N → F)` with

* `points_mem : ∀ c v i, points c v i ∈ H`, and
* `wcoord_eval : ∀ c v j, (fun i => eval (points c v) (wcoord j i)) = v j`

quantified over **all** `v : Fin 3 → (Fin m → F)`.  The three lemmas below take that data as
explicit hypotheses on a map `pts` and derive `m = N = 0`. -/

/-- **An unrestricted `wcoord_eval` forces injectivity on the whole ambient space.**
Reading the three assignment readers at `pts v` returns `v` itself, so `v` is determined by
`pts v`. -/
theorem injective_of_ambient_wcoord_eval (C : ArithCircuit F m N h k)
    (pts : (Fin 3 → (Fin m → F)) → (Fin N → F))
    (hw : ∀ (v : Fin 3 → (Fin m → F)) (j : Fin 3),
      (fun i => MvPolynomial.eval (pts v) (C.wcoord j i)) = v j) :
    Function.Injective pts := by
  intro v v' hv
  funext j
  rw [← hw v j, ← hw v' j, hv]

/-- **The counting consequence.**  Such a `pts` injects the `|F|^{3m}` ambient triples into the
cube `H^N`, so `|F|^{3m} ≤ |H|^N`, i.e. `N ≳ 3m`. -/
theorem card_pow_le_of_ambient (C : ArithCircuit F m N h k)
    (pts : (Fin 3 → (Fin m → F)) → (Fin N → F))
    (hmem : ∀ v i, pts v i ∈ C.H)
    (hw : ∀ (v : Fin 3 → (Fin m → F)) (j : Fin 3),
      (fun i => MvPolynomial.eval (pts v) (C.wcoord j i)) = v j) :
    (Fintype.card F ^ m) ^ 3 ≤ C.H.card ^ N := by
  classical
  have hinj : Function.Injective (fun v : Fin 3 → (Fin m → F) =>
      fun i : Fin N => (⟨pts v i, hmem v i⟩ : {x // x ∈ C.H})) := by
    intro v v' hvv'
    refine C.injective_of_ambient_wcoord_eval pts hw ?_
    funext i
    exact congrArg Subtype.val (congrFun hvv' i)
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fun, Fintype.card_coe] using hcard

/-- **`Split.block` is injective**, because `mcoord (block t) = X t` and the variables `X t` of a
polynomial ring over a nontrivial ring are pairwise distinct. -/
theorem Split.injective_block {C : ArithCircuit F m N h k} (S : C.Split) :
    Function.Injective S.block := by
  intro t t' htt'
  have h1 : C.mcoord (S.block t) = MvPolynomial.X t := S.mcoord_block t
  have h2 : C.mcoord (S.block t) = MvPolynomial.X t' := by
    rw [htt']; exact S.mcoord_block t'
  exact MvPolynomial.X_injective (h1.symm.trans h2)

/-- **The certificate block must fit inside the oracle's variable set**: `N + N ≤ m`.  This
constraint is part of `ArithCircuit.Split`; with the Arora–Safra parameters `N = 4 m_v` and
`m = 2N + 1` it holds. -/
theorem Split.two_mul_le {C : ArithCircuit F m N h k} (S : C.Split) : N + N ≤ m := by
  have hcard := Fintype.card_le_of_injective _ S.injective_block
  simpa using hcard

/-- **With ambient indexing, `Split` is unsatisfiable on every non-degenerate instance.**

An ambient identification `pts` obeying `points_mem` and the unrestricted `wcoord_eval` gives
`N ≥ 3m` (`card_pow_le_of_ambient`); `Split` gives `m ≥ 2N` (`Split.two_mul_le`).  Both can hold
only if `m = N = 0` — the oracle has no variables and the cube is a point.

That is why `ArithCircuit` has a variable index type of its own: with ambient indexing,
`exists_validProof_of_satisfying`, the padding step producing the honest global oracle, would be
vacuous on every instance arithmetizing an actual formula.  `cubeCircuit_no_ambient_points` (§7)
applies this lemma to the concrete instance of §7 to show that no such `pts` exists there. -/
theorem eq_zero_of_split_of_ambient (C : ArithCircuit F m N h k) (S : C.Split)
    (pts : (Fin 3 → (Fin m → F)) → (Fin N → F))
    (hmem : ∀ v i, pts v i ∈ C.H)
    (hw : ∀ (v : Fin 3 → (Fin m → F)) (j : Fin 3),
      (fun i => MvPolynomial.eval (pts v) (C.wcoord j i)) = v j) :
    m = 0 ∧ N = 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hH : C.H.card ≤ Fintype.card F := Finset.card_le_univ _
  have h1 : (Fintype.card F ^ m) ^ 3 ≤ Fintype.card F ^ N :=
    le_trans (card_pow_le_of_ambient C pts hmem hw) (Nat.pow_le_pow_left hH N)
  rw [← pow_mul] at h1
  have h3m : m * 3 ≤ N := (Nat.pow_le_pow_iff_right hq).1 h1
  have h2 : N + N ≤ m := S.two_mul_le
  omega

/-! ### Indexing by variables

`points c` is indexed by variable *indices*, and `wcoord_eval` recovers only their
*placements*.  So injectivity of `points c` needs injectivity of the placement, and the counting
bound reads `|Var|^3 ≤ |H|^N` — satisfied by `Var = H^{m_v}`, `N = 4 m_v`. -/

/-- The readers recover the placements of the variable triple, so `points c v` determines them. -/
theorem varLoc_eq_of_points_eq (C : ArithCircuit F m N h k) (c : C.Clause)
    {v v' : Fin 3 → C.Var} (hv : C.points c v = C.points c v') (j : Fin 3) :
    C.varLoc (v j) = C.varLoc (v' j) := by
  rw [← C.wcoord_eval c v j, ← C.wcoord_eval c v' j, hv]

/-- **The cube identification is injective when the placement is.** -/
theorem injective_points (C : ArithCircuit F m N h k)
    (hloc : Function.Injective C.varLoc) (c : C.Clause) :
    Function.Injective (C.points c) := by
  intro v v' hv
  funext j
  exact hloc (C.varLoc_eq_of_points_eq c hv j)

/-- **The counting consequence with variable indexing**: `|Var|^3 ≤ |H|^N`.  For the Arora–Safra
parameters `Var = H^{m_v}`, `N = 4 m_v` this reads `|H|^{3 m_v} ≤ |H|^{4 m_v}`, which holds. -/
theorem card_pow_le (C : ArithCircuit F m N h k)
    (hloc : Function.Injective C.varLoc) (c : C.Clause) :
    Fintype.card C.Var ^ 3 ≤ C.H.card ^ N := by
  classical
  have hinj : Function.Injective (fun v : Fin 3 → C.Var =>
      fun i : Fin N => (⟨C.points c v i, C.points_mem c v i⟩ : {x // x ∈ C.H})) := by
    intro v v' hvv'
    refine C.injective_points hloc c ?_
    funext i
    exact congrArg Subtype.val (congrFun hvv' i)
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fun, Fintype.card_coe] using hcard

end ArithCircuit

/-! ## 2. Three-CNF formulas, in the shape `algebraicClausePoly` takes -/


/-- A Boolean carried into the field: `true ↦ 1`, `false ↦ 0`.  This is the `pol` of
`ArithCircuit`/`algebraicClausePoly`. -/
def polVal {F : Type} [Field F] (b : Bool) : F := if b then 1 else 0

/-- The Boolean read back off a field value: `1 ↦ true`, everything else `↦ false`. -/
def boolOf {F : Type} [Field F] [DecidableEq F] (x : F) : Bool := decide (x = 1)

@[simp] theorem boolOf_polVal {F : Type} [Field F] [DecidableEq F] (b : Bool) :
    boolOf (polVal b : F) = b := by
  cases b <;> simp [boolOf, polVal]

/-! ## 3. The cube identification

Both the variable type and the clause type are the cube `Addr H m_v = H^{m_v}` itself; Arora–Safra's
cube is `H^{4 m_v}`, split into four `m_v`-blocks: the clause address
and the three variable addresses.  Padding an arbitrary 3CNF into that shape is
`exists_cubeThreeCNF` (§4). -/

namespace Cube

open DHK.ReedMuller.LDE

variable {F : Type}

/-- The address space: a point of the cube `H^{m_v}`.  It indexes both variables and clauses. -/
abbrev Addr (H : Finset F) (mv : ℕ) : Type := GridPoint H mv

/-- The coordinate of `Fin (4 * mv)` carrying digit `i` of block `b`. -/
def blockCoord (mv : ℕ) (b : Fin 4) (i : Fin mv) : Fin (4 * mv) := finProdFinEquiv (b, i)

variable {H : Finset F} {mv : ℕ}

/-- The four blocks of the cube point attached to a clause address and a variable triple. -/
def blockVal (c : Addr H mv) (v : Fin 3 → Addr H mv) : Fin 4 → Addr H mv :=
  Fin.cases c v

@[simp] theorem blockVal_zero (c : Addr H mv) (v : Fin 3 → Addr H mv) :
    blockVal c v 0 = c := rfl

@[simp] theorem blockVal_succ (c : Addr H mv) (v : Fin 3 → Addr H mv) (j : Fin 3) :
    blockVal c v j.succ = v j := by
  simp [blockVal]

/-- **The cube identification**, as a grid point. -/
def cubePointG (c : Addr H mv) (v : Fin 3 → Addr H mv) : GridPoint H (4 * mv) :=
  fun x => blockVal c v (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2

/-- The cube identification, as a point of `F^{4 m_v}`. -/
def cubePoint (c : Addr H mv) (v : Fin 3 → Addr H mv) : Fin (4 * mv) → F :=
  GridPoint.val (cubePointG c v)

@[simp] theorem cubePointG_blockCoord (c : Addr H mv) (v : Fin 3 → Addr H mv)
    (b : Fin 4) (i : Fin mv) :
    cubePointG c v (blockCoord mv b i) = blockVal c v b i := by
  simp [cubePointG, blockCoord]

@[simp] theorem cubePoint_blockCoord (c : Addr H mv) (v : Fin 3 → Addr H mv)
    (b : Fin 4) (i : Fin mv) :
    cubePoint c v (blockCoord mv b i) = (blockVal c v b i : F) := by
  simp [cubePoint, GridPoint.val]

/-- Every coordinate of a cube point lies on the cube: this is `ArithCircuit.points_mem`. -/
theorem cubePoint_mem (c : Addr H mv) (v : Fin 3 → Addr H mv) (i : Fin (4 * mv)) :
    cubePoint c v i ∈ H :=
  (cubePointG c v i).2

/-- The clause address read back out of a cube point. -/
def decodeClause (y : GridPoint H (4 * mv)) : Addr H mv := fun i => y (blockCoord mv 0 i)

/-- The variable triple read back out of a cube point. -/
def decodeVars (y : GridPoint H (4 * mv)) (j : Fin 3) : Addr H mv :=
  fun i => y (blockCoord mv j.succ i)

@[simp] theorem decodeClause_cubePointG (c : Addr H mv) (v : Fin 3 → Addr H mv) :
    decodeClause (cubePointG c v) = c := by
  funext i; simp [decodeClause]

@[simp] theorem decodeVars_cubePointG (c : Addr H mv) (v : Fin 3 → Addr H mv) (j : Fin 3) :
    decodeVars (cubePointG c v) j = v j := by
  funext i; simp [decodeVars]

/-- Every coordinate index of `Fin (4 * mv)` is a block coordinate. -/
theorem exists_blockCoord (x : Fin (4 * mv)) :
    ∃ (b : Fin 4) (i : Fin mv), x = blockCoord mv b i :=
  ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2,
    (finProdFinEquiv.apply_symm_apply x).symm⟩

/-- **The identification is onto the cube.**  This is the surjectivity `hcover` that
`ArithCircuit.exists_certificate` and `algebraicClausePoly_vanishesOn_grid` take as a hypothesis:
every grid point is `cubePointG` of the clause address and variable triple it carries. -/
theorem cubePointG_decode (y : GridPoint H (4 * mv)) :
    cubePointG (decodeClause y) (decodeVars y) = y := by
  funext x
  obtain ⟨b, i, rfl⟩ := exists_blockCoord x
  refine Fin.cases ?_ ?_ b
  · simp [decodeClause]
  · intro j; simp [decodeVars]

/-- `hcover` in the form `ArithCircuit.exists_certificate` states it. -/
theorem exists_cubePoint (a : Fin (4 * mv) → F) (ha : ∀ i, a i ∈ H) :
    ∃ (c : Addr H mv) (v : Fin 3 → Addr H mv), cubePoint c v = a := by
  refine ⟨decodeClause (GridPoint.ofMem a ha), decodeVars (GridPoint.ofMem a ha), ?_⟩
  rw [cubePoint, cubePointG_decode]
  simp

/-- The identification is injective. -/
theorem cubePoint_injective (c c' : Addr H mv) (v v' : Fin 3 → Addr H mv)
    (hc : cubePoint c v = cubePoint c' v') : c = c' ∧ v = v' := by
  have hG : cubePointG c v = cubePointG c' v' := by
    funext x
    exact Subtype.ext (congrFun hc x)
  constructor
  · have := congrArg decodeClause hG; simpa using this
  · funext j
    have := congrArg (fun y => decodeVars y j) hG
    simpa using this

/-! ### The degree-`N(|H|−1)` extensions -/

variable [Field F] [DecidableEq F]

open Classical in
/-- `χ̂ⱼ`: the grid interpolation of the equality indicator
between the `j`-th variable address of the cube point and the `j`-th literal of the clause it
addresses. -/
def chiHat (H : Finset F) (mv : ℕ) (lit : Fin 3 → Addr H mv → Addr H mv) (j : Fin 3) :
    MvPolynomial (Fin (4 * mv)) F :=
  gridInterpolation H
    (fun y => if decodeVars y j = lit j (decodeClause y) then (1 : F) else 0)

/-- `ŝⱼ`: the grid interpolation of the polarity of the `j`-th
literal of the clause the cube point addresses. -/
def sHat (H : Finset F) (mv : ℕ) (pol : Fin 3 → Addr H mv → F) (j : Fin 3) :
    MvPolynomial (Fin (4 * mv)) F :=
  gridInterpolation H (fun y => pol j (decodeClause y))

theorem totalDegree_chiHat_le (H : Finset F) (mv : ℕ)
    (lit : Fin 3 → Addr H mv → Addr H mv) (j : Fin 3) :
    (chiHat H mv lit j).totalDegree ≤ 4 * mv * (H.card - 1) :=
  totalDegree_gridInterpolation_le _ _

theorem totalDegree_sHat_le (H : Finset F) (mv : ℕ)
    (pol : Fin 3 → Addr H mv → F) (j : Fin 3) :
    (sHat H mv pol j).totalDegree ≤ 4 * mv * (H.card - 1) :=
  totalDegree_gridInterpolation_le _ _

open Classical in
/-- **`χ̂ⱼ` extends `χⱼ`** — `ArithCircuit.chiHat_eval`. -/
theorem eval_chiHat (H : Finset F) (mv : ℕ) (lit : Fin 3 → Addr H mv → Addr H mv)
    (c : Addr H mv) (v : Fin 3 → Addr H mv) (j : Fin 3) :
    MvPolynomial.eval (cubePoint c v) (chiHat H mv lit j) =
      if v j = lit j c then (1 : F) else 0 := by
  rw [chiHat, cubePoint, eval_gridInterpolation]
  simp

/-- **`ŝⱼ` extends `sⱼ`** — `ArithCircuit.sHat_eval`. -/
theorem eval_sHat (H : Finset F) (mv : ℕ) (pol : Fin 3 → Addr H mv → F)
    (c : Addr H mv) (v : Fin 3 → Addr H mv) (j : Fin 3) :
    MvPolynomial.eval (cubePoint c v) (sHat H mv pol j) = pol j c := by
  rw [sHat, cubePoint, eval_gridInterpolation]
  simp

/-! ### The assignment readers

The variable addressed by `w ∈ Addr` is stored by the oracle at the point `GridPoint.val w` of
`F^{m_v}`; the reader `wⱼ` picks out block `j+1` of the cube point, so each of its coordinates is a
single variable and is in particular affine. -/

/-- `wⱼ`'s `i`-th coordinate: the cube coordinate holding digit `i` of the `j`-th variable
address. -/
def wcoord (mv : ℕ) (j : Fin 3) (i : Fin mv) : MvPolynomial (Fin (4 * mv)) F :=
  MvPolynomial.X (blockCoord mv j.succ i)

omit [DecidableEq F] in
theorem totalDegree_wcoord_le (mv : ℕ) (j : Fin 3) (i : Fin mv) :
    (wcoord (F := F) mv j i).totalDegree ≤ 1 := by
  simp [wcoord]

omit [DecidableEq F] in
/-- **`wⱼ` reads the `j`-th variable address** — `ArithCircuit.wcoord_eval`, at the variable index
type `Addr` rather than at all of `Fin m → F`. -/
theorem eval_wcoord (c : Addr H mv) (v : Fin 3 → Addr H mv) (j : Fin 3) :
    (fun i => MvPolynomial.eval (cubePoint c v) (wcoord (F := F) mv j i)) =
      GridPoint.val (v j) := by
  funext i
  simp [wcoord, GridPoint.val]

/-- `Âⱼ`: the oracle read through the `j`-th assignment reader. -/
def assignPoly (mv : ℕ) (P : MvPolynomial (Fin mv) F) (j : Fin 3) :
    MvPolynomial (Fin (4 * mv)) F :=
  MvPolynomial.bind₁ (wcoord mv j) P

omit [DecidableEq F] in
theorem eval_assignPoly (c : Addr H mv) (v : Fin 3 → Addr H mv)
    (P : MvPolynomial (Fin mv) F) (j : Fin 3) :
    MvPolynomial.eval (cubePoint c v) (assignPoly mv P j) =
      MvPolynomial.eval (GridPoint.val (v j)) P := by
  rw [assignPoly, PCP.HarshaSudan.eval_bind₁', ← eval_wcoord (H := H) c v j]

omit [DecidableEq F] in
theorem totalDegree_assignPoly_le (mv : ℕ) (P : MvPolynomial (Fin mv) F) (j : Fin 3) :
    (assignPoly mv P j).totalDegree ≤ P.totalDegree := by
  classical
  exact PCP.MRLowDegree.totalDegree_aeval_le_of_totalDegree_le_one _
    (fun i => totalDegree_wcoord_le mv j i) P

/-! ### The arithmetization data together -/

open Classical in
/-- **The arithmetization of a cube-indexed 3CNF**, in exactly the shape
`algebraicClausePoly_eq_zero_iff` / `algebraicClausePoly_vanishesOn_grid` /
`exists_algebraicClausePoly_certificate` take: a clause structure on `κ = Addr`, a variable
index type `ι = Addr`, degree-`4m_v(|H|−1)` extensions `χ̂`, `ŝ`, an affine assignment reader whose
pullback of the oracle is `Â`, the cube identification `points`, its three evaluation laws, and
`hcover`.

Every component is constructed: this supplies, at the general `ι` level, the data that
`ArithCircuit` takes as fields. -/
theorem cubeArithmetization (H : Finset F) (mv : ℕ)
    (lit : Fin 3 → Addr H mv → Addr H mv) (pol : Fin 3 → Addr H mv → F)
    (P : MvPolynomial (Fin mv) F) :
    (∀ (c : Addr H mv) (v : Fin 3 → Addr H mv) (i : Fin (4 * mv)), cubePoint c v i ∈ H) ∧
    (∀ j, (chiHat H mv lit j).totalDegree ≤ 4 * mv * (H.card - 1)) ∧
    (∀ j, (sHat H mv pol j).totalDegree ≤ 4 * mv * (H.card - 1)) ∧
    (∀ j, (assignPoly mv P j).totalDegree ≤ P.totalDegree) ∧
    (∀ (c : Addr H mv) (v : Fin 3 → Addr H mv) (j : Fin 3),
      MvPolynomial.eval (cubePoint c v) (chiHat H mv lit j) =
      if v j = lit j c then (1 : F) else 0) ∧
    (∀ (c : Addr H mv) (v : Fin 3 → Addr H mv) (j : Fin 3),
      MvPolynomial.eval (cubePoint c v) (sHat H mv pol j) = pol j c) ∧
    (∀ (c : Addr H mv) (v : Fin 3 → Addr H mv) (j : Fin 3),
      MvPolynomial.eval (cubePoint c v) (assignPoly mv P j) =
      MvPolynomial.eval (GridPoint.val (v j)) P) ∧
    (∀ a : Fin (4 * mv) → F, (∀ i, a i ∈ H) →
      ∃ (c : Addr H mv) (v : Fin 3 → Addr H mv), cubePoint c v = a) :=
  ⟨fun c v i => cubePoint_mem c v i,
   fun j => totalDegree_chiHat_le H mv lit j,
   fun j => totalDegree_sHat_le H mv pol j,
   fun j => totalDegree_assignPoly_le mv P j,
   fun c v j => eval_chiHat H mv lit c v j,
   fun c v j => eval_sHat H mv pol c v j,
   fun c v j => eval_assignPoly c v P j,
   fun a ha => exists_cubePoint a ha⟩

/-! ### The soundness half of the link -/

open Classical in
/-- **`g_A` vanishing on the cube forces every clause to be satisfied** — the arithmetization's
soundness direction, at the level of the field-valued assignment.  This is
`algebraicClausePoly_eq_zero_iff` fed with the three evaluation laws proved above. -/
theorem literalTrue_of_clausePoly_vanishing (H : Finset F) (mv : ℕ)
    (lit : Fin 3 → Addr H mv → Addr H mv) (pol : Fin 3 → Addr H mv → F)
    (P : MvPolynomial (Fin mv) F)
    (hzero : ∀ (c : Addr H mv) (v : Fin 3 → Addr H mv),
      MvPolynomial.eval (cubePoint c v)
        (algebraicClausePoly (chiHat H mv lit) (sHat H mv pol) (assignPoly mv P)) = 0)
    (c : Addr H mv) :
    ∃ j : Fin 3, MvPolynomial.eval (GridPoint.val (lit j c)) P = pol j c :=
  (algebraicClausePoly_eq_zero_iff lit pol
    (fun w => MvPolynomial.eval (GridPoint.val w) P)
    (chiHat H mv lit) (sHat H mv pol) (assignPoly mv P) cubePoint
    (fun c v j => eval_chiHat H mv lit c v j)
    (fun c v j => eval_sHat H mv pol c v j)
    (fun c v j => eval_assignPoly c v P j)).1 hzero c

/-- The cube-indexed 3CNF whose clause type is the address cube.  `exists_cubeThreeCNF` (§4)
pads an arbitrary 3CNF into this shape. -/
def cubeCNF (H : Finset F) (mv : ℕ) (lit : Fin 3 → Addr H mv → Addr H mv)
    (polB : Fin 3 → Addr H mv → Bool) : ThreeCNF (Addr H mv) where
  Clause := Addr H mv
  clauseFintype := inferInstance
  lit := lit
  pol := polB

open Classical in
/-- **The Boolean reading of the link.**  With the polarities carried into the field by `polVal`,
`g_A` vanishing on the cube says exactly that the Boolean assignment `boolOf ∘ (oracle at the
variable address)` satisfies the cube-indexed 3CNF.  This is the half of the arithmetization's
correctness that `harith` uses. -/
theorem sat_of_clausePoly_vanishing (H : Finset F) (mv : ℕ)
    (lit : Fin 3 → Addr H mv → Addr H mv) (polB : Fin 3 → Addr H mv → Bool)
    (P : MvPolynomial (Fin mv) F)
    (hzero : ∀ (c : Addr H mv) (v : Fin 3 → Addr H mv),
      MvPolynomial.eval (cubePoint c v)
        (algebraicClausePoly (chiHat H mv lit)
          (sHat H mv (fun j c => polVal (polB j c))) (assignPoly mv P)) = 0) :
    ∀ c : Addr H mv, ∃ j : Fin 3,
      boolOf (MvPolynomial.eval (GridPoint.val (lit j c)) P) = polB j c := by
  intro c
  obtain ⟨j, hj⟩ := literalTrue_of_clausePoly_vanishing H mv lit
    (fun j c => polVal (polB j c)) P hzero c
  exact ⟨j, by rw [hj, boolOf_polVal]⟩

open Classical in
/-- `sat_of_clausePoly_vanishing`, phrased as `ThreeCNF.Sat` of the cube-indexed formula. -/
theorem cubeCNF_sat_of_clausePoly_vanishing (H : Finset F) (mv : ℕ)
    (lit : Fin 3 → Addr H mv → Addr H mv) (polB : Fin 3 → Addr H mv → Bool)
    (P : MvPolynomial (Fin mv) F)
    (hzero : ∀ (c : Addr H mv) (v : Fin 3 → Addr H mv),
      MvPolynomial.eval (cubePoint c v)
        (algebraicClausePoly (chiHat H mv lit)
          (sHat H mv (fun j c => polVal (polB j c))) (assignPoly mv P)) = 0) :
    (cubeCNF H mv lit polB).Sat
      (fun w => boolOf (MvPolynomial.eval (GridPoint.val w) P)) :=
  sat_of_clausePoly_vanishing H mv lit polB P hzero

end Cube

/-! ## 4. Padding an arbitrary 3CNF into the cube shape

`Cube` needs both the variable type and the clause type to *be* the address cube: the variable
type because the assignment reader is a block projection, the clause type because `hcover` is a
surjectivity.  Padding supplies both, at the cost of repeating clauses and adding unused
variables. -/

section Padding

variable {F : Type} [Field F] [DecidableEq F]

open DHK.ReedMuller.LDE

/-- A surjection exists onto any nonempty finite type of no larger cardinality. -/
theorem exists_surjective_of_card_le {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (h : Fintype.card β ≤ Fintype.card α) : ∃ f : α → β, Function.Surjective f := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

omit [Field F] [DecidableEq F] in
@[simp] theorem card_addr (H : Finset F) (mv : ℕ) :
    Fintype.card (Cube.Addr H mv) = H.card ^ mv := by
  simp [Cube.Addr, DHK.ReedMuller.LDE.GridPoint]

omit [Field F] [DecidableEq F] in
/-- **Padding.**  A 3CNF over any finite variable type, with at least one clause and with both its
variable count and its clause count at most `|H|^{m_v}`, is carried into a cube-indexed 3CNF whose
satisfaction implies the original's, along an injective placement of the original variables at
cube addresses.

Clauses are repeated (the surjection `pad`) and surplus addresses become unused variables; neither
changes satisfaction, because `Sat` is a conjunction over clauses and the placement is injective. -/
theorem exists_cubeThreeCNF {V : Type} [Fintype V] (Φ : ThreeCNF V) [Nonempty Φ.Clause]
    (H : Finset F) (mv : ℕ)
    (hV : Fintype.card V ≤ H.card ^ mv) (hκ : Fintype.card Φ.Clause ≤ H.card ^ mv) :
    ∃ (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
      (polB : Fin 3 → Cube.Addr H mv → Bool) (loc : V → Cube.Addr H mv),
      Function.Injective loc ∧
      ∀ α : Cube.Addr H mv → Bool,
        (Cube.cubeCNF H mv lit polB).Sat α → Φ.Sat (fun x => α (loc x)) := by
  classical
  obtain ⟨e⟩ : Nonempty (V ↪ Cube.Addr H mv) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hV)
  obtain ⟨pad, hpad⟩ : ∃ f : Cube.Addr H mv → Φ.Clause, Function.Surjective f :=
    exists_surjective_of_card_le (by simpa using hκ)
  refine ⟨fun j y => e (Φ.lit j (pad y)), fun j y => Φ.pol j (pad y), e, e.injective, ?_⟩
  intro α hα c
  obtain ⟨y, rfl⟩ := hpad c
  exact hα y

/-- If `|V| ≤ |A|`, every injective placement `inputLoc` of the elements `inp i` of `V` (with `inp`
injective) extends to an embedding `e : V ↪ A` with `e (inp i) = inputLoc i`. -/
theorem exists_embedding_extending_of_card_le {I V A : Type} [Finite I] [Fintype V] [Fintype A]
    (inp : I → V) (hinp : Function.Injective inp) (inputLoc : I → A)
    (hinputLoc : Function.Injective inputLoc) (hcard : Fintype.card V ≤ Fintype.card A) :
    ∃ e : V ↪ A, ∀ i, e (inp i) = inputLoc i := by
  classical
  obtain ⟨e₀⟩ : Nonempty (V ↪ A) := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i => e₀ (inp i)) inputLoc (e₀.injective.comp hinp) hinputLoc
  exact ⟨e₀.trans σ.toEmbedding, hσ⟩

omit [Field F] [DecidableEq F] in
/-- `exists_cubeThreeCNF` with a prescribed injective placement `inputLoc` of the selected variables
`inp i`; it also gives the converse direction: every satisfying assignment of `Φ` extends to one of
the cube-indexed 3CNF that is `false` off the image of the placement. -/
theorem exists_cubeThreeCNF_of_placement {I V : Type} [Finite I] [Fintype V]
    (Φ : ThreeCNF V) [Nonempty Φ.Clause] (inp : I → V) (hinp : Function.Injective inp)
    (H : Finset F) (mv : ℕ) (inputLoc : I → Cube.Addr H mv)
    (hinputLoc : Function.Injective inputLoc)
    (hV : Fintype.card V ≤ H.card ^ mv) (hκ : Fintype.card Φ.Clause ≤ H.card ^ mv) :
    ∃ (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
      (polB : Fin 3 → Cube.Addr H mv → Bool) (loc : V → Cube.Addr H mv),
      Function.Injective loc ∧ (∀ i, loc (inp i) = inputLoc i) ∧
      (∀ α : Cube.Addr H mv → Bool,
        (Cube.cubeCNF H mv lit polB).Sat α → Φ.Sat (fun x => α (loc x))) ∧
      ∀ β : V → Bool, Φ.Sat β →
        ∃ α : Cube.Addr H mv → Bool,
          (∀ x, α (loc x) = β x) ∧
          (∀ w, (¬ ∃ x, loc x = w) → α w = false) ∧
          (Cube.cubeCNF H mv lit polB).Sat α := by
  classical
  obtain ⟨e, he⟩ := exists_embedding_extending_of_card_le inp hinp inputLoc hinputLoc
    (by simpa using hV)
  obtain ⟨pad, hpad⟩ : ∃ f : Cube.Addr H mv → Φ.Clause, Function.Surjective f :=
    exists_surjective_of_card_le (by simpa using hκ)
  refine ⟨fun j y => e (Φ.lit j (pad y)), fun j y => Φ.pol j (pad y), e,
    e.injective, he, ?_, ?_⟩
  · intro α hα c
    obtain ⟨y, rfl⟩ := hpad c
    exact hα y
  · intro β hβ
    let α : Cube.Addr H mv → Bool := Function.extend e β (fun _ => false)
    refine ⟨α, fun x => e.injective.extend_apply β (fun _ => false) x, ?_, ?_⟩
    · intro w hw
      exact Function.extend_apply' β (fun _ => false) w hw
    · intro y
      obtain ⟨j, hj⟩ := hβ (pad y)
      refine ⟨j, ?_⟩
      change α (e (Φ.lit j (pad y))) = Φ.pol j (pad y)
      rw [show α (e (Φ.lit j (pad y))) = β (Φ.lit j (pad y)) by
        exact e.injective.extend_apply β (fun _ => false) _]
      exact hj

end Padding


/-! ## 7. A non-degenerate `ArithCircuit`

The `Cube` material of §3 is assembled into an actual `ArithCircuit` with

* `Var = Clause = H^{m_v}` (`Cube.Addr`), `N = 4 m_v`, `m = 2N + 1 = 8 m_v + 1`,
* `h = 4 m_v (|H| − 1)`, `k = |H|`,

carrying a `Split` (`cubeCircuit.split`), so `ArithCircuit.exists_validProof_of_satisfying` is
non-vacuous on it (`cubeCircuit_exists_validProof`, and the fully concrete
`cubeCircuit_validProof_zero`).  `cubeCircuit_no_ambient_points` records that ambient indexing is
impossible here: no ambient identification `pts` obeying the unrestricted `wcoord_eval` exists,
because `m = 8 m_v + 1 ≠ 0`.

The one extra coordinate over the paper's `m = 2N` is the selector of `Split`: with `m = N + N`
exactly, `Split.block` would be a bijection and `mcoord sel` would have to be both `1` and some
`X t`. -/

section CubeCircuit

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open DHK.ReedMuller.LDE

variable {H : Finset F} {mv : ℕ}

/-- **The assignment slice.**  The variable addressed by `w ∈ H^{m_v}` is stored by the global
oracle in the first `m_v` coordinates of `F^{2N+1}`; the remaining coordinates (the certificate
slice and the selector) are set to `0`. -/
def padVarLoc (mv : ℕ) (w : Cube.Addr H mv) : Fin (4 * mv + 4 * mv + 1) → F :=
  fun i => if hi : (i : ℕ) < mv then (w ⟨i, hi⟩ : F) else 0

/-- **The padded assignment reader.**  On the first `m_v` coordinates it is `Cube.wcoord`, i.e. a
single variable of `F^N`; elsewhere it is `0`. -/
def padWcoord (mv : ℕ) (j : Fin 3) (i : Fin (4 * mv + 4 * mv + 1)) :
    MvPolynomial (Fin (4 * mv)) F :=
  if hi : (i : ℕ) < mv then Cube.wcoord mv j ⟨i, hi⟩ else 0

omit [Fintype F] [DecidableEq F] in
theorem totalDegree_padWcoord_le (mv : ℕ) (j : Fin 3) (i : Fin (4 * mv + 4 * mv + 1)) :
    (padWcoord (F := F) mv j i).totalDegree ≤ 1 := by
  unfold padWcoord
  by_cases hi : (i : ℕ) < mv
  · simp only [hi, ↓reduceDIte]; exact Cube.totalDegree_wcoord_le mv j _
  · simp [hi]

omit [Fintype F] [DecidableEq F] in
/-- **The padded reader recovers the placement of the `j`-th variable** — `ArithCircuit`'s
`wcoord_eval` with variable indexing. -/
theorem eval_padWcoord (c : Cube.Addr H mv) (v : Fin 3 → Cube.Addr H mv) (j : Fin 3) :
    (fun i => MvPolynomial.eval (Cube.cubePoint c v) (padWcoord (F := F) mv j i)) =
      padVarLoc mv (v j) := by
  funext i
  unfold padWcoord padVarLoc
  by_cases hi : (i : ℕ) < mv
  · simp only [hi, ↓reduceDIte]
    have := congrFun (Cube.eval_wcoord (F := F) c v j) ⟨(i : ℕ), hi⟩
    simpa using this
  · simp [hi]

omit [Fintype F] [DecidableEq F] in
/-- The placement is injective: a variable address is recoverable from where it is stored. -/
theorem injective_padVarLoc (mv : ℕ) :
    Function.Injective (padVarLoc (F := F) (H := H) mv) := by
  intro w w' hww'
  funext i
  have hlt : ((⟨(i : ℕ), by omega⟩ : Fin (4 * mv + 4 * mv + 1)) : ℕ) < mv := i.isLt
  have h := congrFun hww' (⟨(i : ℕ), by omega⟩ : Fin (4 * mv + 4 * mv + 1))
  unfold padVarLoc at h
  simp only [hlt, ↓reduceDIte] at h
  exact Subtype.ext (by simpa using h)

/-- **A non-degenerate `ArithCircuit`.**  The clause structure is an arbitrary cube-indexed 3CNF
(`lit`, `pol`); everything else is *constructed* from §3.  Its parameters are the Arora–Safra
ones: `Var = Clause = H^{m_v}`, `N = 4 m_v`, `m = 2N + 1`, `h = 4 m_v (|H| − 1)`, `k = |H|`. -/
def cubeCircuit (H : Finset F) (hH : H.Nonempty) (mv : ℕ)
    (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
    (pol : Fin 3 → Cube.Addr H mv → F) :
    ArithCircuit F (4 * mv + 4 * mv + 1) (4 * mv) (4 * mv * (H.card - 1)) H.card where
  Clause := Cube.Addr H mv
  clauseFintype := inferInstance
  Var := Cube.Addr H mv
  varFintype := inferInstance
  varDecEq := inferInstance
  varLoc := padVarLoc mv
  var := lit
  pol := pol
  H := H
  H_nonempty := hH
  H_card_le := le_rfl
  chiHat := Cube.chiHat H mv lit
  sHat := Cube.sHat H mv pol
  chiHat_degree := fun j => Cube.totalDegree_chiHat_le H mv lit j
  sHat_degree := fun j => Cube.totalDegree_sHat_le H mv pol j
  wcoord := padWcoord mv
  wcoord_degree := fun j i => totalDegree_padWcoord_le mv j i
  mcoord := Fin.lastCases 1 MvPolynomial.X
  mcoord_degree := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro t; simp
  points := Cube.cubePoint
  points_mem := fun c v i => Cube.cubePoint_mem c v i
  chiHat_eval_self := by
    intro c v j hv
    rw [Cube.eval_chiHat H mv lit c v j]; simp [hv]
  chiHat_eval_ne := by
    intro c v j hv
    rw [Cube.eval_chiHat H mv lit c v j]; simp [hv]
  sHat_eval := fun c v j => Cube.eval_sHat H mv pol c v j
  wcoord_eval := fun c v j => eval_padWcoord c v j


/-- **The placement equation turns the cube theorem into §B.2's `harith` shape.**

If flattened answer bit `(i,b)` is stored at the global point obtained by applying `ρᵢ` to its
local bit location, then evaluating the global oracle there is exactly evaluating
`ρᵢ.pullback P` at the local location.  Hence the valid-proof acceptance theorem above yields the
outer verifier's verdict on the decoded block polynomials. -/
theorem MIPVerifier.accept_of_validProof_of_blockPlacement
    {p aa r : ℕ} {Stmt Q : Type*} [Fintype Q]
    (V : MIPVerifier p Stmt Q r aa) (φ : Stmt) (R : RandTape r)
    (ρ : BlockProjection F (4 * mv + 4 * mv + 1) p)
    (bitLoc : Fin p → Fin aa → (Fin (4 * mv + 4 * mv + 1) → F))
    (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
    (polB : Fin 3 → Cube.Addr H mv → Bool) (inLoc : Fin (p * aa) → Cube.Addr H mv)
    (hplace : ∀ (i : Fin p) (b : Fin aa),
      padVarLoc mv (inLoc (finProdFinEquiv (i, b))) = ρ.rho i (bitLoc i b))
    (hcore : ∀ P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) F,
      (cubeCircuit H hH mv lit (fun j c => polVal (polB j c))).ValidProof P →
      V.decisionFunction φ R
        (fun z => boolOf (MvPolynomial.eval (padVarLoc mv (inLoc z)) P)) = true)
    (P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) F)
    (hP : (cubeCircuit H hH mv lit (fun j c => polVal (polB j c))).ValidProof P) :
    V.accept φ R (fun i b => boolOf (MvPolynomial.eval (bitLoc i b) (ρ.pullback i P))) = true := by
  let answers : Fin p → Answer aa :=
    fun i b => boolOf (MvPolynomial.eval (bitLoc i b) (ρ.pullback i P))
  have hbits : answerFlatten p aa answers =
      fun z => boolOf (MvPolynomial.eval (padVarLoc mv (inLoc z)) P) := by
    funext z
    obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective z
    rw [answerFlatten_apply]
    change boolOf (MvPolynomial.eval (bitLoc i b) (ρ.pullback i P)) =
      boolOf (MvPolynomial.eval (padVarLoc mv (inLoc (finProdFinEquiv (i, b)))) P)
    rw [ρ.eval_pullback, hplace]
  rw [← V.decisionFunction_apply φ R answers, hbits]
  exact hcore P hP

/-! ### The paper's block layout

One coordinate tags the prover and the remaining `u` coordinates address a bit of that prover's
answer.  The affine projection `ρᵢ` replaces the tag coordinate by prover `i`'s tag and leaves all
other coordinates unchanged. -/

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Place the original circuit inputs on their prover-tagged slices and every other Tseitin
variable on the slice of the extra tag `tagAll (Fin.last p)`.  The remaining `u` coordinates only
need to hold the whole Tseitin variable type (`|V| ≤ |H|^u`); no extra cube coordinate is
introduced.  As in `exists_cubeThreeCNF_of_placement`, satisfaction transfers in both
directions. -/
theorem exists_cubeThreeCNF_block_placement {V : Type} [Fintype V]
    {u p aa : ℕ} (Φ : ThreeCNF V) [Nonempty Φ.Clause]
    (inp : Fin (p * aa) → V) (hinp : Function.Injective inp)
    (H : Finset F) (tagAll : Fin (p + 1) ↪ H) (code : Fin aa ↪ Cube.Addr H u)
    (hV : Fintype.card V ≤ H.card ^ u) (hκ : Fintype.card Φ.Clause ≤ H.card ^ u) :
    let tag : Fin p → H := fun i => tagAll i.castSucc
    ∃ (lit : Fin 3 → Cube.Addr H (u + 1) → Cube.Addr H (u + 1))
      (polB : Fin 3 → Cube.Addr H (u + 1) → Bool)
      (loc : V → Cube.Addr H (u + 1)),
      Function.Injective loc ∧
      (∀ z, loc (inp z) = blockInputAddr tag code
        (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2) ∧
      (∀ v, (¬ ∃ z, inp z = v) → loc v 0 = tagAll (Fin.last p)) ∧
      (∀ α : Cube.Addr H (u + 1) → Bool,
        (Cube.cubeCNF H (u + 1) lit polB).Sat α → Φ.Sat (fun x => α (loc x))) ∧
      ∀ β : V → Bool, Φ.Sat β →
        ∃ α : Cube.Addr H (u + 1) → Bool,
          (∀ x, α (loc x) = β x) ∧
          (∀ w, (¬ ∃ x, loc x = w) → α w = false) ∧
          (Cube.cubeCNF H (u + 1) lit polB).Sat α := by
  classical
  dsimp only
  let tag : Fin p → H := fun i => tagAll i.castSucc
  have htag : Function.Injective tag := by
    intro i j hij
    exact Fin.castSucc_injective p (tagAll.injective hij)
  let inputLoc : Fin (p * aa) → Cube.Addr H (u + 1) := fun z =>
    blockInputAddr tag code (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
  have hinputLoc : Function.Injective inputLoc :=
    injective_blockInputAddr_flatten tag htag code code.injective
  have hVcard : Fintype.card V ≤ Fintype.card (Cube.Addr H u) := by
    simpa only [card_addr] using hV
  obtain ⟨aux⟩ : Nonempty (V ↪ Cube.Addr H u) :=
    Function.Embedding.nonempty_of_card_le hVcard
  let auxLoc : V → Cube.Addr H (u + 1) := fun v =>
    Fin.cases (tagAll (Fin.last p)) (aux v)
  have hauxLoc : Function.Injective auxLoc := by
    intro v w hvw
    apply aux.injective
    funext j
    exact congrFun hvw j.succ
  let loc : V → Cube.Addr H (u + 1) := Function.extend inp inputLoc auxLoc
  have hlocInput : ∀ z, loc (inp z) = inputLoc z :=
    fun z => hinp.extend_apply inputLoc auxLoc z
  have hlocAux : ∀ v, (¬ ∃ z, inp z = v) → loc v = auxLoc v := by
    intro v hv
    exact Function.extend_apply' inputLoc auxLoc v hv
  have hloc : Function.Injective loc := by
    intro v w hvw
    by_cases hv : ∃ z, inp z = v
    · obtain ⟨z, rfl⟩ := hv
      by_cases hw : ∃ z', inp z' = w
      · obtain ⟨z', rfl⟩ := hw
        exact congrArg inp (hinputLoc (by simpa only [hlocInput] using hvw))
      · have hhead := congrFun hvw 0
        rw [hlocInput, hlocAux w hw] at hhead
        have htagAux : tag (finProdFinEquiv.symm z).1 = tagAll (Fin.last p) := by
          simpa [inputLoc, auxLoc, blockInputAddr] using hhead
        exact False.elim (Fin.castSucc_ne_last (finProdFinEquiv.symm z).1
          (tagAll.injective htagAux))
    · by_cases hw : ∃ z', inp z' = w
      · obtain ⟨z', rfl⟩ := hw
        have hhead := congrFun hvw 0
        rw [hlocAux v hv, hlocInput] at hhead
        have htagAux : tagAll (Fin.last p) = tag (finProdFinEquiv.symm z').1 := by
          simpa [inputLoc, auxLoc, blockInputAddr] using hhead
        exact False.elim (Fin.castSucc_ne_last (finProdFinEquiv.symm z').1
          (tagAll.injective htagAux.symm))
      · exact hauxLoc (by simpa only [hlocAux v hv, hlocAux w hw] using hvw)
  have hHpos : 0 < H.card := by
    exact Finset.card_pos.mpr ⟨(tagAll 0 : F), (tagAll 0).property⟩
  have hVcube : Fintype.card V ≤ H.card ^ (u + 1) :=
    hV.trans (Nat.pow_le_pow_right hHpos (by omega))
  have hκcube : Fintype.card Φ.Clause ≤ H.card ^ (u + 1) :=
    hκ.trans (Nat.pow_le_pow_right hHpos (by omega))
  obtain ⟨lit, polB, loc', hloc', hlocEq, hsound, hcomplete⟩ :=
    exists_cubeThreeCNF_of_placement Φ (fun v : V => v) Function.injective_id
      H (u + 1) loc hloc hVcube hκcube
  have hloc'Eq : loc' = loc := by
    funext v
    exact hlocEq v
  subst loc'
  refine ⟨lit, polB, loc, hloc, ?_, ?_, hsound, hcomplete⟩
  · simpa only [inputLoc] using hlocInput
  · intro v hv
    rw [hlocAux v hv]
    rfl

/-- The local point at which a block polynomial stores bit `b`.  Its tag coordinate is zero;
`cubeBlockProjection` replaces it by the selected prover's tag. -/
def blockBitLoc {u aa : ℕ} (code : Fin aa → Cube.Addr H u) (b : Fin aa) :
    Fin (4 * (u + 1) + 4 * (u + 1) + 1) → F :=
  fun j =>
    if hj : (j : ℕ) < u + 1 then
      Fin.cases 0 (fun t => (code b t : F)) ⟨j, hj⟩
    else 0

/-- The canonical zero-padded tail word for one prover answer.  It depends only on that answer
and its question-independent bit placement. -/
def blockTailWord {u aa : ℕ} (code : Fin aa ↪ Cube.Addr H u) (x : Answer aa) :
    Cube.Addr H u → F :=
  Function.extend code (fun b => polVal (x b)) (fun _ => 0)

omit [Fintype F] in
/-- Fixing the head coordinate of a complete-grid interpolant leaves the interpolant of the
corresponding tail slice.  This is the restriction used by the honest block oracle. -/
theorem eval_gridInterpolation_cons {u : ℕ} (H : Finset F) (a : H)
    (v : Cube.Addr H (u + 1) → F) (w : Cube.Addr H u → F)
    (hv : ∀ z, v (Fin.cons a z) = w z) (x : Fin u → F) :
    MvPolynomial.eval (Fin.cons (a : F) x) (gridInterpolation H v) =
      MvPolynomial.eval x (gridInterpolation H w) := by
  classical
  unfold gridInterpolation
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_gridPointIndicator]
  let e : Cube.Addr H (u + 1) ≃ (H × Cube.Addr H u) :=
    { toFun := fun z => (z 0, fun i => z i.succ)
      invFun := fun z => Fin.cons z.1 z.2
      left_inv := by
        intro z
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · rfl
      right_inv := by
        rintro ⟨b, z⟩
        rfl }
  have heta : ∀ z : Cube.Addr H (u + 1),
      Fin.cons (z 0) (fun i => z i.succ) = z := by
    intro z
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  have hinj : Set.InjOn (id : F → F) (H : Set F) := by
    intro b _ c _ hbc
    exact hbc
  have ha : Polynomial.eval (a : F)
      (Lagrange.basis H id (a : F)) = 1 :=
    Lagrange.eval_basis_self hinj a.property
  calc
    (∑ z : Cube.Addr H (u + 1),
        v z * ∏ i : Fin (u + 1),
          Polynomial.eval (Fin.cons (a : F) x i)
            (Lagrange.basis H id (z i : F))) =
        ∑ q : H × Cube.Addr H u,
          v (Fin.cons q.1 q.2) *
            (Polynomial.eval (a : F)
              (Lagrange.basis H id (q.1 : F)) *
              ∏ i : Fin u,
                Polynomial.eval (x i)
                  (Lagrange.basis H id (q.2 i : F))) := by
      apply Fintype.sum_equiv e
      intro z
      dsimp [e]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [heta z]
    _ = ∑ q₁ : H, ∑ q₂ : Cube.Addr H u,
          v (Fin.cons q₁ q₂) *
            (Polynomial.eval (a : F)
              (Lagrange.basis H id (q₁ : F)) *
              ∏ i : Fin u,
                Polynomial.eval (x i)
                  (Lagrange.basis H id (q₂ i : F))) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ q₂ : Cube.Addr H u,
          w q₂ * ∏ i : Fin u,
            Polynomial.eval (x i)
              (Lagrange.basis H id (q₂ i : F)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q₂ hq₂
      rw [Finset.sum_eq_single a]
      · simp only [hv q₂, ha, one_mul]
      · intro q₁ _ hq₁a
        have hne : (q₁ : F) ≠ (a : F) := by
          intro hqa
          apply hq₁a
          exact Subtype.ext hqa
        have hz : Polynomial.eval (a : F)
            (Lagrange.basis H (id : F → F) (q₁ : F)) = 0 :=
          Lagrange.eval_basis_of_ne (F := F) (s := H) (v := (id : F → F))
            hne a.property
        simp only [hz, zero_mul, mul_zero]
      · intro ha'
        exact absurd (Finset.mem_univ a) ha'

/-- The canonical low-degree block polynomial attached to one prover answer.  It uses only the
tail coordinates of the global oracle; the tag, certificate, and selector coordinates are
absent. -/
def cubeBlockPolynomial {u aa : ℕ} (H : Finset F) (code : Fin aa ↪ Cube.Addr H u)
    (x : Answer aa) :
    MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1) + 1)) F :=
  MvPolynomial.rename (fun t : Fin u => ⟨t + 1, by omega⟩)
    (gridInterpolation H (blockTailWord code x))

omit [Fintype F] in
/-- The canonical block polynomial recovers every answer bit at its designated local point. -/
theorem eval_cubeBlockPolynomial_blockBitLoc {u aa : ℕ} (H : Finset F)
    (code : Fin aa ↪ Cube.Addr H u) (x : Answer aa) (b : Fin aa) :
    MvPolynomial.eval (blockBitLoc code b) (cubeBlockPolynomial H code x) = polVal (x b) := by
  rw [cubeBlockPolynomial, MvPolynomial.eval_rename]
  have hcomp : blockBitLoc code b ∘ (fun t : Fin u => (⟨t + 1, by omega⟩ :
      Fin (4 * (u + 1) + 4 * (u + 1) + 1))) = GridPoint.val (code b) := by
    funext t
    simp [blockBitLoc, GridPoint.val]
  rw [hcomp, eval_gridInterpolation]
  exact code.injective.extend_apply (fun b => polVal (x b)) (fun _ => 0) b

/-- The affine block projections: set coordinate zero to the prover tag, set the split selector
to zero, and preserve every other coordinate.  Because the selector is fixed to zero, pulling
back a glued oracle discards its certificate part (`cubeBlockProjection_pullback_glue`). -/
def cubeBlockProjection {u p : ℕ} (tag : Fin p → H) :
    BlockProjection F (4 * (u + 1) + 4 * (u + 1) + 1) p where
  coord i j :=
    if (j : ℕ) = 0 then MvPolynomial.C (tag i : F)
    else if j = Fin.last (4 * (u + 1) + 4 * (u + 1)) then 0
    else MvPolynomial.X j
  coord_degree := by
    intro i j
    split_ifs <;> simp

/-- Pulling a complete-grid assignment interpolant back to one tagged block gives the
corresponding tail interpolant as an equality of polynomials.  The strict field-size hypothesis
is exactly what turns equality of evaluations into equality in the finite-field polynomial ring. -/
theorem cubeBlockProjection_pullback_gridInterpolation {u p : ℕ} (H : Finset F)
    (tag : Fin p → H) (i : Fin p) (v : Cube.Addr H (u + 1) → F)
    (w : Cube.Addr H u → F) (hv : ∀ z, v (Fin.cons (tag i) z) = w z)
    (hfield : (u + 1) * (H.card - 1) < Fintype.card F) :
    (cubeBlockProjection tag).pullback i
        (MvPolynomial.rename
          (fun j : Fin (u + 1) =>
            (⟨j, by omega⟩ : Fin (4 * (u + 1) + 4 * (u + 1) + 1)))
          (gridInterpolation H v)) =
      MvPolynomial.rename
        (fun j : Fin u =>
          (⟨j + 1, by omega⟩ : Fin (4 * (u + 1) + 4 * (u + 1) + 1)))
        (gridInterpolation H w) := by
  classical
  let emb : Fin (u + 1) → Fin (4 * (u + 1) + 4 * (u + 1) + 1) :=
    fun j => ⟨j, by omega⟩
  let tailEmb : Fin u → Fin (4 * (u + 1) + 4 * (u + 1) + 1) :=
    fun j => ⟨j + 1, by omega⟩
  let P₀ : MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1) + 1)) F :=
    MvPolynomial.rename emb (gridInterpolation H v)
  let Q : MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1) + 1)) F :=
    MvPolynomial.rename tailEmb (gridInterpolation H w)
  have hP₀deg : P₀.totalDegree ≤ (u + 1) * (H.card - 1) := by
    exact (MvPolynomial.totalDegree_rename_le emb _).trans
      (totalDegree_gridInterpolation_le H v)
  have hpullDeg : ((cubeBlockProjection tag).pullback i P₀).totalDegree ≤
      (u + 1) * (H.card - 1) :=
    ((cubeBlockProjection tag).totalDegree_pullback_le i P₀).trans hP₀deg
  have hQdeg : Q.totalDegree ≤ (u + 1) * (H.card - 1) := by
    refine (MvPolynomial.totalDegree_rename_le tailEmb _).trans ?_
    exact (totalDegree_gridInterpolation_le H w).trans (by nlinarith)
  have heval : ∀ x : Fin (4 * (u + 1) + 4 * (u + 1) + 1) → F,
      MvPolynomial.eval x ((cubeBlockProjection tag).pullback i P₀) =
        MvPolynomial.eval x Q := by
    intro x
    rw [(cubeBlockProjection tag).eval_pullback]
    simp only [P₀, Q, MvPolynomial.eval_rename]
    have hrho : (cubeBlockProjection tag).rho i x ∘ emb =
        Fin.cons (tag i : F) (fun j : Fin u => x (tailEmb j)) := by
      funext j
      refine Fin.cases ?_ (fun t => ?_) j
      · simp [BlockProjection.rho, cubeBlockProjection, emb]
      · have hsel :
            (⟨t + 1, by omega⟩ : Fin (4 * (u + 1) + 4 * (u + 1) + 1)) ≠
              Fin.last (4 * (u + 1) + 4 * (u + 1)) := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_last] at this
          omega
        simp [BlockProjection.rho, cubeBlockProjection, emb, tailEmb, hsel]
    rw [hrho]
    exact eval_gridInterpolation_cons H (tag i) v w hv (fun j => x (tailEmb j))
  let R : MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1) + 1)) F :=
    (cubeBlockProjection tag).pullback i P₀ - Q
  have hRdeg : ∀ j, R.degreeOf j < Fintype.card F := by
    intro j
    exact (MvPolynomial.degreeOf_sub_le j _ _).trans_lt
      (max_lt
        ((MvPolynomial.degreeOf_le_totalDegree _ j).trans_lt (hpullDeg.trans_lt hfield))
        ((MvPolynomial.degreeOf_le_totalDegree _ j).trans_lt (hQdeg.trans_lt hfield)))
  have hRzero : R = 0 :=
    MvPolynomial.eq_zero_of_eval_zero_at_prod_finset R
      (fun _ : Fin (4 * (u + 1) + 4 * (u + 1) + 1) => Finset.univ)
      (by simpa using hRdeg)
      (fun x _ => by simp [R, heval x])
  have hsub : (cubeBlockProjection tag).pullback i P₀ - Q = 0 := by
    simpa only [R] using hRzero
  simpa only [P₀, Q, emb, tailEmb] using sub_eq_zero.mp hsub

omit [Fintype F] [DecidableEq F] in
/-- The block projection sends each local bit location to its global tagged cube placement. -/
theorem cubeBlockProjection_bitLoc {u p aa : ℕ} (tag : Fin p → H)
    (code : Fin aa → Cube.Addr H u) (i : Fin p) (b : Fin aa) :
    padVarLoc (u + 1) (blockInputAddr tag code i b) =
      (cubeBlockProjection tag).rho i (blockBitLoc code b) := by
  funext j
  simp only [padVarLoc, BlockProjection.rho, cubeBlockProjection]
  by_cases hj : (j : ℕ) < u + 1
  · simp only [hj, dite_true]
    by_cases h0 : (j : ℕ) = 0
    · have hj0 : j = 0 := Fin.ext h0
      subst j
      simp [blockInputAddr]
    · have hj0 : j ≠ 0 := fun h => h0 (congrArg Fin.val h)
      obtain ⟨t, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      have ht : (t : ℕ) < u := by simpa using hj
      have hsel : t.succ ≠ Fin.last (4 * (u + 1) + 4 * (u + 1)) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_last] at hv
        omega
      simp [blockInputAddr, blockBitLoc, ht, hsel]
  · simp only [hj, dite_false]
    have h0 : (j : ℕ) ≠ 0 := by omega
    by_cases hsel : j = Fin.last (4 * (u + 1) + 4 * (u + 1))
    · simp [hsel]
    · simp [h0, hsel, blockBitLoc, hj]


/-- **The cube instance is split-encoded.**  The selector is the last coordinate of `F^{2N+1}`, the
certificate block the first `2N`; the assignment readers vanish on the selector because it is not
among the first `m_v` coordinates. -/
def cubeCircuit.split (H : Finset F) (hH : H.Nonempty) (mv : ℕ)
    (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
    (pol : Fin 3 → Cube.Addr H mv → F) :
    (cubeCircuit H hH mv lit pol).Split where
  sel := Fin.last (4 * mv + 4 * mv)
  block := Fin.castSucc
  wcoord_sel := by
    intro j
    show padWcoord (F := F) mv j (Fin.last (4 * mv + 4 * mv)) = 0
    have hi : ¬ ((Fin.last (4 * mv + 4 * mv) : Fin (4 * mv + 4 * mv + 1)) : ℕ) < mv := by
      simp only [Fin.val_last]; omega
    simp only [padWcoord, hi, ↓reduceDIte]
  mcoord_sel := by simp [cubeCircuit]
  mcoord_block := by intro t; simp [cubeCircuit]

/-- The block projection fixes the split selector to zero, so pulling back the glued oracle
recovers the original assignment oracle exactly. -/
theorem cubeBlockProjection_pullback_glue {u p : ℕ} (H : Finset F) (hH : H.Nonempty)
    (tag : Fin p → H)
    (lit : Fin 3 → Cube.Addr H (u + 1) → Cube.Addr H (u + 1))
    (pol : Fin 3 → Cube.Addr H (u + 1) → F)
    (i : Fin p)
    (P₀ : MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1) + 1)) F)
    (M : MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1))) F) :
    (cubeBlockProjection tag).pullback i
        ((cubeCircuit.split H hH (u + 1) lit pol).glue P₀ M) =
      (cubeBlockProjection tag).pullback i P₀ := by
  simp [BlockProjection.pullback, ArithCircuit.Split.glue, cubeCircuit.split,
    cubeBlockProjection, MvPolynomial.bind₁_X_right]

/-- Embed an input-preserving 3CNF into the honest block-placed cube proof. -/
theorem exists_cubeCircuit_block_harith_honest_of_threeCNF {u p aa : ℕ} [NeZero (p * aa)]
    (g : Answer (p * aa) → Bool) {W : ℕ} (Φ : ThreeCNF (Fin W))
    [Nonempty Φ.Clause] (inp : Fin (p * aa) → Fin W) (hinp : Function.Injective inp)
    (hsound : ∀ α, Φ.Sat α → g (fun i => α (inp i)) = true)
    (hcomplete : ∀ x, g x = true → ∃ α, (∀ i, α (inp i) = x i) ∧ Φ.Sat α)
    (H : Finset F) (hH : H.Nonempty) (tagAll : Fin (p + 1) ↪ H)
    (code : Fin aa ↪ Cube.Addr H u)
    (hW : W ≤ H.card ^ u) (hκ : Fintype.card Φ.Clause ≤ H.card ^ u)
    (hfield : (u + 1) * (H.card - 1) < Fintype.card F) :
    let tag : Fin p → H := fun i => tagAll i.castSucc
    ∃ (lit : Fin 3 → Cube.Addr H (u + 1) → Cube.Addr H (u + 1))
      (polB : Fin 3 → Cube.Addr H (u + 1) → Bool),
      (∀ P : MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1) + 1)) F,
        (cubeCircuit H hH (u + 1) lit (fun j c => polVal (polB j c))).ValidProof P →
        g (answerFlatten p aa fun i b =>
          boolOf (MvPolynomial.eval (blockBitLoc code b)
            ((cubeBlockProjection tag).pullback i P))) = true) ∧
      ∀ answers : Fin p → Answer aa,
        g (answerFlatten p aa answers) = true →
        ∃ P : MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1) + 1)) F,
          P.totalDegree ≤ 6 * (4 * (u + 1) * (H.card - 1)) + 1 ∧
          (cubeCircuit H hH (u + 1) lit
            (fun j c => polVal (polB j c))).ValidProof P ∧
          ∀ i, (cubeBlockProjection tag).pullback i P =
            cubeBlockPolynomial H code (answers i) := by
  classical
  dsimp only
  let tag : Fin p → H := fun i => tagAll i.castSucc
  obtain ⟨lit, polB, loc, hloc, hlocInput, hlocAux, hcubeSound, hcubeComplete⟩ :=
    exists_cubeThreeCNF_block_placement (F := F) Φ inp hinp H tagAll code
      (by simpa using hW) hκ
  refine ⟨lit, polB, ?_, ?_⟩
  · intro P hP
    let alpha : Cube.Addr H (u + 1) → Bool := fun w =>
      boolOf (MvPolynomial.eval (padVarLoc (u + 1) w) P)
    have hcube : (Cube.cubeCNF H (u + 1) lit polB).Sat alpha := by
      intro c
      obtain ⟨j, hj⟩ :=
        (cubeCircuit H hH (u + 1) lit
          (fun j c => polVal (polB j c))).satisfies_of_validProof P hP c
      refine ⟨j, ?_⟩
      have hb := congrArg boolOf hj
      change boolOf (MvPolynomial.eval (padVarLoc (u + 1) (lit j c)) P) = polB j c
      simpa [cubeCircuit] using hb
    have hg : g (fun z => alpha (loc (inp z))) = true :=
      hsound _ (hcubeSound alpha hcube)
    have hbits : answerFlatten p aa (fun i b =>
        boolOf (MvPolynomial.eval (blockBitLoc code b)
          ((cubeBlockProjection tag).pullback i P))) =
        fun z => alpha (loc (inp z)) := by
      funext z
      obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective z
      rw [answerFlatten_apply, (cubeBlockProjection tag).eval_pullback,
        ← cubeBlockProjection_bitLoc]
      simp only [alpha, hlocInput, tag]
      simp
    rwa [hbits]
  · intro answers hg
    obtain ⟨beta, hbetaInput, hbetaSat⟩ := hcomplete (answerFlatten p aa answers) hg
    obtain ⟨alpha, halphaLoc, halphaZero, halphaSat⟩ := hcubeComplete beta hbetaSat
    let alphaF : Cube.Addr H (u + 1) → F := fun z => polVal (alpha z)
    have hslice : ∀ (i : Fin p) (z : Cube.Addr H u),
        alphaF (Fin.cons (tag i) z) = blockTailWord code (answers i) z := by
      intro i z
      by_cases hz : ∃ b, code b = z
      · obtain ⟨b, rfl⟩ := hz
        let q : Fin (p * aa) := finProdFinEquiv (i, b)
        have hq : finProdFinEquiv.symm q = (i, b) :=
          finProdFinEquiv.symm_apply_apply (i, b)
        have hplace : loc (inp q) = Fin.cons (tag i) (code b) := by
          have hinput : loc (inp q) = blockInputAddr tag code i b := by
            simpa only [tag, hq] using hlocInput q
          refine hinput.trans ?_
          funext j
          refine Fin.cases ?_ (fun t => ?_) j <;> rfl
        calc
          alphaF (Fin.cons (tag i) (code b)) = polVal (alpha (loc (inp q))) := by
            simp only [alphaF, hplace]
          _ = polVal (beta (inp q)) := congrArg polVal (halphaLoc (inp q))
          _ = polVal ((answerFlatten p aa answers) q) :=
            congrArg polVal (hbetaInput q)
          _ = polVal (answers i b) := by simp [q, answerFlatten_apply]
          _ = blockTailWord code (answers i) (code b) := by
            symm
            exact code.injective.extend_apply (fun b => polVal (answers i b))
              (fun _ => 0) b
      · have hnotLoc : ¬ ∃ v, loc v = Fin.cons (tag i) z := by
          rintro ⟨v, hv⟩
          by_cases hvinp : ∃ q, inp q = v
          · obtain ⟨q, rfl⟩ := hvinp
            let ib := finProdFinEquiv.symm q
            have htail : code ib.2 = z := by
              funext t
              have ht := congrFun ((hlocInput q).symm.trans hv) t.succ
              simpa [ib, blockInputAddr, tag] using ht
            exact hz ⟨ib.2, htail⟩
          · have hhead : tagAll (Fin.last p) = tag i := by
              calc
                tagAll (Fin.last p) = loc v 0 := (hlocAux v hvinp).symm
                _ = tag i := congrFun hv 0
            have hbad : Fin.last p = i.castSucc := tagAll.injective hhead
            exact Fin.castSucc_ne_last i hbad.symm
        rw [show alphaF (Fin.cons (tag i) z) = 0 by
          simp [alphaF, polVal, halphaZero _ hnotLoc]]
        symm
        exact Function.extend_apply' (fun b => polVal (answers i b)) (fun _ => 0) z hz
    let emb : Fin (u + 1) → Fin (4 * (u + 1) + 4 * (u + 1) + 1) :=
      fun j => ⟨j, by omega⟩
    let P₀ : MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1) + 1)) F :=
      MvPolynomial.rename emb (gridInterpolation H alphaF)
    have hP₀deg : P₀.totalDegree ≤ (u + 1) * (H.card - 1) := by
      exact (MvPolynomial.totalDegree_rename_le emb _).trans
        (totalDegree_gridInterpolation_le H alphaF)
    have heval : ∀ w : Cube.Addr H (u + 1),
        MvPolynomial.eval (padVarLoc (u + 1) w) P₀ = alphaF w := by
      intro w
      simp only [P₀, MvPolynomial.eval_rename]
      have hcomp : padVarLoc (u + 1) w ∘ emb = GridPoint.val w := by
        funext j
        have hj : (j : ℕ) < u + 1 := j.isLt
        simp [padVarLoc, emb, GridPoint.val, hj]
      rw [hcomp, eval_gridInterpolation]
    have hpull : ∀ i, (cubeBlockProjection tag).pullback i P₀ =
        cubeBlockPolynomial H code (answers i) := by
      intro i
      simpa only [P₀, emb, cubeBlockPolynomial] using
        cubeBlockProjection_pullback_gridInterpolation H tag i alphaF
          (blockTailWord code (answers i)) (hslice i) hfield
    have hsat : ∀ c : Cube.Addr H (u + 1), ∃ j : Fin 3,
        MvPolynomial.eval (padVarLoc (u + 1) (lit j c)) P₀ = polVal (polB j c) := by
      intro c
      obtain ⟨j, hj⟩ := halphaSat c
      refine ⟨j, ?_⟩
      rw [heval]
      exact congrArg polVal hj
    let C := cubeCircuit H hH (u + 1) lit (fun j c => polVal (polB j c))
    let S := cubeCircuit.split H hH (u + 1) lit (fun j c => polVal (polB j c))
    obtain ⟨M, hMdeg, horigin, hgraph⟩ := C.exists_certificate P₀ hP₀deg
      (fun a ha => Cube.exists_cubePoint a ha) hsat
    have hmax : max (4 * (u + 1) * (H.card - 1))
        ((u + 1) * (H.card - 1)) = 4 * (u + 1) * (H.card - 1) :=
      max_eq_left (by nlinarith)
    rw [hmax] at hMdeg
    let P := S.glue P₀ M
    have hPdeg : P.totalDegree ≤ 6 * (4 * (u + 1) * (H.card - 1)) + 1 := by
      apply S.totalDegree_glue_le P₀ M
      · exact hP₀deg.trans (by nlinarith)
      · exact hMdeg
    have hP : C.ValidProof P := by
      constructor
      · intro a
        rw [ArithCircuit.originPoly, PCP.ABSSW.zeroGridOriginSubstitute_eval,
          show C.certPoly P = M by exact S.certPoly_glue P₀ M]
        exact horigin a
      · intro a
        have hgPoly : C.gPoly P = C.gPoly P₀ := by
          unfold ArithCircuit.gPoly
          congr 1
          funext j
          exact S.assignPoly_glue P₀ M j
        rw [ArithCircuit.graphPoly, PCP.ABSSW.zeroGridGraphDifference_eval,
          show C.certPoly P = M by exact S.certPoly_glue P₀ M, hgPoly, sub_eq_zero]
        exact hgraph a
    refine ⟨P, hPdeg, hP, ?_⟩
    intro i
    rw [show P = (cubeCircuit.split H hH (u + 1) lit
      (fun j c => polVal (polB j c))).glue P₀ M by rfl,
      cubeBlockProjection_pullback_glue, hpull]


/-- The cube instance has a positive number of oracle variables: `m = 8 m_v + 1 ≠ 0`. -/
theorem cubeCircuit_m_ne_zero (mv : ℕ) : 4 * mv + 4 * mv + 1 ≠ 0 := by omega

/-- The cube instance has a positive `N`, as soon as `m_v ≥ 1`. -/
theorem cubeCircuit_N_ne_zero {mv : ℕ} (hmv : 0 < mv) : 4 * mv ≠ 0 := by omega

/-- The cube instance has at least one clause. -/
theorem cubeCircuit_nonempty_clause (H : Finset F) (hH : H.Nonempty) (mv : ℕ)
    (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
    (pol : Fin 3 → Cube.Addr H mv → F) :
    Nonempty (cubeCircuit H hH mv lit pol).Clause :=
  ⟨fun _ => ⟨hH.choose, hH.choose_spec⟩⟩

/-- The clause count is `|H|^{m_v} ≥ 1`. -/
theorem cubeCircuit_card_clause_pos (H : Finset F) (hH : H.Nonempty) (mv : ℕ)
    (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
    (pol : Fin 3 → Cube.Addr H mv → F) :
    0 < Fintype.card (cubeCircuit H hH mv lit pol).Clause := by
  have := cubeCircuit_nonempty_clause H hH mv lit pol
  exact Fintype.card_pos

/-- The clause count, explicitly. -/
theorem cubeCircuit_card_clause (H : Finset F) (hH : H.Nonempty) (mv : ℕ)
    (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
    (pol : Fin 3 → Cube.Addr H mv → F) :
    Fintype.card (cubeCircuit H hH mv lit pol).Clause = H.card ^ mv :=
  card_addr H mv

/-- **Ambient indexing is impossible on the cube instance.**
`ArithCircuit.eq_zero_of_split_of_ambient` says an ambient identification obeying `points_mem` and
the unrestricted `wcoord_eval` forces `m = 0`.  The cube
instance has `m = 8 m_v + 1 ≠ 0` and a `Split`, so no such ambient identification exists, while
variable indexing is satisfied. -/
theorem cubeCircuit_no_ambient_points (H : Finset F) (hH : H.Nonempty) (mv : ℕ)
    (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
    (pol : Fin 3 → Cube.Addr H mv → F) :
    ¬ ∃ pts : (Fin 3 → (Fin (4 * mv + 4 * mv + 1) → F)) → (Fin (4 * mv) → F),
        (∀ v i, pts v i ∈ (cubeCircuit H hH mv lit pol).H) ∧
        ∀ (v : Fin 3 → (Fin (4 * mv + 4 * mv + 1) → F)) (j : Fin 3),
          (fun i => MvPolynomial.eval (pts v)
            ((cubeCircuit H hH mv lit pol).wcoord j i)) = v j := by
  rintro ⟨pts, hmem, hw⟩
  have := ArithCircuit.eq_zero_of_split_of_ambient _
    (cubeCircuit.split H hH mv lit pol) pts hmem hw
  exact cubeCircuit_m_ne_zero mv this.1

/-! ### The concrete soundness numerator -/

/-- For an honest assignment interpolated at degree `d₀ ≤ m_v(k-1)`, the padding theorem produces
degree `6 max (4m_v(k-1)) d₀ + 1`; with that degree, the soundness numerator `errorDegree` of the
cube instance is at most `150 (m_v + 1) k²`, quadratic in the cube size bound `k`. -/
theorem cubeCircuit_errorDegree_le (mv k d₀ : ℕ) (hk : 0 < k)
    (hd₀ : d₀ ≤ mv * (k - 1)) :
    errorDegree (4 * mv * (k - 1))
        (6 * max (4 * mv * (k - 1)) d₀ + 1) k ≤
      150 * (mv + 1) * k ^ 2 := by
  unfold errorDegree
  have hd₀h : d₀ ≤ 4 * mv * (k - 1) := by
    calc
      d₀ ≤ mv * (k - 1) := hd₀
      _ ≤ 4 * mv * (k - 1) := by nlinarith
  rw [max_eq_left hd₀h]
  have hhD : 4 * mv * (k - 1) ≤ 6 * (4 * mv * (k - 1)) + 1 := by omega
  rw [max_eq_right hhD]
  have hkpred : k - 1 ≤ k := Nat.sub_le k 1
  calc
    6 * (6 * (4 * mv * (k - 1)) + 1) * k
        ≤ 6 * (6 * (4 * mv * k) + 1) * k := by
          gcongr
    _ ≤ 150 * (mv + 1) * k ^ 2 := by nlinarith

/-! ### `exists_validProof_of_satisfying` is non-vacuous here -/

/-- **The padding step, on the cube instance.**  `hcover` is `Cube.exists_cubePoint` and the
`Split` is `cubeCircuit.split`, so the only remaining hypothesis is that the
oracle's assignment satisfies every clause. -/
theorem cubeCircuit_exists_validProof (H : Finset F) (hH : H.Nonempty) (mv : ℕ)
    (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
    (pol : Fin 3 → Cube.Addr H mv → F) {d : ℕ}
    (P₀ : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) F) (hdeg : P₀.totalDegree ≤ d)
    (hsat : ∀ c : Cube.Addr H mv, ∃ j : Fin 3,
      MvPolynomial.eval (padVarLoc mv (lit j c)) P₀ = pol j c) :
    ∃ P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) F,
      P.totalDegree ≤ 6 * max (4 * mv * (H.card - 1)) d + 1 ∧
      (∀ j : Fin 3, (cubeCircuit H hH mv lit pol).assignPoly P j =
        (cubeCircuit H hH mv lit pol).assignPoly P₀ j) ∧
      (cubeCircuit H hH mv lit pol).ValidProof P :=
  ArithCircuit.exists_validProof_of_satisfying _ (cubeCircuit.split H hH mv lit pol) P₀ hdeg
    (fun a ha => Cube.exists_cubePoint a ha) hsat

/-- **The honest cube oracle.**  A satisfying assignment on `H^{m_v}` is interpolated on that
cube, renamed into the assignment slice of the global oracle, and then padded by Corollary 2.10's
certificate construction.  The resulting valid proof has degree at most `6 · 4m_v(|H|-1) + 1`. -/
theorem cubeCircuit_exists_validProof_of_assignment
    (H : Finset F) (hH : H.Nonempty) (mv : ℕ)
    (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
    (pol : Fin 3 → Cube.Addr H mv → F)
    (α : Cube.Addr H mv → F)
    (hsat : ∀ c : Cube.Addr H mv, ∃ j : Fin 3, α (lit j c) = pol j c) :
    ∃ P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) F,
      P.totalDegree ≤ 6 * (4 * mv * (H.card - 1)) + 1 ∧
      (cubeCircuit H hH mv lit pol).ValidProof P := by
  let emb : Fin mv → Fin (4 * mv + 4 * mv + 1) :=
    fun i => ⟨i, by omega⟩
  let P₀ : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) F :=
    MvPolynomial.rename emb (gridInterpolation H α)
  have hdeg : P₀.totalDegree ≤ mv * (H.card - 1) := by
    exact (MvPolynomial.totalDegree_rename_le emb _).trans
      (totalDegree_gridInterpolation_le H α)
  have heval : ∀ w : Cube.Addr H mv,
      MvPolynomial.eval (padVarLoc mv w) P₀ = α w := by
    intro w
    simp only [P₀, MvPolynomial.eval_rename]
    have hcomp : padVarLoc mv w ∘ emb = GridPoint.val w := by
      funext i
      simp [padVarLoc, emb, GridPoint.val]
    rw [hcomp, eval_gridInterpolation]
  obtain ⟨P, hPdeg, -, hP⟩ :=
    cubeCircuit_exists_validProof H hH mv lit pol P₀ hdeg
      (fun c => (hsat c).imp fun j hj => (heval (lit j c)).trans hj)
  refine ⟨P, ?_, hP⟩
  calc
    P.totalDegree ≤ 6 * max (4 * mv * (H.card - 1)) (mv * (H.card - 1)) + 1 := hPdeg
    _ = 6 * (4 * mv * (H.card - 1)) + 1 := by
      rw [max_eq_left]
      nlinarith

/-- **A valid proof on the cube instance.**  With all polarities `0` and the zero oracle, the
assignment satisfies every clause, so the padding step produces an oracle that `circuitVerifier`
accepts on every random string: `ValidProof` is inhabited on an instance with `m`, `N` and the
clause count all positive. -/
theorem cubeCircuit_validProof_zero (H : Finset F) (hH : H.Nonempty) (mv : ℕ)
    (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv) :
    ∃ P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) F,
      (cubeCircuit H hH mv lit (fun _ _ => 0)).ValidProof P := by
  obtain ⟨P, -, -, hP⟩ :=
    cubeCircuit_exists_validProof H hH mv lit (fun _ _ => (0 : F)) (d := 0) 0 (by simp)
      (fun c => ⟨0, by simp⟩)
  exact ⟨P, hP⟩

/-- **Non-degeneracy of `cubeCircuit`, in one statement.**  For a nonempty cube and `m_v ≥ 1` the
instance `cubeCircuit` has

* a positive oracle dimension `m = 8 m_v + 1`,
* a positive `N = 4 m_v`,
* a positive number of clauses (`|H|^{m_v}`),
* a `Split`, so `exists_validProof_of_satisfying` applies, and an oracle it produces,
* no ambient identification with an unrestricted `wcoord_eval`.

Compare `ArithCircuit.eq_zero_of_split_of_ambient`: with ambient indexing the first, second and
last of these could not hold together. -/
theorem cubeCircuit_nondegenerate (H : Finset F) (hH : H.Nonempty) {mv : ℕ} (hmv : 0 < mv)
    (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv) :
    (4 * mv + 4 * mv + 1 ≠ 0) ∧ (4 * mv ≠ 0) ∧
      0 < Fintype.card (cubeCircuit H hH mv lit (fun _ _ => (0 : F))).Clause ∧
      Nonempty ((cubeCircuit H hH mv lit (fun _ _ => (0 : F))).Split) ∧
      (∃ P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) F,
        (cubeCircuit H hH mv lit (fun _ _ => (0 : F))).ValidProof P) ∧
      ¬ ∃ pts : (Fin 3 → (Fin (4 * mv + 4 * mv + 1) → F)) → (Fin (4 * mv) → F),
          (∀ v i, pts v i ∈ (cubeCircuit H hH mv lit (fun _ _ => (0 : F))).H) ∧
          ∀ (v : Fin 3 → (Fin (4 * mv + 4 * mv + 1) → F)) (j : Fin 3),
            (fun i => MvPolynomial.eval (pts v)
              ((cubeCircuit H hH mv lit (fun _ _ => (0 : F))).wcoord j i)) = v j :=
  ⟨cubeCircuit_m_ne_zero mv, cubeCircuit_N_ne_zero hmv,
    cubeCircuit_card_clause_pos H hH mv lit _,
    ⟨cubeCircuit.split H hH mv lit _⟩,
    cubeCircuit_validProof_zero H hH mv lit,
    cubeCircuit_no_ambient_points H hH mv lit _⟩

end CubeCircuit

/-! ## Summary

* **The clause-coordinate interface.**  `ArithCircuit` carries `Var`, `varFintype`, `varDecEq`,
  `varLoc : Var → (Fin m → F)`, `var : Fin 3 → Clause → Var`,
  `points : Clause → (Fin 3 → Var) → (Fin N → F)` and
  `wcoord_eval : ∀ c v j, (fun i => eval (points c v) (wcoord j i)) = varLoc (v j)`, exactly as
  `algebraicClausePoly_eq_zero_iff` is stated.  §7's `cubeCircuit` is an instance:
  `Var = Clause = H^{m_v}`, `N = 4 m_v`, `m = 2N + 1 = 8 m_v + 1` (the assignment is stored in the
  first `m_v` coordinates and the certificate in the first `2N`, on the slices where the last
  coordinate, the `Split` selector, is `0` and `1` respectively), `h = 4 m_v (|H| − 1)`,
  `k = |H|`.  `cubeCircuit.split` is its `Split`, and `cubeCircuit_validProof_zero` produces a
  `ValidProof` oracle, so `exists_validProof_of_satisfying` is non-vacuous.
* **Placement for `harith`.**  `exists_cubeThreeCNF_of_placement` preserves the prescribed Tseitin
  input locations; `blockInputAddr`, `blockBitLoc`, and `cubeBlockProjection` construct the tagged
  block layout; `cubeBlockProjection_bitLoc` proves the placement equation; and
  `exists_cubeCircuit_block_harith_honest_of_threeCNF` concludes that the decoded tuple makes the outer
  decision function accept whenever `j` is a `ValidProof` for the constructed statement.
-/

end

end AroraSafra
end
end PCP.HarshaSudan
