import Hardness.BhangaleKhot.Poly.Target
import Hardness.BhangaleKhot.SplitMult.Defs

/-!
# The GMR Max-Acyclic-Subgraph map on encodings: the arithmetic core

`coreMult C Q` is the polynomial-time part of Bhangale–Khot §5, the reduction of
Guruswami–Manokaran–Raghavendra (GMR08, *Beating the random ordering is hard*, Figure 2) from
Unique Games to Maximum Acyclic Subgraph, written as plain `ℕ` arithmetic on a
`UniqueGames.DKKMS.MultWeightedGame` `Q`. Every gadget-dependent quantity is a field of a record
`C : Consts` of **constants** of the reduction (the gadget size `m`, the alphabet `L`, the size
`K` of the per-edge-pair seed space, the precision factor `P`, and three constant tables).
`Hardness.BhangaleKhot.GMR.GadgetQ` instantiates `C` from a rational GMR gadget; this file and the
polynomial-time proof (`Hardness.BhangaleKhot.GMR.FP`) never look inside the tables.

## Numbering

* Constraints `c < nE · nE · K` are `c = (e₁ · nE + e₂) · K + r`: an ordered pair of edges of `Q`
  and a seed index `r < K` (which the numbering `eK` of `GadgetQ` decodes into an `H`-edge `p`
  and the per-coordinate seeds `ω`).
* Vertices `v < nB · m^L` are `v = Σ_{i<L} y_i m^i + m^L · b` (`finProdFinEquiv` after
  `finFunctionFinEquiv`): a `B`-vertex `b` of `Q` and a point `y ∈ [m]^L`.
* Slot `s ∈ {0, 1}` of constraint `c` is the vertex `(right e_s, i ↦ zt ((2 r + s) L + π_{e_s}(i)))`,
  where `π_e(i)` is the first `A`-label accepted against `B`-label `i` on `e` (`permN`, a
  `List.filter … |>.headD` search; on unique games it equals `firstA` of
  `Hardness.BhangaleKhot.Poly.UGView`).
* The multiplicity of `c` is the floor
  `⌊N · mult e₁ · mult e₂ · cnum r / (M · marg(u) · cden r)⌋` when `e₁, e₂` share their left
  endpoint `u` (and `0` otherwise), with `M = Σ mult`, `marg(u) = Σ_{left e = u} mult e`, and the
  precision `N = P · nC + 1`: the rounding (`Rounding.roundMult`) of the exact rational weight.
-/

namespace Hardness.BhangaleKhot.Poly.Apps.MAS

open UniqueGames.DKKMS BhangaleKhot.Poly

/-- **The constants of the reduction.**  `zt` is the coordinate table read at
`(2 r + s) L + j`; `cnum r / cden r` is the gadget part of the weight of seed `r`. -/
structure Consts where
  /-- the gadget size -/
  m : ℕ
  /-- the alphabet size of the unique game -/
  L : ℕ
  /-- the number of seeds per edge pair -/
  K : ℕ
  /-- the precision factor: `N = P · nC + 1` -/
  P : ℕ
  /-- the coordinate table -/
  zt : ℕ → ℕ
  /-- numerators of the seed weights -/
  cnum : ℕ → ℕ
  /-- denominators of the seed weights -/
  cden : ℕ → ℕ
  zt_lt : ∀ x, zt x < m

variable (C : Consts) (Q : MultWeightedGame)

namespace Consts

theorem m_pos : 0 < C.m := lt_of_le_of_lt (Nat.zero_le _) (C.zt_lt 0)

end Consts

/-! ### Reading `Q` at natural-number indices -/

/-- The constraint table at a natural-number edge index (`false` out of range). -/
def accN (e σ j : ℕ) : Bool := if h : e < Q.nE then accNat Q ⟨e, h⟩ σ j else false

/-- `leftIdx` at a natural-number edge index (`0` out of range). -/
def leftN (e : ℕ) : ℕ := if h : e < Q.nE then Q.leftIdx ⟨e, h⟩ else 0

/-- `rightIdx` at a natural-number edge index (`0` out of range). -/
def rightN (e : ℕ) : ℕ := if h : e < Q.nE then Q.rightIdx ⟨e, h⟩ else 0

/-- `mult` at a natural-number edge index (`0` out of range). -/
def multN (e : ℕ) : ℕ := if h : e < Q.nE then Q.mult ⟨e, h⟩ else 0

theorem rightN_lt (e : ℕ) : rightN Q e < Q.nB := by
  unfold rightN
  split
  · exact Q.rightIdx_lt _
  · exact Q.nB_pos

/-- The first `A`-label accepted against `B`-label `j` on edge `e` (`sA` if none). -/
def permN (e j : ℕ) : ℕ := ((List.range Q.sA).filter (fun σ => accN Q e σ j)).headD Q.sA

/-- `x` if `x < L`, else `0`. -/
def clampL (L x : ℕ) : ℕ := if x < L then x else 0

/-- The total multiplicity `M = Σ mult`. -/
def totalN : ℕ := ∑ e ∈ Finset.range Q.nE, multN Q e

/-- The left-marginal multiplicity `marg(u) = Σ_{left e = u} mult e`. -/
def margN (u : ℕ) : ℕ := ∑ e ∈ Finset.range Q.nE, if leftN Q e = u then multN Q e else 0

/-! ### Constraint numbering -/

/-- The number of constraints, `nE · nE · K`. -/
def nCN : ℕ := Q.nE * Q.nE * C.K

/-- The first edge of constraint `c`. -/
def e1Of (c : ℕ) : ℕ := c / C.K / Q.nE
/-- The second edge of constraint `c`. -/
def e2Of (c : ℕ) : ℕ := c / C.K % Q.nE
/-- The seed index of constraint `c`. -/
def rOf (c : ℕ) : ℕ := c % C.K

/-- The edge of slot `s` of constraint `c`. -/
def edgeS (c s : ℕ) : ℕ := if s = 1 then e2Of C Q c else e1Of C Q c

/-- Coordinate `i` of the point in slot `s` of constraint `c`. -/
def coord (c s i : ℕ) : Fin C.m :=
  ⟨C.zt ((2 * rOf C c + s) * C.L + clampL C.L (permN Q (edgeS C Q c s) i)), C.zt_lt _⟩

/-- The vertex in slot `s` of constraint `c`. -/
def vert (c s : ℕ) : ℕ :=
  (finProdFinEquiv ((⟨rightN Q (edgeS C Q c s), rightN_lt Q _⟩ : Fin Q.nB),
    finFunctionFinEquiv (fun i : Fin C.L => coord C Q c s i)) : Fin (Q.nB * C.m ^ C.L))

theorem vert_lt (c s : ℕ) : vert C Q c s < Q.nB * C.m ^ C.L := Fin.is_lt _

/-- The precision `N = P · nC + 1`. -/
def precN : ℕ := C.P * nCN C Q + 1

/-- The multiplicity of constraint `c`:
`⌊N · mult e₁ · mult e₂ · cnum r / (M · marg(u) · cden r)⌋` if `e₁`, `e₂` share their left endpoint
`u`, and `0` otherwise. -/
def cmultN (c : ℕ) : ℕ :=
  if leftN Q (e1Of C Q c) = leftN Q (e2Of C Q c) then
    precN C Q * multN Q (e1Of C Q c) * multN Q (e2Of C Q c) * C.cnum (rOf C c)
      / (totalN Q * margN Q (leftN Q (e1Of C Q c)) * C.cden (rOf C c))
  else 0

/-! ### The output -/

theorem nV_pos : 0 < Q.nB * C.m ^ C.L := Nat.mul_pos Q.nB_pos (pow_pos C.m_pos _)

/-- The output instance, given positive total multiplicity: the weighted digraph (2-ary tuple
instance) on `nB · m^L` vertices whose constraints `c` join `vert c 0` to `vert c 1` with
multiplicity `cmultN c`. -/
def core (h : 0 < ∑ c : Fin (nCN C Q), cmultN C Q c) : WeightedTupleInstance where
  nV := Q.nB * C.m ^ C.L
  vmult := fun _ => 1
  nC := nCN C Q
  k := 2
  tup := fun c j => vert C Q c j
  lab := fun _ _ => 0
  cmult := fun c => cmultN C Q c
  tup_lt := fun c j => vert_lt C Q c j
  vtotal_pos := by
    have := nV_pos C Q
    simpa using this
  ctotal_pos := h

/-- **The GMR map on encoded games** (arithmetic core): `core C Q` when the total multiplicity is
positive, and `WeightedTupleInstance.trivial 2` otherwise. -/
def coreMult : WeightedTupleInstance :=
  if h : 0 < ∑ c : Fin (nCN C Q), cmultN C Q c then core C Q h else WeightedTupleInstance.trivial 2

end Hardness.BhangaleKhot.Poly.Apps.MAS
