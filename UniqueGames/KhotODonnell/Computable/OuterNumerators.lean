import UniqueGames.KhotODonnell.Computable.CubeWords
import UniqueGames.KhotODonnell.Computable.Blowup
import UniqueGames.KhotODonnell.Computable.RationalWeights
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import Mathlib.Data.Rat.Floor

namespace UniqueGames.KhotODonnell.RamMult

open scoped BigOperators
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DKKMS
open ComputableBlowup

/-- **The weight numerator**: what the enumeration accumulates. -/
def weightNumN {R D : ℕ} (qn qd : ℕ) (G : LongCodeOuter R D) [DecidableEq G.V]
    (a b : KOVertex G) : ℕ :=
  ∑ u : G.U, ∑ k : Fin D, ∑ k' : Fin D,
    if G.edgeVertex u k = a.1 ∧ G.edgeVertex u k' = b.1 then
      koNumOf qn qd R (diffCount (gatherCube (G.edgePerm u k) a.2)
        (gatherCube (G.edgePerm u k') b.2) 0)
    else 0

/-- **The diagonal numerator**: the same with the vertex test replaced by self-equality and one
extra sum over the cube. -/
def diagNumN {R D : ℕ} (qn qd : ℕ) (G : LongCodeOuter R D) [DecidableEq G.V] : ℕ :=
  ∑ u : G.U, ∑ k : Fin D, ∑ k' : Fin D,
    if G.edgeVertex u k = G.edgeVertex u k' then
      ∑ z : Boolean.Cube.Ω (Fin R),
        koNumOf qn qd R (diffCount (gatherCube (G.edgePerm u k) z)
          (gatherCube (G.edgePerm u k') z) 0)
    else 0

/-- Each outer edge stores its right endpoint and its encoded permutation. -/
abbrev OuterEdge := ℕ × List Bool

abbrev encOuterEdges : List OuterEdge ↪ List Bool :=
  encList (encPair encNat encBits)

/-- Write the mathematical outer game in the order used by the table reader. -/
def outerEdgeTable {R D : ℕ} (G : LongCodeOuter R D)
    (eU : G.U ≃ Fin (Fintype.card G.U)) (eV : G.V ≃ Fin (Fintype.card G.V)) :
    List OuterEdge :=
  List.ofFn fun i : Fin (Fintype.card G.U * D) =>
    let (u, slot) := finProdFinEquiv.symm i
    (eV (G.edgeVertex (eU.symm u) slot),
      unaryVec fun j => (G.edgePerm (eU.symm u) slot j).val)

/-- The edge slots for a left vertex are consecutive in the table. -/
def outerEdgeAt (table : List OuterEdge) (degree vertex slot : ℕ) : OuterEdge :=
  table.getD (vertex * degree + slot) (0, [])

theorem outerEdgeAt_outerEdgeTable {R D : ℕ} (G : LongCodeOuter R D)
    (eU : G.U ≃ Fin (Fintype.card G.U)) (eV : G.V ≃ Fin (Fintype.card G.V))
    (u : Fin (Fintype.card G.U)) (i : Fin D) :
    outerEdgeAt (outerEdgeTable G eU eV) D u i =
    ((eV (G.edgeVertex (eU.symm u) i)).val,
      unaryVec fun j => (G.edgePerm (eU.symm u) i j).val) := by
  let k : Fin (Fintype.card G.U * D) := finProdFinEquiv (u, i)
  have hk : u.val * D + i.val = k.val := by
    simp only [k, finProdFinEquiv_apply_val]
    ring
  unfold outerEdgeAt outerEdgeTable
  rw [hk, List.getD_eq_getElem _ _ (by simpa using k.isLt), List.getElem_ofFn]
  have hinv : finProdFinEquiv.symm k = (u, i) := Equiv.symm_apply_apply _ _
  simp only [hinv]

theorem outerEdgeAt_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {table : A → List OuterEdge} {degree vertex slot : A → ℕ}
    (ht : ComputableInPolyTime table input encOuterEdges)
    (hd : ComputableInPolyTime degree input encUnary)
    (hu : ComputableInPolyTime vertex input encUnary)
    (hs : ComputableInPolyTime slot input encUnary) :
    ComputableInPolyTime (fun a => outerEdgeAt (table a) (degree a) (vertex a) (slot a))
      input (encPair encNat encBits) := by
  have hi := unary_add' (unary_mul' hu hd) hs
  exact optionGetDWithInput (getElem? ht hi) (const (0, []))

/-- Sum over a left vertex and two ordered slots incident to it. -/
def outerPairSum (vertices degree : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ u ∈ Finset.range vertices, ∑ i ∈ Finset.range degree, ∑ j ∈ Finset.range degree, f u i j

theorem outerPairSum_eq_sum (n d : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    outerPairSum n d f = ∑ u : Fin n, ∑ i : Fin d, ∑ j : Fin d, f u i j := by
  unfold outerPairSum
  rw [← Fin.sum_univ_eq_sum_range (fun u =>
    ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, f u i j) n]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range d, f u i j) d]
  exact Finset.sum_congr rfl fun i _ => (Fin.sum_univ_eq_sum_range (f u i) d).symm

theorem outerPairSum_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {vertices degree : A → ℕ} {f : A → ℕ → ℕ → ℕ → ℕ}
    (hn : ComputableInPolyTime vertices input encUnary)
    (hd : ComputableInPolyTime degree input encUnary)
    (hf : ComputableInPolyTime (fun p : ((A × ℕ) × ℕ) × ℕ =>
      f p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair input encUnary) encUnary) encUnary) encNat) :
    ComputableInPolyTime (fun a => outerPairSum (vertices a) (degree a) (f a)) input encNat := by
  let row := encPair input encUnary
  let cell := encPair row encUnary
  have hrow := hd.comp (fst input encUnary)
  have hcell := hrow.comp (fst row encUnary)
  have hinner : ComputableInPolyTime (fun p : (A × ℕ) × ℕ =>
      ∑ j ∈ Finset.range (degree p.1.1), f p.1.1 p.1.2 p.2 j) cell encNat :=
    binarySumRange_computableInPolyTime (input := cell)
      (n := fun p => degree p.1.1)
      (f := fun (p : (A × ℕ) × ℕ) j => f p.1.1 p.1.2 p.2 j) hcell hf
  have hmiddle : ComputableInPolyTime (fun p : A × ℕ =>
      ∑ i ∈ Finset.range (degree p.1), ∑ j ∈ Finset.range (degree p.1), f p.1 p.2 i j)
      row encNat :=
    binarySumRange_computableInPolyTime (input := row)
      (n := fun p => degree p.1)
      (f := fun (p : A × ℕ) i => ∑ j ∈ Finset.range (degree p.1), f p.1 p.2 i j) hrow hinner
  exact binarySumRange_computableInPolyTime hn
    (f := fun a u => ∑ i ∈ Finset.range (degree a), ∑ j ∈ Finset.range (degree a), f a u i j)
    hmiddle

/-- For one pair of slots, gather the cube words and add the kernel numerator if the endpoints
match the prescribed right vertices. -/
def outerWeightTerm (qn qd R : ℕ) (left right : OuterEdge) (x y : List Bool)
    (a b : ℕ) : ℕ :=
  if left.1 = a ∧ right.1 = b then
    koKernelWordNum qn qd R (gatherCubeWord R left.2 x) (gatherCubeWord R right.2 y)
  else 0

theorem outerWeightTerm_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {R a b : A → ℕ} {left right : A → OuterEdge} {x y : A → List Bool} (qn qd : ℕ)
    (hR : ComputableInPolyTime R input encUnary)
    (hl : ComputableInPolyTime left input (encPair encNat encBits))
    (hr : ComputableInPolyTime right input (encPair encNat encBits))
    (hx : ComputableInPolyTime x input encBits)
    (hy : ComputableInPolyTime y input encBits)
    (ha : ComputableInPolyTime a input encNat)
    (hb : ComputableInPolyTime b input encNat) :
    ComputableInPolyTime (fun p => outerWeightTerm qn qd (R p) (left p) (right p) (x p) (y p)
      (a p) (b p)) input encNat := by
  have hmatch := bool_and' (hl.fst'.beq ha) (hr.fst'.beq hb)
  have hweight := koKernelWordNum_computableInPolyTime qn qd hR
    (gatherCubeWord_computableInPolyTime hR hl.snd' hx)
    (gatherCubeWord_computableInPolyTime hR hr.snd' hy)
  apply (hmatch.ite' hweight (const 0)).of_enc_eq
  intro p
  simp [outerWeightTerm]

/-- The unnormalized edge numerator read from a flat outer-edge table. -/
def outerWeightNum (qn qd R vertices degree : ℕ) (table : List OuterEdge)
    (a b : ℕ) (x y : List Bool) : ℕ :=
  outerPairSum vertices degree fun u i j =>
    outerWeightTerm qn qd R (outerEdgeAt table degree u i) (outerEdgeAt table degree u j) x y a b

theorem outerWeightNum_outerEdgeTable {R D : ℕ} (qn qd : ℕ)
    (G : LongCodeOuter R D) [DecidableEq G.V]
    (eU : G.U ≃ Fin (Fintype.card G.U)) (eV : G.V ≃ Fin (Fintype.card G.V))
    (a b : KOVertex G) :
    outerWeightNum qn qd R (Fintype.card G.U) D (outerEdgeTable G eU eV)
      (eV a.1) (eV b.1) (List.ofFn a.2) (List.ofFn b.2) = weightNumN qn qd G a b := by
  unfold outerWeightNum weightNumN
  rw [outerPairSum_eq_sum]
  refine (Finset.sum_congr rfl fun u _ => ?_).trans (eU.symm.sum_comp _)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [outerEdgeAt_outerEdgeTable, outerWeightTerm, Fin.val_inj, eV.injective.eq_iff,
    gatherCubeWord_encode, koKernelWordNum_encode]

theorem outerWeightNum_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {R vertices degree a b : A → ℕ} {table : A → List OuterEdge} {x y : A → List Bool}
    (qn qd : ℕ) (hR : ComputableInPolyTime R input encUnary)
    (hn : ComputableInPolyTime vertices input encUnary)
    (hd : ComputableInPolyTime degree input encUnary)
    (ht : ComputableInPolyTime table input encOuterEdges)
    (ha : ComputableInPolyTime a input encNat) (hb : ComputableInPolyTime b input encNat)
    (hx : ComputableInPolyTime x input encBits) (hy : ComputableInPolyTime y input encBits) :
    ComputableInPolyTime (fun p => outerWeightNum qn qd (R p) (vertices p) (degree p)
      (table p) (a p) (b p) (x p) (y p)) input encNat := by
  let row := encPair input encUnary
  let cell := encPair row encUnary
  have hp := fst cell encUnary
  have hrow := (fst row encUnary).comp hp
  have hsrc := (fst input encUnary).comp hrow
  have hu := (snd input encUnary).comp hrow
  have hi := (snd row encUnary).comp hp
  have hj := snd cell encUnary
  exact outerPairSum_computableInPolyTime hn hd
    (f := fun p u i j => outerWeightTerm qn qd (R p)
      (outerEdgeAt (table p) (degree p) u i) (outerEdgeAt (table p) (degree p) u j)
      (x p) (y p) (a p) (b p))
    (outerWeightTerm_computableInPolyTime qn qd (hR.comp hsrc)
      (outerEdgeAt_computableInPolyTime (ht.comp hsrc) (hd.comp hsrc) hu hi)
      (outerEdgeAt_computableInPolyTime (ht.comp hsrc) (hd.comp hsrc) hu hj)
      (hx.comp hsrc) (hy.comp hsrc) (ha.comp hsrc) (hb.comp hsrc))

/-- For a pair of slots with the same right endpoint, sum over their common cube word. -/
def outerDiagonalTerm (qn qd R cubeCount : ℕ) (left right : OuterEdge) : ℕ :=
  if left.1 = right.1 then
    ∑ z ∈ Finset.range cubeCount,
      let word := Cslib.BitString.lowBits R z
      koKernelWordNum qn qd R (gatherCubeWord R left.2 word) (gatherCubeWord R right.2 word)
  else 0

theorem outerDiagonalTerm_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {R cubeCount : A → ℕ} {left right : A → OuterEdge} (qn qd : ℕ)
    (hR : ComputableInPolyTime R input encUnary)
    (hc : ComputableInPolyTime cubeCount input encUnary)
    (hl : ComputableInPolyTime left input (encPair encNat encBits))
    (hr : ComputableInPolyTime right input (encPair encNat encBits)) :
    ComputableInPolyTime
      (fun p => outerDiagonalTerm qn qd (R p) (cubeCount p) (left p) (right p)) input encNat := by
  have hp := fst input encUnary
  have hz := snd input encUnary
  have hb := (id' (encIn := encUnary)).polyBounded
  have hbinary := ComputableInO.unaryToNat.computableInPolyTime hb hb
  have hword := bitsLow (hR.comp hp) (hbinary.comp hz)
  have hkernel := koKernelWordNum_computableInPolyTime qn qd (hR.comp hp)
    (gatherCubeWord_computableInPolyTime (hR.comp hp) (hl.snd'.comp hp) hword)
    (gatherCubeWord_computableInPolyTime (hR.comp hp) (hr.snd'.comp hp) hword)
  have hsum := binarySumRange_computableInPolyTime hc
    (f := fun p z => koKernelWordNum qn qd (R p)
      (gatherCubeWord (R p) (left p).2 (Cslib.BitString.lowBits (R p) z))
      (gatherCubeWord (R p) (right p).2 (Cslib.BitString.lowBits (R p) z))) hkernel
  apply ((hl.fst'.beq hr.fst').ite' hsum (const 0)).of_enc_eq
  intro p
  simp [outerDiagonalTerm]

/-- The unnormalized diagonal mass read from the outer-edge table. -/
def outerDiagNum (qn qd R vertices degree cubeCount : ℕ) (table : List OuterEdge) : ℕ :=
  outerPairSum vertices degree fun u i j =>
    outerDiagonalTerm qn qd R cubeCount (outerEdgeAt table degree u i) (outerEdgeAt table degree u j)

theorem sum_lowBits_cube (R : ℕ) (f : Boolean.Cube.Ω (Fin R) → ℕ) :
    (∑ z ∈ Finset.range (2 ^ R), f (natToBits R z)) = ∑ z, f z := by
  have hinj : Function.Injective (fun z : Fin (2 ^ R) => natToBits R z) := by
    intro x y h
    apply Fin.ext
    exact natToBits_injOn R (by simpa using x.isLt) (by simpa using y.isLt) h
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by simp⟩
  let e : Fin (2 ^ R) ≃ Boolean.Cube.Ω (Fin R) := Equiv.ofBijective _ hbij
  exact (Fin.sum_univ_eq_sum_range (fun z => f (natToBits R z)) (2 ^ R)).symm.trans
    (e.sum_comp f)

theorem lowBits_eq_cubeWord (R z : ℕ) :
    Cslib.BitString.lowBits R z = List.ofFn (natToBits R z) := by
  apply List.ext_getElem <;> simp [Cslib.BitString.lowBits, natToBits]

theorem outerDiagNum_outerEdgeTable {R D : ℕ} (qn qd : ℕ)
    (G : LongCodeOuter R D) [DecidableEq G.V]
    (eU : G.U ≃ Fin (Fintype.card G.U)) (eV : G.V ≃ Fin (Fintype.card G.V)) :
    outerDiagNum qn qd R (Fintype.card G.U) D (2 ^ R) (outerEdgeTable G eU eV) =
      diagNumN qn qd G := by
  unfold outerDiagNum diagNumN
  rw [outerPairSum_eq_sum]
  refine (Finset.sum_congr rfl fun u _ => ?_).trans (eU.symm.sum_comp _)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [outerEdgeAt_outerEdgeTable, outerDiagonalTerm, Fin.val_inj, eV.injective.eq_iff,
    lowBits_eq_cubeWord, gatherCubeWord_encode, koKernelWordNum_encode]
  rw [sum_lowBits_cube R (fun z =>
    koNumOf qn qd R (diffCount (gatherCube (G.edgePerm (eU.symm u) i) z)
      (gatherCube (G.edgePerm (eU.symm u) j) z) 0))]

theorem outerDiagNum_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {R vertices degree cubeCount : A → ℕ} {table : A → List OuterEdge}
    (qn qd : ℕ) (hR : ComputableInPolyTime R input encUnary)
    (hn : ComputableInPolyTime vertices input encUnary)
    (hd : ComputableInPolyTime degree input encUnary)
    (hc : ComputableInPolyTime cubeCount input encUnary)
    (ht : ComputableInPolyTime table input encOuterEdges) :
    ComputableInPolyTime
      (fun p => outerDiagNum qn qd (R p) (vertices p) (degree p) (cubeCount p) (table p))
      input encNat := by
  let row := encPair input encUnary
  let cell := encPair row encUnary
  have hp := fst cell encUnary
  have hrow := (fst row encUnary).comp hp
  have hsrc := (fst input encUnary).comp hrow
  have hu := (snd input encUnary).comp hrow
  have hi := (snd row encUnary).comp hp
  have hj := snd cell encUnary
  exact outerPairSum_computableInPolyTime hn hd
    (f := fun p u i j => outerDiagonalTerm qn qd (R p) (cubeCount p)
      (outerEdgeAt (table p) (degree p) u i) (outerEdgeAt (table p) (degree p) u j))
    (outerDiagonalTerm_computableInPolyTime qn qd (hR.comp hsrc) (hc.comp hsrc)
      (outerEdgeAt_computableInPolyTime (ht.comp hsrc) (hd.comp hsrc) hu hi)
      (outerEdgeAt_computableInPolyTime (ht.comp hsrc) (hd.comp hsrc) hu hj))

/-- The rounded, diagonal-free multiplicity computed from the encoded outer table. -/
def outerMultiplicity (qn qd R vertices degree cubeCount L : ℕ) (table : List OuterEdge)
    (a b : ℕ) (x y : List Bool) : ℕ :=
  if a = b ∧ x = y then 0
  else
    roundedMultiplicity (outerWeightNum qn qd R vertices degree table a b x y)
      (outerDiagNum qn qd R vertices degree cubeCount table)
      (koDenOf qd R * (vertices * (degree * degree))) L

theorem outerMultiplicity_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {R vertices degree cubeCount L a b : A → ℕ} {table : A → List OuterEdge}
    {x y : A → List Bool} (qn qd : ℕ)
    (hR : ComputableInPolyTime R input encUnary)
    (hn : ComputableInPolyTime vertices input encUnary)
    (hd : ComputableInPolyTime degree input encUnary)
    (hc : ComputableInPolyTime cubeCount input encUnary)
    (hL : ComputableInPolyTime L input encUnary)
    (ht : ComputableInPolyTime table input encOuterEdges)
    (ha : ComputableInPolyTime a input encNat) (hb : ComputableInPolyTime b input encNat)
    (hx : ComputableInPolyTime x input encBits) (hy : ComputableInPolyTime y input encBits) :
    ComputableInPolyTime (fun p => outerMultiplicity qn qd (R p) (vertices p) (degree p)
      (cubeCount p) (L p) (table p) (a p) (b p) (x p) (y p)) input encNat := by
  have hw := outerWeightNum_computableInPolyTime qn qd hR hn hd ht ha hb hx hy
  have hdiag := outerDiagNum_computableInPolyTime qn qd hR hn hd hc ht
  have hnorm := unary_mul' hn (unary_mul' hd hd)
  have hu := (id' (encIn := encUnary)).polyBounded
  have hbinary := ComputableInO.unaryToNat.computableInPolyTime hu hu
  have htotal := binary_mul.comp (((koDenOf_computableInPolyTime qd).comp hR).prod
    (hbinary.comp hnorm))
  have hround := roundedMultiplicity_computableInPolyTime hw hdiag htotal hL
  apply ((bool_and' (ha.beq hb) (hx.beq hy)).ite' (const 0) hround).of_enc_eq
  intro p
  simp [outerMultiplicity]

theorem roundedMultiplicity_eq_natFloor (edge diagonal total L : ℕ) (h : diagonal < total) :
    roundedMultiplicity edge diagonal total L =
      ⌊((edge : ℚ) / total) / (1 - (diagonal : ℚ) / total) * 2 ^ L⌋₊ := by
  have htotal : (total : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt h)
  have hsub : ((total - diagonal : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.sub_ne_zero_of_lt h)
  have heq : ((edge : ℚ) / total) / (1 - (diagonal : ℚ) / total) * 2 ^ L =
      ((edge * 2 ^ L : ℕ) : ℚ) / ((total - diagonal : ℕ) : ℚ) := by
    rw [Nat.cast_sub h.le] at hsub
    push_cast [Nat.cast_sub h.le]
    field_simp
    <;> ring
  rw [heq, Rat.natFloor_natCast_div_natCast]
  rfl

/-! ### 3.5 Collapsing the cube sums

The sample space is `G.U × (Fin D)² × (Ω × Ω)`, so a naive enumeration is `|U| · D² · 4^R`
iterations.  It need not be: `permCube π` is a **bijection** of the cube, so the constraint
`permCube π_k x = a.2` *determines* `x`, and the two cube sums in `koWeightQ` collapse to a single
point.  What is left is `|U| · D²` iterations whose body reads the cube point
`gatherCube π_k a.2 = fun i => a.2 (π_k i)` — a gather through the permutation table, which is
exactly one extra indirection in the coordinate loop and needs no scratch block.

The diagonal mass collapses one step less far: after `∑_a`, the vertex halves force
`v_k = v_{k'}` and both cube points become gathers of a *common* `z`, which still ranges over the
cube.  So `koDiagMassQ` is `|U| · D² · 2^R` iterations — the `2^R` is a constant of the reduction,
fixed by `ε` before the instance. -/


/-- The bit of a gather, at a natural-number coordinate. -/
lemma cubeBit_gatherCube {R : ℕ} (π : Equiv.Perm (Fin R)) (z : Boolean.Cube.Ω (Fin R)) {i : ℕ}
    (h : i < R) : cubeBit (gatherCube π z) i = cubeBit z ((π ⟨i, h⟩ : Fin R) : ℕ) := by
  unfold cubeBit gatherCube
  rw [dite_eq_left_of_eq_true (eq_true h),
    dite_eq_left_of_eq_true (eq_true (π ⟨i, h⟩).isLt)]

/-- **`permCube` is a bijection**, so its constraint determines the source point. -/
lemma permCubeC_eq_iff {R : ℕ} (π : Equiv.Perm (Fin R)) (x z : Boolean.Cube.Ω (Fin R)) :
    permCubeC π x = z ↔ x = gatherCube π z := by
  constructor
  · intro h
    funext j
    have hj := congrFun h (π j)
    simpa [permCubeC, gatherCube] using hj
  · intro h
    subst h
    funext i
    simp [permCubeC, gatherCube]

/-- Unfolding a sum over the sample space into four nested sums. -/
lemma sum_KOSampleQ {R D : ℕ} (G : LongCodeOuter R D) (F : KOSample G → ℚ) :
    ∑ s : KOSample G, F s
      = ∑ u : G.U, ∑ k : Fin D, ∑ k' : Fin D, ∑ x : Boolean.Cube.Ω (Fin R), ∑ y : Boolean.Cube.Ω (Fin R),
          F (u, (k, k'), (x, y)) := by
  simp [Fintype.sum_prod_type]

/-- A double sum against a determined pair. -/
lemma sum_pair_ite {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : Prop) [Decidable P] (gx : α) (gy : β) (f : α → β → ℚ) :
    (∑ x : α, ∑ y : β, if P ∧ (x = gx ∧ y = gy) then f x y else 0)
      = if P then f gx gy else 0 := by
  by_cases hP : P
  · simp [hP, ite_and, Finset.sum_ite_eq']
  · simp [hP]

/-- **The weight, with the cube sums collapsed.** -/
theorem koWeightQ_collapse {R D : ℕ} (q : ℚ) (G : LongCodeOuter R D) [DecidableEq G.V]
    (a b : KOVertex G) :
    koWeightQ q G a b
      = (∑ u : G.U, ∑ k : Fin D, ∑ k' : Fin D,
          if G.edgeVertex u k = a.1 ∧ G.edgeVertex u k' = b.1 then
            koKernelQ q (gatherCube (G.edgePerm u k) a.2) (gatherCube (G.edgePerm u k') b.2)
          else 0) / koNormQ G := by
  classical
  rw [koWeightQ]
  congr 1
  rw [sum_KOSampleQ]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun k' _ => ?_
  have hcond : ∀ x y : Boolean.Cube.Ω (Fin R),
      (koSampleEndsC G (u, (k, k'), (x, y)) = (a, b))
        ↔ ((G.edgeVertex u k = a.1 ∧ G.edgeVertex u k' = b.1)
             ∧ (x = gatherCube (G.edgePerm u k) a.2
                 ∧ y = gatherCube (G.edgePerm u k') b.2)) := by
    intro x y
    rw [koSampleEndsC, Prod.mk.injEq, Prod.ext_iff, Prod.ext_iff]
    simp only [permCubeC_eq_iff]
    tauto
  have hstep : (∑ x : Boolean.Cube.Ω (Fin R), ∑ y : Boolean.Cube.Ω (Fin R),
        if koSampleEndsC G (u, (k, k'), (x, y)) = (a, b)
          then koKernelQ q x y else 0)
      = ∑ x : Boolean.Cube.Ω (Fin R), ∑ y : Boolean.Cube.Ω (Fin R),
        if ((G.edgeVertex u k = a.1 ∧ G.edgeVertex u k' = b.1)
              ∧ (x = gatherCube (G.edgePerm u k) a.2
                  ∧ y = gatherCube (G.edgePerm u k') b.2))
          then koKernelQ q x y else 0 :=
    Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => if_congr (hcond x y) rfl rfl
  rw [hstep, sum_pair_ite]

/-- Summing an indicator over the graph vertices leaves a cube sum. -/
lemma sum_vertex_diag {V : Type*} [Fintype V] [DecidableEq V] {R : ℕ} (v1 v2 : V)
    (K : Boolean.Cube.Ω (Fin R) → ℚ) :
    (∑ a : V × Boolean.Cube.Ω (Fin R), if v1 = a.1 ∧ v2 = a.1 then K a.2 else 0)
      = if v1 = v2 then ∑ z : Boolean.Cube.Ω (Fin R), K z else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  have hinner : ∀ v : V, (∑ z : Boolean.Cube.Ω (Fin R), if v1 = v ∧ v2 = v then K z else 0)
      = if v1 = v ∧ v2 = v then ∑ z : Boolean.Cube.Ω (Fin R), K z else 0 := by
    intro v
    by_cases h : v1 = v ∧ v2 = v <;> simp [h]
  rw [Finset.sum_congr rfl fun v _ => hinner v]
  by_cases h : v1 = v2
  · subst h
    rw [ite_eq_left rfl]
    have : ∀ v : V, (v1 = v ∧ v1 = v) ↔ v1 = v := by intro v; tauto
    rw [Finset.sum_congr rfl fun v _ =>
      if_congr (this v) rfl rfl]
    simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact absurd (h1.trans h2.symm) h

/-- **The diagonal mass, with the vertex sum collapsed.** -/
theorem koDiagMassQ_collapse {R D : ℕ} (q : ℚ) (G : LongCodeOuter R D) [DecidableEq G.V] :
    koDiagMassQ q G
      = (∑ u : G.U, ∑ k : Fin D, ∑ k' : Fin D,
          if G.edgeVertex u k = G.edgeVertex u k' then
            ∑ z : Boolean.Cube.Ω (Fin R),
              koKernelQ q (gatherCube (G.edgePerm u k) z) (gatherCube (G.edgePerm u k') z)
          else 0) / koNormQ G := by
  classical
  rw [koDiagMassQ]
  rw [Finset.sum_congr rfl fun a _ => koWeightQ_collapse q G a a, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  exact sum_vertex_diag (G.edgeVertex u k) (G.edgeVertex u k')
    (fun z => koKernelQ q (gatherCube (G.edgePerm u k) z) (gatherCube (G.edgePerm u k') z))

/-! ### 3.6 The two sums as natural numbers -/

/-- `|U| · D²`, the normalisation `koNormQ` as a natural number. -/
def koNormN {R D : ℕ} (G : LongCodeOuter R D) : ℕ := Fintype.card G.U * (D * D)

lemma koNormQ_eq_koNormN {R D : ℕ} (G : LongCodeOuter R D) :
    koNormQ G = ((koNormN G : ℕ) : ℚ) := by
  rw [koNormQ, koNormN]
  push_cast
  simp


lemma bitNat_le_one (b : Bool) : bitNat b ≤ 1 := by
  cases b <;> simp [bitNat]

/-- The coordinate factors of `corrKernelQ`: `coordKernelQ r a b / 2`, whose product over the `R`
coordinates is `corrKernelQ r x y`. -/
lemma corrKernelQ_eq_prod (r : ℚ) {R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) :
    corrKernelQ r x y = ∏ i : Fin R, (coordKernelQ r (x i) (y i) / 2) := by
  rw [corrKernelQ, corrTransQ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hcard : (Fintype.card (Boolean.Cube.Ω (Fin R)) : ℚ) = (2 : ℚ) ^ R := by
    simp [Boolean.Cube.Ω]
  rw [hcard]
  ring

/-- `koPQ` as a pair of naturals. -/
lemma koPQ_of_pair {q : ℚ} {qn qd : ℕ} (hq : q = (qn : ℚ) / (qd : ℚ)) (hd : 0 < qd)
    (hle : qn + qn ≤ qd) :
    koPQ q = ((qd - (qn + qn) : ℕ) : ℚ) / ((qd + qd + qd : ℕ) : ℚ) := by
  have hd' : (qd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [koPQ, hq, Nat.cast_sub hle]
  push_cast
  field_simp
  ring

/-- `1 - koPQ q` as a pair of naturals, over the same denominator. -/
lemma one_sub_koPQ_of_pair {q : ℚ} {qn qd : ℕ} (hq : q = (qn : ℚ) / (qd : ℚ)) (hd : 0 < qd) :
    1 - koPQ q = ((qd + qd + (qn + qn) : ℕ) : ℚ) / ((qd + qd + qd : ℕ) : ℚ) := by
  have hd' : (qd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [koPQ, hq]
  push_cast
  field_simp
  ring

lemma bitNat_inj {a b : Bool} (h : bitNat a = bitNat b) : a = b := by
  cases a <;> cases b <;> simp_all [bitNat]


lemma cubeBit_le_one {R : ℕ} (x : Boolean.Cube.Ω (Fin R)) (i : ℕ) : cubeBit x i ≤ 1 := by
  unfold cubeBit
  split
  · exact bitNat_le_one _
  · omega

lemma cubeBit_eq_iff {R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) {i : ℕ} (h : i < R) :
    cubeBit x i = cubeBit y i ↔ x ⟨i, h⟩ = y ⟨i, h⟩ := by
  unfold cubeBit
  rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
  constructor
  · exact fun hh => bitNat_inj hh
  · exact fun hh => by rw [hh]

/-- The numerator of one coordinate factor: `eqN` where the two bits agree, `neqN` where they
differ. -/
def coordNum (eqN neqN : ℕ) {R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) (i : ℕ) : ℕ :=
  if cubeBit x i = cubeBit y i then eqN else neqN

/-- The numerator of the coordinate product over the coordinates `k, k+1, …, R-1`. -/
def coordProd (eqN neqN : ℕ) {R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.Ico k R, coordNum eqN neqN x y i

lemma coordProd_cast_gen {eqN neqN denC : ℕ} (hden : denC ≠ 0) {R : ℕ} (g : Bool → Bool → ℚ)
    (hg : ∀ a b : Bool, g a b = (if a = b then (eqN : ℚ) else (neqN : ℚ)) / (denC : ℚ))
    (x y : Boolean.Cube.Ω (Fin R)) :
    ((coordProd eqN neqN x y 0 : ℕ) : ℚ) / ((denC ^ R : ℕ) : ℚ)
      = ∏ i : Fin R, g (x i) (y i) := by
  have hden' : (denC : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden
  have hfac : ∀ i : Fin R,
      g (x i) (y i) = ((coordNum eqN neqN x y (i : ℕ) : ℕ) : ℚ) / (denC : ℚ) := by
    intro i
    rw [hg]
    congr 1
    unfold coordNum
    have hiff : cubeBit x (i : ℕ) = cubeBit y (i : ℕ) ↔ x i = y i := by
      have h := cubeBit_eq_iff x y i.isLt
      simpa using h
    by_cases hxy : x i = y i
    · rw [ite_eq_left hxy, ite_eq_left (hiff.mpr hxy)]
    · rw [ite_eq_right hxy, ite_eq_right (fun h => hxy (hiff.mp h))]
  calc ((coordProd eqN neqN x y 0 : ℕ) : ℚ) / ((denC ^ R : ℕ) : ℚ)
      = (∏ i : Fin R, ((coordNum eqN neqN x y (i : ℕ) : ℕ) : ℚ)) / ((denC : ℚ) ^ R) := by
        rw [coordProd]
        push_cast
        congr 1
        rw [← Finset.range_eq_Ico,
          Fin.prod_univ_eq_prod_range (fun i => ((coordNum eqN neqN x y i : ℕ) : ℚ)) R]
    _ = ∏ i : Fin R, (((coordNum eqN neqN x y (i : ℕ) : ℕ) : ℚ) / (denC : ℚ)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∏ i : Fin R, g (x i) (y i) := (Finset.prod_congr rfl fun i _ => hfac i).symm

/-- Halved coordinate kernel at `r = 1`: the pair `(1, 0)` over the denominator `2`. -/
lemma halfCoordKernelQ_one (a b : Bool) :
    coordKernelQ 1 a b / 2 = (if a = b then ((1 : ℕ) : ℚ) else ((0 : ℕ) : ℚ)) / ((2 : ℕ) : ℚ) := by
  unfold coordKernelQ
  split <;> norm_num

/-- Halved coordinate kernel at `r = -1/2`: the pair `(1, 3)` over the denominator `8`. -/
lemma halfCoordKernelQ_negHalf (a b : Bool) :
    coordKernelQ (-(1 / 2)) a b / 2
      = (if a = b then ((1 : ℕ) : ℚ) else ((3 : ℕ) : ℚ)) / ((8 : ℕ) : ℚ) := by
  unfold coordKernelQ
  split <;> norm_num

/-- **`coordProdCmd 1 0 2` computes `corrKernelQ 1`.** -/
lemma coordProd_one_spec {R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) :
    ((coordProd 1 0 x y 0 : ℕ) : ℚ) / ((2 ^ R : ℕ) : ℚ) = corrKernelQ 1 x y := by
  rw [corrKernelQ_eq_prod]
  exact coordProd_cast_gen (by norm_num) _ halfCoordKernelQ_one x y

/-- **`coordProdCmd 1 3 8` computes `corrKernelQ (-(1/2))`.** -/
lemma coordProd_negHalf_spec {R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) :
    ((coordProd 1 3 x y 0 : ℕ) : ℚ) / ((8 ^ R : ℕ) : ℚ) = corrKernelQ (-(1 / 2)) x y := by
  rw [corrKernelQ_eq_prod]
  exact coordProd_cast_gen (by norm_num) _ halfCoordKernelQ_negHalf x y

/-- **The coordinate product is a power of the disagreement numerator.**  With the agreeing
factor equal to `1` — which is the case for both kernels the reduction uses — the product over a
window is `neqN` to the number of disagreements in that window. -/
lemma coordProd_one_pow {neqN R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) (k : ℕ) :
    coordProd 1 neqN x y k = neqN ^ diffCount x y k := by
  classical
  have hprod : coordProd 1 neqN x y k
      = ∏ i ∈ Finset.Ico k R, (if cubeBit x i = cubeBit y i then (1 : ℕ) else neqN) := by
    rw [coordProd]
    exact Finset.prod_congr rfl fun i _ => rfl
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [diffCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : cubeBit x i = cubeBit y i <;> simp [hi]

lemma diffCount_eq_zero_iff {R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) :
    diffCount x y 0 = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hmem : (i : ℕ) ∈ Finset.Ico 0 R := by
      simp only [Finset.mem_Ico]
      exact ⟨Nat.zero_le _, i.isLt⟩
    have hterm : (if cubeBit x (i : ℕ) = cubeBit y (i : ℕ) then 0 else 1) = 0 := by
      by_contra hne
      have := Finset.single_le_sum (f := fun j => if cubeBit x j = cubeBit y j then 0 else 1)
        (fun j _ => Nat.zero_le _) hmem
      rw [← diffCount, h] at this
      omega
    have hb : cubeBit x (i : ℕ) = cubeBit y (i : ℕ) := by
      by_contra hne
      rw [ite_eq_right hne] at hterm
      omega
    have := (cubeBit_eq_iff x y i.isLt).mp hb
    simpa using this
  · intro h
    subst h
    simp [diffCount]

/-- `T₁`: the numerator of the `r = 1` coordinate product. -/
lemma coordProd_one_zero_eq {R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) :
    coordProd 1 0 x y 0 = if diffCount x y 0 = 0 then 1 else 0 := by
  rw [coordProd_one_pow]
  by_cases h : diffCount x y 0 = 0
  · rw [h, ite_eq_left rfl, pow_zero]
  · rw [ite_eq_right h]
    exact zero_pow h

/-- `T₂`: the numerator of the `r = -1/2` coordinate product. -/
lemma coordProd_one_three_eq {R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) :
    coordProd 1 3 x y 0 = 3 ^ diffCount x y 0 := coordProd_one_pow x y 0

/-! ### 3.4 The kernel as a natural pair -/


/-- **The kernel as an explicit natural pair.**  This is the pure-arithmetic content of
`koKernelCmd_spec`, extracted so that the enumeration can accumulate numerators over a fixed
denominator. -/
theorem koKernelQ_eq_num_div {q : ℚ} {qn qd R : ℕ} (hq : q = (qn : ℚ) / (qd : ℚ))
    (hd : 1 ≤ qd) (hle : qn + qn ≤ qd) (x y : Boolean.Cube.Ω (Fin R)) :
    koKernelQ q x y
      = ((koNumOf qn qd R (diffCount x y 0) : ℕ) : ℚ) / ((koDenOf qd R : ℕ) : ℚ) := by
  set DD : ℕ := koDDn qd with hDD
  set P : ℕ := koPn qn qd with hP
  set MM : ℕ := koMn qn qd with hMM
  set d : ℕ := diffCount x y 0 with hdd
  have hDDpos : DD ≠ 0 := by simp only [hDD, koDDn]; omega
  have hvDen : 2 ^ R * DD ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hDDpos
  have hwDen : 8 ^ R * DD ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hDDpos
  have hnum : koNumOf qn qd R d
      = coordProd 1 0 x y 0 * P * (8 ^ R * DD) + coordProd 1 3 x y 0 * MM * (2 ^ R * DD) := by
    rw [koNumOf, coordProd_one_zero_eq, coordProd_one_three_eq, koC1, koC2, ← hdd,
      ← hP, ← hMM, ← hDD]
    by_cases h0 : d = 0
    · rw [ite_eq_left h0, ite_eq_left h0, one_mul]; ring
    · rw [ite_eq_right h0, ite_eq_right h0, zero_mul]; ring
  rw [hnum, koDenOf, ← hDD]
  have hsplit : ((coordProd 1 0 x y 0 * P * (8 ^ R * DD)
        + coordProd 1 3 x y 0 * MM * (2 ^ R * DD) : ℕ) : ℚ)
      / (((2 ^ R * DD) * (8 ^ R * DD) : ℕ) : ℚ)
      = ((coordProd 1 0 x y 0 * P : ℕ) : ℚ) / ((2 ^ R * DD : ℕ) : ℚ)
        + ((coordProd 1 3 x y 0 * MM : ℕ) : ℚ) / ((8 ^ R * DD : ℕ) : ℚ) := by
    have hv : ((2 ^ R * DD : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hvDen
    have hw : ((8 ^ R * DD : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwDen
    push_cast
    field_simp
    <;> ring
  rw [hsplit]
  have hfirst : ((coordProd 1 0 x y 0 * P : ℕ) : ℚ) / ((2 ^ R * DD : ℕ) : ℚ)
      = koPQ q * corrKernelQ 1 x y := by
    rw [Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm, coordProd_one_spec,
      hP, hDD, koPn, koDDn, koPQ_of_pair hq (by omega) hle]
    ring
  have hsecond : ((coordProd 1 3 x y 0 * MM : ℕ) : ℚ) / ((8 ^ R * DD : ℕ) : ℚ)
      = (1 - koPQ q) * corrKernelQ (-(1 / 2)) x y := by
    rw [Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm, coordProd_negHalf_spec,
      hMM, hDD, koMn, koDDn, one_sub_koPQ_of_pair hq (by omega)]
    ring
  rw [hfirst, hsecond, koKernelQ]

/-- Pulling a constant denominator out of the triple sum. -/
lemma sum3_div {R D : ℕ} {G : LongCodeOuter R D} (f : G.U → Fin D → Fin D → ℕ) (c : ℚ) :
    (∑ u : G.U, ∑ k : Fin D, ∑ k' : Fin D, ((f u k k' : ℕ) : ℚ) / c)
      = ((∑ u : G.U, ∑ k : Fin D, ∑ k' : Fin D, f u k k' : ℕ) : ℚ) / c := by
  push_cast
  simp [Finset.sum_div]

/-- **The weight as an explicit natural pair.** -/
theorem koWeightQ_eq_ratio {R D : ℕ} {q : ℚ} {qn qd : ℕ} (hq : q = (qn : ℚ) / (qd : ℚ))
    (hd : 1 ≤ qd) (hle : qn + qn ≤ qd) (G : LongCodeOuter R D) [DecidableEq G.V]
    (a b : KOVertex G) :
    koWeightQ q G a b
      = ((weightNumN qn qd G a b : ℕ) : ℚ) / ((koDenOf qd R * koNormN G : ℕ) : ℚ) := by
  classical
  rw [koWeightQ_collapse, koNormQ_eq_koNormN, weightNumN]
  have hterm : ∀ (u : G.U) (k k' : Fin D),
      (if G.edgeVertex u k = a.1 ∧ G.edgeVertex u k' = b.1 then
          koKernelQ q (gatherCube (G.edgePerm u k) a.2) (gatherCube (G.edgePerm u k') b.2)
        else 0)
      = (((if G.edgeVertex u k = a.1 ∧ G.edgeVertex u k' = b.1 then
            koNumOf qn qd R (diffCount (gatherCube (G.edgePerm u k) a.2)
              (gatherCube (G.edgePerm u k') b.2) 0) else 0) : ℕ) : ℚ)
          / ((koDenOf qd R : ℕ) : ℚ) := by
    intro u k k'
    by_cases hc : G.edgeVertex u k = a.1 ∧ G.edgeVertex u k' = b.1
    · rw [ite_eq_left hc, ite_eq_left hc, koKernelQ_eq_num_div hq hd hle]
    · rw [ite_eq_right hc, ite_eq_right hc]
      simp
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun k' _ => hterm u k k',
    sum3_div, div_div, ← Nat.cast_mul]

/-- **The diagonal mass as an explicit natural pair**, over the *same* denominator. -/
theorem koDiagMassQ_eq_ratio {R D : ℕ} {q : ℚ} {qn qd : ℕ} (hq : q = (qn : ℚ) / (qd : ℚ))
    (hd : 1 ≤ qd) (hle : qn + qn ≤ qd) (G : LongCodeOuter R D) [DecidableEq G.V] :
    koDiagMassQ q G
      = ((diagNumN qn qd G : ℕ) : ℚ) / ((koDenOf qd R * koNormN G : ℕ) : ℚ) := by
  classical
  rw [koDiagMassQ_collapse, koNormQ_eq_koNormN, diagNumN]
  have hterm : ∀ (u : G.U) (k k' : Fin D),
      (if G.edgeVertex u k = G.edgeVertex u k' then
          ∑ z : Boolean.Cube.Ω (Fin R),
            koKernelQ q (gatherCube (G.edgePerm u k) z) (gatherCube (G.edgePerm u k') z)
        else 0)
      = (((if G.edgeVertex u k = G.edgeVertex u k' then
            ∑ z : Boolean.Cube.Ω (Fin R), koNumOf qn qd R
              (diffCount (gatherCube (G.edgePerm u k) z)
                (gatherCube (G.edgePerm u k') z) 0) else 0) : ℕ) : ℚ)
          / ((koDenOf qd R : ℕ) : ℚ) := by
    intro u k k'
    by_cases hc : G.edgeVertex u k = G.edgeVertex u k'
    · rw [ite_eq_left hc, ite_eq_left hc]
      rw [Finset.sum_congr rfl fun z _ =>
        koKernelQ_eq_num_div (q := q) (qn := qn) (qd := qd) hq hd hle
          (gatherCube (G.edgePerm u k) z) (gatherCube (G.edgePerm u k') z)]
      push_cast
      simp [Finset.sum_div]
    · rw [ite_eq_right hc, ite_eq_right hc]
      simp
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun k' _ => hterm u k k',
    sum3_div, div_div, ← Nat.cast_mul]

/-- The table computation agrees with the rational multiplicity on a valid outer game. -/
theorem outerMultiplicity_outerEdgeTable {R D : ℕ} {q : ℚ} {qn qd : ℕ}
    (hq : q = (qn : ℚ) / (qd : ℚ)) (hd : 1 ≤ qd) (hle : qn + qn ≤ qd)
    (G : LongCodeOuter R D) [DecidableEq G.V] [Nonempty G.U] [NeZero D]
    (hdiag : koDiagMassQ q G < 1)
    (eU : G.U ≃ Fin (Fintype.card G.U)) (eV : G.V ≃ Fin (Fintype.card G.V))
    (a b : KOVertex G) (L : ℕ) :
    outerMultiplicity qn qd R (Fintype.card G.U) D (2 ^ R) L (outerEdgeTable G eU eV)
      (eV a.1) (eV b.1) (List.ofFn a.2) (List.ofFn b.2) = koMultQ q G L a b := by
  have hkey : ((eV a.1).val = (eV b.1).val ∧ List.ofFn a.2 = List.ofFn b.2) ↔ a = b := by
    simp only [Fin.val_inj, eV.injective.eq_iff, List.ofFn_injective.eq_iff, Prod.ext_iff]
  rw [outerMultiplicity, koMultQ, koKilledWeightQ]
  by_cases hab : a = b
  · simp [hab, hkey]
  · rw [if_neg (fun he => hab (hkey.mp he)), if_neg hab,
      outerWeightNum_outerEdgeTable, outerDiagNum_outerEdgeTable]
    have htotal : 0 < koDenOf qd R * koNormN G :=
      Nat.mul_pos (koDenOf_pos hd)
        (Nat.mul_pos Fintype.card_pos (Nat.mul_pos (NeZero.pos D) (NeZero.pos D)))
    have hlt : diagNumN qn qd G < koDenOf qd R * koNormN G := by
      rw [koDiagMassQ_eq_ratio hq hd hle G] at hdiag
      have hpos : (0 : ℚ) < ((koDenOf qd R * koNormN G : ℕ) : ℚ) := by
        exact_mod_cast htotal
      have hh := (div_lt_iff₀ hpos).mp hdiag
      rw [one_mul] at hh
      exact_mod_cast hh
    rw [koWeightQ_eq_ratio hq hd hle G a b, koDiagMassQ_eq_ratio hq hd hle G]
    exact roundedMultiplicity_eq_natFloor _ _ _ _ hlt


/-- **`ComputableBlowup.bitsEquivFin` is little-endian**, which is the convention
`RamMult.cubeBit` and the materialisation prologue of §1.1a both use. -/
theorem bits_div_mod {R : ℕ} (x : Boolean.Cube.Ω (Fin R)) (j : ℕ) (hj : j < R) :
    ((ComputableBlowup.bitsEquivFin R x : Fin (2 ^ R)) : ℕ) / 2 ^ j % 2 = cubeBit x j := by
  have hfe : ComputableBlowup.bitsEquivFin R x
      = finFunctionFinEquiv (fun i => finTwoEquiv.symm (x i)) := rfl
  have h : (finFunctionFinEquiv (n := R) (m := 2)).symm
      (ComputableBlowup.bitsEquivFin R x) = fun i => finTwoEquiv.symm (x i) := by
    rw [hfe, Equiv.symm_apply_apply]
  have hv := finFunctionFinEquiv_symm_apply_val (m := 2) (n := R)
    (ComputableBlowup.bitsEquivFin R x) ⟨j, hj⟩
  rw [h] at hv
  simp only [cubeBit, dite_eq_left_of_eq_true (eq_true hj)]
  rw [← hv]
  cases hx : x ⟨j, hj⟩ <;> simp [bitNat, finTwoEquiv, hx]

theorem lowBits_bitsEquivFin {R : ℕ} (x : Boolean.Cube.Ω (Fin R)) :
    Cslib.BitString.lowBits R (ComputableBlowup.bitsEquivFin R x).val = List.ofFn x := by
  rw [lowBits_eq_cubeWord]
  congr 1
  funext j
  unfold ComputableBlowup.natToBits
  rw [Nat.testBit_eq_decide_div_mod_eq, bits_div_mod x j.val j.isLt]
  simp only [cubeBit, dite_eq_left_of_eq_true (eq_true j.isLt)]
  cases h : x j <;> simp [bitNat, h]

end UniqueGames.KhotODonnell.RamMult
