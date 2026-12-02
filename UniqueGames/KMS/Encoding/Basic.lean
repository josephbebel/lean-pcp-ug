import Batteries.Data.Fin.Coding
import UniqueGames.KMS.Grassmann.Agreement
import UniqueGames.KMS.BiasedLongCode.Graph
import PCP.BGHSV05.Spec.QueryCircuitComposition
import UniqueGames.KMS.Block.GameRealization
import UniqueGames.KMS.Encoding.ThreeLin
import Grassmann.HGraph.FourRowSpan
import PCP.SlidingScale.Basic

/-!
# KMS: explicit finite representations

The paper's polynomial-time reduction needs a bit representation of the finite linear-algebra
data of the 2-to-2 game it builds.  The semantic development gives these objects noncomputable
`Fintype` instances, which suffice for counting but do not expose their data as bits.

This file supplies the representations.  A subspace of `F₂^n` is represented by its
characteristic table on the `2^n` ambient vectors, decoded by taking the span of the vectors
marked present, so every bit table decodes to some subspace and a valid subspace has an exact
round trip.  Fixed-rank subspaces also have row-matrix codes.  A global block vertex is coded by
its equation-subset bits together with a code for its span, in several variants: a full
characteristic table, a row matrix, a row matrix on the `3 * k` incident variables, and a
characteristic table on those local variables.  Game constraints are coded by the function tables
of their maps.  The last sections build the ordered conflict table of the biased-long-code (BLC)
graph on local-characteristic codes, show that it is the image of the semantic conflict table,
and bound its wire size by a polynomial in the number of source equations.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

noncomputable section

open DKKMS
open DKKMS.ThreeLin
open ConstantRegime
open scoped BigOperators
open PCP.BGHSV05
open Grassmann.Pseudorandom
open SourceEncoding
open OuterPoints
open UniqueGames.KMS.TransitiveGame Boolean Grassmann

/-! ## Explicit coordinates for the ambient Boolean vector space -/

/-- The explicit conversion used by `Fin.encodeFun` for an `F₂` coordinate. -/
def f2FinEquiv : F2 ≃ Fin 2 :=
  boolF2Equiv.symm.trans finTwoEquiv.symm

/-- Encode an ambient vector as a mixed-radix `Fin (2^n)` value. -/
def vectorEncode (n : ℕ) (x : Fin n → F2) : Fin (2 ^ n) :=
  Fin.encodeFun (fun i => f2FinEquiv (x i))

/-- Decode an ambient vector from its mixed-radix `Fin (2^n)` value. -/
def vectorDecode (n : ℕ) (i : Fin (2 ^ n)) : Fin n → F2 :=
  fun j => f2FinEquiv.symm (Fin.decodeFun i j)

@[simp] theorem vectorDecode_encode (n : ℕ) (x : Fin n → F2) :
    vectorDecode n (vectorEncode n x) = x := by
  funext j
  simp [vectorDecode, vectorEncode]

@[simp] theorem vectorEncode_decode (n : ℕ) (i : Fin (2 ^ n)) :
    vectorEncode n (vectorDecode n i) = i := by
  simp [vectorDecode, vectorEncode]

/-! ## Binary codes for finite function tables -/

/-- The fixed binary width for a value in `Fin N`. -/
def finCodeBitWidth (N : ℕ) : ℕ := Nat.clog 2 (max 1 N)

theorem finCodeBitWidth_fits (N : ℕ) : N ≤ 2 ^ finCodeBitWidth N := by
  exact (Nat.le_max_right 1 N).trans (Nat.le_pow_clog (by norm_num) _)

/-- Encode a `Fin N` value in little-endian binary. -/
def finCodeEncode {N : ℕ} (i : Fin N) : Fin (finCodeBitWidth N) → Bool :=
  natToDeBruijnBits (finCodeBitWidth N) i.val

/-- Decode a binary `Fin N` value, rejecting out-of-range bit patterns. -/
def finCodeDecode? (N : ℕ) (bits : Fin (finCodeBitWidth N) → Bool) : Option (Fin N) :=
  if h : bitField bits 0 (finCodeBitWidth N) < N then some ⟨_, h⟩ else none

@[simp] theorem finCodeDecode?_encode {N : ℕ} (i : Fin N) :
    finCodeDecode? N (finCodeEncode i) = some i := by
  have hval : i.val < 2 ^ finCodeBitWidth N :=
    (Fin.castLE (finCodeBitWidth_fits N) i).isLt
  have hfield :
      bitField (natToDeBruijnBits (finCodeBitWidth N) i.val) 0
          (finCodeBitWidth N) = i.val :=
    bitField_natToDeBruijnBits_full (finCodeBitWidth N) i.val hval
  simp [finCodeDecode?, finCodeEncode, hfield]

/-- A binary representation of a complete function table `Fin n → Fin n`. -/
abbrev FinFunctionBitString (m n : ℕ) :=
  Fin (finCodeBitWidth (n ^ m)) → Bool

/-- Encode a complete `Fin n → Fin n` table as one binary value. -/
def finFunctionEncode (m n : ℕ) (f : Fin m → Fin n) : FinFunctionBitString m n :=
  finCodeEncode (Fin.encodeFun f)

/-- Decode a complete function table, if its binary code is in range. -/
def finFunctionDecode? (m n : ℕ) (bits : FinFunctionBitString m n) :
    Option (Fin m → Fin n) :=
  (finCodeDecode? (n ^ m) bits).map Fin.decodeFun

@[simp] theorem finFunctionDecode?_encode (m n : ℕ) (f : Fin m → Fin n) :
    finFunctionDecode? m n (finFunctionEncode m n f) = some f := by
  simp [finFunctionDecode?, finFunctionEncode]

/-- Decode a binary function table as a permutation only when it is bijective. -/
def permutationDecode? (n : ℕ) (bits : FinFunctionBitString n n) :
    Option (Equiv.Perm (Fin n)) :=
  (finFunctionDecode? n n bits).bind fun f =>
    if h : Function.Bijective f then some (Equiv.ofBijective f h) else none

/-- Encode a permutation through its explicit complete function table. -/
def permutationEncode (n : ℕ) (σ : Equiv.Perm (Fin n)) : FinFunctionBitString n n :=
  finFunctionEncode n n σ

theorem permutationDecode?_encode (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permutationDecode? n (permutationEncode n σ) = some σ := by
  have hσ : Function.Bijective (σ : Fin n → Fin n) := σ.bijective
  simp only [permutationDecode?, permutationEncode, finFunctionDecode?_encode,
    Option.bind_some, dite_eq_left hσ]
  congr 1
  apply Equiv.ext
  intro i
  rfl

/-! ## Characteristic tables for subspaces -/

/-- One bit for each ambient vector of `F₂^n`. -/
abbrev SubspaceBitString (n : ℕ) := Fin (2 ^ n) → Bool

/-- The characteristic table of a subspace of `F₂^n`. -/
def subspaceEncode {n : ℕ} (W : Submodule F2 (Fin n → F2)) : SubspaceBitString n :=
  by
    classical
    exact fun i => decide (vectorDecode n i ∈ W)

/-- Decode a characteristic table by spanning all vectors whose bits are set. -/
def subspaceDecode {n : ℕ} (bits : SubspaceBitString n) :
    Submodule F2 (Fin n → F2) :=
  Submodule.span F2 {x | bits (vectorEncode n x) = true}

@[simp] theorem subspaceEncode_at_vector {n : ℕ}
    (W : Submodule F2 (Fin n → F2)) (x : Fin n → F2) :
    subspaceEncode W (vectorEncode n x) = true ↔ x ∈ W := by
  classical
  simp [subspaceEncode]

theorem subspaceDecode_encode {n : ℕ} (W : Submodule F2 (Fin n → F2)) :
    subspaceDecode (subspaceEncode W) = W := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    intro x hx
    exact (subspaceEncode_at_vector W x).1 hx
  · intro x hx
    apply Submodule.subset_span
    exact (subspaceEncode_at_vector W x).2 hx

/-! ## Fixed-rank row-matrix codes -/

/-- A `d × n` Boolean matrix, used as a compact code for a `d`-dimensional subspace. -/
abbrev RowMatrixCode (d n : ℕ) := Fin d → Fin n → Bool

/-- Turn one Boolean matrix row into an `F₂` vector. -/
def rowVectorDecode {n : ℕ} (bits : Fin n → Bool) : Fin n → F2 :=
  fun j => boolF2Equiv (bits j)

/-- Decode a row matrix by taking the span of its rows. -/
def rowMatrixDecode {d n : ℕ} (bits : RowMatrixCode d n) :
    Submodule F2 (Fin n → F2) :=
  Submodule.span F2 (Set.range (fun i => rowVectorDecode (bits i)))

/-- The chosen full-row-rank map representing a subspace of rank `d`. -/
noncomputable def rowMatrixMap {d n : ℕ}
    (W : Submodule F2 (Fin n → F2)) (hW : Module.finrank F2 W = d) :
    Grassmann.FullRowRankMap (Fin d) (Fin n) :=
  Grassmann.FullRowRankMap.dimSubspaceFullRowRankMap ⟨W, hW⟩

/-- Encode a `d`-dimensional subspace by the rows of its chosen full-row-rank map. -/
noncomputable def rowMatrixEncode {d n : ℕ}
    (W : Submodule F2 (Fin n → F2)) (hW : Module.finrank F2 W = d) :
    RowMatrixCode d n := by
  classical
  exact fun i j =>
    boolF2Equiv.symm ((rowMatrixMap W hW).rows i j)

theorem rowMatrixMap_rowSpace {d n : ℕ}
    (W : Submodule F2 (Fin n → F2)) (hW : Module.finrank F2 W = d) :
    (rowMatrixMap W hW).rowSpace = W := by
  exact Grassmann.FullRowRankMap.rowSpace_dimSubspaceFullRowRankMap ⟨W, hW⟩

theorem rowMatrixDecode_encode {d n : ℕ}
    (W : Submodule F2 (Fin n → F2)) (hW : Module.finrank F2 W = d) :
    rowMatrixDecode (rowMatrixEncode W hW) = W := by
  let A := rowMatrixMap W hW
  have hrow (i : Fin d) :
      rowVectorDecode (rowMatrixEncode W hW i) = A.rows i := by
    funext j
    simp [A, rowMatrixEncode, rowVectorDecode]
  have hrange :
      Set.range (fun i => rowVectorDecode (rowMatrixEncode W hW i)) =
        Set.range A.rows := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (hrow i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, hrow i⟩
  calc
    rowMatrixDecode (rowMatrixEncode W hW) =
        Submodule.span F2 (Set.range A.rows) := by
      rw [rowMatrixDecode, hrange]
    _ = A.rowSpace :=
      (Grassmann.FullRowRankMap.rowSpace_eq_span_rows A).symm
    _ = W := rowMatrixMap_rowSpace W hW

theorem rowMatrixCode_card (d n : ℕ) :
    Fintype.card (RowMatrixCode d n) = 2 ^ (d * n) := by
  simp only [RowMatrixCode, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  calc
    (2 ^ n) ^ d = 2 ^ (n * d) := (pow_mul 2 n d).symm
    _ = 2 ^ (d * n) := by rw [Nat.mul_comm]

/-! ## Row-matrix witnesses on a bounded coordinate support -/

/-- Row matrices whose entries vanish outside a prescribed finite coordinate set. -/
abbrev SupportedRowMatrixCode (d n : ℕ) (V : Finset (Fin n)) :=
  {bits : RowMatrixCode d n // ∀ i j, j ∉ V → bits i j = false}

/-- Restrict a supported ambient row matrix to its finite support. -/
def supportedRowMatrixCodeToLocal {d n : ℕ} {V : Finset (Fin n)}
    (bits : SupportedRowMatrixCode d n V) : Fin d → V → Bool :=
  fun i j => bits.1 i j.1

/-- Extend a row matrix on a finite support by zero outside that support. -/
def localRowMatrixCodeToSupported {d n : ℕ} (V : Finset (Fin n))
    (bits : Fin d → V → Bool) : SupportedRowMatrixCode d n V :=
  ⟨fun i j => if h : j ∈ V then bits i ⟨j, h⟩ else false, by
    intro i j hj
    simp [hj]⟩

/-- Supported ambient row matrices and local row matrices are equivalent. -/
def supportedRowMatrixCodeEquiv {d n : ℕ} (V : Finset (Fin n)) :
    SupportedRowMatrixCode d n V ≃ (Fin d → V → Bool) where
  toFun := supportedRowMatrixCodeToLocal
  invFun := localRowMatrixCodeToSupported V
  left_inv := by
    intro bits
    apply Subtype.ext
    funext i j
    by_cases h : j ∈ V
    · simp [localRowMatrixCodeToSupported, supportedRowMatrixCodeToLocal, h]
    · simp [localRowMatrixCodeToSupported, h, bits.2 i j h]
  right_inv := by
    intro bits
    funext i j
    simp [localRowMatrixCodeToSupported, supportedRowMatrixCodeToLocal]

theorem supportedRowMatrixCode_card {d n : ℕ} (V : Finset (Fin n)) :
    Fintype.card (SupportedRowMatrixCode d n V) = 2 ^ (d * V.card) := by
  rw [Fintype.card_congr (supportedRowMatrixCodeEquiv V)]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_bool]
  calc
    (2 ^ V.card) ^ d = 2 ^ (V.card * d) := (pow_mul 2 V.card d).symm
    _ = 2 ^ (d * V.card) := by rw [Nat.mul_comm]

/-- The span decoded from a supported row matrix remains in its coordinate subspace. -/
theorem supportedRowMatrixDecode_le_coordSpace {d n : ℕ} {V : Finset (Fin n)}
    (bits : SupportedRowMatrixCode d n V) :
    rowMatrixDecode bits.1 ≤ DKKMS.ThreeLin.coordSpace V := by
  change Submodule.span F2 (Set.range (fun i => rowVectorDecode (bits.1 i))) ≤
    DKKMS.ThreeLin.coordSpace V
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  change ∀ j, j ∉ V → rowVectorDecode (bits.1 i) j = 0
  intro j hj
  have hbit : bits.1 i j = false := bits.2 i j hj
  calc
    rowVectorDecode (bits.1 i) j = boolF2Equiv false := by
      simp [rowVectorDecode, hbit]
    _ = 0 := by norm_num [boolF2Equiv, finTwoEquiv]

/-- Every supported subspace has a supported row-matrix witness. -/
theorem exists_supportedRowMatrixCode_of_le_coordSpace {d n : ℕ}
    {V : Finset (Fin n)} (W : Submodule F2 (Fin n → F2))
    (hWle : W ≤ DKKMS.ThreeLin.coordSpace V)
    (hWrank : Module.finrank F2 W = d) :
    ∃ bits : SupportedRowMatrixCode d n V, rowMatrixDecode bits.1 = W := by
  let A := rowMatrixMap W hWrank
  have hrow_mem (i : Fin d) : A.rows i ∈ A.rowSpace := by
    change A.rows i ∈ LinearMap.range (A : (Fin d → F2) →ₗ[F2] (Fin n → F2))
    refine ⟨Pi.single i (1 : F2), ?_⟩
    rfl
  have hrow_eq (i : Fin d) :
      rowVectorDecode (rowMatrixEncode W hWrank i) = A.rows i := by
    funext j
    simp [A, rowMatrixEncode, rowVectorDecode]
  have hsupport : ∀ i j, j ∉ V → rowMatrixEncode W hWrank i j = false := by
    intro i j hj
    have hrowW : rowVectorDecode (rowMatrixEncode W hWrank i) ∈ W := by
      have hrow := hrow_mem i
      rw [rowMatrixMap_rowSpace W hWrank] at hrow
      rw [hrow_eq i]
      exact hrow
    have hzero : rowVectorDecode (rowMatrixEncode W hWrank i) j = 0 :=
      (DKKMS.ThreeLin.mem_coordSpace.1 (hWle hrowW)) j hj
    have hzero' :
        boolF2Equiv (rowMatrixEncode W hWrank i j) = boolF2Equiv false := by
      calc
        boolF2Equiv (rowMatrixEncode W hWrank i j) = 0 := by
          simpa [rowVectorDecode] using hzero
        _ = boolF2Equiv false := by norm_num [boolF2Equiv, finTwoEquiv]
    exact boolF2Equiv.injective hzero'
  refine ⟨⟨rowMatrixEncode W hWrank, hsupport⟩, ?_⟩
  exact rowMatrixDecode_encode W hWrank

/-- Every global block span has a row-matrix witness supported on its equation variables. -/
theorem exists_supportedRowMatrixCode_of_globalBlockVertex
    (I : BundledThreeLin) {ell k : ℕ}
    (x : GlobalBlockVertex I.inst ell k) :
    ∃ bits : SupportedRowMatrixCode (ell + k) I.n
        (x.1.1.biUnion I.inst.vars),
      rowMatrixDecode bits.1 = x.2.1 := by
  apply exists_supportedRowMatrixCode_of_le_coordSpace x.2.1
  · rw [← I.inst.varSpace_eq_coordSpace x.1.1]
    exact blockVertex_le_varSpace x.2
  · have hv := blockVertex_finrank x.2
    rw [card_of_mem_legitTuples x.1.2] at hv
    exact hv

/-- On a legitimate `k`-tuple, the supported row-matrix witness has constant-width columns. -/
theorem supportedRowMatrixCode_card_of_legit
    (I : BundledThreeLin) {ell k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) :
    Fintype.card (SupportedRowMatrixCode (ell + k) I.n (U.biUnion I.inst.vars)) =
      2 ^ ((ell + k) * (3 * k)) := by
  rw [supportedRowMatrixCode_card]
  rw [card_biUnion_vars (legit_of_mem_legitTuples hU)]
  rw [card_of_mem_legitTuples hU]

/-! ## Explicit codes for game constraints -/

/-- The bit-level alternatives used by a transitive KMS constraint. -/
abbrev ConstraintCode (n t : ℕ) :=
  Sum (FinFunctionBitString n n)
    (FinFunctionBitString n t × FinFunctionBitString n t)

/-- Encode the maps carried by a transitive constraint. -/
def constraintEncode {n t : ℕ} : Constraint n t → ConstraintCode n t
  | .oneToOne σ => .inl (permutationEncode n σ)
  | .twoToTwo π₁ π₂ =>
      .inr (finFunctionEncode n t π₁, finFunctionEncode n t π₂)

/-- Decode a transitive constraint, retaining the explicit permutation validity check. -/
def constraintDecode? {n t : ℕ} : ConstraintCode n t → Option (Constraint n t)
  | .inl bits => (permutationDecode? n bits).map Constraint.oneToOne
  | .inr bits =>
      (finFunctionDecode? n t bits.1).bind fun π₁ =>
        (finFunctionDecode? n t bits.2).map fun π₂ => Constraint.twoToTwo π₁ π₂

@[simp] theorem constraintDecode?_encode {n t : ℕ} (c : Constraint n t) :
    constraintDecode? (constraintEncode c) = some c := by
  cases c with
  | oneToOne σ =>
      simp only [constraintDecode?, constraintEncode, permutationDecode?_encode,
        Option.map_some]
  | twoToTwo π₁ π₂ =>
      simp [constraintDecode?, constraintEncode]

/-! ## Explicit codes for global block vertices -/

/-- A global block vertex code consists of the equation-subset bits and the span-membership bits.

The two components have total width `m + 2^n`: one bit for each source equation and one bit for
each vector of the ambient `F₂^n`. -/
abbrev GlobalBlockVertexCode (I : BundledThreeLin) :=
  (Fin I.m → Bool) × SubspaceBitString I.n

/-- Encode a global block vertex by the bits of its equation subset and the characteristic table
of its span. -/
def globalBlockVertexEncode (I : BundledThreeLin) {ell k : ℕ}
    (x : GlobalBlockVertex I.inst ell k) : GlobalBlockVertexCode I :=
  (finsetBits x.1.1, subspaceEncode x.2.1)

/-! ## Direct validation of a block span -/

/-- A subspace `W` is the span of an `AVertex` on the legitimate tuple `U` exactly when it contains
the equation space of `U`, lies inside the incident variable space of `U`, and has dimension
`ell + |U|`.  The reverse implication uses a complement of the equation space inside `W`, rather
than enumerating the type `AVertex`. -/
theorem aVertex_span_exists_iff
    (I : BundledThreeLin) {ell k : ℕ}
    {U : Finset (Fin I.m)} (hU : U ∈ legitTuples I.inst k)
    (W : Submodule F2 (Fin I.n → F2)) :
    (∃ a : AVertex I.inst k ell, a.U = U ∧ a.span = W) ↔
      I.inst.eqSpace U ≤ W ∧ W ≤ I.inst.varSpace U ∧
        Module.finrank F2 W = ell + U.card := by
  constructor
  · rintro ⟨a, hUa, hWa⟩
    refine ⟨?_, ?_, ?_⟩
    · calc
        I.inst.eqSpace U = I.inst.eqSpace a.U := by rw [hUa]
        _ ≤ a.span := le_sup_right
        _ = W := hWa
    · calc
        W = a.span := hWa.symm
        _ ≤ I.inst.varSpace a.U :=
          sup_le a.L_le (I.inst.eqSpace_le_varSpace a.U)
        _ = I.inst.varSpace U := by rw [hUa]
    · calc
        Module.finrank F2 W = Module.finrank F2 a.span := by rw [hWa]
        _ = ell + a.U.card := aVertex_span_finrank a
        _ = ell + U.card := by rw [hUa]
  · rintro ⟨hHW, hWle, hWrank⟩
    obtain ⟨L, hLle, hLsup, hLinf⟩ :=
      exists_submodule_complement_of_le hHW
    have hLrank : Module.finrank F2 L = ell := by
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq
        L (I.inst.eqSpace U)
      rw [hLsup, hLinf, finrank_bot,
        finrank_eqSpace (legit_of_mem_legitTuples hU), hWrank] at hdim
      omega
    let K : GrVertex ell (Fin I.n → F2) := ⟨L, hLrank⟩
    obtain ⟨a, haU, _, haSpan⟩ :=
      exists_aVertex_of_transverse_span
        (inst := I.inst) (ell := ell) (U := U)
        (card_of_mem_legitTuples hU) (legit_of_mem_legitTuples hU)
        (legitB_of_mem_legitTuples hU)
        K (hLle.trans hWle) (by
          simpa only [ThreeLin.sideCondition_H] using hLinf)
    refine ⟨a, haU, ?_⟩
    rw [haSpan]
    simpa [K, ThreeLin.sideCondition_H] using hLsup

/-- Decode an equation subset `U` and a subspace `W` as a global block vertex, after checking that
`U` is a legitimate tuple and that `W` satisfies the three conditions of
`aVertex_span_exists_iff`; returns `none` otherwise. -/
def globalBlockVertexDecodeCore (I : BundledThreeLin) (ell k : ℕ)
    (U : Finset (Fin I.m)) (W : Submodule F2 (Fin I.n → F2)) :
    Option (GlobalBlockVertex I.inst ell k) := by
  classical
  exact if hU : U ∈ legitTuples I.inst k then
      if hHW : I.inst.eqSpace U ≤ W then
        if hWle : W ≤ I.inst.varSpace U then
          if hWrank : Module.finrank F2 W = ell + U.card then
            some ⟨⟨U, hU⟩, ⟨W, (aVertex_span_exists_iff I hU W).2
              ⟨hHW, hWle, hWrank⟩⟩⟩
          else none
        else none
      else none
    else none

/-- Decode a global block vertex code: read the equation subset, span the marked vectors, and
validate with `globalBlockVertexDecodeCore`. -/
def globalBlockVertexDecode? (I : BundledThreeLin) (ell k : ℕ)
    (code : GlobalBlockVertexCode I) :
    Option (GlobalBlockVertex I.inst ell k) :=
  globalBlockVertexDecodeCore I ell k (bitsFinset code.1) (subspaceDecode code.2)

theorem globalBlockVertexCode_card (I : BundledThreeLin) :
    Fintype.card (GlobalBlockVertexCode I) = 2 ^ (I.m + 2 ^ I.n) := by
  simp [GlobalBlockVertexCode, SubspaceBitString, pow_add]

@[simp] theorem globalBlockVertexDecode?_encode (I : BundledThreeLin) {ell k : ℕ}
    (x : GlobalBlockVertex I.inst ell k) :
    globalBlockVertexDecode? I ell k (globalBlockVertexEncode I x) = some x := by
  rcases x with ⟨⟨U, hU⟩, ⟨W, hW⟩⟩
  change globalBlockVertexDecodeCore I ell k
      (bitsFinset (finsetBits U)) (subspaceDecode (subspaceEncode W)) =
    some ⟨⟨U, hU⟩, ⟨W, hW⟩⟩
  have hU' : bitsFinset (finsetBits U) = U := bitsFinset_finsetBits U
  have hW' : ∃ a : AVertex I.inst k ell,
      a.U = U ∧ a.span = W := by
    simpa [subspaceDecode_encode] using hW
  rw [hU', subspaceDecode_encode]
  by_cases hU1 : U ∈ legitTuples I.inst k
  · by_cases hW1 : ∃ a : AVertex I.inst k ell, a.U = U ∧ a.span = W
    · have hconditions := (aVertex_span_exists_iff I hU1 W).1 hW1
      simp [globalBlockVertexDecodeCore, hU1, hconditions.1,
        hconditions.2.1, hconditions.2.2]
    · exact (hW1 hW').elim
  · exact (hU1 hU).elim

/-! ## Local-support witness codes for global block vertices -/

/-- A global block witness code stores the legitimate equation tuple and only the row bits on
its `3 * k` incident variables. -/
abbrev SupportedGlobalBlockWitnessCode (I : BundledThreeLin) (ell k : ℕ) :=
  Σ U : LegitTuple I.inst k,
    SupportedRowMatrixCode (ell + k) I.n (U.1.biUnion I.inst.vars)

/-- Decode a local-support witness code through the validated global block decoder. -/
def supportedGlobalBlockWitnessDecode? (I : BundledThreeLin) (ell k : ℕ)
    (code : SupportedGlobalBlockWitnessCode I ell k) :
    Option (GlobalBlockVertex I.inst ell k) :=
  globalBlockVertexDecodeCore I ell k code.1.1 (rowMatrixDecode code.2.1)

/-- Every global block vertex is the decoding of some local-support witness code. -/
theorem exists_supportedGlobalBlockWitnessCode_decode
    (I : BundledThreeLin) {ell k : ℕ}
    (x : GlobalBlockVertex I.inst ell k) :
    ∃ code : SupportedGlobalBlockWitnessCode I ell k,
      supportedGlobalBlockWitnessDecode? I ell k code = some x := by
  rcases x with ⟨⟨U, hU⟩, ⟨W, hW⟩⟩
  let x' : GlobalBlockVertex I.inst ell k :=
    ⟨⟨U, hU⟩, ⟨W, hW⟩⟩
  obtain ⟨bits, hbits⟩ := exists_supportedRowMatrixCode_of_globalBlockVertex I x'
  refine ⟨⟨⟨U, hU⟩, bits⟩, ?_⟩
  change globalBlockVertexDecodeCore I ell k U (rowMatrixDecode bits.1) = some x'
  rw [hbits]
  dsimp [x']
  have hW' : ∃ a : AVertex I.inst k ell, a.U = U ∧ a.span = W := by
    simpa using hW
  have hconditions := (aVertex_span_exists_iff I hU W).1 hW'
  simp [globalBlockVertexDecodeCore, hU, hconditions.1,
    hconditions.2.1, hconditions.2.2]

/-- The number of local-support witness codes: one fixed-width row code per legitimate tuple. -/
theorem supportedGlobalBlockWitnessCode_card
    (I : BundledThreeLin) (ell k : ℕ) :
    Fintype.card (SupportedGlobalBlockWitnessCode I ell k) =
      (legitTuples I.inst k).card * 2 ^ ((ell + k) * (3 * k)) := by
  classical
  rw [Fintype.card_sigma]
  calc
    (∑ U : LegitTuple I.inst k,
        Fintype.card
          (SupportedRowMatrixCode (ell + k) I.n (U.1.biUnion I.inst.vars))) =
        ∑ _U : LegitTuple I.inst k, 2 ^ ((ell + k) * (3 * k)) := by
      apply Finset.sum_congr rfl
      intro U _
      exact supportedRowMatrixCode_card_of_legit I U.2
    _ = (legitTuples I.inst k).card * 2 ^ ((ell + k) * (3 * k)) := by
      simp

/-! ## Fixed-width local coordinates -/

/-- Enumerate the `3 * k` incident variables of a legitimate equation tuple. -/
def localSupportEquiv
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) :
    Fin (3 * k) ≃ U.biUnion I.inst.vars :=
  (Finset.orderIsoOfFin (U.biUnion I.inst.vars) (by
    rw [card_biUnion_vars (legit_of_mem_legitTuples hU)]
    rw [card_of_mem_legitTuples hU])).toEquiv

/-- Read a supported ambient row matrix on the fixed local coordinate type `Fin (3 * k)`. -/
def supportedRowMatrixCodeToFixedLocal
    (I : BundledThreeLin) {ell k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k)
    (bits : SupportedRowMatrixCode (ell + k) I.n (U.biUnion I.inst.vars)) :
    Fin (ell + k) → Fin (3 * k) → Bool :=
  fun i j => bits.1 i (localSupportEquiv I hU j)

/-- Extend fixed local row bits by zero outside the incident-variable support. -/
def fixedLocalRowMatrixCodeToSupported
    (I : BundledThreeLin) {ell k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k)
    (bits : Fin (ell + k) → Fin (3 * k) → Bool) :
    SupportedRowMatrixCode (ell + k) I.n (U.biUnion I.inst.vars) :=
  localRowMatrixCodeToSupported (U.biUnion I.inst.vars)
    (fun i j => bits i ((localSupportEquiv I hU).symm j))

theorem fixedLocalRowMatrixCodeToSupported_toFixedLocal
    (I : BundledThreeLin) {ell k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k)
    (bits : Fin (ell + k) → Fin (3 * k) → Bool) :
    supportedRowMatrixCodeToFixedLocal I hU
      (fixedLocalRowMatrixCodeToSupported I hU bits) = bits := by
  funext i j
  change (if h : (localSupportEquiv I hU j).1 ∈ U.biUnion I.inst.vars then
      bits i ((localSupportEquiv I hU).symm
        ⟨(localSupportEquiv I hU j).1, h⟩) else false) = bits i j
  rw [dite_eq_left (localSupportEquiv I hU j).2]
  simp

theorem fixedLocalRowMatrixCodeToSupported_of_toFixedLocal
    (I : BundledThreeLin) {ell k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k)
    (bits : SupportedRowMatrixCode (ell + k) I.n (U.biUnion I.inst.vars)) :
    fixedLocalRowMatrixCodeToSupported I hU
      (supportedRowMatrixCodeToFixedLocal I hU bits) = bits := by
  apply Subtype.ext
  funext i j
  by_cases hj : j ∈ U.biUnion I.inst.vars
  · change (if h : j ∈ U.biUnion I.inst.vars then
        supportedRowMatrixCodeToFixedLocal I hU bits i
          ((localSupportEquiv I hU).symm ⟨j, h⟩) else false) = bits.1 i j
    rw [dite_eq_left hj]
    change bits.1 i ((localSupportEquiv I hU)
      ((localSupportEquiv I hU).symm ⟨j, hj⟩)) = bits.1 i j
    simp
  · change (if h : j ∈ U.biUnion I.inst.vars then
        supportedRowMatrixCodeToFixedLocal I hU bits i
          ((localSupportEquiv I hU).symm ⟨j, h⟩) else false) = bits.1 i j
    rw [dite_eq_right hj]
    exact (bits.2 i j hj).symm

theorem fixedLocalRowMatrixCodeToSupported_eq_cast
    (I : BundledThreeLin) {ell k : ℕ}
    {U U' : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k)
    (hU' : U' ∈ legitTuples I.inst k)
    (hEq : U' = U)
    (bits : SupportedRowMatrixCode (ell + k) I.n (U.biUnion I.inst.vars)) :
    fixedLocalRowMatrixCodeToSupported I hU'
        (supportedRowMatrixCodeToFixedLocal I hU bits) =
      cast (congrArg
        (fun T : Finset (Fin I.m) =>
          SupportedRowMatrixCode (ell + k) I.n (T.biUnion I.inst.vars)) hEq.symm) bits := by
  cases hEq
  simpa using fixedLocalRowMatrixCodeToSupported_of_toFixedLocal I hU bits

/-- A fixed-width Boolean table for a global block witness, with a full equation-subset header. -/
abbrev FixedWidthGlobalBlockWitnessCode (I : BundledThreeLin) (ell k : ℕ) :=
  (Fin I.m → Bool) × (Fin (ell + k) → Fin (3 * k) → Bool)

/-- Decode the fixed-width witness table after validating its equation subset. -/
def fixedWidthGlobalBlockWitnessDecode? (I : BundledThreeLin) (ell k : ℕ)
    (code : FixedWidthGlobalBlockWitnessCode I ell k) :
    Option (GlobalBlockVertex I.inst ell k) :=
  if hU : bitsFinset code.1 ∈ legitTuples I.inst k then
    supportedGlobalBlockWitnessDecode? I ell k
      ⟨⟨bitsFinset code.1, hU⟩,
        fixedLocalRowMatrixCodeToSupported I hU code.2⟩
  else
    none

theorem fixedWidthGlobalBlockWitnessCode_card
    (I : BundledThreeLin) (ell k : ℕ) :
    Fintype.card (FixedWidthGlobalBlockWitnessCode I ell k) =
      2 ^ (I.m + (ell + k) * (3 * k)) := by
  simp only [FixedWidthGlobalBlockWitnessCode, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  calc
    2 ^ I.m * (2 ^ (3 * k)) ^ (ell + k) =
        2 ^ I.m * 2 ^ ((3 * k) * (ell + k)) := by rw [← pow_mul]
    _ = 2 ^ (I.m + (3 * k) * (ell + k)) := by rw [← pow_add]
    _ = 2 ^ (I.m + (ell + k) * (3 * k)) := by rw [Nat.mul_comm]

/-- The all-zero table used to totalize invalid fixed-width witness bitstrings. -/
def fixedWidthGlobalBlockWitnessDefault (I : BundledThreeLin) (ell k : ℕ) :
    FixedWidthGlobalBlockWitnessCode I ell k :=
  (fun _ => false, fun _ _ => false)

/-- The canonical bit encoding of the fixed-width local-support witness table. -/
def canonicalFixedWidthGlobalBlockWitnessEncoding
    (I : BundledThreeLin) (ell k : ℕ) :
    CanonicalBitEncoding (FixedWidthGlobalBlockWitnessCode I ell k) where
  bits := I.m + (ell + k) * (3 * k)
  fits := by
    rw [fixedWidthGlobalBlockWitnessCode_card]
  default := fixedWidthGlobalBlockWitnessDefault I ell k

@[simp] theorem canonicalFixedWidthGlobalBlockWitnessEncoding_decode_encode
    (I : BundledThreeLin) (ell k : ℕ)
    (code : FixedWidthGlobalBlockWitnessCode I ell k) :
    (canonicalFixedWidthGlobalBlockWitnessEncoding I ell k).decode
        ((canonicalFixedWidthGlobalBlockWitnessEncoding I ell k).encode code) = code :=
  CanonicalBitEncoding.decode_encode _ _

/-- Every global block vertex has a fixed-width local-support code. -/
theorem exists_fixedWidthGlobalBlockWitnessCode_decode
    (I : BundledThreeLin) {ell k : ℕ}
    (x : GlobalBlockVertex I.inst ell k) :
    ∃ code : FixedWidthGlobalBlockWitnessCode I ell k,
      fixedWidthGlobalBlockWitnessDecode? I ell k code = some x := by
  rcases x with ⟨⟨U, hU⟩, ⟨W, hW⟩⟩
  let x' : GlobalBlockVertex I.inst ell k :=
    ⟨⟨U, hU⟩, ⟨W, hW⟩⟩
  obtain ⟨bits, hbits⟩ := exists_supportedRowMatrixCode_of_globalBlockVertex I x'
  dsimp [x'] at bits hbits
  let localBits := supportedRowMatrixCodeToFixedLocal I hU bits
  refine ⟨(finsetBits U, localBits), ?_⟩
  dsimp [fixedWidthGlobalBlockWitnessDecode?]
  have hUcode : bitsFinset (finsetBits U) ∈ legitTuples I.inst k := by
    rw [bitsFinset_finsetBits]
    exact hU
  rw [dite_eq_left hUcode]
  have hUeq : bitsFinset (finsetBits U) = U := bitsFinset_finsetBits U
  have hbits' : rowMatrixDecode bits.1 = W := by
    simpa using hbits
  have hdecode : supportedGlobalBlockWitnessDecode? I ell k
      ⟨⟨U, hU⟩, bits⟩ = some x' := by
    unfold supportedGlobalBlockWitnessDecode?
    dsimp [x']
    rw [hbits']
    have hW' : ∃ a : AVertex I.inst k ell, a.U = U ∧ a.span = W := by
      simpa using hW
    have hconditions := (aVertex_span_exists_iff I hU W).1 hW'
    simp [globalBlockVertexDecodeCore, hU, hconditions.1,
      hconditions.2.1, hconditions.2.2]
  have hcode :
      (⟨⟨bitsFinset (finsetBits U), hUcode⟩,
        fixedLocalRowMatrixCodeToSupported I hUcode localBits⟩ :
          SupportedGlobalBlockWitnessCode I ell k) =
      ⟨⟨U, hU⟩, bits⟩ := by
    apply Sigma.ext (Subtype.ext hUeq)
    have htransport :
        fixedLocalRowMatrixCodeToSupported I hUcode localBits =
          cast (congrArg
            (fun T : Finset (Fin I.m) =>
              SupportedRowMatrixCode (ell + k) I.n
                (T.biUnion I.inst.vars)) hUeq.symm) bits := by
      simpa [localBits] using
        fixedLocalRowMatrixCodeToSupported_eq_cast I hU hUcode hUeq bits
    exact (heq_of_eq htransport).trans
      (cast_heq (congrArg
        (fun T : Finset (Fin I.m) =>
          SupportedRowMatrixCode (ell + k) I.n (T.biUnion I.inst.vars)) hUeq.symm) bits)
  rw [hcode]
  exact hdecode

/-! ## Canonical characteristic tables on the local support -/

/-- Reindex local functions along a finite support enumeration. -/
def localSupportFunctionEquiv {n q : ℕ} {V : Finset (Fin n)}
    (e : Fin q ≃ V) : (V → F2) ≃ₗ[F2] (Fin q → F2) where
  toFun f := fun i => f (e i)
  invFun g := fun v => g (e.symm v)
  left_inv f := by
    funext v
    simp
  right_inv g := by
    funext i
    simp
  map_add' f g := by
    rfl
  map_smul' c f := by
    rfl

/-- Coordinates on the local `3k`-variable space of a legitimate equation tuple. -/
def localCoordSpaceEquiv
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) :
    coordSpace (U.biUnion I.inst.vars) ≃ₗ[F2] (Fin (3 * k) → F2) :=
  (coordSpaceEquiv (U.biUnion I.inst.vars)).trans
    (localSupportFunctionEquiv (localSupportEquiv I hU))

/-- A characteristic table for a subspace of the fixed local `3 * k`-coordinate space. -/
abbrev LocalSubspaceBitString (k : ℕ) := SubspaceBitString (3 * k)

theorem localSubspaceBitString_card (k : ℕ) :
    Fintype.card (LocalSubspaceBitString k) = 2 ^ (2 ^ (3 * k)) := by
  simp [LocalSubspaceBitString, SubspaceBitString]

/-- The canonical bit encoding of a local characteristic table. -/
def canonicalLocalSubspaceBitEncoding (k : ℕ) :
    CanonicalBitEncoding (LocalSubspaceBitString k) where
  bits := 2 ^ (3 * k)
  fits := by
    rw [localSubspaceBitString_card]
  default := fun _ => false

@[simp] theorem canonicalLocalSubspaceBitEncoding_decode_encode
    (k : ℕ) (code : LocalSubspaceBitString k) :
    (canonicalLocalSubspaceBitEncoding k).decode
        ((canonicalLocalSubspaceBitEncoding k).encode code) = code :=
  CanonicalBitEncoding.decode_encode _ _

/-- Embed local vectors back into the ambient coordinate space. -/
def localSubspaceToAmbientLinearMap
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) :
    (Fin (3 * k) → F2) →ₗ[F2] (Fin I.n → F2) :=
  (coordSpace (U.biUnion I.inst.vars)).subtype.comp
    (localCoordSpaceEquiv I hU).symm.toLinearMap

/-- Pull a supported ambient span back to the fixed local coordinate space. -/
def localSubspaceOfBlockSpan
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k)
    (W : Submodule F2 (Fin I.n → F2)) :
    Submodule F2 (Fin (3 * k) → F2) :=
  Submodule.map (localCoordSpaceEquiv I hU).toLinearMap
    (Submodule.comap (coordSpace (U.biUnion I.inst.vars)).subtype W)

/-- Decode a local characteristic table as an ambient subspace. -/
def localSubspaceDecodeToAmbient
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k)
    (bits : LocalSubspaceBitString k) :
    Submodule F2 (Fin I.n → F2) :=
  Submodule.map (localSubspaceToAmbientLinearMap I hU) (subspaceDecode bits)

/-- Encode a supported ambient span by its local characteristic table. -/
def localSubspaceEncodeOfBlockSpan
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k)
    (W : Submodule F2 (Fin I.n → F2)) :
    LocalSubspaceBitString k :=
  subspaceEncode (localSubspaceOfBlockSpan I hU W)

theorem localSubspaceDecodeToAmbient_encodeOfBlockSpan
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k)
    (W : Submodule F2 (Fin I.n → F2))
    (hWle : W ≤ coordSpace (U.biUnion I.inst.vars)) :
    localSubspaceDecodeToAmbient I hU
        (localSubspaceEncodeOfBlockSpan I hU W) = W := by
  unfold localSubspaceDecodeToAmbient localSubspaceEncodeOfBlockSpan
  rw [subspaceDecode_encode]
  apply le_antisymm
  · intro y hy
    rcases (Submodule.mem_map).1 hy with ⟨z, hz, hzy⟩
    rcases (Submodule.mem_map).1 hz with ⟨c, hc, hcz⟩
    change (coordSpace (U.biUnion I.inst.vars)).subtype c ∈ W at hc
    rw [← hzy, ← hcz]
    simpa [localSubspaceToAmbientLinearMap] using hc
  · intro y hy
    have hyC : y ∈ coordSpace (U.biUnion I.inst.vars) := hWle hy
    let c : coordSpace (U.biUnion I.inst.vars) := ⟨y, hyC⟩
    apply (Submodule.mem_map).2
    refine ⟨(localCoordSpaceEquiv I hU) c, ?_, ?_⟩
    · apply (Submodule.mem_map).2
      refine ⟨c, ?_, rfl⟩
      exact hy
    · change (coordSpace (U.biUnion I.inst.vars)).subtype
        ((localCoordSpaceEquiv I hU).symm ((localCoordSpaceEquiv I hU) c)) = y
      simp [c]

/-! ## Local-characteristic global block vertex codes -/

/-- A global block vertex code using a full equation-subset header and a local characteristic
table. -/
abbrev LocalCharacteristicGlobalBlockVertexCode
    (I : BundledThreeLin) (k : ℕ) :=
  (Fin I.m → Bool) × LocalSubspaceBitString k

/-- Decode a local-characteristic global block vertex code. -/
def localCharacteristicGlobalBlockVertexDecode? (I : BundledThreeLin) (ell k : ℕ)
    (code : LocalCharacteristicGlobalBlockVertexCode I k) :
    Option (GlobalBlockVertex I.inst ell k) :=
  if hU : bitsFinset code.1 ∈ legitTuples I.inst k then
    globalBlockVertexDecodeCore I ell k (bitsFinset code.1)
      (localSubspaceDecodeToAmbient I hU code.2)
  else
    none

/-- Encode a global block vertex by the characteristic table of its local span. -/
noncomputable def localCharacteristicGlobalBlockVertexEncode
    (I : BundledThreeLin) {ell k : ℕ}
    (x : GlobalBlockVertex I.inst ell k) :
    LocalCharacteristicGlobalBlockVertexCode I k :=
  (finsetBits x.1.1, localSubspaceEncodeOfBlockSpan I x.1.2 x.2.1)

theorem localCharacteristicGlobalBlockVertexCode_card
    (I : BundledThreeLin) (k : ℕ) :
    Fintype.card (LocalCharacteristicGlobalBlockVertexCode I k) =
      2 ^ (I.m + 2 ^ (3 * k)) := by
  simp only [LocalCharacteristicGlobalBlockVertexCode, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  rw [← pow_add]

/-- The all-zero local-characteristic table used for invalid codewords. -/
def localCharacteristicGlobalBlockVertexDefault
    (I : BundledThreeLin) (k : ℕ) :
    LocalCharacteristicGlobalBlockVertexCode I k :=
  (fun _ => false, fun _ => false)

/-- The canonical wire encoding for local-characteristic global block vertices. -/
def canonicalLocalCharacteristicGlobalBlockVertexEncoding
    (I : BundledThreeLin) (k : ℕ) :
    CanonicalBitEncoding (LocalCharacteristicGlobalBlockVertexCode I k) where
  bits := I.m + 2 ^ (3 * k)
  fits := by
    rw [localCharacteristicGlobalBlockVertexCode_card]
  default := localCharacteristicGlobalBlockVertexDefault I k

@[simp] theorem canonicalLocalCharacteristicGlobalBlockVertexEncoding_decode_encode
    (I : BundledThreeLin) (k : ℕ)
    (code : LocalCharacteristicGlobalBlockVertexCode I k) :
    (canonicalLocalCharacteristicGlobalBlockVertexEncoding I k).decode
        ((canonicalLocalCharacteristicGlobalBlockVertexEncoding I k).encode code) = code :=
  CanonicalBitEncoding.decode_encode _ _

theorem localSubspaceDecodeToAmbient_eq_of_finset_eq
    (I : BundledThreeLin) {k : ℕ} {U U' : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k)
    (hU' : U' ∈ legitTuples I.inst k)
    (hEq : U' = U) (bits : LocalSubspaceBitString k) :
    localSubspaceDecodeToAmbient I hU' bits =
      localSubspaceDecodeToAmbient I hU bits := by
  cases hEq
  rfl

theorem globalBlockVertexDecodeCore_eq_of_finset_eq
    (I : BundledThreeLin) {ell k : ℕ} {U U' : Finset (Fin I.m)}
    (hEq : U' = U) (W : Submodule F2 (Fin I.n → F2)) :
    globalBlockVertexDecodeCore I ell k U' W =
      globalBlockVertexDecodeCore I ell k U W := by
  cases hEq
  rfl

@[simp] theorem localCharacteristicGlobalBlockVertexDecode?_encode
    (I : BundledThreeLin) {ell k : ℕ}
    (x : GlobalBlockVertex I.inst ell k) :
    localCharacteristicGlobalBlockVertexDecode? I ell k
        (localCharacteristicGlobalBlockVertexEncode I x) = some x := by
  rcases x with ⟨⟨U, hU⟩, ⟨W, hW⟩⟩
  let x' : GlobalBlockVertex I.inst ell k :=
    ⟨⟨U, hU⟩, ⟨W, hW⟩⟩
  have hWle : W ≤ coordSpace (U.biUnion I.inst.vars) := by
    rw [← I.inst.varSpace_eq_coordSpace U]
    exact blockVertex_le_varSpace ⟨W, hW⟩
  dsimp [localCharacteristicGlobalBlockVertexDecode?,
    localCharacteristicGlobalBlockVertexEncode]
  have hUcode : bitsFinset (finsetBits U) ∈ legitTuples I.inst k := by
    rw [bitsFinset_finsetBits]
    exact hU
  rw [dite_eq_left hUcode]
  have hUeq : bitsFinset (finsetBits U) = U := bitsFinset_finsetBits U
  have hlocal : localSubspaceDecodeToAmbient I hUcode
      (localSubspaceEncodeOfBlockSpan I hU W) = W := by
    rw [localSubspaceDecodeToAmbient_eq_of_finset_eq I hU hUcode hUeq]
    exact localSubspaceDecodeToAmbient_encodeOfBlockSpan I hU W hWle
  rw [hlocal]
  rw [globalBlockVertexDecodeCore_eq_of_finset_eq I hUeq W]
  have hW' : ∃ a : AVertex I.inst k ell, a.U = U ∧ a.span = W := by
    simpa using hW
  have hconditions := (aVertex_span_exists_iff I hU W).1 hW'
  simp [globalBlockVertexDecodeCore, hU, hconditions.1,
    hconditions.2.1, hconditions.2.2]

/-! ## Compact row-matrix codes for global block vertices -/

/-- A KMS global block vertex code with one row for each dimension of its span. -/
abbrev RowGlobalBlockVertexCode (I : BundledThreeLin) (ell k : ℕ) :=
  (Fin I.m → Bool) × RowMatrixCode (ell + k) I.n

/-- Encode a global block vertex by its equation-subset bits and the `ell + k` rows of the chosen
full-row-rank matrix of its span. -/
noncomputable def rowGlobalBlockVertexEncode (I : BundledThreeLin) {ell k : ℕ}
    (x : GlobalBlockVertex I.inst ell k) : RowGlobalBlockVertexCode I ell k := by
  classical
  have hrank : Module.finrank F2 x.2.1 = ell + k := by
    have hv := blockVertex_finrank x.2
    rw [card_of_mem_legitTuples x.1.2] at hv
    exact hv
  exact (finsetBits x.1.1, rowMatrixEncode x.2.1 hrank)

/-- Decode a row-matrix global block vertex code: span the rows and validate with
`globalBlockVertexDecodeCore`. -/
def rowGlobalBlockVertexDecode? (I : BundledThreeLin) (ell k : ℕ)
    (code : RowGlobalBlockVertexCode I ell k) :
    Option (GlobalBlockVertex I.inst ell k) :=
  globalBlockVertexDecodeCore I ell k
    (bitsFinset code.1) (rowMatrixDecode code.2)

theorem rowGlobalBlockVertexCode_card (I : BundledThreeLin) (ell k : ℕ) :
    Fintype.card (RowGlobalBlockVertexCode I ell k) =
      2 ^ (I.m + (ell + k) * I.n) := by
  simp only [RowGlobalBlockVertexCode, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  calc
    2 ^ I.m * (2 ^ I.n) ^ (ell + k) =
        2 ^ I.m * 2 ^ (I.n * (ell + k)) := by rw [← pow_mul]
    _ = 2 ^ (I.m + I.n * (ell + k)) := by rw [← pow_add]
    _ = 2 ^ (I.m + (ell + k) * I.n) := by rw [Nat.mul_comm]

@[simp] theorem rowGlobalBlockVertexDecode?_encode
    (I : BundledThreeLin) {ell k : ℕ}
    (x : GlobalBlockVertex I.inst ell k) :
    rowGlobalBlockVertexDecode? I ell k (rowGlobalBlockVertexEncode I x) = some x := by
  rcases x with ⟨⟨U, hU⟩, ⟨W, hW⟩⟩
  have hrank : Module.finrank F2 W = ell + k := by
    calc
      Module.finrank F2 W =
          Module.finrank F2 (⟨W, hW⟩ : BlockVertex I.inst ell k U).1 := rfl
      _ = ell + U.card := blockVertex_finrank ⟨W, hW⟩
      _ = ell + k := by rw [card_of_mem_legitTuples hU]
  have hW' : ∃ a : AVertex I.inst k ell, a.U = U ∧ a.span = W := by
    simpa using hW
  change globalBlockVertexDecodeCore I ell k
      (bitsFinset (finsetBits U)) (rowMatrixDecode (rowMatrixEncode W hrank)) =
    some ⟨⟨U, hU⟩, ⟨W, hW⟩⟩
  rw [bitsFinset_finsetBits, rowMatrixDecode_encode W hrank]
  have hconditions := (aVertex_span_exists_iff I hU W).1 hW'
  simp [globalBlockVertexDecodeCore, hU, hconditions.1,
    hconditions.2.1, hconditions.2.2]

/-! ## Edge-code round trip -/

/-- The code of the constraint on the edge `(x, y)` of the global block game, or `none` if `x` and
`y` are not adjacent. -/
def globalBlockGameConstraintCode
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) (x y : GlobalBlockVertex I.inst ell k) :
    Option (ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) :=
  (globalBlockGameConstraint hthin hell x y).map constraintEncode

/-- Decode an optional constraint code; `none` and invalid codes decode to `none`. -/
def constraintDecodeOption? {n t : ℕ}
    (code : Option (ConstraintCode n t)) : Option (Constraint n t) :=
  code.bind constraintDecode?

theorem globalBlockGameConstraintCode_decode
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) (x y : GlobalBlockVertex I.inst ell k) :
    constraintDecodeOption? (globalBlockGameConstraintCode hthin hell x y) =
      globalBlockGameConstraint hthin hell x y := by
  cases h : globalBlockGameConstraint hthin hell x y with
  | none => simp [globalBlockGameConstraintCode, constraintDecodeOption?, h]
  | some c => simp [globalBlockGameConstraintCode, constraintDecodeOption?, h]

/-! ## Local-characteristic edge evaluator -/

/-- Evaluate a KMS edge directly from two local-characteristic vertex codes. -/
def localCharacteristicGlobalBlockGameConstraintCode?
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell)
    (a b : LocalCharacteristicGlobalBlockVertexCode I k) :
    Option (ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) :=
  match localCharacteristicGlobalBlockVertexDecode? I ell k a,
      localCharacteristicGlobalBlockVertexDecode? I ell k b with
  | some x, some y => globalBlockGameConstraintCode hthin hell x y
  | _, _ => none

@[simp] theorem localCharacteristicGlobalBlockGameConstraintCode?_encode
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) (x y : GlobalBlockVertex I.inst ell k) :
    localCharacteristicGlobalBlockGameConstraintCode? hthin hell
        (localCharacteristicGlobalBlockVertexEncode I x)
        (localCharacteristicGlobalBlockVertexEncode I y) =
      globalBlockGameConstraintCode hthin hell x y := by
  simp [localCharacteristicGlobalBlockGameConstraintCode?]

theorem localCharacteristicGlobalBlockVertexPairCode_card
    (I : BundledThreeLin) (k : ℕ) :
    Fintype.card
        (LocalCharacteristicGlobalBlockVertexCode I k ×
          LocalCharacteristicGlobalBlockVertexCode I k) =
      2 ^ (2 * (I.m + 2 ^ (3 * k))) := by
  rw [Fintype.card_prod, localCharacteristicGlobalBlockVertexCode_card,
    ← pow_add]
  congr 1
  omega

/-! ## Canonical local-characteristic codes for the BLC target -/

theorem localCharacteristicGlobalBlockVertexEncode_injective
    (I : BundledThreeLin) {ell k : ℕ} :
    Function.Injective
      (localCharacteristicGlobalBlockVertexEncode I :
        GlobalBlockVertex I.inst ell k →
          LocalCharacteristicGlobalBlockVertexCode I k) := by
  intro x y hxy
  have hdecode := congrArg (localCharacteristicGlobalBlockVertexDecode? I ell k) hxy
  simpa using hdecode

/-- The canonical image of valid global vertices in the local-characteristic code space. -/
def localCharacteristicGlobalBlockVertexCodeImage
    (I : BundledThreeLin) (ell k : ℕ) :
    Finset (LocalCharacteristicGlobalBlockVertexCode I k) :=
  (Finset.univ : Finset (GlobalBlockVertex I.inst ell k)).image
    (localCharacteristicGlobalBlockVertexEncode I)

theorem localCharacteristicGlobalBlockVertexCodeImage_card
    (I : BundledThreeLin) (ell k : ℕ) :
    (localCharacteristicGlobalBlockVertexCodeImage I ell k).card =
      Fintype.card (GlobalBlockVertex I.inst ell k) := by
  classical
  calc
    (localCharacteristicGlobalBlockVertexCodeImage I ell k).card =
        (Finset.univ : Finset (GlobalBlockVertex I.inst ell k)).card :=
      Finset.card_image_of_injective _
        (localCharacteristicGlobalBlockVertexEncode_injective I)
    _ = Fintype.card (GlobalBlockVertex I.inst ell k) := Finset.card_univ

theorem localCharacteristicGlobalBlockVertexEncode_mem_codeImage
    (I : BundledThreeLin) {ell k : ℕ}
    (x : GlobalBlockVertex I.inst ell k) :
    localCharacteristicGlobalBlockVertexEncode I x ∈
      localCharacteristicGlobalBlockVertexCodeImage I ell k := by
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

/-- A local-characteristic code for one vertex of the finite BLC target. -/
abbrev LocalCharacteristicBLCVertexCode
    (I : BundledThreeLin) (ell k : ℕ) :=
  LocalCharacteristicGlobalBlockVertexCode I k × Boolean.BooleanCube (2 ^ ell)

theorem localCharacteristicBLCVertexCode_card
    (I : BundledThreeLin) (ell k : ℕ) :
    Fintype.card (LocalCharacteristicBLCVertexCode I ell k) =
      2 ^ ((I.m + 2 ^ (3 * k)) + 2 ^ ell) := by
  rw [Fintype.card_prod, localCharacteristicGlobalBlockVertexCode_card]
  simp only [Boolean.BooleanCube, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← pow_add]

/-- The all-zero BLC endpoint code, the default value of its canonical bit encoding. -/
def localCharacteristicBLCVertexDefault
    (I : BundledThreeLin) (ell k : ℕ) :
    LocalCharacteristicBLCVertexCode I ell k :=
  (localCharacteristicGlobalBlockVertexDefault I k, fun _ => false)

/-- The canonical wire encoding of BLC endpoint codes, of width `(m + 2^(3k)) + 2^ell`. -/
def canonicalLocalCharacteristicBLCVertexEncoding
    (I : BundledThreeLin) (ell k : ℕ) :
    CanonicalBitEncoding (LocalCharacteristicBLCVertexCode I ell k) where
  bits := (I.m + 2 ^ (3 * k)) + 2 ^ ell
  fits := by
    rw [localCharacteristicBLCVertexCode_card]
  default := localCharacteristicBLCVertexDefault I ell k

@[simp] theorem canonicalLocalCharacteristicBLCVertexEncoding_decode_encode
    (I : BundledThreeLin) (ell k : ℕ)
    (code : LocalCharacteristicBLCVertexCode I ell k) :
    (canonicalLocalCharacteristicBLCVertexEncoding I ell k).decode
        ((canonicalLocalCharacteristicBLCVertexEncoding I ell k).encode code) = code :=
  CanonicalBitEncoding.decode_encode _ _

/-- The finite set of valid BLC endpoint codes: valid vertex codes paired with every cube point. -/
def localCharacteristicBLCVertexCodeImage
    (I : BundledThreeLin) (ell k : ℕ) :
    Finset (LocalCharacteristicBLCVertexCode I ell k) :=
  (localCharacteristicGlobalBlockVertexCodeImage I ell k).product
    (Finset.univ : Finset (Boolean.BooleanCube (2 ^ ell)))

theorem localCharacteristicBLCVertexCodeImage_card
    (I : BundledThreeLin) (ell k : ℕ) :
    (localCharacteristicBLCVertexCodeImage I ell k).card =
      Fintype.card (GlobalBlockVertex I.inst ell k) * 2 ^ (2 ^ ell) := by
  simp [localCharacteristicBLCVertexCodeImage,
    localCharacteristicGlobalBlockVertexCodeImage_card, Boolean.BooleanCube]

/-- The BLC weight of a local-characteristic code depends only on its cube label. -/
def localCharacteristicBLCVertexWeight
    {I : BundledThreeLin} {ell k : ℕ} (p : ℝ)
    (z : LocalCharacteristicBLCVertexCode I ell k) : ℝ :=
  Boolean.MultilinearPoly.cubeWeight (2 ^ ell) p z.2

/-- Evaluate the BLC conflict predicate from two local-characteristic codes. -/
def localCharacteristicBLCConflict?
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell)
    (a b : LocalCharacteristicBLCVertexCode I ell k) : Prop :=
  match localCharacteristicGlobalBlockVertexDecode? I ell k a.1,
      localCharacteristicGlobalBlockVertexDecode? I ell k b.1 with
  | some x, some y =>
      ∃ c, globalBlockGameConstraint hthin hell x y = some c ∧
        ¬ TransitiveFamily.cloudCompatible c a.2 b.2
  | _, _ => False

@[simp] theorem localCharacteristicBLCConflict?_encode_iff
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell)
    (x y : GlobalBlockVertex I.inst ell k)
    (A B : Boolean.BooleanCube (2 ^ ell)) :
    localCharacteristicBLCConflict? hthin hell
        (localCharacteristicGlobalBlockVertexEncode I x, A)
        (localCharacteristicGlobalBlockVertexEncode I y, B) ↔
      BiasedLongCodeGraph.conflict (globalBlockGame hthin hell)
        (x, A) (y, B) := by
  simp [localCharacteristicBLCConflict?, BiasedLongCodeGraph.conflict,
    globalBlockGame]

/-- The finite ordered BLC conflict table on canonical local-characteristic endpoint codes. -/
def localCharacteristicBLCRelationTable
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    Finset
      (LocalCharacteristicBLCVertexCode I ell k ×
        LocalCharacteristicBLCVertexCode I ell k) := by
  classical
  exact (localCharacteristicBLCVertexCodeImage I ell k).product
      (localCharacteristicBLCVertexCodeImage I ell k) |>.filter
    (fun z => localCharacteristicBLCConflict? hthin hell z.1 z.2)

@[simp] theorem mem_localCharacteristicBLCRelationTable_iff
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell)
    (z : LocalCharacteristicBLCVertexCode I ell k ×
      LocalCharacteristicBLCVertexCode I ell k) :
    z ∈ localCharacteristicBLCRelationTable hthin hell ↔
      z ∈ (localCharacteristicBLCVertexCodeImage I ell k).product
        (localCharacteristicBLCVertexCodeImage I ell k) ∧
        localCharacteristicBLCConflict? hthin hell z.1 z.2 := by
  simp [localCharacteristicBLCRelationTable]

theorem localCharacteristicBLCRelationTable_card_le
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    (localCharacteristicBLCRelationTable (k := k) hthin hell).card ≤
      (localCharacteristicBLCVertexCodeImage I ell k).card ^ 2 := by
  classical
  simpa [localCharacteristicBLCRelationTable, pow_two] using
    (Finset.card_filter_le
      ((localCharacteristicBLCVertexCodeImage I ell k).product
        (localCharacteristicBLCVertexCodeImage I ell k))
      (fun z => localCharacteristicBLCConflict? hthin hell z.1 z.2))

theorem localCharacteristicBLCRelationTable_card_le_pow
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    (localCharacteristicBLCRelationTable (k := k) hthin hell).card ≤
      (I.m ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell)) ^ 2 := by
  have hglobal :=
    OuterPoints.globalBlockVertex_card_le_pow
      (inst := I.inst) (ell := ell) (k := k)
  have hcarrier :
      (localCharacteristicBLCVertexCodeImage I ell k).card ≤
        I.m ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell) := by
    rw [localCharacteristicBLCVertexCodeImage_card]
    have hglobal' :
        Fintype.card (GlobalBlockVertex I.inst ell k) ≤
          I.m ^ k * Grassmann.grCard (2 * k) ell := by
      simpa using hglobal
    exact Nat.mul_le_mul_right (2 ^ (2 ^ ell)) hglobal'
  exact (localCharacteristicBLCRelationTable_card_le (k := k) hthin hell).trans
    (Nat.pow_le_pow_left hcarrier 2)

/-! ## Fixed-width wire for the ordered relation table -/

/-- The fixed-width code type for an ordered pair of local-characteristic BLC endpoints. -/
abbrev LocalCharacteristicBLCOrderedPairCode
    (I : BundledThreeLin) (ell k : ℕ) :=
  LocalCharacteristicBLCVertexCode I ell k ×
    LocalCharacteristicBLCVertexCode I ell k

/-- The exact bit width of an ordered local-characteristic BLC endpoint pair. -/
def localCharacteristicBLCOrderedPairBitWidth
    (I : BundledThreeLin) (ell k : ℕ) : ℕ :=
  2 * ((I.m + 2 ^ (3 * k)) + 2 ^ ell)

/-- The same ordered-pair wire width as a function of the source equation count. -/
def localCharacteristicBLCOrderedPairBitWidthAt
    (ell k n : ℕ) : ℕ :=
  2 * ((n + 2 ^ (3 * k)) + 2 ^ ell)

theorem localCharacteristicBLCOrderedPairBitWidth_eq_at
    (I : BundledThreeLin) (ell k : ℕ) :
    localCharacteristicBLCOrderedPairBitWidth I ell k =
      localCharacteristicBLCOrderedPairBitWidthAt ell k I.m :=
  rfl

theorem localCharacteristicBLCOrderedPairCode_card
    (I : BundledThreeLin) (ell k : ℕ) :
    Fintype.card (LocalCharacteristicBLCOrderedPairCode I ell k) =
      2 ^ localCharacteristicBLCOrderedPairBitWidth I ell k := by
  rw [Fintype.card_prod, localCharacteristicBLCVertexCode_card,
    ← pow_add]
  congr 1
  dsimp [localCharacteristicBLCOrderedPairBitWidth]
  omega

/-- The canonical binary encoding of an ordered local-characteristic BLC endpoint pair. -/
def canonicalLocalCharacteristicBLCOrderedPairEncoding
    (I : BundledThreeLin) (ell k : ℕ) :
    CanonicalBitEncoding (LocalCharacteristicBLCOrderedPairCode I ell k) where
  bits := localCharacteristicBLCOrderedPairBitWidth I ell k
  fits := by
    rw [localCharacteristicBLCOrderedPairCode_card]
  default :=
    (localCharacteristicBLCVertexDefault I ell k,
      localCharacteristicBLCVertexDefault I ell k)

@[simp] theorem canonicalLocalCharacteristicBLCOrderedPairEncoding_decode_encode
    (I : BundledThreeLin) (ell k : ℕ)
    (code : LocalCharacteristicBLCOrderedPairCode I ell k) :
    (canonicalLocalCharacteristicBLCOrderedPairEncoding I ell k).decode
        ((canonicalLocalCharacteristicBLCOrderedPairEncoding I ell k).encode code) = code :=
  CanonicalBitEncoding.decode_encode _ _

/-- The ordered conflict table written as fixed-width Boolean pair strings. -/
def encodedLocalCharacteristicBLCRelationTable
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    Finset
      (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool) := by
  classical
  exact (localCharacteristicBLCRelationTable (I := I) (k := k) hthin hell).image
    (canonicalLocalCharacteristicBLCOrderedPairEncoding I ell k).encode

theorem encodedLocalCharacteristicBLCRelationTable_card
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    (encodedLocalCharacteristicBLCRelationTable (k := k) I hthin hell).card =
      (localCharacteristicBLCRelationTable (I := I) (k := k) hthin hell).card := by
  apply Finset.card_image_of_injective
  intro z₁ z₂ hencode
  have hdecode := congrArg
    (canonicalLocalCharacteristicBLCOrderedPairEncoding I ell k).decode hencode
  simpa using hdecode

theorem encodedLocalCharacteristicBLCRelationTable_card_le_pow
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    (encodedLocalCharacteristicBLCRelationTable (k := k) I hthin hell).card ≤
      (I.m ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell)) ^ 2 := by
  rw [encodedLocalCharacteristicBLCRelationTable_card]
  exact localCharacteristicBLCRelationTable_card_le_pow I hthin hell

/-! ## Agreement with the unbundled finite BLC relation -/

/-- Encode one unbundled KMS/BLC endpoint by its local-characteristic vertex code. -/
def localCharacteristicBLCVertexEncode
    (I : BundledThreeLin) {ell k : ℕ}
    (z : GlobalBlockVertex I.inst ell k × Boolean.BooleanCube (2 ^ ell)) :
    LocalCharacteristicBLCVertexCode I ell k :=
  (localCharacteristicGlobalBlockVertexEncode I z.1, z.2)

/-- The finite BLC conflict table on pairs (global block vertex, cube point), stated on the semantic
vertex type rather than on its enumeration by `Fin`. -/
def globalBlockBLCRelationTable
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    Finset
      ((GlobalBlockVertex I.inst ell k × Boolean.BooleanCube (2 ^ ell)) ×
        (GlobalBlockVertex I.inst ell k × Boolean.BooleanCube (2 ^ ell))) := by
  classical
  exact ((Finset.univ : Finset
      (GlobalBlockVertex I.inst ell k × Boolean.BooleanCube (2 ^ ell))).product
      (Finset.univ : Finset
        (GlobalBlockVertex I.inst ell k × Boolean.BooleanCube (2 ^ ell)))).filter
    (fun z => BiasedLongCodeGraph.conflict
      (globalBlockGame hthin hell) z.1 z.2)

/-- The local-characteristic image of the unbundled finite conflict table. -/
def encodedGlobalBlockBLCRelationTable
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    Finset
      (LocalCharacteristicBLCVertexCode I ell k ×
        LocalCharacteristicBLCVertexCode I ell k) := by
  classical
  exact (globalBlockBLCRelationTable (k := k) I hthin hell).image
    (fun z =>
      (localCharacteristicBLCVertexEncode I z.1,
        localCharacteristicBLCVertexEncode I z.2))

/-- The conflict table computed on local-characteristic codes is the image of the semantic conflict
table under the vertex encoding. -/
theorem localCharacteristicBLCRelationTable_eq_image_globalBlockBLCRelationTable
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    localCharacteristicBLCRelationTable (I := I) (k := k) hthin hell =
      encodedGlobalBlockBLCRelationTable (k := k) I hthin hell := by
  classical
  ext z
  simp only [encodedGlobalBlockBLCRelationTable]
  constructor
  · intro hz
    rcases z with ⟨z₁, z₂⟩
    rcases z₁ with ⟨z₁, A⟩
    rcases z₂ with ⟨z₂, B⟩
    have hz' := (mem_localCharacteristicBLCRelationTable_iff
      (I := I) (k := k) hthin hell ((z₁, A), (z₂, B))).1 hz
    rcases Finset.mem_product.mp hz'.1 with ⟨hz₁, hz₂⟩
    have hz₁code := (Finset.mem_product.mp hz₁).1
    have hz₂code := (Finset.mem_product.mp hz₂).1
    obtain ⟨x, _, hencode₁⟩ := Finset.mem_image.mp hz₁code
    obtain ⟨y, _, hencode₂⟩ := Finset.mem_image.mp hz₂code
    refine Finset.mem_image.mpr ⟨((x, A), (y, B)), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      apply (localCharacteristicBLCConflict?_encode_iff hthin hell x y A B).1
      simpa [localCharacteristicBLCVertexEncode, hencode₁, hencode₂] using hz'.2
    · simp [localCharacteristicBLCVertexEncode, hencode₁, hencode₂]
  · intro hz
    obtain ⟨z', hz', hmap⟩ := Finset.mem_image.mp hz
    rcases z' with ⟨⟨x, A⟩, ⟨y, B⟩⟩
    have hz'' := Finset.mem_filter.mp hz'
    have hxa :
        (localCharacteristicGlobalBlockVertexEncode I x, A) ∈
          localCharacteristicBLCVertexCodeImage I ell k := by
      exact Finset.mem_product.mpr ⟨
        localCharacteristicGlobalBlockVertexEncode_mem_codeImage I x,
        Finset.mem_univ _⟩
    have hxb :
        (localCharacteristicGlobalBlockVertexEncode I y, B) ∈
          localCharacteristicBLCVertexCodeImage I ell k := by
      exact Finset.mem_product.mpr ⟨
        localCharacteristicGlobalBlockVertexEncode_mem_codeImage I y,
        Finset.mem_univ _⟩
    have hlocal :
        ((localCharacteristicGlobalBlockVertexEncode I x, A),
          (localCharacteristicGlobalBlockVertexEncode I y, B)) ∈
          localCharacteristicBLCRelationTable (I := I) (k := k) hthin hell := by
      apply (mem_localCharacteristicBLCRelationTable_iff
        (I := I) (k := k) hthin hell _).2
      exact ⟨Finset.mem_product.mpr ⟨hxa, hxb⟩,
        (localCharacteristicBLCConflict?_encode_iff hthin hell x y A B).2 hz''.2⟩
    rw [← hmap]
    exact hlocal

theorem localCharacteristicBLCRelationTable_card_eq_globalBlockBLCRelationTable_card
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    (localCharacteristicBLCRelationTable (I := I) (k := k) hthin hell).card =
      (globalBlockBLCRelationTable (k := k) I hthin hell).card := by
  classical
  rw [localCharacteristicBLCRelationTable_eq_image_globalBlockBLCRelationTable]
  change ((globalBlockBLCRelationTable (k := k) I hthin hell).image _).card = _
  apply Finset.card_image_of_injective
  intro z₁ z₂ hencode
  rcases z₁ with ⟨⟨x₁, A₁⟩, ⟨y₁, B₁⟩⟩
  rcases z₂ with ⟨⟨x₂, A₂⟩, ⟨y₂, B₂⟩⟩
  have hfirst := congrArg Prod.fst hencode
  have hsecond := congrArg Prod.snd hencode
  have hx : x₁ = x₂ := by
    exact localCharacteristicGlobalBlockVertexEncode_injective I
      (congrArg Prod.fst hfirst)
  have hy : y₁ = y₂ := by
    exact localCharacteristicGlobalBlockVertexEncode_injective I
      (congrArg Prod.fst hsecond)
  have hA : A₁ = A₂ := congrArg Prod.snd hfirst
  have hB : B₁ = B₂ := congrArg Prod.snd hsecond
  subst x₂
  subst y₂
  subst A₂
  subst B₂
  rfl

theorem localCharacteristicBLCVertexEncode_injective
    (I : BundledThreeLin) {ell k : ℕ} :
    Function.Injective
      (localCharacteristicBLCVertexEncode I :
        GlobalBlockVertex I.inst ell k × Boolean.BooleanCube (2 ^ ell) →
          LocalCharacteristicBLCVertexCode I ell k) := by
  intro z₁ z₂ hencode
  apply Prod.ext
  · exact localCharacteristicGlobalBlockVertexEncode_injective I
      (congrArg (fun z : LocalCharacteristicBLCVertexCode I ell k => z.1) hencode)
  · exact congrArg (fun z : LocalCharacteristicBLCVertexCode I ell k => z.2) hencode

theorem localCharacteristicBLCVertexWeight_image_sum
    (I : BundledThreeLin) {ell k : ℕ} (p : ℝ)
    (S : Finset
      (GlobalBlockVertex I.inst ell k × Boolean.BooleanCube (2 ^ ell))) :
    (∑ z ∈ S.image (localCharacteristicBLCVertexEncode I),
        localCharacteristicBLCVertexWeight p z) =
      ∑ z ∈ S, Boolean.MultilinearPoly.cubeWeight (2 ^ ell) p z.2 := by
  have hsum :
      (∑ z ∈ S.image (localCharacteristicBLCVertexEncode I),
          localCharacteristicBLCVertexWeight p z) =
        ∑ z ∈ S,
          localCharacteristicBLCVertexWeight p
            (localCharacteristicBLCVertexEncode I z) := by
    rw [Finset.sum_image]
    intro z₁ _ z₂ _ hencode
    exact localCharacteristicBLCVertexEncode_injective I hencode
  simpa [localCharacteristicBLCVertexWeight, localCharacteristicBLCVertexEncode] using hsum

/-- A source-size bound for the number of bits in the encoded conflict table. -/
def localCharacteristicBLCRelationTableWireSizeAt
    (ell k n : ℕ) : ℕ :=
  (n ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell)) ^ 2 *
    localCharacteristicBLCOrderedPairBitWidthAt ell k n

/-- The bit count of the encoded conflict table: its number of entries times the fixed width of one
ordered-pair word. -/
def encodedLocalCharacteristicBLCRelationTableWireSize
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) : ℕ :=
  (encodedLocalCharacteristicBLCRelationTable (k := k) I hthin hell).card *
    localCharacteristicBLCOrderedPairBitWidth I ell k

theorem encodedLocalCharacteristicBLCRelationTableWireSize_le_at
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    encodedLocalCharacteristicBLCRelationTableWireSize (k := k) I hthin hell ≤
      localCharacteristicBLCRelationTableWireSizeAt ell k I.m := by
  unfold encodedLocalCharacteristicBLCRelationTableWireSize
    localCharacteristicBLCRelationTableWireSizeAt
  change
    (encodedLocalCharacteristicBLCRelationTable (k := k) I hthin hell).card *
        localCharacteristicBLCOrderedPairBitWidth I ell k ≤
      (I.m ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell)) ^ 2 *
        localCharacteristicBLCOrderedPairBitWidth I ell k
  exact Nat.mul_le_mul_right _
    (encodedLocalCharacteristicBLCRelationTable_card_le_pow I hthin hell)

/-- For fixed `ell` and `k`, the wire-size bound of the encoded conflict table is polynomial in the
number of source equations. -/
theorem localCharacteristicBLCRelationTableWireSizeAt_polyInN
    (ell k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun n => (localCharacteristicBLCRelationTableWireSizeAt ell k n : ℝ)) := by
  let A : ℕ := 2 ^ (3 * k)
  let B : ℕ := 2 ^ ell
  let C : ℕ := Grassmann.grCard (2 * k) ell
  let D : ℕ := 2 ^ (2 ^ ell)
  let M : ℕ := 2 * (1 + A + B) * (C * D) ^ 2
  let K : ℕ := 2 * k + 1
  refine ⟨(1 + M : ℕ), (K : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 1 + M by omega)
  · exact_mod_cast (Nat.zero_le K)
  · intro n hn
    have hn1 : 1 ≤ n := by omega
    have hA : A ≤ A * n := by
      simpa using Nat.mul_le_mul_left A hn1
    have hB : B ≤ B * n := by
      simpa using Nat.mul_le_mul_left B hn1
    have hwidth : n + A + B ≤ (1 + A + B) * n := by
      calc
        n + A + B ≤ n + A * n + B * n := by
          exact Nat.add_le_add (Nat.add_le_add (le_refl n) hA) hB
        _ = (1 + A + B) * n := by ring
    have hpow :
        (n ^ k * C * D) ^ 2 = (C * D) ^ 2 * n ^ (2 * k) := by
      calc
        (n ^ k * C * D) ^ 2 = (n ^ k * (C * D)) ^ 2 := by
          congr 1
          ring
        _ = (n ^ k) ^ 2 * (C * D) ^ 2 := by rw [mul_pow]
        _ = n ^ (k * 2) * (C * D) ^ 2 := by rw [← pow_mul]
        _ = (C * D) ^ 2 * n ^ (2 * k) := by
          rw [Nat.mul_comm k 2]
          ring
    have hmain :
        (n ^ k * C * D) ^ 2 * (2 * (n + A + B)) ≤
          M * n ^ K := by
      rw [hpow]
      dsimp [M, K]
      calc
        (C * D) ^ 2 * n ^ (2 * k) * (2 * (n + A + B)) ≤
            (C * D) ^ 2 * n ^ (2 * k) * (2 * ((1 + A + B) * n)) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hwidth)
        _ = 2 * (1 + A + B) * (C * D) ^ 2 * n ^ (2 * k + 1) := by
          rw [pow_succ]
          ring
    have hnat :
        localCharacteristicBLCRelationTableWireSizeAt ell k n ≤
          (1 + M) * n ^ K := by
      dsimp [localCharacteristicBLCRelationTableWireSizeAt, A, B, C, D, K]
      calc
        (n ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell)) ^ 2 *
            localCharacteristicBLCOrderedPairBitWidthAt ell k n ≤
            (n ^ k * C * D) ^ 2 * (2 * (n + A + B)) := by
          rfl
        _ ≤ M * n ^ K := hmain
        _ ≤ (1 + M) * n ^ K := by
          exact Nat.mul_le_mul_right _ (by omega)
    have hcast :
        (localCharacteristicBLCRelationTableWireSizeAt ell k n : ℝ) ≤
          ((1 + M : ℕ) : ℝ) * (n : ℝ) ^ (K : ℝ) := by
      exact_mod_cast hnat
    simpa [localCharacteristicBLCRelationTableWireSizeAt, A, B, C, D, M, K,
      Real.rpow_natCast] using hcast

end
end ComputationalEncoding
end UniqueGames.KMS
