import UniqueGames.ConstantRegime.Pinning.Near1.D4SliceCover
import UniqueGames.LinearAlgebraF2.SubmoduleCardTwo
import UniqueGames.ConstantRegime.Pinning.CoverCore.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.FieldTheory.Finiteness

/-!
# ConstantRegime: conditional `d = 4` near-`1` pinning

This file provides:

* a conditional `d = 4` existence theorem from the supported slice-kernel local package;
* finite-dimensional span and cardinality lemmas for local line covers.

The concrete `d = 4` obstruction is in
  `UniqueGames/ConstantRegime/Pinning/Near1/D4Obstruction.lean`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

local instance instAddCommGroupTensorAxiom (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instFintypeTensorAxiom (dims : List ℕ) : Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

local instance instDecidableEqTensorAxiom (dims : List ℕ) : DecidableEq (Tensor dims) :=
  UniqueGames.instDecidableEqTensor (dims := dims)

local instance instModuleTensorAxiom (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

/-- An `F2`-submodule of finrank at most `1` is contained in a single line. -/
theorem submodule_le_span_singleton_of_finrank_le_one
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (U : Submodule F2 V) [Module.Finite F2 U]
    (hU : Module.finrank F2 U ≤ 1) :
    ∃ y : V, U ≤ Submodule.span F2 ({y} : Set V) := by
  by_cases hbot : U = ⊥
  · refine ⟨0, ?_⟩
    simp [hbot]
  · obtain ⟨y, hyU, hyne⟩ := U.ne_bot_iff.mp hbot
    have honele : 1 ≤ Module.finrank F2 U := by
      simpa using (Submodule.one_le_finrank_iff (R := F2) (S := U)).2 hbot
    have hfin_eq_one : Module.finrank F2 U = 1 :=
      le_antisymm hU honele
    let : FiniteDimensional F2 U := FiniteDimensional.of_finrank_eq_succ hfin_eq_one
    refine ⟨y, ?_⟩
    intro x hx
    have hy_sub_ne : (⟨y, hyU⟩ : U) ≠ 0 := by
      intro hy0
      exact hyne (congrArg Subtype.val hy0)
    obtain ⟨c, hc⟩ :=
      exists_smul_eq_of_finrank_eq_one (K := F2) (V := U) hfin_eq_one hy_sub_ne ⟨x, hx⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    exact congrArg Subtype.val hc

/-- Over `F2`, a vector in a singleton span is either `0` or the spanning vector itself. -/
lemma mem_span_singleton_F2_eq_zero_or_eq_near1
    {V : Type*} [AddCommGroup V] [Module F2 V] {x y : V}
    (hx : x ∈ Submodule.span F2 ({y} : Set V)) :
    x = 0 ∨ x = y := by
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  have hcval : c.val = 0 ∨ c.val = 1 := by
    have hc : c.val < 2 := ZMod.val_lt c
    omega
  rcases hcval with h0 | h1
  · left
    rw [← ZMod.natCast_zmod_val c, h0]
    simp
  · right
    rw [← ZMod.natCast_zmod_val c, h1]
    simp

/-- If an `F2`-submodule lies in a union of `K` lines, then its finrank is at most
`log2 (K + 1)`. -/
theorem card_submodule_le_union_lines
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (U : Submodule F2 V)
    (ys : Fin K → V)
    (hU : (U : Set V) ⊆ ⋃ i, (Submodule.span F2 ({ys i} : Set V) : Set V)) :
    Nat.card (↥U) ≤ K + 1 := by
  have hcov : (U : Set V) ⊆ Set.insert 0 (Set.range ys) := by
    intro x hx
    rcases Set.mem_iUnion.mp (hU hx) with ⟨i, hi⟩
    rcases mem_span_singleton_F2_eq_zero_or_eq_near1 hi with rfl | rfl
    · exact Set.mem_insert 0 (Set.range ys)
    · exact Set.mem_insert_of_mem 0 ⟨i, rfl⟩
  have : Finite ↑(Set.insert 0 (Set.range ys)) := ((Set.finite_range ys).insert 0).to_subtype
  let f : U → Set.insert 0 (Set.range ys) := fun x => ⟨x.1, hcov x.2⟩
  have hf : Function.Injective f := by
    intro x x' h
    cases x
    cases x'
    cases h
    rfl
  calc
    Nat.card U ≤ Nat.card (Set.insert 0 (Set.range ys)) := Nat.card_le_card_of_injective f hf
    _ = Set.ncard (Set.insert 0 (Set.range ys)) := Nat.card_coe_set_eq _
    _ ≤ Set.ncard (Set.range ys) + 1 := Set.ncard_insert_le 0 (Set.range ys)
    _ = Nat.card (Set.range ys) + 1 := by rw [Nat.card_coe_set_eq]
    _ ≤ K + 1 := by
      gcongr
      simpa using
        (Nat.card_le_card_of_surjective (Set.rangeFactorization ys) Set.rangeFactorization_surjective)

/-- If an `F2`-submodule lies in a union of `K` lines, then its finrank is at most
`log2 (K + 1)`. -/
theorem finrank_le_log2_of_submodule_le_union_lines
    {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (U : Submodule F2 V)
    (ys : Fin K → V)
    (hU : (U : Set V) ⊆ ⋃ i, (Submodule.span F2 ({ys i} : Set V) : Set V)) :
    Module.finrank F2 U ≤ Nat.log2 (K + 1) := by
  have hcardU : Nat.card U ≤ K + 1 :=
    card_submodule_le_union_lines (U := U) (ys := ys) hU
  have hpow : Nat.card F2 ^ Module.finrank F2 U ≤ K + 1 := by
    calc
      Nat.card F2 ^ Module.finrank F2 U = Nat.card U := by
        symm
        exact Module.natCard_eq_pow_finrank (K := F2) (V := U)
      _ ≤ K + 1 := hcardU
  exact (Nat.le_log2 (Nat.succ_ne_zero K)).2 (by simpa [F2] using hpow)

/-- The local `d = 4` slice-kernel intersection attached to a prefix. -/
noncomputable abbrev d4SliceIntersection (C : TailForcingCore 4)
    {n2 n3 n4 : ℕ} (p : Tensor [n2]) : Submodule F2 (Tensor [n2, n3, n4]) :=
  C.toTailForcingFamily.T [n2, n3, n4] ⊓
    sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p

/-- A packaged `d = 4` slice-kernel local input for a forcing core. -/
structure D4SliceKerLineCoverData (C : TailForcingCore 4) where
  K : ℕ
  GoodPrefix : D4GoodPrefixFamily
  hGood : D4GoodPrefixWitness (C := C) ((1 : ℝ) / 2) GoodPrefix
  hSlice :
    ∀ {n2 n3 n4 : ℕ},
      ∃ ys : Fin K → Tensor [n2, n3, n4],
      ∃ σ : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Fin K,
        ∀ p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)},
          (C.toTailForcingFamily.T [n2, n3, n4]
              ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
            ≤ Submodule.span F2 ({ys (σ p)} : Set (Tensor [n2, n3, n4]))

/-- A weaker `d = 4` slice-kernel local input where the number of covering lines depends on the
dimension triple. This is the plausible local endpoint before any uniformity theorem is proved. -/
structure D4SliceKerLineCoverDataDimDep (C : TailForcingCore 4) where
  GoodPrefix : D4GoodPrefixFamily
  hGood : D4GoodPrefixWitness (C := C) ((1 : ℝ) / 2) GoodPrefix
  K : ℕ × ℕ × ℕ → ℕ
  hSlice :
    ∀ {n2 n3 n4 : ℕ},
      ∃ ys : Fin (K (n2, n3, n4)) → Tensor [n2, n3, n4],
      ∃ σ :
        {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Fin (K (n2, n3, n4)),
        ∀ p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)},
          (C.toTailForcingFamily.T [n2, n3, n4]
              ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
            ≤ Submodule.span F2 ({ys (σ p)} : Set (Tensor [n2, n3, n4]))

/-- A sharper local `d = 4` input: for each good prefix, choose a single line containing the
corresponding slice-kernel intersection. -/
structure D4PrefixLineChoiceData (C : TailForcingCore 4) where
  GoodPrefix : D4GoodPrefixFamily
  hGood : D4GoodPrefixWitness (C := C) ((1 : ℝ) / 2) GoodPrefix
  chooseLine :
    ∀ {n2 n3 n4 : ℕ},
      {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Tensor [n2, n3, n4]
  hChoose :
    ∀ {n2 n3 n4 : ℕ} (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
      (C.toTailForcingFamily.T [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
        ≤ Submodule.span F2 ({chooseLine p} : Set (Tensor [n2, n3, n4]))

/-- One chosen line per good prefix yields the dimension-dependent slice-kernel cover data, with
the number of lines equal to the number of good prefixes in that dimension triple. -/
noncomputable def d4SliceKerLineCoverDataDimDep_of_prefixLineChoiceData
    {C : TailForcingCore 4} (S : D4PrefixLineChoiceData C) :
    D4SliceKerLineCoverDataDimDep C := by
  classical
  refine
    { GoodPrefix := S.GoodPrefix
      hGood := S.hGood
      K := fun dims =>
        Fintype.card {p : Tensor [dims.1] // p ∈ S.GoodPrefix dims}
      hSlice := ?_ }
  intro n2 n3 n4
  let Prefix :=
    {p : Tensor [n2] // p ∈ S.GoodPrefix (n2, n3, n4)}
  let equivFin : Prefix ≃ Fin (Fintype.card Prefix) :=
    Fintype.equivFin Prefix
  refine ⟨fun i => S.chooseLine (equivFin.symm i), equivFin, ?_⟩
  intro p x hx
  simpa using S.hChoose p hx

/-- If every good-prefix slice-kernel intersection has dimension at most `1`, then the `d = 4`
local data reduces to one chosen line per good prefix. -/
noncomputable def d4PrefixLineChoiceData_of_intersection_finrank_le_one
    (C : TailForcingCore 4)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C) ((1 : ℝ) / 2) GoodPrefix)
    (hDim :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        Module.finrank F2
          (d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1) ≤ 1) :
    D4PrefixLineChoiceData C := by
  classical
  refine
    { GoodPrefix := GoodPrefix
      hGood := hGood
      chooseLine := ?_
      hChoose := ?_ }
  · intro n2 n3 n4 p
    exact Classical.choose (@submodule_le_span_singleton_of_finrank_le_one
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      inferInstance
      (hDim p))
  · intro n2 n3 n4 p
    exact Classical.choose_spec (@submodule_le_span_singleton_of_finrank_le_one
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      inferInstance
      (hDim p))

/-- If every good-prefix slice-kernel intersection has cardinality at most `2`, then the `d = 4`
local data reduces to one chosen line per good prefix. -/
noncomputable def d4PrefixLineChoiceData_of_intersection_card_le_two
    (C : TailForcingCore 4)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C) ((1 : ℝ) / 2) GoodPrefix)
    (hCard :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        Nat.card
          (↥(d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1)) ≤ 2) :
    D4PrefixLineChoiceData C := by
  classical
  refine
    { GoodPrefix := GoodPrefix
      hGood := hGood
      chooseLine := ?_
      hChoose := ?_ }
  · intro n2 n3 n4 p
    exact Classical.choose (@submodule_le_span_of_card_le_two
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (UniqueGames.instFintypeTensor (dims := [n2, n3, n4]))
      (d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      (hCard p))
  · intro n2 n3 n4 p
    exact Classical.choose_spec (@submodule_le_span_of_card_le_two
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (UniqueGames.instFintypeTensor (dims := [n2, n3, n4]))
      (d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      (hCard p))

/-- A uniform slice-kernel cover gives a dimension-dependent one by forgetting the uniformity. -/
def D4SliceKerLineCoverData.toDimDep {C : TailForcingCore 4}
    (S : D4SliceKerLineCoverData C) :
    D4SliceKerLineCoverDataDimDep C where
  GoodPrefix := S.GoodPrefix
  hGood := S.hGood
  K := fun _ => S.K
  hSlice := S.hSlice

/-- The dimension-dependent local package yields the corresponding supported triangular cover
statement at `τ = 1 / 2`. -/
theorem triangularCoverParamsSupported_d4_of_sliceKerLineCoverDataDimDep
    (C : TailForcingCore 4) (S : D4SliceKerLineCoverDataDimDep C) :
    TriangularCoverParamsSupportedDimDep
      (F := C.toTailForcingFamily) (GoodPrefix := liftD4GoodPrefix S.GoodPrefix)
      (τ := (1 : ℝ) / 2) (d4DimDepK S.K) := by
  exact triangularCoverParamsSupported_d4_of_sliceKer_lineCover_dimDep
    (C := C) (τ := (1 : ℝ) / 2) (K := S.K) (by norm_num) (by norm_num) S.GoodPrefix S.hSlice

/-- Forgetting the good-prefix witness turns the dimension-dependent local package into the
corresponding plain triangular cover statement at `τ = 1 / 2`. -/
theorem triangularCoverParamsDimDep_d4_of_sliceKerLineCoverDataDimDep
    (C : TailForcingCore 4) (S : D4SliceKerLineCoverDataDimDep C)
    (hUpgrade :
      ∀ {n1 : ℕ} {tailDims : List ℕ} (r : Tensor (n1 :: tailDims)),
        mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - (1 : ℝ) / 2 →
          TriangularConstraints (F := C.toTailForcingFamily) (n1 := n1) (tailDims := tailDims) r →
            TriangularConstraintsSupported
              (F := C.toTailForcingFamily)
              (GoodPrefix := liftD4GoodPrefix S.GoodPrefix)
              (n1 := n1) (tailDims := tailDims) r) :
    TriangularCoverParamsDimDep
      (F := C.toTailForcingFamily) (τ := (1 : ℝ) / 2) (d4DimDepK S.K) := by
  exact
    TriangularCoverParamsSupportedDimDep.toTriangularCoverParamsDimDep
      (F := C.toTailForcingFamily)
      (GoodPrefix := liftD4GoodPrefix S.GoodPrefix)
      (τ := (1 : ℝ) / 2)
      (K := d4DimDepK S.K)
      (h := triangularCoverParamsSupported_d4_of_sliceKerLineCoverDataDimDep (C := C) S)
      hUpgrade

/-- Conditional `d = 4` near-`1` pinning from the supported slice-kernel local theorem. -/
theorem near1Pinning_exists_d4_of_sliceKerLineCoverData
    (C : TailForcingCore 4) (S : D4SliceKerLineCoverData C) :
    ∃ (τ : ℝ) (K : ℕ), Near1PinningParams 4 τ K := by
  exact near1Pinning_exists_of_sliceKer_lineCover
    (C := C) S.GoodPrefix S.hGood S.hSlice

/-- Wrapper for the same conditional `d = 4` theorem when the forcing core comes from a
`TailNear1CoverCore`. -/
theorem near1Pinning_exists_d4_of_tailNear1CoverCore
    (C : TailNear1CoverCore 4)
    (S : D4SliceKerLineCoverData (TailNear1CoverCore.toTailForcingCore (C := C))) :
    ∃ (τ : ℝ) (K : ℕ), Near1PinningParams 4 τ K := by
  exact near1Pinning_exists_d4_of_sliceKerLineCoverData
    (C := TailNear1CoverCore.toTailForcingCore (C := C)) S

end

end UniqueGames.ConstantRegime
