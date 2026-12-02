import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.Cover
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingRelations
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# ConstantRegime: local `d = 4` cover from killed generators plus tail nullity

For separated generators `ysCore i = q_i ⊗ t_i`, the good-prefix slice-kernel intersection is
spanned by:

* the generators with zero head pairing, and
* one lifted tensor for each basis vector of the surviving tail relation space.

This packages the exact decomposition into an explicit local witness set of size
`|S_0(p)| + dim Rel_p`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4RelationNullity (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4RelationNullity (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instFintypeTensorD4RelationNullity (dims : List ℕ) : Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

noncomputable def pairingKilledGeneratorSet
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2]) : Finset (Tensor [n2, n3, n4]) :=
  (pairingKilledFinset (C := C) head p).image (C.ysCore [n2, n3, n4])

noncomputable def pairingRelationBasisSet
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2]) : Finset (Tensor [n2, n3, n4]) := by
  let rel :=
    pairingTailRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
  let b := Module.Free.chooseBasis F2 rel
  let restGen : (pairingRestIndex (C := C) head p → F2) →ₗ[F2] Tensor [n2, n3, n4] :=
    @GeneratorSplit.restGeneratorLinearCombination
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (ys := C.ysCore [n2, n3, n4])
      (S := pairingKilledFinset (C := C) head p)
  exact
    Finset.univ.image
      (fun i : Module.Free.ChooseBasisIndex F2 rel =>
        restGen (((b i : rel) : pairingRestIndex (C := C) head p → F2)))

noncomputable def pairingNullityWitnessSet
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2]) : Finset (Tensor [n2, n3, n4]) :=
  pairingKilledGeneratorSet (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p
    ∪
  pairingRelationBasisSet (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p

theorem pairingLiftedRelationSubmodule_le_span_pairingRelationBasisSet_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4]) :
    pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      ≤
    Submodule.span F2
      ((pairingRelationBasisSet
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p : Finset _) : Set _) := by
  let rel :=
    pairingTailRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
  let b := Module.Free.chooseBasis F2 rel
  let restGen : (pairingRestIndex (C := C) head p → F2) →ₗ[F2] Tensor [n2, n3, n4] :=
    @GeneratorSplit.restGeneratorLinearCombination
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (ys := C.ysCore [n2, n3, n4])
      (S := pairingKilledFinset (C := C) head p)
  let restGenRel : rel →ₗ[F2] Tensor [n2, n3, n4] := restGen.comp rel.subtype
  intro x hx
  rcases hx with ⟨c, hc, rfl⟩
  let cRel : rel := ⟨c, hc⟩
  have hrepr :
      (∑ i : Module.Free.ChooseBasisIndex F2 rel,
        (b.repr cRel i) • restGen (((b i : rel) : pairingRestIndex (C := C) head p → F2)))
        = restGen c := by
    change
      (∑ i : Module.Free.ChooseBasisIndex F2 rel,
        (b.repr cRel i) • restGenRel (b i)) = restGenRel cRel
    calc
      (∑ i : Module.Free.ChooseBasisIndex F2 rel,
        (b.repr cRel i) • restGenRel (b i))
        =
      ∑ i : Module.Free.ChooseBasisIndex F2 rel,
        restGenRel ((b.repr cRel i) • b i) := by
          simp
      _ = restGenRel (∑ i : Module.Free.ChooseBasisIndex F2 rel, (b.repr cRel i) • b i) := by
          rw [← map_sum]
      _ = restGenRel cRel := by
          exact congrArg restGenRel (b.sum_repr cRel)
  change restGen c ∈
    Submodule.span F2
      ((pairingRelationBasisSet
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p : Finset _) : Set _)
  rw [← hrepr]
  refine Submodule.sum_mem _ ?_
  intro i hi
  refine Submodule.smul_mem _ _ ?_
  apply Submodule.subset_span
  apply Finset.mem_coe.2
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩

theorem inter_sliceKer_le_span_pairingNullityWitnessSet_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      ≤
    Submodule.span F2
      ((pairingNullityWitnessSet
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p : Finset _) : Set _) := by
  let S := pairingKilledFinset (C := C) head p
  have hExact :=
    inter_sliceKer_eq_coreKilledSpan_sup_pairingLiftedRelationSubmodule_of_tensorConcat_pairing
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p) (head := head) (tail := tail) hys
  rw [hExact]
  refine sup_le ?_ ?_
  · have hKilledSubset :
        ((↑S : Set (Fin C.K)).image (C.ysCore [n2, n3, n4]))
          ⊆
        ((pairingNullityWitnessSet
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p : Finset _)
            : Set (Tensor [n2, n3, n4])) := by
      intro x hx
      have hx' :
          x ∈ pairingKilledGeneratorSet
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p := by
        simpa [S, pairingKilledGeneratorSet] using hx
      exact Finset.mem_union.2 <| Or.inl hx'
    change
      Submodule.span F2 (((↑S : Set (Fin C.K)).image (C.ysCore [n2, n3, n4])) : Set _)
        ≤
      Submodule.span F2
        ((pairingNullityWitnessSet
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p : Finset _) : Set _)
    exact Submodule.span_mono hKilledSubset
  · have hRelSpan :
        pairingLiftedRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
          ≤
        Submodule.span F2
          ((pairingRelationBasisSet
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p : Finset _) : Set _) :=
      pairingLiftedRelationSubmodule_le_span_pairingRelationBasisSet_of_tensorConcat_pairing
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail)
    have hRelSubset :
        ((pairingRelationBasisSet
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p : Finset _)
            : Set (Tensor [n2, n3, n4]))
          ⊆
        ((pairingNullityWitnessSet
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p : Finset _)
            : Set (Tensor [n2, n3, n4])) := by
      intro x hx
      have hx' :
          x ∈ pairingRelationBasisSet
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p := by
        simpa using hx
      exact Finset.mem_union.2 <| Or.inr hx'
    exact hRelSpan.trans <| Submodule.span_mono hRelSubset

theorem card_pairingNullityWitnessSet_le_card_pairingKilled_add_finrank_relations
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4]) :
    (pairingNullityWitnessSet
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p).card
      ≤
    (pairingKilledFinset (C := C) head p).card
      +
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) := by
  let S := pairingKilledFinset (C := C) head p
  let ys := C.ysCore [n2, n3, n4]
  let rel :=
    pairingTailRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
  let b := Module.Free.chooseBasis F2 rel
  calc
    (pairingNullityWitnessSet
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p).card
      ≤
    (pairingKilledGeneratorSet
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p).card
      +
    (pairingRelationBasisSet
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p).card := by
        exact Finset.card_union_le _ _
    _ ≤ S.card +
        (pairingRelationBasisSet
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p).card := by
        gcongr
        exact Finset.card_image_le
    _ ≤ S.card + Fintype.card (Module.Free.ChooseBasisIndex F2 rel) := by
        gcongr
        exact Finset.card_image_le
    _ = S.card + Nat.card (Module.Free.ChooseBasisIndex F2 rel) := by simp
    _ = S.card + Module.finrank F2 ↥rel := by
        rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_chooseBasisIndex (R := F2) (M := rel)]

/-- For separated generators, the good-prefix slice-kernel intersection has at most
`2 ^ (|S_0(p)| + dim Rel_p)` points. This is the explicit local list-size bound coming from the
zero-pairing generators together with a basis of the surviving tail relation space. -/
theorem card_inter_sliceKer_le_pow_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    Nat.card
        (↥(C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p))
      ≤
    2 ^ ((pairingKilledFinset (C := C) head p).card
      +
      Module.finrank F2
        ↥(pairingTailRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)) := by
  let U : Submodule F2 (Tensor [n2, n3, n4]) :=
    C.toTailForcingCore.Tcore [n2, n3, n4] ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
  let Vspan : Submodule F2 (Tensor [n2, n3, n4]) :=
    Submodule.span F2
      ((pairingNullityWitnessSet
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p : Finset _) : Set _)
  have hU :
      U ≤ Vspan :=
    inter_sliceKer_le_span_pairingNullityWitnessSet_of_tensorConcat_pairing
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p) (head := head) (tail := tail) hys
  have hspan :
      Nat.card ↥Vspan ≤
        2 ^ (pairingNullityWitnessSet
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p).card :=
    @TailNear1CoverCore.card_span_finset_le_pow_card
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (UniqueGames.instFintypeTensor (dims := [n2, n3, n4]))
      inferInstance
      (pairingNullityWitnessSet
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
  have hmono : Nat.card ↥U ≤ Nat.card ↥Vspan :=
    Nat.card_le_card_of_injective
      (fun x : U => ⟨x.1, hU x.2⟩)
      (by
        intro x y hxy
        cases x
        cases y
        cases hxy
        rfl)
  calc
    Nat.card ↥U ≤ Nat.card ↥Vspan := hmono
    _ ≤ 2 ^ (pairingNullityWitnessSet
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p).card := hspan
    _ ≤ 2 ^ ((pairingKilledFinset (C := C) head p).card
          +
          Module.finrank F2
            ↥(pairingTailRelationSubmodule
              (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)) := by
        exact Nat.pow_le_pow_right (by simp)
          (card_pairingNullityWitnessSet_le_card_pairingKilled_add_finrank_relations
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
            (p := p) (head := head) (tail := tail))

/-- If the zero-pairing count plus the tail relation nullity is at most `m`, then the local
slice-kernel intersection is contained in the span of an explicit witness set of size at most `m`.
This is the direct span-cover counterpart to the point-count bound. -/
theorem exists_span_witnessSet_card_le_of_card_pairingKilled_add_finrank_relations_le_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (m : ℕ)
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hBound :
      (pairingKilledFinset (C := C) head p).card
        +
      Module.finrank F2
        ↥(pairingTailRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
        ≤ m) :
    ∃ s : Finset (Tensor [n2, n3, n4]),
      s.card ≤ m ∧
      (C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
        ≤
      Submodule.span F2 ((s : Finset (Tensor [n2, n3, n4])) : Set _) := by
  refine ⟨pairingNullityWitnessSet
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p, ?_, ?_⟩
  · exact
      (card_pairingNullityWitnessSet_le_card_pairingKilled_add_finrank_relations
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail)).trans hBound
  · exact
      inter_sliceKer_le_span_pairingNullityWitnessSet_of_tensorConcat_pairing
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail) hys

/-- If the zero-pairing set and the tail relation nullity are bounded on every good prefix, then
the local dimension-dependent `d = 4` witness-set endpoint follows with size bounded by the sum
of those two bounds. -/
noncomputable def d4PrefixGeneratorFinsetChoiceData_of_tensorConcat_pairing_card_nullity
    (C : TailNear1CoverCore 4)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix)
    (Mkilled Mnullity : ℕ × ℕ × ℕ → ℕ)
    (head : ∀ {n2 : ℕ}, Fin C.K → Tensor [n2])
    (tail : ∀ {n3 n4 : ℕ}, Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ {n2 n3 n4 : ℕ} (i : Fin C.K),
        C.ysCore [n2, n3, n4] i =
          tensorConcat [n2] [n3, n4]
            (head (n2 := n2) i)
            (tail (n3 := n3) (n4 := n4) i))
    (hKilled :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        (pairingKilledFinset (C := C) (head := head (n2 := n2)) p.1).card
          ≤ Mkilled (n2, n3, n4))
    (hNullity :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        Module.finrank F2
          ↥(pairingTailRelationSubmodule
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
            (head := head (n2 := n2))
            (tail := tail (n3 := n3) (n4 := n4))
            p.1)
          ≤ Mnullity (n2, n3, n4)) :
    D4PrefixGeneratorFinsetChoiceData C.toTailForcingCore := by
  classical
  refine
    { GoodPrefix := GoodPrefix
      hGood := hGood
      M := fun d => Mkilled d + Mnullity d
      chooseSet := ?_
      hCard := ?_
      hChoose := ?_ }
  · intro n2 n3 n4 p
    exact pairingNullityWitnessSet
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (head := head (n2 := n2))
      (tail := tail (n3 := n3) (n4 := n4))
      p.1
  · intro n2 n3 n4 p
    refine (card_pairingNullityWitnessSet_le_card_pairingKilled_add_finrank_relations
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p.1)
      (head := head (n2 := n2))
      (tail := tail (n3 := n3) (n4 := n4))).trans ?_
    exact Nat.add_le_add (hKilled p) (hNullity p)
  · intro n2 n3 n4 p
    exact inter_sliceKer_le_span_pairingNullityWitnessSet_of_tensorConcat_pairing
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p.1)
      (head := head (n2 := n2))
      (tail := tail (n3 := n3) (n4 := n4))
      (hys := fun i => hys i)

/-- Regime (3): if on every good prefix the zero-pairing count plus the surviving tail nullity is
bounded by `M`, then the local `d = 4` slice-kernel intersection has at most `2 ^ M` points. This
is the final abstract local endpoint before choosing a concrete separated core. -/
theorem card_d4SliceIntersection_le_pow_of_tensorConcat_pairing_card_nullity
    (C : TailNear1CoverCore 4)
    (GoodPrefix : D4GoodPrefixFamily)
    (M : ℕ × ℕ × ℕ → ℕ)
    (head : ∀ {n2 : ℕ}, Fin C.K → Tensor [n2])
    (tail : ∀ {n3 n4 : ℕ}, Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ {n2 n3 n4 : ℕ} (i : Fin C.K),
        C.ysCore [n2, n3, n4] i =
          tensorConcat [n2] [n3, n4]
            (head (n2 := n2) i)
            (tail (n3 := n3) (n4 := n4) i))
    (hBound :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        (pairingKilledFinset (C := C) (head := head (n2 := n2)) p.1).card
          +
        Module.finrank F2
          ↥(pairingTailRelationSubmodule
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
            (head := head (n2 := n2))
            (tail := tail (n3 := n3) (n4 := n4))
            p.1)
          ≤ M (n2, n3, n4))
    {n2 n3 n4 : ℕ}
    (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}) :
    Nat.card
      (↥(C.toTailForcingCore.toTailForcingFamily.T [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1))
      ≤
    2 ^ M (n2, n3, n4) := by
  calc
    Nat.card
      (↥(C.toTailForcingCore.toTailForcingFamily.T [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1))
      ≤
    2 ^
      ((pairingKilledFinset (C := C) (head := head (n2 := n2)) p.1).card
        +
      Module.finrank F2
        ↥(pairingTailRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
          (head := head (n2 := n2))
          (tail := tail (n3 := n3) (n4 := n4))
          p.1)) := by
        change
          Nat.card
            (↥(C.toTailForcingCore.Tcore [n2, n3, n4]
              ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1))
            ≤
          2 ^
            ((pairingKilledFinset (C := C) (head := head (n2 := n2)) p.1).card
              +
            Module.finrank F2
              ↥(pairingTailRelationSubmodule
                (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
                (head := head (n2 := n2))
                (tail := tail (n3 := n3) (n4 := n4))
                p.1))
        exact
          card_inter_sliceKer_le_pow_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
            (p := p.1)
            (head := head (n2 := n2))
            (tail := tail (n3 := n3) (n4 := n4))
            (hys := fun i => hys i)
    _ ≤ 2 ^ M (n2, n3, n4) := by
        exact Nat.pow_le_pow_right (by simp) (hBound p)

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
