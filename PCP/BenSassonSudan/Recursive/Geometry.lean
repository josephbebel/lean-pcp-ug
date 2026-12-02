import PCP.BenSassonSudan.Recursive.ChildCarriers
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The subgroup geometry of the recursive Reed–Solomon verifier

The subgroup construction used by the recursive Reed–Solomon verifier of Ben-Sasson–Sudan
(full version, Section 6). For an additive subgroup `L` of dimension `k ≥ 7` over `GF(2)`, a basis
of `L` is split at `⌊k / 2⌋` into `L0` and `L1`, and the next three basis directions give the two
directions `u`, `v` spanning `L₀'' = L0 + ⟨u⟩ + ⟨v⟩` over `L0` and the additional direction
`extra` (`exists_recursive_subgroup_geometry`).
-/

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem subtype_map_mem_iff
    [Module (ZMod 2) F]
    (S : Submodule (ZMod 2) F) (P : Submodule (ZMod 2) S) (x : S) :
    (x.1 ∈ P.map S.subtype) ↔ x ∈ P := by
  constructor
  · intro hx
    rcases Submodule.mem_map.mp hx with ⟨y, hy, hxy⟩
    have hEq : y = x := Subtype.ext hxy
    simpa [hEq] using hy
  · intro hx
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

omit [DecidableEq F] in
/-- For an additive subgroup `L` of dimension `k ≥ 7` over `GF(2)`, there are subgroups `L0`, `L1`
with `L0 ⊔ L1 = L`, `L0 ⊓ L1 = ⊥`, `|L0| = 2^⌊k/2⌋`, `|L1| = 2^(k - ⌊k/2⌋)` and `8 ∣ |L1|`, together
with `u ∉ L0`, `v ∉ L0 + ⟨u⟩` and `extra ∉ L00`, where `L00 = L0 + ⟨u⟩ + ⟨v⟩`. -/
theorem exists_recursive_subgroup_geometry
    (L : AddSubgroup F) :
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
    let S : Submodule (ZMod 2) F := AddSubgroup.toZModSubmodule 2 L
    let k := Module.finrank (ZMod 2) S
    7 ≤ k →
      ∃ (L0 L1 L00 : AddSubgroup F) (u v extra : F),
        L0 ⊔ L1 = L ∧
        L0 ⊓ L1 = ⊥ ∧
        Nat.card L0 = 2 ^ (k / 2) ∧
        Nat.card L1 = 2 ^ (k - k / 2) ∧
        8 ∣ Nat.card L1 ∧
        L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
          AddSubgroup.closure ({v} : Set F) ∧
        u ∉ L0 ∧
        v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F) ∧
        extra ∉ L00 := by
  dsimp
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
  let S : Submodule (ZMod 2) F := AddSubgroup.toZModSubmodule 2 L
  let k := Module.finrank (ZMod 2) S
  intro hk
  change 7 ≤ k at hk
  let b : Module.Basis (Fin k) (ZMod 2) S := Module.finBasis (ZMod 2) S
  let m := k / 2
  have hmk : m + 2 < k := by omega
  let cut0 : Fin (k + 1) := ⟨m, by omega⟩
  let cut1 : Fin (k + 1) := ⟨m + 1, by omega⟩
  let cut2 : Fin (k + 1) := ⟨m + 2, by omega⟩
  let i0 : Fin k := ⟨m, by omega⟩
  let i1 : Fin k := ⟨m + 1, by omega⟩
  let i2 : Fin k := ⟨m + 2, by omega⟩
  let I : Set (Fin k) := {i | i.castSucc < cut0}
  let P0 : Submodule (ZMod 2) S := b.flag cut0
  let P1 : Submodule (ZMod 2) S :=
    Submodule.span (ZMod 2) (b '' Iᶜ)
  let Pmid : Submodule (ZMod 2) S := b.flag cut1
  let Ptop : Submodule (ZMod 2) S := b.flag cut2
  let P0F : Submodule (ZMod 2) F := P0.map S.subtype
  let P1F : Submodule (ZMod 2) F := P1.map S.subtype
  let PmidF : Submodule (ZMod 2) F := Pmid.map S.subtype
  let PtopF : Submodule (ZMod 2) F := Ptop.map S.subtype
  let L0 : AddSubgroup F := P0F.toAddSubgroup
  let L1 : AddSubgroup F := P1F.toAddSubgroup
  let u : F := (b i0 : F)
  let v : F := (b i1 : F)
  let extra : F := (b i2 : F)
  let L00 : AddSubgroup F :=
    L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F)
  have hbspan : Submodule.span (ZMod 2) (Set.range b) = ⊤ := b.span_eq
  have hcompl : IsCompl P0 P1 := by
    simpa [P0, Module.Basis.flag] using
      b.linearIndependent.isCompl_span_image hbspan
        (isCompl_compl : IsCompl I Iᶜ)
  have hsupF : P0F ⊔ P1F = S := by
    rw [← Submodule.map_sup, hcompl.sup_eq_top, Submodule.map_top,
      Submodule.range_subtype]
  have hinfF : P0F ⊓ P1F = ⊥ := by
    rw [← Submodule.map_inf S.subtype Subtype.val_injective, hcompl.inf_eq_bot,
      Submodule.map_bot]
  let e := AddSubgroup.toZModSubmodule (M := F) 2
  have mapSup (A B : AddSubgroup F) : e (A ⊔ B) = e A ⊔ e B := by
    apply le_antisymm
    · have h : A ⊔ B ≤ e.symm (e A ⊔ e B) := by
        apply sup_le
        · exact e.symm.monotone (show e A ≤ e A ⊔ e B from le_sup_left)
        · exact e.symm.monotone (show e B ≤ e A ⊔ e B from le_sup_right)
      exact e.le_iff_le.mpr h
    · exact sup_le (e.monotone le_sup_left) (e.monotone le_sup_right)
  have mapInf (A B : AddSubgroup F) : e (A ⊓ B) = e A ⊓ e B := by
    apply le_antisymm
    · exact le_inf (e.monotone inf_le_left) (e.monotone inf_le_right)
    · have h : e.symm (e A ⊓ e B) ≤ A ⊓ B := by
        apply le_inf
        · exact e.symm.monotone (show e A ⊓ e B ≤ e A from inf_le_left)
        · exact e.symm.monotone (show e A ⊓ e B ≤ e B from inf_le_right)
      exact e.monotone h
  have hsup : L0 ⊔ L1 = L := by
    apply e.injective
    rw [mapSup]
    simpa [e, L0, L1, P0F, P1F, S] using hsupF
  have hinf : L0 ⊓ L1 = ⊥ := by
    apply e.injective
    rw [mapInf]
    simpa [e, L0, L1, P0F, P1F, S] using hinfF
  have rank_span_subset (T : Set (Fin k)) :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (b '' T)) =
        Nat.card T := by
    let : Fintype T := Fintype.ofFinite _
    let bT : T → S := fun i => b i
    have hbT : LinearIndependent (ZMod 2) bT := by
      simpa [bT, Function.comp_def] using
        b.linearIndependent.comp (fun i : T => (i : Fin k)) Subtype.val_injective
    have hrange : Set.range bT = b '' T := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.property, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    change Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (b '' T)) = Nat.card T
    rw [← hrange]
    simpa [Nat.card_eq_fintype_card] using (finrank_span_eq_card hbT)
  have hcardI : Nat.card I = m := by
    let eI : Fin m ≃ I :=
      { toFun := fun i =>
          ⟨⟨i.1, lt_trans i.2 (by omega)⟩, by
          exact i.2⟩
        invFun := fun i =>
          ⟨i.1.1, by
            exact i.2⟩
        left_inv := by
          intro i
          rfl
        right_inv := by
          intro i
          rfl }
    simpa [I, m, cut0] using (Nat.card_congr eI).symm
  have hcardIcomp : Nat.card (Iᶜ : Set (Fin k)) = k - m := by
    change (Iᶜ : Set (Fin k)).ncard = k - m
    have hI_ncard : I.ncard = m := by
      simpa only [Nat.card_coe_set_eq] using hcardI
    rw [Set.ncard_compl, hI_ncard]
    simp
  have hP0rank : Module.finrank (ZMod 2) P0 = m := by
    calc
      Module.finrank (ZMod 2) P0 = Nat.card I := by
        have hP0eq : P0 = Submodule.span (ZMod 2) (b '' I) := by
          simp [P0, I, Module.Basis.flag]
        rw [hP0eq]
        exact rank_span_subset I
      _ = m := hcardI
  have hP1rank : Module.finrank (ZMod 2) P1 = k - m := by
    calc
      Module.finrank (ZMod 2) P1 = Nat.card (Iᶜ : Set (Fin k)) :=
        rank_span_subset Iᶜ
      _ = k - m := hcardIcomp
  have hP0Frank : Module.finrank (ZMod 2) P0F = m := by
    rw [Submodule.finrank_map_subtype_eq, hP0rank]
  have hP1Frank : Module.finrank (ZMod 2) P1F = k - m := by
    rw [Submodule.finrank_map_subtype_eq, hP1rank]
  let : Fintype L0 := Fintype.ofFinite _
  let : Fintype L1 := Fintype.ofFinite _
  have hcardL0 : Nat.card L0 = 2 ^ m := by
    calc
      Nat.card L0 = Nat.card P0F := by rfl
      _ = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) P0F :=
        Module.natCard_eq_pow_finrank
      _ = 2 ^ m := by simp [hP0Frank]
  have hcardL1 : Nat.card L1 = 2 ^ (k - m) := by
    calc
      Nat.card L1 = Nat.card P1F := by rfl
      _ = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) P1F :=
        Module.natCard_eq_pow_finrank
      _ = 2 ^ (k - m) := by simp [hP1Frank]
  have hdiv : 8 ∣ Nat.card L1 := by
    rw [hcardL1]
    have hdiff : 3 ≤ k - m := by
      dsimp [m]
      omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hdiff
    refine ⟨2 ^ r, ?_⟩
    rw [hr, pow_add]
    norm_num [Nat.mul_comm]
  have hP0lePmid : P0 ≤ Pmid := by
    simpa [P0, Pmid] using b.flag_mono (show cut0 ≤ cut1 by simp [cut0, cut1])
  have hP0lePtop : P0 ≤ Ptop := by
    simpa [P0, Ptop] using b.flag_mono (show cut0 ≤ cut2 by simp [cut0, cut2])
  have huPmid : (b i0) ∈ Pmid := by
    simpa [Pmid] using b.self_mem_flag (show i0.castSucc < cut1 by simp [i0, cut1])
  have huPtop : (b i0) ∈ Ptop := by
    simpa [Ptop] using b.self_mem_flag (show i0.castSucc < cut2 by simp [i0, cut2])
  have hvPtop : (b i1) ∈ Ptop := by
    simpa [Ptop] using b.self_mem_flag (show i1.castSucc < cut2 by simp [i1, cut2])
  have hvPmid : (b i1) ∉ Pmid := by
    intro h
    have hi : i1.castSucc < cut1 := by
      simpa [Pmid] using (b.self_mem_flag_iff.mp h)
    simp [i1, cut1] at hi
  have hextraPtop : (b i2) ∉ Ptop := by
    intro h
    have hi : i2.castSucc < cut2 := by
      simpa [Ptop] using (b.self_mem_flag_iff.mp h)
    simp [i2, cut2] at hi
  have hL0lePmid : L0 ≤ PmidF.toAddSubgroup := by
    change P0F ≤ PmidF
    exact Submodule.map_mono hP0lePmid
  have hL0lePtop : L0 ≤ PtopF.toAddSubgroup := by
    change P0F ≤ PtopF
    exact Submodule.map_mono hP0lePtop
  have huPmidF : u ∈ PmidF.toAddSubgroup := by
    change u ∈ PmidF
    simpa [u, PmidF] using (subtype_map_mem_iff S Pmid (b i0)).2 huPmid
  have huPtopF : u ∈ PtopF.toAddSubgroup := by
    change u ∈ PtopF
    simpa [u, PtopF] using (subtype_map_mem_iff S Ptop (b i0)).2 huPtop
  have hvPtopF : v ∈ PtopF.toAddSubgroup := by
    change v ∈ PtopF
    simpa [v, PtopF] using (subtype_map_mem_iff S Ptop (b i1)).2 hvPtop
  have hclosureUlePmid :
      AddSubgroup.closure ({u} : Set F) ≤ PmidF.toAddSubgroup := by
    apply (AddSubgroup.closure_le _).2
    intro x hx
    have hxu : x = u := by simpa only [Set.mem_singleton_iff] using hx
    simpa [hxu] using huPmidF
  have hclosureUlePtop :
      AddSubgroup.closure ({u} : Set F) ≤ PtopF.toAddSubgroup := by
    apply (AddSubgroup.closure_le _).2
    intro x hx
    have hxu : x = u := by simpa only [Set.mem_singleton_iff] using hx
    simpa [hxu] using huPtopF
  have hclosureVlePtop :
      AddSubgroup.closure ({v} : Set F) ≤ PtopF.toAddSubgroup := by
    apply (AddSubgroup.closure_le _).2
    intro x hx
    have hxv : x = v := by simpa only [Set.mem_singleton_iff] using hx
    simpa [hxv] using hvPtopF
  have hvnotPmidF : v ∉ PmidF.toAddSubgroup := by
    intro hv
    apply hvPmid
    change (b i1 : F) ∈ PmidF at hv
    exact (subtype_map_mem_iff S Pmid (b i1)).mp hv
  have hu_not_L0 : u ∉ L0 := by
    intro hu
    have hu' : (b i0) ∈ P0 := by
      change (b i0 : F) ∈ P0F at hu
      exact (subtype_map_mem_iff S P0 (b i0)).mp hu
    have hi : i0.castSucc < cut0 := by
      simpa [P0] using (b.self_mem_flag_iff.mp hu')
    simp [i0, cut0] at hi
  have hv_not_L0supU : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F) := by
    intro hv
    exact hvnotPmidF ((sup_le hL0lePmid hclosureUlePmid) hv)
  have hL00lePtop : L00 ≤ PtopF.toAddSubgroup := by
    change L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F) ≤ PtopF.toAddSubgroup
    exact sup_le (sup_le hL0lePtop hclosureUlePtop) hclosureVlePtop
  have hextranot : extra ∉ L00 := by
    intro hextra
    have hmemF : extra ∈ PtopF := hL00lePtop hextra
    have hmem : (b i2) ∈ Ptop := by
      apply (subtype_map_mem_iff S Ptop (b i2)).mp
      simpa [extra, PtopF] using hmemF
    exact hextraPtop hmem
  refine ⟨L0, L1, L00, u, v, extra, hsup, hinf, ?_, ?_, ?_, rfl,
    hu_not_L0, hv_not_L0supU, hextranot⟩
  · simpa using hcardL0
  · simpa using hcardL1
  · exact hdiv

end
end
end PCP.BenSassonSudan
