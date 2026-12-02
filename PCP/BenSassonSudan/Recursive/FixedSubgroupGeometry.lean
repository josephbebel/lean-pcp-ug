import PCP.BenSassonSudan.Recursive.Geometry

/-!
# A complement of a fixed subgroup in characteristic two

The standard recursive verifier of Ben-Sasson–Sudan splits its domain into two balanced
subgroups (`PCP.BenSassonSudan.Recursive.Geometry`). The assignment verifier of
`PCP.BGHSV05.FieldCSP.AssignmentGeometry` instead fixes `L0` in advance. For such an `L0` of
order `2^h` in a field `F` of characteristic two with `h + 3 ≤ dim_{GF(2)} F`, this file
constructs a complement `L1` and the three independent directions `u`, `v`, `extra` that one
recursive step needs (`exists_fixed_subgroup_geometry`).
-/

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

omit [DecidableEq F] in
/-- For an additive subgroup `L0` of order `2^h` with `h + 3 ≤ dim_{GF(2)} F`, there exist a
complement `L1` of `L0` (so `L0 ⊔ L1 = ⊤`, `L0 ⊓ L1 = ⊥`, `|L1| = 2^(dim F - h)` and `8 ∣ |L1|`)
and elements `u ∉ L0`, `v ∉ L0 + ⟨u⟩` and `extra ∉ L00`, where `L00 = L0 + ⟨u⟩ + ⟨v⟩`. -/
theorem exists_fixed_subgroup_geometry
    (L0 : AddSubgroup F) (h : ℕ)
    (hcard : Nat.card L0 = 2 ^ h) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
    h + 3 ≤ Module.finrank (ZMod 2) F →
    ∃ (L1 L00 : AddSubgroup F) (u v extra : F),
      L0 ⊔ L1 = ⊤ ∧
      L0 ⊓ L1 = ⊥ ∧
      Nat.card L1 = 2 ^ (Module.finrank (ZMod 2) F - h) ∧
      8 ∣ Nat.card L1 ∧
      L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
        AddSubgroup.closure ({v} : Set F) ∧
      u ∉ L0 ∧
      v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F) ∧
      extra ∉ L00 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
  intro hslack
  let e := AddSubgroup.toZModSubmodule (M := F) 2
  let P0 : Submodule (ZMod 2) F := e L0
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P0
  let L0' : AddSubgroup F := P0.toAddSubgroup
  let L1 : AddSubgroup F := Q.toAddSubgroup
  let k := Module.finrank (ZMod 2) F
  have hL0eq : L0' = L0 := by
    change e.symm P0 = L0
    exact e.symm_apply_apply L0
  have heL0 : e L0' = P0 := by
    change e (e.symm P0) = P0
    exact e.apply_symm_apply P0
  have heL1 : e L1 = Q := by
    change e (e.symm Q) = Q
    exact e.apply_symm_apply Q
  have mapSup (A B : AddSubgroup F) : e (A ⊔ B) = e A ⊔ e B := by
    apply le_antisymm
    · have hle : A ⊔ B ≤ e.symm (e A ⊔ e B) := by
        apply sup_le
        · exact e.symm.monotone (show e A ≤ e A ⊔ e B from le_sup_left)
        · exact e.symm.monotone (show e B ≤ e A ⊔ e B from le_sup_right)
      exact e.le_iff_le.mpr hle
    · exact sup_le (e.monotone le_sup_left) (e.monotone le_sup_right)
  have mapInf (A B : AddSubgroup F) : e (A ⊓ B) = e A ⊓ e B := by
    apply le_antisymm
    · exact le_inf (e.monotone inf_le_left) (e.monotone inf_le_right)
    · have hle : e.symm (e A ⊓ e B) ≤ A ⊓ B := by
        apply le_inf
        · exact e.symm.monotone (show e A ⊓ e B ≤ e A from inf_le_left)
        · exact e.symm.monotone (show e A ⊓ e B ≤ e B from inf_le_right)
      exact e.monotone hle
  have hsup' : L0' ⊔ L1 = ⊤ := by
    apply e.injective
    rw [mapSup, heL0, heL1]
    exact hQ.sup_eq_top
  have hinf' : L0' ⊓ L1 = ⊥ := by
    apply e.injective
    rw [mapInf, heL0, heL1]
    exact hQ.inf_eq_bot
  have hP0card : Nat.card P0 = Nat.card L0 := by
    rfl
  have hP0pow : Nat.card P0 = 2 ^ Module.finrank (ZMod 2) P0 := by
    simpa using (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := P0))
  have hP0rank : Module.finrank (ZMod 2) P0 = h := by
    apply Nat.pow_right_injective (a := 2) (by norm_num)
    calc
      2 ^ Module.finrank (ZMod 2) P0 = Nat.card P0 := hP0pow.symm
      _ = Nat.card L0 := hP0card
      _ = 2 ^ h := hcard
  have hsum : Module.finrank (ZMod 2) P0 + Module.finrank (ZMod 2) Q = k :=
    Submodule.finrank_add_eq_of_isCompl hQ
  have hQrank : Module.finrank (ZMod 2) Q = k - h := by
    omega
  have hdiff : 3 ≤ k - h := by
    omega
  have hL1card : Nat.card L1 = 2 ^ (k - h) := by
    calc
      Nat.card L1 = Nat.card Q := by rfl
      _ = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) Q := by
        simpa using (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Q))
      _ = 2 ^ (k - h) := by simp [hQrank]
  have hdiv : 8 ∣ Nat.card L1 := by
    rw [hL1card]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hdiff
    refine ⟨2 ^ r, ?_⟩
    rw [hr, pow_add]
    norm_num [Nat.mul_comm]
  let q := Module.finrank (ZMod 2) Q
  let b : Module.Basis (Fin q) (ZMod 2) Q := Module.finBasis (ZMod 2) Q
  have hq : 3 ≤ q := by
    dsimp [q]
    omega
  let i0 : Fin q := ⟨0, by omega⟩
  let i1 : Fin q := ⟨1, by omega⟩
  let i2 : Fin q := ⟨2, by omega⟩
  let cut1 : Fin (q + 1) := ⟨1, by omega⟩
  let cut2 : Fin (q + 1) := ⟨2, by omega⟩
  let Pone : Submodule (ZMod 2) Q := b.flag cut1
  let Ptwo : Submodule (ZMod 2) Q := b.flag cut2
  let PoneF : Submodule (ZMod 2) F := Pone.map Q.subtype
  let PtwoF : Submodule (ZMod 2) F := Ptwo.map Q.subtype
  let u : F := b i0
  let v : F := b i1
  let extra : F := b i2
  let L00 : AddSubgroup F :=
    L0' ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F)
  have hi0 : i0.castSucc < cut1 := by
    rw [Fin.mk_lt_mk]
    norm_num [i0, cut1]
  have hi1 : i1.castSucc < cut2 := by
    rw [Fin.mk_lt_mk]
    norm_num [i1, cut2]
  have huPone : u ∈ PoneF := by
    change (b i0 : F) ∈ PoneF
    exact (subtype_map_mem_iff Q Pone (b i0)).2
      (b.self_mem_flag hi0)
  have hvPtwo : v ∈ PtwoF := by
    change (b i1 : F) ∈ PtwoF
    exact (subtype_map_mem_iff Q Ptwo (b i1)).2
      (b.self_mem_flag hi1)
  have hextra_not_Ptwo : extra ∉ PtwoF := by
    intro hx
    have hx' : b i2 ∈ Ptwo := by
      apply (subtype_map_mem_iff Q Ptwo (b i2)).mp
      simpa [extra, PtwoF] using hx
    have hi : i2.castSucc < cut2 :=
      b.self_mem_flag_iff.mp hx'
    have : (2 : ℕ) < 2 := by
      simpa [i2, cut2] using (Fin.mk_lt_mk.mp hi)
    omega
  have hv_not_Pone : v ∉ PoneF := by
    intro hx
    have hx' : b i1 ∈ Pone := by
      apply (subtype_map_mem_iff Q Pone (b i1)).mp
      simpa [v, PoneF] using hx
    have hi : i1.castSucc < cut1 :=
      b.self_mem_flag_iff.mp hx'
    have : (1 : ℕ) < 1 := by
      simpa [i1, cut1] using (Fin.mk_lt_mk.mp hi)
    omega
  have hPone_le_Q : PoneF ≤ Q := by
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact y.property
  have hPtwo_le_Q : PtwoF ≤ Q := by
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact y.property
  have hcuts : cut1 ≤ cut2 := by
    change (1 : ℕ) ≤ 2
    norm_num
  have hPone_le_Ptwo : PoneF ≤ PtwoF := by
    exact Submodule.map_mono (b.flag_mono hcuts)
  have hcancel (T : Submodule (ZMod 2) F) (hT : T ≤ Q) (x : F)
      (hxQ : x ∈ Q) :
      x ∈ P0 ⊔ T ↔ x ∈ T := by
    constructor
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨p, hp, t, ht, hpt⟩
      have hpQ : p ∈ Q := by
        have hsumQ : p + t ∈ Q := by simpa [← hpt] using hxQ
        simpa using sub_mem hsumQ (hT ht)
      have hpbot : p ∈ P0 ⊓ Q := ⟨hp, hpQ⟩
      have hpzero : p = 0 := by
        have : p ∈ (⊥ : Submodule (ZMod 2) F) := by
          simpa [hQ.inf_eq_bot] using hpbot
        simpa using this
      rw [← hpt]
      simpa [hpzero] using ht
    · intro ht
      exact (show T ≤ P0 ⊔ T from le_sup_right) ht
  have hclosure_u_le : AddSubgroup.closure ({u} : Set F) ≤ PoneF.toAddSubgroup := by
    apply (AddSubgroup.closure_le _).2
    intro x hx
    have hxu : x = u := by simpa only [Set.mem_singleton_iff] using hx
    simpa [hxu] using huPone
  have hclosure_v_le : AddSubgroup.closure ({v} : Set F) ≤ PtwoF.toAddSubgroup := by
    apply (AddSubgroup.closure_le _).2
    intro x hx
    have hxv : x = v := by simpa only [Set.mem_singleton_iff] using hx
    simpa [hxv] using hvPtwo
  have hclosure_u_le_Ptwo :
      AddSubgroup.closure ({u} : Set F) ≤ PtwoF.toAddSubgroup :=
    hclosure_u_le.trans ((Submodule.toAddSubgroup_le _ _).2 hPone_le_Ptwo)
  have hu_not_L0' : u ∉ L0' := by
    intro hu
    have huP0 : u ∈ P0 := hu
    have huQ : u ∈ Q := (b i0).property
    have huBot : u ∈ P0 ⊓ Q := ⟨huP0, huQ⟩
    have huZero : u = 0 := by
      have : u ∈ (⊥ : Submodule (ZMod 2) F) := by
        simpa [hQ.inf_eq_bot] using huBot
      simpa using this
    apply b.linearIndependent.ne_zero i0
    apply Subtype.ext
    simpa [u] using huZero
  have hv_not_L0sup' : v ∉ L0' ⊔ AddSubgroup.closure ({u} : Set F) := by
    intro hv
    change v ∈ e (L0' ⊔ AddSubgroup.closure ({u} : Set F)) at hv
    rw [mapSup] at hv
    have hEclosure : e (AddSubgroup.closure ({u} : Set F)) ≤ PoneF := by
      calc
        e (AddSubgroup.closure ({u} : Set F)) ≤ e PoneF.toAddSubgroup :=
          e.monotone hclosure_u_le
        _ = PoneF := by
          change (AddSubgroup.toZModSubmodule (M := F) 2)
            PoneF.toAddSubgroup = PoneF
          exact Submodule.toAddSubgroup_toZModSubmodule 2 PoneF
    have hvP : v ∈ P0 ⊔ PoneF := by
      rw [heL0] at hv
      exact (sup_le_sup_left hEclosure P0) hv
    exact hv_not_Pone ((hcancel PoneF hPone_le_Q v (b i1).property).mp hvP)
  have heL00le : e L00 ≤ P0 ⊔ PtwoF := by
    rw [show L00 = L0' ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F) by rfl]
    rw [mapSup, mapSup, heL0]
    apply sup_le
    · apply sup_le
      · exact le_sup_left
      · exact (e.monotone hclosure_u_le_Ptwo).trans le_sup_right
    · exact (e.monotone hclosure_v_le).trans le_sup_right
  have hextra_not_L00' : extra ∉ L00 := by
    intro hx
    change extra ∈ e L00 at hx
    have hxP : extra ∈ P0 ⊔ PtwoF := heL00le hx
    exact hextra_not_Ptwo
      ((hcancel PtwoF hPtwo_le_Q extra (b i2).property).mp hxP)
  have hv_not_L0sup : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F) := by
    simpa [hL0eq] using hv_not_L0sup'
  have hu_not_L0 : u ∉ L0 := by
    simpa [hL0eq] using hu_not_L0'
  have hL00eq :
      L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
        AddSubgroup.closure ({v} : Set F) := by
    simp [L00, hL0eq]
  refine ⟨L1, L00, u, v, extra, ?_, ?_, ?_, ?_, hL00eq, hu_not_L0,
    hv_not_L0sup, ?_⟩
  · simpa [hL0eq] using hsup'
  · simpa [hL0eq] using hinf'
  · simpa [k] using hL1card
  · simpa [k] using hdiv
  · exact hextra_not_L00'

end
end
end PCP.BenSassonSudan
