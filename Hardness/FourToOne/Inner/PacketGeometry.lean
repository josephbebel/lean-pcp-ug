import Hardness.FourToOne.Inner.Game3
import Hardness.FourToOne.Prelim.ListDecoding

/-!
# Packet geometry for Lemma 6.60

Coordinate-subspace facts about packets for Lemma 6.60 of TR26-179 ("On the Hardness of 4-to-1
Games with Perfect Completeness"). A critical Bob packet (`CriticalPacketSets c Es Es'`) keeps
every noncritical block `Es j` of its Alice source `Es` and thins only the critical block `c`.
The file proves:

* `CriticalPacketSets.packetSpace_sup`: packets with distinct critical indices span the source
  packet space;
* `relCodim_sup_le_of_sup_eq`: the pairwise codimension bound `codim_V(U ⊔ Z) ≤ codim_A U +
  codim_B Z` when `A ⊔ B = V`;
* `finrank_packetSpace_eq_sum_sq`, `CriticalPacketSets.finrank_add`,
  `CriticalPacketSets.relCodim_window`: dimension counts, converting a codimension inside a Bob
  packet space into one inside the source packet space;
* `relCodim_le_one_of_three_windows` and `CriticalPacketSets.packetSpace_inf_sup`: three windows of
  codimension at most one in three critical packets give codimension at most one in the source.
-/
namespace Hardness.FourToOne.Inner
open scoped BigOperators Classical
open Games FourToOne.Outer FourToOne.Middle
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- `Es'` is obtained from the source packet `Es` by thinning block `c`: `Es' j ⊆ Es j` for all
`j`, and `Es' j = Es j` for `j ≠ c`. -/
def CriticalPacketSets (c : Fin t) (Es Es' : Fin t → Finset ι) : Prop :=
  (∀ j, Es' j ⊆ Es j) ∧ ∀ j, j ≠ c → Es' j = Es j

theorem CriticalPacketSets.packetSpace_le {c : Fin t} {Es Es' : Fin t → Finset ι}
    (h : CriticalPacketSets c Es Es') : packetSpace Es' ≤ packetSpace Es := by
  apply coordSubspace_mono
  intro p hp
  have hp' := mem_packetIndex.mp hp
  exact mem_packetIndex.mpr ⟨h.1 p.1 hp'.1,h.1 p.1 hp'.2⟩

/-- Two packets thinned from the same source `Es` at distinct critical indices span the source
packet space: `packetSpace Es' ⊔ packetSpace Es'' = packetSpace Es`. -/
theorem CriticalPacketSets.packetSpace_sup {c d : Fin t} {Es Es' Es'' : Fin t → Finset ι}
    (hc : CriticalPacketSets c Es Es') (hd : CriticalPacketSets d Es Es'')
    (hcd : c ≠ d) : packetSpace Es' ⊔ packetSpace Es'' = packetSpace Es := by
  have hindex : packetIndex Es' ∪ packetIndex Es'' = packetIndex Es := by
    ext p
    simp only [Finset.mem_union,mem_packetIndex]
    constructor
    · rintro (h|h)
      · exact ⟨hc.1 p.1 h.1,hc.1 p.1 h.2⟩
      · exact ⟨hd.1 p.1 h.1,hd.1 p.1 h.2⟩
    · intro h
      by_cases hp : p.1 = c
      · right
        rw [hd.2 p.1 (by rwa [hp])]
        exact h
      · left
        rw [hc.2 p.1 hp]
        exact h
  unfold packetSpace
  rw [coordSubspace_eq_span_stdBasis,coordSubspace_eq_span_stdBasis,
    coordSubspace_eq_span_stdBasis,← Submodule.span_union,← Set.image_union]
  congr 2
  exact_mod_cast hindex

/-- If `U ≤ A`, `Z ≤ B` and `A ⊔ B = V`, then `codim_V(U ⊔ Z) ≤ codim_A U + codim_B Z`. -/
theorem relCodim_sup_le_of_sup_eq {X : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    [Module.Finite (ZMod 2) X]
    {V A B U Z : Submodule (ZMod 2) X}
    (hUA : U ≤ A) (hZB : Z ≤ B) (hAB : A ⊔ B = V) :
    relCodim V (U ⊔ Z) ≤ relCodim A U + relCodim B Z := by
  have hU := Submodule.finrank_mono hUA
  have hZ := Submodule.finrank_mono hZB
  have hI := Submodule.finrank_mono (inf_le_inf hUA hZB)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U Z
  have hmod' := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hAB] at hmod'
  change Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) (U ⊔ Z : Submodule (ZMod 2) X) ≤
    (Module.finrank (ZMod 2) A - Module.finrank (ZMod 2) U) +
      (Module.finrank (ZMod 2) B - Module.finrank (ZMod 2) Z)
  omega
/-- The dimension of a packet space is `∑_j |Es j|²`. -/
theorem finrank_packetSpace_eq_sum_sq (Es : Fin t → Finset ι) :
    Module.finrank (ZMod 2) (packetSpace Es) = ∑ j, (Es j).card^2 := by
  rw [packetSpace,finrank_coordSubspace,
    Finset.card_eq_sum_card_fiberwise (f := fun p : Fin t × ι × ι => p.1)
      (t := Finset.univ) (fun p _ => Finset.mem_univ p.1)]
  apply Finset.sum_congr rfl
  intro j _
  have hc : ((packetIndex Es).filter (fun p => p.1 = j)).card =
      (Es j ×ˢ Es j).card := by
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      obtain ⟨hp,hj⟩ := Finset.mem_filter.mp hp
      have h := mem_packetIndex.mp hp
      rw [hj] at h
      exact Finset.mem_product.mpr h
    · intro p hp p' hp' heq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm) heq
    · intro uv huv
      exact ⟨(j,uv),Finset.mem_filter.mpr
        ⟨mem_packetIndex.mpr (Finset.mem_product.mp huv),rfl⟩,rfl⟩
  rw [hc,Finset.card_product]
  ring

/-- When every source block has size `N`, thinning block `c` changes the dimension by
`N² - |Es' c|²`: `dim packetSpace Es' + N² = dim packetSpace Es + |Es' c|²`. -/
theorem CriticalPacketSets.finrank_add {c : Fin t} {Es Es' : Fin t → Finset ι}
    (h : CriticalPacketSets c Es Es') (N : ℕ) (hN : ∀ j, (Es j).card = N) :
    Module.finrank (ZMod 2) (packetSpace Es') + N^2 =
      Module.finrank (ZMod 2) (packetSpace Es) + (Es' c).card^2 := by
  rw [finrank_packetSpace_eq_sum_sq,finrank_packetSpace_eq_sum_sq]
  have hs : ∑ j ∈ Finset.univ.erase c, (Es' j).card^2 =
      ∑ j ∈ Finset.univ.erase c, (Es j).card^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [h.2 j (Finset.ne_of_mem_erase hj)]
  have hfull := Finset.sum_erase_add Finset.univ (fun j => (Es j).card^2) (Finset.mem_univ c)
  have hthin := Finset.sum_erase_add Finset.univ (fun j => (Es' j).card^2) (Finset.mem_univ c)
  rw [hN c] at hfull
  omega

/-- For `W` inside the Bob packet space and source blocks of size `N`, the codimension of `W` in
the source packet space is `(N² - |Es' c|²)` plus its codimension in the Bob packet space. -/
theorem CriticalPacketSets.relCodim_window {c : Fin t} {Es Es' : Fin t → Finset ι}
    (h : CriticalPacketSets c Es Es') (N : ℕ) (hN : ∀ j, (Es j).card = N)
    {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hW : W ≤ packetSpace Es') :
    relCodim (packetSpace Es) W =
      (N^2-(Es' c).card^2) + relCodim (packetSpace Es') W := by
  have hd := h.finrank_add N hN
  have hle := Submodule.finrank_mono hW
  have hc : (Es' c).card ≤ N := by
    rw [← hN c]
    exact Finset.card_le_card (h.1 c)
  have hsq := Nat.pow_le_pow_left hc 2
  change Module.finrank (ZMod 2) (packetSpace Es) - Module.finrank (ZMod 2) W =
    (N^2-(Es' c).card^2) +
      (Module.finrank (ZMod 2) (packetSpace Es') - Module.finrank (ZMod 2) W)
  omega

/-- Let `W ≤ A`, with `B ⊔ D = B ⊔ E = A` and `(B ⊓ D) ⊔ (B ⊓ E) = B`. If `W` contains subspaces
`U ≤ B`, `Z ≤ D`, `Y ≤ E` of codimension at most one in `B`, `D`, `E` respectively, then `W` has
codimension at most one in `A`. -/
theorem relCodim_le_one_of_three_windows {X : Type*}
    [AddCommGroup X] [Module (ZMod 2) X] [Module.Finite (ZMod 2) X]
    (A B D E U Z Y W : Submodule (ZMod 2) X)
    (hWA : W ≤ A)
    (hBD : B ⊔ D = A) (hBE : B ⊔ E = A)
    (hdistrib : (B ⊓ D) ⊔ (B ⊓ E) = B)
    (hUB : U ≤ B) (hZD : Z ≤ D) (hYE : Y ≤ E)
    (hUW : U ≤ W) (hZW : Z ≤ W) (hYW : Y ≤ W)
    (hU : relCodim B U ≤ 1) (hZ : relCodim D Z ≤ 1) (hY : relCodim E Y ≤ 1) :
    relCodim A W ≤ 1 := by
  have hdim (N M : Submodule (ZMod 2) X) (hMN : M ≤ N) (hMW : M ≤ W)
      (hc : relCodim N M ≤ 1) :
      Module.finrank (ZMod 2) (N ⊔ W : Submodule (ZMod 2) X) ≤
        Module.finrank (ZMod 2) W + 1 := by
    have hmN := Submodule.finrank_mono hMN
    have hmI := Submodule.finrank_mono (le_inf hMN hMW)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq N W
    change Module.finrank (ZMod 2) N - Module.finrank (ZMod 2) M ≤ 1 at hc
    omega
  have hBdim := hdim B U hUB hUW hU
  have hDdim := hdim D Z hZD hZW hZ
  have hEdim := hdim E Y hYE hYW hY
  by_contra hn
  have hAW := Submodule.finrank_mono hWA
  change ¬Module.finrank (ZMod 2) A - Module.finrank (ZMod 2) W ≤ 1 at hn
  have hlow : Module.finrank (ZMod 2) W + 2 ≤ Module.finrank (ZMod 2) A := by omega
  have hmeet (N M : Submodule (ZMod 2) X)
      (hNM : N ⊔ M = A)
      (hN : Module.finrank (ZMod 2) (N ⊔ W : Submodule (ZMod 2) X) ≤
        Module.finrank (ZMod 2) W + 1)
      (hM : Module.finrank (ZMod 2) (M ⊔ W : Submodule (ZMod 2) X) ≤
        Module.finrank (ZMod 2) W + 1) :
      (N ⊔ W) ⊓ (M ⊔ W) ≤ W := by
    have hjoin : (N ⊔ W) ⊔ (M ⊔ W) = A := by
      calc _ = (N ⊔ M) ⊔ W := by simp only [sup_assoc,sup_left_comm,sup_idem]
           _ = A := by rw [hNM,sup_eq_left.mpr hWA]
    have hWi : W ≤ (N ⊔ W) ⊓ (M ⊔ W) := le_inf le_sup_right le_sup_right
    have hm := Submodule.finrank_mono hWi
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (N ⊔ W) (M ⊔ W)
    rw [hjoin] at hmod
    have heq := Submodule.eq_of_le_of_finrank_eq hWi (by omega)
    exact heq.symm.le
  have hBDW : B ⊓ D ≤ W :=
    (inf_le_inf (le_sup_left : B ≤ B ⊔ W) (le_sup_left : D ≤ D ⊔ W)).trans
      (hmeet B D hBD hBdim hDdim)
  have hBEW : B ⊓ E ≤ W :=
    (inf_le_inf (le_sup_left : B ≤ B ⊔ W) (le_sup_left : E ≤ E ⊔ W)).trans
      (hmeet B E hBE hBdim hEdim)
  have hBW : B ≤ W := by rw [← hdistrib]; exact sup_le hBDW hBEW
  have hADW : A ≤ D ⊔ W := by
    rw [← hBD]
    exact sup_le (hBW.trans le_sup_right) le_sup_left
  have hh := Submodule.finrank_mono hADW
  omega

/-- For critical packets of one source with `cj ≠ ck`,
`(Ei ⊓ Ej) ⊔ (Ei ⊓ Ek) = Ei` on packet spaces: the distributivity hypothesis of
`relCodim_le_one_of_three_windows`. -/
theorem CriticalPacketSets.packetSpace_inf_sup {ci cj ck : Fin t}
    {A Ei Ej Ek : Fin t → Finset ι}
    (hi : CriticalPacketSets ci A Ei) (hj : CriticalPacketSets cj A Ej)
    (hk : CriticalPacketSets ck A Ek) (hjk : cj ≠ ck) :
    (packetSpace Ei ⊓ packetSpace Ej) ⊔ (packetSpace Ei ⊓ packetSpace Ek) =
      packetSpace Ei := by
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  change coordSubspace (packetIndex Ei) ≤ _
  rw [coordSubspace_eq_span_stdBasis]
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  have hpi : stdBasis p ∈ packetSpace Ei := stdBasis_mem_coordSubspace hp
  have hsrc : p ∈ packetIndex A := by
    have h := mem_packetIndex.mp hp
    exact mem_packetIndex.mpr ⟨hi.1 p.1 h.1,hi.1 p.1 h.2⟩
  by_cases hd : p.1 = cj
  · have hne : p.1 ≠ ck := by intro he; exact hjk (hd.symm.trans he)
    refine (le_sup_right : packetSpace Ei ⊓ packetSpace Ek ≤
      (packetSpace Ei ⊓ packetSpace Ej) ⊔ (packetSpace Ei ⊓ packetSpace Ek)) ?_
    refine ⟨hpi,stdBasis_mem_coordSubspace ?_⟩
    rw [mem_packetIndex,hk.2 p.1 hne]
    exact mem_packetIndex.mp hsrc
  · refine (le_sup_left : packetSpace Ei ⊓ packetSpace Ej ≤
      (packetSpace Ei ⊓ packetSpace Ej) ⊔ (packetSpace Ei ⊓ packetSpace Ek)) ?_
    refine ⟨hpi,stdBasis_mem_coordSubspace ?_⟩
    rw [mem_packetIndex,hj.2 p.1 hd]
    exact mem_packetIndex.mp hsrc

end
end Hardness.FourToOne.Inner
