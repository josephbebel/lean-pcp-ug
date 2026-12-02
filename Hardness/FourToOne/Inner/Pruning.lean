import Hardness.FourToOne.Inner.FramePairs
import Hardness.FourToOne.Inner.PacketCounts

/-!
# The global list and table pruning in the shadow consistency argument

The shadow consistency argument of Lemma 6.60 of TR26-179 ("On the Hardness of 4-to-1 Games with
Perfect Completeness") uses every functional on the common window `W` whose agreement with the
table on the zoom-ins of `midFinset` reaches a threshold `a`. Filtering the whole finite dual
gives that list (`shadowGlobalList`); erasing every table entry that agrees with one of its members
(`prunePacketTable`) leaves agreement below `a` with every functional on `W`
(`prunePacketTable_agreement_lt`).

The file also contains a union bound over packet masses (`prob_match_le_of_total_mass`), a subset
selection with total mass in `[1, 2]` (`exists_subset_mass_between_one_two`), and
`not_shadowSampler_prune_statement`, which shows that the corresponding pruning bound for an
arbitrary list of global functionals is false. The quantitative bound on the residual pair test
needs Corollary E.3 of the paper and is not proved in this file.
-/

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical
open Boolean

noncomputable section

/-- A union bound weighted by packet masses. If every `x ∈ S` with `Ev x` satisfies some `A i x ∧
Van i g j x` with `i ∈ I`, `g ∈ L`, `j : Fin 2`, each conditional probability
`P(Van i g j | A i)` is at most `χ`, and the masses `P(A i)` sum to at most `2`, then
`P(Ev) ≤ 4 |L| χ`. -/
theorem prob_match_le_of_total_mass {α β γ : Type*} (S : Finset α) (I : Finset β)
    (A : β → α → Prop) (χ : ℝ) (L : Finset γ) (Van : β → γ → Fin 2 → α → Prop)
    (Ev : α → Prop) (hχ : 0 ≤ χ) (hmass : (∑ i ∈ I, finsetProb S (A i)) ≤ 2)
    (hS3 : ∀ i ∈ I, ∀ g ∈ L, ∀ j : Fin 2, condProb S (A i) (Van i g j) ≤ χ)
    (hcover : ∀ x ∈ S, Ev x → ∃ i ∈ I, ∃ g ∈ L, ∃ j : Fin 2, A i x ∧ Van i g j x) :
    finsetProb S Ev ≤ 4 * (L.card : ℝ) * χ := by
  classical
  let T := I ×ˢ (L ×ˢ (Finset.univ : Finset (Fin 2)))
  have hunion : finsetProb S Ev ≤ ∑ q ∈ T,
      finsetProb S (fun x => A q.1 x ∧ Van q.1 q.2.1 q.2.2 x) := by
    apply finsetProb_le_sum
    intro x hx hEv
    obtain ⟨i, hi, g, hg, j, hAi, hVan⟩ := hcover x hx hEv
    exact ⟨(i,g,j), by simp [T, hi, hg], hAi, hVan⟩
  have hterm : ∀ q ∈ T,
      finsetProb S (fun x => A q.1 x ∧ Van q.1 q.2.1 q.2.2 x) ≤ finsetProb S (A q.1) * χ := by
    intro q hq
    obtain ⟨hi, hrest⟩ := Finset.mem_product.mp hq
    have hg := (Finset.mem_product.mp hrest).1
    rw [finsetProb_and]
    exact mul_le_mul_of_nonneg_left (hS3 q.1 hi q.2.1 hg q.2.2) (finsetProb_nonneg _ _)
  have hsum : (∑ q ∈ T, finsetProb S (A q.1) * χ) =
      (∑ i ∈ I, finsetProb S (A i)) * ((L.card : ℝ) * 2 * χ) := by
    simp only [T, Finset.sum_product, Finset.sum_const, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc (∑ i ∈ I, ((L.card : ℝ) * 2) * (finsetProb S (A i) * χ)) =
          ∑ i ∈ I, finsetProb S (A i) * ((L.card : ℝ) * 2 * χ) :=
            Finset.sum_congr rfl (fun i hi => by ring)
      _ = _ := (Finset.sum_mul _ _ _).symm
  apply hunion.trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [hsum]
  have hmul := mul_le_mul_of_nonneg_right hmass
    (show 0 ≤ (L.card : ℝ) * 2 * χ by positivity)
  nlinarith

/-- If the table entry at `H` agrees with both `f` on `U` and `g` on `W ≥ U`, then `f` minus the
restriction of `g` vanishes on `H`. -/
theorem TableAgrees.vanishes_sub_restrict {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W U H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    {F : PacketTable t ι} {f : U →ₗ[ZMod 2] ZMod 2} {g : W →ₗ[ZMod 2] ZMod 2}
    (hUW : U ≤ W) (hf : TableAgrees F f H) (hg : TableAgrees F g H) :
    VanishesOn (f - restrictFunctional hUW g) H := by
  obtain ⟨hHU, hf⟩ := hf
  obtain ⟨hHW, hg⟩ := hg
  have heq : restrictFunctional hHU f = restrictFunctional hHW g :=
    Option.some_injective _ (hf.symm.trans hg)
  intro x hx
  have hh := LinearMap.congr_fun heq ⟨x,hx⟩
  simpa only [LinearMap.sub_apply, restrictFunctional, LinearMap.comp_apply,
    Submodule.inclusion_apply, sub_eq_zero] using hh

variable {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The list of all functionals `g` on `W` whose agreement probability with the table `F` over
the zoom-ins `midFinset ell Q W` is at least `a`. -/
def shadowGlobalList (ell : ℕ) (F : PacketTable t ι)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (a : ℝ) :
    Finset (W →ₗ[ZMod 2] ZMod 2) :=
  Finset.univ.filter fun g => a ≤ finsetProb (midFinset ell Q W) (TableAgrees F g)

/-- The table `F` with every entry erased (set to `none`) that agrees with some member of
`shadowGlobalList ell F Q W a`. -/
def prunePacketTable (ell : ℕ) (F : PacketTable t ι)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (a : ℝ) : PacketTable t ι :=
  fun H => if ∃ g ∈ shadowGlobalList ell F Q W a, TableAgrees F g H then none else F H

/-- A functional agrees with the pruned table at `H` exactly when it agrees with `F` at `H` and no
member of the global list agrees with `F` at `H`. -/
theorem prunePacketTable_agrees_iff (ell : ℕ) (F : PacketTable t ι)
    (Q W U H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (a : ℝ)
    (f : U →ₗ[ZMod 2] ZMod 2) :
    TableAgrees (prunePacketTable ell F Q W a) f H ↔
      TableAgrees F f H ∧ ¬ ∃ g ∈ shadowGlobalList ell F Q W a, TableAgrees F g H := by
  classical
  by_cases hm : ∃ g ∈ shadowGlobalList ell F Q W a, TableAgrees F g H
  · have heq : prunePacketTable ell F Q W a H = none := ite_eq_left hm
    constructor
    · rintro ⟨h, hF⟩
      rw [heq] at hF
      cases hF
    · rintro ⟨_, hnot⟩
      exact (hnot hm).elim
  · have heq : prunePacketTable ell F Q W a H = F H := ite_eq_right hm
    constructor
    · rintro ⟨h, hF⟩
      exact ⟨⟨h, heq.symm.trans hF⟩, hm⟩
    · rintro ⟨⟨h, hF⟩, _⟩
      exact ⟨h, heq.trans hF⟩

/-- For `0 < a`, every functional on `W` agrees with the pruned table with probability less than
`a` over `midFinset ell Q W`. -/
theorem prunePacketTable_agreement_lt (ell : ℕ) (F : PacketTable t ι)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) {a : ℝ} (ha : 0 < a)
    (g : W →ₗ[ZMod 2] ZMod 2) :
    finsetProb (midFinset ell Q W) (TableAgrees (prunePacketTable ell F Q W a) g) < a := by
  classical
  by_cases hg : g ∈ shadowGlobalList ell F Q W a
  · have hz : finsetProb (midFinset ell Q W)
        (TableAgrees (prunePacketTable ell F Q W a) g) = 0 := by
      rw [finsetProb_apply]
      have he : (midFinset ell Q W).filter
          (TableAgrees (prunePacketTable ell F Q W a) g) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro H hH h
        have hh := (prunePacketTable_agrees_iff ell F Q W W H a g).mp h
        exact hh.2 ⟨g, hg, hh.1⟩
      rw [he, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [hz]
    exact ha
  · have hlt : finsetProb (midFinset ell Q W) (TableAgrees F g) < a := by
      simpa only [shadowGlobalList, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] using hg
    apply lt_of_le_of_lt (finsetProb_mono _ ?_) hlt
    intro H hH h
    exact ((prunePacketTable_agrees_iff ell F Q W W H a g).mp h).1

/-- If every weight is at most `1` and the total weight of `T` is at least `1`, some subset of `T`
has total weight in `[1, 2]`. -/
theorem exists_subset_mass_between_one_two {α : Type*} (T : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ T, w i ≤ 1) (hT : 1 ≤ ∑ i ∈ T, w i) :
    ∃ U ⊆ T, 1 ≤ ∑ i ∈ U, w i ∧ (∑ i ∈ U, w i) ≤ 2 := by
  classical
  revert hw hT
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    intro hw hT
    by_cases hmass : 1 ≤ ∑ j ∈ T, w j
    · obtain ⟨U, hUT, hU1, hU2⟩ := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj)) hmass
      exact ⟨U, hUT.trans (Finset.subset_insert _ _), hU1, hU2⟩
    · refine ⟨insert i T, Finset.Subset.refl _, hT, ?_⟩
      rw [Finset.sum_insert hi]
      have hwi := hw i (Finset.mem_insert_self _ _)
      linarith

theorem pruning_decay_bound (d : ℕ) :
    (1 / 2 : ℝ) ^ (3 * d + 20) < (1000 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (3 * d) *
      (1 / 2 : ℝ) ^ 3 := by
  rw [pow_add, mul_comm (1000 : ℝ)⁻¹ ((1 / 2 : ℝ) ^ (3 * d)), mul_assoc]
  exact mul_lt_mul_of_pos_left (by norm_num) (pow_pos (by norm_num) _)

/-- The pruning bound for the residual pair test fails for an arbitrary list of global
functionals: the displayed universal statement is false. The counterexample uses one block, the
empty list `L`, a fully pinned frame (`q' = D`) and the zero table; the residual event then has
probability `1`, which exceeds `σ + (1/2)^(dim W - D)`. -/
theorem not_shadowSampler_prune_statement :
    ¬ (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) (γ : Type)
      (cs : ℕ → Fin t) (Es : Fin t → Finset ι) (ell s b q' D : ℕ)
      (pre : ℕ → F2Vec (Fin t × ι × ι))
      (Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
      (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
      (F : PacketTable t ι) (fs : (i : ℕ) → Ws i →ₗ[ZMod 2] ZMod 2)
      (L : Finset γ) (gl : γ → W →ₗ[ZMod 2] ZMod 2) (σ a CD : ℝ),
      D = shadowD ell → (1/2 : ℝ)^(shadowH0 ell/8) ≤ σ →
      a < CD⁻¹*(1/2 : ℝ)^(3*q')*σ^3 →
      (∀ g ∈ L, a ≤ finsetProb (midFinset ell Q' W) (fun H => TableAgrees F (gl g) H)) →
      ∀ m : ℕ, finsetProb (rowSampleFinset D q' pre W)
        (fun r => (∃ i ∈ Finset.range m, shadowLabelEvent cs Es ell s b Q Q' Ws F fs i r) ∧
          ¬ shadowMatch ell F L gl r) ≤ σ+(1/2 : ℝ)^(Module.finrank (ZMod 2) W-D)) := by
  classical
  intro hclaim
  have hfalse (I : Type) [Fintype I] [DecidableEq I] (hcard : 2^160 ≤ Fintype.card I)
      (D : ℕ) (hD : D = shadowD 80) : False := by
    let R : ℕ := 2^160
    let Es : Fin 1 → Finset I := fun _ => Finset.univ
    let c : Fin 1 := 0
    let W := packetSpace Es
    have hd : 0 < D := by norm_num [hD,shadowD,shadowH0]
    have hd2 : D ≤ 160 := by norm_num [hD,shadowD,shadowH0]
    have hs : 0 < satMult R D := by norm_num [satMult,R,hD,shadowD,shadowH0]
    have hdvd : 2^D ∣ R := pow_dvd_pow 2 hd2
    have hn : ∀ j ∈ critOne c, satMass R D ≤ (Es j).card := by
      intro j hj
      simpa only [Es,Finset.card_univ] using (satMass_le R D).trans hcard
    obtain ⟨K,hK⟩ := codeExt_nonempty (Finset.singleton_nonempty c) (Nat.zero_le D) hdvd hn
      (codeAt_zero_bot (R := R) (critOne c) Es)
    have hcode : CodeAt (critOne c) Es R D K := (mem_codeExt.mp hK).1
    have hKrank : Module.finrank (ZMod 2) K = D :=
      CodeAt.finrank_eq (Finset.singleton_nonempty c) hs hd hcode
    have hKW : K ≤ W := CodeAt.le_packetSpace hcode
    obtain ⟨T,hTli,hTK,-⟩ := exists_fin_extend (W := K) (m := 0) (n := D)
      (Nat.zero_le _) (le_of_eq hKrank.symm) Fin.elim0 linearIndependent_empty_type (fun j => j.elim0)
    have hspan : Submodule.span (ZMod 2) (Set.range T) = K := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨j,rfl⟩; exact hTK j
      · rw [finrank_span_eq_card hTli,Fintype.card_fin,hKrank]
    let pre : ℕ → F2Vec (Fin 1 × I × I) := fun j => if hj : j < D then T ⟨j,hj⟩ else 0
    have hpre (j : Fin D) : pre j = T j := by simp only [pre,dite_eq_left j.2]
    have hsample : rowSampleFinset D D pre W = {T} := by
      ext r
      rw [rowSampleFinset_eq_rowTuples,mem_rowTuples,Finset.mem_singleton]
      constructor
      · intro hr; funext j; exact (hr.2 j j.2).trans (hpre j)
      · rintro rfl
        exact ⟨fun j => hKW (hTK j),fun j hj => (hpre j).symm⟩
    let F : PacketTable 1 I := fun _ => some 0
    have htable (L : Submodule (ZMod 2) (F2Vec (Fin 1 × I × I))) (hL : L ≤ K) :
        TableAgrees F (0 : K →ₗ[ZMod 2] ZMod 2) L := by
      exact ⟨hL,rfl⟩
    have hupper : shadowUpperEvent (fun _ => c) Es 80 1 0 ⊥ ⊥ (fun _ => K) 0 T := by
      unfold shadowUpperEvent
      rw [pairSpan_eq_span_range,hspan,mem_shadowFinset]
      refine ⟨hKW,le_rfl,hKrank,by simp,?_⟩
      have hscale : shadowScale 80 D 0 1 = satMult R D := by
        norm_num [shadowScale,satMult,R,hD,shadowD,shadowH0]
      rw [Nat.add_zero,hscale,sup_bot_eq]
      exact hcode
    have hlabel : shadowLabelEvent (fun _ => c) Es 80 1 0 ⊥ ⊥ (fun _ => K) F (fun _ => 0) 0 T :=
      ⟨hupper,htable _ (rowSpan_le T _ (fun j _ => hTK j)),
        htable _ (rowSpan_le T _ (fun j _ => hTK j))⟩
    have hevent : (∃ i ∈ Finset.range 1,
          shadowLabelEvent (fun _ => c) Es 80 1 0 ⊥ ⊥ (fun _ => K) F (fun _ => 0) i T) ∧
        ¬ shadowMatch 80 F (∅ : Finset Unit) (fun _ => (0 : W →ₗ[ZMod 2] ZMod 2)) T :=
      ⟨⟨0,by simp,hlabel⟩,by simp [shadowMatch]⟩
    have hprob : finsetProb (rowSampleFinset D D pre W)
        (fun r => (∃ i ∈ Finset.range 1,
          shadowLabelEvent (fun _ => c) Es 80 1 0 ⊥ ⊥ (fun _ => K) F (fun _ => 0) i r) ∧
          ¬ shadowMatch 80 F (∅ : Finset Unit) (fun _ => (0 : W →ₗ[ZMod 2] ZMod 2)) r) = 1 := by
      rw [hsample,finsetProb_apply]
      simp only [Finset.filter_singleton,ite_eq_left hevent,Finset.card_singleton,Nat.cast_one,div_one]
    have hWdim : Module.finrank (ZMod 2) W = (Fintype.card I)^2 := by
      rw [show W = packetSpace Es from rfl,finrank_packetSpace_eq_sum_sq]
      simp [Es]
    have hroom : D+2 ≤ Module.finrank (ZMod 2) W := by
      rw [hWdim]
      have hnum : D+2 ≤ R^2 := by norm_num [R,hD,shadowD,shadowH0]
      exact hnum.trans (Nat.pow_le_pow_left hcard 2)
    have hframe : (1/2 : ℝ)^(Module.finrank (ZMod 2) W-D) ≤ 1/4 := by
      calc _ ≤ (1/2 : ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
           _ = _ := by norm_num
    have hsigma : (1 / 2 : ℝ) ^ (shadowH0 80 / 8) ≤ 1 / 2 := by
      norm_num [shadowH0]
    have hlist : ∀ g ∈ (∅ : Finset Unit),
        (1 / 2 : ℝ) ^ (3 * D + 20) ≤
          finsetProb (midFinset 80 ⊥ W) (fun H => TableAgrees F
            ((fun _ : Unit => (0 : W →ₗ[ZMod 2] ZMod 2)) g) H) := by
      intro g hg
      exact (Finset.notMem_empty g hg).elim
    have hdec := pruning_decay_bound D
    have hbad := hclaim I 1 Unit (fun _ => c) Es 80 1 0 D D pre ⊥ ⊥ W (fun _ => K)
      F (fun _ => 0) ∅ (fun _ => 0) (1/2) ((1/2 : ℝ)^(3*D+20)) 1000
      hD hsigma hdec hlist 1
    rw [hprob] at hbad
    linarith

  exact hfalse (Fin (2^160)) (by simp) (shadowD 80) rfl

end
end Hardness.FourToOne.Inner
