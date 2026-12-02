import Hardness.FourToOne.Inner.Shadow
import Hardness.FourToOne.Inner.PacketGeometry
import Mathlib.GroupTheory.Index
/-!
# Shadow counts in packet spaces

The counting step of Lemma 6.60 of TR26-179 ("On the Hardness of 4-to-1 Games with Perfect
Completeness"). Fixing one valid upper code `K₀` and varying the free rows in the kernel of the
projection to the critical block gives a lower bound on the number of row tuples whose span is a
code of the critical block (`card_codeAt_rows_mul_ge`, `card_codeExt_filter_mul_ge`). Normalizing
gives a lower bound on the probability of the single-petal shadow event for a packet window `Z`
inside any containing window `W` (`prob_shadow_single_ge`). For two packets with different
critical indices, the joint shadow event is a code event for both critical indices in the
intersection packet, and its probability is computed exactly, still normalized by `W`
(`prob_shadow_pair_eq`, `card_codeExt_packet_pair_mul`).

The last three theorems are the numerical inequalities on the sunflower and pinning parameters
used in Lemma 6.60 (`sunflower_budget_bound`, `sunflower_budget_bound_sharp`,
`critical_pool_density_budget`).
-/

namespace Hardness.FourToOne.Inner
open scoped Classical
open Boolean
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- A code condition at the single critical index `c` depends only on the block `Es c` and on
containment in the packet space: if `Es c = Fs c`, `K` is a code for `Es` and `K ≤ packetSpace Fs`,
then `K` is a code for `Fs`. -/
theorem codeAt_of_critical_eq {c : Fin t} {Es Fs : Fin t → Finset ι} {R d : ℕ}
    (hd : 0 < d) (hs : 0 < satMult R d) (hc : Es c = Fs c)
    {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hK : CodeAt (critOne c) Es R d K) (hKF : K ≤ packetSpace Fs) :
    CodeAt (critOne c) Fs R d K := by
  classical
  have hdim : Module.finrank (ZMod 2) K = d :=
    CodeAt.finrank_eq (Finset.singleton_nonempty c) hs hd hK
  obtain ⟨T,hTli,hTK,-⟩ := exists_fin_extend (W := K) (m := 0) (n := d)
    (Nat.zero_le _) (le_of_eq hdim.symm) Fin.elim0 linearIndependent_empty_type (fun j => j.elim0)
  have hspan : Submodule.span (ZMod 2) (Set.range T) = K := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j,rfl⟩
      exact hTK j
    · rw [finrank_span_eq_card hTli,Fintype.card_fin,hdim]
  have hframe := (codeAt_span_iff_blockFrame hd hs
    (fun j => CodeAt.le_packetSpace hK (hTK j))).mp (hspan.symm ▸ hK)
  have hframeF : BlockFrame c Fs d (satMult R d) (fun j => unblock c (T j)) := by
    simpa only [BlockFrame,hc] using hframe
  rw [← hspan]
  exact (codeAt_span_iff_blockFrame hd hs (fun j => hKF (hTK j))).mpr hframeF

/-- The joint shadow event for two packets `Ei`, `Ej` with critical indices `ci`, `cj` equals the
joint shadow event in a common packet `E` on the window `Zi ⊓ Zj`, provided `E` has the same
critical blocks (`Ei ci = E ci`, `Ej cj = E cj`) and `Zi ⊓ Zj ≤ packetSpace E`. -/
theorem shadowFinset_inter_packet_eq {ci cj : Fin t}
    {Ei Ej E : Fin t → Finset ι} {ell s d b : ℕ}
    {Q Q' Zi Zj : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hd : d+b ≤ 2*ell) (hdb : 0 < d+b)
    (hs : 0 < satMult (2^(2*ell)*s) (d+b))
    (hi : Ei ci = E ci) (hj : Ej cj = E cj)
    (hZi : Zi ≤ packetSpace Ei) (hZj : Zj ≤ packetSpace Ej)
    (hQ : Q ≤ Zi ⊓ Zj) (hZ : Zi ⊓ Zj ≤ packetSpace E) :
    shadowFinset ci Ei ell s d b Q Q' Zi ∩ shadowFinset cj Ej ell s d b Q Q' Zj =
      shadowFinset ci E ell s d b Q Q' (Zi ⊓ Zj) ∩
        shadowFinset cj E ell s d b Q Q' (Zi ⊓ Zj) := by
  classical
  have hscale := shadowScale_eq_satMult ell d b s hd
  ext L
  simp only [Finset.mem_inter,mem_shadowFinset,hscale]
  constructor
  · rintro ⟨⟨-,hLi,hLrank,hLQ,hci⟩,⟨-,hLj,-,-,hcj⟩⟩
    have hLZ : L ≤ Zi ⊓ Zj := le_inf hLi hLj
    have hK : L ⊔ Q ≤ packetSpace E := le_trans (sup_le hLZ hQ) hZ
    exact ⟨⟨le_trans hLZ hZ,hLZ,hLrank,hLQ,codeAt_of_critical_eq hdb hs hi hci hK⟩,
      ⟨le_trans hLZ hZ,hLZ,hLrank,hLQ,codeAt_of_critical_eq hdb hs hj hcj hK⟩⟩
  · rintro ⟨⟨-,hLZ,hLrank,hLQ,hci⟩,⟨-,-,-,-,hcj⟩⟩
    have hLi := le_trans hLZ inf_le_left
    have hLj := le_trans hLZ inf_le_right
    have hKi : L ⊔ Q ≤ packetSpace Ei :=
      le_trans (sup_le hLi (le_trans hQ inf_le_left)) hZi
    have hKj : L ⊔ Q ≤ packetSpace Ej :=
      le_trans (sup_le hLj (le_trans hQ inf_le_right)) hZj
    exact ⟨⟨le_trans hLi hZi,hLi,hLrank,hLQ,codeAt_of_critical_eq hdb hs hi.symm hci hKi⟩,
      ⟨le_trans hLj hZj,hLj,hLrank,hLQ,codeAt_of_critical_eq hdb hs hj.symm hcj hKj⟩⟩

/-- The exact probability of the joint shadow event for two packets. If `Ei ci ⊆ Ej ci` and
`Ej cj ⊆ Ei cj`, the probability over row samples in `W` that the pair span lies in both shadow
finsets equals `2^(b(d - q'))` times the number of two-index codes over `Q` in the intersection
packet `Ei ∩ Ej` contained in `Zi ⊓ Zj`, times `rowFibreCard d q'`, divided by
`(2^(dim W))^(d - q')`. -/
theorem prob_shadow_pair_eq {ci cj : Fin t} {Ei Ej : Fin t → Finset ι}
    {ell s d b q' : ℕ}
    {Q Q' Zi Zj W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hd : d+b ≤ 2*ell) (hdb : 0 < d+b) (hq : q' ≤ d) (hb : b ≤ 1)
    (hs : 0 < satMult (2^(2*ell)*s) (d+b))
    (hi : Ei ci ⊆ Ej ci) (hj : Ej cj ⊆ Ei cj)
    (hZi : Zi ≤ packetSpace Ei) (hZj : Zj ≤ packetSpace Ej)
    (hQ'Q : Q' ≤ Q) (hQrank : Module.finrank (ZMod 2) Q = q'+b)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hQ : Q ≤ Zi ⊓ Zj) (hZW : Zi ⊓ Zj ≤ W)
    (pre : ℕ → F2Vec (Fin t × ι × ι)) (hpre : ∀ j < q', pre j ∈ Q')
    (hpreLI : LinearIndependent (ZMod 2) fun j : Fin q' => pre j) :
    finsetProb (rowSampleFinset d q' pre W) (fun r =>
      pairSpan (shadowH0 ell) ell r ∈ shadowFinset ci Ei ell s d b Q Q' Zi ∧
      pairSpan (shadowH0 ell) ell r ∈ shadowFinset cj Ej ell s d b Q Q' Zj) =
      (2 : ℝ)^(b*(d-q')) *
        (((codeExt ({ci,cj} : Finset (Fin t)) (fun j => Ei j ∩ Ej j)
          (2^(2*ell)*s) (d+b) Q).filter fun K => K ≤ Zi ⊓ Zj).card : ℝ) *
          (rowFibreCard d q' : ℝ) / (((2^Module.finrank (ZMod 2) W)^(d-q') : ℕ) : ℝ) := by
  classical
  let E : Fin t → Finset ι := fun j => Ei j ∩ Ej j
  have hci : Ei ci = E ci := (Finset.inter_eq_left.mpr hi).symm
  have hcj : Ej cj = E cj := (Finset.inter_eq_right.mpr hj).symm
  have hZ : Zi ⊓ Zj ≤ packetSpace E := by
    intro x hx
    rw [packetSpace,mem_coordSubspace_iff]
    intro p hp
    by_cases hpi : p ∈ packetIndex Ei
    · have hpj : p ∉ packetIndex Ej := by
        intro hpj
        apply hp
        apply mem_packetIndex.mpr
        exact ⟨Finset.mem_inter.mpr ⟨(mem_packetIndex.mp hpi).1,(mem_packetIndex.mp hpj).1⟩,
          Finset.mem_inter.mpr ⟨(mem_packetIndex.mp hpi).2,(mem_packetIndex.mp hpj).2⟩⟩
      exact mem_coordSubspace_iff.mp (hZj hx.2) p hpj
    · exact mem_coordSubspace_iff.mp (hZi hx.1) p hpi
  let S := shadowFinset ci Ei ell s d b Q Q' Zi ∩ shadowFinset cj Ej ell s d b Q Q' Zj
  have hcard : S.card = 2^(b*(d-q')) *
      ((codeExt ({ci,cj} : Finset (Fin t)) E (2^(2*ell)*s) (d+b) Q).filter
        fun K => K ≤ Zi ⊓ Zj).card := by
    dsimp only [S]
    rw [shadowFinset_inter_packet_eq hd hdb hs hci hcj hZi hZj hQ hZ]
    simpa only [inf_idem] using card_shadowFinset_inter_eq (ci := ci) (cj := cj)
      hd hdb hq hb hs hQ'Q hQrank hQ'rank
      (show Q ≤ (Zi ⊓ Zj) ⊓ (Zi ⊓ Zj) from le_inf hQ hQ)
      (le_trans inf_le_left hZ)
  have hle : ∀ L ∈ S, L ≤ W := by
    intro L hL
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hL
    exact le_trans (le_inf (mem_shadowFinset.mp hi).2.1 (mem_shadowFinset.mp hj).2.1) hZW
  have hrank : ∀ L ∈ S, Module.finrank (ZMod 2) L = d := by
    intro L hL
    exact (mem_shadowFinset.mp (Finset.mem_inter.mp hL).1).2.2.1
  have hprefix : ∀ L ∈ S, ∀ j < q', pre j ∈ L := by
    intro L hL j hj
    have hLQ := (mem_shadowFinset.mp (Finset.mem_inter.mp hL).1).2.2.2.1
    have hpL : pre j ∈ L ⊓ Q := by rw [hLQ]; exact hpre j hj
    exact hpL.1
  have hprob := finsetProb_pairSpan_mem_eq ell d q' hq pre
    (fun j hj => hZW (hQ (hQ'Q (hpre j hj)))) hpreLI S hle hrank hprefix
  have hevent : (fun r : Fin d → F2Vec (Fin t × ι × ι) => pairSpan (shadowH0 ell) ell r ∈ S) =
      (fun r => pairSpan (shadowH0 ell) ell r ∈ shadowFinset ci Ei ell s d b Q Q' Zi ∧
        pairSpan (shadowH0 ell) ell r ∈ shadowFinset cj Ej ell s d b Q Q' Zj) := by
    funext r
    exact propext Finset.mem_inter
  rw [hevent,hcard] at hprob
  push_cast at hprob
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hprob


/-- For a packet `E` obtained from `A` by thinning block `c`, and rows `T` in `packetSpace A`: the
span of `T` is a code for `E` at `c` if and only if the critical blocks of the rows form a
`BlockFrame` for `E`. -/
theorem CriticalPacketSets.codeAt_span_iff_blockFrame {c : Fin t}
    {A E : Fin t → Finset ι} (hE : CriticalPacketSets c A E)
    {R d : ℕ} (hd : 0 < d) (hs : 0 < satMult R d)
    {T : Fin d → F2Vec (Fin t × ι × ι)} (hT : ∀ m, T m ∈ packetSpace A) :
    CodeAt (critOne c) E R d (Submodule.span (ZMod 2) (Set.range T)) ↔
      BlockFrame c E d (satMult R d) (fun m => unblock c (T m)) := by
  constructor
  · intro h
    exact (Hardness.FourToOne.Inner.codeAt_span_iff_blockFrame hd hs (fun m => CodeAt.le_packetSpace h
      (Submodule.subset_span ⟨m,rfl⟩))).mp h
  · intro h
    have hTE (m : Fin d) : T m ∈ packetSpace E := by
      rw [packetSpace,mem_coordSubspace_iff]
      rintro ⟨j,x,y⟩ hp
      by_cases hj : j = c
      · subst j
        obtain ⟨V,-,hV,hrows⟩ := h
        have hcrit := Lvec_mem_coordSubspace (s := satMult R d)
          (fun j => advEntry_mem hV j) (stdBasis m)
        rw [← hrows m] at hcrit
        exact mem_coordSubspace_iff.mp hcrit (x,y) (by simpa only
          [Finset.mem_product,mem_packetIndex] using hp)
      · have hpA : (j,x,y) ∉ packetIndex A := by
          simpa only [mem_packetIndex,← hE.2 j hj] using hp
        exact mem_coordSubspace_iff.mp (hT m) (j,x,y) hpA
    exact (Hardness.FourToOne.Inner.codeAt_span_iff_blockFrame hd hs hTE).mpr h

/-- For packets `Ei`, `Ej` thinned from the same source `A` at distinct critical indices, the
number of two-index codes over `Q` in the intersection packet, times
`(2^(dim packetSpace A))^(d - p)`, equals the product of the two single-index code counts times
`rowFibreCard d p`. -/
theorem card_codeExt_packet_pair_mul {ci cj : Fin t} {A Ei Ej : Fin t → Finset ι}
    (hi : CriticalPacketSets ci A Ei) (hj : CriticalPacketSets cj A Ej) (hc : ci ≠ cj)
    {R d p : ℕ} (hd : 0 < d) (hs : 0 < satMult R d) (hp : p ≤ d)
    {Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQrank : Module.finrank (ZMod 2) Q = p) (hQA : Q ≤ packetSpace A) :
    (codeExt ({ci,cj} : Finset (Fin t)) (fun j => Ei j ∩ Ej j) R d Q).card *
        (2^Module.finrank (ZMod 2) (packetSpace A))^(d-p) =
      (codeExt (critOne ci) Ei R d Q).card * (codeExt (critOne cj) Ej R d Q).card *
        rowFibreCard d p := by
  classical
  let E : Fin t → Finset ι := fun j => Ei j ∩ Ej j
  have hci : Ei ci = E ci := by
    dsimp [E]
    rw [hj.2 ci hc,Finset.inter_eq_left.mpr (hi.1 ci)]
  have hcj : Ej cj = E cj := by
    dsimp [E]
    rw [hi.2 cj hc.symm,Finset.inter_eq_right.mpr (hj.1 cj)]
  have hEi : packetSpace E ≤ packetSpace Ei := by
    apply coordSubspace_mono
    intro z hz
    obtain ⟨hx,hy⟩ := mem_packetIndex.mp hz
    exact mem_packetIndex.mpr ⟨(Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hy).1⟩
  have hEj : packetSpace E ≤ packetSpace Ej := by
    apply coordSubspace_mono
    intro z hz
    obtain ⟨hx,hy⟩ := mem_packetIndex.mp hz
    exact mem_packetIndex.mpr ⟨(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hy).2⟩
  have hcap : packetSpace Ei ⊓ packetSpace Ej ≤ packetSpace E := by
    intro x hx
    rw [packetSpace,mem_coordSubspace_iff]
    intro z hz
    by_cases hzi : z ∈ packetIndex Ei
    · have hzj : z ∉ packetIndex Ej := by
        intro hzj
        apply hz
        exact mem_packetIndex.mpr
          ⟨Finset.mem_inter.mpr ⟨(mem_packetIndex.mp hzi).1,(mem_packetIndex.mp hzj).1⟩,
            Finset.mem_inter.mpr ⟨(mem_packetIndex.mp hzi).2,(mem_packetIndex.mp hzj).2⟩⟩
      exact mem_coordSubspace_iff.mp hx.2 z hzj
    · exact mem_coordSubspace_iff.mp hx.1 z hzi
  have hpair (K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
      CodeAt (critOne ci) Ei R d K ∧ CodeAt (critOne cj) Ej R d K ↔
        CodeAt ({ci,cj} : Finset (Fin t)) E R d K := by
    constructor
    · rintro ⟨hKi,hKj⟩
      have hK := (le_inf (CodeAt.le_packetSpace hKi) (CodeAt.le_packetSpace hKj)).trans hcap
      exact CodeAt_pair hs hd (codeAt_of_critical_eq hd hs hci hKi hK)
        (codeAt_of_critical_eq hd hs hcj hKj hK)
    · intro hK
      have hKi : CodeAt (critOne ci) E R d K :=
        CodeAt.mono (by intro z hz; simp only [critOne,Finset.mem_singleton] at hz; simp [hz]) hK
      have hKj : CodeAt (critOne cj) E R d K :=
        CodeAt.mono (by intro z hz; simp only [critOne,Finset.mem_singleton] at hz; simp [hz]) hK
      exact ⟨codeAt_of_critical_eq hd hs hci.symm hKi ((CodeAt.le_packetSpace hK).trans hEi),
        codeAt_of_critical_eq hd hs hcj.symm hKj ((CodeAt.le_packetSpace hK).trans hEj)⟩
  obtain ⟨v,hvli,hvQ,-⟩ := exists_fin_extend (W := Q) (m := 0) (n := p)
    (Nat.zero_le _) (le_of_eq hQrank.symm) Fin.elim0 linearIndependent_empty_type (fun j => j.elim0)
  have hvspan : Submodule.span (ZMod 2) (Set.range v) = Q := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j,rfl⟩
      exact hvQ j
    · rw [finrank_span_eq_card hvli,Fintype.card_fin,hQrank]
  let pre : ℕ → F2Vec (Fin t × ι × ι) := fun j => if h : j < p then v ⟨j,h⟩ else 0
  have hpre (j : Fin p) : pre j = v j := by simp only [pre,dite_eq_left j.2]
  have hpreQ (j : ℕ) (hj : j < p) : pre j ∈ Q := by
    rw [show pre j = v ⟨j,hj⟩ from hpre ⟨j,hj⟩]
    exact hvQ _
  have hpreLI : LinearIndependent (ZMod 2) fun j : Fin p => pre j := by
    rw [funext hpre]
    exact hvli
  let S := rowSampleFinset d p pre (packetSpace A)
  have hmem (T : Fin d → F2Vec (Fin t × ι × ι)) (hT : T ∈ S) :
      (∀ m, T m ∈ packetSpace A) ∧ ∀ m : Fin d, (m : ℕ) < p → T m = pre m := by
    dsimp only [S] at hT
    rwa [rowSampleFinset_eq_rowTuples,mem_rowTuples] at hT
  have hQspan (T : Fin d → F2Vec (Fin t × ι × ι)) (hT : T ∈ S) :
      Q ≤ Submodule.span (ZMod 2) (Set.range T) := by
    rw [← hvspan,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    have ht := (hmem T hT).2 ⟨j,by omega⟩ j.2
    rw [show pre (j : ℕ) = v j from hpre j] at ht
    exact Submodule.subset_span ⟨⟨j,by omega⟩,ht⟩
  have hScard : S.card = (2^Module.finrank (ZMod 2) (packetSpace A))^(d-p) := by
    dsimp only [S]
    rw [rowSampleFinset_eq_rowTuples,card_rowTuples p pre (packetSpace A)
      (fun j hj => hQA (hpreQ j hj)) d hp]
  have hcount (J : Finset (Fin t)) (F : Fin t → Finset ι) (hJ : J.Nonempty)
      (hF : packetSpace F ≤ packetSpace A) :
      (S.filter fun T => CodeAt J F R d (Submodule.span (ZMod 2) (Set.range T))).card =
        (codeExt J F R d Q).card * rowFibreCard d p := by
    have h := card_filter_pairSpan_mem 0 d p hp pre hpreLI (codeExt J F R d Q)
      (fun K hK => (CodeAt.le_packetSpace (mem_codeExt.mp hK).1).trans hF)
      (fun K hK => CodeAt.finrank_eq hJ hs hd (mem_codeExt.mp hK).1)
      (fun K hK j hj => (mem_codeExt.mp hK).2 (hpreQ j hj))
    rw [← h]
    congr 1
    apply Finset.filter_congr
    intro T hT
    rw [pairSpan_eq_span_range,mem_codeExt]
    exact ⟨fun h => ⟨h,hQspan T hT⟩,fun h => h.1⟩
  have hind := card_swap_indep S (fun T => fun m => unblock cj (T m))
    (fun T => BlockFrame ci Ei d (satMult R d) (fun m => unblock ci (T m)))
    (BlockFrame cj Ej d (satMult R d))
    (fun T Y => fun m => T m - block cj (unblock cj (T m)) + block cj (Y m))
    ?_ ?_ ?_ ?_ ?_
  · have hFi : ∀ T ∈ S, BlockFrame ci Ei d (satMult R d) (fun m => unblock ci (T m)) ↔
        CodeAt (critOne ci) Ei R d (Submodule.span (ZMod 2) (Set.range T)) :=
      fun T hT => (hi.codeAt_span_iff_blockFrame hd hs (hmem T hT).1).symm
    have hFj : ∀ T ∈ S, BlockFrame cj Ej d (satMult R d) (fun m => unblock cj (T m)) ↔
        CodeAt (critOne cj) Ej R d (Submodule.span (ZMod 2) (Set.range T)) :=
      fun T hT => (hj.codeAt_span_iff_blockFrame hd hs (hmem T hT).1).symm
    have heq : S.filter (fun T => BlockFrame ci Ei d (satMult R d) (fun m => unblock ci (T m)) ∧
        BlockFrame cj Ej d (satMult R d) (fun m => unblock cj (T m))) =
        S.filter (fun T => CodeAt ({ci,cj} : Finset (Fin t)) E R d
          (Submodule.span (ZMod 2) (Set.range T))) := by
      apply Finset.filter_congr
      intro T hT
      rw [hFi T hT,hFj T hT,hpair]
    rw [heq,Finset.filter_congr hFi,Finset.filter_congr hFj,
      hcount _ _ (Finset.insert_nonempty _ _) (hEi.trans hi.packetSpace_le),
      hcount _ _ (Finset.singleton_nonempty _) hi.packetSpace_le,
      hcount _ _ (Finset.singleton_nonempty _) hj.packetSpace_le,hScard] at hind
    apply Nat.eq_of_mul_eq_mul_right (rowFibreCard_pos d p)
    calc
      _ = ((codeExt ({ci,cj} : Finset (Fin t)) E R d Q).card * rowFibreCard d p) *
          (2^Module.finrank (ZMod 2) (packetSpace A))^(d-p) := by ring
      _ = _ := hind
      _ = _ := by ring
  · intro T hT Y hY
    obtain ⟨T',hT',rfl⟩ := Finset.mem_image.mp hY
    dsimp only [S]
    rw [rowSampleFinset_eq_rowTuples,mem_rowTuples]
    refine ⟨fun m => ?_,fun m hm => ?_⟩
    · exact Submodule.add_mem _ (Submodule.sub_mem _ ((hmem T hT).1 m)
        (block_mem_packetSpace A cj (unblock_mem_of_mem_packetSpace cj ((hmem T hT).1 m))))
        (block_mem_packetSpace A cj (unblock_mem_of_mem_packetSpace cj ((hmem T' hT').1 m)))
    · rw [(hmem T hT).2 m hm,(hmem T' hT').2 m hm]
      abel
  · intro T Y
    funext m
    rw [map_add,map_sub,unblock_block_self,unblock_block_self,sub_self,zero_add]
  · intro T Y Y'
    funext m
    change T m - block cj (unblock cj (T m)) + block cj (Y m) -
        block cj (unblock cj (T m - block cj (unblock cj (T m)) + block cj (Y m))) +
          block cj (Y' m) = T m - block cj (unblock cj (T m)) + block cj (Y' m)
    rw [map_add,map_sub,unblock_block_self,unblock_block_self,sub_self,zero_add]
    abel
  · intro T
    funext m
    change T m - block cj (unblock cj (T m)) + block cj (unblock cj (T m)) = T m
    abel
  · intro T Y
    have heq : (fun m => unblock ci (T m - block cj (unblock cj (T m)) + block cj (Y m))) =
        (fun m => unblock ci (T m)) := by
      funext m
      rw [map_add,map_sub,unblock_block_of_ne hc,unblock_block_of_ne hc,sub_zero,add_zero]
    rw [heq]


/-- Given one row tuple `T₀` in `Z` whose span is a code at `c`, changing its free rows by
vectors in the kernel of the projection to the critical block keeps the code property. Hence
`(2^(dim Z))^(d - p)` is at most the number of such row tuples times
`(2^(|Es c|²))^(d - p)`. -/
theorem card_codeAt_rows_mul_ge {c : Fin t} {Es : Fin t → Finset ι} {R d p : ℕ}
    (hd : 0 < d) (hs : 0 < satMult R d) (hp : p ≤ d)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    (Z : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (hZ : Z ≤ packetSpace Es)
    (T₀ : Fin d → F2Vec (Fin t × ι × ι))
    (hT₀ : T₀ ∈ rowTuples d p pre Z)
    (hcode : CodeAt (critOne c) Es R d (Submodule.span (ZMod 2) (Set.range T₀))) :
    (2 ^ Module.finrank (ZMod 2) Z) ^ (d-p) ≤
      ((rowTuples d p pre Z).filter fun T =>
        CodeAt (critOne c) Es R d (Submodule.span (ZMod 2) (Set.range T))).card *
          (2 ^ (Es c).card ^ 2) ^ (d-p) := by
  classical
  let B := coordSubspace ((Es c) ×ˢ (Es c))
  let π : Z →ₗ[ZMod 2] B :=
    LinearMap.codRestrict B ((unblock c).comp Z.subtype)
      (fun z => unblock_mem_of_mem_packetSpace c (hZ z.2))
  let Φ : (Fin (d-p) → Z) →ₗ[ZMod 2] (Fin (d-p) → B) :=
    LinearMap.pi fun j => π.comp (LinearMap.proj j)
  let T : Φ.ker → Fin d → F2Vec (Fin t × ι × ι) := fun z j =>
    if hj : (j : ℕ) < p then T₀ j else T₀ j + (z.1 ⟨j-p,by omega⟩).1
  have hπzero (z : Φ.ker) (j : Fin (d-p)) : unblock c (z.1 j).1 = 0 := by
    have hz := congrFun (LinearMap.mem_ker.mp z.2) j
    exact congrArg Subtype.val hz
  have hmem (z : Φ.ker) : T z ∈ rowTuples d p pre Z := by
    rw [mem_rowTuples] at hT₀ ⊢
    constructor
    · intro j
      dsimp [T]
      split_ifs with hj
      · exact hT₀.1 j
      · exact Z.add_mem (hT₀.1 j) (z.1 _).2
    · intro j hj
      dsimp [T]
      rw [dite_eq_left hj]
      exact hT₀.2 j hj
  have heq (z : Φ.ker) : (fun j => unblock c (T z j)) =
      (fun j => unblock c (T₀ j)) := by
    funext j
    dsimp [T]
    split_ifs with hj
    · rfl
    · rw [map_add,hπzero,add_zero]
  have hCodeT (z : Φ.ker) : CodeAt (critOne c) Es R d
      (Submodule.span (ZMod 2) (Set.range (T z))) := by
    apply (codeAt_span_iff_blockFrame hd hs
      (fun j => hZ (((mem_rowTuples _).mp (hmem z)).1 j))).mpr
    rw [heq]
    exact (codeAt_span_iff_blockFrame hd hs
      (fun j => hZ (((mem_rowTuples _).mp hT₀).1 j))).mp hcode
  let S := (rowTuples d p pre Z).filter fun T =>
    CodeAt (critOne c) Es R d (Submodule.span (ZMod 2) (Set.range T))
  let f : Φ.ker → S := fun z => ⟨T z,Finset.mem_filter.mpr ⟨hmem z,hCodeT z⟩⟩
  have hf : Function.Injective f := by
    intro z z' h
    apply Subtype.ext
    funext j
    apply Subtype.ext
    have he := congrFun (congrArg Subtype.val h) ⟨p+j,by omega⟩
    dsimp [f,T] at he
    simp only [show ¬ p+(j : ℕ) < p from by omega, dite_false] at he
    have hj : (⟨p+(j : ℕ)-p,by omega⟩ : Fin (d-p)) = j := Fin.ext (by change p+(j : ℕ)-p = (j : ℕ); omega)
    rw [hj] at he
    exact add_left_cancel he
  have hk : Nat.card Φ.ker ≤ S.card := by
    have hb := Nat.card_le_card_of_injective f hf
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hb
  have hr : Nat.card Φ.range ≤ Nat.card (Fin (d-p) → B) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hc : Nat.card (Fin (d-p) → Z) =
      Nat.card Φ.ker * Nat.card Φ.range := by
    exact (AddSubgroup.card_ker_mul_card_range Φ.toAddMonoidHom).symm
  have hbound : Nat.card (Fin (d-p) → Z) ≤ S.card * Nat.card (Fin (d-p) → B) := by
    rw [hc]
    exact Nat.mul_le_mul hk hr
  have hZcard : Nat.card (Fin (d-p) → Z) = (2 ^ Module.finrank (ZMod 2) Z)^(d-p) := by
    rw [Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K := ZMod 2)]
    simp
  have hBcard : Nat.card (Fin (d-p) → B) = (2 ^ (Es c).card^2)^(d-p) := by
    rw [Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K := ZMod 2)]
    dsimp [B]
    rw [finrank_coordSubspace,Finset.card_product]
    simp [pow_two]
  rw [hZcard,hBcard] at hbound
  exact hbound
/-- Lower bound on code extensions inside `Z`: if `K₀` is a code at `c` with `Q ≤ K₀ ≤ Z` and
`dim Q = p`, then `(2^(dim Z))^(d - p)` is at most the number of codes extending `Q` inside `Z`,
times `rowFibreCard d p`, times `(2^(|Es c|²))^(d - p)`. The proof counts row tuples by the code
they span. -/
theorem card_codeExt_filter_mul_ge {c : Fin t} {Es : Fin t → Finset ι} {R d p : ℕ}
    (hd : 0 < d) (hs : 0 < satMult R d) (hp : p ≤ d)
    {Q Z K₀ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hZ : Z ≤ packetSpace Es) (hQrank : Module.finrank (ZMod 2) Q = p)
    (hK : CodeAt (critOne c) Es R d K₀) (hQK : Q ≤ K₀) (hKZ : K₀ ≤ Z) :
    (2 ^ Module.finrank (ZMod 2) Z) ^ (d-p) ≤
      ((codeExt (critOne c) Es R d Q).filter fun K => K ≤ Z).card *
        rowFibreCard d p * (2 ^ (Es c).card^2)^(d-p) := by
  classical
  obtain ⟨v,hvli,hvQ,-⟩ := exists_fin_extend (W := Q) (m := 0) (n := p)
    (Nat.zero_le _) (le_of_eq hQrank.symm) Fin.elim0 linearIndependent_empty_type (fun j => j.elim0)
  have hvspan : Submodule.span (ZMod 2) (Set.range v) = Q := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j,rfl⟩
      exact hvQ j
    · rw [finrank_span_eq_card hvli,Fintype.card_fin,hQrank]
  have hKrank : Module.finrank (ZMod 2) K₀ = d :=
    CodeAt.finrank_eq (Finset.singleton_nonempty c) hs hd hK
  obtain ⟨T,hTli,hTK,hTv⟩ := exists_fin_extend (W := K₀) (m := p) (n := d)
    hp (le_of_eq hKrank.symm) v hvli (fun j => hQK (hvQ j))
  have hTspan : Submodule.span (ZMod 2) (Set.range T) = K₀ := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j,rfl⟩
      exact hTK j
    · rw [finrank_span_eq_card hTli,Fintype.card_fin,hKrank]
  let pre : ℕ → F2Vec (Fin t × ι × ι) := fun j => if hj : j < p then v ⟨j,hj⟩ else 0
  have hpre (j : Fin p) : pre j = v j := by simp only [pre,dite_eq_left j.2]
  have hpreQ (j : ℕ) (hj : j < p) : pre j ∈ Q := by
    change pre (⟨j,hj⟩ : Fin p) ∈ Q
    rw [hpre]
    exact hvQ _
  have hpreLI : LinearIndependent (ZMod 2) fun j : Fin p => pre j := by
    rw [funext hpre]
    exact hvli
  have hTrows : T ∈ rowTuples d p pre Z := by
    apply (mem_rowTuples _).mpr
    refine ⟨fun j => hKZ (hTK j),?_⟩
    intro j hj
    rw [show pre (j : ℕ) = v ⟨j,hj⟩ from hpre ⟨j,hj⟩]
    exact hTv ⟨j,hj⟩
  have hQT (T' : Fin d → F2Vec (Fin t × ι × ι)) (hT' : T' ∈ rowTuples d p pre Z) :
      Q ≤ Submodule.span (ZMod 2) (Set.range T') := by
    rw [← hvspan,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    have hrow := ((mem_rowTuples _).mp hT').2 ⟨j,by omega⟩ j.2
    rw [show pre ((⟨(j:ℕ),by omega⟩ : Fin d) : ℕ) = v j from hpre j] at hrow
    exact Submodule.subset_span ⟨⟨j,by omega⟩,hrow⟩
  let A := (codeExt (critOne c) Es R d Q).filter fun K => K ≤ Z
  have hcount : ((rowTuples d p pre Z).filter fun T' =>
      CodeAt (critOne c) Es R d (Submodule.span (ZMod 2) (Set.range T'))).card =
        A.card * rowFibreCard d p := by
    have hfc := card_filter_pairSpan_mem 0 d p hp pre (W := Z) hpreLI A
      (fun K hKa => (Finset.mem_filter.mp hKa).2)
      (fun K hKa => CodeAt.finrank_eq (Finset.singleton_nonempty c) hs hd
        (mem_codeExt.mp (Finset.mem_filter.mp hKa).1).1)
      (fun K hKa j hj => (mem_codeExt.mp (Finset.mem_filter.mp hKa).1).2 (hpreQ j hj))
    rw [rowSampleFinset_eq_rowTuples] at hfc
    rw [← hfc]
    congr 1
    apply Finset.filter_congr
    intro T' hT'
    rw [pairSpan_eq_span_range,Finset.mem_filter,mem_codeExt]
    have hspanZ : Submodule.span (ZMod 2) (Set.range T') ≤ Z :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact ((mem_rowTuples _).mp hT').1 j)
    exact ⟨fun h => ⟨⟨h,hQT T' hT'⟩,hspanZ⟩,fun h => h.1.1⟩
  have hb := card_codeAt_rows_mul_ge hd hs hp pre Z hZ T hTrows (by rwa [hTspan])
  rw [hcount] at hb
  exact hb

/-- Lower bound on the single-petal shadow probability: if some code `K₀` at `c` satisfies
`Q ≤ K₀ ≤ Z`, then the pair span of a random row sample in `W` lies in the shadow finset with
probability at least `(1/2)^((codim_W Z + |Es c|²)(D - q'))`. -/
theorem prob_shadow_single_ge {c : Fin t} {Es : Fin t → Finset ι} {ℓ s D b q' : ℕ}
    (hb : b ≤ 1) (hD : D+b ≤ 2*ℓ) (hDb : 0 < D+b) (hq : q' ≤ D)
    (hs : 0 < satMult (2^(2*ℓ)*s) (D+b))
    {Q Q' Z W K₀ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQ'Q : Q' ≤ Q) (hQrank : Module.finrank (ZMod 2) Q = q'+b)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hZ : Z ≤ packetSpace Es) (hZW : Z ≤ W)
    (hK : CodeAt (critOne c) Es (2^(2*ℓ)*s) (D+b) K₀) (hQK : Q ≤ K₀) (hKZ : K₀ ≤ Z)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    (hpreQ' : ∀ j < q', pre j ∈ Q')
    (hpreLI : LinearIndependent (ZMod 2) fun j : Fin q' => pre j) :
    (1/2 : ℝ)^((relCodim W Z + (Es c).card^2)*(D-q')) ≤
      finsetProb (rowSampleFinset D q' pre W)
        (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ shadowFinset c Es ℓ s D b Q Q' Z) := by
  classical
  let A := shadowFinset c Es ℓ s D b Q Q' Z
  have hQZ : Q ≤ Z := hQK.trans hKZ
  have hcard := card_shadowFinset_eq (c := c) hb hD hDb hq hs hQ'Q hQrank hQ'rank hQZ hZ
  have hraw := card_codeExt_filter_mul_ge hDb hs (by omega : q'+b ≤ D+b)
    hZ hQrank hK hQK hKZ
  rw [show D+b-(q'+b) = D-q' from by omega,rowFibreCard_add] at hraw
  have hcount : (2 ^ Module.finrank (ZMod 2) Z)^(D-q') ≤
      A.card * rowFibreCard D q' * (2^(Es c).card^2)^(D-q') := by
    dsimp [A]
    rw [hcard]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hraw
  have hpreW : ∀ j < q', pre j ∈ W := fun j hj => hZW (hQZ (hQ'Q (hpreQ' j hj)))
  have hAW : ∀ H ∈ A, H ≤ W := fun H hH => hZW.trans' (mem_shadowFinset.mp hH).2.1
  have hArank : ∀ H ∈ A, Module.finrank (ZMod 2) H = D :=
    fun H hH => (mem_shadowFinset.mp hH).2.2.1
  have hApre : ∀ H ∈ A, ∀ j < q', pre j ∈ H := by
    intro H hH j hj
    have hinf := (mem_shadowFinset.mp hH).2.2.2.1
    have hm := hpreQ' j hj
    rw [← hinf] at hm
    exact hm.1
  have hprob := finsetProb_pairSpan_mem_eq ℓ D q' hq pre hpreW hpreLI A hAW hArank hApre
  change (1/2 : ℝ)^((relCodim W Z+(Es c).card^2)*(D-q')) ≤
    finsetProb (rowSampleFinset D q' pre W) (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ A)
  rw [hprob]
  push_cast
  apply (le_div_iff₀ (by positivity)).mpr
  have hcR : ((2 : ℝ)^Module.finrank (ZMod 2) Z)^(D-q') ≤
      (A.card : ℝ) * (rowFibreCard D q' : ℝ) * ((2 : ℝ)^(Es c).card^2)^(D-q') := by
    exact_mod_cast hcount
  have hdim : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) Z + relCodim W Z :=
    (Nat.add_sub_of_le (Submodule.finrank_mono hZW)).symm
  have hden : ((2 : ℝ)^Module.finrank (ZMod 2) W)^(D-q') =
      ((2 : ℝ)^Module.finrank (ZMod 2) Z)^(D-q') *
        ((2 : ℝ)^relCodim W Z)^(D-q') := by rw [hdim,pow_add,mul_pow]
  have hcancel : (1/2 : ℝ)^((relCodim W Z+(Es c).card^2)*(D-q')) *
      (((2 : ℝ)^relCodim W Z)^(D-q') * ((2 : ℝ)^(Es c).card^2)^(D-q')) = 1 := by
    rw [← mul_pow,← pow_add,← pow_mul,← mul_pow]
    norm_num
  apply (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < ((2 : ℝ)^(Es c).card^2)^(D-q'))).mp
  calc _ = ((2 : ℝ)^Module.finrank (ZMod 2) Z)^(D-q') *
        ((1/2 : ℝ)^((relCodim W Z+(Es c).card^2)*(D-q')) *
          (((2 : ℝ)^relCodim W Z)^(D-q') * ((2 : ℝ)^(Es c).card^2)^(D-q'))) := by
          rw [hden]
          ring
       _ = ((2 : ℝ)^Module.finrank (ZMod 2) Z)^(D-q') := by rw [hcancel,mul_one]
       _ ≤ _ := hcR

/-- For `1 ≤ k`, `q ≤ k`, `r ≤ 10k²` and `B ≤ exp(2k³)`, the pinning factor `2^(q²) · 2(q+1)`
times the sunflower count `B (B 2^r)^(2q+1)` is at most `exp(1000 k⁴)`. -/
theorem sunflower_budget_bound {k q r B : ℕ} (hk : 1 ≤ k) (hq : q ≤ k)
    (hr : r ≤ 10*k^2) (hB : (B : ℝ) ≤ Real.exp (2*(k : ℝ)^3)) :
    ((2 : ℝ)^(q*q)*(2*((q : ℝ)+1))) *
      ((B*(B*2^r)^(2*q+1) : ℕ) : ℝ) ≤ Real.exp (1000*(k : ℝ)^4) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hqR : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hq
  have hrR : (r : ℝ) ≤ 10*(k : ℝ)^2 := by exact_mod_cast hr
  have hk14 : (k : ℝ) ≤ (k : ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hkR (by decide : 1 ≤ 4)
  have hk24 : (k : ℝ)^2 ≤ (k : ℝ)^4 := pow_le_pow_right₀ hkR (by decide)
  have hk23 : (k : ℝ)^2 ≤ (k : ℝ)^3 := pow_le_pow_right₀ hkR (by decide)
  have hk34 : (k : ℝ)^3 ≤ (k : ℝ)^4 := pow_le_pow_right₀ hkR (by decide)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow2 (a : ℕ) : (2 : ℝ)^a ≤ Real.exp (a : ℝ) := by
    calc _ ≤ Real.exp 1 ^ a := pow_le_pow_left₀ (by norm_num) h2 a
         _ = _ := by rw [← Real.exp_nat_mul,mul_one]
  have hqq : ((q*q : ℕ) : ℝ) ≤ (k : ℝ)^2 := by
    simpa only [Nat.cast_mul,pow_two] using
      mul_le_mul hqR hqR (Nat.cast_nonneg q) (Nat.cast_nonneg k)
  have hden1 : (2 : ℝ)^(q*q) ≤ Real.exp ((k : ℝ)^4) :=
    (hpow2 _).trans (Real.exp_le_exp.mpr (hqq.trans hk24))
  have hden2 : 2*((q : ℝ)+1) ≤ Real.exp (4*(k : ℝ)^4) := by
    calc _ ≤ 4*(k : ℝ) := by linarith
         _ ≤ Real.exp (4*(k : ℝ)) := by linarith [Real.add_one_le_exp (4*(k : ℝ))]
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hden : (2 : ℝ)^(q*q)*(2*((q : ℝ)+1)) ≤ Real.exp (5*(k : ℝ)^4) := by
    calc _ ≤ Real.exp ((k : ℝ)^4)*Real.exp (4*(k : ℝ)^4) :=
          mul_le_mul hden1 hden2 (by positivity) (by positivity)
         _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hbase : (B : ℝ)*(2 : ℝ)^r ≤ Real.exp (12*(k : ℝ)^3) := by
    calc _ ≤ Real.exp (2*(k : ℝ)^3)*Real.exp (r : ℝ) :=
          mul_le_mul hB (hpow2 r) (by positivity) (by positivity)
         _ = Real.exp (2*(k : ℝ)^3+(r : ℝ)) := (Real.exp_add _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hsteps : ((2*q+1 : ℕ) : ℝ) ≤ 3*(k : ℝ) := by
    push_cast
    linarith
  have hpower : ((B : ℝ)*(2 : ℝ)^r)^(2*q+1) ≤ Real.exp (36*(k : ℝ)^4) := by
    calc _ ≤ Real.exp (12*(k : ℝ)^3)^(2*q+1) :=
          pow_le_pow_left₀ (by positivity) hbase _
         _ = Real.exp (((2*q+1 : ℕ) : ℝ)*(12*(k : ℝ)^3)) :=
          (Real.exp_nat_mul _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by
           calc _ ≤ (3*(k : ℝ))*(12*(k : ℝ)^3) :=
                  mul_le_mul_of_nonneg_right hsteps (by positivity)
                _ = _ := by ring)
  have hcount : ((B*(B*2^r)^(2*q+1) : ℕ) : ℝ) ≤ Real.exp (38*(k : ℝ)^4) := by
    push_cast
    calc _ ≤ Real.exp (2*(k : ℝ)^4)*Real.exp (36*(k : ℝ)^4) :=
          mul_le_mul (hB.trans (Real.exp_le_exp.mpr (by linarith))) hpower
            (by positivity) (by positivity)
         _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp (5*(k : ℝ)^4)*Real.exp (38*(k : ℝ)^4) :=
        mul_le_mul hden hcount (by positivity) (by positivity)
       _ = Real.exp (43*(k : ℝ)^4) := by rw [← Real.exp_add]; congr 1; ring
       _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [pow_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) 4])

/-- Under `10 ≤ k` and `10q ≤ k` (with `r ≤ 10k²`, `B ≤ exp(2k³)`), the product bounded in
`sunflower_budget_bound` is at most `exp(10k⁴)`. -/
theorem sunflower_budget_bound_sharp {k q r B : ℕ} (hk : 10 ≤ k) (hq : 10*q ≤ k)
    (hr : r ≤ 10*k^2) (hB : (B : ℝ) ≤ Real.exp (2*(k : ℝ)^3)) :
    ((2 : ℝ)^(q*q)*(2*((q : ℝ)+1))) *
      ((B*(B*2^r)^(2*q+1) : ℕ) : ℝ) ≤ Real.exp (10*(k : ℝ)^4) := by
  have hk10R : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq10R : 10*(q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hq
  have hk' : 1 ≤ k := by omega
  have hq' : q ≤ k := by omega
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
  have hqR : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hq'
  have hrR : (r : ℝ) ≤ 10*(k : ℝ)^2 := by exact_mod_cast hr
  have hk14 : (k : ℝ) ≤ (k : ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hkR (by decide : 1 ≤ 4)
  have hk24 : (k : ℝ)^2 ≤ (k : ℝ)^4 := pow_le_pow_right₀ hkR (by decide)
  have hk23 : (k : ℝ)^2 ≤ (k : ℝ)^3 := pow_le_pow_right₀ hkR (by decide)
  have hk34 : (k : ℝ)^3 ≤ (k : ℝ)^4 := pow_le_pow_right₀ hkR (by decide)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow2 (a : ℕ) : (2 : ℝ)^a ≤ Real.exp (a : ℝ) := by
    calc _ ≤ Real.exp 1 ^ a := pow_le_pow_left₀ (by norm_num) h2 a
         _ = _ := by rw [← Real.exp_nat_mul,mul_one]
  have hqq : ((q*q : ℕ) : ℝ) ≤ (k : ℝ)^2 := by
    simpa only [Nat.cast_mul,pow_two] using
      mul_le_mul hqR hqR (Nat.cast_nonneg q) (Nat.cast_nonneg k)
  have hden1 : (2 : ℝ)^(q*q) ≤ Real.exp ((k : ℝ)^4) :=
    (hpow2 _).trans (Real.exp_le_exp.mpr (hqq.trans hk24))
  have hden2 : 2*((q : ℝ)+1) ≤ Real.exp (4*(k : ℝ)^4) := by
    calc _ ≤ 4*(k : ℝ) := by linarith
         _ ≤ Real.exp (4*(k : ℝ)) := by linarith [Real.add_one_le_exp (4*(k : ℝ))]
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hden : (2 : ℝ)^(q*q)*(2*((q : ℝ)+1)) ≤ Real.exp (5*(k : ℝ)^4) := by
    calc _ ≤ Real.exp ((k : ℝ)^4)*Real.exp (4*(k : ℝ)^4) :=
          mul_le_mul hden1 hden2 (by positivity) (by positivity)
         _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hbase : (B : ℝ)*(2 : ℝ)^r ≤ Real.exp (3*(k : ℝ)^3) := by
    calc _ ≤ Real.exp (2*(k : ℝ)^3)*Real.exp (r : ℝ) :=
          mul_le_mul hB (hpow2 r) (by positivity) (by positivity)
         _ = Real.exp (2*(k : ℝ)^3+(r : ℝ)) := (Real.exp_add _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by
           nlinarith only [hrR, mul_nonneg (sub_nonneg.mpr hk10R) (sq_nonneg (k : ℝ))])
  have hsteps : ((2*q+1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    push_cast
    linarith
  have hpower : ((B : ℝ)*(2 : ℝ)^r)^(2*q+1) ≤ Real.exp (3*(k : ℝ)^4) := by
    calc _ ≤ Real.exp (3*(k : ℝ)^3)^(2*q+1) :=
          pow_le_pow_left₀ (by positivity) hbase _
         _ = Real.exp (((2*q+1 : ℕ) : ℝ)*(3*(k : ℝ)^3)) :=
          (Real.exp_nat_mul _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by
           calc _ ≤ (k : ℝ)*(3*(k : ℝ)^3) :=
                  mul_le_mul_of_nonneg_right hsteps (by positivity)
                _ = _ := by ring)
  have hcount : ((B*(B*2^r)^(2*q+1) : ℕ) : ℝ) ≤ Real.exp (5*(k : ℝ)^4) := by
    push_cast
    calc _ ≤ Real.exp (2*(k : ℝ)^4)*Real.exp (3*(k : ℝ)^4) :=
          mul_le_mul (hB.trans (Real.exp_le_exp.mpr (by linarith))) hpower
            (by positivity) (by positivity)
         _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp (5*(k : ℝ)^4)*Real.exp (5*(k : ℝ)^4) :=
        mul_le_mul hden hcount (by positivity) (by positivity)
       _ = Real.exp (10*(k : ℝ)^4) := by rw [← Real.exp_add]; congr 1; ring
       _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [pow_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) 4])

/-- For `10 ≤ k`, `ell ≤ k` and `exp(40k⁴) ≤ t`:
`(3k+1) ⌈exp(10k⁴)⌉ 2^(18 k² ell) / t ≤ exp(-8 ell²)/4`. -/
theorem critical_pool_density_budget {k ell t : ℕ} (hk : 10 ≤ k) (hell : ell ≤ k)
    (ht : Real.exp (40*(k : ℝ)^4) ≤ (t : ℝ)) :
    ((3*k+1 : ℕ) : ℝ) * (⌈Real.exp (10*(k : ℝ)^4)⌉₊ : ℝ) *
        (2 : ℝ)^(18*k^2*ell) / (t : ℝ) ≤ Real.exp (-8*(ell : ℝ)^2)/4 := by
  have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hellR : (ell : ℝ) ≤ (k : ℝ) := by exact_mod_cast hell
  have hk14 : (k : ℝ) ≤ (k : ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hk1 (by decide : 1 ≤ 4)
  have hk34 : (k : ℝ)^3 ≤ (k : ℝ)^4 := pow_le_pow_right₀ hk1 (by decide)
  have hk4 : (1 : ℝ) ≤ (k : ℝ)^4 := one_le_pow₀ hk1
  have htwo : (2 : ℝ) ≤ Real.exp ((k : ℝ)^4) :=
    (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]).trans
      (Real.exp_le_exp.mpr hk4)
  have hM : (⌈Real.exp (10*(k : ℝ)^4)⌉₊ : ℝ) ≤ Real.exp (11*(k : ℝ)^4) := by
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp (10*(k : ℝ)^4))).le
    have he : (1 : ℝ) ≤ Real.exp (10*(k : ℝ)^4) := Real.one_le_exp (by positivity)
    calc _ ≤ Real.exp (10*(k : ℝ)^4)+1 := hc
         _ ≤ Real.exp (10*(k : ℝ)^4)*Real.exp ((k : ℝ)^4) := by nlinarith only [htwo,he]
         _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsize : ((3*k+1 : ℕ) : ℝ) ≤ Real.exp (4*(k : ℝ)^4) := by
    push_cast
    calc 3*(k : ℝ)+1 ≤ 4*(k : ℝ) := by linarith
         _ ≤ Real.exp (4*(k : ℝ)) := by linarith [Real.add_one_le_exp (4*(k : ℝ))]
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hk14])
  have hK : (2 : ℝ)^(18*k^2*ell) ≤ Real.exp (18*(k : ℝ)^4) := by
    calc _ ≤ Real.exp 1 ^ (18*k^2*ell) :=
           pow_le_pow_left₀ (by norm_num)
             (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1) _
         _ = Real.exp (18*(k : ℝ)^2*(ell : ℝ)) := by
           rw [← Real.exp_nat_mul]; push_cast; ring_nf
         _ ≤ Real.exp (18*(k : ℝ)^3) := Real.exp_le_exp.mpr (by
           nlinarith only [mul_le_mul_of_nonneg_left hellR (by positivity : 0 ≤ 18*(k : ℝ)^2)])
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hk34])
  have hnum : ((3*k+1 : ℕ) : ℝ) * (⌈Real.exp (10*(k : ℝ)^4)⌉₊ : ℝ) *
      (2 : ℝ)^(18*k^2*ell) ≤ Real.exp (33*(k : ℝ)^4) := by
    calc _ ≤ (Real.exp (4*(k : ℝ)^4)*Real.exp (11*(k : ℝ)^4))*
        Real.exp (18*(k : ℝ)^4) :=
          mul_le_mul (mul_le_mul hsize hM (by positivity) (by positivity)) hK
            (by positivity) (by positivity)
         _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hk2 : (100 : ℝ) ≤ (k : ℝ)^2 := by nlinarith only [hk10]
  have hstrong : 100*(k : ℝ)^2 ≤ (k : ℝ)^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (k : ℝ))]
  have hell2 : (ell : ℝ)^2 ≤ (k : ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hellR 2
  have hfour : (4 : ℝ) ≤ Real.exp (2*(k : ℝ)^4) := by
    calc (4 : ℝ) = 2*2 := by norm_num
         _ ≤ Real.exp ((k : ℝ)^4)*Real.exp ((k : ℝ)^4) :=
           mul_le_mul htwo htwo (by norm_num) (by positivity)
         _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp (33*(k : ℝ)^4)/Real.exp (40*(k : ℝ)^4) :=
         div_le_div₀ (by positivity) hnum (Real.exp_pos _) ht
       _ = Real.exp (-7*(k : ℝ)^4) := by rw [← Real.exp_sub]; congr 1; ring
       _ ≤ _ := by
         apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
         calc Real.exp (-7*(k : ℝ)^4)*4 ≤
             Real.exp (-7*(k : ℝ)^4)*Real.exp (2*(k : ℝ)^4) :=
               mul_le_mul_of_nonneg_left hfour (by positivity)
              _ = Real.exp (-5*(k : ℝ)^4) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hstrong,hell2,sq_nonneg (k : ℝ)])

end
end Hardness.FourToOne.Inner
