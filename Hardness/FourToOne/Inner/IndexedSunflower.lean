import Hardness.FourToOne.Prelim.ListDecoding

/-!
# Indexed sunflowers of zoom-outs

Sunflower extraction (in the sense of Definition 3.7 of TR26-179, Fei, Minzer and Wang, *On the
Hardness of 4-to-1 Games with Perfect Completeness*) for subspaces of codimension `r` whose
pairwise joins have codimension at most `h`: from `(M·2^r)^{h+1}` distinct such subspaces, or
from an indexed family of size `M·(M·2^r)^{h+1}`, one extracts `M` members forming a sunflower.

* `sunflower_bounded_intersection`: the sunflower lemma for `r`-dimensional subspaces with
  pairwise intersections of dimension at most `h`, from `(m·2^r)^{h+1}` members.
* `exists_sunflower_bounded`: its dual form, for codimension-`r` subspaces with pairwise joins of
  codimension at most `h`, via annihilators.
* `exists_indexed_sunflower`: the version for an indexed family `U : α → Submodule`, as needed in
  Lemma 6.60, where the windows come attached to packet indices and may repeat. If some window
  occurs `M` times, those indices form a sunflower with `s = 0`; otherwise fibre counting reduces
  to the distinct-subspace case without losing the indices.
* `exists_indexed_sunflower_in`: the same inside a given ambient subspace `A` (Alice's packet
  space), with all codimensions measured relative to `A`.
-/
namespace Hardness.FourToOne.Inner
open scoped BigOperators Classical
open Grassmann
open Boolean UniqueGames.DKKMS
noncomputable section
universe u

/-- **Sunflower lemma with bounded intersections.** A family `Y` of at least `(m·2^r)^{h+1}`
`r`-dimensional subspaces (`r ≥ 1`, `m ≥ 2`) whose distinct members meet in dimension at most `h`
contains `m` members forming a sunflower (`IsSunflower`). The proof is by induction on `h`: a
maximal pairwise-trivial subfamily is either already large enough, or every member meets one of
its few nonzero points, and passing to a quotient by such a point lowers both `r` and `h`. -/
theorem sunflower_bounded_intersection : ∀ (h : ℕ),
    ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [Fintype V] [Module.Finite F2 V]
      (r : ℕ), 1 ≤ r → ∀ (m : ℕ), 2 ≤ m → ∀ (Y : Finset (GrVertex r V)),
      (∀ A ∈ Y, ∀ B ∈ Y, A ≠ B →
        Module.finrank F2 ((A : Submodule F2 V) ⊓ (B : Submodule F2 V) : Submodule F2 V) ≤ h) →
      (m * 2 ^ r) ^ (h+1) ≤ Y.card →
      ∃ T ⊆ Y, T.card = m ∧ ∃ C : Submodule F2 V, IsSunflower T C := by
  intro h
  induction h with
  | zero =>
    intro V _ _ _ _ r _ m _ Y hpair hN
    classical
    have hmY : m ≤ Y.card := by
      calc m ≤ m*2^r := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
           _ ≤ Y.card := by simpa using hN
    obtain ⟨T,hTY,hTcard⟩ := Finset.exists_subset_card_eq hmY
    refine ⟨T,hTY,hTcard,⊥,?_⟩
    intro A hA B hB hne
    exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero
      (hpair A (hTY hA) B (hTY hB) hne))
  | succ h ih =>
    intro V _ _ _ _ r hr m hm Y hpair hN
    classical
    have hmpos : 0 < m := by omega
    cases r with
    | zero => omega
    | succ r =>
      by_cases hr0 : r = 0
      · subst r
        apply exists_sunflower_one m Y
        calc m ≤ m*2^1 := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
             _ ≤ (m*2^1)^(h+1+1) := Nat.le_self_pow (by omega) _
             _ ≤ Y.card := hN
      obtain ⟨Z,hZY,hZtriv,hZmax⟩ := exists_max_pairwiseTrivial Y
      by_cases hZcard : m ≤ Z.card
      · obtain ⟨T,hTZ,hTcard⟩ := Finset.exists_subset_card_eq hZcard
        exact ⟨T,hTZ.trans hZY,hTcard,⊥,
          (IsSunflower.of_pairwiseTrivial hZtriv).mono hTZ⟩
      push Not at hZcard
      have hScard : (coveredPoints Z).card ≤ m * 2^(r+1) :=
        (card_coveredPoints_le Z).trans (Nat.mul_le_mul_right _ (by omega))
      have hwit : ∀ A ∈ Y, ∃ y ∈ coveredPoints Z, y ∈ (A : Submodule F2 V) := by
        intro A hA
        obtain ⟨B,hBZ,hne⟩ :=
          exists_inf_ne_bot_of_max (by omega) hZY hZtriv hZmax hA
        obtain ⟨y,hy,hy0⟩ := (Submodule.ne_bot_iff _).1 hne
        rw [Submodule.mem_inf] at hy
        exact ⟨y,mem_coveredPoints.2 ⟨hy0,B,hBZ,hy.2⟩,hy.1⟩
      set w : GrVertex (r+1) V → V := fun A =>
        if h : ∃ y ∈ coveredPoints Z, y ∈ (A : Submodule F2 V) then h.choose else 0 with hw
      have hwS : ∀ A ∈ Y, w A ∈ coveredPoints Z := by
        intro A hA
        have h := hwit A hA
        rw [hw]
        simp only [dite_eq_left h]
        exact h.choose_spec.1
      have hwA : ∀ A ∈ Y, w A ∈ (A : Submodule F2 V) := by
        intro A hA
        have h := hwit A hA
        rw [hw]
        simp only [dite_eq_left h]
        exact h.choose_spec.2
      have hYne : Y.Nonempty := by
        rw [← Finset.card_pos]
        have hpos : 0 < (m*2^(r+1))^(h+1+1) := by positivity
        omega
      have hSne : (coveredPoints Z).Nonempty := ⟨w hYne.choose,hwS _ hYne.choose_spec⟩
      have hpig : (coveredPoints Z).card * (m*2^r)^(h+1) ≤ Y.card := by
        calc _ ≤ (m*2^(r+1))*(m*2^(r+1))^(h+1) :=
              Nat.mul_le_mul hScard
                (Nat.pow_le_pow_left (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) (by omega))) _)
             _ = (m*2^(r+1))^(h+1+1) := by rw [pow_succ]; ring
             _ ≤ Y.card := hN
      obtain ⟨x,hxS,hxcard⟩ :=
        Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hwS hSne hpig
      have hx0 : x ≠ 0 := (mem_coveredPoints.1 hxS).1
      have : Fintype (V ⧸ (F2 ∙ x)) := Fintype.ofFinite _
      set Yq : Finset (GrVertex r (V ⧸ (F2 ∙ x))) :=
        Finset.univ.filter fun K => liftVertex hx0 K ∈ Y with hYqdef
      have hFsub : Y.filter (fun A => w A = x) ⊆ Yq.image (liftVertex hx0) := by
        intro A hA
        rw [Finset.mem_filter] at hA
        have hxA : x ∈ (A : Submodule F2 V) := hA.2 ▸ hwA A hA.1
        obtain ⟨K,hK⟩ := exists_liftVertex hx0 hxA
        refine Finset.mem_image.2 ⟨K,?_,hK⟩
        rw [hYqdef,Finset.mem_filter]
        exact ⟨Finset.mem_univ _,hK ▸ hA.1⟩
      have hYqcard : (m*2^r)^(h+1) ≤ Yq.card :=
        calc _ ≤ (Y.filter fun A => w A = x).card := hxcard
             _ ≤ (Yq.image (liftVertex hx0)).card := Finset.card_le_card hFsub
             _ ≤ Yq.card := Finset.card_image_le
      have hpairq : ∀ K ∈ Yq, ∀ K' ∈ Yq, K ≠ K' →
          Module.finrank F2 ((K : Submodule F2 (V ⧸ (F2 ∙ x))) ⊓ (K' : Submodule F2 (V ⧸ (F2 ∙ x))) : Submodule F2 (V ⧸ (F2 ∙ x))) ≤ h := by
        intro K hK K' hK' hne
        have hKmem : liftVertex hx0 K ∈ Y := (Finset.mem_filter.mp hK).2
        have hK'mem : liftVertex hx0 K' ∈ Y := (Finset.mem_filter.mp hK').2
        have hb := hpair _ hKmem _ hK'mem
          (fun heq => hne (liftVertex_injective hx0 heq))
        rw [inf_liftVertex,Grassmann.Counting.finrank_comap_mkQ,
          finrank_span_singleton hx0] at hb
        omega
      obtain ⟨T',hT'Yq,hT'card,C',hT'sun⟩ :=
        ih (V ⧸ (F2 ∙ x)) r (by omega) m hm Yq hpairq hYqcard
      refine ⟨T'.image (liftVertex hx0),?_,?_,Submodule.comap (F2 ∙ x).mkQ C',
        isSunflower_image_liftVertex hx0 hT'sun⟩
      · intro A hA
        obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hA
        exact (Finset.mem_filter.mp (hT'Yq hK)).2
      · rw [Finset.card_image_of_injective _ (liftVertex_injective hx0),hT'card]

/-- **Sunflower lemma, codimension form.** A family `A` of at least `(M·2^r)^{h+1}`
codimension-`r` subspaces (`r ≥ 1`, `M ≥ 2`) whose distinct members have joins of codimension
at most `h` contains `M` members forming a sunflower (Definition 3.7) with some centre `W` of
codimension `r - s` and relative codimension `0 < s ≤ r`. This is `sunflower_bounded_intersection`
applied to the annihilators. -/
theorem exists_sunflower_bounded {X : Type u} [AddCommGroup X] [Module F2 X]
    [Finite X] [Module.Finite F2 X] {r M h : ℕ} (hr : 1 ≤ r) (hM : 2 ≤ M)
    (A : Finset (Submodule F2 X)) (hcodim : ∀ L ∈ A, submoduleCodim L = r)
    (hpair : ∀ L ∈ A, ∀ L' ∈ A, L ≠ L' → submoduleCodim (L ⊔ L') ≤ h)
    (hN : (M*2^r)^(h+1) ≤ A.card) :
    ∃ B ⊆ A, B.card = M ∧ ∃ (W : Submodule F2 X) (s : ℕ),
      0 < s ∧ s ≤ r ∧ submoduleCodim W = r-s ∧ FourToOne.Sunflower.IsSunflower W B s := by
  classical
  have : Fintype X := Fintype.ofFinite _
  have : Fintype (Module.Dual F2 X) := Fintype.ofFinite _
  have hrank : ∀ L ∈ A, Module.finrank F2 X = Module.finrank F2 L + r := by
    intro L hL
    have hb := Submodule.finrank_le L
    have hc := hcodim L hL
    unfold submoduleCodim at hc
    omega
  have hdual : ∀ K ∈ dualFamily r A, ∀ K' ∈ dualFamily r A, K ≠ K' →
      Module.finrank F2 ((K : Submodule F2 (Module.Dual F2 X)) ⊓
        (K' : Submodule F2 (Module.Dual F2 X)) : Submodule F2 (Module.Dual F2 X)) ≤ h := by
    intro K hK K' hK' hne
    obtain ⟨L,hL,hLK⟩ := mem_dualFamily.mp hK
    obtain ⟨L',hL',hL'K'⟩ := mem_dualFamily.mp hK'
    have hLL' : L ≠ L' := by
      intro heq
      apply hne
      apply GrVertex.ext
      rw [← hLK,← hL'K',heq]
    have hb := hpair L hL L' hL' hLL'
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (L ⊔ L')
    rw [Submodule.dualAnnihilator_sup_eq,hLK,hL'K'] at hd
    unfold submoduleCodim at hb
    omega
  have hcard : (M*2^r)^(h+1) ≤ (dualFamily r A).card := by
    rw [card_dualFamily A hrank]
    exact hN
  obtain ⟨T,hTA,hTcard,C,hTC⟩ :=
    sunflower_bounded_intersection h (Module.Dual F2 X) r hr M hM (dualFamily r A) hdual hcard
  obtain ⟨B,hBA,hBcard,W,s,hsr,hspos,hWrank,hBinc,hBpair⟩ :=
    sunflower_codim_of_dualSunflower hM A T hTA hTcard C hTC
  refine ⟨B,hBA,hBcard,W,s,hspos,hsr,?_,hBinc,?_,?_⟩
  · unfold submoduleCodim
    omega
  · intro L hL
    have := hrank L (hBA hL)
    unfold relCodim
    omega
  · intro L hL L' hL' hne
    have := hBpair L hL L' hL' hne
    unfold relCodim
    omega

variable {X : Type*} [AddCommGroup X] [Module Boolean.F2 X]
  [Finite X] [Module.Finite Boolean.F2 X]
variable {α : Type*} [DecidableEq α]

/-- **Indexed sunflower extraction.** Let `U i` (`i ∈ I`) have codimension `r`, with pairwise
joins of codimension at most `h` for distinct indices, and `|I| ≥ M·(M·2^r)^{h+1}`. Then some `M`
indices `T ⊆ I` and a `W` of codimension `r - s` (`s ≤ r`) satisfy: each `U i` (`i ∈ T`) lies in
`W` with relative codimension `s`, and distinct indices of `T` have `codim_W(U i ∩ U j) = 2s`.
Repeated windows are allowed; they give the case `s = 0`. -/
theorem exists_indexed_sunflower (I : Finset α) (U : α → Submodule Boolean.F2 X)
    (M r h : ℕ) (hM : 2 ≤ M)
    (hcodim : ∀ i ∈ I, submoduleCodim (U i) = r)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → submoduleCodim (U i ⊔ U j) ≤ h)
    (hN : M*(M*2^r)^(h+1) ≤ I.card) :
    ∃ T ⊆ I, T.card = M ∧ ∃ (W : Submodule Boolean.F2 X) (s : ℕ),
      s ≤ r ∧ submoduleCodim W = r-s ∧
      (∀ i ∈ T, U i ≤ W ∧ relCodim W (U i) = s) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → relCodim W (U i ⊓ U j) = 2*s) := by
  classical
  have hMpos : 0 < M := by omega
  have hKpos : 0 < (M*2^r)^(h+1) := pow_pos (Nat.mul_pos hMpos (Nat.two_pow_pos _)) _
  have hMI : M ≤ I.card := (Nat.le_mul_of_pos_right M hKpos).trans hN
  by_cases hr0 : r = 0
  · subst r
    have hall (i : α) (hi : i ∈ I) : U i = ⊤ := by
      have hci := hcodim i hi
      have hle := Submodule.finrank_le (U i)
      unfold submoduleCodim at hci
      exact Submodule.eq_top_of_finrank_eq (by omega)
    obtain ⟨T,hTI,hTcard⟩ := Finset.exists_subset_card_eq hMI
    refine ⟨T,hTI,hTcard,⊤,0,le_rfl,?_,?_,?_⟩
    · simp [submoduleCodim]
    · intro i hi
      rw [hall i (hTI hi)]
      exact ⟨le_rfl,by simp [relCodim]⟩
    · intro i hi j hj _
      rw [hall i (hTI hi),hall j (hTI hj),inf_idem]
      simp [relCodim]
  by_cases hheavy : ∃ W ∈ I.image U, M ≤ (I.filter fun i => U i = W).card
  · obtain ⟨W,hWI,hWbig⟩ := hheavy
    obtain ⟨T,hTsub,hTcard⟩ := Finset.exists_subset_card_eq hWbig
    have hTI : T ⊆ I := fun i hi => (Finset.mem_filter.mp (hTsub hi)).1
    have hEq (i : α) (hi : i ∈ T) : U i = W := (Finset.mem_filter.mp (hTsub hi)).2
    have hWr : submoduleCodim W = r := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hWI
      exact hcodim i hi
    refine ⟨T,hTI,hTcard,W,0,Nat.zero_le _,by simpa using hWr,?_,?_⟩
    · intro i hi
      rw [hEq i hi]
      exact ⟨le_rfl,by simp [relCodim]⟩
    · intro i hi j hj _
      rw [hEq i hi,hEq j hj,inf_idem]
      simp [relCodim]
  let A := I.image U
  have hfib (L : Submodule Boolean.F2 X) (hL : L ∈ A) :
      (I.filter fun i => U i = L).card ≤ M := by
    have hn : ¬ M ≤ (I.filter fun i => U i = L).card :=
      fun h => hheavy ⟨L,hL,h⟩
    omega
  have hcount : I.card ≤ M*A.card := by
    calc
      _ = ∑ L ∈ A, (I.filter fun i => U i = L).card :=
        Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_image_of_mem U hi)
      _ ≤ ∑ _L ∈ A, M := Finset.sum_le_sum hfib
      _ = _ := by simp [Nat.mul_comm]
  have hlarge : (M*2^r)^(h+1) ≤ A.card :=
    Nat.le_of_mul_le_mul_left (hN.trans hcount) hMpos
  have hcodimA : ∀ L ∈ A, submoduleCodim L = r := by
    intro L hL
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hL
    exact hcodim i hi
  have hpairA : ∀ L ∈ A, ∀ L' ∈ A, L ≠ L' → submoduleCodim (L ⊔ L') ≤ h := by
    intro L hL L' hL' hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hL'
    exact hpair i hi j hj (fun heq => hne (congrArg U heq))
  obtain ⟨B,hBA,hBcard,W,s,-,hsr,hWcodim,hSF⟩ :=
    exists_sunflower_bounded (by omega : 1 ≤ r) hM A hcodimA hpairA hlarge
  have hex (L : ↥B) : ∃ i ∈ I, U i = L.1 := Finset.mem_image.mp (hBA L.2)
  choose rep hrepI hrepEq using hex
  have hrepinj : Function.Injective rep := by
    intro L L' heq
    apply Subtype.ext
    rw [← hrepEq L,← hrepEq L',heq]
  let T := Finset.univ.image rep
  have hTI : T ⊆ I := by
    intro i hi
    obtain ⟨L,-,rfl⟩ := Finset.mem_image.mp hi
    exact hrepI L
  have hTcard : T.card = M := by
    change (Finset.univ.image rep).card = M
    rw [Finset.card_image_of_injective _ hrepinj,Finset.card_univ,Fintype.card_coe,hBcard]
  have hmem (i : α) (hi : i ∈ T) : U i ∈ B := by
    obtain ⟨L,-,rfl⟩ := Finset.mem_image.mp hi
    rw [hrepEq L]
    exact L.2
  have hUinj (i : α) (hi : i ∈ T) (j : α) (hj : j ∈ T) (heq : U i = U j) : i = j := by
    obtain ⟨L,-,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨L',-,rfl⟩ := Finset.mem_image.mp hj
    rw [hrepEq L,hrepEq L'] at heq
    exact congrArg rep (Subtype.ext heq)
  refine ⟨T,hTI,hTcard,W,s,hsr,hWcodim,?_,?_⟩
  · intro i hi
    exact ⟨hSF.petal_le _ (hmem i hi),hSF.petal_codim _ (hmem i hi)⟩
  · intro i hi j hj hij
    exact hSF.pair_codim _ (hmem i hi) _ (hmem j hj)
      (fun heq => hij (hUinj i hi j hj heq))
/-- `exists_indexed_sunflower` inside an ambient subspace `A`: if every `U i` lies in `A` with
relative codimension `r` and pairwise joins of relative codimension at most `h`, the centre `W` can
be taken inside `A` with `codim_A W = r - s`. -/
theorem exists_indexed_sunflower_in (A : Submodule Boolean.F2 X)
    (I : Finset α) (U : α → Submodule Boolean.F2 X)
    (M r h : ℕ) (hM : 2 ≤ M)
    (hU : ∀ i ∈ I, U i ≤ A)
    (hcodim : ∀ i ∈ I, relCodim A (U i) = r)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → relCodim A (U i ⊔ U j) ≤ h)
    (hN : M*(M*2^r)^(h+1) ≤ I.card) :
    ∃ T ⊆ I, T.card = M ∧ ∃ (W : Submodule Boolean.F2 X) (s : ℕ),
      W ≤ A ∧ s ≤ r ∧ relCodim A W = r-s ∧
      (∀ i ∈ T, U i ≤ W ∧ relCodim W (U i) = s) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → relCodim W (U i ⊓ U j) = 2*s) := by
  have hdim (i : α) (hi : i ∈ I) :
      Module.finrank Boolean.F2 ((U i).comap A.subtype) =
        Module.finrank Boolean.F2 (U i) :=
    (Submodule.comapSubtypeEquivOfLe (hU i hi)).finrank_eq
  have hc (i : α) (hi : i ∈ I) : submoduleCodim ((U i).comap A.subtype) = r := by
    change Module.finrank Boolean.F2 A -
      Module.finrank Boolean.F2 ((U i).comap A.subtype) = r
    rw [hdim i hi]
    exact hcodim i hi
  have hp : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      submoduleCodim ((U i).comap A.subtype ⊔ (U j).comap A.subtype) ≤ h := by
    intro i hi j hj hij
    rw [← Submodule.comap_sup_of_injective (fun x y heq => Subtype.ext heq)
      (by simpa using hU i hi) (by simpa using hU j hj)]
    change Module.finrank F2 A -
      Module.finrank F2 ((U i ⊔ U j).comap A.subtype) ≤ h
    rw [(Submodule.comapSubtypeEquivOfLe (sup_le (hU i hi) (hU j hj))).finrank_eq]
    exact hpair i hi j hj hij
  obtain ⟨T,hTI,hTcard,W₀,s,hsr,hWcodim,hinc,hpair⟩ :=
    exists_indexed_sunflower I (fun i => (U i).comap A.subtype) M r h hM hc hp hN
  let W := W₀.map A.subtype
  have hWdim : Module.finrank Boolean.F2 W = Module.finrank Boolean.F2 W₀ := by
    exact Submodule.finrank_map_subtype_eq _ _
  have hWle : W ≤ A := by
    intro x hx
    obtain ⟨y,-,rfl⟩ := Submodule.mem_map.mp hx
    exact y.2
  refine ⟨T,hTI,hTcard,W,s,hWle,hsr,?_,?_,?_⟩
  · change Module.finrank Boolean.F2 A - Module.finrank Boolean.F2 W = r-s
    rw [hWdim]
    exact hWcodim
  · intro i hi
    have hmap : ((U i).comap A.subtype).map A.subtype = U i := by
      rw [Submodule.map_comap_subtype,inf_eq_right.mpr (hU i (hTI hi))]
    refine ⟨?_,?_⟩
    · rw [← hmap]
      exact Submodule.map_mono (hinc i hi).1
    · change Module.finrank Boolean.F2 W - Module.finrank Boolean.F2 (U i) = s
      rw [hWdim,← hdim i (hTI hi)]
      exact (hinc i hi).2
  · intro i hi j hj hij
    have hdinf : Module.finrank Boolean.F2
        ((U i).comap A.subtype ⊓ (U j).comap A.subtype : Submodule Boolean.F2 A) =
        Module.finrank Boolean.F2 (U i ⊓ U j : Submodule Boolean.F2 X) := by
      rw [← Submodule.comap_inf]
      exact (Submodule.comapSubtypeEquivOfLe (inf_le_left.trans (hU i (hTI hi)))).finrank_eq
    change Module.finrank Boolean.F2 W -
      Module.finrank Boolean.F2 (U i ⊓ U j : Submodule Boolean.F2 X) = 2*s
    rw [hWdim,← hdinf]
    exact hpair i hi j hj hij

end
end Hardness.FourToOne.Inner
