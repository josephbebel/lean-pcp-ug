import Hardness.FourToOne.Inner.FramePairs
import UniqueGames.DKKMS.AgreementTest.ZoomComplement
import UniqueGames.DKKMS.AgreementTest.WindowGrassmann
import UniqueGames.KMS.Grassmann.Agreement

/-!
# Removing a pinned subspace: pair laws and partial tables in a complement

This file proves the change-of-variables and calibration steps that let
`exists_consistent_decoding` (in `Hardness.FourToOne.Inner.Soundness`) apply the
agreement-test decoder of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and
Grassmann Graphs* (Appendix B), to a residual pair test in which every subspace
contains a fixed pinned subspace `Q`, as in Corollary E.3 of TR26-179 ("On the Hardness of 4-to-1
Games with Perfect Completeness").

## Main results

* `exists_exactPair_restriction_class`: some functional `λ` on `Q` carries at least a
  `2^{-dim Q}` share of the passing mass of the pair test, among passing pairs whose first entry
  restricts to `λ` on `Q`.
* `complement_midFinset_image`, `complement_exactPairFinset_image`: for a complement `U` of `Q`,
  the map `N ↦ Q ⊔ liftSub U N` is a bijection from the `(ℓ - q)`-dimensional subspaces of
  `traceSub U W` onto the `ℓ`-dimensional subspaces between `Q` and `W` (`q = dim Q`), and on
  ordered pairs it shifts the intersection dimension by `q`. Consequently
  `finsetProb_complement_exactPair`: the uniform law of pinned pairs with intersection dimension
  `h` equals the uniform law of unpinned pairs in the complement with intersection dimension
  `h - q`, for every joint event.
* `partialComplementTable`: the partial table on subspaces of `U` obtained from a table `F` by
  keeping the entries whose restriction to `Q` is `λ`, subtracting a global functional `λ̂`, and
  pulling back to `U`. Passing pairs in the class `λ` stay passing
  (`partialComplementTable_pair_of_class`), and the new table agrees with `(g - λ̂)|_U` exactly
  where `F` agrees with `g` (`partialComplementTable_agrees_iff`).
* `exists_partial_completion`: the undefined entries of a partial table can be filled so that
  every defined entry is kept and the agreement with each global functional rises by at most
  `θ`, by the randomization of KMS Appendix B.2 (`UniqueGames.KMS.exists_offBstar_table`).
  `avg_partial_window_eq_finsetProb` identifies the average over a window `W` with the uniform
  probability over the `ℓ`-dimensional subspaces of `W`.
* `nil_completion_calibration`, `complement_decoder_calibration`,
  `complement_decoder_calibration_strong`: the numerical inequalities, under
  `1600 q⁷ ≤ ℓ`, that these steps and `UniqueGames.KMS.exists_global_agreement_of_excess` need.
-/

namespace Hardness.FourToOne.Inner
open Boolean Grassmann UniqueGames UniqueGames.DKKMS
open scoped BigOperators Classical
noncomputable section

/-- Some functional `λ` on `Q` satisfies: the probability, over the pinned pairs of
`exactPairFinset ell h Q W`, that the pair passes the agreement test and the first entry restricts
to `λ` on `Q`, is at least `2^{-dim Q}` times the passing probability. -/
theorem exists_exactPair_restriction_class {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ell h : ℕ) (Q W : Submodule F2 (F2Vec (Fin t × ι × ι))) (F : PacketTable t ι) :
    ∃ lam : Q →ₗ[F2] F2,
      (1/2 : ℝ)^(Module.finrank F2 Q) *
          finsetProb (exactPairFinset ell h Q W) (fun p => TableAgreeOnMeet F p.1 p.2) ≤
        finsetProb (exactPairFinset ell h Q W) (fun p => TableAgreeOnMeet F p.1 p.2 ∧
          ∃ hQ : Q ≤ p.1, (F p.1).map (restrictFunctional hQ) = some lam) := by
  classical
  let : Fintype (Q →ₗ[F2] F2) := Fintype.ofFinite _
  let I : Finset (Q →ₗ[F2] F2) := Finset.univ
  let S := exactPairFinset ell h Q W
  let E (lam : Q →ₗ[F2] F2) (p : Submodule F2 (F2Vec (Fin t × ι × ι)) ×
      Submodule F2 (F2Vec (Fin t × ι × ι))) :=
    TableAgreeOnMeet F p.1 p.2 ∧ ∃ hQ : Q ≤ p.1, (F p.1).map (restrictFunctional hQ) = some lam
  obtain ⟨lam, hlam, hmax⟩ := Finset.exists_max_image I (fun lam => finsetProb S (E lam))
    (show I.Nonempty from ⟨0, Finset.mem_univ _⟩)
  refine ⟨lam, ?_⟩
  have hunion : finsetProb S (fun p => TableAgreeOnMeet F p.1 p.2) ≤
      ∑ g ∈ I, finsetProb S (E g) := by
    apply finsetProb_le_sum
    intro p hp hpass
    have hQ1 : Q ≤ p.1 :=
      (mem_midFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hpass.2
    refine ⟨restrictFunctional hQ1 f, Finset.mem_univ _, hpass, hQ1, ?_⟩
    rw [hf, Option.map_some]
  have hsum : (∑ g ∈ I, finsetProb S (E g)) ≤ (I.card : ℝ)*finsetProb S (E lam) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hmax
  have hcard : (I.card : ℝ) = (2 : ℝ)^(Module.finrank F2 Q) := by
    change (Fintype.card (Q →ₗ[F2] F2) : ℝ) = _
    rw [← Nat.card_eq_fintype_card, UniqueGames.DKKMS.natCard_dual, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard] at hsum
  have hcancel : (1/2 : ℝ)^(Module.finrank F2 Q)*(2 : ℝ)^(Module.finrank F2 Q) = 1 := by
    rw [← mul_pow]
    norm_num
  calc _ ≤ (1/2 : ℝ)^(Module.finrank F2 Q)*
        ((2 : ℝ)^(Module.finrank F2 Q)*finsetProb S (E lam)) :=
      mul_le_mul_of_nonneg_left (hunion.trans hsum) (by positivity)
       _ = _ := by rw [← mul_assoc, hcancel, one_mul]

variable {X : Type*} [AddCommGroup X] [Module F2 X]

/-- The partial table on subspaces `N` of the complement `U`: if `F` is defined at `Q ⊔ N` with a
functional `f` restricting to `λ` on `Q`, the entry is `f - λ̂` restricted to `N`; otherwise it is
undefined. -/
def partialComplementTable (Q U : Submodule F2 X)
    (F : (L : Submodule F2 X) → Option (L →ₗ[F2] F2))
    (lamhat : X →ₗ[F2] F2) (lam : Q →ₗ[F2] F2) :
    (N : Submodule F2 U) → Option (N →ₗ[F2] F2) :=
  fun N => (F (Q ⊔ liftSub U N)).bind fun f =>
    if restrictFunctional (le_sup_left : Q ≤ Q ⊔ liftSub U N) f = lam then
      some ((restrictFunctional (le_sup_right : liftSub U N ≤ Q ⊔ liftSub U N)
        (f - globalRes lamhat (Q ⊔ liftSub U N))).comp
          (Submodule.equivSubtypeMap U N).toLinearMap)
    else none

/-- If the lifted pair `(Q ⊔ N₁, Q ⊔ N₂)` passes the agreement test for `F` and the first entry
restricts to `λ` on `Q`, then `(N₁, N₂)` passes the test for `partialComplementTable`. -/
theorem partialComplementTable_pair_of_class (Q U : Submodule F2 X)
    (F : (L : Submodule F2 X) → Option (L →ₗ[F2] F2))
    (lamhat : X →ₗ[F2] F2) (lam : Q →ₗ[F2] F2) (N₁ N₂ : Submodule F2 U)
    (hpass : TableAgreeOnMeet F (Q ⊔ liftSub U N₁) (Q ⊔ liftSub U N₂))
    (hclass : ∃ hQ : Q ≤ Q ⊔ liftSub U N₁,
      (F (Q ⊔ liftSub U N₁)).map (restrictFunctional hQ) = some lam) :
    TableAgreeOnMeet (partialComplementTable Q U F lamhat lam) N₁ N₂ := by
  classical
  obtain ⟨f₁,hf₁⟩ := Option.ne_none_iff_exists'.mp hpass.2
  cases hf₂ : F (Q ⊔ liftSub U N₂) with
  | none => simp [TableAgreeOnMeet, hf₁, hf₂] at hpass
  | some f₂ =>
    have hmeet := hpass.1
    rw [hf₁,hf₂,Option.map_some,Option.map_some,Option.some.injEq] at hmeet
    obtain ⟨hQ,hclass⟩ := hclass
    rw [hf₁,Option.map_some,Option.some.injEq] at hclass
    have hc₁ : restrictFunctional (le_sup_left : Q ≤ Q ⊔ liftSub U N₁) f₁ = lam := hclass
    have hc₂ : restrictFunctional (le_sup_left : Q ≤ Q ⊔ liftSub U N₂) f₂ = lam := by
      ext x
      have hx : (x : X) ∈ (Q ⊔ liftSub U N₁) ⊓ (Q ⊔ liftSub U N₂) :=
        ⟨(le_sup_left : Q ≤ Q ⊔ liftSub U N₁) x.2,
          (le_sup_left : Q ≤ Q ⊔ liftSub U N₂) x.2⟩
      have he := congrArg (fun f => f ⟨(x : X),hx⟩) hmeet
      exact he.symm.trans (congrArg (fun f => f x) hc₁)
    unfold TableAgreeOnMeet
    simp only [partialComplementTable,hf₁,hf₂,Option.bind_some,hc₁,hc₂,ite_true,
      Option.map_some,Option.some.injEq,ne_eq,Option.some_ne_none,not_false_eq_true,and_true]
    ext x
    have hx₁ : ((x : U) : X) ∈ Q ⊔ liftSub U N₁ :=
      (le_sup_right : liftSub U N₁ ≤ Q ⊔ liftSub U N₁)
        (mem_liftSub (⟨(x : U),x.2.1⟩ : N₁))
    have hx₂ : ((x : U) : X) ∈ Q ⊔ liftSub U N₂ :=
      (le_sup_right : liftSub U N₂ ≤ Q ⊔ liftSub U N₂)
        (mem_liftSub (⟨(x : U),x.2.2⟩ : N₂))
    have he := congrArg (fun f => f ⟨((x : U) : X),⟨hx₁,hx₂⟩⟩) hmeet
    change f₁ ⟨_,hx₁⟩ - lamhat ((x : U) : X) = f₂ ⟨_,hx₂⟩ - lamhat ((x : U) : X)
    rw [show f₁ ⟨_,hx₁⟩ = f₂ ⟨_,hx₂⟩ from he]

/-- When `Q ⊓ U = ⊥` and `g|_Q = λ`: the complement table agrees with `(g - λ̂)|_U` at `N` if and
only if `F` agrees with `g` at `Q ⊔ N`. -/
theorem partialComplementTable_agrees_iff {Q U : Submodule F2 X}
    (hQUbot : Q ⊓ U = ⊥)
    (F : (L : Submodule F2 X) → Option (L →ₗ[F2] F2))
    (lamhat g : X →ₗ[F2] F2) (lam : Q →ₗ[F2] F2) (hg : globalRes g Q = lam)
    (N : Submodule F2 U) :
    partialComplementTable Q U F lamhat lam N =
        some (globalRes ((g-lamhat).comp U.subtype) N) ↔
      F (Q ⊔ liftSub U N) = some (globalRes g (Q ⊔ liftSub U N)) := by
  classical
  cases hF : F (Q ⊔ liftSub U N) with
  | none => simp [partialComplementTable,hF]
  | some f =>
    by_cases hc : restrictFunctional (le_sup_left : Q ≤ Q ⊔ liftSub U N) f = lam
    · have hdisj : Q ⊓ liftSub U N = ⊥ :=
        le_antisymm ((inf_le_inf_left Q (liftSub_le U N)).trans (le_of_eq hQUbot)) bot_le
      have hQ : resLE (le_sup_left : Q ≤ Q ⊔ liftSub U N) f =
          resLE (le_sup_left : Q ≤ Q ⊔ liftSub U N) (globalRes g (Q ⊔ liftSub U N)) :=
        hc.trans hg.symm
      simp only [partialComplementTable,hF,Option.bind_some,hc,ite_true,Option.some.injEq]
      constructor
      · intro he
        apply (localFun_eq_iff_of_disjoint hdisj f _ hQ).mpr
        ext x
        obtain ⟨y,rfl⟩ := (Submodule.equivSubtypeMap U N).surjective x
        have hh := congrArg (fun f => f y) he
        change f ⟨((y : U) : X),_⟩ - lamhat ((y : U) : X) =
          g ((y : U) : X) - lamhat ((y : U) : X) at hh
        exact sub_left_inj.mp hh
      · intro he
        subst f
        ext x
        rfl
    · have hne : f ≠ globalRes g (Q ⊔ liftSub U N) := by
        intro he
        apply hc
        rw [he]
        exact hg
      simp [partialComplementTable,hF,hc,hne]


variable [Finite X] [Module.Finite F2 X]

/-- For a complement `U` of `Q` with `dim Q = q ≤ ℓ` and `Q ≤ W`, the map `N ↦ Q ⊔ N` sends the
`(ℓ - q)`-dimensional subspaces of `traceSub U W` onto the `ℓ`-dimensional subspaces between `Q`
and `W`. -/
theorem complement_midFinset_image {ell q : ℕ} (hq : q ≤ ell)
    {Q U : Submodule F2 X} (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥)
    (hQ : Module.finrank F2 Q = q) (W : Submodule F2 X) (hQW : Q ≤ W) :
    (midFinset (ell-q) (⊥ : Submodule F2 U) (traceSub U W)).image (fun N => Q ⊔ liftSub U N) =
      midFinset ell Q W := by
  classical
  ext L
  simp only [Finset.mem_image, mem_midFinset]
  constructor
  · rintro ⟨N, ⟨_, hNW, hN⟩, rfl⟩
    have hmap : liftSub U N ≤ W := by
      apply (Submodule.map_mono hNW).trans
      change liftSub U (traceSub U W) ≤ W
      rw [liftSub_traceSub]
      exact inf_le_left
    refine ⟨le_sup_left, sup_le hQW hmap, ?_⟩
    rw [finrank_sup_complement hQUbot (liftSub_le U N), hQ, finrank_liftSub, hN]
    omega
  · rintro ⟨hQL, hLW, hL⟩
    refine ⟨traceSub U L, ⟨bot_le, Submodule.comap_mono (inf_le_inf_right U hLW), ?_⟩, ?_⟩
    · have hh := finrank_traceSub hQU hQUbot hQ hQL
      change Module.finrank F2 (traceSub U L) = ell-q
      change Module.finrank F2 L = ell at hL
      omega
    · rw [liftSub_traceSub]
      exact sup_inf_complement hQU hQL

/-- The same map on ordered pairs sends the pairs with intersection dimension `h - q` in the
complement onto the pinned pairs with intersection dimension `h`. -/
theorem complement_exactPairFinset_image {ell h q : ℕ} (hql : q ≤ ell) (hqh : q ≤ h)
    {Q U : Submodule F2 X} (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥)
    (hQ : Module.finrank F2 Q = q) (W : Submodule F2 X) (hQW : Q ≤ W) :
    (exactPairFinset (ell-q) (h-q) (⊥ : Submodule F2 U) (traceSub U W)).image
        (fun p => (Q ⊔ liftSub U p.1, Q ⊔ liftSub U p.2)) = exactPairFinset ell h Q W := by
  classical
  have hmid := complement_midFinset_image hql hQU hQUbot hQ W hQW
  have htrace (A B : Submodule F2 X) : traceSub U (A ⊓ B) = traceSub U A ⊓ traceSub U B := by
    ext x
    simp [traceSub]
  have hback (L : Submodule F2 X) (hQL : Q ≤ L) : Q ⊔ liftSub U (traceSub U L) = L := by
    rw [liftSub_traceSub]
    exact sup_inf_complement hQU hQL
  ext p
  constructor
  · rintro hp
    obtain ⟨⟨N1,N2⟩, hNs, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hN1,hN2,hNr⟩ := (show
      N1 ∈ midFinset (ell-q) ⊥ (traceSub U W) ∧ N2 ∈ midFinset (ell-q) ⊥ (traceSub U W) ∧
        Module.finrank F2 (N1 ⊓ N2 : Submodule F2 U) = h-q from by
          simpa only [exactPairFinset, Finset.mem_filter, Finset.mem_product, and_assoc] using hNs)
    have hm1 : Q ⊔ liftSub U N1 ∈ midFinset ell Q W := by
      rw [← hmid]
      exact Finset.mem_image.mpr ⟨N1,hN1,rfl⟩
    have hm2 : Q ⊔ liftSub U N2 ∈ midFinset ell Q W := by
      rw [← hmid]
      exact Finset.mem_image.mpr ⟨N2,hN2,rfl⟩
    have hQi : Q ≤ (Q ⊔ liftSub U N1) ⊓ (Q ⊔ liftSub U N2) := le_inf le_sup_left le_sup_left
    have hr := finrank_traceSub hQU hQUbot hQ hQi
    rw [htrace, traceSub_sup_liftSub hQUbot, traceSub_sup_liftSub hQUbot, hNr] at hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm1,hm2⟩,?_⟩
    change Module.finrank F2 ((Q ⊔ liftSub U N1) ⊓ (Q ⊔ liftSub U N2) : Submodule F2 X) = h
    omega
  · intro hp
    obtain ⟨hpM, hpr⟩ := Finset.mem_filter.mp hp
    change Module.finrank F2 (p.1 ⊓ p.2 : Submodule F2 X) = h at hpr
    obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hpM
    have hQ1 := (mem_midFinset.mp hp1).1
    have hQ2 := (mem_midFinset.mp hp2).1
    have hN1 : traceSub U p.1 ∈ midFinset (ell-q) ⊥ (traceSub U W) := by
      have hh := finrank_traceSub hQU hQUbot hQ hQ1
      have hd : Module.finrank F2 p.1 = ell := (mem_midFinset.mp hp1).2.2
      refine mem_midFinset.mpr ⟨bot_le,
        Submodule.comap_mono (inf_le_inf_right U (mem_midFinset.mp hp1).2.1), ?_⟩
      change Module.finrank F2 (traceSub U p.1) = ell-q
      omega
    have hN2 : traceSub U p.2 ∈ midFinset (ell-q) ⊥ (traceSub U W) := by
      have hh := finrank_traceSub hQU hQUbot hQ hQ2
      have hd : Module.finrank F2 p.2 = ell := (mem_midFinset.mp hp2).2.2
      refine mem_midFinset.mpr ⟨bot_le,
        Submodule.comap_mono (inf_le_inf_right U (mem_midFinset.mp hp2).2.1), ?_⟩
      change Module.finrank F2 (traceSub U p.2) = ell-q
      omega
    have hr := finrank_traceSub hQU hQUbot hQ (le_inf hQ1 hQ2)
    rw [htrace] at hr
    refine Finset.mem_image.mpr ⟨(traceSub U p.1,traceSub U p.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hN1,hN2⟩,?_⟩
      change Module.finrank F2 (traceSub U p.1 ⊓ traceSub U p.2 : Submodule F2 U) = h-q
      omega
    · exact Prod.ext (hback p.1 hQ1) (hback p.2 hQ2)

/-- The uniform law of pinned pairs (between `Q` and `W`, intersection dimension `h`) equals the
uniform law of the corresponding unpinned pairs in the complement (intersection dimension
`h - q`), for every joint event `E`. -/
theorem finsetProb_complement_exactPair {ell h q : ℕ} (hql : q ≤ ell) (hqh : q ≤ h)
    {Q U : Submodule F2 X} (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥)
    (hQ : Module.finrank F2 Q = q) (W : Submodule F2 X) (hQW : Q ≤ W)
    (E : Submodule F2 X × Submodule F2 X → Prop) :
    finsetProb (exactPairFinset ell h Q W) E =
      finsetProb (exactPairFinset (ell-q) (h-q) (⊥ : Submodule F2 U) (traceSub U W))
        (fun p => E (Q ⊔ liftSub U p.1, Q ⊔ liftSub U p.2)) := by
  classical
  have hinj : Function.Injective (fun p : Submodule F2 U × Submodule F2 U =>
      (Q ⊔ liftSub U p.1, Q ⊔ liftSub U p.2)) := by
    intro p r he
    apply Prod.ext
    · simpa only [traceSub_sup_liftSub hQUbot] using congrArg (fun p => traceSub U p.1) he
    · simpa only [traceSub_sup_liftSub hQUbot] using congrArg (fun p => traceSub U p.2) he
  rw [← complement_exactPairFinset_image hql hqh hQU hQUbot hQ W hQW,
    finsetProb_image_of_injective hinj]

/-- For `2 ≤ ℓ`, `2ℓ ≤ dim V` and `12 ≤ 2^ℓ θ`, a partial table `F` on `Gr(V, ℓ)` extends to a
full assignment `F0` whose agreement with every global functional `g` exceeds the agreement of
`F` with `g` by at most `θ`. -/
theorem exists_partial_completion {V : Type*} [AddCommGroup V] [Module F2 V]
    [Finite V] [Module.Finite F2 V] {ell : ℕ} (hell : 2 ≤ ell)
    (hdim : 2*ell ≤ Module.finrank F2 V)
    (F : (L : GrVertex ell V) → Option (VertexFun L))
    {theta : ℝ} (htheta : 0 < theta) (hcal : 12 ≤ (2 : ℝ)^ell*theta) :
    ∃ F0 : DKKMS.Assignment ell V,
      (∀ L f, F L = some f → F0 L = f) ∧
      ∀ g : V →ₗ[F2] F2, DKKMS.globalAgreement F0 g ≤
        Probability.avg (fun L : GrVertex ell V =>
          if F L = some (globalRes g (L : Submodule F2 V)) then (1 : ℝ) else 0) + theta := by
  classical
  let A : DKKMS.Assignment ell V := fun L => (F L).getD 0
  let S := Finset.univ.filter fun L : GrVertex ell V => F L ≠ none
  obtain ⟨F0, hkeep, hoff⟩ := KMS.exists_offBstar_table hell hdim htheta hcal A S
  have hpreserve : ∀ L f, F L = some f → F0 L = f := by
    intro L f hF
    have hL : L ∈ S := by simp [S, hF]
    simpa only [A, hF, Option.getD_some] using hkeep L hL
  refine ⟨F0, hpreserve, ?_⟩
  intro g
  have hpoint (L : GrVertex ell V) :
      (if F0 L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0) =
        (if F L = some (globalRes g (L : Submodule F2 V)) then (1 : ℝ) else 0) +
        (if L ∉ S ∧ F0 L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0) := by
    cases hF : F L with
    | none => simp [S, hF]
    | some f =>
      have hh := hpreserve L f hF
      simp [S, hF, hh]
  unfold DKKMS.globalAgreement
  rw [congrArg (fun f : GrVertex ell V → ℝ => Probability.avg f) (funext hpoint),
    Probability.avg_add]
  exact add_le_add le_rfl (hoff g)

/-- Reading a partial table on the `ℓ`-dimensional subspaces of a window `W`, as a table on
`Gr(W, ℓ)`, preserves its average agreement with a functional `g` on `W`. -/
theorem avg_partial_window_eq_finsetProb {V : Type*} [AddCommGroup V] [Module F2 V]
    [Finite V] [Module.Finite F2 V] (ell : ℕ) (W : Submodule F2 V)
    (F : (L : Submodule F2 V) → Option (L →ₗ[F2] F2)) (g : W →ₗ[F2] F2) :
    Probability.avg (fun K : GrVertex ell W =>
      if (F (DKKMS.liftSub W (K : Submodule F2 W))).map
          (fun a => a.comp (Submodule.equivSubtypeMap W (K : Submodule F2 W)).toLinearMap) =
          some (globalRes g (K : Submodule F2 W)) then (1 : ℝ) else 0) =
      finsetProb (midFinset ell (⊥ : Submodule F2 V) W) (TableAgrees F g) := by
  classical
  let f (K : GrVertex ell W) : Submodule F2 V := DKKMS.liftSub W (K : Submodule F2 W)
  have hinj : Function.Injective f := by
    intro A B he
    apply GrVertex.ext
    have hh := congrArg (Submodule.comap W.subtype) he
    simpa only [f,DKKMS.liftSub,Submodule.comap_map_eq_of_injective W.injective_subtype] using hh
  have himage : (Finset.univ : Finset (GrVertex ell W)).image f =
      midFinset ell (⊥ : Submodule F2 V) W := by
    ext L
    constructor
    · rintro hL
      obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp hL
      exact mem_midFinset.mpr ⟨bot_le,DKKMS.liftSub_le W _,by
        change Module.finrank F2 (DKKMS.liftSub W (K : Submodule F2 W)) = ell
        rw [DKKMS.finrank_liftSub,K.2]⟩
    · intro hL
      obtain ⟨_,hLW,hLd⟩ := mem_midFinset.mp hL
      let LL : GrVertex ell V := ⟨L,hLd⟩
      obtain ⟨K,hK⟩ := (DKKMS.windowGrEquivZoom (ell := ell) W).surjective
        ⟨LL,mem_zoom.mpr ⟨bot_le,hLW⟩⟩
      refine Finset.mem_image.mpr ⟨K,Finset.mem_univ _,?_⟩
      exact congrArg (fun z => (z.1 : Submodule F2 V)) hK
  have hpoint (K : GrVertex ell W) :
      (F (f K)).map
          (fun a => a.comp (Submodule.equivSubtypeMap W (K : Submodule F2 W)).toLinearMap) =
        some (globalRes g (K : Submodule F2 W)) ↔
        TableAgrees F g (f K) := by
    dsimp only [f]
    have hKW : f K ≤ W := DKKMS.liftSub_le W _
    cases hF : F (DKKMS.liftSub W (K : Submodule F2 W)) with
    | none => simp [TableAgrees,hF]
    | some a =>
      have htarget : (restrictFunctional hKW g).comp
          (Submodule.equivSubtypeMap W (K : Submodule F2 W)).toLinearMap =
          globalRes g (K : Submodule F2 W) := rfl
      have hpull : Function.Injective (fun a : DKKMS.liftSub W (K : Submodule F2 W) →ₗ[F2] F2 =>
          a.comp (Submodule.equivSubtypeMap W (K : Submodule F2 W)).toLinearMap) := by
        intro a b he
        ext x
        obtain ⟨y,rfl⟩ := (Submodule.equivSubtypeMap W (K : Submodule F2 W)).surjective x
        exact congrArg (fun f => f y) he
      simp only [Option.map_some,Option.some.injEq]
      constructor
      · intro he
        exact ⟨hKW,hF.trans (congrArg some (hpull (he.trans htarget.symm)))⟩
      · rintro ⟨h,he⟩
        rw [hF,Option.some.injEq] at he
        rw [he]
        exact htarget
  rw [← himage,finsetProb_image_of_injective hinj]
  have hsame : Probability.avg (fun K : GrVertex ell W =>
      if (F (f K)).map
          (fun a => a.comp (Submodule.equivSubtypeMap W (K : Submodule F2 W)).toLinearMap) =
        some (globalRes g (K : Submodule F2 W))
        then (1 : ℝ) else 0) =
      Probability.avg (fun K : GrVertex ell W => if TableAgrees F g (f K) then (1 : ℝ) else 0) := by
    apply Probability.avg_eq_of_const
    intro K
    simp only [hpoint K]
  rw [hsame,Probability.avg_dite_indicator,finsetProb_eq_card_div,Finset.card_univ]

/-- If `0 < q`, `q* ≤ q` and `1600 q⁷ ≤ ℓ`, then `2 ≤ ℓ - q*` and
`12 ≤ 2^{ℓ - q*} exp(-100 q⁷)`: the hypotheses of `exists_partial_completion` at dimension
`ℓ - q*` with `θ = exp(-100 q⁷)`. -/
theorem nil_completion_calibration (ell q qstar : ℕ) (hq : 0 < q) (hstar : qstar ≤ q)
    (hell : 1600*(q : ℝ)^7 ≤ (ell : ℝ)) :
    2 ≤ ell-qstar ∧ 12 ≤ (2 : ℝ)^(ell-qstar)*Real.exp (-100*(q : ℝ)^7) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq7 : (1 : ℝ) ≤ (q : ℝ)^7 := one_le_pow₀ hq1
  have hqR : (q : ℝ) ≤ (q : ℝ)^7 := le_self_pow₀ hq1 (by norm_num)
  have hellN : 1600*q^7 ≤ ell := by exact_mod_cast hell
  have hqN : q ≤ q^7 := by exact_mod_cast hqR
  have hq7N : 1 ≤ q^7 := by exact_mod_cast hq7
  have hlN : 1599*q^7 ≤ ell-qstar := by omega
  have hlR : 1599*(q : ℝ)^7 ≤ ((ell-qstar : ℕ) : ℝ) := by exact_mod_cast hlN
  refine ⟨by omega, ?_⟩
  have h12 : (12 : ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc (12 : ℝ) ≤ Real.exp 12 := h12
       _ ≤ Real.exp (((ell-qstar : ℕ) : ℝ)*Real.log 2 - 100*(q : ℝ)^7) :=
         Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ (ell-qstar : ℕ) by positivity])
       _ = _ := by
         rw [← Real.rpow_natCast (2 : ℝ) (ell-qstar),
           Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
           ← Real.exp_add]
         congr 1
         ring

/-- With `b = ⌊ℓ/10⌋ - q*`, `l = ℓ - q*`, `ε = exp(-14 q⁷)`, and under `0 < q`, `q* ≤ q`,
`1600 q⁷ ≤ ℓ`: `0 < b`, `4b ≤ l`, `2^{-b} ≤ ε⁴/10⁶`, `2^{3b}/2^l ≤ ε⁴/10⁶`,
`exp(-100 q⁷) ≤ ε³/400`, and `2^{-b} + ε ≤ 2^{-(q*+1)} exp(-10 q⁷)`. The conditions on `b`, `l`
and `ε` are those of the KMS decoder `UniqueGames.KMS.exists_global_agreement_of_excess` at
`t = b`; the fifth compares the nil-completion error `exp(-100 q⁷)` of
`nil_completion_calibration` with `ε³/400`. -/
theorem complement_decoder_calibration (ell q qstar : ℕ) (hq : 0 < q) (hstar : qstar ≤ q)
    (hell : 1600*(q : ℝ)^7 ≤ (ell : ℝ)) :
    let b := ell/10-qstar
    let l := ell-qstar
    let eps := Real.exp (-14*(q : ℝ)^7)
    0 < b ∧ 4*b ≤ l ∧ 1/(2 : ℝ)^b ≤ eps^4/10^6 ∧
      (2 : ℝ)^(3*b)/2^l ≤ eps^4/10^6 ∧
      Real.exp (-100*(q : ℝ)^7) ≤ eps^3/400 ∧
      1/(2 : ℝ)^b+eps ≤ (1/2 : ℝ)^(qstar+1)*Real.exp (-10*(q : ℝ)^7) := by
  dsimp only
  let b := ell/10-qstar
  let eps := Real.exp (-14*(q : ℝ)^7)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq7 : (1 : ℝ) ≤ (q : ℝ)^7 := one_le_pow₀ hq1
  have hqR : (q : ℝ) ≤ (q : ℝ)^7 := le_self_pow₀ hq1 (by norm_num)
  have hsR : (qstar : ℝ) ≤ (q : ℝ) := by exact_mod_cast hstar
  have hellN : 1600*q^7 ≤ ell := by exact_mod_cast hell
  have hbN : 160*q^7 ≤ ell/10 := by omega
  have hqN : q ≤ q^7 := by exact_mod_cast hqR
  have hq7N : 1 ≤ q^7 := by exact_mod_cast hq7
  have hbpos : 0 < b := by dsimp [b]; omega
  have h4b : 4*b ≤ ell-qstar := by dsimp [b]; omega
  have hbR : 160*(q : ℝ)^7-(qstar : ℝ) ≤ (b : ℝ) := by
    have hh : 160*(q : ℝ)^7 ≤ (b : ℝ)+(qstar : ℝ) := by
      exact_mod_cast (show 160*q^7 ≤ b+qstar by dsimp [b]; omega)
    linarith
  have hhalf (n : ℕ) : (1/2 : ℝ)^n ≤ Real.exp (-(n : ℝ)/2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    have hh : Real.log (1/2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hh]
    apply Real.exp_le_exp.mpr
    have hlog : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmillion : (10^6 : ℝ) ≤ Real.exp 20 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 20
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  have heps4 : eps^4 = Real.exp (-56*(q : ℝ)^7) := by
    dsimp only [eps]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hcal : 1/(2 : ℝ)^b ≤ eps^4/10^6 := by
    rw [heps4, le_div_iff₀ (by norm_num : (0 : ℝ) < 10^6)]
    calc _ = (1/2 : ℝ)^b*10^6 := by rw [div_pow, one_pow]
         _ ≤ Real.exp (-(b : ℝ)/2)*Real.exp 20 :=
           mul_le_mul (hhalf b) hmillion (by positivity) (Real.exp_pos _).le
         _ = Real.exp (-(b : ℝ)/2+20) := (Real.exp_add _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hgap : (2 : ℝ)^(3*b)/2^(ell-qstar) ≤ 1/(2 : ℝ)^b := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have htarget : Real.exp (-100*(q : ℝ)^7) ≤ eps^3/400 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 400)]
    have h400 : (400 : ℝ) ≤ Real.exp 10 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 10
      rw [← Real.exp_nat_mul] at hh
      norm_num at hh
      linarith
    calc _ ≤ Real.exp (-100*(q : ℝ)^7)*Real.exp 10 :=
           mul_le_mul_of_nonneg_left h400 (Real.exp_pos _).le
         _ = Real.exp (-100*(q : ℝ)^7+10) := (Real.exp_add _ _).symm
         _ ≤ Real.exp (-42*(q : ℝ)^7) := Real.exp_le_exp.mpr (by linarith)
         _ = _ := by dsimp only [eps]; rw [← Real.exp_nat_mul]; congr 1; ring
  refine ⟨hbpos,h4b,hcal,hgap.trans hcal,htarget,?_⟩
  have hepspos : 0 < eps := Real.exp_pos _
  have heps1 : eps ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have heps4le : eps^4 ≤ eps := by
    calc eps^4 = eps^3*eps := by ring
         _ ≤ 1*eps := mul_le_mul_of_nonneg_right (pow_le_one₀ hepspos.le heps1) hepspos.le
         _ = _ := one_mul _
  have hbase : 1/(2 : ℝ)^b ≤ eps := hcal.trans (by nlinarith)
  have hlow (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (1/2 : ℝ)^n := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    have hh : Real.log (1/2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hh]
    apply Real.exp_le_exp.mpr
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  calc _ ≤ 2*eps := by linarith
       _ ≤ Real.exp 1*Real.exp (-14*(q : ℝ)^7) :=
         mul_le_mul_of_nonneg_right htwo hepspos.le
       _ = Real.exp (1-14*(q : ℝ)^7) := by rw [← Real.exp_add]; congr 1; ring
       _ ≤ Real.exp (-((qstar+1 : ℕ) : ℝ)-10*(q : ℝ)^7) :=
         Real.exp_le_exp.mpr (by push_cast; linarith)
       _ = Real.exp (-((qstar+1 : ℕ) : ℝ))*Real.exp (-10*(q : ℝ)^7) := by rw [← Real.exp_add]; congr 1; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (hlow _) (Real.exp_pos _).le

/-- The variant of `complement_decoder_calibration` with `ε = exp(-12 q⁷)`, where the fifth
inequality becomes `exp(-43 q⁷) ≤ ε³/400`. This is the form used in `exists_consistent_decoding`,
whose agreement threshold is `exp(-43 q₀⁷)`. -/
theorem complement_decoder_calibration_strong (ell q qstar : ℕ) (hq : 0 < q) (hstar : qstar ≤ q)
    (hell : 1600*(q : ℝ)^7 ≤ (ell : ℝ)) :
    let b := ell/10-qstar
    let l := ell-qstar
    let eps := Real.exp (-12*(q : ℝ)^7)
    0 < b ∧ 4*b ≤ l ∧ 1/(2 : ℝ)^b ≤ eps^4/10^6 ∧
      (2 : ℝ)^(3*b)/2^l ≤ eps^4/10^6 ∧
      Real.exp (-43*(q : ℝ)^7) ≤ eps^3/400 ∧
      1/(2 : ℝ)^b+eps ≤ (1/2 : ℝ)^(qstar+1)*Real.exp (-10*(q : ℝ)^7) := by
  dsimp only
  let b := ell/10-qstar
  let eps := Real.exp (-12*(q : ℝ)^7)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq7 : (1 : ℝ) ≤ (q : ℝ)^7 := one_le_pow₀ hq1
  have hqR : (q : ℝ) ≤ (q : ℝ)^7 := le_self_pow₀ hq1 (by norm_num)
  have hsR : (qstar : ℝ) ≤ (q : ℝ) := by exact_mod_cast hstar
  have hellN : 1600*q^7 ≤ ell := by exact_mod_cast hell
  have hbN : 160*q^7 ≤ ell/10 := by omega
  have hqN : q ≤ q^7 := by exact_mod_cast hqR
  have hq7N : 1 ≤ q^7 := by exact_mod_cast hq7
  have hbpos : 0 < b := by dsimp [b]; omega
  have h4b : 4*b ≤ ell-qstar := by dsimp [b]; omega
  have hbR : 160*(q : ℝ)^7-(qstar : ℝ) ≤ (b : ℝ) := by
    have hh : 160*(q : ℝ)^7 ≤ (b : ℝ)+(qstar : ℝ) := by
      exact_mod_cast (show 160*q^7 ≤ b+qstar by dsimp [b]; omega)
    linarith
  have hhalf (n : ℕ) : (1/2 : ℝ)^n ≤ Real.exp (-(n : ℝ)/2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    have hh : Real.log (1/2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hh]
    apply Real.exp_le_exp.mpr
    have hlog : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmillion : (10^6 : ℝ) ≤ Real.exp 20 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 20
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  have heps4 : eps^4 = Real.exp (-48*(q : ℝ)^7) := by
    dsimp only [eps]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hcal : 1/(2 : ℝ)^b ≤ eps^4/10^6 := by
    rw [heps4, le_div_iff₀ (by norm_num : (0 : ℝ) < 10^6)]
    calc _ = (1/2 : ℝ)^b*10^6 := by rw [div_pow, one_pow]
         _ ≤ Real.exp (-(b : ℝ)/2)*Real.exp 20 :=
           mul_le_mul (hhalf b) hmillion (by positivity) (Real.exp_pos _).le
         _ = Real.exp (-(b : ℝ)/2+20) := (Real.exp_add _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hgap : (2 : ℝ)^(3*b)/2^(ell-qstar) ≤ 1/(2 : ℝ)^b := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have htarget : Real.exp (-43*(q : ℝ)^7) ≤ eps^3/400 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 400)]
    have h400 : (400 : ℝ) ≤ Real.exp 7 := by
      have he : (5/2 : ℝ) ≤ Real.exp 1 := by
        have hh := Real.quadratic_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num)
        norm_num at hh
        linarith
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5/2) he 7
      rw [← Real.exp_nat_mul] at hh
      norm_num at hh
      linarith
    calc _ ≤ Real.exp (-43*(q : ℝ)^7)*Real.exp 7 :=
           mul_le_mul_of_nonneg_left h400 (Real.exp_pos _).le
         _ = Real.exp (-43*(q : ℝ)^7+7) := (Real.exp_add _ _).symm
         _ ≤ Real.exp (-36*(q : ℝ)^7) := Real.exp_le_exp.mpr (by linarith)
         _ = _ := by dsimp only [eps]; rw [← Real.exp_nat_mul]; congr 1; ring
  refine ⟨hbpos,h4b,hcal,hgap.trans hcal,htarget,?_⟩
  have hepspos : 0 < eps := Real.exp_pos _
  have heps1 : eps ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have heps4le : eps^4 ≤ eps := by
    calc eps^4 = eps^3*eps := by ring
         _ ≤ 1*eps := mul_le_mul_of_nonneg_right (pow_le_one₀ hepspos.le heps1) hepspos.le
         _ = _ := one_mul _
  have hbase : 1/(2 : ℝ)^b ≤ eps/2 := hcal.trans (by nlinarith)
  have hlow (n : ℕ) : Real.exp (-(7/10 : ℝ)*(n : ℝ)) ≤ (1/2 : ℝ)^n := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    have hh : Real.log (1/2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hh]
    apply Real.exp_le_exp.mpr
    have hlog : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  calc _ ≤ (3/2 : ℝ)*eps := by linarith
       _ ≤ Real.exp (1/2)*Real.exp (-12*(q : ℝ)^7) :=
         mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1/2)] : (3/2 : ℝ) ≤ Real.exp (1/2)) hepspos.le
       _ = Real.exp (1/2-12*(q : ℝ)^7) := by rw [← Real.exp_add]; congr 1; ring
       _ ≤ Real.exp (-(7/10 : ℝ)*((qstar+1 : ℕ) : ℝ)-10*(q : ℝ)^7) :=
         Real.exp_le_exp.mpr (by push_cast; linarith)
       _ = Real.exp (-(7/10 : ℝ)*((qstar+1 : ℕ) : ℝ))*Real.exp (-10*(q : ℝ)^7) := by rw [← Real.exp_add]; congr 1; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (hlow _) (Real.exp_pos _).le

end
end Hardness.FourToOne.Inner
