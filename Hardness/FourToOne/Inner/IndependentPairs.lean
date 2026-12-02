import Hardness.FourToOne.Inner.Decoder
import Grassmann.Counting.GrCard

/-!
# Exact-intersection pairs versus independent pairs in a window

Counting lemmas over the `ℓ`-dimensional subspaces between a subspace `B` and a window `W` of an
`𝔽₂`-space (`midFinset ℓ B W`), used in the inner soundness analysis of TR26-179 (Fei, Minzer and
Wang, *On the Hardness of 4-to-1 Games with Perfect Completeness*).

* `independent_endpoint_exactMeet_ge_half`: if `dim W ≥ 2ℓ`, a uniform `L₂` in the window of a
  `b`-dimensional `B` meets a fixed `L₁ ⊇ B` exactly in `B` with probability at least `1/2`.
* `exactPair_prob_le_two_mul_independent`: hence any event has probability under the uniform law
  on pairs `(L₁, L₂)` with `dim (L₁ ∩ L₂) = b` at most twice its probability under "pick a
  uniform `b`-space `B`, then `L₁, L₂ ⊇ B` independently".
* `independent_partial_pairs_le_agrT`: the independent-pair agreement of a partial table is at
  most the agreement-test value `agrT` of any total table extending its defined entries.
-/

namespace Hardness.FourToOne.Inner
open Boolean Grassmann UniqueGames.DKKMS
open scoped BigOperators Classical
noncomputable section

variable {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X] [Module.Finite F2 X]

/-- If `1 ≤ b ≤ ℓ`, `dim W ≥ 2ℓ`, and `L₁` is `ℓ`-dimensional with `B ≤ L₁ ≤ W`, `dim B = b`,
then a uniform `ℓ`-dimensional `L₂` with `B ≤ L₂ ≤ W` satisfies `dim (L₁ ∩ L₂) = b` (that is,
`L₁ ∩ L₂ = B`) with probability at least `1/2`. The proof passes to a complement of `B` and
applies `density_meetsWithin_le_exact`, the bound on the density of subspaces meeting a fixed
subspace nontrivially. -/
theorem independent_endpoint_exactMeet_ge_half {ell b : ℕ} (hb : 1 ≤ b) (hbl : b ≤ ell)
    {W : Submodule F2 X} (hdim : 2*ell ≤ Module.finrank F2 W)
    {B L₁ : Submodule F2 X} (hB : Module.finrank F2 B = b)
    (hBL : B ≤ L₁) (hLW : L₁ ≤ W) (hL : Module.finrank F2 L₁ = ell) :
    (1/2 : ℝ) ≤ finsetProb (midFinset ell B W)
      (fun L₂ => Module.finrank F2 (L₁ ⊓ L₂ : Submodule F2 X) = b) := by
  classical
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl B
  let : Fintype U := Fintype.ofFinite _
  have hWd : Module.finrank F2 (traceSub U W)+b = Module.finrank F2 W :=
    finrank_traceSub hU.sup_eq_top hU.inf_eq_bot hB (hBL.trans hLW)
  have hHd : Module.finrank F2 (traceSub U L₁) = ell-b := by
    have hh := finrank_traceSub hU.sup_eq_top hU.inf_eq_bot hB hBL
    omega
  have hrW : ell-b ≤ Module.finrank F2 (traceSub U W) := by omega
  have hHW : traceSub U L₁ ≤ traceSub U W := Submodule.comap_mono (inf_le_inf_right U hLW)
  have himg := complement_midFinset_image hbl hU.sup_eq_top hU.inf_eq_bot hB
    W (hBL.trans hLW)
  have hinj : Function.Injective (fun M : Submodule F2 U => B ⊔ liftSub U M) := by
    intro M N he
    simpa only [traceSub_sup_liftSub hU.inf_eq_bot] using congrArg (traceSub U) he
  rw [← himg,finsetProb_image_of_injective hinj]
  have hmeet (M : Submodule F2 U) :
      Module.finrank F2 (L₁ ⊓ (B ⊔ liftSub U M) : Submodule F2 X) = b ↔
        traceSub U L₁ ⊓ M = ⊥ := by
    have hh := finrank_traceSub hU.sup_eq_top hU.inf_eq_bot hB
      (le_inf hBL (le_sup_left : B ≤ B ⊔ liftSub U M))
    have ht : traceSub U (L₁ ⊓ (B ⊔ liftSub U M)) = traceSub U L₁ ⊓ M := by
      have hi : traceSub U (L₁ ⊓ (B ⊔ liftSub U M)) =
          traceSub U L₁ ⊓ traceSub U (B ⊔ liftSub U M) := by
        ext x
        simp [traceSub]
      rw [hi,traceSub_sup_liftSub hU.inf_eq_bot]
    rw [ht] at hh
    rw [← Submodule.finrank_eq_zero]
    omega
  have hevent : finsetProb (midFinset (ell-b) (⊥ : Submodule F2 U) (traceSub U W))
      (fun M => Module.finrank F2 (L₁ ⊓ (B ⊔ liftSub U M) : Submodule F2 X) = b) =
      finsetProb (midFinset (ell-b) (⊥ : Submodule F2 U) (traceSub U W))
        (fun M => traceSub U L₁ ⊓ M = ⊥) :=
    finsetProb_congr _ (fun M _ => hmeet M)
  rw [hevent]
  let push (M : GrVertex (ell-b) U) : Submodule F2 U := M
  have hpush : Function.Injective push := fun A B he => GrVertex.ext he
  have hGrImage : (zoom (ell-b) (⊥ : Submodule F2 U) (traceSub U W)).image push =
      midFinset (ell-b) (⊥ : Submodule F2 U) (traceSub U W) := by
    ext M
    constructor
    · intro hM
      obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hM
      exact mem_midFinset.mpr ⟨bot_le,(mem_zoom.mp hK).2,K.2⟩
    · intro hM
      exact Finset.mem_image.mpr ⟨⟨M,(mem_midFinset.mp hM).2.2⟩,
        mem_zoom.mpr ⟨bot_le,(mem_midFinset.mp hM).2.1⟩,rfl⟩
  rw [← hGrImage,finsetProb_image_of_injective hpush]
  have hbad := density_meetsWithin_le_exact (W := traceSub U W)
    (H := traceSub U L₁) (h := ell-b) (ell := ell-b)
    (by rw [inf_eq_left.mpr hHW]; exact hHd) hrW
  rw [meetsWithin] at hbad
  have hbadProb : finsetProb (zoom (ell-b) (⊥ : Submodule F2 U) (traceSub U W))
      (fun M => traceSub U L₁ ⊓ (M : Submodule F2 U) ≠ ⊥) ≤ (1/2 : ℝ) := by
    have hpow : (2 : ℝ)^((ell-b)+(ell-b))/(2 : ℝ)^(Module.finrank F2 (traceSub U W)) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have heq : finsetProb (zoom (ell-b) (⊥ : Submodule F2 U) (traceSub U W))
        (fun M => traceSub U L₁ ⊓ (M : Submodule F2 U) ≠ ⊥) =
        (((zoom (ell-b) (⊥ : Submodule F2 U) (traceSub U W)).filter fun M : GrVertex (ell-b) U =>
          (M : Submodule F2 U) ⊓ traceSub U L₁ ≠ ⊥).card : ℝ)/
            (zoom (ell-b) (⊥ : Submodule F2 U) (traceSub U W)).card := by
      simp only [finsetProb,inf_comm]
    rw [heq]
    exact hbad.trans hpow
  have hne : (zoom (ell-b) (⊥ : Submodule F2 U) (traceSub U W)).Nonempty :=
    zoom_nonempty bot_le (by simp) hrW
  have hnot := finsetProb_not_eq_one_sub (zoom (ell-b) (⊥ : Submodule F2 U) (traceSub U W))
    (fun M => traceSub U L₁ ⊓ (M : Submodule F2 U) ≠ ⊥) hne
  simp only [not_not] at hnot
  rw [hnot]
  linarith


/-- The number of `ℓ`-dimensional subspaces between a `b`-dimensional `B` and `W ⊇ B` is the
Gaussian binomial `grCard (dim W - b) (ℓ - b)`. -/
theorem card_midFinset_eq_grCard {ell b : ℕ} {B W : Submodule F2 X}
    (hBW : B ≤ W) (hB : Module.finrank F2 B = b) (hbl : b ≤ ell) :
    (midFinset ell B W).card = Grassmann.grCard (Module.finrank F2 W-b) (ell-b) := by
  classical
  have hc : (midFinset ell B W).card = (zoom ell B W).card := by
    apply Finset.card_bij (fun L hL => (⟨L,(mem_midFinset.mp hL).2.2⟩ : GrVertex ell X))
    · intro L hL
      exact mem_zoom.mpr ⟨(mem_midFinset.mp hL).1,(mem_midFinset.mp hL).2.1⟩
    · intro L hL M hM he
      exact congrArg Subtype.val he
    · intro L hL
      exact ⟨(L : Submodule F2 X),mem_midFinset.mpr
        ⟨(mem_zoom.mp hL).1,(mem_zoom.mp hL).2,L.2⟩,rfl⟩
  rw [hc]
  exact card_zoom_eq_grCard hBW hB hbl

/-- For `1 ≤ b ≤ ℓ` and `dim W ≥ 2ℓ`, every event `E` on pairs has probability under the uniform
law on pairs `(L₁, L₂)` of `ℓ`-dimensional subspaces of `W` with `dim (L₁ ∩ L₂) = b` at most twice
its probability under the two-step law: a uniform `b`-dimensional `B ≤ W`, then `L₁, L₂`
independently uniform among the `ℓ`-dimensional subspaces between `B` and `W`. -/
theorem exactPair_prob_le_two_mul_independent {ell b : ℕ} (hb : 1 ≤ b) (hbl : b ≤ ell)
    {W : Submodule F2 X} (hdim : 2*ell ≤ Module.finrank F2 W)
    (E : Submodule F2 X × Submodule F2 X → Prop) :
    finsetProb (exactPairFinset ell b (⊥ : Submodule F2 X) W) E ≤
      2 * Probability.avgOn (midFinset b (⊥ : Submodule F2 X) W)
        (fun B => finsetProb (midFinset ell B W ×ˢ midFinset ell B W) E) := by
  classical
  let S := midFinset b (⊥ : Submodule F2 X) W
  let T (B : Submodule F2 X) := midFinset ell B W ×ˢ midFinset ell B W
  let Z := exactPairFinset ell b (⊥ : Submodule F2 X) W
  let Exact (p : Submodule F2 X × Submodule F2 X) :=
    Module.finrank F2 (p.1 ⊓ p.2 : Submodule F2 X) = b
  let D := Grassmann.grCard (Module.finrank F2 W-b) (ell-b)
  have hS : S.Nonempty := by
    obtain ⟨K⟩ := grVertex_nonempty (show b ≤ Module.finrank F2 W by omega)
    exact ⟨liftSub W (K : Submodule F2 W),mem_midFinset.mpr
      ⟨bot_le,liftSub_le W _,by rw [finrank_liftSub]; exact K.2⟩⟩
  have hcard (B : Submodule F2 X) (hB : B ∈ S) : (midFinset ell B W).card = D :=
    card_midFinset_eq_grCard (mem_midFinset.mp hB).2.1 (mem_midFinset.mp hB).2.2 hbl
  have hDpos : 0 < D := by
    obtain ⟨B,hB⟩ := hS
    have hh : (zoom ell B W).card = D :=
      card_zoom_eq_grCard (mem_midFinset.mp hB).2.1 (mem_midFinset.mp hB).2.2 hbl
    rw [← hh]
    exact Finset.card_pos.mpr (zoom_nonempty (mem_midFinset.mp hB).2.1
      (by rw [(mem_midFinset.mp hB).2.2]; exact hbl) (by omega))
  have hTcard (B : Submodule F2 X) (hB : B ∈ S) : (T B).card = D*D := by
    change (midFinset ell B W ×ˢ midFinset ell B W).card = D*D
    rw [Finset.card_product,hcard B hB]
  have hcount (P : Submodule F2 X × Submodule F2 X → Prop) :
      ∑ B ∈ S, ((T B).filter (fun p => Exact p ∧ P p)).card = (Z.filter P).card := by
    have hmap : ∀ p ∈ Z.filter P, p.1 ⊓ p.2 ∈ S := by
      intro p hp
      have hpZ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have hpW := (mem_midFinset.mp (Finset.mem_product.mp hpZ.1).1).2.1
      exact mem_midFinset.mpr ⟨bot_le,inf_le_left.trans hpW,hpZ.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_congr rfl
    intro B hB
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp,hex,hP⟩
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
      obtain ⟨hB1,h1W,h1d⟩ := mem_midFinset.mp h1
      obtain ⟨hB2,h2W,h2d⟩ := mem_midFinset.mp h2
      have he : B = p.1 ⊓ p.2 := Submodule.eq_of_le_of_finrank_eq (le_inf hB1 hB2)
        ((mem_midFinset.mp hB).2.2.trans hex.symm)
      exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_midFinset.mpr ⟨bot_le,h1W,h1d⟩,mem_midFinset.mpr ⟨bot_le,h2W,h2d⟩⟩,hex⟩,hP⟩,he.symm⟩
    · rintro ⟨⟨hp,hP⟩,he⟩
      obtain ⟨hpair,hex⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hpair
      have hB1 : B ≤ p.1 := he ▸ inf_le_left
      have hB2 : B ≤ p.2 := he ▸ inf_le_right
      exact ⟨Finset.mem_product.mpr
        ⟨mem_midFinset.mpr ⟨hB1,(mem_midFinset.mp h1).2⟩,
         mem_midFinset.mpr ⟨hB2,(mem_midFinset.mp h2).2⟩⟩,hex,hP⟩
  have hhalf (B : Submodule F2 X) (hB : B ∈ S) :
      (D : ℝ)*(D : ℝ) ≤ 2*(((T B).filter Exact).card : ℝ) := by
    let M := midFinset ell B W
    have hMpos : (0 : ℝ) < M.card := by rw [hcard B hB]; exact_mod_cast hDpos
    have hrow (L₁ : Submodule F2 X) (hL₁ : L₁ ∈ M) :
        (D : ℝ) ≤ 2*((M.filter (fun L₂ => Exact (L₁,L₂))).card : ℝ) := by
      obtain ⟨hBL,hLW,hLd⟩ := mem_midFinset.mp hL₁
      have hh := independent_endpoint_exactMeet_ge_half hb hbl hdim
        (show Module.finrank F2 B = b from (mem_midFinset.mp hB).2.2) hBL hLW hLd
      rw [finsetProb_eq_card_div] at hh
      have ht := (le_div_iff₀ hMpos).mp hh
      rw [hcard B hB] at ht
      linarith
    have hsum : (∑ L₁ ∈ M, ((M.filter (fun L₂ => Exact (L₁,L₂))).card : ℝ)) =
        (((T B).filter Exact).card : ℝ) := by
      norm_cast
      simp only [Finset.card_filter,Finset.sum_product,T,M]
    calc _ = ∑ L₁ ∈ M, (D : ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,hcard B hB]
         _ ≤ ∑ L₁ ∈ M, 2*((M.filter (fun L₂ => Exact (L₁,L₂))).card : ℝ) :=
           Finset.sum_le_sum hrow
         _ = _ := by rw [← Finset.mul_sum,hsum]
  have hZhalf : (S.card : ℝ)*((D : ℝ)*(D : ℝ)) ≤ 2*(Z.card : ℝ) := by
    have hh := Finset.sum_le_sum hhalf
    rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hh
    have hc : (∑ B ∈ S, (((T B).filter Exact).card : ℝ)) = (Z.card : ℝ) := by
      have hc := hcount (fun _ => True)
      simpa only [and_true,Finset.filter_true,Nat.cast_sum] using
        congrArg (Nat.cast : ℕ → ℝ) hc
    rwa [hc] at hh
  have hZpos : (0 : ℝ) < Z.card := by
    have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
    have hd : (0 : ℝ) < D := by exact_mod_cast hDpos
    have hh := mul_pos hSpos (mul_pos hd hd)
    linarith
  have hmass : Probability.avgOn S (fun B => finsetProb (T B) (fun p => Exact p ∧ E p)) =
      ((Z.filter E).card : ℝ)/((S.card : ℝ)*((D : ℝ)*(D : ℝ))) := by
    unfold Probability.avgOn
    rw [dite_eq_right (Finset.card_ne_zero.mpr hS)]
    have hpoint (B : Submodule F2 X) (hB : B ∈ S) :
        finsetProb (T B) (fun p => Exact p ∧ E p) =
        (((T B).filter (fun p => Exact p ∧ E p)).card : ℝ)/((D : ℝ)*(D : ℝ)) := by
      rw [finsetProb_eq_card_div,hTcard B hB,Nat.cast_mul]
    rw [Finset.sum_congr rfl hpoint,← Finset.sum_div,← Nat.cast_sum,hcount E]
    ring
  have hmono : Probability.avgOn S (fun B => finsetProb (T B) (fun p => Exact p ∧ E p)) ≤
      Probability.avgOn S (fun B => finsetProb (T B) E) := by
    unfold Probability.avgOn
    rw [dite_eq_right (Finset.card_ne_zero.mpr hS),dite_eq_right (Finset.card_ne_zero.mpr hS)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum (fun B _ => finsetProb_mono _ (fun p _ h => h.2))
  have hdenPos : (0 : ℝ) < (S.card : ℝ)*((D : ℝ)*(D : ℝ)) := by
    exact mul_pos (by exact_mod_cast Finset.card_pos.mpr hS)
      (mul_pos (by exact_mod_cast hDpos) (by exact_mod_cast hDpos))
  change finsetProb Z E ≤ _
  rw [finsetProb_eq_card_div]
  have hratio : ((Z.filter E).card : ℝ)/(Z.card : ℝ) ≤
      2*(((Z.filter E).card : ℝ)/((S.card : ℝ)*((D : ℝ)*(D : ℝ)))) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hZpos hdenPos]
    calc _ ≤ ((Z.filter E).card : ℝ)*(2*(Z.card : ℝ)) :=
           mul_le_mul_of_nonneg_left hZhalf (Nat.cast_nonneg _)
         _ = _ := by ring
  rw [← hmass] at hratio
  exact hratio.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))

omit [Module.Finite F2 X] in
/-- Averaging over `midFinset ℓ B W` (submodules of dimension `ℓ`) is the same as averaging over
`zoom ℓ B W` (the corresponding elements of `GrVertex ℓ X`). -/
theorem avgOn_midFinset_eq_avgOn_zoom (ell : ℕ) (B W : Submodule F2 X)
    (f : Submodule F2 X → ℝ) :
    Probability.avgOn (midFinset ell B W) f =
      Probability.avgOn (zoom ell B W) (fun L => f (L : Submodule F2 X)) := by
  classical
  let e : {L : GrVertex ell X // L ∈ zoom ell B W} ≃
      {L : Submodule F2 X // L ∈ midFinset ell B W} :=
    { toFun := fun L => ⟨L.1,mem_midFinset.mpr
        ⟨(mem_zoom.mp L.2).1,(mem_zoom.mp L.2).2,L.1.2⟩⟩
      invFun := fun L => ⟨⟨L.1,(mem_midFinset.mp L.2).2.2⟩,
        mem_zoom.mpr ⟨(mem_midFinset.mp L.2).1,(mem_midFinset.mp L.2).2.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (avgOn_eq_avgOn_of_equiv e _ _ (fun _ => rfl)).symm

omit [Module.Finite F2 X] in
/-- The probability of `E` under two independent uniform elements of `midFinset ℓ B W` is the
iterated average over `zoom ℓ B W`. -/
theorem finsetProb_pair_midFinset_eq (ell : ℕ) (B W : Submodule F2 X)
    (E : Submodule F2 X × Submodule F2 X → Prop) :
    finsetProb (midFinset ell B W ×ˢ midFinset ell B W) E =
      Probability.avgOn (zoom ell B W) (fun L₁ => Probability.avgOn (zoom ell B W)
        (fun L₂ => if E ((L₁ : Submodule F2 X),(L₂ : Submodule F2 X)) then (1 : ℝ) else 0)) := by
  classical
  let M := midFinset ell B W
  have hh : finsetProb (M ×ˢ M) E =
      Probability.avgOn M (fun L₁ => Probability.avgOn M
        (fun L₂ => if E (L₁,L₂) then (1 : ℝ) else 0)) := by
    by_cases hm : M.card = 0
    · have hMe : M = ∅ := Finset.card_eq_zero.mp hm
      simp [hMe,finsetProb,Probability.avgOn]
    · unfold Probability.avgOn
      rw [dite_eq_right hm]
      simp only [dite_eq_right hm]
      rw [← Finset.sum_div,
        ← Finset.sum_product M M (fun p => if E p then (1 : ℝ) else 0),Finset.sum_boole]
      rw [finsetProb_eq_card_div,Finset.card_product,Nat.cast_mul]
      ring
  rw [hh,avgOn_midFinset_eq_avgOn_zoom]
  congr 1
  funext L₁
  exact avgOn_midFinset_eq_avgOn_zoom ell B W _

omit [Module.Finite F2 X] in
/-- Let `G` be a total assignment on `W` that agrees with the partial table `F` wherever `F` is
defined (`hkeep`). Then the probability, over a uniform `b`-space `B ≤ W` and independent
uniform `L₁, L₂` between `B` and `W`, that `F` is defined at `L₁` and agrees on `L₁ ∩ L₂`
(`TableAgreeOnMeet`), is at most the agreement-test value `agrT G b`. -/
theorem independent_partial_pairs_le_agrT {ell b : ℕ} (W : Submodule F2 X)
    (F : (L : Submodule F2 X) → Option (L →ₗ[F2] F2))
    (G : Assignment ell W)
    (hkeep : ∀ (L : GrVertex ell W) f,
      (F (liftSub W (L : Submodule F2 W))).map
        (fun a => a.comp (Submodule.equivSubtypeMap W (L : Submodule F2 W)).toLinearMap) =
          some f → G L = f) :
    Probability.avgOn (midFinset b (⊥ : Submodule F2 X) W) (fun B =>
      finsetProb (midFinset ell B W ×ˢ midFinset ell B W)
        (fun p => TableAgreeOnMeet F p.1 p.2)) ≤ agrT G b := by
  classical
  have hpoint (B : GrVertex b W) (L₁ L₂ : GrVertex ell W)
      (hB₁ : (B : Submodule F2 W) ≤ (L₁ : Submodule F2 W))
      (hB₂ : (B : Submodule F2 W) ≤ (L₂ : Submodule F2 W))
      (hpass : TableAgreeOnMeet F (liftSub W (L₁ : Submodule F2 W))
        (liftSub W (L₂ : Submodule F2 W))) :
      agreeOn G (B : Submodule F2 W) L₁ L₂ = 1 := by
    obtain ⟨f₁,hf₁⟩ := Option.ne_none_iff_exists'.mp hpass.2
    cases hf₂ : F (liftSub W (L₂ : Submodule F2 W)) with
    | none => simp [TableAgreeOnMeet,hf₁,hf₂] at hpass
    | some f₂ =>
      have hmeet := hpass.1
      rw [hf₁,hf₂,Option.map_some,Option.map_some,Option.some.injEq] at hmeet
      have hG₁ := hkeep L₁ _ (by rw [hf₁,Option.map_some])
      have hG₂ := hkeep L₂ _ (by rw [hf₂,Option.map_some])
      rw [agreeOn_eq_one_iff _ hB₁ hB₂,hG₁,hG₂]
      ext x
      have hx₁ : ((x : W) : X) ∈ liftSub W (L₁ : Submodule F2 W) :=
        mem_liftSub (⟨(x : W),hB₁ x.2⟩ : (L₁ : Submodule F2 W))
      have hx₂ : ((x : W) : X) ∈ liftSub W (L₂ : Submodule F2 W) :=
        mem_liftSub (⟨(x : W),hB₂ x.2⟩ : (L₂ : Submodule F2 W))
      exact congrArg (fun f => f ⟨((x : W) : X),⟨hx₁,hx₂⟩⟩) hmeet
  have hmono (S : Finset (GrVertex ell W)) {f g : GrVertex ell W → ℝ}
      (h : ∀ x ∈ S, f x ≤ g x) : Probability.avgOn S f ≤ Probability.avgOn S g := by
    unfold Probability.avgOn
    split
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)
  rw [avgOn_midFinset_eq_avgOn_zoom,
    ← avg_eq_avgOn_of_equiv (windowGrEquivZoom (ell := b) W)]
  unfold agrT
  apply Probability.avg_le_avg
  intro B
  rw [finsetProb_pair_midFinset_eq]
  have hreindex :
      Probability.avgOn (zoom ell (B : Submodule F2 W) ⊤) (fun L₁ =>
        Probability.avgOn (zoom ell (B : Submodule F2 W) ⊤) (fun L₂ =>
          if TableAgreeOnMeet F (liftSub W (L₁ : Submodule F2 W))
            (liftSub W (L₂ : Submodule F2 W)) then (1 : ℝ) else 0)) =
      Probability.avgOn (zoom ell ((windowPush W B).1 : Submodule F2 X) W) (fun L₁ =>
        Probability.avgOn (zoom ell ((windowPush W B).1 : Submodule F2 X) W) (fun L₂ =>
          if TableAgreeOnMeet F (L₁ : Submodule F2 X) (L₂ : Submodule F2 X)
            then (1 : ℝ) else 0)) := by
    refine avgOn_eq_avgOn_of_equiv (windowZoomEquivFinset W B) _ _ ?_
    intro L₁
    refine avgOn_eq_avgOn_of_equiv (windowZoomEquivFinset W B) _ _ ?_
    intro L₂
    rfl
  refine (le_of_eq hreindex.symm).trans ?_
  apply hmono
  intro L₁ hL₁
  apply hmono
  intro L₂ hL₂
  split
  · rename_i hp
    rw [hpoint B L₁ L₂ (mem_zoom.mp hL₁).1 (mem_zoom.mp hL₂).1 hp]
  · exact agreeOn_nonneg G _ _ _

omit [Module.Finite F2 X] in
/-- Lifting along `A.subtype` identifies the window between `Q` and `W` computed inside `A` with
the same window computed in the ambient space, when `Q, W ≤ A`. -/
theorem midFinset_comap_image (ell : ℕ) (A Q W : Submodule F2 X)
    (hQA : Q ≤ A) (hWA : W ≤ A) :
    (midFinset ell (Submodule.comap A.subtype Q) (Submodule.comap A.subtype W)).image
        (liftSub A) = midFinset ell Q W := by
  classical
  have hQmap : liftSub A (Submodule.comap A.subtype Q) = Q :=
    Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
  ext L
  constructor
  · intro hL
    obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hQM,hMW,hMd⟩ := mem_midFinset.mp hM
    refine mem_midFinset.mpr ⟨?_,?_,?_⟩
    · rw [← hQmap]
      exact Submodule.map_mono hQM
    · exact Submodule.map_le_iff_le_comap.mpr hMW
    · rw [finrank_liftSub]
      exact hMd
  · intro hL
    obtain ⟨hQL,hLW,hLd⟩ := mem_midFinset.mp hL
    have hLA : L ≤ A := hLW.trans hWA
    refine Finset.mem_image.mpr ⟨Submodule.comap A.subtype L,
      mem_midFinset.mpr ⟨Submodule.comap_mono hQL,Submodule.comap_mono hLW,?_⟩,?_⟩
    · rw [(Submodule.comapSubtypeEquivOfLe hLA).finrank_eq]
      exact hLd
    · exact Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])

end
end Hardness.FourToOne.Inner
