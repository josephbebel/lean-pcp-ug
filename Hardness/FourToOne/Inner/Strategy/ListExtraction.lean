import Hardness.FourToOne.Inner.Strategy.ClassErasure

set_option synthInstance.maxSize 4000

/-!
# Off-list control and petal extraction at the parameters of Condition 3.9

Two steps of the list-decoding argument of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a
proof of the 2-to-1 Games Conjecture?", with explicit constants, as needed for the list-size
bound of Claim 6.58 of TR26-179 ("On the Hardness of 4-to-1 Games with Perfect Completeness"):

* `offListAgreement_le_explicit`: the agreement of a table on pairs of subspaces that are both
  off the `β`-list is at most `10β^{1/3}`, as soon as `2^{-⌊ℓ/10⌋} ≤ β²/10⁷`;
* `exists_petal_eq_resLE_betaOf`: if the list of a zoom-out `W` is small, a good event of large
  mass forces one petal's function to be the restriction of a list member.

`betaOf_smallIntersection_budget` checks the smallness hypothesis at every list threshold
`betaOf τ i`, `1 ≤ i ≤ 2q₀`, and every dimension `ℓ₁ - q` with `q ≤ q₀`, from Condition 3.9
alone. The sunflower and counting argument is in
`Hardness.FourToOne.Inner.Strategy.ListBounds`.
-/

namespace Hardness.FourToOne.Inner

open Boolean Grassmann UniqueGames.DKKMS
open scoped BigOperators Classical
noncomputable section

/-- The off-list estimate of DKKMS with explicit constants: if `ℓ ≥ 20`, `0 < β ≤ 1`,
`2^{-⌊ℓ/10⌋} ≤ β²/10⁷` and `dim X ≥ 2ℓ`, then `offListAgreement F β ⌊ℓ/10⌋ ≤ 10β^{1/3}`.

The table is first redefined on the on-list spaces so that every global function agrees with the
new table on at most a `β/3` fraction of them (`UniqueGames.KMS.exists_offBstar_table`). If the
off-list agreement were larger, the Khot–Minzer–Safra agreement theorem
(`UniqueGames.KMS.exists_global_agreement_of_excess`) would give a global function agreeing too
often with the new table on the off-list spaces, contradicting `starAgreement_lt`. -/
theorem offListAgreement_le_explicit
    {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X] [Module.Finite F2 X]
    (ell : ℕ) (hell : 20 ≤ ell) (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hsmall : 1 / (2 : ℝ) ^ (ell / 10) ≤ β ^ 2 / 10 ^ 7)
    (hdim : 2 * ell ≤ Module.finrank F2 X) (F : Assignment ell X) :
    offListAgreement F β (ell / 10) ≤ 10 * β ^ ((1 : ℝ) / 3) := by
  classical
  let S := (Finset.univ : Finset (GrVertex ell X)).filter (OffList F β)
  have hb2 : β ^ 2 ≤ β := by nlinarith
  have hmass : (10 : ℝ) ^ 7 ≤ (2 : ℝ) ^ (ell / 10) * β ^ 2 := by
    have hh := (div_le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (ell / 10))
      (by norm_num : 0 < (10 : ℝ) ^ 7)).mp hsmall
    nlinarith
  have hpow : (2 : ℝ) ^ (ell / 10) ≤ 2 ^ ell :=
    pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)
  have hprod := mul_le_mul hpow hb2 (by positivity : 0 ≤ β ^ 2) (by positivity)
  have hcal : 12 ≤ (2 : ℝ) ^ ell * (β / 3) := by nlinarith
  obtain ⟨F',hFeq,hFsmall⟩ := UniqueGames.KMS.exists_offBstar_table
    (t := ell) (by omega) hdim (by positivity : 0 < β / 3) hcal F S
  have heq : ∀ L : GrVertex ell X, OffList F β L → F' L = F L := by
    intro L hL
    exact hFeq L (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL⟩)
  have hnon (g : X →ₗ[F2] F2) : nonStarAgreement F β F' g ≤ β / 3 := by
    simpa only [nonStarAgreement,S,Finset.mem_filter,Finset.mem_univ,true_and] using hFsmall g
  let δ : ℝ := 10 * β ^ ((1 : ℝ) / 3)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  by_contra hcon
  push Not at hcon
  have hagr : δ ≤ agrT F' (ell / 10) :=
    hcon.le.trans (offListAgreement_le_agrT_of_offList_eq F F' β _ heq)
  obtain ⟨A,hA⟩ := exists_ellVsTAssignment_value_ge_agrT F'
    (Nat.div_le_self ell 10) (by omega)
  have hvalue : δ ≤ UniqueGames.KMS.ellVsTValue F' A := hagr.trans hA
  have hδ1 : δ ≤ 1 := hvalue.trans (UniqueGames.KMS.ellVsTValue_le_one F' A)
  have hβpow : β ^ 2 ≤ (β ^ ((1 : ℝ) / 3)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast _ 4,← Real.rpow_mul hβ.le,← Real.rpow_natCast β 2]
    exact Real.rpow_le_rpow_of_exponent_ge hβ hβ1 (by norm_num)
  have hδpow : β ^ 2 ≤ δ ^ 4 := by
    dsimp [δ]
    rw [mul_pow]
    nlinarith [pow_nonneg (by positivity : 0 ≤ β ^ ((1 : ℝ) / 3)) 4]
  have hsmallδ : 1 / (2 : ℝ) ^ (ell / 10) ≤ δ ^ 4 / 10 ^ 7 := by linarith
  have hu0 : (0 : ℝ) < 1 / 2 ^ (ell / 10) := by positivity
  have hcalδ := UniqueGames.KMS.calibration_of_small hδ hδ1 hu0 hsmallδ
  have hcube : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hd4 : δ ^ 4 ≤ δ := by nlinarith
  have hu100 : 1 / (2 : ℝ) ^ (ell / 10) ≤ δ / 100 := by linarith
  have heps : 0 < δ - 1 / (2 : ℝ) ^ (ell / 10) := by linarith
  have hgap : (2 : ℝ) ^ (3 * (ell / 10)) / 2 ^ ell ≤
      (δ - 1 / (2 : ℝ) ^ (ell / 10)) ^ 4 / 10 ^ 6 := by
    apply le_trans ?_ hcalδ
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨g,hg⟩ := UniqueGames.KMS.exists_global_agreement_of_excess
    (t := ell / 10) (ell := ell) (by omega) (by omega) (by omega) F' A heps
    hcalδ hgap (by linarith)
  have htarget := UniqueGames.KMS.cube_target_of_small hδ hu100
  have hglobal : δ ^ 3 / 300 ≤ globalAgreement F' g := htarget.trans hg
  dsimp only [δ] at hglobal
  rw [cube_cbrt_bound hβ.le,globalAgreement_eq_star_add_nonStar F β F' g] at hglobal
  have hstar := starAgreement_lt F hβ F' g heq
  have hn := hnon g
  linarith

/-- Under Condition 3.9, for `1 ≤ i ≤ 2q₀` and `q ≤ q₀`,
`2^{-⌊(ℓ₁ - q)/10⌋} ≤ (betaOf τ i)²/10⁷`: the smallness hypothesis of
`offListAgreement_le_explicit` holds in dimension `ℓ₁ - q` at every positive-codimension list
threshold. -/
theorem betaOf_smallIntersection_budget {C : ℝ} (P : Condition39 C)
    (i q : ℕ) (hi : 1 ≤ i) (hir : i ≤ 2 * P.q₀) (hq : q ≤ P.q₀) :
    1 / (2 : ℝ) ^ ((P.ell₁ - q) / 10) ≤ betaOf P.τ i ^ 2 / 10 ^ 7 := by
  have hτpos : 0 < P.τ i := P.τ_pos i hir
  have hτ0pos : 0 < P.τ 0 := P.τ_pos 0 (by omega)
  have hmono : ∀ j, i ≤ j → j ≤ 2 * P.q₀ → P.τ i ≤ P.τ j := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; rfl
    | succ j hj ih =>
      intro hjr
      exact (ih (by omega)).trans (by simpa using P.τ_mono (i := j + 1) (by omega) hjr)
  have htau : P.τ i ≤ Real.exp (-1) := by
    apply (hmono _ hir le_rfl).trans
    apply P.τ_top_le.trans
    apply Real.exp_le_exp.mpr
    have hp : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ C :=
      Real.one_le_rpow (by exact_mod_cast P.q₀_pos) P.C_pos.le
    linarith
  have hτhalf : P.τ i ≤ 1 / 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) he
    rw [Real.exp_neg] at htau
    simpa only [one_div] using htau.trans hinv
  let L := Real.logb 2 (1 / P.τ i)
  have hL : 1 ≤ L := by
    have ht : (2 : ℝ) ≤ 1 / P.τ i := (le_div_iff₀ hτpos).mpr (by linarith)
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) ht
    simpa [L] using hh
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hτ0pow : P.τ 0 ≤ P.τ i ^ C := by
    have hs := (P.τ_zero_le (i := i - 1) (by omega)).trans (P.τ_rec i hi hir)
    have hci : C⁻¹ ≤ 1 := by
      rw [inv_le_one₀ P.C_pos]
      exact P.one_le_C
    exact hs.trans (mul_le_of_le_one_left (Real.rpow_nonneg hτpos.le C) hci)
  have hlog := Real.log_le_log hτ0pos hτ0pow
  rw [Real.log_rpow hτpos] at hlog
  have hL0 : C * L ≤ Real.logb 2 (1 / P.τ 0) := by
    dsimp [L]
    rw [Real.logb,Real.logb,one_div,one_div,Real.log_inv,Real.log_inv]
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hlog2]
    linarith
  have h1600 : (1600 : ℝ) * L ≤ P.ell₁ := by
    have hc2 : (1600 : ℝ) ≤ C * C := by nlinarith [P.hC]
    have hh := mul_le_mul_of_nonneg_right hc2 (by linarith : 0 ≤ L)
    have hg := mul_le_mul_of_nonneg_left hL0 P.C_pos.le
    nlinarith [P.ell₁_ge]
  have h40q : (40 : ℝ) * q ≤ P.ell₁ := by
    have hqR : (q : ℝ) ≤ P.q₀ := by exact_mod_cast hq
    nlinarith [C_mul_q₀_le_ell₁ P,P.hC,(Nat.cast_nonneg P.q₀ : (0 : ℝ) ≤ P.q₀)]
  have hqell : q ≤ P.ell₁ := hq.trans (q₀_le_ell₁ P)
  have hfloor : P.ell₁ ≤ 10 * ((P.ell₁ - q) / 10) + q + 9 := by omega
  have hfloorR : (P.ell₁ : ℝ) ≤ 10 * (((P.ell₁ - q) / 10 : ℕ) : ℝ) + q + 9 := by
    exact_mod_cast hfloor
  have h128 : 128 * L ≤ (((P.ell₁ - q) / 10 : ℕ) : ℝ) := by nlinarith
  have hpow : (1 / P.τ i) ^ 128 ≤ (2 : ℝ) ^ ((P.ell₁ - q) / 10) := by
    have hr : 1 / P.τ i ≤ (2 : ℝ) ^ ((((P.ell₁ - q) / 10 : ℕ) : ℝ) / 128) :=
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp
        (by dsimp [L] at h128; linarith)
    calc (1 / P.τ i) ^ 128 ≤ ((2 : ℝ) ^ ((((P.ell₁ - q) / 10 : ℕ) : ℝ) / 128)) ^ (128 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hr _
      _ = _ := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) ((P.ell₁ - q) / 10)]
        congr 1
        ring
  have hsmall : 1 / (2 : ℝ) ^ ((P.ell₁ - q) / 10) ≤ P.τ i ^ 128 := by
    rw [one_div_pow] at hpow
    have hh := (div_le_iff₀ (by positivity : 0 < P.τ i ^ 128)).mp hpow
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ ((P.ell₁ - q) / 10))).mpr
    simpa [mul_comm] using hh
  have h104 : P.τ i ^ 104 ≤ ((9 * (99 / 6400 : ℝ) / 100) ^ 3) ^ 2 / 10 ^ 7 := by
    calc P.τ i ^ 104 ≤ (1 / 2 : ℝ) ^ 104 := pow_le_pow_left₀ hτpos.le hτhalf _
      _ ≤ _ := by norm_num
  calc _ ≤ P.τ i ^ 128 := hsmall
    _ = P.τ i ^ 24 * P.τ i ^ 104 := by rw [← pow_add]
    _ ≤ P.τ i ^ 24 * (((9 * (99 / 6400 : ℝ) / 100) ^ 3) ^ 2 / 10 ^ 7) :=
      mul_le_mul_of_nonneg_left h104 (by positivity)
    _ = betaOf P.τ i ^ 2 / 10 ^ 7 := by dsimp [betaOf,betaVal]; ring

/-- The on-list half of the good event. Under the hypotheses of `offListAgreement_le_explicit`,
let `G` be a set of flag triples `(L'', L₁, L₂)` in a zoom-out `W` with `dim W ≥ 2ℓ`, on which `F`
agrees, of mass at least `δ`. Then the triples of `G` whose first top subspace `L₁` is on the
`β`-list of `W`, or those whose second top subspace `L₂` is, have mass at least
`(δ - 10β^{1/3})/2`. -/
theorem exists_onList_side_explicit
    {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X] [Module.Finite F2 X]
    (ell : ℕ) (hell : 20 ≤ ell) (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hsmall : 1 / (2 : ℝ) ^ (ell / 10) ≤ β ^ 2 / 10 ^ 7)
    (W : Submodule F2 X) (hW : 2 * ell ≤ Module.finrank F2 W)
    (F : Assignment ell X)
    (G : Finset (GrVertex (ell / 10) X × GrVertex ell X × GrVertex ell X)) (δ : ℝ)
    (hG : ∀ t ∈ G, t ∈ flagTriples (ell / 10) ell W ∧ AgreeAt F t.1 t.2.1 t.2.2)
    (hδ : δ ≤ prob (flagWeight (ell / 10) ell W) G) :
    (δ - 10 * β ^ ((1 : ℝ) / 3)) / 2 ≤
        prob (flagWeight (ell / 10) ell W) (G.filter fun t => ¬ OffListOn F β W t.2.1) ∨
      (δ - 10 * β ^ ((1 : ℝ) / 3)) / 2 ≤
        prob (flagWeight (ell / 10) ell W) (G.filter fun t => ¬ OffListOn F β W t.2.2) := by
  classical
  refine exists_side_of_filter (flagWeight_nonneg _ _ _) G _ _ hδ ?_
  have hcap : prob (flagWeight (ell / 10) ell W)
      (G.filter fun t => OffListOn F β W t.2.1 ∧ OffListOn F β W t.2.2)
        ≤ offListAgreementOn F β (ell / 10) W := by
    apply prob_le_offListAgreementOn (Nat.div_le_self _ _) (by omega)
    intro t ht
    obtain ⟨htG,hoff⟩ := Finset.mem_filter.mp ht
    exact ⟨(hG t htG).1,hoff.1,hoff.2,(hG t htG).2⟩
  apply hcap.trans
  rw [← offListAgreement_windowRestrict F W β (ell / 10)]
  exact offListAgreement_le_explicit ell hell β hβ hβ1 hsmall hW (windowRestrict F W)

/-- Petal extraction at the thresholds of Condition 3.9. Let `W` be a zoom-out with
`dim W ≥ 2(ℓ₁ - q)`, and `W_j ⊆ W` (`j ∈ I`) petals of codimension `s` in `W` carrying local
functions `g_j`, with good event of mass at least `δ ≥ 10β^{1/3}`, where `β = betaOf τ i`. If the
`β`-list of `W` satisfies
`|list|/2^{ℓ₁-q} < 2^{s(2(ℓ₁-q) - ⌊(ℓ₁-q)/10⌋)}·(δ - 10β^{1/3})/(2|I|)`, then some `g_j` is the
restriction to `W_j` of a member of the list. -/
theorem exists_petal_eq_resLE_betaOf {C : ℝ} (P : Condition39 C)
    (i q : ℕ) (hi : 1 ≤ i) (hir : i ≤ 2 * P.q₀) (hq : q ≤ P.q₀)
    {Y : Type*} [AddCommGroup Y] [Module F2 Y] [Finite Y] [Module.Finite F2 Y]
    (W : Submodule F2 Y) (hW : 2 * (P.ell₁ - q) ≤ Module.finrank F2 W)
    (F : Assignment (P.ell₁ - q) Y)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (Wi : ι → Submodule F2 Y)
    (g : ∀ j, LocalFun (Wi j)) (s : ℕ) (δ : ℝ)
    (hI : I.Nonempty) (hWiW : ∀ j ∈ I, Wi j ≤ W)
    (hcodim : ∀ j ∈ I, Module.finrank F2 (Wi j) + s = Module.finrank F2 W)
    (hdim : ∀ j ∈ I, P.ell₁ - q ≤ Module.finrank F2 (Wi j))
    (hmass : δ ≤ prob (flagWeight ((P.ell₁ - q) / 10) (P.ell₁ - q) W)
      (goodEvent ((P.ell₁ - q) / 10) W I Wi F g))
    (hpos : 0 ≤ δ - 10 * (betaOf P.τ i) ^ ((1 : ℝ) / 3))
    (hbig : ((listFinset F W (betaOf P.τ i)).card : ℝ) / 2 ^ (P.ell₁ - q) <
      2 ^ (s * (2 * (P.ell₁ - q) - (P.ell₁ - q) / 10)) *
        ((δ - 10 * (betaOf P.τ i) ^ ((1 : ℝ) / 3)) / 2 / I.card)) :
    ∃ j ∈ I, ∃ f ∈ listFinset F W (betaOf P.τ i), ∃ h : Wi j ≤ W, g j = resLE h f := by
  classical
  let ell := P.ell₁ - q
  let β := betaOf P.τ i
  have hβ : 0 < β := betaOf_pos (P.τ_pos i hir)
  have hβ1 : β ≤ 1 := by
    apply (betaVal_mono (P.τ_pos i hir).le (P.τ_le_one hir)).trans
    norm_num [betaVal]
  have hell : 20 ≤ ell := by
    have h40q : 40 * P.q₀ ≤ P.ell₁ := by
      have h := C_mul_q₀_le_ell₁ P
      have hR : (40 : ℝ) * P.q₀ ≤ P.ell₁ := by
        nlinarith [P.hC,(Nat.cast_nonneg P.q₀ : (0 : ℝ) ≤ P.q₀)]
      exact_mod_cast hR
    have := P.q₀_pos
    dsimp [ell]
    omega
  have hb : ell / 10 ≤ ell := Nat.div_le_self ell 10
  have hWell : ell ≤ Module.finrank F2 W := by omega
  set X : ℝ := (δ - 10 * β ^ ((1 : ℝ) / 3)) / 2 with hXdef
  have hX0 : 0 ≤ X := by rw [hXdef]; linarith
  -- on-list predicate for the petal `i`
  set Pred : ι → GrVertex ell Y → Prop := fun i L => OnListAt F W (Wi i) (g i) β L with hPdef
  have hP : ∀ i, ∀ L : GrVertex ell Y, Pred i L → (L : Submodule F2 Y) ≤ Wi i := fun i L h => h.le
  -- one of the two top subspaces of a good flag is on the list, on a set of mass `X`
  have hsplit := exists_onList_side_explicit ell hell β hβ hβ1
    (betaOf_smallIntersection_budget P i q hi hir hq) W hW F
    (goodEvent (ell / 10) W I Wi F g) δ (fun t ht => goodEvent_agreeAt ht) hmass
  -- in either case, averaging over the petals finds one on which the list is hit
  have hkey : ∀ (A : ι → Finset (GrVertex (ell / 10) Y × GrVertex ell Y × GrVertex ell Y)),
      (I : Set ι).PairwiseDisjoint A →
      (∀ i ∈ I, ∀ t ∈ A i, t ∈ flagTriples (ell / 10) ell (Wi i) ∧ Pred i t.2.1) →
      X ≤ prob (flagWeight (ell / 10) ell W) (I.biUnion A) →
      ∃ i ∈ I, ∃ f ∈ listFinset F W β, ∃ h : Wi i ≤ W, g i = resLE h f := by
    intro A hdisj hA hXle
    obtain ⟨i, hiI, hi⟩ := exists_index_le_avgOn_petal_flag (c := s) hb I hI Wi hWiW hcodim
      hdim Pred A hdisj hA hX0 hXle
    obtain ⟨f, hf, hgi⟩ := exists_eq_resLE_of_onListAt (hWiW i hiI) (lt_of_lt_of_le hbig hi)
    exact ⟨i, hiI, f, hf, hWiW i hiI, hgi⟩
  have hkey' : ∀ (A : ι → Finset (GrVertex (ell / 10) Y × GrVertex ell Y × GrVertex ell Y)),
      (I : Set ι).PairwiseDisjoint A →
      (∀ i ∈ I, ∀ t ∈ A i, t ∈ flagTriples (ell / 10) ell (Wi i) ∧ Pred i t.2.2) →
      X ≤ prob (flagWeight (ell / 10) ell W) (I.biUnion A) →
      ∃ i ∈ I, ∃ f ∈ listFinset F W β, ∃ h : Wi i ≤ W, g i = resLE h f := by
    intro A hdisj hA hXle
    obtain ⟨i, hiI, hi⟩ := exists_index_le_avgOn_petal_flag_snd (c := s) hb I hI Wi hWiW hcodim
      hdim Pred A hdisj hA hX0 hXle
    obtain ⟨f, hf, hgi⟩ := exists_eq_resLE_of_onListAt (hWiW i hiI) (lt_of_lt_of_le hbig hi)
    exact ⟨i, hiI, f, hf, hWiW i hiI, hgi⟩
  rcases hsplit with hL | hL
  · refine hkey (fun i => (UniqueGames.DKKMS.flagAgree (ell / 10) ell W (AgreesWith F (Wi i) (g i))
      ∩ privatePart I (fun i => flagBelow (ell / 10) ell W (Wi i)) i).filter
      fun t => ¬ OffListOn F β W t.2.1) ?_ ?_ ?_
    · exact fun i hi j hj hij => Finset.disjoint_filter_filter
        (goodEvent_pairwiseDisjoint W I Wi F g hi hj hij)
    · intro i hi t ht
      obtain ⟨htp, hoff⟩ := Finset.mem_filter.1 ht
      obtain ⟨htf, hag⟩ := agreesWith_of_mem_goodEvent_piece htp
      obtain ⟨-, -, hag2⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 htp).1
      exact ⟨mem_flagTriples_of_tops_le htf hag.le hag2.le,
        onListAt_of_agreesWith (hWiW i hi) hag hoff⟩
    · rw [← Finset.filter_biUnion]
      exact hL
  · refine hkey' (fun i => (UniqueGames.DKKMS.flagAgree (ell / 10) ell W (AgreesWith F (Wi i) (g i))
      ∩ privatePart I (fun i => flagBelow (ell / 10) ell W (Wi i)) i).filter
      fun t => ¬ OffListOn F β W t.2.2) ?_ ?_ ?_
    · exact fun i hi j hj hij => Finset.disjoint_filter_filter
        (goodEvent_pairwiseDisjoint W I Wi F g hi hj hij)
    · intro i hi t ht
      obtain ⟨htp, hoff⟩ := Finset.mem_filter.1 ht
      obtain ⟨htf, hag⟩ := agreesWith_of_mem_goodEvent_piece htp
      obtain ⟨-, -, hag2⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 htp).1
      exact ⟨mem_flagTriples_of_tops_le htf hag.le hag2.le,
        onListAt_of_agreesWith (hWiW i hi) hag2 hoff⟩
    · rw [← Finset.filter_biUnion]
      exact hL



end
end Hardness.FourToOne.Inner
