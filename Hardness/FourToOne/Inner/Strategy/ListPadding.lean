import Hardness.FourToOne.Inner.Covering

set_option synthInstance.maxSize 4000

/-!
# Nil-padding with small agreement excess

Part of the list-size bound used in Claim 6.58 of TR26-179 ("On the Hardness of 4-to-1 Games with
Perfect Completeness"). A partial table `F` is completed to a total table `F₀` by filling each
`nil` entry from a fixed total table `D` whose agreement with every pair is small in every window
`Zoom[Q, W]` of bounded codimension. Such a `D` exists by counting: a binomial tail bound for each
pair and a union bound over the pairs (`exists_table_small_zoom_agreement_exp`). Then `F₀` agrees
with every pair at most `ε` more often than `F` does (`exists_nilPadding_small_excess_exp`).

Under Condition 3.9 this holds on an Alice-packet space with `ε = τ₀¹²/(2·10⁹)`, for every
zoom-in of dimension at most `q₀` and every window of codimension at most `2q₀`
(`Inner.exists_intrinsic_nilPadding_small_excess`). The list-size bound itself is in
`Hardness.FourToOne.Inner.Strategy.ListBounds`.
-/

namespace Hardness.FourToOne

open scoped BigOperators Classical
open Boolean Grassmann UniqueGames.DKKMS
noncomputable section

/-- If `q + w + 4 ≤ ℓ`, `12 ≤ 2^ℓ·ε`, `dim Q = q` and `dim V ≥ (w + 4)(w + ℓ) + 1`, there is a total
table `D` on the `ℓ`-dimensional subspaces of `V` that agrees with each pair `p` with
`codim p.W ≤ w` and `Q ≤ p.W` on at most an `ε` fraction of `Zoom[Q, p.W]`. -/
theorem exists_table_small_zoom_agreement_exp (q w ell : ℕ) (ε : ℝ)
    (hqw : q + w + 4 ≤ ell) (hcal : 12 ≤ (2 : ℝ) ^ ell * ε)
    (V : Type*) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
    (Q : Submodule F2 V) (hQ : Module.finrank F2 Q = q)
    (hdim : (w + 4) * (w + ell) + 1 ≤ Module.finrank F2 V) :
    ∃ D : Assignment ell V, ∀ p : Pair V, submoduleCodim p.W ≤ w → Q ≤ p.W →
      (((zoom ell Q p.W).filter fun N => agreesWith D p N = 1).card : ℝ)
        ≤ ε * (zoom ell Q p.W).card := by
  classical
  by_cases hε1 : 1 ≤ ε
  · refine ⟨fun _ => 0, fun p _ _ => ?_⟩
    have hc : (((zoom ell Q p.W).filter fun N => agreesWith (fun _ => 0) p N = 1).card : ℝ)
        ≤ ((zoom ell Q p.W).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    have hm : (0 : ℝ) ≤ ((zoom ell Q p.W).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (GrVertex ell V) := Fintype.ofFinite _
  let _ (N : GrVertex ell V) : Fintype (VertexFun N) := Fintype.ofFinite _
  let _ : Fintype (Assignment ell V) := by
    unfold Assignment
    infer_instance
  set d := Module.finrank F2 V with hd
  let T := (Finset.univ : Finset (Pair V)).filter fun p =>
    submoduleCodim p.W ≤ w ∧ Q ≤ p.W
  let A := (ell - q) * (d - w - ell)
  let L := d * (w + 2) + 1
  let target : Pair V → ∀ N : GrVertex ell V, VertexFun N := fun p N =>
    if h : (N : Submodule F2 V) ≤ p.W then resLE h p.g else 0
  let denom : ℕ := ⌈ε⁻¹⌉₊
  let k : Pair V → ℕ := fun p => (zoom ell Q p.W).card / denom + 1
  let bad : Pair V → Finset (Assignment ell V) := fun p =>
    Finset.univ.filter fun D =>
      k p ≤ ((zoom ell Q p.W).filter fun N => D N = target p N).card
  set Tot := Fintype.card (Assignment ell V) with hTot
  have hTotpos : 0 < Tot := Fintype.card_pos_iff.2 ⟨fun _ => 0⟩
  have hellpos : 0 < ell := by omega
  have hellR : (0 : ℝ) < (ell : ℝ) := by exact_mod_cast hellpos
  have hεpos : 0 < ε := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (2 : ℝ) ^ ell) (le_of_not_gt hn)
    linarith
  have hdpos : 0 < denom := Nat.ceil_pos.mpr (inv_pos.mpr hεpos)
  have hdR : (0 : ℝ) < denom := by exact_mod_cast hdpos
  have hdinv : ε⁻¹ ≤ (denom : ℝ) := Nat.le_ceil _
  have hdupper : (denom : ℝ) ≤ ε⁻¹ + 1 := (Nat.ceil_lt_add_one (inv_pos.mpr hεpos).le).le
  have hεD : 1 ≤ ε * (denom : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hdinv hεpos.le
    rwa [mul_inv_cancel₀ hεpos.ne'] at hh
  have hεDupper : ε * (denom : ℝ) ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_left hdupper hεpos.le
    rw [mul_add, mul_inv_cancel₀ hεpos.ne', mul_one] at hh
    linarith
  have h6d : (6 : ℝ) * denom ≤ (2 : ℝ) ^ ell := by nlinarith
  have hpow : (2 : ℝ) ^ ell = 2 * (2 : ℝ) ^ (ell - 1) := by
    calc _ = (2 : ℝ) ^ ((ell - 1) + 1) := by congr 1; omega
         _ = _ := by rw [pow_succ]; ring
  have h3d : 3 * denom ≤ 2 ^ (ell - 1) := by
    exact_mod_cast (show (3 : ℝ) * denom ≤ (2 : ℝ) ^ (ell - 1) by linarith)
  have hdPow : denom ≤ 2 ^ ell := by
    have hh : 2 ^ (ell - 1) ≤ 2 ^ ell := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hmulge : w + ell ≤ (w + 3) * (w + ell) := Nat.le_mul_of_pos_left _ (by omega)
  have hs : w + 4 ≤ ell - q := by omega
  have he : (w + 3) * (w + ell) + 1 ≤ d - w - ell := by
    have h1 : (w + 4) * (w + ell) = (w + 3) * (w + ell) + (w + ell) := by ring
    omega
  have hexp : d * (w + 3) < A := by
    have hd' : d = w + ell + (d - w - ell) := by omega
    calc d * (w + 3) = (w + ell + (d - w - ell)) * (w + 3) := by rw [← hd']
      _ = (w + 3) * (w + ell) + (w + 3) * (d - w - ell) := by ring
      _ < ((w + 3) * (w + ell) + 1) + (w + 3) * (d - w - ell) := by omega
      _ ≤ (d - w - ell) + (w + 3) * (d - w - ell) := by omega
      _ = (w + 4) * (d - w - ell) := by ring
      _ ≤ (ell - q) * (d - w - ell) := Nat.mul_le_mul_right _ hs
  have hexp' : ell + d * (w + 2) ≤ A := by
    have hde : ell ≤ d := by omega
    have hh : d * (w + 3) = d * (w + 2) + d := by ring
    omega
  have hrank : w + 1 ≤ d := by omega
  have hTcard : T.card ≤ 2 ^ (d * (w + 2)) := by
    refine le_trans (Finset.card_le_card ?_) (card_pairs_codim_le w hrank)
    intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2.1⟩
  have hTL : T.card < 2 ^ L := by
    exact hTcard.trans_lt (Nat.pow_lt_pow_right (by omega) (by dsimp [L]; omega))
  have hbad : ∀ p ∈ T, (bad p).card * 2 ^ L ≤ Tot := by
    intro p hp
    obtain ⟨hpcod, hpQ⟩ := (Finset.mem_filter.1 hp).2
    set m := (zoom ell Q p.W).card with hm_def
    have heq := finrank_eq_of_submoduleCodim (W := p.W) (i := submoduleCodim p.W) rfl
    have hdimW : d - w ≤ Module.finrank F2 p.W := by omega
    have hellW : ell ≤ Module.finrank F2 p.W := by omega
    have hm : 2 ^ A ≤ m := by
      have hcard : m = grCard (Module.finrank F2 p.W - q) (ell - q) :=
        card_zoom_eq_grCard hpQ hQ (by omega)
      have hgr := pow_le_grCard (ell - q) (Module.finrank F2 p.W - q) (by omega)
      have hexp2 : A ≤ (ell - q) * (Module.finrank F2 p.W - q - (ell - q)) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [hcard]
      exact le_trans (Nat.pow_le_pow_right (by omega) hexp2) hgr
    have hdn : denom * (d * (w + 2)) ≤ m := by
      calc denom * (d * (w + 2)) ≤ 2 ^ ell * 2 ^ (d * (w + 2)) :=
          Nat.mul_le_mul hdPow (show d * (w + 2) ≤ 2 ^ (d * (w + 2)) from Nat.lt_two_pow_self.le)
        _ = 2 ^ (ell + d * (w + 2)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) hexp'
        _ ≤ m := hm
    have hkle : L ≤ k p := by
      have hh : d * (w + 2) ≤ m / denom :=
        (Nat.le_div_iff_mul_le hdpos).2 (by simpa [mul_comm] using hdn)
      dsimp only [L, k]
      rw [← hm_def]
      omega
    have hb0 := card_agree_ge_assignment_le (zoom ell Q p.W) (target p) (k p)
    have hcardTot : Fintype.card ((N : GrVertex ell V) → VertexFun N) = Tot := by
      rw [hTot]
      exact Fintype.card_congr (Equiv.refl _)
    rw [hcardTot] at hb0
    change (bad p).card * (2 ^ ell) ^ k p ≤ m.choose (k p) * Tot at hb0
    have hchoose : m.choose (k p) ≤ (2 ^ (ell - 1)) ^ k p := by
      have hh := choose_div_add_one_le m denom (by omega)
      exact hh.trans (Nat.pow_le_pow_left h3d _)
    have hb1 : (bad p).card * 2 ^ (ell * k p) ≤ 2 ^ ((ell - 1) * k p) * Tot := by
      rw [pow_mul]
      exact hb0.trans (Nat.mul_le_mul_right Tot (by simpa [pow_mul] using hchoose))
    have hex : ell * k p = k p + (ell - 1) * k p := by
      have hh : ell = 1 + (ell - 1) := by omega
      calc ell * k p = (1 + (ell - 1)) * k p := by rw [← hh]
           _ = _ := by ring
    rw [hex, pow_add] at hb1
    have hb2 : (bad p).card * 2 ^ k p ≤ Tot := by
      have hcancel : (bad p).card * 2 ^ k p * 2 ^ ((ell - 1) * k p)
          ≤ Tot * 2 ^ ((ell - 1) * k p) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hb1
      exact Nat.le_of_mul_le_mul_right hcancel (by positivity)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hkle)).trans hb2
  have hsum : (∑ p ∈ T, (bad p).card) * 2 ^ L ≤ T.card * Tot := by
    rw [Finset.sum_mul]
    calc ∑ p ∈ T, (bad p).card * 2 ^ L
        ≤ ∑ _p ∈ T, Tot := Finset.sum_le_sum fun p hp => hbad p hp
      _ = T.card * Tot := by rw [Finset.sum_const, smul_eq_mul]
  have hunion : (T.biUnion bad).card < Tot := by
    have hcard := Finset.card_biUnion_le (s := T) (t := bad)
    have hstrict : (∑ p ∈ T, (bad p).card) < Tot := by
      have hmul : (∑ p ∈ T, (bad p).card) * 2 ^ L < Tot * 2 ^ L := by
        calc (∑ p ∈ T, (bad p).card) * 2 ^ L ≤ T.card * Tot := hsum
          _ < 2 ^ L * Tot := Nat.mul_lt_mul_of_lt_of_le hTL (le_refl Tot) hTotpos
          _ = Tot * 2 ^ L := Nat.mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right hmul
    exact lt_of_le_of_lt hcard hstrict
  have hne : ((T.biUnion bad)ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, ← hTot]
    omega
  obtain ⟨D, hD⟩ := hne
  refine ⟨D, fun p hpcod hpQ => ?_⟩
  have hpT : p ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpcod, hpQ⟩
  have hnotbad : D ∉ bad p := fun hbadD =>
    Finset.mem_compl.1 hD (Finset.mem_biUnion.2 ⟨p, hpT, hbadD⟩)
  have hcount : ((zoom ell Q p.W).filter fun N => D N = target p N).card < k p := by
    by_contra hcon
    push Not at hcon
    exact hnotbad (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩)
  have hcountmul : denom * ((zoom ell Q p.W).filter fun N => D N = target p N).card
      ≤ (zoom ell Q p.W).card := by
    have hh := Nat.mul_le_mul_left denom (Nat.lt_succ_iff.mp hcount)
    exact hh.trans (Nat.mul_div_le _ _)
  have hcR : (denom : ℝ) * (((zoom ell Q p.W).filter fun N => D N = target p N).card : ℝ)
      ≤ ((zoom ell Q p.W).card : ℝ) := by exact_mod_cast hcountmul
  have hreal : (((zoom ell Q p.W).filter fun N => D N = target p N).card : ℝ)
      ≤ ε * (zoom ell Q p.W).card := by
    have hh := mul_le_mul_of_nonneg_left hcR hεpos.le
    have hc0 : (0 : ℝ) ≤ (((zoom ell Q p.W).filter fun N => D N = target p N).card : ℝ) :=
      Nat.cast_nonneg _
    nlinarith
  refine le_trans (le_of_eq ?_) hreal
  apply congrArg (fun S : Finset (GrVertex ell V) => (S.card : ℝ))
  ext N
  simp only [Finset.mem_filter]
  refine and_congr_right fun hN => ?_
  have hNW : (N : Submodule F2 V) ≤ p.W := (mem_zoom.1 hN).2
  simp [agreesWith, hNW, target]
/-- Nil-padding with small excess: under the hypotheses of
`exists_table_small_zoom_agreement_exp`, every partial table `F` has a nil-padding `F₀` such that
for every pair `p` with `codim p.W ≤ w`, the agreement of `F₀` with `p` in `Zoom[Q, p.W]` exceeds
that of `F` by at most `ε`. -/
theorem exists_nilPadding_small_excess_exp
    (q w ell : ℕ) (ε : ℝ)
    (hqw : q + w + 4 ≤ ell) (hcal : 12 ≤ (2 : ℝ) ^ ell * ε)
    (V : Type*) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
    (Q : Submodule F2 V) (hQ : Module.finrank F2 Q = q)
    (hdim : (w + 4) * (w + ell) + 1 ≤ Module.finrank F2 V)
    (F : PartialAssignment V ell) :
    ∃ F₀ : Assignment ell V, IsNilPadding F₀ F ∧
      ∀ p : Pair V, submoduleCodim p.W ≤ w →
        zoomProb ell Q p.W (AgreesWithPair (PartialAssignment.ofTotal F₀) p)
          ≤ zoomProb ell Q p.W (AgreesWithPair F p) + ε := by
  classical
  have hε : 0 < ε := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (2 : ℝ) ^ ell) (le_of_not_gt hn)
    linarith
  obtain ⟨D, hD⟩ := exists_table_small_zoom_agreement_exp q w ell ε hqw hcal V Q hQ hdim
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Assignment ell V, ∀ L, F₀ L = (F L).getD (D L) :=
    ⟨fun L => (F L).getD (D L), fun _ => rfl⟩
  refine ⟨F₀, fun L f hLf => by rw [hF₀, hLf]; rfl, ?_⟩
  intro p hpcod
  -- `S₀`, `S₁`: agreements of `F` and `F₀` in the window; `S₂`: agreements of the filler `D`
  set Z := zoom ell (Q : Submodule F2 V) p.W with hZ
  set S₀ := Z.filter (AgreesWithPair F p) with hS₀def
  set S₁ := Z.filter (AgreesWithPair (PartialAssignment.ofTotal F₀) p) with hS₁def
  set S₂ := Z.filter (fun N => agreesWith D p N = 1) with hS₂def
  have hmem₀ : ∀ L, L ∈ S₀ ↔ L ∈ Z ∧ AgreesWithPair F p L := fun L => Finset.mem_filter
  have hmem₁ : ∀ L, L ∈ S₁ ↔
      L ∈ Z ∧ AgreesWithPair (PartialAssignment.ofTotal F₀) p L := fun L => Finset.mem_filter
  rw [zoomProb_eq_card_div ell _ p.W _ S₁ hmem₁, zoomProb_eq_card_div ell _ p.W _ S₀ hmem₀]
  -- the excess is supported on the padded entries, hence on `S₂`
  have hsplit : S₁ ⊆ S₀ ∪ S₂ := by
    intro L hL
    obtain ⟨hLZ, hLW, hval⟩ := (hmem₁ L).1 hL
    have hval' : F₀ L = resLE hLW p.g := Option.some_injective _ hval
    rw [hF₀] at hval'
    rcases hFL : F L with _ | f
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hLZ, ?_⟩)
      rw [hFL] at hval'
      simp only [Option.getD_none] at hval'
      rw [agreesWith, dite_eq_left hLW, ite_eq_left hval']
    · refine Finset.mem_union_left _ ((hmem₀ L).2 ⟨hLZ, hLW, ?_⟩)
      rw [hFL] at hval' ⊢
      exact congrArg Option.some hval'
  have hcards : (S₁.card : ℝ) ≤ (S₀.card : ℝ) + (S₂.card : ℝ) := by
    have := Finset.card_le_card hsplit
    have hun := Finset.card_union_le S₀ S₂
    exact_mod_cast le_trans this hun
  have hsparse : (S₂.card : ℝ) ≤ ε * (Z.card : ℝ) := by
    by_cases hpQ : (Q : Submodule F2 V) ≤ p.W
    · exact hD p hpcod hpQ
    · have hZempty : Z = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun L hL => ?_
        exact hpQ (le_trans (mem_zoom.1 hL).1 (mem_zoom.1 hL).2)
      rw [hS₂def, hZempty]
      simp
  rcases Nat.eq_zero_or_pos Z.card with hc | hc
  · have hS₁0 : S₁.card = 0 := by
      have : S₁ ⊆ Z := Finset.filter_subset _ _
      have := Finset.card_le_card this
      omega
    rw [hc, hS₁0]
    simp only [Nat.cast_zero, div_zero, zero_add]
    exact le_of_lt hε
  · have hcR : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast hc
    rw [div_le_iff₀ hcR, add_mul, div_mul_cancel₀ _ (ne_of_gt hcR)]
    linarith


namespace Inner

/-- Condition 3.9 gives `12 ≤ 2^{ℓ₁ - q₀}·τ₀¹²/(2·10⁹)`, the hypothesis `12 ≤ 2^ℓ·ε` of
`exists_table_small_zoom_agreement_exp` at `ε = τ₀¹²/(2·10⁹)`. -/
theorem nilPadding_budget {C : ℝ} (P : Condition39 C) :
    12 ≤ (2 : ℝ) ^ (P.ell₁ - P.q₀) * (P.τ 0 ^ 12 / 10 ^ 9 / 2) := by
  have hτpos : 0 < P.τ 0 := P.τ_pos 0 (by omega)
  have hτsmall : P.τ 0 ≤ 1 / 40 := by
    have hτ1pos := P.τ_pos 1 (by have := P.q₀_pos; omega)
    have hτ1le := P.τ_le_one (i := 1) (by have := P.q₀_pos; omega)
    have hp : P.τ 1 ^ C ≤ 1 :=
      Real.rpow_le_one hτ1pos.le hτ1le P.C_pos.le
    have hrec := P.τ_rec 1 (by omega) (by have := P.q₀_pos; omega)
    have hc : C⁻¹ ≤ (40 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 40) P.hC
    have hh := mul_le_mul_of_nonneg_left hp (inv_pos.mpr P.C_pos).le
    norm_num only [Nat.sub_self, mul_one] at hrec hh
    linarith
  have hlogpos : 0 ≤ Real.logb 2 (1 / P.τ 0) := by
    apply Real.logb_nonneg (by norm_num)
    exact (one_le_div hτpos).2 (P.τ_le_one (by omega))
  have hqell : P.q₀ ≤ P.ell₁ := q₀_le_ell₁ P
  have hlog : Real.logb 2 (1 / P.τ 0) ≤ ((P.ell₁ - P.q₀ : ℕ) : ℝ) / 39 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 39), Nat.cast_sub hqell]
    have h39log : 40 * Real.logb 2 (1 / P.τ 0) ≤ P.ell₁ := by
      nlinarith [P.ell₁_ge, P.hC]
    have h39q : (40 : ℝ) * P.q₀ ≤ P.ell₁ := by
      nlinarith [C_mul_q₀_le_ell₁ P, P.hC, (Nat.cast_nonneg P.q₀ : (0 : ℝ) ≤ P.q₀)]
    nlinarith
  have hroot : 1 / P.τ 0 ≤ (2 : ℝ) ^ (((P.ell₁ - P.q₀ : ℕ) : ℝ) / 39) :=
    (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).1 hlog
  have hpower : (1 / P.τ 0) ^ 39 ≤ (2 : ℝ) ^ (P.ell₁ - P.q₀) := by
    calc (1 / P.τ 0) ^ 39 ≤ ((2 : ℝ) ^ (((P.ell₁ - P.q₀ : ℕ) : ℝ) / 39)) ^ (39 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hroot _
      _ = (2 : ℝ) ^ (P.ell₁ - P.q₀) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) (P.ell₁ - P.q₀)]
        congr 1
        ring
  rw [one_div_pow, div_le_iff₀ (by positivity : 0 < P.τ 0 ^ 39)] at hpower
  have h27 : P.τ 0 ^ 27 ≤ 1 / (24000000000 : ℝ) := by
    calc P.τ 0 ^ 27 ≤ (1 / 40 : ℝ) ^ 27 := pow_le_pow_left₀ hτpos.le hτsmall _
      _ ≤ _ := by norm_num
  have h39 : P.τ 0 ^ 39 = P.τ 0 ^ 12 * P.τ 0 ^ 27 := by
    rw [← pow_add]
  rw [h39, ← mul_assoc] at hpower
  have hh := mul_le_mul_of_nonneg_left h27
    (by positivity : 0 ≤ (2 : ℝ) ^ (P.ell₁ - P.q₀) * P.τ 0 ^ 12)
  nlinarith

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Nil-padding on an Alice-packet space under Condition 3.9: for a zoom-in `Q` with
`dim Q ≤ q₀`, every partial table `F` on the `ℓ₁`-dimensional subspaces of `𝒱(ℰ)` has a
nil-padding `F₀` whose agreement with each pair `p` with `codim p.W ≤ 2q₀` in `Zoom[Q, p.W]`
exceeds that of `F` by at most `τ₀¹²/(2·10⁹)`. -/
theorem exists_intrinsic_nilPadding_small_excess {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} (pa : AlicePacket3 H P.k P.t)
    (Q : Submodule F2 (alicePacketSpace pa))
    (hQ : Module.finrank F2 Q ≤ P.q₀)
    (F : PartialAssignment (alicePacketSpace pa) P.ell₁) :
    ∃ F₀ : Assignment P.ell₁ (alicePacketSpace pa), IsNilPadding F₀ F ∧
      ∀ p : Pair (alicePacketSpace pa), submoduleCodim p.W ≤ 2 * P.q₀ →
        zoomProb P.ell₁ Q p.W (AgreesWithPair (PartialAssignment.ofTotal F₀) p)
          ≤ zoomProb P.ell₁ Q p.W (AgreesWithPair F p) + P.τ 0 ^ 12 / 10 ^ 9 / 2 := by
  have hqℓ : 40 * P.q₀ ≤ P.ell₁ := by
    have h := C_mul_q₀_le_ell₁ P
    have hR : (40 : ℝ) * P.q₀ ≤ P.ell₁ := by nlinarith [P.hC, (Nat.cast_nonneg P.q₀ : (0 : ℝ) ≤ P.q₀)]
    exact_mod_cast hR
  have hkℓ : P.ell₁ ≤ P.k := by exact_mod_cast cond39_ell₁_le_k P
  have hqw : Module.finrank F2 Q + 2 * P.q₀ + 4 ≤ P.ell₁ := by
    have := P.q₀_pos
    omega
  have hdim : (2 * P.q₀ + 4) * (2 * P.q₀ + P.ell₁) + 1
      ≤ Module.finrank F2 (alicePacketSpace pa) := by
    rw [finrank_alicePacketSpace]
    have ht := P.t_pos
    have hfirst : (2 * P.q₀ + 4) * (2 * P.q₀ + P.ell₁) + 1 ≤ 9 * P.ell₁ ^ 2 := by
      nlinarith [P.q₀_pos]
    have hsecond : 9 * P.ell₁ ^ 2 ≤ 9 * P.k ^ 2 := by nlinarith
    have hthird : 9 * P.k ^ 2 ≤ 9 * P.k ^ 2 * P.t := by nlinarith
    omega
  have hcal : 12 ≤ (2 : ℝ) ^ P.ell₁ * (P.τ 0 ^ 12 / 10 ^ 9 / 2) := by
    apply (nilPadding_budget P).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  exact exists_nilPadding_small_excess_exp (Module.finrank F2 Q) (2 * P.q₀) P.ell₁
    (P.τ 0 ^ 12 / 10 ^ 9 / 2) hqw hcal (alicePacketSpace pa) Q rfl hdim F

end Inner

end
end Hardness.FourToOne
