import UniqueGames.DKKMS.AgreementTest.QListThreshold
import UniqueGames.DKKMS.AgreementTest.TwoThresholdList
import UniqueGames.DKKMS.AgreementTest.ZoomComplement
import UniqueGames.DKKMS.AgreementTest.RandomTable

/-!
# The `Q`-relative list bound

This file proves the list-size half of the first main lemma of Section 3.5 of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), `card_qList_le_of_le_one`: a `Q`-list has at most
`2^q · 2^{8r²ℓ} / C^{e r}` members of codimension at most `r`. Each restriction class of a
`Q`-list is transported injectively to a complement of `Q` by erasure (`erasedPair`), a single
table sparse in every large subwindow (`exists_table_with_small_window_agreement`) controls the
additive error, the two-threshold list bound `card_twoThresholdFamily_le` applies to the erased
table, and the classes are summed.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]

/-- A pair after shifting by the class representative and taking its trace in the complement. -/
def erasedPair (U : Submodule F2 V) (lamhat : V →ₗ[F2] F2) (p : Pair V) : Pair ↥U :=
  ⟨traceSub U p.W, erasedFun U p.g lamhat⟩

omit [Finite V] [Module.Finite F2 V] in
/-- On one `Q`-class, erasing a pair is injective: the complement recovers the subspace, and the
restrictions to `Q` and to the trace recover the function. -/
theorem erasedPair_injective_on_class {Q U : Submodule F2 V}
    (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥) (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q)
    {p₁ p₂ : Pair V} (hQ₁ : Q ≤ p₁.W) (hQ₂ : Q ≤ p₂.W)
    (h₁ : resLE hQ₁ p₁.g = lam) (h₂ : resLE hQ₂ p₂.g = lam)
    (heq : erasedPair U lamhat p₁ = erasedPair U lamhat p₂) : p₁ = p₂ := by
  obtain ⟨W₁, f₁⟩ := p₁
  obtain ⟨W₂, f₂⟩ := p₂
  have htr : traceSub U W₁ = traceSub U W₂ := congrArg Pair.W heq
  have hrec₁ : Q ⊔ liftSub U (traceSub U W₁) = W₁ := by
    rw [liftSub_traceSub]
    exact sup_inf_complement hQU hQ₁
  have hrec₂ : Q ⊔ liftSub U (traceSub U W₂) = W₂ := by
    rw [liftSub_traceSub]
    exact sup_inf_complement hQU hQ₂
  have hW : W₁ = W₂ := by rw [← hrec₁, ← hrec₂, htr]
  subst W₂
  have heq' := heq
  rw [Pair.mk.injEq] at heq'
  have hef : erasedFun U f₁ lamhat = erasedFun U f₂ lamhat := eq_of_heq heq'.2
  have hpull := congrArg (fun g => pullFun U g lamhat) hef
  rw [pullFun_erasedFun, pullFun_erasedFun] at hpull
  have htrace : resLE (inf_le_left : W₁ ⊓ U ≤ W₁) f₁
      = resLE (inf_le_left : W₁ ⊓ U ≤ W₁) f₂ :=
    resLE_congr_subspace (liftSub_traceSub (U := U) (W := W₁)) _ _ hpull
  have hf : f₁ = f₂ :=
    (localFun_eq_iff_trace hQU hQUbot hQ₁ f₁ f₂ (h₁.trans h₂.symm)).2 htrace
  subst f₂
  rfl

/-! ## One good erased table for the whole complement -/

open Boolean Grassmann
open Classical in
/-- For every `η > 0` and all large `ell'`, every space `W` of dimension at least `2 ell'` has a
table `D` and a count `k ≤ η · |Gr(W, ell')|` such that `D` agrees with each global linear
function on fewer than `k` of the `ell'`-spaces. -/
theorem exists_table_with_small_global_agreement (η : ℝ) (hη : 0 < η) :
    ∃ ℓ₀ : ℕ, ∀ ell' ≥ ℓ₀, ∀ (W : Type) [AddCommGroup W] [Module F2 W] [Finite W],
      2 * ell' ≤ Module.finrank F2 W →
      ∃ (k : ℕ) (D : Assignment ell' W),
        (k : ℝ) ≤ η * Fintype.card (GrVertex ell' W) ∧
        ∀ g : W →ₗ[F2] F2,
          ((Finset.univ : Finset (GrVertex ell' W)).filter fun N =>
            D N = globalRes g (N : Submodule F2 W)).card < k := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / η)
  refine ⟨max 2 m, ?_⟩
  intro ell' hell W _ _ _ hdim
  have : Module.Finite F2 W := Module.Finite.of_finite
  have hell2 : 2 ≤ ell' := le_trans (le_max_left _ _) hell
  have hmle : m ≤ ell' := le_trans (le_max_right _ _) hell
  have hscale : (4 : ℝ) ≤ (ell' : ℝ) * η := by
    have hmR : (m : ℝ) ≤ ell' := by exact_mod_cast hmle
    have hlt : 4 / η < (ell' : ℝ) := lt_of_lt_of_le hm hmR
    rw [div_lt_iff₀ hη] at hlt
    linarith
  set N := Fintype.card (GrVertex ell' W) with hN
  have hNpos : 0 < N := Fintype.card_pos_iff.2 (grVertex_nonempty (by omega))
  have hNbig : Module.finrank F2 W < N := by
    have h1 : 2 ^ (ell' * (Module.finrank F2 W - ell'))
        ≤ grCard (Module.finrank F2 W) ell' := pow_le_grCard ell' _ (by omega)
    have h2 : Module.finrank F2 W ≤ ell' * (Module.finrank F2 W - ell') := by
      have : 2 * (Module.finrank F2 W - ell')
          ≤ ell' * (Module.finrank F2 W - ell') := Nat.mul_le_mul_right _ hell2
      omega
    have h3 : Module.finrank F2 W < 2 ^ Module.finrank F2 W := Nat.lt_two_pow_self
    have h4 : 2 ^ Module.finrank F2 W
        ≤ 2 ^ (ell' * (Module.finrank F2 W - ell')) := Nat.pow_le_pow_right (by omega) h2
    have h5 : N = grCard (Module.finrank F2 W) ell' := by
      rw [hN, ← Nat.card_eq_fintype_card]
      exact card_grVertex_eq_grCard rfl
    omega
  have hellN : ell' ≤ N := le_trans (by omega) (le_of_lt hNbig)
  set k := ⌊(η / 2) * (N : ℝ)⌋₊ + 1 with hk
  have hkgt : (η / 2) * (N : ℝ) < (k : ℝ) := by
    rw [hk]
    push_cast
    exact Nat.lt_floor_add_one _
  have hηN : (2 : ℝ) ≤ η * N := by
    have hellNR : (ell' : ℝ) ≤ N := by exact_mod_cast hellN
    nlinarith
  have hkη : (k : ℝ) ≤ η * N := by
    have hkle : (k : ℝ) ≤ (η / 2) * N + 1 := by
      rw [hk]
      push_cast
      have := Nat.floor_le (show 0 ≤ (η / 2) * N by positivity)
      linarith
    linarith
  have harith : Module.finrank F2 W + N < ell' * k := by
    have hdimR : (Module.finrank F2 W : ℝ) < N := by exact_mod_cast hNbig
    have hstep : (2 : ℝ) * N ≤ (ell' : ℝ) * k := by
      have hellR : (0 : ℝ) ≤ ell' := by positivity
      nlinarith
    have : (Module.finrank F2 W : ℝ) + N < (ell' : ℝ) * k := by linarith
    exact_mod_cast this
  let : Fintype (W →ₗ[F2] F2) := Fintype.ofFinite _
  have hcardT : (Finset.univ : Finset (W →ₗ[F2] F2)).card
      ≤ 2 ^ Module.finrank F2 W := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_dual]
  obtain ⟨D, hD⟩ := exists_good_table_of_lt
    (S := (Finset.univ : Finset (GrVertex ell' W))) k (Module.finrank F2 W)
    (Finset.univ : Finset (W →ₗ[F2] F2)) hcardT (by simpa using harith)
  exact ⟨k, D, by simpa [hN] using hkη, fun g => hD g (Finset.mem_univ g)⟩

/-! ## Counting the varying-window targets -/

/-- A coarse upper bound for the binary Grassmannian, obtained directly from the incidence
recursion. -/
theorem grCard_le_two_pow_mul (n j : ℕ) : grCard n j ≤ 2 ^ (n * j) := by
  induction j generalizing n with
  | zero => simp [grCard_zero]
  | succ j ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hz : grCard 0 (j + 1) = 0 := by
          rw [grCard]
          apply Nat.card_eq_zero.mpr
          left
          constructor
          intro x
          have hle := Submodule.finrank_le x.1
          have hamb : Module.finrank F2 (Fin 0 → F2) = 0 := by simp
          rw [hamb, x.2] at hle
          omega
        rw [hz]
        positivity
      · have hrec := grCard_mul_pow_sub_one n (j + 1) (by omega)
        have hfac : 1 ≤ 2 ^ (j + 1) - 1 := by
          have : 2 ≤ 2 ^ (j + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hpow : 2 ^ n - 1 ≤ 2 ^ n := Nat.sub_le _ _
        calc grCard n (j + 1) ≤ grCard n (j + 1) * (2 ^ (j + 1) - 1) :=
              Nat.le_mul_of_pos_right _ hfac
          _ = (2 ^ n - 1) * grCard (n - 1) j := hrec
          _ ≤ 2 ^ n * 2 ^ ((n - 1) * j) := Nat.mul_le_mul hpow (ih (n - 1))
          _ = 2 ^ (n + (n - 1) * j) := by rw [← pow_add]
          _ ≤ 2 ^ (n * (j + 1)) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            have hmul : (n - 1) * j ≤ n * j := Nat.mul_le_mul_right j (Nat.sub_le n 1)
            rw [Nat.mul_succ]
            omega

open Boolean Grassmann
open Classical in
/-- If `r + 1 ≤ dim W`, there are at most `2^(dim W · (r+2))` pairs whose subspace has
codimension at most `r`. -/
theorem card_pairs_codim_le {W : Type u} [AddCommGroup W] [Module F2 W] [Finite W]
    (r : ℕ) (hr : r + 1 ≤ Module.finrank F2 W) :
    ((Finset.univ : Finset (Pair W)).filter fun p => submoduleCodim p.W ≤ r).card
      ≤ 2 ^ (Module.finrank F2 W * (r + 2)) := by
  classical
  have : Module.Finite F2 W := Module.Finite.of_finite
  let S := (Finset.univ : Finset (Pair W)).filter fun p => submoduleCodim p.W ≤ r
  let 𝒲 := (S.image Pair.W)
  have hfib : ∀ U : Submodule F2 W, (S.filter fun p => p.W = U).card
      ≤ 2 ^ Module.finrank F2 W := by
    intro U
    have hsub : (S.filter fun p => p.W = U)
        ⊆ (Finset.univ : Finset (LocalFun U)).image fun g => (⟨U, g⟩ : Pair W) := by
      intro p hp
      obtain ⟨-, hpW⟩ := Finset.mem_filter.1 hp
      obtain ⟨U', g⟩ := p
      simp only at hpW
      subst hpW
      exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩
    calc (S.filter fun p => p.W = U).card
        ≤ Fintype.card (LocalFun U) := by
          refine le_trans (Finset.card_le_card hsub) ?_
          exact le_trans Finset.card_image_le (by rw [Finset.card_univ])
      _ = 2 ^ Module.finrank F2 U := by
          rw [← Nat.card_eq_fintype_card, natCard_localFun]
      _ ≤ 2 ^ Module.finrank F2 W := Nat.pow_le_pow_right (by omega) (Submodule.finrank_le U)
  have hspaces : 𝒲.card ≤ (r + 1) * 2 ^ (Module.finrank F2 W * r) := by
    have hpart : 𝒲.card = ∑ j ∈ Finset.range (r + 1),
        (𝒲.filter fun U => submoduleCodim U = j).card := by
      refine Finset.card_eq_sum_card_fiberwise ?_
      intro U hU
      obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.1 hU
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hpS).2)
    rw [hpart]
    calc ∑ j ∈ Finset.range (r + 1), (𝒲.filter fun U => submoduleCodim U = j).card
        ≤ ∑ _j ∈ Finset.range (r + 1), 2 ^ (Module.finrank F2 W * r) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjr : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          let C := 𝒲.filter fun U => submoduleCodim U = j
          have hcod : ∀ U ∈ C, Module.finrank F2 W = Module.finrank F2 U + j := by
            intro U hU
            exact finrank_eq_of_submoduleCodim (Finset.mem_filter.1 hU).2
          let : Fintype W := Fintype.ofFinite W
          calc C.card = (dualFamily j C).card := (card_dualFamily C hcod).symm
            _ ≤ Fintype.card (GrVertex j (Module.Dual F2 W)) := by
                rw [← Finset.card_univ]
                exact Finset.card_le_card (Finset.subset_univ _)
            _ = grCard (Module.finrank F2 W) j := by
                rw [← Nat.card_eq_fintype_card, card_grVertex_eq_grCard]
                exact Subspace.dual_finrank_eq
            _ ≤ 2 ^ (Module.finrank F2 W * j) := grCard_le_two_pow_mul _ _
            _ ≤ 2 ^ (Module.finrank F2 W * r) :=
              Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hjr)
      _ = (r + 1) * 2 ^ (Module.finrank F2 W * r) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hpair := card_le_mul_card_image S Pair.W (2 ^ Module.finrank F2 W) hfib
  have hrpow : r + 1 ≤ 2 ^ Module.finrank F2 W :=
    le_trans hr (le_of_lt Nat.lt_two_pow_self)
  calc S.card ≤ 2 ^ Module.finrank F2 W * 𝒲.card := hpair
    _ ≤ 2 ^ Module.finrank F2 W * ((r + 1) * 2 ^ (Module.finrank F2 W * r)) :=
      Nat.mul_le_mul_left _ hspaces
    _ ≤ 2 ^ Module.finrank F2 W *
        (2 ^ Module.finrank F2 W * 2 ^ (Module.finrank F2 W * r)) := by gcongr
    _ = 2 ^ (Module.finrank F2 W * (r + 2)) := by rw [← pow_add, ← pow_add]; congr 1; ring

/-! ## One table sparse in every large subwindow -/

open Boolean Grassmann
open Classical in
/-- If `r + 4 ≤ ell'` and `ell' (r + ell') + 1 ≤ dim W`, one assignment agrees with every pair
`p` with `codim p.W ≤ r` on at most a `2 / ell'` fraction of `Gr(p.W, ell')`. Unlike
`exists_table_with_small_global_agreement`, this is uniform over the varying windows needed to
transport maximality. -/
theorem exists_table_with_small_window_agreement
    (r ell' : ℕ) (hell : r + 4 ≤ ell')
    (W : Type) [AddCommGroup W] [Module F2 W] [Finite W]
    (hdim : ell' * (r + ell') + 1 ≤ Module.finrank F2 W) :
    ∃ D : Assignment ell' W, ∀ p : Pair W, submoduleCodim p.W ≤ r →
      (((zoom ell' ⊥ p.W).filter fun N => agreesWith D p N = 1).card : ℝ)
        ≤ (2 / (ell' : ℝ)) * (zoom ell' ⊥ p.W).card := by
  classical
  have : Module.Finite F2 W := Module.Finite.of_finite
  let : Fintype W := Fintype.ofFinite W
  let : Fintype (GrVertex ell' W) := Fintype.ofFinite _
  let (N : GrVertex ell' W) : Fintype (VertexFun N) := Fintype.ofFinite _
  let : Fintype (Assignment ell' W) := by
    unfold Assignment
    infer_instance
  let d := Module.finrank F2 W
  let T := (Finset.univ : Finset (Pair W)).filter fun p => submoduleCodim p.W ≤ r
  let A := ell' * (d - r - ell')
  let L := 2 ^ A
  let target : Pair W → ∀ N : GrVertex ell' W, VertexFun N := fun p N =>
    if h : (N : Submodule F2 W) ≤ p.W then resLE h p.g else 0
  let k : Pair W → ℕ := fun p => ⌊(2 / (ell' : ℝ)) * (zoom ell' ⊥ p.W).card⌋₊ + 1
  let bad : Pair W → Finset (Assignment ell' W) := fun p =>
    Finset.univ.filter fun D =>
      k p ≤ ((zoom ell' ⊥ p.W).filter fun N => D N = target p N).card
  set Tot := Fintype.card (Assignment ell' W) with hTot
  have hTotpos : 0 < Tot := Fintype.card_pos_iff.2 ⟨fun _ => 0⟩
  have hdpos : 0 < d := lt_of_lt_of_le (Nat.zero_lt_succ _) hdim
  have hellposN : 0 < ell' := lt_of_lt_of_le (by omega) hell
  have hrank : r + 1 ≤ d := by
    have hmul : r + ell' ≤ ell' * (r + ell') :=
      Nat.le_mul_of_pos_left (r + ell') hellposN
    dsimp [d]
    exact le_trans (by omega) (le_trans (Nat.add_le_add_right hmul 1) hdim)
  have hTL : T.card < 2 ^ L := by
    have hcardT : T.card ≤ 2 ^ (d * (r + 2)) := card_pairs_codim_le r hrank
    have hcoef : 2 ≤ ell' - (r + 2) := by omega
    have hbase : ell' * (r + ell') < d * (ell' - (r + 2)) := by
      have hdlt : ell' * (r + ell') < d := by omega
      have hdmul : d < d * (ell' - (r + 2)) := by
        have hc : 1 < ell' - (r + 2) := by omega
        have := Nat.mul_lt_mul_of_pos_left hc hdpos
        simpa using this
      omega
    have hsub₁ : r + ell' ≤ d := by
      have hmul : r + ell' ≤ ell' * (r + ell') :=
        Nat.le_mul_of_pos_left (r + ell') hellposN
      exact le_trans hmul (le_trans (Nat.le_succ _) (by simpa [d] using hdim))
    have hsub₂ : r + 2 ≤ ell' := by omega
    have hid₁ : ell' * (d - r - ell') + ell' * (r + ell') = ell' * d := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hid₂ : d * (ell' - (r + 2)) + d * (r + 2) = d * ell' := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hexp : d * (r + 2) < A := by
      dsimp [A]
      have hdeq : d * ell' = ell' * d := Nat.mul_comm _ _
      omega
    have hpow : 2 ^ (d * (r + 2)) < 2 ^ A := Nat.pow_lt_pow_right (by omega) hexp
    have hA : A < 2 ^ A := Nat.lt_two_pow_self
    have hpowpow : 2 ^ A < 2 ^ (2 ^ A) := Nat.pow_lt_pow_right (by omega) hA
    dsimp [L]
    exact lt_of_le_of_lt hcardT (lt_trans hpow hpowpow)
  have hbad : ∀ p ∈ T, (bad p).card * 2 ^ L ≤ Tot := by
    intro p hp
    have hpcond : submoduleCodim p.W ≤ r := (Finset.mem_filter.1 hp).2
    let m := (zoom ell' ⊥ p.W).card
    have hdimW : d - r ≤ Module.finrank F2 p.W := by
      have heq := finrank_eq_of_submoduleCodim (W := p.W)
        (i := submoduleCodim p.W) rfl
      have hcod := hpcond
      dsimp [d]
      omega
    have hellW : ell' ≤ Module.finrank F2 p.W := by
      have hrle : r + ell' ≤ d := by
        have hmul : r + ell' ≤ ell' * (r + ell') :=
          Nat.le_mul_of_pos_left (r + ell') hellposN
        exact le_trans hmul (le_trans (Nat.le_succ _) (by simpa [d] using hdim))
      have : ell' ≤ d - r := by omega
      exact le_trans this hdimW
    have hm : L ≤ m := by
      have hgr := pow_le_grCard ell' (Module.finrank F2 p.W) hellW
      have hcard : m = grCard (Module.finrank F2 p.W) ell' := card_zoom_bot p.W ell'
      have hexp : A ≤ ell' * (Module.finrank F2 p.W - ell') := by
        dsimp [A]
        exact Nat.mul_le_mul_left ell' (Nat.sub_le_sub_right hdimW ell')
      dsimp [L]
      rw [hcard]
      exact le_trans (Nat.pow_le_pow_right (by omega) hexp) hgr
    have hkexp : m + L < ell' * k p := by
      have hkgt : (2 / (ell' : ℝ)) * m < (k p : ℝ) := by
        dsimp [k]
        push_cast
        exact Nat.lt_floor_add_one _
      have hellpos : (0 : ℝ) < ell' := by exact_mod_cast hellposN
      have htwo : (2 : ℝ) * m < ell' * k p := by
        calc (2 : ℝ) * m = ell' * ((2 / (ell' : ℝ)) * m) := by field_simp
          _ < ell' * k p := mul_lt_mul_of_pos_left hkgt hellpos
      have htwoN : 2 * m < ell' * k p := by exact_mod_cast htwo
      omega
    have hb0 := card_agree_ge_assignment_le
      (zoom ell' ⊥ p.W) (target p) (k p)
    have hcardTot : Fintype.card ((N : GrVertex ell' W) → VertexFun N) = Tot := by
      rw [hTot]
      exact Fintype.card_congr (Equiv.refl _)
    rw [hcardTot] at hb0
    change (bad p).card * (2 ^ ell') ^ k p ≤ m.choose (k p) * Tot at hb0
    have hb1 : (bad p).card * 2 ^ (ell' * k p) ≤ 2 ^ m * Tot := by
      rw [pow_mul]
      exact le_trans hb0 (Nat.mul_le_mul_right Tot (choose_le_two_pow m (k p)))
    have hpowexp : 2 ^ (m + L) ≤ 2 ^ (ell' * k p) :=
      Nat.pow_le_pow_right (by omega) (le_of_lt hkexp)
    have hb2 : (bad p).card * (2 ^ L * 2 ^ m) ≤ Tot * 2 ^ m := by
      calc (bad p).card * (2 ^ L * 2 ^ m) = (bad p).card * 2 ^ (m + L) := by
              rw [pow_add]
              ring
        _ ≤ (bad p).card * 2 ^ (ell' * k p) := Nat.mul_le_mul_left _ hpowexp
        _ ≤ 2 ^ m * Tot := hb1
        _ = Tot * 2 ^ m := Nat.mul_comm _ _
    have hcancel : (bad p).card * 2 ^ L * 2 ^ m ≤ Tot * 2 ^ m := by
      simpa [mul_assoc] using hb2
    exact Nat.le_of_mul_le_mul_right hcancel (by positivity)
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
  refine ⟨D, fun p hp => ?_⟩
  have hpT : p ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩
  have hnotbad : D ∉ bad p := by
    intro hbadD
    exact Finset.mem_compl.1 hD (Finset.mem_biUnion.2 ⟨p, hpT, hbadD⟩)
  have hcount : ((zoom ell' ⊥ p.W).filter fun N => D N = target p N).card < k p := by
    by_contra hcon
    push Not at hcon
    exact hnotbad (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩)
  have hfloor : ((zoom ell' ⊥ p.W).filter fun N => D N = target p N).card
      ≤ ⌊(2 / (ell' : ℝ)) * (zoom ell' ⊥ p.W).card⌋₊ := by
    change ((zoom ell' ⊥ p.W).filter fun N => D N = target p N).card <
      ⌊(2 / (ell' : ℝ)) * (zoom ell' ⊥ p.W).card⌋₊ + 1 at hcount
    exact Nat.lt_succ_iff.1 hcount
  have hreal : (((zoom ell' ⊥ p.W).filter fun N => D N = target p N).card : ℝ)
      ≤ (2 / (ell' : ℝ)) * (zoom ell' ⊥ p.W).card := by
    exact le_trans (by exact_mod_cast hfloor)
      (Nat.floor_le (by positivity))
  convert hreal using 1
  apply congrArg (fun S : Finset (GrVertex ell' W) => (S.card : ℝ))
  ext N
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hN, hagree⟩
    refine ⟨hN, ?_⟩
    have hNW : (N : Submodule F2 W) ≤ p.W := (mem_zoom.1 hN).2
    simp [agreesWith, hNW, target] at hagree ⊢
    exact hagree
  · rintro ⟨hN, hagree⟩
    refine ⟨hN, ?_⟩
    have hNW : (N : Submodule F2 W) ≤ p.W := (mem_zoom.1 hN).2
    simp [agreesWith, hNW, target] at hagree ⊢
    exact hagree

open Boolean Grassmann
open Classical in
/-- The table error enters only through maximality: if the pair `⟨W'', f''⟩` occurs at thresholds
`τ + ε` for the erased table, and the table `D` agrees with `g` on at most an `ε` fraction of
`Gr(W'', ell - q)`, then the pulled-back pair occurs at `τ` in the original `Q`-window. -/
theorem occursQ_pull_of_occurs_erased_add {ell q : ℕ} (hq : q ≤ ell)
    {Q U : Submodule F2 V} (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥)
    (hQ : Module.finrank F2 Q = q) (F : Assignment ell V)
    (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q) (hlamhat : globalRes lamhat Q = lam)
    (D : Assignment (ell - q) ↥U) {W'' : Submodule F2 ↥U} {f'' : LocalFun W''}
    (g : ↥U →ₗ[F2] F2) (hg : globalRes g W'' = f'') (τ : ℕ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hbad : (((zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').filter
        fun N : GrVertex (ell - q) ↥U => D N = globalRes g (N : Submodule F2 ↥U)).card : ℝ)
      ≤ ε * (zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').card)
    (hocc : Occurs (erasedAssignment hq hQUbot hQ F lamhat lam D)
      (fun j => τ j + ε) ⟨W'', f''⟩) :
    OccursQ F τ Q (pullPair hQUbot f'' lamhat lam) := by
  classical
  let p : Pair V := pullPair hQUbot f'' lamhat lam
  let p'' : Pair ↥U := ⟨W'', f''⟩
  let Fl := erasedAssignment hq hQUbot hQ F lamhat lam D
  have hpQ : Q ≤ p.W := by
    dsimp [p, pullPair]
    exact le_sup_left
  have htrace : traceSub U p.W = W'' := by
    dsimp [p, pullPair]
    exact traceSub_sup_liftSub hQUbot W''
  have hcod : submoduleCodim p.W = submoduleCodim W'' := by
    have h := submoduleCodim_traceSub hQU hQUbot hQ hpQ
    exact (htrace ▸ h).symm
  have hcard : (zoom ell Q p.W).card
      = (zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').card := by
    have h := card_zoom_eq_card_zoom_trace hq hQU hQUbot hQ hpQ
    rwa [htrace] at h
  have hbase := card_erased_agree_le_pull hq hQUbot hQ F lamhat lam hlamhat D g hg
  change ((zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').filter
      fun N => agreesWith Fl p'' N = 1).card
    ≤ ((zoom ell Q p.W).filter fun N => agreesWith F p N = 1).card
      + ((zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').filter
        fun N => D N = globalRes g (N : Submodule F2 ↥U)).card at hbase
  have hrate : agrWith Fl (⊥ : Submodule F2 ↥U) p'' ≤ agrWith F Q p + ε := by
    rw [agrWith, agrWith, Probability.avgOn, Probability.avgOn,
      sum_agreesWith_eq_card', sum_agreesWith_eq_card']
    by_cases hz : (zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').card = 0
    · have hz' : (zoom ell Q p.W).card = 0 := by rw [hcard, hz]
      rw [dite_eq_left hz, dite_eq_left hz']
      have hzoomempty : zoom (ell - q) (⊥ : Submodule F2 ↥U) W'' = ∅ :=
        Finset.card_eq_zero.1 hz
      have hbadzero : (((zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').filter
          fun N : GrVertex (ell - q) ↥U => D N = globalRes g (N : Submodule F2 ↥U)).card : ℝ)
          = 0 := by
        rw [hzoomempty]
        simp
      rw [hz, Nat.cast_zero, mul_zero] at hbad
      exact add_nonneg (by norm_num) hε
    · have hz' : ¬ (zoom ell Q p.W).card = 0 := by rwa [hcard]
      rw [dite_eq_right hz, dite_eq_right hz']
      have hpos : (0 : ℝ) < (zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').card := by
        exact_mod_cast Nat.pos_of_ne_zero hz
      have hbaseR := (Nat.cast_le (α := ℝ)).2 hbase
      push_cast at hbaseR
      have hcardR : ((zoom ell Q p.W).card : ℝ)
          = ((zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').card : ℝ) := by
        exact_mod_cast hcard
      rw [hcardR]
      apply (div_le_iff₀ hpos).2
      have hεmul : ε * (zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').card
          = ((zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').card : ℝ) * ε := by ring
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos), hεmul]
      linarith
  change τ (submoduleCodim p.W) ≤ agrWith F Q p
  change τ (submoduleCodim W'') + ε ≤ agrWith Fl (⊥ : Submodule F2 ↥U) p'' at hocc
  rw [hcod]
  linarith

/-! ## The list bound -/

open Boolean Grassmann
open Classical in
/-- **The list-size half of the first main lemma of DKKMS §3.5**, with the normalization
`C ≤ 1` explicit: there is an exponent `e r` such that, for large `ell` and then large `n`, and
thresholds `τ_r = C`, `τ_i = 10⁻⁹ τ_{i+1}¹²`, every `Q`-list with `dim Q = q` has at most
`2^q · 2^{8r²ℓ} / C^{e r}` members of codimension at most `r`. -/
theorem card_qList_le_of_le_one :
    ∀ (q r : ℕ) (C : ℝ), 0 < C → C ≤ 1 →
      ∃ e : ℕ → ℕ, ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V],
          Module.finrank F2 V = n →
          ∀ τ : ℕ → ℝ, τ r = C → (∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
            ∀ (F : Assignment ell V) (Q : GrVertex q V),
              (Nat.card {p ∈ QList F τ (Q : Submodule F2 V) |
                  submoduleCodim p.W ≤ r} : ℝ)
                ≤ 2 ^ q * 2 ^ (8 * r ^ 2 * ell) / C ^ e r := by
  classical
  intro q r C hC hC1
  obtain ⟨e, listEll0, hlist⟩ := card_twoThresholdFamily_le r C hC hC1
  let a : ℝ := (1 / 10 ^ 9 * C) ^ (12 ^ r)
  have ha : 0 < a := by positivity
  have hmargin : 0 < a ^ 12 / 10 ^ 9 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (a ^ 12 / 10 ^ 9))
  refine ⟨e, q + max listEll0 (max (r + 4) m), ?_⟩
  intro ell hell
  let ell' := ell - q
  have hqell : q ≤ ell := by omega
  have hell' : max listEll0 (max (r + 4) m) ≤ ell' := by
    dsimp [ell']
    omega
  have hell'list : listEll0 ≤ ell' := le_trans (le_max_left _ _) hell'
  have hell'r : r + 4 ≤ ell' :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hell')
  have hmell' : m ≤ ell' :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hell')
  have hε : 2 / (ell' : ℝ) ≤ a ^ 12 / 10 ^ 9 := by
    have hmR : (m : ℝ) ≤ ell' := by exact_mod_cast hmell'
    have hlt : 2 / (a ^ 12 / 10 ^ 9) < (ell' : ℝ) := lt_of_lt_of_le hm hmR
    have hell'pos : (0 : ℝ) < ell' := by exact_mod_cast (by omega : 0 < ell')
    rw [div_lt_iff₀ hmargin] at hlt
    rw [div_le_iff₀ hell'pos]
    nlinarith
  obtain ⟨listN0, hlist'⟩ := hlist ell' hell'list
  refine ⟨q + max listN0 (ell' * (r + ell') + 1), ?_⟩
  intro n hn V _ _ _ hV τ hτr hrec F Q
  have : Module.Finite F2 V := Module.Finite.of_finite
  let S := (Finset.univ : Finset (Pair V)).filter fun p =>
    p ∈ QList F τ (Q : Submodule F2 V) ∧ submoduleCodim p.W ≤ r
  have hcardS : Nat.card {p ∈ QList F τ (Q : Submodule F2 V) |
      submoduleCodim p.W ≤ r} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  obtain ⟨U, -, hQUraw, hQUbotRaw⟩ := exists_compl_inf
    (W := (Q : Submodule F2 V)) (H := (⊤ : Submodule F2 V))
  have hQU : (Q : Submodule F2 V) ⊔ U = ⊤ := by simpa using hQUraw
  have hQUbot : (Q : Submodule F2 V) ⊓ U = ⊥ := by simpa using hQUbotRaw
  have hQrank : Module.finrank F2 (Q : Submodule F2 V) = q := Q.2
  have hUrank : Module.finrank F2 U = n - q := by
    have hdim := finrank_complement hQU hQUbot
    rw [hV, hQrank] at hdim
    omega
  have hnU : max listN0 (ell' * (r + ell') + 1) ≤ n - q := by omega
  have hnUlist : listN0 ≤ n - q := le_trans (le_max_left _ _) hnU
  have hnUtable : ell' * (r + ell') + 1 ≤ Module.finrank F2 ↥U := by
    rw [hUrank]
    exact le_trans (le_max_right _ _) hnU
  have hpos : ∀ j, j ≤ r → 0 < τ j := fun j hj => tau_pos hC hτr hrec hj
  have hle1 : ∀ j, j ≤ r → τ j ≤ 1 :=
    fun j hj => tau_le_one_of_le hC hC1 hτr hrec hj
  have ha0 : a ≤ τ 0 := by
    dsimp [a]
    have := tau_zero_ge hrec hpos
    rwa [hτr] at this
  have halow : ∀ j, j ≤ r → a ≤ τ j := fun j hj =>
    le_trans ha0 (tau_le_tau hC hC1 hτr hrec (Nat.zero_le j) hj)
  let R : ℝ := 2 ^ (8 * r ^ 2 * ell') / C ^ e r
  have hclass : ∀ lam : LocalFun (Q : Submodule F2 V),
      ((S.filter fun p => classOfPair (Q : Submodule F2 V) p = lam).card : ℝ) ≤ R := by
    intro lam
    obtain ⟨lamhat, hlamhat⟩ := lam.exists_extend
    obtain ⟨D, hD⟩ := exists_table_with_small_window_agreement r ell' hell'r ↥U hnUtable
    let Sl := S.filter fun p => classOfPair (Q : Submodule F2 V) p = lam
    let E := Sl.image (erasedPair U lamhat)
    have hsource : ∀ p ∈ Sl,
        p ∈ QList F τ (Q : Submodule F2 V) ∧ submoduleCodim p.W ≤ r := by
      intro p hp
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
    have hQW : ∀ p ∈ Sl, (Q : Submodule F2 V) ≤ p.W := by
      intro p hp
      have hpdata := hsource p hp
      have hpocc := hpdata.1.1
      by_contra hnot
      have hempty : zoom ell (Q : Submodule F2 V) p.W = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun L hL => ?_
        exact hnot (le_trans (mem_zoom.1 hL).1 (mem_zoom.1 hL).2)
      have hzero : agrWith F (Q : Submodule F2 V) p = 0 := by
        rw [agrWith, hempty, Probability.avgOn, dite_eq_left (by simp)]
      rw [OccursQ, hzero] at hpocc
      exact (not_lt_of_ge hpocc) (hpos _ hpdata.2)
    have hclassEq : ∀ p, ∀ hp : p ∈ Sl,
        resLE (hQW p hp) p.g = lam := by
      intro p hp
      have hc := (Finset.mem_filter.1 hp).2
      rw [classOfPair, dite_eq_left (hQW p hp)] at hc
      exact hc
    have hcardE : E.card = Sl.card := by
      apply Finset.card_image_iff.2
      intro p₁ hp₁ p₂ hp₂ heq
      exact erasedPair_injective_on_class hQU hQUbot lamhat lam
        (hQW p₁ hp₁) (hQW p₂ hp₂) (hclassEq p₁ hp₁) (hclassEq p₂ hp₂) heq
    have hEcod : ∀ p ∈ E, submoduleCodim p.W ≤ r := by
      intro p hp
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hp
      rw [erasedPair, submoduleCodim_traceSub hQU hQUbot hQrank (hQW p0 hp0)]
      exact (hsource p0 hp0).2
    have hEocc : ∀ p ∈ E,
        Occurs (erasedAssignment hqell hQUbot hQrank F lamhat lam D) τ p := by
      intro p hp
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hp
      exact occurs_erased_of_occursQ hqell hQU hQUbot hQrank (hQW p0 hp0)
        F lamhat lam hlamhat D (hclassEq p0 hp0) τ (hsource p0 hp0).1.1
    have hEmax : ∀ p ∈ E, ∀ p', StrictlyExtends p p' →
        ¬ Occurs (erasedAssignment hqell hQUbot hQrank F lamhat lam D)
          (fun j => τ j + 2 / (ell' : ℝ)) p' := by
      intro p hp p' hext hocc
      obtain ⟨p0, hp0, hpEq⟩ := Finset.mem_image.1 hp
      subst hpEq
      have hp'cod : submoduleCodim p'.W ≤ r := by
        have hlecod := submoduleCodim_le_of_le (U := (erasedPair U lamhat p0).W)
          (W := p'.W) hext.2.1
        exact le_trans hlecod (hEcod _ (Finset.mem_image.2 ⟨p0, hp0, rfl⟩))
      obtain ⟨g, hg⟩ := p'.g.exists_extend
      have hDbad := hD p' hp'cod
      have hglobal : (((zoom ell' (⊥ : Submodule F2 ↥U) p'.W).filter
          fun N : GrVertex ell' ↥U => D N = globalRes g (N : Submodule F2 ↥U)).card : ℝ)
          ≤ (2 / (ell' : ℝ)) * (zoom ell' (⊥ : Submodule F2 ↥U) p'.W).card := by
        convert hDbad using 1
        apply congrArg (fun T : Finset (GrVertex ell' ↥U) => (T.card : ℝ))
        ext N
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hN, hDN⟩
          refine ⟨hN, ?_⟩
          have hNW : (N : Submodule F2 ↥U) ≤ p'.W := (mem_zoom.1 hN).2
          have hres : globalRes g (N : Submodule F2 ↥U) = resLE hNW p'.g := by
            rw [← hg]
            rfl
          rw [agreesWith, dite_eq_left hNW, ite_eq_left (hDN.trans hres)]
        · rintro ⟨hN, hDN⟩
          refine ⟨hN, ?_⟩
          have hNW : (N : Submodule F2 ↥U) ≤ p'.W := (mem_zoom.1 hN).2
          have hres : globalRes g (N : Submodule F2 ↥U) = resLE hNW p'.g := by
            rw [← hg]
            rfl
          rw [agreesWith, dite_eq_left hNW] at hDN
          by_cases heq : D N = resLE hNW p'.g
          · exact heq.trans hres.symm
          · rw [ite_eq_right heq] at hDN
            exact absurd hDN zero_ne_one
      have hpullOcc := occursQ_pull_of_occurs_erased_add hqell hQU hQUbot hQrank
        F lamhat lam hlamhat D g hg τ (2 / (ell' : ℝ)) (by positivity) hglobal hocc
      have hpullExt := strictlyExtends_pullPair hQU hQUbot (hQW p0 hp0)
        (hclassEq p0 hp0) lamhat hext.1 hext.2.2
      exact (hsource p0 hp0).1.2 _ hpullExt hpullOcc
    have hcompat : ∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ i →
        τ (i - s) + 2 / (ell' : ℝ) ≤ betaOf τ i := by
      intro i hi hir s hs hsi
      exact tau_add_slack_le_betaOf hrec hpos hle1 halow (le_of_lt ha) hε hs hsi hir
    have hbound := hlist' (n - q) hnUlist ↥U hUrank τ hτr hrec
      (fun j => τ j + 2 / (ell' : ℝ)) hcompat
      (erasedAssignment hqell hQUbot hQrank F lamhat lam D) E hEcod hEocc hEmax
    rw [← hcardE]
    exact hbound
  rw [hcardS]
  have hpartition : (S.card : ℝ) = ∑ lam : LocalFun (Q : Submodule F2 V),
      ((S.filter fun p => classOfPair (Q : Submodule F2 V) p = lam).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := classOfPair (Q : Submodule F2 V))
      (t := (Finset.univ : Finset (LocalFun (Q : Submodule F2 V))))
      (fun p _ => Finset.mem_univ _)]
    push_cast
    simp
  rw [hpartition]
  calc ∑ lam : LocalFun (Q : Submodule F2 V),
        ((S.filter fun p => classOfPair (Q : Submodule F2 V) p = lam).card : ℝ)
      ≤ ∑ _lam : LocalFun (Q : Submodule F2 V), R := Finset.sum_le_sum fun lam _ => hclass lam
    _ = 2 ^ q * R := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        natCard_localFun, hQrank]
      norm_num
    _ ≤ 2 ^ q * 2 ^ (8 * r ^ 2 * ell) / C ^ e r := by
      dsimp [R]
      have hexp : 8 * r ^ 2 * ell' ≤ 8 * r ^ 2 * ell := by
        exact Nat.mul_le_mul_left (8 * r ^ 2) (Nat.sub_le ell q)
      have hp : (2 : ℝ) ^ (8 * r ^ 2 * ell') ≤ 2 ^ (8 * r ^ 2 * ell) :=
        pow_le_pow_right₀ (by norm_num) hexp
      have hden : 0 < C ^ e r := by positivity
      rw [mul_div_assoc]
      gcongr

end UniqueGames.DKKMS
