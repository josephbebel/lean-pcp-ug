import UniqueGames.KhotODonnell.Unweighting.DiagonalFree

/-!
# Vertex-count bounds for the Khot–O'Donnell construction

`UniqueGames.KhotODonnell.Blowup.exists_bundledGraph_poly` bounds the blow-up's vertex count by a
polynomial in the weighted instance's vertex count `P.n`, but the existence theorems do not bound
`P.n` itself in terms of the source game: `exists_bundledNegProbOp_weighted_diagFree_approx` says
nothing about the `n` of the instance it produces, and `exists_outer_of_weightedData_approx` says
nothing about the vertex count of the outer game it produces (only about its degree `D`).

This file restates the corresponding existence theorems with an extra size conjunct.  The
witnesses and approximation claims are those of the theorems without the `_size` suffix.

* `exists_outer_of_weightedData_approx_size` — as `exists_outer_of_weightedData_approx`, plus
  `Fintype.card Gout.V = nB`.  (The construction takes `V := Fin nB`; the statement without `_size`
  does not record it.)
* `exists_dupCount_size` — as `exists_dupCount`, plus `m ≤ 2 + ⌈1/δ⌉₊`.
* `exists_degenerate_diagFree_size` — as `exists_degenerate_diagFree`, plus `n ≤ 2 + ⌈1/δ⌉₊`.
* `exists_bundledNegProbOp_weighted_diagFree_approx_size` — as
  `exists_bundledNegProbOp_weighted_diagFree_approx`, plus
  `H.n ≤ (Gm.nB + 1) * (2 + ⌈1/δ⌉₊) * 2 ^ Gm.sA`.

The factor `2 ^ Gm.sA` is the long code and is not polynomial in `Gm.sA`; that is inherent to the
Khot–O'Donnell reduction, which is polynomial only for a constant label alphabet.
-/

namespace UniqueGames.KhotODonnell

open scoped BigOperators

noncomputable section

variable {nA nB sA sB : ℕ} {Ed : Type}

/-! ## The outer game's vertex count -/

/-- `exists_outer_of_weightedData_approx`, with the outer vertex count exposed.

The statement of `exists_outer_of_weightedData_approx`, plus `Fintype.card Gout.V = nB`: the
construction takes `V := Fin nB`, and the statement without `_size` does not record it. -/
theorem exists_outer_of_weightedData_approx_size (edges : Finset Ed) (left : Ed → Fin nA)
    (right : Ed → Fin nB) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, ∃ f : Fin sA → Fin sB, (∀ x y, acc e x y ↔ f x = y) ∧
      ∀ y : Fin sB, (Finset.univ.filter fun x => f x = y).card = 1)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ (D : ℕ) (Gout : UniqueGames.LongCodeOuter.{0, 0} sA D), Nonempty Gout.U ∧ NeZero D ∧
      D ≤ (∑ e ∈ edges, mult e) * (⌈1 / eta⌉₊ + 1) ∧
      Fintype.card Gout.V = nB ∧
      (∀ c : ℝ, (∃ lA lB, c ≤ wvalue edges left right mult acc lA lB) →
        ∃ labU labV, c - eta ≤ UniqueGames.longCodeOuterValue Gout labU labV) ∧
      (∀ c : ℝ, (∀ lA lB, wvalue edges left right mult acc lA lB ≤ c) →
        ∀ labU labV, UniqueGames.longCodeOuterValue Gout labU labV ≤ c + eta) := by
  classical
  set M : ℕ := ∑ e ∈ edges, mult e with hMdef
  set cc : ℕ := ⌈1 / eta⌉₊ + 1 with hccdef
  set D : ℕ := M * cc with hDdef
  have hccpos : 0 < cc := Nat.succ_pos _
  have hDpos : 0 < D := Nat.mul_pos hM hccpos
  have hslack : ((M : ℕ) : ℝ) / ((D : ℕ) : ℝ) ≤ eta := by
    rw [hDdef]
    refine weighted_slack_le hM hccpos heta (le_trans (Nat.le_ceil _) ?_)
    rw [hccdef]
    push_cast
    linarith
  -- an edge of positive multiplicity exists
  obtain ⟨e₀, he₀, hm₀⟩ : ∃ e ∈ edges, 0 < mult e := by
    by_contra hcon
    have hzero : M = 0 := Finset.sum_eq_zero fun e he => by
      by_contra hne
      exact hcon ⟨e, he, Nat.pos_of_ne_zero hne⟩
    omega
  obtain ⟨f₀, hf₀, hf₀1⟩ := huniq e₀ he₀
  have hb₀ : Function.Bijective f₀ := bijective_of_one_preimage hf₀1
  obtain ⟨eB⟩ : Nonempty (Fin sA ≃ Fin sB) := ⟨Equiv.ofBijective f₀ hb₀⟩
  have hpick : ∀ e : Ed, ∃ f : Fin sA → Fin sB, Function.Bijective f ∧
      (e ∈ edges → ∀ x y, acc e x y ↔ f x = y) := by
    intro e
    by_cases he : e ∈ edges
    · obtain ⟨f, hf, hf1⟩ := huniq e he
      exact ⟨f, bijective_of_one_preimage hf1, fun _ => hf⟩
    · exact ⟨f₀, hb₀, fun h => absurd h he⟩
  choose fe hfebij hfe using hpick
  have hUne : Nonempty (Σ e : ↥edges, Fin (mult (e : Ed))) := ⟨⟨⟨e₀, he₀⟩, ⟨0, hm₀⟩⟩⟩
  -- the approximate cyclic enumeration of each copy's edge list
  have henum : ∀ u : Σ e : ↥edges, Fin (mult (e : Ed)),
      ∃ g : Fin D → Ed,
        (∀ k, g k ∈ wnbr edges left (left (u.1 : Ed))) ∧
        ∀ f : Ed → ℝ, (∀ x, |f x| ≤ 1) →
          |(∑ k, f (g k))
              - ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
                  * ∑ x ∈ wnbr edges left (left (u.1 : Ed)), (mult x : ℝ) * f x|
            ≤ ((M : ℕ) : ℝ) := by
    intro u
    have hmem : (u.1 : Ed) ∈ wnbr edges left (left (u.1 : Ed)) := mem_wnbr.mpr ⟨u.1.2, rfl⟩
    have hdpos : 0 < wdeg edges left mult (left (u.1 : Ed)) := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := mult) (fun _ _ => Nat.zero_le _) hmem)
      exact u.2.pos
    obtain ⟨g, hg1, hg2⟩ :=
      exists_weighted_enum_approx (wnbr edges left (left (u.1 : Ed))) mult hdpos D
    refine ⟨g, hg1, fun f hf => le_trans (hg2 f hf) ?_⟩
    exact_mod_cast wdeg_le edges left mult (left (u.1 : Ed))
  choose enum henum_mem henum_approx using henum
  have hMR : (0 : ℝ) < ((M : ℕ) : ℝ) := by exact_mod_cast hM
  have hDR : (0 : ℝ) < ((D : ℕ) : ℝ) := by exact_mod_cast hDpos
  have hcollapse : ∀ N : ℝ, ((D : ℝ) * N) / ((M : ℝ) * (D : ℝ)) = N / (M : ℝ) := by
    intro N
    field_simp
  refine ⟨D,
    { U := Σ e : ↥edges, Fin (mult (e : Ed)), V := Fin nB,
      uFintype := inferInstance, vFintype := inferInstance,
      edgeVertex := fun u k => right (enum u k),
      edgePerm := fun u k => (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm },
    hUne, ⟨hDpos.ne'⟩, le_of_eq hDdef, Fintype.card_fin nB, ?_, ?_⟩
  · -- completeness, up to the enumeration slack
    rintro c ⟨lA, lB, hc⟩
    refine ⟨fun u => lA (left (u.1 : Ed)), fun b => eB.symm (lB b), ?_⟩
    have habs := abs_outerValue_sub_sum_wscoreAt_le edges left right mult acc eB enum fe hfebij hfe
      henum_mem henum_approx hM hDpos (fun u => lA (left (u.1 : Ed))) (fun b => eB.symm (lB b))
    have hlB : (fun b => eB (eB.symm (lB b))) = lB := by
      funext b; exact eB.apply_symm_apply _
    rw [hlB, sum_wslotScore_eq_real edges left right mult acc lA lB, hcollapse] at habs
    have hle := (abs_le.mp habs).1
    have : wvalue edges left right mult acc lA lB
        = (∑ e ∈ edges, (mult e : ℝ) * wsatAt right acc (lA (left e)) lB e) / (M : ℝ) := rfl
    rw [← this] at hle
    linarith [hslack, hc, hle]
  · -- soundness, up to the enumeration slack
    intro c hno labU labV
    have habs := abs_outerValue_sub_sum_wscoreAt_le edges left right mult acc eB enum fe hfebij hfe
      henum_mem henum_approx hM hDpos labU labV
    set lB : Fin nB → Fin sB := fun b => eB (labV b) with hlBdef
    have hmax : ∀ a : Fin nA, ∃ l : Fin sA, ∀ l' : Fin sA,
        wscoreAt edges left mult right acc a l' lB
          ≤ wscoreAt edges left mult right acc a l lB := by
      intro a
      obtain ⟨l, -, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin sA))
        (fun l => wscoreAt edges left mult right acc a l lB)
        ⟨labU (Classical.choice hUne), Finset.mem_univ _⟩
      exact ⟨l, fun l' => hl l' (Finset.mem_univ _)⟩
    choose lstar hlstar using hmax
    have hbound : (∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
          ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
            * wscoreAt edges left mult right acc (left (u.1 : Ed)) (labU u) lB)
        ≤ ∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
          ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
            * wscoreAt edges left mult right acc (left (u.1 : Ed))
                (lstar (left (u.1 : Ed))) lB :=
      Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (hlstar (left (u.1 : Ed)) (labU u)) (by positivity)
    have hmain : (∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
          ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
            * wscoreAt edges left mult right acc (left (u.1 : Ed)) (labU u) lB)
        / ((M : ℝ) * (D : ℝ)) ≤ c := by
      refine le_trans (div_le_div_of_nonneg_right hbound (by positivity)) ?_
      rw [sum_wslotScore_eq_real edges left right mult acc lstar lB, hcollapse]
      exact hno lstar lB
    have hle := (abs_le.mp habs).2
    linarith [hslack, hmain, hle]

/-! ## The copy count and the degenerate case -/

/-- `exists_dupCount`, with the witness's size exposed. -/
lemma exists_dupCount_size {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ (1 : ℝ) / m ≤ δ ∧ (1 : ℝ) / m ≤ 1 / 2 ∧ m ≤ 2 + ⌈1 / δ⌉₊ := by
  refine ⟨max 2 ⌈1 / δ⌉₊, by positivity, ?_, ?_, by omega⟩
  · have h1 : (1 : ℝ) / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈1 / δ⌉₊ : ℕ) : ℝ) ≤ ((max 2 ⌈1 / δ⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_max_right 2 ⌈1 / δ⌉₊
    have hpos : (0 : ℝ) < (max 2 ⌈1 / δ⌉₊ : ℕ) := by
      have : (2 : ℕ) ≤ max 2 ⌈1 / δ⌉₊ := Nat.le_max_left _ _
      have : (0 : ℕ) < max 2 ⌈1 / δ⌉₊ := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hpos]
    have : (1 : ℝ) / δ ≤ (max 2 ⌈1 / δ⌉₊ : ℕ) := le_trans h1 h2
    rw [div_le_iff₀ hδ] at this
    linarith
  · have h2 : ((2 : ℕ) : ℝ) ≤ ((max 2 ⌈1 / δ⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_max_left 2 ⌈1 / δ⌉₊
    rw [div_le_div_iff₀ (by linarith : (0:ℝ) < (max 2 ⌈1 / δ⌉₊ : ℕ)) (by norm_num : (0:ℝ) < 2)]
    linarith

/-- `exists_degenerate_diagFree`, with the witness's size exposed. -/
lemma exists_degenerate_diagFree_size {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (Q : NegProbOp (Fin n)),
      (∀ a, Q.A a a = 0) ∧ (∀ t, Q.cutFraction t ≤ 1 / 2 + δ) ∧ n ≤ 2 + ⌈1 / δ⌉₊ := by
  obtain ⟨n, hn, hnδ, hn2, hnle⟩ := exists_dupCount_size hδ
  have : NeZero n := ⟨by omega⟩
  have hd : (uniformOp n).diagMass = 1 / n := diagMass_uniformOp n
  have hlt : (uniformOp n).diagMass < 1 := by rw [hd]; linarith
  have hdδ : (uniformOp n).diagMass ≤ δ := by rw [hd]; exact hnδ
  refine ⟨n, (uniformOp n).killDiag hlt, fun a => by simp, fun t => ?_, hnle⟩
  have habs := (uniformOp n).abs_cutFraction_sub_killDiag_le hlt hdδ t
  have h1 := (abs_le.mp habs).1
  have h2 := cutFraction_uniformOp_le n t
  linarith

/-! ## The zero-diagonal weighted instance, with its vertex count -/

open scoped Classical in
/-- `exists_bundledNegProbOp_weighted_diagFree_approx`, with the vertex count exposed.

For `0 < ε ≤ 1/100` and `δ > 0` there is a zero-diagonal Max-Cut-Gain instance `H` with
`H.n ≤ (Gm.nB + 1) · (2 + ⌈1/δ⌉₊) · 2 ^ Gm.sA` such that a unique game `Gm` of value at least `1/2`
gives a cut of value at least `1/2 + ε/9 - δ`, and a unique game with `No (koGamma ε / 2)` makes
every cut at most `1/2 + koGoodThreshold ε + δ`.  The three factors of the size bound are the
outer game's right vertices, the number of duplicate copies made before the diagonal is deleted,
and the long code.

The outer instance is built by `exists_outer_of_weightedData_approx`, whose slot count
`M * (⌈1/η⌉ + 1)` is polynomial in the total multiplicity and in `1/η`, rather than by
`exists_outer_of_weightedData`, whose slot count is `M!`.

The approximate regularization transfers values only up to `η`, so the proof takes
`η = min (koGamma ε / 8) (1/80)`: one `η` for the rounding of the edge distribution and one for
the enumeration, and two of them still leave the YES side above `19/40` and the NO side strictly
below `koGamma ε`. -/
theorem exists_bundledNegProbOp_weighted_diagFree_approx_size {eps : ℝ} (heps : 0 < eps)
    (heps' : eps ≤ 1 / 100) {δ : ℝ} (hδ : 0 < δ) (Gm : DKKMS.WeightedBundledGame) :
    ∃ H : BundledNegProbOp,
      (∀ a, H.op.A a a = 0) ∧
      H.n ≤ (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Gm.sA ∧
      ((Gm.IsUniqueGame ∧ Gm.Yes (1 / 2)) →
        ∃ t : Fin H.n → Bool, 1 / 2 + eps / 9 - δ ≤ H.op.cutFraction t) ∧
      ((Gm.IsUniqueGame ∧ Gm.No (koGamma eps / 2)) →
        ∀ t : Fin H.n → Bool, H.op.cutFraction t ≤ 1 / 2 + koGoodThreshold eps + δ) := by
  classical
  have hgpos := koGamma_pos heps heps'
  obtain ⟨nd, Qd, hQd0, hQd, hndle⟩ := exists_degenerate_diagFree_size hδ
  have hdegsize : nd ≤ (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Gm.sA := by
    have h1 : 2 + ⌈1 / δ⌉₊ ≤ (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊)
        ≤ (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Gm.sA :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hdegen : ∀ t : Fin nd → Bool, Qd.cutFraction t ≤ 1 / 2 + koGoodThreshold eps + δ := by
    intro t
    have h := hQd t
    linarith [koGoodThreshold_pos heps heps']
  by_cases hsA : Gm.sA = 0
  · exact ⟨⟨nd, Qd⟩, hQd0, hdegsize,
      fun h => absurd h.2 (not_yes_of_sA_eq_zero_weighted hsA _), fun _ => hdegen⟩
  by_cases huniq : Gm.IsUniqueGame
  swap
  · exact ⟨⟨nd, Qd⟩, hQd0, hdegsize, fun h => absurd h.1 huniq, fun h => absurd h.1 huniq⟩
  -- one `eta` for the rounding, one for the approximate enumeration
  set eta : ℝ := min (koGamma eps / 8) (1 / 80) with hetadef
  have hetapos : 0 < eta := lt_min (by linarith) (by norm_num)
  have hetag : eta ≤ koGamma eps / 8 := min_le_left _ _
  have heta80 : eta ≤ 1 / 80 := min_le_right _ _
  obtain ⟨mult, M, hMpos, hMsum, hTV⟩ := exists_mult_approx Gm.game.edges Gm.game.weight
    Gm.game.weight_nonneg Gm.game.weight_total hetapos
  have hMpos' : 0 < ∑ e ∈ Gm.game.edges, mult e := by rw [hMsum]; exact hMpos
  have huniq' : ∀ e ∈ Gm.game.edges, ∃ f : Fin Gm.sA → Fin Gm.sB,
      (∀ x y, Gm.game.accepts e x y ↔ f x = y) ∧
      ∀ y : Fin Gm.sB, (Finset.univ.filter fun x => f x = y).card = 1 := by
    intro e he
    obtain ⟨f, hf, hf1⟩ := huniq e he
    refine ⟨f, hf, fun y => ?_⟩
    have h1 := hf1 y
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  obtain ⟨D, Gout, hne, hD, -, hVcard, hyes, hno⟩ := exists_outer_of_weightedData_approx_size
    Gm.game.edges Gm.game.left Gm.game.right mult (fun e => Gm.game.accepts e) hMpos' huniq'
    hetapos
  have : NeZero Gm.sA := ⟨hsA⟩
  have : Nonempty Gout.U := hne
  have : NeZero D := hD
  have heps0 : (0 : ℝ) ≤ eps := le_of_lt heps
  have heps1 : eps ≤ 1 / 2 := by linarith
  -- duplicate the right vertices, then delete the (now tiny) diagonal
  obtain ⟨m, hm, hmδ, hm2, hmle⟩ := exists_dupCount_size hδ
  have : NeZero m := ⟨by omega⟩
  set P : NegProbOp (KOVertex (dupOuter Gout m)) :=
    koOperator eps (dupOuter Gout m) heps0 heps1 with hP
  have hdiag : P.diagMass ≤ 1 / m := diagMass_koOperator_dupOuter_le Gout eps heps0 heps1
  have hlt : P.diagMass < 1 := by linarith
  have hdiagδ : P.diagMass ≤ δ := le_trans hdiag hmδ
  set Q : NegProbOp (KOVertex (dupOuter Gout m)) := P.killDiag hlt with hQ
  set enum := (Fintype.equivFin (KOVertex (dupOuter Gout m))).symm with henum
  refine ⟨⟨Fintype.card (KOVertex (dupOuter Gout m)), Q.reindex enum⟩, fun a => ?_, ?_, ?_, ?_⟩
  · show Q.A (enum a) (enum a) = 0
    simp [hQ]
  · -- the size bound
    show Fintype.card (KOVertex (dupOuter Gout m))
      ≤ (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Gm.sA
    have hcard : Fintype.card (KOVertex (dupOuter Gout m))
        = Fintype.card Gout.V * m * 2 ^ Gm.sA := by
      have h1 : Fintype.card (KOVertex (dupOuter Gout m))
          = Fintype.card ((Gout.V × Fin m) × (Fin Gm.sA → Bool)) :=
        Fintype.card_congr (Equiv.refl _)
      rw [h1, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    rw [hcard, hVcard]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hmle)
  · -- completeness
    rintro ⟨-, x, hx⟩
    have hwv : 1 / 2 - eta
        ≤ wvalue Gm.game.edges Gm.game.left Gm.game.right mult (fun e => Gm.game.accepts e)
            x.labelA x.labelB := by
      have habs := abs_wvalue_sub_value_le Gm mult M hMpos hMsum hTV x.labelA x.labelB
      have hxv : (1 : ℝ) / 2 ≤ Gm.game.value ⟨x.labelA, x.labelB⟩ := hx
      have := abs_le.mp habs
      linarith [this.1]
    obtain ⟨labU, labV, hval⟩ := hyes (1 / 2 - eta) ⟨x.labelA, x.labelB, hwv⟩
    have hval' : 1 / 2 - eta - eta
        ≤ UniqueGames.longCodeOuterValue (dupOuter Gout m) labU (fun p => labV p.1) := by
      rw [longCodeOuterValue_dupOuter_comp_fst Gout hm labU labV]; exact hval
    refine ⟨fun a => koDictatorCut (dupOuter Gout m) (fun p => labV p.1) (enum a), ?_⟩
    rw [NegProbOp.cutFraction_reindex_comp]
    have hPcut : 1 / 2 + eps / 9
        ≤ P.cutFraction (koDictatorCut (dupOuter Gout m) (fun p => labV p.1)) := by
      refine le_trans ?_ (koCutFraction_dictatorCut_ge eps (dupOuter Gout m) labU
        (fun p => labV p.1) heps0 heps1)
      have hv : (19 : ℝ) / 40
          ≤ UniqueGames.longCodeOuterValue (dupOuter Gout m) labU (fun p => labV p.1) := by
        linarith
      have hsq : (2 : ℝ) / 9
          ≤ (UniqueGames.longCodeOuterValue (dupOuter Gout m) labU
              (fun p => labV p.1)) ^ 2 := by nlinarith
      nlinarith [heps0, hsq]
    have habs := P.abs_cutFraction_sub_killDiag_le hlt hdiagδ
      (koDictatorCut (dupOuter Gout m) (fun p => labV p.1))
    have h2 := (abs_le.mp habs).2
    linarith
  · -- soundness
    rintro ⟨-, hNo⟩ t
    by_contra hcon
    have hgt : 1 / 2 + koGoodThreshold eps + δ ≤ (Q.reindex enum).cutFraction t := by
      linarith [not_le.mp hcon]
    rw [NegProbOp.cutFraction_reindex] at hgt
    have habs := P.abs_cutFraction_sub_killDiag_le hlt hdiagδ (fun v => t (enum.symm v))
    have h1 := (abs_le.mp habs).1
    have hPcut : 1 / 2 + koGoodThreshold eps ≤ P.cutFraction (fun v => t (enum.symm v)) := by
      linarith
    obtain ⟨labU, labV, hval⟩ :=
      koReduction_soundness (dupOuter Gout m) heps heps' heps1 _ hPcut
    obtain ⟨labV', hle⟩ := exists_longCodeOuterValue_le_of_dupOuter Gout hm labU labV
    have hbound : ∀ lA lB,
        wvalue Gm.game.edges Gm.game.left Gm.game.right mult (fun e => Gm.game.accepts e) lA lB
          ≤ koGamma eps / 2 + eta := by
      intro lA lB
      have habs2 := abs_wvalue_sub_value_le Gm mult M hMpos hMsum hTV lA lB
      have hv := hNo ⟨lA, lB⟩
      have := abs_le.mp habs2
      linarith [this.2]
    have hle2 := hno (koGamma eps / 2 + eta) hbound labU labV'
    linarith

end

end UniqueGames.KhotODonnell
