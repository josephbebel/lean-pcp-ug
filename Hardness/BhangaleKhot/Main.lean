import Hardness.BhangaleKhot.Completeness
import Hardness.BhangaleKhot.Soundness
import Hardness.BhangaleKhot.UGInstance
import UniqueGames.DKKMS.MainResult.Weighted

/-!
# Bhangale–Khot Theorem 1.2: Unique Games with strong value, from `3`-Lin

Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half* (ToC v018a005), Theorem 1.2:
for every `δ > 0` it is NP-hard, given a Unique Game `G`, to distinguish
`sval(G) ≥ 1/2 - δ` from `val(G) ≤ δ`.  The proof composes the folded `2`-to-`1` game of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS, *Towards a proof of the 2-to-1 games conjecture?*) with
the split of §3.4: Lemma 3.12 (`splitGame_completeness_of_degBound`) for YES and
Lemma 3.15 (`splitGame_soundness`) for NO.

## Contents

* `mainTheorem` — the explicit-map statement: for every `δ > 0` there are `ε₀`, `ℓ`, `k`, `β`
  such that on every non-degenerate regular `3`-Lin instance the explicit split game
  `splitGame I.regular.thin β …` is a Unique Game, has an assignment of strong value
  `≥ 1/2 - δ` under `Gap3LinYes ε₀`, and has value `≤ δ` under `Gap3LinNo s`.
* `relabelGame` and its transfer lemmas — a weighted game relabelled along per-vertex label
  equivalences has the same `value` and `strongValue`, assignment by assignment, both ways.
* `splitUG` — the split game as a `UGInstance` over the uniform alphabet `Fin (2^{ℓ-1})`
  (paper Definition 2.1), via `splitLabelEquiv` and `UniqueGames.DKKMS.ThreeLin.bAlphabetEquiv`; the
  permutation of an edge is the projection read through the two equivalences.
* `mainTheorem_ug` — `mainTheorem` for `splitUG`, in terms of `sval` and `val`.
* `gapReduces_ug` — the `GapReduces` corollary from `Gap3LinHardness`.  `GapReduces` alone is
  vacuous (see its docstring); `mainTheorem` / `mainTheorem_ug` are the substantive statements.

## The non-degeneracy restriction

As in DKKMS (`UniqueGames.DKKMS.NonDegenerate`), the split game needs a legitimate `k`-tuple and
`k^3 ≤ n`.  `mainTheorem` and `mainTheorem_ug` are stated on `NonDegenerate k I` only.
`gapReduces_ug` is total: on degenerate instances its map tests the source YES promise and emits
an explicit perfect (`perfectUG`) or low-value (`cyclicUG`, value exactly `1/L`) Unique Game,
exactly as `UniqueGames.DKKMS.weightedMainResult` does with its fallback games.
-/

noncomputable section

namespace Hardness.BhangaleKhot

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin UniqueGames.ConstantRegime Module

open scoped BigOperators
open Boolean Grassmann

/-! ## Relabelling a weighted game along per-vertex label equivalences -/

section Relabel

variable {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
variable {LA' : A → Type*} {LB' : B → Type*}
variable (G : UniqueGames.DKKMS.WeightedGame A B Ed LA LB) (eA : ∀ a, LA a ≃ LA' a) (eB : ∀ b, LB b ≃ LB' b)

/-- The game `G` with its labels renamed along `eA`, `eB`: same edges, weights and endpoints,
and the constraint read through the inverse equivalences. -/
def relabelGame : UniqueGames.DKKMS.WeightedGame A B Ed LA' LB' where
  edges := G.edges
  weight := G.weight
  left := G.left
  right := G.right
  accepts e σ σ' := G.accepts e ((eA _).symm σ) ((eB _).symm σ')
  weight_nonneg := G.weight_nonneg
  weight_total := G.weight_total

variable {G eA eB}

/-- An assignment of `G`, transported to the relabelled game. -/
def relabelAsg (c : G.Assignment) : (relabelGame G eA eB).Assignment where
  labelA a := eA a (c.labelA a)
  labelB b := eB b (c.labelB b)

/-- An assignment of the relabelled game, transported back to `G`. -/
def unrelabelAsg (c : (relabelGame G eA eB).Assignment) : G.Assignment where
  labelA a := (eA a).symm (c.labelA a)
  labelB b := (eB b).symm (c.labelB b)

theorem relabelAsg_unrelabelAsg (c : (relabelGame G eA eB).Assignment) :
    relabelAsg (unrelabelAsg c) = c := by
  cases c
  simp [relabelAsg, unrelabelAsg]

theorem satisfies_relabelAsg (c : G.Assignment) (e : Ed) :
    (relabelGame G eA eB).Satisfies (relabelAsg c) e ↔ G.Satisfies c e := by
  simp [UniqueGames.DKKMS.WeightedGame.Satisfies, relabelGame, relabelAsg]

theorem fullySat_relabelAsg (c : G.Assignment) (a : A) :
    WeightedGame.FullySat (relabelGame G eA eB) (relabelAsg c) a ↔ WeightedGame.FullySat G c a := by
  unfold WeightedGame.FullySat
  simp only [satisfies_relabelAsg]
  rfl

/-- **Relabelling preserves `value`**: `relabelAsg c` has the same value as `c`. -/
theorem value_relabelAsg (c : G.Assignment) :
    (relabelGame G eA eB).value (relabelAsg c) = G.value c := by
  classical
  unfold UniqueGames.DKKMS.WeightedGame.value wexp
  refine Finset.sum_congr rfl fun e _ => ?_
  exact congrArg _ (if_congr (satisfies_relabelAsg c e) rfl rfl)

/-- **Relabelling preserves `strongValue`**: `relabelAsg c` has the same strong value as `c`. -/
theorem strongValue_relabelAsg (c : G.Assignment) :
    WeightedGame.strongValue (relabelGame G eA eB) (relabelAsg c)
      = WeightedGame.strongValue G c := by
  classical
  unfold WeightedGame.strongValue wexp
  refine Finset.sum_congr rfl fun e _ => ?_
  exact congrArg _ (if_congr (fullySat_relabelAsg c (G.left e)) rfl rfl)

theorem value_unrelabelAsg (c : (relabelGame G eA eB).Assignment) :
    G.value (unrelabelAsg c) = (relabelGame G eA eB).value c := by
  conv_rhs => rw [← relabelAsg_unrelabelAsg c]
  rw [value_relabelAsg]

theorem strongValue_unrelabelAsg (c : (relabelGame G eA eB).Assignment) :
    WeightedGame.strongValue G (unrelabelAsg c)
      = WeightedGame.strongValue (relabelGame G eA eB) c := by
  conv_rhs => rw [← relabelAsg_unrelabelAsg c]
  rw [strongValue_relabelAsg]

end Relabel

/-! ## Counting the labels of a split vertex -/

/-- A nonzero vector of `S` cuts `LocalFun S` into two halves: exactly half of the local
functions take the value `t` at it. -/
theorem two_mul_natCard_localFun_apply_eq {V : Type*} [AddCommGroup V] [Module F2 V]
    {S : Submodule F2 V} [Module.Finite F2 S] {v : S} (hv : v ≠ 0) (t : F2) :
    2 * Nat.card {σ : LocalFun S // σ v = t} = 2 ^ finrank F2 S := by
  classical
  have : Finite (LocalFun S) := Module.finite_of_finite F2
  -- every fibre of evaluation at `v` is a translate of the fibre over `0`
  have hfib : ∀ u : F2, Nat.card {σ : LocalFun S // σ v = u}
      = Nat.card {σ : LocalFun S // σ v = 0} := by
    intro u
    obtain ⟨σ₀, hσ₀⟩ := exists_localFun_apply_eq hv u
    refine Nat.card_congr
      { toFun := fun σ => ⟨σ.1 - σ₀, by simp [σ.2, hσ₀]⟩
        invFun := fun σ => ⟨σ.1 + σ₀, by simp [σ.2, hσ₀]⟩
        left_inv := fun σ => by ext; simp
        right_inv := fun σ => by ext; simp }
  have : Fintype (LocalFun S) := Fintype.ofFinite _
  have hsum : Nat.card (LocalFun S) = ∑ u : F2, Nat.card {σ : LocalFun S // σ v = u} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fun σ : LocalFun S => σ v), Nat.card_sigma]
  rw [← natCard_localFun S, hsum, Finset.sum_congr rfl fun u _ => hfib u, Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul, hfib t]

section SplitUG

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

omit [Fintype E] [Fintype (Space ι)] in
/-- **A split vertex has `2^{ℓ-1}` labels**: half of the `2^ℓ` linear functions on `R_𝒞` take
the prescribed value at the nonzero `x`. -/
theorem natCard_splitLabel {hthin : inst.PairwiseThin} (hell1 : 1 ≤ ell)
    (s : SplitVertex hthin k ell) : Nat.card (SplitLabel s) = 2 ^ (ell - 1) := by
  have h := two_mul_natCard_localFun_apply_eq (S := s.1.repSpace) s.2.1.2 (bitF2 s.2.2)
  rw [FoldedVertex.finrank_repSpace] at h
  have h2 : (2 : ℕ) ^ ell = 2 * 2 ^ (ell - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  change Nat.card {σ : LocalFun s.1.repSpace // σ s.2.1.1 = bitF2 s.2.2} = _
  omega

instance instFiniteSplitLabel {hthin : inst.PairwiseThin} (s : SplitVertex hthin k ell) :
    Finite (SplitLabel s) := by
  have : Finite (LocalFun s.1.repSpace) := Module.finite_of_finite F2
  unfold SplitLabel
  infer_instance

/-- **The split alphabet is `Fin (2^{ℓ-1})`.**  The choice of bijection is arbitrary; the
constraint is transported along it. -/
def splitLabelEquiv {hthin : inst.PairwiseThin} (hell1 : 1 ≤ ell) (s : SplitVertex hthin k ell) :
    SplitLabel s ≃ Fin (2 ^ (ell - 1)) :=
  (Finite.equivFin _).trans (finCongr (natCard_splitLabel hell1 s))

variable {hthin : inst.PairwiseThin} {β : ℝ} {h0 : 0 ≤ β} {h1 : β ≤ 1}
  {hne : (legitTuples inst k).Nonempty} {hell : ell ≤ k} {hlk : ell + 2 < k}

/-- The split constraint of `e`, read through the two alphabet equivalences: the left label
`σ ∈ Fin (2^{ℓ-1})` goes to the index of the projection of its split label. -/
def splitPermFun (hell1 : 1 ≤ ell) (e : SplitEdge hthin ell k) :
    Fin (2 ^ (ell - 1)) → Fin (2 ^ (ell - 1)) := fun σ =>
  bAlphabetEquiv (bVertexOf e.1.2)
    ((foldedEdgeOf hthin e.1.2).projection ((splitLabelEquiv hell1 (splitLeft e)).symm σ).1)

/-- **Paper Claim 3.4, as injectivity**: two split labels of `𝒞_{x,b}` with the same projection
are equal.  Unlike `splitGame_isUniqueGame` this holds for every edge index, listed or not. -/
theorem splitProjection_injective (hell1 : 1 ≤ ell) (e : SplitEdge hthin ell k) :
    Function.Injective fun σ : SplitLabel (splitLeft e) =>
      (foldedEdgeOf hthin e.1.2).projection σ.1 := by
  intro σ₁ σ₂ h
  have hc := card_projection_bit (foldedEdgeOf hthin e.1.2) hell1
    (v := ⟨(goodEdgeGeom hthin e.1).xOf e.2.1.1, (goodEdgeGeom hthin e.1).xOf_mem _⟩)
    ((goodEdgeGeom hthin e.1).xOf_not_mem e.2.1.2) (bitF2 e.2.2)
    ((foldedEdgeOf hthin e.1.2).projection σ₁.1)
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 hc
  have := hsub.elim ⟨σ₁, rfl⟩ ⟨σ₂, h.symm⟩
  exact congrArg Subtype.val this

theorem splitPermFun_bijective (hell1 : 1 ≤ ell) (e : SplitEdge hthin ell k) :
    Function.Bijective (splitPermFun hell1 e) := by
  refine Finite.injective_iff_bijective.1 fun σ₁ σ₂ h => ?_
  have h' := (bAlphabetEquiv _).injective h
  exact (splitLabelEquiv hell1 (splitLeft e)).symm.injective
    (splitProjection_injective hell1 e h')

/-- The permutation `π_e` of a split edge (`perm e σ' = σ` iff `σ` projects to `σ'`). -/
def splitPerm (hell1 : 1 ≤ ell) (e : SplitEdge hthin ell k) : Equiv.Perm (Fin (2 ^ (ell - 1))) :=
  (Equiv.ofBijective _ (splitPermFun_bijective hell1 e)).symm

variable (hthin β h0 h1 hne hell hlk) in
/-- **`UG_fol` as a Unique Games instance over `[2^{ℓ-1}]`** (paper Definition 2.1): the split
game with both alphabets identified with `Fin (2^{ℓ-1})` and the permutation constraint
`splitPerm`. -/
def splitUG (hell1 : 1 ≤ ell) :
    UGInstance (SplitVertex hthin k ell) (BVertex ι ell) (SplitEdge hthin ell k) (2 ^ (ell - 1))
    where
  game := relabelGame (splitGame hthin β h0 h1 hne hell hlk hell1)
    (fun s => splitLabelEquiv hell1 s) (fun b => bAlphabetEquiv b)
  perm := splitPerm hell1
  accepts_iff e σ σ' := by
    change (foldedEdgeOf hthin e.1.2).projection ((splitLabelEquiv hell1 (splitLeft e)).symm σ).1
        = (bAlphabetEquiv (bVertexOf e.1.2)).symm σ' ↔ _
    rw [splitPerm, Equiv.symm_apply_eq, Equiv.ofBijective_apply, eq_comm, splitPermFun]
    exact Equiv.eq_symm_apply _

variable {hell1 : 1 ≤ ell}

/-- A split-game assignment as a labeling of `splitUG`. -/
abbrev toSplitUG (c : (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment) :
    (splitUG hthin β h0 h1 hne hell hlk hell1).Labeling :=
  relabelAsg c

/-- A labeling of `splitUG` as a split-game assignment. -/
abbrev ofSplitUG (c : (splitUG hthin β h0 h1 hne hell hlk hell1).Labeling) :
    (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment :=
  unrelabelAsg c

theorem sval_toSplitUG (c : (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment) :
    (splitUG hthin β h0 h1 hne hell hlk hell1).sval (toSplitUG c)
      = WeightedGame.strongValue (splitGame hthin β h0 h1 hne hell hlk hell1) c :=
  strongValue_relabelAsg c

theorem val_toSplitUG (c : (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment) :
    (splitUG hthin β h0 h1 hne hell hlk hell1).val (toSplitUG c)
      = (splitGame hthin β h0 h1 hne hell hlk hell1).value c :=
  value_relabelAsg c

theorem val_ofSplitUG (c : (splitUG hthin β h0 h1 hne hell hlk hell1).Labeling) :
    (splitGame hthin β h0 h1 hne hell hlk hell1).value (ofSplitUG c)
      = (splitUG hthin β h0 h1 hne hell hlk hell1).val c :=
  value_unrelabelAsg c

theorem sval_ofSplitUG (c : (splitUG hthin β h0 h1 hne hell hlk hell1).Labeling) :
    WeightedGame.strongValue (splitGame hthin β h0 h1 hne hell hlk hell1) (ofSplitUG c)
      = (splitUG hthin β h0 h1 hne hell hlk hell1).sval c :=
  strongValue_unrelabelAsg c

end SplitUG

/-! ## Theorem 1.2 -/

/-- **The parameter arithmetic of Theorem 1.2.**  Given the soundness threshold `ℓ₀` of
`splitGame_soundness` at `δ/4`, the alphabet threshold `t` and a target `δ`, there is `ℓ ≥ 1`,
`ℓ ≥ ℓ₀`, `ℓ - 1 ≥ t`, and for every `k₀` some `k ≥ k₀` with `ℓ + 2 < k` and
`2^{ℓ+2}/2^k ≤ δ/4`. -/
theorem main_params {δ : ℝ} (hδ : 0 < δ) (ℓ₀ t : ℕ) :
    ∃ ell : ℕ, ℓ₀ ≤ ell ∧ 1 ≤ ell ∧ t ≤ ell - 1 ∧ ∀ k₀ : ℕ, ∃ k : ℕ, k₀ ≤ k ∧ ell + 2 < k ∧
      (2 : ℝ) ^ (ell + 2) / 2 ^ k ≤ δ / 4 := by
  refine ⟨max ℓ₀ (t + 1), le_max_left _ _, by omega, by omega, fun k₀ => ?_⟩
  set ell := max ℓ₀ (t + 1)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 : ℝ) ^ (ell + 2) * 4 / δ < 2 ^ n :=
    pow_unbounded_of_one_lt _ (by norm_num)
  refine ⟨max (max k₀ (ell + 3)) n, by omega, by omega, ?_⟩
  have hnk : (2 : ℝ) ^ n ≤ 2 ^ max (max k₀ (ell + 3)) n :=
    pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  rw [div_le_iff₀ (by positivity)]
  have := lt_of_lt_of_le hn hnk
  rw [div_lt_iff₀ hδ] at this
  linarith

/-- `1/2^t < δ` gives `1/2^{ℓ-1} ≤ δ` once `t ≤ ℓ - 1`. -/
theorem inv_two_pow_le {δ : ℝ} {t ell : ℕ} (ht : 1 / δ < (2 : ℝ) ^ t) (hδ : 0 < δ)
    (htell : t ≤ ell - 1) : (((2 ^ (ell - 1) : ℕ) : ℝ))⁻¹ ≤ δ := by
  have htm : (2 : ℝ) ^ t ≤ ((2 ^ (ell - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) htell
  have h1m : 1 / δ < ((2 ^ (ell - 1) : ℕ) : ℝ) := ht.trans_le htm
  have hmreal : (0 : ℝ) < ((2 ^ (ell - 1) : ℕ) : ℝ) := by positivity
  rw [inv_le_iff_one_le_mul₀' hmreal]
  rw [div_lt_iff₀ hδ] at h1m
  linarith

/-- **Bhangale–Khot Theorem 1.2, explicit-map form.**  Let `s < 1`.  For every `δ > 0` there
are `ε₀ ∈ (0, 1 - s)`, `ℓ ≥ 1`, `k` and `β ∈ (0, 1]` such that for every non-degenerate regular
`3`-Lin instance `I`, the explicit split game `UG_fol = splitGame I.regular.thin β …`:
* is a Unique Game;
* (completeness) if a `(1 - ε₀)`-fraction of the equations of `I` is satisfiable, has an
  assignment of strong value at least `1/2 - δ`;
* (soundness) if at most an `s`-fraction is satisfiable, has value at most `δ` under every
  assignment.

The alphabet size `2^{ℓ-1}` is at least `1/δ` (used by the fallback of `gapReduces_ug`). -/
theorem mainTheorem (s : ℝ) (hs1 : s < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 - s ∧
      ∃ (ell k : ℕ) (β : ℝ) (hβ : 0 < β ∧ β ≤ 1) (hell : ell ≤ k) (hlk : ell + 2 < k)
        (hell1 : 1 ≤ ell), (((2 ^ (ell - 1) : ℕ) : ℝ))⁻¹ ≤ δ ∧
        ∀ (I : BundledThreeLin) (hnd : NonDegenerate k I),
          (splitGame I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1).IsUniqueGame ∧
          (Gap3LinYes ε₀ I → ∃ c, 1 / 2 - δ ≤ WeightedGame.strongValue
            (splitGame I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1) c) ∧
          (Gap3LinNo s I → ∀ c,
            (splitGame I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1).value c ≤ δ) := by
  classical
  intro δ hδ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 1 / δ < (2 : ℝ) ^ t := pow_unbounded_of_one_lt _ (by norm_num)
  obtain ⟨ℓ₀, hl⟩ := splitGame_soundness s hs1 (δ / 4) (by linarith)
  obtain ⟨ell, hℓ₀, hell1, htell, hkex⟩ := main_params hδ ℓ₀ t
  obtain ⟨k₀, hk⟩ := hl ell hℓ₀
  obtain ⟨k, hk₀, hlk, htail⟩ := hkex k₀
  obtain ⟨β, hβ, hmain⟩ := hk k hk₀
  obtain ⟨C, hCpos, hdeg⟩ := exists_tupleDeg_bound k
  have hell_le : ell ≤ k := by omega
  have hkpos : 0 < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hmpos : 0 < 1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k := by
    have : (2 : ℝ) ^ (ell + 2) / 2 ^ k < 1 := by
      rw [div_lt_one (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) hlk
    linarith
  let εraw := δ * (1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k) / (C * k)
  let ε₀ := min εraw ((1 - s) / 2)
  have hεraw : 0 < εraw := by
    dsimp [εraw]
    positivity
  have hε₀ : 0 < ε₀ := lt_min hεraw (by linarith)
  have hε₀raw : ε₀ ≤ εraw := min_le_left _ _
  have hε₀gap : ε₀ < 1 - s := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨ε₀, hε₀, hε₀gap, ell, k, β, hβ, hell_le, hlk, hell1, inv_two_pow_le ht hδ htell,
    fun I hnd => ⟨splitGame_isUniqueGame, ?_, ?_⟩⟩
  · -- YES: Lemma 3.12 with loss at most `δ`
    rintro ⟨α, hsat⟩
    have hgood : 1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k ≤ goodMass I.inst β ell k :=
      one_sub_le_goodMass hβ.1.le hβ.2 hnd.1 hell_le
    have hgpos : 0 < goodMass I.inst β ell k := by linarith
    have hdegI : ∀ e : Fin I.m, (tupleDeg I.inst k e : ℝ) * (Fintype.card (Fin I.m) : ℝ)
        ≤ C * k * ((legitTuples I.inst k).card : ℝ) := by
      intro e
      rw [Fintype.card_fin]
      exact hdeg I e
    have hparam : ε₀ * C * k / goodMass I.inst β ell k ≤ δ := by
      rw [div_le_iff₀ hgpos]
      calc
        ε₀ * C * k ≤ εraw * C * k := by gcongr
        _ = δ * (1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k) := by
          dsimp [εraw]
          field_simp
        _ ≤ δ * goodMass I.inst β ell k := by nlinarith
    refine ⟨splitCompletenessAssignment I.regular.thin hβ.1.le hβ.2 hnd.1 hell_le hlk hell1 α, ?_⟩
    have := splitGame_completeness_of_degBound (hthin := I.regular.thin) (h0 := hβ.1.le)
      (h1 := hβ.2) (hne := hnd.1) (hell := hell_le) (hlk := hlk) (hell1 := hell1)
      hsat hε₀.le hCpos.le hdegI
    linarith
  · -- NO: Lemma 3.15 at `δ/4`, plus the discarded mass
    intro hno c
    have := hmain I hno hnd.1 hnd.2 hell_le hlk hell1 c
    linarith

/-- **Bhangale–Khot Theorem 1.2 for the Unique Games instance `splitUG`** (paper
Definition 2.1, alphabet `[2^{ℓ-1}]`): YES instances have a labeling with `sval ≥ 1/2 - δ`, NO
instances have `val ≤ δ` for every labeling. -/
theorem mainTheorem_ug (s : ℝ) (hs1 : s < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 - s ∧
      ∃ (ell k : ℕ) (β : ℝ) (hβ : 0 < β ∧ β ≤ 1) (hell : ell ≤ k) (hlk : ell + 2 < k)
        (hell1 : 1 ≤ ell), (((2 ^ (ell - 1) : ℕ) : ℝ))⁻¹ ≤ δ ∧
        ∀ (I : BundledThreeLin) (hnd : NonDegenerate k I),
          (Gap3LinYes ε₀ I → ∃ c, 1 / 2 - δ ≤
            (splitUG I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1).sval c) ∧
          (Gap3LinNo s I → ∀ c,
            (splitUG I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1).val c ≤ δ) := by
  intro δ hδ
  obtain ⟨ε₀, hε₀, hgap, ell, k, β, hβ, hell, hlk, hell1, hL, h⟩ := mainTheorem s hs1 δ hδ
  refine ⟨ε₀, hε₀, hgap, ell, k, β, hβ, hell, hlk, hell1, hL, fun I hnd => ⟨?_, ?_⟩⟩
  · intro hy
    obtain ⟨c, hc⟩ := (h I hnd).2.1 hy
    exact ⟨toSplitUG c, by rw [sval_toSplitUG]; exact hc⟩
  · intro hno c
    rw [← val_ofSplitUG]
    exact (h I hnd).2.2 hno _

/-! ## Bundled Unique Games and the fallback games -/

/-- **A Unique Games instance with its types bundled** (paper Definition 2.1), the target type of
`gapReduces_ug`.  The vertex and edge types live in `Type`, as in the soundness
statements of §§4–6. -/
structure BundledUG : Type 1 where
  /-- The left vertices. -/
  A : Type
  /-- The right vertices. -/
  B : Type
  /-- The edge index. -/
  Ed : Type
  /-- The alphabet size. -/
  L : ℕ
  /-- The instance. -/
  ug : UGInstance A B Ed L

namespace BundledUG

/-- The YES side of Theorem 1.2: some labeling has `sval ≥ 1/2 - δ`. -/
def StrongYes (δ : ℝ) (G : BundledUG) : Prop :=
  ∃ c : G.ug.Labeling, 1 / 2 - δ ≤ G.ug.sval c

/-- The NO side of Theorem 1.2: every labeling has `val ≤ δ`. -/
def No (δ : ℝ) (G : BundledUG) : Prop :=
  ∀ c : G.ug.Labeling, G.ug.val c ≤ δ

end BundledUG

/-- **The perfect Unique Game** over `[L]`: one edge with the identity constraint. -/
def perfectUG (L : ℕ) : UGInstance Unit Unit Unit L where
  game :=
    { edges := Finset.univ
      weight := fun _ => 1
      left := fun _ => ()
      right := fun _ => ()
      accepts := fun _ σ σ' => Equiv.refl (Fin L) σ' = σ
      weight_nonneg := fun _ _ => zero_le_one
      weight_total := by simp }
  perm := fun _ => Equiv.refl _
  accepts_iff := fun _ _ _ => Iff.rfl

/-- The constant labeling of `perfectUG` is fully satisfying: `sval = 1`. -/
theorem perfectUG_sval (L : ℕ) [NeZero L] :
    (perfectUG L).sval ⟨fun _ => 0, fun _ => 0⟩ = 1 := by
  classical
  have hf : ∀ e, WeightedGame.FullySat (perfectUG L).game ⟨fun _ => 0, fun _ => 0⟩
      ((perfectUG L).game.left e) :=
    fun _ _ _ _ _ => rfl
  simp only [UGInstance.sval, WeightedGame.strongValue, wexp, hf, ite_true, mul_one]
  exact (perfectUG L).game.weight_total

/-- **The cyclic Unique Game** over `[L]`: one left and one right vertex, joined by `L` equally
weighted edges, edge `j` demanding `σ' + j = σ`.  Every labeling satisfies exactly one edge. -/
def cyclicUG (L : ℕ) [NeZero L] : UGInstance Unit Unit (Fin L) L where
  game :=
    { edges := Finset.univ
      weight := fun _ => (L : ℝ)⁻¹
      left := fun _ => ()
      right := fun _ => ()
      accepts := fun j σ σ' => Equiv.addRight j σ' = σ
      weight_nonneg := fun _ _ => by positivity
      weight_total := by
        have : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
        simp [Finset.card_univ, this] }
  perm := fun j => Equiv.addRight j
  accepts_iff := fun _ _ _ => Iff.rfl

/-- **`cyclicUG` has value exactly `1/L`.** -/
theorem cyclicUG_val (L : ℕ) [NeZero L] (c : (cyclicUG L).Labeling) :
    (cyclicUG L).val c = (L : ℝ)⁻¹ := by
  classical
  unfold UGInstance.val UniqueGames.DKKMS.WeightedGame.value wexp
  have h : ∀ j ∈ (cyclicUG L).game.edges,
      (cyclicUG L).game.weight j * (if (cyclicUG L).game.Satisfies c j then (1 : ℝ) else 0)
        = (L : ℝ)⁻¹ * (if c.labelA () - c.labelB () = j then (1 : ℝ) else 0) := by
    intro j _
    have hs : (cyclicUG L).game.Satisfies c j ↔ c.labelA () - c.labelB () = j := by
      change c.labelB () + j = c.labelA () ↔ _
      constructor
      · intro h
        rw [← h]
        abel
      · intro h
        rw [← h]
        abel
    rw [if_congr hs rfl rfl]
    rfl
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Finset.sum_ite_eq]
  simp [cyclicUG]

/-! ## The gap-reduction corollary -/

open Classical in
/-- **Theorem 1.2 as a gap reduction from the `3`-Lin hardness hypothesis.**  Assuming the
cited `Gap3LinHardness srcYes srcNo s` (the PCP theorem plus regularization), for every `δ > 0`
there is an alphabet size `L` such that the source promise problem reduces to distinguishing
Unique Games over `[L]` with `sval ≥ 1/2 - δ` from those with `val ≤ δ`.

The map is total.  On `NonDegenerate k` instances it is the explicit `splitUG` of
`mainTheorem_ug`; on the remaining (degenerate) `3`-Lin instances it decides the source YES
promise and emits `perfectUG` (YES) or `cyclicUG` (value `1/L ≤ δ`).  This is sound because
`ε₀ < 1 - s` makes the two `3`-Lin promises disjoint — the same device as
`UniqueGames.DKKMS.weightedMainResult`.  As the docstring of `UniqueGames.DKKMS.GapReduces` explains, a `GapReduces`
statement with an arbitrary map is vacuous on its own; `mainTheorem` and `mainTheorem_ug` are the
substantive statements, and this corollary only records how they compose. -/
theorem gapReduces_ug {S : Type*} {srcYes srcNo : S → Prop} {s : ℝ}
    (h3 : Gap3LinHardness srcYes srcNo s) :
    ∀ δ : ℝ, 0 < δ → ∃ L : ℕ,
      GapReduces srcYes srcNo
        (fun G : BundledUG => G.L = L ∧ G.StrongYes δ)
        (fun G : BundledUG => G.L = L ∧ G.No δ) := by
  intro δ hδ
  obtain ⟨ε₀, hε₀, hgap, ell, k, β, hβ, hell, hlk, hell1, hL, h⟩ := mainTheorem_ug s h3.1 δ hδ
  refine ⟨2 ^ (ell - 1), GapReduces.trans (h3.2 ε₀ hε₀) ?_⟩
  let f : BundledThreeLin → BundledUG := fun I =>
    if hnd : NonDegenerate k I then
      ⟨_, _, _, _, splitUG I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1⟩
    else if Gap3LinYes ε₀ I then ⟨_, _, _, _, perfectUG (2 ^ (ell - 1))⟩
    else ⟨_, _, _, _, cyclicUG (2 ^ (ell - 1))⟩
  refine ⟨f, fun I hy => ?_, fun I hno => ?_⟩
  · by_cases hnd : NonDegenerate k I
    · dsimp only [f]
      rw [dite_eq_left hnd]
      exact ⟨rfl, (h I hnd).1 hy⟩
    · dsimp only [f]
      rw [dite_eq_right hnd, ite_eq_left hy]
      refine ⟨rfl, ⟨fun _ => 0, fun _ => 0⟩, ?_⟩
      change 1 / 2 - δ ≤ (perfectUG (2 ^ (ell - 1))).sval ⟨fun _ => 0, fun _ => 0⟩
      rw [perfectUG_sval]
      linarith
  · by_cases hnd : NonDegenerate k I
    · dsimp only [f]
      rw [dite_eq_left hnd]
      exact ⟨rfl, (h I hnd).2 hno⟩
    · have hny : ¬ Gap3LinYes ε₀ I := by
        rintro ⟨α, hα⟩
        have := hno α
        linarith
      dsimp only [f]
      rw [dite_eq_right hnd, ite_eq_right hny]
      refine ⟨rfl, fun c => ?_⟩
      change (cyclicUG (2 ^ (ell - 1))).val c ≤ δ
      rw [cyclicUG_val]
      exact_mod_cast hL

end Hardness.BhangaleKhot
