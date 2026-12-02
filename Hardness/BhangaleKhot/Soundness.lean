import Hardness.BhangaleKhot.DistX
import UniqueGames.DKKMS.MainResult.Section53

/-!
# Bhangale–Khot §3.4: soundness of the split game (Lemma 3.15)

Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half* (ToC v018a005), §3.4.  An assignment
to the split Unique Game `UG_fol` (`splitGame`) can be turned into an assignment to the folded
`2`-to-`1` game `G_fol` (`UniqueGames.DKKMS.ThreeLin.foldedGame`) of at least half its value
(`splitGame_value_le`).  With the soundness of the folded game of Dinur–Khot–Kindler–Minzer–Safra
(DKKMS; `UniqueGames.DKKMS.ThreeLin.foldedGame_soundness`) this gives `splitGame_soundness`: on
`s`-unsatisfiable `3`-Lin instances, every assignment to `UG_fol` has value at most
`2 (δ + 2^{ℓ+2}/2^k)`.

## Proof

The paper argues via agreement and DKKMS Lemma 3.6, because its split constraint aggregates over
every class member.  Here the folded constraint is already the witness projection
(`FoldedEdge.accepts_iff`), and so is the split constraint, so a direct argument works.

* **Per edge** (`sum_split_sat_le`).  For a good edge `x` of class `𝒞`, the split edges over
  `x` draw `y ∈ Y_x` and a bit `b`; by Claim 3.3 (`SplitGeom.sum_Y_div_card`) `xOf y` is uniform
  on `X_x = R_𝒞 \ (H_U + L')`, which has `2^{ℓ-1}` elements and sits inside `R_𝒞 \ {0}`, which has
  `2^ℓ - 1`.  So the split acceptance over `x` is at most `2 ·` the average over all copies
  `(v, b) ∈ (R_𝒞 \ {0}) × {0,1}` of `[proj σ_{𝒞,v,b} = τ]`.
* **Per class** (`exists_choice_weighted_avg_le`).  Grouping the edges by class, the weighted
  average over copies is at most the value at a best copy `(v_𝒞, b_𝒞)` of each class; labelling
  `𝒞` by `σ_{𝒞, v_𝒞, b_𝒞}` gives the folded assignment.
-/

noncomputable section

namespace Hardness.BhangaleKhot

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin UniqueGames.ConstantRegime Module

open scoped BigOperators
open Boolean

/-! ## Generic averaging -/

/-- `a / P ≤ 2a / M` when `0 < M ≤ 2P` and `a ≥ 0`. -/
theorem div_le_two_mul_div {a P M : ℝ} (ha : 0 ≤ a) (hM : 0 < M) (hMP : M ≤ 2 * P) :
    a / P ≤ 2 * a / M := by
  have hP : 0 < P := by linarith
  rw [div_le_div_iff₀ hP hM]
  nlinarith

/-- Some point of a nonempty finite type is at least the average. -/
theorem exists_ge_fintype_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a, (∑ s, f s) / Fintype.card α ≤ f a := by
  obtain ⟨a, ha⟩ := Finite.exists_max f
  refine ⟨a, ?_⟩
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hcard]
  have := Finset.sum_le_card_nsmul Finset.univ f (f a) (fun s _ => ha s)
  rw [Finset.card_univ, nsmul_eq_mul] at this
  linarith

/-- **Choosing a best copy per class.**  Edges `x` carry a class `cls x`, each class `C` a finite
nonempty set of copies `S C`, and `g x s` is the payoff of edge `x` at copy `s` of its class.
Then a single choice of copy per class does at least as well as the per-edge average over
copies. -/
theorem exists_choice_weighted_avg_le {X κ : Type*} [DecidableEq κ] (S : κ → Type*)
    [∀ C, Fintype (S C)] [∀ C, Nonempty (S C)] (cls : X → κ) (edges : Finset X) (w : X → ℝ)
    (g : ∀ x, S (cls x) → ℝ) :
    ∃ φ : ∀ C, S C, ∑ x ∈ edges, w x * ((∑ s, g x s) / Fintype.card (S (cls x)))
      ≤ ∑ x ∈ edges, w x * g x (φ (cls x)) := by
  classical
  -- the class payoff of copy `s`
  let F : ∀ C, S C → ℝ := fun C s =>
    ∑ x ∈ edges, if h : cls x = C then w x * g x (h.symm ▸ s) else 0
  choose φ hφ using fun C => exists_ge_fintype_avg (F C)
  refine ⟨φ, ?_⟩
  set T := edges.image cls
  have hleft : ∑ x ∈ edges, w x * ((∑ s, g x s) / Fintype.card (S (cls x)))
      = ∑ C ∈ T, (∑ s, F C s) / Fintype.card (S C) := by
    have hterm : ∀ C, (∑ s, F C s) / Fintype.card (S C)
        = ∑ x ∈ edges, if h : cls x = C then
            w x * ((∑ s, g x s) / Fintype.card (S (cls x))) else 0 := by
      intro C
      simp only [F]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : cls x = C
      · subst h
        simp only [dite_true, ← Finset.mul_sum]
        ring
      · simp [h]
    simp only [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_dite_eq]
    simp [T, Finset.mem_image_of_mem cls hx]
  have hright : ∑ x ∈ edges, w x * g x (φ (cls x)) = ∑ C ∈ T, F C (φ C) := by
    simp only [F]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_dite_eq]
    simp [T, Finset.mem_image_of_mem cls hx]
  rw [hleft, hright]
  exact Finset.sum_le_sum fun C _ => hφ C

/-! ## The split game -/

section Game

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
variable {hthin : inst.PairwiseThin} {β : ℝ} {h0 : 0 ≤ β} {h1 : β ≤ 1}
  {hne : (legitTuples inst k).Nonempty} {hell : ell ≤ k} {hlk : ell + 2 < k} {hell1 : 1 ≤ ell}

/-- The copies `(x, b) ∈ (R_𝒞 \ {0}) × {0,1}` of a class `𝒞` in the split game. -/
abbrev SplitChoice (C : FoldedVertex hthin k ell) : Type _ := {v : C.repSpace // v ≠ 0} × Bool

open Classical in
noncomputable instance (C : FoldedVertex hthin k ell) : Fintype (SplitChoice C) :=
  inferInstance

omit [Fintype E] in
theorem card_splitChoice (C : FoldedVertex hthin k ell) :
    Fintype.card (SplitChoice C) = 2 * (2 ^ ell - 1) := by
  rw [Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card,
    natCard_repSpace_ne_zero, mul_comm]

omit [Fintype E] in
theorem splitChoice_nonempty (hell1 : 1 ≤ ell) (C : FoldedVertex hthin k ell) :
    Nonempty (SplitChoice C) := by
  have : 0 < Fintype.card (SplitChoice C) := by
    rw [card_splitChoice]
    have : 2 ≤ 2 ^ ell := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) hell1
    omega
  exact Fintype.card_pos_iff.1 this

open Classical in
/-- `[proj σ_{𝒞,v,b} = τ]`: whether the split label at copy `s` of the class of the good edge `x`
projects to the `B`-label of `x`. -/
def splitInd (c : (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment)
    (x : GoodEdge inst ell k) (s : SplitChoice (foldedEdgeOf hthin x.2).left) : ℝ :=
  if (foldedEdgeOf hthin x.2).projection (c.labelA ⟨_, s⟩).1 = c.labelB (bVertexOf x.2) then 1
  else 0

theorem splitInd_nonneg (c : (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment)
    (x : GoodEdge inst ell k) (s : SplitChoice (foldedEdgeOf hthin x.2).left) :
    0 ≤ splitInd c x s := by
  unfold splitInd
  split_ifs <;> norm_num

omit [Fintype E] in
/-- `2 · (2^ℓ - 1) ≤ 2 · (2 · 2^{ℓ-1})`. -/
theorem card_splitChoice_le (hell1 : 1 ≤ ell) (C : FoldedVertex hthin k ell) :
    (Fintype.card (SplitChoice C) : ℝ) ≤ 2 * (2 * (2 : ℝ) ^ (ell - 1)) := by
  rw [card_splitChoice]
  have h : 2 ^ ell = 2 * 2 ^ (ell - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hn : 2 * (2 ^ ell - 1) ≤ 2 * (2 * 2 ^ (ell - 1)) := by omega
  exact_mod_cast hn

open Classical in
/-- **Per edge** (paper Claim 3.3 plus `|X_x| = 2^{ℓ-1}`): the split acceptance over a good
edge `x` is at most twice the average acceptance over all copies of its class. -/
theorem sum_split_sat_le (c : (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment)
    (x : GoodEdge inst ell k) (hx : x ∈ validGoodEdges inst ell k) :
    ∑ p : {y // y ∈ (goodEdgeGeom hthin x).Y} × Bool,
        (splitGame hthin β h0 h1 hne hell hlk hell1).weight ⟨x, p⟩ *
          (if (splitGame hthin β h0 h1 hne hell hlk hell1).Satisfies c ⟨x, p⟩ then 1 else 0)
      ≤ (foldedGame hthin β h0 h1 hne hell hlk).weight x *
          (2 * (∑ s, splitInd c x s) /
            Fintype.card (SplitChoice (foldedEdgeOf hthin x.2).left)) := by
  set G := goodEdgeGeom hthin x
  set W := (foldedGame hthin β h0 h1 hne hell hlk).weight x
  have hW : 0 ≤ W := (foldedGame hthin β h0 h1 hne hell hlk).weight_nonneg x hx
  -- the indicator extended by `0` off `R \ {0}`
  let f : Bool → Space ι → ℝ := fun b v =>
    if h : v ∈ G.R ∧ v ≠ 0 then
      splitInd c x (⟨⟨v, h.1⟩, fun h' => h.2 (congrArg Subtype.val h')⟩, b)
    else 0
  have hsat : ∀ p : {y // y ∈ G.Y} × Bool,
      (if (splitGame hthin β h0 h1 hne hell hlk hell1).Satisfies c ⟨x, p⟩ then (1 : ℝ) else 0)
        = f p.2 (G.xOf p.1.1) := by
    intro p
    have hmem : G.xOf p.1.1 ∈ G.R ∧ G.xOf p.1.1 ≠ 0 := ⟨G.xOf_mem _, G.xOf_ne_zero p.1.2⟩
    simp only [f, dite_eq_left_of_eq_true (eq_true hmem), splitInd]
    rfl
  set A : Bool → ℝ := fun b =>
    ∑ s' : {v : (foldedEdgeOf hthin x.2).left.repSpace // v ≠ 0}, splitInd c x (s', b)
  have hX : ∀ b, ∑ v ∈ G.Xset, f b v ≤ A b := by
    intro b
    let emb : {v : (foldedEdgeOf hthin x.2).left.repSpace // v ≠ 0} ↪ Space ι :=
      ⟨fun s => s.1.1, fun s t h => Subtype.ext (Subtype.ext h)⟩
    have hsub : G.Xset ⊆ Finset.univ.map emb := by
      intro v hv
      obtain ⟨hvR, hvL'⟩ := G.mem_Xset.1 hv
      have hv0 : v ≠ 0 := fun h => hvL' (h ▸ Submodule.zero_mem _)
      exact Finset.mem_map.2
        ⟨⟨⟨v, hvR⟩, fun h => hv0 (congrArg Subtype.val h)⟩, Finset.mem_univ _, rfl⟩
    calc ∑ v ∈ G.Xset, f b v ≤ ∑ v ∈ Finset.univ.map emb, f b v := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => ?_
          simp only [f]
          split_ifs
          · exact splitInd_nonneg _ _ _
          · exact le_rfl
      _ = A b := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hmem : emb s ∈ G.R ∧ emb s ≠ 0 := ⟨s.1.2, fun h => s.2 (Subtype.ext h)⟩
          change (if h : emb s ∈ G.R ∧ emb s ≠ 0 then _ else _) = _
          rw [dite_eq_left_of_eq_true (eq_true hmem)]
          rfl
  have hYpos : (0 : ℝ) < G.Y.card := by
    exact_mod_cast (G.Y_nonempty (edgeGeom_codim _ hell1)).card_pos
  have hXcard : (G.Xset.card : ℝ) = 2 ^ (ell - 1) := by
    exact_mod_cast card_Xset_edge (foldedEdgeOf hthin x.2) hell1
  have hsumA : ∑ b, A b = ∑ s, splitInd c x s := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have := splitChoice_nonempty hell1 (foldedEdgeOf hthin x.2).left
  calc _ = ∑ p : {y // y ∈ G.Y} × Bool, W / (2 * G.Y.card) * f p.2 (G.xOf p.1.1) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hsat p]
        rfl
    _ = W / 2 * ∑ b, (∑ y ∈ G.Y, f b (G.xOf y)) / G.Y.card := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum, Finset.sum_coe_sort G.Y (fun y => f b (G.xOf y))]
        field_simp
    _ = W / 2 * ∑ b, (∑ v ∈ G.Xset, f b v) / 2 ^ (ell - 1) := by
        simp only [G.sum_Y_div_card, hXcard]
    _ ≤ W / 2 * ∑ b, A b / 2 ^ (ell - 1) := by
        gcongr with b
        exact hX b
    _ = W * ((∑ s, splitInd c x s) / (2 * 2 ^ (ell - 1))) := by
        rw [← hsumA, ← Finset.sum_div]
        field_simp
    _ ≤ W * (2 * (∑ s, splitInd c x s) /
          Fintype.card (SplitChoice (foldedEdgeOf hthin x.2).left)) := by
        refine mul_le_mul_of_nonneg_left ?_ hW
        exact div_le_two_mul_div (Finset.sum_nonneg fun s _ => splitInd_nonneg c x s)
          (by exact_mod_cast Fintype.card_pos (α := SplitChoice (foldedEdgeOf hthin x.2).left))
          (card_splitChoice_le hell1 _)

open Classical in
/-- The split value, grouped by good edge. -/
theorem splitGame_value_eq_sum (c : (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment) :
    (splitGame hthin β h0 h1 hne hell hlk hell1).value c
      = ∑ x ∈ validGoodEdges inst ell k, ∑ p : {y // y ∈ (goodEdgeGeom hthin x).Y} × Bool,
        (splitGame hthin β h0 h1 hne hell hlk hell1).weight ⟨x, p⟩ *
          (if (splitGame hthin β h0 h1 hne hell hlk hell1).Satisfies c ⟨x, p⟩ then 1 else 0) := by
  rw [WeightedGame.value, wexp, splitGame_edges, Finset.sum_sigma]

/-- The folded assignment read off a split assignment at one copy `φ 𝒞` per class: `𝒞` gets the
label of its copy `𝒞_{φ 𝒞}`, and the `B`-side is unchanged. -/
def foldedOfSplit (c : (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment)
    (φ : ∀ C : FoldedVertex hthin k ell, SplitChoice C) :
    (foldedGame hthin β h0 h1 hne hell hlk).Assignment where
  labelA C := (c.labelA ⟨C, φ C⟩).1
  labelB := c.labelB

/-- The value of `foldedOfSplit`, via `FoldedEdge.accepts_iff`. -/
theorem foldedGame_value_foldedOfSplit
    (c : (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment)
    (φ : ∀ C : FoldedVertex hthin k ell, SplitChoice C) :
    (foldedGame hthin β h0 h1 hne hell hlk).value (foldedOfSplit c φ)
      = ∑ x ∈ validGoodEdges inst ell k, (foldedGame hthin β h0 h1 hne hell hlk).weight x *
          splitInd c x (φ (foldedEdgeOf hthin x.2).left) := by
  rw [WeightedGame.value, wexp, foldedGame_edges]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold splitInd
  exact if_congr ((foldedEdgeOf hthin x.2).accepts_iff _ _) rfl rfl

/-- **Soundness of `UG_fol` against `G_fol`** (paper Lemma 3.15, the reduction step):
every split assignment is matched, up to a factor `2`, by a folded assignment. -/
theorem splitGame_value_le (c : (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment) :
    ∃ c' : (foldedGame hthin β h0 h1 hne hell hlk).Assignment,
      (splitGame hthin β h0 h1 hne hell hlk hell1).value c
        ≤ 2 * (foldedGame hthin β h0 h1 hne hell hlk).value c' := by
  classical
  have := fun C => splitChoice_nonempty (hthin := hthin) (k := k) hell1 C
  obtain ⟨φ, hφ⟩ := exists_choice_weighted_avg_le SplitChoice
    (fun x : GoodEdge inst ell k => (foldedEdgeOf hthin x.2).left) (validGoodEdges inst ell k)
    (foldedGame hthin β h0 h1 hne hell hlk).weight (fun x s => splitInd c x s)
  refine ⟨foldedOfSplit c φ, ?_⟩
  rw [splitGame_value_eq_sum, foldedGame_value_foldedOfSplit]
  calc _ ≤ ∑ x ∈ validGoodEdges inst ell k, (foldedGame hthin β h0 h1 hne hell hlk).weight x *
          (2 * (∑ s, splitInd c x s) /
            Fintype.card (SplitChoice (foldedEdgeOf hthin x.2).left)) :=
        Finset.sum_le_sum fun x hx => sum_split_sat_le c x hx
    _ = 2 * ∑ x ∈ validGoodEdges inst ell k, (foldedGame hthin β h0 h1 hne hell hlk).weight x *
          ((∑ s, splitInd c x s) /
            Fintype.card (SplitChoice (foldedEdgeOf hthin x.2).left)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ ≤ _ := by
        gcongr

end Game

/-! ## Soundness of the composed reduction -/

/-- **`UG_fol` soundness** (paper Lemma 3.15 composed with the DKKMS soundness
`UniqueGames.DKKMS.ThreeLin.foldedGame_soundness`): for `s < 1` and `δ > 0` there is `ℓ₀` such
that for every `ℓ ≥ ℓ₀` there is `k₀` such that for every `k ≥ k₀` some `β ∈ (0, 1]` makes every
assignment to the split game of an `s`-unsatisfiable `3`-Lin instance (with a legitimate
`k`-tuple, `k³ ≤ n`, `ℓ ≤ k`, `ℓ + 2 < k`, `1 ≤ ℓ`) have value at most `2 (δ + 2^{ℓ+2}/2^k)`. -/
theorem splitGame_soundness (s : ℝ) (hs1 : s < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ β : ℝ, ∃ hβ : 0 < β ∧ β ≤ 1,
        ∀ I : BundledThreeLin, (∀ x : Space (Fin I.n), I.inst.satFrac x ≤ s) →
          ∀ (hne : (legitTuples I.inst k).Nonempty) (_hsize : k ^ 3 ≤ I.n)
            (hell : ell ≤ k) (hlk : ell + 2 < k) (hell1 : 1 ≤ ell)
            (c : (splitGame I.regular.thin β hβ.1.le hβ.2 hne hell hlk hell1).Assignment),
            (splitGame I.regular.thin β hβ.1.le hβ.2 hne hell hlk hell1).value c
              ≤ 2 * (δ + (2 : ℝ) ^ (ell + 2) / 2 ^ k) := by
  intro δ hδ
  obtain ⟨ℓ₀, hl⟩ := foldedGame_soundness s hs1 δ hδ
  refine ⟨ℓ₀, fun ell hell₀ => ?_⟩
  obtain ⟨k₀, hk⟩ := hl ell hell₀
  refine ⟨k₀, fun k hk₀ => ?_⟩
  obtain ⟨β, hβ, hmain⟩ := hk k hk₀
  refine ⟨β, hβ, fun I hno hne hsize hell hlk hell1 c => ?_⟩
  obtain ⟨c', hc'⟩ := splitGame_value_le c
  linarith [hmain I hno hne hsize hell hlk c']

end Hardness.BhangaleKhot
