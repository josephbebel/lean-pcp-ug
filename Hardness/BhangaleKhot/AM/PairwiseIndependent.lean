import Hardness.BhangaleKhot.Sampling

/-!
# Bhangale–Khot §6: predicates supporting pairwise independence (Austrin–Mossel reduction)

§6 of Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half*: the reduction of Austrin–Mossel,
*Approximation Resistant Predicates from Pairwise Independence*, from Unique Games to a `P`-CSP,
the completeness Lemma 6.1 (dictator assignment), the soundness Lemma 6.2 (due to Austrin–Mossel)
stated as the Prop `AMSoundness` (proved in `Hardness.BhangaleKhot.AM.Soundness`), and
Theorem 1.5, their composition.

## Conventions

* Weighted setting: `u` is drawn from the left marginal `leftMass`; the `k` neighbours are `k`
  independent draws of an edge `e_j` from the conditional distribution given `left e_j = u`,
  weight `w(e_j) / leftMass u`; each coordinate tuple is drawn i.i.d. from
  `(1-ε) 𝒟 + ε · uniform`.  The instance's value is this expectation of `[P(...) = 1]`.
* Direction: with `perm e (σ(v)) = σ(u)` for `e = (u, v)`, `u ∈ A`, `v ∈ B`, the string passed
  to `v_j` is `x^j ∘ π_j` with `π_j = perm e_j`, i.e. `(x^j ∘ π_j)_i = x^j_{perm e_j i}`.
* The alphabet is `Fin q` with `[NeZero q]` (addition mod `q`).
* `AMSoundness` is the contrapositive form of Lemma 6.2 (`η` universally quantified, `δ`
  depending on it), over all finite weighted UG instances.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.PairwiseIndependent

open UniqueGames.DKKMS BhangaleKhot

/-- A balanced, pairwise independent distribution `𝒟` on `P⁻¹(1) ⊆ [q]^k`. -/
structure PairwiseDist (k q : ℕ) (P : (Fin k → Fin q) → Bool) where
  weight : (Fin k → Fin q) → ℝ
  nonneg : ∀ t, 0 ≤ weight t
  total : ∑ t, weight t = 1
  /-- Supported on `P⁻¹(1)`. -/
  supp : ∀ t, weight t ≠ 0 → P t = true
  /-- Every one-dimensional marginal is uniform on `[q]`. -/
  balanced : ∀ (j : Fin k) (a : Fin q),
    ∑ t, (if t j = a then weight t else 0) = 1 / (q : ℝ)
  /-- Every two-dimensional marginal is uniform on `[q]²`. -/
  pairwise : ∀ (i j : Fin k), i ≠ j → ∀ a b : Fin q,
    ∑ t, (if t i = a ∧ t j = b then weight t else 0) = 1 / (q : ℝ) ^ 2

section Reduction

variable {k q : ℕ} {P : (Fin k → Fin q) → Bool}

/-- The per-coordinate tuple law `(1-ε) 𝒟 + ε · uniform`. -/
def noisyWeight (D : PairwiseDist k q P) (ε : ℝ) (t : Fin k → Fin q) : ℝ :=
  (1 - ε) * D.weight t + ε / (q : ℝ) ^ k

theorem noisyWeight_nonneg [NeZero q] (D : PairwiseDist k q P) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (t : Fin k → Fin q) : 0 ≤ noisyWeight D ε t := by
  unfold noisyWeight
  have := D.nonneg t
  have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  positivity

theorem sum_noisyWeight [NeZero q] (D : PairwiseDist k q P) (ε : ℝ) :
    ∑ t, noisyWeight D ε t = 1 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  unfold noisyWeight
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, D.total]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Lower bound on the noisy weight of `P⁻¹(1)`: `Σ_t ν(t) [P t] ≥ 1 - ε`. -/
theorem noisy_P_ge [NeZero q] (D : PairwiseDist k q P) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    1 - ε ≤ ∑ t, noisyWeight D ε t * (if P t then (1 : ℝ) else 0) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  calc 1 - ε = ∑ t, (1 - ε) * D.weight t := by rw [← Finset.mul_sum, D.total, mul_one]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases hD : D.weight t = 0
      · rw [hD, mul_zero]
        have := noisyWeight_nonneg D h0 h1 t
        split_ifs <;> simp [this]
      · rw [if_pos (D.supp t hD), mul_one]
        unfold noisyWeight
        have : 0 ≤ ε / (q : ℝ) ^ k := by positivity
        linarith

variable {A B Ed : Type*} [Fintype A] {L : ℕ} (G : UGInstance A B Ed L)

/-- Conditional weight of an edge `e` given the left endpoint `u`: `w(e) / marg(u)`. -/
def condEdge (u : A) (e : Ed) : ℝ :=
  open Classical in
  if G.game.left e = u then G.game.weight e / leftMass G.game u else 0

omit [Fintype A] in
theorem condEdge_nonneg (u : A) (e : Ed) (he : e ∈ G.game.edges) : 0 ≤ condEdge G u e := by
  unfold condEdge
  split_ifs
  · exact div_nonneg (G.game.weight_nonneg e he) (leftMass_nonneg _ _)
  · exact le_rfl

omit [Fintype A] in
theorem sum_condEdge (u : A) (hu : leftMass G.game u ≠ 0) :
    ∑ e ∈ G.game.edges, condEdge G u e = 1 := by
  classical
  have : ∀ e ∈ G.game.edges, condEdge G u e
      = (1 / leftMass G.game u) * (if G.game.left e = u then G.game.weight e else 0) := by
    intro e _
    unfold condEdge
    split_ifs <;> simp [div_eq_inv_mul]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  have hm : leftMass G.game u
      = ∑ e ∈ G.game.edges, if G.game.left e = u then G.game.weight e else 0 := by
    unfold leftMass; congr
  rw [← hm]
  field_simp

/-- The `k` neighbours' edge weights: `∏ⱼ w(e_j) / marg(u)` (independent draws). -/
def tupleWeight (k : ℕ) (u : A) (e : Fin k → Ed) : ℝ := ∏ j, condEdge G u (e j)

/-- The tuple of variable values the constraint is applied to:
`(f(v_j, x^j ∘ π_j))_j`, where `x^j_i = z_i j` and `(x^j ∘ π_j)_i = x^j_{perm e_j i}`. -/
def constraintTuple (f : B → (Fin L → Fin q) → Fin q) (e : Fin k → Ed)
    (z : Fin L → (Fin k → Fin q)) : Fin k → Fin q :=
  fun j => f (G.game.right (e j)) (fun i => z (G.perm (e j) i) j)

/-- The expected satisfaction of the constraint for a fixed `(u, e)`:
`Pr_z[P(constraintTuple) = 1]`. -/
def innerValue (D : PairwiseDist k q P) (ε : ℝ) (f : B → (Fin L → Fin q) → Fin q)
    (e : Fin k → Ed) : ℝ :=
  ∑ z : Fin L → (Fin k → Fin q), (∏ i, noisyWeight D ε (z i)) *
    (if P (constraintTuple G f e z) then (1 : ℝ) else 0)

/-- **The value of an assignment `f` to the Austrin–Mossel instance** (Figure 3): the weighted
fraction of constraints with `P = 1`. -/
def value (D : PairwiseDist k q P) (ε : ℝ) (f : B → (Fin L → Fin q) → Fin q) : ℝ :=
  ∑ u : A, leftMass G.game u *
    ∑ e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges),
      tupleWeight G k u e * innerValue G D ε f e

/-- `f` is folded: `f(v, x + α·1) = f(v, x) + α`. -/
def IsFolded [NeZero q] (f : B → (Fin L → Fin q) → Fin q) : Prop :=
  ∀ (v : B) (x : Fin L → Fin q) (α : Fin q), f v (fun i => x i + α) = f v x + α

/-- The dictator assignment `f(v, x) = x_{ℓ(v)}`. -/
def dictator (c : G.Labeling) : B → (Fin L → Fin q) → Fin q := fun v x => x (c.labelB v)

omit [Fintype A] in
theorem dictator_isFolded [NeZero q] (c : G.Labeling) : IsFolded (dictator (q := q) G c) :=
  fun _ _ _ => rfl

omit [Fintype A] in
theorem sum_tupleWeight (k : ℕ) (u : A) (hu : leftMass G.game u ≠ 0) :
    ∑ e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges), tupleWeight G k u e = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin k => G.game.edges) (fun _ e => condEdge G u e)
  unfold tupleWeight
  rw [← h]
  simp [sum_condEdge G u hu]

omit [Fintype A] in
theorem tupleWeight_nonneg (k : ℕ) (u : A) {e : Fin k → Ed}
    (he : e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges)) : 0 ≤ tupleWeight G k u e :=
  Finset.prod_nonneg fun j _ => condEdge_nonneg G u _ (Fintype.mem_piFinset.1 he j)

omit [Fintype A] in
theorem innerValue_nonneg [NeZero q] (D : PairwiseDist k q P) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (f : B → (Fin L → Fin q) → Fin q) (e : Fin k → Ed) : 0 ≤ innerValue G D ε f e := by
  refine Finset.sum_nonneg fun z _ => mul_nonneg
    (Finset.prod_nonneg fun i _ => noisyWeight_nonneg D h0 h1 _) ?_
  split_ifs <;> norm_num

omit [Fintype A] in
/-- On a fully satisfied `u` and a positive-weight tuple of neighbours, the dictator's
constraint tuple is the `ℓ(u)`-th coordinate tuple. -/
theorem constraintTuple_dictator (c : G.Labeling) {u : A}
    (hfs : WeightedGame.FullySat G.game c u) {e : Fin k → Ed}
    (he : e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges))
    (hw : tupleWeight G k u e ≠ 0) (z : Fin L → (Fin k → Fin q)) :
    constraintTuple G (dictator (q := q) G c) e z = z (c.labelA u) := by
  classical
  funext j
  have hj : condEdge G u (e j) ≠ 0 := (Finset.prod_ne_zero_iff.1 hw) j (Finset.mem_univ j)
  have hmem := Fintype.mem_piFinset.1 he j
  have hleft : G.game.left (e j) = u := by
    by_contra hne
    exact hj (by unfold condEdge; rw [if_neg hne])
  have hpos : 0 < G.game.weight (e j) := by
    refine lt_of_le_of_ne (G.game.weight_nonneg _ hmem) fun h0 => hj ?_
    unfold condEdge; rw [if_pos hleft, ← h0]; simp
  have hfs' : WeightedGame.FullySat G.game c (G.game.left (e j)) := by rw [hleft]; exact hfs
  have h := G.perm_eq_of_fullySat hmem hpos hfs'
  unfold constraintTuple dictator
  simp only [h, hleft]

omit [Fintype A] in
theorem innerValue_ge [NeZero q] (D : PairwiseDist k q P) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (c : G.Labeling) {u : A} (hfs : WeightedGame.FullySat G.game c u) {e : Fin k → Ed}
    (he : e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges))
    (hw : tupleWeight G k u e ≠ 0) :
    1 - ε ≤ innerValue G D ε (dictator (q := q) G c) e := by
  unfold innerValue
  rw [Finset.sum_congr rfl (fun z _ => by rw [constraintTuple_dictator G c hfs he hw z])]
  rw [sum_prod_marginal (L := L) (noisyWeight D ε) (fun t => if P t then (1 : ℝ) else 0)
    (sum_noisyWeight D ε) (c.labelA u)]
  exact noisy_P_ge D h0 h1

open Classical in
theorem pointwise_ge [NeZero q] (D : PairwiseDist k q P) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (c : G.Labeling) (u : A) :
    (if WeightedGame.FullySat G.game c u then leftMass G.game u * (1 - ε) else 0)
      ≤ leftMass G.game u * ∑ e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges),
          tupleWeight G k u e * innerValue G D ε (dictator (q := q) G c) e := by
  classical
  have hnn : 0 ≤ leftMass G.game u * ∑ e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges),
      tupleWeight G k u e * innerValue G D ε (dictator (q := q) G c) e :=
    mul_nonneg (leftMass_nonneg _ _) (Finset.sum_nonneg fun e he =>
      mul_nonneg (tupleWeight_nonneg G k u he) (innerValue_nonneg G D h0 h1 _ _))
  split_ifs with hfs
  swap
  · exact hnn
  by_cases hu : leftMass G.game u = 0
  · rw [hu]; simp
  have hterm : ∀ e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges),
      tupleWeight G k u e * (1 - ε)
        ≤ tupleWeight G k u e * innerValue G D ε (dictator (q := q) G c) e := by
    intro e he
    by_cases hw : tupleWeight G k u e = 0
    · rw [hw]; simp
    · exact mul_le_mul_of_nonneg_left (innerValue_ge G D h0 h1 c hfs he hw)
        (tupleWeight_nonneg G k u he)
  calc leftMass G.game u * (1 - ε)
      = leftMass G.game u * ∑ e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges),
          tupleWeight G k u e * (1 - ε) := by
        rw [← Finset.sum_mul, sum_tupleWeight G k u hu, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (leftMass_nonneg _ _)

open Classical in
/-- **Lemma 6.1 (Completeness).**  If `sval(c) ≥ s`, the dictator assignment `f(v, x) = x_{ℓ(v)}`
is folded and has value at least `s (1 - ε)`. -/
theorem completeness [NeZero q] (D : PairwiseDist k q P) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (c : G.Labeling) {s : ℝ} (hs : s ≤ G.sval c) :
    IsFolded (dictator (q := q) G c) ∧ s * (1 - ε) ≤ value G D ε (dictator (q := q) G c) := by
  classical
  refine ⟨dictator_isFolded G c, ?_⟩
  have h1' : 0 ≤ 1 - ε := by linarith
  calc s * (1 - ε) ≤ G.sval c * (1 - ε) := mul_le_mul_of_nonneg_right hs h1'
    _ = ∑ u : A, (if WeightedGame.FullySat G.game c u then leftMass G.game u * (1 - ε) else 0) := by
        show WeightedGame.strongValue G.game c * (1 - ε) = _
        rw [strongValue_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> simp
    _ ≤ value G D ε (dictator (q := q) G c) :=
        Finset.sum_le_sum fun u _ => pointwise_ge G D h0 h1 c u

/-- The corollary form `value ≥ s - ε` (for `s ≤ 1`). -/
theorem completeness' [NeZero q] (D : PairwiseDist k q P) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (c : G.Labeling) {s : ℝ} (hs : s ≤ G.sval c) (hs1 : s ≤ 1) :
    s - ε ≤ value G D ε (dictator (q := q) G c) := by
  have := (completeness G D h0 h1 c hs).2
  nlinarith

end Reduction

/-! ## Soundness (Lemma 6.2, Austrin–Mossel) and Theorem 1.5 -/

/-- **Lemma 6.2 (Soundness, Austrin–Mossel)** (contrapositive form): for every `η > 0` there is
`δ > 0` such that if `val(G) ≤ δ` then every folded assignment has value at most
`|P⁻¹(1)| / q^k + η`.  Proved for `0 < ε ≤ 1` as `AMSoundness.amSoundness_holds`
(in `Hardness.BhangaleKhot.AM.Soundness`).

**Range of `ε`.** The Prop is only meaningful (and only true) for `0 < ε ≤ 1`:
* at `ε = 0` it is false in general.  Take `q = 2`, `k = 3`, `P` = even parity, `𝒟`
  uniform on even triples (balanced, pairwise independent), `L` odd, and the folded
  `f(v, x) = ∑ᵢ xᵢ`.  Since `∑ᵢ x_{π(i)} = ∑ᵢ xᵢ`, every constraint tuple has parity
  `∑ᵢ ∑ⱼ zᵢ j = 0`, so `value = 1 > 1/2 + η` (for `η < 1/2`) on every game, whatever its `val`;
* for `ε > 1` the noisy weight `(1-ε)𝒟 + ε·uniform` is not a distribution.
The Austrin–Mossel argument needs the noise `ε > 0` to bound the correlation of the noisy tuple
law away from `1`.  Every use (`theorem_1_5`, `pairwise_hardness`, `pairwise_hardness_poly`)
assumes `0 < ε ≤ 1`.  `δ` may depend on `η, ε, k, q, P, 𝒟` but not on the instance (nor on
`L`). -/
def AMSoundness {k q : ℕ} [NeZero q] (P : (Fin k → Fin q) → Bool) (D : PairwiseDist k q P)
    (ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ (A B Ed : Type) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
      (∀ c : G.Labeling, G.val c ≤ δ) →
        ∀ f : B → (Fin L → Fin q) → Fin q, IsFolded f →
          value G D ε f ≤ ((Finset.univ.filter fun t => P t = true).card : ℝ) / (q : ℝ) ^ k + η

/-- **Theorem 1.5 (composition), from any soundness proof.**  Given `AMSoundness`, for every
`η > 0` there is `δ > 0` such that for every Unique Games instance `G`:
1. completeness: any `c` with `sval c ≥ s` yields a folded assignment of value `≥ s(1-ε)`
   (hence `≥ s - ε` when `s ≤ 1`);
2. soundness: `val(G) ≤ δ` implies every folded assignment has value
   `≤ |P⁻¹(1)|/q^k + η`.

`AMSoundness` is proved for `0 < ε ≤ 1` in `Hardness.BhangaleKhot.AM.Soundness`
(`AMSoundness.amSoundness_holds`), which also states the unconditional `theorem_1_5`. -/
theorem theorem_1_5_of_soundness {k q : ℕ} [NeZero q] {P : (Fin k → Fin q) → Bool} (D : PairwiseDist k q P)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hsound : AMSoundness P D ε) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (A B Ed : Type) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
        (∀ (c : G.Labeling) (s : ℝ), s ≤ G.sval c →
          ∃ f : B → (Fin L → Fin q) → Fin q, IsFolded f ∧ s * (1 - ε) ≤ value G D ε f ∧
            (s ≤ 1 → s - ε ≤ value G D ε f)) ∧
        ((∀ c : G.Labeling, G.val c ≤ δ) →
          ∀ f : B → (Fin L → Fin q) → Fin q, IsFolded f →
            value G D ε f ≤ ((Finset.univ.filter fun t => P t = true).card : ℝ) / (q : ℝ) ^ k + η) := by
  intro η hη
  obtain ⟨δ, hδ, h⟩ := hsound η hη
  refine ⟨δ, hδ, fun A B Ed _ L G => ⟨fun c s hs => ?_, h A B Ed L G⟩⟩
  obtain ⟨hf, hv⟩ := completeness G D h0.le h1 c hs
  exact ⟨_, hf, hv, fun hs1 => completeness' G D h0.le h1 c hs hs1⟩

end Hardness.BhangaleKhot.PairwiseIndependent
