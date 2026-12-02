import UniqueGames.KhotODonnell.Unweighting.DiagonalFree
import Boolean.Regularity.QuasirandomField

/-!
# Unweighting a zero-diagonal Max-Cut-Gain instance: the quasirandom blow-up

This file proves `UniqueGames.KhotODonnell.exists_bundledGraph_of_diagFree` (stated in
`UniqueGames.KhotODonnell.Unweighting.SimpleGraph`): a `BundledNegProbOp` with zero diagonal
is, up to an arbitrarily small additive `eta` in both directions, an unweighted
`UniqueGames.DKKMS.BundledGraph`, and the graph it builds is **polynomially large** in the
instance size and `⌈1/eta⌉` (`exists_bundledGraph_poly`).

## The construction

Write `w v u` for the edge mass of the weighted instance and `Pairs n` for the ordered pairs of
*distinct* vertices; the zero diagonal makes `∑ p ∈ Pairs n, w p = 1`.

1. **Round the weights at a power of two.**  Fix `L` with `2 ^ L ≥ 16 n² ⌈1/eta⌉` and put
   `mult p := ⌊w p · 2 ^ L⌋₊`, `M := ∑ mult p` (`exists_mult_approx_at`).  The total-variation cost
   is `2 |Pairs n| / 2 ^ L ≤ eta / 8`.  Rounding *at a power of two* is what keeps `L` logarithmic:
   the general `exists_mult_approx` picks its granularity by an unbounded existential, which gives
   no bound on `L` at all.
2. **Realize the multiplicities as densities.**  `mult p ≤ 2 ^ L`, so
   `QuasirandomField.exists_card_eq` gives `D p : Finset (Fin L → Bool)` of cardinality `mult p`;
   the density `mult p / 2 ^ L` is realized *exactly*.
3. **Blow up.**  Fix a `QuasirandomField.FieldKernel L` — a finite field `F` of characteristic two
   of size `K = 2 ^ k` with `L ≤ k` (`QuasirandomField.exists_fieldKernel`).  Each vertex `v`
   becomes a copy of `F`, and between the copies at `v` and `u` we install the quasirandom pattern
   `QuasirandomField.ind κ (D (v, u))`.  No diagonal pair is used, so the graph has no self-loops.
4. **Estimate.**  `QuasirandomField.abs_sum_ind_sub_density_le` is a *cut-norm* bound, so for every
   `±1` labelling the number of cut edges between two copies is
   `(mult p / 2 ^ L) · K² · (1 - X v · X u)/2` up to `2 ^ L · K² / √K`, where `X v` is the copy's
   average sign.  Dividing by `K²`, the error per pair is `2 ^ L / √K`: the copy size cancels,
   which is why `K` can be chosen last.  Since the error decays like `1 / √K`, a `K` polynomial in
   `n` and `1/eta` suffices.
5. **Take the ratio.**  `ratio_close` converts the two absolute estimates (edge count, cut count)
   into an estimate on their quotient, which is the blow-up's `cutFraction`.

The upshot (`abs_cutRatio_sub_relApprox`) is that the blow-up's cut fraction at `t` is within
`eta / 4` of `NegProbOp.relaxedCut` at the vector of copy averages.  Soundness is then
`NegProbOp.exists_cutFraction_ge_relaxedCut` (this is where the zero diagonal is used a second
time), and completeness is `NegProbOp.relaxedCut_signVec` applied to the constant-on-copies cut.

Nothing here is probabilistic: the quasirandom patterns are the explicit additive-character
patterns of `Boolean.Regularity.QuasirandomField`.  The product-blob version of the same
estimate in `Boolean.Regularity.Quasirandom` is not used here.
-/

namespace UniqueGames.KhotODonnell.Blowup

open scoped BigOperators
open KhotODonnell Boolean.QuasirandomField

noncomputable section

/-! ## A ratio estimate -/

/-- The numerator estimate behind `ratio_close`. -/
lemma abs_num_le {A B S R θ : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hA : |A - S * R| ≤ θ) (hB : |B - S| ≤ θ) : |A - R * B| ≤ 2 * θ := by
  have h2 : |R * (S - B)| ≤ θ := by
    rw [abs_mul, abs_of_nonneg hR0, abs_sub_comm]
    calc R * |B - S| ≤ 1 * θ :=
          mul_le_mul hR1 hB (abs_nonneg _) zero_le_one
      _ = θ := one_mul θ
  have heq : A - R * B = (A - S * R) + R * (S - B) := by ring
  calc |A - R * B| = |(A - S * R) + R * (S - B)| := by rw [heq]
    _ ≤ |A - S * R| + |R * (S - B)| := abs_add_le _ _
    _ ≤ θ + θ := add_le_add hA h2
    _ = 2 * θ := by ring

/-- **Two absolute estimates give an estimate on the quotient.**  If `A ≈ S·R` and `B ≈ S`, both
within `θ ≤ S/2`, then `A/B ≈ R` within `4θ/S`. -/
lemma ratio_close {A B S R θ : ℝ} (hS : 0 < S) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hA : |A - S * R| ≤ θ) (hB : |B - S| ≤ θ) (hθ : θ ≤ S / 2) : |A / B - R| ≤ 4 * θ / S := by
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) hB
  have hBlow : S / 2 ≤ B := by
    have h := (abs_le.mp hB).1
    linarith
  have hBpos : 0 < B := lt_of_lt_of_le (by linarith) hBlow
  have hnum : |A - R * B| ≤ 2 * θ := abs_num_le hR0 hR1 hA hB
  have hdiv : A / B - R = (A - R * B) / B := by field_simp
  rw [hdiv, abs_div, abs_of_pos hBpos, div_le_div_iff₀ hBpos hS]
  nlinarith [hnum, hBlow, hθ0, abs_nonneg (A - R * B)]

/-- Summing a uniform pointwise estimate. -/
lemma abs_sum_sub_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ s, |f i - g i| ≤ c) : |∑ i ∈ s, f i - ∑ i ∈ s, g i| ≤ (s.card : ℝ) * c := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => |f i - g i|) c h
  rwa [nsmul_eq_mul] at this

/-! ## Rounding the weights at a prescribed granularity -/

/-- **`exists_mult_approx` with the granularity supplied by the caller.**

`UniqueGames.KhotODonnell.exists_mult_approx` chooses its granularity `N` by an unbounded existential
(`exists_nat_gt`), so the multiplicity total it returns carries no size bound at all.  Here `N` is
an input, and taking `N = 2 ^ L` is exactly what makes the blow-up polynomial.  The proof is the
same flooring argument. -/
lemma exists_mult_approx_at {α : Type*} (s : Finset α) (w : α → ℝ) (hw : ∀ e ∈ s, 0 ≤ w e)
    (hsum : ∑ e ∈ s, w e = 1) (N : ℕ) (hN : (s.card : ℝ) < N) :
    ∃ (mult : α → ℕ) (M : ℕ), 0 < M ∧ (∑ e ∈ s, mult e) = M ∧ (∀ e ∈ s, mult e ≤ N) ∧
      (M : ℝ) ≤ N ∧ (N : ℝ) - s.card ≤ (M : ℝ) ∧
      ∑ e ∈ s, |(mult e : ℝ) / M - w e| ≤ 2 * s.card / N := by
  classical
  set mult : α → ℕ := fun e => ⌊w e * N⌋₊ with hmult
  set M : ℕ := ∑ e ∈ s, mult e with hM
  obtain ⟨hMle, hMge⟩ := sum_floor_bounds s w hw hsum N
  have hMcast : (M : ℝ) = ∑ e ∈ s, (mult e : ℝ) := by rw [hM]; push_cast; rfl
  have hMleN : (M : ℝ) ≤ N := by rw [hMcast]; exact hMle
  have hMgeN : (N : ℝ) - s.card ≤ (M : ℝ) := by rw [hMcast]; exact hMge
  have hMpos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s.card]
  refine ⟨mult, M, hMpos, rfl, ?_, hMleN, hMgeN, ?_⟩
  · intro e he
    have hwe1 : w e ≤ 1 := by
      have h := Finset.single_le_sum (f := w) hw he
      rw [hsum] at h; exact h
    have hle : w e * N ≤ (N : ℝ) := by nlinarith [hNposR.le, hw e he]
    have hfl : ⌊w e * (N : ℝ)⌋₊ ≤ N := Nat.floor_le_of_le hle
    exact hfl
  · have hterm : ∀ e ∈ s, |(mult e : ℝ) / M - w e|
        ≤ ((mult e : ℝ) / M - (mult e : ℝ) / N) + (w e - (mult e : ℝ) / N) := by
      intro e he
      have hfl : (mult e : ℝ) ≤ w e * N :=
        Nat.floor_le (mul_nonneg (hw e he) (Nat.cast_nonneg N))
      have h1 : (mult e : ℝ) / N ≤ w e := by
        rw [div_le_iff₀ hNposR]; exact hfl
      have h2 : (mult e : ℝ) / N ≤ (mult e : ℝ) / M :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hMposR hMleN
      rcases abs_cases ((mult e : ℝ) / M - w e) with ⟨heq, -⟩ | ⟨heq, -⟩ <;> rw [heq] <;> linarith
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_add_distrib]
    have hA : ∑ e ∈ s, ((mult e : ℝ) / M - (mult e : ℝ) / N) = 1 - (M : ℝ) / N := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← hMcast,
        div_self (ne_of_gt hMposR)]
    have hB : ∑ e ∈ s, (w e - (mult e : ℝ) / N) = 1 - (M : ℝ) / N := by
      rw [Finset.sum_sub_distrib, hsum, ← Finset.sum_div, ← hMcast]
    rw [hA, hB]
    have hfrac : 1 - (M : ℝ) / N ≤ (s.card : ℝ) / N := by
      have hsplit : (s.card : ℝ) / N + (M : ℝ) / N = ((s.card : ℝ) + M) / N := by ring
      rw [sub_le_iff_le_add, hsplit, le_div_iff₀ hNposR, one_mul]
      linarith
    have hrw : 2 * (s.card : ℝ) / N = 2 * ((s.card : ℝ) / N) := by ring
    rw [hrw]
    linarith

/-! ## Transporting a finite edge set to `Fin _` -/

/-- The fraction of ordered pairs in `E` cut by `t`. -/
def cutRatio {α : Type*} [DecidableEq α] (E : Finset (α × α)) (t : α → Bool) : ℝ :=
  ((E.filter fun q => t q.1 ≠ t q.2).card : ℝ) / (E.card : ℝ)

/-- **Any nonempty finite set of ordered pairs is a `UniqueGames.DKKMS.BundledGraph`.**
`UniqueGames.DKKMS.BundledGraph` demands vertices indexed by `Fin _`; transporting along
`Fintype.equivFin` changes nothing, since the transport map on pairs is injective.  The vertex
count is preserved exactly, which is what the size bound `exists_bundledGraph_poly` needs. -/
lemma exists_bundledGraph_transport {α : Type*} [Fintype α] [DecidableEq α] (E : Finset (α × α))
    (hE : E.Nonempty) :
    ∃ (H : DKKMS.BundledGraph) (φ : (Fin H.n → Bool) → (α → Bool)),
      H.n = Fintype.card α ∧
      (∀ t, H.cutFraction t = cutRatio E (φ t)) ∧ (∀ t' : α → Bool, ∃ t, φ t = t') := by
  classical
  set e := Fintype.equivFin α with he
  set f : α × α → Fin (Fintype.card α) × Fin (Fintype.card α) :=
    fun q => (e q.1, e q.2) with hf
  have hfinj : Function.Injective f := by
    intro q q' h
    rw [hf] at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) (e.injective h.2)
  refine ⟨⟨Fintype.card α, E.image f, hE.image f⟩, fun t => t ∘ e, rfl, ?_, ?_⟩
  · intro t
    show ((((E.image f).filter fun q => t q.1 ≠ t q.2).card : ℝ) / ((E.image f).card : ℝ)) = _
    rw [cutRatio, Finset.card_image_of_injective _ hfinj]
    congr 2
    rw [Finset.filter_image, Finset.card_image_of_injective _ hfinj]
    rfl
  · intro t'
    exact ⟨t' ∘ e.symm, by funext x; simp [he]⟩

/-! ## The pair set of a zero-diagonal instance -/

/-- The ordered pairs of distinct vertices. -/
def Pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)

lemma card_Pairs_le_nat (n : ℕ) : (Pairs n).card ≤ n ^ 2 := by
  calc (Pairs n).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
    _ = n ^ 2 := by simp [Finset.card_univ, sq]

lemma card_Pairs_le (n : ℕ) : ((Pairs n).card : ℝ) ≤ (n : ℝ) ^ 2 := by
  exact_mod_cast card_Pairs_le_nat n

/-- With a zero diagonal the whole edge mass sits on distinct pairs. -/
lemma sum_w_pairs {n : ℕ} (P : NegProbOp (Fin n)) (hdiag : ∀ a, P.A a a = 0) :
    ∑ p ∈ Pairs n, P.w p.1 p.2 = 1 := by
  classical
  rw [Pairs, Finset.sum_filter, Fintype.sum_prod_type, ← P.sum_w]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : v = u
  · subst h
    have hw : P.w v v = 0 := by rw [NegProbOp.w, hdiag v, neg_zero]
    simp [hw]
  · simp [h]

/-- With a zero diagonal the relaxed cut is a sum over the distinct pairs. -/
lemma relaxedCut_eq_sum_pairs {n : ℕ} (P : NegProbOp (Fin n)) (hdiag : ∀ a, P.A a a = 0)
    (x : Fin n → ℝ) :
    P.relaxedCut x = ∑ p ∈ Pairs n, P.w p.1 p.2 * (1 - x p.1 * x p.2) / 2 := by
  classical
  rw [Pairs, Finset.sum_filter, Fintype.sum_prod_type, NegProbOp.relaxedCut]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : v = u
  · subst h
    have hw : P.w v v = 0 := by rw [NegProbOp.w, hdiag v, neg_zero]
    simp [hw]
  · simp [h]

/-! ## The blow-up -/

variable {L : ℕ}

/-- A vertex of the blow-up: a vertex of the weighted instance together with a field element. -/
abbrev Vtx (n : ℕ) (κ : FieldKernel L) := Fin n × κ.Carrier

/-- The edge set of the blow-up.  There are no diagonal pairs, hence no self-loops. -/
def edgeSet {n : ℕ} (κ : FieldKernel L) (D : Fin n × Fin n → Finset (Fin L → Bool)) :
    Finset (Vtx n κ × Vtx n κ) :=
  Finset.univ.filter (fun q => q.1.1 ≠ q.2.1 ∧ bits κ q.1.2 q.2.2 ∈ D (q.1.1, q.2.1))

/-- Splitting a sum over pairs of blow-up vertices into its four coordinates. -/
lemma sum_vtx {n : ℕ} {κ : FieldKernel L}
    (g : Fin n → Fin n → κ.Carrier → κ.Carrier → ℝ) :
    ∑ q : Vtx n κ × Vtx n κ, g q.1.1 q.2.1 q.1.2 q.2.2
      = ∑ v : Fin n, ∑ u : Fin n, ∑ a : κ.Carrier, ∑ b : κ.Carrier, g v u a b := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_comm

/-- Restricting a double sum over `Fin n × Fin n` to the distinct pairs. -/
lemma sum_pairs_eq {n : ℕ} (F : Fin n × Fin n → ℝ) :
    ∑ p ∈ Pairs n, F p = ∑ v : Fin n, ∑ u : Fin n, if v ≠ u then F (v, u) else 0 := by
  classical
  rw [Pairs, Finset.sum_filter, Fintype.sum_prod_type]

/-- **The blow-up's edge count**, as a sum of pattern densities. -/
lemma card_edgeSet {n : ℕ} (κ : FieldKernel L) (D : Fin n × Fin n → Finset (Fin L → Bool)) :
    ((edgeSet κ D).card : ℝ)
      = ∑ p ∈ Pairs n, ∑ a : κ.Carrier, ∑ b : κ.Carrier, ind κ (D p) a b := by
  classical
  have hsum := sum_vtx (n := n) (κ := κ)
    (fun v u a b => if v ≠ u ∧ bits κ a b ∈ D (v, u) then (1 : ℝ) else 0)
  rw [edgeSet, ← Finset.sum_boole, hsum, sum_pairs_eq]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases hvu : v = u
  · subst hvu; simp
  · simp only [hvu, ne_eq, not_false_eq_true, ite_true, true_and, ind]

/-- **The blow-up's cut count**, as a sum of pattern densities against the cut indicator. -/
lemma card_cut_edgeSet {n : ℕ} {κ : FieldKernel L} (D : Fin n × Fin n → Finset (Fin L → Bool))
    (t : Vtx n κ → Bool) :
    (((edgeSet κ D).filter fun q => t q.1 ≠ t q.2).card : ℝ)
      = ∑ p ∈ Pairs n, ∑ a : κ.Carrier, ∑ b : κ.Carrier,
          ind κ (D p) a b * (if t (p.1, a) = t (p.2, b) then (0 : ℝ) else 1) := by
  classical
  have hsum := sum_vtx (n := n) (κ := κ)
    (fun v u a b => if (v ≠ u ∧ bits κ a b ∈ D (v, u)) ∧ t (v, a) ≠ t (u, b) then (1 : ℝ) else 0)
  rw [edgeSet, Finset.filter_filter, ← Finset.sum_boole, hsum, sum_pairs_eq]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases hvu : v = u
  · subst hvu; simp
  · simp only [hvu, ne_eq, not_false_eq_true, ite_true, true_and]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    unfold ind
    by_cases h1 : bits κ a b ∈ D (v, u) <;> by_cases h2 : t (v, a) = t (u, b) <;>
      simp [h1, h2]

/-! ## Copy averages -/

/-- The `±1` label of a blow-up vertex. -/
def sg {n : ℕ} {κ : FieldKernel L} (t : Vtx n κ → Bool) (v : Fin n) (a : κ.Carrier) : ℝ :=
  if t (v, a) then 1 else -1

lemma abs_sg_le_one {n : ℕ} {κ : FieldKernel L} (t : Vtx n κ → Bool) (v : Fin n)
    (a : κ.Carrier) : |sg t v a| ≤ 1 := by
  unfold sg; split_ifs <;> norm_num

/-- The average sign of the copy of the field replacing `v`. -/
def blowX {n : ℕ} {κ : FieldKernel L} (t : Vtx n κ → Bool) (v : Fin n) : ℝ :=
  (∑ a : κ.Carrier, sg t v a) / (Fintype.card κ.Carrier : ℝ)

lemma sum_sg_eq {n : ℕ} {κ : FieldKernel L} (t : Vtx n κ → Bool) (v : Fin n) :
    ∑ a : κ.Carrier, sg t v a = (Fintype.card κ.Carrier : ℝ) * blowX t v := by
  rw [blowX, mul_div_cancel₀ _ (ne_of_gt (card_pos_real κ))]

lemma abs_blowX_le_one {n : ℕ} {κ : FieldKernel L} (t : Vtx n κ → Bool) (v : Fin n) :
    |blowX t v| ≤ 1 := by
  have hK : (0 : ℝ) < (Fintype.card κ.Carrier : ℝ) := card_pos_real κ
  rw [blowX, abs_div, abs_of_pos hK, div_le_one hK]
  calc |∑ a : κ.Carrier, sg t v a| ≤ ∑ a : κ.Carrier, |sg t v a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : κ.Carrier, (1 : ℝ) := Finset.sum_le_sum fun a _ => abs_sg_le_one t v a
    _ = (Fintype.card κ.Carrier : ℝ) := by rw [sum_const_card, mul_one]

/-- The `±1` form of the cut indicator, in the `signVec` sign convention. -/
lemma cut_ind_eq (a b : Bool) :
    (if a = b then (0 : ℝ) else 1)
      = (1 - (if a then (1 : ℝ) else -1) * (if b then (1 : ℝ) else -1)) / 2 := by
  cases a <;> cases b <;> norm_num

/-! ## The per-pair estimates -/

variable {n : ℕ}

/-- The per-pair error `2 ^ L · K² / √K` of the cut-norm estimate, where `K` is the size of the
field. -/
def perPairErr (κ : FieldKernel L) : ℝ :=
  (2 : ℝ) ^ L * (Fintype.card κ.Carrier : ℝ) ^ 2 / Real.sqrt (Fintype.card κ.Carrier)

lemma perPairErr_nonneg (κ : FieldKernel L) : 0 ≤ perPairErr κ := by
  unfold perPairErr; positivity

/-- **The cut count between two copies**, up to `perPairErr`. -/
lemma abs_pair_cut_sub {κ : FieldKernel L} (Dp : Finset (Fin L → Bool)) (t : Vtx n κ → Bool)
    (v u : Fin n) :
    |(∑ a : κ.Carrier, ∑ b : κ.Carrier,
        ind κ Dp a b * (if t (v, a) = t (u, b) then (0 : ℝ) else 1))
      - (Dp.card / (2 ^ L : ℝ)) * (Fintype.card κ.Carrier : ℝ) ^ 2
          * ((1 - blowX t v * blowX t u) / 2)| ≤ perPairErr κ := by
  classical
  set K : ℝ := (Fintype.card κ.Carrier : ℝ) with hK
  set rho : ℝ := (Dp.card / (2 ^ L : ℝ)) with hrho
  set S1 : ℝ := ∑ a : κ.Carrier, ∑ b : κ.Carrier, ind κ Dp a b with hS1
  set S2 : ℝ := ∑ a : κ.Carrier, ∑ b : κ.Carrier, sg t v a * sg t u b * ind κ Dp a b with hS2
  have hsplit : (∑ a : κ.Carrier, ∑ b : κ.Carrier,
      ind κ Dp a b * (if t (v, a) = t (u, b) then (0 : ℝ) else 1)) = (S1 - S2) / 2 := by
    rw [hS1, hS2, ← Finset.sum_sub_distrib]
    have h : ∀ a : κ.Carrier, (∑ b : κ.Carrier,
        ind κ Dp a b * (if t (v, a) = t (u, b) then (0 : ℝ) else 1))
        = (∑ b : κ.Carrier, (ind κ Dp a b - sg t v a * sg t u b * ind κ Dp a b)) / 2 := by
      intro a
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [cut_ind_eq (t (v, a)) (t (u, b))]
      unfold sg
      ring
    rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_sub_distrib _ _
  have h1 : |S1 - rho * K ^ 2| ≤ perPairErr κ := by
    rw [hS1, hrho, hK]
    exact abs_card_ind_sub_le κ Dp
  have h2 : |S2 - rho * K ^ 2 * (blowX t v * blowX t u)| ≤ perPairErr κ := by
    have h := abs_sum_ind_sub_density_le κ Dp (sg t v) (sg t u)
      (fun a => abs_sg_le_one t v a) (fun b => abs_sg_le_one t u b)
    have hrw : rho * (∑ a : κ.Carrier, sg t v a) * (∑ b : κ.Carrier, sg t u b)
        = rho * K ^ 2 * (blowX t v * blowX t u) := by
      rw [sum_sg_eq, sum_sg_eq, hK]; ring
    rw [hrw] at h
    exact h
  rw [hsplit]
  have heq : (S1 - S2) / 2 - rho * K ^ 2 * ((1 - blowX t v * blowX t u) / 2)
      = ((S1 - rho * K ^ 2) - (S2 - rho * K ^ 2 * (blowX t v * blowX t u))) / 2 := by ring
  rw [heq, abs_le]
  rw [abs_le] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The summed estimates -/

/-- The relaxed cut with the rounded weights `mult p / M`, evaluated at the copy averages
`blowX t` of a cut `t` of the blow-up. -/
def relApprox {κ : FieldKernel L} (mult : Fin n × Fin n → ℕ) (M : ℕ) (t : Vtx n κ → Bool) : ℝ :=
  ∑ p ∈ Pairs n, ((mult p : ℝ) / M) * ((1 - blowX t p.1 * blowX t p.2) / 2)

/-- The per-pair relaxation coefficient lies in `[0, 1]`. -/
lemma coef_mem {κ : FieldKernel L} (t : Vtx n κ → Bool) (v u : Fin n) :
    0 ≤ (1 - blowX t v * blowX t u) / 2 ∧ (1 - blowX t v * blowX t u) / 2 ≤ 1 := by
  have h1 := abs_le.mp (abs_blowX_le_one t v)
  have h2 := abs_le.mp (abs_blowX_le_one t u)
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma relApprox_nonneg {κ : FieldKernel L} (mult : Fin n × Fin n → ℕ) (M : ℕ)
    (t : Vtx n κ → Bool) : 0 ≤ relApprox mult M t := by
  refine Finset.sum_nonneg fun p _ => ?_
  exact mul_nonneg (by positivity) (coef_mem t p.1 p.2).1

lemma relApprox_le_one {κ : FieldKernel L} {mult : Fin n × Fin n → ℕ} {M : ℕ} (hM : 0 < M)
    (hMsum : ∑ p ∈ Pairs n, mult p = M) (t : Vtx n κ → Bool) : relApprox mult M t ≤ 1 := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hstep : relApprox (κ := κ) mult M t ≤ ∑ p ∈ Pairs n, ((mult p : ℝ) / M) := by
    refine Finset.sum_le_sum fun p _ => ?_
    exact mul_le_of_le_one_right (by positivity) (coef_mem t p.1 p.2).2
  refine hstep.trans (le_of_eq ?_)
  rw [← Finset.sum_div]
  have hcast : ∑ p ∈ Pairs n, (mult p : ℝ) = (M : ℝ) := by
    rw [← hMsum]; push_cast; rfl
  rw [hcast, div_self (ne_of_gt hMR)]

/-- Dividing the per-pair error by the copy size squared: **the copy size cancels.** -/
lemma perPairErr_div (κ : FieldKernel L) :
    perPairErr κ / ((Fintype.card κ.Carrier : ℝ) ^ 2)
      = (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier) := by
  have hK : (0 : ℝ) < (Fintype.card κ.Carrier : ℝ) ^ 2 := by
    have := card_pos_real κ; positivity
  have hs : Real.sqrt (Fintype.card κ.Carrier) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (card_pos_real κ))
  unfold perPairErr
  field_simp

/-- **The blow-up's edge count**, normalized by the copy size squared. -/
lemma abs_card_edgeSet_sub (κ : FieldKernel L) {mult : Fin n × Fin n → ℕ} {M : ℕ}
    (hMsum : ∑ p ∈ Pairs n, mult p = M)
    {D : Fin n × Fin n → Finset (Fin L → Bool)} (hD : ∀ p ∈ Pairs n, (D p).card = mult p) :
    |((edgeSet κ D).card : ℝ) / ((Fintype.card κ.Carrier : ℝ) ^ 2) - (M : ℝ) / 2 ^ L|
      ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier) := by
  classical
  have hK : (0 : ℝ) < (Fintype.card κ.Carrier : ℝ) ^ 2 := by
    have := card_pos_real κ; positivity
  have hpt : ∀ p ∈ Pairs n,
      |(∑ a : κ.Carrier, ∑ b : κ.Carrier, ind κ (D p) a b)
        - ((mult p : ℝ) / 2 ^ L) * ((Fintype.card κ.Carrier : ℝ) ^ 2)| ≤ perPairErr κ := by
    intro p hp
    have h := abs_card_ind_sub_le κ (D p)
    rw [hD p hp] at h
    exact h
  have hsum := abs_sum_sub_le (Pairs n)
    (fun p => ∑ a : κ.Carrier, ∑ b : κ.Carrier, ind κ (D p) a b)
    (fun p => ((mult p : ℝ) / 2 ^ L) * ((Fintype.card κ.Carrier : ℝ) ^ 2)) (perPairErr κ) hpt
  have hG : ∑ p ∈ Pairs n, ((mult p : ℝ) / 2 ^ L) * ((Fintype.card κ.Carrier : ℝ) ^ 2)
      = ((M : ℝ) / 2 ^ L) * ((Fintype.card κ.Carrier : ℝ) ^ 2) := by
    rw [← Finset.sum_mul, ← Finset.sum_div]
    congr 2
    rw [← hMsum]; push_cast; rfl
  rw [hG, ← card_edgeSet κ D] at hsum
  have hbig : |((edgeSet κ D).card : ℝ) - ((M : ℝ) / 2 ^ L) * ((Fintype.card κ.Carrier : ℝ) ^ 2)|
      ≤ (n : ℝ) ^ 2 * perPairErr κ :=
    hsum.trans (mul_le_mul_of_nonneg_right (card_Pairs_le n) (perPairErr_nonneg κ))
  have hdiv : ((edgeSet κ D).card : ℝ) / ((Fintype.card κ.Carrier : ℝ) ^ 2) - (M : ℝ) / 2 ^ L
      = (((edgeSet κ D).card : ℝ) - ((M : ℝ) / 2 ^ L) * ((Fintype.card κ.Carrier : ℝ) ^ 2))
          / ((Fintype.card κ.Carrier : ℝ) ^ 2) := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hK, div_le_iff₀ hK]
  have hrw : (n : ℝ) ^ 2 * (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier)
      * ((Fintype.card κ.Carrier : ℝ) ^ 2) = (n : ℝ) ^ 2 * perPairErr κ := by
    unfold perPairErr; field_simp
  rw [hrw]
  exact hbig

/-- **The blow-up's cut count**, normalized by the copy size squared. -/
lemma abs_card_cut_edgeSet_sub {κ : FieldKernel L} {mult : Fin n × Fin n → ℕ} {M : ℕ} (hM : 0 < M)
    {D : Fin n × Fin n → Finset (Fin L → Bool)} (hD : ∀ p ∈ Pairs n, (D p).card = mult p)
    (t : Vtx n κ → Bool) :
    |((((edgeSet κ D).filter fun q => t q.1 ≠ t q.2).card : ℝ))
        / ((Fintype.card κ.Carrier : ℝ) ^ 2) - ((M : ℝ) / 2 ^ L) * relApprox mult M t|
      ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier) := by
  classical
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hK : (0 : ℝ) < (Fintype.card κ.Carrier : ℝ) ^ 2 := by
    have := card_pos_real κ; positivity
  have hpt : ∀ p ∈ Pairs n,
      |(∑ a : κ.Carrier, ∑ b : κ.Carrier,
          ind κ (D p) a b * (if t (p.1, a) = t (p.2, b) then (0 : ℝ) else 1))
        - ((mult p : ℝ) / 2 ^ L) * ((Fintype.card κ.Carrier : ℝ) ^ 2)
            * ((1 - blowX t p.1 * blowX t p.2) / 2)| ≤ perPairErr κ := by
    intro p hp
    have h := abs_pair_cut_sub (D p) t p.1 p.2
    rw [hD p hp] at h
    exact h
  have hsum := abs_sum_sub_le (Pairs n)
    (fun p => ∑ a : κ.Carrier, ∑ b : κ.Carrier,
      ind κ (D p) a b * (if t (p.1, a) = t (p.2, b) then (0 : ℝ) else 1))
    (fun p => ((mult p : ℝ) / 2 ^ L) * ((Fintype.card κ.Carrier : ℝ) ^ 2)
      * ((1 - blowX t p.1 * blowX t p.2) / 2)) (perPairErr κ) hpt
  have hG : ∑ p ∈ Pairs n, ((mult p : ℝ) / 2 ^ L) * ((Fintype.card κ.Carrier : ℝ) ^ 2)
        * ((1 - blowX t p.1 * blowX t p.2) / 2)
      = ((M : ℝ) / 2 ^ L) * relApprox mult M t * ((Fintype.card κ.Carrier : ℝ) ^ 2) := by
    rw [relApprox, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    field_simp
  rw [hG, ← card_cut_edgeSet D t] at hsum
  have hbig : |((((edgeSet κ D).filter fun q => t q.1 ≠ t q.2).card : ℝ))
      - ((M : ℝ) / 2 ^ L) * relApprox mult M t * ((Fintype.card κ.Carrier : ℝ) ^ 2)|
      ≤ (n : ℝ) ^ 2 * perPairErr κ :=
    hsum.trans (mul_le_mul_of_nonneg_right (card_Pairs_le n) (perPairErr_nonneg κ))
  have hdiv : ((((edgeSet κ D).filter fun q => t q.1 ≠ t q.2).card : ℝ))
        / ((Fintype.card κ.Carrier : ℝ) ^ 2) - ((M : ℝ) / 2 ^ L) * relApprox mult M t
      = (((((edgeSet κ D).filter fun q => t q.1 ≠ t q.2).card : ℝ))
          - ((M : ℝ) / 2 ^ L) * relApprox mult M t * ((Fintype.card κ.Carrier : ℝ) ^ 2))
          / ((Fintype.card κ.Carrier : ℝ) ^ 2) := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hK, div_le_iff₀ hK]
  have hrw : (n : ℝ) ^ 2 * (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier)
      * ((Fintype.card κ.Carrier : ℝ) ^ 2) = (n : ℝ) ^ 2 * perPairErr κ := by
    unfold perPairErr; field_simp
  rw [hrw]
  exact hbig

/-! ## The blow-up has edges, and its cut fraction tracks the relaxation -/

/-- Cancelling a common denominator in a quotient. -/
lemma div_div_div_self {x y c : ℝ} (hc : c ≠ 0) : (x / c) / (y / c) = x / y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · field_simp

/-- **The blow-up has at least one edge**, as `UniqueGames.DKKMS.BundledGraph` demands. -/
lemma edgeSet_nonempty {κ : FieldKernel L} {mult : Fin n × Fin n → ℕ} {M : ℕ} (hM : 0 < M)
    (hMsum : ∑ p ∈ Pairs n, mult p = M)
    {D : Fin n × Fin n → Finset (Fin L → Bool)} (hD : ∀ p ∈ Pairs n, (D p).card = mult p)
    (hthe : (n : ℝ) ^ 2 * (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier)
      ≤ ((M : ℝ) / 2 ^ L) / 2) :
    (edgeSet κ D).Nonempty := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hSden : (0 : ℝ) < (M : ℝ) / 2 ^ L := by positivity
  have h := abs_le.mp (abs_card_edgeSet_sub κ hMsum hD)
  have hpos : (0 : ℝ) < ((edgeSet κ D).card : ℝ) / ((Fintype.card κ.Carrier : ℝ) ^ 2) := by
    linarith [h.1]
  have hcard : ((edgeSet κ D).card : ℝ) ≠ 0 := by
    intro hc
    rw [hc, zero_div] at hpos
    exact lt_irrefl 0 hpos
  rw [Finset.nonempty_iff_ne_empty]
  intro hc
  exact hcard (by rw [hc]; simp)

/-- **The blow-up's cut fraction is within `4θ/S` of the rounded relaxation**, where
`θ = n² 2 ^ L / √K` is the summed per-pair error and `S = M / 2 ^ L` the normalized edge count,
provided `θ ≤ S / 2`. -/
lemma abs_cutRatio_sub_relApprox {κ : FieldKernel L} {mult : Fin n × Fin n → ℕ} {M : ℕ}
    (hM : 0 < M) (hMsum : ∑ p ∈ Pairs n, mult p = M)
    {D : Fin n × Fin n → Finset (Fin L → Bool)} (hD : ∀ p ∈ Pairs n, (D p).card = mult p)
    (t : Vtx n κ → Bool)
    (hthe : (n : ℝ) ^ 2 * (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier)
      ≤ ((M : ℝ) / 2 ^ L) / 2) :
    |cutRatio (edgeSet κ D) t - relApprox mult M t|
      ≤ 4 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier))
          / ((M : ℝ) / 2 ^ L) := by
  classical
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hSden : (0 : ℝ) < (M : ℝ) / 2 ^ L := by positivity
  have hK : ((Fintype.card κ.Carrier : ℝ) ^ 2) ≠ 0 := by
    have := card_pos_real κ; positivity
  have hcut : cutRatio (edgeSet κ D) t
      = (((((edgeSet κ D).filter fun q => t q.1 ≠ t q.2).card : ℝ))
            / ((Fintype.card κ.Carrier : ℝ) ^ 2))
        / (((edgeSet κ D).card : ℝ) / ((Fintype.card κ.Carrier : ℝ) ^ 2)) := by
    rw [div_div_div_self hK, cutRatio]
  rw [hcut]
  exact ratio_close hSden (relApprox_nonneg mult M t) (relApprox_le_one hM hMsum t)
    (abs_card_cut_edgeSet_sub hM hD t) (abs_card_edgeSet_sub κ hMsum hD) hthe

/-- **The rounding error**: the rounded relaxation is close to the true one. -/
lemma abs_relApprox_sub_relaxedCut {κ : FieldKernel L} (P : NegProbOp (Fin n))
    (hdiag : ∀ a, P.A a a = 0) (mult : Fin n × Fin n → ℕ) (M : ℕ) (t : Vtx n κ → Bool)
    {c : ℝ} (hMerr : ∑ p ∈ Pairs n, |(mult p : ℝ) / M - P.w p.1 p.2| ≤ c) :
    |relApprox mult M t - P.relaxedCut (blowX t)| ≤ c := by
  rw [relaxedCut_eq_sum_pairs P hdiag, relApprox, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum ?_) hMerr)
  intro p _
  have hc := coef_mem t p.1 p.2
  have heq : ((mult p : ℝ) / M) * ((1 - blowX t p.1 * blowX t p.2) / 2)
      - P.w p.1 p.2 * (1 - blowX t p.1 * blowX t p.2) / 2
      = ((mult p : ℝ) / M - P.w p.1 p.2) * ((1 - blowX t p.1 * blowX t p.2) / 2) := by ring
  rw [heq, abs_mul, abs_of_nonneg hc.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hc.2

/-- The constant-on-copies cut has copy averages the `±1` embedding it came from. -/
lemma blowX_const {κ : FieldKernel L} (s : Fin n → Bool) :
    blowX (fun q : Vtx n κ => s q.1) = NegProbOp.signVec s := by
  funext v
  have hK : (0 : ℝ) < (Fintype.card κ.Carrier : ℝ) := card_pos_real κ
  have hsum : (∑ a : κ.Carrier, sg (fun q : Vtx n κ => s q.1) v a)
      = ∑ _a : κ.Carrier, NegProbOp.signVec s v := Finset.sum_congr rfl fun a _ => rfl
  rw [blowX, hsum, sum_const_card, mul_div_cancel_left₀ _ (ne_of_gt hK)]

/-! ## Choosing the parameters

Both parameters are *explicit* logarithms, which is what makes the blow-up polynomial:

* `logScale n c` is the rounding scale: `2 ^ logScale n c` lies between `16 n² c + 2` and twice
  that, so it is `Θ(n² c)` rather than the unbounded `M` of `exists_mult_approx`;
* `fieldExp n c` is the field exponent: with `W = 2 ^ logScale n c`, `2 ^ fieldExp n c` exceeds
  `W · ((64 n² W c)² + 1)` and is at most twice that, so it is `Θ(n¹⁰ c⁵)`.  The factor `W`
  guarantees `logScale n c ≤ fieldExp n c`, so the field has at least `L` bits.
-/

/-- The rounding scale: `2 ^ logScale n c` is the least power of two above `16 n² c + 2`. -/
def logScale (n c : ℕ) : ℕ := Nat.log 2 (16 * n ^ 2 * c + 2) + 1

/-- The field exponent: the blow-up replaces each vertex by the field of size
`2 ^ fieldExp n c`. -/
def fieldExp (n c : ℕ) : ℕ :=
  logScale n c + (Nat.log 2 ((64 * n ^ 2 * 2 ^ logScale n c * c) ^ 2 + 1) + 1)

lemma lt_pow_logScale (n c : ℕ) : 16 * n ^ 2 * c + 2 < 2 ^ logScale n c :=
  Nat.lt_pow_succ_log_self (by norm_num) _

lemma pow_logScale_le (n c : ℕ) : 2 ^ logScale n c ≤ 2 * (16 * n ^ 2 * c + 2) := by
  have h := Nat.pow_log_le_self 2 (show 16 * n ^ 2 * c + 2 ≠ 0 by omega)
  rw [logScale, pow_succ]
  omega

lemma logScale_le_fieldExp (n c : ℕ) : logScale n c ≤ fieldExp n c := Nat.le_add_right _ _

lemma fieldExp_pos (n c : ℕ) : 0 < fieldExp n c := by
  have h : 0 < logScale n c := by rw [logScale]; omega
  have h2 := logScale_le_fieldExp n c
  omega

lemma sq_lt_pow_fieldExp (n c : ℕ) :
    (64 * n ^ 2 * 2 ^ logScale n c * c) ^ 2 < 2 ^ fieldExp n c := by
  set Bn := 64 * n ^ 2 * 2 ^ logScale n c * c with hBn
  have h1 : Bn ^ 2 + 1 < 2 ^ (Nat.log 2 (Bn ^ 2 + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ fieldExp n c = 2 ^ logScale n c * 2 ^ (Nat.log 2 (Bn ^ 2 + 1) + 1) := by
    rw [fieldExp, pow_add]
  have h3 : 0 < 2 ^ logScale n c := pow_pos (by norm_num) _
  rw [h2]
  calc Bn ^ 2 < 2 ^ (Nat.log 2 (Bn ^ 2 + 1) + 1) := by omega
    _ ≤ 2 ^ logScale n c * 2 ^ (Nat.log 2 (Bn ^ 2 + 1) + 1) := Nat.le_mul_of_pos_left _ h3

lemma pow_fieldExp_le (n c : ℕ) :
    2 ^ fieldExp n c
      ≤ 2 ^ logScale n c * (2 * ((64 * n ^ 2 * 2 ^ logScale n c * c) ^ 2 + 1)) := by
  rw [fieldExp, pow_add, pow_succ]
  refine Nat.mul_le_mul_left _ ?_
  have h := Nat.pow_log_le_self 2
    (show (64 * n ^ 2 * 2 ^ logScale n c * c) ^ 2 + 1 ≠ 0 by omega)
  omega

/-! ## The size bound -/

/-- **The arithmetic behind the polynomial size bound.**  Every parameter of the construction is
bounded by a fixed power of `m = (n+1)(c+1)`, and the vertex count by `m ^ 48`. -/
lemma card_bound_aux {n c W K m : ℕ} (hm : 2 ≤ m) (hnm : n ≤ m) (hcm : c ≤ m)
    (hW : W ≤ 2 * (16 * n ^ 2 * c + 2)) (hK : K ≤ W * (2 * ((64 * n ^ 2 * W * c) ^ 2 + 1))) :
    n * K ≤ m ^ 48 := by
  have h16 : (16 : ℕ) ≤ m ^ 4 := by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  have h64 : (64 : ℕ) ≤ m ^ 6 := by
    calc (64 : ℕ) = 2 ^ 6 := by norm_num
      _ ≤ m ^ 6 := Nat.pow_le_pow_left hm 6
  have hn2 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm 2
  have hm7 : 2 ≤ m ^ 7 := le_trans hm (Nat.le_self_pow (by norm_num) m)
  have hAle : 16 * n ^ 2 * c + 2 ≤ m ^ 8 := by
    have h1 : 16 * n ^ 2 * c ≤ m ^ 7 := by
      calc 16 * n ^ 2 * c ≤ m ^ 4 * m ^ 2 * m := Nat.mul_le_mul (Nat.mul_le_mul h16 hn2) hcm
        _ = m ^ 7 := by ring
    calc 16 * n ^ 2 * c + 2 ≤ m ^ 7 + m ^ 7 := Nat.add_le_add h1 hm7
      _ = 2 * m ^ 7 := by ring
      _ ≤ m * m ^ 7 := Nat.mul_le_mul_right _ hm
      _ = m ^ 8 := by ring
  have hWle : W ≤ m ^ 9 := by
    calc W ≤ 2 * (16 * n ^ 2 * c + 2) := hW
      _ ≤ m * m ^ 8 := Nat.mul_le_mul hm hAle
      _ = m ^ 9 := by ring
  have hBle : 64 * n ^ 2 * W * c ≤ m ^ 18 := by
    calc 64 * n ^ 2 * W * c ≤ m ^ 6 * m ^ 2 * m ^ 9 * m :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h64 hn2) hWle) hcm
      _ = m ^ 18 := by ring
  have hm36 : 1 ≤ m ^ 36 := Nat.one_le_pow _ _ (by omega)
  have hB2 : (64 * n ^ 2 * W * c) ^ 2 + 1 ≤ m ^ 37 := by
    have h1 : (64 * n ^ 2 * W * c) ^ 2 ≤ m ^ 36 := by
      calc (64 * n ^ 2 * W * c) ^ 2 ≤ (m ^ 18) ^ 2 := Nat.pow_le_pow_left hBle 2
        _ = m ^ 36 := by ring
    calc (64 * n ^ 2 * W * c) ^ 2 + 1 ≤ m ^ 36 + m ^ 36 := Nat.add_le_add h1 hm36
      _ = 2 * m ^ 36 := by ring
      _ ≤ m * m ^ 36 := Nat.mul_le_mul_right _ hm
      _ = m ^ 37 := by ring
  have hKle : K ≤ m ^ 47 := by
    calc K ≤ W * (2 * ((64 * n ^ 2 * W * c) ^ 2 + 1)) := hK
      _ ≤ m ^ 9 * (m * m ^ 37) := Nat.mul_le_mul hWle (Nat.mul_le_mul hm hB2)
      _ = m ^ 47 := by ring
  calc n * K ≤ m * m ^ 47 := Nat.mul_le_mul hnm hKle
    _ = m ^ 48 := by ring

/-! ## The error accounting -/

/-- The per-pair error is below `e / 64` once the field is large enough. -/
lemma theta_le_aux {N2 W s e cc : ℝ} (hN2 : 0 ≤ N2) (hW : 0 ≤ W) (he : 0 ≤ e)
    (hcc : 1 ≤ e * cc) (hs : 64 * N2 * W * cc ≤ s) (hspos : 0 < s) :
    N2 * W / s ≤ e / 64 := by
  rw [div_le_iff₀ hspos]
  have h1 : e / 64 * (64 * N2 * W * cc) ≤ e / 64 * s :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith [h1, mul_le_mul_of_nonneg_right hcc (mul_nonneg hN2 hW)]

/-- The per-pair error is below `1/4` once the field is large enough. -/
lemma theta_le_quarter_aux {N2 W s cc : ℝ} (hN2 : 0 ≤ N2) (hW : 0 ≤ W) (hcc : 1 ≤ cc)
    (hs : 64 * N2 * W * cc ≤ s) (hspos : 0 < s) : N2 * W / s ≤ 1 / 4 := by
  rw [div_le_iff₀ hspos]
  nlinarith [hs, mul_nonneg hN2 hW,
    mul_nonneg (sub_nonneg.mpr hcc) (mul_nonneg hN2 hW)]

/-- Turning the two per-pair bounds into the quotient bound `4θ/S ≤ eta/8`. -/
lemma quot_le_aux {θ S e : ℝ} (hθ : θ ≤ e / 64) (hS : 1 / 2 ≤ S) (he : 0 ≤ e) :
    4 * θ / S ≤ e / 8 := by
  have hSpos : (0 : ℝ) < S := by linarith
  rw [div_le_iff₀ hSpos]
  nlinarith [hθ, hS, he]

/-! ## The unweighting theorem -/

/-- **A zero-diagonal weighted Max-Cut-Gain instance is an unweighted graph of polynomial size,
up to `eta`.**

There is a `UniqueGames.DKKMS.BundledGraph` `H` with at most `((P.n + 1) · (⌈1/eta⌉ + 1)) ^ 64`
vertices such that every cut `s` of `P` has a cut `t` of `H` with
`P.cutFraction s - eta ≤ H.cutFraction t`, and every cut `t` of `H` has a cut `s` of `P` with
`H.cutFraction t ≤ P.cutFraction s + eta`.  The
blow-up has `P.n · 2 ^ fieldExp P.n ⌈1/eta⌉` vertices, which the proof bounds by exponent `48`.
The polynomial bound is what makes it possible to restate the reduction over a map in
`Complexity.FP`; the product-blob construction of `Boolean.Regularity.Quasirandom` is
quasipolynomial in size. -/
theorem exists_bundledGraph_poly (P : BundledNegProbOp) (hdiag : ∀ a, P.op.A a a = 0)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ H : DKKMS.BundledGraph,
      H.n ≤ ((P.n + 1) * (⌈1 / eta⌉₊ + 1)) ^ 64 ∧
      (∀ s : Fin P.n → Bool, ∃ t : Fin H.n → Bool, P.op.cutFraction s - eta ≤ H.cutFraction t) ∧
      (∀ t : Fin H.n → Bool, ∃ s : Fin P.n → Bool,
        H.cutFraction t ≤ P.op.cutFraction s + eta) := by
  classical
  set c : ℕ := ⌈1 / eta⌉₊ with hcdef
  have hc0 : 0 < c := Nat.ceil_pos.mpr (by positivity)
  have hcR : (1 : ℝ) / eta ≤ (c : ℝ) := Nat.le_ceil _
  have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0
  have hetac : (1 : ℝ) ≤ eta * (c : ℝ) := by
    rw [div_le_iff₀ heta] at hcR; linarith
  set L : ℕ := logScale P.n c with hLdef
  set k : ℕ := fieldExp P.n c with hkdef
  obtain ⟨κ, hκcard⟩ := exists_fieldKernel L k (logScale_le_fieldExp P.n c) (fieldExp_pos P.n c)
  -- the rounding scale, as a real
  have hWlt : 16 * (P.n : ℝ) ^ 2 * (c : ℝ) + 2 < (2 : ℝ) ^ L := by
    have h : (16 * P.n ^ 2 * c + 2 : ℕ) < 2 ^ L := lt_pow_logScale P.n c
    have h2 := (Nat.cast_lt (α := ℝ)).mpr h
    push_cast at h2
    linarith
  have hWpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hn2c : (P.n : ℝ) ^ 2 ≤ 16 * (P.n : ℝ) ^ 2 * (c : ℝ) := by
    nlinarith [sq_nonneg ((P.n : ℝ)), hcR1]
  have hcardle : ((Pairs P.n).card : ℝ) ≤ (P.n : ℝ) ^ 2 := card_Pairs_le P.n
  have hcardnn : (0 : ℝ) ≤ ((Pairs P.n).card : ℝ) := Nat.cast_nonneg _
  -- Step 1: round the edge weights at the scale `2 ^ L`.
  have hwnn : ∀ p ∈ Pairs P.n, 0 ≤ P.op.w p.1 p.2 := fun p _ => P.op.w_nonneg _ _
  have hwsum : ∑ p ∈ Pairs P.n, P.op.w p.1 p.2 = 1 := sum_w_pairs P.op hdiag
  have hNcast : (((2 ^ L : ℕ) : ℝ)) = (2 : ℝ) ^ L := by push_cast; ring
  have hcardlt : ((Pairs P.n).card : ℝ) < ((2 ^ L : ℕ) : ℝ) := by
    rw [hNcast]; linarith
  obtain ⟨mult, M, hMpos, hMsum, hmultle, hMleN, hMgeN, hMerrRaw⟩ :=
    exists_mult_approx_at (Pairs P.n) (fun p => P.op.w p.1 p.2) hwnn hwsum (2 ^ L) hcardlt
  rw [hNcast] at hMleN hMgeN hMerrRaw
  -- the rounding error is at most `eta / 8`
  have hMerr : ∑ p ∈ Pairs P.n, |(mult p : ℝ) / M - P.op.w p.1 p.2| ≤ eta / 8 := by
    refine hMerrRaw.trans ?_
    rw [div_le_iff₀ hWpos]
    nlinarith [hcardle, hn2c, hWlt, heta.le, hetac, hcardnn]
  -- the total rounded mass is at least a half
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hSden : (0 : ℝ) < (M : ℝ) / 2 ^ L := by positivity
  have hShalf : (1 : ℝ) / 2 ≤ (M : ℝ) / 2 ^ L := by
    rw [le_div_iff₀ hWpos]
    nlinarith [hMgeN, hcardle, hn2c, hWlt, hcardnn]
  have hSone : (M : ℝ) / 2 ^ L ≤ 1 := by
    rw [div_le_one hWpos]; exact hMleN
  -- Step 2: realize the multiplicities as densities `mult p / 2 ^ L`.
  have hDex : ∀ p : Fin P.n × Fin P.n, ∃ Dp : Finset (Fin L → Bool),
      Dp.card = if p ∈ Pairs P.n then mult p else 0 := by
    intro p
    refine exists_card_eq L ?_
    split
    · rename_i hp; exact hmultle p hp
    · exact Nat.zero_le _
  choose D hDcard using hDex
  have hD : ∀ p ∈ Pairs P.n, (D p).card = mult p := by
    intro p hp; rw [hDcard p]; simp [hp]
  -- Step 3: the field is large enough that the per-pair error is tiny.
  have hsqpos : (0 : ℝ) < Real.sqrt (Fintype.card κ.Carrier) :=
    Real.sqrt_pos.mpr (card_pos_real κ)
  have hsqrt : 64 * (P.n : ℝ) ^ 2 * (2 : ℝ) ^ L * (c : ℝ)
      ≤ Real.sqrt (Fintype.card κ.Carrier) := by
    have hnat : (64 * P.n ^ 2 * 2 ^ L * c) ^ 2 < Fintype.card κ.Carrier := by
      rw [hκcard]; exact sq_lt_pow_fieldExp P.n c
    have hreal : ((64 * P.n ^ 2 * 2 ^ L * c : ℕ) : ℝ) ^ 2 ≤ (Fintype.card κ.Carrier : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hnat.le
      push_cast at h ⊢
      linarith
    have hBnn : (0 : ℝ) ≤ ((64 * P.n ^ 2 * 2 ^ L * c : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep : ((64 * P.n ^ 2 * 2 ^ L * c : ℕ) : ℝ)
        ≤ Real.sqrt (Fintype.card κ.Carrier) := by
      rw [← Real.sqrt_sq hBnn]
      exact Real.sqrt_le_sqrt hreal
    have hcast : ((64 * P.n ^ 2 * 2 ^ L * c : ℕ) : ℝ)
        = 64 * (P.n : ℝ) ^ 2 * (2 : ℝ) ^ L * (c : ℝ) := by push_cast; ring
    rw [hcast] at hstep
    exact hstep
  have hthe1 : (P.n : ℝ) ^ 2 * (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier) ≤ eta / 64 :=
    theta_le_aux (by positivity) hWpos.le heta.le hetac hsqrt hsqpos
  have hthe0 : (P.n : ℝ) ^ 2 * (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier) ≤ 1 / 4 :=
    theta_le_quarter_aux (by positivity) hWpos.le hcR1 hsqrt hsqpos
  have hthe2 : (P.n : ℝ) ^ 2 * (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier)
      ≤ ((M : ℝ) / 2 ^ L) / 2 := by linarith
  -- Step 4: the blow-up, transported to `Fin _`.
  obtain ⟨H, φ, hHn, hHcut, hφ⟩ :=
    exists_bundledGraph_transport (edgeSet (n := P.n) κ D)
      (edgeSet_nonempty hMpos hMsum hD hthe2)
  -- Step 5: the main estimate.
  have hquot : 4 * ((P.n : ℝ) ^ 2 * (2 : ℝ) ^ L / Real.sqrt (Fintype.card κ.Carrier))
      / ((M : ℝ) / 2 ^ L) ≤ eta / 8 :=
    quot_le_aux hthe1 hShalf heta.le
  have hmain : ∀ t' : Vtx P.n κ → Bool,
      |cutRatio (edgeSet κ D) t' - P.op.relaxedCut (blowX t')| ≤ eta / 4 := by
    intro t'
    have h1 := abs_cutRatio_sub_relApprox hMpos hMsum hD t' hthe2
    have h2 := abs_relApprox_sub_relaxedCut P.op hdiag mult M t' hMerr
    have h1' := abs_le.mp (le_trans h1 hquot)
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  refine ⟨H, ?_, ?_, ?_⟩
  · -- the size bound
    have hcardVtx : Fintype.card (Vtx P.n κ) = P.n * 2 ^ k := by
      rw [Fintype.card_prod, Fintype.card_fin, hκcard]
    have hm : 2 ≤ (P.n + 1) * (c + 1) := by
      have : 2 ≤ c + 1 := by omega
      calc 2 ≤ c + 1 := this
        _ ≤ (P.n + 1) * (c + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hnm : P.n ≤ (P.n + 1) * (c + 1) :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
    have hcm : c ≤ (P.n + 1) * (c + 1) :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by omega))
    have hbound : P.n * 2 ^ k ≤ ((P.n + 1) * (c + 1)) ^ 48 :=
      card_bound_aux hm hnm hcm (pow_logScale_le P.n c) (pow_fieldExp_le P.n c)
    calc H.n = Fintype.card (Vtx P.n κ) := hHn
      _ = P.n * 2 ^ k := hcardVtx
      _ ≤ ((P.n + 1) * (c + 1)) ^ 48 := hbound
      _ ≤ ((P.n + 1) * (c + 1)) ^ 64 := Nat.pow_le_pow_right (by omega) (by norm_num)
  · -- completeness: keep the cut constant on each copy
    intro s
    obtain ⟨t, ht⟩ := hφ (fun q : Vtx P.n κ => s q.1)
    refine ⟨t, ?_⟩
    have h := abs_le.mp (hmain (fun q : Vtx P.n κ => s q.1))
    rw [blowX_const, NegProbOp.relaxedCut_signVec] at h
    rw [hHcut t, ht]
    linarith [h.1]
  · -- soundness: round the copy averages
    intro t
    obtain ⟨s, hs⟩ :=
      P.op.exists_cutFraction_ge_relaxedCut hdiag (x := blowX (φ t))
        (fun v => abs_blowX_le_one (φ t) v)
    refine ⟨s, ?_⟩
    have h := abs_le.mp (hmain (φ t))
    rw [hHcut t]
    linarith [h.2]

/-- **A zero-diagonal weighted Max-Cut-Gain instance is an unweighted graph, up to `eta`.**

This proves `UniqueGames.KhotODonnell.exists_bundledGraph_of_diagFree`; `exists_bundledGraph_poly`
is the same statement with the polynomial size bound on the constructed graph. -/
theorem exists_bundledGraph (P : BundledNegProbOp) (hdiag : ∀ a, P.op.A a a = 0)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ H : DKKMS.BundledGraph,
      (∀ s : Fin P.n → Bool, ∃ t : Fin H.n → Bool, P.op.cutFraction s - eta ≤ H.cutFraction t) ∧
      (∀ t : Fin H.n → Bool, ∃ s : Fin P.n → Bool,
        H.cutFraction t ≤ P.op.cutFraction s + eta) := by
  obtain ⟨H, -, h1, h2⟩ := exists_bundledGraph_poly P hdiag heta
  exact ⟨H, h1, h2⟩

end

end UniqueGames.KhotODonnell.Blowup
