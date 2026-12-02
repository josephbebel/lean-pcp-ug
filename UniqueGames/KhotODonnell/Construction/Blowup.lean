import UniqueGames.KhotODonnell.Unweighting.Blowup

/-!
# The quasirandom blow-up as a `def`

`UniqueGames.KhotODonnell.Blowup.exists_bundledGraph_poly` builds an unweighted graph from a
zero-diagonal weighted Max-Cut-Gain instance explicitly and then hides it behind an `∃ H, …`.
This file states the same construction as a chain of `def`s, ending in

    Blowup.blowupGraph : (P : BundledNegProbOp) → (eta : ℝ) → (∀ a, P.op.A a a = 0) → 0 < eta →
      UniqueGames.DKKMS.BundledGraph

together with the same three conclusions, proved about that `def`
(`blowupGraph_size`, `blowupGraph_yes`, `blowupGraph_no`).

## Which pieces are explicit and which are `Exists.choose`

Explicit `def`s:

* `scaleC`, `koL`, `koK` — the granularity `⌈1/eta⌉₊` and the two explicit logarithms;
* `koMult`, `koM` — the flooring `⌊w · 2^L⌋₊` and its total (the witness of
  `exists_mult_approx_at`);
* `koEdges` — `Blowup.edgeSet` at the chosen data;
* `transportGraph`, `blowupGraph` — the transport to `Fin _`, which
  `exists_bundledGraph_transport` also builds explicitly.

`koMult` floors real weights, so it does not evaluate; `koMultQ` in
`UniqueGames.KhotODonnell.Computable.RationalWeights` computes it from rational data.

Obtained by `Exists.choose` (each is a bounded finite search; the modules
`UniqueGames.KhotODonnell.Computable.Field` and `UniqueGames.KhotODonnell.Computable.Blowup` give
explicit replacements):

* `koField` — `QuasirandomField.exists_fieldKernel`, i.e. `GaloisField 2 k` together with a
  `ZMod 2`-basis.  Both `Fintype.ofFinite` and `Module.finBasisOfFinrankEq` use choice, so the
  `FieldKernel` can be written as a `def` but not as a computable one; a computable version needs
  an explicit irreducible polynomial over `ZMod 2` of degree `k` (`koFieldKernel`).
* `koPatterns` — `QuasirandomField.exists_card_eq`, a subset of `Fin L → Bool` of prescribed
  cardinality (`Finset.exists_subset_card_eq`); `patternsOfCard` is an explicit one.
* `Fintype.equivFin` inside `transportGraph`.
-/

namespace UniqueGames.KhotODonnell.Blowup

open scoped BigOperators
open KhotODonnell Boolean.QuasirandomField

noncomputable section

/-! ## Transporting a finite edge set to `Fin _`, as a `def` -/

/-- The transport map on pairs. -/
def transportEmbed {α : Type*} [Fintype α] (q : α × α) :
    Fin (Fintype.card α) × Fin (Fintype.card α) :=
  (Fintype.equivFin α q.1, Fintype.equivFin α q.2)

lemma transportEmbed_injective {α : Type*} [Fintype α] :
    Function.Injective (transportEmbed (α := α)) := by
  intro q q' h
  have h1 : Fintype.equivFin α q.1 = Fintype.equivFin α q'.1 := congrArg Prod.fst h
  have h2 : Fintype.equivFin α q.2 = Fintype.equivFin α q'.2 := congrArg Prod.snd h
  exact Prod.ext ((Fintype.equivFin α).injective h1) ((Fintype.equivFin α).injective h2)

/-- The graph on `Fin (card α)` obtained by transporting the edge set `E` along
`Fintype.equivFin`: `exists_bundledGraph_transport` as a `def`. -/
def transportGraph {α : Type*} [Fintype α] [DecidableEq α] (E : Finset (α × α))
    (hE : E.Nonempty) : DKKMS.BundledGraph :=
  ⟨Fintype.card α, E.image transportEmbed, hE.image _⟩

@[simp] lemma transportGraph_n {α : Type*} [Fintype α] [DecidableEq α] (E : Finset (α × α))
    (hE : E.Nonempty) : (transportGraph E hE).n = Fintype.card α := rfl

lemma transportGraph_cutFraction {α : Type*} [Fintype α] [DecidableEq α] (E : Finset (α × α))
    (hE : E.Nonempty) (t : Fin (transportGraph E hE).n → Bool) :
    (transportGraph E hE).cutFraction t = cutRatio E (fun a => t (Fintype.equivFin α a)) := by
  classical
  show ((((E.image transportEmbed).filter fun q => t q.1 ≠ t q.2).card : ℝ)
      / ((E.image transportEmbed).card : ℝ)) = _
  rw [cutRatio, Finset.card_image_of_injective _ transportEmbed_injective]
  congr 2
  rw [Finset.filter_image, Finset.card_image_of_injective _ transportEmbed_injective]
  rfl

lemma transportGraph_surjective {α : Type*} [Fintype α] [DecidableEq α] (E : Finset (α × α))
    (hE : E.Nonempty) (t' : α → Bool) :
    ∃ t : Fin (transportGraph E hE).n → Bool,
      (fun a => t (Fintype.equivFin α a)) = t' :=
  ⟨fun i => t' ((Fintype.equivFin α).symm i), by funext a; simp⟩

/-! ## The parameters -/

/-- The granularity `⌈1/eta⌉₊`. -/
def scaleC (eta : ℝ) : ℕ := ⌈1 / eta⌉₊

variable (P : BundledNegProbOp) (eta : ℝ)

/-- The rounding scale `L = logScale n ⌈1/eta⌉₊` of the blow-up: weights are rounded to
multiples of `2 ^ (-L)`. -/
def koL : ℕ := logScale P.n (scaleC eta)

/-- The field exponent `k = fieldExp n ⌈1/eta⌉₊` of the blow-up: the field has `2 ^ k`
elements. -/
def koK : ℕ := fieldExp P.n (scaleC eta)

/-- The field kernel.  `Exists.choose` on `QuasirandomField.exists_fieldKernel`. -/
def koField : FieldKernel (koL P eta) :=
  (exists_fieldKernel (koL P eta) (koK P eta)
    (logScale_le_fieldExp _ _) (fieldExp_pos _ _)).choose

lemma koField_card : Fintype.card (koField P eta).Carrier = 2 ^ koK P eta :=
  (exists_fieldKernel (koL P eta) (koK P eta)
    (logScale_le_fieldExp _ _) (fieldExp_pos _ _)).choose_spec

/-- The rounded edge multiplicities: the explicit flooring at scale `2 ^ koL`. -/
def koMult (p : Fin P.n × Fin P.n) : ℕ :=
  ⌊P.op.w p.1 p.2 * ((2 ^ koL P eta : ℕ) : ℝ)⌋₊

/-- The total rounded mass. -/
def koM : ℕ := ∑ p ∈ Pairs P.n, koMult P eta p

/-- The bit patterns realizing each density.  `Exists.choose` on
`QuasirandomField.exists_card_eq`; the cardinality is clamped so that the `def` needs no
hypotheses. -/
def koPatterns (p : Fin P.n × Fin P.n) : Finset (Fin (koL P eta) → Bool) :=
  (exists_card_eq (koL P eta)
    (m := min (koMult P eta p) (2 ^ koL P eta)) (min_le_right _ _)).choose

lemma koPatterns_card (p : Fin P.n × Fin P.n) :
    (koPatterns P eta p).card = min (koMult P eta p) (2 ^ koL P eta) :=
  (exists_card_eq (koL P eta)
    (m := min (koMult P eta p) (2 ^ koL P eta)) (min_le_right _ _)).choose_spec

/-- The blow-up's edge set `edgeSet (koField P eta) (koPatterns P eta)`. -/
def koEdges : Finset (Vtx P.n (koField P eta) × Vtx P.n (koField P eta)) :=
  edgeSet (koField P eta) (koPatterns P eta)

/-! ## `exists_mult_approx_at`, restated about the explicit flooring

`exists_mult_approx_at` hides `mult e = ⌊w e · N⌋₊` behind an existential.  The two lemmas below
state its conclusions about that formula, so that `koMult` and `koM` can be `def`s. -/

section Flooring

variable {α : Type*} (s : Finset α) (w : α → ℝ)

/-- The floor is at most `N` when the weights sum to one. -/
lemma floor_mult_le (hw : ∀ e ∈ s, 0 ≤ w e) (hsum : ∑ e ∈ s, w e = 1) (N : ℕ) {e : α}
    (he : e ∈ s) : ⌊w e * (N : ℝ)⌋₊ ≤ N := by
  have hwe1 : w e ≤ 1 := by
    have h := Finset.single_le_sum (f := w) hw he
    rw [hsum] at h; exact h
  have hNposR : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hle : w e * N ≤ (N : ℝ) := by nlinarith [hw e he]
  exact Nat.floor_le_of_le hle

/-- The total-variation cost of flooring, restated about the explicit floor. -/
lemma floor_mult_err (hw : ∀ e ∈ s, 0 ≤ w e) (hsum : ∑ e ∈ s, w e = 1) (N : ℕ)
    (hN : (s.card : ℝ) < N) (M : ℕ) (hMpos : 0 < M)
    (hMcast : (M : ℝ) = ∑ e ∈ s, (⌊w e * (N : ℝ)⌋₊ : ℝ)) (hMleN : (M : ℝ) ≤ N)
    (hMgeN : (N : ℝ) - s.card ≤ (M : ℝ)) :
    ∑ e ∈ s, |(⌊w e * (N : ℝ)⌋₊ : ℝ) / M - w e| ≤ 2 * s.card / N := by
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s.card]
  have hterm : ∀ e ∈ s, |(⌊w e * (N : ℝ)⌋₊ : ℝ) / M - w e|
      ≤ ((⌊w e * (N : ℝ)⌋₊ : ℝ) / M - (⌊w e * (N : ℝ)⌋₊ : ℝ) / N)
        + (w e - (⌊w e * (N : ℝ)⌋₊ : ℝ) / N) := by
    intro e he
    have hfl : ((⌊w e * (N : ℝ)⌋₊ : ℕ) : ℝ) ≤ w e * N :=
      Nat.floor_le (mul_nonneg (hw e he) (Nat.cast_nonneg N))
    have h1 : (⌊w e * (N : ℝ)⌋₊ : ℝ) / N ≤ w e := by
      rw [div_le_iff₀ hNposR]; exact hfl
    have h2 : (⌊w e * (N : ℝ)⌋₊ : ℝ) / N ≤ (⌊w e * (N : ℝ)⌋₊ : ℝ) / M :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hMposR hMleN
    rcases abs_cases ((⌊w e * (N : ℝ)⌋₊ : ℝ) / M - w e) with ⟨heq, -⟩ | ⟨heq, -⟩ <;>
      rw [heq] <;> linarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib]
  have hA : ∑ e ∈ s, ((⌊w e * (N : ℝ)⌋₊ : ℝ) / M - (⌊w e * (N : ℝ)⌋₊ : ℝ) / N)
      = 1 - (M : ℝ) / N := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← hMcast,
      div_self (ne_of_gt hMposR)]
  have hB : ∑ e ∈ s, (w e - (⌊w e * (N : ℝ)⌋₊ : ℝ) / N) = 1 - (M : ℝ) / N := by
    rw [Finset.sum_sub_distrib, hsum, ← Finset.sum_div, ← hMcast]
  rw [hA, hB]
  have hfrac : 1 - (M : ℝ) / N ≤ (s.card : ℝ) / N := by
    have hsplit : (s.card : ℝ) / N + (M : ℝ) / N = ((s.card : ℝ) + M) / N := by ring
    rw [sub_le_iff_le_add, hsplit, le_div_iff₀ hNposR, one_mul]
    linarith
  have hrw : 2 * (s.card : ℝ) / N = 2 * ((s.card : ℝ) / N) := by ring
  rw [hrw]
  linarith

end Flooring

/-! ## The parameter arithmetic -/

section Params

variable (P : BundledNegProbOp) (eta : ℝ)

lemma scaleC_pos (heta : 0 < eta) : 0 < scaleC eta :=
  Nat.ceil_pos.mpr (one_div_pos.mpr heta)

lemma one_le_scaleC (heta : 0 < eta) : (1 : ℝ) ≤ (scaleC eta : ℝ) := by
  exact_mod_cast scaleC_pos eta heta

lemma one_le_eta_mul_scaleC (heta : 0 < eta) : (1 : ℝ) ≤ eta * (scaleC eta : ℝ) := by
  have hcR : (1 : ℝ) / eta ≤ (scaleC eta : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ heta] at hcR
  linarith

lemma pow_koL_cast : (((2 ^ koL P eta : ℕ) : ℝ)) = (2 : ℝ) ^ koL P eta := by push_cast; ring

lemma pow_koL_pos : (0 : ℝ) < (2 : ℝ) ^ koL P eta := by positivity

lemma pow_koL_gt : 16 * (P.n : ℝ) ^ 2 * (scaleC eta : ℝ) + 2 < (2 : ℝ) ^ koL P eta := by
  have h : (16 * P.n ^ 2 * scaleC eta + 2 : ℕ) < 2 ^ koL P eta := lt_pow_logScale P.n (scaleC eta)
  have h2 := (Nat.cast_lt (α := ℝ)).mpr h
  push_cast at h2
  linarith

lemma sq_le_scaled (heta : 0 < eta) :
    (P.n : ℝ) ^ 2 ≤ 16 * (P.n : ℝ) ^ 2 * (scaleC eta : ℝ) := by
  nlinarith [sq_nonneg ((P.n : ℝ)), one_le_scaleC eta heta]

lemma sixteen_sq_le_scaled (heta : 0 < eta) :
    16 * (P.n : ℝ) ^ 2 ≤ 16 * (P.n : ℝ) ^ 2 * (scaleC eta : ℝ) := by
  nlinarith [sq_nonneg ((P.n : ℝ)), one_le_scaleC eta heta]

lemma card_Pairs_lt_pow (heta : 0 < eta) :
    ((Pairs P.n).card : ℝ) < ((2 ^ koL P eta : ℕ) : ℝ) := by
  rw [pow_koL_cast]
  have h1 := card_Pairs_le P.n
  have h2 := sq_le_scaled P eta heta
  have h3 := pow_koL_gt P eta
  linarith

end Params

/-! ## The rounded mass -/

section Mass

variable (P : BundledNegProbOp) (eta : ℝ)

lemma koW_nonneg : ∀ p ∈ Pairs P.n, 0 ≤ P.op.w p.1 p.2 := fun _p _ => P.op.w_nonneg _ _

lemma koW_sum (hdiag : ∀ a, P.op.A a a = 0) : ∑ p ∈ Pairs P.n, P.op.w p.1 p.2 = 1 := sum_w_pairs P.op hdiag

lemma koM_cast : ((koM P eta : ℕ) : ℝ) = ∑ p ∈ Pairs P.n, (koMult P eta p : ℝ) := by
  rw [koM]; push_cast; rfl

lemma koM_le_pow (hdiag : ∀ a, P.op.A a a = 0) : (koM P eta : ℝ) ≤ (2 : ℝ) ^ koL P eta := by
  have h := (sum_floor_bounds (Pairs P.n) (fun p => P.op.w p.1 p.2) (koW_nonneg P)
    (koW_sum P hdiag) (2 ^ koL P eta)).1
  rw [koM_cast P eta, ← pow_koL_cast P eta]
  exact h

lemma pow_sub_card_le_koM (hdiag : ∀ a, P.op.A a a = 0) :
    (2 : ℝ) ^ koL P eta - ((Pairs P.n).card : ℝ) ≤ (koM P eta : ℝ) := by
  have h := (sum_floor_bounds (Pairs P.n) (fun p => P.op.w p.1 p.2) (koW_nonneg P)
    (koW_sum P hdiag) (2 ^ koL P eta)).2
  rw [koM_cast P eta, ← pow_koL_cast P eta]
  exact h

lemma koM_posR (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) : (0 : ℝ) < (koM P eta : ℝ) := by
  have h1 := pow_sub_card_le_koM P eta hdiag
  have h2 := card_Pairs_le P.n
  have h3 := sq_le_scaled P eta heta
  have h4 := pow_koL_gt P eta
  linarith

lemma koM_pos (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) : 0 < koM P eta := by
  exact_mod_cast koM_posR P eta hdiag heta

lemma koMult_le_pow (hdiag : ∀ a, P.op.A a a = 0) : ∀ p ∈ Pairs P.n, koMult P eta p ≤ 2 ^ koL P eta :=
  fun _p hp => floor_mult_le (Pairs P.n) (fun q => P.op.w q.1 q.2) (koW_nonneg P)
    (koW_sum P hdiag) (2 ^ koL P eta) hp

lemma koPatterns_card_eq (hdiag : ∀ a, P.op.A a a = 0) :
    ∀ p ∈ Pairs P.n, (koPatterns P eta p).card = koMult P eta p := by
  intro p hp
  rw [koPatterns_card]
  exact min_eq_left (koMult_le_pow P eta hdiag p hp)

/-- The blow-up's edge-mass scale `M / 2 ^ L`. -/
def koS : ℝ := (koM P eta : ℝ) / (2 : ℝ) ^ koL P eta

lemma koS_half (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) : (1 : ℝ) / 2 ≤ koS P eta := by
  rw [koS, le_div_iff₀ (pow_koL_pos P eta)]
  have h1 := pow_sub_card_le_koM P eta hdiag
  have h2 := card_Pairs_le P.n
  have h3 := sixteen_sq_le_scaled P eta heta
  have h4 := pow_koL_gt P eta
  linarith

lemma koS_pos (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) : 0 < koS P eta := by
  have := koS_half P eta hdiag heta; linarith

lemma koS_le_one (hdiag : ∀ a, P.op.A a a = 0) : koS P eta ≤ 1 := by
  rw [koS, div_le_one (pow_koL_pos P eta)]
  exact koM_le_pow P eta hdiag

/-- The total rounding error `∑_p |mult_p / M - w_p|` is at most `eta / 8`. -/
lemma koErr_le (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) :
    ∑ p ∈ Pairs P.n, |(koMult P eta p : ℝ) / (koM P eta : ℝ) - P.op.w p.1 p.2| ≤ eta / 8 := by
  have hraw := floor_mult_err (Pairs P.n) (fun p => P.op.w p.1 p.2) (koW_nonneg P)
    (koW_sum P hdiag) (2 ^ koL P eta) (card_Pairs_lt_pow P eta heta) (koM P eta)
    (koM_pos P eta hdiag heta) (koM_cast P eta)
    (by rw [pow_koL_cast]; exact koM_le_pow P eta hdiag)
    (by rw [pow_koL_cast]; exact pow_sub_card_le_koM P eta hdiag)
  refine hraw.trans ?_
  rw [pow_koL_cast, div_le_iff₀ (pow_koL_pos P eta)]
  have h1 := card_Pairs_le P.n
  have h2 := sq_le_scaled P eta heta
  have h3 := pow_koL_gt P eta
  have h4 := one_le_eta_mul_scaleC eta heta
  have h5 : (0 : ℝ) ≤ ((Pairs P.n).card : ℝ) := Nat.cast_nonneg _
  nlinarith [heta.le, h1, h2, h3, h4, h5]

end Mass

/-! ## The per-pair error -/

section Theta

variable (P : BundledNegProbOp) (eta : ℝ)

/-- The blow-up's per-pair error `n² · 2^L / √|F|`, where `F` is the field of `koField`. -/
def koTheta : ℝ :=
  (P.n : ℝ) ^ 2 * (2 : ℝ) ^ koL P eta / Real.sqrt (Fintype.card (koField P eta).Carrier)

lemma sqrt_koField_pos : (0 : ℝ) < Real.sqrt (Fintype.card (koField P eta).Carrier) :=
  Real.sqrt_pos.mpr (card_pos_real _)

/-- The field is large: `64 · n² · 2^L · ⌈1/eta⌉₊ ≤ √|F|`, so the per-pair error is small. -/
lemma sqrt_koField_ge :
    64 * (P.n : ℝ) ^ 2 * (2 : ℝ) ^ koL P eta * (scaleC eta : ℝ)
      ≤ Real.sqrt (Fintype.card (koField P eta).Carrier) := by
  have hnat : (64 * P.n ^ 2 * 2 ^ koL P eta * scaleC eta) ^ 2
      < Fintype.card (koField P eta).Carrier := by
    rw [koField_card]; exact sq_lt_pow_fieldExp P.n (scaleC eta)
  have hreal : ((64 * P.n ^ 2 * 2 ^ koL P eta * scaleC eta : ℕ) : ℝ) ^ 2
      ≤ (Fintype.card (koField P eta).Carrier : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat.le
    push_cast at h ⊢
    linarith
  have hBnn : (0 : ℝ) ≤ ((64 * P.n ^ 2 * 2 ^ koL P eta * scaleC eta : ℕ) : ℝ) := Nat.cast_nonneg _
  have hstep : ((64 * P.n ^ 2 * 2 ^ koL P eta * scaleC eta : ℕ) : ℝ)
      ≤ Real.sqrt (Fintype.card (koField P eta).Carrier) := by
    rw [← Real.sqrt_sq hBnn]
    exact Real.sqrt_le_sqrt hreal
  have hcast : ((64 * P.n ^ 2 * 2 ^ koL P eta * scaleC eta : ℕ) : ℝ)
      = 64 * (P.n : ℝ) ^ 2 * (2 : ℝ) ^ koL P eta * (scaleC eta : ℝ) := by push_cast; ring
  rw [hcast] at hstep
  exact hstep

lemma koTheta_le_eta (heta : 0 < eta) : koTheta P eta ≤ eta / 64 :=
  theta_le_aux (by positivity) (pow_koL_pos P eta).le heta.le (one_le_eta_mul_scaleC eta heta)
    (sqrt_koField_ge P eta) (sqrt_koField_pos P eta)

lemma koTheta_le_quarter (heta : 0 < eta) : koTheta P eta ≤ 1 / 4 :=
  theta_le_quarter_aux (by positivity) (pow_koL_pos P eta).le (one_le_scaleC eta heta)
    (sqrt_koField_ge P eta) (sqrt_koField_pos P eta)

lemma koTheta_le_half_koS (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) :
    koTheta P eta ≤ koS P eta / 2 := by
  have h1 := koTheta_le_quarter P eta heta
  have h2 := koS_half P eta hdiag heta
  linarith

lemma koQuot_le (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) :
    4 * koTheta P eta / koS P eta ≤ eta / 8 :=
  quot_le_aux (koTheta_le_eta P eta heta) (koS_half P eta hdiag heta) heta.le

end Theta

/-! ## The blow-up graph -/

section Graph

variable (P : BundledNegProbOp) (eta : ℝ)

lemma koEdges_nonempty (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) :
    (koEdges P eta).Nonempty :=
  edgeSet_nonempty (koM_pos P eta hdiag heta) rfl (koPatterns_card_eq P eta hdiag)
    (koTheta_le_half_koS P eta hdiag heta)

/-- The quasirandom blow-up, as a `def`.  This is the graph `Blowup.exists_bundledGraph_poly`
builds; see the module docstring for which of its ingredients are explicit and which are
`Exists.choose`. -/
def blowupGraph (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) : DKKMS.BundledGraph :=
  transportGraph (koEdges P eta) (koEdges_nonempty P eta hdiag heta)

lemma blowupGraph_n (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) :
    (blowupGraph P eta hdiag heta).n = Fintype.card (Vtx P.n (koField P eta)) := rfl

/-- The main estimate: the blow-up's cut fraction is `eta/4`-close to the relaxation at the
vector of copy averages. -/
lemma blowupGraph_main (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (t' : Vtx P.n (koField P eta) → Bool) :
    |cutRatio (koEdges P eta) t' - P.op.relaxedCut (blowX t')| ≤ eta / 4 := by
  have h1 := abs_cutRatio_sub_relApprox (κ := koField P eta) (koM_pos P eta hdiag heta) rfl
    (koPatterns_card_eq P eta hdiag) t' (koTheta_le_half_koS P eta hdiag heta)
  have h2 := abs_relApprox_sub_relaxedCut P.op hdiag (koMult P eta) (koM P eta) t'
    (koErr_le P eta hdiag heta)
  have h1' := abs_le.mp (le_trans h1 (koQuot_le P eta hdiag heta))
  have h2' := abs_le.mp h2
  show |cutRatio (edgeSet (koField P eta) (koPatterns P eta)) t' - P.op.relaxedCut (blowX t')|
      ≤ eta / 4
  rw [abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-! ### The size bound -/

lemma card_Vtx_koField :
    Fintype.card (Vtx P.n (koField P eta)) = P.n * 2 ^ koK P eta := by
  rw [Fintype.card_prod, Fintype.card_fin, koField_card]

lemma le_scaled_left : P.n ≤ (P.n + 1) * (scaleC eta + 1) :=
  le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))

lemma le_scaled_right : scaleC eta ≤ (P.n + 1) * (scaleC eta + 1) :=
  le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by omega))

lemma two_le_scaled (heta : 0 < eta) : 2 ≤ (P.n + 1) * (scaleC eta + 1) := by
  have hc := scaleC_pos eta heta
  calc 2 ≤ scaleC eta + 1 := by omega
    _ ≤ (P.n + 1) * (scaleC eta + 1) := Nat.le_mul_of_pos_left _ (by omega)

/-- The size bound of `exists_bundledGraph_poly` for `blowupGraph`: at most
`((n + 1)(⌈1/eta⌉₊ + 1))⁶⁴` vertices. -/
lemma blowupGraph_size (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) :
    (blowupGraph P eta hdiag heta).n ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 64 := by
  have hbound : P.n * 2 ^ koK P eta ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 48 :=
    card_bound_aux (two_le_scaled P eta heta) (le_scaled_left P eta) (le_scaled_right P eta)
      (pow_logScale_le P.n (scaleC eta)) (pow_fieldExp_le P.n (scaleC eta))
  calc (blowupGraph P eta hdiag heta).n = Fintype.card (Vtx P.n (koField P eta)) := rfl
    _ = P.n * 2 ^ koK P eta := card_Vtx_koField P eta
    _ ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 48 := hbound
    _ ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 64 :=
        Nat.pow_le_pow_right (by have := two_le_scaled P eta heta; omega) (by norm_num)

/-! ### The two value transfers -/

/-- Completeness: every cut `s` of `P` gives a cut of the blow-up (constant on each copy) of value
at least `cutFraction s - eta`. -/
lemma blowupGraph_yes (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) (s : Fin P.n → Bool) :
    ∃ t : Fin (blowupGraph P eta hdiag heta).n → Bool,
      P.op.cutFraction s - eta ≤ (blowupGraph P eta hdiag heta).cutFraction t := by
  obtain ⟨t, ht⟩ := transportGraph_surjective (koEdges P eta) (koEdges_nonempty P eta hdiag heta)
    (fun q : Vtx P.n (koField P eta) => s q.1)
  refine ⟨t, ?_⟩
  have h := abs_le.mp
    (blowupGraph_main P eta hdiag heta (fun q : Vtx P.n (koField P eta) => s q.1))
  rw [blowX_const, NegProbOp.relaxedCut_signVec] at h
  rw [show (blowupGraph P eta hdiag heta).cutFraction t
      = cutRatio (koEdges P eta) (fun a => t (Fintype.equivFin _ a)) from
        transportGraph_cutFraction _ _ t, ht]
  linarith [h.1]

/-- Soundness: every cut `t` of the blow-up is matched, up to `eta`, by a cut of `P`, obtained by
rounding the copy averages with `NegProbOp.exists_cutFraction_ge_relaxedCut`.  That cut is only
needed to prove an existential statement, so it does not prevent `blowupGraph` from being a
`def`. -/
lemma blowupGraph_no (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (t : Fin (blowupGraph P eta hdiag heta).n → Bool) :
    ∃ s : Fin P.n → Bool,
      (blowupGraph P eta hdiag heta).cutFraction t ≤ P.op.cutFraction s + eta := by
  obtain ⟨s, hs⟩ := P.op.exists_cutFraction_ge_relaxedCut hdiag
    (x := blowX (fun a : Vtx P.n (koField P eta) => t (Fintype.equivFin _ a)))
    (fun v => abs_blowX_le_one _ v)
  refine ⟨s, ?_⟩
  have h := abs_le.mp
    (blowupGraph_main P eta hdiag heta (fun a : Vtx P.n (koField P eta) => t (Fintype.equivFin _ a)))
  rw [show (blowupGraph P eta hdiag heta).cutFraction t
      = cutRatio (koEdges P eta) (fun a => t (Fintype.equivFin _ a)) from
        transportGraph_cutFraction _ _ t]
  linarith [h.2]

end Graph

end

end UniqueGames.KhotODonnell.Blowup
