import PCP.DFKRS.SubspaceVsPoint.Lemma42
import PCP.DFKRS.Extensions.PowerSubstitution
import PCP.DFKRS.Extensions.Linearization
import PCP.DFKRS.Reader

/-!
# Composition of LDF-readers (Lemma 4.21)

Lemma 4.21 (Composition) of Dinur–Fischer–Kindler–Raz–Safra (DFKRS): given an
`(ρ, ε)`-restricted LDF-reader on a domain `F₁` and an `(ρ, ε)`-restricted LDF-reader on a
different domain `F₂` (whose parameters meet the chain condition
`ε^{3/4} > d · (r/|F|)^{c_g}`), their composition is an `(ρ, O(ε^{1/4}))`-restricted
LDF-reader.

This is the chaining step of the Composition-Recursion (CR) iteration of LDF-readers: a single
Subspace-vs-Point (SP) reader gives `O(ρ^{1/3})` error; composing `K` rounds gives
`O(ρ^{4^{−K}/3})` error, which is the polynomially small error bound of Lemma 3.3.

This file proves the quantitative part of the lemma: the exponent identities behind the
`O(ε^{1/4})` error, the union bound over permissible LDFs for the core-erroneous
local-readers, the averaging bound for the peripheral-erroneous ones, and the resulting
soundness of the composed reader, `TupleReader.composition_isSound_rpow`, given the
decomposition of its erroneous local-readers into peripheral and core ones.
`CompositionOutput` records the domain parameters of a composed reader.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

/-! ### Composition parameter map -/

variable {F : Type*}

/-- The domain parameters of the composition of two LDF-readers, with domains `D_out_inner`
and `D_outer`. -/
structure CompositionOutput (F : Type*) [CommSemiring F] [DecidableEq F]
    (D_out_inner D_outer : Domain F) where
  /-- The composed reader's domain. -/
  D_composed : Domain F
  /-- The composed dimension is the *sum* of the two input dimensions
  (the new variables are the union of those of `D_out_inner` and `D_outer`). -/
  dim_eq : D_composed.dim = D_out_inner.dim + D_outer.dim
  /-- The composed lower degree is at least the maximum of the two. -/
  lower_deg_max : max D_out_inner.lowerDeg D_outer.lowerDeg ≤ D_composed.lowerDeg
  /-- The composed upper degree is at most the product (each polynomial pulls back). -/
  upper_deg_le : D_composed.upperDeg ≤ D_out_inner.upperDeg * D_outer.upperDeg

/-! ### The composition error rate (Lemma 4.21, analytic core)

Lemma 4.21 sets the inner threshold `ρ' = ε^{3/4}` and bounds the composed reader's
`ρ`-erroneous fraction by *peripheral* + *core* contributions. Both reduce to
`ε^{1/4}`:

* peripheral: the inner SP readers are `(ρ', O((ρ')^{1/3}))`-sound, and
  `(ε^{3/4})^{1/3} = ε^{1/4}`;
* core: there are `< 2/ρ'` permissible LDFs (Claim 4.14), each contributing `≤ ε`,
  and `(2/ρ')·ε = 2·ε^{1/4}`.

So the composed error is `(C_p + 2)·ε^{1/4} = O(ε^{1/4})`. -/

/-- Peripheral exponent identity: `(ε^{3/4})^{1/3} = ε^{1/4}`. -/
theorem comp_peripheral_exp {ε : ℝ} (hε : 0 ≤ ε) :
    (ε ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) = ε ^ ((1 : ℝ) / 4) := by
  rw [← Real.rpow_mul hε]
  norm_num

/-- Core exponent identity: `ε / ε^{3/4} = ε^{1/4}` for `ε > 0`. -/
theorem comp_core_exp {ε : ℝ} (hε : 0 < ε) :
    ε / ε ^ ((3 : ℝ) / 4) = ε ^ ((1 : ℝ) / 4) := by
  rw [show (1 : ℝ) / 4 = (1 : ℝ) - (3 : ℝ) / 4 by norm_num, Real.rpow_sub hε, Real.rpow_one]

/-- Core counting identity: `(2/ρ')·ε = 2·ε^{1/4}` with `ρ' = ε^{3/4}`. -/
theorem comp_core_count_exp {ε : ℝ} (hε : 0 < ε) :
    (2 / ε ^ ((3 : ℝ) / 4)) * ε = 2 * ε ^ ((1 : ℝ) / 4) := by
  rw [div_mul_eq_mul_div, mul_div_assoc, comp_core_exp hε]

/-- **Lemma 4.21 error rate.** With inner threshold `ρ' = ε^{3/4}`, the peripheral
contribution `C_p·(ρ')^{1/3}` plus the core contribution `(2/ρ')·ε` equals
`(C_p + 2)·ε^{1/4}`. -/
theorem comp_total_error_eq {ε : ℝ} (hε : 0 < ε) (Cp : ℝ) :
    Cp * (ε ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) + (2 / ε ^ ((3 : ℝ) / 4)) * ε =
    (Cp + 2) * ε ^ ((1 : ℝ) / 4) := by
  rw [comp_peripheral_exp hε.le, comp_core_count_exp hε]; ring

/-! ### Core-erroneous union bound (Lemma 4.21, combinatorial core)

In Lemma 4.21 a composed local-reader `L ∘ M` is *core-erroneous* only if `L` is
`ρ`-erroneous (in `R`) with respect to the assignment `A(G, g)` for some `ρ'`-permissible
LDF `g`. So the core-erroneous local-readers are contained in the union, over the
`< 2/ρ'` permissible LDFs `g`, of the `L`-sets erroneous w.r.t. `A(G, g)`. A union bound
plus the count `< 2/ρ'` (Claim 4.14) and the per-assignment soundness `≤ ε` yields the
bound `(2/ρ')·ε = 2·ε^{1/4}`. -/

/-- Union bound over a finite index of "permissible LDFs": if each contributes
erroneous-probability `≤ α`, the union is bounded by `(#permissible)·α`. -/
theorem comp_core_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (E : ι → Ω → Prop) {α : ℝ} (hα : ∀ i, Probability.eventProb (E i) ≤ α) :
    Probability.eventProb (fun ω => ∃ i, E i ω) ≤ (Fintype.card ι : ℝ) * α :=
  DHK.eventProb_exists_le_card_mul E hα

/-- Numerical core bound: `N·α ≤ 2·ε^{1/4}` from the count `N ≤ 2/ε^{3/4}` (Claim 4.14)
and the per-assignment soundness `α ≤ ε`. -/
theorem comp_core_count_bound {N α ε : ℝ} (hN0 : 0 ≤ N) (hN : N ≤ 2 / ε ^ ((3 : ℝ) / 4))
    (hα : α ≤ ε) (hε : 0 < ε) :
    N * α ≤ 2 * ε ^ ((1 : ℝ) / 4) := by
  calc N * α
      ≤ N * ε := mul_le_mul_of_nonneg_left hα hN0
    _ ≤ (2 / ε ^ ((3 : ℝ) / 4)) * ε := mul_le_mul_of_nonneg_right hN hε.le
    _ = 2 * ε ^ ((1 : ℝ) / 4) := comp_core_count_exp hε

/-- **Core-erroneous bound (Lemma 4.21).** The fraction of core-erroneous local-readers
is `≤ 2·ε^{1/4}`: it is contained in the union over the `≤ 2/ε^{3/4}` permissible LDFs,
each erroneous on `≤ ε` of the local-readers. -/
theorem comp_core_erroneous_le {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (E : ι → Ω → Prop) {α ε : ℝ}
    (hα : ∀ i, Probability.eventProb (E i) ≤ α) (hαε : α ≤ ε)
    (hcount : (Fintype.card ι : ℝ) ≤ 2 / ε ^ ((3 : ℝ) / 4)) (hε : 0 < ε) :
    Probability.eventProb (fun ω => ∃ i, E i ω) ≤ 2 * ε ^ ((1 : ℝ) / 4) :=
  (comp_core_union_bound E hα).trans
    (comp_core_count_bound (by positivity) hcount hαε hε)

/-! ### Peripheral-erroneous bound (Lemma 4.21)

The composed local-readers of `R'` are pairs `L ∘ M`, with randomness ranging over the
product of `L`'s randomness (`Lr`) and `M`'s randomness (`Mr`). A pair is
*peripheral-erroneous* when `M` is `ρ'`-erroneous in the inner SP-reader `R_L`. Since
each `R_L` is `(ρ', O((ρ')^{1/3}))`-sound, the per-`L` peripheral fraction is bounded;
averaging over `L` (the product-expectation) preserves the bound. -/

/-- Product-expectation bound: if for every `l` the conditional probability
`Pr_m[E l m] ≤ B`, then the joint probability `Pr_{(l,m)}[E l m] ≤ B`. -/
theorem comp_peripheral_bound {Lr Mr : Type*} [Fintype Lr] [Fintype Mr]
    [Nonempty Lr] [Nonempty Mr]
    (E : Lr → Mr → Prop) {B : ℝ} (hB : ∀ l, Probability.eventProb (fun m => E l m) ≤ B) :
    Probability.eventProb (fun lm : Lr × Mr => E lm.1 lm.2) ≤ B := by
  classical
  have hM : (0 : ℝ) < (Fintype.card Mr : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_sum_m : ∀ l, (∑ m : Mr, (if E l m then (1 : ℝ) else 0)) ≤ B * (Fintype.card Mr : ℝ) := by
    intro l
    have h := hB l
    unfold Probability.eventProb Probability.avg at h
    rwa [div_le_iff₀ hM] at h
  unfold Probability.eventProb Probability.avg
  rw [div_le_iff₀ (show (0 : ℝ) < (Fintype.card (Lr × Mr) : ℝ) by positivity),
      Fintype.card_prod]
  rw [Fintype.sum_prod_type]
  calc (∑ l : Lr, ∑ m : Mr, (if E l m then (1 : ℝ) else 0))
      ≤ ∑ _l : Lr, B * (Fintype.card Mr : ℝ) := Finset.sum_le_sum (fun l _ => h_sum_m l)
    _ = B * ((Fintype.card Lr * Fintype.card Mr : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring

/-! ### Composition soundness in the reader model (Lemma 4.21)

Assembling the peripheral and core bounds: the composed reader `R'` has randomness
`Lr × Mr` (outer local-reader `L` × inner local-reader `M`). If every `ρ`-erroneous
`L ∘ M` is either peripheral (`M` erroneous in `R_L`) or core (`L` core-erroneous), and
the peripheral fraction is bounded per-`L` by `Bp` while the core fraction is `≤ Bc`,
then `R'` is `(ρ, Bp + Bc)`-sound. With `Bp = C_p·ε^{1/4}` and `Bc = 2·ε^{1/4}` this is
the `(ρ, O(ε^{1/4}))` bound of Lemma 4.21. -/

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in
/-- **Composition soundness (Lemma 4.21).** Given the peripheral/core decomposition of
the erroneous composed local-readers, with per-`L` peripheral fraction `≤ Bp` and core
fraction `≤ Bc`, the composed reader `T'` is `(ρ, Bp + Bc)`-sound. -/
theorem TupleReader.composition_isSound
    {D' : Domain F} {Lr Mr : Type*} [Fintype Lr] [Fintype Mr] [Nonempty Lr] [Nonempty Mr]
    {k : ℕ} (T' : TupleReader D' (Lr × Mr) k) (ρ Bp Bc : ℝ)
    (peripheral : Lr → Mr → Prop) (coreL : Lr → Prop)
    (h_decomp : ∀ (a : D'.Assignment) (l : Lr) (m : Mr),
        T'.isErroneous (l, m) ρ a → peripheral l m ∨ coreL l)
    (h_periph : ∀ l, Probability.eventProb (fun m => peripheral l m) ≤ Bp)
    (h_core : Probability.eventProb (fun lm : Lr × Mr => coreL lm.1) ≤ Bc) :
    T'.isSound ρ (Bp + Bc) := by
  intro a
  calc Probability.eventProb (fun R => T'.isErroneous R ρ a)
      ≤ Probability.eventProb (fun lm : Lr × Mr => peripheral lm.1 lm.2 ∨ coreL lm.1) :=
        Probability.eventProb_mono (fun lm h => h_decomp a lm.1 lm.2 h)
    _ ≤ Probability.eventProb (fun lm : Lr × Mr => peripheral lm.1 lm.2)
          + Probability.eventProb (fun lm : Lr × Mr => coreL lm.1) :=
        DHK.eventProb_or_le _ _
    _ ≤ Bp + Bc := add_le_add (comp_peripheral_bound peripheral h_periph) h_core

omit [Fintype F] in
/-- **Composition soundness, `O(ε^{1/4})` form (Lemma 4.21).** With the inner threshold
`ρ' = ε^{3/4}`, peripheral fraction `≤ C_p·(ρ')^{1/3}` per outer local-reader (each inner
SP-reader is `(ρ', C_p·(ρ')^{1/3})`-sound), and core fraction `≤ (2/ρ')·ε` (the `< 2/ρ'`
permissible LDFs each contribute `≤ ε`), the composed reader is
`(ρ, (C_p + 2)·ε^{1/4})`-sound. -/
theorem TupleReader.composition_isSound_rpow
    {D' : Domain F} {Lr Mr : Type*} [Fintype Lr] [Fintype Mr] [Nonempty Lr] [Nonempty Mr]
    {k : ℕ} (T' : TupleReader D' (Lr × Mr) k) (ρ ε Cp : ℝ) (hε : 0 < ε)
    (peripheral : Lr → Mr → Prop) (coreL : Lr → Prop)
    (h_decomp : ∀ (a : D'.Assignment) (l : Lr) (m : Mr),
        T'.isErroneous (l, m) ρ a → peripheral l m ∨ coreL l)
    (h_periph : ∀ l, Probability.eventProb (fun m => peripheral l m) ≤ Cp * (ε ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (h_core : Probability.eventProb (fun lm : Lr × Mr => coreL lm.1) ≤ (2 / ε ^ ((3 : ℝ) / 4)) * ε) :
    T'.isSound ρ ((Cp + 2) * ε ^ ((1 : ℝ) / 4)) := by
  have h := T'.composition_isSound ρ _ _ peripheral coreL h_decomp h_periph h_core
  rwa [comp_total_error_eq hε Cp] at h

end

end
end PCP.DFKRS
