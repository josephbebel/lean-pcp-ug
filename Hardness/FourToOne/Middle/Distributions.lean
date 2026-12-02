import Hardness.FourToOne.Outer.TripledSet
import Hardness.FourToOne.Outer.Covering
import Probability.FDist.BindAssoc
import Probability.FDist.TotalVariation.DataProcessing
import Probability.FDist.Equiv
import Probability.FDist.Iid
import Probability.FDist.Pi.Update
import Probability.FDist.TotalVariation.Triangle

/-!
# The middle joint distribution `𝒥_mid` (TR26-179, Section 5.1 and Appendix C.2)

This file formalizes Definitions 5.1 and 5.6, Remarks 5.2/5.3 and Propositions 5.4 and 5.5 of
TR26-179, "On the Hardness of 4-to-1 Games with Perfect Completeness".

`𝒥_mid(E, q₁, q₂, β, ℓ)` (Definition 5.1) extends the outer joint distribution
`𝒥_out(E, q₁, q₂, β)` of `Hardness.FourToOne.Outer.outerJoint` by `ℓ - q₂` further
uniform vectors of `𝔽₂^{E'}` and outputs, besides `(E', A_in, A_mid)`, the subspace
`U = span(A_mid) + span(A')`.  Following Remark 5.2 (and Remark 4.6, which is the ambient
convention of `Hardness.FourToOne.Prelim.Ambient`), `U` is recorded as a submodule of the
*ambient* `F2Vec ι`, so the output type is non-dependent.

## Structure of the file

* `spanOf` — the span of a finite tuple of ambient vectors, and the concatenation identity
  `spanOf (Fin.append a b) = spanOf a ⊔ spanOf b`.
* `Hardness.FourToOne.Middle.iid_prod_map_append` — the distributional form of concatenation:
  `(iid μ m) ⊗ (iid μ n)` pushed forward along `Fin.append` is `iid μ (m+n)`.  This is the main
  ingredient of both Remark 5.3 and the comparison of Definitions 4.5 and 5.1 used in Appendix C.2.
* `midJoint` — Definition 5.1.
* `midJoint_eq_map_outerJoint` — the identity "before any conditioning, the distribution of
  `(E', A_in ⊎ A_mid, A')` is identical to `𝒥_out(E, q₁+q₂, ℓ-q₂, β)`", used in Appendix C.2.
* `midJoint_map_dropMid` — Remark 5.3: the law of `(E', A_in, U)` does not depend on `q₂`.
* `prob_subset_cond_midJoint_ge` — Proposition 5.5.
* `tv_midCond_subspace_le` — Proposition 5.4.
* `midJoint_posterior_indep_mid` — given `(A_in, U)`, the law of `E'` does not depend on `A_mid`.
* `revDist` — Definition 5.6, with `prob_subset_revDist_ge`, Proposition 5.5 for it.

## Dependence on Section 4.1.2

Propositions 5.4 and 5.5 are proved in Appendix C.2 *from* Propositions 4.7 and 4.8, which are
proved in `Hardness.FourToOne.Outer.Covering`
(`Hardness.FourToOne.Outer.one_sub_le_prob_triple_subset` and
`Hardness.FourToOne.Outer.tv_condMid_le`).  Both are used here, not reproved;
`outerCond_prob_triple_subset_ge` and `outerCond_tv_advice_le` only restate them in the event
shape used in this file.

## The two steps of Appendix C.2 about uniform tuples

* `prob_finrank_sup_ge` — Equation (C.5), the union bound saying `ℓ'` uniform vectors extend
  `span(A₂)` to full dimension except with probability `2^{ℓ}/2^{|S|}`.  Proved by the greedy
  induction `prob_finrank_sup_aux`: each new vector fails only by landing in the previous span,
  which has at most `2^{dim}` vectors of `𝔽₂^S` (`uniformCoord_prob_mem_le`).
* `map_cond_uniform_eq_uniformOnFinset` — the paper's "it is easy to see", identifying the
  conditional law of `span(A₂) + span(A)` with the uniform law on
  `{U ∈ Gr(𝔽₂^S, ℓ) | span(A₂) ⊆ U}`.  Proved by an orbit count: `exists_ambient_transport`
  produces an ambient linear map carrying `U` bijectively onto `U'` and fixing `span(A₂)` setwise,
  so `spanCompletions A₂ U ℓ'` is constant on that set (`spanCompletions_eq_of_finrank_eq`).
-/

namespace Hardness.FourToOne.Middle

open scoped BigOperators Classical
open Probability Hardness.FourToOne.Outer Probability

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Ambient submodules as a finite sample space

Remark 5.2 of TR26-179 views `U ⊆ 𝔽₂^{E'}` as a subspace of the ambient `𝔽₂^E`.  In the ambient
encoding of `Hardness.FourToOne.Prelim.Ambient` this makes the sample space of `U` the
(finite) type of submodules of `F2Vec ι`. -/

instance instFintypeAmbientSubmodule :
    Fintype (Submodule (ZMod 2) (F2Vec ι)) :=
  Fintype.ofFinite _

/-- The span of a finite tuple of ambient vectors: the paper's `span(A)`. -/
def spanOf {n : ℕ} (A : Fin n → F2Vec ι) : Submodule (ZMod 2) (F2Vec ι) :=
  Submodule.span (ZMod 2) (Set.range A)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem spanOf_zero (A : Fin 0 → F2Vec ι) : spanOf A = ⊥ := by
  have : Set.range A = (∅ : Set (F2Vec ι)) := by
    ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩; exact i.elim0
  simp [spanOf, this]

theorem range_fin_append {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · exact Or.inl ⟨i, by simp⟩
    · exact Or.inr ⟨j, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd n i, by simp⟩
    · exact ⟨Fin.natAdd m j, by simp⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Concatenating two tuples spans the sum of their spans.  This is the linear-algebra half of the
comparison of Definitions 4.5 and 5.1 carried out in Appendix C.2 of TR26-179. -/
theorem spanOf_append {m n : ℕ} (a : Fin m → F2Vec ι) (b : Fin n → F2Vec ι) :
    spanOf (Fin.append a b) = spanOf a ⊔ spanOf b := by
  rw [spanOf, spanOf, spanOf, range_fin_append, Submodule.span_union]

/-! ## Concatenation of independent samples

The probabilistic half of the same comparison: `ℓ` independent uniform vectors of `𝔽₂^{E'}` are
the concatenation of `q₂` of them with `ℓ - q₂` of them. -/

/-- Appending an independent `n`-fold sample to an independent `m`-fold sample gives an
independent `(m+n)`-fold sample.  This is the formal content of the phrase "the distribution of
`(E', A_in ⊎ A_mid, A')` is identical to `𝒥_out(E, q, ℓ', β)`" in the proof of Proposition 5.4
(Appendix C.2 of TR26-179), and of the corresponding step in Remark 5.3. -/
theorem iid_prod_map_append {α : Type*} [Fintype α] [DecidableEq α] (μ : FDist α) (m n : ℕ) :
    ((FDist.iid μ m).prod (FDist.iid μ n)).map (fun z => Fin.append z.1 z.2) =
      FDist.iid μ (m + n) := by
  classical
  have hmap :
      ((FDist.iid μ m).prod (FDist.iid μ n)).map (fun z => Fin.append z.1 z.2) =
        ((FDist.iid μ m).prod (FDist.iid μ n)).map (Fin.appendEquiv (α := α) m n) := rfl
  rw [hmap]
  refine FDist.ext fun w => ?_
  rw [FDist.map_equiv_apply]
  rw [FDist.prod_apply, FDist.iid_apply_pointwise, FDist.iid_apply_pointwise,
    FDist.iid_apply_pointwise]
  rw [Fin.prod_univ_add]
  simp [Fin.appendEquiv]

/-! ## Elementary `FDist` identities

Several `bind`/`prod`/conditioning identities used repeatedly below; for instance, an independent
pair sampled and then fed to a kernel is the same as two nested samples. -/

section Plumbing

variable {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ]

/-- Two maps that agree on the support have the same pushforward. -/
theorem map_congr_ae (μ : FDist α) (f g : α → β) (h : ∀ a, μ.p a ≠ 0 → f a = g a) :
    μ.map f = μ.map g := by
  classical
  refine FDist.ext fun b => ?_
  rw [FDist.map_apply, FDist.map_apply]
  unfold FDist.probNNReal
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : μ.p a = 0
  · by_cases h1 : f a = b <;> by_cases h2 : g a = b <;> simp [h1, h2, ha]
  · simp only [h a ha]

/-- Conditioning transported along an equality of distributions. -/
theorem cond_congr_dist {μ ν : FDist α} (h : μ = ν) (Ev : α → Prop) [DecidablePred Ev]
    (hμ : μ.probNNReal Ev ≠ 0) (hν : ν.probNNReal Ev ≠ 0) :
    μ.cond Ev hμ = ν.cond Ev hν := by
  subst h; rfl

/-- Conditioning commutes with a pushforward: conditioning the image on `Ev` is the image of the
conditioning on the preimage of `Ev`. -/
theorem cond_map (μ : FDist α) (Ψ : α → β) (Ev : β → Prop) [DecidablePred Ev]
    (hpos : (μ.map Ψ).probNNReal Ev ≠ 0) (hpos' : μ.probNNReal (fun a => Ev (Ψ a)) ≠ 0) :
    (μ.map Ψ).cond Ev hpos = (μ.cond (fun a => Ev (Ψ a)) hpos').map Ψ := by
  classical
  have hP : (μ.map Ψ).probNNReal Ev = μ.probNNReal (fun a => Ev (Ψ a)) :=
    FDist.probNNReal_map_preimage μ Ψ Ev
  refine FDist.ext fun b => ?_
  rw [FDist.map_apply]
  by_cases hb : Ev b
  · rw [FDist.cond_apply_of_mem _ _ _ hb, FDist.map_apply, hP]
    unfold FDist.probNNReal
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : Ψ a = b
    · rw [if_pos ha, if_pos ha, FDist.cond_apply_of_mem _ _ _ (by rw [ha]; exact hb)]
      rfl
    · simp [ha]
  · rw [FDist.cond_apply_of_not_mem _ _ _ hb]
    unfold FDist.probNNReal
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    by_cases ha : Ψ a = b
    · rw [if_pos ha, FDist.cond_apply_of_not_mem _ _ _ (by rw [ha]; exact hb)]
    · simp [ha]

/-- Conditioning on an event of large probability moves a distribution by at most the probability
of the complement. -/
theorem tv_self_cond_le (μ : FDist α) (H : α → Prop) [DecidablePred H]
    (hH : μ.probNNReal H ≠ 0) :
    FDist.tv μ (μ.cond H hH) ≤ μ.prob (fun a => ¬ H a) := by
  classical
  have htrue : μ.probNNReal (fun _ => True) ≠ 0 := by simp
  have hiff : ∀ a, (True ∧ H a) ↔ H a := fun a => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  have h2 : μ.probNNReal (fun a => True ∧ H a) ≠ 0 := by
    rwa [μ.probNNReal_congr hiff]
  have key := FDist.tv_cond_subcondition_le μ (fun _ => True) H htrue h2
  rw [FDist.cond_true, FDist.cond_congr μ hiff h2 hH] at key
  exact key

/-- The uniform distribution on a nonempty finite subset. -/
def uniformOnFinset {X : Type*} [Fintype X] [DecidableEq X] (s : Finset X) (hs : s.Nonempty) :
    FDist X where
  p x := if x ∈ s then (s.card : NNReal)⁻¹ else 0
  mass_one := by
    have hcard : (s.card : NNReal) ≠ 0 := by
      have : 0 < s.card := Finset.card_pos.2 hs
      exact_mod_cast Nat.pos_iff_ne_zero.1 this
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard

omit [DecidableEq β] in
/-- Pushing an independent pair forward is sampling the two coordinates in sequence. -/
theorem prod_map_eq_bind (μ : FDist α) (ν : FDist β) (f : α × β → γ) :
    (μ.prod ν).map f = μ.bind fun a => ν.map fun b => f (a, b) := by
  rw [FDist.prod, FDist.map_bind]
  exact congrArg _ (funext fun a => FDist.map_map _ _ _)

omit [DecidableEq β] in
/-- Feeding an independent pair to a kernel is sampling the two coordinates in sequence. -/
theorem prod_bind_eq_bind_bind (μ : FDist α) (ν : FDist β) (κ : α × β → FDist γ) :
    (μ.prod ν).bind κ = μ.bind fun a => ν.bind fun b => κ (a, b) := by
  rw [FDist.prod, FDist.bind_bind]
  exact congrArg _ (funext fun a => FDist.bind_map_eq_bind_comp _ _ _)

omit [DecidableEq β] in
/-- Mapping the left coordinate of an independent pair. -/
theorem map_prod_left (μ : FDist α) (ν : FDist β) {δ : Type*} [Fintype δ] (f : α → δ) :
    (μ.map f).prod ν = (μ.prod ν).map fun z => (f z.1, z.2) := by
  rw [FDist.prod, FDist.bind_map_eq_bind_comp, prod_map_eq_bind]

/-- The union bound, in the form used for two triples: `P[A ∩ B] ≥ P[A] + P[B] - 1`. -/
theorem prob_and_ge (μ : FDist α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    μ.prob P + μ.prob Q - 1 ≤ μ.prob (fun a => P a ∧ Q a) := by
  classical
  have hcoe : ∀ R : α → Prop, ∀ _ : DecidablePred R,
      μ.prob R = ∑ a, (if R a then ((μ.p a : NNReal) : ℝ) else 0) := by
    intro R _
    unfold FDist.prob FDist.probNNReal
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : R a <;> simp [h]
  have hmass : ∑ a, ((μ.p a : NNReal) : ℝ) = 1 := by
    rw [← NNReal.coe_sum]
    exact_mod_cast congrArg NNReal.toReal μ.mass_one
  rw [hcoe P inferInstance, hcoe Q inferInstance, hcoe (fun a => P a ∧ Q a) inferInstance,
    ← hmass, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]

/-- An impossible event has probability zero. -/
theorem prob_eq_zero_of_forall_not (μ : FDist α) (P : α → Prop) [DecidablePred P]
    (h : ∀ a, ¬ P a) : μ.prob P = 0 := by
  unfold FDist.prob FDist.probNNReal
  rw [Finset.sum_eq_zero fun a _ => by simp [h a]]
  simp

/-- Splitting an event along the fibers of an auxiliary observable. -/
theorem probNNReal_eq_sum_fibers (μ : FDist α) (P : α → Prop) [DecidablePred P]
    (k : α → β) :
    μ.probNNReal P = ∑ g : β, μ.probNNReal (fun a => P a ∧ k a = g) := by
  classical
  unfold FDist.probNNReal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hP : P a
  · simp only [hP, true_and]
    rw [Finset.sum_ite_eq (Finset.univ : Finset β) (k a) (fun _ => μ.p a)]
    simp
  · simp [hP]

/-- Splitting an event along the fibers of an auxiliary observable, real-valued form. -/
theorem prob_eq_sum_fibers (μ : FDist α) (P : α → Prop) [DecidablePred P] (k : α → β) :
    μ.prob P = ∑ g : β, μ.prob (fun a => P a ∧ k a = g) := by
  rw [FDist.prob, probNNReal_eq_sum_fibers μ P k, NNReal.coe_sum]
  rfl

/-- A conditional lower bound, cleared of its denominator.  Useful because the product form needs
no positivity hypothesis. -/
theorem prob_inter_ge_of_cond_ge (μ : FDist α) (Ev F : α → Prop)
    [DecidablePred Ev] [DecidablePred F] {c : ℝ}
    (h : ∀ hpos : μ.probNNReal Ev ≠ 0, c ≤ (μ.cond Ev hpos).prob F) :
    c * μ.prob Ev ≤ μ.prob (fun a => Ev a ∧ F a) := by
  classical
  by_cases hz : μ.probNNReal Ev = 0
  · have : μ.prob Ev = 0 := by simp [FDist.prob, hz]
    rw [this, mul_zero]
    exact μ.prob_nonneg _
  · have hpos : 0 < μ.prob Ev := by
      have : μ.probNNReal Ev ≠ 0 := hz
      have := (NNReal.coe_pos (r := μ.probNNReal Ev)).2 (pos_iff_ne_zero.2 this)
      simpa [FDist.prob] using this
    have hle := h hz
    rw [FDist.cond_prob_eq] at hle
    rwa [le_div_iff₀ hpos] at hle

/-- The converse of `prob_inter_ge_of_cond_ge`. -/
theorem cond_prob_ge_of_prob_inter_ge (μ : FDist α) (Ev F : α → Prop)
    [DecidablePred Ev] [DecidablePred F] {c : ℝ}
    (hpos : μ.probNNReal Ev ≠ 0)
    (h : c * μ.prob Ev ≤ μ.prob (fun a => Ev a ∧ F a)) :
    c ≤ (μ.cond Ev hpos).prob F := by
  have hpos' : 0 < μ.prob Ev := by
    have := (NNReal.coe_pos (r := μ.probNNReal Ev)).2 (pos_iff_ne_zero.2 hpos)
    simpa [FDist.prob] using this
  rw [FDist.cond_prob_eq, le_div_iff₀ hpos']
  exact h

/-- Averaging a fiberwise conditional lower bound.  If, for every value `g` of an auxiliary
observable `k`, the event `F` has conditional probability at least `c` given `Ev ∧ k = g`, then it
has conditional probability at least `c` given `Ev`. -/
theorem prob_inter_ge_of_fiberwise (μ : FDist α) (Ev F : α → Prop)
    [DecidablePred Ev] [DecidablePred F] (k : α → β) {c : ℝ}
    (h : ∀ g : β, c * μ.prob (fun a => Ev a ∧ k a = g)
      ≤ μ.prob (fun a => (Ev a ∧ k a = g) ∧ F a)) :
    c * μ.prob Ev ≤ μ.prob (fun a => Ev a ∧ F a) := by
  classical
  rw [prob_eq_sum_fibers μ Ev k, prob_eq_sum_fibers μ (fun a => Ev a ∧ F a) k, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => le_trans (h g) ?_
  refine le_of_eq ?_
  unfold FDist.prob
  exact congrArg _ (μ.probNNReal_congr fun a => by tauto)

omit [DecidableEq β] in
/-- Disintegration of an independent product: the mass of a joint event is the `μ`-average of its
conditional masses under `ν`. -/
theorem probNNReal_prod_eq_sum (μ : FDist α) (ν : FDist β) (F : α × β → Prop)
    [DecidablePred F] :
    (μ.prod ν).probNNReal F = ∑ a : α, μ.p a * ν.probNNReal (fun b => F (a, b)) := by
  classical
  unfold FDist.probNNReal
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : F (a, b) <;> simp [h, FDist.prod_apply]

omit [DecidableEq β] in
/-- A uniform fiberwise bound transfers to the product: if every `ν`-section of `F` has probability
at most `c`, then so does `F` under `μ ⊗ ν`. -/
theorem prob_prod_le_of_forall (μ : FDist α) (ν : FDist β) (F : α × β → Prop)
    [DecidablePred F] {c : ℝ} (h : ∀ a, ν.prob (fun b => F (a, b)) ≤ c) :
    (μ.prod ν).prob F ≤ c := by
  classical
  have hsum : (μ.prod ν).prob F = ∑ a : α, ((μ.p a : NNReal) : ℝ) * ν.prob (fun b => F (a, b)) := by
    unfold FDist.prob
    rw [probNNReal_prod_eq_sum, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun a _ => NNReal.coe_mul _ _
  have hmass : ∑ a : α, ((μ.p a : NNReal) : ℝ) = 1 := by
    rw [← NNReal.coe_sum]
    exact_mod_cast congrArg NNReal.toReal μ.mass_one
  rw [hsum]
  calc ∑ a : α, ((μ.p a : NNReal) : ℝ) * ν.prob (fun b => F (a, b))
      ≤ ∑ a : α, ((μ.p a : NNReal) : ℝ) * c :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (h a) (μ.p a).coe_nonneg
    _ = c := by rw [← Finset.sum_mul, hmass, one_mul]

/-- Splitting an event by an auxiliary event. -/
theorem prob_and_add_prob_and_not (μ : FDist α) (G H : α → Prop)
    [DecidablePred G] [DecidablePred H] :
    μ.prob (fun a => G a ∧ H a) + μ.prob (fun a => G a ∧ ¬ H a) = μ.prob G := by
  classical
  unfold FDist.prob FDist.probNNReal
  rw [← NNReal.coe_add, ← Finset.sum_add_distrib]
  refine congrArg NNReal.toReal (Finset.sum_congr rfl fun a _ => ?_)
  by_cases hG : G a <;> by_cases hH : H a <;> simp [hG, hH]

end Plumbing

/-! ## Definition 5.1: the middle joint distribution `𝒥_mid` -/

/-- Definition 5.1 of TR26-179: the middle joint distribution `𝒥_mid(E, q₁, q₂, β, ℓ)`.

One samples `(E', A_in, A_mid) ∼ 𝒥_out(E, q₁, q₂, β)`, then `ℓ - q₂` further independent uniform
vectors `A'` of `𝔽₂^{E'}`, and outputs `(E', A_in, A_mid, U)` with
`U = span(A_mid) + span(A')`.

By Remark 5.2 the subspace `U`, a priori a subspace of `𝔽₂^{E'}`, is recorded as a submodule of
the ambient `F2Vec ι`; the paper's standing assumption is `ℓ ≥ q₂`, and truncated subtraction
makes the definition total without it. -/
def midJoint (E : Tripled ι) (q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1) (ℓ : ℕ) :
    FDist (Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι) ×
      Submodule (ZMod 2) (F2Vec ι)) :=
  (outerJoint E q₁ q₂ β hβ).bind fun T =>
    (FDist.iid (uniformCoord T.1) (ℓ - q₂)).map fun A' =>
      (T.1, T.2.1, T.2.2, spanOf T.2.2 ⊔ spanOf A')

/-! ## Comparing Definitions 4.5 and 5.1

The proof of Proposition 5.4 in Appendix C.2 of TR26-179 opens with the observation that "before
any conditioning, the distribution of `(E', A_in ⊎ A_mid, A')` is identical to
`𝒥_out(E, q, ℓ', β)`" for `q = q₁ + q₂` and `ℓ' = ℓ - q₂`.  The same observation, at `q₂ = 0`, is
what the proof of Proposition 5.5 calls "comparing Definitions 4.5 and 5.1".  We record it once
here. -/

/-- **Appendix C.2 of TR26-179, the comparison of Definitions 4.5 and 5.1.**  Writing `ℓ = q₂ + ℓ'`,
the middle joint distribution `𝒥_mid(E, q₁, q₂, β, ℓ)` is the pushforward of the outer joint
distribution `𝒥_out(E, q₁+q₂, ℓ', β)` along the map that splits the `q₁+q₂` advice vectors into
`A_in ⊎ A_mid` and replaces the `ℓ'` extra vectors `A'` by `U = span(A_mid) + span(A')`. -/
theorem midJoint_eq_map_outerJoint (E : Tripled ι) (q₁ q₂ ℓ' : ℕ) (β : NNReal) (hβ : β ≤ 1) :
    midJoint E q₁ q₂ β hβ (q₂ + ℓ') =
      (outerJoint E (q₁ + q₂) ℓ' β hβ).map fun w =>
        (w.1, (fun i => w.2.1 (Fin.castAdd q₂ i)), (fun j => w.2.1 (Fin.natAdd q₁ j)),
          spanOf (fun j => w.2.1 (Fin.natAdd q₁ j)) ⊔ spanOf w.2.2) := by
  classical
  rw [midJoint, outerJoint, outerJoint, FDist.bind_bind, FDist.map_bind]
  refine congrArg _ (funext fun S => ?_)
  rw [FDist.bind_map_eq_bind_comp, prod_bind_eq_bind_bind, FDist.map_map,
    ← iid_prod_map_append (uniformCoord S) q₁ q₂, map_prod_left, FDist.map_map,
    prod_map_eq_bind, prod_bind_eq_bind_bind]
  refine congrArg _ (funext fun a₁ => ?_)
  refine congrArg _ (funext fun a₂ => ?_)
  rw [show q₂ + ℓ' - q₂ = ℓ' from by omega]
  simp

/-- **Appendix C.2 of TR26-179, the comparison of Definitions 4.5 and 5.1 at `q₂ = 0`.**  This is
the identity used in the proof of Proposition 5.5: with no middle advice, `𝒥_mid(E, q₁, 0, β, ℓ)`
is `𝒥_out(E, q₁, ℓ, β)` with the `ℓ` advice vectors `A'` replaced by their span `U`. -/
theorem midJoint_zero_eq_map_outerJoint (E : Tripled ι) (q₁ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1) :
    midJoint E q₁ 0 β hβ ℓ =
      (outerJoint E q₁ ℓ β hβ).map fun w =>
        (w.1, w.2.1, (fun j : Fin 0 => j.elim0), spanOf w.2.2) := by
  classical
  rw [midJoint, outerJoint, outerJoint, FDist.bind_bind, FDist.map_bind]
  refine congrArg _ (funext fun S => ?_)
  rw [FDist.bind_map_eq_bind_comp, prod_bind_eq_bind_bind, FDist.map_map, prod_map_eq_bind]
  refine congrArg _ (funext fun a₁ => ?_)
  have hzero : FDist.iid (uniformCoord S) 0 = FDist.pure (fun j : Fin 0 => j.elim0) := rfl
  rw [hzero, FDist.pure_bind, Nat.sub_zero]
  congr 1
  funext A'
  simp

/-! ## Section 4.1.2 inputs

Propositions 5.4 and 5.5 are proved in Appendix C.2 of TR26-179 *from* Propositions 4.7 and 4.8 of
Section 4.1.2, which are proved in `Hardness.FourToOne.Outer.Covering`
(`Hardness.FourToOne.Outer.one_sub_le_prob_triple_subset` and
`Hardness.FourToOne.Outer.tv_condMid_le`).  The two lemmas below only restate those results in
the event shape used here; nothing about the covering property is reproved. -/

/-- **Proposition 4.7 of TR26-179** (the per-triple bound), in the event shape used below.  This
is `Hardness.FourToOne.Outer.one_sub_le_prob_triple_subset` with the marginal
pushed back through `Prod.fst`. -/
theorem outerCond_prob_triple_subset_ge (E : Tripled ι) (q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (hβ1 : β < 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι)
    (hpos : (outerJoint E q₁ q₂ β hβ).probNNReal (fun w => w.2.1 = A₁ ∧ w.2.2 = A₂) ≠ 0)
    (i : Fin E.numTriples) :
    1 - 4 ^ (q₁ + q₂) * (β : ℝ)
      ≤ ((outerJoint E q₁ q₂ β hβ).cond (fun w => w.2.1 = A₁ ∧ w.2.2 = A₂) hpos).prob
          (fun w => E.triple i ⊆ w.1) := by
  classical
  have hpos' : (outerJoint E q₁ q₂ β hβ1.le).probNNReal (AdviceEvent A₁ A₂) ≠ 0 := hpos
  have h := one_sub_le_prob_triple_subset E hβ1 A₁ A₂ hpos' i
  rw [FDist.prob_map_preimage] at h
  exact h

/-! ## Proposition 5.5: small sets survive the thinning even after conditioning on `U` -/

/-- A set of at most two vertices of a tripled set meets at most two triples. -/
theorem exists_pair_triples_covering {E : Tripled ι} {S : Finset ι} (hS : S ⊆ E.carrier)
    (hcard : S.card ≤ 2) (hne : S.Nonempty) :
    ∃ i i' : Fin E.numTriples, ∀ v ∈ S, v ∈ E.triple i ∨ v ∈ E.triple i' := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨p, -, hp⟩ := Finset.mem_image.1 (hS ha)
  have hatriple : a ∈ E.triple p.1 := by
    rw [← hp]; exact Tripled.mem_triple p.1 p.2
  by_cases hsub : ∀ v ∈ S, v = a
  · exact ⟨p.1, p.1, fun v hv => Or.inl (by rw [hsub v hv]; exact hatriple)⟩
  · obtain ⟨b, hb, hba⟩ : ∃ b ∈ S, b ≠ a := by
      by_contra hcon
      exact hsub fun v hv => by
        by_contra hva
        exact hcon ⟨v, hv, hva⟩
    obtain ⟨p', -, hp'⟩ := Finset.mem_image.1 (hS hb)
    have hbtriple : b ∈ E.triple p'.1 := by
      rw [← hp']; exact Tripled.mem_triple p'.1 p'.2
    have hpair : ({a, b} : Finset ι) = S := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact ha
        · rwa [Finset.mem_singleton.1 hv]
      · rw [Finset.card_insert_of_notMem (by simpa using fun h => hba h.symm),
          Finset.card_singleton]
        exact hcard
    refine ⟨p.1, p'.1, fun v hv => ?_⟩
    rw [← hpair] at hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Or.inl hatriple
    · rw [Finset.mem_singleton.1 hv]; exact Or.inr hbtriple

/-- Two events of probability at least `1 - c` and at most `1` have product at least `1 - 2c`. -/
theorem one_sub_two_mul_le_mul {p p' c : ℝ} (hp : 1 - c ≤ p) (hp' : 1 - c ≤ p')
    (hp1 : p ≤ 1) (hp'1 : p' ≤ 1) : 1 - 2 * c ≤ p * p' := by
  nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hp'1)]

/-- Two triples of `E` are simultaneously contained in `E'` with conditional probability at least
`1 - 2 · 4^{q₁+q₂} β`.  A union bound over the two triples on top of Proposition 4.7 of TR26-179
(the independence statement of Proposition 4.7 would give the sharper `(1 - 4^{q₁+q₂} β)²`, but
the union bound already suffices for Proposition 5.5). -/
theorem outerCond_prob_two_triples_ge (E : Tripled ι) (q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (hβ1 : β < 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι)
    (hpos : (outerJoint E q₁ q₂ β hβ).probNNReal (fun w => w.2.1 = A₁ ∧ w.2.2 = A₂) ≠ 0)
    (i i' : Fin E.numTriples) :
    1 - 2 * (4 ^ (q₁ + q₂) * (β : ℝ))
      ≤ ((outerJoint E q₁ q₂ β hβ).cond (fun w => w.2.1 = A₁ ∧ w.2.2 = A₂) hpos).prob
          (fun w => E.triple i ⊆ w.1 ∧ E.triple i' ⊆ w.1) := by
  classical
  have h1 := outerCond_prob_triple_subset_ge E q₁ q₂ β hβ hβ1 A₁ A₂ hpos i
  have h2 := outerCond_prob_triple_subset_ge E q₁ q₂ β hβ hβ1 A₁ A₂ hpos i'
  have h3 := prob_and_ge
    ((outerJoint E q₁ q₂ β hβ).cond (fun w => w.2.1 = A₁ ∧ w.2.2 = A₂) hpos)
    (fun w => E.triple i ⊆ w.1) (fun w => E.triple i' ⊆ w.1)
  linarith

/-- **Proposition 4.7 of TR26-179, small-set corollary.**  Conditioned on the advice, every subset
`S ⊆ E` with `|S| ≤ 2` is contained in `E'` with probability at least `1 - 4^{q₁+q₂+1} β`. -/
theorem outerCond_prob_subset_ge (E : Tripled ι) (q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (hβ1 : β < 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι)
    (hpos : (outerJoint E q₁ q₂ β hβ).probNNReal (fun w => w.2.1 = A₁ ∧ w.2.2 = A₂) ≠ 0)
    (S : Finset ι) (hS : S ⊆ E.carrier) (hcard : S.card ≤ 2) :
    1 - 4 ^ (q₁ + q₂ + 1) * (β : ℝ)
      ≤ ((outerJoint E q₁ q₂ β hβ).cond (fun w => w.2.1 = A₁ ∧ w.2.2 = A₂) hpos).prob
          (fun w => S ⊆ w.1) := by
  classical
  set μ := (outerJoint E q₁ q₂ β hβ).cond (fun w => w.2.1 = A₁ ∧ w.2.2 = A₂) hpos with hμ
  have hc : (0 : ℝ) ≤ 4 ^ (q₁ + q₂) * (β : ℝ) := by positivity
  have hpow : (4 : ℝ) ^ (q₁ + q₂ + 1) * (β : ℝ) = 4 * (4 ^ (q₁ + q₂) * (β : ℝ)) := by
    rw [pow_succ]; ring
  rcases Finset.eq_empty_or_nonempty S with rfl | hne
  · have hone : μ.prob (fun w => (∅ : Finset ι) ⊆ w.1) = 1 := by
      rw [μ.prob_congr (F := fun _ => True) fun _ => by simp, FDist.prob_true]
    rw [hone, hpow]
    linarith
  · obtain ⟨i, i', hcov⟩ := exists_pair_triples_covering hS hcard hne
    have hmono : μ.prob (fun w => E.triple i ⊆ w.1 ∧ E.triple i' ⊆ w.1)
        ≤ μ.prob (fun w => S ⊆ w.1) := by
      refine μ.prob_mono fun w hw v hv => ?_
      rcases hcov v hv with h | h
      · exact hw.1 h
      · exact hw.2 h
    have := outerCond_prob_two_triples_ge E q₁ q₂ β hβ hβ1 A₁ A₂ hpos i i'
    rw [← hμ] at this
    rw [hpow]
    linarith

/-- The product (denominator-free) form of `outerCond_prob_subset_ge`. -/
theorem outer_prob_advice_subset_ge (E : Tripled ι) (q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (hβ1 : β < 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι)
    (S : Finset ι) (hS : S ⊆ E.carrier) (hcard : S.card ≤ 2) :
    (1 - 4 ^ (q₁ + q₂ + 1) * (β : ℝ)) *
        (outerJoint E q₁ q₂ β hβ).prob (fun w => w.2.1 = A₁ ∧ w.2.2 = A₂)
      ≤ (outerJoint E q₁ q₂ β hβ).prob
          (fun w => (w.2.1 = A₁ ∧ w.2.2 = A₂) ∧ S ⊆ w.1) :=
  prob_inter_ge_of_cond_ge _ _ _ fun hpos =>
    outerCond_prob_subset_ge E q₁ q₂ β hβ hβ1 A₁ A₂ hpos S hS hcard

/-- The outer-level form of Proposition 5.5 of TR26-179: the paper's reduction of the event
`{U = U₀}` to the disjoint union `⋃_{B ∈ ℬ} {A' = B}` over the bases `B` of `U₀`, carried out as a
fiberwise average over the value of `A'`. -/
theorem outer_prob_span_advice_subset_ge (E : Tripled ι) (q₁ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (hβ1 : β < 1)
    (A : Fin q₁ → F2Vec ι) (U₀ : Submodule (ZMod 2) (F2Vec ι))
    (S : Finset ι) (hS : S ⊆ E.carrier) (hcard : S.card ≤ 2) :
    (1 - 4 ^ (q₁ + ℓ + 1) * (β : ℝ)) *
        (outerJoint E q₁ ℓ β hβ).prob (fun w => w.2.1 = A ∧ spanOf w.2.2 = U₀)
      ≤ (outerJoint E q₁ ℓ β hβ).prob
          (fun w => (w.2.1 = A ∧ spanOf w.2.2 = U₀) ∧ S ⊆ w.1) := by
  classical
  refine prob_inter_ge_of_fiberwise _ _ _ (fun w => w.2.2) fun B => ?_
  by_cases hB : spanOf B = U₀
  · have hleft : (outerJoint E q₁ ℓ β hβ).prob
        (fun w => (w.2.1 = A ∧ spanOf w.2.2 = U₀) ∧ w.2.2 = B)
        = (outerJoint E q₁ ℓ β hβ).prob (fun w => w.2.1 = A ∧ w.2.2 = B) :=
      FDist.prob_congr _ fun w => by
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hB⟩, h2⟩
    have hright : (outerJoint E q₁ ℓ β hβ).prob
        (fun w => ((w.2.1 = A ∧ spanOf w.2.2 = U₀) ∧ w.2.2 = B) ∧ S ⊆ w.1)
        = (outerJoint E q₁ ℓ β hβ).prob (fun w => (w.2.1 = A ∧ w.2.2 = B) ∧ S ⊆ w.1) :=
      FDist.prob_congr _ fun w => by
        constructor
        · rintro ⟨⟨⟨h1, -⟩, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by rw [h2]; exact hB⟩, h2⟩, h3⟩
    rw [hleft, hright]
    exact outer_prob_advice_subset_ge E q₁ ℓ β hβ hβ1 A B S hS hcard
  · have hempty : (outerJoint E q₁ ℓ β hβ).prob
        (fun w => (w.2.1 = A ∧ spanOf w.2.2 = U₀) ∧ w.2.2 = B) = 0 :=
      prob_eq_zero_of_forall_not _ _ fun w hw => hB (by rw [← hw.2]; exact hw.1.2)
    rw [hempty, mul_zero]
    exact FDist.prob_nonneg _ _

/-- **Proposition 5.5 of TR26-179.**  Let `E` be a tripled set, `A ∈ (𝔽₂^E)^{q₁}` and
`U₀ ∈ Gr(𝔽₂^E, ℓ)`.  Sample `(E', A_in, empty, U) ∼ 𝒥_mid(E, q₁, 0, β, ℓ)` conditioned on
`{A_in = A} ∩ {U = U₀}`.  Then for any `S ⊆ E` with `|S| ≤ 2`, the probability that `S ⊆ E'` is at
least `1 - 4^{q₁+ℓ+1} β`.

Following the paper: conditioning further on a fixed basis `B` of `U₀` turns the law of `E'` into
the law of `E'` under `𝒥_out(E, q₁, ℓ, β)` conditioned on `{A_in = A} ∩ {A_mid = B}`, and then
Proposition 4.7 applies.  Here that mixture-over-bases step is
`outer_prob_span_advice_subset_ge`. -/
theorem prob_subset_cond_midJoint_ge (E : Tripled ι) (q₁ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (hβ1 : β < 1)
    (A : Fin q₁ → F2Vec ι) (U₀ : Submodule (ZMod 2) (F2Vec ι))
    (hpos : (midJoint E q₁ 0 β hβ ℓ).probNNReal (fun z => z.2.1 = A ∧ z.2.2.2 = U₀) ≠ 0)
    (S : Finset ι) (hS : S ⊆ E.carrier) (hcard : S.card ≤ 2) :
    1 - 4 ^ (q₁ + ℓ + 1) * (β : ℝ)
      ≤ ((midJoint E q₁ 0 β hβ ℓ).cond (fun z => z.2.1 = A ∧ z.2.2.2 = U₀) hpos).prob
          (fun z => S ⊆ z.1) := by
  classical
  refine cond_prob_ge_of_prob_inter_ge _ _ _ hpos ?_
  have hnum : (midJoint E q₁ 0 β hβ ℓ).prob
      (fun z => (z.2.1 = A ∧ z.2.2.2 = U₀) ∧ S ⊆ z.1)
      = (outerJoint E q₁ ℓ β hβ).prob
        (fun w => (w.2.1 = A ∧ spanOf w.2.2 = U₀) ∧ S ⊆ w.1) := by
    rw [midJoint_zero_eq_map_outerJoint, FDist.prob_map_preimage]
  have hden : (midJoint E q₁ 0 β hβ ℓ).prob (fun z => z.2.1 = A ∧ z.2.2.2 = U₀)
      = (outerJoint E q₁ ℓ β hβ).prob (fun w => w.2.1 = A ∧ spanOf w.2.2 = U₀) := by
    rw [midJoint_zero_eq_map_outerJoint, FDist.prob_map_preimage]
  rw [hnum, hden]
  exact outer_prob_span_advice_subset_ge E q₁ ℓ β hβ hβ1 A U₀ S hS hcard

/-! ## Remark 5.3: the law of `(E', A_in, U)` does not depend on `q₂` -/

/-- The distribution of `(E', A_in, U)` announced in Remark 5.3 of TR26-179, written without any
reference to `q₂`: sample `E' ∼ Thin_β(E)`, then `q₁` uniform vectors `A_in` and `ℓ` further
uniform vectors of `𝔽₂^{E'}`, and output `(E', A_in, span of the ℓ vectors)`. -/
def midMarginal (E : Tripled ι) (q₁ : ℕ) (β : NNReal) (hβ : β ≤ 1) (ℓ : ℕ) :
    FDist (Finset ι × (Fin q₁ → F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) :=
  (thin β hβ E).bind fun S =>
    ((FDist.iid (uniformCoord S) q₁).prod (FDist.iid (uniformCoord S) ℓ)).map
      fun A => (S, A.1, spanOf A.2)

/-- **Remark 5.3 of TR26-179.**  For a sample `(E', A_in, A_mid, U) ∼ 𝒥_mid(E, q₁, q₂, β, ℓ)` the
marginal law of `(E', A_in, U)` is `midMarginal E q₁ β ℓ`, an expression in which `q₂` does not
occur.

The reason, as in the paper: after fixing `E'` and `A_in`, the advice `A_mid` is uniform over
`(𝔽₂^{E'})^{q₂}` and independent of the `ℓ - q₂` extra vectors `A'`, so `A_mid ⊎ A'` is just `ℓ`
uniform vectors of `𝔽₂^{E'}` and `U = span(A_mid) + span(A') = span(A_mid ⊎ A')`. -/
theorem midJoint_map_dropMid (E : Tripled ι) (q₁ q₂ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (hq : q₂ ≤ ℓ) :
    (midJoint E q₁ q₂ β hβ ℓ).map (fun z => (z.1, z.2.1, z.2.2.2)) =
      midMarginal E q₁ β hβ ℓ := by
  classical
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = q₂ + ℓ' := ⟨ℓ - q₂, by omega⟩
  rw [midJoint, midMarginal, outerJoint, FDist.map_bind, FDist.bind_bind]
  refine congrArg _ (funext fun S => ?_)
  rw [FDist.bind_map_eq_bind_comp, prod_bind_eq_bind_bind, prod_map_eq_bind]
  refine congrArg _ (funext fun a₁ => ?_)
  rw [← iid_prod_map_append (uniformCoord S) q₂ ℓ', FDist.map_map, prod_map_eq_bind]
  refine congrArg _ (funext fun a₂ => ?_)
  rw [FDist.map_map, show q₂ + ℓ' - q₂ = ℓ' from by omega]
  simp only [spanOf_append]

/-- **Remark 5.3 of TR26-179**, in the literal form "the distribution of `(E', A_in, U)` does not
depend on `q₂`": two runs of Definition 5.1 with the same `ℓ` but different advice lengths `q₂`
give the same law of `(E', A_in, U)`. -/
theorem midJoint_map_dropMid_indep_q₂ (E : Tripled ι) (q₁ q₂ q₂' ℓ : ℕ) (β : NNReal)
    (hβ : β ≤ 1) (hq : q₂ ≤ ℓ) (hq' : q₂' ≤ ℓ) :
    (midJoint E q₁ q₂ β hβ ℓ).map (fun z => (z.1, z.2.1, z.2.2.2)) =
      (midJoint E q₁ q₂' β hβ ℓ).map (fun z => (z.1, z.2.1, z.2.2.2)) := by
  rw [midJoint_map_dropMid E q₁ q₂ ℓ β hβ hq, midJoint_map_dropMid E q₁ q₂' ℓ β hβ hq']

/-! ## Proposition 5.4: the conditional law of `U`

Appendix C.2 of TR26-179 proves Proposition 5.4 in three steps.  Writing `q = q₁ + q₂` and
`ℓ' = ℓ - q₂`:

1. before any conditioning, `(E', A_in ⊎ A_mid, A')` is distributed as `𝒥_out(E, q, ℓ', β)`
   (this is `midJoint_eq_map_outerJoint` above), so Proposition 4.8 says that after conditioning
   on `{A_in = A₁} ∩ {A_mid = A₂}` the law of `A'` is `4^{q+ℓ'} β √(|E|/3)`-close to uniform over
   `(𝔽₂^E)^{ℓ'}`  — Equation (C.4);
2. for uniform `A ∈ (𝔽₂^E)^{ℓ'}`, `dim(span(A₂) + span(A)) = ℓ` except with probability
   `2^{ℓ-|E|}` — Equation (C.5);
3. conditioned on that event, `span(A₂) + span(A)` is *exactly* uniform over
   `{U ∈ Gr(𝔽₂^E, ℓ) | span(A₂) ⊆ U}`. -/

/-- The target set of Proposition 5.4 of TR26-179: `{U ∈ Gr(𝔽₂^E, ℓ) | W ⊆ U}`, in the ambient
encoding of `Hardness.FourToOne.Prelim.Ambient` (so "`U ∈ Gr(𝔽₂^E, ℓ)`" reads
`U ≤ coordSubspace E ∧ finrank U = ℓ`). -/
def grContaining (S : Finset ι) (ell : ℕ) (W : Submodule (ZMod 2) (F2Vec ι)) :
    Finset (Submodule (ZMod 2) (F2Vec ι)) :=
  Finset.univ.filter fun U => U ≤ coordSubspace S ∧ Module.finrank (ZMod 2) U = ell ∧ W ≤ U

/-- **Proposition 4.8 of TR26-179**, in the event shape used below.  This is
`Hardness.FourToOne.Outer.tv_condMid_le`; as there, the hypothesis `hθ : 4^{q₁+q₂} β ≤ 1` is the
`θ ≤ 1` hypothesis of the Hellinger tensorization bound (when it fails the conclusion is trivial
for `|E| ≥ 3`, since `FDist.tv ≤ 1`). -/
theorem outerCond_tv_advice_le (E : Tripled ι) (q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (hβ1 : β < 1) (hθ : (4 : ℝ) ^ (q₁ + q₂) * (β : ℝ) ≤ 1)
    (A₁ : Fin q₁ → F2Vec ι)
    (hpos : (outerJoint E q₁ q₂ β hβ).probNNReal (fun w => w.2.1 = A₁) ≠ 0) :
    FDist.tv
        (((outerJoint E q₁ q₂ β hβ).cond (fun w => w.2.1 = A₁) hpos).map (fun w => w.2.2))
        (FDist.iid (uniformCoord E.carrier) q₂)
      ≤ 4 ^ (q₁ + q₂) * (β : ℝ) * Real.sqrt (E.carrier.card / 3) := by
  classical
  have hpos' : (outerJoint E q₁ q₂ β hβ1.le).probNNReal (InAdviceEvent q₂ A₁) ≠ 0 := hpos
  exact tv_condMid_le E hβ1 A₁ hpos' hθ

/-- The number of `n`-tuples `A'` of ambient vectors with `span(A) + span(A') = U₀`.

Every such tuple has all its entries inside `U₀`, so this count is a function of `A`, `U₀` and `n`
alone — in particular it does not depend on the thinned set `E'`.  It is the factor that cancels
in the Bayes computation of `midJoint_posterior_indep_mid`. -/
def spanCompletions {q : ℕ} (A : Fin q → F2Vec ι) (U₀ : Submodule (ZMod 2) (F2Vec ι))
    (n : ℕ) : ℕ :=
  (Finset.univ.filter fun A' : Fin n → F2Vec ι => spanOf A ⊔ spanOf A' = U₀).card

omit [Fintype ι] [DecidableEq ι] in
theorem mem_of_spanOf_sup_eq {q n : ℕ} {A : Fin q → F2Vec ι} {A' : Fin n → F2Vec ι}
    {U₀ : Submodule (ZMod 2) (F2Vec ι)} (h : spanOf A ⊔ spanOf A' = U₀) (t : Fin n) :
    A' t ∈ U₀ :=
  h ▸ le_sup_right (α := Submodule (ZMod 2) (F2Vec ι))
    (Submodule.subset_span (Set.mem_range_self t))

omit [Fintype ι] [DecidableEq ι] in
theorem mem_of_spanOf_sup_eq_left {q n : ℕ} {A : Fin q → F2Vec ι} {A' : Fin n → F2Vec ι}
    {U₀ : Submodule (ZMod 2) (F2Vec ι)} (h : spanOf A ⊔ spanOf A' = U₀) (t : Fin q) :
    A t ∈ U₀ :=
  h ▸ le_sup_left (α := Submodule (ZMod 2) (F2Vec ι))
    (Submodule.subset_span (Set.mem_range_self t))

/-- The mass, under `ℓ - q₂` further uniform vectors of `𝔽₂^S`, of the event that they complete
`A` to a spanning set of `U₀`: the completions are counted by `spanCompletions` and each has the
same weight, and the whole mass vanishes unless `U₀ ⊆ 𝔽₂^S`. -/
theorem iid_uniformCoord_probNNReal_span {q n : ℕ} (S : Finset ι) (A : Fin q → F2Vec ι)
    (U₀ : Submodule (ZMod 2) (F2Vec ι)) (hA : ∀ t, SupportedIn S (A t)) :
    (FDist.iid (uniformCoord S) n).probNNReal (fun A' => spanOf A ⊔ spanOf A' = U₀)
      = (if U₀ ≤ coordSubspace S then 1 else 0) *
          ((((2 : NNReal) ^ S.card)⁻¹) ^ n * (spanCompletions A U₀ n : NNReal)) := by
  classical
  by_cases hU : U₀ ≤ coordSubspace S
  · rw [if_pos hU, one_mul, FDist.probNNReal, ← Finset.sum_filter]
    have hconst : ∀ A' ∈ Finset.univ.filter
        (fun A' : Fin n → F2Vec ι => spanOf A ⊔ spanOf A' = U₀),
        (FDist.iid (uniformCoord S) n).p A' = (((2 : NNReal) ^ S.card)⁻¹) ^ n := by
      intro A' hA'
      have hsp : spanOf A ⊔ spanOf A' = U₀ := (Finset.mem_filter.1 hA').2
      rw [iid_uniformCoord_apply, if_pos (fun t =>
        supportedIn_iff.2 (hU (mem_of_spanOf_sup_eq hsp t)))]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, spanCompletions, mul_comm]
  · rw [if_neg hU, zero_mul]
    refine Finset.sum_eq_zero fun A' _ => ?_
    by_cases hsp : spanOf A ⊔ spanOf A' = U₀
    · rw [if_pos hsp, iid_uniformCoord_apply, if_neg]
      intro hsupp
      refine hU ?_
      rw [← hsp]
      refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro x ⟨t, rfl⟩
        exact supportedIn_iff.1 (hA t)
      · rintro x ⟨t, rfl⟩
        exact supportedIn_iff.1 (hsupp t)
    · rw [if_neg hsp]

/-! ### Counting inputs for Equation (C.5)

Two elementary facts: a subspace of dimension `d` contains at most `2^d` vectors, and adjoining a
vector outside a subspace raises its dimension by exactly one. -/

/-- A subspace of dimension at most `d` contains at most `2^d` vectors. -/
theorem card_filter_mem_le (V : Submodule (ZMod 2) (F2Vec ι)) (d : ℕ)
    (hd : Module.finrank (ZMod 2) ↥V ≤ d) :
    (Finset.univ.filter fun x : F2Vec ι => x ∈ V).card ≤ 2 ^ d := by
  classical
  have hcard : (Finset.univ.filter fun x : F2Vec ι => x ∈ V).card = Nat.card ↥V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpow : Nat.card ↥V = 2 ^ Module.finrank (ZMod 2) ↥V := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ↥V)
    simpa using h
  rw [hcard, hpow]
  exact Nat.pow_le_pow_right (by norm_num) hd

/-- A uniform vector of `𝔽₂^S` lies in a fixed subspace of dimension at most `d` with probability
at most `2^d / 2^{|S|}`.  This is the per-step estimate of the union bound proving
Equation (C.5) of TR26-179. -/
theorem uniformCoord_prob_mem_le (S : Finset ι) (V : Submodule (ZMod 2) (F2Vec ι)) (d : ℕ)
    (hd : Module.finrank (ZMod 2) ↥V ≤ d) :
    (uniformCoord S).prob (fun x => x ∈ V) ≤ 2 ^ d / 2 ^ S.card := by
  classical
  have hval : (uniformCoord S).probNNReal (fun x => x ∈ V)
      = ((Finset.univ.filter fun x : F2Vec ι => x ∈ V ∧ SupportedIn S x).card : NNReal) *
          ((2 : NNReal) ^ S.card)⁻¹ := by
    unfold FDist.probNNReal
    rw [Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) =>
      show (if x ∈ V then (uniformCoord S).p x else 0)
          = (if (x ∈ V ∧ SupportedIn S x) then ((2 : NNReal) ^ S.card)⁻¹ else 0) from by
        rw [uniformCoord_apply]
        by_cases h1 : x ∈ V <;> by_cases h2 : SupportedIn S x <;> simp [h1, h2])]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : (Finset.univ.filter fun x : F2Vec ι => x ∈ V ∧ SupportedIn S x) ⊆
      (Finset.univ.filter fun x : F2Vec ι => x ∈ V) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  have hle : (Finset.univ.filter fun x : F2Vec ι => x ∈ V ∧ SupportedIn S x).card ≤ 2 ^ d :=
    le_trans (Finset.card_le_card hsub) (card_filter_mem_le V d hd)
  have hleR : ((Finset.univ.filter fun x : F2Vec ι => x ∈ V ∧ SupportedIn S x).card : ℝ)
      ≤ 2 ^ d := by exact_mod_cast hle
  unfold FDist.prob
  rw [hval]
  push_cast
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right hleR ?_
  positivity

omit [DecidableEq ι] in
/-- Adjoining a vector outside a subspace raises its dimension by exactly one. -/
theorem finrank_sup_span_singleton (V : Submodule (ZMod 2) (F2Vec ι)) {x : F2Vec ι}
    (hx : x ∉ V) :
    Module.finrank (ZMod 2) ↥(V ⊔ Submodule.span (ZMod 2) ({x} : Set (F2Vec ι)))
      = Module.finrank (ZMod 2) ↥V + 1 := by
  classical
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.zero_mem)
  have hinf : V ⊓ Submodule.span (ZMod 2) ({x} : Set (F2Vec ι)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_inf] at hy
    obtain ⟨hyV, hyS⟩ := hy
    rw [Submodule.mem_span_singleton] at hyS
    obtain ⟨a, rfl⟩ := hyS
    have ha : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases ha a with rfl | rfl
    · simp
    · rw [one_smul] at hyV
      exact absurd hyV hx
  have key := Submodule.finrank_sup_add_finrank_inf_eq V
    (Submodule.span (ZMod 2) ({x} : Set (F2Vec ι)))
  rw [hinf, finrank_bot, finrank_span_singleton hx0] at key
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- The range of `FDist.finSnoc xs a` is the range of `xs` together with `a`. -/
theorem range_finSnoc {α : Type*} [Fintype α] {n : ℕ} (xs : Fin n → α) (a : α) :
    Set.range (FDist.finSnoc xs a) = Set.range xs ∪ {a} := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : (i : ℕ) < n
    · exact Or.inl ⟨⟨i, h⟩, by simp [FDist.finSnoc, h]⟩
    · exact Or.inr (by simp [FDist.finSnoc, h])
  · rintro (⟨i, rfl⟩ | hz)
    · exact ⟨i.castSucc, FDist.finSnoc_castSucc xs a i⟩
    · rw [Set.mem_singleton_iff.1 hz]
      exact ⟨⟨n, Nat.lt_succ_self n⟩, FDist.finSnoc_last xs a⟩

omit [DecidableEq ι] in
/-- Appending a vector to a tuple adjoins its span (the linear-algebra half of Remark 5.9 of
TR26-179). -/
theorem spanOf_finSnoc {n : ℕ} (A : Fin n → F2Vec ι) (x : F2Vec ι) :
    spanOf (FDist.finSnoc A x) = spanOf A ⊔ Submodule.span (ZMod 2) {x} := by
  rw [spanOf, spanOf, range_finSnoc, Submodule.span_union]

/-- **The greedy step of Equation (C.5) of TR26-179.**  For any subspace `W` of the ambient space,
`n` independent uniform vectors of `𝔽₂^S` extend `W` to dimension `dim W + n` except with
probability at most `2^{dim W + n}/2^{|S|}`. -/
theorem prob_finrank_sup_aux (S : Finset ι) (W : Submodule (ZMod 2) (F2Vec ι)) (n : ℕ) :
    1 - 2 ^ (Module.finrank (ZMod 2) ↥W + n) / 2 ^ S.card
      ≤ (FDist.iid (uniformCoord S) n).prob
          (fun A : Fin n → F2Vec ι =>
            Module.finrank (ZMod 2) ↥(W ⊔ spanOf A) = Module.finrank (ZMod 2) ↥W + n) := by
  classical
  induction n with
  | zero =>
      have hev : ∀ A : Fin 0 → F2Vec ι,
          (Module.finrank (ZMod 2) ↥(W ⊔ spanOf A) = Module.finrank (ZMod 2) ↥W + 0) ↔ True := by
        intro A
        rw [spanOf_zero A, sup_bot_eq, Nat.add_zero]
        exact iff_of_true rfl trivial
      have hone : (FDist.iid (uniformCoord S) 0).prob
          (fun A : Fin 0 → F2Vec ι =>
            Module.finrank (ZMod 2) ↥(W ⊔ spanOf A) = Module.finrank (ZMod 2) ↥W + 0) = 1 := by
        rw [FDist.prob_congr _ hev, FDist.prob_true]
      rw [hone]
      have : (0 : ℝ) ≤ 2 ^ (Module.finrank (ZMod 2) ↥W + 0) / 2 ^ S.card := by positivity
      linarith
  | succ n ih =>
      set d := Module.finrank (ZMod 2) ↥W with hd
      set t : ℝ := 2 ^ (d + n) / 2 ^ S.card with ht
      have hiid : FDist.iid (uniformCoord S) (n + 1)
          = (((FDist.iid (uniformCoord S) n).prod (uniformCoord S)).map
              fun z => FDist.finSnoc z.1 z.2) := rfl
      rw [hiid, FDist.prob_map_preimage]
      set μ := (FDist.iid (uniformCoord S) n).prod (uniformCoord S) with hμ
      -- the good event of the induction hypothesis, and the step event
      have hmono : μ.prob (fun z => (Module.finrank (ZMod 2) ↥(W ⊔ spanOf z.1) = d + n)
            ∧ ¬ (z.2 ∈ W ⊔ spanOf z.1))
          ≤ μ.prob (fun z => Module.finrank (ZMod 2)
              ↥(W ⊔ spanOf (FDist.finSnoc z.1 z.2)) = d + (n + 1)) := by
        refine μ.prob_mono fun z hz => ?_
        rw [spanOf_finSnoc, ← sup_assoc, finrank_sup_span_singleton _ hz.2, hz.1]
        omega
      refine le_trans ?_ hmono
      -- the first marginal is the induction hypothesis
      have hG : (1 : ℝ) - t ≤ μ.prob (fun z => Module.finrank (ZMod 2) ↥(W ⊔ spanOf z.1) = d + n) := by
        have hfst : μ.prob (fun z => Module.finrank (ZMod 2) ↥(W ⊔ spanOf z.1) = d + n)
            = (FDist.iid (uniformCoord S) n).prob
              (fun A : Fin n → F2Vec ι =>
                Module.finrank (ZMod 2) ↥(W ⊔ spanOf A) = d + n) := by
          rw [hμ]
          exact FDist.prob_prod_fst_event _ _
            (fun A : Fin n → F2Vec ι => Module.finrank (ZMod 2) ↥(W ⊔ spanOf A) = d + n)
        rw [hfst]
        exact ih
      -- the step event, bounded fiberwise
      have hH : μ.prob (fun z => (Module.finrank (ZMod 2) ↥(W ⊔ spanOf z.1) = d + n)
            ∧ (z.2 ∈ W ⊔ spanOf z.1)) ≤ t := by
        refine prob_prod_le_of_forall _ _ _ fun A => ?_
        by_cases hA : Module.finrank (ZMod 2) ↥(W ⊔ spanOf A) = d + n
        · refine le_trans ((uniformCoord S).prob_mono
            (E := fun x => (Module.finrank (ZMod 2) ↥(W ⊔ spanOf A) = d + n)
              ∧ (x ∈ W ⊔ spanOf A))
            (F := fun x => x ∈ W ⊔ spanOf A) (fun x hx => hx.2)) ?_
          exact uniformCoord_prob_mem_le S (W ⊔ spanOf A) (d + n) (le_of_eq hA)
        · have : (uniformCoord S).prob (fun x => (Module.finrank (ZMod 2) ↥(W ⊔ spanOf A) = d + n)
              ∧ (x ∈ W ⊔ spanOf A)) = 0 :=
            prob_eq_zero_of_forall_not _ _ fun x hx => hA hx.1
          rw [this]
          positivity
      have hsplit := prob_and_add_prob_and_not μ
        (fun z => Module.finrank (ZMod 2) ↥(W ⊔ spanOf z.1) = d + n)
        (fun z => z.2 ∈ W ⊔ spanOf z.1)
      have hpow : (2 : ℝ) ^ (d + (n + 1)) / 2 ^ S.card = 2 * t := by
        rw [ht, show d + (n + 1) = (d + n) + 1 from by omega, pow_succ]
        ring
      rw [hpow]
      linarith

/-- **Equation (C.5) of TR26-179.**  If `dim span(A₂) = q₂` and `A₂` lies in `𝔽₂^S`, then `ℓ'`
uniform vectors of `𝔽₂^S` extend `span(A₂)` to dimension `q₂ + ℓ'` except with probability at most
`2^{q₂+ℓ'}/2^{|S|}`.

(Union bound: the `j`-th vector lands in the span of `A₂` and the previous `j-1` vectors with
probability `2^{q₂+j-1}/2^{|S|}`, and `∑_{j<ℓ'} 2^{q₂+j} < 2^{q₂+ℓ'}`.) -/
theorem prob_finrank_sup_ge (S : Finset ι) (q₂ ℓ' : ℕ) (A₂ : Fin q₂ → F2Vec ι)
    (hA₂mem : ∀ j, A₂ j ∈ coordSubspace S)
    (hA₂ : Module.finrank (ZMod 2) (spanOf A₂) = q₂)
    (hle : q₂ + ℓ' ≤ S.card) :
    1 - 2 ^ (q₂ + ℓ') / 2 ^ S.card
      ≤ (FDist.iid (uniformCoord S) ℓ').prob
          (fun A : Fin ℓ' → F2Vec ι => Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ') := by
  have h := prob_finrank_sup_aux S (spanOf A₂) ℓ'
  rw [hA₂] at h
  exact h

/-! ### The symmetry step of Appendix C.2

The paper's "it is easy to see" is an orbit count: any two `ℓ`-dimensional subspaces containing
`span(A₂)` are carried onto each other by a linear automorphism of the ambient space that fixes
`span(A₂)` setwise, and such a map transports completions of `A₂` to completions of `A₂`.  Hence
`spanCompletions A₂ U ℓ'` is constant over `{U ∈ Gr(𝔽₂^S, ℓ) | span(A₂) ⊆ U}`, which is exactly
the uniformity claimed. -/

/-- Two finite-dimensional spaces of the same dimension, each with a distinguished subspace, and
the two distinguished subspaces of the same dimension: then some linear equivalence carries one
distinguished subspace onto the other. -/
theorem exists_linearEquiv_map_eq {K : Type*} [Field K] {V V' : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    (P : Submodule K V) (P' : Submodule K V')
    (hP : Module.finrank K ↥P = Module.finrank K ↥P')
    (hV : Module.finrank K V = Module.finrank K V') :
    ∃ e : V ≃ₗ[K] V', Submodule.map (e : V →ₗ[K] V') P = P' := by
  classical
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
  obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl P'
  have h1 := Submodule.finrank_add_eq_of_isCompl hQ
  have h2 := Submodule.finrank_add_eq_of_isCompl hQ'
  have hQQ : Module.finrank K ↥Q = Module.finrank K ↥Q' := by omega
  set φ : ↥P ≃ₗ[K] ↥P' := LinearEquiv.ofFinrankEq _ _ hP with hφ
  set ψ : ↥Q ≃ₗ[K] ↥Q' := LinearEquiv.ofFinrankEq _ _ hQQ with hψ
  set e : V ≃ₗ[K] V' := (P.prodEquivOfIsCompl Q hQ).symm ≪≫ₗ (φ.prodCongr ψ)
    ≪≫ₗ (P'.prodEquivOfIsCompl Q' hQ') with he
  refine ⟨e, ?_⟩
  have hle : Submodule.map (e : V →ₗ[K] V') P ≤ P' := by
    rintro y ⟨p, hp, rfl⟩
    have hsymm : (P.prodEquivOfIsCompl Q hQ).symm p = (⟨p, hp⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left P Q hQ ⟨p, hp⟩
    have : e p = ((φ ⟨p, hp⟩ : ↥P') : V') := by
      rw [he]
      simp only [LinearEquiv.trans_apply, hsymm, LinearEquiv.prodCongr_apply,
        Submodule.coe_prodEquivOfIsCompl', map_zero]
      simp
    rw [LinearEquiv.coe_coe, this]
    exact (φ ⟨p, hp⟩).2
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [LinearEquiv.finrank_map_eq e P, hP]

omit [DecidableEq ι] in
/-- **The transport map of the symmetry step.**  If `U` and `U'` have the same dimension and both
contain `W`, then some ambient linear map restricts to a bijection `U → U'` and maps `W` onto
`W`. -/
theorem exists_ambient_transport (U U' W : Submodule (ZMod 2) (F2Vec ι))
    (hWU : W ≤ U) (hWU' : W ≤ U')
    (hrank : Module.finrank (ZMod 2) ↥U = Module.finrank (ZMod 2) ↥U') :
    ∃ φ : F2Vec ι →ₗ[ZMod 2] F2Vec ι,
      Submodule.map φ U = U' ∧ Submodule.map φ W = W ∧
        ∀ x ∈ U, ∀ y ∈ U, φ x = φ y → x = y := by
  classical
  set P : Submodule (ZMod 2) ↥U := W.comap U.subtype with hP
  set P' : Submodule (ZMod 2) ↥U' := W.comap U'.subtype with hP'
  have hPrank : Module.finrank (ZMod 2) ↥P = Module.finrank (ZMod 2) ↥W :=
    (Submodule.comapSubtypeEquivOfLe hWU).finrank_eq
  have hP'rank : Module.finrank (ZMod 2) ↥P' = Module.finrank (ZMod 2) ↥W :=
    (Submodule.comapSubtypeEquivOfLe hWU').finrank_eq
  obtain ⟨e, he⟩ := exists_linearEquiv_map_eq P P' (by rw [hPrank, hP'rank]) hrank
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl U
  set pr := U.linearProjOfIsCompl D hD with hpr
  refine ⟨U'.subtype ∘ₗ ((e : ↥U →ₗ[ZMod 2] ↥U') ∘ₗ pr), ?_, ?_, ?_⟩ <;>
    (have hkey : ∀ (x : F2Vec ι) (hx : x ∈ U),
        (U'.subtype ∘ₗ ((e : ↥U →ₗ[ZMod 2] ↥U') ∘ₗ pr)) x = ((e ⟨x, hx⟩ : ↥U') : F2Vec ι) := by
      intro x hx
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe]
      congr 2
      exact Submodule.linearProjOfIsCompl_apply_left hD ⟨x, hx⟩)
  · refine le_antisymm ?_ ?_
    · rintro y ⟨x, hx, rfl⟩
      rw [hkey x hx]
      exact (e ⟨x, hx⟩).2
    · intro y hy
      refine ⟨((e.symm ⟨y, hy⟩ : ↥U) : F2Vec ι), (e.symm ⟨y, hy⟩).2, ?_⟩
      rw [hkey _ (e.symm ⟨y, hy⟩).2]
      simp
  · refine le_antisymm ?_ ?_
    · rintro y ⟨w, hw, rfl⟩
      rw [hkey w (hWU hw)]
      have hmem : (⟨w, hWU hw⟩ : ↥U) ∈ P := hw
      have : e ⟨w, hWU hw⟩ ∈ P' := he ▸ ⟨⟨w, hWU hw⟩, hmem, rfl⟩
      exact this
    · intro w hw
      have hmem' : (⟨w, hWU' hw⟩ : ↥U') ∈ P' := hw
      rw [← he] at hmem'
      obtain ⟨z, hz, hez⟩ := hmem'
      refine ⟨(z : F2Vec ι), hz, ?_⟩
      rw [hkey (z : F2Vec ι) z.2]
      have hzz : (⟨(z : F2Vec ι), z.2⟩ : ↥U) = z := rfl
      have hez' : e z = (⟨w, hWU' hw⟩ : ↥U') := hez
      rw [hzz, hez']
  · intro x hx y hy hxy
    rw [hkey x hx, hkey y hy] at hxy
    have := e.injective (Subtype.ext hxy)
    exact congrArg Subtype.val this

/-- The count of completions is invariant under the transport map. -/
theorem spanCompletions_le_of_finrank_eq {q n : ℕ} (A₂ : Fin q → F2Vec ι)
    (U U' : Submodule (ZMod 2) (F2Vec ι))
    (hU : spanOf A₂ ≤ U) (hU' : spanOf A₂ ≤ U')
    (hrank : Module.finrank (ZMod 2) ↥U = Module.finrank (ZMod 2) ↥U') :
    spanCompletions A₂ U n ≤ spanCompletions A₂ U' n := by
  classical
  obtain ⟨φ, hmapU, hmapW, hinj⟩ := exists_ambient_transport U U' (spanOf A₂) hU hU' hrank
  refine Finset.card_le_card_of_injOn (fun A' t => φ (A' t)) ?_ ?_
  · intro A' hA'
    have hA'2 : spanOf A₂ ⊔ spanOf A' = U := (Finset.mem_filter.1 hA').2
    have hspan : spanOf (fun t => φ (A' t)) = Submodule.map φ (spanOf A') := by
      unfold spanOf
      rw [show (Set.range fun t => φ (A' t)) = (φ : F2Vec ι → F2Vec ι) '' Set.range A' from
        Set.range_comp _ _, Submodule.span_image]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hspan, ← hmapW, ← Submodule.map_sup, hA'2, hmapU]
  · intro A' hA' B' hB' hEq
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA' hB'
    have hA'2 : spanOf A₂ ⊔ spanOf A' = U := hA'.2
    have hB'2 : spanOf A₂ ⊔ spanOf B' = U := hB'.2
    funext t
    exact hinj (A' t) (mem_of_spanOf_sup_eq hA'2 t) (B' t) (mem_of_spanOf_sup_eq hB'2 t)
      (congrFun hEq t)

/-- The number of completions of `A₂` to a spanning tuple of `U` depends only on `dim U`. -/
theorem spanCompletions_eq_of_finrank_eq {q n : ℕ} (A₂ : Fin q → F2Vec ι)
    (U U' : Submodule (ZMod 2) (F2Vec ι))
    (hU : spanOf A₂ ≤ U) (hU' : spanOf A₂ ≤ U')
    (hrank : Module.finrank (ZMod 2) ↥U = Module.finrank (ZMod 2) ↥U') :
    spanCompletions A₂ U n = spanCompletions A₂ U' n :=
  le_antisymm (spanCompletions_le_of_finrank_eq A₂ U U' hU hU' hrank)
    (spanCompletions_le_of_finrank_eq A₂ U' U hU' hU hrank.symm)

/-- **The conditional-uniformity claim of Appendix C.2 of TR26-179.**  If `A ∈ (𝔽₂^S)^{ℓ'}` is
uniform, then the law of `span(A₂) + span(A)` conditioned on
`{dim(span(A₂) + span(A)) = q₂ + ℓ'}` is uniform over
`{U ∈ Gr(𝔽₂^S, q₂+ℓ') | span(A₂) ⊆ U}`. -/
theorem map_cond_uniform_eq_uniformOnFinset (S : Finset ι) (q₂ ℓ' : ℕ) (A₂ : Fin q₂ → F2Vec ι)
    (hA₂mem : ∀ j, A₂ j ∈ coordSubspace S)
    (hA₂ : Module.finrank (ZMod 2) (spanOf A₂) = q₂)
    (hle : q₂ + ℓ' ≤ S.card)
    (hH : (FDist.iid (uniformCoord S) ℓ').probNNReal
      (fun A : Fin ℓ' → F2Vec ι => Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ') ≠ 0)
    (hne : (grContaining S (q₂ + ℓ') (spanOf A₂)).Nonempty) :
    ((FDist.iid (uniformCoord S) ℓ').cond
        (fun A : Fin ℓ' → F2Vec ι => Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ') hH).map
        (fun A : Fin ℓ' → F2Vec ι => spanOf A₂ ⊔ spanOf A)
      = uniformOnFinset (grContaining S (q₂ + ℓ') (spanOf A₂)) hne := by
  classical
  set μ := FDist.iid (uniformCoord S) ℓ' with hμ
  set G := grContaining S (q₂ + ℓ') (spanOf A₂) with hGdef
  set c : NNReal := (((2 : NNReal) ^ S.card)⁻¹) ^ ℓ' with hcdef
  have hsupp : ∀ t, SupportedIn S (A₂ t) := fun t => supportedIn_iff.2 (hA₂mem t)
  have hmemG : ∀ U : Submodule (ZMod 2) (F2Vec ι),
      U ∈ G ↔ (U ≤ coordSubspace S ∧ Module.finrank (ZMod 2) ↥U = q₂ + ℓ' ∧ spanOf A₂ ≤ U) := by
    intro U
    rw [hGdef]
    simp only [grContaining, Finset.mem_filter, Finset.mem_univ, true_and]
  -- the joint mass of the conditioning event and `{span(A₂) + span(A) = U}`
  have hnum : ∀ U : Submodule (ZMod 2) (F2Vec ι),
      μ.probNNReal (fun A : Fin ℓ' → F2Vec ι =>
          Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ' ∧ spanOf A₂ ⊔ spanOf A = U)
        = if U ∈ G then c * (spanCompletions A₂ U ℓ' : NNReal) else 0 := by
    intro U
    by_cases hrk : Module.finrank (ZMod 2) ↥U = q₂ + ℓ'
    · have hiff : ∀ A : Fin ℓ' → F2Vec ι,
          (Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ' ∧ spanOf A₂ ⊔ spanOf A = U)
            ↔ (spanOf A₂ ⊔ spanOf A = U) :=
        fun A => ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hrk, h⟩⟩
      rw [μ.probNNReal_congr hiff, hμ, iid_uniformCoord_probNNReal_span S A₂ U hsupp, ← hcdef]
      by_cases hsub : U ≤ coordSubspace S
      · rw [if_pos hsub, one_mul]
        by_cases hspan : spanOf A₂ ≤ U
        · rw [if_pos ((hmemG U).2 ⟨hsub, hrk, hspan⟩)]
        · have hzero : spanCompletions A₂ U ℓ' = 0 := by
            rw [spanCompletions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro A' _ hsp
            exact hspan (hsp ▸ le_sup_left)
          rw [hzero, if_neg (fun hmem => hspan ((hmemG U).1 hmem).2.2)]
          simp
      · rw [if_neg hsub, zero_mul, if_neg (fun hmem => hsub ((hmemG U).1 hmem).1)]
    · have hempty : ∀ A : Fin ℓ' → F2Vec ι,
          ¬ (Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ'
            ∧ spanOf A₂ ⊔ spanOf A = U) := fun A h => hrk (h.2 ▸ h.1)
      have hz : μ.probNNReal (fun A : Fin ℓ' → F2Vec ι =>
          Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ'
            ∧ spanOf A₂ ⊔ spanOf A = U) = 0 := by
        unfold FDist.probNNReal
        exact Finset.sum_eq_zero fun A _ => if_neg (hempty A)
      rw [hz, if_neg (fun hmem => hrk ((hmemG U).1 hmem).2.1)]
  -- the total mass of the conditioning event
  obtain ⟨U₁, hU₁⟩ := hne
  have hconst : ∀ U ∈ G, spanCompletions A₂ U ℓ' = spanCompletions A₂ U₁ ℓ' := by
    intro U hU
    obtain ⟨-, hrk, hsp⟩ := (hmemG U).1 hU
    obtain ⟨-, hrk₁, hsp₁⟩ := (hmemG U₁).1 hU₁
    exact spanCompletions_eq_of_finrank_eq A₂ U U₁ hsp hsp₁ (by rw [hrk, hrk₁])
  have hden : μ.probNNReal (fun A : Fin ℓ' → F2Vec ι =>
      Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ')
      = (G.card : NNReal) * (c * (spanCompletions A₂ U₁ ℓ' : NNReal)) := by
    rw [probNNReal_eq_sum_fibers μ _ (fun A : Fin ℓ' → F2Vec ι => spanOf A₂ ⊔ spanOf A)]
    rw [Finset.sum_congr rfl fun U _ => hnum U]
    rw [Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_congr rfl fun U hU => by rw [hconst U hU],
      Finset.sum_const, nsmul_eq_mul]
  have hane : c * (spanCompletions A₂ U₁ ℓ' : NNReal) ≠ 0 := by
    intro h
    exact hH (by rw [hden, h, mul_zero])
  -- pointwise comparison
  refine FDist.ext fun U₀ => ?_
  rw [FDist.map_apply, FDist.cond_probNNReal_eq, hnum U₀, hden]
  show _ = (if U₀ ∈ G then ((G.card : NNReal))⁻¹ else 0)
  by_cases hU₀ : U₀ ∈ G
  · rw [if_pos hU₀, if_pos hU₀, hconst U₀ hU₀, mul_comm ((G.card : NNReal)) _, ← div_div,
      div_self hane, one_div]
  · rw [if_neg hU₀, if_neg hU₀, zero_div]

/-- Steps 2 and 3 of Appendix C.2 combined: for `ℓ = q₂ + ℓ' ≤ |S|`, the law of
`span(A₂) + span(A)` for a *uniform* tuple `A ∈ (𝔽₂^S)^{ℓ'}` is `2^{ℓ}/2^{|S|}`-close to the uniform
law on `{U ∈ Gr(𝔽₂^S, ℓ) | span(A₂) ⊆ U}`. -/
theorem tv_map_uniform_grContaining_le (S : Finset ι) (q₂ ℓ' : ℕ) (A₂ : Fin q₂ → F2Vec ι)
    (hA₂mem : ∀ j, A₂ j ∈ coordSubspace S)
    (hA₂ : Module.finrank (ZMod 2) (spanOf A₂) = q₂)
    (hle : q₂ + ℓ' ≤ S.card)
    (hne : (grContaining S (q₂ + ℓ') (spanOf A₂)).Nonempty) :
    FDist.tv
        ((FDist.iid (uniformCoord S) ℓ').map (fun A : Fin ℓ' → F2Vec ι => spanOf A₂ ⊔ spanOf A))
        (uniformOnFinset (grContaining S (q₂ + ℓ') (spanOf A₂)) hne)
      ≤ 2 ^ (q₂ + ℓ') / 2 ^ S.card := by
  classical
  set u := FDist.iid (uniformCoord S) ℓ' with hu
  set H : (Fin ℓ' → F2Vec ι) → Prop :=
    fun A : Fin ℓ' → F2Vec ι => Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ' with hHdef
  have hbound := prob_finrank_sup_ge S q₂ ℓ' A₂ hA₂mem hA₂ hle
  by_cases hbig : (1 : ℝ) ≤ 2 ^ (q₂ + ℓ') / 2 ^ S.card
  · exact le_trans (FDist.tv_le_one _ _) hbig
  · rw [not_le] at hbig
    have hHpos : u.probNNReal H ≠ 0 := by
      refine FDist.probNNReal_ne_zero_of_prob_pos u H ?_
      linarith
    have huni := map_cond_uniform_eq_uniformOnFinset S q₂ ℓ' A₂ hA₂mem hA₂ hle hHpos hne
    rw [← huni]
    refine le_trans (FDist.tv_map_le u (u.cond H hHpos) _) ?_
    refine le_trans (tv_self_cond_le u H hHpos) ?_
    rw [FDist.prob_not_eq_one_sub_prob]
    linarith

/-- **Proposition 5.4 of TR26-179.**  Let `E` be a tripled set, `β ∈ [0,1)` with
`4^{q₁+ℓ} β ≤ 1`, and `q₁, q₂, ℓ` nonnegative integers with `|E| ≥ ℓ ≥ q₂`.  Fix
`A₁ ∈ (𝔽₂^E)^{q₁}` and `A₂ ∈ (𝔽₂^E)^{q₂}` with `dim span(A₂) = q₂`.  Sample
`(E', A_in, A_mid, U) ∼ 𝒥_mid(E, q₁, q₂, β, ℓ)` conditioned on `{A_in = A₁} ∩ {A_mid = A₂}`
(assumed to have positive probability).  Then the marginal law of `U` has total variation
distance at most `4^{q₁+ℓ} β √(|E|/3) + 2^{ℓ-|E|}` to the uniform distribution over
`{U ∈ Gr(𝔽₂^E, ℓ) | span(A₂) ⊆ U}`. -/
theorem tv_midCond_subspace_le (E : Tripled ι) (q₁ q₂ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (hβ1 : β < 1) (hθ : (4 : ℝ) ^ (q₁ + ℓ) * (β : ℝ) ≤ 1)
    (hqℓ : q₂ ≤ ℓ) (hℓE : ℓ ≤ E.carrier.card)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι)
    (hA₂mem : ∀ j, A₂ j ∈ coordSubspace E.carrier)
    (hA₂ : Module.finrank (ZMod 2) (spanOf A₂) = q₂)
    (hpos : (midJoint E q₁ q₂ β hβ ℓ).probNNReal (fun z => z.2.1 = A₁ ∧ z.2.2.1 = A₂) ≠ 0)
    (hne : (grContaining E.carrier ℓ (spanOf A₂)).Nonempty) :
    FDist.tv
        (((midJoint E q₁ q₂ β hβ ℓ).cond (fun z => z.2.1 = A₁ ∧ z.2.2.1 = A₂) hpos).map
          (fun z => z.2.2.2))
        (uniformOnFinset (grContaining E.carrier ℓ (spanOf A₂)) hne)
      ≤ 4 ^ (q₁ + ℓ) * (β : ℝ) * Real.sqrt (E.carrier.card / 3)
        + 2 ^ ℓ / 2 ^ E.carrier.card := by
  classical
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = q₂ + ℓ' := ⟨ℓ - q₂, by omega⟩
  have hmid := midJoint_eq_map_outerJoint E q₁ q₂ ℓ' β hβ
  set ν := outerJoint E (q₁ + q₂) ℓ' β hβ with hνdef
  set Ψ : Finset ι × (Fin (q₁ + q₂) → F2Vec ι) × (Fin ℓ' → F2Vec ι) →
      Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι) × Submodule (ZMod 2) (F2Vec ι) :=
    fun w => (w.1, (fun i => w.2.1 (Fin.castAdd q₂ i)), (fun j => w.2.1 (Fin.natAdd q₁ j)),
      spanOf (fun j => w.2.1 (Fin.natAdd q₁ j)) ⊔ spanOf w.2.2) with hΨdef
  -- the conditioning event, pulled back along `Ψ`
  have hposν : (ν.map Ψ).probNNReal (fun z => z.2.1 = A₁ ∧ z.2.2.1 = A₂) ≠ 0 := by
    rw [← hmid]; exact hpos
  have hposΨ : ν.probNNReal (fun w => (Ψ w).2.1 = A₁ ∧ (Ψ w).2.2.1 = A₂) ≠ 0 := by
    rwa [FDist.probNNReal_map_preimage] at hposν
  have hiff : ∀ w : Finset ι × (Fin (q₁ + q₂) → F2Vec ι) × (Fin ℓ' → F2Vec ι),
      ((Ψ w).2.1 = A₁ ∧ (Ψ w).2.2.1 = A₂) ↔ w.2.1 = Fin.append A₁ A₂ := by
    intro w
    constructor
    · rintro ⟨h1, h2⟩
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact congrFun h1 i
      · rw [Fin.append_right]; exact congrFun h2 j
    · intro h
      exact ⟨funext fun i => by simp [hΨdef, h], funext fun j => by simp [hΨdef, h]⟩
  have hpos1 : ν.probNNReal (fun w => w.2.1 = Fin.append A₁ A₂) ≠ 0 := by
    rwa [ν.probNNReal_congr hiff] at hposΨ
  -- the conditional law of `U`
  have hlaw :
      ((midJoint E q₁ q₂ β hβ (q₂ + ℓ')).cond (fun z => z.2.1 = A₁ ∧ z.2.2.1 = A₂) hpos).map
          (fun z => z.2.2.2)
        = ((ν.cond (fun w => w.2.1 = Fin.append A₁ A₂) hpos1).map (fun w => w.2.2)).map
          (fun A' : Fin ℓ' → F2Vec ι => spanOf A₂ ⊔ spanOf A') := by
    rw [cond_congr_dist hmid _ hpos hposν, cond_map ν Ψ _ hposν hposΨ, FDist.map_map,
      FDist.map_map, ν.cond_congr hiff hposΨ hpos1]
    refine map_congr_ae _ _ _ fun w hw => ?_
    have hEv : w.2.1 = Fin.append A₁ A₂ := by
      by_contra hcon
      exact hw (FDist.cond_apply_of_not_mem _ _ hpos1 hcon)
    have hA : (fun j => w.2.1 (Fin.natAdd q₁ j)) = A₂ := funext fun j => by
      rw [hEv, Fin.append_right]
    simp [hΨdef, hA]
  rw [hlaw]
  -- Step (C.4): the conditional law of `A'` is close to uniform
  have hC4 : FDist.tv
      ((ν.cond (fun w => w.2.1 = Fin.append A₁ A₂) hpos1).map (fun w => w.2.2))
      (FDist.iid (uniformCoord E.carrier) ℓ')
      ≤ 4 ^ (q₁ + (q₂ + ℓ')) * (β : ℝ) * Real.sqrt (E.carrier.card / 3) := by
    have hpow : (4 : ℝ) ^ (q₁ + q₂ + ℓ') = 4 ^ (q₁ + (q₂ + ℓ')) := by
      congr 1; omega
    have hθ' : (4 : ℝ) ^ (q₁ + q₂ + ℓ') * (β : ℝ) ≤ 1 := by rw [hpow]; exact hθ
    have h := outerCond_tv_advice_le E (q₁ + q₂) ℓ' β hβ hβ1 hθ' (Fin.append A₁ A₂) hpos1
    rw [hpow] at h
    exact h
  -- Steps (C.5) and the conditional-uniformity claim
  have hC5 := tv_map_uniform_grContaining_le E.carrier q₂ ℓ' A₂ hA₂mem hA₂ hℓE hne
  refine le_trans (FDist.tv_triangle _
    ((FDist.iid (uniformCoord E.carrier) ℓ').map
      (fun A : Fin ℓ' → F2Vec ι => spanOf A₂ ⊔ spanOf A)) _) ?_
  have hstep1 := FDist.tv_map_le
    ((ν.cond (fun w => w.2.1 = Fin.append A₁ A₂) hpos1).map (fun w => w.2.2))
    (FDist.iid (uniformCoord E.carrier) ℓ')
    (fun A : Fin ℓ' → F2Vec ι => spanOf A₂ ⊔ spanOf A)
  linarith

/-! ## A conditional-independence identity for `𝒥_mid`

**Once `(E', A_in, U)` are fixed, further conditioning on the value of `A_mid` does not change the
law of `E'`.**  This is the Markov identity that Lemma 5.19 (§5.3.3) needs when it transfers the
pruning lower bound through a conditioning on `A_mid`.

The reason is a counting one.  In Definition 5.1 the subspace `U` is the span of the `ℓ` uniform
vectors `A_mid ⌢ A'` of `𝔽₂^{E'}`, of which `A_mid` are the first `q₂`.  Given `U`, the number of
completions `A'` with `span(A_mid) + span(A') = U` depends on `A_mid`, `U` and `ℓ - q₂`, but **not**
on `E'` — every such `A'` has all its entries inside `U` — and each carries the same weight
`2^{-(ℓ-q₂)|E'|}`.  So the point mass of `𝒥_mid` factors as

`p(E', A_in, A_mid, U) = midWeight(E', A_in, U) · spanCompletions(A_mid, U)`,

(`midJoint_apply`), and Bayes' rule cancels the second factor (`midJoint_posterior_indep_mid`). -/

/-- The `(E', A_in, U)`-factor of the point mass of `𝒥_mid` (see `midJoint_apply`): the thinning
weight of `E' = S`, the likelihood of the inner advice, the uniform weight of the `ℓ` generators
of `U`, and the constraint `U ⊆ 𝔽₂^{E'}`.  It does not mention `A_mid`. -/
def midWeight (E : Tripled ι) (q₁ q₂ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1) (S : Finset ι)
    (a : Fin q₁ → F2Vec ι) (U₀ : Submodule (ZMod 2) (F2Vec ι)) : NNReal :=
  (thin β hβ E).p S * (FDist.iid (uniformCoord S) q₁).p a *
    ((((2 : NNReal) ^ S.card)⁻¹) ^ q₂ * (((2 : NNReal) ^ S.card)⁻¹) ^ (ℓ - q₂)) *
    (if U₀ ≤ coordSubspace S then 1 else 0)

/-- The point mass of `𝒥_out(E, q₁, q₂, β)` (Definition 4.5): the thinning weight of `E' = S`
times the two independent advice likelihoods. -/
theorem outerJoint_apply (E : Tripled ι) (q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (S : Finset ι) (a : Fin q₁ → F2Vec ι) (A : Fin q₂ → F2Vec ι) :
    (outerJoint E q₁ q₂ β hβ).p (S, a, A)
      = (thin β hβ E).p S *
          ((FDist.iid (uniformCoord S) q₁).p a * (FDist.iid (uniformCoord S) q₂).p A) := by
  classical
  have key : ∀ S' : Finset ι,
      (((FDist.iid (uniformCoord S') q₁).prod (FDist.iid (uniformCoord S') q₂)).map
          fun z => (S', z.1, z.2)).p (S, a, A)
        = if S' = S then
            (FDist.iid (uniformCoord S') q₁).p a * (FDist.iid (uniformCoord S') q₂).p A
          else 0 := by
    intro S'
    rw [FDist.map_apply]
    by_cases h : S' = S
    · subst h
      rw [if_pos rfl,
        FDist.probNNReal_congr _ (F := fun z => z = (a, A)) (fun z => by
          simp [Prod.ext_iff]),
        FDist.probNNReal_singleton, FDist.prod_apply]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [if_neg]
      intro hz
      exact h (congrArg Prod.fst hz)
  rw [outerJoint, FDist.bind_apply]
  rw [Finset.sum_congr rfl fun S' _ => by rw [key S']]
  rw [Finset.sum_eq_single S]
  · rw [if_pos rfl]
  · intro S' _ hS'
    rw [if_neg hS', mul_zero]
  · intro h
    exact absurd (Finset.mem_univ S) h

/-- **The point mass of `𝒥_mid` factors.**  `p(E', A_in, A_mid, U)` is a function of
`(E', A_in, U)` times a function of `(A_mid, U)`; the second factor is the completion count, which
does not see `E'`. -/
theorem midJoint_apply (E : Tripled ι) (q₁ q₂ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (S : Finset ι) (a : Fin q₁ → F2Vec ι) (A : Fin q₂ → F2Vec ι)
    (U₀ : Submodule (ZMod 2) (F2Vec ι)) :
    (midJoint E q₁ q₂ β hβ ℓ).p (S, a, A, U₀)
      = midWeight E q₁ q₂ ℓ β hβ S a U₀ * (spanCompletions A U₀ (ℓ - q₂) : NNReal) := by
  classical
  have key : ∀ T : Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι),
      ((FDist.iid (uniformCoord T.1) (ℓ - q₂)).map fun A' =>
          (T.1, T.2.1, T.2.2, spanOf T.2.2 ⊔ spanOf A')).p (S, a, A, U₀)
        = if T = (S, a, A) then
            (FDist.iid (uniformCoord S) (ℓ - q₂)).probNNReal
              (fun A' => spanOf A ⊔ spanOf A' = U₀)
          else 0 := by
    rintro ⟨S', a', A'⟩
    rw [FDist.map_apply]
    by_cases h : (S', a', A') = (S, a, A)
    · obtain ⟨rfl, rfl, rfl⟩ : S' = S ∧ a' = a ∧ A' = A := by
        simpa only [Prod.mk.injEq] using h
      rw [if_pos rfl]
      exact FDist.probNNReal_congr _ fun A'' => by simp [Prod.ext_iff]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun A'' _ => ?_
      rw [if_neg]
      intro hz
      simp only [Prod.mk.injEq] at hz
      exact h (by simp only [Prod.mk.injEq]; exact ⟨hz.1, hz.2.1, hz.2.2.1⟩)
  rw [midJoint, FDist.bind_apply]
  rw [Finset.sum_congr rfl fun T _ => by rw [key T]]
  rw [Finset.sum_eq_single (S, a, A)]
  · rw [if_pos rfl, outerJoint_apply]
    by_cases hA : ∀ t, SupportedIn S (A t)
    · rw [iid_uniformCoord_probNNReal_span S A U₀ hA,
        iid_uniformCoord_apply (S := S) (q := q₂), if_pos hA, midWeight]
      ring
    · rw [iid_uniformCoord_apply (S := S) (q := q₂), if_neg hA]
      by_cases hU : U₀ ≤ coordSubspace S
      · have hzero : spanCompletions A U₀ (ℓ - q₂) = 0 := by
          rw [spanCompletions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro A' _ hsp
          exact hA fun t => supportedIn_iff.2 (hU (mem_of_spanOf_sup_eq_left hsp t))
        rw [hzero]
        simp
      · rw [midWeight, if_neg hU]
        simp
  · rintro ⟨S', a', A'⟩ _ hT
    rw [if_neg hT, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **`E'` and `A_mid` are conditionally independent given `(A_in, U)`**, in cross-multiplied
(division-free) form. -/
theorem midJoint_apply_mul_swap (E : Tripled ι) (q₁ q₂ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (S S' : Finset ι) (a : Fin q₁ → F2Vec ι) (A A' : Fin q₂ → F2Vec ι)
    (U₀ : Submodule (ZMod 2) (F2Vec ι)) :
    (midJoint E q₁ q₂ β hβ ℓ).p (S, a, A, U₀) * (midJoint E q₁ q₂ β hβ ℓ).p (S', a, A', U₀)
      = (midJoint E q₁ q₂ β hβ ℓ).p (S', a, A, U₀)
          * (midJoint E q₁ q₂ β hβ ℓ).p (S, a, A', U₀) := by
  rw [midJoint_apply, midJoint_apply, midJoint_apply, midJoint_apply]
  ring

/-- **The conditional-independence identity for `𝒥_mid`.**  Conditioning on a particular
compatible value `A_mid = A` does not change the posterior law of `E'` given `(A_in, U)`: the two
posteriors `p(S,·)/∑_{S'} p(S',·)` for `A` and for `A'` agree, here stated with the denominators
cleared so that no positivity hypothesis is needed. -/
theorem midJoint_posterior_indep_mid (E : Tripled ι) (q₁ q₂ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (S : Finset ι) (a : Fin q₁ → F2Vec ι) (A A' : Fin q₂ → F2Vec ι)
    (U₀ : Submodule (ZMod 2) (F2Vec ι)) :
    (midJoint E q₁ q₂ β hβ ℓ).p (S, a, A, U₀)
        * ∑ T : Finset ι, (midJoint E q₁ q₂ β hβ ℓ).p (T, a, A', U₀)
      = (midJoint E q₁ q₂ β hβ ℓ).p (S, a, A', U₀)
          * ∑ T : Finset ι, (midJoint E q₁ q₂ β hβ ℓ).p (T, a, A, U₀) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [midJoint_apply_mul_swap E q₁ q₂ ℓ β hβ S T a A A' U₀]
  ring

/-! ## Definition 5.6: the reverse distribution `𝒥_rev` -/

/-- **Definition 5.6 of TR26-179.**  For a tripled set `E`, a subspace `U₀` of the ambient space, a
parameter `β ∈ [0,1]` and a nonnegative integer `ℓ`, `𝒥_rev(E, U₀, β, ℓ)` is the
output distribution of: sample `(E', empty, empty, U) ∼ 𝒥_mid(E, 0, 0, β, ℓ)` conditioned on the
event `{U = U₀}`, and output `E'`.

The hypothesis `hpos` is the well-definedness condition for the conditioning: `{U = U₀}` must have
positive probability.  (It holds exactly when `U₀` is reachable, i.e. when `U₀ ⊆ 𝔽₂^{E'}` for some
thinning `E'` of positive probability and `dim U₀ ≤ ℓ`.) -/
def revDist (E : Tripled ι) (U₀ : Submodule (ZMod 2) (F2Vec ι)) (β : NNReal) (hβ : β ≤ 1)
    (ℓ : ℕ) (hpos : (midJoint E 0 0 β hβ ℓ).probNNReal (fun z => z.2.2.2 = U₀) ≠ 0) :
    FDist (Finset ι) :=
  ((midJoint E 0 0 β hβ ℓ).cond (fun z => z.2.2.2 = U₀) hpos).map (fun z => z.1)

/-- **Proposition 5.5 of TR26-179, specialised to Definition 5.6.**  Under `𝒥_rev(E, U₀, β, ℓ)`,
every `S ⊆ E` with `|S| ≤ 2` survives the thinning with probability at least
`1 - 4^{ℓ+1} β`. -/
theorem prob_subset_revDist_ge (E : Tripled ι) (U₀ : Submodule (ZMod 2) (F2Vec ι)) (β : NNReal)
    (hβ : β ≤ 1) (hβ1 : β < 1) (ℓ : ℕ)
    (hpos : (midJoint E 0 0 β hβ ℓ).probNNReal (fun z => z.2.2.2 = U₀) ≠ 0)
    (S : Finset ι) (hS : S ⊆ E.carrier) (hcard : S.card ≤ 2) :
    1 - 4 ^ (ℓ + 1) * (β : ℝ)
      ≤ (revDist E U₀ β hβ ℓ hpos).prob (fun S' => S ⊆ S') := by
  classical
  have hsub : ∀ z : Finset ι × (Fin 0 → F2Vec ι) × (Fin 0 → F2Vec ι) ×
      Submodule (ZMod 2) (F2Vec ι),
      (z.2.1 = (fun j : Fin 0 => j.elim0) ∧ z.2.2.2 = U₀) ↔ z.2.2.2 = U₀ :=
    fun z => ⟨fun h => h.2, fun h => ⟨funext fun j => j.elim0, h⟩⟩
  have hpos' : (midJoint E 0 0 β hβ ℓ).probNNReal
      (fun z => z.2.1 = (fun j : Fin 0 => j.elim0) ∧ z.2.2.2 = U₀) ≠ 0 := by
    rwa [FDist.probNNReal_congr _ hsub]
  have hkey :=
    prob_subset_cond_midJoint_ge E 0 ℓ β hβ hβ1 (fun j : Fin 0 => j.elim0) U₀ hpos' S hS hcard
  rw [FDist.cond_congr _ hsub hpos' hpos] at hkey
  rw [revDist, FDist.prob_map_preimage]
  simpa using hkey

end

end Hardness.FourToOne.Middle
