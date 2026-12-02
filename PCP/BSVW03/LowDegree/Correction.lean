import PCP.BSVW03.LowDegree.OneRoundCorrection
import PCP.ALMSS.Plurality
import PCP.Composition.PaperSoundness
import Probability.Average.Fubini

/-!
# BSVW §4.4 — the plurality correction of Lemma 4.4

This file supplies the plurality-correction half of **Lemma 4.4** of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03).

§4.4 states:

> **Lemma 4.4.** There exists a universal constant `c > 0` such that the following holds.  Suppose
> `d ≤ |𝔽|/3`, `S` is a `λ`-biased subset of `𝔽^m`, and `T ⊆ S` s.t. `|T| ≥ |S|/2`.  If
> `Pr[LDTest_T^{f,f_𝕃} accepts] ≥ 1 - δ`, then for any `γ, δ' > 0` such that `γδ' = δ` and
> `δ' ≤ 1/60`, there exists `f' : 𝔽^m → 𝔽` and `T' ⊂ T` with the properties:
>
> 1. `|T'| ≥ (1-γ)|T|`.  (`T'` remains large).
> 2. `Δ(f', f) ≤ 2δ`.  (`f'` is close to `f`).
> 3. `Pr[LDTest_{T'}^{f',f_𝕃} accepts] ≥ 1 - c(λ + 1/|𝔽|)·δ'`.  (`(f', f_𝕃)` passes the new test
>    with much higher probability than `(f, f_𝕃)` did).

and §4.4 sketches the proof:

> *Proof Sketch.* A full proof will appear in the full version.  Let `T'` be the set of directions
> `y ∈ T` such that for at least `1 - δ'` fraction of `x ∈ 𝔽^m`, `f` agrees with the line polynomial
> going through `x` in direction `y`.  From the fact that the acceptance probability is at least
> `1 - γδ'`, it follows that `|T'| ≥ |T|·(1-γ)`.  For each `x ∈ 𝔽^m`, we define the corrected
> function `f'(x)` to be the most common value of `f_𝕃(ℓ_{x,y})(x)` over `y ∈ T'` (breaking ties
> arbitrarily).  It is not hard to see that `Δ(f', f) ≤ 2δ`.  In order to prove the third part of
> the theorem we notice that `Pr[LDTest_{T'}^{f',f_𝕃} accepts] ≥
> Pr_{x ∈ 𝔽^m, y, z ∈ T'}[f_𝕃(ℓ_{x,y})(x) = f_𝕃(ℓ_{x,z})(x)]`.  Thus we only need to show that on
> two random lines `ℓ_{x,y}` and `ℓ_{x,z}` … the polynomials given by `f_𝕃` agree at their origin
> with overwhelming probability.  … As in [3], we prove this by a reduction to bivariate low degree
> testing.

## What this file contains

* the **Fubini** decomposition of the test's rejection probability into per-direction rates
  (`subRejectionProb_eq_avg_directionRejectionRate`), which turns item 1 into Markov's
  inequality (`card_lowRate_ge_of_avg_le`, in `PCP.BSVW03.LowDegree.OneRoundCorrection`);
* **item 2**, `tableDistance_correctedTable_le`: the plurality-corrected table is within `2 ×` the
  rejection probability over the direction set the plurality is taken over;
* the **first reduction of item 3**, `subRejectionProb_correctedTable_le_collision`: the corrected
  table's rejection probability is at most the two-directions collision probability.  This is the
  paper's "we notice that …" step, and it is a pure plurality/collision inequality.

The other half of item 3 — passing from the collision probability of two lines through a common
origin to `c(λ + 1/|𝔽|)δ'`, via Lemma 4.3 and the bivariate low-degree testing theorem on an affine
plane — is not in this file; Lemma 4.4 is `PCP.BSVW03.exists_oneRoundCorrection`.

## Erratum: item 2's constant is `2δ/(1-γ)`, not `2δ`

The paper asserts `Δ(f', f) ≤ 2δ` where `δ` bounds the rejection probability over the larger
direction set `T`.  But `f'` is defined as the plurality over the smaller set `T'`, and the
half-of-the-fibers argument only bounds `Δ(f', f)` by twice the rejection probability *over `T'`*.
Since `T' ⊆ T` with `|T'| ≥ (1-γ)|T|`, the rejection probability over `T'` is only bounded by
`(|T|/|T'|)·δ ≤ δ/(1-γ)` (`ldTestRejectionProbOn_le_of_subset` below), so the argument gives

```
Δ(f', f) ≤ 2·Pr[LDTest_{T'} rejects] ≤ 2·(|T|/|T'|)·δ ≤ 2δ/(1-γ),
```

which is `tableDistance_correctedTable_le_of_subset`.  The paper's `2δ` does not follow from the
sketch as written; it would need either `γ = 0` or an argument that the plurality over `T'` is
already within `2δ` of `f` using only the `T`-average — which the sketch does not give.  (For the
paper's use this costs only a constant factor: `γ` is a free parameter with `γδ' = δ` and one may
take `γ ≤ 1/2`, giving `4δ`; see `exists_oneRoundCorrection_four_mul`.)
-/

namespace PCP.BSVW03
section

open DHK
open scoped BigOperators
open Probability

noncomputable section

/-! ### Finite-probability lemmas -/

/-- `eventProb` as a uniform average of an indicator, for any chosen decidability instance. -/
theorem eventProb_eq_avg_ite {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    eventProb E = Probability.avg (fun ω : Ω => if E ω then (1 : ℝ) else 0) := by
  classical
  unfold eventProb Probability.avg
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h]

/-- **Fubini for a product sample space**: average out the second coordinate first. -/
theorem eventProb_prod_eq_avg_left {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (E : α → β → Prop) :
    eventProb (fun s : α × β => E s.1 s.2) =
      Probability.avg (fun a : α => eventProb (fun b : β => E a b)) := by
  classical
  unfold eventProb
  exact Probability.avg_prod_eq_avg_avg (fun a b => if E a b then (1 : ℝ) else 0)

/-- **Fubini for a product sample space**: average out the first coordinate first. -/
theorem eventProb_prod_eq_avg_right {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (E : α → β → Prop) :
    eventProb (fun s : α × β => E s.1 s.2) =
      Probability.avg (fun b : β => eventProb (fun a : α => E a b)) := by
  classical
  rw [eventProb_equiv (Equiv.prodComm α β) (fun s : α × β => E s.1 s.2)
    (fun s : β × α => E s.2 s.1) (fun _ => Iff.rfl)]
  exact eventProb_prod_eq_avg_left (fun b a => E a b)

/-- The number of sample points in an event, as `|Ω| · Pr[E]`. -/
theorem card_mul_eventProb_eq_filter_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    (Fintype.card Ω : ℝ) * eventProb E =
      ((@Finset.filter Ω E (Classical.decPred E) Finset.univ).card : ℝ) := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [Fintype.card_eq_zero, Finset.univ_eq_empty]
  · have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [eventProb_eq_filter_card_div]
    field_simp

/-! ### The plurality/collision inequality

This is the combinatorial heart of the paper's "we notice that …" reduction.  In probability form,
writing `p_v = Pr_ω[g ω = v]`, the content is `∑_v p_v² ≤ max_v p_v`; but the sum-of-squares never
has to be formed, because the collision probability factors through a *single* fiber comparison:
for each fixed `ω`, `Pr_{ω'}[g ω' = g ω] ≤ Pr_{ω'}[g ω' = plurality]` is exactly
`fiber_card_le_pluralityValue`. -/

/-- For a fixed target `b`, the fiber probability is maximized at the plurality value. -/
theorem eventProb_eq_le_eventProb_eq_pluralityValue {Ω β : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq β] (g : Ω → β) (b : β) :
    eventProb (fun ω : Ω => g ω = b) ≤
      eventProb (fun ω : Ω => g ω = PCP.ALMSS.pluralityValue g) := by
  rw [eventProb_eq_filter_card_div, eventProb_eq_filter_card_div,
    Finset.filter_congr_decidable, Finset.filter_congr_decidable]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  -- `convert` absorbs the `Decidable` instance mismatch between the two filters.
  exact Nat.cast_le.mpr (by convert PCP.ALMSS.fiber_card_le_pluralityValue g b using 3)

/-- **`∑_v p_v² ≤ max_v p_v`, in probability form.**  The chance that two independent samples of
`g` collide is at most the chance that one sample hits the plurality value. -/
theorem eventProb_collision_le_eventProb_eq_pluralityValue {Ω β : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq β] (g : Ω → β) :
    eventProb (fun p : Ω × Ω => g p.1 = g p.2) ≤
      eventProb (fun ω : Ω => g ω = PCP.ALMSS.pluralityValue g) := by
  classical
  rw [eventProb_prod_eq_avg_right (fun a b : Ω => g a = g b)]
  calc Probability.avg (fun b : Ω => eventProb (fun a : Ω => g a = g b))
      ≤ Probability.avg (fun _ : Ω => eventProb (fun ω : Ω => g ω = PCP.ALMSS.pluralityValue g)) :=
        Probability.avg_le_avg (fun b => eventProb_eq_le_eventProb_eq_pluralityValue g (g b))
    _ = eventProb (fun ω : Ω => g ω = PCP.ALMSS.pluralityValue g) := Probability.avg_const _

/-- Contrapositive form: missing the plurality value is at most as likely as two samples
disagreeing. -/
theorem eventProb_ne_pluralityValue_le_collision {Ω β : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq β] (g : Ω → β) :
    eventProb (fun ω : Ω => g ω ≠ PCP.ALMSS.pluralityValue g) ≤
      eventProb (fun p : Ω × Ω => g p.1 ≠ g p.2) := by
  have hkey := eventProb_collision_le_eventProb_eq_pluralityValue g
  have h1 : eventProb (fun ω : Ω => g ω ≠ PCP.ALMSS.pluralityValue g) =
      1 - eventProb (fun ω : Ω => g ω = PCP.ALMSS.pluralityValue g) :=
    eventProb_not_eq_one_sub (fun ω : Ω => g ω = PCP.ALMSS.pluralityValue g)
  have h2 : eventProb (fun p : Ω × Ω => g p.1 ≠ g p.2) =
      1 - eventProb (fun p : Ω × Ω => g p.1 = g p.2) :=
    eventProb_not_eq_one_sub (fun p : Ω × Ω => g p.1 = g p.2)
  rw [h1, h2]
  linarith

/-- The pointwise inequality behind Lemma 4.4 item 2: if the plurality value of `g` is not `b`,
then `g` misses `b` with probability at least `1/2`. -/
theorem indicator_ne_pluralityValue_le_two_mul {Ω β : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq β] (g : Ω → β) (b : β) :
    (if PCP.ALMSS.pluralityValue g ≠ b then (1 : ℝ) else 0) ≤
      2 * eventProb (fun ω : Ω => g ω ≠ b) := by
  split_ifs with hb
  · have hhalf := PCP.ALMSS.eventProb_eq_le_half_of_pluralityValue_ne g hb
    have hcompl : eventProb (fun ω : Ω => g ω ≠ b) = 1 - eventProb (fun ω : Ω => g ω = b) :=
      eventProb_not_eq_one_sub (fun ω : Ω => g ω = b)
    rw [hcompl]
    linarith
  · have := eventProb_nonneg (fun ω : Ω => g ω ≠ b)
    linarith

/-! ### The test over a subfamily of directions

Lemma 4.4 shrinks the direction set from `T` to `T' ⊆ T`.  Instead of `Finset` subtypes we
work over an abstract nonempty finite index type `Z` of directions together with an indexing map
`ι : Z → Y`; `Z := {y // y ∈ T'}` with `ι := Subtype.val` recovers the paper's set-up, and that
instantiation is recorded in `subRejectionProb_subtype_val` below. -/

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {m : ℕ} {Y : Type*} [Fintype Y] {direction : Y → (Fin m → F)}
variable {Z : Type*} [Fintype Z] [Nonempty Z]

/-- The value the line through `x` in direction `ι z` predicts at `x`, i.e. the paper's
`f_𝕃(ℓ_{x, ι z})(x)`. -/
def subLineValue (L : LineSystem direction) (g : L.Line → Polynomial F)
    (ι : Z → Y) (x : Fin m → F) (z : Z) : F :=
  lineReadback L g (L.through x (ι z)) x

/-- **The paper's corrected table `f'`** (§4.4): "the most common value of
`f_𝕃(ℓ_{x,y})(x)` over `y ∈ T'` (breaking ties arbitrarily)". -/
def correctedTable (L : LineSystem direction) (g : L.Line → Polynomial F)
    (ι : Z → Y) : (Fin m → F) → F :=
  fun x => PCP.ALMSS.pluralityValue (fun z : Z => subLineValue L g ι x z)

/-- The rejection probability of the low-degree test with directions `ι z`, `z` drawn uniformly
from `Z`. -/
def subRejectionProb (L : LineSystem direction) (f : (Fin m → F) → F)
    (g : L.Line → Polynomial F) (ι : Z → Y) : ℝ :=
  eventProb (fun s : (Fin m → F) × Z => subLineValue L g ι s.1 s.2 ≠ f s.1)

/-- The per-direction rejection rate: the paper's "fraction of `x ∈ 𝔽^m` on which `f` disagrees
with the line polynomial going through `x` in direction `y`" (§4.4). -/
def directionRejectionRate (L : LineSystem direction) (f : (Fin m → F) → F)
    (g : L.Line → Polynomial F) (y : Y) : ℝ :=
  eventProb (fun x : Fin m → F => lineReadback L g (L.through x y) x ≠ f x)

omit [DecidableEq F] [Fintype Y] [Nonempty Z] in
theorem subRejectionProb_nonneg (L : LineSystem direction) (f : (Fin m → F) → F)
    (g : L.Line → Polynomial F) (ι : Z → Y) : 0 ≤ subRejectionProb L f g ι :=
  eventProb_nonneg _

omit [DecidableEq F] [Fintype Y] in
theorem ldTestRejectionProbOn_nonneg (L : LineSystem direction) (T : Finset Y)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) :
    0 ≤ ldTestRejectionProbOn L T f g :=
  eventProb_nonneg _

omit [DecidableEq F] [Fintype Y] in
/-- The test at `Z := {y // y ∈ T}`, `ι := Subtype.val` is `ldTestRejectionProbOn`. -/
theorem subRejectionProb_subtype_val (L : LineSystem direction) (T : Finset Y)
    [Nonempty {y : Y // y ∈ T}] (f : (Fin m → F) → F) (g : L.Line → Polynomial F) :
    subRejectionProb L f g (Subtype.val : {y : Y // y ∈ T} → Y) =
      ldTestRejectionProbOn L T f g := rfl

/-! ### (1) Fubini: the rejection probability is the average per-direction rate -/

omit [DecidableEq F] [Fintype Y] in
/-- **Fubini.**  `Pr_{x, z}[reject] = E_z[ per-direction rejection rate at ι z ]`.

This is the identity that turns Lemma 4.4 item 1 into Markov's inequality: combined with
`card_lowRate_ge_of_avg_le`, it says that if the *average* rate is at most `γδ'` then at least a
`1-γ` fraction of directions have rate at most `δ'`. -/
theorem subRejectionProb_eq_avg_directionRejectionRate (L : LineSystem direction)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) (ι : Z → Y) :
    subRejectionProb L f g ι =
      Probability.avg (fun z : Z => directionRejectionRate L f g (ι z)) :=
  eventProb_prod_eq_avg_right
    (fun x : Fin m → F => fun z : Z => subLineValue L g ι x z ≠ f x)

omit [DecidableEq F] [Fintype Y] in
/-- The same average taken in the other order: over base points `x`. -/
theorem subRejectionProb_eq_avg_point (L : LineSystem direction)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) (ι : Z → Y) :
    subRejectionProb L f g ι =
      Probability.avg (fun x : Fin m → F => eventProb (fun z : Z => subLineValue L g ι x z ≠ f x)) :=
  eventProb_prod_eq_avg_left
    (fun (x : Fin m → F) (z : Z) => subLineValue L g ι x z ≠ f x)

/-! ### (2) Lemma 4.4 item 2: the corrected table is close to `f` -/

omit [Fintype Y] in
/-- **Lemma 4.4, item 2** (§4.4), in its *sharp* form.

`Δ(f', f) ≤ 2 · Pr[LDTest rejects]`, where the rejection probability is taken over the same
directions `ι z`, `z ∈ Z`, as the plurality defining `f'`.

The paper writes `Δ(f', f) ≤ 2δ` with `δ` bounding the rejection probability over the larger set
`T`, while `f'` is the plurality over `T' ⊆ T`; passing from `T'` to `T` costs a factor
`|T|/|T'|`.  See `tableDistance_correctedTable_le_of_subset` and the module docstring. -/
theorem tableDistance_correctedTable_le (L : LineSystem direction)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) (ι : Z → Y) :
    tableDistance (correctedTable L g ι) f ≤ 2 * subRejectionProb L f g ι := by
  classical
  rw [tableDistance, subRejectionProb_eq_avg_point, ← Probability.avg_mul_left,
    eventProb_eq_avg_ite (fun x : Fin m → F => correctedTable L g ι x ≠ f x)]
  refine Probability.avg_le_avg fun x => ?_
  exact indicator_ne_pluralityValue_le_two_mul (fun z : Z => subLineValue L g ι x z) (f x)

/-! ### (3) The first reduction of Lemma 4.4 item 3 -/

omit [Fintype Y] in
/-- **The paper's first reduction of item 3** (§4.4):

> we notice that `Pr[LDTest_{T'}^{f',f_𝕃} accepts] ≥
> Pr_{x ∈ 𝔽^m, y, z ∈ T'}[f_𝕃(ℓ_{x,y})(x) = f_𝕃(ℓ_{x,z})(x)]`

i.e., in rejection form, the corrected table's rejection probability is at most the probability that
two independently chosen directions give *disagreeing* readbacks at the common origin.

What remains of item 3 after this reduction — bounding that collision probability by
`c(λ + 1/|𝔽|)δ'` via Lemma 4.3 and bivariate testing on the affine plane — is not part of this
file; see `PCP.BSVW03.exists_oneRoundCorrection`. -/
theorem subRejectionProb_correctedTable_le_collision (L : LineSystem direction)
    (g : L.Line → Polynomial F) (ι : Z → Y) :
    subRejectionProb L (correctedTable L g ι) g ι ≤
      eventProb (fun s : (Fin m → F) × Z × Z =>
        subLineValue L g ι s.1 s.2.1 ≠ subLineValue L g ι s.1 s.2.2) := by
  classical
  rw [subRejectionProb_eq_avg_point,
    eventProb_prod_eq_avg_left
      (fun (x : Fin m → F) (p : Z × Z) => subLineValue L g ι x p.1 ≠ subLineValue L g ι x p.2)]
  refine Probability.avg_le_avg fun x => ?_
  exact eventProb_ne_pluralityValue_le_collision (fun z : Z => subLineValue L g ι x z)

/-! ### Changing the direction set, and the corrected constant in item 2 -/

omit [Fintype Y] in
/-- Weighted monotonicity: `|Z| · Pr_Z[reject] ≤ |Z'| · Pr_{Z'}[reject]` whenever `Z` embeds into
`Z'` compatibly with the indexing maps. -/
theorem card_mul_subRejectionProb_le {Z' : Type*} [Fintype Z'] [Nonempty Z']
    (L : LineSystem direction) (f : (Fin m → F) → F) (g : L.Line → Polynomial F)
    (ι : Z → Y) (ι' : Z' → Y) (j : Z ↪ Z') (hj : ∀ z : Z, ι' (j z) = ι z) :
    (Fintype.card Z : ℝ) * subRejectionProb L f g ι ≤
      (Fintype.card Z' : ℝ) * subRejectionProb L f g ι' := by
  classical
  rw [subRejectionProb_eq_avg_point, subRejectionProb_eq_avg_point,
    ← Probability.avg_mul_left, ← Probability.avg_mul_left]
  refine Probability.avg_le_avg fun x => ?_
  rw [card_mul_eventProb_eq_filter_card, card_mul_eventProb_eq_filter_card]
  have hmono :
      (@Finset.filter Z (fun z => subLineValue L g ι x z ≠ f x)
          (Classical.decPred _) Finset.univ).card ≤
        (@Finset.filter Z' (fun z' => subLineValue L g ι' x z' ≠ f x)
          (Classical.decPred _) Finset.univ).card := by
    refine Finset.card_le_card_of_injOn j ?_ (fun a _ b _ h => j.injective h)
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have heq : subLineValue L g ι' x (j z) = subLineValue L g ι x z := by
      unfold subLineValue
      rw [hj z]
    rw [heq]
    exact hz
  exact_mod_cast hmono

omit [Fintype Y] in
/-- If `Z` embeds into `Z'` compatibly with the indexing maps, rejection over `Z` is at most
`|Z'|/|Z|` times rejection over `Z'`. -/
theorem subRejectionProb_le_of_embedding {Z' : Type*} [Fintype Z'] [Nonempty Z']
    (L : LineSystem direction) (f : (Fin m → F) → F) (g : L.Line → Polynomial F)
    (ι : Z → Y) (ι' : Z' → Y) (j : Z ↪ Z') (hj : ∀ z : Z, ι' (j z) = ι z) :
    subRejectionProb L f g ι ≤
      ((Fintype.card Z' : ℝ) / (Fintype.card Z : ℝ)) * subRejectionProb L f g ι' := by
  have hpos : (0 : ℝ) < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := card_mul_subRejectionProb_le L f g ι ι' j hj
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith [h]

omit [Fintype Y] in
/-- The `Finset` form of `subRejectionProb_le_of_embedding`: for `T' ⊆ T`,

`Pr[LDTest_{T'} rejects] ≤ (|T|/|T'|) · Pr[LDTest_T rejects]`. -/
theorem ldTestRejectionProbOn_le_of_subset (L : LineSystem direction)
    {T' T : Finset Y} (hsub : T' ⊆ T) (hT' : T'.Nonempty)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) :
    ldTestRejectionProbOn L T' f g ≤
      ((T.card : ℝ) / (T'.card : ℝ)) * ldTestRejectionProbOn L T f g := by
  classical
  obtain ⟨y₀, hy₀⟩ := hT'
  have hne' : Nonempty {y : Y // y ∈ T'} := ⟨⟨y₀, hy₀⟩⟩
  have hne : Nonempty {y : Y // y ∈ T} := ⟨⟨y₀, hsub hy₀⟩⟩
  let j : {y : Y // y ∈ T'} ↪ {y : Y // y ∈ T} :=
    ⟨fun y => ⟨y.1, hsub y.2⟩, by
      intro a b h
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h⟩
  have h := subRejectionProb_le_of_embedding (Z := {y : Y // y ∈ T'})
    (Z' := {y : Y // y ∈ T}) L f g Subtype.val Subtype.val j (fun _ => rfl)
  rwa [subRejectionProb_subtype_val, subRejectionProb_subtype_val,
    Fintype.card_coe, Fintype.card_coe] at h

/-- The ratio bound behind the corrected constant: `(1-γ)·b ≤ a` and `0 < a`, `0 < 1-γ` give
`b/a ≤ 1/(1-γ)`. -/
theorem ratio_le_one_div {a b γ : ℝ} (ha : 0 < a) (hγ : 0 < 1 - γ)
    (hcard : (1 - γ) * b ≤ a) : b / a ≤ 1 / (1 - γ) := by
  rw [div_le_div_iff₀ ha hγ]
  linarith

/-- The arithmetic behind the corrected constant: if `0 ≤ r ≤ δ`, `(1-γ)·b ≤ a`, `0 < a` and
`0 < 1-γ`, then `2 · (b/a) · r ≤ 2δ/(1-γ)`. -/
theorem two_mul_ratio_mul_le {a b r δ γ : ℝ} (ha : 0 < a) (hγ : 0 < 1 - γ)
    (hcard : (1 - γ) * b ≤ a) (hr : 0 ≤ r) (hrδ : r ≤ δ) :
    2 * ((b / a) * r) ≤ 2 * δ / (1 - γ) := by
  have hratio : b / a ≤ 1 / (1 - γ) := ratio_le_one_div ha hγ hcard
  have h1 : (b / a) * r ≤ (1 / (1 - γ)) * δ :=
    mul_le_mul hratio hrδ hr (div_nonneg zero_le_one hγ.le)
  have h2 : 2 * ((1 / (1 - γ)) * δ) = 2 * δ / (1 - γ) := by
    field_simp
  linarith [h2, h1]

omit [Fintype Y] in
/-- **Lemma 4.4 item 2, with the corrected constant.**

If `Pr[LDTest_T^{f,f_𝕃} rejects] ≤ δ` and `T' ⊆ T` with `|T'| ≥ (1-γ)|T|`, then the plurality
correction over `T'` satisfies

`Δ(f', f) ≤ 2δ/(1-γ)`.

The paper claims `Δ(f', f) ≤ 2δ` (§4.4); that stronger bound does not follow from the
proof sketch, because `f'` is a plurality over `T'` while `δ` bounds only the `T`-average.  See the
module docstring. -/
theorem tableDistance_correctedTable_le_of_subset (L : LineSystem direction)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F)
    {T' T : Finset Y} [Nonempty {y : Y // y ∈ T'}] (hsub : T' ⊆ T)
    {δ γ : ℝ} (hγ : γ < 1) (hcard : (1 - γ) * (T.card : ℝ) ≤ (T'.card : ℝ))
    (hrej : ldTestRejectionProbOn L T f g ≤ δ) :
    tableDistance
        (correctedTable L g (Subtype.val : {y : Y // y ∈ T'} → Y)) f ≤ 2 * δ / (1 - γ) := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty {y : Y // y ∈ T'}›
  have hT' : T'.Nonempty := ⟨y₀.1, y₀.2⟩
  have hcardpos : (0 : ℝ) < (T'.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT'
  have hstep1 :
      tableDistance (correctedTable L g (Subtype.val : {y : Y // y ∈ T'} → Y)) f ≤
        2 * ldTestRejectionProbOn L T' f g := by
    have h := tableDistance_correctedTable_le (Z := {y : Y // y ∈ T'}) L f g Subtype.val
    rwa [subRejectionProb_subtype_val] at h
  have hstep2 := ldTestRejectionProbOn_le_of_subset L hsub hT' f g
  have hstep3 : 2 * (((T.card : ℝ) / (T'.card : ℝ)) * ldTestRejectionProbOn L T f g) ≤
      2 * δ / (1 - γ) :=
    two_mul_ratio_mul_le hcardpos (by linarith) hcard
      (ldTestRejectionProbOn_nonneg L T f g) hrej
  linarith

end

end
end PCP.BSVW03
