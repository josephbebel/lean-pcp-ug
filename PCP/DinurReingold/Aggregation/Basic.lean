import PCP.DinurReingold.Aggregation.Markov
import PCP.DinurReingold.Aggregation.Mixing
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Aggregation and the consistency test (Dinur–Reingold, "Assignment Testers", §4.3, Appendix A)

This file formalizes the combinatorial core of §4.3 (parallel-repetition aggregation) of Dinur &
Reingold, *Assignment Testers: Towards a Combinatorial Proof of the PCP Theorem*:
**Definition 4.9** (the plurality function of a table `F : X^ℓ → Σ^ℓ`) and the **consistency
test** of Figure 3, together with the ingredients of **Theorem 4.10** (the test's soundness — a
direct, "Markov-chain style" proof given in the paper's Appendix A).

## Main definitions and results

* Definition 4.9 (`pluralityScore`/`plurality`) is formalized for the *uniform* distribution `𝒟`
  on the base type `V` (matching the paper's own convention: "in case `𝒟` is the uniform
  distribution ... we denote the plurality function `f_F`, omitting `𝒟`"). The reduction from an
  arbitrary distribution `𝒟` to the uniform case (Proposition A.1 in the paper) is not formalized;
  see the closing note of this file.
* Figure 3's randomized test is formalized as an explicit real-valued formula for its rejection
  probability, `consistencyRejectProb` (a weighted sum over the test's random choices — the
  "tuple `xbar`", the random index set `J_T` sampled as an independent `α`-biased coin per
  coordinate, and the fresh "filler" tuple used off `J_T`), rather than via a probability monad;
  this matches `PCP.DinurReingold.HittingSets` and `PCP.DinurReingold.Basic`, which
  represent probabilities as explicit `Finset`/`card` ratios.
* The **completeness** half of Theorem 4.10 ("if `F` agrees everywhere with `f` applied
  coordinatewise, `T` always accepts"): `consistencyRejectProb_eq_zero_of_agrees`.
* Ingredients of the **soundness** half of Theorem 4.10:
  - `sum_coinAt_filler_eq_Gstep` — identifies Figure 3's coin-plus-filler sampling of
    `x̄'` with one step of Definition A.3's Markov chain `G_{x,i}` (whose spectral analysis is in
    `PCP.DinurReingold.Aggregation.Markov`);
  - `Gstep_sum_le_three_quarters` / `Gstep_one_quarter_le_sum_compl` — **Proposition A.12** (the
    skewed expander mixing lemma of `PCP.DinurReingold.Aggregation.Mixing`) instantiated at
    the chain `G_{x,i}`, discharging its abstract additivity/stationarity/contraction
    hypotheses from Proposition A.4;
  - `RotationConsistent` and `card_sliceSet_div_le_half` — **Proposition A.10**
    (`|S_a| ≤ |V_{x₀,i₀}|/2`), from Definition 4.9's `pluralityScore_le_plurality` plus rotation
    consistency;
  - `condDist` and `sum_sq_condDist_le` — **Proposition A.11** (`‖P_a‖₂² ≤ 1/(16|S_a|α²)`) for the
    explicit Bayes'-rule distribution `P_a`;
  - `one_quarter_le_sum_compl_Gstep_condDist` — **Appendix A's Equation (4)**, the combination of
    A.4/A.10/A.11/A.12: at least a quarter of `P_a`'s mass leaves `S_a` after one step.
  Theorem 4.10 for a rotation-consistent `F` (in the paper's `α = ℓ^{-1/3}` regime) is
  `PCP.DinurReingold.consistency_soundness_rotationConsistent`, in
  `PCP.DinurReingold.Aggregation.Assembly`: its last step (Lemma A.9's finite-sum
  bookkeeping over the conditioning events `E_{x₀,i₀,a}`, combined with Lemma A.8) also uses
  the auxiliary test `T'` of `PCP.DinurReingold.Aggregation.TestPrime`, which imports this file.
* **Proposition A.2's revised test** (Figure 3's caption: the second query is made at a uniformly
  random cyclic rotation of `x̄'`) is formalized here as `revisedConsistencyRejectProb`, with its
  completeness (`revisedConsistencyRejectProb_eq_zero_of_agrees`) and its calibration against
  Figure 3's test (`revisedConsistencyRejectProb_eq_consistencyRejectProb`: the two rejection
  probabilities are *equal* for a rotation-consistent `F`).  Theorem 4.10 for a general `F` is
  stated — necessarily about the *revised* test — as `consistency_soundness_revised` in
  `PCP.DinurReingold.Aggregation.Rotation`.
* Two natural readings of Theorem 4.10 are **false**, and are refuted here; each one is the
  reason for a hypothesis or a definition in the statements above.
  - `not_consistency_soundness_unconstrained`: with `α` free in `(0,1]` soundness is false (at
    `α = 1` the test never rejects, `consistencyRejectProb_one`, while the bad fraction can be
    positive; explicit `ℓ = 2`, `|V| = 3` witness).  Hence both soundness statements carry the
    paper's own parameter regime `16/α ≤ ℓ` and `α³ℓ ≤ 1` (`α = ℓ^{-1/3}` with `ℓ ≥ 64`).
  - `not_consistency_soundness_generalTable`: for a *general* `F`, soundness of the test of
    Figure 3 itself is false even inside that regime (`ℓ = 64`, `α = 1/4`, `|V| = 1`, `|A| = 2`,
    the table `F(x̄)_j = j mod 2`, which the test can never catch).  Hence the general-`F`
    statement has to be about `revisedConsistencyRejectProb`, exactly as Proposition A.2 says.
-/

namespace PCP.DinurReingold
section

open scoped Classical

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-! ## Definition 4.9 (Plurality)

Following the paper, `ℓ`-tuples of `V` (its `V^ℓ`, e.g. `X̄`, `Ȳ`, `Z̄`) are modeled directly as
`Fin ℓ → V`, using the ambient `Fintype`/`DecidableEq` instances on `Pi` types rather than
introducing a separate wrapper type. -/

variable (ℓ : ℕ)

/-- For `x : V` and `a : A`, the number of pairs `(i, xbar)` with `xbar i = x` and `F xbar i = a`:
the (unnormalized) frequency with which `F` assigns `a` to `x` in coordinate `i`, over the uniform
distribution on `[ℓ] × V^ℓ` conditioned on `xbar i = x`. Since the conditioning event
`{(i, xbar) : xbar i = x}` has the same size (`ℓ * |V|^(ℓ-1)`) for every `x`, independent of `a`,
maximizing this raw count over `a` is the same as maximizing the conditional probability
`Pr[F(xbar)_i = a ∣ xbar_i = x]` from Definition 4.9; `plurality` below exploits this to avoid ever
dividing by that (possibly zero, if `ℓ = 0`) denominator. -/
def pluralityScore (F : (Fin ℓ → V) → Fin ℓ → A) (x : V) (a : A) : ℕ :=
  (Finset.univ.filter fun p : Fin ℓ × (Fin ℓ → V) => p.2 p.1 = x ∧ F p.2 p.1 = a).card

variable [Nonempty A]

/-- **Definition 4.9** (Plurality), specialized to the uniform distribution `𝒟` on `V` (the
paper's `f_F`). For every `x`, `plurality ℓ F x` is *some* `a` maximizing `pluralityScore F x`,
obtained via `Finite.exists_max`. The paper's `max arg` tie-breaking convention (the *largest*
maximizing `a`, under some fixed enumeration of `Σ`) is not reproduced — any maximizer works
equally well for everything in this file that uses `plurality`. -/
def plurality (F : (Fin ℓ → V) → Fin ℓ → A) (x : V) : A :=
  (Finite.exists_max (pluralityScore ℓ F x)).choose

/-- `plurality` really does maximize `pluralityScore`, by construction. -/
theorem pluralityScore_le_plurality (F : (Fin ℓ → V) → Fin ℓ → A) (x : V) (a : A) :
    pluralityScore ℓ F x a ≤ pluralityScore ℓ F x (plurality ℓ F x) :=
  (Finite.exists_max (pluralityScore ℓ F x)).choose_spec a

variable {ℓ}

/-! ## `wrong`/bad tuples (Appendix A, just before Definition A.3) -/

/-- The set of coordinates on which `F xbar` disagrees with `f` applied coordinatewise to `xbar`
(the paper's `wrong(xbar)`). -/
def wrongCoords (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar : Fin ℓ → V) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i => F xbar i ≠ f (xbar i)

/-- `xbar` is *bad* (w.r.t. `F`, `f`, and a threshold) if it disagrees with `f` applied
coordinatewise on more than `threshold` coordinates. In Theorem 4.10/Figure 3, `threshold = 1/α`
for the test's parameter `α`; we keep `threshold` a free real parameter here (rather than baking
in `α = ℓ^{-1/3}`), matching how Appendix A's own Markov-chain argument is developed generically
in `α` before Theorem 4.8 later fixes its specific value (via Proposition 4.15's tail bound). -/
def IsBad (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (threshold : ℝ) (xbar : Fin ℓ → V) : Prop :=
  threshold < ((wrongCoords F f xbar).card : ℝ)

/-- The fraction of `ℓ`-tuples that are bad (the paper's `γ`, when `f` is taken to be the
plurality function). -/
def badFraction (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (threshold : ℝ) : ℝ :=
  ((Finset.univ.filter fun xbar : Fin ℓ → V => IsBad F f threshold xbar).card : ℝ) /
    (Fintype.card (Fin ℓ → V) : ℝ)

/-! ## The consistency test (Figure 3) -/

/-- The consistency test's rejection probability, for parameter `α ∈ (0, 1]`. Sampling: `xbar`
uniform in `V^ℓ`; independently, for each coordinate `j`, a bit `b j` — `true` (meaning `j ∈ J_T`,
so `xbar' j := xbar j`) with probability `α`, `false` (meaning `xbar' j` is drawn fresh, uniformly
in `V`, independent of everything else) with probability `1 - α` — and a "filler" tuple
`y : Fin ℓ → V`, uniform and independent, supplying the fresh values whenever `b j = false`. The
test rejects iff `F xbar` and `F xbar'` disagree on some coordinate of `J_T = {j | b j}`, where
`xbar' j = if b j then xbar j else y j`. This is exactly Figure 3's three-step description (`xbar'`
there is described directly as "agrees with `xbar` on `J_T` w.p. `α` per coordinate, else fresh",
which is the `b`/`y` decomposition used here). -/
def consistencyRejectProb (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) : ℝ :=
  (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
    ∑ xbar : Fin ℓ → V,
      ∑ b : Fin ℓ → Bool,
        (∏ j, if b j then α else (1 - α)) *
          ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
            ∑ y : Fin ℓ → V,
              (if ∃ j, b j ∧ F xbar j ≠ F (fun j => if b j then xbar j else y j) j then (1 : ℝ) else 0))

omit [Fintype A] [DecidableEq V] [Nonempty A] in
theorem consistencyRejectProb_nonneg (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) : 0 ≤ consistencyRejectProb α F := by
  unfold consistencyRejectProb
  have hcard : (0 : ℝ) ≤ 1 / (Fintype.card (Fin ℓ → V) : ℝ) := by positivity
  refine mul_nonneg hcard (Finset.sum_nonneg fun xbar _ => Finset.sum_nonneg fun b _ => ?_)
  refine mul_nonneg ?_ (mul_nonneg hcard (Finset.sum_nonneg fun y _ => ?_))
  · exact Finset.prod_nonneg fun j _ => by
      split <;> linarith
  · split <;> norm_num

omit [Fintype A] [DecidableEq V] [Nonempty A] in
/-- **Theorem 4.10, completeness direction.** If `F` agrees everywhere with `f` applied
coordinatewise, the consistency test never rejects: for every `xbar`, coin pattern `b`, and filler
`y`, and every `j ∈ J_T` (i.e. `b j = true`), `xbar' j = xbar j` so
`F xbar' j = f (xbar' j) = f (xbar j) = F xbar j` — no inconsistency is ever detected. -/
theorem consistencyRejectProb_eq_zero_of_agrees (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (hagree : ∀ xbar : Fin ℓ → V, F xbar = fun i => f (xbar i)) :
    consistencyRejectProb α F = 0 := by
  have hinner : ∀ (xbar : Fin ℓ → V) (b : Fin ℓ → Bool),
      (∑ y : Fin ℓ → V,
        (if ∃ j, b j ∧ F xbar j ≠ F (fun j => if b j then xbar j else y j) j then (1 : ℝ) else 0)) = 0 := by
    intro xbar b
    apply Finset.sum_eq_zero
    intro y _
    have hcond : ¬ ∃ j, b j ∧ F xbar j ≠ F (fun j => if b j then xbar j else y j) j := by
      rintro ⟨j, hbj, hne⟩
      apply hne
      have hxbar := congrFun (hagree xbar) j
      have hxbar' := congrFun (hagree (fun j => if b j then xbar j else y j)) j
      rw [hxbar, hxbar']
      simp [hbj]
    simp [hcond]
  unfold consistencyRejectProb
  simp only [hinner, mul_zero, Finset.sum_const_zero]

/-! ## Bridging the two sampling models (Figure 3's coins vs. Definition A.3's kernel)

`consistencyRejectProb` (and the auxiliary test `T'` of
`PCP.DinurReingold.Aggregation.TestPrime`) builds `x̄'` from `x̄` by drawing an independent
`α`-biased coin `b j` per coordinate together with a uniform "filler" tuple `y`, setting
`x̄'_j = if b j then x̄_j else y_j`. `PCP.DinurReingold.Aggregation.Markov` instead describes
the *same* step as an explicit product transition kernel `Gkernel` (Definition A.3), whose spectral
analysis (Proposition A.4) is what Appendix A uses.

`sum_coinAt_filler_eq_Gstep` below proves the two descriptions agree: integrating out `b` and `y`
in the coin-plus-filler model reproduces `Gkernel` on the nose. -/

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- **Product-space marginalisation.** Let each coordinate `j` carry a weight `μ j` on a finite
"local randomness" type `σ` and a readout map `φ j : σ → V`. Summing a function of the readout
tuple against the product weight is the same as summing it against the *marginal* kernels
`v ↦ ∑_{t : φ j t = v} μ j t`.

This is the only combinatorial content of the coin-plus-filler ↔ transition-kernel identification
below: there `σ = Bool × V` (a coin and a filler value), and the marginal kernels come out to be
exactly Definition A.3's `stepKernel`. -/
theorem sum_pi_pushforward {σ : Type} [Fintype σ] {ℓ : ℕ}
    (μ : Fin ℓ → σ → ℝ) (φ : Fin ℓ → σ → V) (g : (Fin ℓ → V) → ℝ) :
    (∑ s : Fin ℓ → σ, (∏ j, μ j (s j)) * g fun j => φ j (s j))
      = ∑ u : Fin ℓ → V,
          (∏ j, ∑ t ∈ Finset.univ.filter fun t => φ j t = u j, μ j t) * g u := by
  rw [← Finset.sum_fiberwise Finset.univ (fun s : Fin ℓ → σ => fun j => φ j (s j))
    (fun s => (∏ j, μ j (s j)) * g fun j => φ j (s j))]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hfib : (Finset.univ.filter fun s : Fin ℓ → σ => (fun j => φ j (s j)) = u)
      = Fintype.piFinset fun j => Finset.univ.filter fun t => φ j t = u j := by
    ext s
    simp [Fintype.mem_piFinset, funext_iff]
  have hrepl : ∀ s ∈ Finset.univ.filter fun s : Fin ℓ → σ => (fun j => φ j (s j)) = u,
      (∏ j, μ j (s j)) * g (fun j => φ j (s j)) = (∏ j, μ j (s j)) * g u := by
    intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl hrepl, ← Finset.sum_mul, hfib, ← Finset.prod_univ_sum]

omit [Fintype A] [DecidableEq A] [Nonempty A] [DecidableEq V] in
/-- Splitting a sum over "one coin plus one filler value per coordinate" into the pair of a coin
pattern and a filler tuple. -/
theorem sum_pi_prod_split {ℓ : ℕ} (H : (Fin ℓ → Bool) → (Fin ℓ → V) → ℝ) :
    (∑ b : Fin ℓ → Bool, ∑ y : Fin ℓ → V, H b y)
      = ∑ s : Fin ℓ → Bool × V, H (fun j => (s j).1) (fun j => (s j).2) := by
  have h : (∑ s : Fin ℓ → Bool × V, H (fun j => (s j).1) (fun j => (s j).2))
      = ∑ p : (Fin ℓ → Bool) × (Fin ℓ → V), H p.1 p.2 :=
    Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin ℓ) (fun _ => Bool) (fun _ => V))
      _ _ (fun _ => rfl)
  rw [h, Fintype.sum_prod_type]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- The marginal of "coin then filler" at a coordinate `j ≠ i`: keeping `c` with probability `α`
and resampling uniformly otherwise is exactly Definition A.3's one-coordinate kernel. -/
theorem marginal_step (α : ℝ) [Nonempty V] (c v : V) :
    (∑ t ∈ Finset.univ.filter fun t : Bool × V => (if t.1 then c else t.2) = v,
        (if t.1 then α else (1 - α)) * (1 / (Fintype.card V : ℝ)))
      = stepKernel α c v := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp [stepKernel, Finset.sum_ite_eq']
  by_cases h : c = v
  · rw [ite_eq_left h, ite_eq_left h.symm]
    field_simp
  · rw [ite_eq_right h, ite_eq_right fun hc : v = c => h hc.symm]
    field_simp

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- The marginal at the *forced* coordinate `i`: `T'` keeps `x̄'_i = x̄_i = x` with probability
one, so the marginal kernel there is the identity. -/
theorem marginal_forced [Nonempty V] (c v : V) :
    (∑ t ∈ Finset.univ.filter fun t : Bool × V => (if t.1 then c else t.2) = v,
        (if t.1 then (1 : ℝ) else 0) * (1 / (Fintype.card V : ℝ)))
      = if v = c then 1 else 0 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp
  by_cases h : c = v
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun hc : v = c => h hc.symm]

omit [Fintype A] [DecidableEq A] [Nonempty A] [DecidableEq V] in
/-- The per-coordinate weight of `T'`'s coin pattern, times the uniform filler weight, factors as
a product over coordinates. -/
theorem prod_coinAt_filler_weight (α : ℝ) {ℓ : ℕ} (i : Fin ℓ) (b : Fin ℓ → Bool) :
    (∏ j, ((if j = i then (if b j then (1 : ℝ) else 0) else (if b j then α else (1 - α))) *
        (1 / (Fintype.card V : ℝ))))
      = (∏ j, if j = i then (if b j then (1 : ℝ) else 0) else (if b j then α else (1 - α))) *
          (1 / (Fintype.card (Fin ℓ → V) : ℝ)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, div_pow, one_pow]
  push_cast
  ring

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- A sum over `V_{x,i}` written as a sum over all tuples, cut down by an indicator. -/
theorem sum_Vxi_eq_sum_ite {ℓ : ℕ} {i : Fin ℓ} {x : V} (F : (Fin ℓ → V) → ℝ) :
    (∑ xb' : Vxi V ℓ i x, F xb'.1) = ∑ u : Fin ℓ → V, (if u i = x then F u else 0) := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun u => by simp) F).symm

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- **Coin-plus-filler sampling is one step of `G_{x,i}`.** For a state `xb` of the chain `G_{x,i}`
(Definition A.3), averaging a function `g` of the next state over Figure 3's coin-plus-filler
sampling — with the `i`-th coin forced to "keep" (which is what the auxiliary test `T'` of Appendix
A does; the `i`-th factor of the weight is `if b i then 1 else 0`) — agrees with averaging `g`
against the transition kernel `Gkernel` (Definition A.3). -/
theorem sum_coinAt_filler_eq_Gkernel {ℓ : ℕ} (α : ℝ) {i : Fin ℓ} {x : V}
    (xb : Vxi V ℓ i x) (g : (Fin ℓ → V) → ℝ) :
    (∑ b : Fin ℓ → Bool,
        (∏ j, if j = i then (if b j then (1 : ℝ) else 0) else (if b j then α else (1 - α))) *
          ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
            ∑ y : Fin ℓ → V, g fun j => if b j then xb.1 j else y j))
      = ∑ xb' : Vxi V ℓ i x, Gkernel α xb xb' * g xb'.1 := by
  have hne : Nonempty V := ⟨xb.1 i⟩
  -- Step 1: flatten the coin sum and the filler sum into one sum over `Fin ℓ → Bool × V`.
  have hstep1 :
      (∑ b : Fin ℓ → Bool,
          (∏ j, if j = i then (if b j then (1 : ℝ) else 0) else (if b j then α else (1 - α))) *
            ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
              ∑ y : Fin ℓ → V, g fun j => if b j then xb.1 j else y j))
        = ∑ s : Fin ℓ → Bool × V,
            (∏ j, ((if j = i then (if (s j).1 then (1 : ℝ) else 0)
                else (if (s j).1 then α else (1 - α))) * (1 / (Fintype.card V : ℝ)))) *
              g (fun j => if (s j).1 then xb.1 j else (s j).2) := by
    rw [← sum_pi_prod_split fun b y =>
      (∏ j, ((if j = i then (if b j then (1 : ℝ) else 0) else (if b j then α else (1 - α))) *
          (1 / (Fintype.card V : ℝ)))) * g (fun j => if b j then xb.1 j else y j)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [prod_coinAt_filler_weight (V := V) α i b, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  -- Step 2: marginalise the per-coordinate randomness.
  have hstep2 := sum_pi_pushforward (V := V) (σ := Bool × V)
    (fun j t => (if j = i then (if t.1 then (1 : ℝ) else 0) else (if t.1 then α else (1 - α))) *
      (1 / (Fintype.card V : ℝ)))
    (fun j t => if t.1 then xb.1 j else t.2) g
  -- Step 3: identify the marginal kernels with Definition A.3's `stepKernel`.
  have hK : ∀ (j : Fin ℓ) (v : V),
      (∑ t ∈ Finset.univ.filter fun t : Bool × V => (if t.1 then xb.1 j else t.2) = v,
          ((if j = i then (if t.1 then (1 : ℝ) else 0) else (if t.1 then α else (1 - α))) *
            (1 / (Fintype.card V : ℝ))))
        = if j = i then (if v = x then (1 : ℝ) else 0) else stepKernel α (xb.1 j) v := by
    intro j v
    rcases eq_or_ne j i with hj | hj
    · have hxj : xb.1 j = x := by rw [hj]; exact xb.2
      simp only [ite_eq_left hj, hxj]
      exact marginal_forced (V := V) x v
    · simp only [ite_eq_right hj]
      exact marginal_step (V := V) α (xb.1 j) v
  -- Step 4: the resulting product kernel is `Gkernel`, cut down to `V_{x,i}`.
  have hprod : ∀ u : Fin ℓ → V,
      (∏ j, if j = i then (if u j = x then (1 : ℝ) else 0) else stepKernel α (xb.1 j) (u j))
        = (if u i = x then (1 : ℝ) else 0) *
            ∏ j ∈ Finset.univ.erase i, stepKernel α (xb.1 j) (u j) := by
    intro u
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if j = i then (if u j = x then (1 : ℝ) else 0) else stepKernel α (xb.1 j) (u j))
      (Finset.mem_univ i), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
  -- Step 5: the right-hand side, in the same "indicator" shape.
  have hRHS : (∑ xb' : Vxi V ℓ i x, Gkernel α xb xb' * g xb'.1)
      = ∑ u : Fin ℓ → V, (if u i = x then
          (∏ j ∈ Finset.univ.erase i, stepKernel α (xb.1 j) (u j)) * g u else 0) := by
    rw [← sum_Vxi_eq_sum_ite (V := V) (i := i) (x := x)
      fun u => (∏ j ∈ Finset.univ.erase i, stepKernel α (xb.1 j) (u j)) * g u]
    rfl
  rw [hstep1, hstep2, hRHS]
  simp only [hK, hprod]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u i = x
  · rw [ite_eq_left hu, ite_eq_left hu, one_mul]
  · rw [ite_eq_right hu, ite_eq_right hu, zero_mul, zero_mul]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- `sum_coinAt_filler_eq_Gkernel` restated through the averaging operator `Gstep`, the
form in which Proposition A.4's `L²` bound is stated. -/
theorem sum_coinAt_filler_eq_Gstep {ℓ : ℕ} (α : ℝ) {i : Fin ℓ} {x : V}
    (xb : Vxi V ℓ i x) (g : (Fin ℓ → V) → ℝ) :
    (∑ b : Fin ℓ → Bool,
        (∏ j, if j = i then (if b j then (1 : ℝ) else 0) else (if b j then α else (1 - α))) *
          ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
            ∑ y : Fin ℓ → V, g fun j => if b j then xb.1 j else y j))
      = Gstep α (fun xb' => g xb'.1) xb :=
  sum_coinAt_filler_eq_Gkernel α xb g

/-! ## Proposition A.12 for the chain `G_{x,i}`

`PCP.DinurReingold.Aggregation.Mixing` proves the skewed expander mixing lemma
(`skewedMixing_sum_le`) for an *abstract* operator `A0` satisfying additivity, stationarity of the
uniform vector, and an `L²` contraction bound on mean-zero vectors.  Here those three hypotheses
are discharged for the concrete chain of Definition A.3, using
Proposition A.4 (`Gstep_l2_le_of_sum_eq_zero`) and stochasticity (`Gstep_const`). -/

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem Gstep_add {ℓ : ℕ} {i : Fin ℓ} {x : V} (α : ℝ) (f h : Vxi V ℓ i x → ℝ) :
    Gstep α (f + h) = Gstep α f + Gstep α h := by
  funext xb
  simp only [Gstep, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- Definition A.3's one-coordinate kernel is symmetric, hence so is `Gkernel`: the chain
`G_{x,i}` is reversible with respect to the uniform distribution.  This is what lets the *same*
operator `Gstep` be read both as an averaging operator on functions and as the transition operator
on distributions, as Appendix A does. -/
theorem stepKernel_comm (α : ℝ) (a b : V) : stepKernel α a b = stepKernel α b a := by
  unfold stepKernel
  by_cases h : b = a
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right fun hc : a = b => h hc.symm]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem Gkernel_comm {ℓ : ℕ} {i : Fin ℓ} {x : V} (α : ℝ) (xb xb' : Vxi V ℓ i x) :
    Gkernel α xb xb' = Gkernel α xb' xb :=
  Finset.prod_congr rfl fun j _ => stepKernel_comm α (xb.1 j) (xb'.1 j)

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- `Gstep` preserves total mass: the chain is stochastic (and, being symmetric, doubly so). -/
theorem sum_Gstep {ℓ : ℕ} {i : Fin ℓ} {x : V} (α : ℝ) (P : Vxi V ℓ i x → ℝ) :
    (∑ xb, Gstep α P xb) = ∑ xb, P xb := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty (Vxi V ℓ i x) := ⟨fun xb => hV.elim (xb.1 i)⟩
    simp
  have hrow : ∀ xb' : Vxi V ℓ i x, (∑ xb, Gkernel α xb xb') = 1 := by
    intro xb'
    have h := congrFun (Gstep_const (V := V) (ℓ := ℓ) (i := i) (x := x) α 1) xb'
    rw [Gstep] at h
    simp only [mul_one] at h
    rw [Finset.sum_congr rfl fun xb _ => Gkernel_comm α xb xb']
    exact h
  calc (∑ xb, Gstep α P xb) = ∑ xb, ∑ xb', Gkernel α xb xb' * P xb' := rfl
    _ = ∑ xb', ∑ xb, Gkernel α xb xb' * P xb' := Finset.sum_comm
    _ = ∑ xb', P xb' := Finset.sum_congr rfl fun xb' _ => by
        rw [← Finset.sum_mul, hrow xb', one_mul]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- **Proposition A.12 for the chain of Definition A.3.** Instantiating
`sum_le_three_quarters` at `A0 = Gstep α` and `lam = α`: if `S` occupies at most
half of `V_{x,i}` (Proposition A.10) and the initial distribution `P` is spread out enough
(Proposition A.11), then one step of `G_{x,i}` from `P` stays inside `S` with probability at most
`3/4`. -/
theorem Gstep_sum_le_three_quarters {ℓ : ℕ} {i : Fin ℓ} {x : V} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {S : Finset (Vxi V ℓ i x)} {P : Vxi V ℓ i x → ℝ} (hP1 : ∑ z, P z = 1)
    (hA10 : (S.card : ℝ) / (Fintype.card (Vxi V ℓ i x) : ℝ) ≤ 1 / 2)
    (hA11 : ∑ z, (P z) ^ 2 ≤ 1 / (16 * (S.card : ℝ) * α ^ 2)) :
    ∑ z ∈ S, Gstep α P z ≤ 3 / 4 := by
  have hV0 : Nonempty (Vxi V ℓ i x) := by
    rw [← Fintype.card_pos_iff]
    exact_mod_cast card_pos_of_sum_eq_one hP1
  have : Nonempty V := ⟨(Classical.arbitrary (Vxi V ℓ i x)).1 i⟩
  refine sum_le_three_quarters hα0 hP1 (Gstep_add α) ?_ ?_ hA10 hA11
  · exact Gstep_const α _
  · intro g hg
    simpa [l2Norm, l2sq] using Gstep_l2_le_of_sum_eq_zero α hα0.le hα1 g hg

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- The complementary form used by Lemma A.9: at least a quarter of the mass leaves `S` after one
step of `G_{x,i}`.  Combined with Proposition A.7's `Pr[B] < 2/9`, this is Appendix A's
`1/4 - 2/9 > 0`. -/
theorem Gstep_one_quarter_le_sum_compl {ℓ : ℕ} {i : Fin ℓ} {x : V} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {S : Finset (Vxi V ℓ i x)} {P : Vxi V ℓ i x → ℝ} (hP1 : ∑ z, P z = 1)
    (hA10 : (S.card : ℝ) / (Fintype.card (Vxi V ℓ i x) : ℝ) ≤ 1 / 2)
    (hA11 : ∑ z, (P z) ^ 2 ≤ 1 / (16 * (S.card : ℝ) * α ^ 2)) :
    1 / 4 ≤ ∑ z ∈ Sᶜ, Gstep α P z := by
  have hsum : ∑ z ∈ S, Gstep α P z + ∑ z ∈ Sᶜ, Gstep α P z = 1 := by
    rw [Finset.sum_add_sum_compl S (Gstep α P), sum_Gstep α P, hP1]
  have hle := Gstep_sum_le_three_quarters hα0 hα1 hP1 hA10 hA11
  linarith

/-! ## Rotation consistency and Proposition A.10

The paper assumes throughout §4.3 (and again just before Proposition A.2) that the table `F` is
*rotation consistent*: if `x̄'` is a cyclic shift of `x̄`, then `F(x̄')` is the corresponding shift
of `F(x̄)`.  In the intended application this is free (§4.3's footnote 6: index the table by
*subsets* of size at most `ℓ` rather than by ordered tuples); in general it is obtained by
Proposition A.2's reduction, which is *not* formalized here — see the closing note of this file
and `PCP.DinurReingold.Aggregation.Rotation`.

Rotation consistency is exactly what Proposition A.10 needs: `pluralityScore` (Definition 4.9)
counts pairs `(j, z̄)` over *all* coordinates `j`, and rotation consistency says every coordinate
contributes the same count, so the global plurality statement descends to the single fixed
coordinate `i₀` that Appendix A works with. -/

/-- The cyclic shift of an `ℓ`-tuple: `(rotate s x̄)_j = x̄_{j+s}` (indices mod `ℓ`). -/
def rotate (s : Fin ℓ) (xbar : Fin ℓ → V) : Fin ℓ → V := fun j => xbar (j + s)

variable (ℓ) in
/-- **Rotation consistency** of a table `F : X̄ → Σ^ℓ` (Dinur–Reingold §4.3; restated in
Appendix A before Proposition A.2): shifting the argument cyclically shifts the value. -/
def RotationConsistent (F : (Fin ℓ → V) → Fin ℓ → A) : Prop :=
  ∀ (s : Fin ℓ) (xbar : Fin ℓ → V) (j : Fin ℓ), F (rotate s xbar) j = F xbar (j + s)

omit [Fintype A] [Nonempty A] [Fintype V] [DecidableEq V] in
/-- Rotating by `s` and then by `t` is rotating by `s + t` (note the order: `rotate` acts on the
argument, so it is an anti-action, and `Fin ℓ` is commutative). -/
theorem rotate_rotate [NeZero ℓ] (s t : Fin ℓ) (xbar : Fin ℓ → V) :
    rotate t (rotate s xbar) = rotate (s + t) xbar := by
  funext j
  show xbar (j + t + s) = xbar (j + (s + t))
  congr 1
  rw [add_assoc, add_comm t s]

omit [Fintype A] [Nonempty A] [Fintype V] [DecidableEq V] in
theorem rotate_zero [NeZero ℓ] (xbar : Fin ℓ → V) : rotate 0 xbar = xbar := by
  funext j
  show xbar (j + 0) = xbar j
  rw [add_zero]

omit [Nonempty A] [Fintype A] in
/-- For a rotation-consistent `F`, the number of tuples with `z̄_j = x` and `F(z̄)_j = a` is the
same for every coordinate `j`. This is the "it is easy to verify" step of Proposition A.10's
proof. -/
theorem card_coordSlice_eq [NeZero ℓ] {F : (Fin ℓ → V) → Fin ℓ → A}
    (hF : RotationConsistent ℓ F) (x : V) (a : A) (j j' : Fin ℓ) :
    (Finset.univ.filter fun z : Fin ℓ → V => z j = x ∧ F z j = a).card
      = (Finset.univ.filter fun z : Fin ℓ → V => z j' = x ∧ F z j' = a).card := by
  refine Finset.card_nbij' (rotate (j - j')) (rotate (j' - j)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨-, hz1, hz2⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · show z (j' + (j - j')) = x
      rw [add_sub_cancel]
      exact hz1
    · rw [hF (j - j') z j', add_sub_cancel]
      exact hz2
  · intro z hz
    obtain ⟨-, hz1, hz2⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · show z (j + (j' - j)) = x
      rw [add_sub_cancel]
      exact hz1
    · rw [hF (j' - j) z j, add_sub_cancel]
      exact hz2
  · intro z _
    rw [rotate_rotate, sub_add_sub_cancel, sub_self]
    exact rotate_zero z
  · intro z _
    rw [rotate_rotate, sub_add_sub_cancel, sub_self]
    exact rotate_zero z

omit [Nonempty A] [Fintype A] in
/-- Definition 4.9's `pluralityScore` splits as `ℓ` copies of the single-coordinate count, when
`F` is rotation consistent. -/
theorem pluralityScore_eq_mul [NeZero ℓ] {F : (Fin ℓ → V) → Fin ℓ → A}
    (hF : RotationConsistent ℓ F) (x : V) (a : A) (i₀ : Fin ℓ) :
    pluralityScore ℓ F x a
      = ℓ * (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x ∧ F z i₀ = a).card := by
  unfold pluralityScore
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin ℓ,
      (∑ z : Fin ℓ → V, if z j = x ∧ F z j = a then 1 else 0)
        = (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x ∧ F z i₀ = a).card := by
    intro j
    rw [← Finset.card_filter]
    exact card_coordSlice_eq hF x a j i₀
  rw [Finset.sum_congr rfl fun j _ => hinner j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

omit [Nonempty A] in
/-- Summing the single-coordinate counts over all values `a` recovers the whole slice
`V_{x,i₀}`. -/
theorem sum_card_coordSlice (F : (Fin ℓ → V) → Fin ℓ → A) (x : V) (i₀ : Fin ℓ) :
    (∑ a : A, (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x ∧ F z i₀ = a).card)
      = (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x).card := by
  classical
  rw [Finset.card_filter]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z i₀ = x
  · simp only [hz, true_and, ite_true]
    rw [Finset.sum_ite_eq Finset.univ (F z i₀) fun _ => 1]
    simp
  · simp [hz]

/-- **Proposition A.10** (Dinur–Reingold, Appendix A). If `a` is not the plurality value of `x₀`
then the set `S_a = {z̄ ∈ V_{x₀,i₀} | F(z̄)_{i₀} = a}` occupies at most half of `V_{x₀,i₀}`.

The proof is the paper's: rotation consistency makes `pluralityScore` (which counts over *all*
coordinates) proportional to the single-coordinate count at `i₀`, so `plurality`'s maximality
transfers to `i₀`; since the single-coordinate counts sum to `|V_{x₀,i₀}|` over all values, a
non-maximal one is at most half of the total. -/
theorem two_mul_card_coordSlice_le [NeZero ℓ] {F : (Fin ℓ → V) → Fin ℓ → A}
    (hF : RotationConsistent ℓ F) (i₀ : Fin ℓ) (x₀ : V) (a : A) (ha : a ≠ plurality ℓ F x₀) :
    2 * (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀ ∧ F z i₀ = a).card
      ≤ (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀).card := by
  classical
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  -- maximality of the plurality value, transferred to the single coordinate `i₀`
  have hmax : (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀ ∧ F z i₀ = a).card
      ≤ (Finset.univ.filter fun z : Fin ℓ → V =>
          z i₀ = x₀ ∧ F z i₀ = plurality ℓ F x₀).card := by
    have h := pluralityScore_le_plurality ℓ F x₀ a
    rw [pluralityScore_eq_mul hF x₀ a i₀, pluralityScore_eq_mul hF x₀ _ i₀] at h
    exact Nat.le_of_mul_le_mul_left h hℓ
  -- two distinct values already account for `N a + N (plurality)`
  have hpair : (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀ ∧ F z i₀ = a).card
        + (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀ ∧ F z i₀ = plurality ℓ F x₀).card
      ≤ ∑ a' : A, (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀ ∧ F z i₀ = a').card := by
    have hsub : ({a, plurality ℓ F x₀} : Finset A) ⊆ Finset.univ := Finset.subset_univ _
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      (f := fun a' => (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀ ∧ F z i₀ = a').card)
    rwa [Finset.sum_pair ha] at h2
  rw [← sum_card_coordSlice F x₀ i₀]
  omega

/-- Proposition A.10, transported to the subtype `V_{x₀,i₀}` used by `Gstep` and by
Proposition A.12 (`Gstep_sum_le_three_quarters`). -/
theorem card_sliceSet_div_le_half [NeZero ℓ] {F : (Fin ℓ → V) → Fin ℓ → A}
    (hF : RotationConsistent ℓ F) (i₀ : Fin ℓ) (x₀ : V) (a : A) (ha : a ≠ plurality ℓ F x₀) :
    (((Finset.univ.filter fun z : Vxi V ℓ i₀ x₀ => F z.1 i₀ = a).card : ℝ))
        / (Fintype.card (Vxi V ℓ i₀ x₀) : ℝ) ≤ 1 / 2 := by
  classical
  have hnum : (Finset.univ.filter fun z : Vxi V ℓ i₀ x₀ => F z.1 i₀ = a).card
      = (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀ ∧ F z i₀ = a).card := by
    rw [← Fintype.card_subtype (fun z : Vxi V ℓ i₀ x₀ => F z.1 i₀ = a),
      ← Fintype.card_subtype (fun z : Fin ℓ → V => z i₀ = x₀ ∧ F z i₀ = a)]
    exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun z : Fin ℓ → V => z i₀ = x₀) (fun z => F z i₀ = a))
  have hden : Fintype.card (Vxi V ℓ i₀ x₀)
      = (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀).card :=
    Fintype.card_subtype _
  have hle := two_mul_card_coordSlice_le hF i₀ x₀ a ha
  rw [hnum, hden]
  rcases Nat.eq_zero_or_pos (Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀).card with h0 | hpos
  · rw [h0]
    simp
  · rw [div_le_div_iff₀ (by exact_mod_cast hpos) (by norm_num)]
    have : (2 : ℝ) * ((Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀ ∧ F z i₀ = a).card : ℝ)
        ≤ ((Finset.univ.filter fun z : Fin ℓ → V => z i₀ = x₀).card : ℝ) := by
      exact_mod_cast hle
    linarith

/-! ## The conditional distribution `P_a` and Proposition A.11

Appendix A's Lemma A.9 fixes a coordinate `i₀` and a point `x₀`, works on `V₀ = V_{x₀,i₀}`, and
conditions the mental-experiment test `T'` on the event `E_{x₀,i₀,a}` ("`T'` selects `i = i₀`, and
the tuple `x̄` it drew satisfies `x̄_{i₀} = x₀` and `F(x̄)_{i₀} = a`").  Bayes' rule turns the
resulting conditional law of `x̄` into the *explicit* formula

`P_a(z̄) = (1/k(z̄)) / ∑_{z̄' ∈ S_a} (1/k(z̄'))`   for `z̄ ∈ S_a`, and `0` otherwise,

since `Pr[E | x̄ = z̄] = 1/k(z̄)` for `z̄ ∈ S_a` (and `0` otherwise) while `Pr[x̄ = z̄] = 1/|X̄|` is
constant and cancels.  `condDist` below *is* that formula, and Proposition A.11 is proved for it
outright.

What is **not** proved here (and cannot be, since `T'` is defined in
`PCP.DinurReingold.Aggregation.TestPrime`, which imports this module) is the identification of
`condDist` with `T'`'s conditional law; that is the Bayes' rule computation quoted above, and it
is part of the proof of Lemma A.9 in `PCP.DinurReingold.Aggregation.Assembly`. -/

/-- `k(x̄) = max {16/α, |wrong(x̄)|}` (step 2 of Appendix A's mental-experiment test `T'`).

This is literally the same expression as `PCP.DinurReingold.kFun` in
`PCP.DinurReingold.Aggregation.TestPrime`; that module imports this one, so the formula is
repeated here, and `PCP.DinurReingold.kFun_eq_kMax` records the equality (`rfl`). -/
def kMax (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar : Fin ℓ → V) : ℝ :=
  max (16 / α) ((wrongCoords F f xbar).card : ℝ)

omit [Fintype V] [Fintype A] [DecidableEq V] [Nonempty A] in
theorem kMax_pos {α : ℝ} (hα : 0 < α) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (xbar : Fin ℓ → V) : 0 < kMax α F f xbar :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

omit [Fintype V] [Fintype A] [DecidableEq V] [Nonempty A] in
/-- `1/k(z̄) ≤ α/16`, the first estimate in Proposition A.11's Bayes computation. -/
theorem one_div_kMax_le {α : ℝ} (hα : 0 < α) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (xbar : Fin ℓ → V) : 1 / kMax α F f xbar ≤ α / 16 := by
  have h16 : 16 / α ≤ kMax α F f xbar := le_max_left _ _
  have hpos : (0 : ℝ) < 16 / α := by positivity
  calc 1 / kMax α F f xbar ≤ 1 / (16 / α) := by
        exact one_div_le_one_div_of_le hpos h16
    _ = α / 16 := by field_simp

omit [Fintype V] [Fintype A] [DecidableEq V] [Nonempty A] in
/-- `k(z̄) ≤ ℓ`, the second estimate in Proposition A.11's Bayes computation. It needs the
parameter constraint `16/α ≤ ℓ` (satisfied by the paper's `α = ℓ^{-1/3}` once `ℓ ≥ 64`), since
`k(z̄)` is a maximum with `16/α`. -/
theorem kMax_le_card {α : ℝ} (hkl : 16 / α ≤ (ℓ : ℝ)) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (xbar : Fin ℓ → V) : kMax α F f xbar ≤ (ℓ : ℝ) := by
  refine max_le hkl ?_
  have : (wrongCoords F f xbar).card ≤ ℓ := by
    simpa using Finset.card_le_univ (wrongCoords F f xbar)
  exact_mod_cast this

omit [Fintype V] [Fintype A] [DecidableEq V] [Nonempty A] in
theorem one_div_card_le_one_div_kMax {α : ℝ} (hα : 0 < α) (hkl : 16 / α ≤ (ℓ : ℝ))
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar : Fin ℓ → V) :
    1 / (ℓ : ℝ) ≤ 1 / kMax α F f xbar :=
  one_div_le_one_div_of_le (kMax_pos hα F f xbar) (kMax_le_card hkl F f xbar)

/-- `S_a = {z̄ ∈ V_{x₀,i₀} | F(z̄)_{i₀} = a}` (Appendix A, proof of Lemma A.9). -/
def sliceSet (F : (Fin ℓ → V) → Fin ℓ → A) (i₀ : Fin ℓ) (x₀ : V) (a : A) :
    Finset (Vxi V ℓ i₀ x₀) :=
  Finset.univ.filter fun z => F z.1 i₀ = a

/-- `sliceSet` is exactly the set Proposition A.10 bounds. -/
theorem card_sliceSet_div_le_half' [NeZero ℓ] {F : (Fin ℓ → V) → Fin ℓ → A}
    (hF : RotationConsistent ℓ F) (i₀ : Fin ℓ) (x₀ : V) (a : A) (ha : a ≠ plurality ℓ F x₀) :
    ((sliceSet F i₀ x₀ a).card : ℝ) / (Fintype.card (Vxi V ℓ i₀ x₀) : ℝ) ≤ 1 / 2 :=
  card_sliceSet_div_le_half hF i₀ x₀ a ha

/-- `P_a`, the distribution that Appendix A's Bayes' rule computation produces for the law of `x̄`
conditioned on the event `E_{x₀,i₀,a}`: on `S_a` it is proportional to `1/k(z̄)`, and `0`
elsewhere. -/
def condDist (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (i₀ : Fin ℓ) (x₀ : V) (a : A) :
    Vxi V ℓ i₀ x₀ → ℝ :=
  fun z => (if z ∈ sliceSet F i₀ x₀ a then 1 / kMax α F f z.1 else 0) /
    (∑ z' ∈ sliceSet F i₀ x₀ a, 1 / kMax α F f z'.1)

omit [Nonempty A] [Fintype A] in
/-- The normalising constant `Pr[E_{x₀,i₀,a}] · |X̄|` is at least `|S_a|/ℓ`, because `k(z̄) ≤ ℓ`
always. -/
theorem card_div_le_sum_one_div_kMax {α : ℝ} (hα : 0 < α) (hkl : 16 / α ≤ (ℓ : ℝ))
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (i₀ : Fin ℓ) (x₀ : V) (a : A) :
    ((sliceSet F i₀ x₀ a).card : ℝ) / (ℓ : ℝ)
      ≤ ∑ z' ∈ sliceSet F i₀ x₀ a, 1 / kMax α F f z'.1 := by
  have h := Finset.sum_le_sum (s := sliceSet F i₀ x₀ a)
    (f := fun _ : Vxi V ℓ i₀ x₀ => 1 / (ℓ : ℝ))
    (g := fun z' => 1 / kMax α F f z'.1)
    fun z' _ => one_div_card_le_one_div_kMax hα hkl F f z'.1
  rwa [Finset.sum_const, nsmul_eq_mul, mul_one_div] at h

omit [Nonempty A] [Fintype A] in
theorem sum_one_div_kMax_pos {α : ℝ} (hα : 0 < α) (_hkl : 16 / α ≤ (ℓ : ℝ))
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (i₀ : Fin ℓ) (x₀ : V) (a : A)
    (hS : (sliceSet F i₀ x₀ a).Nonempty) :
    0 < ∑ z' ∈ sliceSet F i₀ x₀ a, 1 / kMax α F f z'.1 := by
  refine Finset.sum_pos (fun z' _ => ?_) hS
  exact one_div_pos.mpr (kMax_pos hα F f z'.1)

omit [Nonempty A] [Fintype A] in
theorem condDist_nonneg {α : ℝ} (hα : 0 < α) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (i₀ : Fin ℓ) (x₀ : V) (a : A) (z : Vxi V ℓ i₀ x₀) : 0 ≤ condDist α F f i₀ x₀ a z := by
  refine div_nonneg ?_ (Finset.sum_nonneg fun z' _ => ?_)
  · split
    · exact le_of_lt (one_div_pos.mpr (kMax_pos hα F f z.1))
    · exact le_rfl
  · exact le_of_lt (one_div_pos.mpr (kMax_pos hα F f z'.1))

omit [Nonempty A] [Fintype A] in
theorem sum_condDist {α : ℝ} (hα : 0 < α) (hkl : 16 / α ≤ (ℓ : ℝ))
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (i₀ : Fin ℓ) (x₀ : V) (a : A)
    (hS : (sliceSet F i₀ x₀ a).Nonempty) :
    ∑ z, condDist α F f i₀ x₀ a z = 1 := by
  have hD := sum_one_div_kMax_pos hα hkl F f i₀ x₀ a hS
  unfold condDist
  rw [← Finset.sum_div]
  rw [show (∑ z : Vxi V ℓ i₀ x₀,
      (if z ∈ sliceSet F i₀ x₀ a then 1 / kMax α F f z.1 else 0))
      = ∑ z' ∈ sliceSet F i₀ x₀ a, 1 / kMax α F f z'.1 by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by simp [sliceSet]) fun _ _ => rfl]
  exact div_self (ne_of_gt hD)

omit [Nonempty A] [Fintype A] in
/-- **Proposition A.11** (the pointwise bound). `P_a` is "uniform enough": its largest atom is at
most `αℓ/(16 |S_a|)`.  This is the paper's Bayes' rule estimate, combining `1/k(z̄) ≤ α/16` with
`Pr[E] ≥ |S_a|/(|X̄| ℓ)`. -/
theorem condDist_le {α : ℝ} (hα : 0 < α) (hkl : 16 / α ≤ (ℓ : ℝ))
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (i₀ : Fin ℓ) (x₀ : V) (a : A)
    (hS : (sliceSet F i₀ x₀ a).Nonempty) (z : Vxi V ℓ i₀ x₀) :
    condDist α F f i₀ x₀ a z ≤ α * (ℓ : ℝ) / (16 * ((sliceSet F i₀ x₀ a).card : ℝ)) := by
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le (by positivity) hkl
  have hcard : (0 : ℝ) < ((sliceSet F i₀ x₀ a).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hS
  have hD := sum_one_div_kMax_pos hα hkl F f i₀ x₀ a hS
  have hnum : (if z ∈ sliceSet F i₀ x₀ a then 1 / kMax α F f z.1 else 0) ≤ α / 16 := by
    split
    · exact one_div_kMax_le hα F f z.1
    · positivity
  have hden := card_div_le_sum_one_div_kMax hα hkl F f i₀ x₀ a
  unfold condDist
  rw [div_le_iff₀ hD]
  calc (if z ∈ sliceSet F i₀ x₀ a then 1 / kMax α F f z.1 else 0) ≤ α / 16 := hnum
    _ = (α * (ℓ : ℝ) / (16 * ((sliceSet F i₀ x₀ a).card : ℝ))) *
          (((sliceSet F i₀ x₀ a).card : ℝ) / (ℓ : ℝ)) := by
        field_simp
    _ ≤ (α * (ℓ : ℝ) / (16 * ((sliceSet F i₀ x₀ a).card : ℝ))) *
          (∑ z' ∈ sliceSet F i₀ x₀ a, 1 / kMax α F f z'.1) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

omit [Nonempty A] in
/-- The parameter arithmetic behind Proposition A.11's final form: with the paper's
`α = ℓ^{-1/3}` (i.e. `α³ℓ ≤ 1`), the pointwise bound `αℓ/(16|S_a|)` is at most
`1/(16 |S_a| α²)` — which is exactly the shape of the hypothesis of
`sum_le_three_quarters`. -/
theorem alpha_card_bound {α : ℝ} (hα : 0 < α) (hαl : α ^ 3 * (ℓ : ℝ) ≤ 1) {c : ℝ} (hc : 0 < c) :
    α * (ℓ : ℝ) / (16 * c) ≤ 1 / (16 * c * α ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hαl, hc.le, sq_nonneg α, mul_pos hc (mul_pos hα hα)]

omit [Nonempty A] [Fintype A] in
/-- **Proposition A.11** (Dinur–Reingold, Appendix A), in the `‖P_a‖₂²` form used by
Proposition A.12: `‖P_a‖₂² ≤ 1/(16 |S_a| λ²)` with `λ = α` (Proposition A.4).

The two parameter constraints are the paper's own: `16/α ≤ ℓ` makes `k(z̄) ≤ ℓ` (used for
`Pr[E] ≥ |S_a|/(|X̄| ℓ)`), and `α³ℓ ≤ 1` is `α = ℓ^{-1/3}`. -/
theorem sum_sq_condDist_le {α : ℝ} (hα : 0 < α) (hkl : 16 / α ≤ (ℓ : ℝ))
    (hαl : α ^ 3 * (ℓ : ℝ) ≤ 1) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (i₀ : Fin ℓ) (x₀ : V)
    (a : A) (hS : (sliceSet F i₀ x₀ a).Nonempty) :
    ∑ z, (condDist α F f i₀ x₀ a z) ^ 2
      ≤ 1 / (16 * ((sliceSet F i₀ x₀ a).card : ℝ) * α ^ 2) := by
  have hcard : (0 : ℝ) < ((sliceSet F i₀ x₀ a).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hS
  refine le_trans (sum_sq_le_of_sum_eq_one (condDist_nonneg hα F f i₀ x₀ a)
    (sum_condDist hα hkl F f i₀ x₀ a hS) (condDist_le hα hkl F f i₀ x₀ a hS)) ?_
  exact alpha_card_bound hα hαl hcard

omit [Fintype V] [Fintype A] [DecidableEq V] [Nonempty A] in
/-- `T'` selects *some* index `i ≠ 0` with probability `|wrong(x̄)|/k(x̄)`: each `i ∈ wrong(x̄)` is
selected with probability `1/k(x̄)` (step 2 of `T'`). -/
theorem sum_one_div_kMax_over_wrong (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (xbar : Fin ℓ → V) :
    (∑ _i ∈ wrongCoords F f xbar, 1 / kMax α F f xbar)
      = ((wrongCoords F f xbar).card : ℝ) / kMax α F f xbar := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

omit [Fintype V] [Fintype A] [DecidableEq V] [Nonempty A] in
/-- **The `1/16` of Lemma A.9's first display.** For a *bad* tuple (`|wrong(x̄)| > 1/α`), the
probability that `T'` selects `i ≠ 0` is at least `1/16`:
`|wrong(x̄)|/k(x̄) = |wrong(x̄)|/max(|wrong(x̄)|, 16/α) ≥ 1/16`.

Summed over the bad tuples (a `γ`-fraction of all tuples) this is Lemma A.9's
`Pr[i ≠ 0] ≥ γ/16`. -/
theorem one_div_sixteen_le_card_wrong_div_kMax {α : ℝ} (hα : 0 < α)
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar : Fin ℓ → V)
    (hbad : IsBad F f (1 / α) xbar) :
    1 / 16 ≤ ((wrongCoords F f xbar).card : ℝ) / kMax α F f xbar := by
  have hk : 0 < kMax α F f xbar := kMax_pos hα F f xbar
  have hw : 1 / α < ((wrongCoords F f xbar).card : ℝ) := hbad
  have hwpos : (0 : ℝ) < ((wrongCoords F f xbar).card : ℝ) :=
    lt_trans (by positivity) hw
  rw [le_div_iff₀ hk]
  rcases max_cases (16 / α) ((wrongCoords F f xbar).card : ℝ) with ⟨he, -⟩ | ⟨he, -⟩
  · rw [kMax, he, show (1 : ℝ) / 16 * (16 / α) = 1 / α by field_simp]
    linarith
  · rw [kMax, he]
    linarith

/-! ## Appendix A, Equation (4)

Everything Appendix A needs about a *single* conditioning event `E_{x₀,i₀,a}` is now available:
Proposition A.10 (`card_sliceSet_div_le_half`), Proposition A.11 (`sum_sq_condDist_le`),
Proposition A.4 (`Gstep_l2_le_of_sum_eq_zero`) and Proposition A.12
(`Gstep_one_quarter_le_sum_compl`).  Combining them gives the paper's Equation (4) outright. -/

/-- **Appendix A, Equation (4)** (`Pr[T' rejects ∣ E_{x₀,i₀,a}] ≥ 1/4`), for the chain `G_{x,i}`,
the set `S_a`, and the conditional distribution `P_a`.

`T'` rejects exactly when its step out of `x̄` (distributed as `P_a`) lands outside `S_a`, so this
says: at least a quarter of the mass of `A₀ P_a` leaves `S_a`.  Together with Proposition A.7
(`badEvent_prob_lt_two_ninths`, `Pr[B] < 2/9`) this is the paper's
`1/4 - 2/9 > 0`.

The parameter hypotheses are the paper's own `α = ℓ^{-1/3}` regime (`16/α ≤ ℓ` needs `ℓ ≥ 64`);
see `not_consistency_soundness_unconstrained` for why some such constraint is unavoidable. -/
theorem one_quarter_le_sum_compl_Gstep_condDist [NeZero ℓ] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hkl : 16 / α ≤ (ℓ : ℝ)) (hαl : α ^ 3 * (ℓ : ℝ) ≤ 1) {F : (Fin ℓ → V) → Fin ℓ → A}
    (hF : RotationConsistent ℓ F) (i₀ : Fin ℓ) (x₀ : V) (a : A) (ha : a ≠ plurality ℓ F x₀)
    (hS : (sliceSet F i₀ x₀ a).Nonempty) :
    1 / 4 ≤ ∑ z ∈ (sliceSet F i₀ x₀ a)ᶜ,
      Gstep α (condDist α F (plurality ℓ F) i₀ x₀ a) z :=
  Gstep_one_quarter_le_sum_compl hα0 hα1
    (sum_condDist hα0 hkl F (plurality ℓ F) i₀ x₀ a hS)
    (card_sliceSet_div_le_half hF i₀ x₀ a ha)
    (sum_sq_condDist_le hα0 hkl hαl F (plurality ℓ F) i₀ x₀ a hS)

omit [Fintype A] [Nonempty A] [DecidableEq V] in
/-- At `α = 1` the consistency test is vacuous: it always sets `x̄' = x̄`, so it never rejects.

This is why Theorem 4.10 *cannot* hold for an unconstrained `α ∈ (0,1]`: take `ℓ = 2`, `α = 1`,
`V = Fin 3`, `A = Fin 2` and `F(z̄) = (1,1)` if `z̄ = (0,0)` and `(0,0)` otherwise.  Then
`pluralityScore F 0 0 = 4 > 2 = pluralityScore F 0 1`, so `plurality F ≡ 0`, the tuple `(0,0)` has
`|wrong| = 2 > 1 = 1/α` and hence `badFraction = 1/9 > 0`, while the rejection probability is `0`
by this lemma.  The paper avoids this by fixing `α = ℓ^{-1/3}` (Figure 3), which is precisely the
regime isolated by the hypotheses `16/α ≤ ℓ` and `α³ℓ ≤ 1` below. -/
theorem consistencyRejectProb_one (F : (Fin ℓ → V) → Fin ℓ → A) :
    consistencyRejectProb 1 F = 0 := by
  unfold consistencyRejectProb
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun xbar _ => Finset.sum_eq_zero fun b _ => ?_)
  by_cases hb : ∀ j, b j = true
  · have hzero : ∀ y : Fin ℓ → V,
        (if ∃ j, b j ∧ F xbar j ≠ F (fun j => if b j then xbar j else y j) j then (1 : ℝ) else 0)
          = 0 := by
      intro y
      refine ite_eq_right ?_
      rintro ⟨j, -, hne⟩
      exact hne (by rw [show (fun j => if b j then xbar j else y j) = xbar from
        funext fun j => ite_eq_left (hb j)])
    simp only [hzero, Finset.sum_const_zero, mul_zero]
  · obtain ⟨j, hj⟩ := not_forall.mp hb
    have hbj : b j = false := by simpa using hj
    have hz : (∏ j, if b j then (1 : ℝ) else (1 - 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hbj])
    rw [hz, zero_mul]

/-! ### The unconstrained statement of Theorem 4.10 is false

The following is a fully formalized refutation of the statement of Theorem 4.10 with `α` left
free in `(0, 1]`.  It is what justifies the
parameter hypotheses `16/α ≤ ℓ`, `α³ℓ ≤ 1` (the paper's own `α = ℓ^{-1/3}`) carried by both
soundness statements below. -/

/-- The witness: `ℓ = 2`, `V = Fin 3`, `A = Fin 2`, and `F(z̄) = (1,1)` if `z̄ = (0,0)`, else
`(0,0)`. -/
def unconstrainedCounterexample : (Fin 2 → Fin 3) → Fin 2 → Fin 2 :=
  fun z _ => if z 0 = 0 ∧ z 1 = 0 then 1 else 0

/-- For every `x`, the value `0` strictly beats `1` in `pluralityScore`, so the plurality function
of the witness table is identically `0`. -/
theorem plurality_unconstrainedCounterexample (x : Fin 3) :
    plurality 2 unconstrainedCounterexample x = 0 := by
  have hlt : ∀ y : Fin 3, pluralityScore 2 unconstrainedCounterexample y 1
      < pluralityScore 2 unconstrainedCounterexample y 0 := by decide
  have hmax := pluralityScore_le_plurality 2 unconstrainedCounterexample x 0
  by_contra hne
  have h1 : plurality 2 unconstrainedCounterexample x = 1 := by omega
  rw [h1] at hmax
  exact absurd hmax (not_le.mpr (hlt x))

/-- The tuple `(0,0)` is bad at threshold `1/α = 1`: the witness table disagrees with the
plurality function on *both* coordinates. -/
theorem badFraction_unconstrainedCounterexample_pos :
    0 < badFraction unconstrainedCounterexample
      (plurality 2 unconstrainedCounterexample) (1 / 1) := by
  have hw : wrongCoords unconstrainedCounterexample (plurality 2 unconstrainedCounterexample)
      (fun _ => 0) = Finset.univ := by
    ext i
    simp [wrongCoords, unconstrainedCounterexample, plurality_unconstrainedCounterexample]
  have hbad : IsBad unconstrainedCounterexample (plurality 2 unconstrainedCounterexample) (1 / 1)
      (fun _ => 0) := by
    rw [IsBad, hw]
    norm_num
  have hmem : (fun _ => 0) ∈ Finset.univ.filter fun xbar : Fin 2 → Fin 3 =>
      IsBad unconstrainedCounterexample (plurality 2 unconstrainedCounterexample) (1 / 1) xbar :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
  have hcard : 0 < (Finset.univ.filter fun xbar : Fin 2 → Fin 3 =>
      IsBad unconstrainedCounterexample (plurality 2 unconstrainedCounterexample)
        (1 / 1) xbar).card :=
    Finset.card_pos.mpr ⟨_, hmem⟩
  have hden : 0 < Fintype.card (Fin 2 → Fin 3) := Fintype.card_pos
  rw [badFraction]
  exact div_pos (by exact_mod_cast hcard) (by exact_mod_cast hden)

/-- **Theorem 4.10's soundness is false without a constraint tying `α` to `ℓ`.** At `α = 1` the
test of Figure 3 never rejects (`consistencyRejectProb_one`), yet
`unconstrainedCounterexample` has a positive fraction of bad tuples at threshold `1/α = 1`.

This is why every soundness statement in this stack carries the paper's `α = ℓ^{-1/3}` regime
(`16/α ≤ ℓ` and `α³ℓ ≤ 1`) as explicit hypotheses. -/
theorem not_consistency_soundness_unconstrained :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Nonempty A]
        (ℓ : ℕ) (α : ℝ), 0 < α → α ≤ 1 →
        ∀ (F : (Fin ℓ → V) → Fin ℓ → A) (γ : ℝ), 0 < γ →
          γ < badFraction F (plurality ℓ F) (1 / α) →
          γ / c ≤ consistencyRejectProb α F := by
  rintro ⟨c, hc, h⟩
  set β : ℝ := badFraction unconstrainedCounterexample
    (plurality 2 unconstrainedCounterexample) (1 / 1) with hβ
  have hβpos : 0 < β := badFraction_unconstrainedCounterexample_pos
  have hmain := h (V := Fin 3) (A := Fin 2) 2 1 one_pos le_rfl unconstrainedCounterexample
    (β / 2) (by linarith) (by rw [hβ] at *; linarith)
  rw [consistencyRejectProb_one] at hmain
  have hpos : 0 < β / 2 / c := by positivity
  linarith

/-! ## The revised test of Proposition A.2 (Figure 3's caption) -/

/-- The rejection probability of the revised consistency test of Proposition A.2.

For a table `F` that is *not* rotation consistent, the paper's Appendix A does not analyze the
test of Figure 3 as stated; Proposition A.2 changes the test — "instead of querying for `F(x̄')`
it will query for the value of `F` on a random cyclic rotation of `x̄'`" — and proves soundness
for that *revised* test only.

Its acceptance predicate is re-indexed slightly compared to the informal description, purely to
avoid subtraction in `Fin ℓ` (which needs `NeZero ℓ` and would infect the *statement* of Theorem
4.10 with an instance argument): querying `F` at `rotate s x̄'` returns, in its `j`-th entry, what
a rotation-consistent table would report for `F(x̄')_{j+s}`.  So the `j`-th returned entry is
compared with `F(x̄)_{j+s}`, and `j` ranges over all of `Fin ℓ`; since `j ↦ j + s` is a bijection
this is the paper's event `∃ j ∈ J_T, F(x̄)_j ≠ F(rotate s x̄')_{j-s}`.

`revisedConsistencyRejectProb_eq_consistencyRejectProb` below confirms the calibration: for a
rotation-consistent `F` the two tests have *equal* rejection probability, so the revised test is a
strict generalization of Figure 3's, and Theorem 4.10 for the revised test
(`PCP.DinurReingold.consistency_soundness_revised`) subsumes
`consistency_soundness_rotationConsistent`. -/
def revisedConsistencyRejectProb (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) : ℝ :=
  (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
    ∑ xbar : Fin ℓ → V,
      ∑ b : Fin ℓ → Bool,
        (∏ j, if b j then α else (1 - α)) *
          ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
            ∑ y : Fin ℓ → V,
              (1 / (ℓ : ℝ)) *
                ∑ s : Fin ℓ,
                  (if ∃ j, b (j + s) ∧
                      F xbar (j + s) ≠ F (rotate s (fun j => if b j then xbar j else y j)) j
                    then (1 : ℝ) else 0))

omit [Fintype A] [DecidableEq V] [Nonempty A] in
theorem revisedConsistencyRejectProb_nonneg (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) : 0 ≤ revisedConsistencyRejectProb α F := by
  unfold revisedConsistencyRejectProb
  have hcard : (0 : ℝ) ≤ 1 / (Fintype.card (Fin ℓ → V) : ℝ) := by positivity
  refine mul_nonneg hcard (Finset.sum_nonneg fun xbar _ => Finset.sum_nonneg fun b _ => ?_)
  refine mul_nonneg (Finset.prod_nonneg fun j _ => by split <;> linarith) ?_
  refine mul_nonneg hcard (Finset.sum_nonneg fun y _ => mul_nonneg (by positivity) ?_)
  exact Finset.sum_nonneg fun s _ => by split <;> norm_num

omit [Fintype A] [DecidableEq V] [Nonempty A] in
/-- **Completeness of the revised test.** If `F` agrees everywhere with `f` applied
coordinatewise then no rotation can reveal an inconsistency: the `j`-th entry of the answer to the
rotated query is `f((rotate s x̄')_j) = f(x̄'_{j+s})`, which equals `f(x̄_{j+s}) = F(x̄)_{j+s}`
whenever `j + s ∈ J_T`. -/
theorem revisedConsistencyRejectProb_eq_zero_of_agrees (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A)
    (f : V → A) (hagree : ∀ xbar : Fin ℓ → V, F xbar = fun i => f (xbar i)) :
    revisedConsistencyRejectProb α F = 0 := by
  unfold revisedConsistencyRejectProb
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun xbar _ => Finset.sum_eq_zero fun b _ => ?_)
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => ?_))
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => ite_eq_right ?_)
  rintro ⟨j, hb, hne⟩
  apply hne
  have h1 := congrFun (hagree xbar) (j + s)
  have h2 := congrFun (hagree (rotate s (fun j => if b j then xbar j else y j))) j
  rw [h1, h2]
  show f (xbar (j + s)) = f (if b (j + s) then xbar (j + s) else y (j + s))
  rw [ite_eq_left hb]

omit [Fintype A] [DecidableEq V] [Nonempty A] in
/-- **The revised test is calibrated against the original one.** For a rotation-consistent `F`,
rotating the second query by `s` and reading off the `j`-th entry returns exactly `F(x̄')_{j+s}`,
so the acceptance predicate does not depend on `s` at all and the two rejection probabilities
coincide. -/
theorem revisedConsistencyRejectProb_eq_consistencyRejectProb [NeZero ℓ] (α : ℝ)
    {F : (Fin ℓ → V) → Fin ℓ → A} (hF : RotationConsistent ℓ F) :
    revisedConsistencyRejectProb α F = consistencyRejectProb α F := by
  have hiff : ∀ (xbar y : Fin ℓ → V) (b : Fin ℓ → Bool) (s : Fin ℓ),
      (∃ j, b (j + s) ∧
          F xbar (j + s) ≠ F (rotate s (fun j => if b j then xbar j else y j)) j)
        ↔ (∃ j, b j ∧ F xbar j ≠ F (fun j => if b j then xbar j else y j) j) := by
    intro xbar y b s
    constructor
    · rintro ⟨j, hb, hne⟩
      rw [hF s _ j] at hne
      exact ⟨j + s, hb, hne⟩
    · rintro ⟨j, hb, hne⟩
      refine ⟨j - s, by rwa [sub_add_cancel], ?_⟩
      rw [hF s _ (j - s), sub_add_cancel]
      exact hne
  have key : ∀ (xbar y : Fin ℓ → V) (b : Fin ℓ → Bool),
      (1 / (ℓ : ℝ)) *
          ∑ s : Fin ℓ,
            (if ∃ j, b (j + s) ∧
                F xbar (j + s) ≠ F (rotate s (fun j => if b j then xbar j else y j)) j
              then (1 : ℝ) else 0)
        = (if ∃ j, b j ∧ F xbar j ≠ F (fun j => if b j then xbar j else y j) j
            then (1 : ℝ) else 0) := by
    intro xbar y b
    have hs : ∀ s : Fin ℓ,
        (if ∃ j, b (j + s) ∧
            F xbar (j + s) ≠ F (rotate s (fun j => if b j then xbar j else y j)) j
          then (1 : ℝ) else 0)
          = (if ∃ j, b j ∧ F xbar j ≠ F (fun j => if b j then xbar j else y j) j
              then (1 : ℝ) else 0) :=
      fun s => if_congr (hiff xbar y b s) rfl rfl
    rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
    field_simp
  unfold revisedConsistencyRejectProb consistencyRejectProb
  simp only [key]

/-! ### Theorem 4.10 for the *original* test and a general `F` is false

Theorem 4.10's soundness for the test of Figure 3 and an *arbitrary* table `F`, in the paper's
parameter regime, is refuted below.  This is exactly why Proposition A.2 revises the test, and it is
why the corrected statement (`PCP.DinurReingold.consistency_soundness_revised`, in
`PCP.DinurReingold.Aggregation.Rotation`) is about `revisedConsistencyRejectProb`. -/

omit [Fintype A] [DecidableEq V] [Nonempty A] in
/-- A table that does not depend on its argument at all is never caught by the test of Figure 3:
both queries return the same answer. -/
theorem consistencyRejectProb_eq_zero_of_const (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A)
    (hconst : ∀ xbar ybar : Fin ℓ → V, F xbar = F ybar) :
    consistencyRejectProb α F = 0 := by
  unfold consistencyRejectProb
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun xbar _ => Finset.sum_eq_zero fun b _ => ?_)
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => ite_eq_right ?_))
  rintro ⟨j, -, hne⟩
  exact hne (congrFun (hconst xbar _) j)

/-- The witness table for `not_consistency_soundness_generalTable`: with `ℓ = 64`, `α = 1/4`
(so `16/α = 64 = ℓ` and `α³ℓ = 1`, the tightest point of the paper's own regime), `V = Fin 1` and
`A = Fin 2`, the entry of `F(x̄)` at coordinate `j` is the parity of `j`, independent of `x̄`.

This is the simplest instance of the general obstruction: a table of the form `F(x̄)_j = h(x̄_j, j)`
is *never* caught by the test of Figure 3 (both queries agree on `J_T` by construction), yet its
plurality function can only match one value of `h(x, ·)` per `x`, so all tuples are bad. -/
def parityTable : (Fin 64 → Fin 1) → Fin 64 → Fin 2 :=
  fun _ j => if j.val % 2 = 0 then 0 else 1

theorem consistencyRejectProb_parityTable : consistencyRejectProb (1 / 4) parityTable = 0 :=
  consistencyRejectProb_eq_zero_of_const _ _ fun _ _ => rfl

/-- Whichever of the two values of `A = Fin 2` the plurality function picks, it disagrees with the
parity table on exactly half of the `64` coordinates. -/
theorem card_parityFilter (c : Fin 2) :
    (Finset.univ.filter fun j : Fin 64 =>
      (if j.val % 2 = 0 then (0 : Fin 2) else 1) ≠ c).card = 32 := by
  revert c
  decide

theorem card_wrongCoords_parityTable (f : Fin 1 → Fin 2) (xbar : Fin 64 → Fin 1) :
    (wrongCoords parityTable f xbar).card = 32 := by
  have hx : ∀ j, xbar j = 0 := fun j => Subsingleton.elim _ _
  have hw : wrongCoords parityTable f xbar
      = Finset.univ.filter fun j : Fin 64 =>
          (if j.val % 2 = 0 then (0 : Fin 2) else 1) ≠ f 0 := by
    unfold wrongCoords parityTable
    exact Finset.filter_congr fun j _ => by rw [hx j]
  rw [hw, card_parityFilter]

/-- Every tuple is bad for the parity table at threshold `1/α = 4`, so `γ` can be taken as large
as `1/2`. -/
theorem badFraction_parityTable :
    badFraction parityTable (plurality 64 parityTable) (1 / (1 / 4)) = 1 := by
  have hbad : ∀ xbar : Fin 64 → Fin 1,
      IsBad parityTable (plurality 64 parityTable) (1 / (1 / 4)) xbar := by
    intro xbar
    rw [IsBad, card_wrongCoords_parityTable]
    norm_num
  rw [badFraction, Finset.filter_true_of_mem fun x _ => hbad x, Finset.card_univ]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- **Theorem 4.10's soundness for the test of Figure 3 is false for a general table `F`**, even
inside the paper's parameter regime `16/α ≤ ℓ`, `α³ℓ ≤ 1`.

Witness: `ℓ = 64`, `α = 1/4`, `V = Fin 1`, `A = Fin 2` and `parityTable`, whose value does not
depend on the queried tuple.  The test of Figure 3 then *never* rejects
(`consistencyRejectProb_parityTable`), while every tuple is bad
(`badFraction_parityTable` — the plurality function is a single letter of `A`, and the table
disagrees with it on `32 > 4 = 1/α` coordinates).

This is the formal reason Proposition A.2 revises the test rather than reducing the test of
Figure 3 itself to the rotation-consistent case; the corrected soundness statement is
`PCP.DinurReingold.consistency_soundness_revised`, about `revisedConsistencyRejectProb`. -/
theorem not_consistency_soundness_generalTable :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Nonempty A]
        (ℓ : ℕ) (α : ℝ), 0 < α → α ≤ 1 → 16 / α ≤ (ℓ : ℝ) → α ^ 3 * (ℓ : ℝ) ≤ 1 →
        ∀ (F : (Fin ℓ → V) → Fin ℓ → A) (γ : ℝ), 0 < γ →
          γ < badFraction F (plurality ℓ F) (1 / α) →
          γ / c ≤ consistencyRejectProb α F := by
  rintro ⟨c, hc, h⟩
  have hmain := h (V := Fin 1) (A := Fin 2) 64 (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) parityTable (1 / 2) (by norm_num)
    (by rw [badFraction_parityTable]; norm_num)
  rw [consistencyRejectProb_parityTable] at hmain
  have hpos : 0 < (1 / 2 : ℝ) / c := by positivity
  linarith

/-! ### Theorem 4.10 for a general `F`

Theorem 4.10 for an arbitrary `F` cannot be the statement of
`consistency_soundness_rotationConsistent` with the rotation-consistency hypothesis dropped, still
about `consistencyRejectProb` (the test of Figure 3): `not_consistency_soundness_generalTable`
above refutes that statement with `parityTable`.

The paper does not claim it either — Proposition A.2 says the theorem holds for arbitrary `F`
"*with the slightly revised test described in Figure 3*", i.e. about `revisedConsistencyRejectProb`
rather than `consistencyRejectProb`.  The statement is therefore
`PCP.DinurReingold.consistency_soundness_revised`, in `PCP.DinurReingold.Aggregation.Rotation`
(which imports `PCP.DinurReingold.Aggregation.Assembly`, where the rotation-consistent case
`consistency_soundness_rotationConsistent` is proved).  That module also records a formal
erratum (`no_rotationConsistent_agreeing`) showing that Proposition A.2's own proof sketch —
"the value of `F'` on all these tuples is defined as `F(x̄ⁱ)` for a random `i`" — cannot be
carried out literally, and proves the statement by a different argument (an enlarged state
space).

Note also that `plurality` is specialized to the *uniform* distribution `𝒟` on `V`; the paper's
Proposition A.1 (reduction of a general `𝒟` to the uniform case, by duplicating elements of `X`
according to their `𝒟`-probability) is not formalized. -/

end

end
end PCP.DinurReingold
