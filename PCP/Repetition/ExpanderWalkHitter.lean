import PCP.Repetition.Sequential
import Expanders.ZigZag.Dinur.Spectral
import PCP.Dinur.Spectral.RandomWalkDecay
import PCP.Dinur.Spectral.PerronPositivity
import PCP.Dinur.Amplification.KVector
import Probability.Average.Fubini

/-!
# Goldreich expander-walk hitters

This file constructs the standard expander-walk hitter (Goldreich): a sampler that queries the
`t` vertices of a random walk on a constant-degree expander on the base random-string set
`Rand`, uses only `log₂ |Rand| + O(t)` random bits, and has the hitter property: for every base
event of density at most `s < 1`, all `t` queries land in the event with probability at most
`eta`, for a walk length `t = O(log (1 / eta))`. It is the randomness-efficient sequential
repetition behind Theorem 7 item 1 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error",
and Lemma 8.1 of Moshkovitz–Raz, "Sub-Constant Error Probabilistically Checkable Proof of
Almost-Linear Size".

The output is a `PCP.HitterSampler` (`PCP.Repetition.Sequential`), so
`HitterSampler.sequentialRepeat_soundness` transfers PCP soundness along it. The independent
sampler of `PCP.Repetition.Independent` has the same hitting property but sample type
`Fin t → Rand`, hence randomness cost `t · log₂ |Rand|` rather than the additive cost obtained
here.

The walk length is chosen by the construction: a hitter statement for an arbitrary `t` is
false, since for `t = 0` the event "all queries lie in `A`" has probability `1`. The main results
therefore produce `t`, or take a `t` with `((1 + s) / 2) ^ (t - 1) ≤ eta`. The predicates
`GoldreichWalkLengthBound` and `AdditiveRandomBitsBound` quantify their constant after the data,
so they carry little information on their own; the statements with one constant for all inputs
are `exists_geometric_walkLength_uniform` and
`goldreich_expanderWalk_hitter_density_uniformRandomBits`.

The file also proves a second-moment bound for walk averages
(`poweredQueries_centered_square_le`): the variance of the average of `f` over the `t` queries
is `O(1/t)` times the variance of `f`.

## Main results

* `goldreich_expanderWalk_hitter_half`: base density `1/2`, walk length `O(log (1 / eta))`.
* `goldreich_expanderWalk_hitter_density`: the same for any fixed base density `s < 1`.
* `goldreich_expanderWalk_hitter_density_uniformRandomBits`: one additive-randomness constant
  for every target error, walk length and base type.
* `poweredQueries_centered_square_le`: the second-moment bound for walk averages.

## Proof outline

Fix a finite nonempty base random-string set `Rand`, let `N = |Rand|`, and fix `0 < eta ≤ 1`.

1. If `N = 1`, the hitter is trivial. A base event `A : Rand → Prop` with `Pr[A] ≤ 1/2` must be
   empty, since the only possible uniform probabilities are `0` and `1`. Take `t = 1`,
   `Sample = Unit`, and let the unique query be the unique element of `Rand`. Then
   `Pr_sample[∀ j, A (query sample j)] = 0 ≤ eta`, and `log |Sample| = 0 ≤ log |Rand| + C`.

2. Assume `2 ≤ N`. `exists_signedSpectralWitness` gives constants `D : ℕ`, `lambda : ℝ` with
   `0 < D` and `0 ≤ lambda < D`, a `D`-regular graph on `Fin N` from the zig-zag construction of
   Reingold–Vadhan–Wigderson (RVW), and a signed spectral-gap witness for it. An equivalence
   `e : Fin N ≃ Rand` carries the queries to `Rand`; event probabilities are preserved
   (`eventProb_equiv`).

3. The construction only gives a uniform spectral gap `lambda / D < 1`, not
   `lambda / D ≤ 1/4`. Choose a constant power `r`, depending only on `D` and `lambda`, such that
   `(lambda / D)^r ≤ 1/4`. One hitter step is an `r`-step walk in the original expander. The
   powered degree `D^r` is still a constant independent of `Rand` and `eta`, and the normalized
   second eigenvalue of the powered transition is at most `1/4`.

4. The sample space for `t` hitter queries is a uniform start vertex in `Rand` together with
   one powered-step edge choice (an `r`-tuple of original edge choices) for each of the `t - 1`
   transitions: `PoweredSample Rand D r t = Rand × (Fin (t - 1) → Fin (D ^ r))`. The query
   `poweredQueries step sample j` is the `j`-th visited vertex, and
   `|Sample| = |Rand| · (D^r)^(t - 1)`. Therefore
   `log₂ |Sample| ≤ log₂ |Rand| + C_rand · t` with `C_rand = log₂ (D^r) + 1`.

5. The hitting estimate. Let `A : Rand → Prop` be a bad event with `Pr[A] = mu ≤ 1/2`, let
   `P_A` be the diagonal projection multiplying by the indicator of `A`, and let `M` be the
   normalized transition of the powered expander. The probability that every queried vertex
   lies in `A` is bounded through the vectors `(P_A M)^k 1_A` (`qvec`) by
   `‖P_A M P_A‖^(t - 1)`, and

   `‖P_A M P_A‖ ≤ mu + lambda_powered`.

   For `f` supported on `A`, decompose `f = alpha · 1 + f_perp` with `f_perp` orthogonal to
   constants. The constant part contributes at most `mu · ‖f‖` after projecting back to `A`; the
   perpendicular part contracts by `lambda_powered ≤ 1/4`. Since `mu ≤ 1/2`, the norm is at most
   `theta = 3/4`, and

   `Pr[∀ j, A (queries sample j)] ≤ theta^(t - 1)`.

6. Choose the walk length. Since `0 < theta < 1`, take
   `t = ⌈log eta / log theta⌉ + 1`. Then `theta^(t - 1) ≤ eta` and
   `t ≤ C_query · log (1 / eta) + C_query` for a constant `C_query` depending only on `theta`.

7. Steps 4–6 give a `PCP.HitterSampler Rand Sample t (1/2) eta` with additive randomness. For
   base density `s < 1` the same argument runs with `theta = (1 + s) / 2`. Feeding the sampler
   into `HitterSampler.sequentialRepeat_soundness` gives the soundness transfer of Lemma 8.1 of
   Moshkovitz–Raz, and feeding it into `PCP.MRTwoQuery.queryCountRepeat` keeps the repeated
   query count `t · q = O(log (1 / eta))` needed for Theorem 7 item 1.

The spectral input (`normalizedAdj_pow_perp_norm_le`) comes from
`PCP.Dinur.Spectral.RandomWalkDecay`.
-/

namespace PCP
section
open Probability

open scoped RealInnerProductSpace

noncomputable section

/-- The sample space costs only `O(t)` more random bits than the base: there is `C > 0` with
`log₂ |Sample| ≤ log₂ |Rand| + C · t`.

The constant is chosen after `Rand`, `Sample` and `t`, so for `t > 0` this holds for every
finite `Sample`; `goldreich_expanderWalk_hitter_density_uniformRandomBits` states the bound with
one constant for all inputs. -/
def AdditiveRandomBitsBound (Rand Sample : Type) [Fintype Rand] [Fintype Sample]
    (t : Nat) : Prop :=
  exists C : Real,
    0 < C /\
      Real.log ((Fintype.card Sample : Real)) / Real.log 2 <=
        Real.log ((Fintype.card Rand : Real)) / Real.log 2 + C * (t : Real)

/-- The walk length is `O(log (1 / eta))`: there is `C > 0` with
`t ≤ C · log (1 / eta) + C`. The added constant absorbs the `t - 1` versus `t` convention and the
case `eta = 1`.

The constant is chosen after `t` and `eta`, so for `0 < eta ≤ 1` this holds for every `t`;
`exists_geometric_walkLength_uniform` gives one constant for all `eta`. -/
def GoldreichWalkLengthBound (t : Nat) (eta : Real) : Prop :=
  exists C : Real,
    0 < C /\ (t : Real) <= C * Real.log ((1 : Real) / eta) + C

/-! ## Step 1: the trivial `N = 1` case

If `Rand` has exactly one element, any base event of probability `≤ 1/2` must be
empty (the only achievable uniform probabilities on a one-point space are `0`
and `1`).  The one-query, zero-randomness sampler is then trivially a hitter for
every `eta > 0`. -/

/-- On a one-point sample space, an event of probability `≤ 1/2` is false at the
unique point: the only achievable probabilities are `0` and `1`, and `1 > 1/2`. -/
theorem not_of_card_eq_one_eventProb_le_half
    {Rand : Type} [Fintype Rand] (hcard : Fintype.card Rand = 1)
    (A : Rand → Prop) (hA : eventProb A ≤ 1 / 2) (r : Rand) : ¬ A r := by
  classical
  intro hAr
  obtain ⟨r₀, hr₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have hall : ∀ r' : Rand, A r' := by
    intro r'
    rw [hr₀ r', ← hr₀ r]
    exact hAr
  have heq : A = fun _ : Rand => True :=
    funext fun x => propext ⟨fun _ => trivial, fun _ => hall x⟩
  have h1 : eventProb A = 1 := by
    rw [heq]
    have : Nonempty Rand := ⟨r⟩
    simpa [propIndicator] using eventProb_const (Ω := Rand) True
  rw [h1] at hA
  linarith

/-- On a one-point sample space, an event whose probability is bounded by any
`s < 1` is false everywhere. -/
theorem not_of_card_eq_one_eventProb_le_of_lt_one
    {Rand : Type} [Fintype Rand] (hcard : Fintype.card Rand = 1)
    {s : Real} (hs : s < 1) (A : Rand → Prop) (hA : eventProb A ≤ s) (r : Rand) :
    ¬ A r := by
  classical
  intro hAr
  obtain ⟨r₀, hr₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have hall : ∀ r' : Rand, A r' := by
    intro r'
    rw [hr₀ r', ← hr₀ r]
    exact hAr
  have heq : A = fun _ : Rand => True :=
    funext fun x => propext ⟨fun _ => trivial, fun _ => hall x⟩
  have h1 : eventProb A = 1 := by
    rw [heq]
    have : Nonempty Rand := ⟨r⟩
    simpa [propIndicator] using eventProb_const (Ω := Rand) True
  rw [h1] at hA
  linarith

/-- Step 1 of the outline: for `|Rand| = 1` and `0 < eta ≤ 1`, the sampler with `t = 1`, a
one-point sample space and the constant query is a hitter for base density `1/2` with error
`eta`, since every event of probability at most `1/2` is empty. -/
theorem goldreich_expanderWalk_hitter_half_card_one
    (Rand : Type) [Fintype Rand] [Nonempty Rand]
    (hcard : Fintype.card Rand = 1)
    (eta : Real) (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1) :
    exists (t : Nat) (Sample : Type) (sampleFintype : Fintype Sample),
      0 < t /\
        GoldreichWalkLengthBound t eta /\
          exists _ : @HitterSampler Rand Sample inferInstance sampleFintype
              t ((1 : Real) / 2) eta,
            @AdditiveRandomBitsBound Rand Sample inferInstance sampleFintype t := by
  classical
  set r₀ : Rand := Classical.arbitrary Rand
  refine ⟨1, Unit, inferInstance, one_pos, ⟨1, one_pos, ?_⟩, ?_, ?_⟩
  · -- `GoldreichWalkLengthBound 1 eta`: `1 ≤ 1 * log (1/eta) + 1`, i.e. `0 ≤ log (1/eta)`.
    have hlog : 0 ≤ Real.log (1 / eta) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ heta_pos]
      linarith
    linarith
  · refine ⟨fun (_ : Unit) (_ : Fin 1) => r₀, ?_⟩
    intro A hA
    have hAr₀ : ¬ A r₀ := not_of_card_eq_one_eventProb_le_half hcard A hA r₀
    have hmono : eventProb (fun _ : Unit => ∀ j : Fin 1, A r₀) ≤
        eventProb (fun _ : Unit => False) :=
      eventProb_mono (fun _ h => hAr₀ (h ⟨0, one_pos⟩))
    calc eventProb (fun _ : Unit => ∀ j : Fin 1, A r₀) ≤ eventProb (fun _ : Unit => False) :=
          hmono
      _ = 0 := eventProb_false
      _ ≤ eta := heta_pos.le
  · exact ⟨1, one_pos, by rw [hcard]; norm_num⟩

/-!
## The `N ≥ 2` case

The rest of the file builds the constant-degree expander walk and its powered sample space, and
proves the hitting estimate: the restricted operator norm bound is `restrictedOperator_norm_le`,
and the resulting bound on the probability of staying in `A` is `expanderWalk_restrictedHit_le`.
The signed spectral-gap witness comes from `exists_signedSpectralWitness`.
-/

/-! ### The constant-degree neighbor-choice function and walk sample space

Given a `D`-regular constraint graph `G`, `nbrMultiset G v` is the multiset of
`D` neighbors of `v` (with multiplicity, matching `G.adjCount`), and
`nbrStep G hreg v` enumerates them as a function `Fin D → V`: an explicit
"rotation map" for one step of the walk. Iterating it `r` times (via
`finFunctionFinEquiv`) and then `t - 1` times more builds the powered sample
space `Rand × (Fin (D ^ r)) ^ (t - 1)` used by the decay estimate. -/

open PCP.Dinur.ConstraintGraph in
/-- The neighbor multiset of `v` in `G`: each vertex `j` occurs with
multiplicity `G.adjCount v j`. -/
noncomputable def nbrMultiset {V S : Type} [DecidableEq V] [Fintype V]
    (G : PCP.Dinur.ConstraintGraph V S) (v : V) : Multiset V :=
  (Finset.univ : Finset V).val.bind (fun j => Multiset.replicate (G.adjCount v j) j)

open PCP.Dinur.ConstraintGraph in
/-- `nbrMultiset` has exactly `D` elements (with multiplicity) when `G` is
`D`-regular with self-loops. -/
theorem card_nbrMultiset {V S : Type} [DecidableEq V] [Fintype V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} (hreg : G.IsRegularWithLoops D) (v : V) :
    Multiset.card (nbrMultiset G v) = D := by
  unfold nbrMultiset
  rw [Multiset.card_bind]
  simp only [Function.comp, Multiset.card_replicate]
  exact hreg v

open PCP.Dinur.ConstraintGraph in
/-- The `c`-th neighbour of `v`, for `c : Fin D`, in a fixed enumeration of the `D`-element
neighbour multiset: one step of the expander walk (a rotation map). -/
noncomputable def nbrStep {V S : Type} [DecidableEq V] [Fintype V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} (hreg : G.IsRegularWithLoops D) (v : V) :
    Fin D → V :=
  fun c => (nbrMultiset G v).toList.get
    (c.cast (by rw [Multiset.length_toList]; exact (card_nbrMultiset G hreg v).symm))

/-- A one-step transition function carried across an equivalence of vertex types. -/
noncomputable def transportStep {V Rand : Type} {D : Nat} (e : V ≃ Rand)
    (step : V → Fin D → V) : Rand → Fin D → Rand :=
  fun r c => e (step (e.symm r) c)

/-- Step 3 of the outline: a one-step transition iterated `r` times, with the `r`-tuple of edge
choices encoded as one element of `Fin (D ^ r)` by `finFunctionFinEquiv`. This is the
transition of the powered graph of degree `D ^ r`. -/
noncomputable def iteratedStep {Rand : Type} {D : Nat}
    (step : Rand → Fin D → Rand) (r : Nat) : Rand → Fin (D ^ r) → Rand :=
  fun v c => Fin.foldl r (fun acc i => step acc (finFunctionFinEquiv.symm c i)) v

/-- The vertex reached after `j` steps of the walk started at `v0` with edge choices `cs`. For
`j : Fin t` it reads only the first `j.1 ≤ t - 1` coordinates of `cs : Fin (t - 1) → Fin D`. -/
noncomputable def walkVertex {Rand : Type} {D t : Nat}
    (step : Rand → Fin D → Rand) (v0 : Rand) (cs : Fin (t - 1) → Fin D) (j : Fin t) :
    Rand :=
  Fin.foldl j.1 (fun acc i => step acc
    (cs ⟨i.1, by have hi := i.isLt; have hj := j.isLt; omega⟩)) v0

/-- The walk started at `v0` has not moved at step `0`. -/
@[simp]
theorem walkVertex_zero {Rand : Type} {D t : Nat} (step : Rand → Fin D → Rand)
    (v0 : Rand) (cs : Fin (t - 1) → Fin D) (ht : 0 < t) :
    walkVertex step v0 cs ⟨0, ht⟩ = v0 := by
  unfold walkVertex
  exact Fin.foldl_zero _ v0

/-- `walkVertex_zero` for `t = k + 1`, stated with `cs : Fin k → Fin D` so that it applies
without identifying `(k + 1) - 1` with `k`. -/
theorem walkVertex_zero' {Rand : Type} {D k : Nat} (step : Rand → Fin D → Rand)
    (v0 : Rand) (cs : Fin k → Fin D) :
    walkVertex step v0 cs (0 : Fin (k + 1)) = v0 := by
  unfold walkVertex
  exact Fin.foldl_zero _ v0

/-- Step 4 of the outline: the powered sample space, a start vertex together with `t - 1`
powered edge choices in `Fin (D ^ r)`. -/
abbrev PoweredSample (Rand : Type) (D r t : Nat) : Type :=
  Rand × (Fin (t - 1) → Fin (D ^ r))

/-- The `queries` function of the powered hitter sampler: the `j`-th visited
vertex of the length-`t` walk. -/
noncomputable def poweredQueries {Rand : Type} [Fintype Rand] {D r t : Nat}
    (step : Rand → Fin D → Rand) (ω : PoweredSample Rand D r t) (j : Fin t) : Rand :=
  walkVertex (iteratedStep step r) ω.1 ω.2 j

/-! ### Step 4: the additive randomness cost -/

/-- The powered sample space has cardinality `|Rand| · (D ^ r) ^ (t - 1)`, against `|Rand| ^ t`
for independent repetition. -/
theorem card_poweredSample {Rand : Type} [Fintype Rand] (D r t : Nat) :
    Fintype.card (PoweredSample Rand D r t) = Fintype.card Rand * (D ^ r) ^ (t - 1) := by
  unfold PoweredSample
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- A pure log-arithmetic fact: `log (N * Dr^(t-1)) / log 2 ≤ log N / log 2 +
(log Dr / log 2 + 1) * t`, for any positive `N`, `Dr`.  The additive constant
`log Dr / log 2 + 1` depends only on the (fixed) powered degree, never on `t`. -/
theorem log_card_mul_pow_le (N Dr t : Nat) (hN : 0 < N) (hDr : 0 < Dr) :
    Real.log ((N : Real) * (Dr : Real) ^ (t - 1)) / Real.log 2 ≤
      Real.log (N : Real) / Real.log 2 + (Real.log (Dr : Real) / Real.log 2 + 1) * (t : Real) := by
  have hNpos : (0 : Real) < (N : Real) := by exact_mod_cast hN
  have hDrpos : (0 : Real) < (Dr : Real) := by exact_mod_cast hDr
  have hDrpow_pos : (0 : Real) < (Dr : Real) ^ (t - 1) := by positivity
  have hlogDr_nonneg : 0 ≤ Real.log (Dr : Real) := Real.log_nonneg (by exact_mod_cast hDr)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht1 : ((t - 1 : Nat) : Real) ≤ (t : Real) := by
    exact_mod_cast Nat.sub_le t 1
  have key : ((t - 1 : Nat) : Real) * Real.log Dr / Real.log 2 ≤
      (Real.log Dr / Real.log 2 + 1) * (t : Real) := by
    have hexpand : (Real.log Dr / Real.log 2 + 1) * (t : Real) =
        (t : Real) * Real.log Dr / Real.log 2 + (t : Real) := by ring
    rw [hexpand]
    have h1 : ((t - 1 : Nat) : Real) * Real.log Dr / Real.log 2 ≤
        (t : Real) * Real.log Dr / Real.log 2 := by
      rw [div_le_div_iff_of_pos_right hlog2_pos]
      exact mul_le_mul_of_nonneg_right ht1 hlogDr_nonneg
    have htnn : (0 : Real) ≤ (t : Real) := Nat.cast_nonneg t
    linarith
  rw [Real.log_mul hNpos.ne' hDrpow_pos.ne', Real.log_pow, add_div]
  linarith

/-- `PoweredSample Rand D r t` satisfies `AdditiveRandomBitsBound`; the proof uses the
constant `log₂ (D ^ r) + 1`, which does not depend on `t`. -/
theorem additiveRandomBitsBound_poweredSample {Rand : Type} [Fintype Rand] [Nonempty Rand]
    (D r t : Nat) (hD : 0 < D) :
    AdditiveRandomBitsBound Rand (PoweredSample Rand D r t) t := by
  classical
  have hDrge1 : 1 ≤ D ^ r := Nat.one_le_iff_ne_zero.mpr (pow_pos hD r).ne'
  have hlogDr_nonneg : 0 ≤ Real.log ((D : Real) ^ r) := by
    apply Real.log_nonneg; exact_mod_cast hDrge1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCpos : 0 < Real.log ((D : Real) ^ r) / Real.log 2 + 1 := by
    have : 0 ≤ Real.log ((D : Real) ^ r) / Real.log 2 := div_nonneg hlogDr_nonneg hlog2_pos.le
    linarith
  refine ⟨Real.log ((D : Real) ^ r) / Real.log 2 + 1, hCpos, ?_⟩
  have hcard : Fintype.card (PoweredSample Rand D r t) =
      Fintype.card Rand * (D ^ r) ^ (t - 1) := card_poweredSample D r t
  have hNpos : 0 < Fintype.card Rand := Fintype.card_pos
  have hDrpos : 0 < D ^ r := pow_pos hD r
  have hkey := log_card_mul_pow_le (Fintype.card Rand) (D ^ r) t hNpos hDrpos
  rw [hcard]
  push_cast at hkey ⊢
  linarith [hkey]

/-! ### Step 6 (real-analysis half): choosing the walk length -/

/-- Step 6 of the outline: for `0 < theta < 1` and `0 < eta ≤ 1` there is a walk length `t > 0`
with `theta ^ (t - 1) ≤ eta` and `GoldreichWalkLengthBound t eta`. The proof takes
`t = ⌈log eta / log theta⌉ + 1`; `exists_geometric_walkLength_uniform` states the length bound
with one constant for all `eta`. -/
theorem exists_geometric_walkLength {theta : Real} (htheta0 : 0 < theta) (htheta1 : theta < 1)
    {eta : Real} (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1) :
    exists t : Nat, 0 < t /\ theta ^ (t - 1) ≤ eta /\ GoldreichWalkLengthBound t eta := by
  classical
  set L : Real := Real.log eta / Real.log theta with hLdef
  set t : Nat := Nat.ceil L + 1 with htdef
  have hlogtheta_neg : Real.log theta < 0 := Real.log_neg htheta0 htheta1
  have hlogeta_nonpos : Real.log eta ≤ 0 := Real.log_nonpos heta_pos.le heta_le_one
  have hLnonneg : 0 ≤ L := by
    have hflip : Real.log eta / Real.log theta = (-Real.log eta) / (-Real.log theta) :=
      (neg_div_neg_eq _ _).symm
    rw [hLdef, hflip]
    exact div_nonneg (by linarith) (by linarith)
  have htpos : 0 < t := by positivity
  have ht1 : 1 ≤ t := htpos
  have hcast : ((t - 1 : Nat) : Real) = (t : Real) - 1 := by
    rw [Nat.cast_sub ht1]
    norm_num
  have htm1 : (t : Real) - 1 = (Nat.ceil L : Real) := by
    have hnat : t - 1 = Nat.ceil L := by omega
    rw [← hcast, hnat]
  refine ⟨t, htpos, ?_, ?_⟩
  · -- `theta ^ (t - 1) ≤ eta`.
    have hceil_ge : L ≤ (Nat.ceil L : Real) := Nat.le_ceil L
    have hstep : ((t : Real) - 1) * Real.log theta ≤ Real.log eta := by
      rw [htm1]
      have := mul_le_mul_of_nonpos_right hceil_ge hlogtheta_neg.le
      rwa [hLdef, div_mul_cancel₀ _ hlogtheta_neg.ne] at this
    have hpow_pos : (0:Real) < theta ^ (t - 1) := pow_pos htheta0 _
    rw [← Real.log_le_log_iff hpow_pos heta_pos, Real.log_pow, hcast]
    exact hstep
  · -- `GoldreichWalkLengthBound t eta`.
    set C : Real := 1 / Real.log (1 / theta) + 2 with hCdef
    have hlog1theta_pos : 0 < Real.log (1 / theta) := by
      rw [Real.log_div one_ne_zero htheta0.ne', Real.log_one]
      linarith
    have hCpos : 0 < C := by positivity
    refine ⟨C, hCpos, ?_⟩
    have htlt : (t : Real) < L + 2 := by
      rw [htdef]
      push_cast
      have := Nat.ceil_lt_add_one hLnonneg (a := L)
      linarith
    have hLeq : L = Real.log (1 / eta) / Real.log (1 / theta) := by
      rw [Real.log_div one_ne_zero heta_pos.ne', Real.log_div one_ne_zero htheta0.ne',
        Real.log_one]
      rw [zero_sub, zero_sub, neg_div_neg_eq]
    have hloginv_nonneg : 0 ≤ Real.log (1 / eta) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ heta_pos]
      linarith
    have hkey : L ≤ C * Real.log (1 / eta) := by
      rw [hLeq, hCdef]
      have h1 : Real.log (1 / eta) / Real.log (1 / theta) =
          (1 / Real.log (1 / theta)) * Real.log (1 / eta) := by ring
      rw [h1]
      have hle : (1 / Real.log (1 / theta)) ≤ (1 / Real.log (1 / theta) + 2) := by linarith
      exact mul_le_mul_of_nonneg_right hle hloginv_nonneg
    have hCge2 : 2 ≤ C := by
      rw [hCdef]
      have : 0 < 1 / Real.log (1 / theta) := by positivity
      linarith
    linarith

/-- Uniform version of `exists_geometric_walkLength`: for `0 < theta < 1` there is one `C > 0`
such that every `0 < eta ≤ 1` has a walk length `t > 0` with `theta ^ (t - 1) ≤ eta` and
`t ≤ C · log (1 / eta) + C`. -/
theorem exists_geometric_walkLength_uniform {theta : Real} (htheta0 : 0 < theta)
    (htheta1 : theta < 1) :
    ∃ C : Real, 0 < C ∧
      ∀ eta : Real, 0 < eta → eta ≤ 1 →
        ∃ t : Nat, 0 < t ∧ theta ^ (t - 1) ≤ eta ∧
          (t : Real) ≤ C * Real.log ((1 : Real) / eta) + C := by
  classical
  set C : Real := 1 / Real.log (1 / theta) + 2 with hCdef
  have hlog1theta_pos : 0 < Real.log (1 / theta) := by
    rw [Real.log_div one_ne_zero htheta0.ne', Real.log_one]
    have hlogtheta_neg : Real.log theta < 0 := Real.log_neg htheta0 htheta1
    linarith
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro eta heta_pos heta_le_one
  set L : Real := Real.log eta / Real.log theta with hLdef
  set t : Nat := Nat.ceil L + 1 with htdef
  have hlogtheta_neg : Real.log theta < 0 := Real.log_neg htheta0 htheta1
  have hlogeta_nonpos : Real.log eta ≤ 0 := Real.log_nonpos heta_pos.le heta_le_one
  have hLnonneg : 0 ≤ L := by
    have hflip : Real.log eta / Real.log theta = (-Real.log eta) / (-Real.log theta) :=
      (neg_div_neg_eq _ _).symm
    rw [hLdef, hflip]
    exact div_nonneg (by linarith) (by linarith)
  have htpos : 0 < t := by positivity
  have ht1 : 1 ≤ t := htpos
  have hcast : ((t - 1 : Nat) : Real) = (t : Real) - 1 := by
    rw [Nat.cast_sub ht1]
    norm_num
  have htm1 : (t : Real) - 1 = (Nat.ceil L : Real) := by
    have hnat : t - 1 = Nat.ceil L := by omega
    rw [← hcast, hnat]
  refine ⟨t, htpos, ?_, ?_⟩
  · have hceil_ge : L ≤ (Nat.ceil L : Real) := Nat.le_ceil L
    have hstep : ((t : Real) - 1) * Real.log theta ≤ Real.log eta := by
      rw [htm1]
      have := mul_le_mul_of_nonpos_right hceil_ge hlogtheta_neg.le
      rwa [hLdef, div_mul_cancel₀ _ hlogtheta_neg.ne] at this
    have hpow_pos : (0:Real) < theta ^ (t - 1) := pow_pos htheta0 _
    rw [← Real.log_le_log_iff hpow_pos heta_pos, Real.log_pow, hcast]
    exact hstep
  · have htlt : (t : Real) < L + 2 := by
      rw [htdef]
      push_cast
      have := Nat.ceil_lt_add_one hLnonneg (a := L)
      linarith
    have hLeq : L = Real.log (1 / eta) / Real.log (1 / theta) := by
      rw [Real.log_div one_ne_zero heta_pos.ne', Real.log_div one_ne_zero htheta0.ne',
        Real.log_one]
      rw [zero_sub, zero_sub, neg_div_neg_eq]
    have hloginv_nonneg : 0 ≤ Real.log (1 / eta) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ heta_pos]
      linarith
    have hkey : L ≤ C * Real.log (1 / eta) := by
      rw [hLeq, hCdef]
      have h1 : Real.log (1 / eta) / Real.log (1 / theta) =
          (1 / Real.log (1 / theta)) * Real.log (1 / eta) := by ring
      rw [h1]
      have hle : (1 / Real.log (1 / theta)) ≤ (1 / Real.log (1 / theta) + 2) := by
        linarith
      exact mul_le_mul_of_nonneg_right hle hloginv_nonneg
    have hCge2 : 2 ≤ C := by
      rw [hCdef]
      have : 0 < 1 / Real.log (1 / theta) := by positivity
      linarith
    linarith

/-! ### Step 3 (spectral-gap power): boosting the gap to `1/4` -/

/-- Step 3 of the outline: if `lam < D`, some power `r` has `(lam / D) ^ r ≤ 1/4`. -/
theorem exists_pow_spectralGap_le_quarter {D : Nat} {lam : Real}
    (hDpos : 0 < D) (hlamD : lam < (D : Real)) :
    exists r : Nat, (lam / (D : Real)) ^ r ≤ 1 / 4 := by
  have hratio_lt : lam / (D : Real) < 1 := by
    rw [div_lt_one (by exact_mod_cast hDpos)]
    exact hlamD
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:Real) < 1 / 4) hratio_lt
  exact ⟨r, hr.le⟩

/-- If `lam < D`, every `delta > 0` has a power `r` with `(lam / D) ^ r ≤ delta`. -/
theorem exists_pow_spectralGap_le {D : Nat} {lam delta : Real}
    (hDpos : 0 < D) (hlamD : lam < (D : Real)) (hdelta : 0 < delta) :
    exists r : Nat, (lam / (D : Real)) ^ r ≤ delta := by
  have hratio_lt : lam / (D : Real) < 1 := by
    rw [div_lt_one (by exact_mod_cast hDpos)]
    exact hlamD
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hdelta hratio_lt
  exact ⟨r, hr.le⟩

/-! ### Neighbour sums and the normalized adjacency operator

The spectral estimate `normalizedAdj_pow_perp_norm_le` (`PCP.Dinur.Spectral.RandomWalkDecay`)
is about the operator power `(normalizedAdj G D) ^ r` on `EuclideanSpace ℝ V`, while the hitter
samples walks through the enumeration `nbrStep` / `iteratedStep`. This section relates the two:
summing a function over the `D` (resp. `D ^ r`) edge choices of `nbrStep` (resp.
`iteratedStep (nbrStep G hreg) r`) at a vertex gives `D` (resp. `D ^ r`) times
`(normalizedAdj G D) x` (resp. `(normalizedAdj G D) ^ r x`) at that vertex. -/

open PCP.Dinur.ConstraintGraph in
/-- Summing `f` over the `D` neighbour choices of `nbrStep` at `v` gives the adjacency-matrix
action: `∑ c, f (nbrStep v c) = ∑ u, adjCount v u * f u`. -/
theorem sum_nbrStep_eq {V S : Type} [DecidableEq V] [Fintype V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} (hreg : G.IsRegularWithLoops D)
    (v : V) (f : V → ℝ) :
    ∑ c : Fin D, f (nbrStep G hreg v c) = ∑ u : V, (G.adjCount v u : ℝ) * f u := by
  classical
  set l := (nbrMultiset G v).toList with hl
  have hlen : l.length = D := by
    rw [hl, Multiset.length_toList]; exact card_nbrMultiset G hreg v
  have h1 : ∑ c : Fin D, f (nbrStep G hreg v c) = ∑ i : Fin l.length, f (l.get i) := by
    apply Fintype.sum_equiv (Fin.castOrderIso hlen.symm).toEquiv
    intro c
    rfl
  rw [h1]
  simp_rw [List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem l f]
  have hlist : (List.map f l).sum = (Multiset.map f (nbrMultiset G v)).sum := by
    rw [← Multiset.sum_coe (List.map f l), ← Multiset.map_coe, hl, Multiset.coe_toList]
  rw [hlist]
  unfold nbrMultiset
  rw [Multiset.map_bind]
  simp_rw [Multiset.map_replicate]
  rw [Multiset.sum_bind]
  simp_rw [Multiset.sum_replicate]
  show (Multiset.map (fun j => (G.adjCount v j) • f j) (Finset.univ : Finset V).val).sum = _
  rw [← Finset.sum_eq_multiset_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [nsmul_eq_mul]

open PCP.Dinur.ConstraintGraph in
/-- `(normalizedAdj G D) x` at `v` is the average of `x` over the `D` neighbour choices of
`nbrStep` at `v`. -/
theorem normalizedAdj_apply_point {V S : Type} [DecidableEq V] [Fintype V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} (hreg : G.IsRegularWithLoops D)
    (x : EuclideanSpace ℝ V) (v : V) :
    (normalizedAdj G D) x v = (D : ℝ)⁻¹ * ∑ c : Fin D, x (nbrStep G hreg v c) := by
  rw [sum_nbrStep_eq G hreg v x]
  rw [normalizedAdj_apply]
  show ((D : ℝ)⁻¹ • (Matrix.toEuclideanLin G.adjCountMatrix x)) v = _
  rw [PiLp.smul_apply, smul_eq_mul]
  congr 1

/-- The equivalence `(Fin (n + 1) → α) ≃ α × (Fin n → α)` splitting off the value at `0`. -/
def finSuccSplitEquiv (α : Type*) (n : Nat) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun g := (g 0, fun i => g i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv g := by funext i; refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by simp

open PCP.Dinur.ConstraintGraph in
/-- Summing `x` over the `D ^ r` powered edge choices of `iteratedStep (nbrStep G hreg) r` at `v`
gives `D ^ r` times `((normalizedAdj G D) ^ r) x` at `v`. The proof is by induction on `r`,
peeling one `nbrStep` off the front. -/
theorem sum_iteratedStep_eq {V S : Type} [DecidableEq V] [Fintype V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} (hreg : G.IsRegularWithLoops D)
    (hDpos : 0 < D) (r : Nat) (v : V) (x : EuclideanSpace ℝ V) :
    ∑ c : Fin (D ^ r), x (iteratedStep (nbrStep G hreg) r v c) =
      (D : ℝ) ^ r * ((normalizedAdj G D) ^ r) x v := by
  classical
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
  -- Reindex via `finFunctionFinEquiv` to a sum over `Fin r → Fin D`.
  have hreindex :
      ∑ c : Fin (D ^ r), x (iteratedStep (nbrStep G hreg) r v c) =
        ∑ g : Fin r → Fin D, x (Fin.foldl r (fun acc i => nbrStep G hreg acc (g i)) v) := by
    apply Fintype.sum_equiv finFunctionFinEquiv.symm
    intro c
    rfl
  rw [hreindex]
  clear hreindex
  induction r generalizing v with
  | zero =>
      simp [Fin.foldl_zero]
  | succ r ih =>
      have hstep :
          ∑ g : Fin (r + 1) → Fin D, x (Fin.foldl (r + 1)
              (fun acc i => nbrStep G hreg acc (g i)) v) =
            ∑ p : Fin D × (Fin r → Fin D),
              x (Fin.foldl (r + 1) (fun acc i => nbrStep G hreg acc
                  ((finSuccSplitEquiv (Fin D) r).symm p i)) v) := by
        apply Fintype.sum_equiv (finSuccSplitEquiv (Fin D) r)
        intro g
        rw [Equiv.symm_apply_apply]
      rw [hstep, Fintype.sum_prod_type]
      have hinner : ∀ p1 : Fin D,
          ∑ p2 : Fin r → Fin D,
            x (Fin.foldl (r + 1) (fun acc i => nbrStep G hreg acc
                ((finSuccSplitEquiv (Fin D) r).symm (p1, p2) i)) v) =
            (D : ℝ) ^ r * ((normalizedAdj G D) ^ r) x (nbrStep G hreg v p1) := by
        intro p1
        rw [← ih (nbrStep G hreg v p1)]
        apply Finset.sum_congr rfl
        intro p2 _
        have hcons : (finSuccSplitEquiv (Fin D) r).symm (p1, p2) = Fin.cons p1 p2 := rfl
        rw [hcons, Fin.foldl_succ]
        simp
      simp_rw [hinner]
      rw [← Finset.mul_sum]
      have hM : ∑ p1 : Fin D, ((normalizedAdj G D) ^ r) x (nbrStep G hreg v p1) =
          (D : ℝ) * (normalizedAdj G D) (((normalizedAdj G D) ^ r) x) v := by
        rw [normalizedAdj_apply_point G hreg (((normalizedAdj G D) ^ r) x) v]
        field_simp
      rw [hM, pow_succ' (normalizedAdj G D) r, Module.End.mul_apply]
      ring

/-- The left part of an appended finite sequence agrees with the original prefix,
after transporting the length equality needed by `Fin.appendEquiv`. -/
theorem append_cast_left
    {α : Type} (a b n : Nat) (h : a + b = n)
    (p : (Fin a → α) × (Fin b → α)) (i : Fin a) :
    (Equiv.cast (congrArg (fun n => Fin n → α) h) (Fin.appendEquiv a b p))
        ⟨i.1, by omega⟩ = p.1 i := by
  subst n
  change Fin.append p.1 p.2 (Fin.castAdd b i) = p.1 i
  exact Fin.append_left _ _ _

/-- The walk vertex at position `j` depends only on the first `j` edge choices: if the choices
are a prefix of length `a = j` followed by a suffix, it is the endpoint of the walk along the
prefix. Used in `poweredQueries_avg` and `poweredQueries_pair_sum`. -/
theorem walkVertex_prefix
    {V : Type} {D t a b : Nat} (step : V → Fin D → V) (v : V)
    (p : (Fin a → Fin D) × (Fin b → Fin D)) (j : Fin t) (h : a + b = t - 1)
    (ha : a = j.1) :
    walkVertex step v
        (Equiv.cast (congrArg (fun n => Fin n → Fin D) h) (Fin.appendEquiv a b p)) j =
      walkVertex step v p.1 (Fin.last a) := by
  have hupdate : ∀ (x : V) (i : Fin a),
      step x ((Equiv.cast (congrArg (fun n => Fin n → Fin D) h)
        (Fin.appendEquiv a b p)) ⟨i.1, by omega⟩) =
        step x (p.1 i) := by
    intro x i
    exact congrArg (step x) (append_cast_left a b (t - 1) h p i)
  have foldl_eq : ∀ (n : Nat) (u w : V → Fin n → V) (x : V),
      (∀ y i, u y i = w y i) → Fin.foldl n u x = Fin.foldl n w x := by
    intro n
    induction n with
    | zero =>
        intro u w x _
        rfl
    | succ n ih =>
        intro u w x hfun
        rw [Fin.foldl_succ, Fin.foldl_succ, hfun x 0]
        apply ih
        intro y i
        exact hfun y i.succ
  unfold walkVertex
  subst a
  apply foldl_eq j.1
  intro x i
  exact hupdate x i

/-- Prepending an edge choice `c` and walking `j.succ` steps is walking `j` steps of `cs` from
`step v0 c` (the same identity as `walkVertex_cons`). -/
theorem walkVertex_cons_pre {Rand : Type} {D : Nat} (step : Rand → Fin D → Rand)
    (v0 : Rand) (c : Fin D) (k : Nat) (cs : Fin k → Fin D) (j : Fin (k + 1)) :
    walkVertex step v0 (Fin.cons c cs : Fin (k + 1) → Fin D) j.succ =
      walkVertex step (step v0 c) cs j := by
  show Fin.foldl (j.1 + 1) (fun acc i => step acc
      ((Fin.cons c cs : Fin (k + 1) → Fin D) ⟨i.1, by omega⟩)) v0 =
    Fin.foldl j.1 (fun acc i => step acc (cs ⟨i.1, by omega⟩)) (step v0 c)
  rw [Fin.foldl_succ]
  have hbase : (Fin.cons c cs : Fin (k + 1) → Fin D) ⟨(0 : Fin (j.1 + 1)).1, by omega⟩ = c := by
    have h0 : (⟨(0 : Fin (j.1 + 1)).1, by omega⟩ : Fin (k + 1)) = (0 : Fin (k + 1)) := Fin.ext rfl
    rw [h0, Fin.cons_zero]
  rw [hbase]
  congr 1

open PCP.Dinur.ConstraintGraph in
/-- Summing a function over all powered edge-choice sequences of length `a`
from a fixed start vertex is the corresponding powered transition applied `a`
times, with the unnormalized factor `(D^r)^a`. -/
theorem sum_poweredWalk_last
    {V : Type} [Fintype V] [DecidableEq V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat}
    (hreg : G.IsRegularWithLoops D) (hDpos : 0 < D) (r a : Nat) (v : V)
    (f : EuclideanSpace ℝ V) :
    ∑ cs : Fin a → Fin (D ^ r),
      f (walkVertex (iteratedStep (nbrStep G hreg) r) v cs (Fin.last a)) =
      ((D : ℝ) ^ r) ^ a *
        (((normalizedAdj G D) ^ r) ^ a) f v := by
  induction a generalizing v with
  | zero =>
      have hzero : walkVertex (iteratedStep (nbrStep G hreg) r) v
          (default : Fin 0 → Fin (D ^ r)) (Fin.last 0) = v := by
        apply walkVertex_zero
      have hzero' : walkVertex (iteratedStep (nbrStep G hreg) r) v
          (default : Fin 0 → Fin (D ^ r)) (0 : Fin 1) = v := by
        simpa using hzero
      rw [Fintype.sum_unique]
      simp [hzero']
  | succ a ih =>
      let step : V → Fin (D ^ r) → V := iteratedStep (nbrStep G hreg) r
      have hsum :
          (∑ cs : Fin (a + 1) → Fin (D ^ r),
            f (walkVertex step v cs (Fin.last (a + 1)))) =
            ∑ p : Fin (D ^ r) × (Fin a → Fin (D ^ r)),
              f (walkVertex step v
                ((finSuccSplitEquiv (Fin (D ^ r)) a).symm p) (Fin.last (a + 1))) := by
        apply Fintype.sum_equiv (finSuccSplitEquiv (Fin (D ^ r)) a)
        intro cs
        rw [Equiv.symm_apply_apply]
      rw [hsum, Fintype.sum_prod_type]
      have hinner : ∀ c : Fin (D ^ r),
          ∑ cs : Fin a → Fin (D ^ r),
            f (walkVertex step v
              ((finSuccSplitEquiv (Fin (D ^ r)) a).symm (c, cs)) (Fin.last (a + 1))) =
            ((D : ℝ) ^ r) ^ a *
              (((normalizedAdj G D) ^ r) ^ a) f (step v c) := by
        intro c
        have hlast : (Fin.last a).succ = Fin.last (a + 1) := by
          apply Fin.ext
          rfl
        rw [← ih (v := step v c)]
        apply Finset.sum_congr rfl
        intro cs _
        have hcs :
            (finSuccSplitEquiv (Fin (D ^ r)) a).symm (c, cs) = Fin.cons c cs := by
          rfl
        rw [hcs, ← hlast, walkVertex_cons_pre]
      simp_rw [hinner]
      rw [← Finset.mul_sum]
      have hM := sum_iteratedStep_eq G hreg hDpos r v
        ((((normalizedAdj G D) ^ r) ^ a) f)
      rw [hM]
      have hleft :
          ((normalizedAdj G D) ^ r) ((((normalizedAdj G D) ^ r) ^ a) f) =
            (((normalizedAdj G D) ^ r) ^ (a + 1)) f := by
        rw [pow_succ', Module.End.mul_apply]
      rw [hleft]
      ring_nf

set_option maxHeartbeats 1000000 in
open PCP.Dinur.ConstraintGraph in
/-- The normalized adjacency preserves the sum of coordinates. -/
theorem normalizedAdj_sum_eq
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat}
    (hreg : G.IsRegularWithLoops D) (hDpos : 0 < D) (k : Nat)
    (x : EuclideanSpace ℝ V) :
    ∑ v : V, (((normalizedAdj G D) ^ k) x) v = ∑ v : V, x v := by
  have hsum_inner : ∀ z : EuclideanSpace ℝ V,
      (∑ v : V, z v) =
        (⟪indicatorVec (Finset.univ : Finset V), z⟫ : ℝ) := by
    intro z
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    simp [indicatorVec]
  have hstep : ∀ z : EuclideanSpace ℝ V,
      ∑ v : V, ((normalizedAdj G D) z) v = ∑ v : V, z v := by
    intro z
    calc
      ∑ v : V, ((normalizedAdj G D) z) v =
          (⟪indicatorVec (Finset.univ : Finset V), (normalizedAdj G D) z⟫ : ℝ) :=
        hsum_inner ((normalizedAdj G D) z)
      _ = (⟪(normalizedAdj G D) (indicatorVec (Finset.univ : Finset V)), z⟫ : ℝ) := by
        exact (normalizedAdj_isSymmetric G D
          (indicatorVec (Finset.univ : Finset V)) z).symm
      _ = (⟪indicatorVec (Finset.univ : Finset V), z⟫ : ℝ) := by
        rw [normalizedAdj_allOnes G D hDpos hreg]
      _ = ∑ v : V, z v := (hsum_inner z).symm
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Module.End.mul_apply]
      rw [ih (x := (normalizedAdj G D) x)]
      exact hstep x

set_option maxHeartbeats 2000000 in
open PCP.Dinur.ConstraintGraph in
/-- Each query of the powered walk is uniformly distributed: averaging `f` at the `j`-th query
over the sample space gives the average of `f`. -/
theorem poweredQueries_avg
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat}
    (hreg : G.IsRegularWithLoops D) (hDpos : 0 < D)
    {r t : Nat} (ht : 0 < t) (f : EuclideanSpace ℝ V) (j : Fin t) :
    Probability.avg (fun ω : PoweredSample V D r t =>
      f (poweredQueries (nbrStep G hreg) ω j)) = Probability.avg f := by
  let Dr : Nat := D ^ r
  let a : Nat := j.1
  let b : Nat := t - 1 - a
  have hab : a + b = t - 1 := by
    dsimp [a, b]
    omega
  let step : V → Fin Dr → V := iteratedStep (nbrStep G hreg) r
  let e : (Fin a → Fin Dr) × (Fin b → Fin Dr) ≃
      (Fin (t - 1) → Fin Dr) :=
    (Fin.appendEquiv a b).trans
      (Equiv.cast (congrArg (fun n => Fin n → Fin Dr) hab))
  have hfull : ∀ v : V,
      ∑ cs : Fin (t - 1) → Fin Dr,
        f (walkVertex step v cs j) =
        ((D : ℝ) ^ r) ^ (t - 1) *
          ((((normalizedAdj G D) ^ r) ^ a) f) v := by
    intro v
    calc
      ∑ cs : Fin (t - 1) → Fin Dr, f (walkVertex step v cs j) =
          ∑ p : (Fin a → Fin Dr) × (Fin b → Fin Dr),
            f (walkVertex step v (e p) j) := by
        apply Fintype.sum_equiv e.symm
        intro cs
        rw [Equiv.apply_symm_apply]
      _ = ∑ p1 : Fin a → Fin Dr, ∑ p2 : Fin b → Fin Dr,
            f (walkVertex step v (e (p1, p2)) j) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ p1 : Fin a → Fin Dr, ∑ p2 : Fin b → Fin Dr,
            f (walkVertex step v p1 (Fin.last a)) := by
        apply Finset.sum_congr rfl
        intro p1 _
        apply Finset.sum_congr rfl
        intro p2 _
        exact congrArg f (walkVertex_prefix step v (p1, p2) j hab rfl)
      _ = ((Fintype.card (Fin b → Fin Dr) : ℝ) *
            ∑ p1 : Fin a → Fin Dr, f (walkVertex step v p1 (Fin.last a))) := by
        have htail : ∀ p1 : Fin a → Fin Dr,
            (∑ p2 : Fin b → Fin Dr, f (walkVertex step v p1 (Fin.last a))) =
              (Fintype.card (Fin b → Fin Dr) : ℝ) *
                f (walkVertex step v p1 (Fin.last a)) := by
          intro p1
          rw [Finset.sum_const, nsmul_eq_mul]
          simp
        simp_rw [htail]
        rw [← Finset.mul_sum]
      _ = ((D : ℝ) ^ r) ^ b *
            (((D : ℝ) ^ r) ^ a * ((((normalizedAdj G D) ^ r) ^ a) f) v) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        simp only [Fintype.card_fin]
        push_cast
        rw [sum_poweredWalk_last G hreg hDpos r a v f]
        dsimp [Dr]
        simp only [Nat.cast_pow]
      _ = ((D : ℝ) ^ r) ^ (t - 1) *
            ((((normalizedAdj G D) ^ r) ^ a) f) v := by
        calc
          ((D : ℝ) ^ r) ^ b *
              (((D : ℝ) ^ r) ^ a * ((((normalizedAdj G D) ^ r) ^ a) f) v) =
              (((D : ℝ) ^ r) ^ b * ((D : ℝ) ^ r) ^ a) *
                ((((normalizedAdj G D) ^ r) ^ a) f) v := by ring
          _ = ((D : ℝ) ^ r) ^ (b + a) *
                ((((normalizedAdj G D) ^ r) ^ a) f) v := by rw [pow_add]
          _ = ((D : ℝ) ^ r) ^ (t - 1) *
                ((((normalizedAdj G D) ^ r) ^ a) f) v := by
            congr 2
            omega
  change Probability.avg (fun ω : V × (Fin (t - 1) → Fin (D ^ r)) =>
      f (walkVertex (iteratedStep (nbrStep G hreg) r) ω.1 ω.2 j)) = Probability.avg f
  unfold Probability.avg
  change
    (∑ ω : V × (Fin (t - 1) → Fin (D ^ r)),
      f (walkVertex (iteratedStep (nbrStep G hreg) r) ω.1 ω.2 j)) /
        (Fintype.card (V × (Fin (t - 1) → Fin (D ^ r))) : ℝ) =
      (∑ v : V, f v) / (Fintype.card V : ℝ)
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ v : V,
      ∑ cs : Fin (t - 1) → Fin (D ^ r),
        f (walkVertex (iteratedStep (nbrStep G hreg) r) v cs j) =
        ((D : ℝ) ^ r) ^ (t - 1) *
          ((((normalizedAdj G D) ^ r) ^ a) f) v by
      intro v
      simpa [step, Dr] using hfull v]
  rw [Fintype.card_prod]
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  simp only [Fintype.card_fin]
  have hsum :
      ∑ v : V, ((((normalizedAdj G D) ^ r) ^ a) f) v = ∑ v : V, f v := by
    simpa only [pow_mul] using
      (normalizedAdj_sum_eq G hreg hDpos (r * a) f)
  rw [← Finset.mul_sum, hsum]
  field_simp

/-- Equality of finite folds whose step functions agree pointwise. -/
theorem fin_foldl_eq_of_pointwise
    {α : Type} {n : Nat} (F G : α → Fin n → α) (x : α)
    (h : ∀ y i, F y i = G y i) :
    Fin.foldl n F x = Fin.foldl n G x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [Fin.foldl_succ, Fin.foldl_succ, h x 0]
      apply ih
      intro y i
      exact h y i.succ

/-- Transport a finite fold across an equality of its index-set cardinalities. -/
theorem fin_foldl_cast
    {α : Type} {n m : Nat} (h : n = m) (F : α → Fin n → α) (G : α → Fin m → α) (x : α)
    (hfg : ∀ y i, F y i = G y (Fin.cast h i)) :
    Fin.foldl n F x = Fin.foldl m G x := by
  cases h
  apply fin_foldl_eq_of_pointwise F G x
  intro y i
  simpa using hfg y i

/-- The finite fold at the last position is the preceding fold followed by
one final step. -/
theorem fin_foldl_last
    {α : Type} {n : Nat} (F : α → Fin (n + 1) → α) (x : α) :
    Fin.foldl (n + 1) F x =
      F (Fin.foldl n (fun y i => F y i.castSucc) x) (Fin.last n) := by
  induction n generalizing x with
  | zero =>
      rw [Fin.foldl_succ]
      simp
  | succ n ih =>
      rw [Fin.foldl_succ]
      rw [ih (F := fun y i => F y i.succ) (x := F x 0)]
      rw [Fin.foldl_succ]
      congr 1

/-- A finite fold over an appended prefix and suffix factors into the two
successive folds. -/
theorem fin_foldl_append_right
    {α : Type} {D a b : Nat} (step : α → Fin D → α)
    (p : Fin a → Fin D) (q : Fin b → Fin D) (v : α) :
    Fin.foldl (a + b) (fun x i => step x ((Fin.append p q) i)) v =
      Fin.foldl b (fun x i => step x (q i))
        (Fin.foldl a (fun x i => step x (p i)) v) := by
  induction b with
  | zero =>
      rw [Fin.append_right_nil]
      simp
      rfl
  | succ b ih =>
      let qt : Fin b → Fin D := fun i => q i.castSucc
      let qlast : Fin D := q (Fin.last b)
      have hq : q = Fin.snoc qt qlast := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · exact (@Fin.snoc_last b (fun _ => Fin D) qlast qt).symm
        · intro i
          exact (@Fin.snoc_castSucc b (fun _ => Fin D) qlast qt i).symm
      rw [hq]
      rw [Fin.snoc_eq_append]
      have happ := Fin.append_assoc p qt (Fin.cons qlast Fin.elim0)
      let hcast : a + (b + 1) = (a + b) + 1 := by omega
      have hfold :
          Fin.foldl (a + (b + 1))
              (fun x i => step x (Fin.append p (Fin.append qt (Fin.cons qlast Fin.elim0)) i)) v =
            Fin.foldl ((a + b) + 1)
              (fun x i => step x (Fin.append (Fin.append p qt)
                (Fin.cons qlast Fin.elim0) i)) v := by
        apply fin_foldl_cast hcast
        intro y i
        have hi := congrFun happ (Fin.cast hcast i)
        simpa using congrArg (step y) hi.symm
      rw [hfold, fin_foldl_last]
      have hprefix :
          (fun x i => step x
              (Fin.append (Fin.append p qt) (Fin.cons qlast Fin.elim0) i.castSucc)) =
            (fun x i => step x (Fin.append p qt i)) := by
        funext y i
        congr 1
        have hi := Fin.append_left (Fin.append p qt) (Fin.cons qlast Fin.elim0) i
        exact hi
      rw [hprefix]
      have hlast :
          Fin.append (Fin.append p qt) (Fin.cons qlast Fin.elim0)
              (Fin.last (a + b)) = qlast := by
        rw [Fin.append_right_eq_snoc, Fin.snoc_last]
        simp
      rw [hlast, ih qt]
      rw [fin_foldl_last]
      have hqprefix :
          (fun x i => step x (Fin.append qt (Fin.cons qlast Fin.elim0) i.castSucc)) =
            (fun x i => step x (qt i)) := by
        funext y i
        congr 1
        exact Fin.append_left qt (Fin.cons qlast Fin.elim0) i
      rw [hqprefix]
      rw [Fin.append_right_eq_snoc, Fin.snoc_last]
      simp

/-- The endpoint of a walk over an appended sequence is the endpoint of the
prefix followed by the endpoint of the suffix. -/
theorem walkVertex_append_last
    {V : Type} {D a b : Nat} (step : V → Fin D → V) (v : V)
    (p : Fin a → Fin D) (q : Fin b → Fin D) :
    walkVertex step v
        (Equiv.cast (congrArg (fun n => Fin n → Fin D) (by omega))
          (Fin.appendEquiv a b (p, q))) (Fin.last (a + b)) =
      walkVertex step (walkVertex step v p (Fin.last a)) q (Fin.last b) := by
  unfold walkVertex
  simpa using fin_foldl_append_right step p q v

/-- If two choice sequences agree on the first `n` coordinates, their walk
vertices at position `n` agree. -/
theorem walkVertex_prefix_agree
    {V : Type} {D t n : Nat} (step : V → Fin D → V) (v : V)
    (cs : Fin (t - 1) → Fin D) (p : Fin n → Fin D) (hn : n ≤ t - 1) (hnt : n < t)
    (hcs : ∀ i : Fin n, cs ⟨i.1, by omega⟩ = p i) :
    walkVertex step v cs ⟨n, by omega⟩ =
      walkVertex step v p (Fin.last n) := by
  unfold walkVertex
  apply fin_foldl_eq_of_pointwise
  intro x i
  exact congrArg (step x) (hcs i)

/-- Pointwise evaluation of a function transported between finite index types. -/
theorem equiv_cast_fun_apply
    {α : Type} {n m : Nat} (h : n = m) (f : Fin n → α) (i : Fin m) :
    (Equiv.cast (congrArg (fun k => Fin k → α) h) f) i = f (Fin.cast h.symm i) := by
  cases h
  rfl

/-- Pointwise evaluation of a dependent function cast between finite index types. -/
theorem cast_fun_apply
    {α : Type} {n m : Nat} (h : n = m) (f : Fin n → α) (i : Fin m) :
    cast (congrArg (fun k => Fin k → α) h) f i = f (Fin.cast h.symm i) := by
  cases h
  rfl

/-- A walk endpoint is unchanged when its choice sequence is transported along
an equality of finite lengths. -/
theorem walkVertex_cast_last
    {V : Type} {D n m : Nat} (step : V → Fin D → V) (v : V)
    (h : n = m) (p : Fin n → Fin D) :
    walkVertex step v (Equiv.cast (congrArg (fun k => Fin k → Fin D) h) p)
        (Fin.last m) =
      walkVertex step v p (Fin.last n) := by
  unfold walkVertex
  symm
  apply fin_foldl_cast h
  intro y i
  rw [equiv_cast_fun_apply h]
  congr 1

open PCP.Dinur.ConstraintGraph in
/-- For `i ≤ j`, the sum over the sample space of `f` at query `i` times `g` at query `j`
factors into the prefix before `i`, the `j - i` steps between, and the suffix after `j`. -/
theorem poweredQueries_pair_sum
    {V : Type} [Fintype V] [DecidableEq V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat}
    (hreg : G.IsRegularWithLoops D) (hDpos : 0 < D)
    {r t : Nat} (ht : 0 < t) (i j : Fin t) (hij : i.1 ≤ j.1)
    (f g : EuclideanSpace ℝ V) (v : V) :
    ∑ cs : Fin (t - 1) → Fin (D ^ r),
      f (walkVertex (iteratedStep (nbrStep G hreg) r) v cs i) *
        g (walkVertex (iteratedStep (nbrStep G hreg) r) v cs j) =
      ((D : ℝ) ^ r) ^ (t - 1 - j.1) *
        ∑ p1 : Fin i.1 → Fin (D ^ r),
          f (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last i.1)) *
            (((D : ℝ) ^ r) ^ (j.1 - i.1) *
              (((normalizedAdj G D) ^ r) ^ (j.1 - i.1)) g
                (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last i.1))) := by
  let Dr : Nat := D ^ r
  let a : Nat := i.1
  let d : Nat := j.1 - i.1
  let b : Nat := t - 1 - j.1
  have had : a + d = j.1 := by
    dsimp [a, d]
    omega
  have hjb : j.1 + b = t - 1 := by
    dsimp [b]
    omega
  let e1 : (Fin j.1 → Fin Dr) × (Fin b → Fin Dr) ≃
      (Fin (t - 1) → Fin Dr) :=
    (Fin.appendEquiv j.1 b).trans
      (Equiv.cast (congrArg (fun n => Fin n → Fin Dr) hjb))
  let e2 : (Fin a → Fin Dr) × (Fin d → Fin Dr) ≃
      (Fin j.1 → Fin Dr) :=
    (Fin.appendEquiv a d).trans
      (Equiv.cast (congrArg (fun n => Fin n → Fin Dr) had))
  let e : ((Fin a → Fin Dr) × (Fin d → Fin Dr)) × (Fin b → Fin Dr) ≃
      (Fin (t - 1) → Fin Dr) :=
    (e2.prodCongr (Equiv.refl (Fin b → Fin Dr))).trans e1
  let step : V → Fin Dr → V := iteratedStep (nbrStep G hreg) r
  have hprefix : ∀ (p12 : (Fin a → Fin Dr) × (Fin d → Fin Dr))
      (p3 : Fin b → Fin Dr) (k : Fin a),
      e (p12, p3) ⟨k.1, by omega⟩ = p12.1 k := by
    intro p12 p3 k
    dsimp [e, e1, e2]
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
    have hk : Fin.cast hjb.symm ⟨k.1, by omega⟩ =
        Fin.castAdd b (Fin.cast had (Fin.castAdd d k)) := by
      apply Fin.ext
      rfl
    rw [cast_fun_apply hjb]
    change (Fin.appendEquiv j.1 b
        ((Equiv.cast (congrArg (fun n => Fin n → Fin Dr) had)
          (Fin.appendEquiv a d p12)), p3))
        (Fin.cast hjb.symm ⟨k.1, by omega⟩) = p12.1 k
    rw [hk]
    change Fin.append
        (Equiv.cast (congrArg (fun n => Fin n → Fin Dr) had)
          (Fin.appendEquiv a d p12)) p3
        (Fin.castAdd b (Fin.cast had (Fin.castAdd d k))) = p12.1 k
    rw [Fin.append_left]
    rw [equiv_cast_fun_apply had]
    have hk' : Fin.cast had.symm (Fin.cast had (Fin.castAdd d k)) = Fin.castAdd d k := by
      apply Fin.ext
      rfl
    rw [hk']
    change Fin.append p12.1 p12.2 (Fin.castAdd d k) = p12.1 k
    rw [Fin.append_left]
  have hendpoint : ∀ (p12 : (Fin a → Fin Dr) × (Fin d → Fin Dr))
      (p3 : Fin b → Fin Dr),
      walkVertex step v (e (p12, p3)) j =
        walkVertex step (walkVertex step v p12.1 (Fin.last a)) p12.2 (Fin.last d) := by
    intro p12 p3
    have hjq := walkVertex_prefix step v
      (((Equiv.cast (congrArg (fun n => Fin n → Fin Dr) had)
        (Fin.appendEquiv a d p12)), p3)) j hjb rfl
    have hleft :
        walkVertex step v (e (p12, p3)) j =
          walkVertex step v
            (Equiv.cast (congrArg (fun n => Fin n → Fin Dr) had)
              (Fin.appendEquiv a d p12)) (Fin.last j.1) := by
      simpa [e, e1, e2, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.refl_apply] using hjq
    rw [hleft]
    rw [walkVertex_cast_last step v had]
    simpa using (walkVertex_append_last step v p12.1 p12.2)
  calc
    ∑ cs : Fin (t - 1) → Fin Dr,
        f (walkVertex step v cs i) * g (walkVertex step v cs j) =
      ∑ p : ((Fin a → Fin Dr) × (Fin d → Fin Dr)) × (Fin b → Fin Dr),
        f (walkVertex step v (e p) i) * g (walkVertex step v (e p) j) := by
          apply Fintype.sum_equiv e.symm
          intro cs
          rw [Equiv.apply_symm_apply]
    _ = ∑ p12 : (Fin a → Fin Dr) × (Fin d → Fin Dr),
          ∑ p3 : Fin b → Fin Dr,
            f (walkVertex step v p12.1 (Fin.last a)) *
              g (walkVertex step (walkVertex step v p12.1 (Fin.last a))
                p12.2 (Fin.last d)) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro p12 _
          simp_rw [show ∀ p3 : Fin b → Fin Dr,
              walkVertex step v (e (p12, p3)) i =
                walkVertex step v p12.1 (Fin.last a) by
              intro p3
              have hiq := walkVertex_prefix_agree step v
                (e (p12, p3)) p12.1 (by omega) (by omega)
                (fun k => hprefix p12 p3 k)
              simpa [a] using hiq,
            hendpoint p12]
    _ = ((Fintype.card (Fin b → Fin Dr) : ℝ) *
          ∑ p12 : (Fin a → Fin Dr) × (Fin d → Fin Dr),
            f (walkVertex step v p12.1 (Fin.last a)) *
              g (walkVertex step (walkVertex step v p12.1 (Fin.last a))
                p12.2 (Fin.last d))) := by
          have htail : ∀ p12 : (Fin a → Fin Dr) × (Fin d → Fin Dr),
              (∑ p3 : Fin b → Fin Dr,
                f (walkVertex step v p12.1 (Fin.last a)) *
                  g (walkVertex step (walkVertex step v p12.1 (Fin.last a))
                    p12.2 (Fin.last d))) =
                (Fintype.card (Fin b → Fin Dr) : ℝ) *
                  (f (walkVertex step v p12.1 (Fin.last a)) *
                    g (walkVertex step (walkVertex step v p12.1 (Fin.last a))
                      p12.2 (Fin.last d))) := by
            intro p12
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
          simp_rw [htail]
          rw [← Finset.mul_sum]
    _ = ((Fintype.card (Fin b → Fin Dr) : ℝ) *
          ∑ p1 : Fin a → Fin Dr, ∑ p2 : Fin d → Fin Dr,
            f (walkVertex step v p1 (Fin.last a)) *
              g (walkVertex step (walkVertex step v p1 (Fin.last a))
                p2 (Fin.last d))) := by
          rw [Fintype.sum_prod_type]
    _ = ((Fintype.card (Fin b → Fin Dr) : ℝ) *
          ∑ p1 : Fin a → Fin Dr,
            f (walkVertex step v p1 (Fin.last a)) *
              (((D : ℝ) ^ r) ^ d * (((normalizedAdj G D) ^ r) ^ d) g
                (walkVertex step v p1 (Fin.last a)))) := by
          apply congrArg (fun z => (Fintype.card (Fin b → Fin Dr) : ℝ) * z)
          apply Finset.sum_congr rfl
          intro p1 _
          have hinner :
              ∑ p2 : Fin d → Fin Dr,
                  f (walkVertex step v p1 (Fin.last a)) *
                    g (walkVertex step (walkVertex step v p1 (Fin.last a))
                      p2 (Fin.last d)) =
                f (walkVertex step v p1 (Fin.last a)) *
                  (((D : ℝ) ^ r) ^ d * (((normalizedAdj G D) ^ r) ^ d) g
                    (walkVertex step v p1 (Fin.last a))) := by
            rw [← Finset.mul_sum]
            rw [sum_poweredWalk_last G hreg hDpos r d
              (walkVertex step v p1 (Fin.last a)) g]
          exact hinner
    _ = ((D : ℝ) ^ r) ^ b *
          ∑ p1 : Fin a → Fin Dr,
            f (walkVertex step v p1 (Fin.last a)) *
              (((D : ℝ) ^ r) ^ d * (((normalizedAdj G D) ^ r) ^ d) g
                (walkVertex step v p1 (Fin.last a))) := by
          congr 1
          rw [Fintype.card_fun, Fintype.card_fin]
          simp only [Fintype.card_fin]
          push_cast
          dsimp [Dr]
          simp only [Nat.cast_pow]
    _ = _ := by
          simp [a, b, d, Dr, step]

set_option maxHeartbeats 3000000 in
open PCP.Dinur.ConstraintGraph in
/-- For `i ≤ j`, the average over the sample space of `f` at query `i` times `g` at query `j`
is the average over `v` of `f v · (((normalizedAdj G D) ^ r) ^ (j - i) g) v`. -/
theorem poweredQueries_pair_avg
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat}
    (hreg : G.IsRegularWithLoops D) (hDpos : 0 < D)
    {r t : Nat} (ht : 0 < t) (i j : Fin t) (hij : i.1 ≤ j.1)
    (f g : EuclideanSpace ℝ V) :
    Probability.avg (fun ω : PoweredSample V D r t =>
      f (poweredQueries (nbrStep G hreg) ω i) *
        g (poweredQueries (nbrStep G hreg) ω j)) =
      Probability.avg (fun v : V =>
        f v * ((((normalizedAdj G D) ^ r) ^ (j.1 - i.1)) g) v) := by
  let Dr : Nat := D ^ r
  let a : Nat := i.1
  let d : Nat := j.1 - i.1
  let b : Nat := t - 1 - j.1
  have habd : a + d + b = t - 1 := by
    dsimp [a, d, b]
    omega
  let hfun : EuclideanSpace ℝ V :=
    (WithLp.equiv 2 (V → ℝ)).symm (fun v => f v * ((((normalizedAdj G D) ^ r) ^ d) g) v)
  unfold Probability.avg
  change
    (∑ ω : V × (Fin (t - 1) → Fin (D ^ r)),
      f (walkVertex (iteratedStep (nbrStep G hreg) r) ω.1 ω.2 i) *
        g (walkVertex (iteratedStep (nbrStep G hreg) r) ω.1 ω.2 j)) /
        (Fintype.card (V × (Fin (t - 1) → Fin (D ^ r))) : ℝ) =
      (∑ v : V, f v * ((((normalizedAdj G D) ^ r) ^ (j.1 - i.1)) g) v) /
        (Fintype.card V : ℝ)
  rw [Fintype.sum_prod_type]
  have hraw : ∀ v : V,
      ∑ cs : Fin (t - 1) → Fin Dr,
        f (walkVertex (iteratedStep (nbrStep G hreg) r) v cs i) *
          g (walkVertex (iteratedStep (nbrStep G hreg) r) v cs j) =
        ((D : ℝ) ^ r) ^ b *
          ∑ p1 : Fin a → Fin Dr,
            f (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a)) *
              (((D : ℝ) ^ r) ^ d * (((normalizedAdj G D) ^ r) ^ d) g
                (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a))) := by
    intro v
    simpa [a, b, d, Dr] using
      (poweredQueries_pair_sum G hreg hDpos ht i j hij f g v)
  simp_rw [show ∀ v : V,
      ∑ cs : Fin (t - 1) → Fin (D ^ r),
        f (walkVertex (iteratedStep (nbrStep G hreg) r) v cs i) *
          g (walkVertex (iteratedStep (nbrStep G hreg) r) v cs j) =
        ((D : ℝ) ^ r) ^ b *
          ∑ p1 : Fin a → Fin Dr,
            f (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a)) *
              (((D : ℝ) ^ r) ^ d * (((normalizedAdj G D) ^ r) ^ d) g
                (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a))) by
      intro v
      exact hraw v]
  have hprefix : ∀ v : V,
      ∑ p1 : Fin a → Fin Dr,
          f (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a)) *
            (((D : ℝ) ^ r) ^ d * (((normalizedAdj G D) ^ r) ^ d) g
              (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a))) =
        ((D : ℝ) ^ r) ^ d *
          (((D : ℝ) ^ r) ^ a * (((normalizedAdj G D) ^ r) ^ a) hfun v) := by
    intro v
    calc
      ∑ p1 : Fin a → Fin Dr,
          f (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a)) *
            (((D : ℝ) ^ r) ^ d * (((normalizedAdj G D) ^ r) ^ d) g
              (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a))) =
        ((D : ℝ) ^ r) ^ d *
          ∑ p1 : Fin a → Fin Dr,
            f (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a)) *
              ((((normalizedAdj G D) ^ r) ^ d) g
                (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a))) := by
          have hfactor : ∀ p1 : Fin a → Fin Dr,
              f (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a)) *
                (((D : ℝ) ^ r) ^ d * ((((normalizedAdj G D) ^ r) ^ d) g)
                  (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a))) =
                ((D : ℝ) ^ r) ^ d *
                  (f (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a)) *
                    ((((normalizedAdj G D) ^ r) ^ d) g)
                      (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a))) := by
            intro p1
            ring
          simp_rw [hfactor]
          rw [← Finset.mul_sum]
      _ = ((D : ℝ) ^ r) ^ d *
          (((D : ℝ) ^ r) ^ a * (((normalizedAdj G D) ^ r) ^ a) hfun v) := by
          have hsumh := sum_poweredWalk_last G hreg hDpos r a v hfun
          have hsumh' :
              ∑ p1 : Fin a → Fin Dr,
                  f (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a)) *
                    ((((normalizedAdj G D) ^ r) ^ d) g
                      (walkVertex (iteratedStep (nbrStep G hreg) r) v p1 (Fin.last a))) =
                ((D : ℝ) ^ r) ^ a * (((normalizedAdj G D) ^ r) ^ a) hfun v := by
            simpa [hfun] using hsumh
          rw [hsumh']
  simp_rw [hprefix]
  rw [← Finset.mul_sum]
  rw [← Finset.mul_sum]
  rw [← Finset.mul_sum]
  have hsum :
      ∑ v : V, (((normalizedAdj G D) ^ r) ^ a) hfun v = ∑ v : V, hfun v := by
    simpa only [pow_mul] using
      (normalizedAdj_sum_eq G hreg hDpos (r * a) hfun)
  rw [hsum]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  push_cast
  simp only [Fintype.card_fin]
  dsimp [hfun, Dr]
  have hba : b + d + a = t - 1 := by
    dsimp [a, d, b]
    omega
  have hpow :
      ((D : ℝ) ^ r) ^ b *
          (((D : ℝ) ^ r) ^ d *
            (((D : ℝ) ^ r) ^ a *
              ∑ x : V, f x * ((((normalizedAdj G D) ^ r) ^ d) g) x)) =
        ((D : ℝ) ^ r) ^ (t - 1) *
          ∑ x : V, f x * ((((normalizedAdj G D) ^ r) ^ d) g) x := by
    calc
      ((D : ℝ) ^ r) ^ b *
          (((D : ℝ) ^ r) ^ d *
            (((D : ℝ) ^ r) ^ a *
              ∑ x : V, f x * ((((normalizedAdj G D) ^ r) ^ d) g) x)) =
          (((D : ℝ) ^ r) ^ b * ((D : ℝ) ^ r) ^ d * ((D : ℝ) ^ r) ^ a) *
            (∑ x : V, f x * ((((normalizedAdj G D) ^ r) ^ d) g) x) := by ring
      _ = ((D : ℝ) ^ r) ^ (b + d + a) *
            (∑ x : V, f x * ((((normalizedAdj G D) ^ r) ^ d) g) x) := by
          rw [← pow_add, ← pow_add]
      _ = ((D : ℝ) ^ r) ^ (t - 1) *
            (∑ x : V, f x * ((((normalizedAdj G D) ^ r) ^ d) g) x) := by rw [hba]
  rw [hpow]
  field_simp
  simp [d]

set_option maxHeartbeats 2000000 in
/-- The mean square of a coordinate average is `t⁻²` times the sum over all pairs `(i, j)` of
the averages of `x ω i * x ω j`. -/
theorem avg_square_of_coordinate_avg
    {Sample : Type*} [Fintype Sample] [Nonempty Sample]
    {t : Nat} (ht : 0 < t) (x : Sample → Fin t → ℝ) :
    Probability.avg (fun ω : Sample => (Probability.avg (x ω)) ^ (2 : Nat)) =
      (1 / (t : ℝ) ^ (2 : Nat)) *
        ∑ i : Fin t, ∑ j : Fin t,
          Probability.avg (fun ω : Sample => x ω i * x ω j) := by
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have htR : (t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ht)
  have hcard : (Fintype.card (Fin t) : ℝ) = t := by simp
  have hpoint (ω : Sample) :
      (Probability.avg (x ω)) ^ (2 : Nat) =
        (1 / (t : ℝ) ^ (2 : Nat)) *
          (∑ i : Fin t, ∑ j : Fin t, x ω i * x ω j) := by
    simp only [Probability.avg, hcard]
    have hmul :
        (∑ i : Fin t, x ω i) * (∑ j : Fin t, x ω j) =
          ∑ i : Fin t, ∑ j : Fin t, x ω i * x ω j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.mul_sum]
    field_simp [htR]
    rw [← hmul]
    ring
  have hdouble :
      Probability.avg (fun ω : Sample =>
        ∑ i : Fin t, ∑ j : Fin t, x ω i * x ω j) =
        ∑ i : Fin t, ∑ j : Fin t,
          Probability.avg (fun ω : Sample => x ω i * x ω j) := by
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [Probability.avg_sum_comm]
  calc
    Probability.avg (fun ω : Sample => (Probability.avg (x ω)) ^ (2 : Nat)) =
        Probability.avg (fun ω : Sample =>
          (1 / (t : ℝ) ^ (2 : Nat)) *
            (∑ i : Fin t, ∑ j : Fin t, x ω i * x ω j)) := by
      simp_rw [hpoint]
    _ = (1 / (t : ℝ) ^ (2 : Nat)) *
          Probability.avg (fun ω : Sample =>
            ∑ i : Fin t, ∑ j : Fin t, x ω i * x ω j) := by
      rw [Probability.avg_mul_left]
    _ = (1 / (t : ℝ) ^ (2 : Nat)) *
          (∑ i : Fin t, ∑ j : Fin t,
            Probability.avg (fun ω : Sample => x ω i * x ω j)) := by
      rw [hdouble]

set_option maxHeartbeats 3000000 in
open PCP.Dinur.ConstraintGraph in
/-- The variance of the walk average of `f` is `t⁻²` times the sum over all pairs of queries of
their covariances. -/
theorem poweredQueries_centered_sq_fold
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat}
    (hreg : G.IsRegularWithLoops D) (hDpos : 0 < D)
    {r t : Nat} (ht : 0 < t) (f : EuclideanSpace ℝ V) :
    let μ : ℝ := Probability.avg f
    Probability.avg (fun ω : PoweredSample V D r t =>
      (Probability.avg (fun j : Fin t =>
        f (poweredQueries (nbrStep G hreg) ω j)) - μ) ^ (2 : Nat)) =
      (1 / (t : ℝ) ^ (2 : Nat)) *
        ∑ i : Fin t, ∑ j : Fin t,
          Probability.avg (fun ω : PoweredSample V D r t =>
            (f (poweredQueries (nbrStep G hreg) ω i) - μ) *
              (f (poweredQueries (nbrStep G hreg) ω j) - μ)) := by
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hDr : 0 < D ^ r := by positivity
  let : Nonempty (Fin (D ^ r)) := ⟨⟨0, hDr⟩⟩
  let : Nonempty (PoweredSample V D r t) :=
    ⟨(Classical.choice ‹Nonempty V›,
      fun _ => Classical.choice ‹Nonempty (Fin (D ^ r))›)⟩
  let μ : ℝ := Probability.avg f
  let x : PoweredSample V D r t → Fin t → ℝ := fun ω j =>
    f (poweredQueries (nbrStep G hreg) ω j) - μ
  have hfold := avg_square_of_coordinate_avg ht x
  have hcenter (ω : PoweredSample V D r t) :
      Probability.avg (x ω) =
        Probability.avg (fun j : Fin t => f (poweredQueries (nbrStep G hreg) ω j)) - μ := by
    rw [show x ω = (fun j : Fin t =>
      f (poweredQueries (nbrStep G hreg) ω j) - μ) by rfl]
    rw [Probability.avg_sub, Probability.avg_const]
  dsimp [μ]
  rw [show (fun ω : PoweredSample V D r t =>
      (Probability.avg (fun j : Fin t =>
        f (poweredQueries (nbrStep G hreg) ω j)) - Probability.avg f) ^ (2 : Nat)) =
      (fun ω : PoweredSample V D r t => (Probability.avg (x ω)) ^ (2 : Nat)) by
        funext ω
        rw [hcenter]]
  simpa [x, μ] using hfold

set_option maxHeartbeats 3000000 in
open PCP.Dinur.ConstraintGraph in
/-- For `i ≤ j`, the absolute value of the correlation of the centred function `perpVec f`
(`f` minus its mean) at queries `i` and `j` is at most `((lam / D) ^ r) ^ (j - i)` times the
variance `avg (perpVec f)²`. -/
theorem poweredQueries_covariance_abs_le
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat}
    (hreg : G.IsRegularWithLoops D) {lam : ℝ}
    (W : SignedSpectralGapWitness G D lam)
    (hDpos : 0 < D) {r t : Nat} (ht : 0 < t)
    (i j : Fin t) (hij : i.1 ≤ j.1) (f : EuclideanSpace ℝ V) :
    |Probability.avg (fun ω : PoweredSample V D r t =>
        perpVec f (poweredQueries (nbrStep G hreg) ω i) *
          perpVec f (poweredQueries (nbrStep G hreg) ω j))| ≤
      ((lam / (D : ℝ)) ^ r) ^ (j.1 - i.1) *
        Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) := by
  have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hperp := eigenCoord_perpVec_eq_zero G f W.i₀ W.topScale
    W.top_eigenvector_signed
  have hdecay0 := normalizedAdj_pow_perp_norm_le G D lam W.lam_nonneg
    W.gap_lt.le W.i₀ W.gap (perpVec f) hperp (r * (j.1 - i.1))
  have hdecay :
      ‖(((normalizedAdj G D) ^ r) ^ (j.1 - i.1)) (perpVec f)‖ ≤
        ((lam / (D : ℝ)) ^ r) ^ (j.1 - i.1) * ‖perpVec f‖ := by
    calc
      ‖(((normalizedAdj G D) ^ r) ^ (j.1 - i.1)) (perpVec f)‖ =
          ‖((normalizedAdj G D) ^ (r * (j.1 - i.1))) (perpVec f)‖ := by
            rw [pow_mul]
      _ ≤ (lam / (D : ℝ)) ^ (r * (j.1 - i.1)) * ‖perpVec f‖ := hdecay0
      _ = ((lam / (D : ℝ)) ^ r) ^ (j.1 - i.1) * ‖perpVec f‖ := by
        rw [pow_mul]
  have hpow_nonneg : 0 ≤ (lam / (D : ℝ)) ^ r :=
    pow_nonneg (div_nonneg W.lam_nonneg hDreal.le) r
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hpair := poweredQueries_pair_avg (r := r) G hreg hDpos ht i j hij
    (perpVec f) (perpVec f)
  have hinner :
      Probability.avg (fun v : V =>
        perpVec f v * ((((normalizedAdj G D) ^ r) ^ (j.1 - i.1)) (perpVec f)) v) =
        (⟪perpVec f, (((normalizedAdj G D) ^ r) ^ (j.1 - i.1)) (perpVec f)⟫ : ℝ) /
          (Fintype.card V : ℝ) := by
    unfold Probability.avg
    rw [inner_eq_sum_coord]
  have henergy :
      Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) =
        ‖perpVec f‖ ^ (2 : Nat) / (Fintype.card V : ℝ) := by
    unfold Probability.avg
    rw [norm_sq_eq_sum_coord_sq]
  rw [hpair, hinner, abs_div, abs_of_pos hNpos]
  calc
    |⟪perpVec f, (((normalizedAdj G D) ^ r) ^ (j.1 - i.1)) (perpVec f)⟫| /
          (Fintype.card V : ℝ) ≤
        (‖perpVec f‖ *
          ‖(((normalizedAdj G D) ^ r) ^ (j.1 - i.1)) (perpVec f)‖) /
            (Fintype.card V : ℝ) := by
      exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _)
        (le_of_lt hNpos)
    _ ≤ (‖perpVec f‖ *
          (((lam / (D : ℝ)) ^ r) ^ (j.1 - i.1) * ‖perpVec f‖)) /
            (Fintype.card V : ℝ) := by
      gcongr
    _ = ((lam / (D : ℝ)) ^ r) ^ (j.1 - i.1) *
          Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) := by
      rw [henergy]
      ring

set_option maxHeartbeats 2000000 in
/-- For `0 ≤ α < 1`, `∑_{i, j < t} α ^ |i - j| ≤ t · (1 + 2α / (1 - α))`. -/
theorem fin_dist_power_sum_le
    {t : Nat} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∑ i : Fin t, ∑ j : Fin t, α ^ (Nat.dist i.1 j.1) ≤
      (t : ℝ) * (1 + 2 * α / (1 - α)) := by
  induction t with
  | zero => simp
  | succ t iht =>
      rw [Fin.sum_univ_succ]
      rw [Fin.sum_univ_succ]
      simp_rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.dist_zero_left, Nat.dist_zero_right,
        Nat.dist_succ_succ]
      have hden : 0 < 1 - α := by linarith
      have hgeomFin :
          (∑ x : Fin t, α ^ x.1) * (1 - α) = 1 - α ^ t := by
        rw [Fin.sum_univ_eq_sum_range]
        have hgeom := geom_sum_mul α t
        nlinarith
      have hbase : (∑ x : Fin t, α ^ x.1) ≤ 1 / (1 - α) := by
        apply (le_div_iff₀ hden).2
        rw [hgeomFin]
        nlinarith [pow_nonneg hα0 t]
      have htail : (∑ x : Fin t, α ^ (x.1 + 1)) ≤ α / (1 - α) := by
        calc
          (∑ x : Fin t, α ^ (x.1 + 1)) =
              (∑ x : Fin t, α ^ x.1 * α) := by
                apply Finset.sum_congr rfl
                intro x _hx
                rw [pow_succ]
          _ = (∑ x : Fin t, α ^ x.1) * α := by rw [Finset.sum_mul]
          _ = α * (∑ x : Fin t, α ^ x.1) := by ring
          _ ≤ α * (1 / (1 - α)) :=
            mul_le_mul_of_nonneg_left hbase hα0
          _ = α / (1 - α) := by ring
      calc
        α ^ 0 + (∑ x : Fin t, α ^ (x.1 + 1)) +
              (∑ x : Fin t, (α ^ (x.1 + 1) +
                ∑ x_1 : Fin t, α ^ (x.1).dist x_1.1)) =
            1 + 2 * (∑ x : Fin t, α ^ (x.1 + 1)) +
              ∑ x : Fin t, ∑ x_1 : Fin t, α ^ (x.1).dist x_1.1 := by
                rw [Finset.sum_add_distrib]
                ring
        _ ≤ 1 + 2 * (α / (1 - α)) +
              ∑ x : Fin t, ∑ x_1 : Fin t, α ^ (x.1).dist x_1.1 := by
          gcongr
        _ ≤ 1 + 2 * (α / (1 - α)) +
              (t : ℝ) * (1 + 2 * α / (1 - α)) := by
          gcongr
        _ = (↑(t + 1) : ℝ) * (1 + 2 * α / (1 - α)) := by
          push_cast
          ring

set_option maxHeartbeats 4000000 in
open PCP.Dinur.ConstraintGraph in
/-- Second-moment bound for walk averages: if `(lam / D) ^ r ≤ 1/4`, the variance of the average
of `f` over the `t` queries is at most `t⁻² · t · (1 + 2α / (1 - α))` times `avg (perpVec f)²`,
where `α = (lam / D) ^ r`. -/
theorem poweredQueries_centered_square_le
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat}
    (hreg : G.IsRegularWithLoops D) {lam : ℝ}
    (W : SignedSpectralGapWitness G D lam)
    (hDpos : 0 < D) {r t : Nat} (ht : 0 < t)
    (hr : (lam / (D : ℝ)) ^ r ≤ 1 / 4)
    (f : EuclideanSpace ℝ V) :
    let μ : ℝ := Probability.avg f
    Probability.avg (fun ω : PoweredSample V D r t =>
      (Probability.avg (fun j : Fin t =>
        f (poweredQueries (nbrStep G hreg) ω j)) - μ) ^ (2 : Nat)) ≤
      (1 / (t : ℝ) ^ (2 : Nat)) *
        ((t : ℝ) * (1 + 2 * ((lam / (D : ℝ)) ^ r) /
          (1 - ((lam / (D : ℝ)) ^ r)))) *
        Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) := by
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let μ : ℝ := Probability.avg f
  have hstat : statOf f = Probability.avg f := by
    simp [statOf, Probability.avg]
  have hα0 : 0 ≤ (lam / (D : ℝ)) ^ r := by
    have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
    exact pow_nonneg (div_nonneg W.lam_nonneg hDreal.le) r
  have hα1 : (lam / (D : ℝ)) ^ r < 1 := lt_of_le_of_lt hr (by norm_num)
  have henergy_nonneg : 0 ≤ Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) := by
    exact Probability.avg_nonneg (fun v => sq_nonneg _)
  have hcov : ∀ i j : Fin t,
      Probability.avg (fun ω : PoweredSample V D r t =>
        (f (poweredQueries (nbrStep G hreg) ω i) - Probability.avg f) *
          (f (poweredQueries (nbrStep G hreg) ω j) - Probability.avg f)) ≤
        ((lam / (D : ℝ)) ^ r) ^ (Nat.dist i.1 j.1) *
          Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) := by
    intro i j
    by_cases hij : i.1 ≤ j.1
    · have h := poweredQueries_covariance_abs_le (r := r)
        G hreg W hDpos ht i j hij f
      have hle := le_trans (le_abs_self _) h
      simpa [hstat, perpVec_apply, Nat.dist_eq_sub_of_le hij] using hle
    · have hji : j.1 ≤ i.1 := by omega
      have h := poweredQueries_covariance_abs_le (r := r)
        G hreg W hDpos ht j i hji f
      have hle := le_trans (le_abs_self _) h
      have hdist : Nat.dist i.1 j.1 = i.1 - j.1 := by
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hji]
      simpa [hstat, perpVec_apply, mul_comm, hdist] using hle
  have hsum :
      ∑ i : Fin t, ∑ j : Fin t,
        Probability.avg (fun ω : PoweredSample V D r t =>
          (f (poweredQueries (nbrStep G hreg) ω i) - Probability.avg f) *
            (f (poweredQueries (nbrStep G hreg) ω j) - Probability.avg f)) ≤
      (∑ i : Fin t, ∑ j : Fin t,
        ((lam / (D : ℝ)) ^ r) ^ (Nat.dist i.1 j.1)) *
          Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) := by
    calc
      _ ≤ ∑ i : Fin t, ∑ j : Fin t,
          ((lam / (D : ℝ)) ^ r) ^ (Nat.dist i.1 j.1) *
            Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) := by
        apply Finset.sum_le_sum
        intro i _hi
        apply Finset.sum_le_sum
        intro j _hj
        exact hcov i j
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _hi
        rw [Finset.sum_mul]
  have hlag := fin_dist_power_sum_le (t := t)
    ((lam / (D : ℝ)) ^ r) hα0 hα1
  have hbound :
      ∑ i : Fin t, ∑ j : Fin t,
        Probability.avg (fun ω : PoweredSample V D r t =>
          (f (poweredQueries (nbrStep G hreg) ω i) - Probability.avg f) *
            (f (poweredQueries (nbrStep G hreg) ω j) - Probability.avg f)) ≤
      ((t : ℝ) * (1 + 2 * ((lam / (D : ℝ)) ^ r) /
        (1 - ((lam / (D : ℝ)) ^ r)))) *
        Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) := by
    calc
      _ ≤ (∑ i : Fin t, ∑ j : Fin t,
          ((lam / (D : ℝ)) ^ r) ^ (Nat.dist i.1 j.1)) *
            Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) := hsum
      _ ≤ _ := mul_le_mul_of_nonneg_right hlag henergy_nonneg
  dsimp
  rw [poweredQueries_centered_sq_fold G hreg hDpos ht f]
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hscalar : 0 ≤ 1 / (t : ℝ) ^ (2 : Nat) := by positivity
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hbound hscalar

open PCP.Dinur.ConstraintGraph in
/-- If `0 ≤ f ≤ 1`, the variance `avg (perpVec f)²` is at most `1`. -/
theorem perpVec_energy_le_one
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (f : EuclideanSpace ℝ V)
    (hf : ∀ v : V, 0 ≤ f v ∧ f v ≤ 1) :
    Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) ≤ 1 := by
  have hμ0 : 0 ≤ Probability.avg f := by
    exact Probability.avg_nonneg (fun v => (hf v).1)
  have hμ1 : Probability.avg f ≤ 1 := by
    calc
      Probability.avg f ≤ Probability.avg (fun _ : V => (1 : ℝ)) := by
        apply Probability.avg_le_avg
        intro v
        exact (hf v).2
      _ = 1 := Probability.avg_const 1
  have hstat : statOf f = Probability.avg f := by
    simp [statOf, Probability.avg]
  have hpoint : ∀ v : V, (perpVec f v) ^ (2 : Nat) ≤ 1 := by
    intro v
    have hdiff_lo : -1 ≤ perpVec f v := by
      rw [perpVec_apply, hstat]
      linarith [(hf v).1, hμ1]
    have hdiff_hi : perpVec f v ≤ 1 := by
      rw [perpVec_apply, hstat]
      linarith [(hf v).2, hμ0]
    have hprod : 0 ≤ (1 - perpVec f v) * (1 + perpVec f v) := by
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact le_trans (Probability.avg_le_avg hpoint) (le_of_eq (Probability.avg_const 1))

/-! ### The restricted diagonal projection `P_A` -/

/-- The diagonal projection `P_A`: it zeroes the coordinates outside the base event `A`. -/
noncomputable def restrictVec {V : Type} [Fintype V] (A : V → Prop) (x : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V := by
  classical
  exact (WithLp.equiv 2 (V → ℝ)).symm (fun v => if A v then x v else 0)

open Classical in
theorem restrictVec_apply {V : Type} [Fintype V] (A : V → Prop) (x : EuclideanSpace ℝ V)
    (v : V) : restrictVec A x v = if A v then x v else 0 := by
  unfold restrictVec
  rfl

open Classical in
/-- `restrictVec` never increases the norm: it can only zero out coordinates. -/
theorem norm_restrictVec_le {V : Type} [Fintype V] (A : V → Prop) (x : EuclideanSpace ℝ V) :
    ‖restrictVec A x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro v _
  by_cases hA : A v <;> simp [restrictVec_apply, hA, sq_nonneg]

open Classical in
/-- `restrictVec` is additive. -/
theorem restrictVec_add {V : Type} [Fintype V] (A : V → Prop) (x y : EuclideanSpace ℝ V) :
    restrictVec A (x + y) = restrictVec A x + restrictVec A y := by
  ext v
  by_cases hA : A v <;> simp [restrictVec_apply, hA]

/-! ### The restricted operator norm bound

Decompose `f = f_par + f_perp`, with `f_par` the projection onto the signed top eigenvector
(aligned with the all-ones vector) and `f_perp` its orthogonal complement. `M^r` fixes `f_par`
(top eigenvalue `1`, from `W.top_eigenvalue`) and contracts `f_perp` by `(lam/D)^r`
(`normalizedAdj_pow_perp_norm_le`); restricting `f_par` back to `A` contributes at most
`eventProb A · ‖f‖` by Cauchy–Schwarz, using the normalization `topScale² · |V| = 1` of the
signed witness (`top_scale_sq`). -/

set_option maxHeartbeats 4000000 in
open PCP.Dinur.ConstraintGraph in
/-- The restricted operator norm bound: for `f` supported on `A` (`restrictVec A f = f`),
restricting `(normalizedAdj G D) ^ r f` back to `A` gives a vector of norm at most
`(eventProb A + (lam/D)^r) · ‖f‖`. -/
theorem restrictedOperator_norm_le {V S : Type} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} {lam : Real}
    (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D)
    (r : Nat) (A : V → Prop) (f : EuclideanSpace ℝ V) (hf : restrictVec A f = f) :
    ‖restrictVec A (((normalizedAdj G D) ^ r) f)‖ ≤
      (eventProb A + (lam / (D : Real)) ^ r) * ‖f‖ := by
  classical
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hNreal_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  -- The signed top eigenvector, and the mean coefficient `c := ⟪b0, f⟫`.
  set b0 : EuclideanSpace ℝ V :=
      (G.isHermitian_adjCountMatrix.eigenvectorBasis W.i₀ : EuclideanSpace ℝ V) with hb0def
  set c : ℝ := (⟪b0, f⟫ : ℝ) with hcdef
  set fpar : EuclideanSpace ℝ V := c • b0 with hfpardef
  set fperp : EuclideanSpace ℝ V := f - fpar with hfperpdef
  have hsplit : f = fpar + fperp := by rw [hfperpdef]; abel
  have hnormsq_b0 : (‖b0‖ : ℝ) ^ 2 = 1 := normSq_eigenvectorBasis G W.i₀
  have hbb : (⟪b0, b0⟫ : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hnormsq_b0]
  -- `f_perp` has zero `i₀`-eigencoordinate.
  have heigC : G.eigenCoord fperp W.i₀ = 0 := by
    have hunfold : G.eigenCoord fperp W.i₀ = (⟪b0, fperp⟫ : ℝ) := rfl
    rw [hunfold, hfperpdef, inner_sub_right, hfpardef, real_inner_smul_right, hbb, ← hcdef]
    ring
  -- Spectral decay of the perpendicular part.
  have hdecay : ‖((normalizedAdj G D) ^ r) fperp‖ ≤ (lam / (D : ℝ)) ^ r * ‖fperp‖ :=
    normalizedAdj_pow_perp_norm_le G D lam W.lam_nonneg W.gap_lt.le W.i₀ W.gap fperp heigC r
  -- `M` (hence `M^r`) fixes the top eigenvector `b0` (top eigenvalue `D`).
  have hMb0r : ((normalizedAdj G D) ^ r) b0 = b0 := by
    have heig : ((normalizedAdj G D) ^ r) b0 =
        (G.eigenvalues W.i₀ / (D : ℝ)) ^ r • b0 := normalizedAdj_pow_eigen G D W.i₀ r
    rw [heig, W.top_eigenvalue, div_self hDne, one_pow, one_smul]
  have hMfpar : ((normalizedAdj G D) ^ r) fpar = fpar := by
    have hstep : ((normalizedAdj G D) ^ r) fpar = c • (((normalizedAdj G D) ^ r) b0) := by
      rw [hfpardef]; exact map_smul _ c b0
    rw [hstep, hMb0r, ← hfpardef]
  have hMf : ((normalizedAdj G D) ^ r) f = fpar + ((normalizedAdj G D) ^ r) fperp := by
    rw [hsplit, map_add, hMfpar]
  have hrestrict : restrictVec A (((normalizedAdj G D) ^ r) f) =
      restrictVec A fpar + restrictVec A (((normalizedAdj G D) ^ r) fperp) := by
    rw [hMf, restrictVec_add]
  have hnorm1 : ‖restrictVec A (((normalizedAdj G D) ^ r) f)‖ ≤
      ‖restrictVec A fpar‖ + (lam / (D : ℝ)) ^ r * ‖fperp‖ := by
    calc ‖restrictVec A (((normalizedAdj G D) ^ r) f)‖
        = ‖restrictVec A fpar + restrictVec A (((normalizedAdj G D) ^ r) fperp)‖ := by
            rw [hrestrict]
      _ ≤ ‖restrictVec A fpar‖ + ‖restrictVec A (((normalizedAdj G D) ^ r) fperp)‖ :=
            norm_add_le _ _
      _ ≤ ‖restrictVec A fpar‖ + ‖((normalizedAdj G D) ^ r) fperp‖ := by
            have := norm_restrictVec_le A (((normalizedAdj G D) ^ r) fperp)
            linarith
      _ ≤ ‖restrictVec A fpar‖ + (lam / (D : ℝ)) ^ r * ‖fperp‖ := by linarith [hdecay]
  -- The Pythagorean bound `‖f_perp‖ ≤ ‖f‖`.
  have horth : (⟪fpar, fperp⟫ : ℝ) = 0 := by
    have hb0perp : (⟪b0, fperp⟫ : ℝ) = 0 := heigC
    rw [hfpardef, real_inner_smul_left, hb0perp, mul_zero]
  have hpyth : ‖f‖ ^ 2 = ‖fpar‖ ^ 2 + ‖fperp‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth]; ring
  have hfperp_le : ‖fperp‖ ≤ ‖f‖ := by
    have hsq : ‖fperp‖ ^ 2 ≤ ‖f‖ ^ 2 := by nlinarith [sq_nonneg ‖fpar‖]
    rw [show ‖fperp‖ = Real.sqrt (‖fperp‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm,
      show ‖f‖ = Real.sqrt (‖f‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm]
    exact Real.sqrt_le_sqrt hsq
  -- The Cauchy–Schwarz bound `‖restrictVec A f_par‖ ≤ eventProb A · ‖f‖`.
  set mu : ℝ := eventProb A with hmudef
  set Nreal : ℝ := (Fintype.card V : ℝ) with hNrealdef
  set NA : ℝ := ∑ v : V, if A v then (1 : ℝ) else 0 with hNAdef
  set Ssum : ℝ := ∑ v : V, f v with hSsumdef
  have hmu_nonneg : 0 ≤ mu := eventProb_nonneg A
  have hNA : NA = mu * Nreal := by
    rw [hNAdef, hmudef, hNrealdef]
    unfold eventProb Probability.avg
    rw [div_mul_cancel₀]
    exact hNreal_pos.ne'
  have hb0eq : b0 = W.topScale • (indicatorVec (Finset.univ : Finset V)) :=
    W.top_eigenvector_signed
  have hc_eq : c = W.topScale * Ssum := by
    rw [hcdef, hb0eq, real_inner_smul_left]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply, RCLike.star_def, RCLike.conj_to_real]
    apply Finset.sum_congr rfl
    intro v _
    rw [indicatorVec_apply]
    simp [mul_comm]
  set κ : ℝ := c * W.topScale with hκdef
  have hfpareq : fpar = κ • (indicatorVec (Finset.univ : Finset V)) := by
    rw [hfpardef, hb0eq, smul_smul]
  have hfpar_apply : ∀ v : V, restrictVec A fpar v = if A v then κ else 0 := by
    intro v
    rw [restrictVec_apply, hfpareq]
    by_cases hA : A v <;> simp [hA, indicatorVec_apply]
  have hnormsq_fpar : ‖restrictVec A fpar‖ ^ 2 = κ ^ 2 * NA := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), hNAdef, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [hfpar_apply v, Real.norm_eq_abs]
    by_cases hA : A v <;> simp [hA, sq_abs]
  have hf_zero_outside : ∀ v : V, ¬ A v → f v = 0 := by
    intro v hA
    have h1 : restrictVec A f v = f v := by rw [hf]
    rw [restrictVec_apply] at h1
    simpa [hA] using h1.symm
  have hCS : Ssum ^ 2 ≤ NA * ‖f‖ ^ 2 := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun v => if A v then (1 : ℝ) else 0) (fun v => f v)
    have hlhs : (∑ v : V, (if A v then (1:ℝ) else 0) * f v) = Ssum := by
      rw [hSsumdef]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hA : A v <;> simp [hA, hf_zero_outside v]
    have hrhs1 : (∑ v : V, (if A v then (1:ℝ) else 0) ^ 2) = NA := by
      rw [hNAdef]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hA : A v <;> simp [hA]
    have hrhs2 : (∑ v : V, (f v) ^ 2) = ‖f‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      apply Finset.sum_congr rfl
      intro v _
      rw [Real.norm_eq_abs, sq_abs]
    rw [hlhs, hrhs1, hrhs2] at hcs0
    exact hcs0
  have htopScaleSq : (W.topScale) ^ 2 = 1 / Nreal := by
    rw [eq_div_iff hNreal_pos.ne']
    rw [hNrealdef]
    exact W.top_scale_sq
  have hκeq : κ = Ssum / Nreal := by
    have h1 : κ = W.topScale ^ 2 * Ssum := by rw [hκdef, hc_eq]; ring
    rw [h1, htopScaleSq]; ring
  have hSsumNreal : Ssum = κ * Nreal := by rw [hκeq]; field_simp
  have hstep1 : κ ^ 2 * Nreal ≤ mu * ‖f‖ ^ 2 := by
    rw [hSsumNreal, hNA] at hCS
    nlinarith [hCS, hNreal_pos]
  have hgoal_sq : ‖restrictVec A fpar‖ ^ 2 ≤ mu ^ 2 * ‖f‖ ^ 2 := by
    rw [hnormsq_fpar, hNA]
    nlinarith [hstep1, hmu_nonneg, sq_nonneg ‖f‖]
  have hfpar_le : ‖restrictVec A fpar‖ ≤ mu * ‖f‖ := by
    have h1 : ‖restrictVec A fpar‖ = Real.sqrt (‖restrictVec A fpar‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    have h2 : mu * ‖f‖ = Real.sqrt ((mu * ‖f‖) ^ 2) :=
      (Real.sqrt_sq (mul_nonneg hmu_nonneg (norm_nonneg _))).symm
    rw [h1, h2]
    apply Real.sqrt_le_sqrt
    nlinarith [hgoal_sq]
  have hlam_nonneg : (0 : ℝ) ≤ (lam / (D : ℝ)) ^ r * ‖fperp‖ :=
    mul_nonneg (pow_nonneg (div_nonneg W.lam_nonneg (by positivity)) r) (norm_nonneg _)
  calc ‖restrictVec A (((normalizedAdj G D) ^ r) f)‖
      ≤ ‖restrictVec A fpar‖ + (lam / (D : ℝ)) ^ r * ‖fperp‖ := hnorm1
    _ ≤ mu * ‖f‖ + (lam / (D : ℝ)) ^ r * ‖f‖ := by
        have hlamr_nonneg : (0 : ℝ) ≤ (lam / (D : ℝ)) ^ r :=
          pow_nonneg (div_nonneg W.lam_nonneg (by positivity)) r
        exact add_le_add hfpar_le (mul_le_mul_of_nonneg_left hfperp_le hlamr_nonneg)
    _ = (eventProb A + (lam / (D : ℝ)) ^ r) * ‖f‖ := by rw [hmudef]; ring

/-! ### The `k`-transition induction: `qvec` and its norm decay

`qvec G hreg r A k` is the restricted-mass vector after `k` hitter rounds, each an `r`-step
`normalizedAdj` iterate: start with the indicator of `A`, and repeatedly apply one round and then
restrict to `A` (`P_A M^r`). Its norm decays geometrically (`restrictedOperator_norm_le`,
`norm_qvec_le`), and its `v`-th coordinate times `(D^r)^k` counts the walks from `v` that stay in
`A` (`qvec_eq_avgWalk`, proved from `sum_iteratedStep_eq` and `walkVertex_cons`). -/

theorem restrictVec_idem {V : Type} [Fintype V] (A : V → Prop) (x : EuclideanSpace ℝ V) :
    restrictVec A (restrictVec A x) = restrictVec A x := by
  classical
  ext v
  rw [restrictVec_apply, restrictVec_apply]
  by_cases hA : A v <;> simp [hA]

open PCP.Dinur.ConstraintGraph in
/-- The restricted-mass vectors of the hitting estimate: `qvec 0 = P_A 1` and
`qvec (k + 1) = P_A (M^r (qvec k))`, where `M = normalizedAdj G D` and `P_A = restrictVec A`.
By `qvec_eq_avgWalk`, `qvec k v` is the fraction of `k`-round powered walks from `v` that stay in
`A`. -/
noncomputable def qvec {V S : Type} [DecidableEq V] [Fintype V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} (hreg : G.IsRegularWithLoops D)
    (r : Nat) (A : V → Prop) : Nat → EuclideanSpace ℝ V
  | 0 => restrictVec A (indicatorVec (Finset.univ : Finset V))
  | (k + 1) => restrictVec A (((normalizedAdj G D) ^ r) (qvec G hreg r A k))

/-- `qvec` is supported on `A` (each step ends with `restrictVec A`), so restricting it again
changes nothing. -/
theorem restrictVec_qvec_fixed {V S : Type} [DecidableEq V] [Fintype V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} (hreg : G.IsRegularWithLoops D)
    (r : Nat) (A : V → Prop) (k : Nat) :
    restrictVec A (qvec G hreg r A k) = qvec G hreg r A k := by
  cases k with
  | zero => exact restrictVec_idem A _
  | succ k => exact restrictVec_idem A _

open PCP.Dinur.ConstraintGraph in
/-- One round: `‖qvec (k + 1)‖ ≤ (eventProb A + (lam/D)^r) · ‖qvec k‖`. -/
theorem norm_qvec_succ_le {V S : Type} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} {lam : Real} (hreg : G.IsRegularWithLoops D)
    (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (r : Nat) (A : V → Prop) (k : Nat) :
    ‖qvec G hreg r A (k + 1)‖ ≤ (eventProb A + (lam / (D : ℝ)) ^ r) * ‖qvec G hreg r A k‖ := by
  show ‖restrictVec A (((normalizedAdj G D) ^ r) (qvec G hreg r A k))‖ ≤ _
  exact restrictedOperator_norm_le G W hDpos r A (qvec G hreg r A k)
    (restrictVec_qvec_fixed G hreg r A k)

open PCP.Dinur.ConstraintGraph in
/-- If `(lam/D)^r ≤ 1/4` and `eventProb A ≤ 1/2`, then `‖qvec k‖ ≤ (3/4)^k · ‖qvec 0‖`. -/
theorem norm_qvec_le {V S : Type} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} {lam : Real} (hreg : G.IsRegularWithLoops D)
    (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (r : Nat)
    (hr : (lam / (D : Real)) ^ r ≤ 1 / 4) (A : V → Prop) (hmu : eventProb A ≤ 1 / 2) (k : Nat) :
    ‖qvec G hreg r A k‖ ≤ (3 / 4 : Real) ^ k * ‖qvec G hreg r A 0‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc ‖qvec G hreg r A (k + 1)‖
          ≤ (eventProb A + (lam / (D : ℝ)) ^ r) * ‖qvec G hreg r A k‖ :=
            norm_qvec_succ_le G hreg W hDpos r A k
        _ ≤ (3 / 4 : ℝ) * ‖qvec G hreg r A k‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            linarith
        _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ k * ‖qvec G hreg r A 0‖) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 4 : ℝ) ^ (k + 1) * ‖qvec G hreg r A 0‖ := by ring

open PCP.Dinur.ConstraintGraph in
/-- If `eventProb A + (lam/D)^r ≤ theta` with `0 ≤ theta`, then
`‖qvec k‖ ≤ theta^k · ‖qvec 0‖`. `norm_qvec_le` is the case `theta = 3/4`. -/
theorem norm_qvec_le_of_bound {V S : Type} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} {lam theta : Real}
    (hreg : G.IsRegularWithLoops D) (W : SignedSpectralGapWitness G D lam)
    (hDpos : 0 < D) (r : Nat) (A : V → Prop)
    (hbound : eventProb A + (lam / (D : ℝ)) ^ r ≤ theta) (htheta_nonneg : 0 ≤ theta)
    (k : Nat) :
    ‖qvec G hreg r A k‖ ≤ theta ^ k * ‖qvec G hreg r A 0‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc ‖qvec G hreg r A (k + 1)‖
          ≤ (eventProb A + (lam / (D : ℝ)) ^ r) * ‖qvec G hreg r A k‖ :=
            norm_qvec_succ_le G hreg W hDpos r A k
        _ ≤ theta * ‖qvec G hreg r A k‖ :=
            mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
        _ ≤ theta * (theta ^ k * ‖qvec G hreg r A 0‖) :=
            mul_le_mul_of_nonneg_left ih htheta_nonneg
        _ = theta ^ (k + 1) * ‖qvec G hreg r A 0‖ := by ring

/-- Prepending an edge choice `c` and walking `j.succ` steps is walking `j` steps of the tail `cs`
from `step v0 c`. -/
theorem walkVertex_cons {Rand : Type} {D : Nat} (step : Rand → Fin D → Rand)
    (v0 : Rand) (c : Fin D) (k : Nat) (cs : Fin k → Fin D) (j : Fin (k + 1)) :
    walkVertex step v0 (Fin.cons c cs : Fin (k + 1) → Fin D) j.succ =
      walkVertex step (step v0 c) cs j := by
  show Fin.foldl (j.1 + 1) (fun acc i => step acc
      ((Fin.cons c cs : Fin (k + 1) → Fin D) ⟨i.1, by omega⟩)) v0 =
    Fin.foldl j.1 (fun acc i => step acc (cs ⟨i.1, by omega⟩)) (step v0 c)
  rw [Fin.foldl_succ]
  have hbase : (Fin.cons c cs : Fin (k + 1) → Fin D) ⟨(0 : Fin (j.1 + 1)).1, by omega⟩ = c := by
    have h0 : (⟨(0 : Fin (j.1 + 1)).1, by omega⟩ : Fin (k + 1)) = (0 : Fin (k + 1)) := Fin.ext rfl
    rw [h0, Fin.cons_zero]
  rw [hbase]
  congr 1

open PCP.Dinur.ConstraintGraph in
open Classical in
/-- `qvec k v · (D^r)^k` is the number of powered edge-choice sequences of length `k` whose walk
from `v` stays in `A` at all `k + 1` visited vertices. -/
theorem qvec_eq_avgWalk {V S : Type} [DecidableEq V] [Fintype V]
    (G : PCP.Dinur.ConstraintGraph V S) {D : Nat} (hreg : G.IsRegularWithLoops D)
    (hDpos : 0 < D) (r : Nat) (A : V → Prop) :
    ∀ (k : Nat) (v : V),
      qvec G hreg r A k v * ((D : ℝ) ^ r) ^ k =
        ∑ cs : Fin k → Fin (D ^ r),
          (if ∀ j : Fin (k + 1), A (walkVertex (iteratedStep (nbrStep G hreg) r) v cs j)
            then (1 : ℝ) else 0) := by
  classical
  intro k
  induction k with
  | zero =>
      intro v
      have huniq : Unique (Fin 0 → Fin (D ^ r)) := Pi.uniqueOfIsEmpty _
      rw [Fintype.sum_unique]
      simp only [pow_zero, mul_one]
      show restrictVec A (indicatorVec (Finset.univ : Finset V)) v = _
      rw [restrictVec_apply, indicatorVec_apply]
      have h1 : (∀ j : Fin 1, A (walkVertex (iteratedStep (nbrStep G hreg) r) v default j)) ↔
          A v := by
        constructor
        · intro h; have := h ⟨0, by omega⟩; rwa [walkVertex_zero] at this
        · intro h j; have hj0 : j = ⟨0, by omega⟩ := by omega
          rw [hj0, walkVertex_zero]; exact h
      by_cases hA : A v
      · simp [hA, h1.mpr hA]
      · have : ¬ (∀ j : Fin 1, A (walkVertex (iteratedStep (nbrStep G hreg) r) v default j)) :=
          fun h => hA (h1.mp h)
        simp [hA, this]
  | succ k ih =>
      intro v
      set bigstep := iteratedStep (nbrStep G hreg) r with hbigstep
      -- Unfold `qvec (k+1) v` with the neighbour-sum identity `sum_iteratedStep_eq`.
      have hbridge := sum_iteratedStep_eq G hreg hDpos r v (qvec G hreg r A k)
      rw [← hbigstep] at hbridge
      have hqsucc : qvec G hreg r A (k + 1) v * ((D : ℝ) ^ r) ^ (k + 1) =
          if A v then ∑ c : Fin (D ^ r), qvec G hreg r A k (bigstep v c) * ((D:ℝ)^r)^k
          else 0 := by
        show (restrictVec A (((normalizedAdj G D) ^ r) (qvec G hreg r A k)) v) *
            ((D:ℝ)^r)^(k+1) = _
        rw [restrictVec_apply]
        by_cases hA : A v
        · simp only [hA, ite_true]
          have hMval : ((normalizedAdj G D) ^ r) (qvec G hreg r A k) v * (D:ℝ)^r
              = ∑ c : Fin (D ^ r), qvec G hreg r A k (bigstep v c) := by
            rw [hbridge]; ring
          have hM : ((normalizedAdj G D) ^ r) (qvec G hreg r A k) v * ((D:ℝ)^r)^(k+1) =
              (∑ c : Fin (D ^ r), qvec G hreg r A k (bigstep v c)) * ((D:ℝ)^r)^k := by
            rw [← hMval, pow_succ]; ring
          rw [hM, Finset.sum_mul]
        · simp [hA]
      rw [hqsucc]
      by_cases hA : A v
      · simp only [hA, ite_true]
        have hinner : ∀ c : Fin (D ^ r), qvec G hreg r A k (bigstep v c) * ((D:ℝ)^r)^k =
            ∑ cs : Fin k → Fin (D ^ r),
              if ∀ j : Fin (k + 1), A (walkVertex bigstep (bigstep v c) cs j) then (1:ℝ) else 0 :=
          fun c => ih (bigstep v c)
        simp_rw [hinner]
        rw [(Fintype.sum_prod_type
          (f := fun p : Fin (D ^ r) × (Fin k → Fin (D ^ r)) =>
            if ∀ j : Fin (k + 1), A (walkVertex bigstep (bigstep v p.1) p.2 j)
              then (1:ℝ) else 0)).symm]
        apply Fintype.sum_equiv (finSuccSplitEquiv (Fin (D ^ r)) k).symm
        intro p
        obtain ⟨c, cs⟩ := p
        show (if ∀ j : Fin (k + 1), A (walkVertex bigstep (bigstep v c) cs j) then (1:ℝ) else 0)
            = if ∀ j : Fin (k + 2), A (walkVertex bigstep v
                ((finSuccSplitEquiv (Fin (D ^ r)) k).symm (c, cs)) j) then (1:ℝ) else 0
        have hcons : (finSuccSplitEquiv (Fin (D ^ r)) k).symm (c, cs) = Fin.cons c cs := rfl
        rw [hcons]
        have hiff : (∀ j : Fin (k + 2), A (walkVertex bigstep v (Fin.cons c cs) j)) ↔
            (A v ∧ ∀ j : Fin (k + 1), A (walkVertex bigstep (bigstep v c) cs j)) := by
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · have h0 := h ⟨0, by omega⟩
              rwa [walkVertex_zero] at h0
            · intro j
              have hj := h j.succ
              rwa [walkVertex_cons] at hj
          · rintro ⟨h0, h1⟩ j
            refine Fin.cases ?_ (fun i => ?_) j
            · rwa [walkVertex_zero']
            · rw [walkVertex_cons]; exact h1 i
        by_cases hA' : (∀ j : Fin (k + 1), A (walkVertex bigstep (bigstep v c) cs j))
        · have hall : ∀ j : Fin (k + 2), A (walkVertex bigstep v (Fin.cons c cs) j) :=
            hiff.mpr ⟨hA, hA'⟩
          simp [hA', hall]
        · have hnall : ¬ ∀ j : Fin (k + 2), A (walkVertex bigstep v (Fin.cons c cs) j) := by
            intro hcontra; exact hA' (hiff.mp hcontra).2
          simp [hA', hnall]
      · simp only [hA, ite_false]
        symm
        apply Finset.sum_eq_zero
        intro cs' _
        have hnall : ¬ ∀ j : Fin (k + 2), A (walkVertex bigstep v cs' j) := by
          intro hcontra
          have h0 := hcontra ⟨0, by omega⟩
          rw [walkVertex_zero] at h0
          exact hA h0
        simp [hnall]

/-- Two `if`-then-else expressions over the same proposition `P` with different `Decidable P`
instances agree. Used to match the classical instance inside `eventProb` with the instance a
literal `if ∀ j, ... then ... else ...` elaborates to (such as `Nat.decidableForallFin`). -/
theorem ite_decidable_irrelevant {α : Sort*} (P : Prop) (d1 d2 : Decidable P) (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  cases d1 <;> cases d2 <;> simp_all

/-- Event probabilities are at most `1`. Stated for an arbitrary event `P`, so call sites need
not match the `Decidable` instance of their event. -/
theorem eventProb_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    eventProb P ≤ 1 := by
  classical
  unfold eventProb Probability.avg
  rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
  calc (∑ ω : Ω, if P ω then (1:ℝ) else 0) ≤ ∑ _ω : Ω, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro ω _
        by_cases h : P ω <;> simp [h]
    _ = (Fintype.card Ω : ℝ) := by simp

set_option maxHeartbeats 4000000 in
open PCP.Dinur.ConstraintGraph in
open Classical in
/-- Steps 4–5 of the outline: for a `D`-regular graph `G` with a signed spectral-gap witness and
a power `r` with `(lam / D) ^ r ≤ 1/4`, every event `A` with `eventProb A ≤ 1/2` contains all `t`
queries of the powered walk with probability at most `(3/4) ^ (t - 1)`.

The proof writes the probability as the normalized sum of `qvec (t - 1)` (`qvec_eq_avgWalk`),
bounds that sum by `√N · ‖qvec (t - 1)‖` (Cauchy–Schwarz, `sq_sum_le_card_mul_sum_sq`), and
applies the norm decay `norm_qvec_le`. -/
theorem expanderWalk_restrictedHit_le
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat} {lam : Real}
    (hreg : G.IsRegularWithLoops D) (W : SignedSpectralGapWitness G D lam)
    (hDpos : 0 < D)
    (r t : Nat) (hr : (lam / (D : Real)) ^ r ≤ 1 / 4) :
    forall A : V -> Prop, eventProb A ≤ 1 / 2 ->
      eventProb (fun ω : PoweredSample V D r t =>
          forall j : Fin t, A (poweredQueries (nbrStep G hreg) ω j)) ≤
        (3 / 4 : Real) ^ (t - 1) := by
  intro A hmu
  have hNreal_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · -- `t = 0`: `eventProb` is at most `1 = (3/4)^0`.
    subst ht0
    have : Nonempty (PoweredSample V D r 0) := ⟨(Classical.arbitrary V, fun i => i.elim0)⟩
    have hle1 : eventProb (fun ω : PoweredSample V D r 0 =>
        forall j : Fin 0, A (poweredQueries (nbrStep G hreg) ω j)) ≤ 1 :=
      eventProb_le_one _
    simpa using hle1
  · -- `t ≥ 1`: set `k := t - 1`.
    obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    subst hk
    simp only [Nat.add_sub_cancel]
    have hDrpos : (0 : ℝ) < ((D : ℝ) ^ r) ^ k := by positivity
    -- (i) The `eventProb`/`qvec` correspondence.
    have hcard' : (Fintype.card (PoweredSample V D r (k + 1)) : ℝ) =
        (Fintype.card V : ℝ) * ((D : ℝ) ^ r) ^ k := by
      have hcardnat := card_poweredSample (Rand := V) D r (k + 1)
      simp only [Nat.add_sub_cancel] at hcardnat
      rw [hcardnat]; push_cast; ring
    have heventProb_eq : eventProb (fun ω : PoweredSample V D r (k + 1) =>
        ∀ j : Fin (k + 1), A (poweredQueries (nbrStep G hreg) ω j)) =
        (∑ v : V, qvec G hreg r A k v * ((D : ℝ) ^ r) ^ k) /
          ((Fintype.card V : ℝ) * ((D : ℝ) ^ r) ^ k) := by
      unfold eventProb Probability.avg
      rw [hcard']
      congr 1
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      exact (Finset.sum_congr rfl (fun cs _ => ite_decidable_irrelevant _ _ _ _ _)).trans
        (qvec_eq_avgWalk G hreg hDpos r A k v).symm
    -- (ii) `qvec k` is pointwise nonnegative (it is a normalized count of walks).
    have hqnonneg : ∀ v : V, 0 ≤ qvec G hreg r A k v := by
      intro v
      have heq := qvec_eq_avgWalk G hreg hDpos r A k v
      have hsum_nonneg : (0 : ℝ) ≤ ∑ cs : Fin k → Fin (D ^ r),
          (if ∀ j : Fin (k + 1), A (walkVertex (iteratedStep (nbrStep G hreg) r) v cs j)
            then (1 : ℝ) else 0) := by
        apply Finset.sum_nonneg
        intro cs _
        by_cases h : (∀ j : Fin (k + 1), A (walkVertex (iteratedStep (nbrStep G hreg) r) v cs j)) <;>
          simp [h]
      nlinarith [heq, hsum_nonneg, hDrpos]
    -- (iii) Cauchy–Schwarz: `(∑ qvec k)² ≤ N · ‖qvec k‖²`.
    have hCS2 : (∑ v : V, qvec G hreg r A k v) ^ 2 ≤
        (Fintype.card V : ℝ) * ∑ v : V, (qvec G hreg r A k v) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hnormsq : ‖qvec G hreg r A k‖ ^ 2 = ∑ v : V, (qvec G hreg r A k v) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      apply Finset.sum_congr rfl
      intro v _
      rw [Real.norm_eq_abs, sq_abs]
    have hlhs_nonneg : 0 ≤ ∑ v : V, qvec G hreg r A k v := Finset.sum_nonneg (fun v _ => hqnonneg v)
    have hsum_le : (∑ v : V, qvec G hreg r A k v) ≤
        Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖ := by
      have hrhs_nonneg : 0 ≤ Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      have hsq : (∑ v : V, qvec G hreg r A k v) ^ 2 ≤
          (Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hNreal_pos.le, hnormsq]
        exact hCS2
      rw [show (∑ v : V, qvec G hreg r A k v) = Real.sqrt ((∑ v : V, qvec G hreg r A k v) ^ 2)
            from (Real.sqrt_sq hlhs_nonneg).symm,
          show Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖ =
              Real.sqrt ((Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖) ^ 2)
            from (Real.sqrt_sq hrhs_nonneg).symm]
      exact Real.sqrt_le_sqrt hsq
    -- (iv) `‖qvec 0‖ ≤ √N`.
    have hqvec0_normsq_le : ‖qvec G hreg r A 0‖ ^ 2 ≤ (Fintype.card V : ℝ) := by
      show ‖restrictVec A (indicatorVec (Finset.univ : Finset V))‖ ^ 2 ≤ _
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      calc ∑ v : V, ‖restrictVec A (indicatorVec (Finset.univ : Finset V)) v‖ ^ 2
          ≤ ∑ _v : V, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro v _
            rw [restrictVec_apply, indicatorVec_apply]
            by_cases hA : A v <;> simp [hA]
        _ = (Fintype.card V : ℝ) := by simp
    have hqvec0_le : ‖qvec G hreg r A 0‖ ≤ Real.sqrt (Fintype.card V) := by
      rw [show ‖qvec G hreg r A 0‖ = Real.sqrt (‖qvec G hreg r A 0‖ ^ 2)
            from (Real.sqrt_sq (norm_nonneg _)).symm]
      exact Real.sqrt_le_sqrt hqvec0_normsq_le
    -- (v) The geometric decay of `‖qvec k‖`.
    have hdecay := norm_qvec_le G hreg W hDpos r hr A hmu k
    rw [heventProb_eq, div_le_iff₀ (by positivity)]
    calc (∑ v : V, qvec G hreg r A k v * ((D : ℝ) ^ r) ^ k)
        ≤ (Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖) * ((D : ℝ) ^ r) ^ k := by
          rw [← Finset.sum_mul]; gcongr
      _ ≤ (Real.sqrt (Fintype.card V) * ((3 / 4 : ℝ) ^ k * ‖qvec G hreg r A 0‖)) *
            ((D : ℝ) ^ r) ^ k := by
          gcongr
      _ ≤ (Real.sqrt (Fintype.card V) * ((3 / 4 : ℝ) ^ k * Real.sqrt (Fintype.card V))) *
            ((D : ℝ) ^ r) ^ k := by
          gcongr
      _ = (Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V)) *
            ((3 / 4 : ℝ) ^ k * ((D : ℝ) ^ r) ^ k) := by ring
      _ = (Fintype.card V : ℝ) * ((3 / 4 : ℝ) ^ k * ((D : ℝ) ^ r) ^ k) := by
          rw [Real.mul_self_sqrt hNreal_pos.le]
      _ = (3 / 4 : ℝ) ^ k * ((Fintype.card V : ℝ) * ((D : ℝ) ^ r) ^ k) := by ring

set_option maxHeartbeats 4000000 in
open PCP.Dinur.ConstraintGraph in
open Classical in
/-- Steps 4–5 of the outline for base density `s`: if every event `A` with `eventProb A ≤ s`
satisfies `eventProb A + (lam/D)^r ≤ theta`, with `0 ≤ theta`, then every such event contains
all `t` queries of the powered walk with probability at most `theta ^ (t - 1)`. -/
theorem expanderWalk_restrictedHit_le_of_bound
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat} {lam s theta : Real}
    (hreg : G.IsRegularWithLoops D) (W : SignedSpectralGapWitness G D lam)
    (hDpos : 0 < D) (htheta_nonneg : 0 ≤ theta) (r t : Nat)
    (hbound : ∀ A : V → Prop, eventProb A ≤ s →
      eventProb A + (lam / (D : Real)) ^ r ≤ theta) :
    forall A : V -> Prop, eventProb A ≤ s ->
      eventProb (fun ω : PoweredSample V D r t =>
          forall j : Fin t, A (poweredQueries (nbrStep G hreg) ω j)) ≤
        theta ^ (t - 1) := by
  intro A hmu
  have hNreal_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · subst ht0
    have : Nonempty (PoweredSample V D r 0) := ⟨(Classical.arbitrary V, fun i => i.elim0)⟩
    have hle1 : eventProb (fun ω : PoweredSample V D r 0 =>
        forall j : Fin 0, A (poweredQueries (nbrStep G hreg) ω j)) ≤ 1 :=
      eventProb_le_one _
    simpa using hle1
  · obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    subst hk
    simp only [Nat.add_sub_cancel]
    have hDrpos : (0 : ℝ) < ((D : ℝ) ^ r) ^ k := by positivity
    have hcard' : (Fintype.card (PoweredSample V D r (k + 1)) : ℝ) =
        (Fintype.card V : ℝ) * ((D : ℝ) ^ r) ^ k := by
      have hcardnat := card_poweredSample (Rand := V) D r (k + 1)
      simp only [Nat.add_sub_cancel] at hcardnat
      rw [hcardnat]; push_cast; ring
    have heventProb_eq : eventProb (fun ω : PoweredSample V D r (k + 1) =>
        ∀ j : Fin (k + 1), A (poweredQueries (nbrStep G hreg) ω j)) =
        (∑ v : V, qvec G hreg r A k v * ((D : ℝ) ^ r) ^ k) /
          ((Fintype.card V : ℝ) * ((D : ℝ) ^ r) ^ k) := by
      unfold eventProb Probability.avg
      rw [hcard']
      congr 1
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      exact (Finset.sum_congr rfl (fun cs _ => ite_decidable_irrelevant _ _ _ _ _)).trans
        (qvec_eq_avgWalk G hreg hDpos r A k v).symm
    have hqnonneg : ∀ v : V, 0 ≤ qvec G hreg r A k v := by
      intro v
      have heq := qvec_eq_avgWalk G hreg hDpos r A k v
      have hsum_nonneg : (0 : ℝ) ≤ ∑ cs : Fin k → Fin (D ^ r),
          (if ∀ j : Fin (k + 1), A (walkVertex (iteratedStep (nbrStep G hreg) r) v cs j)
            then (1 : ℝ) else 0) := by
        apply Finset.sum_nonneg
        intro cs _
        by_cases h : (∀ j : Fin (k + 1), A (walkVertex (iteratedStep (nbrStep G hreg) r) v cs j)) <;>
          simp [h]
      nlinarith [heq, hsum_nonneg, hDrpos]
    have hCS2 : (∑ v : V, qvec G hreg r A k v) ^ 2 ≤
        (Fintype.card V : ℝ) * ∑ v : V, (qvec G hreg r A k v) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hnormsq : ‖qvec G hreg r A k‖ ^ 2 = ∑ v : V, (qvec G hreg r A k v) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      apply Finset.sum_congr rfl
      intro v _
      rw [Real.norm_eq_abs, sq_abs]
    have hlhs_nonneg : 0 ≤ ∑ v : V, qvec G hreg r A k v := Finset.sum_nonneg (fun v _ => hqnonneg v)
    have hsum_le : (∑ v : V, qvec G hreg r A k v) ≤
        Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖ := by
      have hrhs_nonneg : 0 ≤ Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      have hsq : (∑ v : V, qvec G hreg r A k v) ^ 2 ≤
          (Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hNreal_pos.le, hnormsq]
        exact hCS2
      rw [show (∑ v : V, qvec G hreg r A k v) = Real.sqrt ((∑ v : V, qvec G hreg r A k v) ^ 2)
            from (Real.sqrt_sq hlhs_nonneg).symm,
          show Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖ =
              Real.sqrt ((Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖) ^ 2)
            from (Real.sqrt_sq hrhs_nonneg).symm]
      exact Real.sqrt_le_sqrt hsq
    have hqvec0_normsq_le : ‖qvec G hreg r A 0‖ ^ 2 ≤ (Fintype.card V : ℝ) := by
      show ‖restrictVec A (indicatorVec (Finset.univ : Finset V))‖ ^ 2 ≤ _
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      calc ∑ v : V, ‖restrictVec A (indicatorVec (Finset.univ : Finset V)) v‖ ^ 2
          ≤ ∑ _v : V, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro v _
            rw [restrictVec_apply, indicatorVec_apply]
            by_cases hA : A v <;> simp [hA]
        _ = (Fintype.card V : ℝ) := by simp
    have hqvec0_le : ‖qvec G hreg r A 0‖ ≤ Real.sqrt (Fintype.card V) := by
      rw [show ‖qvec G hreg r A 0‖ = Real.sqrt (‖qvec G hreg r A 0‖ ^ 2)
            from (Real.sqrt_sq (norm_nonneg _)).symm]
      exact Real.sqrt_le_sqrt hqvec0_normsq_le
    have hdecay := norm_qvec_le_of_bound G hreg W hDpos r A (hbound A hmu) htheta_nonneg k
    rw [heventProb_eq, div_le_iff₀ (by positivity)]
    calc (∑ v : V, qvec G hreg r A k v * ((D : ℝ) ^ r) ^ k)
        ≤ (Real.sqrt (Fintype.card V) * ‖qvec G hreg r A k‖) * ((D : ℝ) ^ r) ^ k := by
          rw [← Finset.sum_mul]; gcongr
      _ ≤ (Real.sqrt (Fintype.card V) * (theta ^ k * ‖qvec G hreg r A 0‖)) *
            ((D : ℝ) ^ r) ^ k := by
          gcongr
      _ ≤ (Real.sqrt (Fintype.card V) * (theta ^ k * Real.sqrt (Fintype.card V))) *
            ((D : ℝ) ^ r) ^ k := by
          gcongr
      _ = (Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V)) *
            (theta ^ k * ((D : ℝ) ^ r) ^ k) := by ring
      _ = (Fintype.card V : ℝ) * (theta ^ k * ((D : ℝ) ^ r) ^ k) := by
          rw [Real.mul_self_sqrt hNreal_pos.le]
      _ = theta ^ k * ((Fintype.card V : ℝ) * ((D : ℝ) ^ r) ^ k) := by ring

/-- `AdditiveRandomBitsBound` depends on the base type only through its cardinality. -/
theorem additiveRandomBitsBound_of_card_eq {Rand Rand' Sample : Type}
    [Fintype Rand] [Fintype Rand'] [Fintype Sample] {t : Nat}
    (hcard : Fintype.card Rand = Fintype.card Rand')
    (h : AdditiveRandomBitsBound Rand Sample t) :
    AdditiveRandomBitsBound Rand' Sample t := by
  obtain ⟨C, hC, hle⟩ := h
  exact ⟨C, hC, by rwa [← hcard]⟩

open PCP.Dinur.ConstraintGraph in
/-- A signed spectral-gap witness for every vertex count `N ≥ 2`: a `D`-regular graph on `Fin N`
with `0 < D`, `0 ≤ lam < D`, and a `SignedSpectralGapWitness G D lam`.

It is taken from the Reingold–Vadhan–Wigderson zig-zag construction
(`Expanders.ZigZag.rvwSpectralResidual_of_field` at the field `ZMod 2503`, then
`Expanders.ZigZag.RVWSpectralResidual.signedWitnessAt`), the construction behind
`PCP.Dinur.ConstraintGraph.spectralExpanderFamily`. Unlike the `ExpanderFamily` of
`PCP.Dinur.ConstraintGraph.exists_expanderFamily`, it provides the signed top eigenvector (a top
index `i₀` and a gap for every other eigenvalue) that `expanderWalk_restrictedHit_le` needs. -/
theorem exists_signedSpectralWitness (N : Nat) (hN : 2 ≤ N) :
    ∃ (G : PCP.Dinur.ConstraintGraph (Fin N) Unit) (D : Nat) (lam : Real),
      G.IsRegularWithLoops D ∧ 0 < D ∧ 0 ≤ lam ∧ lam < (D : Real) ∧
        Nonempty (SignedSpectralGapWitness G D lam) := by
  have hc2503 : Fintype.card (ZMod 2503) = 2503 := ZMod.card 2503
  have hcard2500 : 2500 ≤ Fintype.card (ZMod 2503) := by omega
  have hD2 : 2 ≤ Expanders.ZigZag.Dvalc (Fintype.card (ZMod 2503)) := by
    have hqpos : 0 < Fintype.card (ZMod 2503) := by omega
    have hqq : 2 ≤ Fintype.card (ZMod 2503) * Fintype.card (ZMod 2503) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ hqpos)
    exact le_trans hqq (Nat.le_mul_of_pos_left _ (by positivity))
  set Dc := Expanders.ZigZag.Dvalc (Fintype.card (ZMod 2503)) with hDcdef
  set R := Expanders.ZigZag.rvwSpectralResidual_of_field (ZMod 2503) hcard2500 with hRdef
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  set G := PCP.Dinur.ConstraintGraph.addSelfLoopsCount
      (Expanders.ZigZag.supplyGraph hD2 R.Hgraph N) (Expanders.ZigZag.spectralLoopCount Dc) with hGdef
  set D := Expanders.ZigZag.RVWSpectralResidual.specDeg Dc with hDdef
  set lam := Expanders.ZigZag.RVWSpectralResidual.specLam Dc with hlamdef
  have hreg0 : (Expanders.ZigZag.supplyGraph hD2 R.Hgraph N).IsRegularWithLoops (Expanders.ZigZag.uniformDeg Dc) :=
    Expanders.ZigZag.supplyGraph_regular hD2 R.Hgraph N
  have hreg : G.IsRegularWithLoops D := by
    have h1 := isRegularWithLoops_addSelfLoopsCount hreg0 (Expanders.ZigZag.spectralLoopCount Dc)
    have h2 : Expanders.ZigZag.uniformDeg Dc + 2 * Expanders.ZigZag.spectralLoopCount Dc = D := by
      rw [hDdef]
      unfold Expanders.ZigZag.RVWSpectralResidual.specDeg
      rw [Expanders.ZigZag.two_mul_spectralLoopCount]
      ring
    rwa [h2] at h1
  exact ⟨G, D, lam, hreg, Expanders.ZigZag.RVWSpectralResidual.specDeg_pos hD2,
    (Expanders.ZigZag.RVWSpectralResidual.specLam_pos hD2).le, Expanders.ZigZag.RVWSpectralResidual.specLam_lt hD2,
    ⟨R.signedWitnessAt hD2 N hN⟩⟩

/--
Goldreich expander-walk hitter with base density `1/2`, in the form used for Theorem 7 item 1 of
Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error": for `0 < eta ≤ 1` there is a walk
length `t > 0` with `GoldreichWalkLengthBound t eta`, a sample space, and a `t`-query hitter for
base density `1/2` with error `eta` satisfying `AdditiveRandomBitsBound`.

The walk length is an output, not an input: for an arbitrary `t` the statement is false (with
`t = 0` the hitting bound fails for every `eta < 1`).
-/
theorem goldreich_expanderWalk_hitter_half
    (Rand : Type) [Fintype Rand] [Nonempty Rand]
    (eta : Real) (heta_pos : 0 < eta) (heta_le_one : eta <= 1) :
    exists (t : Nat) (Sample : Type) (sampleFintype : Fintype Sample),
      0 < t /\
        GoldreichWalkLengthBound t eta /\
          exists _ : @HitterSampler Rand Sample inferInstance sampleFintype
              t ((1 : Real) / 2) eta,
            @AdditiveRandomBitsBound Rand Sample inferInstance sampleFintype t := by
  classical
  rcases lt_or_ge (Fintype.card Rand) 2 with hlt | hge
  · -- Step 1: the case `N = 1`.
    have hcard1 : Fintype.card Rand = 1 := by
      have h1 : 1 ≤ Fintype.card Rand := Fintype.card_pos
      omega
    exact goldreich_expanderWalk_hitter_half_card_one Rand hcard1 eta heta_pos heta_le_one
  · -- Steps 2–6: the case `N ≥ 2`.
    set N := Fintype.card Rand with hNdef
    -- Step 2: a signed spectral-gap witness on `Fin N`.
    obtain ⟨G, D, lam, hreg, hDpos, hlam0, hlamD, ⟨W⟩⟩ := exists_signedSpectralWitness N hge
    obtain e : Fin N ≃ Rand := Fintype.equivOfCardEq (by rw [Fintype.card_fin])
    obtain ⟨r, hr⟩ := exists_pow_spectralGap_le_quarter hDpos hlamD
    obtain ⟨t, htpos, htheta_le, htbound⟩ := exists_geometric_walkLength
      (by norm_num : (0:Real) < 3 / 4) (by norm_num : (3 / 4 : Real) < 1) heta_pos heta_le_one
    refine ⟨t, PoweredSample (Fin N) D r t, inferInstance, htpos, htbound,
      ⟨fun ω j => e (poweredQueries (nbrStep G hreg) ω j), ?_⟩, ?_⟩
    · -- `sound`: the hitter property, from the spectral estimate.
      intro A hA
      have hAe : eventProb (A ∘ e) ≤ 1 / 2 := by
        rwa [eventProb_equiv e (A ∘ e) A (fun v => Iff.rfl)]
      have hcore := expanderWalk_restrictedHit_le G hreg W hDpos r t hr
        (A ∘ e) hAe
      calc eventProb (fun ω : PoweredSample (Fin N) D r t =>
              forall j : Fin t, A (e (poweredQueries (nbrStep G hreg) ω j)))
          = eventProb (fun ω : PoweredSample (Fin N) D r t =>
              forall j : Fin t, (A ∘ e) (poweredQueries (nbrStep G hreg) ω j)) := rfl
        _ ≤ (3 / 4 : Real) ^ (t - 1) := hcore
        _ ≤ eta := htheta_le
    · -- `AdditiveRandomBitsBound`.
      have hVbound : AdditiveRandomBitsBound (Fin N)
          (PoweredSample (Fin N) D r t) t :=
        additiveRandomBitsBound_poweredSample D r t hDpos
      exact additiveRandomBitsBound_of_card_eq (by rw [Fintype.card_fin]) hVbound

/--
Goldreich expander-walk hitter for base density `0 ≤ s < 1` at a given walk length: if `t > 0` and
`((1 + s) / 2) ^ (t - 1) ≤ eta`, there is a nonempty sample space and a `t`-query hitter for base
density `s` with error `eta` satisfying `AdditiveRandomBitsBound`.
-/
theorem goldreich_expanderWalk_hitter_density_of_walkLength
    (Rand : Type) [Fintype Rand] [Nonempty Rand]
    (s eta : Real) (hs_nonneg : 0 ≤ s) (hs_lt_one : s < 1)
    (t : Nat) (htpos : 0 < t)
    (htheta : ((1 + s) / 2) ^ (t - 1) ≤ eta) :
    exists (Sample : Type) (sampleFintype : Fintype Sample),
      0 < @Fintype.card Sample sampleFintype ∧
        exists _ : @HitterSampler Rand Sample inferInstance sampleFintype t s eta,
          @AdditiveRandomBitsBound Rand Sample inferInstance sampleFintype t := by
  classical
  rcases lt_or_ge (Fintype.card Rand) 2 with hlt | hge
  · have hcard1 : Fintype.card Rand = 1 := by
      have h1 : 1 ≤ Fintype.card Rand := Fintype.card_pos
      omega
    set r₀ : Rand := Classical.arbitrary Rand
    refine ⟨Unit, inferInstance, by simp, ?_, ?_⟩
    · refine ⟨fun (_ : Unit) (_ : Fin t) => r₀, ?_⟩
      intro A hA
      have hAr₀ : ¬ A r₀ :=
        not_of_card_eq_one_eventProb_le_of_lt_one hcard1 hs_lt_one A hA r₀
      have hmono : eventProb (fun _ : Unit => ∀ j : Fin t, A r₀) ≤
          eventProb (fun _ : Unit => False) :=
        eventProb_mono (fun _ h => hAr₀ (h ⟨0, htpos⟩))
      have htheta_nonneg : 0 ≤ (1 + s) / 2 := by linarith
      have heta_nonneg : 0 ≤ eta := le_trans (pow_nonneg htheta_nonneg _) htheta
      calc eventProb (fun _ : Unit => ∀ j : Fin t, A r₀) ≤ eventProb (fun _ : Unit => False) :=
            hmono
        _ = 0 := eventProb_false
        _ ≤ eta := heta_nonneg
    · exact ⟨1, one_pos, by rw [hcard1]; norm_num⟩
  · set N := Fintype.card Rand with hNdef
    have hNpos : 0 < N := by
      rw [hNdef]
      omega
    obtain ⟨G, D, lam, hreg, hDpos, _hlam0, hlamD, ⟨W⟩⟩ := exists_signedSpectralWitness N hge
    obtain e : Fin N ≃ Rand := Fintype.equivOfCardEq (by rw [Fintype.card_fin])
    set gapTarget : Real := (1 - s) / 2 with hgapTarget_def
    have hgapTarget_pos : 0 < gapTarget := by
      rw [hgapTarget_def]
      linarith
    obtain ⟨r, hr⟩ := exists_pow_spectralGap_le hDpos hlamD hgapTarget_pos
    set theta : Real := (1 + s) / 2 with htheta_def
    have htheta_pos : 0 < theta := by
      rw [htheta_def]
      linarith
    have htheta_nonneg : 0 ≤ theta := htheta_pos.le
    have hbound : ∀ A : Fin N → Prop, eventProb A ≤ s →
        eventProb A + (lam / (D : Real)) ^ r ≤ theta := by
      intro A hA
      calc eventProb A + (lam / (D : Real)) ^ r
          ≤ s + gapTarget := add_le_add hA hr
        _ = theta := by rw [hgapTarget_def, htheta_def]; ring
    refine ⟨PoweredSample (Fin N) D r t, inferInstance, ?_, ?_, ?_⟩
    · rw [card_poweredSample, Fintype.card_fin]
      exact Nat.mul_pos hNpos (pow_pos (pow_pos hDpos r) _)
    · refine ⟨fun ω j => e (poweredQueries (nbrStep G hreg) ω j), ?_⟩
      intro A hA
      have hAe : eventProb (A ∘ e) ≤ s := by
        rwa [eventProb_equiv e (A ∘ e) A (fun v => Iff.rfl)]
      have hcore := expanderWalk_restrictedHit_le_of_bound G hreg W hDpos
        htheta_nonneg r t hbound (A ∘ e) hAe
      calc eventProb (fun ω : PoweredSample (Fin N) D r t =>
              forall j : Fin t, A (e (poweredQueries (nbrStep G hreg) ω j)))
          = eventProb (fun ω : PoweredSample (Fin N) D r t =>
              forall j : Fin t, (A ∘ e) (poweredQueries (nbrStep G hreg) ω j)) := rfl
        _ ≤ theta ^ (t - 1) := hcore
        _ ≤ eta := by rwa [htheta_def] at htheta
    · have hVbound : AdditiveRandomBitsBound (Fin N)
          (PoweredSample (Fin N) D r t) t :=
        additiveRandomBitsBound_poweredSample D r t hDpos
      exact additiveRandomBitsBound_of_card_eq (by rw [Fintype.card_fin]) hVbound

/--
Goldreich hitter with a uniform additive-randomness constant for a fixed base density
`0 ≤ s < 1`: there is one `C > 0` such that for every `eta`, every `t > 0` with
`((1 + s) / 2) ^ (t - 1) ≤ eta`, and every finite nonempty `Rand`, there is a nonempty sample
space with a `t`-query hitter for density `s` and error `eta` and
`log₂ |Sample| ≤ log₂ |Rand| + C · t`. The constant comes from the fixed RVW degree and `s`.
This is the form needed for Theorems 6 and 7 of Moshkovitz–Raz, whose random-bit bounds need one
global coefficient rather than the per-input existential of `AdditiveRandomBitsBound`. -/
theorem goldreich_expanderWalk_hitter_density_uniformRandomBits
    (s : Real) (hs_nonneg : 0 ≤ s) (hs_lt_one : s < 1) :
    ∃ C : Real, 0 < C ∧
      ∀ (eta : Real) (t : Nat), 0 < t →
        ((1 + s) / 2) ^ (t - 1) ≤ eta →
      ∀ (Rand : Type) [Fintype Rand] [Nonempty Rand],
        ∃ (Sample : Type) (sampleFintype : Fintype Sample),
          0 < @Fintype.card Sample sampleFintype ∧
            (∃ _ : @HitterSampler Rand Sample inferInstance sampleFintype t s eta,
              Real.log ((@Fintype.card Sample sampleFintype : Nat) : Real) / Real.log 2 ≤
                Real.log ((Fintype.card Rand : Nat) : Real) / Real.log 2 + C * (t : Real)) := by
  classical
  have hcard2500 : 2500 ≤ Fintype.card (ZMod 2503) := by
    rw [ZMod.card 2503]
    norm_num
  have hD2 : 2 ≤ Expanders.ZigZag.Dvalc (Fintype.card (ZMod 2503)) := by
    have hqpos : 0 < Fintype.card (ZMod 2503) := by
      rw [ZMod.card 2503]
      norm_num
    have hqq : 2 ≤ Fintype.card (ZMod 2503) * Fintype.card (ZMod 2503) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ hqpos)
    exact le_trans hqq (Nat.le_mul_of_pos_left _ (by positivity))
  set Dc := Expanders.ZigZag.Dvalc (Fintype.card (ZMod 2503)) with hDcdef
  set R := Expanders.ZigZag.rvwSpectralResidual_of_field (ZMod 2503) hcard2500 with hRdef
  set D := Expanders.ZigZag.RVWSpectralResidual.specDeg Dc with hDdef
  set lam := Expanders.ZigZag.RVWSpectralResidual.specLam Dc with hlamdef
  have hDpos : 0 < D := by
    rw [hDdef]
    exact Expanders.ZigZag.RVWSpectralResidual.specDeg_pos hD2
  have hlamD : lam < (D : Real) := by
    rw [hlamdef, hDdef]
    exact Expanders.ZigZag.RVWSpectralResidual.specLam_lt hD2
  set gapTarget : Real := (1 - s) / 2 with hgapTarget_def
  have hgapTarget_pos : 0 < gapTarget := by
    rw [hgapTarget_def]
    linarith
  obtain ⟨r, hr⟩ := exists_pow_spectralGap_le hDpos hlamD hgapTarget_pos
  set C0 : Real := Real.log ((D : Real) ^ r) / Real.log 2 + 1 with hC0def
  set C : Real := max 1 C0 with hCdef
  have hCpos : 0 < C := by
    rw [hCdef]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro eta t htpos htheta Rand instRand instNonempty
  let : Fintype Rand := instRand
  let : Nonempty Rand := instNonempty
  rcases lt_or_ge (Fintype.card Rand) 2 with hlt | hge
  · have hcard1 : Fintype.card Rand = 1 := by
      have h1 : 1 ≤ Fintype.card Rand := Fintype.card_pos
      omega
    set r₀ : Rand := Classical.arbitrary Rand
    refine ⟨Unit, inferInstance, by simp, ?_, ?_⟩
    · refine ⟨fun (_ : Unit) (_ : Fin t) => r₀, ?_⟩
      intro A hA
      have hAr₀ : ¬ A r₀ :=
        not_of_card_eq_one_eventProb_le_of_lt_one hcard1 hs_lt_one A hA r₀
      have hmono : eventProb (fun _ : Unit => ∀ j : Fin t, A r₀) ≤
          eventProb (fun _ : Unit => False) :=
        eventProb_mono (fun _ h => hAr₀ (h ⟨0, htpos⟩))
      have htheta_nonneg : 0 ≤ (1 + s) / 2 := by linarith
      have heta_nonneg : 0 ≤ eta := le_trans (pow_nonneg htheta_nonneg _) htheta
      calc eventProb (fun _ : Unit => ∀ j : Fin t, A r₀) ≤ eventProb (fun _ : Unit => False) :=
            hmono
        _ = 0 := eventProb_false
        _ ≤ eta := heta_nonneg
    · have ht_nonneg : (0 : Real) ≤ (t : Real) := Nat.cast_nonneg t
      have hCt_nonneg : 0 ≤ C * (t : Real) := mul_nonneg hCpos.le ht_nonneg
      rw [Fintype.card_unit, hcard1]
      norm_num
      exact hCt_nonneg
  · set N := Fintype.card Rand with hNdef
    have hNpos : 0 < N := by
      rw [hNdef]
      omega
    have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    set G := PCP.Dinur.ConstraintGraph.addSelfLoopsCount
        (Expanders.ZigZag.supplyGraph hD2 R.Hgraph N) (Expanders.ZigZag.spectralLoopCount Dc) with hGdef
    have hreg0 : (Expanders.ZigZag.supplyGraph hD2 R.Hgraph N).IsRegularWithLoops
        (Expanders.ZigZag.uniformDeg Dc) :=
      Expanders.ZigZag.supplyGraph_regular hD2 R.Hgraph N
    have hreg : G.IsRegularWithLoops D := by
      have h1 := PCP.Dinur.ConstraintGraph.isRegularWithLoops_addSelfLoopsCount hreg0
        (Expanders.ZigZag.spectralLoopCount Dc)
      have h2 : Expanders.ZigZag.uniformDeg Dc + 2 * Expanders.ZigZag.spectralLoopCount Dc = D := by
        rw [hDdef]
        unfold Expanders.ZigZag.RVWSpectralResidual.specDeg
        rw [Expanders.ZigZag.two_mul_spectralLoopCount]
        ring
      rwa [← hGdef, h2] at h1
    obtain e : Fin N ≃ Rand := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hNdef])
    set theta : Real := (1 + s) / 2 with htheta_def
    have htheta_pos : 0 < theta := by
      rw [htheta_def]
      linarith
    have htheta_nonneg : 0 ≤ theta := htheta_pos.le
    have hbound : ∀ A : Fin N → Prop, eventProb A ≤ s →
        eventProb A + (lam / (D : Real)) ^ r ≤ theta := by
      intro A hA
      calc eventProb A + (lam / (D : Real)) ^ r
          ≤ s + gapTarget := add_le_add hA hr
        _ = theta := by rw [hgapTarget_def, htheta_def]; ring
    refine ⟨PoweredSample (Fin N) D r t, inferInstance, ?_, ?_, ?_⟩
    · rw [card_poweredSample, Fintype.card_fin]
      exact Nat.mul_pos hNpos (pow_pos (pow_pos hDpos r) _)
    · refine ⟨fun ω j => e (poweredQueries (nbrStep G hreg) ω j), ?_⟩
      intro A hA
      have hAe : eventProb (A ∘ e) ≤ s := by
        rwa [eventProb_equiv e (A ∘ e) A (fun v => Iff.rfl)]
      have hcore := expanderWalk_restrictedHit_le_of_bound G hreg
        (R.signedWitnessAt hD2 N (by rw [hNdef]; exact hge)) hDpos htheta_nonneg r t hbound
        (A ∘ e) hAe
      calc eventProb (fun ω : PoweredSample (Fin N) D r t =>
              forall j : Fin t, A (e (poweredQueries (nbrStep G hreg) ω j)))
          = eventProb (fun ω : PoweredSample (Fin N) D r t =>
              forall j : Fin t, (A ∘ e) (poweredQueries (nbrStep G hreg) ω j)) := rfl
        _ ≤ theta ^ (t - 1) := hcore
        _ ≤ eta := by rwa [htheta_def] at htheta
    · have hDrpos : 0 < D ^ r := pow_pos hDpos r
      have hkey := log_card_mul_pow_le N (D ^ r) t hNpos hDrpos
      have hC0_le_C : C0 ≤ C := by
        rw [hCdef]
        exact le_max_right _ _
      have ht_nonneg : (0 : Real) ≤ (t : Real) := Nat.cast_nonneg t
      have hCstep : C0 * (t : Real) ≤ C * (t : Real) :=
        mul_le_mul_of_nonneg_right hC0_le_C ht_nonneg
      rw [card_poweredSample, Fintype.card_fin, hNdef]
      push_cast at hkey ⊢
      rw [← hNdef]
      rw [hC0def] at hCstep
      have htail :
          Real.log (N : Real) / Real.log 2 +
              (Real.log ((D : Real) ^ r) / Real.log 2 + 1) * (t : Real) ≤
            Real.log (N : Real) / Real.log 2 + C * (t : Real) := by
        exact add_le_add le_rfl hCstep
      exact hkey.trans htail

/-- `goldreich_expanderWalk_hitter_density_uniformRandomBits` at fixed `s`, `eta` and `t` with
`t > 0` and `((1 + s) / 2) ^ (t - 1) ≤ eta`: one constant `C > 0` works for every finite nonempty
`Rand`, giving a `t`-query hitter for density `s` and error `eta` with
`log₂ |Sample| ≤ log₂ |Rand| + C · t`. -/
theorem goldreich_expanderWalk_hitter_density_of_walkLength_uniformRandomBits
    (s eta : Real) (hs_nonneg : 0 ≤ s) (hs_lt_one : s < 1)
    (t : Nat) (htpos : 0 < t)
    (htheta : ((1 + s) / 2) ^ (t - 1) ≤ eta) :
    ∃ C : Real, 0 < C ∧
      ∀ (Rand : Type) [Fintype Rand] [Nonempty Rand],
        ∃ (Sample : Type) (sampleFintype : Fintype Sample),
          0 < @Fintype.card Sample sampleFintype ∧
            (∃ _ : @HitterSampler Rand Sample inferInstance sampleFintype t s eta,
              Real.log ((@Fintype.card Sample sampleFintype : Nat) : Real) / Real.log 2 ≤
                Real.log ((Fintype.card Rand : Nat) : Real) / Real.log 2 + C * (t : Real)) := by
  obtain ⟨C, hCpos, hC⟩ :=
    goldreich_expanderWalk_hitter_density_uniformRandomBits s hs_nonneg hs_lt_one
  exact ⟨C, hCpos, hC eta t htpos htheta⟩

/--
Goldreich expander-walk hitter for any fixed base density `0 ≤ s < 1`: for `0 < eta ≤ 1` there is
a walk length `t > 0` with `GoldreichWalkLengthBound t eta`, a sample space, and a `t`-query hitter
for density `s` with error `eta` satisfying `AdditiveRandomBitsBound`.

`goldreich_expanderWalk_hitter_half` is the density-`1/2` case. This version covers a verifier
with any fixed soundness `s < 1`, reduced to error `eta` with only additive randomness, as needed
for Theorem 8.1 of Dinur, "The PCP Theorem by Gap Amplification".
-/
theorem goldreich_expanderWalk_hitter_density
    (Rand : Type) [Fintype Rand] [Nonempty Rand]
    (s eta : Real) (hs_nonneg : 0 ≤ s) (hs_lt_one : s < 1)
    (heta_pos : 0 < eta) (heta_le_one : eta <= 1) :
    exists (t : Nat) (Sample : Type) (sampleFintype : Fintype Sample),
      0 < t /\
        GoldreichWalkLengthBound t eta /\
          exists _ : @HitterSampler Rand Sample inferInstance sampleFintype t s eta,
            @AdditiveRandomBitsBound Rand Sample inferInstance sampleFintype t := by
  classical
  rcases lt_or_ge (Fintype.card Rand) 2 with hlt | hge
  · have hcard1 : Fintype.card Rand = 1 := by
      have h1 : 1 ≤ Fintype.card Rand := Fintype.card_pos
      omega
    set r₀ : Rand := Classical.arbitrary Rand
    refine ⟨1, Unit, inferInstance, one_pos, ⟨1, one_pos, ?_⟩, ?_, ?_⟩
    · have hlog : 0 ≤ Real.log (1 / eta) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ heta_pos]
        linarith
      linarith
    · refine ⟨fun (_ : Unit) (_ : Fin 1) => r₀, ?_⟩
      intro A hA
      have hAr₀ : ¬ A r₀ :=
        not_of_card_eq_one_eventProb_le_of_lt_one hcard1 hs_lt_one A hA r₀
      have hmono : eventProb (fun _ : Unit => ∀ j : Fin 1, A r₀) ≤
          eventProb (fun _ : Unit => False) :=
        eventProb_mono (fun _ h => hAr₀ (h ⟨0, one_pos⟩))
      calc eventProb (fun _ : Unit => ∀ j : Fin 1, A r₀) ≤ eventProb (fun _ : Unit => False) :=
            hmono
        _ = 0 := eventProb_false
        _ ≤ eta := heta_pos.le
    · exact ⟨1, one_pos, by rw [hcard1]; norm_num⟩
  · set N := Fintype.card Rand with hNdef
    obtain ⟨G, D, lam, hreg, hDpos, _hlam0, hlamD, ⟨W⟩⟩ := exists_signedSpectralWitness N hge
    obtain e : Fin N ≃ Rand := Fintype.equivOfCardEq (by rw [Fintype.card_fin])
    set gapTarget : Real := (1 - s) / 2 with hgapTarget_def
    have hgapTarget_pos : 0 < gapTarget := by
      rw [hgapTarget_def]
      linarith
    obtain ⟨r, hr⟩ := exists_pow_spectralGap_le hDpos hlamD hgapTarget_pos
    set theta : Real := (1 + s) / 2 with htheta_def
    have htheta_pos : 0 < theta := by
      rw [htheta_def]
      linarith
    have htheta_nonneg : 0 ≤ theta := htheta_pos.le
    have htheta_lt_one : theta < 1 := by
      rw [htheta_def]
      linarith
    obtain ⟨t, htpos, htheta_le, htbound⟩ :=
      exists_geometric_walkLength htheta_pos htheta_lt_one heta_pos heta_le_one
    have hbound : ∀ A : Fin N → Prop, eventProb A ≤ s →
        eventProb A + (lam / (D : Real)) ^ r ≤ theta := by
      intro A hA
      calc eventProb A + (lam / (D : Real)) ^ r
          ≤ s + gapTarget := add_le_add hA hr
        _ = theta := by rw [hgapTarget_def, htheta_def]; ring
    refine ⟨t, PoweredSample (Fin N) D r t, inferInstance, htpos, htbound,
      ⟨fun ω j => e (poweredQueries (nbrStep G hreg) ω j), ?_⟩, ?_⟩
    · intro A hA
      have hAe : eventProb (A ∘ e) ≤ s := by
        rwa [eventProb_equiv e (A ∘ e) A (fun v => Iff.rfl)]
      have hcore := expanderWalk_restrictedHit_le_of_bound G hreg W hDpos
        htheta_nonneg r t hbound (A ∘ e) hAe
      calc eventProb (fun ω : PoweredSample (Fin N) D r t =>
              forall j : Fin t, A (e (poweredQueries (nbrStep G hreg) ω j)))
          = eventProb (fun ω : PoweredSample (Fin N) D r t =>
              forall j : Fin t, (A ∘ e) (poweredQueries (nbrStep G hreg) ω j)) := rfl
        _ ≤ theta ^ (t - 1) := hcore
        _ ≤ eta := htheta_le
    · have hVbound : AdditiveRandomBitsBound (Fin N)
          (PoweredSample (Fin N) D r t) t :=
        additiveRandomBitsBound_poweredSample D r t hDpos
      exact additiveRandomBitsBound_of_card_eq (by rw [Fintype.card_fin]) hVbound

end

end
end PCP
