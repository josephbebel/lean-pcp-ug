import PCP.Dinur.Powering.WalkMeasure
import PCP.Dinur.Powering.WalkFactorization
import PCP.Dinur.Amplification.RandomWalk
import PCP.Dinur.Spectral.RandomWalkDecay
import PCP.Dinur.Amplification.BinomialConcentration
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Dinur Lemmas 6.2 and 6.3: the first and second moment bounds (Section 6.1)

This module sets up the two moment estimates of the amplification proof in Section 6.1 of
Dinur, *The PCP theorem by gap amplification*, over the uniform walk measure
`WalkMeasure.walkSpace` (length-`t` walks of `G`).  Writing `I = middleWindow t`
for the middle index window (`|I| ≈ √t`), `Nᵢ` for the hit-indicator of the
`i`-th edge (`WalkMeasure.Ni`), and `N = ∑_{i∈I} Nᵢ` (`WalkMeasure.Ncount`):

* **Lemma 6.2 (first moment).**  `E[N] ≥ c₁ · √t · (|F|/|E|)`.
  Via linearity `E[N] = ∑_{i∈I} E[Nᵢ]`, each `E[Nᵢ] ≥ Ω(1)·(|F|/|E|)` (Dinur
  Eq (8): `E[Nᵢ] = (|F|/|E|)·pᵤ·p_v` with `pᵤ, p_v > τ/(2|Σ|)` from the binomial
  Lemma 6.4 and the popular-opinion property Eq (5)), and `|I| ≈ √t` supplies the
  `√t`.

* **Lemma 6.3 (second moment).**  `E[N²] ≤ E[Z²] ≤ c₂ · √t · (|F|/|E|)` in the
  regime `|F|/|E| ≤ 1/√t`, where `Z = ∑_{i∈I} Zᵢ`, `Zᵢ` the indicator that the
  walk's `i`-th edge lies in `F`.  Via `E[Z²] = ∑_{i,j∈I} E[ZᵢZⱼ]`: the diagonal
  is `∑_{i∈I} E[Zᵢ] = |I|·(|F|/|E|)`, and the off-diagonal cross terms are
  bounded by `E[ZᵢZⱼ] ≤ (|F|/|E|)(|F|/|E| + (λ/d)^{|j-i|-1})` (Prop 2.5, the
  spectral mixing bound `randomWalkDecay_prob_le`); the geometric
  tail is summed by `geom_tail_sum_le`, and `|I| ≈ √t`.

## Main results

This file contains the uniform-average lemmas in which the two estimates are stated:

* `walkAvg`: the uniform average of a real-valued statistic over `walkSpace`;
  `walkAvg_eq_weighted` rewrites it into the `∑ w·f` form of `amplification_envelope`
  (weights `w = 1/|walkSpace|`).
* `walkAvg_add`, `walkAvg_sum`, `walkAvg_nonneg`, `walkAvg_mono`: linearity and
  monotonicity of the average.
* `Ncount_real_eq_sum`, `expectNcount_eq_sum_expectNi`: linearity of
  expectation `E[N] = ∑_{i∈I} E[Nᵢ]` (by `walkAvg_sum`).
* `Zi`, `Zcount`, `Ni_le_Zi`, `Ncount_le_Zcount`, `Ncount_sq_le_Zcount_sq`:
  the domination `0 ≤ N ≤ Z` and `N² ≤ Z²`.
* `expectZcountSq_eq_sum`, `expectZcountSq_eq_diag_add_offdiag`: the
  decomposition `E[Z²] = ∑_{i,j} E[ZᵢZⱼ]` and its diagonal/off-diagonal split
  (`E[Z²] = ∑_i E[Zᵢ] + ∑_{i≠j} E[ZᵢZⱼ]`).
* `Zi_sq`, `expectZiZj_diag`: the `{0,1}`-identity `Zᵢ² = Zᵢ` and the diagonal
  `E[Zᵢ Zᵢ] = E[Zᵢ]`.
* `offdiag_sum_le`: the geometric-tail bound `∑_{i≠j} E[ZᵢZⱼ] ≤ |I|²ρ² + |I|·ρ·2/(1-r)`,
  assuming a per-pair bound `hcross`.

The per-index first-moment lower bound `E[Nᵢ] ≥ c·(|F|/|E|)` (Dinur Eq (8)–(10) and
Lemma 6.4), the per-pair cross-term bound `E[ZᵢZⱼ] ≤ (|F|/|E|)(|F|/|E| + (λ/d)^{j-i-1})`
(Prop 2.5), and Lemmas 6.2 and 6.3 themselves are proved in files that import this one:
`expectNi_ge_of_selfLoop` (in `PCP.Dinur.Amplification.FirstMomentFactorization`),
`lemma_6_2_closed` (`PCP.Dinur.Amplification.FirstMomentClosure`),
`crossTerm_le_assembled` (`PCP.Dinur.Amplification.KVector`), and `crossTerm_le_closed` and
`lemma_6_3_closed` (`PCP.Dinur.Amplification.CrossTermClosure`).
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The uniform average over the walk sample space -/

/-- The **uniform average** of a real statistic `f` over the length-`t` walk
sample space `walkSpace P t`: `E_e[f] = (∑_e f e)/|walkSpace|`.  This is the
expectation operator under Dinur's uniform walk measure. -/
noncomputable def walkAvg (P : PoweringData V S) (t : ℕ)
    (f : ((u : V) × (v : V) × P.toGraph.Walk u v) → ℝ) : ℝ :=
  (∑ x ∈ P.walkSpace t, f x) / ((P.walkSpace t).card : ℝ)

/-- The uniform weight `w = 1/|walkSpace|` of a single walk. -/
noncomputable def walkWeight (P : PoweringData V S) (t : ℕ) :
    ((u : V) × (v : V) × P.toGraph.Walk u v) → ℝ :=
  fun _ => (1 : ℝ) / ((P.walkSpace t).card : ℝ)

omit [Fintype S] [DecidableEq S] in
theorem walkWeight_nonneg (P : PoweringData V S) (t : ℕ)
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) :
    0 ≤ P.walkWeight t x := by
  unfold walkWeight
  positivity

omit [Fintype S] [DecidableEq S] in
/-- `walkAvg` is the weighted sum `∑ w·f` with uniform weight `w = 1/|walkSpace|`,
the `(s, w, N)` form of the hypotheses of `amplification_envelope`. -/
theorem walkAvg_eq_weighted (P : PoweringData V S) (t : ℕ)
    (f : ((u : V) × (v : V) × P.toGraph.Walk u v) → ℝ) :
    P.walkAvg t f = ∑ x ∈ P.walkSpace t, P.walkWeight t x * f x := by
  unfold walkAvg walkWeight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [Fintype S] [DecidableEq S] in
/-- Linearity of the average over a sum of two statistics. -/
theorem walkAvg_add (P : PoweringData V S) (t : ℕ)
    (f g : ((u : V) × (v : V) × P.toGraph.Walk u v) → ℝ) :
    P.walkAvg t (fun x => f x + g x) = P.walkAvg t f + P.walkAvg t g := by
  unfold walkAvg
  rw [← add_div, Finset.sum_add_distrib]

omit [Fintype S] [DecidableEq S] in
/-- Linearity of the average over a finite (indexed) sum of statistics. -/
theorem walkAvg_sum (P : PoweringData V S) (t : ℕ) {κ : Type*}
    (I : Finset κ) (f : κ → ((u : V) × (v : V) × P.toGraph.Walk u v) → ℝ) :
    P.walkAvg t (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, P.walkAvg t (f i) := by
  unfold walkAvg
  rw [← Finset.sum_div, Finset.sum_comm]

omit [Fintype S] [DecidableEq S] in
/-- The average of a nonnegative statistic is nonnegative. -/
theorem walkAvg_nonneg (P : PoweringData V S) (t : ℕ)
    (f : ((u : V) × (v : V) × P.toGraph.Walk u v) → ℝ)
    (hf : ∀ x ∈ P.walkSpace t, 0 ≤ f x) :
    0 ≤ P.walkAvg t f := by
  unfold walkAvg
  apply div_nonneg
  · exact Finset.sum_nonneg hf
  · exact Nat.cast_nonneg _

omit [Fintype S] [DecidableEq S] in
/-- Monotonicity of the average: `f ≤ g` pointwise (on the sample space) gives
`E[f] ≤ E[g]`. -/
theorem walkAvg_mono (P : PoweringData V S) (t : ℕ)
    (f g : ((u : V) × (v : V) × P.toGraph.Walk u v) → ℝ)
    (hfg : ∀ x ∈ P.walkSpace t, f x ≤ g x) :
    P.walkAvg t f ≤ P.walkAvg t g := by
  unfold walkAvg
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum hfg) (Nat.cast_nonneg _)

/-! ## First moment: `E[N] = ∑_{i∈I} E[Nᵢ]` (linearity) -/

/-- The count `N(e)`, cast to `ℝ`, is the sum `∑_{i∈I} Nᵢ(e)` of the real indicators. -/
theorem Ncount_real_eq_sum [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) :
    (P.Ncount t sigmaTilde x : ℝ) =
      ∑ i ∈ middleWindow t, (P.Ni t sigmaTilde x i : ℝ) := by
  rw [Ncount, Nat.cast_sum]

/-- The **first moment expectation** `E[N]` under the uniform walk measure. -/
noncomputable def expectNcount [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) : ℝ :=
  P.walkAvg t (fun x => (P.Ncount t sigmaTilde x : ℝ))

/-- The **per-index first moment** `E[Nᵢ]` under the uniform walk measure. -/
noncomputable def expectNi [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) : ℝ :=
  P.walkAvg t (fun x => (P.Ni t sigmaTilde x i : ℝ))

/-- **Linearity of expectation (Dinur Section 6.1).**  `E[N] = ∑_{i∈I} E[Nᵢ]`.
Proof: `N = ∑_{i∈I} Nᵢ` pointwise, then `walkAvg_sum`. -/
theorem expectNcount_eq_sum_expectNi [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.expectNcount t sigmaTilde =
      ∑ i ∈ middleWindow t, P.expectNi t sigmaTilde i := by
  unfold expectNcount expectNi
  rw [show (fun x => (P.Ncount t sigmaTilde x : ℝ)) =
        (fun x => ∑ i ∈ middleWindow t, (P.Ni t sigmaTilde x i : ℝ)) from
      funext fun x => P.Ncount_real_eq_sum t sigmaTilde x]
  exact P.walkAvg_sum t (middleWindow t) (fun i x => (P.Ni t sigmaTilde x i : ℝ))

/-! ## The `F`-intersection indicators `Zᵢ`, `Z = ∑ Zᵢ`, and `N ≤ Z` -/

/-- `Zᵢ(e) = 1` iff the walk's `i`-th edge lies in `F` (i.e. is a `G`-edge whose
base relation rejects `σ = popularOpinion`), else `0` — Dinur Section 6.2.  This
relaxes `Nᵢ` by dropping the two opinion-consistency conditions (clauses 3–4 of
`hitByEdge`), so `Nᵢ ≤ Zᵢ` pointwise. -/
noncomputable def Zi [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) : ℕ :=
  let e := x.2.2
  let σ := P.popularOpinion t sigmaTilde
  if P.toGraph.Adj (e.getVert (i - 1)) (e.getVert i) ∧
      (σ (e.getVert (i - 1)), σ (e.getVert i)) ∉ P.rel (e.getVert (i - 1)) (e.getVert i)
    then 1 else 0

/-- `Z(e) = ∑_{i∈I} Zᵢ(e)` — the number of middle edges of `e` lying in `F`
(Dinur Section 6.2). -/
noncomputable def Zcount [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) : ℕ :=
  ∑ i ∈ middleWindow t, P.Zi t sigmaTilde x i

/-- `Nᵢ ≤ Zᵢ` pointwise: a hit edge (clauses 1–4 of `hitByEdge`) is in particular
an `F`-edge (clauses 1–2 = the `Zᵢ` condition). -/
theorem Ni_le_Zi [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) :
    P.Ni t sigmaTilde x i ≤ P.Zi t sigmaTilde x i := by
  unfold Ni Zi
  by_cases h : P.hitByEdge t sigmaTilde x i
  · -- `Nᵢ = 1`; clauses 1–2 of `hitByEdge` give the `Zᵢ` condition, so `Zᵢ = 1`.
    rw [ite_eq_left h]
    have h' := h
    unfold hitByEdge at h'
    rw [ite_eq_left ⟨h'.1, h'.2.1⟩]
  · -- `Nᵢ = 0 ≤ Zᵢ` regardless of `Zᵢ`.
    rw [ite_eq_right h]
    exact Nat.zero_le _

/-- `N ≤ Z` pointwise (Dinur Section 6.2): `0 ≤ N(e) ≤ Z(e)`. -/
theorem Ncount_le_Zcount [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) :
    P.Ncount t sigmaTilde x ≤ P.Zcount t sigmaTilde x := by
  unfold Ncount Zcount
  exact Finset.sum_le_sum fun i _ => P.Ni_le_Zi t sigmaTilde x i

/-- `N² ≤ Z²` pointwise (in `ℝ`), the domination used to bound `E[N²]` by
`E[Z²]` (Dinur Section 6.2). -/
theorem Ncount_sq_le_Zcount_sq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) :
    (P.Ncount t sigmaTilde x : ℝ) ^ 2 ≤ (P.Zcount t sigmaTilde x : ℝ) ^ 2 := by
  have hle : (P.Ncount t sigmaTilde x : ℝ) ≤ (P.Zcount t sigmaTilde x : ℝ) := by
    exact_mod_cast P.Ncount_le_Zcount t sigmaTilde x
  have hnn : (0 : ℝ) ≤ (P.Ncount t sigmaTilde x : ℝ) := Nat.cast_nonneg _
  nlinarith [hle, hnn]

/-! ## Second moment: `E[Z²] = ∑_{i,j∈I} E[Zᵢ Zⱼ]` -/

/-- The **second moment expectation** `E[N²]` under the uniform walk measure. -/
noncomputable def expectNcountSq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) : ℝ :=
  P.walkAvg t (fun x => (P.Ncount t sigmaTilde x : ℝ) ^ 2)

/-- The **second moment expectation** `E[Z²]` under the uniform walk measure. -/
noncomputable def expectZcountSq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) : ℝ :=
  P.walkAvg t (fun x => (P.Zcount t sigmaTilde x : ℝ) ^ 2)

/-- `E[N²] ≤ E[Z²]` — the domination `Ncount_sq_le_Zcount_sq` averaged. -/
theorem expectNcountSq_le_expectZcountSq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.expectNcountSq t sigmaTilde ≤ P.expectZcountSq t sigmaTilde := by
  unfold expectNcountSq expectZcountSq
  exact P.walkAvg_mono t _ _ fun x _ => P.Ncount_sq_le_Zcount_sq t sigmaTilde x

/-- The **per-pair second moment** `E[Zᵢ Zⱼ]` under the uniform walk measure. -/
noncomputable def expectZiZj [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) : ℝ :=
  P.walkAvg t (fun x => (P.Zi t sigmaTilde x i : ℝ) * (P.Zi t sigmaTilde x j : ℝ))

/-- The per-pair second moment is symmetric: `E[Zᵢ Zⱼ] = E[Zⱼ Zᵢ]`
(commutativity of the `{0,1}` indicator product). -/
theorem expectZiZj_comm [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) :
    P.expectZiZj t sigmaTilde i j = P.expectZiZj t sigmaTilde j i := by
  unfold expectZiZj
  congr 1
  exact funext fun x => mul_comm _ _

/-- The **per-index mean** `E[Zᵢ]` under the uniform walk measure; since `Zᵢ ∈ {0,1}` it
equals the diagonal term `E[Zᵢ Zᵢ]` (`expectZiZj_diag`). -/
noncomputable def expectZi [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) : ℝ :=
  P.walkAvg t (fun x => (P.Zi t sigmaTilde x i : ℝ))

/-- `Zᵢ` is `{0,1}`-valued, so `Zᵢ² = Zᵢ` pointwise; hence the diagonal
`E[Zᵢ Zᵢ] = E[Zᵢ]`. -/
theorem Zi_sq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) :
    (P.Zi t sigmaTilde x i : ℝ) * (P.Zi t sigmaTilde x i : ℝ) =
      (P.Zi t sigmaTilde x i : ℝ) := by
  have hnat : P.Zi t sigmaTilde x i * P.Zi t sigmaTilde x i = P.Zi t sigmaTilde x i := by
    simp only [Zi]
    split <;> simp
  calc (P.Zi t sigmaTilde x i : ℝ) * (P.Zi t sigmaTilde x i : ℝ)
      = ((P.Zi t sigmaTilde x i * P.Zi t sigmaTilde x i : ℕ) : ℝ) := by push_cast; ring
    _ = (P.Zi t sigmaTilde x i : ℝ) := by rw [hnat]

theorem expectZiZj_diag [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) :
    P.expectZiZj t sigmaTilde i i = P.expectZi t sigmaTilde i := by
  unfold expectZiZj expectZi
  congr 1
  exact funext fun x => P.Zi_sq t sigmaTilde x i

/-- **`E[Z²] = ∑_{i,j∈I} E[Zᵢ Zⱼ]`** (Dinur Eq (11), first equality).
Proof: expand `Z² = (∑ᵢ Zᵢ)² = ∑_{i,j} Zᵢ Zⱼ` pointwise, then `walkAvg_sum`
twice. -/
theorem expectZcountSq_eq_sum [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.expectZcountSq t sigmaTilde =
      ∑ i ∈ middleWindow t, ∑ j ∈ middleWindow t,
        P.expectZiZj t sigmaTilde i j := by
  unfold expectZcountSq expectZiZj
  have hpt : (fun x => (P.Zcount t sigmaTilde x : ℝ) ^ 2) =
      (fun x => ∑ i ∈ middleWindow t, ∑ j ∈ middleWindow t,
        (P.Zi t sigmaTilde x i : ℝ) * (P.Zi t sigmaTilde x j : ℝ)) := by
    funext x
    rw [Zcount, Nat.cast_sum, sq, Finset.sum_mul_sum]
  rw [hpt]
  rw [P.walkAvg_sum t (middleWindow t)
      (fun i x => ∑ j ∈ middleWindow t,
        (P.Zi t sigmaTilde x i : ℝ) * (P.Zi t sigmaTilde x j : ℝ))]
  apply Finset.sum_congr rfl
  intro i _
  exact P.walkAvg_sum t (middleWindow t)
    (fun j x => (P.Zi t sigmaTilde x i : ℝ) * (P.Zi t sigmaTilde x j : ℝ))

/-- The **diagonal-extracted** form of Eq (11):
`E[Z²] = ∑_{i∈I} E[Zᵢ] + ∑_{i∈I} ∑_{j∈I, j≠i} E[Zᵢ Zⱼ]`.  Proved from
`expectZcountSq_eq_sum` by splitting the inner sum at `j = i` and using the
diagonal identity `E[Zᵢ Zᵢ] = E[Zᵢ]`. -/
theorem expectZcountSq_eq_diag_add_offdiag [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.expectZcountSq t sigmaTilde =
      (∑ i ∈ middleWindow t, P.expectZi t sigmaTilde i) +
      ∑ i ∈ middleWindow t,
        ∑ j ∈ (middleWindow t).erase i, P.expectZiZj t sigmaTilde i j := by
  rw [expectZcountSq_eq_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.add_sum_erase (middleWindow t) (fun j => P.expectZiZj t sigmaTilde i j) hi]
  rw [P.expectZiZj_diag t sigmaTilde i]

/-! ## Geometric-tail collapse of the cross terms (Section 6.2) -/

/-- A geometric sum `∑_{j∈T} r^{g j}` over a finite index set `T`, where `g` is
injective on `T`, is bounded by `1/(1-r)` (uniformly, regardless of `T`).  This is
the abstract one-sided geometric-tail bound: by injectivity the sum reindexes to
`∑_{k∈image g T} r^k`, a sub-sum of the full geometric series, which `geom_tail_sum_le`
caps at `1/(1-r)`. -/
theorem geom_sum_inj_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (T : Finset ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g T) (m : ℕ)
    (hsub : ∀ j ∈ T, g j < m) :
    (∑ j ∈ T, r ^ g j) ≤ 1 / (1 - r) := by
  -- Reindex by injectivity: ∑_{j∈T} r^{g j} = ∑_{k∈image g T} r^k.
  have himg : (∑ k ∈ T.image g, r ^ k) = ∑ j ∈ T, r ^ g j := Finset.sum_image hg
  calc (∑ j ∈ T, r ^ g j) = ∑ k ∈ T.image g, r ^ k := himg.symm
    _ ≤ ∑ k ∈ Finset.range m, r ^ k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Finset.mem_image] at hk
          obtain ⟨j, hj, rfl⟩ := hk
          exact Finset.mem_range.mpr (hsub j hj)
        · intro k _ _; exact pow_nonneg hr0 k
    _ ≤ 1 / (1 - r) := geom_tail_sum_le hr0 hr1 m

/-- The **two-sided geometric-tail bound** over `(middleWindow t).erase i`.
Splitting the punctured window at `j < i` and `j > i`, the exponent
`|j - i| - 1 = i - j - 1` (resp. `j - i - 1`) is injective on each side and
bounded by `t + 1`; hence each side contributes at most `1/(1-r)` by
`geom_sum_inj_le`, totalling `2/(1-r)`. -/
theorem erase_geom_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t i : ℕ) :
    (∑ j ∈ (middleWindow t).erase i,
        r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) ≤ 2 / (1 - r) := by
  classical
  -- Split the punctured window into the lower (j < i) and upper (j > i) halves.
  set T := (middleWindow t).erase i with hT
  set Tlo := T.filter (fun j => j < i) with hTlo
  set Thi := T.filter (fun j => ¬ j < i) with hThi
  have hsplit : (∑ j ∈ T, r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) =
      (∑ j ∈ Tlo, r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) +
      (∑ j ∈ Thi, r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
    rw [hTlo, hThi, Finset.sum_filter_add_sum_filter_not]
  -- Each j ∈ T satisfies j ≤ t (so j < t+1) and j ≠ i.
  have hjle : ∀ j ∈ T, j ≤ t := by
    intro j hj
    rw [hT, Finset.mem_erase] at hj
    exact (mem_middleWindow.mp hj.2).1
  have hjne : ∀ j ∈ T, j ≠ i := by
    intro j hj
    rw [hT, Finset.mem_erase] at hj
    exact hj.1
  -- Lower half: exponent = i - j - 1, injective and < t+1.
  have hlo : (∑ j ∈ Tlo, r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) ≤ 1 / (1 - r) := by
    have heq : ∀ j ∈ Tlo, Int.natAbs ((j : ℤ) - (i : ℤ)) - 1 = i - j - 1 := by
      intro j hj
      rw [hTlo, Finset.mem_filter] at hj
      have hji : j < i := hj.2
      omega
    rw [Finset.sum_congr rfl (fun j hj => by rw [heq j hj])]
    refine geom_sum_inj_le hr0 hr1 Tlo (fun j => i - j - 1) ?_ (i + 1) ?_
    · intro a ha b hb hab
      simp only [hTlo, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      simp only at hab
      have hai : a < i := ha.2
      have hbi : b < i := hb.2
      omega
    · intro j hj
      rw [hTlo, Finset.mem_filter] at hj
      have hji : j < i := hj.2
      show i - j - 1 < i + 1
      omega
  -- Upper half: exponent = j - i - 1, injective and < t+1.
  have hhi : (∑ j ∈ Thi, r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) ≤ 1 / (1 - r) := by
    have heq : ∀ j ∈ Thi, Int.natAbs ((j : ℤ) - (i : ℤ)) - 1 = j - i - 1 := by
      intro j hj
      rw [hThi, Finset.mem_filter] at hj
      have hgt : i < j := by
        have := hjne j hj.1
        omega
      omega
    rw [Finset.sum_congr rfl (fun j hj => by rw [heq j hj])]
    refine geom_sum_inj_le hr0 hr1 Thi (fun j => j - i - 1) ?_ (t + 1) ?_
    · intro a ha b hb hab
      simp only [hThi, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      simp only at hab
      have hat : a ∈ T := ha.1
      have hbt : b ∈ T := hb.1
      have hagt : i < a := by have := hjne a hat; omega
      have hbgt : i < b := by have := hjne b hbt; omega
      omega
    · intro j hj
      rw [hThi, Finset.mem_filter] at hj
      have hjt : j ≤ t := hjle j hj.1
      have hgt : i < j := by have := hjne j hj.1; omega
      show j - i - 1 < t + 1
      omega
  have hden : 0 < 1 - r := by linarith
  rw [hsplit]
  have : (1 : ℝ) / (1 - r) + 1 / (1 - r) = 2 / (1 - r) := by ring
  linarith [hlo, hhi]

/-- **Geometric-tail bound for the off-diagonal cross terms.**  If every
off-diagonal pair `(i,j)` (`i ≠ j`) has `E[Zᵢ Zⱼ] ≤ ρ·(ρ + r^{|j-i|-1})` with
`0 ≤ r < 1`, then the full off-diagonal sum is bounded by
`|I|² ρ² + |I|·ρ · (2/(1-r))`.

This is the summation step in Dinur's proof of Lemma 6.3: each row contributes a two-sided
geometric tail, `∑_{j≠i} r^{|j-i|-1} ≤ 2/(1-r)` (`erase_geom_tail_le`).  The per-pair bound
itself is `CrossTermClosure.crossTerm_le_closed`. -/
theorem offdiag_sum_le [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (rho r : ℝ)
    (hrho : 0 ≤ rho) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcross : ∀ i ∈ middleWindow t, ∀ j ∈ (middleWindow t).erase i,
      P.expectZiZj t sigmaTilde i j ≤
        rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1))) :
    (∑ i ∈ middleWindow t,
        ∑ j ∈ (middleWindow t).erase i, P.expectZiZj t sigmaTilde i j) ≤
      ((middleWindow t).card : ℝ) ^ 2 * rho ^ 2 +
        ((middleWindow t).card : ℝ) * rho * (2 / (1 - r)) := by
  classical
  set I := middleWindow t with hI
  -- Bound each inner term by the per-pair bound `hcross`.
  have hstep1 : (∑ i ∈ I, ∑ j ∈ I.erase i, P.expectZiZj t sigmaTilde i j) ≤
      ∑ i ∈ I, ∑ j ∈ I.erase i,
        rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hcross i hi j hj
  refine le_trans hstep1 ?_
  -- Split `ρ·(ρ + r^…) = ρ·ρ + ρ·r^…` and bound each piece per row.
  have hden : 0 < 1 - r := by linarith
  have hrow : ∀ i ∈ I,
      (∑ j ∈ I.erase i, rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1))) ≤
        (I.card : ℝ) * rho ^ 2 + rho * (2 / (1 - r)) := by
    intro i hi
    have hsplit : (∑ j ∈ I.erase i, rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1))) =
        (∑ j ∈ I.erase i, rho * rho) +
        rho * (∑ j ∈ I.erase i, r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsplit]
    have hpart1 : (∑ j ∈ I.erase i, rho * rho) ≤ (I.card : ℝ) * rho ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((I.erase i).card : ℝ) ≤ (I.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset i I)
      have hsq : rho * rho = rho ^ 2 := by ring
      rw [hsq]
      apply mul_le_mul_of_nonneg_right hcard (by positivity)
    have hpart2 : rho * (∑ j ∈ I.erase i, r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) ≤
        rho * (2 / (1 - r)) := by
      apply mul_le_mul_of_nonneg_left _ hrho
      rw [hI]
      exact erase_geom_tail_le hr0 hr1 t i
    linarith [hpart1, hpart2]
  refine le_trans (Finset.sum_le_sum hrow) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hexpand : (I.card : ℝ) * ((I.card : ℝ) * rho ^ 2 + rho * (2 / (1 - r))) =
      (I.card : ℝ) ^ 2 * rho ^ 2 + (I.card : ℝ) * rho * (2 / (1 - r)) := by ring
  rw [hexpand]

end PoweringData

end
end PCP.Dinur
