import Hardness.HastadKhot.AlmostDisjoint.Test
import Hardness.HastadKhot.Graph.Fourier
import Hardness.HastadKhot.Graph.Soundness
import Hardness.HastadKhot.Graph.SquaringLemma

/-!
# The complete bipartite graph PCP (Håstad–Khot §3.2.2, Theorem 3.4)

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2.2.

The `k`-iterated **bipartite graph PCP** runs the basic test of §3 on the `k²` pairs `(i, l)`,
using the quadruple `(f_i, f'_i, g_l, g'_l)` — i.e. on the triples

`Z_graph = {(i, i, l) : 1 ≤ i, l ≤ k}`

in the notation of `Hardness.HastadKhot.Iterated.Test`.  Its analysis is the one "analogous to the
Samorodnitsky–Trevisan analysis": the reduction (Lemma 3.5, which the paper quotes from
Samorodnitsky–Trevisan) of an arbitrary nonempty `S` to a complete bipartite `S' = [2] × [d]` by
Cauchy–Schwarz, and then the paper's computation of `T_{2d}` and of the success probability of the
decoded strategy.

## Main results

* `card_Zgraph`: the test reads `k²` pairs, so `4k + k²` bits.
* `graphTest_complete`: perfect completeness.
* `Zbip`: the complete bipartite pattern, and its basic properties.
* `graph_TS_sq_le_abs_bipartite`: Lemma 3.5, proved from the two halves in
  `Hardness.HastadKhot.Graph.SquaringLemma`.
* `abs_TS_Zbip_le_bipTermSum`: the upper estimate for `|T_{2d}|`, from
  `Hardness.HastadKhot.Graph.Fourier`.
* `exists_strategy_graph_TS_pow`, `graphTest_sound`, `graphTest_gap`: Theorem 3.4.

Lemma 3.5 is cited, not proved, in the paper; here it is proved.  The cancellation of the
`B_l(g_l)` factors in `T_{2d}` (`testProduct_mul_testProduct_cancel_g`,
`accSign_mul_accSign_cancel_g`) is in `Hardness.HastadKhot.Graph.Fourier`.
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators

noncomputable section

/-! ## The pair set of the bipartite graph test -/

/-- **The triple set of the bipartite graph PCP**: `{(i, i, l)}`, i.e. all `k²` pairs `(i, l)`,
with the two `U`-side functions carrying the *same* index. -/
def Zgraph (k : ℕ) : Finset (Fin k × Fin k × Fin k) :=
  Finset.univ.filter (fun t => t.1 = t.2.1)

theorem mem_Zgraph {k : ℕ} {t : Fin k × Fin k × Fin k} : t ∈ Zgraph k ↔ t.1 = t.2.1 := by
  simp [Zgraph]

/-- **The test reads `4k + k²` bits**: there are exactly `k²` pairs. -/
theorem card_Zgraph (k : ℕ) : (Zgraph k).card = k * k := by
  classical
  have hbij : (Finset.univ : Finset (Fin k × Fin k)).card = (Zgraph k).card := by
    refine Finset.card_bij (fun il _ => (il.1, il.1, il.2)) ?_ ?_ ?_
    · intro il _
      exact mem_Zgraph.mpr rfl
    · intro il _ il' _ heq
      have h1 : il.1 = il'.1 := congrArg (fun t => t.1) heq
      have h2 : il.2 = il'.2 := congrArg (fun t => t.2.2) heq
      exact Prod.ext h1 h2
    · intro t ht
      obtain ⟨i, j, l⟩ := t
      have h : i = j := mem_Zgraph.mp ht
      subst h
      exact ⟨(i, l), Finset.mem_univ _, rfl⟩
  rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-! ## Perfect completeness -/

section Complete

variable {Var : Type*} [Fintype Var] [DecidableEq Var]

/-- **Perfect completeness of the bipartite graph PCP** (Theorem 3.4, first half).  "The
completeness is again not difficult": every one of the `k²` basic tests accepts an honest
long-code proof pointwise. -/
theorem graphTest_complete (φ : CNF3 Var) [NeZero φ.numClauses] {τ : Var → Bool}
    (hτ : φ.SatBy τ) (u k : ℕ) :
    iterAcceptProb (twoPP φ u) (honestProof φ τ u) (Zgraph k) = 1 :=
  iterAcceptProb_dictator_eq_one (twoPP φ u) _ (Zgraph k) fun x y hq => honest_wins φ hτ u x y hq

end Complete

/-! ## The complete bipartite pattern `[2] × [d]`

The Samorodnitsky–Trevisan reduction replaces an arbitrary nonempty `S` by the edge set of a
complete bipartite graph on `[2] × [d]`, at the cost of a square root.  In the notation of
`Hardness.HastadKhot.Iterated.Test` that edge set is the triple set below.

The reduction produces a *fresh* left index `2`, obtained from a second independent copy of
`(f_1, f'_1)`; so it lands in the `m`-iterated test for an `m ≥ 2` which need not be the `k` one
started from.  `TS` is defined for any number of iterations and the `W_l` are exchangeable, so
this costs nothing, but it is why `graph_TS_sq_le_abs_bipartite` below is stated at `k + 2`. -/

/-- **The complete bipartite pattern on `[2] × [d]`**, as a triple set of the `m`-iterated test:
the pairs `(i, l)` with `i < 2` and `l < d`, with the two `U`-side functions carrying the same
index (so that it is a pattern of the *bipartite graph* test, `Zbip_subset_Zgraph`). -/
def Zbip (m d : ℕ) : Finset (Fin m × Fin m × Fin m) :=
  Finset.univ.filter (fun t => t.1 = t.2.1 ∧ t.1.val < 2 ∧ t.2.2.val < d)

theorem mem_Zbip {m d : ℕ} {t : Fin m × Fin m × Fin m} :
    t ∈ Zbip m d ↔ (t.1 = t.2.1 ∧ t.1.val < 2 ∧ t.2.2.val < d) := by
  simp [Zbip]

theorem Zbip_subset_Zgraph (m d : ℕ) : Zbip m d ⊆ Zgraph m := fun _ ht =>
  mem_Zgraph.mpr (mem_Zbip.mp ht).1

/-- `[2] × [d]` is a nonempty pattern as soon as there is an index to put in it. -/
theorem Zbip_nonempty {m d : ℕ} (hm : 0 < m) (hd : 0 < d) : (Zbip m d).Nonempty := by
  refine ⟨(⟨0, hm⟩, ⟨0, hm⟩, ⟨0, hm⟩), ?_⟩
  exact mem_Zbip.mpr ⟨rfl, by norm_num, hd⟩

/-- **The effective number of columns is `min d m`, not `d`.**  The filter `t.2.2.val < d` ranges
over `Fin m`, so at `d > m` it is vacuous and `Zbip m d = Zbip m m`.  The paper's split of the
estimate for `|T_{2d}|` on the parity of `d` is therefore a split on the parity of the number of
*columns*, i.e. on `min d m`. -/
theorem Zbip_eq_min (m d : ℕ) : Zbip m d = Zbip m (min d m) := by
  classical
  ext t
  simp only [mem_Zbip, lt_min_iff, and_congr_right_iff]
  intro _ _
  constructor
  · exact fun h => ⟨h, t.2.2.isLt⟩
  · exact fun h => h.1

theorem one_le_min_of {m d : ℕ} (hm : 2 ≤ m) (hd : 0 < d) : 1 ≤ min d m := le_min hd (by omega)

/-! ## The core estimates

The analysis of §3.2.2 splits into two independent pieces.  The first is the lemma the paper
quotes from Samorodnitsky–Trevisan, proved in `Hardness.HastadKhot.Graph.SquaringLemma` and
assembled here as `graph_TS_sq_le_abs_bipartite`; the second is the paper's own estimate of
`|T_{2d}|` for the complete bipartite pattern, proved in `Hardness.HastadKhot.Graph.Fourier` and
used here as `abs_TS_Zbip_le_bipTermSum`.  `exists_strategy_graph_TS_pow`, which the soundness
theorem uses, is proved from the two. -/

/-- **The Samorodnitsky–Trevisan squaring lemma**, Lemma 3.5 of Håstad–Khot ("For any nonempty
`S`, there is an integer `d` such that `|T_S| ≤ |T_{2d}|^{1/2}`"), stated here in the equivalent
squared form: for nonempty `S ⊆ Z_graph` there is `d > 0` with `T_S² ≤ |T_{2d}|`, where `T_{2d}`
is the term of `Zbip (k + 2) d`.

Håstad–Khot cites this from A. Samorodnitsky and L. Trevisan, *A PCP characterization of NP with
optimal amortized query complexity*, STOC 2000, rather than reproving it; the two halves of the
argument are proved in `Hardness.HastadKhot.Graph.SquaringLemma`.

*The argument.*  Pick an edge of `S` and call its left vertex `i₀`; let `D` be the set of columns
`l` with `(i₀, i₀, l) ∈ S`, and `d = |D| ≥ 1`.  Split the random choice into `X = (f_{i₀}, f'_{i₀})`
and `Y =` everything else; then `Π_S = F(X,Y) G(Y)` with `F = ∏_{l ∈ D} Acc(i₀,i₀,l)` and
`G = ∏_{(i,l) ∈ S, i ≠ i₀} Acc(i,l)`, both `±1`-valued.  Cauchy–Schwarz and `|G| = 1` give
`|E[Π_S]|² ≤ E_Y[(E_X[F])²]` (`sq_TS_le_redBip`, whose outer Jensen step is against the
probability weight `iterQ`), and the second-moment identity
`E_Y[(E_X F)²] = E_{X₁,X₂,Y}[F(X₁,Y) F(X₂,Y)]` identifies the right-hand side with the term of the
complete bipartite pattern on `[2] × [d]` (`redBip_eq_TS_of_pattern`), the second left index being
a second independent copy of `(f_{i₀}, f'_{i₀})`.

Three ingredients make that formal: (a) the regrouping of the `4k` query functions into row pairs
`(f_i, f'_i)` and column pairs `(g_l, g'_l)` (`uavg_queries_pair`), under which splitting off `X`
is `uavg_split_off_coord`; (b) the second-moment identity, which after the regrouping is
`uavg_pair_coords` — two distinct coordinates of a uniform tuple are i.i.d.; (c) the relabelling of
the `W_l`, legitimate because they are conditionally i.i.d. given `U` under `iterQ`, which is
`sum_iterQ_sqTerm_emb` (built on `sum_pi_prodw_emb`; the one-coordinate case of the
exchangeability is `sum_iterQ_marginal`).

The pattern lands at `k + 2` because the reduction produces a *fresh* left index; `d ≤ k` always,
so `Zbip (k + 2) d` is the complete bipartite pattern on `[2] × [d]`. -/
theorem graph_TS_sq_le_abs_bipartite {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] (u k : ℕ)
    (P : PCP.Hastad.InnerProof (twoPP φ u))
    (S : Finset (Fin k × Fin k × Fin k)) (hS : S ⊆ Zgraph k) (hSne : S.Nonempty) :
    ∃ d : ℕ, 0 < d ∧ TS (twoPP φ u) P S ^ 2 ≤ |TS (twoPP φ u) P (Zbip (k + 2) d)| := by
  classical
  obtain ⟨t₀, ht₀⟩ := hSne
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin k),
      D = (S.filter (fun t => t.1 = t₀.1)).image (fun t => t.2.2) := ⟨_, rfl⟩
  have ht₀D : t₀.2.2 ∈ D := by
    rw [hD]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht₀, rfl⟩)
  have hd0 : 0 < D.card := Finset.card_pos.mpr ⟨t₀.2.2, ht₀D⟩
  have hdk : D.card ≤ k := by simpa using Finset.card_le_univ D
  refine ⟨D.card, hd0, ?_⟩
  have hSt : ∀ t ∈ S, t.1 = t.2.1 := fun t ht => mem_Zgraph.mp (hS ht)
  have henum : (S.filter (fun t => t.1 = t₀.1)).image (fun t => t.2.2)
      = Finset.univ.map (D.orderEmbOfFin rfl).toEmbedding := by
    rw [Finset.map_orderEmbOfFin_univ, hD]
  have hA := sq_TS_le_redBip (twoPP φ u) P S hSt t₀.1
    (D.orderEmbOfFin rfl).toEmbedding henum
  have hB := redBip_eq_TS_of_pattern (twoPP φ u) P (m := k + 2) (d := D.card)
    (by omega) (by omega) (Zbip (k + 2) D.card) (fun _ => mem_Zbip)
  rw [hB] at hA
  exact hA.trans (le_abs_self _)

/-- **The upper estimate for the complete bipartite term `T_{2d}`** (Håstad–Khot §3.2.2, proof of
Theorem 3.4): for `m ≥ 2` and `d ≥ 1`, `|T_{2d}| ≤ 4 · bipTermSum (min d m − 1)`, where `T_{2d}`
is the term of `Zbip m d` in the `m`-iterated test.

*The argument.*  The cancellation of the `B_l(g_l)` (`accSign_mul_accSign_cancel_g`, in
`Hardness.HastadKhot.Graph.Fourier`) leaves
`∏_l B_l(h_{1l})B_l(h_{2l}) A(f_1)A(f_2) (A(f'_1)A(f'_2) ∧ B_l(g'_l))`.  Expanding each `B_l` in
its Fourier series and averaging over `g_l` gives
`E_{g_l}[B_l(h_{1l})B_l(h_{2l})] = ∑_β B̂²_{l,β} χ_β(f_1f_2) χ_β(f'_1f'_2 ∧ g'_l)`.  The
`f_1, f_2` average splits on the parity of the number of columns: for an even number it vanishes
unless `⊕_l π₂(β_l) = ∅`, for an odd number it produces `Â²_{⊕_l π₂(β_l)}`.  Both cases are
`alphaWeight (A_U) (min d m)`, which is why `alphaWeight` is indexed by the column count and not by
a parity flag, and why the count is `min d m` and not `d` (`Zbip_eq_min`).  The remaining `f', g'`
average is at most `2^{−|α'|/2}` with `α' = ∪_l π(β_l)`, by a Cauchy–Schwarz step of the same
shape as in the proof of Lemma 3.2, and `π(β_1) ⊆ α'` weakens that to `bipTermSum`'s geometric
factor.

*The constant.*  The paper's expansion runs over `a, b ∈ {0,1}`, i.e. the four terms of
`x ∧ y = (1 + x + y − xy)/2`, each with coefficient `1/2` and each bounded by the same expression,
as in §3.2.1 (`sq_avg4_testProduct_mul_le`).  So the chain gives `|T_{2d}|` at most `2` times the
paper's even-case / odd-case estimate (`Hardness/HastadKhot/ERRATA.md` E123); the `4` here leaves
room for that and is absorbed downstream by tripling the exponent.
`abs_TS_le_bipTermSum_of_pattern` proves the sharper bound without the `4`, for an arbitrary
triple set that is the complete bipartite pattern `[2] × [D]`, `D = min d m`.

The right side is at most `8` (`bipResWeight ≤ 1`, `geomFactor ≤ 2`, `∑_β B̂_β² = 1`), and for the
honest dictator proof, where `T_{2d} = 1`, the bound is tight up to the constant.  The estimate
needs no folding hypotheses; folding is used only on the decoding side, to make `P₂`'s answer set
nonempty. -/
theorem abs_TS_Zbip_le_bipTermSum {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] (u m d : ℕ)
    (P : PCP.Hastad.InnerProof (twoPP φ u))
    (hm : 2 ≤ m) (hd : 0 < d) :
    |TS (twoPP φ u) P (Zbip m d)| ≤ 4 * bipTermSum (twoPP φ u) P (min d m - 1) := by
  classical
  have hS : ∀ t : Fin m × Fin m × Fin m,
      t ∈ Zbip m d ↔ (t.1 = t.2.1 ∧ t.1.val < 2 ∧ t.2.2.val < min d m) := by
    intro t
    rw [Zbip_eq_min]
    exact mem_Zbip
  have hmain := abs_TS_le_bipTermSum_of_pattern (twoPP φ u) P hm (one_le_min_of hm hd)
    (min_le_right d m) (Zbip m d) hS
  have hnn := bipTermSum_nonneg (twoPP φ u) P (min d m - 1)
  linarith

theorem cube_le_self_of_le_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : s ^ 3 ≤ s := by
  have hss : s * s ≤ 1 := by nlinarith
  calc s ^ 3 = s * (s * s) := by ring
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left hss h0
    _ = s := by ring

/-- The exponent step of `exists_strategy_bipartite_TS_pow`: `(s/2)^3 ≤ (s/4)/2` for
`0 ≤ s ≤ 1`, which is what lets the `4` of `abs_TS_Zbip_le_bipTermSum` be absorbed by tripling the
exponent. -/
theorem half_cube_le_of_le_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : (s / 2) ^ 3 ≤ s / 4 / 2 := by
  have h := cube_le_self_of_le_one h0 h1
  calc (s / 2) ^ 3 = s ^ 3 / 8 := by ring
    _ ≤ s / 8 := by linarith
    _ = s / 4 / 2 := by ring

/-- **The complete bipartite term yields a strategy** (Håstad–Khot §3.2.2, proof of Theorem 3.4).

*Statement.*  There is an absolute exponent `C` such that for the complete bipartite pattern
`[2] × [d]` (`d ≥ 1`) inside an `m`-iterated bipartite graph test (`m ≥ 2`), and folded,
conditioned tables, the term `T_{2d}` yields a strategy for `2PP(u)` of value at least
`(|T_{2d}|/2)^C`.  The bound is `(|T_{2d}|/2)^C`, not `|T_{2d}|^C`, which would be false at
`|T_{2d}| = 1`.  `d ≥ 1` is needed: at `d = 0` the pattern is empty, `T_∅ = 1` (`TS_empty`), and
the statement would demand a strategy of value `2^{-C}` for an arbitrary formula.

*The paper's argument.*  In `T_{2d}` the factors `B_l(g_l)` occur exactly twice and cancel.  The
`g_l`-average of `B_l(h_{1l}) B_l(h_{2l})` is `∑_β B̂²_{l,β} χ_β(f_1 f_2) χ_β(f'_1 f'_2 ∧ g'_l)`.
The `f_1, f_2` average then splits on the parity of `d`: for even `d` it forces
`⊕_l π₂(β_l) = ∅`, for odd `d` it produces `Â²_{⊕_l π₂(β_l)}`.  The `f'`/`g'` average is bounded by
`2^{−|α'|/2}` with `α' = ∪_l π(β_l)`, by a Cauchy–Schwarz step of the same shape as in the proof of
Lemma 3.2.  The decoding strategy differs from that of Lemma 3.2: `P₂` samples `d − 1` further sets
`W_l` and Fourier sets `β_l`, and answers inside `⊕_{l ≥ 2} π₂(β_l)` (even `d`) or
`⊕_{l ≥ 2} π₂(β_l) ⊕ α` (odd `d`), which folding keeps nonempty.  The paper omits the final
conversion ("We omit the details"), which is Håstad's Lemma 6.9 (`hastad_lemma_6_9`) applied as in
Lemma 3.2.

*The proof here.*  The upper bound for `|T_{2d}|` is `abs_TS_Zbip_le_bipTermSum`.  The decoding
side is `exists_strategy_of_bipTermSum_pow` (in `Hardness.HastadKhot.Graph.Soundness`, building on
`Hardness.HastadKhot.Graph.SymmDiff`, `Hardness.HastadKhot.Basic.EdgeDists` and
`Hardness.HastadKhot.Graph.Decoding`): the decoding distribution on a symmetric difference, its
nonemptiness and its resonance identity, the fixed-edge lower bound on the success probability — in
the sharper `|β_1|^{-1}` form, which keeps the final constant independent of `d` — the extraction
of a deterministic strategy from the randomized one, and the `S_η` truncation with the aggregated
tail via `hastad_lemma_6_9`.  The factor `4` of the upper bound is absorbed by tripling the
exponent (`half_cube_le_of_le_one`). -/
theorem exists_strategy_bipartite_TS_pow :
    ∃ C : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (u m d : ℕ) (P : PCP.Hastad.InnerProof (twoPP φ u)),
      (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
      (∀ y, Conditioned (P.right y) (satAnswers φ y)) → 2 ≤ m → 0 < d →
      ∃ σ : Strategy (Fin u → Var) (Fin u → Fin φ.numClauses) (Fin u → Bool)
          (Fin u → Fin 3 → Bool),
        (|TS (twoPP φ u) P (Zbip m d)| / 2) ^ C ≤ (twoPP φ u).winProb σ := by
  obtain ⟨C, hC⟩ := exists_strategy_of_bipTermSum_pow
  refine ⟨3 * C, ?_⟩
  intro Var hFin hDec φ hNZ u m d P hleft hright hcond hm hd
  have hs0 : (0 : ℝ) ≤ |TS (twoPP φ u) P (Zbip m d)| := abs_nonneg _
  have hs1 : |TS (twoPP φ u) P (Zbip m d)| ≤ 1 := abs_TS_le_one _ _ _
  have hbridge := abs_TS_Zbip_le_bipTermSum φ u m d P hm hd
  obtain ⟨σ, hσ⟩ := hC Var hFin hDec φ hNZ u P hleft hright hcond (min d m - 1)
    (|TS (twoPP φ u) P (Zbip m d)| / 4) (by linarith) (by linarith) (by linarith)
  refine ⟨σ, le_trans ?_ hσ⟩
  have hcube : (|TS (twoPP φ u) P (Zbip m d)| / 2) ^ 3
      ≤ |TS (twoPP φ u) P (Zbip m d)| / 4 / 2 := half_cube_le_of_le_one hs0 hs1
  calc (|TS (twoPP φ u) P (Zbip m d)| / 2) ^ (3 * C)
      = ((|TS (twoPP φ u) P (Zbip m d)| / 2) ^ 3) ^ C := by rw [pow_mul]
    _ ≤ (|TS (twoPP φ u) P (Zbip m d)| / 4 / 2) ^ C :=
        pow_le_pow_left₀ (by positivity) hcube C

/-- **The core estimate of Theorem 3.4** — Håstad–Khot §3.2.2, the composition of the
Samorodnitsky–Trevisan reduction with the analysis of the complete bipartite term.

*Statement.*  There is an absolute exponent `C` such that for folded, conditioned tables and every
nonempty `S ⊆ Z_graph` the term `T_S` of the Fourier expansion of the acceptance probability
yields a strategy for `2PP(u)` of value at least `(|T_S|/2)^C`.  As in `basicTest_soundness_pow`
and `exists_strategy_TS_pow` the bound is `(|T_S|/2)^C` rather than `|T_S|^C` — at `|T_S| = 1` the
latter would demand a strategy winning with probability `1` — and `C` is quantified outside
everything it is uniform over.

The exponent doubles: `T_S² ≤ |T_{2d}|` turns `(|T_{2d}|/2)^C ≤ winProb` into
`(|T_S|/2)^{2C} = (T_S²/4)^C ≤ (|T_{2d}|/4)^C ≤ (|T_{2d}|/2)^C ≤ winProb`. -/
theorem exists_strategy_graph_TS_pow :
    ∃ C : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (u k : ℕ) (P : PCP.Hastad.InnerProof (twoPP φ u)),
      (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
      (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
      ∀ S : Finset (Fin k × Fin k × Fin k), S ⊆ Zgraph k → S.Nonempty →
      ∃ σ : Strategy (Fin u → Var) (Fin u → Fin φ.numClauses) (Fin u → Bool)
          (Fin u → Fin 3 → Bool),
        (|TS (twoPP φ u) P S| / 2) ^ C ≤ (twoPP φ u).winProb σ := by
  obtain ⟨C, hC⟩ := exists_strategy_bipartite_TS_pow
  refine ⟨2 * C, ?_⟩
  intro Var hFin hDec φ hNZ u k P hleft hright hcond S hS hSne
  obtain ⟨d, hd0, hd⟩ := graph_TS_sq_le_abs_bipartite φ u k P S hS hSne
  obtain ⟨σ, hσ⟩ := hC Var hFin hDec φ hNZ u (k + 2) d P hleft hright hcond
    (by omega) hd0
  refine ⟨σ, ?_⟩
  have hbase : (|TS (twoPP φ u) P S| / 2) ^ 2
      ≤ |TS (twoPP φ u) P (Zbip (k + 2) d)| / 2 := by
    have h1 : (|TS (twoPP φ u) P S| / 2) ^ 2 = TS (twoPP φ u) P S ^ 2 / 4 := by
      rw [div_pow, sq_abs]; norm_num
    have h2 : (0 : ℝ) ≤ |TS (twoPP φ u) P (Zbip (k + 2) d)| := abs_nonneg _
    rw [h1]
    linarith
  calc (|TS (twoPP φ u) P S| / 2) ^ (2 * C)
      = ((|TS (twoPP φ u) P S| / 2) ^ 2) ^ C := by rw [pow_mul]
    _ ≤ (|TS (twoPP φ u) P (Zbip (k + 2) d)| / 2) ^ C :=
        pow_le_pow_left₀ (by positivity) hbase C
    _ ≤ _ := hσ

/-! ## Theorem 3.4 -/

/-- **Theorem 3.4 of Håstad–Khot, soundness half.**  For all large `u` — a threshold depending on
`c` and `ε` only, not on `k` — every folded and conditioned proof for an at-most-`c`-satisfiable
formula is accepted by the `k`-iterated bipartite graph PCP with probability at most
`2^{-k²} + ε`. -/
theorem graphTest_sound {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (k u : ℕ), u₀ ≤ u →
      (∀ τ : Var → Bool, φ.satFrac τ ≤ c) →
      ∀ P : PCP.Hastad.InnerProof (twoPP φ u),
        (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
        (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
        iterAcceptProb (twoPP φ u) P (Zgraph k) ≤ (1 / 2 : ℝ) ^ (k * k) + ε := by
  obtain ⟨C, hC⟩ := exists_strategy_graph_TS_pow
  obtain ⟨d, hd0, hd1, hval⟩ := twoPP_value_le hc0 hc1
  obtain ⟨u₀, hu₀⟩ : ∃ n : ℕ, d ^ n < (ε / 2) ^ C :=
    exists_pow_lt_of_lt_one (by positivity) hd1
  refine ⟨u₀, ?_⟩
  intro Var hFin hDec φ hNZ k u hu hsat P hleft hright hcond
  have hTS : ∀ S ∈ (Zgraph k).powerset, S.Nonempty → |TS (twoPP φ u) P S| ≤ ε := by
    intro S hS hSne
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨σ, hσ⟩ := hC Var hFin hDec φ hNZ u k P hleft hright hcond S
      (Finset.mem_powerset.mp hS) hSne
    have h1 : (twoPP φ u).winProb σ ≤ (twoPP φ u).value :=
      ProjectionGame.strategyValue_le_value _ _
    have h2 : (twoPP φ u).value ≤ d ^ u := hval Var hFin hDec φ hNZ u hsat
    have h3 : d ^ u ≤ d ^ u₀ := pow_le_pow_of_le_one hd0 (le_of_lt hd1) hu
    have h4 : (ε / 2) ^ C ≤ (|TS (twoPP φ u) P S| / 2) ^ C :=
      pow_le_pow_left₀ (by positivity) (by linarith) C
    linarith
  have := iterAcceptProb_le_of_TS_le (twoPP φ u) P (Zgraph k) (le_of_lt hε) hTS
  rwa [card_Zgraph] at this

/-- **Theorem 3.4 of Håstad–Khot**: the `k`-iterated bipartite graph PCP has completeness `1`
(the honest proof of a satisfying assignment is folded, conditioned and accepted with probability
`1`) and soundness `2^{-k²} + ε` on at-most-`c`-satisfiable formulas, for every `k` and every
`ε > 0`, once `u` is large enough. -/
theorem graphTest_gap {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (k u : ℕ), u₀ ≤ u →
      (∀ τ : Var → Bool, φ.SatBy τ →
          (∀ x, BoolCube.Folded ((honestProof φ τ u).left x)) ∧
          (∀ y, BoolCube.Folded ((honestProof φ τ u).right y)) ∧
          (∀ y, Conditioned ((honestProof φ τ u).right y) (satAnswers φ y)) ∧
          iterAcceptProb (twoPP φ u) (honestProof φ τ u) (Zgraph k) = 1) ∧
      ((∀ τ : Var → Bool, φ.satFrac τ ≤ c) →
        ∀ P : PCP.Hastad.InnerProof (twoPP φ u),
          (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
          (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
          iterAcceptProb (twoPP φ u) P (Zgraph k) ≤ (1 / 2 : ℝ) ^ (k * k) + ε) := by
  obtain ⟨u₀, hu₀⟩ := graphTest_sound hc0 hc1 hε
  refine ⟨u₀, ?_⟩
  intro Var hFin hDec φ hNZ k u hu
  refine ⟨fun τ hτ => ?_, fun hsat P hleft hright hcond =>
    hu₀ Var hFin hDec φ hNZ k u hu hsat P hleft hright hcond⟩
  obtain ⟨h1, h2, h3⟩ := honestProof_folded_conditioned φ hτ u
  exact ⟨h1, h2, h3, graphTest_complete φ hτ u k⟩

end

end Hardness.HastadKhot
