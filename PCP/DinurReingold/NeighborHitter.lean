import PCP.Dinur.Spectral.MixingLemma
import PCP.Repetition.ExpanderWalkHitter
import PCP.DinurReingold.HittingSets

/-!
# The neighbor-hitter (Dinur–Reingold, "Assignment Testers", Lemma 2.3)

This file formalizes **Lemma 2.3** of Dinur & Reingold, *Assignment Testers: Towards a Combinatorial
Proof of the PCP Theorem*, by a direct Cauchy–Schwarz derivation: given a spectral-gap expander
graph, the family of *neighbor lists* `F_i = N(i)` is a hitting-set family in the sense of
`PCP.DinurReingold.HittingSetFamily` (Lemma 2.4's shape): every dense-enough target set `T` is
missed by only a small fraction of the vertices' neighbor lists.

Lemma 2.4 (`PCP.DinurReingold.exists_hittingSetFamily`) is Goldreich's randomness-efficient
*combined* hitter, built from an expander *walk* (`PCP.goldreich_expanderWalk_hitter_density`).
Lemma 2.3 is the one-shot statement: a single random vertex's neighbor list hits `T` with
probability `≥ 1 - θ²/μ`, where `θ = lam/d` is the expander's normalized spectral bound.
Dinur–Reingold's Lemma 4.3 (`PCP.DinurReingold.distanceAmplifier_of_ECC_hitter`) uses this hitter,
composed with an error-correcting code.

## Main results

* `card_mul_card_le_of_no_adj`: if `B` and `T` have no adjacency at all in a
  `(d, lam)`-spectral-gap expander, then `|B| * |T| ≤ (lam/d)² * |V|²`. Proved from
  `ExpanderMixing.mixing`, the expander mixing lemma.
* `card_badSet_le`: the same bound as a density statement: if `T` has density `≥ μ`,
  the "bad" set `B = {v : N(v) ∩ T = ∅}` has `|B| ≤ (θ²/μ) * |V|`.
* `neighborHitterFamily`: the neighbor lists as a
  `PCP.DinurReingold.HittingSetFamily N N d μ ((lam/d)²/μ)` (`N = Fintype.card V`), using the
  neighbor-choice function `PCP.nbrStep` as the tuple family.
* `nbrStep_cover`: every vertex is some vertex's neighbor (by symmetry of `adjCount`), as needed
  by the decoder in `PCP.DinurReingold.distanceAmplifier_of_ECC_hitter`.
* `exists_neighborHitterFamily_target`: Lemma 2.3 for an arbitrary target `(μ, β)`, together with
  coverage. The fixed error of `neighborHitterFamily` is driven below `β` by powering a signed
  spectral witness (`PCP.exists_signedSpectralWitness`, from the Reingold–Vadhan–Wigderson
  zig-zag construction, on `Fin N`) via `PCP.exists_pow_spectralGap_le`, and rerunning the
  Cauchy–Schwarz bound for the iterated neighbor-choice function `PCP.iteratedStep`
  (`inner_indicatorVec_normalizedAdj_pow_bound`, `card_mul_card_le_of_no_adj_iterated`,
  `card_badSet_le_iterated`, `iteratedNbrStep_cover`). The bound is rederived from the spectral
  witness because `ExpanderMixing` states only the one-step bilinear-form bound, not the
  matrix-power estimate.
* `exists_neighborHitterFamily_target_deg`: the same statement with a bound on the tuple length,
  `k ≤ hitterDegBase · (1 + 1/(β·μ)) ^ hitterDegExp`, for two absolute constants (independent of
  `N`, `μ`, `β`). Theorem 2.5 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Short PCPs Verifiable
  in Polylogarithmic Time* (BGHSV05), uses the hitter as a sampler amplifier with `M = N` seeds;
  the amplified query complexity is `k` times the base one, so `k` must be polynomial in
  `1/(β·μ)` with an absolute exponent. The arithmetic step is `pow_le_of_least_pow_le`, and
  `exists_signedSpectralWitness_uniform` shows the expander's `D` and `lam` do not depend on `N`.
-/

namespace PCP.DinurReingold
section

open scoped Classical
open scoped RealInnerProductSpace
open PCP.Dinur (ConstraintGraph)
open PCP.Dinur.ConstraintGraph

noncomputable section

/-! ## The core Cauchy–Schwarz bound -/

/-- **Lemma 2.3, core bound.** For a `d`-regular, `lam`-spectral-gap expander `G` on `V`
(`0 ≤ lam`, `0 < d`), if `B` and `T` have no adjacency at all (`adjCount v u = 0` for every
`v ∈ B`, `u ∈ T`), then `|B| * |T| ≤ (lam/d)² * |V|²`.

Since there are no `B`–`T` edges, the expander mixing
lemma's discrepancy bound forces the "random-graph expectation" `d|B||T|/n` itself to be small,
i.e. `≤ lam·√(|B||T|)`; squaring gives the stated bound. -/
theorem card_mul_card_le_of_no_adj {V S : Type} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (d : ℕ) (lam : ℝ) (hd : 0 < d)
    (hmix : ExpanderMixing G d lam) (B T : Finset V)
    (hBT : ∀ v ∈ B, ∀ u ∈ T, G.adjCount v u = 0) :
    (B.card : ℝ) * (T.card : ℝ) ≤ (lam / d) ^ 2 * (Fintype.card V : ℝ) ^ 2 := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hnnn : (0 : ℝ) ≤ n := by positivity
  -- `edgeCountBetween B T = 0` and `edgeCountBetween T B = 0`: no underlying directed edge
  -- can go from `B` to `T` or from `T` to `B`, since `adjCount` (which dominates both
  -- directed counts) already vanishes.
  have hcount0 : ∀ v ∈ B, ∀ u ∈ T,
      Multiset.count (v, u) (underlyingMultiset G) = 0 ∧
        Multiset.count (u, v) (underlyingMultiset G) = 0 := by
    intro v hv u hu
    have h0 := hBT v hv u hu
    unfold ConstraintGraph.adjCount at h0
    omega
  have hEdgeBT : G.edgeCountBetween B T = 0 := by
    unfold ConstraintGraph.edgeCountBetween
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    rintro ⟨v, u⟩ hp ⟨hv, hu⟩
    exact absurd hp (Multiset.count_eq_zero.mp (hcount0 v hv u hu).1)
  have hEdgeTB : G.edgeCountBetween T B = 0 := by
    unfold ConstraintGraph.edgeCountBetween
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    rintro ⟨u, v⟩ hp ⟨hu, hv⟩
    exact absurd hp (Multiset.count_eq_zero.mp (hcount0 v hv u hu).2)
  -- Feed these into the mixing bound.
  have hmixBT := hmix.mixing B T
  rw [hEdgeBT, hEdgeTB] at hmixBT
  simp only [Nat.cast_zero, zero_add, zero_sub, abs_neg] at hmixBT
  have hmain_nonneg : (0 : ℝ) ≤ (d : ℝ) * B.card * T.card / n := by positivity
  rw [abs_of_nonneg hmain_nonneg] at hmixBT
  rcases eq_or_ne n 0 with hn0 | hn0
  · -- `n = 0`: `V` is empty, so `B = T = ∅`.
    rw [hn] at hn0
    have hVempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hn0)
    have hB0 : B = ∅ := @Finset.eq_empty_of_isEmpty V hVempty B
    simp only [hB0, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  · have hnpos : 0 < n := lt_of_le_of_ne hnnn (Ne.symm hn0)
    have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (B.card * T.card) := Real.sqrt_nonneg _
    -- square both sides
    have hsq : ((d : ℝ) * B.card * T.card / n) ^ 2 ≤ (lam * Real.sqrt (B.card * T.card)) ^ 2 :=
      pow_le_pow_left₀ hmain_nonneg hmixBT 2
    have hrhs : (lam * Real.sqrt (B.card * T.card)) ^ 2 = lam ^ 2 * (B.card * T.card) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hrhs] at hsq
    have hlhs : ((d : ℝ) * B.card * T.card / n) ^ 2 =
        (d : ℝ) ^ 2 * (B.card * T.card) ^ 2 / n ^ 2 := by
      rw [div_pow]; ring
    rw [hlhs] at hsq
    -- clear the denominator
    have hsq' : (d : ℝ) ^ 2 * (B.card * T.card) ^ 2 ≤ lam ^ 2 * (B.card * T.card) * n ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hsq
      nlinarith [hsq]
    rcases eq_or_ne ((B.card : ℝ) * T.card) 0 with hBT0 | hBT0
    · rw [hBT0]; positivity
    · have hBTpos : 0 < (B.card : ℝ) * T.card :=
        lt_of_le_of_ne (by positivity) (Ne.symm hBT0)
      have hd2pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
      have hstep : (d : ℝ) ^ 2 * (B.card * T.card) ≤ lam ^ 2 * n ^ 2 :=
        le_of_mul_le_mul_right (by nlinarith [hsq']) hBTpos
      have hfinal : (B.card : ℝ) * T.card ≤ lam ^ 2 * n ^ 2 / (d : ℝ) ^ 2 :=
        (le_div_iff₀ hd2pos).mpr (by nlinarith [hstep])
      calc (B.card : ℝ) * T.card ≤ lam ^ 2 * n ^ 2 / (d : ℝ) ^ 2 := hfinal
        _ = (lam / d) ^ 2 * n ^ 2 := by rw [div_pow]; ring

/-- If `|B|·|T| ≤ θ²·|V|²` and `μ·|V| ≤ |T|` with `μ > 0`, then `|B| ≤ (θ²/μ)·|V|`. -/
theorem card_le_of_card_mul_card_le {V : Type} [Fintype V] (B T : Finset V)
    {θ μ : ℝ} (hmu : 0 < μ)
    (hkey : (B.card : ℝ) * T.card ≤ θ ^ 2 * (Fintype.card V : ℝ) ^ 2)
    (hT : (μ * Fintype.card V : ℝ) ≤ (T.card : ℝ)) :
    (B.card : ℝ) ≤ (θ ^ 2 / μ) * (Fintype.card V : ℝ) := by
  rcases eq_or_ne (B.card : ℝ) 0 with hB0 | hB0
  · rw [hB0]; positivity
  · have hBpos : 0 < (B.card : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hB0)
    have hstep : (B.card : ℝ) * μ * Fintype.card V ≤ (B.card : ℝ) * T.card := by
      have := mul_le_mul_of_nonneg_left hT (le_of_lt hBpos)
      linarith [this]
    have hstep2 : (B.card : ℝ) * μ * Fintype.card V ≤ θ ^ 2 * (Fintype.card V : ℝ) ^ 2 :=
      le_trans hstep hkey
    rcases eq_or_ne (Fintype.card V : ℝ) 0 with hV0 | hV0
    · exfalso
      have hVempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hV0)
      have hBempty : B = ∅ := @Finset.eq_empty_of_isEmpty V hVempty B
      rw [hBempty] at hBpos
      simp at hBpos
    · have hVpos : 0 < (Fintype.card V : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hV0)
      rw [div_mul_eq_mul_div, le_div_iff₀ hmu]
      nlinarith [hstep2, hVpos]

/-- The bad-set density bound, directly in "density" form: if `T` has
density `≥ μ` (`μ > 0`), the bad set `B` (no adjacency to `T`) has `|B| ≤ (θ²/μ) · |V|`, where
`θ = lam/d`. -/
theorem card_badSet_le {V S : Type} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (d : ℕ) (lam μ : ℝ) (hd : 0 < d) (hmu : 0 < μ)
    (hmix : ExpanderMixing G d lam) (B T : Finset V)
    (hBT : ∀ v ∈ B, ∀ u ∈ T, G.adjCount v u = 0)
    (hT : (μ * Fintype.card V : ℝ) ≤ (T.card : ℝ)) :
    (B.card : ℝ) ≤ ((lam / d) ^ 2 / μ) * (Fintype.card V : ℝ) := by
  have hkey := card_mul_card_le_of_no_adj G d lam hd hmix B T hBT
  exact card_le_of_card_mul_card_le B T hmu hkey hT

/-! ## Packaging as a `HittingSetFamily`, and the coverage fact needed for decoding

`PCP.nbrStep`/`PCP.nbrMultiset` give
a `D`-regular graph's neighbor-choice function `Fin D → V` at each vertex; it serves directly
as the tuple family. -/

/-- `x` is a neighbor of `v` (i.e. `nbrStep` can select it) iff `adjCount v x ≠ 0`. -/
theorem mem_nbrMultiset_iff {V S : Type} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (v x : V) :
    x ∈ PCP.nbrMultiset G v ↔ G.adjCount v x ≠ 0 := by
  unfold PCP.nbrMultiset
  rw [Multiset.mem_bind]
  constructor
  · rintro ⟨j, -, hj⟩
    rw [Multiset.mem_replicate] at hj
    obtain ⟨hne, rfl⟩ := hj
    exact hne
  · intro hne
    exact ⟨x, Finset.mem_univ x, Multiset.mem_replicate.mpr ⟨hne, rfl⟩⟩

/-- Every value `nbrStep G hreg v c` is (trivially) a member of `nbrMultiset G v`: `nbrStep`
merely enumerates that multiset. -/
theorem nbrStep_mem_nbrMultiset {V S : Type} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) {D : ℕ} (hreg : G.IsRegularWithLoops D) (v : V) (c : Fin D) :
    PCP.nbrStep G hreg v c ∈ PCP.nbrMultiset G v := by
  rw [← Multiset.mem_toList]
  unfold PCP.nbrStep
  exact List.get_mem _ _

/-- Conversely, every member of `nbrMultiset G v` **is** some `nbrStep G hreg v c` — `nbrStep`'s
enumeration is exhaustive, not just a sub-selection. -/
theorem exists_nbrStep_eq_of_mem {V S : Type} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) {D : ℕ} (hreg : G.IsRegularWithLoops D) (v u : V)
    (hu : u ∈ PCP.nbrMultiset G v) : ∃ c : Fin D, PCP.nbrStep G hreg v c = u := by
  rw [← Multiset.mem_toList] at hu
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu
  have hlen : D = (PCP.nbrMultiset G v).toList.length := by
    rw [Multiset.length_toList]; exact (PCP.card_nbrMultiset G hreg v).symm
  refine ⟨i.cast hlen.symm, ?_⟩
  unfold PCP.nbrStep
  have hcc : (i.cast hlen.symm).cast hlen = i := by
    apply Fin.ext; simp
  rw [hcc]; exact hi

/-- Combining the previous two: `u` is *some* `nbrStep G hreg v c` iff `adjCount v u ≠ 0`. -/
theorem exists_nbrStep_eq_iff {V S : Type} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) {D : ℕ} (hreg : G.IsRegularWithLoops D) (v u : V) :
    (∃ c : Fin D, PCP.nbrStep G hreg v c = u) ↔ G.adjCount v u ≠ 0 := by
  rw [← mem_nbrMultiset_iff]
  constructor
  · rintro ⟨c, rfl⟩; exact nbrStep_mem_nbrMultiset G hreg v c
  · exact exists_nbrStep_eq_of_mem G hreg v u

/-- **Coverage.** Every vertex `x` is some vertex's neighbor: `∃ y c, nbrStep G hreg y c = x`.
Since `D > 0`, `x` has some neighbor `y`, and by symmetry of `adjCount`, `x` is a neighbor of `y`.
The decoder of `distanceAmplifier_of_ECC_hitter` uses this to invert the outer encoding
coordinatewise: every symbol position `x` appears in some block `S_y`. -/
theorem nbrStep_cover {V S : Type} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) {D : ℕ} (hreg : G.IsRegularWithLoops D) (hD : 0 < D) (x : V) :
    ∃ (y : V) (i : Fin D), PCP.nbrStep G hreg y i = x := by
  classical
  have hsum : (∑ j : V, G.adjCount x j) = D := hreg x
  have hex : ∃ j, G.adjCount x j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hz : (∑ j : V, G.adjCount x j) = 0 := Finset.sum_eq_zero (fun j _ => hcon j)
    omega
  obtain ⟨y, hy⟩ := hex
  have hsymm : G.adjCount y x = G.adjCount x y := G.adjCount_symm y x
  exact ⟨y, exists_nbrStep_eq_of_mem G hreg y x ((mem_nbrMultiset_iff G y x).mpr (hsymm ▸ hy))⟩

/-! ## The `HittingSetFamily` packaging -/

/-- **Lemma 2.3, packaged.** Given a `d`-regular, `lam`-spectral-gap expander `G` on `V` and a
target density `0 < μ`, the neighbor-list family `F i = N(i)` (via `PCP.nbrStep`, transported
along `Fintype.equivFin V : V ≃ Fin N`) is a `PCP.DinurReingold.HittingSetFamily N N d μ β`
(`N = Fintype.card V`, `β = (lam/d)² / μ`) — Dinur–Reingold's Lemma 2.3. -/
noncomputable def neighborHitterFamily {V S : Type} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (d : ℕ) (hreg : G.IsRegularWithLoops d) (hd : 0 < d)
    (lam μ : ℝ) (hmu : 0 < μ) (hmix : ExpanderMixing G d lam) :
    HittingSetFamily (Fintype.card V) (Fintype.card V) d μ ((lam / d) ^ 2 / μ) where
  F := fun i c => (Fintype.equivFin V) (PCP.nbrStep G hreg ((Fintype.equivFin V).symm i) c)
  hit := by
    classical
    intro T' hT'
    set e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V with he
    set T : Finset V := T'.image e.symm with hTdef
    have hTcard : T.card = T'.card := Finset.card_image_of_injective _ e.symm.injective
    have hmemT : ∀ v : V, v ∈ T ↔ e v ∈ T' := by
      intro v
      rw [hTdef, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩; simpa using hi
      · intro hi; exact ⟨e v, hi, by simp⟩
    -- the "good" and "bad" sets of vertices (bad = literal negation, for the counting lemma)
    set GOODV : Finset V :=
        Finset.univ.filter (fun v => ∃ c : Fin d, PCP.nbrStep G hreg v c ∈ T)
      with hGOODVdef
    set BADV : Finset V :=
        Finset.univ.filter (fun v => ¬ ∃ c : Fin d, PCP.nbrStep G hreg v c ∈ T)
      with hBADVdef
    -- `{i : Fin N | ∃ c, F i c ∈ T'} = GOODV.image e`
    have hFiltEq : (Finset.univ.filter fun i : Fin (Fintype.card V) =>
        ∃ j, (fun i c => e (PCP.nbrStep G hreg (e.symm i) c)) i j ∈ T') = GOODV.image e := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hGOODVdef]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨e.symm i, ⟨j, (hmemT _).mpr hj⟩, by simp⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨j, hj⟩ := hv
        exact ⟨j, by simpa using (hmemT (PCP.nbrStep G hreg v j)).mp hj⟩
    rw [hFiltEq, Finset.card_image_of_injective _ e.injective]
    -- `GOODV.card + BADV.card = N`
    have hsplit : GOODV.card + BADV.card = Fintype.card V := by
      rw [hGOODVdef, hBADVdef, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    -- the bad set has no adjacency to `T`
    have hBT : ∀ v ∈ BADV, ∀ u ∈ T, G.adjCount v u = 0 := by
      intro v hv u hu
      have hv2 : ¬ ∃ c : Fin d, PCP.nbrStep G hreg v c ∈ T :=
        (Finset.mem_filter.mp hv).2
      by_contra hne
      obtain ⟨c, hc⟩ := (exists_nbrStep_eq_iff G hreg v u).mpr hne
      exact hv2 ⟨c, by rw [hc]; exact hu⟩
    have hBADbound : (BADV.card : ℝ) ≤ ((lam / d) ^ 2 / μ) * (Fintype.card V : ℝ) := by
      apply card_badSet_le G d lam μ hd hmu hmix BADV T hBT
      rw [hTcard]; exact hT'
    have hsplitR : (GOODV.card : ℝ) + (BADV.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hsplit
    nlinarith [hsplitR, hBADbound]

/-- `neighborHitterFamily`'s tuples cover every coordinate: every `x : Fin N` is `Fam.F j i` for
some `(j, i)`. This is `nbrStep_cover` transported along `Fintype.equivFin V`; the decoder of
`distanceAmplifier_of_ECC_hitter` uses it to recover every outer coordinate from some block. -/
theorem neighborHitterFamily_cover {V S : Type} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (d : ℕ) (hreg : G.IsRegularWithLoops d) (hd : 0 < d)
    (lam μ : ℝ) (hmu : 0 < μ) (hmix : ExpanderMixing G d lam)
    (x : Fin (Fintype.card V)) :
    ∃ j i, (neighborHitterFamily G d hreg hd lam μ hmu hmix).F j i = x := by
  set e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V with he
  obtain ⟨y, i, hyi⟩ := nbrStep_cover G hreg hd (e.symm x)
  refine ⟨e y, i, ?_⟩
  show e (PCP.nbrStep G hreg (e.symm (e y)) i) = x
  rw [Equiv.symm_apply_apply, hyi, Equiv.apply_symm_apply]

/-! ## The iterated (`r`-step) neighbor-hitter bound, for an arbitrary target `(μ, β)`

Lemma 2.3's full statement needs a *tunable* spectral ratio, which the single fixed `(d, lam)`
expander behind `neighborHitterFamily` cannot give directly. This section reruns the core
Cauchy–Schwarz argument (`card_mul_card_le_of_no_adj` above) for the `r`-step iterated
neighbor-choice function `PCP.iteratedStep (PCP.nbrStep G hreg) r`, whose effective
spectral ratio is `(lam/d)^r` — shrinkable below any positive target via
`PCP.exists_pow_spectralGap_le`.

Since the directed bilinear-form interface of `ExpanderMixing` does not expose the
underlying eigenbasis needed to reason about *powers* of the adjacency operator, the argument is
rebuilt directly from a `SignedSpectralGapWitness` (the spectral witness used by
`PCP.restrictedOperator_norm_le`), using
`PCP.sum_iteratedStep_eq` (the identity between iterated-step sums and matrix powers) and
`normalizedAdj_pow_perp_norm_le` (the spectral decay bound for random walks). -/

/-- `⟪𝟙_B, w⟫ = ∑_{v ∈ B} w v`, for any `w : EuclideanSpace ℝ V`: the inner product against an
indicator vector is the coordinate sum over `B`. -/
theorem inner_indicatorVec_eq_sum {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (w : EuclideanSpace ℝ V) :
    ⟪indicatorVec B, w⟫ = ∑ v ∈ B, w v := by
  classical
  rw [PiLp.inner_apply]
  simp only [indicatorVec_apply, RCLike.inner_apply, conj_trivial]
  simp [Finset.sum_ite_mem, Finset.univ_inter, mul_comm]

/-- **The `r`-step "no adjacency" vanishing fact.** If `B` has no `r`-step adjacency to `T` at
all (no iterated-neighbor choice from any `v ∈ B` lands in `T`), the quadratic form
`⟪𝟙_B, M^r 𝟙_T⟫` (`M` the normalized adjacency operator) vanishes exactly. Proved pointwise via
`PCP.sum_iteratedStep_eq`: each `v ∈ B`'s row of `M^r 𝟙_T` is a (nonzero-scaled) sum of
`indicatorVec T` over `v`'s `D^r` iterated neighbors, all outside `T` by hypothesis. -/
theorem inner_indicatorVec_normalizedAdj_pow_eq_zero_of_no_adj {V S : Type} [DecidableEq V]
    [Fintype V] (G : ConstraintGraph V S) {D : ℕ} (hreg : G.IsRegularWithLoops D) (hDpos : 0 < D)
    (r : ℕ) (B T : Finset V)
    (hBT : ∀ v ∈ B, ∀ c : Fin (D ^ r),
      PCP.iteratedStep (PCP.nbrStep G hreg) r v c ∉ T) :
    ⟪indicatorVec B, ((normalizedAdj G D) ^ r) (indicatorVec T)⟫ = 0 := by
  rw [inner_indicatorVec_eq_sum]
  apply Finset.sum_eq_zero
  intro v hv
  have hbridge := PCP.sum_iteratedStep_eq G hreg hDpos r v (indicatorVec T)
  have hzero : ∑ c : Fin (D ^ r),
      (indicatorVec T) (PCP.iteratedStep (PCP.nbrStep G hreg) r v c) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    rw [indicatorVec_apply]
    simp [hBT v hv c]
  rw [hzero] at hbridge
  have hDrne : ((D : ℝ) ^ r) ≠ 0 := pow_ne_zero r (by exact_mod_cast hDpos.ne')
  have heq : (D : ℝ) ^ r * (((normalizedAdj G D) ^ r) (indicatorVec T)) v = 0 := hbridge.symm
  rcases mul_eq_zero.mp heq with h | h
  · exact absurd h hDrne
  · exact h

/-- **The `r`-step spectral split.** The bilinear pairing `⟪𝟙_B, M^r 𝟙_T⟫` (`M` the normalized
adjacency operator) is within `(lam/D)^r · ‖𝟙_B‖‖𝟙_T‖` of the random-graph expectation
`|B||T|/|V|`. This reruns the argument of the mixing lemma's `spectral_split` for the `r`-th power
`M^r` instead of the raw adjacency matrix `A = D·M`: the top eigenvector `b₀` (from `W`) is
exactly fixed by `M^r` (eigenvalue `1^r = 1`), so `⟪𝟙_B, fpar⟫` computes *exactly* to `|B||T|/|V|`
(no Cauchy–Schwarz needed for the main term, unlike `restrictedOperator_norm_le`'s "restrict to
`A`" version, since `𝟙_B` is an indicator here, not a projection); the perpendicular
remainder is bounded exactly as in `restrictedOperator_norm_le`, via
`normalizedAdj_pow_perp_norm_le`. -/
theorem inner_indicatorVec_normalizedAdj_pow_bound {V S : Type} [DecidableEq V] [Fintype V]
    [Nonempty V] (G : ConstraintGraph V S) {D : ℕ} {lam : ℝ}
    (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (r : ℕ) (B T : Finset V) :
    |⟪indicatorVec B, ((normalizedAdj G D) ^ r) (indicatorVec T)⟫ -
        (B.card : ℝ) * (T.card : ℝ) / (Fintype.card V : ℝ)| ≤
      (lam / D) ^ r * (‖indicatorVec B‖ * ‖indicatorVec T‖) := by
  classical
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hNreal_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  set f : EuclideanSpace ℝ V := indicatorVec T with hfdef
  set g : EuclideanSpace ℝ V := indicatorVec B with hgdef
  set b0 : EuclideanSpace ℝ V :=
      (G.isHermitian_adjCountMatrix.eigenvectorBasis W.i₀ : EuclideanSpace ℝ V) with hb0def
  set c : ℝ := (⟪b0, f⟫ : ℝ) with hcdef
  set fpar : EuclideanSpace ℝ V := c • b0 with hfpardef
  set fperp : EuclideanSpace ℝ V := f - fpar with hfperpdef
  have hsplit : f = fpar + fperp := by rw [hfperpdef]; abel
  have hnormsq_b0 : (‖b0‖ : ℝ) ^ 2 = 1 := normSq_eigenvectorBasis G W.i₀
  have hbb : (⟪b0, b0⟫ : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hnormsq_b0]
  have heigC : G.eigenCoord fperp W.i₀ = 0 := by
    have hunfold : G.eigenCoord fperp W.i₀ = (⟪b0, fperp⟫ : ℝ) := rfl
    rw [hunfold, hfperpdef, inner_sub_right, hfpardef, real_inner_smul_right, hbb, ← hcdef]
    ring
  have hdecay : ‖((normalizedAdj G D) ^ r) fperp‖ ≤ (lam / D) ^ r * ‖fperp‖ :=
    normalizedAdj_pow_perp_norm_le G D lam W.lam_nonneg W.gap_lt.le W.i₀ W.gap fperp heigC r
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
  set Nreal : ℝ := (Fintype.card V : ℝ) with hNrealdef
  set Ssum : ℝ := ∑ v : V, f v with hSsumdef
  have hb0eq : b0 = W.topScale • (indicatorVec (Finset.univ : Finset V)) :=
    W.top_eigenvector_signed
  have hc_eq : c = W.topScale * Ssum := by
    rw [hcdef, hb0eq, real_inner_smul_left]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply, RCLike.star_def, RCLike.conj_to_real]
    apply Finset.sum_congr rfl
    intro v _
    rw [hfdef, indicatorVec_apply]
    simp [mul_comm]
  have hSsum_eq : Ssum = (T.card : ℝ) := by
    rw [hSsumdef, hfdef]
    simp [indicatorVec_apply]
  set κ : ℝ := c * W.topScale with hκdef
  have hfpareq : fpar = κ • (indicatorVec (Finset.univ : Finset V)) := by
    rw [hfpardef, hb0eq, smul_smul]
  have htopScaleSq : (W.topScale) ^ 2 = 1 / Nreal := by
    rw [eq_div_iff hNreal_pos.ne', hNrealdef]; exact W.top_scale_sq
  have hκeq : κ = (T.card : ℝ) / Nreal := by
    have h1 : κ = W.topScale ^ 2 * Ssum := by rw [hκdef, hc_eq]; ring
    rw [h1, htopScaleSq, hSsum_eq]; ring
  have hginner : ⟪g, fpar⟫ = κ * (B.card : ℝ) := by
    rw [hfpareq, real_inner_smul_right, hgdef, inner_indicatorVec, Finset.inter_univ]
  have hmainterm : ⟪g, fpar⟫ = (B.card : ℝ) * (T.card : ℝ) / Nreal := by
    rw [hginner, hκeq]; ring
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
  have hfinal : ⟪g, ((normalizedAdj G D) ^ r) f⟫ - (B.card : ℝ) * (T.card : ℝ) / Nreal =
      ⟪g, ((normalizedAdj G D) ^ r) fperp⟫ := by
    rw [hMf, inner_add_right, hmainterm]; ring
  rw [hfinal]
  have hlamr_nonneg : (0 : ℝ) ≤ (lam / D) ^ r :=
    pow_nonneg (div_nonneg W.lam_nonneg (by positivity)) r
  calc |⟪g, ((normalizedAdj G D) ^ r) fperp⟫|
      ≤ ‖g‖ * ‖((normalizedAdj G D) ^ r) fperp‖ := abs_real_inner_le_norm g _
    _ ≤ ‖g‖ * ((lam / D) ^ r * ‖fperp‖) := mul_le_mul_of_nonneg_left hdecay (norm_nonneg _)
    _ ≤ ‖g‖ * ((lam / D) ^ r * ‖f‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfperp_le hlamr_nonneg)
          (norm_nonneg _)
    _ = (lam / D) ^ r * (‖g‖ * ‖f‖) := by ring

/-- **Iterated Cauchy–Schwarz bound.** The `r`-step analogue of `card_mul_card_le_of_no_adj`: if
`B` has no `r`-step adjacency to `T` at all, `|B|·|T| ≤ ((lam/D)^r)² · |V|²`. Combines the
vanishing fact and the spectral split above exactly as `card_mul_card_le_of_no_adj` combines
`ExpanderMixing.mixing` with the no-adjacency hypothesis. -/
theorem card_mul_card_le_of_no_adj_iterated {V S : Type} [DecidableEq V] [Fintype V]
    [Nonempty V] (G : ConstraintGraph V S) {D : ℕ} {lam : ℝ} (hreg : G.IsRegularWithLoops D)
    (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (r : ℕ) (B T : Finset V)
    (hBT : ∀ v ∈ B, ∀ c : Fin (D ^ r),
      PCP.iteratedStep (PCP.nbrStep G hreg) r v c ∉ T) :
    (B.card : ℝ) * (T.card : ℝ) ≤ ((lam / D) ^ r) ^ 2 * (Fintype.card V : ℝ) ^ 2 := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set θ : ℝ := (lam / D) ^ r with hθdef
  have hθnn : 0 ≤ θ := pow_nonneg (div_nonneg W.lam_nonneg (by positivity)) r
  have hzero := inner_indicatorVec_normalizedAdj_pow_eq_zero_of_no_adj G hreg hDpos r B T hBT
  have hbound := inner_indicatorVec_normalizedAdj_pow_bound G W hDpos r B T
  rw [hzero, zero_sub, abs_neg] at hbound
  have hmain : (B.card : ℝ) * T.card / n ≤ θ * (‖indicatorVec B‖ * ‖indicatorVec T‖) :=
    le_trans (le_abs_self _) hbound
  rw [norm_indicatorVec, norm_indicatorVec, ← Real.sqrt_mul (by positivity)] at hmain
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set s : ℝ := Real.sqrt ((B.card : ℝ) * T.card) with hsdef
  have hsnn : 0 ≤ s := Real.sqrt_nonneg _
  have hssq : s ^ 2 = (B.card : ℝ) * T.card := Real.sq_sqrt (by positivity)
  have hmain2 : (B.card : ℝ) * T.card ≤ θ * n * s := by
    rw [div_le_iff₀ hnpos] at hmain
    linarith [hmain]
  rcases eq_or_lt_of_le hsnn with hs0 | hspos
  · have hzero2 : (B.card : ℝ) * T.card = 0 := by rw [← hssq, ← hs0]; ring
    rw [hzero2]; positivity
  · have hle : s ≤ θ * n := by
      by_contra hcon
      push Not at hcon
      nlinarith [hmain2, hssq, hspos, hcon]
    calc (B.card : ℝ) * T.card = s ^ 2 := hssq.symm
      _ ≤ (θ * n) ^ 2 := by nlinarith [hle, hsnn]
      _ = θ ^ 2 * n ^ 2 := by ring

/-- **Iterated bad-set density bound.** The `r`-step analogue of `card_badSet_le`. -/
theorem card_badSet_le_iterated {V S : Type} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : ConstraintGraph V S) {D : ℕ} {lam : ℝ} (hreg : G.IsRegularWithLoops D)
    (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (μ : ℝ) (hmu : 0 < μ) (r : ℕ)
    (B T : Finset V)
    (hBT : ∀ v ∈ B, ∀ c : Fin (D ^ r),
      PCP.iteratedStep (PCP.nbrStep G hreg) r v c ∉ T)
    (hT : (μ * Fintype.card V : ℝ) ≤ (T.card : ℝ)) :
    (B.card : ℝ) ≤ (((lam / D) ^ r) ^ 2 / μ) * (Fintype.card V : ℝ) := by
  have hkey := card_mul_card_le_of_no_adj_iterated G hreg W hDpos r B T hBT
  exact card_le_of_card_mul_card_le B T hmu hkey hT

/-- **The `r`-step iterated neighbor-choice function covers every vertex**, generalizing
`nbrStep_cover`: for a step function `step` that covers every point, every `x` is the `r`-fold
`Fin.foldl` of `step` from some `y` along some choice sequence. The proof is an induction on `r`
peeling off the first step. -/
theorem exists_foldl_eq_of_cover {Rand : Type} {D : ℕ}
    (step : Rand → Fin D → Rand) (hcover : ∀ x : Rand, ∃ y c, step y c = x) :
    ∀ (r : ℕ) (x : Rand), ∃ (y : Rand) (g : Fin r → Fin D),
      Fin.foldl r (fun acc i => step acc (g i)) y = x := by
  intro r
  induction r with
  | zero => exact fun x => ⟨x, Fin.elim0, by simp [Fin.foldl_zero]⟩
  | succ r ih =>
      intro x
      obtain ⟨y'', g', hg'⟩ := ih x
      obtain ⟨y, p1, hp1⟩ := hcover y''
      refine ⟨y, Fin.cons p1 g', ?_⟩
      rw [Fin.foldl_succ]
      simp only [Fin.cons_zero]
      rw [hp1]
      simp only [Fin.cons_succ]
      exact hg'

/-- Transports `exists_foldl_eq_of_cover` along `iteratedStep`'s `finFunctionFinEquiv` encoding. -/
theorem exists_iteratedStep_eq_of_cover {Rand : Type} {D : ℕ}
    (step : Rand → Fin D → Rand) (hcover : ∀ x : Rand, ∃ y c, step y c = x)
    (r : ℕ) (x : Rand) :
    ∃ (y : Rand) (c : Fin (D ^ r)), PCP.iteratedStep step r y c = x := by
  obtain ⟨y, g, hg⟩ := exists_foldl_eq_of_cover step hcover r x
  refine ⟨y, finFunctionFinEquiv g, ?_⟩
  unfold PCP.iteratedStep
  rw [Equiv.symm_apply_apply]
  exact hg

/-- `nbrStep_cover`, iterated: every vertex `x` is *some* vertex's `r`-step iterated neighbor. -/
theorem iteratedNbrStep_cover {V S : Type} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) {D : ℕ} (hreg : G.IsRegularWithLoops D) (hD : 0 < D)
    (r : ℕ) (x : V) :
    ∃ (y : V) (c : Fin (D ^ r)), PCP.iteratedStep (PCP.nbrStep G hreg) r y c = x :=
  exists_iteratedStep_eq_of_cover (PCP.nbrStep G hreg) (fun x => nbrStep_cover G hreg hD x) r x

/-! ## A quantitative degree bound for the arbitrary-target hitter

`exists_neighborHitterFamily_target` only records `0 < k` for the tuple length `k = D ^ r`. Theorem
2.5 of BGHSV05 needs more: the sampler-amplified verifier's query
complexity is `k` times the base query complexity, so `k` must be *polynomial in `1/(β·μ)`* with an
absolute exponent — independent of `N`, `μ`, `β` — for the amplified verifier to stay `polylog
T`-query.

The pieces below are:

* `exists_signedSpectralWitness_uniform` — `PCP.exists_signedSpectralWitness` with its degree
  `D` and spectral bound `lam` hoisted *outside* the quantification over the vertex count `N`.
  They do not depend on `N` (both are read off the fixed field `ZMod 2503` via
  `Expanders.ZigZag.RVWSpectralResidual.specDeg`/`specLam`), whereas
  `exists_signedSpectralWitness` quantifies them inside.
* `pow_le_of_least_pow_le` — the arithmetic step. Fix `c` once and for all with `D·θ^c ≤ 1`
  (possible since `θ = lam/D < 1`). If `r` is the *least* power with `θ^r ≤ δ`, then
  `D^r ≤ D·(1/δ)^c`. No logarithms are needed: minimality gives `θ^(r-1) > δ`, and raising
  `D·θ^c ≤ 1` to the power `r-1` gives `D^(r-1)·(θ^(r-1))^c ≤ 1`, hence `D^(r-1)·δ^c ≤ 1`.
* `exists_hittingSetFamily_of_witness` / `exists_hittingSetFamily_of_lt_two` — the two cases
  (`N ≥ 1` with a spectral witness, and `N < 2`) of the construction.
-/

/-- `1/√(min x 1) ≤ 1 + 1/x` for `0 < x`: truncating at `1` makes the square root only *increase*
its argument, and `1/min x 1 = max (1/x) 1 ≤ 1 + 1/x`. -/
theorem one_div_sqrt_min_le_one_add_inv {x : ℝ} (hx : 0 < x) :
    1 / Real.sqrt (min x 1) ≤ 1 + 1 / x := by
  have hmpos : (0 : ℝ) < min x 1 := lt_min hx one_pos
  have hm1 : min x 1 ≤ 1 := min_le_right _ _
  have hsq : min x 1 ≤ Real.sqrt (min x 1) := by
    nlinarith [Real.sq_sqrt hmpos.le, Real.sqrt_nonneg (min x 1),
      Real.sqrt_pos.mpr hmpos]
  have h1 : 1 / Real.sqrt (min x 1) ≤ 1 / min x 1 :=
    one_div_le_one_div_of_le hmpos hsq
  have h2 : 1 / min x 1 ≤ 1 + 1 / x := by
    rcases le_total x 1 with h | h
    · rw [min_eq_left h]
      have : (0 : ℝ) < 1 := one_pos
      linarith
    · rw [min_eq_right h, div_one]
      have : (0 : ℝ) < 1 / x := by positivity
      linarith
  exact h1.trans h2

/-- **Least-power degree bound.** Fix a base `D ≥ 1`, a ratio `0 ≤ θ`, and
an exponent `c` chosen once and for all with `D · θ^c ≤ 1`. If `r` is *minimal* with `θ^r ≤ δ`
(only minimality is used, in the form `δ < θ^s` for every `s < r`), then `D^r ≤ D · (1/δ)^c`.

This is what turns "some power `r` works" into a *quantitative* degree bound: `D^r` is polynomial
in `1/δ`, with exponent `c` depending only on `D` and `θ` — not on `δ`. -/
theorem pow_le_of_least_pow_le {D c r : ℕ} {θ δ : ℝ} (hDpos : 0 < D) (hθ0 : 0 ≤ θ)
    (hc : (D : ℝ) * θ ^ c ≤ 1) (hδpos : 0 < δ) (hδ1 : δ ≤ 1)
    (hmin : ∀ s, s < r → δ < θ ^ s) :
    ((D : ℝ) ^ r) ≤ (D : ℝ) * (1 / δ) ^ c := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
  have hinv1 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδpos]; linarith
  have hinvc : (1 : ℝ) ≤ (1 / δ) ^ c := one_le_pow₀ hinv1
  cases r with
  | zero => rw [pow_zero]; nlinarith [hD1, hinvc]
  | succ s =>
      have hθs : δ < θ ^ s := hmin s (Nat.lt_succ_self s)
      have hDsnn : (0 : ℝ) ≤ (D : ℝ) ^ s := by positivity
      have h1 : ((D : ℝ) * θ ^ c) ^ s ≤ 1 := pow_le_one₀ (by positivity) hc
      have h2 : ((D : ℝ) * θ ^ c) ^ s = (D : ℝ) ^ s * (θ ^ s) ^ c := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm c s]
      have h1' : (D : ℝ) ^ s * (θ ^ s) ^ c ≤ 1 := by rw [← h2]; exact h1
      have h3 : δ ^ c ≤ (θ ^ s) ^ c := pow_le_pow_left₀ hδpos.le hθs.le c
      have h4 : (D : ℝ) ^ s * δ ^ c ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left h3 hDsnn) h1'
      have h5 : (D : ℝ) ^ s ≤ (1 / δ) ^ c := by
        rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
        linarith [h4]
      calc (D : ℝ) ^ (s + 1) = (D : ℝ) ^ s * D := by ring
        _ ≤ (1 / δ) ^ c * D := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = (D : ℝ) * (1 / δ) ^ c := by ring

/-- **`PCP.exists_signedSpectralWitness` with uniform constants**: there are `D > 0` and
`0 ≤ lam < D` such that for every `N ≥ 2` there is a `D`-regular graph on `Fin N` with a signed
spectral-gap witness of bound `lam`. The constants are
`Expanders.ZigZag.RVWSpectralResidual.specDeg`/`specLam` of
`Expanders.ZigZag.Dvalc (Fintype.card (ZMod 2503))`; only the graph depends on `N`. A degree
bound with `N`-independent constants needs this order of quantifiers. -/
theorem exists_signedSpectralWitness_uniform :
    ∃ (D : ℕ) (lam : ℝ), 0 < D ∧ 0 ≤ lam ∧ lam < (D : ℝ) ∧
      ∀ N : ℕ, 2 ≤ N → ∃ (G : ConstraintGraph (Fin N) Unit) (_ : G.IsRegularWithLoops D),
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
  refine ⟨Expanders.ZigZag.RVWSpectralResidual.specDeg Dc, Expanders.ZigZag.RVWSpectralResidual.specLam Dc,
    Expanders.ZigZag.RVWSpectralResidual.specDeg_pos hD2,
    (Expanders.ZigZag.RVWSpectralResidual.specLam_pos hD2).le,
    Expanders.ZigZag.RVWSpectralResidual.specLam_lt hD2, ?_⟩
  intro N hN
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  refine ⟨addSelfLoopsCount (Expanders.ZigZag.supplyGraph hD2 R.Hgraph N) (Expanders.ZigZag.spectralLoopCount Dc),
    ?_, ⟨R.signedWitnessAt hD2 N hN⟩⟩
  have hreg0 : (Expanders.ZigZag.supplyGraph hD2 R.Hgraph N).IsRegularWithLoops (Expanders.ZigZag.uniformDeg Dc) :=
    Expanders.ZigZag.supplyGraph_regular hD2 R.Hgraph N
  have h1 := isRegularWithLoops_addSelfLoopsCount hreg0 (Expanders.ZigZag.spectralLoopCount Dc)
  have h2 : Expanders.ZigZag.uniformDeg Dc + 2 * Expanders.ZigZag.spectralLoopCount Dc =
      Expanders.ZigZag.RVWSpectralResidual.specDeg Dc := by
    unfold Expanders.ZigZag.RVWSpectralResidual.specDeg
    rw [Expanders.ZigZag.two_mul_spectralLoopCount]
    ring
  rwa [h2] at h1

/-- The case `N < 2` of `exists_neighborHitterFamily_target`: the identity family
(`F i _ := i`, tuple length `1`) is a covering hitter for every `μ > 0` and `β > 0`, since for
`N = 1` every `T` with `|T| ≥ μN > 0` is all of `Fin N`. -/
theorem exists_hittingSetFamily_of_lt_two (N : ℕ) (hlt : N < 2) (μ β : ℝ)
    (hμ : 0 < μ) (hβ : 0 < β) :
    ∃ Fam : HittingSetFamily N N 1 μ β, ∀ x : Fin N, ∃ j i, Fam.F j i = x := by
  classical
  interval_cases N
  · exact ⟨⟨fun i _ => i.elim0, fun T' _ => by simp⟩, fun x => x.elim0⟩
  · refine ⟨⟨fun i _ => i, fun T' hT' => ?_⟩, fun x => ⟨x, 0, rfl⟩⟩
    have hcardR : (μ : ℝ) ≤ (T'.card : ℝ) := by simpa using hT'
    have hcardle : T'.card ≤ 1 := by simpa using Finset.card_le_univ T'
    have hcardpos : 0 < T'.card := by
      rcases Nat.eq_zero_or_pos T'.card with h0 | hpos
      · exfalso; rw [h0] at hcardR; simp at hcardR; linarith
      · exact hpos
    have hcard1 : T'.card = 1 := by omega
    have hfilterEq :
        (Finset.univ.filter fun i : Fin 1 => ∃ j : Fin 1, (fun i _ => i) i j ∈ T') = T' := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩; exact hj
      · intro hi; exact ⟨0, hi⟩
    rw [hfilterEq, hcard1]
    push_cast
    linarith [hβ]

/-- The case `N ≥ 1` of `exists_neighborHitterFamily_target`: given a signed spectral witness on
`Fin N` and a power `r` with `((lam/D)^r)^2/μ ≤ β`, there is a covering
`HittingSetFamily N N (D^r) μ β` whose tuples are the `r`-step iterated neighbor choices,
`Fam.F i c = PCP.iteratedStep (PCP.nbrStep G hreg) r i c`. The explicit form of `Fam.F` is used by
`PCP.DinurReingold.hittingSample_deviation_eventProb_le`. -/
theorem exists_hittingSetFamily_of_witness {N : ℕ} (hN : 0 < N) {D : ℕ} {lam : ℝ}
    (G : ConstraintGraph (Fin N) Unit) (hreg : G.IsRegularWithLoops D)
    (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (r : ℕ) (μ β : ℝ) (hμ : 0 < μ)
    (hbound : ((lam / D) ^ r) ^ 2 / μ ≤ β) :
    ∃ Fam : HittingSetFamily N N (D ^ r) μ β,
      Fam.F = (fun i c => PCP.iteratedStep (PCP.nbrStep G hreg) r i c) ∧
        ∀ x : Fin N, ∃ j i, Fam.F j i = x := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine ⟨⟨fun i c => PCP.iteratedStep (PCP.nbrStep G hreg) r i c, ?_⟩, rfl, ?_⟩
  · intro T' hT'
    set GOODV : Finset (Fin N) :=
        Finset.univ.filter (fun v => ∃ c : Fin (D ^ r),
          PCP.iteratedStep (PCP.nbrStep G hreg) r v c ∈ T') with hGOODVdef
    set BADV : Finset (Fin N) :=
        Finset.univ.filter (fun v => ¬ ∃ c : Fin (D ^ r),
          PCP.iteratedStep (PCP.nbrStep G hreg) r v c ∈ T') with hBADVdef
    have hsplit : GOODV.card + BADV.card = N := by
      rw [hGOODVdef, hBADVdef, Finset.card_filter_add_card_filter_not, Finset.card_univ,
        Fintype.card_fin]
    have hBT : ∀ v ∈ BADV, ∀ c : Fin (D ^ r),
        PCP.iteratedStep (PCP.nbrStep G hreg) r v c ∉ T' := by
      intro v hv c hc
      exact (Finset.mem_filter.mp hv).2 ⟨c, hc⟩
    have hBADbound : (BADV.card : ℝ) ≤ (((lam / D) ^ r) ^ 2 / μ) * (N : ℝ) := by
      have hT'' : (μ * (Fintype.card (Fin N) : ℝ) : ℝ) ≤ (T'.card : ℝ) := by
        rwa [Fintype.card_fin]
      have hraw := card_badSet_le_iterated G hreg W hDpos μ hμ r BADV T' hBT hT''
      rwa [Fintype.card_fin] at hraw
    have hsplitR : (GOODV.card : ℝ) + (BADV.card : ℝ) = (N : ℝ) := by exact_mod_cast hsplit
    have hBADbound2 : (BADV.card : ℝ) ≤ β * N := by
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      calc (BADV.card : ℝ) ≤ (((lam / D) ^ r) ^ 2 / μ) * N := hBADbound
        _ ≤ β * N := mul_le_mul_of_nonneg_right hbound hNnn
    have hexpand : (1 - β) * (N : ℝ) = (N : ℝ) - β * N := by ring
    rw [hexpand]
    linarith [hsplitR, hBADbound2]
  · intro x
    obtain ⟨y, c, hyc⟩ := iteratedNbrStep_cover G hreg hDpos r x
    exact ⟨y, c, hyc⟩

/-- **Lemma 2.3, quantitative form — absolute constants.** There are two *absolute* natural
numbers `Cdeg > 0` and `cexp` (depending only on the fixed RVW/zig-zag expander behind
`exists_signedSpectralWitness_uniform`, and in particular independent of `N`, `μ` and `β`) such
that the arbitrary-target hitter of `exists_neighborHitterFamily_target` can always be taken with
tuple length

  `k ≤ Cdeg · (1 + 1/(β·μ)) ^ cexp`.

This is what makes the hitter usable as the sampler amplifier of Theorem 2.5 of BGHSV05: the
amplified query complexity is `k` times the base query complexity, so a *polynomial in `1/(β μ)`
with absolute exponent* keeps a `polylog T`-query verifier `polylog T`-query.

The proof takes `Cdeg = D` (the fixed expander's degree) and `cexp = c`, where `c` is any
exponent with `D·(lam/D)^c ≤ 1` (which exists since `lam/D < 1`); the tuple length is `D ^ r` for
the *least* `r` with `(lam/D)^r ≤ δ := √(min (β·μ) 1)`, and `pow_le_of_least_pow_le` converts that
minimality into `D^r ≤ D·(1/δ)^c ≤ D·(1 + 1/(β·μ))^c`.

The family also covers every coordinate, and for `N ≥ 2` the statement gives the construction:
a `Cdeg`-regular graph `G` on `Fin N` with a spectral witness of bound `lam`, and a walk length
`r` with `k = Cdeg ^ r`, `(lam/Cdeg)^(2r)/μ ≤ β` and
`Fam.F i c = PCP.iteratedStep (PCP.nbrStep G hreg) r i (Fin.cast hk c)`. (For `N < 2` the family
is the identity family of `exists_hittingSetFamily_of_lt_two`.) This explicit form is used by
`PCP.DinurReingold.hittingSample_deviation_eventProb_le`. -/
theorem exists_neighborHitterFamily_target_deg_uniform :
    ∃ Cdeg cexp : ℕ, 0 < Cdeg ∧ 0 < cexp ∧
      ∀ (N : ℕ) (μ β : ℝ), 0 < μ → 0 < β → β < 1 →
        ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ (Cdeg : ℝ) * (1 + 1 / (β * μ)) ^ cexp ∧
          ∃ Fam : HittingSetFamily N N k μ β, (∀ x : Fin N, ∃ j i, Fam.F j i = x) ∧
            (2 ≤ N → ∃ (lam : ℝ) (G : ConstraintGraph (Fin N) Unit)
              (hreg : G.IsRegularWithLoops Cdeg) (_W : SignedSpectralGapWitness G Cdeg lam)
              (r : ℕ) (hk : k = Cdeg ^ r),
                (lam / (Cdeg : ℝ)) ^ (2 * r) / μ ≤ β ∧
                ∀ i (c : Fin k),
                  Fam.F i c = PCP.iteratedStep (PCP.nbrStep G hreg) r i (Fin.cast hk c)) := by
  classical
  obtain ⟨D, lam, hDpos, hlam0, hlamD, hwit⟩ := exists_signedSpectralWitness_uniform
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
  have hratio_lt : lam / (D : ℝ) < 1 := by
    rw [div_lt_one hDR]; exact hlamD
  have hratio_nonneg : (0 : ℝ) ≤ lam / (D : ℝ) := div_nonneg hlam0 hDR.le
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (lam / (D : ℝ)) ^ c < 1 / (D : ℝ) :=
    exists_pow_lt_of_lt_one (by positivity) hratio_lt
  have hcbound : (D : ℝ) * (lam / (D : ℝ)) ^ c ≤ 1 := by
    have hmul := mul_lt_mul_of_pos_left hc hDR
    rw [mul_one_div, div_self hDR.ne'] at hmul
    exact hmul.le
  -- `c ≠ 0`: at `c = 0` the bound `hc` reads `1 < 1/D`, impossible since `D ≥ 1`.
  have hcpos : 0 < c := by
    by_contra hc0
    push Not at hc0
    interval_cases c
    simp only [pow_zero] at hc
    have hDinv_le_one : (1 : ℝ) / (D : ℝ) ≤ 1 := by
      rw [div_le_one hDR]; exact hDge1
    linarith
  refine ⟨D, c, hDpos, hcpos, ?_⟩
  intro N μ β hμ hβ hβ1
  have hbmpos : (0 : ℝ) < β * μ := mul_pos hβ hμ
  have hRHSge1 : (1 : ℝ) ≤ (1 + 1 / (β * μ)) ^ c :=
    one_le_pow₀ (by linarith [show (0 : ℝ) < 1 / (β * μ) by positivity])
  have hRHS : (1 : ℝ) ≤ (D : ℝ) * (1 + 1 / (β * μ)) ^ c := by nlinarith [hDge1, hRHSge1]
  rcases lt_or_ge N 2 with hlt | hge
  · obtain ⟨Fam, hcov⟩ := exists_hittingSetFamily_of_lt_two N hlt μ β hμ hβ
    exact ⟨1, one_pos, by simpa using hRHS,
      Fam, hcov, fun h2 => absurd h2 (by omega : ¬ 2 ≤ N)⟩
  · -- the main case
    have hmpos : (0 : ℝ) < min (β * μ) 1 := lt_min hbmpos one_pos
    set δ : ℝ := Real.sqrt (min (β * μ) 1) with hδdef
    have hδpos : 0 < δ := Real.sqrt_pos.mpr hmpos
    have hδ1 : δ ≤ 1 := by
      rw [hδdef]
      simp
    have hδsq : δ ^ 2 ≤ β * μ := by
      rw [hδdef, Real.sq_sqrt hmpos.le]; exact min_le_left _ _
    obtain ⟨G, hreg, ⟨W⟩⟩ := hwit N hge
    have hex : ∃ r : ℕ, (lam / (D : ℝ)) ^ r ≤ δ :=
      PCP.exists_pow_spectralGap_le hDpos hlamD hδpos
    have hr : (lam / (D : ℝ)) ^ Nat.find hex ≤ δ := Nat.find_spec hex
    have hmin : ∀ s, s < Nat.find hex → δ < (lam / (D : ℝ)) ^ s :=
      fun s hs => lt_of_not_ge (Nat.find_min hex hs)
    have hbound : ((lam / (D : ℝ)) ^ Nat.find hex) ^ 2 / μ ≤ β := by
      have hnn : (0 : ℝ) ≤ (lam / (D : ℝ)) ^ Nat.find hex := pow_nonneg hratio_nonneg _
      have hsq : ((lam / (D : ℝ)) ^ Nat.find hex) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hnn hr 2
      rw [div_le_iff₀ hμ]
      nlinarith [hsq, hδsq]
    obtain ⟨Fam, hFeq, hcov⟩ :=
      exists_hittingSetFamily_of_witness (by omega) G hreg W hDpos (Nat.find hex) μ β hμ hbound
    have hbound' : (lam / (D : ℝ)) ^ (2 * Nat.find hex) / μ ≤ β := by
      rw [mul_comm 2 (Nat.find hex), pow_mul]
      exact hbound
    refine ⟨D ^ Nat.find hex, pow_pos hDpos _, ?_,
      Fam, hcov, fun _ => ⟨lam, G, hreg, W, Nat.find hex, rfl, hbound', fun i c => ?_⟩⟩
    swap
    · rw [hFeq]; rfl
    have hkey := pow_le_of_least_pow_le (D := D) (c := c) (r := Nat.find hex)
      (θ := lam / (D : ℝ)) (δ := δ) hDpos hratio_nonneg hcbound hδpos hδ1 hmin
    have hstep : ((1 : ℝ) / δ) ^ c ≤ (1 + 1 / (β * μ)) ^ c :=
      pow_le_pow_left₀ (by positivity) (by rw [hδdef]; exact one_div_sqrt_min_le_one_add_inv hbmpos) c
    have hcast : ((D ^ Nat.find hex : ℕ) : ℝ) = (D : ℝ) ^ Nat.find hex := by push_cast; ring
    rw [hcast]
    exact hkey.trans (mul_le_mul_of_nonneg_left hstep hDR.le)

/-- The degree constant `Cdeg` of `exists_neighborHitterFamily_target_deg_uniform` (chosen from
that existential): the base of the tuple-length bound of the arbitrary-target neighbor-hitter. -/
noncomputable def hitterDegBase : ℕ :=
  exists_neighborHitterFamily_target_deg_uniform.choose

/-- The exponent `cexp` of `exists_neighborHitterFamily_target_deg_uniform` (chosen from that
existential): the exponent of the tuple-length bound of the arbitrary-target neighbor-hitter. -/
noncomputable def hitterDegExp : ℕ :=
  exists_neighborHitterFamily_target_deg_uniform.choose_spec.choose

theorem hitterDegBase_pos : 0 < hitterDegBase :=
  exists_neighborHitterFamily_target_deg_uniform.choose_spec.choose_spec.1

/-- `hitterDegExp` is positive, so the factor `(1 + 1/(β·μ))^hitterDegExp` in the tuple-length
bound grows with `1/(β·μ)`. -/
theorem hitterDegExp_pos : 0 < hitterDegExp :=
  exists_neighborHitterFamily_target_deg_uniform.choose_spec.choose_spec.2.1

/-- **Lemma 2.3, quantitative form.** `exists_neighborHitterFamily_target`, strengthened with an
explicit bound on the tuple length `k`:

  `k ≤ hitterDegBase · (1 + 1/(β·μ)) ^ hitterDegExp`,

where `hitterDegBase` and `hitterDegExp` are absolute constants, independent of `N`, `μ` and `β`,
chosen once from `exists_neighborHitterFamily_target_deg_uniform`. So `k` is polynomial in
`1/(β·μ)` with an absolute exponent, which is what Theorem 2.5 of BGHSV05 needs to keep the
sampler-amplified verifier's query complexity `polylog T`. -/
theorem exists_neighborHitterFamily_target_deg (N : ℕ) (μ β : ℝ) (hμ : 0 < μ) (hβ : 0 < β)
    (hβ1 : β < 1) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ (hitterDegBase : ℝ) * (1 + 1 / (β * μ)) ^ hitterDegExp ∧
      ∃ Fam : HittingSetFamily N N k μ β, ∀ x : Fin N, ∃ j i, Fam.F j i = x := by
  obtain ⟨k, hk, hkbound, Fam, hcov, -⟩ :=
    exists_neighborHitterFamily_target_deg_uniform.choose_spec.choose_spec.2.2 N μ β hμ hβ hβ1
  exact ⟨k, hk, hkbound, Fam, hcov⟩

/-- `exists_neighborHitterFamily_target_deg` together with the construction for `N ≥ 2`: a
`hitterDegBase`-regular graph `G` on `Fin N` with a spectral witness, and a walk length `r` with
`k = hitterDegBase ^ r` and `Fam.F` equal (after the `Fin.cast` along `k = hitterDegBase ^ r`) to
the `r`-step iterated neighbor-choice function. This explicit form is used by
`PCP.DinurReingold.hittingSample_deviation_eventProb_le`. -/
theorem exists_neighborHitterFamily_target_deg_witness (N : ℕ) (μ β : ℝ) (hμ : 0 < μ)
    (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ (hitterDegBase : ℝ) * (1 + 1 / (β * μ)) ^ hitterDegExp ∧
      ∃ Fam : HittingSetFamily N N k μ β, (∀ x : Fin N, ∃ j i, Fam.F j i = x) ∧
        (2 ≤ N → ∃ (lam : ℝ) (G : ConstraintGraph (Fin N) Unit)
          (hreg : G.IsRegularWithLoops hitterDegBase) (_W : SignedSpectralGapWitness G hitterDegBase lam)
          (r : ℕ) (hk : k = hitterDegBase ^ r),
            (lam / (hitterDegBase : ℝ)) ^ (2 * r) / μ ≤ β ∧
            ∀ i (c : Fin k),
              Fam.F i c = PCP.iteratedStep (PCP.nbrStep G hreg) r i (Fin.cast hk c)) :=
  exists_neighborHitterFamily_target_deg_uniform.choose_spec.choose_spec.2.2 N μ β hμ hβ hβ1

/-- **Lemma 2.3, existence for an arbitrary target `(μ, β)`**, Dinur–Reingold's statement ("to
ensure `b ≥ α`, take `d = O(α/μ)`"): for `0 < μ` and `0 < β < 1` there are `k > 0` and a
`HittingSetFamily N N k μ β` whose tuples cover every coordinate (the coverage property needed by
`distanceAmplifier_of_ECC_hitter`).

For `N < 2` the identity family works. For `N ≥ 2` the family is the `r`-step iterated
neighbor-choice function of an expander from `PCP.exists_signedSpectralWitness`, with `r` chosen
so that `((lam/D)^r)² ≤ β·μ` (`card_badSet_le_iterated`, `iteratedNbrStep_cover`). The proof
applies `exists_neighborHitterFamily_target_deg` and forgets its bound on `k`. -/
theorem exists_neighborHitterFamily_target (N : ℕ) (μ β : ℝ) (hμ : 0 < μ) (hβ : 0 < β)
    (hβ1 : β < 1) :
    ∃ (k : ℕ), 0 < k ∧ ∃ (Fam : HittingSetFamily N N k μ β), ∀ x : Fin N, ∃ j i, Fam.F j i = x := by
  obtain ⟨k, hk, -, hFam⟩ := exists_neighborHitterFamily_target_deg N μ β hμ hβ hβ1
  exact ⟨k, hk, hFam⟩

end
end
end PCP.DinurReingold
