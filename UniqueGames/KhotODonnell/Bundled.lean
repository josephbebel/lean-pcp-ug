import UniqueGames.KhotODonnell.Reduction.Main
import UniqueGames.KhotODonnell.Reduction.Regularize
import UniqueGames.DKKMS.Statements

/-!
# The Khot–O'Donnell reduction on bundled Unique Games instances

This module restates Khot–O'Donnell's weighted Max-Cut-Gain construction for the instances
`UniqueGames.DKKMS.BundledGame` (a finite label cover instance with its sizes bundled in) used in
the Dinur–Khot–Kindler–Minzer–Safra (DKKMS) component.  The main result is
`exists_negProbOp_of_bundledGame`: a bundled unique game of value at least `1/2` yields a
Max-Cut-Gain instance with a cut of value `1/2 + ε/8`, and one of small value yields an instance
whose cuts are all at most `1/2 + Θ(ε/log(1/ε))`.  Its composition with Unique Games hardness is
`UniqueGames.DKKMS.maxCutGain_holds`.

## Regularization

`exists_outer_of_labelCover` (module `UniqueGames.KhotODonnell.Reduction.Regularize`) builds a
left-regular `LongCodeOuter` from an arbitrary `BundledGame` with exact value transfer in both
directions. It uses `U := ↥Γ.edges`, with one copy of each left vertex per incident edge, so the
uniform measure on `U` is the degree-weighted measure on left vertices. Each copy has
`D := |E|!` slots that enumerate its whole edge list.

## Weighted and unweighted objectives

`BundledGraph.toNegProbOp` embeds an unweighted graph as a weighted edge distribution
and preserves `cutFraction`. The reverse direction requires unweighting:
`exists_bundledGraph_of_diagFree` uses the quasirandom blow-up of
`UniqueGames.KhotODonnell.Unweighting.Blowup`.

The complete-bipartite relaxation is sound when the operator's diagonal vanishes; self-loops
obstruct it (`UniqueGames.KhotODonnell.Unweighting.CompleteBipartite`). The cube operator's
diagonal and the constructed graph's diagonal are different: the graph diagonal also requires
collision of two independently chosen incident outer edges. Duplicating the outer game's right
vertices `m` times preserves its value and bounds this collision probability by `1/m`. Removing
and renormalizing the diagonal preserves cut values up to the explicit normalization factor,
since self-loops are never cut. `exists_bundledNegProbOp_weighted_diagFree` retains the gap up
to any `δ > 0`. Arbitrary zero-diagonal weights require quasirandom patterns: a
complete-bipartite blow-up alone realizes only weights of the product form `N_i·N_j`.

## Scope of the reduction statement

`UniqueGames.DKKMS.GapReduces` imposes no computability requirement, so the pointwise value
transfer proved here is all `UniqueGames.DKKMS.maxCutGain_holds` needs from Khot–O'Donnell.
For `ε > 1/1200` the NO condition there holds for every graph
(`large_eps_no_side_trivial` in `UniqueGames.DKKMS.Applications.MaxCutGain`), so the
reduction is only applied for small `ε`.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

/-! ## Transporting an instance along a relabelling of vertices -/

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Relabel the vertices of a Max-Cut-Gain instance along an equivalence. -/
def NegProbOp.reindex (e : W ≃ V) (P : NegProbOp V) : NegProbOp W where
  A a b := P.A (e a) (e b)
  nonpos a b := P.nonpos _ _
  symm a b := P.symm _ _
  total_abs := by
    calc ∑ a : W, ∑ b : W, |P.A (e a) (e b)|
        = ∑ v : V, ∑ b : W, |P.A v (e b)| :=
          Equiv.sum_comp e (fun v : V => ∑ b : W, |P.A v (e b)|)
      _ = ∑ v : V, ∑ w : V, |P.A v w| :=
          Finset.sum_congr rfl fun v _ => Equiv.sum_comp e (fun w : V => |P.A v w|)
      _ = 1 := P.total_abs

lemma NegProbOp.cutFraction_reindex (e : W ≃ V) (P : NegProbOp V) (t : W → Bool) :
    (P.reindex e).cutFraction t = P.cutFraction (fun v => t (e.symm v)) := by
  classical
  set F : V → V → ℝ := fun v w =>
    P.w v w * (if t (e.symm v) = t (e.symm w) then (0 : ℝ) else 1) with hF
  calc (P.reindex e).cutFraction t
      = ∑ a : W, ∑ b : W, F (e a) (e b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp [hF, NegProbOp.w, NegProbOp.reindex]
    _ = ∑ v : V, ∑ b : W, F v (e b) := Equiv.sum_comp e (fun v : V => ∑ b : W, F v (e b))
    _ = ∑ v : V, ∑ w : V, F v w := Finset.sum_congr rfl fun v _ => Equiv.sum_comp e (F v)
    _ = P.cutFraction (fun v => t (e.symm v)) := rfl

/-- A cut of a relabelled instance transports back. -/
lemma NegProbOp.exists_cutFraction_ge_of_reindex {c : ℝ} (e : W ≃ V) (P : NegProbOp V)
    (h : ∃ t : W → Bool, c ≤ (P.reindex e).cutFraction t) :
    ∃ t : V → Bool, c ≤ P.cutFraction t := by
  obtain ⟨t, ht⟩ := h
  exact ⟨fun v => t (e.symm v), by rwa [NegProbOp.cutFraction_reindex] at ht⟩

/-- A uniform upper bound on all cuts transports forward along a relabelling. -/
lemma NegProbOp.forall_cutFraction_le_reindex {c : ℝ} (e : W ≃ V) (P : NegProbOp V)
    (h : ∀ t : V → Bool, P.cutFraction t ≤ c) (t : W → Bool) :
    (P.reindex e).cutFraction t ≤ c := by
  rw [NegProbOp.cutFraction_reindex]
  exact h _

lemma NegProbOp.cutFraction_reindex_comp (e : W ≃ V) (P : NegProbOp V) (t : V → Bool) :
    (P.reindex e).cutFraction (fun a => t (e a)) = P.cutFraction t := by
  rw [NegProbOp.cutFraction_reindex]
  simp

/-! ## Counting edges by ordered pairs -/

open scoped Classical in
lemma sum_indicator_mem {n : ℕ} (E : Finset (Fin n × Fin n)) :
    ∑ p : Fin n × Fin n, (if p ∈ E then (1 : ℝ) else 0) = (E.card : ℝ) := by
  classical
  rw [Finset.sum_boole, Finset.filter_univ_mem]

open scoped Classical in
lemma sum_sum_indicator_mem {n : ℕ} (E : Finset (Fin n × Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, (if (i, j) ∈ E then (1 : ℝ) else 0) = (E.card : ℝ) := by
  classical
  rw [← sum_indicator_mem E, Fintype.sum_prod_type]

open scoped Classical in
lemma sum_sum_indicator_mem_swap {n : ℕ} (E : Finset (Fin n × Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, (if (j, i) ∈ E then (1 : ℝ) else 0) = (E.card : ℝ) := by
  classical
  rw [Finset.sum_comm]
  exact sum_sum_indicator_mem E

open scoped Classical in
/-- Counting the cut edges by summing over ordered pairs. -/
lemma sum_sum_indicator_cut {n : ℕ} (E : Finset (Fin n × Fin n)) (s : Fin n → Bool) :
    ∑ i : Fin n, ∑ j : Fin n,
        (if (i, j) ∈ E then (1 : ℝ) else 0) * (if s i = s j then (0 : ℝ) else 1)
      = ((E.filter fun e => s e.1 ≠ s e.2).card : ℝ) := by
  classical
  have hcard : ∑ p : Fin n × Fin n,
      (if p ∈ E then (1 : ℝ) else 0) * (if s p.1 = s p.2 then (0 : ℝ) else 1)
      = ((E.filter fun e => s e.1 ≠ s e.2).card : ℝ) := by
    have hpt : ∀ p : Fin n × Fin n,
        (if p ∈ E then (1 : ℝ) else 0) * (if s p.1 = s p.2 then (0 : ℝ) else 1)
          = if p ∈ E ∧ s p.1 ≠ s p.2 then (1 : ℝ) else 0 := by
      intro p
      by_cases h1 : p ∈ E <;> by_cases h2 : s p.1 = s p.2 <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => hpt p, Finset.sum_boole]
    congr 2
    ext p
    simp [Finset.mem_filter]
  rw [← hcard, Fintype.sum_prod_type]

/-! ## The unweighted objective embeds into `NegProbOp`

The symmetrized edge distribution preserves the unweighted cut objective. -/

open scoped Classical in
/-- The symmetrized edge distribution of an unweighted graph. -/
def bundledGraphWeight (H : DKKMS.BundledGraph) (i j : Fin H.n) : ℝ :=
  ((if (i, j) ∈ H.edges then (1 : ℝ) else 0) + (if (j, i) ∈ H.edges then (1 : ℝ) else 0))
    / (2 * (H.edges.card : ℝ))

lemma bundledGraph_card_pos (H : DKKMS.BundledGraph) : 0 < (H.edges.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr H.edges_nonempty

open scoped Classical in
lemma bundledGraphWeight_nonneg (H : DKKMS.BundledGraph) (i j : Fin H.n) :
    0 ≤ bundledGraphWeight H i j := by
  have := bundledGraph_card_pos H
  unfold bundledGraphWeight
  positivity

open scoped Classical in
/-- The unweighted Max-Cut objective is a `NegProbOp`. -/
def BundledGraph.toNegProbOp (H : DKKMS.BundledGraph) : NegProbOp (Fin H.n) where
  A i j := -bundledGraphWeight H i j
  nonpos i j := by linarith [bundledGraphWeight_nonneg H i j]
  symm i j := by unfold bundledGraphWeight; ring
  total_abs := by
    have hcard := bundledGraph_card_pos H
    have habs : ∀ i j : Fin H.n, |(-bundledGraphWeight H i j)| = bundledGraphWeight H i j := by
      intro i j
      rw [abs_neg, abs_of_nonneg (bundledGraphWeight_nonneg H i j)]
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => habs i j]
    have hsplit : ∀ i : Fin H.n, ∑ j : Fin H.n, bundledGraphWeight H i j
        = (∑ j : Fin H.n, ((if (i, j) ∈ H.edges then (1 : ℝ) else 0)
            + (if (j, i) ∈ H.edges then (1 : ℝ) else 0))) / (2 * (H.edges.card : ℝ)) := by
      intro i
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => rfl
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hsplit i, ← Finset.sum_div]
    have hnum : ∑ i : Fin H.n, ∑ j : Fin H.n, ((if (i, j) ∈ H.edges then (1 : ℝ) else 0)
        + (if (j, i) ∈ H.edges then (1 : ℝ) else 0)) = 2 * (H.edges.card : ℝ) := by
      rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => Finset.sum_add_distrib,
        Finset.sum_add_distrib, sum_sum_indicator_mem, sum_sum_indicator_mem_swap]
      ring
    rw [hnum]
    field_simp

open scoped Classical in
/-- The embedding preserves the unweighted cut fraction. -/
theorem BundledGraph.cutFraction_toNegProbOp (H : DKKMS.BundledGraph) (s : Fin H.n → Bool) :
    (BundledGraph.toNegProbOp H).cutFraction s = H.cutFraction s := by
  classical
  have hcard := bundledGraph_card_pos H
  have hw : ∀ i j : Fin H.n, (BundledGraph.toNegProbOp H).w i j = bundledGraphWeight H i j := by
    intro i j
    show -(-bundledGraphWeight H i j) = _
    ring
  show ∑ i : Fin H.n, ∑ j : Fin H.n,
      (BundledGraph.toNegProbOp H).w i j * (if s i = s j then (0 : ℝ) else 1) = _
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => by rw [hw i j]]
  have hsplit : ∀ i j : Fin H.n, bundledGraphWeight H i j * (if s i = s j then (0 : ℝ) else 1)
      = ((if (i, j) ∈ H.edges then (1 : ℝ) else 0) * (if s i = s j then (0 : ℝ) else 1)
          + (if (j, i) ∈ H.edges then (1 : ℝ) else 0) * (if s i = s j then (0 : ℝ) else 1))
        / (2 * (H.edges.card : ℝ)) := by
    intro i j
    unfold bundledGraphWeight
    ring
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hsplit i j]
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => (Finset.sum_div _ _ _).symm,
    ← Finset.sum_div]
  have hswap : ∑ i : Fin H.n, ∑ j : Fin H.n,
      (if (j, i) ∈ H.edges then (1 : ℝ) else 0) * (if s i = s j then (0 : ℝ) else 1)
      = ((H.edges.filter fun e => s e.1 ≠ s e.2).card : ℝ) := by
    rw [Finset.sum_comm, ← sum_sum_indicator_cut H.edges s]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h : (if s b = s a then (0 : ℝ) else 1) = (if s a = s b then (0 : ℝ) else 1) :=
      if_congr eq_comm rfl rfl
    rw [h]
  have hnum : ∑ i : Fin H.n, ∑ j : Fin H.n,
      ((if (i, j) ∈ H.edges then (1 : ℝ) else 0) * (if s i = s j then (0 : ℝ) else 1)
        + (if (j, i) ∈ H.edges then (1 : ℝ) else 0) * (if s i = s j then (0 : ℝ) else 1))
      = 2 * ((H.edges.filter fun e => s e.1 ≠ s e.2).card : ℝ) := by
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => Finset.sum_add_distrib,
      Finset.sum_add_distrib, sum_sum_indicator_cut, hswap]
    ring
  rw [hnum]
  show _ = ((H.edges.filter fun e => s e.1 ≠ s e.2).card : ℝ) / (H.edges.card : ℝ)
  field_simp

/-! ## Regularization

The Khot–O'Donnell reduction takes a left-regular `UniqueGames.LongCodeOuter` as input, whose
value averages over (left vertex, edge-slot) pairs; a `UniqueGames.DKKMS.BundledGame` carries a
`Finset` of edges and averages over edges. `exists_outer_of_labelCover` reconciles these
averaging conventions. -/

/-- Regularization of a bundled unique game: there is a left-regular `LongCodeOuter` with `D`
slots per left vertex such that every `G.Yes c` gives labellings of value at least `c`, and
`G.No c` bounds every labelling's value by `c`.

This is `exists_outer_of_labelCover`; its docstring describes the construction and why
duplicating left vertices does not inflate the optimum. -/
theorem exists_outer_of_bundledGame (G : DKKMS.BundledGame) (huniq : G.IsUniqueGame) :
    ∃ (D : ℕ) (Gout : LongCodeOuter.{0, 0} G.sA D), Nonempty Gout.U ∧ NeZero D ∧
      (∀ c : ℝ, G.Yes c → ∃ labU labV, c ≤ longCodeOuterValue Gout labU labV) ∧
      (∀ c : ℝ, G.No c → ∀ labU labV, longCodeOuterValue Gout labU labV ≤ c) :=
  exists_outer_of_labelCover G.game huniq

/-! ## The reduction at the level of bundled objects -/

/-- The reduction's value transfer, for `UniqueGames.DKKMS.BundledGame`.

For `0 < ε ≤ 1/100` and a unique game `G` with `sA ≠ 0`, there is a Max-Cut-Gain instance `P`
such that: if `G` has an assignment of value at least `1/2`, then `P` has a cut of value at least
`1/2 + ε/8`; and if every assignment of `G` has value at most `koGamma ε / 2`, then every cut of
`P` has value at most `1/2 + koGoodThreshold ε = 1/2 + Θ(ε/log(1/ε))`.

The `1/2` versus `Θ(ε/log(1/ε))` gap is why `UniqueGames.DKKMS.UGHalfStatement`, which supplies a
value-`1/2` unique game, is the right input.

The proof applies `exists_outer_of_bundledGame`, then `koCutFraction_ge_of_half` (completeness)
and `koReduction_soundness` (soundness) to the operator `koOperator`. -/
theorem exists_negProbOp_of_bundledGame {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (G : DKKMS.BundledGame) (huniq : G.IsUniqueGame) (hsA : G.sA ≠ 0) :
    ∃ (n : ℕ) (P : NegProbOp (Fin n)),
      (G.Yes (1 / 2) → ∃ t : Fin n → Bool, 1 / 2 + eps / 8 ≤ P.cutFraction t)
      ∧ (G.No (koGamma eps / 2) →
          ∀ t : Fin n → Bool, P.cutFraction t ≤ 1 / 2 + koGoodThreshold eps) := by
  classical
  have : NeZero G.sA := ⟨hsA⟩
  obtain ⟨D, Gout, hne, hD, hyes, hno⟩ := exists_outer_of_bundledGame G huniq
  have : Nonempty Gout.U := hne
  have : NeZero D := hD
  have : DecidableEq Gout.V := Classical.decEq _
  have heps0 : (0 : ℝ) ≤ eps := le_of_lt heps
  have heps1 : eps ≤ 1 / 2 := by linarith
  set P : NegProbOp (KOVertex Gout) := koOperator eps Gout heps0 heps1 with hP
  refine ⟨Fintype.card (KOVertex Gout), P.reindex (Fintype.equivFin (KOVertex Gout)).symm,
    ?_, ?_⟩
  · -- completeness
    rintro hYes
    obtain ⟨labU, labV, hval⟩ := hyes (1 / 2) hYes
    refine ⟨fun a => koDictatorCut Gout labV ((Fintype.equivFin (KOVertex Gout)).symm a), ?_⟩
    rw [NegProbOp.cutFraction_reindex_comp]
    exact koCutFraction_ge_of_half eps Gout labU labV heps0 heps1 hval
  · -- soundness
    rintro hNo t
    by_contra hcon
    have hgt : 1 / 2 + koGoodThreshold eps
        ≤ (P.reindex (Fintype.equivFin (KOVertex Gout)).symm).cutFraction t := by
      linarith [not_le.mp hcon]
    rw [NegProbOp.cutFraction_reindex] at hgt
    obtain ⟨labU, labV, hval⟩ :=
      koReduction_soundness Gout heps heps' heps1 _ hgt
    have hle := hno (koGamma eps / 2) hNo labU labV
    have hpos := koGamma_pos heps heps'
    linarith

end

end UniqueGames.KhotODonnell
