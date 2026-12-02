import Games.FeigeKilian.McKayWormald.Lemma35.WAggregate
import Games.FeigeKilian.McKayWormald.Lemma35.CapacityNonemptiness
import Games.FeigeKilian.McKayWormald.Lemma35.TargetFiberPositivity
import Games.FeigeKilian.McKayWormald.Selectors.Rectangle

/-!
# McKay--Wormald: positivity of the selected vertex-degree fibres

The ratio formula of Lemma 3.5 of McKay--Wormald (*Asymptotic enumeration by degree sequence of
graphs with degrees `o(n^(1/2))`*) divides by the fibre sizes `n_r`, the numbers of pairings of a
class in which a fixed vertex `v` has double-link degree `r`. This file proves that these fibres
are nonempty whenever the class is. Following the paper's finite switchings, one deletes a marked
incident or non-incident double link, chooses an edge on the other side whose endpoints both have
two residual ports, and transfers positivity with the target-fibre theorems of
`TargetFiberPositivity`. Positivity propagates down from the degree of a witness pairing to
`0` and then up to every `r` with `2r ≤ d`. The final theorems combine this with the eventual
nonemptiness of the bounded classes for simple `d`-regular graphs with `d = o(√n)`, which yields
the estimate `n_r / n_0 = Q (1 + ζ)` without a positivity hypothesis.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators
open scoped Topology

/-- If `4 ≤ d`, `1 + 4|E(R)| ≤ n` and `|E(R)| < C(n - 1 - 4|E(R)|, 2)`, some `xy ∈ X(R)` has
both endpoints with at least two residual ports. The proof uses the positivity of the weighted
sum over `X(R)`. -/
theorem mckayWormaldLemma35_X_capacity_pair_of_sparseResidual
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 4 ≤ d)
    (hn : 1 + 4 * R.1.edgeFinset.card ≤ n)
    (hpair : R.1.edgeFinset.card <
      (n - 1 - 4 * R.1.edgeFinset.card).choose 2) :
    ∃ xx ∈ mckayWormaldLemma35X R,
      2 ≤ d - 2 * R.1.degree xx.1 ∧
        2 ≤ d - 2 * R.1.degree xx.2 := by
  have hXpos := mckayWormaldLemma35_X_weight_sum_pos_of_sparseResidual R hd hn hpair
  dsimp only at hXpos
  have hnonneg : ∀ xx ∈ mckayWormaldLemma35X R,
      0 ≤
        ((d - 2 * R.1.degree xx.1 : ℕ) : ℝ) *
          (((d - 2 * R.1.degree xx.1 : ℕ) - 1 : ℕ) : ℝ) *
          (((d - 2 * R.1.degree xx.2 : ℕ) : ℝ) *
            (((d - 2 * R.1.degree xx.2 : ℕ) - 1 : ℕ) : ℝ)) := by
    intro xx hxx
    positivity
  obtain ⟨xx, hxx, hpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg hnonneg).mp hXpos
  have hleft :
      0 <
        ((d - 2 * R.1.degree xx.1 : ℕ) : ℝ) *
          (((d - 2 * R.1.degree xx.1 : ℕ) - 1 : ℕ) : ℝ) := by
    have hright :
        0 ≤
          ((d - 2 * R.1.degree xx.2 : ℕ) : ℝ) *
            (((d - 2 * R.1.degree xx.2 : ℕ) - 1 : ℕ) : ℝ) := by
      positivity
    nlinarith
  have hright :
      0 <
        ((d - 2 * R.1.degree xx.2 : ℕ) : ℝ) *
          (((d - 2 * R.1.degree xx.2 : ℕ) - 1 : ℕ) : ℝ) := by
    have hleft0 :
        0 ≤
          ((d - 2 * R.1.degree xx.1 : ℕ) : ℝ) *
            (((d - 2 * R.1.degree xx.1 : ℕ) - 1 : ℕ) : ℝ) := by
      positivity
    nlinarith
  have hleft1 :
      0 < (((d - 2 * R.1.degree xx.1 : ℕ) - 1 : ℕ) : ℝ) := by
    have hq0 : 0 ≤ ((d - 2 * R.1.degree xx.1 : ℕ) : ℝ) := by
      positivity
    nlinarith
  have hright1 :
      0 < (((d - 2 * R.1.degree xx.2 : ℕ) - 1 : ℕ) : ℝ) := by
    have hq0 : 0 ≤ ((d - 2 * R.1.degree xx.2 : ℕ) : ℝ) := by
      positivity
    nlinarith
  have hleft1' : 0 < (d - 2 * R.1.degree xx.1 : ℕ) - 1 := by
    exact_mod_cast hleft1
  have hright1' : 0 < (d - 2 * R.1.degree xx.2 : ℕ) - 1 := by
    exact_mod_cast hright1
  refine ⟨xx, hxx, ?_, ?_⟩ <;> omega

/-- Positivity transfer from the fibre over `R + vw` to the fibre over `R + xx'` (both endpoints
of `xx'` having two residual ports) under the size bound `10240 (N₂ + d + 2) ≤ n`, which supplies
all scale hypotheses of `mckayWormaldLemma35_targetFiber_card_pos_of_capacity_ne`. -/
theorem mckayWormaldLemma35_targetFiber_card_pos_of_selector_scale
    {n d : ℕ} {v : Fin n} {r : ℕ} (i : mckayWormaldClassIndex n d)
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (w x x' : Fin n)
    (hn : 0 < n) (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hselector : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hvw : v ≠ w) (hxxlt : x < x')
    (hRvw : ¬ R.1.Adj v w) (hRxx : ¬ R.1.Adj x x')
    (hD1xx : ¬ (R.1 ⊔ SimpleGraph.edge v w).Adj x x')
    (hX : (x, x') ∈ mckayWormaldLemma35X R)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble1 : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge x x').edgeFinset.card)
    (hidouble2 : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber2 : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hqx : 2 ≤ d - 2 * R.1.degree x)
    (hqx' : 2 ≤ d - 2 * R.1.degree x') :
    0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge x x')) := by
  have hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d) := by
    have hmax := mckayWormaldDegree_le_maximum (fun _ : Fin n => d) ⟨0, hn⟩
    omega
  have hbase := mckayWormaldLemma35_selector_full_budget_of_scale
    R hn hd hpar hi hselector
  have hinputs := mckayWormaldLemma35_sparseResidual_uniform_error_inputs_of_scale
    R w hg hbase.1 hbase.2.2
  dsimp only at hinputs
  have hmass := hinputs.2.1 (x, x') hX
  have hsmall := hinputs.2.2.1 (x, x') hX
  exact mckayWormaldLemma35_targetFiber_card_pos_of_capacity_ne
    i R.1 v w x x' hvw hxxlt hRvw hRxx hD1xx hiell hidouble1 hidouble2 hit
    hfiber2 hbase.1 hbase.2.1 hg (by simpa only using hmass) (by simpa only using hsmall)
    hqx hqx'

/-- The transfer of `mckayWormaldLemma35_targetFiber_card_pos_of_selector_scale` in the other
direction: from the fibre over `R + xx'` to the fibre over `R + vw`. -/
theorem mckayWormaldLemma35_targetFiber_card_pos_of_selector_scale_reverse
    {n d : ℕ} {v : Fin n} {r : ℕ} (i : mckayWormaldClassIndex n d)
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (x x' w : Fin n)
    (hn : 0 < n) (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hselector : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hvw : v ≠ w) (hxxlt : x < x') (hRxx : ¬ R.1.Adj x x')
    (hRvw : ¬ R.1.Adj v w)
    (hD1 : ¬ (R.1 ⊔ SimpleGraph.edge x x').Adj v w)
    (hX : (x, x') ∈ mckayWormaldLemma35X R)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleTarget : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hidoubleSource : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge x x').edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberSource : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge x x')))
    (hqv : 2 ≤ d - 2 * R.1.degree v)
    (hqw : 2 ≤ d - 2 * R.1.degree w) :
    0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)) := by
  have hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d) := by
    have hmax := mckayWormaldDegree_le_maximum (fun _ : Fin n => d) ⟨0, hn⟩
    omega
  have hbase := mckayWormaldLemma35_selector_full_budget_of_scale
    R hn hd hpar hi hselector
  have hinputs := mckayWormaldLemma35_sparseResidual_uniform_error_inputs_of_scale
    R w hg hbase.1 hbase.2.2
  dsimp only at hinputs
  have hmass := hinputs.2.1 (x, x') hX
  have hsmall := hinputs.2.2.1 (x, x') hX
  have hgraphComm :
      (R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x' =
        (R.1 ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w := by
    ext a b
    simp [SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
  rcases lt_or_gt_of_ne hvw with hvwlt | hwvlt
  · exact mckayWormaldLemma35_targetFiber_card_pos_of_capacity_ne
      i R.1 x x' v w (ne_of_lt hxxlt) hvwlt hRxx hRvw hD1 hiell
      hidoubleTarget hidoubleSource hit hfiberSource hbase.1 hbase.2.1 hg
      (by simpa only [hgraphComm] using hmass)
      (by simpa only [hgraphComm] using hsmall) hqv hqw
  · have hRwv : ¬ R.1.Adj w v := by
      intro h
      exact hRvw ((R.1.adj_comm w v).mp h)
    have hD1' : ¬ (R.1 ⊔ SimpleGraph.edge x x').Adj w v := by
      intro h
      exact hD1 ((R.1 ⊔ SimpleGraph.edge x x').adj_comm w v |>.mp h)
    have hgraphTarget : R.1 ⊔ SimpleGraph.edge w v =
        R.1 ⊔ SimpleGraph.edge v w := by
      rw [SimpleGraph.edge_comm w v]
    have hcardTarget :
        (R.1 ⊔ SimpleGraph.edge w v).edgeFinset.card =
          (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := by
      rw [SimpleGraph.card_edgeFinset_sup_edge R.1 hRwv (ne_of_lt hwvlt),
        SimpleGraph.card_edgeFinset_sup_edge R.1 hRvw (ne_of_gt hwvlt)]
    have hidoubleTarget' : (i.2.1.1 : ℕ) =
        (R.1 ⊔ SimpleGraph.edge w v).edgeFinset.card :=
      hidoubleTarget.trans hcardTarget.symm
    have hcommon :
        (R.1 ⊔ SimpleGraph.edge w v) ⊔ SimpleGraph.edge x x' =
          (R.1 ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w := by
      rw [hgraphTarget]
      ext a b
      simp [SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
    have htarget :=
      mckayWormaldLemma35_targetFiber_card_pos_of_capacity_ne
        i R.1 x x' w v (ne_of_lt hxxlt) hwvlt hRxx hRwv hD1' hiell
        hidoubleTarget' hidoubleSource hit hfiberSource hbase.1 hbase.2.1 hg
        (by simpa only [hcommon] using hmass)
        (by simpa only [hcommon] using hsmall) hqw hqv
    simpa only [hgraphTarget] using htarget

/-- A pairing in the degree-`s` fibre (`1 ≤ s`) yields a residual graph `R` and `w ∈ W(R)` such
that the fibre over `R + vw` is nonempty, by deleting an incident double link. -/
theorem mckayWormaldLemma35_incident_residual_source_of_mem
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s : ℕ)
    (hs : 1 ≤ s)
    (p : mckayWormaldConfigurationClass i)
    (hp : p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s) :
    ∃ R : mckayWormaldLemma35ResidualGraph i v s, ∃ w : Fin n,
      w ∈ mckayWormaldLemma35W R ∧
        0 < Fintype.card
          (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)) := by
  let D := mckayWormaldDoubleLinkGraph p.1.1
  have hdeg : D.degree v = s := by
    change (mckayWormaldDoubleLinkGraph p.1.1).degree v = s
    rw [mckayWormaldDoubleLinkGraph_degree_eq_cellDegree]
    exact (Finset.mem_filter.mp hp).2
  have hcardN : Fintype.card {w : Fin n // D.Adj v w} = s := by
    change Fintype.card (D.neighborSet v) = s
    rw [D.card_neighborSet_eq_degree, hdeg]
  have hcardNpos : 0 < Fintype.card {w : Fin n // D.Adj v w} := by
    rw [hcardN]
    omega
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hcardNpos
  let z : mckayWormaldLemma35MarkedIncidentType i v s :=
    ⟨⟨p, hp⟩, w⟩
  let Rm := mckayWormaldLemma35MarkedIncidentToResidual i v s z
  refine ⟨Rm.1, Rm.2.1.1, Rm.2.1.2, ?_⟩
  exact Fintype.card_pos_iff.mpr ⟨Rm.2.2⟩

/-- A pairing in the degree-`s` fibre (`s + 1 ≤ delta`) yields a residual graph `R` (with `v` of
degree `s` in `R`) and `xy ∈ X(R)` such that the fibre over `R + xy` is nonempty, by deleting a
non-incident double link. -/
theorem mckayWormaldLemma35_nonincident_residual_source_of_mem
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s : ℕ)
    (hrd : s + 1 ≤ i.2.1.1)
    (p : mckayWormaldConfigurationClass i)
    (hp : p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s) :
    ∃ R : mckayWormaldLemma35ResidualGraph i v (s + 1), ∃ xx : Fin n × Fin n,
      xx ∈ mckayWormaldLemma35X R ∧
        0 < Fintype.card
          (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) := by
  let psub : mckayWormaldLemma35VertexFiberType i v s := ⟨p, hp⟩
  have hcard := mckayWormaldLemma35_nonincident_marked_card
    i v s (s + 1) rfl hrd psub
  have hcardpos : 0 < Fintype.card {xx : Fin n × Fin n //
      xx ∈ mckayWormaldLemma35NonincidentEdgeFinset
        (mckayWormaldDoubleLinkGraph p.1.1) v} := by
    rw [hcard]
    omega
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp hcardpos
  let zm : mckayWormaldLemma35MarkedNonincidentType i v s := ⟨psub, z⟩
  let Rm := mckayWormaldLemma35MarkedNonincidentToResidual i v s (s + 1) rfl zm
  refine ⟨Rm.1, Rm.2.1.1, Rm.2.1.2, ?_⟩
  exact Fintype.card_pos_iff.mpr ⟨Rm.2.2⟩

/-- Let the class `i` have no loops, no triple links and at most `N₂` double links, and let
`10240 (N₂ + d + 2) ≤ n`. If the degree-`s` fibre is nonempty, `s + 1 ≤ delta` and
`2(s + 1) ≤ d`, then the degree-`(s + 1)` fibre is nonempty. -/
theorem mckayWormaldLemma35_vertexFiber_card_pos_succ_of_mem
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s : ℕ)
    (hn : 0 < n) (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hselector : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (hsr : s + 1 ≤ i.2.1.1)
    (hcapacity : 2 * (s + 1) ≤ d)
    (p : mckayWormaldConfigurationClass i)
    (hp : p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s) :
    0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (s + 1)).card := by
  obtain ⟨R, xx, hxx, hsource⟩ :=
    mckayWormaldLemma35_nonincident_residual_source_of_mem i v s hsr p hp
  have hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d) := by
    have hmax := mckayWormaldDegree_le_maximum (fun _ : Fin n => d) ⟨0, hn⟩
    omega
  have hsparse := mckayWormaldLemma35_sparse_capacity_premises_of_selector_bound
    R hi (by omega)
  obtain ⟨w, hw, hqw⟩ := mckayWormaldLemma35_W_capacity_pos_of_sparseResidual
    R hd hsparse.1 hsparse.2
  have hxxdata := (Finset.mem_filter.mp hxx).2
  have hwdata := (Finset.mem_filter.mp hw).2
  have hdegreeR' : R.1.degree v + 1 = s + 1 := by
    simpa only [mckayWormaldCanonicalDegree_eq_simpleGraph_degree] using R.2.2
  have hdegreeR : R.1.degree v = s := by
    omega
  have hqv : 2 ≤ d - 2 * R.1.degree v := by
    rw [hdegreeR]
    omega
  have hcardX :
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card =
        R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hxxdata.2.2.2 (ne_of_lt hxxdata.1)
  have hidoubleX : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card := hcardX.symm
  have hcardW :
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card =
        R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hwdata.2 (Ne.symm hwdata.1)
  have hidoubleW : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := hcardW.symm
  have hD1 : ¬ (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).Adj v w := by
    intro h
    rw [SimpleGraph.sup_adj] at h
    rcases h with hR | hE
    · exact hwdata.2 hR
    · rcases (SimpleGraph.edge_adj xx.1 xx.2 v w).mp hE |>.1 with hE | hE
      · exact hxxdata.2.1 hE.1.symm
      · exact hxxdata.2.2.1 hE.1.symm
  have htarget :=
    mckayWormaldLemma35_targetFiber_card_pos_of_selector_scale_reverse
      i R xx.1 xx.2 w hn hd hpar hi hselector (Ne.symm hwdata.1)
      hxxdata.1 hxxdata.2.2.2 hwdata.2 hD1 hxx hiell hidoubleW hidoubleX hit
      hsource hqv hqw
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp htarget
  let wsub : {w : Fin n // w ∈ mckayWormaldLemma35W R} := ⟨w, hw⟩
  have hmem := mckayWormaldLemma35ResidualMarked_inv_mem i v (s + 1) R wsub q
  exact Finset.card_pos.mpr ⟨q.1, hmem⟩

/-- If the degree-`s` fibre (`1 ≤ s`) is nonempty, then so is the degree-`(s - 1)` fibre. The
residual triple obtained by deleting an incident double link supplies the nonempty source fibre for
the switching. -/
theorem mckayWormaldLemma35_vertexFiber_card_pos_pred_of_mem
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s : ℕ)
    (hn : 0 < n) (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hselector : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (hs : 1 ≤ s)
    (p : mckayWormaldConfigurationClass i)
    (hp : p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s) :
    0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (s - 1)).card := by
  obtain ⟨R, w, hw, hsource⟩ :=
    mckayWormaldLemma35_incident_residual_source_of_mem i v s hs p hp
  have hwdata := (Finset.mem_filter.mp hw).2
  have hsparse := mckayWormaldLemma35_sparse_capacity_premises_of_selector_bound
    R hi (by omega)
  obtain ⟨xx, hxx, hqx, hqx'⟩ :=
    mckayWormaldLemma35_X_capacity_pair_of_sparseResidual R hd hsparse.1 hsparse.2
  have hxxdata := (Finset.mem_filter.mp hxx).2
  have hcardX :
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card =
        R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hxxdata.2.2.2 (ne_of_lt hxxdata.1)
  have hidoubleX : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card := hcardX.symm
  have hcardW :
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card =
        R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hwdata.2 (Ne.symm hwdata.1)
  have hidoubleW : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := hcardW.symm
  have hD1 : ¬ (R.1 ⊔ SimpleGraph.edge v w).Adj xx.1 xx.2 := by
    intro h
    rw [SimpleGraph.sup_adj] at h
    rcases h with hR | hE
    · exact hxxdata.2.2.2 hR
    · rcases (SimpleGraph.edge_adj v w xx.1 xx.2).mp hE |>.1 with hE | hE
      · exact hxxdata.2.1 hE.1
      · exact hxxdata.2.2.1 hE.2
  have htarget :=
    mckayWormaldLemma35_targetFiber_card_pos_of_selector_scale
      i R w xx.1 xx.2 hn hd hpar hi hselector (Ne.symm hwdata.1)
      hxxdata.1 hwdata.2 hxxdata.2.2.2 hD1 hxx hiell hidoubleX hidoubleW hit
      hsource hqx hqx'
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp htarget
  let xxsub : {xx : Fin n × Fin n // xx ∈ mckayWormaldLemma35X R} :=
    ⟨xx, hxx⟩
  have hmem := mckayWormaldLemma35ResidualNonincident_inv_mem
    i v (s - 1) s (by omega) R xxsub q
  exact Finset.card_pos.mpr ⟨q.1, hmem⟩

/-- If the degree-`(t + k)` fibre is nonempty, then so is the degree-`t` fibre. -/
theorem mckayWormaldLemma35_vertexFiber_card_pos_down_by_steps
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n)
    (hn : 0 < n) (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hselector : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (t k : ℕ)
    (hpos : 0 <
      (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (t + k)).card) :
    0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v t).card := by
  revert hpos
  induction k with
  | zero =>
      intro hpos
      exact hpos
  | succ k ih =>
      intro hpos
      obtain ⟨p', hp'⟩ := Finset.card_pos.mp hpos
      have hdegree : 1 ≤ t + (k + 1) := by omega
      have hpred : 0 <
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v
            (t + (k + 1) - 1)).card :=
        mckayWormaldLemma35_vertexFiber_card_pos_pred_of_mem (n := n) (d := d)
          i v (t + (k + 1)) hn hd hpar hi hselector hiell hit hdegree p' hp'
      have hpred' : 0 <
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (t + k)).card := by
        rw [show t + (k + 1) - 1 = t + k by omega] at hpred
        exact hpred
      exact ih hpred'

/-- If the degree-`s` fibre is nonempty, then so is the degree-`t` fibre for every `t ≤ s`. -/
theorem mckayWormaldLemma35_vertexFiber_card_pos_down_of_mem
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n)
    (hn : 0 < n) (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hselector : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (s : ℕ) (p : mckayWormaldConfigurationClass i)
    (hp : p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s)
    (t : ℕ) (hts : t ≤ s) :
    0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v t).card := by
  have hsourcePos : 0 <
      (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (t + (s - t))).card := by
    apply Finset.card_pos.mpr
    refine ⟨p, ?_⟩
    rw [Nat.add_sub_of_le hts]
    exact hp
  exact mckayWormaldLemma35_vertexFiber_card_pos_down_by_steps
    i v hn hd hpar hi hselector hiell hit t (s - t) hsourcePos

/-- If the degree-`0` fibre is nonempty, then so is the degree-`r` fibre for every `r ≤ delta`
with `2r ≤ d`. -/
theorem mckayWormaldLemma35_vertexFiber_card_pos_up_of_zero
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n)
    (hn : 0 < n) (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hselector : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (hzero : 0 <
      (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)
    (r : ℕ) (hrd : r ≤ i.2.1.1) (hrcap : 2 * r ≤ d) :
    0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card := by
  let Pos : ℕ → Prop := fun t =>
    0 < Nat.card (mckayWormaldLemma35VertexFiberType i v t)
  have hzeroPos : Pos 0 := by
    change 0 < Nat.card (mckayWormaldLemma35VertexFiberType i v 0)
    rw [mckayWormaldLemma35_vertexFiber_nat_card]
    exact hzero
  have hup : ∀ r : ℕ, r ≤ i.2.1.1 → 2 * r ≤ d → Pos r := by
    intro r
    induction r with
    | zero =>
        intro _ _
        exact hzeroPos
    | succ r ih =>
        intro hrd hrcap
        have hprev := ih (by omega) (by omega)
        have hprevFin : 0 <
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card := by
          change 0 < Nat.card (mckayWormaldLemma35VertexFiberType i v r) at hprev
          rw [← mckayWormaldLemma35_vertexFiber_nat_card]
          exact hprev
        obtain ⟨p', hp'⟩ := Finset.card_pos.mp hprevFin
        have hcapNext : 2 * (r + 1) ≤ d := by
          simpa [Nat.succ_eq_add_one] using hrcap
        have hnext : 0 <
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r + 1)).card :=
          mckayWormaldLemma35_vertexFiber_card_pos_succ_of_mem (n := n) (d := d)
            i v r hn hd hpar hi hselector hiell hit (by omega) hcapNext p' hp'
        change 0 < Nat.card (mckayWormaldLemma35VertexFiberType i v (r + 1))
        rw [mckayWormaldLemma35_vertexFiber_nat_card]
        exact hnext
  have hresult := hup r hrd hrcap
  change 0 < Nat.card (mckayWormaldLemma35VertexFiberType i v r) at hresult
  rw [mckayWormaldLemma35_vertexFiber_nat_card] at hresult
  exact hresult

/-- If the class `i` (with no loops and no triple links) is nonempty, then the degree-`r` fibre is
nonempty for every `r ≤ delta` with `2r ≤ d`. -/
theorem mckayWormaldLemma35_vertexFiber_card_pos_of_class_card_pos
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n)
    (hn : 0 < n) (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hselector : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (r : ℕ) (hrd : r ≤ i.2.1.1) (hrcap : 2 * r ≤ d) :
    0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card := by
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hclass
  let s := mckayWormaldDoubleLinkCellDegree p.1.1 v
  have hp : p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hzero := mckayWormaldLemma35_vertexFiber_card_pos_down_of_mem
    i v hn hd hpar hi hselector hiell hit s p hp 0 (by omega)
  exact mckayWormaldLemma35_vertexFiber_card_pos_up_of_zero
    i v hn hd hpar hi hselector hiell hit hzero r hrd hrcap

/-- For `4 ≤ d = o(√n)` with `n d` even, eventually every class with no loops, no triple links and
`b ≤ N₂` double links has nonempty degree-`r` fibres at every vertex, for `r ≤ b` and `2r ≤ d`.
The class nonemptiness comes from
`mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph`. -/
theorem mckayWormaldSelectors_eventually_vertexFiber_card_pos_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ v : Fin n, ∀ r ≤ b,
            2 * r ≤ d n →
            0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0) v r).card := by
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hN hdegree
  have hbudget :=
    mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hrect, hbudget, hd, hN, eventually_gt_atTop (0 : ℕ)] with
    n hrect hbudget hdn hpar hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  refine ⟨hL, hD, hT, ?_⟩
  intro b hb v r hrb hrcap
  let i := mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    dsimp [i]
    exact hclasses 0 (by omega) b hb 0 (by omega)
  have hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) := by
    dsimp [i, mckayWormaldFixedRectangleClassIndex]
    omega
  have hiell : (i.1.1 : ℕ) = 0 := by
    simp [i, mckayWormaldFixedRectangleClassIndex]
  have hit : (i.2.2.1 : ℕ) = 0 := by
    simp [i, mckayWormaldFixedRectangleClassIndex]
  exact mckayWormaldLemma35_vertexFiber_card_pos_of_class_card_pos
    i v hn hdn hpar hi hbudget hiell hit hclass r (by
      dsimp [i, mckayWormaldFixedRectangleClassIndex]
      omega) hrcap

/-- The estimate `n_r / n_0 = Q (1 + ζ)` with `|ζ| ≤ (1 + ε')^r - (1 - ε')^r` for the classes
`(0, b, 0)`, `b ≤ N₂`, eventually in `n`, without a fibre-positivity hypothesis: the positivity
premise of `mckayWormaldSelectors_eventually_vertexDegreeFiber_Q_relativeError` is supplied by
`mckayWormaldSelectors_eventually_vertexFiber_card_pos_of_simpleRegularGraph`. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_vertexDegreeFiber_Q_relativeError_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ v : Fin n, ∀ r ≤ b,
            2 * r ≤ d n →
            let i := mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0
            let n_r : ℝ :=
              (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
            let n_0 : ℝ :=
              (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card
            let M2 : ℝ := (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)
            let Q : ℝ :=
              (2 : ℝ) ^ r * ((i.2.1.1.descFactorial r : ℕ) : ℝ) *
                  (((d n).descFactorial (2 * r) : ℕ) : ℝ) /
                ((r.factorial : ℝ) * M2 ^ r)
            let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
            let A : ℝ := 1280 * S / (n : ℝ)
            let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
            let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
            let ε' : ℝ := ε / (1 - ε)
            let εprod : ℝ := (1 + ε') ^ r - (1 - ε') ^ r
            ∃ ζ : ℝ,
              n_r / n_0 = Q * (1 + ζ) ∧ |ζ| ≤ εprod := by
  have hQ :=
    mckayWormaldSelectors_eventually_vertexDegreeFiber_Q_relativeError
      d hd hpar hdegree
  have hfiber :=
    mckayWormaldSelectors_eventually_vertexFiber_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hQ, hfiber] with n hQ hfiber
  rcases hfiber with ⟨hL, hD, hT, hfiber⟩
  refine ⟨hL, hD, hT, ?_⟩
  intro b hb v r hrb hcap
  let i := mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0
  have hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) := by
    dsimp [i, mckayWormaldFixedRectangleClassIndex]
    omega
  have hiell : (i.1.1 : ℕ) = 0 := by
    simp [i, mckayWormaldFixedRectangleClassIndex]
  have hit : (i.2.2.1 : ℕ) = 0 := by
    simp [i, mckayWormaldFixedRectangleClassIndex]
  have hpos : ∀ j : ℕ, j ≤ r →
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v j).card := by
    intro j hj
    exact hfiber b hb v j (by omega) (by omega)
  have hresult := hQ i hi v r (by
    dsimp [i, mckayWormaldFixedRectangleClassIndex]
    omega) hiell hit hpos
  dsimp
  exact hresult

/-- The estimate of
`mckayWormaldSelectors_eventually_fixedRectangle_vertexDegreeFiber_Q_relativeError_of_simpleRegularGraph`
stated for an arbitrary class index `i` with no loops, no triple links and at most `N₂` double
links. The fixed-rectangle index is used only to obtain nonemptiness of the class. -/
theorem mckayWormaldSelectors_eventually_vertexDegreeFiber_Q_relativeError_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        ∀ (v : Fin n) (r : ℕ),
          r ≤ i.2.1.1 →
          (i.1.1 : ℕ) = 0 →
          (i.2.2.1 : ℕ) = 0 →
          2 * r ≤ d n →
          let n_r : ℝ :=
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
          let n_0 : ℝ :=
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card
          let M2 : ℝ := (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)
          let Q : ℝ :=
            (2 : ℝ) ^ r * ((i.2.1.1.descFactorial r : ℕ) : ℝ) *
                (((d n).descFactorial (2 * r) : ℕ) : ℝ) /
              ((r.factorial : ℝ) * M2 ^ r)
          let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
          let A : ℝ := 1280 * S / (n : ℝ)
          let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
          let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
          let ε' : ℝ := ε / (1 - ε)
          let εprod : ℝ := (1 + ε') ^ r - (1 - ε') ^ r
          ∃ ζ : ℝ,
            n_r / n_0 = Q * (1 + ζ) ∧ |ζ| ≤ εprod := by
  have hQ :=
    mckayWormaldSelectors_eventually_vertexDegreeFiber_Q_relativeError
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudget :=
    mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hQ, hrect, hbudget, hd, hpar, eventually_gt_atTop (0 : ℕ)] with
    n hQ hrect hbudget hdn hpar' hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi v r hrd hiell hit hcap
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have hpos : ∀ j : ℕ, j ≤ r →
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v j).card := by
    intro j hj
    exact mckayWormaldLemma35_vertexFiber_card_pos_of_class_card_pos
      i v hn hdn hpar' hi hbudget hiell hit hclass j (by omega) (by omega)
  have hresult := hQ i hi v r hrd hiell hit hpos
  dsimp
  exact hresult

end
end
end Games.FeigeKilian
