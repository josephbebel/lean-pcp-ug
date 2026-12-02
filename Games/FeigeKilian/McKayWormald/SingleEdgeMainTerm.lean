import Games.FeigeKilian.McKayWormald.FixedD.ProfileEdgeAddition
import Games.FeigeKilian.McKayWormald.SparseSupport

/-!
# McKay--Wormald: the one-edge main term

This file evaluates the exact main term of Lemma 3.3 of McKay and Wormald for a prescribed
non-loop edge `x x'`: it is `(k x - deg_H x) (k x' - deg_H x') / (2 (M - |E(H)|) · c)`, where `c` is
the added-multiplicity factor.  The general identity keeps `c`; it equals one when the edge is
absent from `H` (`mckayWormaldAddedMultiplicityFactor_singleEdge_eq_one`), which gives the
fixed-`D` form `mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The degree of `v` in the doubled multigraph of `D` (each edge of `D` taken twice) is
`2 * D.degree v`. -/
theorem mckayWormaldDoubleProfileMultigraph_degree_eq
    {n : ℕ} (D : SimpleGraph (Fin n)) (v : Fin n) :
    mckayWormaldMultigraphDegree
        (mckayWormaldDoubleProfileMultigraph D) v =
      2 * D.degree v := by
  unfold mckayWormaldMultigraphDegree mckayWormaldDoubleProfileMultigraph
  simp
  rw [← Finset.sum_filter]
  have hfilter :
      (Finset.univ.erase v).filter (D.Adj v) =
        (Finset.univ : Finset (Fin n)).filter (D.Adj v) := by
    rw [Finset.filter_erase, Finset.erase_eq_self]
    simp
  rw [hfilter]
  simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
  ring

/-- The doubled multigraph of `D` has `2 * |E(D)|` edges. -/
theorem mckayWormaldDoubleProfileMultigraph_edgeCount_eq
    {n : ℕ} (D : SimpleGraph (Fin n)) :
    mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) =
      2 * D.edgeFinset.card := by
  change
    (∑ v : Fin n, (if D.Adj v v then 2 else 0)) +
        ∑ u : Fin n, ∑ v ∈ Finset.Ioi u,
          (if D.Adj u v then 2 else 0) =
      2 * D.edgeFinset.card
  have hloop :
      (∑ v : Fin n, (if D.Adj v v then 2 else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    simp
  rw [hloop]
  let f : Fin n → Fin n → ℕ := fun u v =>
    if D.Adj u v then 1 else 0
  have hrow (v : Fin n) :
      (∑ u ∈ (Finset.univ.erase v), f v u) = D.degree v := by
    have herase := Finset.sum_erase_add
      (Finset.univ : Finset (Fin n)) (f v) (Finset.mem_univ v)
    have hloop' : f v v = 0 := by
      simp [f]
    have hdeg := D.degree_eq_sum_if_adj (R := ℕ) v
    dsimp [f] at herase hloop' hdeg ⊢
    rw [hloop'] at herase
    calc
      (∑ u ∈ (Finset.univ.erase v), if D.Adj v u then 1 else 0) =
          (∑ u ∈ (Finset.univ.erase v), if D.Adj v u then 1 else 0) + 0 := by
            simp
      _ = ∑ u : Fin n, if D.Adj v u then 1 else 0 := herase
      _ = D.degree v := hdeg.symm
  have hoffdiag :
      (∑ v : Fin n, ∑ u ∈ (Finset.univ.erase v), f v u) =
        2 * D.edgeFinset.card := by
    calc
      (∑ v : Fin n, ∑ u ∈ (Finset.univ.erase v), f v u) =
          ∑ v : Fin n, D.degree v := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hrow v
      _ = 2 * D.edgeFinset.card :=
        D.sum_degrees_eq_twice_card_edges
  have hsym : ∀ u v, f u v = f v u := by
    intro u v
    simp [f, D.adj_comm]
  have hnonloop :=
    nonloopCellPair_offdiag_sum_eq_two_mul f hsym
  rw [nonloopCellPair_sum_eq_nested] at hnonloop
  have hdouble :
      2 * (∑ u : Fin n, ∑ v ∈ Finset.Ioi u, f u v) =
        2 * D.edgeFinset.card := by
    calc
      2 * (∑ u : Fin n, ∑ v ∈ Finset.Ioi u, f u v) =
          ∑ v : Fin n, ∑ u ∈ (Finset.univ.erase v), f v u :=
        hnonloop.symm
      _ = 2 * D.edgeFinset.card := hoffdiag
  have hupper :
      (∑ u : Fin n, ∑ v ∈ Finset.Ioi u,
        (if D.Adj u v then 2 else 0)) = 2 * D.edgeFinset.card := by
    calc
      (∑ u : Fin n, ∑ v ∈ Finset.Ioi u,
          (if D.Adj u v then 2 else 0)) =
          ∑ u : Fin n, (2 * ∑ v ∈ Finset.Ioi u,
            (if D.Adj u v then 1 else 0)) := by
              apply Finset.sum_congr rfl
              intro u hu
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro v hv
              by_cases h : D.Adj u v <;> simp [h]
      _ = 2 * ∑ u : Fin n, ∑ v ∈ Finset.Ioi u,
            (if D.Adj u v then 1 else 0) := by
              rw [Finset.mul_sum]
      _ = 2 * D.edgeFinset.card := by
        simpa [f] using hdouble
  simpa only [zero_add] using hupper

/-- The added-multiplicity factor of the single edge `x x'` over `H` is one when `x x'` is not an
edge of `H`. -/
theorem mckayWormaldAddedMultiplicityFactor_singleEdge_eq_one
    {n : ℕ} (H : MckayWormaldMultigraph (Fin n))
    (x x' : Fin n) (hne : x ≠ x')
    (hzero : H.multiplicity x x' = 0) :
    mckayWormaldAddedMultiplicityFactor H
        (mckayWormaldSingleEdgeMultigraph x x') = 1 := by
  let J := mckayWormaldSingleEdgeMultigraph x x'
  have hdiag (v : Fin n) : J.multiplicity v v = 0 := by
    by_cases hvx : v = x
    · subst v
      simp [J, mckayWormaldSingleEdgeMultigraph, hne]
    · by_cases hvx' : v = x'
      · subst v
        simp [J, mckayWormaldSingleEdgeMultigraph, hvx]
      · simp [J, mckayWormaldSingleEdgeMultigraph, hvx, hvx']
  have hpair (u v : Fin n) (huv : u < v) :
      (Nat.descFactorial
          ((mckayWormaldMultigraphAdd H J).multiplicity u v)
          (J.multiplicity u v) : ℝ) = 1 := by
    by_cases hedge :
        (u = x ∧ v = x') ∨ (u = x' ∧ v = x)
    · rcases hedge with hedge | hedge
      · rcases hedge with ⟨rfl, rfl⟩
        simp [J, mckayWormaldSingleEdgeMultigraph,
          mckayWormaldMultigraphAdd, hzero]
      · rcases hedge with ⟨rfl, rfl⟩
        have hzero' : H.multiplicity u v = 0 := by
          rw [H.multiplicity_comm]
          exact hzero
        simp [J, mckayWormaldSingleEdgeMultigraph,
          mckayWormaldMultigraphAdd, hzero']
    · simp [J, mckayWormaldMultigraphAdd,
        mckayWormaldSingleEdgeMultigraph, hedge]
  unfold mckayWormaldAddedMultiplicityFactor
  have hloopprod :
      (∏ v : Fin n,
        (Nat.descFactorial
          ((mckayWormaldMultigraphAdd H J).multiplicity v v)
          (J.multiplicity v v) : ℝ)) = 1 := by
    apply Finset.prod_eq_one
    intro v hv
    rw [hdiag v]
    simp
  have hpairprod :
      (∏ u : Fin n, ∏ v ∈ Finset.Ioi u,
        (Nat.descFactorial
          ((mckayWormaldMultigraphAdd H J).multiplicity u v)
          (J.multiplicity u v) : ℝ)) = 1 := by
    apply Finset.prod_eq_one
    intro u hu
    apply Finset.prod_eq_one
    intro v hv
    exact hpair u v (Finset.mem_Ioi.mp hv)
  rw [hloopprod, hpairprod]
  norm_num

/-- The main term of Lemma 3.3 for the single non-loop edge `x x'` over the multigraph `H`. -/
theorem mckayWormaldGraphClassRatioMainTerm_singleEdge
    {n : ℕ} (H : MckayWormaldMultigraph (Fin n))
    (k : Fin n → ℕ) (x x' : Fin n) (hne : x ≠ x') :
    mckayWormaldGraphClassRatioMainTerm H
        (mckayWormaldSingleEdgeMultigraph x x') k =
      (((k x - mckayWormaldMultigraphDegree H x : ℕ) : ℝ) *
        ((k x' - mckayWormaldMultigraphDegree H x' : ℕ) : ℝ)) /
        ((2 : ℝ) *
          (((∑ v : Fin n, k v) / 2 -
            mckayWormaldMultigraphEdgeCount H : ℕ) : ℝ) *
          mckayWormaldAddedMultiplicityFactor H
            (mckayWormaldSingleEdgeMultigraph x x')) := by
  let J := mckayWormaldSingleEdgeMultigraph x x'
  have hloop : mckayWormaldMultigraphLoopCount J = 0 := by
    exact mckayWormaldSingleEdgeMultigraph_loopCount_eq_zero x x' hne
  have hedge : mckayWormaldMultigraphEdgeCount J = 1 := by
    exact mckayWormaldSingleEdgeMultigraph_edgeCount_eq_one x x' hne
  have hdegree (v : Fin n) :
      mckayWormaldMultigraphDegree J v =
        (if v = x then 1 else if v = x' then 1 else 0) := by
    exact mckayWormaldSingleEdgeMultigraph_degree_eq x x' hne v
  have hpoint (v : Fin n) :
      (Nat.descFactorial
          (k v - mckayWormaldMultigraphDegree H v)
          (mckayWormaldMultigraphDegree J v) : ℝ) =
        (if v = x then
            ((k v - mckayWormaldMultigraphDegree H v : ℕ) : ℝ)
          else if v = x' then
            ((k v - mckayWormaldMultigraphDegree H v : ℕ) : ℝ)
          else 1) := by
    rw [hdegree]
    by_cases hvx : v = x
    · subst v
      simp
    · by_cases hvx' : v = x'
      · subst v
        simp [hvx]
      · simp [hvx, hvx']
  have hsplit (v : Fin n) :
      (if v = x then
          ((k v - mckayWormaldMultigraphDegree H v : ℕ) : ℝ)
        else if v = x' then
          ((k v - mckayWormaldMultigraphDegree H v : ℕ) : ℝ)
        else 1) =
        (if v = x then
            ((k v - mckayWormaldMultigraphDegree H v : ℕ) : ℝ)
          else 1) *
          (if v = x' then
            ((k v - mckayWormaldMultigraphDegree H v : ℕ) : ℝ)
          else 1) := by
    by_cases hvx : v = x
    · subst v
      simp [hne]
    · by_cases hvx' : v = x'
      · subst v
        simp [hvx]
      · simp [hvx, hvx']
  have hprod :
      (∏ v : Fin n,
        (Nat.descFactorial
          (k v - mckayWormaldMultigraphDegree H v)
          (mckayWormaldMultigraphDegree J v) : ℝ)) =
        ((k x - mckayWormaldMultigraphDegree H x : ℕ) : ℝ) *
          ((k x' - mckayWormaldMultigraphDegree H x' : ℕ) : ℝ) := by
    simp_rw [hpoint, hsplit]
    rw [Finset.prod_mul_distrib]
    simp
  unfold mckayWormaldGraphClassRatioMainTerm
  change
    (∏ v : Fin n,
      (Nat.descFactorial
        (k v - mckayWormaldMultigraphDegree H v)
        (mckayWormaldMultigraphDegree J v) : ℝ)) /
      ((2 : ℝ) ^ (mckayWormaldMultigraphLoopCount J +
          mckayWormaldMultigraphEdgeCount J) *
        (Nat.descFactorial
          ((∑ v : Fin n, k v) / 2 -
            mckayWormaldMultigraphEdgeCount H)
          (mckayWormaldMultigraphEdgeCount J) : ℝ) *
        mckayWormaldAddedMultiplicityFactor H J) =
      (((k x - mckayWormaldMultigraphDegree H x : ℕ) : ℝ) *
        ((k x' - mckayWormaldMultigraphDegree H x' : ℕ) : ℝ)) /
        ((2 : ℝ) *
          (((∑ v : Fin n, k v) / 2 -
            mckayWormaldMultigraphEdgeCount H : ℕ) : ℝ) *
          mckayWormaldAddedMultiplicityFactor H J)
  rw [hprod, hloop, hedge]
  simp

/-- The one-edge main term over the doubled multigraph of `D`, for an edge `x x'` not in `D` and
regular degree `d`: `(d - 2 deg_D x) (d - 2 deg_D x') / (2 (n d / 2 - 2 |E(D)|))`.  It keeps the
residual degrees and the remaining port denominator explicit. -/
theorem mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSingleEdgeMultigraph x x')
        (fun _ : Fin n => d) =
      (((d - 2 * D.degree x : ℕ) : ℝ) *
        ((d - 2 * D.degree x' : ℕ) : ℝ)) /
        ((2 : ℝ) *
          (((∑ _ : Fin n, d) / 2 -
            2 * D.edgeFinset.card : ℕ) : ℝ)) := by
  rw [mckayWormaldGraphClassRatioMainTerm_singleEdge
    (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d) x x' hne]
  have hzero :
      (mckayWormaldDoubleProfileMultigraph D).multiplicity x x' = 0 := by
    simp [mckayWormaldDoubleProfileMultigraph, hDx]
  rw [mckayWormaldDoubleProfileMultigraph_degree_eq D x,
    mckayWormaldDoubleProfileMultigraph_degree_eq D x',
    mckayWormaldDoubleProfileMultigraph_edgeCount_eq D,
    mckayWormaldAddedMultiplicityFactor_singleEdge_eq_one
      (mckayWormaldDoubleProfileMultigraph D) x x' hne hzero]
  simp

end
end
end Games.FeigeKilian
