import Games.FeigeKilian.McKayWormald.Lemma35.ZeroSafeAggregate
import Games.FeigeKilian.McKayWormald.Selectors.CarrierScale

/-!
# McKay--Wormald: finite capacity support for `X(R)`

The relative `X(R)` correction is only meaningful once its weighted numerator is known to be
positive.  This file proves the finite graph-counting step behind the paper's assertion that the
numerator is nonzero for sufficiently sparse residual graphs, then instantiates it at the
McKay--Wormald selector scale.  The selector asymptotic estimates are in
`Games.FeigeKilian.McKayWormald.Selectors.CarrierScale`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology
open scoped BigOperators

/-- A sparse residual graph has many non-`v` vertices with two remaining ports. -/
theorem mckayWormaldLemma35_capacitySet_card_lower_of_sparseResidual
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 4 ≤ d)
    (hn : 1 + 4 * R.1.edgeFinset.card ≤ n) :
    n - 1 - 4 * R.1.edgeFinset.card ≤
      ((Finset.univ : Finset (Fin n)).filter
        (fun u => u ≠ v ∧ 2 ≤ d - 2 * R.1.degree u)).card := by
  let V := (Finset.univ : Finset (Fin n)).erase v
  let U := V.filter (fun u => 2 ≤ d - 2 * R.1.degree u)
  let B := V.filter (fun u => d - 2 * R.1.degree u < 2)
  have hUeq :
      (Finset.univ : Finset (Fin n)).filter
          (fun u => u ≠ v ∧ 2 ≤ d - 2 * R.1.degree u) = U := by
    ext u
    simp [U, V, and_comm]
  have hsplit : U.card + B.card = V.card := by
    have hsplit' := Finset.card_filter_add_card_filter_not
      (s := V) (p := fun u => 2 ≤ d - 2 * R.1.degree u)
    have hB :
        V.filter (fun u => ¬ 2 ≤ d - 2 * R.1.degree u) = B := by
      ext u
      simp [B, not_le]
    rw [hB] at hsplit'
    exact hsplit'
  have hVcard : V.card = n - 1 := by
    simp [V]
  have hbad : ∀ u ∈ B, d - 1 ≤ 2 * R.1.degree u := by
    intro u hu
    have h := (Finset.mem_filter.mp hu).2
    omega
  have hsumLower : B.card * (d - 1) ≤ ∑ u ∈ B, 2 * R.1.degree u := by
    calc
      B.card * (d - 1) = ∑ u ∈ B, (d - 1) := by simp
      _ ≤ ∑ u ∈ B, 2 * R.1.degree u := by
        apply Finset.sum_le_sum
        intro u hu
        exact hbad u hu
  have hsumUpper :
      (∑ u ∈ B, 2 * R.1.degree u) ≤ 4 * R.1.edgeFinset.card := by
    calc
      (∑ u ∈ B, 2 * R.1.degree u) ≤ ∑ u : Fin n, 2 * R.1.degree u := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        intro u hu hnot
        positivity
      _ = 4 * R.1.edgeFinset.card := by
        rw [← Finset.mul_sum, R.1.sum_degrees_eq_twice_card_edges]
        ring
  have hBmul : B.card * (d - 1) ≤ 4 * R.1.edgeFinset.card :=
    hsumLower.trans hsumUpper
  have hBcard : B.card ≤ 4 * R.1.edgeFinset.card := by
    have hpos : 1 ≤ d - 1 := by omega
    have hmul : B.card * 1 ≤ 4 * R.1.edgeFinset.card := by
      calc
        B.card * 1 ≤ B.card * (d - 1) := by
          exact Nat.mul_le_mul_left _ hpos
        _ ≤ 4 * R.1.edgeFinset.card := hBmul
    simpa using hmul
  have hUlower : n - 1 - 4 * R.1.edgeFinset.card ≤ U.card := by
    rw [hVcard] at hsplit
    omega
  rw [hUeq]
  exact hUlower

/-- A sparse residual graph has a capacity-positive non-neighbour of the selected vertex.  This is
the finite support fact needed before transporting a positive `X(R)` fibre to the `W(R)` side. -/
theorem mckayWormaldLemma35_W_capacity_pos_of_sparseResidual
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 4 ≤ d)
    (hn : 1 + 4 * R.1.edgeFinset.card ≤ n)
    (hpair : R.1.edgeFinset.card <
      (n - 1 - 4 * R.1.edgeFinset.card).choose 2) :
    ∃ w : Fin n, w ∈ mckayWormaldLemma35W R ∧
      2 ≤ d - 2 * R.1.degree w := by
  by_contra hno
  push Not at hno
  let V := (Finset.univ : Finset (Fin n)).erase v
  let B := V.filter (fun u => d - 2 * R.1.degree u < 2)
  let N := V.filter (fun u => R.1.Adj v u)
  have hVcard : V.card = n - 1 := by
    simp [V]
  have hNcard : N.card = R.1.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [N, V]
    intro h
    exact (SimpleGraph.ne_of_adj R.1 h).symm
  have hBmul : B.card * (d - 1) ≤ 4 * R.1.edgeFinset.card := by
    have hbad : ∀ u ∈ B, d - 1 ≤ 2 * R.1.degree u := by
      intro u hu
      have h := (Finset.mem_filter.mp hu).2
      omega
    have hsumLower : B.card * (d - 1) ≤ ∑ u ∈ B, 2 * R.1.degree u := by
      calc
        B.card * (d - 1) = ∑ u ∈ B, (d - 1) := by simp
        _ ≤ ∑ u ∈ B, 2 * R.1.degree u := by
          apply Finset.sum_le_sum
          intro u hu
          exact hbad u hu
    have hsumUpper :
        (∑ u ∈ B, 2 * R.1.degree u) ≤ 4 * R.1.edgeFinset.card := by
      calc
        (∑ u ∈ B, 2 * R.1.degree u) ≤ ∑ u : Fin n, 2 * R.1.degree u := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
          intro u hu hnot
          positivity
        _ = 4 * R.1.edgeFinset.card := by
          rw [← Finset.mul_sum, R.1.sum_degrees_eq_twice_card_edges]
          ring
    exact hsumLower.trans hsumUpper
  have hcover : V ⊆ B ∪ N := by
    intro u hu
    by_cases hbad : d - 2 * R.1.degree u < 2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hu, hbad⟩))
    · by_cases hadj : R.1.Adj v u
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hu, hadj⟩))
      · have hW : u ∈ mckayWormaldLemma35W R := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, (Finset.mem_erase.mp hu).1, hadj⟩
        have hbad' := hno u hW
        omega
  have hcard : V.card ≤ B.card + N.card := by
    exact (Finset.card_le_card hcover).trans
      (Finset.card_union_le B N)
  have he : 0 < R.1.edgeFinset.card := by
    by_contra hzero
    have hz : R.1.edgeFinset.card = 0 := Nat.eq_zero_of_not_pos hzero
    have hchoose : 0 < (n - 1).choose 2 := by simpa [hz] using hpair
    have hL2 : 2 ≤ n - 1 := by
      by_contra hL
      have hlt : n - 1 < 2 := by omega
      have hzchoose : (n - 1).choose 2 = 0 :=
        Nat.choose_eq_zero_of_lt hlt
      omega
    rw [hVcard, hNcard] at hcard
    have hdeg : R.1.degree v = 0 := by
      have hdeg_le := SimpleGraph.degree_le_card_edgeFinset R.1 v
      omega
    have hBzero : B.card = 0 := by
      by_contra hB
      have hBpos : 0 < B.card := Nat.pos_of_ne_zero hB
      have hprod : 0 < B.card * (d - 1) := Nat.mul_pos hBpos (by omega)
      omega
    omega
  have hB3 : 3 * B.card ≤ 4 * R.1.edgeFinset.card := by
    calc
      3 * B.card ≤ (d - 1) * B.card := by
        gcongr
        omega
      _ = B.card * (d - 1) := by ring
      _ ≤ 4 * R.1.edgeFinset.card := hBmul
  rw [hVcard, hNcard] at hcard
  have hdeg : R.1.degree v ≤ R.1.edgeFinset.card :=
    SimpleGraph.degree_le_card_edgeFinset _ _
  have hne : 4 * R.1.edgeFinset.card ≤ n - 1 := by omega
  omega

/-- A positive fixed double-link fiber has the residual port-capacity profile used by the
McKay--Wormald switching count. -/
theorem mckayWormaldLemma35_capacity_of_doubleLinkFiber_card_pos
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D : SimpleGraph (Fin n))
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0)
    (hfiber : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D)) :
    ∀ u : Fin n, 2 * D.degree u ≤ d := by
  have hsum :
      0 < ∑ S : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) := by
    rw [← mckayWormaldDoubleLinkFiber_card_eq_sum_singleLinkFibers]
    exact hfiber
  rw [Finset.sum_pos_iff] at hsum
  rcases hsum with ⟨S, _, hSpos⟩
  have hnonempty :
      Nonempty (mckayWormaldDoubleLinkSingleLinkFiber i D S) :=
    Fintype.card_pos_iff.mp hSpos
  obtain ⟨p⟩ := hnonempty
  intro u
  have hprofile :=
    mckayWormaldDoubleLinkSingleLinkFiber_degree_profile i D S hiell hit p u
  omega

/-- The sparse capacity set supplies a positive weighted `X(R)` numerator. -/
theorem mckayWormaldLemma35_X_weight_sum_pos_of_sparseResidual
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 4 ≤ d)
    (hn : 1 + 4 * R.1.edgeFinset.card ≤ n)
    (hpair : R.1.edgeFinset.card <
      (n - 1 - 4 * R.1.edgeFinset.card).choose 2) :
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    0 < ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2 := by
  dsimp only
  let U := (Finset.univ : Finset (Fin n)).filter
    (fun u => u ≠ v ∧ 2 ≤ d - 2 * R.1.degree u)
  have hUcard : n - 1 - 4 * R.1.edgeFinset.card ≤ U.card := by
    exact mckayWormaldLemma35_capacitySet_card_lower_of_sparseResidual R hd hn
  have hchoose :
      (n - 1 - 4 * R.1.edgeFinset.card).choose 2 ≤ U.card.choose 2 :=
    Nat.choose_le_choose 2 hUcard
  have hcard : R.1.edgeFinset.card < U.card.choose 2 :=
    hpair.trans_le hchoose
  have hU : ∀ u ∈ U, u ≠ v ∧ 2 ≤ d - 2 * R.1.degree u := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2
  exact mckayWormaldLemma35_X_weight_sum_pos_of_capacitySet_card R U hU hcard

/-- The selector bound gives the finite edge-count premises used above. -/
lemma mckayWormaldLemma35_sparse_capacity_premises_of_selector_bound
    {n d K : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hK : (i.2.1.1 : ℕ) ≤ K)
    (hscale : 8 * (K + 1) ≤ n) :
    1 + 4 * R.1.edgeFinset.card ≤ n ∧
      R.1.edgeFinset.card <
        (n - 1 - 4 * R.1.edgeFinset.card).choose 2 := by
  have hE : R.1.edgeFinset.card + 1 ≤ K := R.2.1.trans_le hK
  have hbase : 4 * K + 7 ≤ n - 1 - 4 * R.1.edgeFinset.card := by
    omega
  have hchooseBase : K < (4 * K + 7).choose 2 := by
    have hle : K + 1 ≤ (4 * K + 7).choose 2 := by
      rw [Nat.choose_two_right]
      apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2
      have hpred : 4 * K + 7 - 1 = 4 * K + 6 := by omega
      rw [hpred]
      nlinarith
    omega
  have hchoose : (4 * K + 7).choose 2 ≤
      (n - 1 - 4 * R.1.edgeFinset.card).choose 2 :=
    Nat.choose_le_choose 2 hbase
  have hEK : R.1.edgeFinset.card ≤ K := by omega
  exact ⟨by omega, (lt_of_le_of_lt hEK hchooseBase).trans_le hchoose⟩

/-- In the square-root degree regime the selector-bounded `X(R)` numerator is positive. -/
theorem mckayWormaldLemma35_X_weight_sum_pos_eventually_of_selector
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        ∀ (v : Fin n) (r : ℕ)
          (R : mckayWormaldLemma35ResidualGraph i v r),
          let p : Fin n → ℝ := fun u =>
            ((d n - 2 * R.1.degree u : ℕ) : ℝ) *
              (((d n - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
          0 < ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2 := by
  filter_upwards [mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree, hd]
    with n hscale hdn
  intro i hi v r R
  have hsparse := mckayWormaldLemma35_sparse_capacity_premises_of_selector_bound
    R hi (by
      omega)
  exact mckayWormaldLemma35_X_weight_sum_pos_of_sparseResidual R hdn
    hsparse.1 hsparse.2

end
end
end Games.FeigeKilian
