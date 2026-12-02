import Games.FeigeKilian.McKayWormald.P1Shared.MainBound
import Games.FeigeKilian.McKayWormald.P1.ForwardUpperBound
import Games.FeigeKilian.McKayWormald.P1.CrossAggregateScale

/-!
# McKay–Wormald: the forward upper bound, normalized by class size

For a configuration class `i` with no loops, no triple links and `δ` double links, the
inclusion–exclusion bound on the number of forward `d`-switchings is an inequality of natural
numbers. This file divides it by the size of the class, giving a real upper bound on the average
number of forward switchings, the quantity estimated in Lemma 4.4 of McKay–Wormald. The
four-branch term and the two pairwise correction terms are kept explicit, and the file ends with
the bound at the cutoffs `δ ≤ N₂` for degrees `4 ≤ d(n) = o(√n)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators

/-- The inclusion–exclusion bound divided by the class size. Write `C` for the size of the class
`i` (no loops, no triple links, `δ` double links), `s = n d - 4 δ`, `A` for the four-branch class
aggregate and `S` for the shared pairwise intersection aggregate. The average number of forward
`d`-switchings over the class is at most `4 δ s² - (A / C - (S / C + 16 δ d⁴))`. -/
theorem mckayWormaldDSwitchingForwardValidLabelClassAggregate_div_class_le_signedCorrection
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : (i.1 : ℕ) = 0) (htriple : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hforward : 0 < ∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x}) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
      4 * (i.2.1.1 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) -
        (((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) -
          ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) +
            16 * (i.2.1.1 : ℝ) * (d : ℝ) ^ 4)) := by
  let F : ℕ := ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingForwardPredicate p.1.1 x}
  let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
  let delta : ℝ := (i.2.1.1 : ℕ)
  let s : ℝ := ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)
  let A : ℕ := mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i
  let S : ℕ := mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i
  let T : ℕ :=
    Fintype.card (mckayWormaldConfigurationClass i) *
      (16 * i.2.1.1 * ((d * d) * (d * d)))
  let P : ℕ := Fintype.card (mckayWormaldConfigurationClass i) *
    (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2)
  let Q : ℕ := A - (S + T)
  have hF : 0 < F := by
    dsimp [F]
    exact hforward
  have hupperNat : F ≤ P - Q := by
    dsimp [F, P, Q, A, S, T]
    exact mckayWormaldDSwitchingForwardValidLabelClassAggregate_le_candidate_sub_p1SignedCorrection
      i hloop htriple
  have hQP : Q ≤ P := by omega
  have hFreal : (F : ℝ) ≤ (P : ℝ) - (Q : ℝ) := by
    have hcast : ((P - Q : ℕ) : ℝ) = (P : ℝ) - (Q : ℝ) := by
      rw [Nat.cast_sub hQP]
    calc
      (F : ℝ) ≤ ((P - Q : ℕ) : ℝ) := by exact_mod_cast hupperNat
      _ = (P : ℝ) - (Q : ℝ) := hcast
  have hQbound : (A : ℝ) - ((S : ℝ) + (T : ℝ)) ≤ (Q : ℝ) := by
    by_cases hST : S + T ≤ A
    · have hcast : (Q : ℝ) = (A : ℝ) - ((S : ℝ) + (T : ℝ)) := by
        dsimp [Q]
        rw [Nat.cast_sub hST]
        push_cast
        rfl
      exact hcast.symm.le
    · have hzero : Q = 0 := by
        dsimp [Q]
        exact Nat.sub_eq_zero_of_le (le_of_not_ge hST)
      rw [hzero]
      have hSTreal : (A : ℝ) ≤ (S : ℝ) + (T : ℝ) := by
        exact_mod_cast le_of_not_ge hST
      linarith
  have hFreal' :
      (F : ℝ) ≤ (P : ℝ) - ((A : ℝ) - ((S : ℝ) + (T : ℝ))) := by
    linarith
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hcard
  have hFdiv :
      (F : ℝ) / C ≤
        ((P : ℝ) - ((A : ℝ) - ((S : ℝ) + (T : ℝ))) : ℝ) / C := by
    exact (div_le_div_iff_of_pos_right hC).2 hFreal'
  have hPdiv : (P : ℝ) / C = 4 * delta * s ^ 2 := by
    dsimp [P, C, delta, s]
    push_cast
    field_simp [ne_of_gt hC]
  have hTdiv :
      (T : ℝ) / C = 16 * delta * (d : ℝ) ^ 4 := by
    dsimp [T, C, delta]
    push_cast
    field_simp [ne_of_gt hC]
  calc
    (F : ℝ) / C ≤
        ((P : ℝ) - ((A : ℝ) - ((S : ℝ) + (T : ℝ))) : ℝ) / C := hFdiv
    _ = (P : ℝ) / C -
          ((A : ℝ) / C - ((S : ℝ) / C + (T : ℝ) / C)) := by
      ring
    _ = (4 * delta * s ^ 2) -
          ((A : ℝ) / C - ((S : ℝ) / C + (T : ℝ) / C)) := by rw [hPdiv]
    _ = (4 * delta * s ^ 2) -
          ((A : ℝ) / C - ((S : ℝ) / C + 16 * delta * (d : ℝ) ^ 4)) := by rw [hTdiv]
    _ = 4 * (i.2.1.1 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) -
        (((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) -
          ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) +
            16 * (i.2.1.1 : ℝ) * (d : ℝ) ^ 4)) := by
      rfl

/-- If `L` is a lower bound for the normalized four-branch aggregate and `V` an upper bound for
`S / C`, the average number of forward `d`-switchings over the class is at most
`4 δ s² - 16 δ s² L + V + 16 δ d⁴`, with `s = n d - 4 δ`. -/
theorem mckayWormaldDSwitchingForwardValidLabelClassAggregate_div_class_le_of_fourBranch_lower_and_shared_upper
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : (i.1 : ℕ) = 0) (htriple : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hforward : 0 < ∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x})
    (hdelta : 0 < (i.2.1.1 : ℕ))
    (hres : 4 * (i.2.1.1 : ℕ) < n * d)
    {L V : ℝ}
    (hfour : L ≤ mckayWormaldDSwitchingForwardP1_normalizedClassAggregate i)
    (hshared :
      ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤ V) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
      4 * (i.2.1.1 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) -
        16 * (i.2.1.1 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) * L +
          V + 16 * (i.2.1.1 : ℝ) * (d : ℝ) ^ 4 := by
  have hC : 0 < (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  have hdeltaR : 0 < (i.2.1.1 : ℝ) := by
    exact_mod_cast hdelta
  have hsub : 0 < (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) := by
    have hsubNat : 0 < n * d - 4 * i.2.1.1 := by omega
    exact_mod_cast hsubNat
  have hsquare : 0 < (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) :=
    sq_pos_of_pos hsub
  have hden :
      0 < 4 * (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (4 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2)) :=
    mul_pos
      (mul_pos (by norm_num) hC)
      (mul_pos (mul_pos (by norm_num) hdeltaR) hsquare)
  have hfour' :
      L ≤
        ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) /
          (4 * (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (4 * (i.2.1.1 : ℝ) *
              (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2))) := by
    unfold mckayWormaldDSwitchingForwardP1_normalizedClassAggregate at hfour
    rw [Nat.cast_pow] at hfour
    exact hfour
  have hfourScaled :
      L * (4 * (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (4 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2))) ≤
        ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) :=
    (le_div_iff₀ hden).mp hfour'
  have hfourDiv :
      16 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) * L ≤
        ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    apply (le_div_iff₀ hC).2
    calc
      (16 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) * L) *
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) =
          L * (4 * (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (4 * (i.2.1.1 : ℝ) *
              (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2))) := by ring
      _ ≤ ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) :=
        hfourScaled
  have hexact :=
    mckayWormaldDSwitchingForwardValidLabelClassAggregate_div_class_le_signedCorrection
      i hloop htriple hcard hforward
  calc
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
      4 * (i.2.1.1 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) -
        (((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) -
          ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) +
            16 * (i.2.1.1 : ℝ) * (d : ℝ) ^ 4)) := hexact
    _ ≤
      4 * (i.2.1.1 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) -
        16 * (i.2.1.1 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) * L +
          V + 16 * (i.2.1.1 : ℝ) * (d : ℝ) ^ 4 := by
      linarith [hfourDiv, hshared]

/-- If the four-branch class aggregate equals the sum over residual graphs `D` of the fiber size
times the cross-degree weight, multiplied by `1 + R`, then it equals
`8 s · mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i · (1 + R)` with `s = n d - 4 δ`.
This is a finite factorization of the sum and does not change the error `R`. -/
theorem mckayWormaldP1_uniformErrorAggregate_eq_crossWeighted
    {n d : ℕ} (i : mckayWormaldClassIndex n d) {R : ℝ}
    (haggregate :
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        (∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            ((8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              (∑ e ∈ Finset.univ.filter
                (fun e : Fin n × Fin n =>
                  e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
                (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
                  ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
                    ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
                    ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))))) *
          (1 + R)) :
    ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
      (8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
        mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i * (1 + R) := by
  let s : ℝ := (((n * d - 4 * i.2.1.1 : ℕ) : ℝ))
  let K : SimpleGraph (Fin n) → ℝ := fun D =>
    ∑ e ∈ Finset.univ.filter
      (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
      (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
        ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
          ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
          ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))
  have haggregate' :
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        (∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            (8 * s * K D)) * (1 + R) := by
    change
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        (∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            ((8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              (∑ e ∈ Finset.univ.filter
                (fun e : Fin n × Fin n =>
                  e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
                (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
                  ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
                    ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
                    ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))))) *
          (1 + R)
    exact haggregate
  have hsum :
      (∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            (8 * s * K D)) =
        8 * s * mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i := by
    change
      (∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            (8 * s * K D)) =
        8 * s *
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * K D)
    calc
      (∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            (8 * s * K D)) =
          ∑ D : SimpleGraph (Fin n),
            (8 * s) *
              ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * K D) := by
        apply Finset.sum_congr rfl
        intro D hD
        ring
      _ = 8 * s *
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * K D) := by
        rw [Finset.mul_sum]
  calc
    ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        (∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            (8 * s * K D)) * (1 + R) := haggregate'
    _ = (8 * s *
        mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i) * (1 + R) := by
      rw [hsum]

/-- If `4 ≤ d`, `0 < δ ≤ N` and `10240 (N + d + 2) ≤ n`, the error term `3072 δ / n² + 104 d / n²`
is at most the main ratio
`2 δ (d - 2) (d s - 4 δ (d - 2)) / (2 δ s²)`, `s = n d - 4 δ`. The constants are stronger than the
asymptotic argument needs. -/
lemma mckayWormaldP1_sourceScale_base_error_le_of_full_budget
    {n d delta N : ℕ}
    (hn : 0 < n) (hd : 4 ≤ d) (hdelta : 0 < delta)
    (hdel : delta ≤ N)
    (hscale : 10240 * (N + d + 2) ≤ n) :
    3072 * (delta : ℝ) / (n : ℝ) ^ 2 + 104 * (d : ℝ) / (n : ℝ) ^ 2 ≤
      (2 * (delta : ℝ) * ((d : ℝ) - 2) *
          ((d : ℝ) * ((n * d - 4 * delta : ℕ) : ℝ) -
            4 * (delta : ℝ) * ((d : ℝ) - 2))) /
        (2 * (delta : ℝ) * ((n * d - 4 * delta : ℕ) : ℝ) ^ 2) := by
  have hdeltaN : 4 * delta ≤ n := by
    omega
  have hndstrict : n < n * d := by
    have h := Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) hn
    simpa using h
  have hstrict : 4 * delta < n * d := hdeltaN.trans_lt hndstrict
  have hsNat : 0 < n * d - 4 * delta := Nat.sub_pos_of_lt hstrict
  have hsleNat : n * d - 4 * delta ≤ n * d := Nat.sub_le _ _
  have h8sNat : 8 * delta ≤ n * d - 4 * delta := by
    have h12n : 12 * delta ≤ n := by
      omega
    have hndge : n ≤ n * d := by
      have h := Nat.mul_le_mul_left n (show 1 ≤ d by omega)
      simpa using h
    have h12nd : 12 * delta ≤ n * d := h12n.trans hndge
    omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdR : 0 ≤ (d : ℝ) := by positivity
  have hdm2R : 0 ≤ (d : ℝ) - 2 := by
    have htwo : (2 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show 2 ≤ d by omega)
    linarith
  have hdm2leR : (d : ℝ) - 2 ≤ (d : ℝ) := by linarith
  have hdeltaR : 0 < (delta : ℝ) := by exact_mod_cast hdelta
  have hsR : 0 < ((n * d - 4 * delta : ℕ) : ℝ) := by
    exact_mod_cast hsNat
  have hsleR : ((n * d - 4 * delta : ℕ) : ℝ) ≤
      (n : ℝ) * (d : ℝ) := by
    exact_mod_cast hsleNat
  have h8sR : 8 * (delta : ℝ) ≤ ((n * d - 4 * delta : ℕ) : ℝ) := by
    exact_mod_cast h8sNat
  have hprod :
      8 * (delta : ℝ) * ((d : ℝ) - 2) ≤
        ((n * d - 4 * delta : ℕ) : ℝ) * (d : ℝ) := by
    calc
      8 * (delta : ℝ) * ((d : ℝ) - 2) ≤
          ((n * d - 4 * delta : ℕ) : ℝ) * ((d : ℝ) - 2) :=
        mul_le_mul_of_nonneg_right h8sR hdm2R
      _ ≤ ((n * d - 4 * delta : ℕ) : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hdm2leR (by exact_mod_cast hsNat.le)
  have hinside :
      ((d : ℝ) * ((n * d - 4 * delta : ℕ) : ℝ)) / 2 ≤
        (d : ℝ) * ((n * d - 4 * delta : ℕ) : ℝ) -
          4 * (delta : ℝ) * ((d : ℝ) - 2) := by
    nlinarith [hprod]
  have hsquare : 0 < ((n * d - 4 * delta : ℕ) : ℝ) ^ 2 :=
    sq_pos_of_pos hsR
  have hxidentity :
      (2 * (delta : ℝ) * ((d : ℝ) - 2) *
          ((d : ℝ) * ((n * d - 4 * delta : ℕ) : ℝ) -
            4 * (delta : ℝ) * ((d : ℝ) - 2))) /
        (2 * (delta : ℝ) * ((n * d - 4 * delta : ℕ) : ℝ) ^ 2) =
      ((d : ℝ) - 2) *
        ((d : ℝ) * ((n * d - 4 * delta : ℕ) : ℝ) -
          4 * (delta : ℝ) * ((d : ℝ) - 2)) /
        ((n * d - 4 * delta : ℕ) : ℝ) ^ 2 := by
    field_simp [ne_of_gt hdeltaR, ne_of_gt hsR]
  have hXlower :
      (d : ℝ) * ((d : ℝ) - 2) /
          (2 * ((n * d - 4 * delta : ℕ) : ℝ)) ≤
        (2 * (delta : ℝ) * ((d : ℝ) - 2) *
            ((d : ℝ) * ((n * d - 4 * delta : ℕ) : ℝ) -
              4 * (delta : ℝ) * ((d : ℝ) - 2))) /
          (2 * (delta : ℝ) * ((n * d - 4 * delta : ℕ) : ℝ) ^ 2) := by
    rw [hxidentity]
    apply (div_le_div_iff₀ (by positivity) hsquare).2
    field_simp [ne_of_gt hsR]
    nlinarith [hinside]
  have hXtarget :
      (d : ℝ) / (4 * (n : ℝ)) ≤
        (d : ℝ) * ((d : ℝ) - 2) /
          (2 * ((n * d - 4 * delta : ℕ) : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hdR4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hcoef : 2 * (d : ℝ) ≤ 4 * ((d : ℝ) - 2) := by
      nlinarith
    have hineq :
        2 * ((n * d - 4 * delta : ℕ) : ℝ) ≤
          4 * (n : ℝ) * ((d : ℝ) - 2) := by
      have hscaled :=
        mul_le_mul_of_nonneg_left hcoef (show 0 ≤ (n : ℝ) by positivity)
      nlinarith [hsleR, hscaled]
    have hmul := mul_le_mul_of_nonneg_left hineq hdR
    calc
      (d : ℝ) * (2 * ((n * d - 4 * delta : ℕ) : ℝ)) ≤
          (d : ℝ) * (4 * (n : ℝ) * ((d : ℝ) - 2)) := hmul
      _ = (d : ℝ) * ((d : ℝ) - 2) * (4 * (n : ℝ)) := by ring
  have hE_nat : 12288 * delta + 416 * d ≤ n * d := by
    have h4n : 4 * n ≤ n * d := by
      have h := Nat.mul_le_mul_left n hd
      simpa [Nat.mul_comm] using h
    have hlin : 12288 * delta + 416 * d ≤ 4 * n := by
      nlinarith
    exact hlin.trans h4n
  have hE :
      3072 * (delta : ℝ) / (n : ℝ) ^ 2 +
          104 * (d : ℝ) / (n : ℝ) ^ 2 ≤
        (d : ℝ) / (4 * (n : ℝ)) := by
    have hE_cast : (12288 * (delta : ℝ) + 416 * (d : ℝ)) ≤
        (n : ℝ) * (d : ℝ) := by
      exact_mod_cast hE_nat
    field_simp [ne_of_gt hnR]
    nlinarith [hE_cast]
  exact hE.trans (hXtarget.trans hXlower)

/-- If `4 ≤ d`, `n d` is even and `10240 (N + d + 2) ≤ n`, then `160 d² / (n d / 2) ≤ 1`. -/
lemma mckayWormaldP1_selector_error_le_one_of_full_budget
    {n d N : ℕ}
    (hn : 0 < n) (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hscale : 10240 * (N + d + 2) ≤ n) :
    160 * (((d ^ 2 : ℕ) : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 := by
  have hsum : (∑ _v : Fin n, d) = n * d := by
    simp
  rw [hsum]
  obtain ⟨q, hq⟩ := hpar
  have hqdiv : n * d / 2 = q := by
    omega
  have hscale' : 320 * d ≤ n := by
    omega
  have hmul : 320 * d * d ≤ n * d := by
    exact Nat.mul_le_mul_right d hscale'
  have hmul' : 320 * d ^ 2 ≤ n * d := by
    simpa [pow_two, Nat.mul_assoc] using hmul
  have hhalf : 160 * d ^ 2 ≤ n * d / 2 := by
    rw [hqdiv]
    omega
  have hdenNat : 0 < n * d / 2 := by
    rw [hqdiv]
    have hqpos : 0 < q := by
      have hnd : 0 < n * d := Nat.mul_pos hn (by omega)
      omega
    omega
  have hden : 0 < (((n * d / 2 : ℕ) : ℝ)) := by
    exact_mod_cast hdenNat
  apply (div_le_iff₀ hden).2
  norm_num
  exact_mod_cast hhalf

/-- The forward upper bound at the cutoffs. Let `4 ≤ d(n) = o(√n)` with `n d(n)` even. For all
large `n` and every class `i` with no loops, no triple links and `0 < δ ≤ N₂` double links
(`N₂ = mckayWormaldN2 n d`), write `s = n d - 4 δ`, and `ρ` and
`E = 3072 δ / n² + 104 d / n²` for the main ratio and the error term of
`mckayWormaldP1_sourceScale_base_error_le_of_full_budget`. The average number of forward
`d`-switchings over the class is at most
`4 δ s² - 16 δ s² (ρ - E) (1 - 160 d² / (n d / 2)) + 64 δ d⁴ (1 + 960 (N₂ + d + 2) / n) + 16 δ d⁴`.
-/
theorem mckayWormaldSelectors_eventually_forwardValidLabelClassAggregate_div_class_le_of_scale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ i : mckayWormaldClassIndex n (d n),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card {x : mckayWormaldDSwitchingLabel n (d n) //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
          4 * ((i.2.1.1 : ℕ) : ℝ) *
              (((n * d n - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) -
            16 * ((i.2.1.1 : ℕ) : ℝ) *
              (((n * d n - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) *
              (((2 * ((i.2.1.1 : ℕ) : ℝ) * ((d n : ℝ) - 2) *
                  ((d n : ℝ) * ((n * d n - 4 * i.2.1.1 : ℕ) : ℝ) -
                    4 * ((i.2.1.1 : ℕ) : ℝ) * ((d n : ℝ) - 2))) /
                (2 * ((i.2.1.1 : ℕ) : ℝ) *
                  ((n * d n - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) -
              (3072 * ((i.2.1.1 : ℕ) : ℝ) / (n : ℝ) ^ 2 +
                104 * (d n : ℝ) / (n : ℝ) ^ 2)) *
              (1 - 160 * (((d n ^ 2 : ℕ) : ℝ)) /
                (((∑ _v : Fin n, d n) / 2 : ℕ) : ℝ))) +
            64 * ((i.2.1.1 : ℕ) : ℝ) * (d n : ℝ) ^ 4 *
              (1 + ((960 * (mckayWormaldN2 n (d n) + d n + 2) : ℕ) : ℝ) /
                (n : ℝ)) +
            16 * ((i.2.1.1 : ℕ) : ℝ) * (d n : ℝ) ^ 4 := by
  have haggregateEvent :=
    mckayWormaldSelectors_eventually_P1_classAggregate_exists_uniformError
      d hd hpar hdegree
  have hfactorEvent :=
    mckayWormaldSelectors_eventually_normalizedDoubleLinkFactorialMoment_le_regularScale
      d hd hpar hdegree
  have hsharedEvent :=
    mckayWormaldSelectors_eventually_P1_sharedPairwiseIntersectionClassAggregate_le_of_scale
      d hd hpar hdegree
  have hrectEvent :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudgetEvent := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hforwardEvent :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [haggregateEvent, hfactorEvent, hsharedEvent, hrectEvent, hbudgetEvent,
      hforwardEvent, hd, hpar, Filter.eventually_gt_atTop (0 : ℕ)] with
    n haggregate hfactor hshared hrect hbudget hforwardEvent hdn hparn hn
  rcases hrect with ⟨hLrect, hDrect, hTrect, hclasses⟩
  intro i hi hpos hiell hit
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hLrect hDrect hTrect 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hLrect hDrect hTrect 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have hA := hforwardEvent i hi hpos hiell hit
  have hforwardLower :=
    mckayWormaldDSwitching_cleanForwardValidLabelAggregate_ge_averaged i hiell hit
  have hforwardLower' :
      mckayWormaldDSwitching_cleanAveragedForwardEndpoint i ≤
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card {x : mckayWormaldDSwitchingLabel n (d n) //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
    simpa only [mckayWormaldDSwitching_cleanAveragedForwardEndpoint] using
      hforwardLower
  have hforward : 0 <
      ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card {x : mckayWormaldDSwitchingLabel n (d n) //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x} :=
    lt_of_lt_of_le hA hforwardLower'
  have hdeltaN : 4 * (i.2.1.1 : ℕ) ≤ n := by
    omega
  have hndstrict : n < n * d n := by
    have h := Nat.mul_lt_mul_of_pos_left (show 1 < d n by omega) hn
    simpa using h
  have hres : 4 * (i.2.1.1 : ℕ) < n * d n :=
    hdeltaN.trans_lt hndstrict
  have hC : 0 < (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  let B : ℝ :=
    160 * (((d n ^ 2 : ℕ) : ℝ)) /
      (((∑ _v : Fin n, d n) / 2 : ℕ) : ℝ)
  have hB : 0 ≤ B := by
    dsimp [B]
    apply div_nonneg
    · positivity
    · exact Nat.cast_nonneg _
  have hBone : B ≤ 1 := by
    dsimp [B]
    exact mckayWormaldP1_selector_error_le_one_of_full_budget hn (by omega) hparn hbudget
  have hfactor' := hfactor i hi hiell hit
  have hbase :=
    mckayWormaldP1_sourceScale_base_error_le_of_full_budget
      hn (by omega) hpos hi hbudget
  obtain ⟨R, haggregate, hRbound⟩ := haggregate i hi hiell hit
  have haggregate' :=
    mckayWormaldP1_uniformErrorAggregate_eq_crossWeighted i haggregate
  have hfour :=
    mckayWormaldP1_normalizedFourBranch_lower_of_sourceScale
      i hiell hit hpos hcard hn (by omega)
      (by omega : 4 * (i.2.1.1 : ℕ) ≤ n)
      hfactor' haggregate' hRbound hBone hbase
  let V : ℝ :=
    64 * ((i.2.1.1 : ℕ) : ℝ) * (d n : ℝ) ^ 4 *
      (1 + ((960 * (mckayWormaldN2 n (d n) + d n + 2) : ℕ) : ℝ) /
        (n : ℝ))
  have hshared' :
      ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤ V := by
    apply (div_le_iff₀ hC).2
    calc
      ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) ≤
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (64 * ((i.2.1.1 : ℕ) : ℝ) * (d n : ℝ) ^ 4) *
            (1 + ((960 * (mckayWormaldN2 n (d n) + d n + 2) : ℕ) : ℝ) /
              (n : ℝ)) :=
        hshared i hi hiell hit
      _ = V * (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
        dsimp [V]
        ring
  let L : ℝ :=
    ((2 * ((i.2.1.1 : ℕ) : ℝ) * ((d n : ℝ) - 2) *
        ((d n : ℝ) * ((n * d n - 4 * i.2.1.1 : ℕ) : ℝ) -
          4 * ((i.2.1.1 : ℕ) : ℝ) * ((d n : ℝ) - 2))) /
      (2 * ((i.2.1.1 : ℕ) : ℝ) *
        ((n * d n - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) -
      (3072 * ((i.2.1.1 : ℕ) : ℝ) / (n : ℝ) ^ 2 +
        104 * (d n : ℝ) / (n : ℝ) ^ 2)) *
      (1 - B)
  have hfour' : L ≤ mckayWormaldDSwitchingForwardP1_normalizedClassAggregate i := by
    dsimp [L]
    exact hfour
  have hfinal :=
    mckayWormaldDSwitchingForwardValidLabelClassAggregate_div_class_le_of_fourBranch_lower_and_shared_upper
      i hiell hit hcard hforward hpos hres hfour' hshared'
  simpa only [L, V, B] using hfinal

end
end
end Games.FeigeKilian
