import Games.FeigeKilian.McKayWormald.SingleEdgeMainTerm

/-!
# McKay--Wormald: doubled-edge main terms in Lemma 3.5

This file evaluates the exact falling-factorial coefficient attached to a doubled optional edge.
The resulting endpoint-product identity is the finite coefficient computation used for the
residual `X(R)` aggregate; the aggregate asymptotic estimate is not proved here.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- An absent doubled edge contributes the factorial factor `2` in Lemma 3.3. -/
theorem mckayWormaldAddedMultiplicityFactor_doubleProfile_doubleEdge_eq_two
    {n : ℕ} (R : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hR : ¬ R.Adj x x') :
    mckayWormaldAddedMultiplicityFactor
        (mckayWormaldDoubleProfileMultigraph R)
        (mckayWormaldDoubleEdgeMultigraph x x') = 2 := by
  let J := mckayWormaldDoubleEdgeMultigraph x x'
  have hdiag (v : Fin n) : J.multiplicity v v = 0 := by
    by_cases hvx : v = x
    · subst v
      simp [J, mckayWormaldDoubleEdgeMultigraph, hne]
    · by_cases hvx' : v = x'
      · subst v
        simp [J, mckayWormaldDoubleEdgeMultigraph, Ne.symm hne]
      · simp [J, mckayWormaldDoubleEdgeMultigraph, hvx, hvx']
  have hpair (u v : Fin n) (huv : u < v) :
      (Nat.descFactorial
          ((mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph R) J).multiplicity u v)
      (J.multiplicity u v) : ℝ) =
        if (u = x ∧ v = x') ∨ (u = x' ∧ v = x) then 2 else 1 := by
    by_cases hedge : (u = x ∧ v = x') ∨ (u = x' ∧ v = x)
    · have hRuv : ¬ R.Adj u v := by
        intro h
        rcases hedge with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · apply hR
          simpa [hu, hv] using h
        · apply hR
          simpa [hu, hv] using (R.adj_comm u v).mp h
      simp [J, mckayWormaldDoubleEdgeMultigraph,
        mckayWormaldMultigraphAdd, mckayWormaldDoubleProfileMultigraph,
        hedge, hRuv]
    · simp [J, mckayWormaldDoubleEdgeMultigraph,
        mckayWormaldMultigraphAdd, mckayWormaldDoubleProfileMultigraph,
        hedge]
  unfold mckayWormaldAddedMultiplicityFactor
  have hloopprod :
      (∏ v : Fin n,
        (Nat.descFactorial
          ((mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph R) J).multiplicity v v)
          (J.multiplicity v v) : ℝ)) = 1 := by
    apply Finset.prod_eq_one
    intro v hv
    rw [hdiag v]
    simp
  have hpairprod :
      (∏ u : Fin n, ∏ v ∈ Finset.Ioi u,
        (Nat.descFactorial
          ((mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph R) J).multiplicity u v)
          (J.multiplicity u v) : ℝ)) = 2 := by
    by_cases hxx' : x < x'
    · let special : Fin n := x
      have hinner_special :
          (∏ v ∈ Finset.Ioi special,
            (Nat.descFactorial
              ((mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph R) J).multiplicity special v)
              (J.multiplicity special v) : ℝ)) = 2 := by
        have hsingle := Finset.prod_eq_single x'
          (s := Finset.Ioi special)
          (f := fun v =>
            (Nat.descFactorial
              ((mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph R) J).multiplicity special v)
              (J.multiplicity special v) : ℝ))
          (by
            intro v hv hvx'
            rw [hpair special v (Finset.mem_Ioi.mp hv)]
            have hne' : x ≠ x' := ne_of_lt hxx'
            simp [special, hne', hvx'])
          (by
            intro hx'
            exact (hx' (Finset.mem_Ioi.mpr (by simpa [special] using hxx'))).elim)
        calc
          (∏ v ∈ Finset.Ioi special,
              (Nat.descFactorial
                ((mckayWormaldMultigraphAdd
                  (mckayWormaldDoubleProfileMultigraph R) J).multiplicity special v)
                (J.multiplicity special v) : ℝ)) =
              (Nat.descFactorial
                ((mckayWormaldMultigraphAdd
                  (mckayWormaldDoubleProfileMultigraph R) J).multiplicity special x')
                (J.multiplicity special x') : ℝ) := hsingle
          _ = 2 := by
            rw [hpair special x' (by simpa [special] using hxx')]
            simp [special]
      have hinner_other (u : Fin n) (hu : u ≠ special) :
          (∏ v ∈ Finset.Ioi u,
            (Nat.descFactorial
              ((mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph R) J).multiplicity u v)
              (J.multiplicity u v) : ℝ)) = 1 := by
        apply Finset.prod_eq_one
        intro v hv
        rw [hpair u v (Finset.mem_Ioi.mp hv)]
        by_cases hux' : u = x'
        · subst u
          have hvx : v ≠ x := by
            intro hvx
            subst v
            exact (not_lt_of_ge (le_of_lt hxx')) (Finset.mem_Ioi.mp hv)
          simp [special, hu, hvx]
        · simp [special, hu, hux']
      change (∏ u : Fin n,
        ∏ v ∈ Finset.Ioi u,
          (Nat.descFactorial
            ((mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph R) J).multiplicity u v)
            (J.multiplicity u v) : ℝ)) = 2
      have hsingle := Finset.prod_eq_single special
        (s := (Finset.univ : Finset (Fin n)))
        (f := fun u =>
          ∏ v ∈ Finset.Ioi u,
            (Nat.descFactorial
              ((mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph R) J).multiplicity u v)
              (J.multiplicity u v) : ℝ))
        (by
          intro u hu hune
          exact hinner_other u hune)
        (by simp)
      calc
        (∏ u ∈ (Finset.univ : Finset (Fin n)),
            ∏ v ∈ Finset.Ioi u,
              (Nat.descFactorial
                ((mckayWormaldMultigraphAdd
                  (mckayWormaldDoubleProfileMultigraph R) J).multiplicity u v)
                (J.multiplicity u v) : ℝ)) =
            ∏ v ∈ Finset.Ioi special,
              (Nat.descFactorial
                ((mckayWormaldMultigraphAdd
                  (mckayWormaldDoubleProfileMultigraph R) J).multiplicity special v)
                (J.multiplicity special v) : ℝ) := hsingle
        _ = 2 := hinner_special
    · have hx'x : x' < x := lt_of_le_of_ne (le_of_not_gt hxx') (Ne.symm hne)
      let special : Fin n := x'
      have hinner_special :
          (∏ v ∈ Finset.Ioi special,
            (Nat.descFactorial
              ((mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph R) J).multiplicity special v)
              (J.multiplicity special v) : ℝ)) = 2 := by
        have hsingle := Finset.prod_eq_single x
          (s := Finset.Ioi special)
          (f := fun v =>
            (Nat.descFactorial
              ((mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph R) J).multiplicity special v)
              (J.multiplicity special v) : ℝ))
          (by
            intro v hv hvx
            rw [hpair special v (Finset.mem_Ioi.mp hv)]
            have hne' : x' ≠ x := ne_of_lt hx'x
            simp [special, hne', hvx])
          (by
            intro hx
            exact (hx (Finset.mem_Ioi.mpr (by simpa [special] using hx'x))).elim)
        calc
          (∏ v ∈ Finset.Ioi special,
              (Nat.descFactorial
                ((mckayWormaldMultigraphAdd
                  (mckayWormaldDoubleProfileMultigraph R) J).multiplicity special v)
                (J.multiplicity special v) : ℝ)) =
              (Nat.descFactorial
                ((mckayWormaldMultigraphAdd
                  (mckayWormaldDoubleProfileMultigraph R) J).multiplicity special x)
                (J.multiplicity special x) : ℝ) := hsingle
          _ = 2 := by
            rw [hpair special x (by simpa [special] using hx'x)]
            simp [special]
      have hinner_other (u : Fin n) (hu : u ≠ special) :
          (∏ v ∈ Finset.Ioi u,
            (Nat.descFactorial
              ((mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph R) J).multiplicity u v)
              (J.multiplicity u v) : ℝ)) = 1 := by
        apply Finset.prod_eq_one
        intro v hv
        rw [hpair u v (Finset.mem_Ioi.mp hv)]
        by_cases hux : u = x
        · subst u
          have hvx' : v ≠ x' := by
            intro hvx'
            subst v
            exact (not_lt_of_ge (le_of_lt hx'x)) (Finset.mem_Ioi.mp hv)
          simp [special, hu, hvx']
        · simp [special, hu, hux]
      change (∏ u : Fin n,
        ∏ v ∈ Finset.Ioi u,
          (Nat.descFactorial
            ((mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph R) J).multiplicity u v)
            (J.multiplicity u v) : ℝ)) = 2
      have hsingle := Finset.prod_eq_single special
        (s := (Finset.univ : Finset (Fin n)))
        (f := fun u =>
          ∏ v ∈ Finset.Ioi u,
            (Nat.descFactorial
              ((mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph R) J).multiplicity u v)
              (J.multiplicity u v) : ℝ))
        (by
          intro u hu hune
          exact hinner_other u hune)
        (by simp)
      calc
        (∏ u ∈ (Finset.univ : Finset (Fin n)),
            ∏ v ∈ Finset.Ioi u,
              (Nat.descFactorial
                ((mckayWormaldMultigraphAdd
                  (mckayWormaldDoubleProfileMultigraph R) J).multiplicity u v)
                (J.multiplicity u v) : ℝ)) =
            ∏ v ∈ Finset.Ioi special,
              (Nat.descFactorial
                ((mckayWormaldMultigraphAdd
                  (mckayWormaldDoubleProfileMultigraph R) J).multiplicity special v)
                (J.multiplicity special v) : ℝ) := hsingle
        _ = 2 := hinner_special
  have hprod := congrArg₂ (fun a b : ℝ => a * b) hloopprod hpairprod
  norm_num at hprod
  simpa [J] using hprod

/-- The exact doubled-edge specialization of the Lemma 3.3 main term. -/
theorem mckayWormaldGraphClassRatioMainTerm_doubleProfile_doubleEdge
    {n d : ℕ} (R : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hR : ¬ R.Adj x x') :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph R)
        (mckayWormaldDoubleEdgeMultigraph x x')
        (fun _ : Fin n => d) =
      (((d - 2 * R.degree x : ℕ) : ℝ) *
        ((d - 2 * R.degree x' : ℕ) : ℝ) *
        (((d - 2 * R.degree x : ℕ) - 1 : ℕ) : ℝ) *
        (((d - 2 * R.degree x' : ℕ) - 1 : ℕ) : ℝ)) /
        ((8 : ℝ) *
          (((∑ _ : Fin n, d) / 2 - 2 * R.edgeFinset.card : ℕ) : ℝ) *
          ((((∑ _ : Fin n, d) / 2 - 2 * R.edgeFinset.card : ℕ) - 1 : ℕ) : ℝ)) := by
  let J := mckayWormaldDoubleEdgeMultigraph x x'
  have htwo (q : ℕ) :
      (Nat.descFactorial q 2 : ℝ) =
        (q : ℝ) * ((q - 1 : ℕ) : ℝ) := by
    rw [show 2 = 1 + 1 by omega, Nat.descFactorial_succ,
      Nat.descFactorial_succ]
    simp [Nat.descFactorial_zero]
    ring
  have hloop : mckayWormaldMultigraphLoopCount J = 0 := by
    exact mckayWormaldDoubleEdgeMultigraph_loopCount_eq_zero x x' hne
  have hedge : mckayWormaldMultigraphEdgeCount J = 2 := by
    exact mckayWormaldDoubleEdgeMultigraph_edgeCount_eq_two x x' hne
  have hdegree (v : Fin n) :
      mckayWormaldMultigraphDegree J v =
        (if v = x then 2 else if v = x' then 2 else 0) := by
    exact mckayWormaldDoubleEdgeMultigraph_degree_eq x x' hne v
  have hpoint (v : Fin n) :
      (Nat.descFactorial
          ((fun _ : Fin n => d) v -
            mckayWormaldMultigraphDegree
              (mckayWormaldDoubleProfileMultigraph R) v)
          (mckayWormaldMultigraphDegree J v) : ℝ) =
        (if v = x then
            ((d - 2 * R.degree x : ℕ) : ℝ) *
              (((d - 2 * R.degree x : ℕ) - 1 : ℕ) : ℝ)
          else if v = x' then
            ((d - 2 * R.degree x' : ℕ) : ℝ) *
              (((d - 2 * R.degree x' : ℕ) - 1 : ℕ) : ℝ)
          else 1) := by
    rw [hdegree v]
    by_cases hvx : v = x
    · subst v
      rw [mckayWormaldDoubleProfileMultigraph_degree_eq R x]
      simp
      ring
    · by_cases hvx' : v = x'
      · subst v
        rw [mckayWormaldDoubleProfileMultigraph_degree_eq R x']
        simp [hvx]; ring
      · rw [mckayWormaldDoubleProfileMultigraph_degree_eq R v]
        simp [hvx, hvx']
  have hsplit (v : Fin n) :
      (if v = x then
          ((d - 2 * R.degree x : ℕ) : ℝ) *
            (((d - 2 * R.degree x : ℕ) - 1 : ℕ) : ℝ)
        else if v = x' then
          ((d - 2 * R.degree x' : ℕ) : ℝ) *
            (((d - 2 * R.degree x' : ℕ) - 1 : ℕ) : ℝ)
        else 1) =
        (if v = x then
            ((d - 2 * R.degree x : ℕ) : ℝ) *
              (((d - 2 * R.degree x : ℕ) - 1 : ℕ) : ℝ)
          else 1) *
          (if v = x' then
            ((d - 2 * R.degree x' : ℕ) : ℝ) *
              (((d - 2 * R.degree x' : ℕ) - 1 : ℕ) : ℝ)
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
          ((fun _ : Fin n => d) v -
            mckayWormaldMultigraphDegree
              (mckayWormaldDoubleProfileMultigraph R) v)
          (mckayWormaldMultigraphDegree J v) : ℝ)) =
        (((d - 2 * R.degree x : ℕ) : ℝ) *
          (((d - 2 * R.degree x : ℕ) - 1 : ℕ) : ℝ)) *
          (((d - 2 * R.degree x' : ℕ) : ℝ) *
            (((d - 2 * R.degree x' : ℕ) - 1 : ℕ) : ℝ)) := by
    simp_rw [hpoint, hsplit]
    rw [Finset.prod_mul_distrib]
    simp
  unfold mckayWormaldGraphClassRatioMainTerm
  rw [hprod, hloop, hedge,
    mckayWormaldDoubleProfileMultigraph_edgeCount_eq R,
    mckayWormaldAddedMultiplicityFactor_doubleProfile_doubleEdge_eq_two
      R x x' hne hR]
  rw [htwo]
  ring

/-- The doubled-edge main-term ratio keeps the common denominator explicit. -/
theorem mckayWormaldLemma35_doubleProfile_mainTerm_endpoint_product
    {n d : ℕ} (R : SimpleGraph (Fin n)) (v w x x' : Fin n)
    (hvwlt : v < w) (hxx : x ≠ x')
    (hRvw : ¬ R.Adj v w) (hRxx : ¬ R.Adj x x') :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph R)
        (mckayWormaldDoubleEdgeMultigraph v w)
        (fun _ : Fin n => d) *
        ((((d - 2 * R.degree x : ℕ) : ℝ) *
          (((d - 2 * R.degree x : ℕ) - 1 : ℕ) : ℝ)) *
          (((d - 2 * R.degree x' : ℕ) : ℝ) *
            (((d - 2 * R.degree x' : ℕ) - 1 : ℕ) : ℝ))) =
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph R)
        (mckayWormaldDoubleEdgeMultigraph x x')
        (fun _ : Fin n => d) *
        ((((d - 2 * R.degree v : ℕ) : ℝ) *
          (((d - 2 * R.degree v : ℕ) - 1 : ℕ) : ℝ)) *
          (((d - 2 * R.degree w : ℕ) : ℝ) *
            (((d - 2 * R.degree w : ℕ) - 1 : ℕ) : ℝ))) := by
  rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_doubleEdge
    R v w (ne_of_lt hvwlt) hRvw,
    mckayWormaldGraphClassRatioMainTerm_doubleProfile_doubleEdge
      R x x' hxx hRxx]
  ring

end
end
end Games.FeigeKilian
