import Games.FeigeKilian.McKayWormald.FixedD.Fiber

/-!
# McKay–Wormald: normalized fixed-`D` factorial moment

The averaged `d`-switching bound of McKay–Wormald involves the factorial moment
`∑ᵥ deg_D(v) (deg_D(v) - 1)` of the double-link degree sequence. The module
`Games.FeigeKilian.McKayWormald.FixedD.Fiber` proves the unnormalized partition of a class by the
double-link graph `D(P)`. This file divides by the class size, expressing the class average as
an average over the fixed-`D` fibers, and partitions the single-cell factorial moment by the
double-link degree `r` of the cell (the fibers `n_r` of Lemma 3.5). It also shows that the
forward and reverse `d`-switchings restricted to a selected cell and degree are equinumerous.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The class average of the double-link factorial moment is the average over the fixed-`D(P)`
fibers, weighted by their relative sizes. -/
theorem mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_eq_fiber_weighted
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i)) :
    (((∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) =
      ∑ D : SimpleGraph (Fin n),
        ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) *
          ((∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ) := by
  have hmoment :=
    mckayWormaldConfigurationClass_doubleLinkDegreeFactorial_sum_eq_fiber_sum i
  have hmomentR :
      (((∑ p : mckayWormaldConfigurationClass i,
        ∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ)) =
        ((∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber i D) *
            (∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℕ) : ℝ) :=
    congrArg (fun x : ℕ => (x : ℝ)) hmoment
  have hden :
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  rw [hmomentR]
  rw [Nat.cast_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro D hD
  rw [Nat.cast_mul]
  ring

/-- The class sum of the residual-degree profile `∑ᵥ deg_D(v) (d - 2 deg_D(v))` (the `P₁`
aggregate), partitioned by the double-link graph `D(P)`. -/
theorem mckayWormaldConfigurationClass_weightedResidualDegree_sum_eq_fiber_profile_correction
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (d - 2 * mckayWormaldDoubleLinkCellDegree p.1.1 v)) =
      ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber i D) *
          ∑ v : Fin n, D.degree v * (d - 2 * D.degree v) := by
  let f : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun p => mckayWormaldDoubleLinkGraph p.1.1
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i,
        ∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (d - 2 * mckayWormaldDoubleLinkCellDegree p.1.1 v)) =
        ∑ z : (Σ D : SimpleGraph (Fin n),
          {p : mckayWormaldConfigurationClass i // f p = D}),
            ∑ v : Fin n, z.1.degree v * (d - 2 * z.1.degree v) := by
    apply Fintype.sum_equiv ((Equiv.sigmaFiberEquiv f).symm)
    intro p
    have hproj :
        ((Equiv.sigmaFiberEquiv f).symm p).1 = f p := by
      rfl
    rw [hproj]
    dsimp [f]
    apply Finset.sum_congr rfl
    intro v hv
    rw [mckayWormaldDoubleLinkGraph_degree_eq_cellDegree]
  rw [hsum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro D hD
  change (∑ _p : {p : mckayWormaldConfigurationClass i // f p = D},
      ∑ v : Fin n, D.degree v * (d - 2 * D.degree v)) =
    Fintype.card (mckayWormaldDoubleLinkFiber i D) *
      ∑ v : Fin n, D.degree v * (d - 2 * D.degree v)
  simp [mckayWormaldDoubleLinkFiber, f,
    Finset.sum_const_nat
      (m := ∑ v : Fin n, D.degree v * (d - 2 * D.degree v))
      (fun p hp => rfl)]

/-!
## Single-cell factorial moment

The factorial moment at a selected cell is partitioned by its double-link degree. The paper's
class is `(0, δ, 0)`, so the fibers below are indexed by a general class index rather than by
`mckayWormaldZeroClassIndex`, which denotes `(0, 0, 0)`.
-/
/-- The double-link degree of a cell is at most the number of double links of the class. -/
lemma mckayWormaldConfigurationClass_doubleLinkCellDegree_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (p : mckayWormaldConfigurationClass i)
    (v : Fin n) :
    mckayWormaldDoubleLinkCellDegree p.1.1 v ≤ i.2.1.1 := by
  calc
    mckayWormaldDoubleLinkCellDegree p.1.1 v =
        (mckayWormaldDoubleLinkGraph p.1.1).degree v :=
      (mckayWormaldDoubleLinkGraph_degree_eq_cellDegree p.1.1 v).symm
    _ ≤ (mckayWormaldDoubleLinkGraph p.1.1).edgeFinset.card :=
      SimpleGraph.degree_le_card_edgeFinset _ _
    _ = mckayWormaldDoubleLinkCount p.1.1 :=
      mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count p.1.1
    _ = i.2.1.1 := by
      exact mckayWormaldConfigurationClass_doubleLinkCount_eq i p

/-- The fiber `n_r` of Lemma 3.5: the pairings of class `i` in which cell `v` has double-link
degree `r`. -/
noncomputable def mckayWormaldConfigurationClass_vertexDoubleDegreeFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :
    Finset (mckayWormaldConfigurationClass i) :=
  (Finset.univ : Finset (mckayWormaldConfigurationClass i)).filter
    (fun p => mckayWormaldDoubleLinkCellDegree p.1.1 v = r)

theorem mckayWormaldConfigurationClass_doubleLinkDegreeFactorial_sum_eq_vertex_degree_fiber_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) :
    (∑ p : mckayWormaldConfigurationClass i,
      mckayWormaldDoubleLinkCellDegree p.1.1 v *
        (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) =
      ∑ r ∈ Finset.range (i.2.1.1 + 1),
        (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card *
          (r * (r - 1)) := by
  let f : mckayWormaldConfigurationClass i → ℕ :=
    fun p => mckayWormaldDoubleLinkCellDegree p.1.1 v
  let g : mckayWormaldConfigurationClass i → ℕ :=
    fun p => mckayWormaldDoubleLinkCellDegree p.1.1 v *
      (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)
  have hmaps :
      ∀ p ∈ (Finset.univ : Finset (mckayWormaldConfigurationClass i)),
        f p ∈ Finset.range (i.2.1.1 + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (mckayWormaldConfigurationClass_doubleLinkCellDegree_le i p v))
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps g
  rw [show (∑ p : mckayWormaldConfigurationClass i,
      mckayWormaldDoubleLinkCellDegree p.1.1 v *
        (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) =
      ∑ p ∈ (Finset.univ : Finset (mckayWormaldConfigurationClass i)), g p by rfl]
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro r hr
  change (∑ p ∈ (Finset.univ.filter (fun p => f p = r)), g p) =
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card *
      (r * (r - 1))
  have hpoint :
      ∀ p ∈ (Finset.univ.filter (fun p => f p = r)),
        g p = r * (r - 1) := by
    intro p hp
    have hdeg : mckayWormaldDoubleLinkCellDegree p.1.1 v = r :=
      (Finset.mem_filter.mp hp).2
    simp [g, hdeg]
  rw [Finset.sum_const_nat (fun p hp => hpoint p hp)]
  rfl

/-!
## The zero class

Specializations to the class `mckayWormaldZeroClassIndex = (0, 0, 0)`. This is not the paper's
class `(0, δ, 0)`; for that class use the general declarations above.
-/
/-- In the zero class the double-link degree of a cell is at most `d`. -/
lemma mckayWormaldZeroClass_doubleLinkCellDegree_le
    {n d : ℕ}
    (p : mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d))
    (v : Fin n) :
    mckayWormaldDoubleLinkCellDegree p.1.1 v ≤ d := by
  have hloop : mckayWormaldLoopPairCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_loopCount_eq
      (mckayWormaldZeroClassIndex n d) p]
    rfl
  have htriple : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_tripleLinkCount_eq
      (mckayWormaldZeroClassIndex n d) p]
    rfl
  have hclean :=
    mckayWormald_cleanSingleLinkCellDegree_add_two_mul_doubleLinkCellDegree_eq
      p.1.2 hloop htriple v
  have hdouble :
      2 * mckayWormaldDoubleLinkCellDegree p.1.1 v ≤ d := by
    omega
  have hfactor :
      mckayWormaldDoubleLinkCellDegree p.1.1 v ≤
        2 * mckayWormaldDoubleLinkCellDegree p.1.1 v := by
    omega
  omega

/-- The pairings of the zero class in which cell `v` has double-link degree `r`. -/
noncomputable def mckayWormaldZeroClass_vertexDoubleDegreeFiber
    {n d : ℕ} (v : Fin n) (r : ℕ) :
    Finset (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) :=
  (Finset.univ :
    Finset (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d))).filter
    (fun p => mckayWormaldDoubleLinkCellDegree p.1.1 v = r)

theorem mckayWormaldZeroClass_doubleLinkDegreeFactorial_sum_eq_vertex_degree_fiber_sum
    {n d : ℕ} (v : Fin n) :
    (∑ p : mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d),
      mckayWormaldDoubleLinkCellDegree p.1.1 v *
        (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) =
      ∑ r ∈ Finset.range (d + 1),
        (mckayWormaldZeroClass_vertexDoubleDegreeFiber (d := d) v r).card *
          (r * (r - 1)) := by
  let f :
      mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d) → ℕ :=
    fun p => mckayWormaldDoubleLinkCellDegree p.1.1 v
  let g :
      mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d) → ℕ :=
    fun p => mckayWormaldDoubleLinkCellDegree p.1.1 v *
      (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)
  have hmaps :
      ∀ p ∈ (Finset.univ :
        Finset (mckayWormaldConfigurationClass
          (mckayWormaldZeroClassIndex n d))),
        f p ∈ Finset.range (d + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (mckayWormaldZeroClass_doubleLinkCellDegree_le p v))
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps g
  rw [show (∑ p : mckayWormaldConfigurationClass
      (mckayWormaldZeroClassIndex n d),
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) =
      ∑ p ∈ (Finset.univ :
        Finset (mckayWormaldConfigurationClass
          (mckayWormaldZeroClassIndex n d))), g p by rfl]
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro r hr
  change (∑ p ∈ (Finset.univ.filter (fun p => f p = r)), g p) =
    (mckayWormaldZeroClass_vertexDoubleDegreeFiber (d := d) v r).card *
      (r * (r - 1))
  have hpoint :
      ∀ p ∈ (Finset.univ.filter (fun p => f p = r)),
        g p = r * (r - 1) := by
    intro p hp
    have hdeg :
        mckayWormaldDoubleLinkCellDegree p.1.1 v = r := by
      exact (Finset.mem_filter.mp hp).2
    simp [g, hdeg]
  rw [Finset.sum_const_nat (fun p hp => hpoint p hp)]
  rfl

/-- The double-link endpoints of `p` located at cell `v`; there are twice the double-link degree
of `v` of them (`mckayWormaldDoubleLinkEndpointAtCell_card`). -/
noncomputable def mckayWormaldDoubleLinkEndpointAtCell {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (v : Fin n) :
    Type :=
  {x : mckayWormaldDoubleLinkEndpoint p // x.1.1 = v}

noncomputable instance mckayWormaldDoubleLinkEndpointAtCellFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (v : Fin n) :
    Fintype (mckayWormaldDoubleLinkEndpointAtCell p v) := by
  unfold mckayWormaldDoubleLinkEndpointAtCell
  infer_instance

theorem mckayWormaldDoubleLinkEndpointAtCell_card
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) (v : Fin n) :
    Fintype.card (mckayWormaldDoubleLinkEndpointAtCell p v) =
      2 * mckayWormaldDoubleLinkCellDegree p v := by
  let W : Type := {w : Fin n // v ≠ w ∧ pairingCellMultiplicity p w v = 2}
  let U : W → Type := fun w => pairingCellFiber p v w.1
  let E : Type := mckayWormaldDoubleLinkEndpointAtCell p v
  let e : E ≃ Σ w : W, U w :=
    { toFun := fun x =>
        let hxcell : x.1.1.1 = v := x.2
        let w : W := ⟨(p.1 x.1.1).1, by
          constructor
          · intro hvw
            apply x.1.2.1
            exact hxcell.trans hvw
          · rw [mckayWormald_pairingCellMultiplicity_comm p (p.1 x.1.1).1 v]
            simpa only [hxcell] using x.1.2.2⟩
        ⟨w, ⟨x.1.1.2, by
          have hxpoint : (v, x.1.1.2) = x.1.1 := by
            apply Prod.ext
            · exact hxcell.symm
            · rfl
          rw [hxpoint]⟩⟩
      invFun := fun z =>
        let hmate : (p.1 (v, z.2.1)).1 = z.1.1 := z.2.2
        let hne : v ≠ (p.1 (v, z.2.1)).1 := by
          intro hvw
          apply z.1.2.1
          exact hvw.trans hmate
        let hmult : pairingCellMultiplicity p v (p.1 (v, z.2.1)).1 = 2 := by
          rw [hmate]
          rw [mckayWormald_pairingCellMultiplicity_comm p v z.1.1]
          exact z.1.2.2
        let x0 : mckayWormaldDoubleLinkEndpoint p :=
          ⟨(v, z.2.1), ⟨hne, hmult⟩⟩
        let x : E := ⟨x0, rfl⟩
        x
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        have hxcell := x.2
        have hxpoint : (v, x.1.1.2) = x.1.1 := by
          apply Prod.ext
          · exact hxcell.symm
          · rfl
        exact hxpoint
      right_inv := by
        rintro ⟨w, u⟩
        apply Sigma.subtype_ext
        · apply Subtype.ext
          exact u.2
        · rfl }
  have hcard :
      Fintype.card E = ∑ w : W, Fintype.card (U w) := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hcell :
      ∀ w : W, Fintype.card (U w) = 2 := by
    intro w
    change pairingCellMultiplicity p v w.1 = 2
    rw [mckayWormald_pairingCellMultiplicity_comm p v w.1]
    exact w.2.2
  rw [hcard]
  calc
    (∑ w : W, Fintype.card (U w)) = ∑ _w : W, 2 := by
      apply Finset.sum_congr rfl
      intro w hw
      exact hcell w
    _ = Fintype.card W * 2 := by simp
    _ = 2 * mckayWormaldDoubleLinkCellDegree p v := by
      simp [W, mckayWormaldDoubleLinkCellDegree, Nat.mul_comm]

/-- The double-link endpoint count at `v`, summed over the fiber `n_r`, is `2r` times its size. -/
theorem mckayWormaldConfigurationClass_vertexDoubleDegreeFiber_endpoint_card_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :
    (∑ p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r,
      Fintype.card (mckayWormaldDoubleLinkEndpointAtCell p.1.1 v)) =
      2 * r * (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card := by
  have hpoint :
      ∀ p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r,
        Fintype.card (mckayWormaldDoubleLinkEndpointAtCell p.1.1 v) = 2 * r := by
    intro p hp
    rw [mckayWormaldDoubleLinkEndpointAtCell_card]
    exact congrArg (fun x => 2 * x) (Finset.mem_filter.mp hp).2
  rw [Finset.sum_const_nat (fun p hp => hpoint p hp)]
  rw [Nat.mul_comm]

theorem mckayWormaldZeroClass_vertexDoubleDegreeFiber_endpoint_card_sum
    {n d : ℕ} (v : Fin n) (r : ℕ) :
    (∑ p ∈ mckayWormaldZeroClass_vertexDoubleDegreeFiber (d := d) v r,
      Fintype.card (mckayWormaldDoubleLinkEndpointAtCell p.1.1 v)) =
      2 * r * (mckayWormaldZeroClass_vertexDoubleDegreeFiber (d := d) v r).card := by
  have hpoint :
      ∀ p ∈ mckayWormaldZeroClass_vertexDoubleDegreeFiber (d := d) v r,
        Fintype.card (mckayWormaldDoubleLinkEndpointAtCell p.1.1 v) = 2 * r := by
    intro p hp
    rw [mckayWormaldDoubleLinkEndpointAtCell_card]
    exact congrArg (fun x => 2 * x) (Finset.mem_filter.mp hp).2
  rw [Finset.sum_const_nat (fun p hp => hpoint p hp)]
  rw [Nat.mul_comm]

/-- A forward `d`-switching removes exactly one double link at its point `p₂`: the target's
double-link degree at that cell plus one is the source's. -/
theorem mckayWormaldDSwitching_doubleLinkCellDegree_target_add_one_eq_source
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldDSwitchingLabel n d)
    (hx : mckayWormaldDSwitchingForwardPredicate q x) :
    let r := mckayWormaldDSwitching q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
      hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
    mckayWormaldDoubleLinkCellDegree r x.p2.1 + 1 =
      mckayWormaldDoubleLinkCellDegree q x.p2.1 := by
  rcases hx with ⟨hpoints, h15, h26, h37, h48, hB, hC, hcells,
    hAAq, hBCq, hDDq, hABq, hBDq, hApcq, hCDq⟩
  let r := mckayWormaldDSwitching q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
    hpoints h15 h26 h37 h48
  have hAB : x.p1.1 ≠ x.p2.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (1 : Fin 6)) (by decide))
  have hAD : x.p1.1 ≠ x.p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have hAC : x.p1.1 ≠ x.p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hBD : x.p2.1 ≠ x.p4.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide))
  have hBC : x.p2.1 ≠ x.p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hBA' : x.p2.1 ≠ x.p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hBD' : x.p2.1 ≠ x.p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (1 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hDA' : x.p4.1 ≠ x.p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hDC : x.p4.1 ≠ x.p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hAA' : x.p1.1 ≠ x.p5.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (3 : Fin 6)) (by decide))
  have hAD' : x.p1.1 ≠ x.p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (0 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hA'C : x.p5.1 ≠ x.p6.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (3 : Fin 6)) (j := (4 : Fin 6)) (by decide))
  have hDD' : x.p4.1 ≠ x.p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (2 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hCD' : x.p6.1 ≠ x.p8.1 := by
    simpa [mckayWormaldDSwitchingCellMap] using
      (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (i := (4 : Fin 6)) (j := (5 : Fin 6)) (by decide))
  have hABr : pairingCellMultiplicity r x.p1.1 x.p2.1 = 1 := by
    have h' : pairingCellMultiplicity r x.p1.1 x.p2.1 =
        pairingCellMultiplicity q x.p1.1 x.p2.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_A_to_B
          q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
          hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hBDr : pairingCellMultiplicity r x.p2.1 x.p4.1 = 1 := by
    have h' : pairingCellMultiplicity r x.p2.1 x.p4.1 =
        pairingCellMultiplicity q x.p2.1 x.p4.1 + 1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_B_to_D
          q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
          hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hBCr : pairingCellMultiplicity r x.p2.1 x.p6.1 = 0 := by
    have h' : pairingCellMultiplicity r x.p2.1 x.p6.1 + 2 =
        pairingCellMultiplicity q x.p2.1 x.p6.1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_B_to_C
          q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
          hpoints h15 h26 h37 h48 hB hC hcells)
    omega
  have hABq' : pairingCellMultiplicity q x.p2.1 x.p1.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.p2.1 x.p1.1]
    exact hABq
  have hBDr' : pairingCellMultiplicity r x.p4.1 x.p2.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm r x.p4.1 x.p2.1]
    exact hBDr
  have hBDq' : pairingCellMultiplicity q x.p4.1 x.p2.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.p4.1 x.p2.1]
    exact hBDq
  have hBCr' : pairingCellMultiplicity r x.p6.1 x.p2.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm r x.p6.1 x.p2.1]
    exact hBCr
  have hBCq' : pairingCellMultiplicity q x.p6.1 x.p2.1 = 2 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.p6.1 x.p2.1]
    exact hBCq
  have hcellpair_p5 :
      ∀ j : Fin 8,
        (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 j).1 =
            x.p5.1 →
          (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
            (mckayWormaldDSwitchingOldIndex j)).1 ≠ x.p2.1 ∧
          (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
            (mckayWormaldDSwitchingNewIndex j)).1 ≠ x.p2.1 := by
    intro j hj
    fin_cases j <;>
      simp [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingOldIndex,
        mckayWormaldDSwitchingNewIndex, hB, hC] at hj ⊢ <;>
      aesop
  have hcellpair_p8 :
      ∀ j : Fin 8,
        (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 j).1 =
            x.p8.1 →
          (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
            (mckayWormaldDSwitchingOldIndex j)).1 ≠ x.p2.1 ∧
          (mckayWormaldDSwitchingPointMap x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
            (mckayWormaldDSwitchingNewIndex j)).1 ≠ x.p2.1 := by
    intro j hj
    fin_cases j <;>
      simp [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingOldIndex,
        mckayWormaldDSwitchingNewIndex, hB, hC] at hj ⊢ <;>
      aesop
  have hmultip_p5 :
      pairingCellMultiplicity r x.p5.1 x.p2.1 =
        pairingCellMultiplicity q x.p5.1 x.p2.1 := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
        q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
        hpoints h15 h26 h37 h48 x.p5.1 x.p2.1 hcellpair_p5)
  have hmultip_p8 :
      pairingCellMultiplicity r x.p8.1 x.p2.1 =
        pairingCellMultiplicity q x.p8.1 x.p2.1 := by
    simpa [r] using
      (mckayWormaldDSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
        q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
        hpoints h15 h26 h37 h48 x.p8.1 x.p2.1 hcellpair_p8)
  have hpoint (w : Fin n) :
      (if x.p2.1 ≠ w ∧ pairingCellMultiplicity r w x.p2.1 = 2 then 1 else 0) +
          (if w = x.p6.1 then 1 else 0) =
        (if x.p2.1 ≠ w ∧ pairingCellMultiplicity q w x.p2.1 = 2 then 1 else 0) := by
    by_cases hwB : w = x.p2.1
    · subst w
      simp [hBC]
    by_cases hwA : w = x.p1.1
    · subst w
      have hBA : x.p2.1 ≠ x.p1.1 := Ne.symm hAB
      simp [hBA, hAC, hABr, hABq]
    by_cases hwD : w = x.p4.1
    · subst w
      simp [hBD, hDC, hBDr', hBDq']
    by_cases hwC : w = x.p6.1
    · subst w
      simp [hBC, hBCr', hBCq']
    by_cases hwA' : w = x.p5.1
    · subst w
      simp [hA'C, hmultip_p5]
    by_cases hwD' : w = x.p8.1
    · subst w
      have h8C : x.p8.1 ≠ x.p6.1 := Ne.symm hCD'
      simp [h8C, hmultip_p8]
    have hw1 : w ≠ x.p1.1 := hwA
    have hw2 : w ≠ x.p2.1 := hwB
    have hw4 : w ≠ x.p4.1 := hwD
    have hw5 : w ≠ x.p5.1 := hwA'
    have hw6 : w ≠ x.p6.1 := hwC
    have hw8 : w ≠ x.p8.1 := hwD'
    have hmultip :
        pairingCellMultiplicity r w x.p2.1 =
          pairingCellMultiplicity q w x.p2.1 := by
      simpa [r] using
        (mckayWormaldDSwitching_pairingCellMultiplicity_eq_of_sourceCell_untouched
          q x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
          hpoints h15 h26 h37 h48 hB hC w x.p2.1
          ⟨hw1, hw2, hw4, hw5, hw6, hw8⟩)
    simpa [Ne.symm hw2, hwC] using
      congrArg (fun z : ℕ => if z = 2 then 1 else 0) hmultip
  have hsum :
      (∑ w : Fin n,
        ((if x.p2.1 ≠ w ∧ pairingCellMultiplicity r w x.p2.1 = 2 then 1 else 0) +
          (if w = x.p6.1 then 1 else 0))) =
        ∑ w : Fin n,
          (if x.p2.1 ≠ w ∧ pairingCellMultiplicity q w x.p2.1 = 2 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro w hw
    exact hpoint w
  have hcard : ∀ (p : Fin n → Prop) [DecidablePred p],
      Fintype.card {w : Fin n // p w} = ∑ w : Fin n, if p w then 1 else 0 := by
    intro p inst
    rw [Fintype.card_subtype]
    simp
  change Fintype.card {w : Fin n // x.p2.1 ≠ w ∧
      pairingCellMultiplicity r w x.p2.1 = 2} + 1 =
    Fintype.card {w : Fin n // x.p2.1 ≠ w ∧
      pairingCellMultiplicity q w x.p2.1 = 2}
  rw [hcard, hcard]
  rw [Finset.sum_add_distrib] at hsum
  have hp6 : ∑ w : Fin n, (if w = x.p6.1 then 1 else 0) = 1 := by
    simp
  rw [hp6] at hsum
  exact hsum

/-- The forward `d`-switchings of the class fiber of `i` whose point `p₂` lies at cell `v`, where
`v` has double-link degree `r` in the source pairing. -/
def mckayWormaldDSwitchingForwardVertexDegreeFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :=
  {z : mckayWormaldDSwitchingForwardClassFiber i //
    let p := z.1.1
    let x := z.1.2
    x.p2.1 = v ∧
      mckayWormaldDoubleLinkCellDegree p.1.1 v = r}

/-- The reverse `d`-switchings whose point `p₂` lies at cell `v`, where `v` has double-link
degree `r - 1` in the source pairing. The condition is written `target + 1 = r`, which is
well behaved at `r = 0` and means degree `r - 1` when `r` is positive. -/
def mckayWormaldDSwitchingReverseVertexDegreeFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :=
  {z : mckayWormaldDSwitchingReverseClassFiber i //
    let p := z.1.1
    let x := z.1.2
    x.p2.1 = v ∧
      mckayWormaldDoubleLinkCellDegree p.1.1 v + 1 = r}

noncomputable instance mckayWormaldDSwitchingForwardVertexDegreeFiberFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :
    Fintype (mckayWormaldDSwitchingForwardVertexDegreeFiber i v r) := by
  unfold mckayWormaldDSwitchingForwardVertexDegreeFiber
  infer_instance

noncomputable instance mckayWormaldDSwitchingReverseVertexDegreeFiberFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :
    Fintype (mckayWormaldDSwitchingReverseVertexDegreeFiber i v r) := by
  unfold mckayWormaldDSwitchingReverseVertexDegreeFiber
  infer_instance

/-- The class-fiber switching equivalence maps a forward switching at `(v, r)` to a reverse
switching at `(v, r)`. -/
noncomputable def mckayWormaldDSwitchingForwardVertexDegreeMap
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hi : 0 < i.2.1.1) (v : Fin n) (r : ℕ)
    (z : mckayWormaldDSwitchingForwardVertexDegreeFiber i v r) :
    mckayWormaldDSwitchingReverseVertexDegreeFiber i v r := by
  let p := z.1.1.1
  let x := z.1.1.2
  let ez := mckayWormaldDSwitchingClassFiberEquiv i hi z.1
  refine ⟨ez, ?_⟩
  change
    let p' := ez.1.1
    let x' := ez.1.2
    x'.p2.1 = v ∧
      mckayWormaldDoubleLinkCellDegree p'.1.1 v + 1 = r
  dsimp [ez]
  constructor
  · exact z.2.1
  · have hdeg :=
      mckayWormaldDSwitching_doubleLinkCellDegree_target_add_one_eq_source
        p.1.1 x z.1.2
    simpa [p, x, mckayWormaldDSwitchingClassFiberEquiv,
      mckayWormaldDSwitchingForwardClassFiberMap,
      mckayWormaldDSwitchingTargetCarrier, z.2.1, z.2.2] using hdeg

/-- The inverse class-fiber switching map, restricted to the selected cell `v` and degree `r`. -/
noncomputable def mckayWormaldDSwitchingReverseVertexDegreeMap
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hi : 0 < i.2.1.1) (v : Fin n) (r : ℕ)
    (z : mckayWormaldDSwitchingReverseVertexDegreeFiber i v r) :
    mckayWormaldDSwitchingForwardVertexDegreeFiber i v r := by
  let q := z.1.1.1
  let x := z.1.1.2
  let ez := mckayWormaldDSwitchingReverseClassFiberMap hi z.1
  let p := ez.1.1
  let xp := ez.1.2
  refine ⟨ez, ?_⟩
  change
    let p' := ez.1.1
    let x' := ez.1.2
    x'.p2.1 = v ∧
      mckayWormaldDoubleLinkCellDegree p'.1.1 v = r
  dsimp [ez]
  constructor
  · exact z.2.1
  · have hforward : mckayWormaldDSwitchingForwardPredicate p.1.1 xp := by
      simpa [p, xp] using ez.2
    have hdeg :=
      mckayWormaldDSwitching_doubleLinkCellDegree_target_add_one_eq_source
        p.1.1 xp hforward
    have hf := mckayWormaldDSwitching_reversePredicate_implies_forwardPredicate
        q.1.1 x z.1.2
    have hswitch0 :=
        mckayWormaldDSwitching_inverse
          q.1.1 x.p1 x.p5 x.p3 x.p7 x.p2 x.p6 x.p4 x.p8
          (mckayWormaldDSwitching_reorderedPointMap_injective z.1.2.1)
          z.1.2.2.1 z.1.2.2.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2.2.1
          z.1.2.1
          hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1
    have hswitch :
        mckayWormaldDSwitching p.1.1 xp.p1 xp.p2 xp.p3 xp.p4
            xp.p5 xp.p6 xp.p7 xp.p8
            hforward.1 hforward.2.1 hforward.2.2.1 hforward.2.2.2.1
              hforward.2.2.2.2.1 =
          q.1.1 := by
      simpa [ez, p, q, x, xp, mckayWormaldDSwitchingReverseClassFiberMap] using hswitch0
    rw [hswitch] at hdeg
    have hdeg' :
        mckayWormaldDoubleLinkCellDegree q.1.1 v + 1 =
          mckayWormaldDoubleLinkCellDegree p.1.1 v := by
      simpa [ez, p, q, x, xp, mckayWormaldDSwitchingReverseClassFiberMap,
        z.2.1] using hdeg
    simpa [ez, p, q, x, xp, mckayWormaldDSwitchingReverseClassFiberMap] using
      hdeg'.symm.trans z.2.2

/-- The forward and reverse `d`-switchings at a selected cell `v` and degree `r` are in
bijection. -/
noncomputable def mckayWormaldDSwitchingVertexDegreeFiberEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1) (v : Fin n) (r : ℕ) :
    mckayWormaldDSwitchingForwardVertexDegreeFiber i v r ≃
      mckayWormaldDSwitchingReverseVertexDegreeFiber i v r where
  toFun := mckayWormaldDSwitchingForwardVertexDegreeMap hi v r
  invFun := mckayWormaldDSwitchingReverseVertexDegreeMap hi v r
  left_inv := by
    intro z
    apply Subtype.ext
    exact (mckayWormaldDSwitchingClassFiberEquiv i hi).left_inv z.1
  right_inv := by
    intro z
    apply Subtype.ext
    exact (mckayWormaldDSwitchingClassFiberEquiv i hi).right_inv z.1

/-- The forward and reverse `d`-switchings at a selected cell and degree are equinumerous. This
count is used before disintegrating by the residual graph in Lemma 3.5. -/
theorem mckayWormaldDSwitchingVertexDegreeFiber_card_eq
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1) (v : Fin n) (r : ℕ) :
    Fintype.card (mckayWormaldDSwitchingForwardVertexDegreeFiber i v r) =
      Fintype.card (mckayWormaldDSwitchingReverseVertexDegreeFiber i v r) := by
  exact Fintype.card_congr
    (mckayWormaldDSwitchingVertexDegreeFiberEquiv i hi v r)

end
end
end Games.FeigeKilian
