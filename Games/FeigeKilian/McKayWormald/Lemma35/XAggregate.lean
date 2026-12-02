import Games.FeigeKilian.McKayWormald.Lemma35.MainTerm
import Games.FeigeKilian.McKayWormald.Lemma35.Reindex
import Games.FeigeKilian.McKayWormald.Lemma34.SourceNonemptiness
import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph

/-!
# McKay--Wormald: the `X(R)` and `W(R)` weight sums in Lemma 3.5

In the proof of Lemma 3.5 of McKay--Wormald (*Asymptotic enumeration by degree sequence of graphs
with degrees `o(n^(1/2))`*), the fixed-residual ratios are summed over the non-incident non-edges
`X(R)` and over the possible neighbours `W(R)`. Write `a(u) = (d - 2 deg_R u)(d - 2 deg_R u - 1)`
for the residual-port weight. This file proves:

* the orientation fold: `2 ∑_{X(R)} a(x)a(x')` is the ordered off-diagonal sum over pairs avoiding
  `v` and not adjacent in `R`, and its expansion as a square minus explicit exclusions;
* the corresponding expansion of `∑_{W(R)} a(w)`, and bounds on both exclusion remainders;
* the identity `∑_u a(u) = n d (d - 1) - (8d - 4)|E(R)| + 4 ∑_u deg_R(u)²`;
* the main-term identities for the doubled-edge terms summed over `X(R)` and `W(R)`;
* the `O(Γ/M)` bounds on the one-edge optional terms and on the fixed-residual correction, and
  the algebra for summing signed relative errors.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The residual-port weight `a(u) = (d - 2 deg_R u)(d - 2 deg_R u - 1)` (a falling factorial) of a
vertex `u`. -/
def mckayWormaldLemma35ResidualPortFactor
    {n d : ℕ} (R : SimpleGraph (Fin n)) (u : Fin n) : ℕ :=
  Nat.descFactorial (d - 2 * R.degree u) 2

/-- If the fibre over `R + vw` is nonempty (no loops, no triple links), then `v` and `w` both have
positive residual-port weight, i.e. at least two residual ports. -/
theorem mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v w : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hvw : v ≠ w)
    (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble :
      (i.2.1.1 : ℕ) =
        (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
            Sym2.instFintype
            (fun a b => propDecidable
              ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w))) :
    0 < mckayWormaldLemma35ResidualPortFactor (d := d) R.1 v ∧
      0 < mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w := by
  have hfull : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport
          (R.1 ⊔ SimpleGraph.edge v w))
        (mckayWormaldDoubleProfileMultigraph
          (R.1 ⊔ SimpleGraph.edge v w))
        (fun _ : Fin n => d)) := by
    rw [mckayWormaldGraphClass_doubleProfile_card_eq_doubleLinkFiber_card
      i (R.1 ⊔ SimpleGraph.edge v w) hiell hidouble hit]
    exact hfiber
  have hclean : 0 < Fintype.card
      (mckayWormaldCleanResidualGraph (d := d)
        (R.1 ⊔ SimpleGraph.edge v w)) :=
    mckayWormaldFixedD_clean_carrier_card_pos_of_fullGraphClass
      i (R.1 ⊔ SimpleGraph.edge v w) hiell hidouble hit hfull
  obtain ⟨S⟩ := Fintype.card_pos_iff.mp hclean
  have hprofileV := S.2.2 v
  have hprofileW := S.2.2 w
  have hdegreeV := mckayWormaldSimpleGraph_degree_add_edge
    R.1 v w hvw hRvw v
  have hdegreeW := mckayWormaldSimpleGraph_degree_add_edge
    R.1 v w hvw hRvw w
  have degree_eq_natCard :
      ∀ {G : SimpleGraph (Fin n)} (u : Fin n)
        [Fintype {x : Fin n // x ∈ G.neighborSet u}],
        G.degree u = Nat.card {x : Fin n // x ∈ G.neighborSet u} := by
    intro G u a
    calc
      G.degree u = (@SimpleGraph.neighborFinset (Fin n) G u a).card := rfl
      _ = (G.neighborSet u).toFinset.card := by
        rw [@SimpleGraph.neighborFinset_def (Fin n) G u a]
      _ = @Fintype.card {x : Fin n // x ∈ G.neighborSet u} a := by
        exact @Set.toFinset_card (Fin n) (G.neighborSet u) a
      _ = Nat.card {x : Fin n // x ∈ G.neighborSet u} := by
        exact Fintype.card_eq_nat_card
  simp only [degree_eq_natCard] at hprofileV hprofileW hdegreeV hdegreeW
  simp only [ite_true] at hdegreeV
  have hwv : w ≠ v := by omega
  simp only [ite_eq_right hwv, ite_true] at hdegreeW
  have hqVNat :
      2 ≤ d - 2 * Nat.card {x : Fin n // x ∈ R.1.neighborSet v} := by
    omega
  have hqWNat :
      2 ≤ d - 2 * Nat.card {x : Fin n // x ∈ R.1.neighborSet w} := by
    omega
  have hRdegreeV := degree_eq_natCard (G := R.1) v
  have hRdegreeW := degree_eq_natCard (G := R.1) w
  have hqV : 2 ≤ d - 2 * R.1.degree v := by
    simpa [hRdegreeV] using hqVNat
  have hqW : 2 ≤ d - 2 * R.1.degree w := by
    simpa [hRdegreeW] using hqWNat
  constructor
  · exact Nat.descFactorial_pos.mpr hqV
  · exact Nat.descFactorial_pos.mpr hqW

/-- The single-edge graph `xx'` has one edge (for the `propDecidable` instance). -/
theorem mckayWormaldLemma35_simpleEdge_canonical_card_eq_one
    {n : ℕ} (x x' : Fin n) (hne : x ≠ x') :
    (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
      (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
        Sym2.instFintype
        (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))).card = 1 := by
  rw [@SimpleGraph.edgeFinset_card (Fin n) (SimpleGraph.edge x x')
    (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
      Sym2.instFintype
      (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))]
  let e :
      (SimpleGraph.edge x x').edgeSet ≃
        ({s(x, x')} : Set (Sym2 (Fin n))) :=
    Set.equivOfEq (SimpleGraph.edgeSet_edge_of_ne hne)
  have hc := Fintype.card_congr e
  simpa using hc

/-- The single-edge graph `xx'` has one edge (for the default instance). -/
theorem mckayWormaldLemma35_simpleEdge_default_card_eq_one
    {n : ℕ} (x x' : Fin n) (hne : x ≠ x') :
    (SimpleGraph.edge x x').edgeFinset.card = 1 := by
  rw [SimpleGraph.edgeFinset_card]
  let e :
      (SimpleGraph.edge x x').edgeSet ≃
        ({s(x, x')} : Set (Sym2 (Fin n))) :=
    Set.equivOfEq (SimpleGraph.edgeSet_edge_of_ne hne)
  have hc := Fintype.card_congr e
  simpa using hc

/-- The one-edge optional main term for adding `xx'` to the doubled profile of `D` is at most
`Γ / M`, under the mass condition `2 (2|E(D)| + Γ + 1) ≤ M` and `g_max² ≤ Γ`. -/
theorem mckayWormaldLemma35_optionalEdge_mainTerm_le_gamma_div_M
    {n d Gamma : ℕ}
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x')
    (hD : ¬ D.Adj x x')
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hmass :
      2 * (2 * D.edgeFinset.card + Gamma + 1) ≤
        (∑ _v : Fin n, d) / 2)
    (hGamma :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma) :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x'))
        (fun _ : Fin n => d) ≤
      (Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
  have hDJ : Disjoint D (SimpleGraph.edge x x') := by
    refine SimpleGraph.disjoint_edgeSet.mp ?_
    rw [SimpleGraph.edgeSet_edge_of_ne hne]
    exact Set.disjoint_singleton_right.mpr (by
      intro he
      exact hD ((SimpleGraph.mem_edgeSet D).mp he))
  have hcardOne :=
    mckayWormaldLemma35_simpleEdge_canonical_card_eq_one x x' hne
  have hmassExpected :
      2 * (2 * D.edgeFinset.card + Gamma +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))).card) ≤
        (∑ _v : Fin n, d) / 2 := by
    simpa only [hcardOne] using hmass
  have hpow :=
    mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_le_pow
      D (SimpleGraph.edge x x') hDJ hM hmassExpected hGamma
  rw [hcardOne] at hpow
  simpa using hpow

/-- Both optional one-edge main terms of the fixed-residual ratio lie in `[0, Γᵢ / M]`. -/
theorem mckayWormaldLemma35_fixedResidual_optionalMainTerm_nonneg_le
    {n d M Gamma₁ Gamma₂ : ℕ}
    (D₁ D₂ : SimpleGraph (Fin n)) (v w x x' : Fin n)
    (hvwlt : v < w)
    (hxx : x ≠ x')
    (hD1xx : ¬ D₁.Adj x x')
    (hD2vw : ¬ D₂.Adj v w)
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hmass1 :
      2 * (2 * D₁.edgeFinset.card + Gamma₁ +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
            Sym2.instFintype
            (fun a b => propDecidable
              ((SimpleGraph.edge x x').Adj a b)))).card) ≤ M)
    (hmass2 :
      2 * (2 * D₂.edgeFinset.card + Gamma₂ +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge v w)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
            Sym2.instFintype
            (fun a b => propDecidable
              ((SimpleGraph.edge v w).Adj a b)))).card) ≤ M)
    (hGamma1 :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma₁)
    (hGamma2 :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma₂) :
    0 ≤ mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph
          D₁)
        (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x'))
        (fun _ : Fin n => d) ∧
      mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph
            D₁)
          (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x'))
          (fun _ : Fin n => d) ≤
        (Gamma₁ : ℝ) / M ∧
      0 ≤ mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph
          D₂)
        (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w))
        (fun _ : Fin n => d) ∧
      mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph
            D₂)
          (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤
        (Gamma₂ : ℝ) / M := by
  have hdisjointEdge : ∀ {D : SimpleGraph (Fin n)} {a b : Fin n},
      a ≠ b → ¬ D.Adj a b → Disjoint D (SimpleGraph.edge a b) := by
    intro D a b hab hD
    refine SimpleGraph.disjoint_edgeSet.mp ?_
    rw [SimpleGraph.edgeSet_edge_of_ne hab]
    exact Set.disjoint_singleton_right.mpr (by
      intro he
      exact hD ((SimpleGraph.mem_edgeSet D).mp he))
  have hDJ1 :
      Disjoint D₁ (SimpleGraph.edge x x') :=
    hdisjointEdge hxx hD1xx
  have hDJ2 :
      Disjoint D₂ (SimpleGraph.edge v w) :=
    hdisjointEdge (ne_of_lt hvwlt) hD2vw
  have hport' := hport
  simp [mckayWormaldPort] at hport'
  have hsum : (∑ _v : Fin n, d) = n * d := by simp
  have hsumEq : (∑ _v : Fin n, d) / 2 = M := by
    rw [hsum, hport']
    omega
  have hMsum : 0 < (∑ _v : Fin n, d) / 2 := by
    rw [hsumEq]
    exact hM
  have hcard :
      ∀ (D : SimpleGraph (Fin n)),
        D.edgeFinset.card =
          (@SimpleGraph.edgeFinset (Fin n) D
            (@SimpleGraph.fintypeEdgeSet (Fin n) D
              Sym2.instFintype
              (fun a b => propDecidable (D.Adj a b)))).card := by
    intro D
    calc
      D.edgeFinset.card = @Fintype.card D.edgeSet inferInstance := by
        exact @SimpleGraph.edgeFinset_card (Fin n) D inferInstance
      _ = @Fintype.card D.edgeSet
          (@SimpleGraph.fintypeEdgeSet (Fin n) D
            Sym2.instFintype
            (fun a b => propDecidable (D.Adj a b))) :=
        @Fintype.card_congr _ _ inferInstance
          (@SimpleGraph.fintypeEdgeSet (Fin n) D
            Sym2.instFintype
            (fun a b => propDecidable (D.Adj a b))) (Equiv.refl _)
      _ = (@SimpleGraph.edgeFinset (Fin n) D
          (@SimpleGraph.fintypeEdgeSet (Fin n) D
            Sym2.instFintype
            (fun a b => propDecidable (D.Adj a b)))).card := by
        symm
        exact @SimpleGraph.edgeFinset_card (Fin n) D
          (@SimpleGraph.fintypeEdgeSet (Fin n) D
            Sym2.instFintype
            (fun a b => propDecidable (D.Adj a b)))
  have hcardOne1 :=
    mckayWormaldLemma35_simpleEdge_canonical_card_eq_one x x' hxx
  have hcardOne2 :=
    mckayWormaldLemma35_simpleEdge_canonical_card_eq_one v w (ne_of_lt hvwlt)
  have hmassExpected1 :
      2 * (2 *
          (@SimpleGraph.edgeFinset (Fin n) D₁
            (@SimpleGraph.fintypeEdgeSet (Fin n) D₁
              Sym2.instFintype
              (fun a b => propDecidable (D₁.Adj a b)))).card + Gamma₁ + 1) ≤
        (∑ _v : Fin n, d) / 2 := by
    rw [hsumEq]
    simpa [hcard D₁, hcardOne1] using hmass1
  have hmassExpected2 :
      2 * (2 *
          (@SimpleGraph.edgeFinset (Fin n) D₂
            (@SimpleGraph.fintypeEdgeSet (Fin n) D₂
              Sym2.instFintype
              (fun a b => propDecidable (D₂.Adj a b)))).card + Gamma₂ + 1) ≤
        (∑ _v : Fin n, d) / 2 := by
    rw [hsumEq]
    simpa [hcard D₂, hcardOne2] using hmass2
  have hB1 := mckayWormaldLemma35_optionalEdge_mainTerm_le_gamma_div_M
    D₁ x x' hxx hD1xx hMsum hmassExpected1 hGamma1
  have hB2 := mckayWormaldLemma35_optionalEdge_mainTerm_le_gamma_div_M
    D₂ v w (ne_of_lt hvwlt) hD2vw hMsum hmassExpected2 hGamma2
  have hB1' :
      mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D₁)
          (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x'))
          (fun _ : Fin n => d) ≤ (Gamma₁ : ℝ) / M := by
    rw [hsumEq] at hB1
    exact hB1
  have hB2' :
      mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D₂)
          (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ (Gamma₂ : ℝ) / M := by
    rw [hsumEq] at hB2
    exact hB2
  refine ⟨?_, hB1', ?_, hB2'⟩
  · exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
      D₁ (SimpleGraph.edge x x') hDJ1
  · exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
      D₂ (SimpleGraph.edge v w) hDJ2

/-- The orientation fold: `2 ∑_{X(R)} a(x)a(x')` equals the ordered sum over `u ≠ w` of
`a(u)a(w)` restricted to pairs avoiding `v` and not adjacent in `R`. -/
theorem mckayWormaldLemma35_X_residualPortFactor_sum_eq_half_ordered
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) :
    2 * ∑ xx ∈ mckayWormaldLemma35X R,
        mckayWormaldLemma35ResidualPortFactor (d := d) R.1 xx.1 *
          mckayWormaldLemma35ResidualPortFactor (d := d) R.1 xx.2 =
      ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u,
        if u ≠ v ∧ w ≠ v ∧ ¬ R.1.Adj u w then
          mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u *
            mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w
        else 0 := by
  let a : Fin n → ℕ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  let f : Fin n → Fin n → ℕ := fun u w =>
    if u ≠ v ∧ w ≠ v ∧ ¬ R.1.Adj u w then a u * a w else 0
  have hsym : ∀ u w, f u w = f w u := by
    intro u w
    by_cases h : u ≠ v ∧ w ≠ v ∧ ¬ R.1.Adj u w
    · have h' : w ≠ v ∧ u ≠ v ∧ ¬ R.1.Adj w u := by
        exact ⟨h.2.1, h.1, by simpa [R.1.adj_comm] using h.2.2⟩
      simp [f, h, h', Nat.mul_comm]
    · have h' : ¬(w ≠ v ∧ u ≠ v ∧ ¬ R.1.Adj w u) := by
        intro h'
        apply h
        exact ⟨h'.2.1, h'.1, by simpa [R.1.adj_comm] using h'.2.2⟩
      simp [f, h, h']
  have hpair :
      (∑ uv : mckayWormaldNonloopCellPair n, f uv.1.1 uv.1.2) =
        ∑ xx ∈ mckayWormaldLemma35X R,
          a xx.1 * a xx.2 := by
    rw [nonloopCellPair_sum_eq_nested]
    calc
      (∑ u : Fin n, ∑ w ∈ Finset.Ioi u, f u w) =
          ∑ u : Fin n, ∑ w ∈ (Finset.univ : Finset (Fin n)),
            if u < w then f u w else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        have hfilter :=
          Finset.sum_filter (s := (Finset.univ : Finset (Fin n)))
            (p := fun w : Fin n => u < w) (f := fun w => f u w)
        simpa only [Finset.filter_lt_eq_Ioi] using hfilter
      _ = ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ,
          if p.1 < p.2 then f p.1 p.2 else 0 := by
        symm
        simpa using
          (Finset.sum_product' (s := (Finset.univ : Finset (Fin n)))
            (t := (Finset.univ : Finset (Fin n)))
            (f := fun u w : Fin n => if u < w then f u w else 0))
      _ = ∑ xx ∈ mckayWormaldLemma35X R,
          a xx.1 * a xx.2 := by
        rw [mckayWormaldLemma35X, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hlt : p.1 < p.2
        · simp [f, hlt]
        · simp [f, hlt]
  have hoff := nonloopCellPair_offdiag_sum_eq_two_mul f hsym
  change 2 * ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2 = _
  rw [← hpair]
  simpa [f, a] using hoff.symm

/-- `2 ∑_{X(R)} a(x)a(x')` is `(∑_{u ≠ v} a(u))²` minus the diagonal terms and the terms of pairs
adjacent in `R`. -/
theorem mckayWormaldLemma35_X_residualPortFactor_sum_eq_product_minus_exclusions
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    (2 : ℝ) * ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2 =
      (∑ u : Fin n, if u ≠ v then a u else 0) *
          (∑ w : Fin n, if w ≠ v then a w else 0) -
        (∑ u : Fin n, if u ≠ v then a u * a u else 0) -
        (∑ u : Fin n, ∑ w : Fin n,
          if u ≠ v ∧ w ≠ v ∧ R.1.Adj u w then a u * a w else 0) := by
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  dsimp only
  have hnat :=
    mckayWormaldLemma35_X_residualPortFactor_sum_eq_half_ordered R
  have hcast := congrArg (fun z : ℕ => (z : ℝ)) hnat
  have hordered :
      (2 : ℝ) * ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2 =
        ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u,
          if u ≠ v ∧ w ≠ v ∧ ¬ R.1.Adj u w then a u * a w else 0 := by
    simpa [a, Nat.cast_sum] using hcast
  rw [hordered]
  have hpoint (u w : Fin n) :
      (if u ≠ w then
          if u ≠ v ∧ w ≠ v ∧ ¬ R.1.Adj u w then a u * a w else 0
        else 0) =
        (if u ≠ v then a u else 0) * (if w ≠ v then a w else 0) -
          (if u = w ∧ u ≠ v then a u * a w else 0) -
          (if u ≠ v ∧ w ≠ v ∧ R.1.Adj u w then a u * a w else 0) := by
    by_cases huv : u = v
    · subst u
      simp
    · by_cases hwv : w = v
      · subst w
        simp
      · by_cases huw : u = w
        · subst w
          simp [huv]
        · by_cases hadj : R.1.Adj u w
          · simp [huv, hwv, huw, hadj]
          · simp [huv, hwv, huw, hadj]
  have herase (u : Fin n) :
      (∑ w ∈ (Finset.univ : Finset (Fin n)).erase u,
          if u ≠ v ∧ w ≠ v ∧ ¬ R.1.Adj u w then a u * a w else 0) =
        ∑ w : Fin n,
          if u ≠ w then
            if u ≠ v ∧ w ≠ v ∧ ¬ R.1.Adj u w then a u * a w else 0
          else 0 := by
    have hfilter :=
      Finset.sum_filter (s := (Finset.univ : Finset (Fin n)))
        (p := fun w : Fin n => u ≠ w)
        (f := fun w =>
          if u ≠ v ∧ w ≠ v ∧ ¬ R.1.Adj u w then a u * a w else 0)
    simpa only [Finset.filter_ne] using hfilter
  have hsum :
      (∑ u : Fin n, ∑ w ∈ (Finset.univ : Finset (Fin n)).erase u,
          if u ≠ v ∧ w ≠ v ∧ ¬ R.1.Adj u w then a u * a w else 0) =
        ∑ u : Fin n, ∑ w : Fin n,
          ((if u ≠ v then a u else 0) * (if w ≠ v then a w else 0) -
            (if u = w ∧ u ≠ v then a u * a w else 0) -
            (if u ≠ v ∧ w ≠ v ∧ R.1.Adj u w then a u * a w else 0)) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [herase u]
    apply Finset.sum_congr rfl
    intro w hw
    exact hpoint u w
  rw [hsum]
  simp_rw [Finset.sum_sub_distrib]
  have hdiag :
      (∑ u : Fin n, ∑ w : Fin n,
          if u = w ∧ u ≠ v then a u * a w else 0) =
        ∑ u : Fin n, if u ≠ v then a u * a u else 0 := by
    apply Finset.sum_congr rfl
    intro u hu
    by_cases huv : u = v <;> simp [huv]
  rw [hdiag]
  have hprod :
      (∑ u : Fin n, ∑ w : Fin n,
          (if u ≠ v then a u else 0) * (if w ≠ v then a w else 0)) =
        (∑ u : Fin n, if u ≠ v then a u else 0) *
          (∑ w : Fin n, if w ≠ v then a w else 0) := by
    calc
      (∑ u : Fin n, ∑ w : Fin n,
          (if u ≠ v then a u else 0) * (if w ≠ v then a w else 0)) =
          ∑ u : Fin n, (if u ≠ v then a u else 0) *
            (∑ w : Fin n, if w ≠ v then a w else 0) := by
              apply Finset.sum_congr rfl
              intro u hu
              rw [Finset.mul_sum]
      _ = (∑ u : Fin n, if u ≠ v then a u else 0) *
          (∑ w : Fin n, if w ≠ v then a w else 0) := by
            rw [Finset.sum_mul]
  rw [hprod]

/-- `∑_{W(R)} a(w)` is `∑_u a(u)` minus `a(v)` and minus the weights of the neighbours of `v`
in `R`. -/
theorem mckayWormaldLemma35_W_residualPortFactor_sum_eq_total_minus_exclusions
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    (∑ w ∈ mckayWormaldLemma35W R, a w) =
      (∑ w : Fin n, a w) - a v -
        (∑ w : Fin n, if R.1.Adj v w then a w else 0) := by
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  dsimp only
  rw [mckayWormaldLemma35W, Finset.sum_filter]
  have hpoint (w : Fin n) :
      (if w ≠ v ∧ ¬ R.1.Adj v w then a w else 0) =
        a w - (if w = v then a w else 0) -
          (if R.1.Adj v w then a w else 0) := by
    by_cases hwv : w = v
    · subst w
      simp
    · by_cases hadj : R.1.Adj v w
      · simp [hwv, hadj]
      · simp [hwv, hadj]
  have hsum :
      (∑ w : Fin n,
        if w ≠ v ∧ ¬ R.1.Adj v w then a w else 0) =
        ∑ w : Fin n,
          (a w - (if w = v then a w else 0) -
            (if R.1.Adj v w then a w else 0)) := by
    apply Finset.sum_congr rfl
    intro w hw
    exact hpoint w
  rw [hsum]
  simp_rw [Finset.sum_sub_distrib]
  rw [show (∑ w : Fin n, if w = v then a w else 0) = a v by simp]

/-- For non-edges `vw` and `xx'` of `R`, the doubled-edge main terms satisfy
`A(vw) · a(x)a(x') = A(xx') · a(v)a(w)`. -/
theorem mckayWormaldLemma35_doubleProfile_mainTerm_endpoint_product_ne
    {n d : ℕ} (R : SimpleGraph (Fin n)) (v w x x' : Fin n)
    (hvw : v ≠ w) (hxx : x ≠ x')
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
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.degree u : ℕ) : ℝ) *
      (((d - 2 * R.degree u : ℕ) - 1 : ℕ) : ℝ)
  let A :=
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R)
      (mckayWormaldDoubleEdgeMultigraph v w)
      (fun _ : Fin n => d)
  let B :=
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R)
      (mckayWormaldDoubleEdgeMultigraph x x')
      (fun _ : Fin n => d)
  change A * (p x * p x') = B * (p v * p w)
  rcases lt_or_gt_of_ne hvw with hvwlt | hwvlt
  · simpa [A, B, p] using
      (mckayWormaldLemma35_doubleProfile_mainTerm_endpoint_product
        (d := d) R v w x x' hvwlt hxx hRvw hRxx)
  · have hRwv : ¬ R.Adj w v := by
      intro h
      exact hRvw ((R.adj_comm w v).mp h)
    have hmain : A =
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph R)
          (mckayWormaldDoubleEdgeMultigraph w v)
          (fun _ : Fin n => d) := by
      dsimp [A]
      rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_doubleEdge
        R v w hvw hRvw,
        mckayWormaldGraphClassRatioMainTerm_doubleProfile_doubleEdge
          R w v (ne_of_lt hwvlt) hRwv]
      ring
    have h :=
      mckayWormaldLemma35_doubleProfile_mainTerm_endpoint_product
        (d := d) R w v x x' hwvlt hxx hRwv hRxx
    calc
      A * (p x * p x') =
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph R)
            (mckayWormaldDoubleEdgeMultigraph w v)
            (fun _ : Fin n => d) * (p x * p x') := by rw [hmain]
      _ = B * (p w * p v) := by simpa [A, B, p] using h
      _ = B * (p v * p w) := by ring

/-- The sum of the doubled-edge main terms over `X(R)` satisfies
`(∑_{X(R)} A(xx')) · a(v)a(w) = A(vw) · ∑_{X(R)} a(x)a(x')`. -/
theorem mckayWormaldLemma35_X_mainTerm_sum_cross_product
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvw : v ≠ w) (hRvw : ¬ R.1.Adj v w) :
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let A :=
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph R.1)
        (mckayWormaldDoubleEdgeMultigraph v w)
        (fun _ : Fin n => d)
    (∑ xx ∈ mckayWormaldLemma35X R,
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph R.1)
          (mckayWormaldDoubleEdgeMultigraph xx.1 xx.2)
          (fun _ : Fin n => d)) * (p v * p w) =
      A * (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) := by
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let A :=
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R.1)
      (mckayWormaldDoubleEdgeMultigraph v w)
      (fun _ : Fin n => d)
  dsimp only
  change
    (∑ xx ∈ mckayWormaldLemma35X R,
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph R.1)
          (mckayWormaldDoubleEdgeMultigraph xx.1 xx.2)
          (fun _ : Fin n => d)) * (p v * p w) =
      A * (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2)
  calc
    (∑ xx ∈ mckayWormaldLemma35X R,
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph R.1)
          (mckayWormaldDoubleEdgeMultigraph xx.1 xx.2)
          (fun _ : Fin n => d)) * (p v * p w) =
        ∑ xx ∈ mckayWormaldLemma35X R,
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph R.1)
            (mckayWormaldDoubleEdgeMultigraph xx.1 xx.2)
            (fun _ : Fin n => d) * (p v * p w) := by
              rw [Finset.sum_mul]
    _ = ∑ xx ∈ mckayWormaldLemma35X R,
          A * (p xx.1 * p xx.2) := by
      apply Finset.sum_congr rfl
      intro xx hxx
      rcases Finset.mem_filter.mp hxx with ⟨_, hlt, _, _, hRxx⟩
      have h := mckayWormaldLemma35_doubleProfile_mainTerm_endpoint_product_ne
        (d := d) R.1 v w xx.1 xx.2 hvw (ne_of_lt hlt) hRvw hRxx
      simpa [A, p] using h.symm
    _ = A * (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) := by
      rw [Finset.mul_sum]

/-- The doubled-edge main terms over `W(R)` satisfy `D · ∑_{W(R)} A(vw) = a(v) ∑_{W(R)} a(w)`, where
`D = 8 (M - 2|E(R)|)(M - 2|E(R)| - 1)`. -/
theorem mckayWormaldLemma35_W_mainTerm_sum_cross_product
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hden :
      (8 : ℝ) *
          (((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) : ℝ) *
        ((((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) - 1 : ℕ) : ℝ) ≠ 0) :
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let D : ℝ :=
      (8 : ℝ) *
          (((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) : ℝ) *
        ((((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) - 1 : ℕ) : ℝ)
    let A : Fin n → ℝ := fun w =>
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph R.1)
        (mckayWormaldDoubleEdgeMultigraph v w)
        (fun _ : Fin n => d)
    D * (∑ w ∈ mckayWormaldLemma35W R, A w) =
      p v * (∑ w ∈ mckayWormaldLemma35W R, p w) := by
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let D : ℝ :=
    (8 : ℝ) *
        (((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) : ℝ) *
      ((((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) - 1 : ℕ) : ℝ)
  let A : Fin n → ℝ := fun w =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R.1)
      (mckayWormaldDoubleEdgeMultigraph v w)
      (fun _ : Fin n => d)
  dsimp only
  change D * (∑ w ∈ mckayWormaldLemma35W R, A w) =
    p v * (∑ w ∈ mckayWormaldLemma35W R, p w)
  have hD : D ≠ 0 := by
    simpa [D] using hden
  have h8q :
      (8 : ℝ) *
          (((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) : ℝ) ≠ 0 := by
    intro h8q
    apply hden
    rw [h8q]
    simp
  have hq :
      (((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) : ℝ) ≠ 0 := by
    intro hq
    apply h8q
    rw [hq]
    simp
  have hq1 :
      ((((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) - 1 : ℕ) : ℝ) ≠ 0 := by
    intro hq1
    apply hden
    rw [hq1]
    simp
  calc
    D * (∑ w ∈ mckayWormaldLemma35W R, A w) =
        ∑ w ∈ mckayWormaldLemma35W R, D * A w := by
      rw [Finset.mul_sum]
    _ = ∑ w ∈ mckayWormaldLemma35W R, p v * p w := by
      apply Finset.sum_congr rfl
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hwv, hRvw⟩
      have hmain := mckayWormaldGraphClassRatioMainTerm_doubleProfile_doubleEdge
        (d := d) R.1 v w (Ne.symm hwv) hRvw
      change D *
          (mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph R.1)
            (mckayWormaldDoubleEdgeMultigraph v w)
            (fun _ : Fin n => d)) = p v * p w
      rw [hmain]
      (field_simp [hD, hq, hq1, hden]; dsimp [p]; ring)
    _ = p v * (∑ w ∈ mckayWormaldLemma35W R, p w) := by
      rw [Finset.mul_sum]

/-- If `2 deg_R u ≤ d` for every vertex `u`, then
`∑_u a(u) = n d (d - 1) - (8d - 4)|E(R)| + 4 ∑_u deg_R(u)²`. -/
theorem mckayWormaldLemma35_residualPortFactor_total_eq_regularM2_minus_residualCorrection
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d) :
    (∑ u : Fin n,
      (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u : ℝ)) =
      (n : ℝ) * d * (d - 1) -
        (8 * (d : ℝ) - 4) * (R.1.edgeFinset.card : ℝ) +
        4 * ∑ u : Fin n, (R.1.degree u : ℝ) * (R.1.degree u : ℝ) := by
  simp only [mckayWormaldLemma35ResidualPortFactor, Nat.cast_descFactorial_two]
  have hpoint (u : Fin n) :
      (((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) : ℝ) - 1)) =
        (d : ℝ) * (d - 1) -
          (4 * (d : ℝ) - 2) * (R.1.degree u : ℝ) +
          4 * (R.1.degree u : ℝ) * (R.1.degree u : ℝ) := by
    have hqcast :
        ((d - 2 * R.1.degree u : ℕ) : ℝ) =
          (d : ℝ) - 2 * (R.1.degree u : ℝ) := by
      rw [Nat.cast_sub (hcap u)]
      norm_num
    rw [hqcast]
    ring
  have hdeg :
      (∑ u : Fin n, (R.1.degree u : ℝ)) =
        (2 * R.1.edgeFinset.card : ℕ) := by
    exact_mod_cast R.1.sum_degrees_eq_twice_card_edges
  rw [show (∑ u : Fin n,
      (((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) : ℝ) - 1))) =
      ∑ u : Fin n,
        ((d : ℝ) * (d - 1) -
          (4 * (d : ℝ) - 2) * (R.1.degree u : ℝ) +
          4 * (R.1.degree u : ℝ) * (R.1.degree u : ℝ)) by
        apply Finset.sum_congr rfl
        intro u hu
        exact hpoint u]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hdegterm :
      (∑ u : Fin n, (4 * (d : ℝ) - 2) * (R.1.degree u : ℝ)) =
        (4 * (d : ℝ) - 2) * ∑ u : Fin n, (R.1.degree u : ℝ) := by
    rw [Finset.mul_sum]
  have hconst :
      (∑ _u : Fin n, (d : ℝ) * (d - 1)) =
        (n : ℝ) * d * (d - 1) := by
    simp
    ring
  have hquad :
      (∑ u : Fin n, 4 * (R.1.degree u : ℝ) * (R.1.degree u : ℝ)) =
        4 * ∑ u : Fin n, (R.1.degree u : ℝ) * (R.1.degree u : ℝ) := by
    calc
      (∑ u : Fin n, 4 * (R.1.degree u : ℝ) * (R.1.degree u : ℝ)) =
          ∑ u : Fin n, 4 * ((R.1.degree u : ℝ) * (R.1.degree u : ℝ)) := by
            apply Finset.sum_congr rfl
            intro u hu
            ring
      _ = 4 * ∑ u : Fin n, (R.1.degree u : ℝ) * (R.1.degree u : ℝ) := by
        rw [Finset.mul_sum]
  rw [hconst, hdegterm, hdeg, hquad]
  norm_num
  ring

/-- The `X(R)` exclusion remainder `(∑_u a(u))² - 2 ∑_{X(R)} a(x)a(x')` lies between `0` and
`3 d² ∑_u a(u) + 2 |E(R)| d⁴`. -/
theorem mckayWormaldLemma35_X_residualPortFactor_exclusion_bound
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    (0 : ℝ) ≤
        (∑ u : Fin n, a u) ^ 2 -
          2 * ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2 ∧
      (∑ u : Fin n, a u) ^ 2 -
          2 * ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2 ≤
        3 * (d : ℝ) ^ 2 * (∑ u : Fin n, a u) +
          2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2 := by
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  dsimp only
  let T : ℝ := ∑ u : Fin n, a u
  let P : ℝ := (d : ℝ) ^ 2
  let U : ℝ := ∑ u : Fin n, if u ≠ v then a u else 0
  let Dg : ℝ := ∑ u : Fin n, if u ≠ v then a u * a u else 0
  let Eg : ℝ := ∑ u : Fin n, ∑ w : Fin n,
    if u ≠ v ∧ w ≠ v ∧ R.1.Adj u w then a u * a w else 0
  change
    (0 : ℝ) ≤ T ^ 2 - 2 * ∑ xx ∈ mckayWormaldLemma35X R,
        a xx.1 * a xx.2 ∧
      T ^ 2 - 2 * ∑ xx ∈ mckayWormaldLemma35X R,
        a xx.1 * a xx.2 ≤
        3 * P * T + 2 * (R.1.edgeFinset.card : ℝ) * P ^ 2
  have hdecomp :
      2 * ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2 =
        U * U - Dg - Eg := by
    simpa [a, U, Dg, Eg] using
      (mckayWormaldLemma35_X_residualPortFactor_sum_eq_product_minus_exclusions R)
  have ha0 (u : Fin n) : 0 ≤ a u := by
    dsimp [a]
    positivity
  have haP (u : Fin n) : a u ≤ P := by
    have hq : d - 2 * R.1.degree u ≤ d := Nat.sub_le _ _
    have hnat : Nat.descFactorial (d - 2 * R.1.degree u) 2 ≤ d ^ 2 :=
      (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hq 2)
    dsimp [a, P]
    exact_mod_cast hnat
  have hT0 : 0 ≤ T := by
    dsimp [T]
    exact Finset.sum_nonneg (fun u _ => ha0 u)
  have hU0 : 0 ≤ U := by
    dsimp [U]
    apply Finset.sum_nonneg
    intro u hu
    by_cases huv : u ≠ v
    · simp [huv, ha0]
    · simp [huv]
  have hUle : U ≤ T := by
    dsimp [U, T]
    apply Finset.sum_le_sum
    intro u hu
    by_cases huv : u ≠ v
    · simp [huv]
    · simpa [huv] using ha0 u
  have hTsplit : T = a v + U := by
    dsimp [T, U]
    calc
      (∑ u : Fin n, a u) =
          Finset.univ.sum (fun u : Fin n =>
            (if u = v then a u else 0) +
              (if u ≠ v then a u else 0)) := by
        apply Finset.sum_congr rfl
        intro u hu
        by_cases huv : u = v
        · simp [huv]
        · simp [huv]
      _ = a v + U := by
        rw [Finset.sum_add_distrib]
        simp [U]
  have hP0 : 0 ≤ P := by
    dsimp [P]
    positivity
  have hTUsq0 : 0 ≤ T ^ 2 - U ^ 2 := by
    have hsum : 0 ≤ T + U := by linarith
    have hprod : 0 ≤ a v * (T + U) := mul_nonneg (ha0 v) hsum
    rw [show T ^ 2 - U ^ 2 = a v * (T + U) by rw [hTsplit]; ring]
    exact hprod
  have hTUsq_le : T ^ 2 - U ^ 2 ≤ 2 * P * T := by
    have hsum : 0 ≤ T + U := by linarith
    have hfirst : a v * (T + U) ≤ P * (T + U) :=
      mul_le_mul_of_nonneg_right (haP v) hsum
    have hTU : T + U ≤ 2 * T := by linarith
    have hsecond : P * (T + U) ≤ P * (2 * T) :=
      mul_le_mul_of_nonneg_left hTU hP0
    calc
      T ^ 2 - U ^ 2 = a v * (T + U) := by rw [hTsplit]; ring
      _ ≤ P * (T + U) := hfirst
      _ ≤ P * (2 * T) := hsecond
      _ = 2 * P * T := by ring
  have hD0 : 0 ≤ Dg := by
    dsimp [Dg]
    apply Finset.sum_nonneg
    intro u hu
    by_cases huv : u ≠ v
    · simpa [huv] using mul_nonneg (ha0 u) (ha0 u)
    · simp [huv]
  have hDle : Dg ≤ P * T := by
    have hsum : Dg ≤ ∑ u : Fin n, P * a u := by
      dsimp [Dg]
      apply Finset.sum_le_sum
      intro u hu
      by_cases huv : u ≠ v
      · simpa [huv] using mul_le_mul_of_nonneg_right (haP u) (ha0 u)
      · simpa [huv] using mul_nonneg hP0 (ha0 u)
    calc
      Dg ≤ ∑ u : Fin n, P * a u := hsum
      _ = P * T := by
        dsimp [T]
        rw [Finset.mul_sum]
  have hEpoint (u w : Fin n) :
      (if u ≠ v ∧ w ≠ v ∧ R.1.Adj u w then a u * a w else 0) ≤
        (if R.1.Adj u w then P ^ 2 else 0) := by
    by_cases huv : u ≠ v
    · by_cases hwv : w ≠ v
      · by_cases hadj : R.1.Adj u w
        · have hmul : a u * a w ≤ P * P :=
            mul_le_mul (haP u) (haP w) (ha0 w) hP0
          simpa [huv, hwv, hadj, pow_two] using hmul
        · simp [huv, hwv, hadj]
      · by_cases hadj : R.1.Adj u w
        · simpa [huv, hwv, hadj] using sq_nonneg P
        · simp [huv, hwv, hadj]
    · by_cases hadj : R.1.Adj u w
      · simpa [huv, hadj] using sq_nonneg P
      · simp [huv, hadj]
  have hEraw :
      Eg ≤ ∑ u : Fin n, ∑ w : Fin n,
        if R.1.Adj u w then P ^ 2 else 0 := by
    dsimp [Eg]
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro w hw
    exact hEpoint u w
  have hE0 : 0 ≤ Eg := by
    dsimp [Eg]
    apply Finset.sum_nonneg
    intro u hu
    apply Finset.sum_nonneg
    intro w hw
    by_cases hguard : u ≠ v ∧ w ≠ v ∧ R.1.Adj u w
    · simpa [hguard] using mul_nonneg (ha0 u) (ha0 w)
    · simp [hguard]
  have hrow (u : Fin n) :
      (∑ w : Fin n, if R.1.Adj u w then P ^ 2 else 0) =
        (R.1.degree u : ℝ) * P ^ 2 := by
    have hcount :
        (∑ w : Fin n, if R.1.Adj u w then (1 : ℝ) else 0) =
          (R.1.degree u : ℝ) := by
      rw [Finset.sum_boole]
      norm_cast
      rw [← Fintype.card_subtype]
      exact R.1.card_neighborSet_eq_degree u
    calc
      (∑ w : Fin n, if R.1.Adj u w then P ^ 2 else 0) =
          ∑ w : Fin n, (if R.1.Adj u w then (1 : ℝ) else 0) * P ^ 2 := by
            apply Finset.sum_congr rfl
            intro w hw
            by_cases hadj : R.1.Adj u w <;> simp [hadj]
      _ = (∑ w : Fin n, if R.1.Adj u w then (1 : ℝ) else 0) * P ^ 2 := by
        rw [Finset.sum_mul]
      _ = (R.1.degree u : ℝ) * P ^ 2 := by rw [hcount]
  have hEbound :
      Eg ≤ 2 * (R.1.edgeFinset.card : ℝ) * P ^ 2 := by
    calc
      Eg ≤ ∑ u : Fin n, ∑ w : Fin n,
          if R.1.Adj u w then P ^ 2 else 0 := hEraw
      _ = ∑ u : Fin n, (R.1.degree u : ℝ) * P ^ 2 := by
        apply Finset.sum_congr rfl
        intro u hu
        exact hrow u
      _ = (∑ u : Fin n, (R.1.degree u : ℝ)) * P ^ 2 := by
        rw [Finset.sum_mul]
      _ = 2 * (R.1.edgeFinset.card : ℝ) * P ^ 2 := by
        have hdeg :
            (∑ u : Fin n, (R.1.degree u : ℝ)) =
              2 * (R.1.edgeFinset.card : ℝ) := by
          exact_mod_cast R.1.sum_degrees_eq_twice_card_edges
        rw [hdeg]
  constructor
  · rw [hdecomp]
    nlinarith [hTUsq0, hD0, hE0]
  · rw [hdecomp]
    nlinarith [hTUsq_le, hDle, hEbound]

/-- The `W(R)` exclusion remainder `∑_u a(u) - ∑_{W(R)} a(w)` lies between `0` and
`(deg_R v + 1) d²`, and `∑_{W(R)} a(w) ≥ 0`. -/
theorem mckayWormaldLemma35_W_residualPortFactor_exclusion_bound
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    (0 : ℝ) ≤ ∑ w ∈ mckayWormaldLemma35W R, a w ∧
      0 ≤ (∑ u : Fin n, a u) - ∑ w ∈ mckayWormaldLemma35W R, a w ∧
      (∑ u : Fin n, a u) - ∑ w ∈ mckayWormaldLemma35W R, a w ≤
        ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2 := by
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  dsimp only
  let T : ℝ := ∑ u : Fin n, a u
  let P : ℝ := (d : ℝ) ^ 2
  let Wg : ℝ := ∑ w ∈ mckayWormaldLemma35W R, a w
  let Adj : ℝ := ∑ w : Fin n, if R.1.Adj v w then a w else 0
  change
    (0 : ℝ) ≤ Wg ∧
      0 ≤ T - Wg ∧
      T - Wg ≤ ((R.1.degree v : ℝ) + 1) * P
  have hWdecomp : Wg = T - a v - Adj := by
    simpa [a, T, Wg, Adj] using
      (mckayWormaldLemma35_W_residualPortFactor_sum_eq_total_minus_exclusions R)
  have ha0 (u : Fin n) : 0 ≤ a u := by
    dsimp [a]
    positivity
  have haP (u : Fin n) : a u ≤ P := by
    have hq : d - 2 * R.1.degree u ≤ d := Nat.sub_le _ _
    have hnat : Nat.descFactorial (d - 2 * R.1.degree u) 2 ≤ d ^ 2 :=
      (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hq 2)
    dsimp [a, P]
    exact_mod_cast hnat
  have hW0 : 0 ≤ Wg := by
    dsimp [Wg]
    apply Finset.sum_nonneg
    intro w hw
    exact ha0 w
  have hAdj0 : 0 ≤ Adj := by
    dsimp [Adj]
    apply Finset.sum_nonneg
    intro w hw
    by_cases hadj : R.1.Adj v w
    · simpa [hadj] using ha0 w
    · simp [hadj]
  have hcount :
      (∑ w : Fin n, if R.1.Adj v w then (1 : ℝ) else 0) =
        (R.1.degree v : ℝ) := by
    rw [Finset.sum_boole]
    norm_cast
    rw [← Fintype.card_subtype]
    exact R.1.card_neighborSet_eq_degree v
  have hAdjle : Adj ≤ (R.1.degree v : ℝ) * P := by
    have hraw :
        Adj ≤ ∑ w : Fin n, if R.1.Adj v w then P else 0 := by
      dsimp [Adj]
      apply Finset.sum_le_sum
      intro w hw
      by_cases hadj : R.1.Adj v w
      · simpa [hadj] using haP w
      · simp [hadj]
    calc
      Adj ≤ ∑ w : Fin n, if R.1.Adj v w then P else 0 := hraw
      _ = (∑ w : Fin n, if R.1.Adj v w then (1 : ℝ) else 0) * P := by
        calc
          (∑ w : Fin n, if R.1.Adj v w then P else 0) =
              ∑ w : Fin n, (if R.1.Adj v w then (1 : ℝ) else 0) * P := by
                apply Finset.sum_congr rfl
                intro w hw
                by_cases hadj : R.1.Adj v w <;> simp [hadj]
          _ = (∑ w : Fin n, if R.1.Adj v w then (1 : ℝ) else 0) * P := by
            rw [Finset.sum_mul]
      _ = (R.1.degree v : ℝ) * P := by rw [hcount]
  have hremoved_eq : T - Wg = a v + Adj := by
    rw [hWdecomp]
    ring
  have hremoved0 : 0 ≤ T - Wg := by
    rw [hremoved_eq]
    exact add_nonneg (ha0 v) hAdj0
  have hremoved_le :
      T - Wg ≤ ((R.1.degree v : ℝ) + 1) * P := by
    rw [hremoved_eq]
    calc
      a v + Adj ≤ P + (R.1.degree v : ℝ) * P :=
        add_le_add (haP v) hAdjle
      _ = ((R.1.degree v : ℝ) + 1) * P := by ring
  exact ⟨hW0, hremoved0, hremoved_le⟩

/-- If `N(x) / N₀ = p(x) / p₀ · (1 + δ(x))` with `|δ(x)| ≤ ε` and `p ≥ 0`, then the sum
`∑ N(x) / N₀` differs from `∑ p(x) / p₀` by at most `ε ∑ p(x) / p₀`. -/
theorem mckayWormaldLemma35_signedRatio_sum_absError_le_weighted
    {α : Type*}
    (S : Finset α) (N : α → ℝ) (N₀ : ℝ)
    (p : α → ℝ) (p₀ : ℝ) (delta : α → ℝ) (epsilon : ℝ)
    (hp₀ : 0 < p₀)
    (hp : ∀ x ∈ S, 0 ≤ p x)
    (hmain : ∀ x ∈ S, N x / N₀ = (p x / p₀) * (1 + delta x))
    (hdelta : ∀ x ∈ S, |delta x| ≤ epsilon) :
    |(∑ x ∈ S, N x / N₀) - (∑ x ∈ S, p x) / p₀| ≤
      epsilon * ((∑ x ∈ S, p x) / p₀) := by
  have hp₀0 : 0 ≤ p₀ := hp₀.le
  have hweight0 : ∀ x ∈ S, 0 ≤ p x / p₀ := by
    intro x hx
    exact div_nonneg (hp x hx) hp₀0
  have hsumN :
      (∑ x ∈ S, N x / N₀) =
        ∑ x ∈ S, (p x / p₀) * (1 + delta x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hmain x hx
  have herror :
      (∑ x ∈ S, N x / N₀) - (∑ x ∈ S, p x) / p₀ =
        ∑ x ∈ S, (p x / p₀) * delta x := by
    rw [hsumN, Finset.sum_div]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  calc
    |(∑ x ∈ S, N x / N₀) - (∑ x ∈ S, p x) / p₀| =
        |∑ x ∈ S, (p x / p₀) * delta x| := by rw [herror]
    _ ≤ ∑ x ∈ S, |(p x / p₀) * delta x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ S, (p x / p₀) * |delta x| := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [abs_mul, abs_of_nonneg (hweight0 x hx)]
    _ ≤ ∑ x ∈ S, (p x / p₀) * epsilon := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (hdelta x hx) (hweight0 x hx)
    _ = epsilon * ((∑ x ∈ S, p x) / p₀) := by
      calc
        (∑ x ∈ S, (p x / p₀) * epsilon) =
            (∑ x ∈ S, p x / p₀) * epsilon := by
              rw [Finset.sum_mul]
        _ = ((∑ x ∈ S, p x) / p₀) * epsilon := by
              rw [Finset.sum_div]
        _ = epsilon * ((∑ x ∈ S, p x) / p₀) := by ring

/-- A bound on `|(1 + e₁)(1 + B₁(1 + f₁)) / ((1 + e₂)(1 + B₂(1 + f₂))) - 1|` in terms of bounds
`ε` on `|eᵢ|` and `φ` on `|fᵢ|`. -/
theorem mckayWormaldLemma35_signedFactorCorrection_sub_one_bound
    (B₁ B₂ ε φ e₁ e₂ f₁ f₂ : ℝ)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hε : 0 ≤ ε) (hφ : 0 ≤ φ)
    (hεsmall : ε < 1) (hφsmall : φ ≤ 1)
    (he₁ : |e₁| ≤ ε) (he₂ : |e₂| ≤ ε)
    (hf₁ : |f₁| ≤ φ) (hf₂ : |f₂| ≤ φ) :
    |((1 + e₁) * (1 + B₁ * (1 + f₁))) /
        ((1 + e₂) * (1 + B₂ * (1 + f₂))) - 1| ≤
      (2 * ε * (1 + B₁ * (1 + φ)) +
        (1 + ε) * ((B₁ + B₂) * (1 + φ))) / (1 - ε) := by
  let U₁ : ℝ := 1 + B₁ * (1 + f₁)
  let U₂ : ℝ := 1 + B₂ * (1 + f₂)
  let C₁ : ℝ := (1 + e₁) * U₁
  let C₂ : ℝ := (1 + e₂) * U₂
  have hf₁lower : -φ ≤ f₁ := neg_le_of_abs_le hf₁
  have hf₂lower : -φ ≤ f₂ := neg_le_of_abs_le hf₂
  have hf₁upper : f₁ ≤ φ := le_trans (le_abs_self f₁) hf₁
  have hf₂upper : f₂ ≤ φ := le_trans (le_abs_self f₂) hf₂
  have h1f₁ : 0 ≤ 1 + f₁ := by linarith
  have h1f₂ : 0 ≤ 1 + f₂ := by linarith
  have hU₁nonneg : 0 ≤ U₁ := by
    dsimp [U₁]
    positivity
  have hU₂pos : 0 < U₂ := by
    dsimp [U₂]
    have : 0 ≤ B₂ * (1 + f₂) := mul_nonneg hB₂ h1f₂
    linarith
  have hU₁bound : U₁ ≤ 1 + B₁ * (1 + φ) := by
    have hmul : B₁ * (1 + f₁) ≤ B₁ * (1 + φ) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hB₁
    dsimp [U₁]
    simpa [add_comm] using add_le_add_left hmul 1
  have hU₂one : 1 ≤ U₂ := by
    dsimp [U₂]
    have : 0 ≤ B₂ * (1 + f₂) := mul_nonneg hB₂ h1f₂
    linarith
  have hUdiff :
      |U₁ - U₂| ≤ (B₁ + B₂) * (1 + φ) := by
    calc
      |U₁ - U₂| = |B₁ * (1 + f₁) - B₂ * (1 + f₂)| := by
        dsimp [U₁, U₂]
        congr 1; ring
      _ = |B₁ * (1 + f₁) + (-(B₂ * (1 + f₂)))| := by
        rfl
      _ ≤ |B₁ * (1 + f₁)| + |-(B₂ * (1 + f₂))| := abs_add_le _ _
      _ = B₁ * (1 + f₁) + B₂ * (1 + f₂) := by
        rw [abs_of_nonneg (mul_nonneg hB₁ h1f₁),
          abs_neg, abs_of_nonneg (mul_nonneg hB₂ h1f₂)]
      _ ≤ B₁ * (1 + φ) + B₂ * (1 + φ) := by
        have hmul₁ : B₁ * (1 + f₁) ≤ B₁ * (1 + φ) :=
          mul_le_mul_of_nonneg_left (by linarith) hB₁
        have hmul₂ : B₂ * (1 + f₂) ≤ B₂ * (1 + φ) :=
          mul_le_mul_of_nonneg_left (by linarith) hB₂
        exact add_le_add hmul₁ hmul₂
      _ = (B₁ + B₂) * (1 + φ) := by ring
  have h1e₂pos : 0 < 1 + e₂ := by
    have he₂lower : -ε ≤ e₂ := neg_le_of_abs_le he₂
    linarith
  have h1e₂abs : |1 + e₂| ≤ 1 + ε := by
    rw [abs_of_nonneg (le_of_lt h1e₂pos)]
    have he₂upper : e₂ ≤ ε := le_trans (le_abs_self e₂) he₂
    linarith
  have heDiff : |e₁ - e₂| ≤ 2 * ε := by
    calc
      |e₁ - e₂| = |e₁ + (-e₂)| := by rfl
      _ ≤ |e₁| + |-e₂| := abs_add_le _ _
      _ = |e₁| + |e₂| := by rw [abs_neg]
      _ ≤ ε + ε := add_le_add he₁ he₂
      _ = 2 * ε := by ring
  have hnum :
      |C₁ - C₂| ≤
        2 * ε * (1 + B₁ * (1 + φ)) +
          (1 + ε) * ((B₁ + B₂) * (1 + φ)) := by
    calc
      |C₁ - C₂| =
          |(e₁ - e₂) * U₁ + (1 + e₂) * (U₁ - U₂)| := by
            congr 1
            dsimp [C₁, C₂]
            ring
      _ ≤ |(e₁ - e₂) * U₁| + |(1 + e₂) * (U₁ - U₂)| :=
        abs_add_le _ _
      _ = |e₁ - e₂| * |U₁| + |1 + e₂| * |U₁ - U₂| := by
        rw [abs_mul, abs_mul]
      _ ≤ 2 * ε * (1 + B₁ * (1 + φ)) +
          (1 + ε) * ((B₁ + B₂) * (1 + φ)) := by
        rw [abs_of_nonneg hU₁nonneg]
        have hfirst :
            |e₁ - e₂| * U₁ ≤
              (2 * ε) * (1 + B₁ * (1 + φ)) :=
          mul_le_mul heDiff hU₁bound (by positivity) (by positivity)
        have hsecond :
            |1 + e₂| * |U₁ - U₂| ≤
              (1 + ε) * ((B₁ + B₂) * (1 + φ)) :=
          mul_le_mul h1e₂abs hUdiff (by positivity) (by positivity)
        exact add_le_add hfirst hsecond
  have hC₂pos : 0 < C₂ := by
    dsimp [C₂]
    exact mul_pos h1e₂pos hU₂pos
  have hnum_nonneg :
      0 ≤ 2 * ε * (1 + B₁ * (1 + φ)) +
        (1 + ε) * ((B₁ + B₂) * (1 + φ)) := by
    positivity
  have hdenlower : 1 - ε ≤ C₂ := by
    have h1emin : 0 ≤ 1 - ε := by linarith
    have hmul1 : (1 - ε) ≤ (1 - ε) * U₂ := by
      nlinarith [hU₂one]
    have hmul2 : (1 - ε) * U₂ ≤ (1 + e₂) * U₂ := by
      exact mul_le_mul_of_nonneg_right
        (by linarith [neg_le_of_abs_le he₂]) (le_of_lt hU₂pos)
    dsimp [C₂]
    exact hmul1.trans hmul2
  have hdenpos : 0 < 1 - ε := by linarith
  have hratio :
      ((1 + e₁) * (1 + B₁ * (1 + f₁))) /
          ((1 + e₂) * (1 + B₂ * (1 + f₂))) - 1 =
        (C₁ - C₂) / C₂ := by
    dsimp [C₁, C₂, U₁, U₂]
    field_simp [ne_of_gt hC₂pos]
  rw [hratio, abs_div, abs_of_pos hC₂pos]
  calc
    |C₁ - C₂| / C₂ ≤
        (2 * ε * (1 + B₁ * (1 + φ)) +
          (1 + ε) * ((B₁ + B₂) * (1 + φ))) / C₂ := by
      exact div_le_div_of_nonneg_right hnum (le_of_lt hC₂pos)
    _ ≤
        (2 * ε * (1 + B₁ * (1 + φ)) +
          (1 + ε) * ((B₁ + B₂) * (1 + φ))) / (1 - ε) := by
      apply (div_le_div_iff₀ hC₂pos hdenpos).2
      exact mul_le_mul_of_nonneg_left hdenlower hnum_nonneg

/-- The fixed-residual correction factor is within `80 Γ / M` of `1` when `16Γ ≤ M`,
`0 ≤ Bᵢ ≤ Γ/M`, `|eᵢ| ≤ 8Γ/M` and `|fᵢ| ≤ 4Γ/M`. -/
theorem mckayWormaldLemma35_fixedResidual_correction_sub_one_le_of_uniform_scale
    {M Gamma B₁ B₂ e₁ e₂ f₁ f₂ : ℝ}
    (hM : 0 < M) (hGamma : 0 ≤ Gamma)
    (hsmall : 16 * Gamma ≤ M)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hB₁le : B₁ ≤ Gamma / M) (hB₂le : B₂ ≤ Gamma / M)
    (he₁ : |e₁| ≤ 8 * Gamma / M) (he₂ : |e₂| ≤ 8 * Gamma / M)
    (hf₁ : |f₁| ≤ 4 * Gamma / M) (hf₂ : |f₂| ≤ 4 * Gamma / M) :
    |((1 + e₁) * (1 + B₁ * (1 + f₁))) /
        ((1 + e₂) * (1 + B₂ * (1 + f₂))) - 1| ≤
      80 * Gamma / M := by
  have hGammaM : 0 ≤ Gamma / M := div_nonneg hGamma (le_of_lt hM)
  have hε : 0 ≤ 8 * Gamma / M := by positivity
  have hφ : 0 ≤ 4 * Gamma / M := by positivity
  have hεle : 8 * Gamma / M ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hM).2
    nlinarith
  have hφle : 4 * Gamma / M ≤ (1 : ℝ) / 4 := by
    apply (div_le_iff₀ hM).2
    nlinarith
  have hεsmall : 8 * Gamma / M < 1 := by linarith
  have hφsmall : 4 * Gamma / M ≤ 1 := by linarith
  have h :=
    mckayWormaldLemma35_signedFactorCorrection_sub_one_bound
      (B₁ := B₁) (B₂ := B₂) (ε := 8 * Gamma / M) (φ := 4 * Gamma / M)
      e₁ e₂ f₁ f₂ hB₁ hB₂ hε hφ hεsmall hφsmall
      he₁ he₂ hf₁ hf₂
  have hBsum : B₁ + B₂ ≤ 2 * (Gamma / M) := by linarith
  have hU : 1 + B₁ * (1 + 4 * Gamma / M) ≤ 2 := by
    have hsmall' : Gamma / M ≤ (1 : ℝ) / 16 := by
      apply (div_le_iff₀ hM).2
      nlinarith
    have hfactor : B₁ * (1 + 4 * Gamma / M) ≤ 1 := by
      have hright : 1 + 4 * Gamma / M ≤ 5 / 4 := by linarith
      have hprod : B₁ * (1 + 4 * Gamma / M) ≤
          (Gamma / M) * (5 / 4) :=
        mul_le_mul hB₁le hright (by positivity) hGammaM
      nlinarith
    linarith
  have hnum :
      2 * (8 * Gamma / M) * (1 + B₁ * (1 + 4 * Gamma / M)) +
        (1 + 8 * Gamma / M) * ((B₁ + B₂) * (1 + 4 * Gamma / M)) ≤
        40 * (Gamma / M) := by
    have h1eps : 1 + 8 * Gamma / M ≤ 3 / 2 := by linarith
    have h1phi : 1 + 4 * Gamma / M ≤ 5 / 4 := by linarith
    have hfirst :
        2 * (8 * Gamma / M) * (1 + B₁ * (1 + 4 * Gamma / M)) ≤
          32 * (Gamma / M) := by
      calc
        2 * (8 * Gamma / M) * (1 + B₁ * (1 + 4 * Gamma / M)) =
            (16 * (Gamma / M)) *
              (1 + B₁ * (1 + 4 * Gamma / M)) := by ring
        _ ≤ (16 * (Gamma / M)) * 2 :=
          mul_le_mul_of_nonneg_left hU (by positivity)
        _ = 32 * (Gamma / M) := by ring
    have hsecond :
        (1 + 8 * Gamma / M) * ((B₁ + B₂) * (1 + 4 * Gamma / M)) ≤
          15 / 4 * (Gamma / M) := by
      have hprod :
          (B₁ + B₂) * (1 + 4 * Gamma / M) ≤
            (2 * (Gamma / M)) * (5 / 4) := by
        have hnonneg : 0 ≤ 1 + 4 * Gamma / M := by positivity
        exact mul_le_mul hBsum h1phi hnonneg (by positivity)
      nlinarith
    nlinarith
  have hden : (1 : ℝ) / 2 ≤ 1 - 8 * Gamma / M := by linarith
  have hquot :
      (2 * (8 * Gamma / M) * (1 + B₁ * (1 + 4 * Gamma / M)) +
        (1 + 8 * Gamma / M) * ((B₁ + B₂) * (1 + 4 * Gamma / M))) /
        (1 - 8 * Gamma / M) ≤
      80 * Gamma / M := by
    apply (div_le_iff₀ (by linarith [hεsmall])).2
    have hstep :
        40 * (Gamma / M) ≤ 80 * (Gamma / M) * (1 - 8 * Gamma / M) := by
      calc
        40 * (Gamma / M) = 80 * (Gamma / M) * ((1 : ℝ) / 2) := by ring
        _ ≤ 80 * (Gamma / M) * (1 - 8 * Gamma / M) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
    calc
      2 * (8 * Gamma / M) * (1 + B₁ * (1 + 4 * Gamma / M)) +
          (1 + 8 * Gamma / M) * ((B₁ + B₂) * (1 + 4 * Gamma / M)) ≤
          40 * (Gamma / M) := hnum
      _ ≤ 80 * Gamma / M * (1 - 8 * Gamma / M) := by
        calc
          40 * (Gamma / M) ≤ 80 * (Gamma / M) * (1 - 8 * Gamma / M) := hstep
          _ = 80 * Gamma / M * (1 - 8 * Gamma / M) := by ring
  exact h.trans hquot

/-- If `A(x) p₀ = A₀ p(x)` and `N(x) / N₀ = A(x) C(x) / (A₀ C₀)` on `S`, then
`∑ N(x) / N₀ = ∑ p(x) / p₀ + ∑ p(x) / p₀ · (C(x) / C₀ - 1)`. -/
theorem mckayWormaldLemma35_signedRatio_sum_eq_portMain_plus_signedError
    {α : Type*}
    (S : Finset α) (N : α → ℝ) (N₀ : ℝ)
    (A : α → ℝ) (A₀ : ℝ) (p : α → ℝ) (p₀ : ℝ)
    (C : α → ℝ) (C₀ : ℝ)
    (hp₀ : p₀ ≠ 0) (hA₀ : A₀ ≠ 0) (hC₀ : C₀ ≠ 0)
    (hmain : ∀ x ∈ S, A x * p₀ = A₀ * p x)
    (hratio : ∀ x ∈ S, N x / N₀ = (A x * C x) / (A₀ * C₀)) :
    ∑ x ∈ S, N x / N₀ =
      (∑ x ∈ S, p x) / p₀ +
        ∑ x ∈ S, (p x / p₀) * (C x / C₀ - 1) := by
  have hA_ratio : ∀ x ∈ S, A x / A₀ = p x / p₀ := by
    intro x hx
    have h := hmain x hx
    field_simp [hA₀, hp₀]
    simpa [mul_comm] using h
  calc
    ∑ x ∈ S, N x / N₀ =
        ∑ x ∈ S, (A x * C x) / (A₀ * C₀) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hratio x hx
    _ = ∑ x ∈ S, (A x / A₀) * (C x / C₀) := by
      apply Finset.sum_congr rfl
      intro x hx
      field_simp [hA₀, hC₀]
    _ = ∑ x ∈ S, (p x / p₀) * (C x / C₀) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hA_ratio x hx]
    _ = ∑ x ∈ S, p x / p₀ +
          ∑ x ∈ S, (p x / p₀) * (C x / C₀ - 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = (∑ x ∈ S, p x) / p₀ +
          ∑ x ∈ S, (p x / p₀) * (C x / C₀ - 1) := by
      rw [Finset.sum_div]

end
end
end Games.FeigeKilian
