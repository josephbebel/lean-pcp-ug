import Games.FeigeKilian.McKayWormald.Lemma35.CapacityNonemptiness

/-!
# McKay--Wormald: optional-edge terms for the `W(R)` ratio

In the proof of Lemma 3.5 of McKay--Wormald (*Asymptotic enumeration by degree sequence of graphs
with degrees `o(n^(1/2))`*), the ratio of the fibres over `R + vw` and `R + xx'` involves two
one-edge "optional" main terms. This file names them, together with the common collision scale
`Γ` and the residual-port weights, proves the mass side conditions needed to bound them
(`mckayWormaldLemma35_W_fixedResidual_optionalMass_bounds_ordered`; the `O(Γ/M)` bounds
themselves are `mckayWormaldLemma35_W_optional_mainTerm_bounds_raw`), and records the algebra
that turns the fixed-residual factorization into a relative-error statement. Naming these
quantities keeps the later statements small enough to elaborate quickly.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The common collision scale `Γ` for the pair of edges `vw`, `xx'`: the loop collision scale
`mckayWormaldLoopUpperCollisionScale` of the looped support of `R + xx' + vw`. -/
def mckayWormaldLemma35_W_commonGamma
    {n : ℕ} (d : ℕ) (R : SimpleGraph (Fin n))
    (v w x x' : Fin n) : ℕ :=
  mckayWormaldLoopUpperCollisionScale
    (mckayWormaldLoopedSimpleGraphSupport
      ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w))
    (fun _ : Fin n => d)

/-- The optional one-edge main term for adding the single edge `vw` to the doubled profile of
`R + xx'`. -/
def mckayWormaldLemma35_W_optionalB0
    {n : ℕ} (d : ℕ) (R : SimpleGraph (Fin n))
    (v w x x' : Fin n) : ℝ :=
  mckayWormaldGraphClassRatioMainTerm
    (mckayWormaldDoubleProfileMultigraph (R ⊔ SimpleGraph.edge x x'))
    (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w))
    (fun _ : Fin n => d)

/-- The optional one-edge main term for adding the single edge `xx'` to the doubled profile of
`R + vw`. -/
def mckayWormaldLemma35_W_optionalB
    {n : ℕ} (d : ℕ) (R : SimpleGraph (Fin n))
    (v w x x' : Fin n) : ℝ :=
  mckayWormaldGraphClassRatioMainTerm
    (mckayWormaldDoubleProfileMultigraph (R ⊔ SimpleGraph.edge v w))
    (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x'))
    (fun _ : Fin n => d)

/-- The number of pairings of the class `i` with double-link graph `G`, as a real number. -/
def mckayWormaldLemma35_W_fiberCard
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (G : SimpleGraph (Fin n)) : ℝ :=
  Fintype.card (mckayWormaldDoubleLinkFiber i G)

/-- The residual-port weight `(d - 2 deg_R u)(d - 2 deg_R u - 1)` of a vertex `u`. -/
def mckayWormaldLemma35_W_weight
    {n : ℕ} (d : ℕ) (R : SimpleGraph (Fin n)) (u : Fin n) : ℝ :=
  ((d - 2 * R.degree u : ℕ) : ℝ) *
    (((d - 2 * R.degree u : ℕ) - 1 : ℕ) : ℝ)

/-- From `2 (2|E(R)| + 2Γ + 3) ≤ M` follow the mass side conditions of both optional one-edge
terms, and `g_max² ≤ Γ`. -/
theorem mckayWormaldLemma35_W_fixedResidual_optionalMass_bounds_ordered
    {n d M : ℕ}
    (R : SimpleGraph (Fin n)) (v w x x' : Fin n)
    (hvwlt : v < w) (hxxlt : x < x')
    (hRvw : ¬ R.Adj v w) (hRxx : ¬ R.Adj x x')
    (hmass :
      2 * (2 * R.edgeFinset.card +
        2 * mckayWormaldLemma35_W_commonGamma d R v w x x' + 3) ≤ M) :
    let Gamma := mckayWormaldLemma35_W_commonGamma d R v w x x'
    (2 * (2 * (R ⊔ SimpleGraph.edge x x').edgeFinset.card +
        Gamma +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge v w)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge v w).Adj a b)))).card) ≤ M) ∧
      (2 * (2 * (R ⊔ SimpleGraph.edge v w).edgeFinset.card +
        Gamma +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))).card) ≤ M) ∧
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma := by
  dsimp only
  let Gamma := mckayWormaldLemma35_W_commonGamma d R v w x x'
  change
    (2 * (2 * (R ⊔ SimpleGraph.edge x x').edgeFinset.card +
        Gamma +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge v w)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge v w).Adj a b)))).card) ≤ M) ∧
      (2 * (2 * (R ⊔ SimpleGraph.edge v w).edgeFinset.card +
        Gamma +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))).card) ≤ M) ∧
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma
  have hcardD₀ : (R ⊔ SimpleGraph.edge x x').edgeFinset.card =
      R.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R hRxx (ne_of_lt hxxlt)
  have hcardD : (R ⊔ SimpleGraph.edge v w).edgeFinset.card =
      R.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R hRvw (ne_of_lt hvwlt)
  have hcardEdge₀ :=
    mckayWormaldLemma35_simpleEdge_canonical_card_eq_one x x' (ne_of_lt hxxlt)
  have hcardEdge :=
    mckayWormaldLemma35_simpleEdge_canonical_card_eq_one v w (ne_of_lt hvwlt)
  have hmassOptional₀ :
      2 * (2 * (R ⊔ SimpleGraph.edge x x').edgeFinset.card +
        Gamma +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge v w)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge v w).Adj a b)))).card) ≤ M := by
    rw [hcardD₀, hcardEdge]
    have hGammaNat := Nat.zero_le Gamma
    omega
  have hmassOptional :
      2 * (2 * (R ⊔ SimpleGraph.edge v w).edgeFinset.card +
        Gamma +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))).card) ≤ M := by
    rw [hcardD, hcardEdge₀]
    have hGammaNat := Nat.zero_le Gamma
    omega
  have hGammaBound :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma := by
    dsimp [Gamma, mckayWormaldLemma35_W_commonGamma]
    unfold mckayWormaldLoopUpperCollisionScale
    omega
  exact ⟨hmassOptional₀, hmassOptional, hGammaBound⟩

/-- If `16Γ ≤ M`, `|e| ≤ 8Γ/M`, `|f| ≤ 4Γ/M` and `B ≥ 0`, then `(1 + e)(1 + B (1 + f)) > 0`. -/
theorem mckayWormaldLemma35_signedCorrectionFactor_pos
    {M Gamma : ℕ} {e f B : ℝ}
    (hM : 0 < M)
    (hsmall : 16 * Gamma ≤ M)
    (he : |e| ≤ 8 * (Gamma : ℝ) / M)
    (hf : |f| ≤ 4 * (Gamma : ℝ) / M)
    (hB : 0 ≤ B) :
    0 < (1 + e) * (1 + B * (1 + f)) := by
  have hMReal : 0 < (M : ℝ) := by exact_mod_cast hM
  have he_lower : -(1 : ℝ) / 2 ≤ e := by
    have hneg := neg_abs_le e
    have hεle : 8 * (Gamma : ℝ) / (M : ℝ) ≤ (1 : ℝ) / 2 := by
      apply (div_le_iff₀ hMReal).2
      have hsmallReal : 16 * (Gamma : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hsmall
      nlinarith
    linarith
  have hf_lower : -(1 : ℝ) / 4 ≤ f := by
    have hneg := neg_abs_le f
    have hφle : 4 * (Gamma : ℝ) / (M : ℝ) ≤ (1 : ℝ) / 4 := by
      apply (div_le_iff₀ hMReal).2
      have hsmallReal : 16 * (Gamma : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hsmall
      nlinarith
    linarith
  have hepos : 0 < 1 + e := by linarith
  have hnonneg : 0 ≤ 1 + f := by linarith
  have hprod : 0 ≤ B * (1 + f) := mul_nonneg hB hnonneg
  have hfactorpos : 0 < 1 + B * (1 + f) := by linarith
  exact mul_pos hepos hfactorpos

/-- Cancelling a positive common factor `pv`: from `A (pv p₀) = A₀ (pv p)` follows
`A p₀ = A₀ p`. -/
theorem mckayWormaldLemma35_endpoint_product_cancel
    {A A₀ pv p₀ p : ℝ}
    (hmain : A * (pv * p₀) = A₀ * (pv * p))
    (hpv : 0 < pv) :
    A * p₀ = A₀ * p := by
  apply (mul_left_cancel₀ (ne_of_gt hpv))
  calc
    pv * (A * p₀) = A * (pv * p₀) := by ring
    _ = A₀ * (pv * p) := hmain
    _ = pv * (A₀ * p) := by ring

/-- If `N₀ / N = A₀ C₀ / (A C)` and `A p₀ = A₀ p`, then `N₀ / N = p₀ / p · (1 + (C₀ / C - 1))`,
i.e. the relative error is `C₀ / C - 1`. -/
theorem mckayWormaldLemma35_signedCorrection_ratio
    {N₀ N A₀ A p₀ p C₀ C : ℝ}
    (hfactor : N₀ / N = (A₀ * C₀) / (A * C))
    (hrel : A * p₀ = A₀ * p)
    (hA : 0 < A) (hp : 0 < p) (hC : 0 < C) :
    N₀ / N = p₀ / p * (1 + (C₀ / C - 1)) := by
  rw [hfactor]
  field_simp [ne_of_gt hA, ne_of_gt hp, ne_of_gt hC]
  rw [hrel]
  ring

end
end
end Games.FeigeKilian
