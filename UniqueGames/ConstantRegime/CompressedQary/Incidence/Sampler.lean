import UniqueGames.ConstantRegime.CompressedQary.Core.AffineFiberCover
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.Outer
import UniqueGames.ConstantRegime.CompressedQary.Quotient.CompatibleEdgeMass
import Games.Unique.ConstraintList

/-!
# Affine-projection incidence quotient sampler

This file implements the corrected incidence-sampler skeleton.

For an affine projection outer instance, a compressed edge is attached to one outer incidence
`(u,k)` and one right-side quotient patch `P : F_q^b -> F_q^r`.  The right local view uses `P`;
the left local view uses the pullback quotient `P ∘ π_{u,k}`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

open scoped BigOperators

/-- Left compressed vertices for the incidence sampler. -/
abbrev AffineProjectionIncidenceLeftVertex
    {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D) (r : ℕ) :=
  G.U × Fin D × QuotientPatch q G.b r

/-- Right compressed vertices for the incidence sampler. -/
abbrev AffineProjectionIncidenceRightVertex
    {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D) (r : ℕ) :=
  G.V × QuotientPatch q G.b r

/-- Bipartite vertex type of the incidence sampler, encoded as a sum. -/
abbrev AffineProjectionIncidenceVertex
    {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D) (r : ℕ) :=
  AffineProjectionIncidenceLeftVertex G r ⊕ AffineProjectionIncidenceRightVertex G r

/-- Local table labels on the small quotient space. -/
abbrev AffineProjectionIncidenceTableLabel (q r : ℕ) [NeZero q] :=
  SmallQuery q r → ZMod q

/-- A compressed incidence edge before choosing the final local table permutation. -/
structure AffineProjectionIncidenceCompressedEdge
    {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D) (r : ℕ) where
  u : G.U
  k : Fin D
  P : QuotientPatch q G.b r
  noise : SmallQuery q r

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Product representation of incidence compressed edges. -/
def equivProd :
    AffineProjectionIncidenceCompressedEdge G r ≃
      (G.U × Fin D × QuotientPatch q G.b r × SmallQuery q r) where
  toFun e := (e.u, e.k, e.P, e.noise)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv e := by
    cases e
    rfl
  right_inv p := by
    cases p with
    | mk u rest =>
        cases rest with
        | mk k rest =>
            cases rest
            rfl

instance instFintype :
    Fintype (AffineProjectionIncidenceCompressedEdge G r) :=
  Fintype.ofEquiv _ equivProd.symm

/-- Source compressed vertex `(u,k,P)`. -/
def leftVertex (e : AffineProjectionIncidenceCompressedEdge G r) :
    AffineProjectionIncidenceVertex G r :=
  Sum.inl (e.u, e.k, e.P)

/-- Target compressed vertex `(edgeVertex u k, P)`. -/
def rightVertex (e : AffineProjectionIncidenceCompressedEdge G r) :
    AffineProjectionIncidenceVertex G r :=
  Sum.inr (G.edgeVertex e.u e.k, e.P)

/-- Left quotient obtained by pulling the right quotient through the affine projection. -/
def leftQuotient (e : AffineProjectionIncidenceCompressedEdge G r) :
    QuotientPatch q G.a r where
  data := e.P.data.comp (G.proj e.u e.k).toMap
  surj := by
    intro y
    rcases e.P.surj y with ⟨rightLabel, hright⟩
    rcases (G.proj e.u e.k).surjective rightLabel with ⟨leftLabel, hleft⟩
    refine ⟨leftLabel, ?_⟩
    rw [AffineMapData.comp_eval]
    change e.P.eval ((G.proj e.u e.k).toMap.eval leftLabel) = y
    rw [hleft]
    exact hright

/-- Right quotient of an incidence edge. -/
def rightQuotient (e : AffineProjectionIncidenceCompressedEdge G r) :
    QuotientPatch q G.b r :=
  e.P

@[simp]
theorem leftQuotient_eval
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (x : AffineLabelSpace q G.a) :
    e.leftQuotient.eval x = e.P.eval ((G.proj e.u e.k).eval x) := by
  change (e.P.data.comp (G.proj e.u e.k).toMap).eval x =
    e.P.data.eval ((G.proj e.u e.k).toMap.eval x)
  exact AffineMapData.comp_eval e.P.data (G.proj e.u e.k).toMap x

/--
Honest outer satisfaction makes the left and right quotient labels agree on the incidence edge.
-/
theorem honest_left_right_quotient_labels_eq
    (e : AffineProjectionIncidenceCompressedEdge G r)
    {leftLabel : AffineLabelSpace q G.a} {rightLabel : AffineLabelSpace q G.b}
    (hEdge : (G.proj e.u e.k).eval leftLabel = rightLabel) :
    e.leftQuotient.eval leftLabel = e.P.eval rightLabel := by
  rw [leftQuotient_eval, hEdge]

/-- Label fiber cut out by a decoded small quotient label on the left local view. -/
def compatibleFiber
    (e : AffineProjectionIncidenceCompressedEdge G r) (a : SmallLabelSpace q r) :
    Finset (AffineLabelSpace q G.a) :=
  e.leftQuotient.fiberFinset a

@[simp]
theorem mem_compatibleFiber_iff
    (e : AffineProjectionIncidenceCompressedEdge G r) (a : SmallLabelSpace q r)
    (lam : AffineLabelSpace q G.a) :
    lam ∈ e.compatibleFiber a ↔ e.leftQuotient.eval lam = a := by
  simp [compatibleFiber]

/-- Exact density of the incidence-compatible left-label fiber. -/
theorem compatibleFiber_density
    (e : AffineProjectionIncidenceCompressedEdge G r) (a : SmallLabelSpace q r) :
    ((e.compatibleFiber a).card : ℝ) /
        (Fintype.card (AffineLabelSpace q G.a) : ℝ) =
      1 / (Fintype.card (SmallLabelSpace q r) : ℝ) := by
  simpa [compatibleFiber] using e.leftQuotient.fiberFinset_density a

/-- Lower-bound form of `compatibleFiber_density`, convenient for dense-set cover inputs. -/
theorem compatibleFiber_density_ge
    (e : AffineProjectionIncidenceCompressedEdge G r) (a : SmallLabelSpace q r)
    {p : ℝ}
    (hp : p ≤ 1 / (Fintype.card (SmallLabelSpace q r) : ℝ)) :
    p ≤
      ((e.compatibleFiber a).card : ℝ) /
        (Fintype.card (AffineLabelSpace q G.a) : ℝ) := by
  rw [compatibleFiber_density]
  exact hp

/--
If a listed left label hits an incidence fiber, then its projected right label is in the induced
right list and has the decoded quotient value.
-/
theorem compatibleFiber_hit_projected_right_label_mem
    (LU : G.U → Finset (AffineLabelSpace q G.a))
    {e : AffineProjectionIncidenceCompressedEdge G r}
    {a : SmallLabelSpace q r} {lam : AffineLabelSpace q G.a}
    (hlam : lam ∈ LU e.u)
    (hfiber : lam ∈ e.compatibleFiber a) :
    ∃ lamV ∈ G.rightListsFromLeft LU (G.edgeVertex e.u e.k),
      (G.proj e.u e.k).eval lam = lamV ∧ e.P.eval lamV = a := by
  classical
  refine ⟨(G.proj e.u e.k).eval lam, ?_, rfl, ?_⟩
  · unfold AffineProjectionOuter.rightListsFromLeft
    rw [Finset.mem_biUnion]
    refine ⟨(e.u, e.k), ?_, ?_⟩
    · rw [G.mem_rightIncidences_iff]
    · exact Finset.mem_image.mpr ⟨lam, hlam, rfl⟩
  · rw [mem_compatibleFiber_iff] at hfiber
    simpa [leftQuotient_eval] using hfiber

/--
In particular, a listed left-label fiber hit makes the underlying outer incidence list-satisfied
after propagating left lists to right lists.
-/
theorem compatibleFiber_hit_implies_outer_list_satisfied
    (LU : G.U → Finset (AffineLabelSpace q G.a))
    {e : AffineProjectionIncidenceCompressedEdge G r}
    {a : SmallLabelSpace q r} {lam : AffineLabelSpace q G.a}
    (hlam : lam ∈ LU e.u)
    (hfiber : lam ∈ e.compatibleFiber a) :
    G.listSatisfied LU (G.rightListsFromLeft LU) e.u e.k := by
  rcases compatibleFiber_hit_projected_right_label_mem
      (G := G) LU hlam hfiber with
    ⟨lamV, hlamV, hmap, _hquot⟩
  exact ⟨lam, hlam, lamV, hlamV, hmap⟩

/--
Incidence-fiber specialization of the generic root-wise compatible-edge cover.

For each outer left root `u`, this produces a bounded list of left labels covering all but
additive `η` of the compatible incidence mass.
-/
theorem exists_leftLists_with_compatibleMass_le_eta_add_explainedMass
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (Compatible : AffineProjectionIncidenceCompressedEdge G r → Prop)
    [DecidablePred Compatible]
    (decoded : AffineProjectionIncidenceCompressedEdge G r → SmallLabelSpace q r)
    {η : ℝ} (hη0 : 0 < η)
    (hmass_le_one :
      CompatibleEdgeMass.weightedMass w Compatible ≤ 1) :
    ∃ LU : G.U → Finset (AffineLabelSpace q G.a),
      (∀ u : G.U, ((LU u).card : ℝ) ≤ (quotientFiberCoverListSize q r η : ℝ)) ∧
        CompatibleEdgeMass.weightedMass w Compatible ≤
          η + CompatibleEdgeMass.weightedMass w
            (CompatibleEdgeMass.explainedCompatibleByRootLists
              (fun e : AffineProjectionIncidenceCompressedEdge G r => e.u)
              Compatible
              (fun e => e.compatibleFiber (decoded e))
              LU) := by
  classical
  let p : ℝ := 1 / (Fintype.card (SmallLabelSpace q r) : ℝ)
  have hsmall_pos_nat : 0 < Fintype.card (SmallLabelSpace q r) :=
    Fintype.card_pos_iff.mpr inferInstance
  have hsmall_pos : 0 < (Fintype.card (SmallLabelSpace q r) : ℝ) := by
    exact_mod_cast hsmall_pos_nat
  have hp0 : 0 < p := by
    dsimp [p]
    exact one_div_pos.mpr hsmall_pos
  have hp1 : p ≤ 1 := by
    dsimp [p]
    have hsmall_ge_one : (1 : ℝ) ≤ Fintype.card (SmallLabelSpace q r) := by
      exact_mod_cast (Nat.succ_le_of_lt hsmall_pos_nat)
    rw [div_le_iff₀ hsmall_pos]
    nlinarith
  have hdense :
      ∀ e : AffineProjectionIncidenceCompressedEdge G r,
        Compatible e →
          p ≤
            ((e.compatibleFiber (decoded e)).card : ℝ) /
              (Fintype.card (AffineLabelSpace q G.a) : ℝ) := by
    intro e _hcompat
    exact e.compatibleFiber_density_ge (decoded e) (le_rfl : p ≤ p)
  rcases CompatibleEdgeMass.exists_rootLists_with_compatibleMass_le_eta_add_explainedMass
      (root := fun e : AffineProjectionIncidenceCompressedEdge G r => e.u)
      (w := w)
      (Compatible := Compatible)
      (C := fun e => e.compatibleFiber (decoded e))
      (p := p) (η := η)
      hp0 hp1 hη0 hmass_le_one hdense with
    ⟨LU, hLUcard, hmass⟩
  refine ⟨LU, ?_, hmass⟩
  intro u
  simpa [p, quotientFiberCoverListSize] using hLUcard u

/--
The compressed incidence weights have marginal dominated by the uniform outer incidence
distribution.  This is the explicit sampler condition needed to compare explained compressed
mass with outer list value.
-/
def IncidenceMarginalDominated
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal) : Prop :=
  ∀ (P : G.U → Fin D → Prop) [∀ u k, Decidable (P u k)],
    CompatibleEdgeMass.weightedMass w
        (fun e : AffineProjectionIncidenceCompressedEdge G r => P e.u e.k) ≤
      Probability.avg (fun uk : G.U × Fin D => if P uk.1 uk.2 then (1 : ℝ) else 0)

/-- Canonical uniform weights on incidence compressed edges. -/
def uniformWeight (_e : AffineProjectionIncidenceCompressedEdge G r) : NNReal :=
  ⟨((Fintype.card (AffineProjectionIncidenceCompressedEdge G r) : ℝ)⁻¹), by positivity⟩

/-- Under canonical uniform weights, weighted mass is the uniform average on compressed edges. -/
theorem uniformWeight_weightedMass_eq_avg
    (P : AffineProjectionIncidenceCompressedEdge G r → Prop) [DecidablePred P] :
    CompatibleEdgeMass.weightedMass (uniformWeight (G := G) (r := r)) P =
      Probability.avg (fun e : AffineProjectionIncidenceCompressedEdge G r =>
        if P e then (1 : ℝ) else 0) := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue uniformWeight Probability.avg
  have hleft :
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (((Fintype.card (AffineProjectionIncidenceCompressedEdge G r) : ℝ)⁻¹) : ℝ) *
            (if P e then (1 : ℝ) else 0)) =
        (((Finset.univ : Finset (AffineProjectionIncidenceCompressedEdge G r)).filter P).card :
            ℝ) *
          (Fintype.card (AffineProjectionIncidenceCompressedEdge G r) : ℝ)⁻¹ := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hright :
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          if P e then (1 : ℝ) else 0) /
          (Fintype.card (AffineProjectionIncidenceCompressedEdge G r) : ℝ) =
        (((Finset.univ : Finset (AffineProjectionIncidenceCompressedEdge G r)).filter P).card :
            ℝ) *
          (Fintype.card (AffineProjectionIncidenceCompressedEdge G r) : ℝ)⁻¹ := by
    simp [div_eq_mul_inv]
  change (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (((Fintype.card (AffineProjectionIncidenceCompressedEdge G r) : ℝ)⁻¹) : ℝ) *
            (if P e then (1 : ℝ) else 0)) =
        (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          if P e then (1 : ℝ) else 0) /
          (Fintype.card (AffineProjectionIncidenceCompressedEdge G r) : ℝ)
  rw [hleft, hright]

/-- Product representation that separates outer incidences from quotient/noise choices. -/
def incidenceOuterNoiseEquiv :
    AffineProjectionIncidenceCompressedEdge G r ≃
      (G.U × Fin D) × (QuotientPatch q G.b r × SmallQuery q r) where
  toFun e := ((e.u, e.k), (e.P, e.noise))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv e := by
    cases e
    rfl
  right_inv p := by
    cases p with
    | mk uk pn =>
        cases uk
        cases pn
        rfl

/-- Averaging over an unused nonempty product coordinate does not change a finite average. -/
theorem avg_prod_ignore_right {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (f : α → ℝ) :
    Probability.avg (fun p : α × β => f p.1) = Probability.avg f := by
  by_cases hα : Nonempty α
  · let := hα
    have hα0 : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hβ0 : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold Probability.avg
    rw [Fintype.sum_prod_type]
    simp [Fintype.card_prod, Finset.sum_const, nsmul_eq_mul]
    have hsum :
        (∑ x : α, (Fintype.card β : ℝ) * f x) =
          (Fintype.card β : ℝ) * ∑ x : α, f x := by
      exact (Finset.mul_sum (s := (Finset.univ : Finset α))
        (f := fun x => f x) (a := (Fintype.card β : ℝ))).symm
    rw [hsum]
    field_simp [hα0, hβ0]
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp [Probability.avg]

/-- Uniform compressed-edge averaging induces uniform averaging on the outer incidence marginal. -/
theorem incidence_avg_eq_outer_avg
    [Nonempty (QuotientPatch q G.b r)]
    (P : G.U → Fin D → Prop) [∀ u k, Decidable (P u k)] :
    Probability.avg (fun e : AffineProjectionIncidenceCompressedEdge G r =>
        if P e.u e.k then (1 : ℝ) else 0) =
      Probability.avg (fun uk : G.U × Fin D => if P uk.1 uk.2 then (1 : ℝ) else 0) := by
  classical
  have hEquiv :=
    avg_equiv
      (e := incidenceOuterNoiseEquiv (G := G) (r := r))
      (f := fun e : AffineProjectionIncidenceCompressedEdge G r =>
        if P e.u e.k then (1 : ℝ) else 0)
      (g := fun p : (G.U × Fin D) × (QuotientPatch q G.b r × SmallQuery q r) =>
        if P p.1.1 p.1.2 then (1 : ℝ) else 0)
      (by intro e; rfl)
  rw [hEquiv]
  exact avg_prod_ignore_right
    (fun uk : G.U × Fin D => if P uk.1 uk.2 then (1 : ℝ) else 0)

/-- Exact outer-incidence marginal for canonical uniform incidence weights. -/
theorem uniformWeight_incidenceMarginal_eq_outerUniform
    [Nonempty (QuotientPatch q G.b r)]
    (P : G.U → Fin D → Prop) [∀ u k, Decidable (P u k)] :
    CompatibleEdgeMass.weightedMass (uniformWeight (G := G) (r := r))
        (fun e : AffineProjectionIncidenceCompressedEdge G r => P e.u e.k) =
      Probability.avg (fun uk : G.U × Fin D => if P uk.1 uk.2 then (1 : ℝ) else 0) := by
  rw [uniformWeight_weightedMass_eq_avg]
  exact incidence_avg_eq_outer_avg (G := G) (r := r) P

/-- Canonical uniform incidence weights satisfy the marginal-domination hypothesis exactly. -/
theorem uniformWeight_incidenceMarginalDominated
    [Nonempty (QuotientPatch q G.b r)] :
    IncidenceMarginalDominated (G := G) (r := r) (uniformWeight (G := G) (r := r)) := by
  intro P _inst
  exact le_of_eq (uniformWeight_incidenceMarginal_eq_outerUniform (G := G) (r := r) P)

/--
If every explained compressed edge makes its underlying outer incidence list-satisfied, and the
compressed incidence marginal is dominated by the outer incidence distribution, then explained
compressed mass is bounded by the affine-projection outer list value.
-/
theorem explainedCompatibleMass_le_outerListValue_incidence
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (LU : G.U → Finset (AffineLabelSpace q G.a))
    (Explained : AffineProjectionIncidenceCompressedEdge G r → Prop)
    [DecidablePred Explained]
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w)
    (hpoint :
      ∀ e : AffineProjectionIncidenceCompressedEdge G r,
        Explained e → G.listSatisfied LU (G.rightListsFromLeft LU) e.u e.k) :
    CompatibleEdgeMass.weightedMass w Explained ≤
      G.listValue LU (G.rightListsFromLeft LU) := by
  classical
  let Sat : AffineProjectionIncidenceCompressedEdge G r → Prop :=
    fun e => G.listSatisfied LU (G.rightListsFromLeft LU) e.u e.k
  have hmono :
      CompatibleEdgeMass.weightedMass w Explained ≤
        CompatibleEdgeMass.weightedMass w Sat := by
    unfold CompatibleEdgeMass.weightedMass
    apply CompatibleEdgeMass.weightedValue_le_of_pointwise
    intro e
    by_cases hexpl : Explained e
    · have hsat : Sat e := hpoint e hexpl
      simp [Sat, hexpl, hsat]
    · by_cases hsat : Sat e
      · simp [Sat, hexpl, hsat]
      · simp [Sat, hexpl, hsat]
  have hdom :
      CompatibleEdgeMass.weightedMass w Sat ≤
        Probability.avg (fun uk : G.U × Fin D =>
          if G.listSatisfied LU (G.rightListsFromLeft LU) uk.1 uk.2 then (1 : ℝ) else 0) := by
    simpa [Sat] using
      hmarg (fun u k => G.listSatisfied LU (G.rightListsFromLeft LU) u k)
  exact le_trans hmono (by simpa [AffineProjectionOuter.listValue] using hdom)

/-- Cardinality of left compressed vertices. -/
theorem leftVertex_card :
    Fintype.card (AffineProjectionIncidenceLeftVertex G r) =
      Fintype.card G.U * D * Fintype.card (QuotientPatch q G.b r) := by
  change Fintype.card (G.U × Fin D × QuotientPatch q G.b r) =
    Fintype.card G.U * D * Fintype.card (QuotientPatch q G.b r)
  simp [Fintype.card_prod, Nat.mul_assoc]

/-- Cardinality of right compressed vertices. -/
theorem rightVertex_card :
    Fintype.card (AffineProjectionIncidenceRightVertex G r) =
      Fintype.card G.V * Fintype.card (QuotientPatch q G.b r) := by
  change Fintype.card (G.V × QuotientPatch q G.b r) =
    Fintype.card G.V * Fintype.card (QuotientPatch q G.b r)
  rw [Fintype.card_prod]

/-- Cardinality of incidence compressed edges. -/
theorem card :
    Fintype.card (AffineProjectionIncidenceCompressedEdge G r) =
      Fintype.card G.U * D * Fintype.card (QuotientPatch q G.b r) * q ^ (q ^ r) := by
  rw [Fintype.card_congr (equivProd (G := G) (r := r))]
  simp [Fintype.card_prod, SmallQuery, SmallLabelSpace, ZMod.card, Nat.mul_assoc]

/-- Polynomial-form upper bound for incidence compressed edges. -/
theorem card_le_polynomial :
    Fintype.card (AffineProjectionIncidenceCompressedEdge G r) ≤
      Fintype.card G.U * D * (q ^ r * (q ^ G.b) ^ r) * q ^ (q ^ r) := by
  rw [card]
  exact Nat.mul_le_mul_right _ <|
    Nat.mul_le_mul_left _ (QuotientPatch.card_le_polynomial q G.b r)

end AffineProjectionIncidenceCompressedEdge

/-- Incidence compressed Unique Games skeleton with a supplied local table constraint. -/
def affineProjectionIncidenceCompressedUG
    {q D r : ℕ} [NeZero q] (G : AffineProjectionOuter q D)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (tableMap :
      AffineProjectionIncidenceCompressedEdge G r →
        AffineProjectionIncidenceTableLabel q r → AffineProjectionIncidenceTableLabel q r) :
    Games.Unique.UG (AffineProjectionIncidenceVertex G r)
      (AffineProjectionIncidenceTableLabel q r)
      (AffineProjectionIncidenceCompressedEdge G r) where
  src := AffineProjectionIncidenceCompressedEdge.leftVertex
  tgt := AffineProjectionIncidenceCompressedEdge.rightVertex
  π := tableMap
  w := w

@[simp]
theorem incidenceTableLabel_card (q r : ℕ) [NeZero q] :
    Fintype.card (AffineProjectionIncidenceTableLabel q r) = q ^ (q ^ (q ^ r)) := by
  exact quotientPatchLocalTable_card q r

end

end UniqueGames.ConstantRegime
