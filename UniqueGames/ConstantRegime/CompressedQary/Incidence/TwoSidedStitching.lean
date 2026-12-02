import UniqueGames.ConstantRegime.CompressedQary.Incidence.Soundness
import UniqueGames.ConstantRegime.CompressedQary.Local.PairDecoder
import UniqueGames.ConstantRegime.CompressedQary.Core.ProjectionStitching

/-!
# Two-sided stitching for affine-projection incidence pair decoders

This file instantiates the generic two-sided stitching theorem with the concrete explainer sets
coming from compatible decoded incidence edges.  The key finite fact is that fixing one decoded
small label cuts a `1 / |SmallLabelSpace q r|` fraction of left ordinary labels, and fixing the
corresponding projected right label costs another `1 / |AffineLabelSpace q G.b|`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Density of a single incidence explainer slice among full ordinary outer labelings. -/
def incidenceExplainerDensity
    (q r : ℕ) [NeZero q] {D : ℕ} (G : AffineProjectionOuter q D) : ℝ :=
  1 /
    ((Fintype.card (SmallLabelSpace q r) : ℝ) *
      (Fintype.card (AffineLabelSpace q G.b) : ℝ))

theorem incidenceExplainerDensity_pos
    (q r : ℕ) [NeZero q] {D : ℕ} (G : AffineProjectionOuter q D) :
    0 < incidenceExplainerDensity q r G := by
  dsimp [incidenceExplainerDensity]
  positivity

theorem incidenceExplainerDensity_le_one
    (q r : ℕ) [NeZero q] {D : ℕ} (G : AffineProjectionOuter q D) :
    incidenceExplainerDensity q r G ≤ 1 := by
  have hsmall_pos_nat : 0 < Fintype.card (SmallLabelSpace q r) :=
    Fintype.card_pos_iff.mpr inferInstance
  have hright_pos_nat : 0 < Fintype.card (AffineLabelSpace q G.b) :=
    Fintype.card_pos_iff.mpr inferInstance
  have hden_ge_one :
      (1 : ℝ) ≤
        (Fintype.card (SmallLabelSpace q r) : ℝ) *
          (Fintype.card (AffineLabelSpace q G.b) : ℝ) := by
    have hsmall : (1 : ℝ) ≤ Fintype.card (SmallLabelSpace q r) := by
      exact_mod_cast Nat.succ_le_of_lt hsmall_pos_nat
    have hright : (1 : ℝ) ≤ Fintype.card (AffineLabelSpace q G.b) := by
      exact_mod_cast Nat.succ_le_of_lt hright_pos_nat
    nlinarith [mul_le_mul hsmall hright (by positivity : (0 : ℝ) ≤ 1) (by positivity)]
  have hden_pos :
      0 <
        (Fintype.card (SmallLabelSpace q r) : ℝ) *
          (Fintype.card (AffineLabelSpace q G.b) : ℝ) := by
    positivity
  dsimp [incidenceExplainerDensity]
  rw [div_le_iff₀ hden_pos]
  nlinarith

/--
Complete ordinary labelings explaining one fixed decoded label on an incidence edge.

The left ordinary label must lie in the edge's compatible left fiber, and the right ordinary
label on the edge endpoint must be the projected left label.
-/
def ordinaryExplainerCore
    (e : AffineProjectionIncidenceCompressedEdge G r) (a : SmallLabelSpace q r) :
    Finset (OrdinaryOuterLabeling G) :=
  Finset.univ.filter fun Λ =>
    Λ.labU e.u ∈ e.compatibleFiber a ∧
      (G.proj e.u e.k).eval (Λ.labU e.u) =
        Λ.labV (G.edgeVertex e.u e.k)

/--
Concrete explainer set for a pair-list decoder: a full ordinary labeling explains `e` when some
decoded compatible local label is realized by its left fiber and projected right label.
-/
def ordinaryExplainerSet_of_pairDecoder
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    (e : AffineProjectionIncidenceCompressedEdge G r) :
    Finset (OrdinaryOuterLabeling G) :=
  Finset.univ.filter fun Λ =>
    ∃ a : SmallLabelSpace q r,
      a ∈ Dloc.decode (ℓ (left e)) ∧
        Dloc.theta e a ∈ Dloc.decode (ℓ (right e)) ∧
          Λ.labU e.u ∈ e.compatibleFiber a ∧
            (G.proj e.u e.k).eval (Λ.labU e.u) =
              Λ.labV (G.edgeVertex e.u e.k)

def functionAtRestEquiv (α β : Type*) [DecidableEq α] (a : α) :
    (α → β) ≃ β × ({x : α // x ≠ a} → β) where
  toFun f := (f a, fun x => f x.1)
  invFun p := fun x => if h : x = a then p.1 else p.2 ⟨x, h⟩
  left_inv f := by
    ext x
    by_cases hx : x = a <;> simp [hx]
  right_inv p := by
    cases p with
    | mk b rest =>
        ext x
        · simp
        · simp [x.2]

noncomputable def ordinaryOuterLabelingSplitEquiv
    (G : AffineProjectionOuter q D) (u : G.U) (v : G.V) :
    OrdinaryOuterLabeling G ≃
      (AffineLabelSpace q G.a ×
        ({u' : G.U // u' ≠ u} → AffineLabelSpace q G.a)) ×
        (AffineLabelSpace q G.b ×
          ({v' : G.V // v' ≠ v} → AffineLabelSpace q G.b)) := by
  classical
  exact (OrdinaryOuterLabeling.equivProd G).trans <|
    Equiv.prodCongr
      (functionAtRestEquiv G.U (AffineLabelSpace q G.a) u)
      (functionAtRestEquiv G.V (AffineLabelSpace q G.b) v)

noncomputable def ordinaryOuterLabelingCoreSubtypeEquiv
    (G : AffineProjectionOuter q D) (u : G.U) (v : G.V)
    (fiber : Finset (AffineLabelSpace q G.a))
    (φ : AffineLabelSpace q G.a → AffineLabelSpace q G.b) :
    {Λ : OrdinaryOuterLabeling G // Λ.labU u ∈ fiber ∧ φ (Λ.labU u) = Λ.labV v} ≃
      {x : AffineLabelSpace q G.a // x ∈ fiber} ×
        ({u' : G.U // u' ≠ u} → AffineLabelSpace q G.a) ×
          ({v' : G.V // v' ≠ v} → AffineLabelSpace q G.b) := by
  classical
  exact {
  toFun Λ :=
    (⟨Λ.1.labU u, Λ.2.1⟩,
      fun u' => Λ.1.labU u'.1,
      fun v' => Λ.1.labV v'.1)
  invFun p :=
    ⟨
      { labU := fun u' => if h : u' = u then p.1.1 else p.2.1 ⟨u', h⟩
        labV := fun v' => if h : v' = v then φ p.1.1 else p.2.2 ⟨v', h⟩ },
      by
        constructor
        · simp
        · simp
    ⟩
  left_inv Λ := by
    apply Subtype.ext
    cases Λ with
    | mk Λ hΛ =>
      cases Λ with
      | mk labU labV =>
        dsimp
        congr
        · funext x
          by_cases hx : x = u <;> simp [hx]
        · funext x
          by_cases hx : x = v
          · subst hx
            rw [ite_eq_left rfl]
            exact hΛ.2
          · simp [hx]
  right_inv p := by
    cases p with
    | mk x rest =>
      cases rest with
      | mk restU restV =>
        apply Prod.ext
        · apply Subtype.ext
          simp
        · apply Prod.ext
          · funext y
            have hy : ¬ y.1 = u := y.2
            simp [hy]
          · funext y
            have hy : ¬ y.1 = v := y.2
            simp [hy]
  }

/--
Finite counting for ordinary outer labelings with one left coordinate in `fiber` and the
corresponding right coordinate forced by that left coordinate.
-/
theorem ordinaryOuterLabeling_core_density
    (u : G.U) (v : G.V)
    (fiber : Finset (AffineLabelSpace q G.a))
    (φ : AffineLabelSpace q G.a → AffineLabelSpace q G.b) :
    (((Finset.univ : Finset (OrdinaryOuterLabeling G)).filter
        (fun Λ => Λ.labU u ∈ fiber ∧ φ (Λ.labU u) = Λ.labV v)).card : ℝ) /
        (Fintype.card (OrdinaryOuterLabeling G) : ℝ) =
      (fiber.card : ℝ) /
        ((Fintype.card (AffineLabelSpace q G.a) : ℝ) *
          (Fintype.card (AffineLabelSpace q G.b) : ℝ)) := by
  classical
  let RestU := {u' : G.U // u' ≠ u} → AffineLabelSpace q G.a
  let RestV := {v' : G.V // v' ≠ v} → AffineLabelSpace q G.b
  have hfilter :
      ((Finset.univ : Finset (OrdinaryOuterLabeling G)).filter
          (fun Λ => Λ.labU u ∈ fiber ∧ φ (Λ.labU u) = Λ.labV v)).card =
        Fintype.card
          {Λ : OrdinaryOuterLabeling G //
            Λ.labU u ∈ fiber ∧ φ (Λ.labU u) = Λ.labV v} := by
    symm
    simpa using
      (Fintype.card_subtype
        (p := fun Λ : OrdinaryOuterLabeling G =>
          Λ.labU u ∈ fiber ∧ φ (Λ.labU u) = Λ.labV v))
  have hcore :
      Fintype.card
          {Λ : OrdinaryOuterLabeling G //
            Λ.labU u ∈ fiber ∧ φ (Λ.labU u) = Λ.labV v} =
        fiber.card * Fintype.card RestU * Fintype.card RestV := by
    rw [Fintype.card_congr
      (ordinaryOuterLabelingCoreSubtypeEquiv (G := G) u v fiber φ)]
    simp [RestU, RestV, Fintype.card_prod, Nat.mul_assoc]
  have htotal :
      Fintype.card (OrdinaryOuterLabeling G) =
        Fintype.card (AffineLabelSpace q G.a) * Fintype.card RestU *
          (Fintype.card (AffineLabelSpace q G.b) * Fintype.card RestV) := by
    rw [Fintype.card_congr (ordinaryOuterLabelingSplitEquiv (G := G) u v)]
    simp [RestU, RestV, Fintype.card_prod, Nat.mul_assoc]
  have hSigmaU_ne : (Fintype.card (AffineLabelSpace q G.a) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hSigmaV_ne : (Fintype.card (AffineLabelSpace q G.b) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hRestU_ne : (Fintype.card RestU : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hRestV_ne : (Fintype.card RestV : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [hfilter, hcore, htotal]
  simp only [Nat.cast_mul]
  field_simp [hSigmaU_ne, hSigmaV_ne, hRestU_ne, hRestV_ne]

theorem ordinaryExplainerCore_density
    (e : AffineProjectionIncidenceCompressedEdge G r) (a : SmallLabelSpace q r) :
    ((ordinaryExplainerCore (G := G) e a).card : ℝ) /
        (Fintype.card (OrdinaryOuterLabeling G) : ℝ) =
      incidenceExplainerDensity q r G := by
  classical
  have hcore := ordinaryOuterLabeling_core_density
    (G := G) e.u (G.edgeVertex e.u e.k) (e.compatibleFiber a)
    (fun x => (G.proj e.u e.k).eval x)
  have hfiber := e.compatibleFiber_density a
  have hsmall_ne : (Fintype.card (SmallLabelSpace q r) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hright_ne : (Fintype.card (AffineLabelSpace q G.b) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hleft_ne : (Fintype.card (AffineLabelSpace q G.a) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [ordinaryExplainerCore, hcore]
  dsimp [incidenceExplainerDensity]
  calc
    ((e.compatibleFiber a).card : ℝ) /
        ((Fintype.card (AffineLabelSpace q G.a) : ℝ) *
          (Fintype.card (AffineLabelSpace q G.b) : ℝ))
        =
      (((e.compatibleFiber a).card : ℝ) /
          (Fintype.card (AffineLabelSpace q G.a) : ℝ)) /
        (Fintype.card (AffineLabelSpace q G.b) : ℝ) := by
          field_simp [hleft_ne, hright_ne]
    _ = (1 / (Fintype.card (SmallLabelSpace q r) : ℝ)) /
        (Fintype.card (AffineLabelSpace q G.b) : ℝ) := by
          rw [hfiber]
    _ = 1 /
        ((Fintype.card (SmallLabelSpace q r) : ℝ) *
          (Fintype.card (AffineLabelSpace q G.b) : ℝ)) := by
          field_simp [hsmall_ne, hright_ne]

theorem ordinaryExplainerCore_subset_pairDecoderExplainer
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    {a : SmallLabelSpace q r}
    (ha_left : a ∈ Dloc.decode (ℓ (left e)))
    (ha_right : Dloc.theta e a ∈ Dloc.decode (ℓ (right e))) :
    ordinaryExplainerCore (G := G) e a ⊆
      ordinaryExplainerSet_of_pairDecoder (G := G) Dloc left right ℓ e := by
  classical
  intro Λ hΛ
  rw [ordinaryExplainerCore, Finset.mem_filter] at hΛ
  rw [ordinaryExplainerSet_of_pairDecoder, Finset.mem_filter]
  exact ⟨hΛ.1, a, ha_left, ha_right, hΛ.2.1, hΛ.2.2⟩

theorem ordinaryExplainerSet_of_pairDecoder_density
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (hcompat : Dloc.Compatible left right ℓ e) :
    incidenceExplainerDensity q r G ≤
      ((ordinaryExplainerSet_of_pairDecoder (G := G) Dloc left right ℓ e).card : ℝ) /
        (Fintype.card (OrdinaryOuterLabeling G) : ℝ) := by
  classical
  rcases hcompat with ⟨a, ha_left, ha_right⟩
  have hsubset := ordinaryExplainerCore_subset_pairDecoderExplainer
    (G := G) Dloc left right ℓ e ha_left ha_right
  have hcard_le_nat := Finset.card_le_card hsubset
  have hcard_le :
      ((ordinaryExplainerCore (G := G) e a).card : ℝ) ≤
        ((ordinaryExplainerSet_of_pairDecoder (G := G) Dloc left right ℓ e).card : ℝ) := by
    exact_mod_cast hcard_le_nat
  have hden_nonneg : 0 ≤ (Fintype.card (OrdinaryOuterLabeling G) : ℝ) := by
    positivity
  have hmono :
      ((ordinaryExplainerCore (G := G) e a).card : ℝ) /
          (Fintype.card (OrdinaryOuterLabeling G) : ℝ) ≤
        ((ordinaryExplainerSet_of_pairDecoder (G := G) Dloc left right ℓ e).card : ℝ) /
          (Fintype.card (OrdinaryOuterLabeling G) : ℝ) := by
    exact div_le_div_of_nonneg_right hcard_le hden_nonneg
  rw [ordinaryExplainerCore_density (G := G) e a] at hmono
  exact hmono

theorem ordinaryExplainerSet_of_pairDecoder_sound
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (Λ : OrdinaryOuterLabeling G)
    (hΛ : Λ ∈ ordinaryExplainerSet_of_pairDecoder (G := G) Dloc left right ℓ e) :
    (G.proj e.u e.k).eval (Λ.labU e.u) =
      Λ.labV (G.edgeVertex e.u e.k) := by
  classical
  rw [ordinaryExplainerSet_of_pairDecoder, Finset.mem_filter] at hΛ
  rcases hΛ.2 with ⟨a, _ha_left, _ha_right, _hfiber, hproj⟩
  exact hproj

/--
Concrete two-sided stitching for the uniform incidence sampler and a pair-list decoder.
-/
theorem incidencePairDecoder_twoSidedStitching
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    {η : ℝ}
    (hη0 : 0 < η)
    [Nonempty (QuotientPatch q G.b r)]
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)] :
    ∃ LU LV,
      (∀ u : G.U,
        (LU u).card ≤
          Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1) ∧
      (∀ v : G.V,
        (LV v).card ≤
          Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1) ∧
      Dloc.compatibleMass
        (uniformWeight (G := G) (r := r))
        left right ℓ
        ≤ η + G.listValue LU LV := by
  classical
  simpa [SmallLocalPairListDecoder.compatibleMass] using
    compatibleMass_le_eta_add_outerListValue_twoSided
      (G := G)
      (w := uniformWeight (G := G) (r := r))
      (root := fun e : AffineProjectionIncidenceCompressedEdge G r => e.u)
      (idx := fun e : AffineProjectionIncidenceCompressedEdge G r => e.k)
      (Compatible := Dloc.Compatible left right ℓ)
      (ExplainerSet := ordinaryExplainerSet_of_pairDecoder (G := G) Dloc left right ℓ)
      (p := incidenceExplainerDensity q r G)
      (η := η)
      (incidenceExplainerDensity_pos q r G)
      (incidenceExplainerDensity_le_one q r G)
      hη0
      uniformWeight_sum_eq_one
      (ordinaryExplainerSet_of_pairDecoder_density (G := G) Dloc left right ℓ)
      (ordinaryExplainerSet_of_pairDecoder_sound (G := G) Dloc left right ℓ)
      (by
        intro P _inst
        calc
          CompatibleEdgeMass.weightedMass (uniformWeight (G := G) (r := r))
              (fun e : AffineProjectionIncidenceCompressedEdge G r => P e.u e.k)
              ≤ Probability.avg (fun uk : G.U × Fin D =>
                  if P uk.1 uk.2 then (1 : ℝ) else 0) :=
            uniformWeight_incidenceMarginalDominated (G := G) (r := r) P
          _ = G.incidenceMass P := by
            unfold AffineProjectionOuter.incidenceMass
            congr
            funext uk
            by_cases hP : P uk.1 uk.2 <;> simp [hP])

/--
Soundness after two-sided stitching and ordinary outer soundness.
-/
theorem incidencePairDecoder_value_le_tau_eta_outerSound_twoSided
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    {η s : ℝ}
    (hη0 : 0 < η)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    [Nonempty (QuotientPatch q G.b r)]
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)] :
    Dloc.compressedValue
      (uniformWeight (G := G) (r := r))
      left right ℓ
      ≤
    Dloc.tau + (1 - Dloc.tau) *
      (η + ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s) := by
  classical
  let N : ℕ := Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1
  rcases incidencePairDecoder_twoSidedStitching (G := G) Dloc left right ℓ hη0 with
    ⟨LU, LV, hLU, hLV, hstitch⟩
  have hdecoder := Dloc.compressedValue_le_tau_add_compatibleDecodedMass
    (uniformWeight (G := G) (r := r)) uniformWeight_sum_eq_one left right ℓ
  have hstitchWeighted :
      CompatibleEdgeMass.weightedMass
        (uniformWeight (G := G) (r := r))
        (Dloc.Compatible left right ℓ)
        ≤ η + G.listValue LU LV := by
    simpa [SmallLocalPairListDecoder.compatibleMass] using hstitch
  exact compressedValue_le_tau_eta_outerSound_twoSided
    (G := G)
    (w := uniformWeight (G := G) (r := r))
    (localValue := fun e : AffineProjectionIncidenceCompressedEdge G r =>
      Dloc.localValue e (ℓ (left e)) (ℓ (right e)))
    (Compatible := Dloc.Compatible left right ℓ)
    (τ := Dloc.tau) (η := η) (s := s) (N := N)
    LU LV hLU hLV (le_of_lt Dloc.tau_lt_one) hdecoder (by simpa [N] using hstitchWeighted) hOuter

/-- Budget form of `incidencePairDecoder_value_le_tau_eta_outerSound_twoSided`. -/
theorem incidencePairDecoder_value_le_delta_twoSided_budget
    {Table Patch : Type*}
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    {η s δ : ℝ}
    (hη0 : 0 < η)
    (hτδ : Dloc.tau ≤ δ / 4)
    (hηδ : η ≤ δ / 4)
    (hs0 : 0 ≤ s)
    (houterBudget :
      ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤
        δ / 4)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    [Nonempty (QuotientPatch q G.b r)]
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)] :
    Dloc.compressedValue
      (uniformWeight (G := G) (r := r))
      left right ℓ ≤ δ := by
  have hvalue := incidencePairDecoder_value_le_tau_eta_outerSound_twoSided
    (G := G) Dloc left right ℓ hη0 hOuter
  have hinside_nonneg :
      0 ≤ η +
        ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s := by
    positivity
  have hcoef_le_one : 1 - Dloc.tau ≤ 1 := by
    linarith [Dloc.tau_nonneg]
  have hmul_le :
      (1 - Dloc.tau) *
          (η +
            ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s) ≤
        η + ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s := by
    exact mul_le_of_le_one_left hinside_nonneg hcoef_le_one
  nlinarith

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
