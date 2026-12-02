import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.Outer
import UniqueGames.ConstantRegime.CompressedQary.Quotient.CompatibleEdgeMass

/-!
# Two-sided projection-compatible quotient stitching

This file implements the corrected two-sided projection-compatible stitching layer.

The key point is that compatible compressed edges are hit by finite sets of whole ordinary outer
labelings.  Turning those global labelings into vertex-wise lists bounds both left and right list
sizes by the same number, avoiding the right-degree blowup of the left-only route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace CompatibleEdgeMass

lemma weightedMass_mono {E : Type*} [Fintype E]
    (w : E → NNReal) {P Q : E → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ e, P e → Q e) :
    weightedMass w P ≤ weightedMass w Q := by
  classical
  unfold weightedMass
  apply weightedValue_le_of_pointwise
  intro e
  by_cases hp : P e
  · have hq : Q e := hPQ e hp
    simp [hp, hq]
  · by_cases hq : Q e
    · simp [hp, hq]
    · simp [hp, hq]

lemma weightedMass_congr {E : Type*} [Fintype E]
    (w : E → NNReal) {P Q : E → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ e, P e ↔ Q e) :
    weightedMass w P = weightedMass w Q := by
  exact le_antisymm
    (weightedMass_mono w (fun e h => (hPQ e).1 h))
    (weightedMass_mono w (fun e h => (hPQ e).2 h))

lemma weightedMass_le_total {E : Type*} [Fintype E]
    (w : E → NNReal) (P : E → Prop) [DecidablePred P] :
    weightedMass w P ≤ ∑ e : E, (w e : ℝ) := by
  classical
  unfold weightedMass weightedValue
  apply Finset.sum_le_sum
  intro e _
  by_cases hp : P e
  · simp [hp]
  · simp [hp]

end CompatibleEdgeMass

namespace AffineProjectionOuter

variable {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D)

/-- Uniform outer-incidence mass of a predicate. -/
def incidenceMass
    (P : G.U → Fin D → Prop) : ℝ := by
  classical
  exact Probability.avg fun uk : G.U × Fin D => if P uk.1 uk.2 then (1 : ℝ) else 0

@[simp]
theorem incidenceMass_listSatisfied
    (LU : G.U → Finset (AffineLabelSpace q G.a))
    (LV : G.V → Finset (AffineLabelSpace q G.b)) :
    G.incidenceMass (fun u k => G.listSatisfied LU LV u k) = G.listValue LU LV := by
  simp [incidenceMass, listValue]

end AffineProjectionOuter

/-- A complete ordinary labeling of an affine-projection outer instance. -/
structure OrdinaryOuterLabeling {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D) where
  labU : G.LeftLabeling
  labV : G.RightLabeling
deriving DecidableEq

namespace OrdinaryOuterLabeling

variable {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D)

/-- Product representation of ordinary outer labelings. -/
def equivProd :
    OrdinaryOuterLabeling G ≃ G.LeftLabeling × G.RightLabeling where
  toFun Λ := (Λ.labU, Λ.labV)
  invFun p := ⟨p.1, p.2⟩
  left_inv Λ := by
    cases Λ
    rfl
  right_inv p := by
    cases p
    rfl

instance instFintype : Fintype (OrdinaryOuterLabeling G) := by
  classical
  exact Fintype.ofEquiv _ (equivProd G).symm

instance instNonempty : Nonempty (OrdinaryOuterLabeling G) :=
  ⟨⟨fun _ _ => 0, fun _ _ => 0⟩⟩

end OrdinaryOuterLabeling

variable {q D : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Left vertex lists induced by a finite set of whole ordinary outer labelings. -/
def listsFromGlobalLabelings_U
    (H : Finset (OrdinaryOuterLabeling G)) (u : G.U) :
    Finset (AffineLabelSpace q G.a) :=
  H.image fun Λ => Λ.labU u

/-- Right vertex lists induced by a finite set of whole ordinary outer labelings. -/
def listsFromGlobalLabelings_V
    (H : Finset (OrdinaryOuterLabeling G)) (v : G.V) :
    Finset (AffineLabelSpace q G.b) :=
  H.image fun Λ => Λ.labV v

theorem listsFromGlobalLabelings_U_card_le
    (H : Finset (OrdinaryOuterLabeling G)) (u : G.U) :
    (listsFromGlobalLabelings_U (G := G) H u).card ≤ H.card := by
  classical
  exact Finset.card_image_le

theorem listsFromGlobalLabelings_V_card_le
    (H : Finset (OrdinaryOuterLabeling G)) (v : G.V) :
    (listsFromGlobalLabelings_V (G := G) H v).card ≤ H.card := by
  classical
  exact Finset.card_image_le

/-- A compatible edge is explained by one of the selected global ordinary labelings. -/
def explainedByGlobalLabelings {EdgeC : Type*}
    (Compatible : EdgeC → Prop)
    (ExplainerSet : EdgeC → Finset (OrdinaryOuterLabeling G))
    (H : Finset (OrdinaryOuterLabeling G)) (e : EdgeC) : Prop :=
  Compatible e ∧ ∃ Λ ∈ H, Λ ∈ ExplainerSet e

instance instDecidablePred_explainedByGlobalLabelings {EdgeC : Type*}
    (Compatible : EdgeC → Prop) [DecidablePred Compatible]
    (ExplainerSet : EdgeC → Finset (OrdinaryOuterLabeling G))
    (H : Finset (OrdinaryOuterLabeling G)) :
    DecidablePred (explainedByGlobalLabelings (G := G) Compatible ExplainerSet H) := by
  classical
  infer_instance

theorem explainedByGlobalLabelings_iff_explainedCompatibleByList
    {EdgeC : Type*}
    (Compatible : EdgeC → Prop) [DecidablePred Compatible]
    (ExplainerSet : EdgeC → Finset (OrdinaryOuterLabeling G))
    (H : Finset (OrdinaryOuterLabeling G)) (e : EdgeC) :
    explainedByGlobalLabelings (G := G) Compatible ExplainerSet H e ↔
      CompatibleEdgeMass.explainedCompatibleByList Compatible ExplainerSet H e := by
  classical
  unfold explainedByGlobalLabelings CompatibleEdgeMass.explainedCompatibleByList
  constructor
  · rintro ⟨hcompat, Λ, hΛH, hΛExpl⟩
    refine ⟨hcompat, ?_⟩
    rw [Finset.not_disjoint_iff]
    exact ⟨Λ, hΛH, hΛExpl⟩
  · rintro ⟨hcompat, hnotdisj⟩
    rw [Finset.not_disjoint_iff] at hnotdisj
    rcases hnotdisj with ⟨Λ, hΛH, hΛExpl⟩
    exact ⟨hcompat, Λ, hΛH, hΛExpl⟩

/--
Greedy hitting by whole ordinary outer labelings.

Dense explainer sets for compatible compressed edges produce a bounded finite set `H` of full
outer labelings such that compatible mass is covered up to additive `η`.
-/
theorem exists_globalLabelings_with_compatibleMass_le_eta_add_explainedMass
    {EdgeC : Type*} [Fintype EdgeC]
    (w : EdgeC → NNReal)
    (Compatible : EdgeC → Prop) [DecidablePred Compatible]
    (ExplainerSet : EdgeC → Finset (OrdinaryOuterLabeling G))
    {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη0 : 0 < η)
    (hw : (∑ e : EdgeC, (w e : ℝ)) = 1)
    (hdense :
      ∀ e : EdgeC, Compatible e →
        p ≤ (ExplainerSet e).card / (Fintype.card (OrdinaryOuterLabeling G) : ℝ)) :
    ∃ H : Finset (OrdinaryOuterLabeling G),
      H.card ≤ Nat.ceil (1 / (p * η)) + 1 ∧
        CompatibleEdgeMass.weightedMass w Compatible ≤
          η + CompatibleEdgeMass.weightedMass w
            (explainedByGlobalLabelings (G := G) Compatible ExplainerSet H) := by
  classical
  rcases CompatibleEdgeMass.exists_list_explaining_most_compatibleEdges
      (Ω := OrdinaryOuterLabeling G) (E := EdgeC)
      w Compatible ExplainerSet hp0 hp1 hη0 hdense with
    ⟨H, hHcardReal, hcover⟩
  have hHcard : H.card ≤ Nat.ceil (1 / (p * η)) + 1 := by
    exact_mod_cast hHcardReal
  have hmass_le_one :
      CompatibleEdgeMass.weightedMass w Compatible ≤ 1 := by
    exact le_trans (CompatibleEdgeMass.weightedMass_le_total w Compatible) (le_of_eq hw)
  have hmass_add :
      CompatibleEdgeMass.weightedMass w Compatible ≤
        η + CompatibleEdgeMass.weightedMass w
          (CompatibleEdgeMass.explainedCompatibleByList Compatible ExplainerSet H) := by
    exact CompatibleEdgeMass.compatibleMass_le_eta_add_explainedMass_of_cover
      w Compatible
      (CompatibleEdgeMass.explainedCompatibleByList Compatible ExplainerSet H)
      (le_of_lt hη0) hmass_le_one hcover
  have hmass_eq :
      CompatibleEdgeMass.weightedMass w
          (CompatibleEdgeMass.explainedCompatibleByList Compatible ExplainerSet H) =
        CompatibleEdgeMass.weightedMass w
          (explainedByGlobalLabelings (G := G) Compatible ExplainerSet H) := by
    exact CompatibleEdgeMass.weightedMass_congr w
      (fun e => (explainedByGlobalLabelings_iff_explainedCompatibleByList
        (G := G) Compatible ExplainerSet H e).symm)
  refine ⟨H, hHcard, ?_⟩
  rwa [hmass_eq] at hmass_add

/--
If a global ordinary labeling explains an edge, then the vertex lists induced by the selected
global labelings list-satisfy the corresponding outer incidence.
-/
theorem explainedCompatibleEdge_listSatisfied
    {EdgeC : Type*}
    (root : EdgeC → G.U) (idx : EdgeC → Fin D)
    (ExplainerSet : EdgeC → Finset (OrdinaryOuterLabeling G))
    (hExplainerSound :
      ∀ e Λ, Λ ∈ ExplainerSet e →
        (G.proj (root e) (idx e)).eval (Λ.labU (root e)) =
          Λ.labV (G.edgeVertex (root e) (idx e)))
    (H : Finset (OrdinaryOuterLabeling G))
    {e : EdgeC} {Λ : OrdinaryOuterLabeling G}
    (hΛH : Λ ∈ H) (hΛExpl : Λ ∈ ExplainerSet e) :
    G.listSatisfied
      (listsFromGlobalLabelings_U (G := G) H)
      (listsFromGlobalLabelings_V (G := G) H)
      (root e) (idx e) := by
  classical
  refine ⟨Λ.labU (root e), ?_, Λ.labV (G.edgeVertex (root e) (idx e)), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨Λ, hΛH, rfl⟩
  · exact Finset.mem_image.mpr ⟨Λ, hΛH, rfl⟩
  · exact hExplainerSound e Λ hΛExpl

/--
Explained compatible mass is bounded by the outer list value of the lists induced by the selected
global labelings, assuming compressed-edge marginal domination by outer incidences.
-/
theorem explainedMass_le_outerListValue_from_globalLabelings
    {EdgeC : Type*} [Fintype EdgeC]
    (w : EdgeC → NNReal)
    (root : EdgeC → G.U) (idx : EdgeC → Fin D)
    (Compatible : EdgeC → Prop) [DecidablePred Compatible]
    (ExplainerSet : EdgeC → Finset (OrdinaryOuterLabeling G))
    (hExplainerSound :
      ∀ e Λ, Λ ∈ ExplainerSet e →
        (G.proj (root e) (idx e)).eval (Λ.labU (root e)) =
          Λ.labV (G.edgeVertex (root e) (idx e)))
    (H : Finset (OrdinaryOuterLabeling G))
    (hMarginal :
      ∀ (P : G.U → Fin D → Prop), [∀ u k, Decidable (P u k)] →
        CompatibleEdgeMass.weightedMass w (fun e => P (root e) (idx e)) ≤
          G.incidenceMass P) :
    CompatibleEdgeMass.weightedMass w
        (explainedByGlobalLabelings (G := G) Compatible ExplainerSet H) ≤
      G.listValue
        (listsFromGlobalLabelings_U (G := G) H)
        (listsFromGlobalLabelings_V (G := G) H) := by
  classical
  let LU := listsFromGlobalLabelings_U (G := G) H
  let LV := listsFromGlobalLabelings_V (G := G) H
  let Sat : G.U → Fin D → Prop := fun u k => G.listSatisfied LU LV u k
  have hpoint :
      ∀ e : EdgeC,
        explainedByGlobalLabelings (G := G) Compatible ExplainerSet H e →
          Sat (root e) (idx e) := by
    intro e hexpl
    rcases hexpl with ⟨_hcompat, Λ, hΛH, hΛExpl⟩
    exact explainedCompatibleEdge_listSatisfied
      (G := G) root idx ExplainerSet hExplainerSound H hΛH hΛExpl
  have hmono :
      CompatibleEdgeMass.weightedMass w
          (explainedByGlobalLabelings (G := G) Compatible ExplainerSet H) ≤
        CompatibleEdgeMass.weightedMass w (fun e => Sat (root e) (idx e)) :=
    CompatibleEdgeMass.weightedMass_mono w hpoint
  have hdom :
    CompatibleEdgeMass.weightedMass w (fun e => Sat (root e) (idx e)) ≤
        G.incidenceMass Sat :=
    hMarginal Sat
  have hinc :
      G.incidenceMass Sat = G.listValue LU LV := by
    simp [Sat, LU, LV]
  exact le_trans hmono (le_trans hdom (le_of_eq hinc))

/--
Two-sided stitching from dense global-labeling explainer sets.

The produced left and right lists have the same size bound because they come from whole ordinary
outer labelings, not from independently projecting left lists into each right vertex.
-/
theorem compatibleMass_le_eta_add_outerListValue_twoSided
    {EdgeC : Type*} [Fintype EdgeC]
    (w : EdgeC → NNReal)
    (root : EdgeC → G.U) (idx : EdgeC → Fin D)
    (Compatible : EdgeC → Prop) [DecidablePred Compatible]
    (ExplainerSet : EdgeC → Finset (OrdinaryOuterLabeling G))
    {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη0 : 0 < η)
    (hw : (∑ e : EdgeC, (w e : ℝ)) = 1)
    (hdense :
      ∀ e : EdgeC, Compatible e →
        p ≤ (ExplainerSet e).card / (Fintype.card (OrdinaryOuterLabeling G) : ℝ))
    (hExplainerSound :
      ∀ e Λ, Λ ∈ ExplainerSet e →
        (G.proj (root e) (idx e)).eval (Λ.labU (root e)) =
          Λ.labV (G.edgeVertex (root e) (idx e)))
    (hMarginal :
      ∀ (P : G.U → Fin D → Prop), [∀ u k, Decidable (P u k)] →
        CompatibleEdgeMass.weightedMass w (fun e => P (root e) (idx e)) ≤
          G.incidenceMass P) :
    ∃ LU LV,
      (∀ u : G.U, (LU u).card ≤ Nat.ceil (1 / (p * η)) + 1) ∧
      (∀ v : G.V, (LV v).card ≤ Nat.ceil (1 / (p * η)) + 1) ∧
        CompatibleEdgeMass.weightedMass w Compatible ≤ η + G.listValue LU LV := by
  classical
  rcases exists_globalLabelings_with_compatibleMass_le_eta_add_explainedMass
      (G := G) w Compatible ExplainerSet hp0 hp1 hη0 hw hdense with
    ⟨H, hHcard, hmass⟩
  let LU := listsFromGlobalLabelings_U (G := G) H
  let LV := listsFromGlobalLabelings_V (G := G) H
  have hLUcard :
      ∀ u : G.U, (LU u).card ≤ Nat.ceil (1 / (p * η)) + 1 := by
    intro u
    exact le_trans (listsFromGlobalLabelings_U_card_le (G := G) H u) hHcard
  have hLVcard :
      ∀ v : G.V, (LV v).card ≤ Nat.ceil (1 / (p * η)) + 1 := by
    intro v
    exact le_trans (listsFromGlobalLabelings_V_card_le (G := G) H v) hHcard
  have hexpl_le :
      CompatibleEdgeMass.weightedMass w
          (explainedByGlobalLabelings (G := G) Compatible ExplainerSet H) ≤
        G.listValue LU LV := by
    exact explainedMass_le_outerListValue_from_globalLabelings
      (G := G) w root idx Compatible ExplainerSet hExplainerSound H hMarginal
  refine ⟨LU, LV, hLUcard, hLVcard, ?_⟩
  nlinarith

/-- Substitute a two-sided compatible-mass stitching bound into a local decoder bound. -/
theorem compressedValue_le_tau_eta_outerListValue_twoSided
    {EdgeC : Type*} [Fintype EdgeC]
    (w : EdgeC → NNReal) (localValue : EdgeC → ℝ)
    (Compatible : EdgeC → Prop) [DecidablePred Compatible]
    {τ η outerListValue : ℝ}
    (hτ1 : τ ≤ 1)
    (hdecoder :
      CompatibleEdgeMass.weightedValue w localValue ≤
        τ + (1 - τ) * CompatibleEdgeMass.weightedMass w Compatible)
    (hstitch :
      CompatibleEdgeMass.weightedMass w Compatible ≤ η + outerListValue) :
    CompatibleEdgeMass.weightedValue w localValue ≤
      τ + (1 - τ) * (η + outerListValue) := by
  have hcoef : 0 ≤ 1 - τ := by linarith
  nlinarith

/--
Soundness consequence of two-sided stitching and ordinary affine-projection outer soundness.
-/
theorem compressedValue_le_tau_eta_outerSound_twoSided
    {EdgeC : Type*} [Fintype EdgeC]
    (w : EdgeC → NNReal) (localValue : EdgeC → ℝ)
    (Compatible : EdgeC → Prop) [DecidablePred Compatible]
    {τ η s : ℝ} {N : ℕ}
    (LU : G.U → Finset (AffineLabelSpace q G.a))
    (LV : G.V → Finset (AffineLabelSpace q G.b))
    (hLU : ∀ u : G.U, (LU u).card ≤ N)
    (hLV : ∀ v : G.V, (LV v).card ≤ N)
    (hτ1 : τ ≤ 1)
    (hdecoder :
      CompatibleEdgeMass.weightedValue w localValue ≤
        τ + (1 - τ) * CompatibleEdgeMass.weightedMass w Compatible)
    (hstitch :
      CompatibleEdgeMass.weightedMass w Compatible ≤ η + G.listValue LU LV)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    CompatibleEdgeMass.weightedValue w localValue ≤
      τ + (1 - τ) * (η + (N : ℝ) ^ 2 * s) := by
  have hbudget : (N : ℝ) * (N : ℝ) * s ≤ (N : ℝ) ^ 2 * s := by
    exact le_of_eq (by ring)
  have hlist : G.listValue LU LV ≤ (N : ℝ) ^ 2 * s := by
    exact (AffineProjectionOuter.ListSound.of_ordinarySound
      (G := G) N N hSound hbudget) LU LV hLU hLV
  have hstitch' :
      CompatibleEdgeMass.weightedMass w Compatible ≤ η + (N : ℝ) ^ 2 * s := by
    nlinarith
  exact compressedValue_le_tau_eta_outerListValue_twoSided
    w localValue Compatible hτ1 hdecoder hstitch'

/--
Abstract interface for the remaining sampler-specific theorem: dense compatible compressed mass
must stitch to genuinely bounded left and right outer lists.
-/
structure ProjectionCompatibleQuotientStitching
    (G : AffineProjectionOuter q D) (EdgeC : Type*) [Fintype EdgeC]
    (w : EdgeC → NNReal) (Compatible : EdgeC → Prop) [DecidablePred Compatible] where
  listSize : ℝ → ℕ
  stitch :
    ∀ {η : ℝ}, 0 < η →
      ∃ LU LV,
        (∀ u : G.U, (LU u).card ≤ listSize η) ∧
        (∀ v : G.V, (LV v).card ≤ listSize η) ∧
          CompatibleEdgeMass.weightedMass w Compatible ≤ η + G.listValue LU LV

end

end UniqueGames.ConstantRegime
