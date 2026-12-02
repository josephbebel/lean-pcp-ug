import UniqueGames.ConstantRegime.ScalarExtension.Affine
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.Outer

/-!
# Scalar extension of a binary affine-projection outer instance (note Part IV)

A binary affine-projection outer `G : AffineProjectionOuter 2 D` (labels in `F₂^a`/`F₂^b`,
surjective binary edge maps) scalar-extends to the large field `F` by embedding each edge map
(`fieldProj`).  The large-field value `fieldValue` and list value `fieldListValue` transfer:

* **IV.1 completeness** — `fieldValue_embed_eq`: an embedded binary labeling has the *same* value over
  `F` as over `F₂` (so YES completeness transfers);
* **IV.2 soundness** — `fieldValue_le_retract` / `fieldValue_le_of_value_le`: every large-field
  labeling retracts to a binary one satisfying at least as many edges, so `val(G_F) ≤ val(G₂)`;
* **IV.3 list soundness** — `fieldListSound_of_listSound`: binary `(N_U,N_V)` list soundness at `s`
  gives the same for the scalar extension.

All three rest on the Part III commuting laws (`evalField_scalarExtend_embedVec`,
`retractVec_evalField_scalarExtend`) and `embedVec` injectivity.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace AffineProjectionOuter

open ScalarExtension

noncomputable section

variable {D : ℕ} (G : AffineProjectionOuter 2 D)
variable {F : Type*} [Field F] [CharP F 2]

local instance instAlgebraZModTwo_outer : Algebra (ZMod 2) F := ZMod.algebra F 2

/-- The scalar-extended (`F`-valued) edge map of a binary outer instance. -/
@[reducible] def fieldProj (u : G.U) (k : Fin D) : AffineMapDataField F G.a G.b :=
  scalarExtend (G.proj u k).toMap

/-- Satisfaction indicator for the scalar-extended edge `(u,k)`. -/
def fieldEdgeSatisfied
    (labU : G.U → (Fin G.a → F)) (labV : G.V → (Fin G.b → F)) (u : G.U) (k : Fin D) : ℝ := by
  classical
  exact if (fieldProj G (F := F) u k).eval (labU u) = labV (G.edgeVertex u k) then 1 else 0

/-- Uniform satisfied-edge fraction of the scalar-extended outer instance. -/
def fieldValue (labU : G.U → (Fin G.a → F)) (labV : G.V → (Fin G.b → F)) : ℝ :=
  Probability.avg fun uk : G.U × Fin D => fieldEdgeSatisfied G labU labV uk.1 uk.2

/-! ## IV.1 completeness: embedded binary labelings keep their value -/

/-- An embedded binary edge is satisfied over `F` iff the binary edge is satisfied. -/
theorem fieldEdgeSatisfied_embed
    (labU : G.LeftLabeling) (labV : G.RightLabeling) (u : G.U) (k : Fin D) :
    fieldEdgeSatisfied G (F := F)
        (fun u => embedVec (labU u)) (fun v => embedVec (labV v)) u k
      = G.edgeSatisfied labU labV u k := by
  classical
  simp only [fieldEdgeSatisfied, edgeSatisfied, fieldProj]
  have hcond :
      ((scalarExtend (F := F) (G.proj u k).toMap).eval (embedVec (F := F) (labU u))
          = embedVec (F := F) (labV (G.edgeVertex u k)))
        ↔ ((G.proj u k).eval (labU u) = labV (G.edgeVertex u k)) := by
    rw [evalField_scalarExtend_embedVec]
    constructor
    · intro he; exact embedVec_injective he
    · intro he; exact congrArg embedVec he
  by_cases h : (G.proj u k).eval (labU u) = labV (G.edgeVertex u k)
  · rw [ite_eq_left h, ite_eq_left (hcond.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (hcond.mp hc))]

/-- **IV.1.** An embedded binary labeling has the same value over `F` as over `F₂`. -/
theorem fieldValue_embed_eq (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    fieldValue G (F := F) (fun u => embedVec (labU u)) (fun v => embedVec (labV v))
      = G.value labU labV := by
  unfold fieldValue value
  congr 1
  funext uk
  exact fieldEdgeSatisfied_embed G labU labV uk.1 uk.2

/-! ## IV.2 soundness: retract a large-field labeling to a binary one -/

/-- A satisfied scalar-extended edge retracts to a satisfied binary edge (per-edge `≤`). -/
theorem fieldEdgeSatisfied_le_retract
    (τ : F →ₗ[ZMod 2] ZMod 2) (hτ : τ (1 : F) = 1)
    (MU : G.U → (Fin G.a → F)) (MV : G.V → (Fin G.b → F)) (u : G.U) (k : Fin D) :
    fieldEdgeSatisfied G MU MV u k
      ≤ G.edgeSatisfied (fun u => retractVec τ (MU u)) (fun v => retractVec τ (MV v)) u k := by
  classical
  unfold fieldEdgeSatisfied fieldProj
  by_cases h : (scalarExtend (G.proj u k).toMap).eval (MU u) = MV (G.edgeVertex u k)
  · have hbin :
        (G.proj u k).eval (retractVec τ (MU u))
          = retractVec τ (MV (G.edgeVertex u k)) := by
      have hc := congrArg (retractVec τ) h
      rwa [retractVec_evalField_scalarExtend τ hτ] at hc
    rw [ite_eq_left h]
    unfold edgeSatisfied
    rw [ite_eq_left hbin]
  · rw [ite_eq_right h]
    exact G.edgeSatisfied_nonneg _ _ u k

/-- **IV.2 (value form).** A large-field labeling's value is at most the value of its retraction. -/
theorem fieldValue_le_retract
    (τ : F →ₗ[ZMod 2] ZMod 2) (hτ : τ (1 : F) = 1)
    (MU : G.U → (Fin G.a → F)) (MV : G.V → (Fin G.b → F)) :
    fieldValue G MU MV
      ≤ G.value (fun u => retractVec τ (MU u)) (fun v => retractVec τ (MV v)) := by
  unfold fieldValue value
  apply projectionAvg_le_avg_of_mono
  intro uk
  exact fieldEdgeSatisfied_le_retract G τ hτ MU MV uk.1 uk.2

/-- **IV.2 (soundness transfer).** Binary ordinary soundness at `s` gives large-field soundness at
`s`. -/
theorem fieldValue_le_of_value_le
    (τ : F →ₗ[ZMod 2] ZMod 2) (hτ : τ (1 : F) = 1) {s : ℝ}
    (hsound : ∀ labU labV, G.value labU labV ≤ s)
    (MU : G.U → (Fin G.a → F)) (MV : G.V → (Fin G.b → F)) :
    fieldValue G MU MV ≤ s :=
  le_trans (fieldValue_le_retract G τ hτ MU MV) (hsound _ _)

/-! ## IV.3 list soundness transfer -/

/-- A bounded-list assignment list-satisfies the scalar-extended edge `(u,k)`. -/
def fieldListSatisfied
    (LU : G.U → Finset (Fin G.a → F)) (LV : G.V → Finset (Fin G.b → F))
    (u : G.U) (k : Fin D) : Prop :=
  ∃ lamU ∈ LU u, ∃ lamV ∈ LV (G.edgeVertex u k),
    (fieldProj G (F := F) u k).eval lamU = lamV

/-- Uniform list-satisfied fraction for the scalar-extended outer instance. -/
def fieldListValue
    (LU : G.U → Finset (Fin G.a → F)) (LV : G.V → Finset (Fin G.b → F)) : ℝ := by
  classical
  exact Probability.avg fun uk : G.U × Fin D =>
    if fieldListSatisfied G LU LV uk.1 uk.2 then 1 else 0

/-- `(N_U,N_V)` bounded-list soundness at `ν` for the scalar-extended outer instance. -/
def FieldListSound (NU NV : ℕ) (ν : ℝ) : Prop :=
  ∀ LU LV,
    (∀ u, (LU u).card ≤ NU) →
    (∀ v, (LV v).card ≤ NV) →
      fieldListValue G (F := F) LU LV ≤ ν

/-- **IV.3.** Binary `(N_U,N_V)` list soundness at `s` gives the same for the scalar extension. -/
theorem fieldListSound_of_listSound
    (τ : F →ₗ[ZMod 2] ZMod 2) (hτ : τ (1 : F) = 1)
    {NU NV : ℕ} {s : ℝ} (h : G.ListSound NU NV s) :
    FieldListSound G (F := F) NU NV s := by
  classical
  intro LU LV hLU hLV
  set LU' : G.U → Finset (AffineLabelSpace 2 G.a) := fun u => (LU u).image (retractVec τ) with hLU'def
  set LV' : G.V → Finset (AffineLabelSpace 2 G.b) := fun v => (LV v).image (retractVec τ) with hLV'def
  have hLU'card : ∀ u, (LU' u).card ≤ NU := fun u => le_trans Finset.card_image_le (hLU u)
  have hLV'card : ∀ v, (LV' v).card ≤ NV := fun v => le_trans Finset.card_image_le (hLV v)
  refine le_trans ?_ (h LU' LV' hLU'card hLV'card)
  unfold fieldListValue listValue
  apply projectionAvg_le_avg_of_mono
  intro uk
  by_cases h2 : fieldListSatisfied G (F := F) LU LV uk.1 uk.2
  · obtain ⟨lamU, hlamU, lamV, hlamV, heq⟩ := h2
    rw [ite_eq_left (by exact ⟨lamU, hlamU, lamV, hlamV, heq⟩)]
    have hbin : G.listSatisfied LU' LV' uk.1 uk.2 := by
      refine ⟨retractVec τ lamU, Finset.mem_image_of_mem _ hlamU,
        retractVec τ lamV, Finset.mem_image_of_mem _ hlamV, ?_⟩
      have hc := congrArg (retractVec τ) heq
      simp only [fieldProj] at hc
      rw [retractVec_evalField_scalarExtend τ hτ] at hc
      exact hc
    rw [ite_eq_left hbin]
  · rw [ite_eq_right h2]
    by_cases h3 : G.listSatisfied LU' LV' uk.1 uk.2 <;> simp [h3]

end

end AffineProjectionOuter
end UniqueGames.ConstantRegime
