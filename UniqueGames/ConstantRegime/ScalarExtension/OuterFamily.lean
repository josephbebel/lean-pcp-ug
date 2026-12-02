import UniqueGames.ConstantRegime.ScalarExtension.Outer
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterReduction
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.AffineOuterListSoundness

/-!
# Scalar extension of a binary affine-projection outer gap family (note Part VI)

A binary affine-projection outer gap family `Fouter : AffineProjectionOuterGapReductionFamily 2`
scalar-extends to the large characteristic-two field `F`, preserving the gap parameters.  At the
family level (Theorem VI.1) this is just Part IV applied per source instance:

* `fieldFamily_completeness` — YES instances keep completeness `1 − ε` over `F` (IV.1, embedding the
  binary satisfying labeling);
* `fieldFamily_listSound` — NO instances keep `(N_U,N_V)` list soundness at `ν` over `F`, obtained
  from the family's ordinary soundness `s` via `ListSound.of_ordinarySound` (binary `N_U·N_V·s ≤ ν`)
  and IV.3.

The vertex/edge sets, incidence map, and dimensions `a,b,D` are unchanged by scalar extension, so all
degree/size bounds are inherited verbatim from `Fouter`.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace ScalarExtension
open ForMathlib.ScalarExtension

open ConstantRegime.AffineProjectionOuter

noncomputable section

universe u v w

variable {Source : Type w} {IsYes : Source → Prop}
variable {F : Type*} [Field F] [CharP F 2]

local instance instAlgebraZModTwo_outerFamily : Algebra (ZMod 2) F := ZMod.algebra F 2

/--
**Theorem VI.1 (completeness).**  For a YES instance, the scalar-extended outer instance has an
(embedded) labeling of value at least `1 − ε` over `F`. -/
theorem fieldFamily_completeness
    (Fouter : AffineProjectionOuterGapReductionFamily.{u, v, w} 2 Source IsYes)
    {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (φ : Source) (hyes : IsYes φ) :
    ∃ (MU : ((Fouter.reduce ε s hε hs φ).2).U → (Fin ((Fouter.reduce ε s hε hs φ).2).a → F))
      (MV : ((Fouter.reduce ε s hε hs φ).2).V → (Fin ((Fouter.reduce ε s hε hs φ).2).b → F)),
      1 - ε ≤ fieldValue ((Fouter.reduce ε s hε hs φ).2) (F := F) MU MV := by
  obtain ⟨labU, labV, hval⟩ := Fouter.completeness ε s hε hs φ hyes
  refine ⟨fun u => embedVec (labU u), fun v => embedVec (labV v), ?_⟩
  rw [fieldValue_embed_eq]
  exact hval

/--
**Theorem VI.1 (list soundness).**  For a NO instance, the scalar-extended outer instance has
`(N_U,N_V)` list soundness at `ν` over `F`, whenever the binary ordinary soundness `s` satisfies the
list budget `N_U·N_V·s ≤ ν`. -/
theorem fieldFamily_listSound
    (Fouter : AffineProjectionOuterGapReductionFamily.{u, v, w} 2 Source IsYes)
    {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (φ : Source) (hno : ¬ IsYes φ)
    {NU NV : ℕ} {ν : ℝ} (hbudget : (NU : ℝ) * (NV : ℝ) * s ≤ ν) :
    FieldListSound ((Fouter.reduce ε s hε hs φ).2) (F := F) NU NV ν := by
  obtain ⟨τ, hτ⟩ := exists_binary_retraction F
  have hsound := Fouter.soundness ε s hε hs φ hno
  have hLS :
      ((Fouter.reduce ε s hε hs φ).2).ListSound NU NV ν :=
    AffineProjectionOuter.ListSound.of_ordinarySound
      (G := (Fouter.reduce ε s hε hs φ).2) NU NV hsound hbudget
  exact fieldListSound_of_listSound ((Fouter.reduce ε s hε hs φ).2) τ hτ hLS

end

end ScalarExtension
end UniqueGames.ConstantRegime
