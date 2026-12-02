import Hardness.ThreeLin.Regular.FrontierExpander
import Hardness.ThreeLin.RegularFP.FrontierSlots

namespace Hardness.ThreeLin.RegFP

open Turing.MultiTapeTM Regular

/-- The unary encoding of a fixed edge label uses its index in the given numbering. -/
def numberedLabelEncoding {D : Type} {d : ℕ} (label : D ≃ Fin d) : D ↪ List Bool :=
  ⟨fun l => encUnary (label l).val,
    fun _ _ h => label.injective (Fin.ext (encUnary.injective h))⟩

/-- Evaluate a typed rotation on unary label numbers. Modulo is used only to totalize queries
outside the label range. -/
def numberedRotation {D : Type} {d : ℕ} (hd : 0 < d) (label : D ≃ Fin d)
    (rotate : ℕ × ℕ × D → ℕ × D) (c : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let q := rotate (c, p.1, label.symm ⟨p.2 % d, Nat.mod_lt _ hd⟩)
  (q.1, (label q.2).val)

theorem numberedRotation_computableInPolyTime {D : Type} {d : ℕ}
    (hd : 0 < d) (label : D ≃ Fin d) (rotate : ℕ × ℕ × D → ℕ × D)
    (hrotate : ComputableInPolyTime rotate
      (encPair encUnary (encPair encUnary (numberedLabelEncoding label)))
      (encPair encUnary (numberedLabelEncoding label))) :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => numberedRotation hd label rotate p.1 p.2)
      (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary) := by
  let enc := encPair encUnary (encPair encUnary encUnary)
  have hc := ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)
  have hparams := ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)
  have hr := (ComputableInPolyTime.fst encUnary encUnary).comp hparams
  have hl := (ComputableInPolyTime.snd encUnary encUnary).comp hparams
  have hlabel : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => label.symm ⟨p.2.2 % d, Nat.mod_lt _ hd⟩)
      enc (numberedLabelEncoding label) :=
    (ComputableInPolyTime.unary_mod' hl (ComputableInPolyTime.const d)).of_enc_eq fun _ => by
      simp [numberedLabelEncoding]
  have h := hrotate.comp (hc.prod (hr.prod hlabel))
  exact h.of_enc_eq fun _ => rfl

theorem numberedRotation_eq {D : Type} [Fintype D] {d : ℕ} (hd : 0 < d)
    (label : D ≃ Fin d) (G : ∀ n : ℕ, Cslib.RotationMap (Fin n) D)
    {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hG : ∀ n, (G n).spectralExpansion ≤ μ)
    (rotate : ℕ × ℕ × D → ℕ × D)
    (hrotate : ∀ (c : ℕ) (r : Fin c) (l : D),
      rotate (c, r, l) = (((G c).rot (r, l)).1.val, ((G c).rot (r, l)).2)) :
    let E := Regular.ExpanderFamily.ofFrontierLabels hd label G hμ₀ hμ₁ hG
    ∀ (c : ℕ) (r : Fin c) (l : Fin d),
      numberedRotation hd label rotate c (r, l) =
        ((E.rot c (r, l)).1.val, (E.rot c (r, l)).2.val) := by
  intro E c r l
  have hl : (⟨(l : ℕ) % d, Nat.mod_lt _ hd⟩ : Fin d) = l :=
    Fin.ext (Nat.mod_eq_of_lt l.isLt)
  unfold numberedRotation
  rw [hl, hrotate]
  rfl

/-- A typed rotation evaluator certifies the numbered regularizer in the ThreeLin wire
encoding. -/
theorem regOut_computableInPolyTime_of_frontier {D : Type} [Fintype D] {d : ℕ}
    (hd : 0 < d) (label : D ≃ Fin d) (G : ∀ n, Cslib.RotationMap (Fin n) D)
    {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hG : ∀ n, (G n).spectralExpansion ≤ μ)
    (rotate : ℕ × ℕ × D → ℕ × D)
    (hrotate : ∀ (c : ℕ) (r : Fin c) (l : D),
      rotate (c, r, l) = (((G c).rot (r, l)).1.val, ((G c).rot (r, l)).2))
    (hcost : ComputableInPolyTime rotate
      (encPair encUnary (encPair encUnary (numberedLabelEncoding label)))
      (encPair encUnary (numberedLabelEncoding label))) :
    ComputableInPolyTime (regOut (ExpanderFamily.ofFrontierLabels hd label G hμ₀ hμ₁ hG))
      rawEncoding.embedding UniqueGames.DKKMS.bundledThreeLinEncoding.embedding :=
  regOut_computableInPolyTime_of_rotation _
    (rotNum_computableInPolyTime _ (numberedRotation hd label rotate)
      (numberedRotation_eq hd label G hμ₀ hμ₁ hG rotate hrotate)
      (numberedRotation_computableInPolyTime hd label rotate hcost))

end Hardness.ThreeLin.RegFP
