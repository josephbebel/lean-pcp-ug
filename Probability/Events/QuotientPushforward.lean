import Mathlib
import Probability.Events.Averaging
import Probability.Events.ProductConditioning

/-!
# Quotient uniform-pushforward for `eventProb`

The uniform distribution on a finite `F`-vector space `H` pushes forward under the
canonical projection `Submodule.Quotient.mk : H → H ⧸ T` to the uniform
distribution on `H ⧸ T`.  In `eventProb` form:

  `eventProb (fun x : H => P (Submodule.Quotient.mk x)) = eventProb P`.

The proof is fiber counting: every fiber of `mk` is a coset of `T`, hence has
cardinality `|T|`, so numerator and denominator of the ratio both pick up a
common factor `|T|` and cancel.
-/

namespace UniqueGames
section
section

open scoped BigOperators Classical

noncomputable section

variable {F H : Type*} [Field F] [Fintype F] [AddCommGroup H] [Module F H] [Fintype H]

/-- Each fiber of the quotient projection `mk : H → H ⧸ T` is in bijection with
`T` (the fiber over `q` is the coset `r + T` for any representative `r`). -/
def _root_.Probability.SamplerGeometry.mkFiberEquiv (T : Submodule F H) (q : H ⧸ T) :
    {x : H // Submodule.Quotient.mk x = q} ≃ T :=
  let r : H := (Submodule.Quotient.mk_surjective T q).choose
  have hr : Submodule.Quotient.mk r = q :=
    (Submodule.Quotient.mk_surjective T q).choose_spec
  { toFun := fun x =>
      ⟨x.1 - r, (Submodule.Quotient.eq T).mp (by rw [x.2, hr])⟩
    invFun := fun t =>
      ⟨r + t.1, by
        have h : (Submodule.Quotient.mk (r + t.1) : H ⧸ T)
            = Submodule.Quotient.mk r := by
          rw [(Submodule.Quotient.eq T)]; simp [t.2]
        rw [h, hr]⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun t => Subtype.ext (by simp) }
open Probability.SamplerGeometry

omit [Fintype F] in
/-- Every fiber of `mk : H → H ⧸ T` has cardinality `|T|`. -/
theorem _root_.Probability.SamplerGeometry.mkFiber_card (T : Submodule F H) (q : H ⧸ T) :
    Fintype.card {x : H // Submodule.Quotient.mk x = q} = Fintype.card T := by
  classical
  exact Fintype.card_congr (mkFiberEquiv T q)

set_option linter.unusedSectionVars false in
/-- **Quotient uniform pushforward.**  The uniform measure on a finite
`F`-vector space `H` projects to the uniform measure on `H ⧸ T`. -/
theorem _root_.Probability.SamplerGeometry.eventProb_comp_mkQ (T : Submodule F H) (P : (H ⧸ T) → Prop) :
    Probability.eventProb (fun x : H => P (Submodule.Quotient.mk x)) = Probability.eventProb P := by
  classical
  let : DecidablePred P := Classical.decPred P
  -- Numerator: |{x | P (mk x)}| = |{q | P q}| * |T|
  rw [Probability.eventProb_eq_filter_card_div, Probability.eventProb_eq_filter_card_div]
  have hnum :
      (@Finset.filter H (fun x : H => P (Submodule.Quotient.mk x))
          (Classical.decPred _) Finset.univ).card
        = (@Finset.filter (H ⧸ T) P (Classical.decPred _) Finset.univ).card
            * Fintype.card T := by
    rw [Finset.card_eq_sum_card_fiberwise
          (s := @Finset.filter H (fun x : H => P (Submodule.Quotient.mk x))
              (Classical.decPred _) Finset.univ)
          (f := fun x : H => (Submodule.Quotient.mk x : H ⧸ T))
          (t := Finset.univ)
          (H := fun x _ => Finset.mem_univ _)]
    have hterm : ∀ q : H ⧸ T,
        ((@Finset.filter H (fun x : H => P (Submodule.Quotient.mk x))
            (Classical.decPred _) Finset.univ).filter
            (fun x : H => Submodule.Quotient.mk x = q)).card
          = if P q then Fintype.card T else 0 := by
      intro q
      by_cases hPq : P q
      · rw [ite_eq_left hPq]
        rw [show (@Finset.filter H (fun x : H => P (Submodule.Quotient.mk x))
              (Classical.decPred _) Finset.univ).filter
              (fun x : H => Submodule.Quotient.mk x = q)
            = Finset.univ.filter (fun x : H => Submodule.Quotient.mk x = q) from ?_]
        · rw [← Fintype.card_subtype]
          exact mkFiber_card T q
        · ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          rw [h]; exact hPq
      · rw [ite_eq_right hPq, Finset.filter_filter, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro x _
        rintro ⟨hP, hf⟩
        rw [hf] at hP
        exact hPq hP
    rw [Finset.sum_congr rfl (fun q _ => hterm q), ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul]
  -- Denominator: |H| = |H ⧸ T| * |T|
  have hden : (Fintype.card H : ℕ) = Fintype.card (H ⧸ T) * Fintype.card T := by
    rw [← Finset.card_univ (α := H),
      Finset.card_eq_sum_card_fiberwise
        (f := fun x : H => (Submodule.Quotient.mk x : H ⧸ T))
        (t := Finset.univ)
        (H := fun x _ => Finset.mem_univ _)]
    have : ∀ q : H ⧸ T,
        (Finset.univ.filter (fun x : H => Submodule.Quotient.mk x = q)).card
          = Fintype.card T := by
      intro q
      rw [← Fintype.card_subtype]
      exact mkFiber_card T q
    rw [Finset.sum_congr rfl (fun q _ => this q), Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  rw [hnum, hden]
  have hT : 0 < Fintype.card T := Fintype.card_pos
  have hTR : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hQ : (Fintype.card (H ⧸ T) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (H ⧸ T) := Fintype.card_pos
    positivity
  push_cast
  field_simp

end

end
end
end UniqueGames
