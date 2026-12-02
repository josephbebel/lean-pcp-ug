import UniqueGames.ConstantRegime.DHKBridge.Supported.Semantics
import Games.Unique.ConstraintList

/-!
# Uniform projection game value = base-edge event probability (note §6, path A keystone)

The supported scalar engine needs the projection-component value to satisfy
`hProj : projectionValue = eventProb fullAccept` over the **uniform base** quotient-edge sampler
`AffineProjectionQuotientEdge G r`.  The concrete `projectionGame` is a *subsampled* long-code test,
which only admits the τP-form bound; to realize the additive `1 − (3/4)·wP` target one uses a
**no-subsampling** projection game whose edge type is `AffineProjectionQuotientEdge G r` directly,
with `w := uniformEdgeWeight`.

This file proves the keystone that makes `hProj` hold for any such uniform game:

  `game.val ℓ = eventProb (fun e => game.sat ℓ e)`,

via `game.tot = 1` and `satWeight = weightedMass uniformEdgeWeight (sat)`, chained with the proven
`eventProb_eq_weightedMass_uniform`.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedNoSubProjection

open PCP.DHK
open ConstantRegime.SupportedSemantics
open UniqueGames.ConstantRegime.AffineProjectionQuotientEdge Probability

noncomputable section

local instance instFactNatPrimeTwo_supportedNoSubProjection : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_supportedNoSubProjection : NeZero 2 :=
  ⟨by decide⟩

/-- **General keystone.** For any finite, nonempty edge type, a UG whose weight is the constant
`(card E)⁻¹` has value equal to the uniform event probability of its satisfaction predicate. -/
theorem val_eq_eventProb_of_uniform
    {V Label E : Type*} [Fintype E] [Nonempty E]
    (game : Games.Unique.UG V Label E) {c : ℝ}
    (hc : c = (Fintype.card E : ℝ)⁻¹)
    (hw : ∀ e, (game.w e : ℝ) = c)
    (ℓ : V → Label) :
    game.val ℓ = eventProb (fun e => game.sat ℓ e) := by
  classical
  have hcardpos : (0 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have htot1 : (game.tot : ℝ) = 1 := by
    have hsum : (game.tot : ℝ) = ∑ e, (game.w e : ℝ) := by
      unfold Games.Unique.UG.tot; push_cast; rfl
    rw [hsum]
    simp_rw [hw]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    field_simp
  have htotpos : (0 : ℝ) < (game.tot : ℝ) := by rw [htot1]; norm_num
  rw [Games.Unique.UG.val_eq_div_of_tot_pos (G := game) (ℓ := ℓ) htotpos, htot1, div_one]
  have hsat :
      (game.satWeight ℓ : ℝ)
        = ∑ e, c * (if game.sat ℓ e then (1 : ℝ) else 0) := by
    unfold Games.Unique.UG.satWeight
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : game.sat ℓ e <;> simp [h, hw e]
  rw [hsat, ← Finset.mul_sum]
  unfold eventProb Probability.avg
  rw [hc, div_eq_mul_inv]
  ring_nf

/-- The total weight of any constant-`(card E)⁻¹`-weighted game is `1` (as a real). -/
theorem tot_coe_eq_one_of_uniform
    {V Label E : Type*} [Fintype E] [Nonempty E]
    (game : Games.Unique.UG V Label E) {c : ℝ}
    (hc : c = (Fintype.card E : ℝ)⁻¹)
    (hw : ∀ e, (game.w e : ℝ) = c) :
    (game.tot : ℝ) = 1 := by
  classical
  have hcardpos : (0 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : (game.tot : ℝ) = ∑ e, (game.w e : ℝ) := by
    unfold Games.Unique.UG.tot; push_cast; rfl
  rw [hsum]
  simp_rw [hw]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  field_simp

/-- **Event-probability transport along a bijection.** Reindexing the sample space by an equiv
preserves the uniform event probability. -/
theorem eventProb_equiv {α β : Type*} [Fintype α] [Fintype β]
    (f : Equiv α β) (Q : β → Prop) :
    eventProb (fun a => Q (f a)) = eventProb Q := by
  classical
  unfold eventProb Probability.avg
  have hsum :
      (∑ a : α, if Q (f a) then (1 : ℝ) else 0) = ∑ b : β, if Q b then (1 : ℝ) else 0 :=
    Fintype.sum_equiv f _ _ (fun a => rfl)
  have hcard : (Fintype.card α : ℝ) = (Fintype.card β : ℝ) := by
    exact_mod_cast Fintype.card_congr f
  rw [hsum, hcard]

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}
variable {V Label : Type*}

/-- The total weight of a uniform-weighted quotient-edge game is `1` (as a real). -/
theorem tot_coe_eq_one_of_uniformEdgeWeight
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (game : Games.Unique.UG V Label (AffineProjectionQuotientEdge G r))
    (hw : game.w = uniformEdgeWeight (G := G) (r := r)) :
    (game.tot : ℝ) = 1 := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card (AffineProjectionQuotientEdge G r) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum :
      (game.tot : ℝ)
        = ∑ _e : AffineProjectionQuotientEdge G r,
            ((Fintype.card (AffineProjectionQuotientEdge G r) : ℝ)⁻¹) := by
    unfold Games.Unique.UG.tot
    rw [hw]
    push_cast
    rfl
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/--
**Keystone (path A).** A uniform-weighted projection game over the base quotient-edge sampler has
value equal to the base-edge event probability of its satisfaction predicate.  This discharges the
engine's `hProj : projectionValue = eventProb fullAccept` once `fullAccept := game.sat ℓ`. -/
theorem val_eq_eventProb_sat_of_uniformEdgeWeight
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (game : Games.Unique.UG V Label (AffineProjectionQuotientEdge G r))
    (hw : game.w = uniformEdgeWeight (G := G) (r := r))
    (ℓ : V → Label) :
    game.val ℓ = eventProb (fun e => game.sat ℓ e) := by
  classical
  have htot1 : (game.tot : ℝ) = 1 := tot_coe_eq_one_of_uniformEdgeWeight game hw
  have htotpos : (0 : ℝ) < (game.tot : ℝ) := by rw [htot1]; norm_num
  rw [Games.Unique.UG.val_eq_div_of_tot_pos (G := game) (ℓ := ℓ) htotpos, htot1, div_one]
  -- `(satWeight : ℝ) = weightedMass uniformEdgeWeight (sat)`
  have hsat :
      (game.satWeight ℓ : ℝ)
        = CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r)) (fun e => game.sat ℓ e) := by
    unfold Games.Unique.UG.satWeight CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
    push_cast
    apply Finset.sum_congr rfl
    intro e _he
    rw [hw]
    by_cases hse : game.sat ℓ e <;> simp [hse]
  rw [hsat]
  exact (eventProb_eq_weightedMass_uniform G (fun e => game.sat ℓ e)).symm

end

end SupportedNoSubProjection
end UniqueGames.ConstantRegime
