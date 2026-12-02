import UniqueGames.ConstantRegime.CompressedQary.Johnson.PayloadEdge
import UniqueGames.ConstantRegime.CompressedQary.Payload.Bundle

/-!
# UniqueGames.ConstantRegime.CompressedQary.Johnson.Size

Finite size bounds for the Johnson local-view sampler.

These bounds are intentionally finite-domain bounds: they show polynomial dependence on the base
vertex and edge set sizes for fixed `K`, but they do not by themselves supply the serious
compressed shortcode/Grassmann domain.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace JohnsonPatch

variable {X : Type} [Fintype X] {K : ℕ}

/-- Johnson patches are bounded by all `K`-tuples. -/
theorem card_le_pow :
    Fintype.card (JohnsonPatch X K) ≤ Fintype.card X ^ K := by
  classical
  let e : {f : Fin K → X // Function.Injective f} ≃ JohnsonPatch X K := {
    toFun f := ⟨f.1, f.2⟩
    invFun A := ⟨A.point, A.inj⟩
    left_inv f := by
      cases f
      rfl
    right_inv A := by
      cases A
      rfl
  }
  calc
    Fintype.card (JohnsonPatch X K)
        = Fintype.card {f : Fin K → X // Function.Injective f} := by
          exact Fintype.card_congr e.symm
    _ ≤ Fintype.card (Fin K → X) :=
          Fintype.card_subtype_le _
    _ = Fintype.card X ^ K := by
          rw [Fintype.card_fun, Fintype.card_fin]

end JohnsonPatch

namespace JohnsonPayloadEdge

variable {X Label E : Type} [Fintype X] [Fintype E]
variable {H : Games.Unique.UG X Label E} {K : ℕ}

/-- Johnson payload edges inject into base edge, payload coordinate, and left patch data. -/
theorem card_le :
    Fintype.card (JohnsonPayloadEdge H K)
      ≤ Fintype.card E * K * Fintype.card X ^ K := by
  classical
  let f : JohnsonPayloadEdge H K → E × Fin K × JohnsonPatch X K :=
    fun c => (c.e, c.j, c.left)
  have hf : Function.Injective f := by
    intro c d h
    cases c with
    | mk e j left left_payload target_fresh =>
        cases d with
        | mk e' j' left' left_payload' target_fresh' =>
            simp [f] at h
            rcases h with ⟨he, hj, hleft⟩
            subst e'
            subst j'
            subst left'
            rfl
  calc
    Fintype.card (JohnsonPayloadEdge H K)
        ≤ Fintype.card (E × Fin K × JohnsonPatch X K) :=
          Fintype.card_le_of_injective f hf
    _ = Fintype.card E * K * Fintype.card (JohnsonPatch X K) := by
          simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]
    _ ≤ Fintype.card E * K * Fintype.card X ^ K := by
          exact Nat.mul_le_mul_left (Fintype.card E * K) JohnsonPatch.card_le_pow

end JohnsonPayloadEdge

namespace JohnsonPayloadSampler

variable {X Label E : Type} [Fintype X] [Fintype Label] [Fintype E]
variable {H : Games.Unique.UG X Label E} {K N M : ℕ}

@[simp]
theorem localTableLabel_card :
    Fintype.card (TableLabel Label K) = Fintype.card Label ^ K :=
  fintype_card_tableLabel K

theorem finiteJohnson_polynomialSizeBound
    (hX : Fintype.card X ≤ N)
    (hE : Fintype.card E ≤ M) :
    Fintype.card (JohnsonPatch X K) ≤ N ^ K ∧
    Fintype.card (JohnsonPayloadEdge H K) ≤ M * K * N ^ K ∧
    Fintype.card (TableLabel Label K) = Fintype.card Label ^ K := by
  refine ⟨?_, ?_, localTableLabel_card⟩
  · exact le_trans JohnsonPatch.card_le_pow (Nat.pow_le_pow_left hX K)
  · calc
      Fintype.card (JohnsonPayloadEdge H K)
          ≤ Fintype.card E * K * Fintype.card X ^ K :=
            JohnsonPayloadEdge.card_le
      _ ≤ M * K * N ^ K := by
            exact Nat.mul_le_mul
              (Nat.mul_le_mul_right K hE)
              (Nat.pow_le_pow_left hX K)

end JohnsonPayloadSampler

end

end UniqueGames.ConstantRegime
