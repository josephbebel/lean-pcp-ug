import UniqueGames.ConstantRegime.ScalarExtension.DHKSemantics

/-!
# Retraction route: an F-valid DHK proof vector retracts to a binary-valid one (note Part V′)

Instead of rebuilding the quotient-patch / list-projection layer over a large field `F`, run the DHK
analytic sampler over `F` (so the Hadamard list-decoding budget `1/|F| ≤ δ¹³/16` is satisfiable) but
**retract every good `F`-candidate to binary labels** via `τ : F → F₂` before entering the binary
quotient/list-projection layer.  The native mixed-Grassmann/quotient game stays the existing binary
game; the large field only validates the analytic theorem.

* **V′.1** `validVector_retract_of_validVectorF` — applying `τ` to a valid `F`-proof-vector yields a
  valid binary proof vector for the existing `systemOfOuter G`.  This is the key new lemma; once it
  holds the entire binary `SupportedSemantics` route (candidate decoder, endpoint lists,
  `explained_imp_listProjectionCompatible`, additive projection mass) is reused unchanged.
* **V′.2** `retractedCandidateDecoderF` — package good `F`-candidates as a binary
  `SupportedSemantics.CandidateDecoder G` via `candProof i := τ ∘ π_i`.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace ScalarExtension

open ConstantRegime.AffineProjectionOuter
open ConstantRegime.SupportedSemantics
open PCP.DHK
open PCP.DHK.ExternalIngredients

noncomputable section

variable {D : ℕ} (G : AffineProjectionOuter 2 D)
variable [DecidableEq G.U] [DecidableEq G.V]
variable {F : Type*} [Field F] [CharP F 2]

local instance instAlgebraZModTwo_dhkRetraction : Algebra (ZMod 2) F := ZMod.algebra F 2

/--
**Theorem V′.1.** Applying the binary retraction `τ` coordinatewise to a valid proof vector for the
`F`-valued system `systemOfOuterF G` yields a valid proof vector for the binary system
`systemOfOuter G`.

Each binary constraint evaluation on `τ ∘ π` equals `τ` of the corresponding `F`-constraint
evaluation on `π` (by `τ`-linearity and `τ(ι b · y) = b · τ y`), which is `τ 0 = 0`. -/
theorem validVector_retract_of_validVectorF
    (τ : F →ₗ[ZMod 2] ZMod 2) (hτ : τ (1 : F) = 1)
    {π : outerCoord G → F}
    (hv : (systemOfOuterF G).validVector π) :
    (systemOfOuter G).validVector (fun c => τ (π c)) := by
  intro c
  have hF : (outerConstraintPolyF G c).eval π = 0 := hv c
  rw [outerConstraintPolyF_eval] at hF
  have key := congrArg τ hF
  rw [map_zero, map_add, map_add, map_sum] at key
  rw [retract_algebraMap τ hτ] at key
  rw [show (∑ t : Fin G.a,
            τ (algebraMap (ZMod 2) F ((G.proj c.1.1 c.1.2).toMap.lin c.2 t) * labUF G π c.1.1 t))
        = ∑ t : Fin G.a,
            (G.proj c.1.1 c.1.2).toMap.lin c.2 t * τ (labUF G π c.1.1 t) from
      Finset.sum_congr rfl (fun t _ => retract_algebraMap_mul τ _ _)] at key
  show (outerConstraintPoly G c).eval (fun c => τ (π c)) = 0
  rw [outerConstraintPoly_eval]
  exact key

/--
**Theorem V′.2.** Good `F`-DHK candidates (each carrying a proof vector valid for `systemOfOuterF G`)
define a binary `CandidateDecoder` for the existing binary `SupportedSemantics` route, by retracting
the proof vectors via `τ`. -/
def retractedCandidateDecoderF
    {Candidate : Type*}
    (τ : F →ₗ[ZMod 2] ZMod 2) (hτ : τ (1 : F) = 1)
    (candProofF : Candidate → outerCoord G → F)
    (hvalidF : ∀ i, (systemOfOuterF G).validVector (candProofF i)) :
    CandidateDecoder (Candidate := Candidate) G where
  candProof := fun i c => τ (candProofF i c)
  valid := fun i => validVector_retract_of_validVectorF G τ hτ (hvalidF i)

/--
**Theorem V′.3.** A good `F`-candidate's retracted binary labels satisfy every binary
affine-projection edge — the existing binary `proj_eval_eq_of_validVector` applied to the retracted
(binary-valid) vector from V′.1.  This is exactly the `candidate_endpoint_labels_match` /
`explained_imp_listProjectionCompatible` input the binary route consumes, now for the retracted
decoder. -/
theorem candidate_proj_eval_eq_retract_of_goodF
    {Candidate : Type*}
    (τ : F →ₗ[ZMod 2] ZMod 2) (hτ : τ (1 : F) = 1)
    (candProofF : Candidate → outerCoord G → F)
    (hvalidF : ∀ i, (systemOfOuterF G).validVector (candProofF i))
    (i : Candidate) (u : G.U) (k : Fin D) :
    (G.proj u k).eval (labU G (fun c => τ (candProofF i c)) u)
      = labV G (fun c => τ (candProofF i c)) (G.edgeVertex u k) :=
  proj_eval_eq_of_validVector G
    (validVector_retract_of_validVectorF G τ hτ (hvalidF i)) u k

end

end ScalarExtension
end UniqueGames.ConstantRegime
