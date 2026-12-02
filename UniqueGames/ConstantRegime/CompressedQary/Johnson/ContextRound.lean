import UniqueGames.ConstantRegime.CompressedQary.Johnson.Context

/-!
# UniqueGames.ConstantRegime.CompressedQary.Johnson.ContextRound

Context-wise rounding for Johnson patches.

For a fixed nonpayload context, a local-table labeling induces a global labeling by inserting a
fresh payload point into that context and reading the payload coordinate.  This is the basic
rounding used by the Johnson context-soundness route.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace JohnsonPayloadContext

variable {X Label E : Type} [Inhabited Label]
variable {H : Games.Unique.UG X Label E} {K : ℕ}

/--
The global labeling obtained from a local-table labeling at one Johnson context.

If `x` is not fresh relative to the context core, the value is irrelevant for the Johnson sampler
and is set to the default label.
-/
def round
    (ℓ : JohnsonPatch X K → TableLabel Label K)
    (C : JohnsonPayloadContext X K) : X → Label :=
  fun x =>
    if hfresh : ∀ i : {i : Fin K // i ≠ C.j}, C.core i ≠ x then
      ℓ (C.insertPatch x hfresh) C.j
    else
      default

omit [Inhabited Label] in
theorem insertPatch_source_ofPayloadEdge_of_fresh
    (c : JohnsonPayloadEdge H K)
    (hfresh : ∀ i : {i : Fin K // i ≠ (ofPayloadEdge c).j},
      (ofPayloadEdge c).core i ≠ H.src c.e) :
    (ofPayloadEdge c).insertPatch (H.src c.e) hfresh = c.left := by
  ext i
  by_cases hi : i = c.j
  · rw [hi]
    change
      ((ofPayloadEdge c).insertPatch (H.src c.e) hfresh).point (ofPayloadEdge c).j =
        c.left.point c.j
    rw [(ofPayloadEdge c).insertPatch_payload (H.src c.e) hfresh]
    exact c.left_payload.symm
  · rw [(ofPayloadEdge c).insertPatch_nonpayload (H.src c.e) hfresh hi]
    rfl

omit [Inhabited Label] in
theorem insertPatch_target_ofPayloadEdge_of_fresh
    (c : JohnsonPayloadEdge H K)
    (hfresh : ∀ i : {i : Fin K // i ≠ (ofPayloadEdge c).j},
      (ofPayloadEdge c).core i ≠ H.tgt c.e) :
    (ofPayloadEdge c).insertPatch (H.tgt c.e) hfresh = c.rightPatch := by
  ext i
  by_cases hi : i = c.j
  · rw [hi]
    change
      ((ofPayloadEdge c).insertPatch (H.tgt c.e) hfresh).point (ofPayloadEdge c).j =
        c.rightPatch.point c.j
    rw [(ofPayloadEdge c).insertPatch_payload (H.tgt c.e) hfresh]
    exact c.rightPatch_payload.symm
  · rw [(ofPayloadEdge c).insertPatch_nonpayload (H.tgt c.e) hfresh hi]
    exact (c.rightPatch_nonpayload hi).symm

@[simp]
theorem round_source_ofPayloadEdge
    (ℓ : JohnsonPatch X K → TableLabel Label K)
    (c : JohnsonPayloadEdge H K) :
    round ℓ (ofPayloadEdge c) (H.src c.e) = ℓ c.left c.j := by
  unfold round
  rw [dite_eq_left (source_fresh_ofPayloadEdge c)]
  rw [insertPatch_source_ofPayloadEdge_of_fresh c (source_fresh_ofPayloadEdge c)]
  simp [ofPayloadEdge]

@[simp]
theorem round_target_ofPayloadEdge
    (ℓ : JohnsonPatch X K → TableLabel Label K)
    (c : JohnsonPayloadEdge H K) :
    round ℓ (ofPayloadEdge c) (H.tgt c.e) = ℓ c.rightPatch c.j := by
  unfold round
  rw [dite_eq_left (target_fresh_ofPayloadEdge c)]
  rw [insertPatch_target_ofPayloadEdge_of_fresh c (target_fresh_ofPayloadEdge c)]
  simp [ofPayloadEdge]

/--
If a local-table labeling accepts the Johnson swap at the payload coordinate, then the
context-rounded global labeling satisfies the payload edge.
-/
theorem payloadSat_of_payloadCoordAccepted_contextRound
    (ℓ : JohnsonPatch X K → TableLabel Label K)
    (c : JohnsonPayloadEdge H K)
    (hacc :
      ℓ c.rightPatch c.j = H.π c.e (ℓ c.left c.j)) :
    H.sat (round ℓ (ofPayloadEdge c)) c.e := by
  unfold Games.Unique.UG.sat
  rw [round_target_ofPayloadEdge, round_source_ofPayloadEdge]
  exact hacc

end JohnsonPayloadContext

end

end UniqueGames.ConstantRegime
