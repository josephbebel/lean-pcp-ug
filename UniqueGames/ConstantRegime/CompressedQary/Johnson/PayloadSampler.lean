import UniqueGames.ConstantRegime.CompressedQary.Johnson.ContextRound
import UniqueGames.ConstantRegime.CompressedQary.LocalView.ContextSoundness

/-!
# UniqueGames.ConstantRegime.CompressedQary.Johnson.PayloadSampler

The concrete Johnson-swap local-view payload bundle.

This file instantiates `LocalViewPayloadBundleData` for Johnson payload edges.  The base game is
augmented by zero-weight identity loops; the payload coordinate uses the real base edge, and every
nonpayload coordinate uses the identity loop at the shared context point.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

open scoped BigOperators

namespace JohnsonPayloadSampler

variable {X Label E : Type}
variable {H : Games.Unique.UG X Label E} {K : ℕ}

/-- Coordinate base edge for a Johnson swap: real payload edge at `j`, identity loop elsewhere. -/
def baseEdge
    (c : JohnsonPayloadEdge H K) (i : Fin K) : Sum E X :=
  if i = c.j then Sum.inl c.e else Sum.inr (c.left.point i)

@[simp]
theorem baseEdge_payload
    (c : JohnsonPayloadEdge H K) :
    baseEdge c c.j = Sum.inl c.e := by
  simp [baseEdge]

theorem baseEdge_nonpayload
    (c : JohnsonPayloadEdge H K) {i : Fin K} (hi : i ≠ c.j) :
    baseEdge c i = Sum.inr (c.left.point i) := by
  simp [baseEdge, hi]

/-- Coordinate label permutation for a Johnson swap. -/
def labelPerm
    (πEquiv : E → Equiv.Perm Label)
    (c : JohnsonPayloadEdge H K) (i : Fin K) : Equiv.Perm Label :=
  if i = c.j then πEquiv c.e else Equiv.refl Label

@[simp]
theorem labelPerm_payload
    (πEquiv : E → Equiv.Perm Label)
    (c : JohnsonPayloadEdge H K) :
    labelPerm πEquiv c c.j = πEquiv c.e := by
  simp [labelPerm]

theorem labelPerm_nonpayload
    (πEquiv : E → Equiv.Perm Label)
    (c : JohnsonPayloadEdge H K) {i : Fin K} (hi : i ≠ c.j) :
    labelPerm πEquiv c i = Equiv.refl Label := by
  simp [labelPerm, hi]

variable [Fintype X] [Fintype Label] [Fintype E] [DecidableEq Label]

/--
Johnson local-view payload bundle data.

The hypothesis `hπ` says the base UG constraints are represented by actual permutations.  This is
needed because compressed table constraints are product permutations.
-/
def data
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (w : JohnsonPayloadEdge H K → NNReal)
    (hweight : 0 < ((∑ c : JohnsonPayloadEdge H K, w c) : ℝ)) :
    LocalViewPayloadBundleData H.withZeroIdentityLoops K where
  View := JohnsonPatch X K
  EdgeC := JohnsonPayloadEdge H K
  fintypeView := inferInstance
  fintypeEdgeC := inferInstance
  leftView c := c.left
  rightView c := c.rightPatch
  point A i := A.point i
  coordPerm _ := Equiv.refl (Fin K)
  labelPerm := labelPerm πEquiv
  baseEdge := baseEdge
  edge_src := by
    intro c i
    by_cases hi : i = c.j
    · rw [hi]
      simp [baseEdge, c.left_payload]
    · simp [baseEdge, hi]
  edge_tgt := by
    intro c i
    by_cases hi : i = c.j
    · rw [hi]
      simp [baseEdge]
    · rw [baseEdge_nonpayload c hi]
      simp [c.rightPatch_nonpayload hi]
  labelPerm_apply := by
    intro c i x
    by_cases hi : i = c.j
    · rw [hi]
      simp [labelPerm, baseEdge, hπ]
    · rw [labelPerm_nonpayload πEquiv c hi, baseEdge_nonpayload c hi]
      simp
  payloadCoord c := c.j
  w := w
  weightTotPos := hweight

/-- The natural context map for Johnson payload edges. -/
def context
    (c : JohnsonPayloadEdge H K) : JohnsonPayloadContext X K :=
  JohnsonPayloadContext.ofPayloadEdge c

/-- Payload-coordinate equation extracted from accepted compressed Johnson edges. -/
theorem compressed_payloadCoord_eq
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (w : JohnsonPayloadEdge H K → NNReal)
    (hweight : 0 < ((∑ c : JohnsonPayloadEdge H K, w c) : ℝ))
    {ℓ : JohnsonPatch X K → TableLabel Label K}
    {c : JohnsonPayloadEdge H K}
    (hcomp : (data πEquiv hπ w hweight).compressedUG.sat ℓ c) :
    ℓ c.rightPatch c.j = H.π c.e (ℓ c.left c.j) := by
  unfold LocalViewPayloadBundleData.compressedUG Games.Unique.UG.sat at hcomp
  have h := congrFun hcomp c.j
  simpa [data, labelPerm, baseEdge, tablePerm_apply_sigma, hπ] using h

/--
Pointwise context-rounding soundness for the Johnson payload bundle.
-/
theorem contextRoundingPayloadSound
    [Inhabited Label]
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (w : JohnsonPayloadEdge H K → NNReal)
    (hweight : 0 < ((∑ c : JohnsonPayloadEdge H K, w c) : ℝ)) :
    (data πEquiv hπ w hweight).ContextRoundingPayloadSound
      context
      (fun ℓ C => JohnsonPayloadContext.round ℓ C) := by
  intro ℓ c hcomp
  have horig :
      H.sat (JohnsonPayloadContext.round ℓ (context c)) c.e :=
    JohnsonPayloadContext.payloadSat_of_payloadCoordAccepted_contextRound ℓ c
    (compressed_payloadCoord_eq πEquiv hπ w hweight hcomp)
  simpa [LocalViewPayloadBundleData.payloadEdge, data, baseEdge, context] using
    (Games.Unique.UG.withZeroIdentityLoops_real_sat_iff H
      (JohnsonPayloadContext.round ℓ (context c)) c.e).2 horig

end JohnsonPayloadSampler

end

end UniqueGames.ConstantRegime
