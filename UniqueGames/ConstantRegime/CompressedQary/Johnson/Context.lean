import UniqueGames.ConstantRegime.CompressedQary.Johnson.PayloadEdge

/-!
# UniqueGames.ConstantRegime.CompressedQary.Johnson.Context

Nonpayload contexts for Johnson-swap local views.

A context is the payload coordinate together with the other `K - 1` points.  Inserting a fresh
payload point into the context reconstructs a Johnson patch.  For a `JohnsonPayloadEdge`, inserting
the base-edge source reconstructs the left patch, and inserting the target reconstructs the right
patch.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The nonpayload context of a Johnson patch around a distinguished coordinate. -/
structure JohnsonPayloadContext (X : Type) (K : ℕ) where
  j : Fin K
  core : {i : Fin K // i ≠ j} → X
  core_inj : Function.Injective core
  deriving Fintype

namespace JohnsonPayloadContext

variable {X Label E : Type} {H : Games.Unique.UG X Label E} {K : ℕ}

/-- Insert a payload point into a context. -/
def insertPoint
    (C : JohnsonPayloadContext X K) (x : X) (i : Fin K) : X :=
  if h : i = C.j then x else C.core ⟨i, h⟩

@[simp]
theorem insertPoint_payload
    (C : JohnsonPayloadContext X K) (x : X) :
    C.insertPoint x C.j = x := by
  simp [insertPoint]

theorem insertPoint_nonpayload
    (C : JohnsonPayloadContext X K) (x : X) {i : Fin K} (hi : i ≠ C.j) :
    C.insertPoint x i = C.core ⟨i, hi⟩ := by
  simp [insertPoint, hi]

theorem insertPoint_injective
    (C : JohnsonPayloadContext X K) (x : X)
    (hfresh : ∀ i : {i : Fin K // i ≠ C.j}, C.core i ≠ x) :
    Function.Injective (C.insertPoint x) := by
  intro i k hik
  by_cases hi : i = C.j
  · by_cases hk : k = C.j
    · exact hi.trans hk.symm
    · have hfresh_k := hfresh ⟨k, hk⟩
      rw [hi] at hik
      rw [C.insertPoint_payload, C.insertPoint_nonpayload x hk] at hik
      exact False.elim (hfresh_k hik.symm)
  · by_cases hk : k = C.j
    · have hfresh_i := hfresh ⟨i, hi⟩
      rw [hk] at hik
      rw [C.insertPoint_nonpayload x hi, C.insertPoint_payload] at hik
      exact False.elim (hfresh_i hik)
    · have hcore :
          C.core ⟨i, hi⟩ = C.core ⟨k, hk⟩ := by
        simpa [C.insertPoint_nonpayload x hi, C.insertPoint_nonpayload x hk] using hik
      have hsub := C.core_inj hcore
      exact congrArg Subtype.val hsub

/-- Insert a fresh payload point into a context to get a Johnson patch. -/
def insertPatch
    (C : JohnsonPayloadContext X K) (x : X)
    (hfresh : ∀ i : {i : Fin K // i ≠ C.j}, C.core i ≠ x) :
    JohnsonPatch X K where
  point := C.insertPoint x
  inj := C.insertPoint_injective x hfresh

@[simp]
theorem insertPatch_payload
    (C : JohnsonPayloadContext X K) (x : X)
    (hfresh : ∀ i : {i : Fin K // i ≠ C.j}, C.core i ≠ x) :
    (C.insertPatch x hfresh).point C.j = x := by
  simp [insertPatch]

theorem insertPatch_nonpayload
    (C : JohnsonPayloadContext X K) (x : X)
    (hfresh : ∀ i : {i : Fin K // i ≠ C.j}, C.core i ≠ x)
    {i : Fin K} (hi : i ≠ C.j) :
    (C.insertPatch x hfresh).point i = C.core ⟨i, hi⟩ := by
  exact C.insertPoint_nonpayload x hi

/-- The nonpayload context underlying one Johnson payload edge. -/
def ofPayloadEdge
    (c : JohnsonPayloadEdge H K) : JohnsonPayloadContext X K where
  j := c.j
  core i := c.left.point i.1
  core_inj := by
    intro i k hik
    apply Subtype.ext
    exact c.left.inj hik

theorem source_fresh_ofPayloadEdge
    (c : JohnsonPayloadEdge H K) :
    ∀ i : {i : Fin K // i ≠ (ofPayloadEdge c).j},
      (ofPayloadEdge c).core i ≠ H.src c.e := by
  intro i hi
  have hpoint :
      c.left.point i.1 = c.left.point c.j := by
    have hsrc : c.left.point i.1 = H.src c.e := by
      simpa [ofPayloadEdge] using hi
    rw [hsrc, c.left_payload]
  exact i.2 (c.left.inj hpoint)

theorem target_fresh_ofPayloadEdge
    (c : JohnsonPayloadEdge H K) :
    ∀ i : {i : Fin K // i ≠ (ofPayloadEdge c).j},
      (ofPayloadEdge c).core i ≠ H.tgt c.e := by
  intro i
  exact c.target_fresh i.1 i.2

theorem insertPatch_source_ofPayloadEdge
    (c : JohnsonPayloadEdge H K) :
    (ofPayloadEdge c).insertPatch (H.src c.e) (source_fresh_ofPayloadEdge c) = c.left := by
  ext i
  by_cases hi : i = c.j
  · rw [hi]
    change
      ((ofPayloadEdge c).insertPatch (H.src c.e) (source_fresh_ofPayloadEdge c)).point
          (ofPayloadEdge c).j =
        c.left.point c.j
    rw [(ofPayloadEdge c).insertPatch_payload (H.src c.e) (source_fresh_ofPayloadEdge c)]
    exact c.left_payload.symm
  · rw [(ofPayloadEdge c).insertPatch_nonpayload (H.src c.e)
      (source_fresh_ofPayloadEdge c) hi]
    rfl

theorem insertPatch_target_ofPayloadEdge
    (c : JohnsonPayloadEdge H K) :
    (ofPayloadEdge c).insertPatch (H.tgt c.e) (target_fresh_ofPayloadEdge c) =
      c.rightPatch := by
  ext i
  by_cases hi : i = c.j
  · rw [hi]
    change
      ((ofPayloadEdge c).insertPatch (H.tgt c.e) (target_fresh_ofPayloadEdge c)).point
          (ofPayloadEdge c).j =
        c.rightPatch.point c.j
    rw [(ofPayloadEdge c).insertPatch_payload (H.tgt c.e) (target_fresh_ofPayloadEdge c)]
    exact c.rightPatch_payload.symm
  · rw [(ofPayloadEdge c).insertPatch_nonpayload (H.tgt c.e)
      (target_fresh_ofPayloadEdge c) hi]
    exact (c.rightPatch_nonpayload hi).symm

end JohnsonPayloadContext

end

end UniqueGames.ConstantRegime
