import UniqueGames.ConstantRegime.CompressedQary.Johnson.Patch
import Games.Unique.ZeroIdentityLoops

/-!
# UniqueGames.ConstantRegime.CompressedQary.Johnson.PayloadEdge

Payload edges for the Johnson-swap local-view sampler.

A Johnson payload edge records a base UG edge `e`, a payload coordinate `j`, and a left injective
patch whose `j`th point is the source of `e`; the nonpayload points avoid the target of `e`, so
replacing coordinate `j` by the target still gives an injective patch.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Data for one Johnson swap around a distinguished payload coordinate. -/
structure JohnsonPayloadEdge
    {X Label E : Type} (H : Games.Unique.UG X Label E) (K : ℕ) where
  e : E
  j : Fin K
  left : JohnsonPatch X K
  left_payload : left.point j = H.src e
  target_fresh : ∀ i : Fin K, i ≠ j → left.point i ≠ H.tgt e

namespace JohnsonPayloadEdge

variable {X Label E : Type} {H : Games.Unique.UG X Label E} {K : ℕ}

instance instFintype
    [Fintype X] [Fintype E] :
    Fintype (JohnsonPayloadEdge H K) := by
  classical
  let Raw :=
    Σ e : E, Σ j : Fin K,
      {left : JohnsonPatch X K //
        left.point j = H.src e ∧
          ∀ i : Fin K, i ≠ j → left.point i ≠ H.tgt e}
  let eRaw : Raw ≃ JohnsonPayloadEdge H K := {
    toFun r := {
      e := r.1
      j := r.2.1
      left := r.2.2.1
      left_payload := r.2.2.2.1
      target_fresh := r.2.2.2.2
    }
    invFun c := ⟨c.e, c.j, ⟨c.left, c.left_payload, c.target_fresh⟩⟩
    left_inv r := by
      cases r with
      | mk e r =>
          cases r with
          | mk j left =>
              cases left
              rfl
    right_inv c := by
      cases c
      rfl
  }
  exact Fintype.ofEquiv Raw eRaw

/-- The right tuple is obtained by replacing the payload coordinate with the edge target. -/
def rightPoint
    (c : JohnsonPayloadEdge H K) (i : Fin K) : X :=
  if i = c.j then H.tgt c.e else c.left.point i

@[simp]
theorem rightPoint_payload
    (c : JohnsonPayloadEdge H K) :
    c.rightPoint c.j = H.tgt c.e := by
  simp [rightPoint]

theorem rightPoint_nonpayload
    (c : JohnsonPayloadEdge H K) {i : Fin K} (hi : i ≠ c.j) :
    c.rightPoint i = c.left.point i := by
  simp [rightPoint, hi]

theorem rightPoint_injective
    (c : JohnsonPayloadEdge H K) :
    Function.Injective c.rightPoint := by
  intro i k hik
  by_cases hi : i = c.j
  · by_cases hk : k = c.j
    · exact hi.trans hk.symm
    · have hfresh := c.target_fresh k hk
      rw [hi] at hik
      rw [c.rightPoint_payload, c.rightPoint_nonpayload hk] at hik
      exact False.elim (hfresh hik.symm)
  · by_cases hk : k = c.j
    · have hfresh := c.target_fresh i hi
      rw [hk] at hik
      rw [c.rightPoint_nonpayload hi, c.rightPoint_payload] at hik
      exact False.elim (hfresh hik)
    · rw [c.rightPoint_nonpayload hi, c.rightPoint_nonpayload hk] at hik
      exact c.left.inj hik

/-- The right Johnson patch after swapping source for target at the payload coordinate. -/
def rightPatch
    (c : JohnsonPayloadEdge H K) : JohnsonPatch X K where
  point := c.rightPoint
  inj := c.rightPoint_injective

@[simp]
theorem rightPatch_payload
    (c : JohnsonPayloadEdge H K) :
    c.rightPatch.point c.j = H.tgt c.e := by
  simp [rightPatch]

theorem rightPatch_nonpayload
    (c : JohnsonPayloadEdge H K) {i : Fin K} (hi : i ≠ c.j) :
    c.rightPatch.point i = c.left.point i := by
  exact c.rightPoint_nonpayload hi

@[simp]
theorem left_payload_point
    (c : JohnsonPayloadEdge H K) :
    c.left.point c.j = H.src c.e :=
  c.left_payload

end JohnsonPayloadEdge

end

end UniqueGames.ConstantRegime
