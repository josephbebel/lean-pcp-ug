import PCP.BGHSV05.EccStar.Program.FrontierRecursiveQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Envelope

/-! Uniform encoded-state bounds for the recursive query controller. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

def recursiveQueryActiveLength {α : Type} (enc : α ↪ List Bool) (empty : α)
    (q : RecursiveQuery) : ℕ :=
  8 * (recursiveQueryEncoding q).length + 8 + (enc empty).length

theorem recursiveQueryActiveLength_le {α : Type} (enc : α ↪ List Bool) (empty : α)
    (q p : RecursiveQuery) (o : RecursiveNodeOffsets)
    (hk : p.1 ≤ q.1) (hv : p.2 ≤ q.2)
    (ho : (o.getD (0, 0)).1 ≤ q.2) (hv' : (o.getD (0, 0)).2 ≤ q.2) :
    (recursiveQueryStateEncodingFor enc (some p, o, empty)).length ≤
      recursiveQueryActiveLength enc empty q := by
  have hsk := Nat.size_le_size hk
  have hsv := Nat.size_le_size hv
  have hso := Nat.size_le_size ho
  have hsv' := Nat.size_le_size hv'
  cases o <;> simp only [recursiveQueryActiveLength, recursiveQueryStateEncodingFor,
    recursiveQueryEncoding, recursiveNodeOffsetsEncoding, length_encPair, encOption_none,
    encOption_some, List.length_nil, List.length_cons, length_encNat_eq_size, Option.getD_some] at *
  all_goals omega

theorem recursiveChildVariableOffset_le (f : RecursiveChildLayout) :
    recursiveChildVariableOffset f ≤ recursiveChildOffset f := by
  unfold recursiveChildVariableOffset recursiveChildOffset
  omega

/-- Each live query's address and accumulated offset fit in the initial address register.
The transition out of that live state has polynomial encoded length, and then stays fixed. -/
theorem recursiveQueryStepWith_polyBounded_states {α : Type} {enc : α ↪ List Bool} (empty : α)
    {applyOffsets : RecursiveNodeOffsets × α → α}
    {route : RecursiveQuery → RecursiveQueryRouteFor α}
    (hstep : ComputableInPolyTime (recursiveQueryStepWith empty applyOffsets route)
      (recursiveQueryStateEncodingFor enc) (recursiveQueryStateEncodingFor enc))
    (hcharge : ∀ q f a, (route q).1 = some (f, a) → a + recursiveChildOffset f ≤ q.2) :
    ∃ bound : RecursiveQuery → ℕ,
      PolyBounded (fun q => (recursiveQueryEncoding q).length) bound ∧
      ∀ q j, (recursiveQueryStateEncodingFor enc
        ((recursiveQueryStepWith empty applyOffsets route)^[j] (recursiveQueryStartWith empty q))).length ≤
        bound q := by
  let E := recursiveQueryStateEncodingFor enc
  let A := recursiveQueryActiveLength enc empty
  let step := recursiveQueryStepWith empty applyOffsets route
  obtain ⟨c, d, hp⟩ := hstep.polyBounded_length.exists_le
  let B := fun q => A q + c * (A q + 1) ^ d
  have hA : PolyBounded (fun q => (recursiveQueryEncoding q).length) A := by
    exact (((PolyBounded.const 8).mul PolyBounded.self).add
      (PolyBounded.const 8)).add (PolyBounded.const (enc empty).length)
  have hB : PolyBounded (fun q => (recursiveQueryEncoding q).length) B :=
    hA.add ((PolyBounded.const c).mul ((hA.add (PolyBounded.const 1)).pow d))
  refine ⟨B, hB, fun q j => ?_⟩
  let live := fun p : RecursiveQuery => fun o : RecursiveNodeOffsets =>
    p.1 ≤ q.1 ∧ p.2 + (o.getD (0, 0)).1 ≤ q.2 ∧
      (o.getD (0, 0)).2 ≤ (o.getD (0, 0)).1
  have hlive (p : RecursiveQuery) (o : RecursiveNodeOffsets) (h : live p o) :
      (E (some p, o, empty)).length ≤ A q := by
    apply recursiveQueryActiveLength_le enc empty q p o h.1
    · have := h.2.1
      omega
    · have := h.2.1
      omega
    · have := h.2.1
      have := h.2.2
      omega
  have hfull : ∀ j,
      let s := (step^[j]) (recursiveQueryStartWith empty q)
      (s.1 = none ∧ (E s).length ≤ B q) ∨
        ∃ p o, s = (some p, o, empty) ∧ live p o := by
    intro j
    induction j with
    | zero => exact Or.inr ⟨q, none, rfl, by simp [live]⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨hstop, hsize⟩ | ⟨p, o, hstate, h⟩
      · have he : step ((step^[j]) (recursiveQueryStartWith empty q)) =
            (step^[j]) (recursiveQueryStartWith empty q) := by
          simp [step, hstop]
        rw [he]
        exact Or.inl ⟨hstop, hsize⟩
      · rw [hstate]
        cases hr : (route p).1 with
        | none =>
          left
          constructor
          · simp [step, hr]
          · have hsize := hp (some p, o, empty)
            exact hsize.trans ((Nat.mul_le_mul_left c
              (Nat.pow_le_pow_left (Nat.add_le_add_right (hlive p o h) 1) d)).trans
                (Nat.le_add_left _ _))
        | some fa =>
          obtain ⟨f, a⟩ := fa
          refine Or.inr ⟨(p.1 - 1, a), advanceRecursiveOffsets (o, f), ?_, ?_⟩
          · simp [step, hr]
          · refine ⟨(Nat.sub_le ..).trans h.1, ?_, ?_⟩
            · have hd := hcharge p f a hr
              have hp := h.2.1
              change a + ((o.getD (0, 0)).1 + recursiveChildOffset f) ≤ q.2
              omega
            · exact Nat.add_le_add_left (recursiveChildVariableOffset_le f) _
  rcases hfull j with ⟨_, hsize⟩ | ⟨p, o, he, h⟩
  · exact hsize
  · change (E ((step^[j]) (recursiveQueryStartWith empty q))).length ≤ B q
    rw [he]
    exact (hlive p o h).trans (Nat.le_add_right _ _)

theorem computableInPolyTime_recursiveDescriptorQueryAnswer_of_charge
    {route : RecursiveQuery → RecursiveQueryRouteFor EccNodeDescriptor}
    (hroute : ComputableInPolyTime route recursiveQueryEncoding
      (recursiveQueryRouteEncodingFor eccNodeDescriptorEncoding))
    (hcharge : ∀ q f a, (route q).1 = some (f, a) → a + recursiveChildOffset f ≤ q.2) :
    ComputableInPolyTime (recursiveDescriptorQueryAnswer route) recursiveQueryEncoding
      eccNodeDescriptorEncoding := by
  obtain ⟨_, hb, hs⟩ := recursiveQueryStepWith_polyBounded_states (0, none, [])
    (computableInPolyTime_recursiveDescriptorQueryStep hroute) hcharge
  exact computableInPolyTime_recursiveDescriptorQueryAnswer hroute hb (fun q j _ => hs q j)

end PCP.BGHSV05
