import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-! Finite modifications of Frontier polynomial-time functions. -/

namespace ForMathlib

open Turing.MultiTapeTM

/-- Change a polynomial-time function on a finite set. The lookup returns an option so an
exception is distinguishable from the fallback even when their outputs have the same encoding
length. -/
theorem computableInPolyTime_of_eqOn_compl_finite {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f g : α → β}
    {exceptions : Set α} (hfinite : exceptions.Finite)
    (hg : ComputableInPolyTime g encA encB) (heq : Set.EqOn f g exceptionsᶜ) :
    ComputableInPolyTime f encA encB := by
  classical
  let lookup (a : α) : Option β := if a ∈ exceptions then some (f a) else none
  have hf : {a | lookup a ≠ none}.Finite := hfinite.subset fun a ha => by
    by_contra ha'
    exact ha (ite_eq_right ha')
  obtain ⟨time, htime⟩ := computableInTimeAndSpace_of_exists_finite_ne
    (encIn := encA) (encOut := encOption encB) ⟨none, hf⟩
  have hlookup : ComputableInPolyTime lookup encA (encOption encB) :=
    ⟨fun _ => time, fun _ => 0,
      Cslib.polynomiallyBounded_iff_le.mpr ⟨time, 0, fun _ => by simp⟩,
      Cslib.polynomiallyBounded_iff_le.mpr ⟨0, 0, fun _ => le_rfl⟩, htime⟩
  have hvalue : ComputableInPolyTime Prod.snd (encPair encA encB) encB :=
    ComputableInPolyTime.snd encA encB
  apply (@ComputableInPolyTime.optionElimWithInput
    (α := α) (β := β) (γ := β)
    (encA := encA) (encB := encB) (encC := encB)
    (value := lookup) (fallback := g) (body := fun _ b => b) hlookup hg hvalue).of_enc_eq
  intro a
  by_cases ha : a ∈ exceptions
  · simp [lookup, ha]
  · simp [lookup, ha, heq ha]

end ForMathlib
