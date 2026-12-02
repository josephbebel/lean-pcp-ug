import Grassmann.DegreeOne.Basic

/-!
# Relabelling a Boolean degree-one coordinate system

A bijection of the domain and a bijection of the coordinate indices transport
the Boolean condition and reindex the degree-one expansion.
-/

namespace Grassmann.DegreeOne

open scoped BigOperators

/-- A coordinate-preserving pair of equivalences transports Boolean degree one. -/
theorem isBooleanDegreeOne_comp_equiv_iff
    {D E ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : D ≃ E) (r : ι ≃ κ) (coord : ι → D → ℝ) (coord' : κ → E → ℝ)
    (hcoord : ∀ i x, coord' (r i) (e x) = coord i x) (f : E → ℝ) :
    IsBooleanDegreeOne coord (f ∘ e) ↔ IsBooleanDegreeOne coord' f := by
  constructor
  · rintro ⟨hbool, c, coeff, hcoeff⟩
    refine ⟨fun y => ?_, c, coeff ∘ r.symm, fun y => ?_⟩
    · obtain ⟨x, rfl⟩ := e.surjective y
      exact hbool x
    · obtain ⟨x, rfl⟩ := e.surjective y
      change (f ∘ e) x = _
      rw [hcoeff x]
      congr 1
      have hsum := r.sum_comp (fun j => coeff (r.symm j) * coord' j (e x))
      simpa only [Function.comp_apply, r.symm_apply_apply, hcoord] using hsum
  · rintro ⟨hbool, c, coeff, hcoeff⟩
    refine ⟨fun x => hbool (e x), c, coeff ∘ r, fun x => ?_⟩
    change f (e x) = _
    rw [hcoeff (e x)]
    congr 1
    have hsum := r.sum_comp (fun j => coeff j * coord' j (e x))
    simpa only [Function.comp_apply, hcoord] using hsum.symm

end Grassmann.DegreeOne
