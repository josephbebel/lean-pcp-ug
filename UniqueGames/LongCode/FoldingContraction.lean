import UniqueGames.LongCode.Folding

/-!
# Exactly folded labelings that factor through a retraction are translations

Let `h : V →+ G` and `C : G →+ V` be homomorphisms with `C (h r) = r`.  If a labeling
`F = g ∘ C : G → V` is exactly folded with respect to `h` (`F (x + h r) = F x + r`), then
`g t = t + g 0` for every `t`, and hence `F x = C x + g 0`
(`factor_through_contraction_eq_add`).
-/

namespace UniqueGames
section

noncomputable section

section

variable {G V : Type*}
variable [AddCommGroup G]
variable [AddCommGroup V]

variable (h : V →+ G)
variable (C : G →+ V)
variable (g : V → V)

/-- If `F = g ∘ C` is exactly folded w.r.t. `h`, and `C ∘ h = id`, then
`g (C x + r) = g (C x) + r` for all `x,r`. -/
theorem factor_add_of_exactlyFolded
    (hCh : ∀ r : V, C (h r) = r)
    (hfold : ExactlyFolded (h := h) (F := fun x : G => g (C x))) :
    ∀ x : G, ∀ r : V, g (C x + r) = g (C x) + r := by
  intro x r
  -- Apply exact folding at `x` and `r`, then rewrite `C (x + h r)` using additivity of `C`.
  have := hfold x r
  -- `C (x + h r) = C x + C (h r) = C x + r`.
  simpa [map_add, hCh r, add_assoc] using this

/-- Under the same hypotheses, `g` is an affine translation: `g t = g 0 + t` for all `t`. -/
theorem factor_eq_add_const_of_exactlyFolded
    (hCh : ∀ r : V, C (h r) = r)
    (hfold : ExactlyFolded (h := h) (F := fun x : G => g (C x))) :
    ∀ t : V, g t = g 0 + t := by
  intro t
  -- Use `x = 0`.
  have := factor_add_of_exactlyFolded (h := h) (C := C) (g := g) hCh hfold (x := (0 : G)) (r := t)
  simpa using this

/-- A convenient symmetric form: `g t = t + u` where `u := g 0`. -/
theorem factor_eq_const_add_of_exactlyFolded
    (hCh : ∀ r : V, C (h r) = r)
    (hfold : ExactlyFolded (h := h) (F := fun x : G => g (C x))) :
    ∀ t : V, g t = t + g 0 := by
  intro t
  simpa [add_comm] using (factor_eq_add_const_of_exactlyFolded (h := h) (C := C) (g := g) hCh hfold t)

/-- Consequently, `F = g ∘ C` equals `C + u` with `u := g 0`. -/
theorem factor_through_contraction_eq_add
    (hCh : ∀ r : V, C (h r) = r)
    (hfold : ExactlyFolded (h := h) (F := fun x : G => g (C x))) :
    ∀ x : G, g (C x) = C x + g 0 := by
  intro x
  simpa using (factor_eq_const_add_of_exactlyFolded (h := h) (C := C) (g := g) hCh hfold (C x))

end

end

end
end UniqueGames
