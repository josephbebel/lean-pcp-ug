import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

/-!
# Counting fibres of linear maps on finite tuples

A nonempty fibre is a translate of the kernel. Applying a linear map to each
coordinate multiplies every nonempty tuple fibre by the same factor.
-/

namespace ForMathlib

noncomputable section

variable {K : Type*} [Field K]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable {U : Type*} [AddCommGroup U] [Module K U]

/-- A nonempty fiber of a linear map is in bijection with its kernel. -/
def linearFiberEquivKer (g : W →ₗ[K] U) {u : U} {w0 : W} (hw0 : g w0 = u) :
    {w : W // g w = u} ≃ LinearMap.ker g where
  toFun w := ⟨w.1 - w0, by simp [LinearMap.mem_ker, map_sub, w.2, hw0]⟩
  invFun k := ⟨k.1 + w0, by simp [map_add, hw0, LinearMap.mem_ker.1 k.2]⟩
  left_inv w := by ext; simp
  right_inv k := by ext; simp

/-- The tuples mapping to a fixed tuple in the image are counted by the kernel. -/
theorem card_tupleFiber (g : W →ₗ[K] U) {m : ℕ} (y : Fin m → U)
    (hy : ∀ j, y j ∈ LinearMap.range g) :
    Nat.card {t : Fin m → W // (fun j => g (t j)) = y} =
      Nat.card (LinearMap.ker g) ^ m := by
  classical
  have e1 : {t : Fin m → W // (fun j => g (t j)) = y} ≃
      {t : Fin m → W // ∀ j, g (t j) = y j} :=
    Equiv.subtypeEquivRight (fun _ => funext_iff)
  have e2 : {t : Fin m → W // ∀ j, g (t j) = y j} ≃ ∀ j : Fin m, {w : W // g w = y j} :=
    Equiv.subtypePiEquivPi (p := fun (j : Fin m) (w : W) => g w = y j)
  have e3 : ∀ j : Fin m, {w : W // g w = y j} ≃ LinearMap.ker g := fun j =>
    linearFiberEquivKer g (LinearMap.mem_range.1 (hy j)).choose_spec
  rw [Nat.card_congr (e1.trans (e2.trans (Equiv.piCongrRight e3))), Nat.card_pi]
  simp

/-- Counting the `W`-tuples whose image spans `M`: the image tuple ranges over the
spanning tuples of `M`, and each is hit `|ker g| ^ m` times. -/
theorem card_spanPreimage [Finite W] [Finite U] (g : W →ₗ[K] U) {m : ℕ}
    (M : Submodule K U) (hM : M ≤ LinearMap.range g) :
    Nat.card {t : Fin m → W // Submodule.span K (Set.range (fun j => g (t j))) = M} =
      Nat.card (LinearMap.ker g) ^ m *
        Nat.card {y : Fin m → U // Submodule.span K (Set.range y) = M} := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  have _ : Fintype U := Fintype.ofFinite U
  set s : Finset (Fin m → W) :=
    Finset.univ.filter fun t => Submodule.span K (Set.range (fun j => g (t j))) = M with hs
  set T : Finset (Fin m → U) :=
    Finset.univ.filter fun y => Submodule.span K (Set.range y) = M with hT
  have hmaps : ∀ t ∈ s, (fun j => g (t j)) ∈ T := by
    intro t ht
    rw [hT, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2⟩
  have hfiber : ∀ y ∈ T,
      (s.filter fun t => (fun j => g (t j)) = y).card = Nat.card (LinearMap.ker g) ^ m := by
    intro y hy
    have hyspan : Submodule.span K (Set.range y) = M := (Finset.mem_filter.1 hy).2
    have hyrange : ∀ j, y j ∈ LinearMap.range g := by
      intro j
      exact hM (hyspan ▸ Submodule.subset_span ⟨j, rfl⟩)
    have hset : (s.filter fun t => (fun j => g (t j)) = y) =
        Finset.univ.filter fun t : Fin m → W => (fun j => g (t j)) = y := by
      apply Finset.ext
      intro t
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hteq
      rw [hteq, hyspan]
    rw [hset, ← card_tupleFiber g y hyrange, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have key : s.card = Nat.card (LinearMap.ker g) ^ m * T.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsc : Nat.card {t : Fin m → W //
      Submodule.span K (Set.range (fun j => g (t j))) = M} = s.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hs]
  have hTc : Nat.card {y : Fin m → U // Submodule.span K (Set.range y) = M} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hT]
  rw [hsc, hTc, key]

end

end ForMathlib
