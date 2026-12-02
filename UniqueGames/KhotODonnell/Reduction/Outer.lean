import UniqueGames.KhotODonnell.Analytic.Kernel
import UniqueGames.LongCode.Verifier

/-!
# Permutation pullbacks

The reduction of Khot–Kindler–Mossel–O'Donnell (KKMO), which Khot–O'Donnell follow, places a
copy of the cube `{±1}^R` at every right vertex of a Unique Games instance, and reads the copy at
`v` through the constraint permutation `π` on the edge that reaches it.  This file proves the
facts about that pullback which the reduction uses.

Everything here is easy *because the games are unique*: `π` is a bijection on labels, so pulling
back along it is an isometry of the cube that relabels Fourier frequencies,
`f̂(S) ↦ f̂(π(S))`.  In particular a dictator pulls back to a dictator.  The corresponding step in a
general (non-unique) projection game needs Håstad's parity image `PCP.Hastad.Fourier.parityImage`.

The outer instance is `UniqueGames.LongCodeOuter R D` — a left-regular bipartite game with
`edgePerm u k : Equiv.Perm (Fin R)` — which is exactly KKMO's outer instance.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

variable {R : ℕ}

/-- Permuting the coordinates of the cube. -/
def permCube (π : Equiv.Perm (Fin R)) : Ω (Fin R) ≃ Ω (Fin R) where
  toFun x := fun i => x (π.symm i)
  invFun y := fun i => y (π i)
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

@[simp] lemma permCube_apply (π : Equiv.Perm (Fin R)) (x : Ω (Fin R)) (i : Fin R) :
    permCube π x i = x (π.symm i) := rfl

@[simp] lemma permCube_symm_apply (π : Equiv.Perm (Fin R)) (y : Ω (Fin R)) (i : Fin R) :
    (permCube π).symm y i = y (π i) := rfl

/-- Reading the cube at a right vertex through the edge permutation `π`. -/
def koPullback (π : Equiv.Perm (Fin R)) (f : Ω (Fin R) → ℝ) : Ω (Fin R) → ℝ :=
  fun x => f (permCube π x)

lemma koPullback_abs_le {π : Equiv.Perm (Fin R)} {f : Ω (Fin R) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (x : Ω (Fin R)) : |koPullback π f x| ≤ 1 := hf _

/-- Characters transform by relabelling the frequency. -/
lemma chi_comp_perm (π : Equiv.Perm (Fin R)) (S : Finset (Fin R)) (y : Ω (Fin R)) :
    χ (S.image π) y = χ S (fun i => y (π i)) := by
  classical
  show ∏ j ∈ S.image π, sgn (y j) = ∏ i ∈ S, sgn (y (π i))
  exact Finset.prod_image fun a _ b _ h => π.injective h

/-- **Pulling back relabels frequencies**: `(f ∘ π)^(S) = f̂(π S)`. -/
theorem fhat_koPullback (π : Equiv.Perm (Fin R)) (f : Ω (Fin R) → ℝ) (S : Finset (Fin R)) :
    fhat (koPullback π f) S = fhat f (S.image π) := by
  classical
  have hg : ∀ x : Ω (Fin R),
      (fun y : Ω (Fin R) => f y * χ S (fun i => y (π i))) (permCube π x)
        = koPullback π f x * χ S x := by
    intro x
    show f (permCube π x) * χ S (fun i => permCube π x (π i)) = koPullback π f x * χ S x
    have hx : (fun i => permCube π x (π i)) = x := by funext i; simp
    rw [hx]
    rfl
  have hsum := Equiv.sum_comp (permCube π)
    (fun y : Ω (Fin R) => f y * χ S (fun i => y (π i)))
  show avg (fun x => koPullback π f x * χ S x) = avg (fun y => f y * χ (S.image π) y)
  rw [avg, avg]
  congr 1
  rw [← Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hg x, hsum]
  exact Finset.sum_congr rfl fun y _ => by rw [chi_comp_perm]

/-- The level-1 form, which is the only one the reduction uses. -/
lemma fhat_koPullback_singleton (π : Equiv.Perm (Fin R)) (f : Ω (Fin R) → ℝ) (i : Fin R) :
    fhat (koPullback π f) ({i} : Finset (Fin R)) = fhat f ({π i} : Finset (Fin R)) := by
  classical
  rw [fhat_koPullback, Finset.image_singleton]

/-- **A dictator pulls back to a dictator.**  This is what makes completeness work. -/
lemma koPullback_chi_singleton (π : Equiv.Perm (Fin R)) (a : Fin R) :
    koPullback π (χ ({a} : Finset (Fin R))) = χ ({π.symm a} : Finset (Fin R)) := by
  funext x
  show ∏ i ∈ ({a} : Finset (Fin R)), sgn (permCube π x i)
      = ∏ i ∈ ({π.symm a} : Finset (Fin R)), sgn (x i)
  rw [Finset.prod_singleton, Finset.prod_singleton]
  rfl

end

end UniqueGames.KhotODonnell
