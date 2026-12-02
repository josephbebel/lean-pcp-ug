import Mathlib.Logic.Equiv.Fin.Basic
import Probability.FDist.Equiv
import Probability.FDist.Iid

/-!
# Flattening iid block samples

An `r`-fold iid sample of `n`-fold iid blocks has the same law as one iid sample over `r * n`
coordinates, after flattening the two finite indices with `finBlockEquiv`. This reshaping is used
in the formalization of Rao's parallel repetition theorem.
-/

namespace Probability

noncomputable section

open scoped BigOperators

@[simp]
theorem finProdFinEquiv_divNat {r n : ℕ} (i : Fin r) (j : Fin n) :
    (finProdFinEquiv (i, j)).divNat = i := by
  exact congrArg Prod.fst (finProdFinEquiv.left_inv (i, j))

@[simp]
theorem finProdFinEquiv_modNat {r n : ℕ} (i : Fin r) (j : Fin n) :
    (finProdFinEquiv (i, j)).modNat = j := by
  exact congrArg Prod.snd (finProdFinEquiv.left_inv (i, j))

/-- Flatten an `r`-tuple of `n`-tuples into one `(r * n)`-tuple. -/
def finBlockEquiv (r n : ℕ) (α : Type*) : (Fin r → Fin n → α) ≃ (Fin (r * n) → α) :=
  (Equiv.curry (Fin r) (Fin n) α).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl α))

@[simp]
theorem finBlockEquiv_apply_pair {r n : ℕ} {α : Type*}
    (xss : Fin r → Fin n → α) (i : Fin r) (j : Fin n) :
    finBlockEquiv r n α xss (finProdFinEquiv (i, j)) = xss i j := by
  simp [finBlockEquiv]

@[simp]
theorem finBlockEquiv_apply_divNat_modNat {r n : ℕ} {α : Type*}
    (xss : Fin r → Fin n → α) (k : Fin (r * n)) :
    finBlockEquiv r n α xss k = xss k.divNat k.modNat := by
  simp [finBlockEquiv, finProdFinEquiv_symm_apply]

@[simp]
theorem finBlockEquiv_symm_apply {r n : ℕ} {α : Type*}
    (xs : Fin (r * n) → α) (i : Fin r) (j : Fin n) :
    (finBlockEquiv r n α).symm xs i j = xs (finProdFinEquiv (i, j)) := by
  simp [finBlockEquiv]

@[simp]
theorem finBlockEquiv_symm_divNat_modNat {r n : ℕ} {α : Type*}
    (xss : Fin r → Fin n → α) :
    (finBlockEquiv r n α).symm (fun k : Fin (r * n) => xss k.divNat k.modNat) = xss := by
  funext i j
  simp

namespace FDist

variable {α : Type*} [Fintype α]

/-- An iid sample of iid blocks flattens to the iid sample on the product index set. -/
theorem iid_iid_flatten (μ : FDist α) (r n : ℕ) :
    (FDist.iid (FDist.iid μ n) r).map (finBlockEquiv r n α) = FDist.iid μ (r * n) := by
  classical
  apply FDist.ext
  intro xs
  rw [FDist.map_equiv_apply]
  simp [FDist.iid_apply_pointwise, finBlockEquiv]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv finProdFinEquiv
    (fun p : Fin r × Fin n => μ.p (xs (finProdFinEquiv p)))
    (fun i : Fin (r * n) => μ.p (xs i))
    (by intro p; rfl)

end FDist

end

end Probability
