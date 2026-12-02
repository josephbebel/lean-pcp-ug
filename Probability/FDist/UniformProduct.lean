import Probability.FDist.Pi.Coordinatewise

/-! # Uniform product distributions and i.i.d. samples -/

namespace Probability.FDist

/-- Product of finite uniform distributions is uniform on the product. -/
theorem uniform_prod {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (uniform α).prod (uniform β) = uniform (α × β) := by
  classical
  ext z
  rw [Probability.FDist.prod_apply]
  simp [uniform, Fintype.card_prod, mul_comm]

/-- I.i.d. uniform samples form a uniform tuple. -/
theorem iid_uniform_eq_uniform {α : Type*} [Fintype α] [Nonempty α] (n : ℕ) :
    iid (uniform α) n = uniform (Fin n → α) := by
  rw [iid_eq_pi, pi_uniform]

end Probability.FDist
