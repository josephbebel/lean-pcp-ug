import UniqueGames.AKKSTV.Basic

/-!
# Claim 2.7: the rounding's per-edge failure probability

Reference: Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi, §2.3, Claim 2.7.

Conditioned on the pivot vertex `u`, the rounding assigns `Λ(v) = σ_{uv}(i)` where `i` is drawn
with probability `‖uᵢ‖²`.  The constraint on an edge `e = (v, w)` fails exactly when the
permutation

`τ = σ_{uw}⁻¹ ∘ π_{vw} ∘ σ_{uv}`

moves `i`, so the failure probability is `∑ᵢ ‖uᵢ‖² · [τ(i) ≠ i]`.  Two observations turn that
into the claim:

* **orthogonality** at the pivot converts the failure mass into half a sum of squared
  displacements, `∑ᵢ ‖uᵢ‖²·[τ(i) ≠ i] = ½ ∑ᵢ ‖uᵢ − u_{τ(i)}‖²` — with *equality*, not just `≤`;
* a **three-term triangle inequality** splits `uᵢ − u_{τ(i)}` through `v_{σ_{uv}(i)}` and
  `w_{π(σ_{uv}(i))}`, giving `3(ρ(u,v) + η_e + ρ(u,w))`.
-/

namespace UniqueGames.AKKSTV

open SDP
open scoped BigOperators InnerProductSpace

noncomputable section

variable {V Lab H : Type*}
variable [Fintype V] [Fintype Lab] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ## Two elementary inequalities -/

omit [InnerProductSpace ℝ H] in
/-- `‖a + b + c‖² ≤ 3(‖a‖² + ‖b‖² + ‖c‖²)` — the squared three-term triangle inequality. -/
theorem norm_add_three_sq_le (a b c : H) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    le_trans (norm_add_le _ _) (by simpa using add_le_add_right (norm_add_le a b) ‖c‖)
  have hnn : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, htri, hnn,
    sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

variable (L : VectorLabeling V Lab H)

/-- **Orthogonality at a vertex.**  Distinct labels at the same vertex give orthogonal vectors,
so squared distances split. -/
theorem norm_sub_sq_of_ne (u : V) {i j : Lab} (hij : i ≠ j) :
    ‖L.vec u i - L.vec u j‖ ^ 2 = ‖L.vec u i‖ ^ 2 + ‖L.vec u j‖ ^ 2 := by
  have hortho : ⟪L.vec u i, L.vec u j⟫_ℝ = 0 := L.orthogonal u i j hij
  have := @norm_sub_sq_real _ _ _ (L.vec u i) (L.vec u j)
  rw [hortho] at this
  linarith

variable [DecidableEq Lab]

/-- **The failure mass equals half the displacement energy.**

`∑ᵢ ‖uᵢ‖² · [τ(i) ≠ i] = ½ ∑ᵢ ‖uᵢ − u_{τ(i)}‖²`.

An equality, by orthogonality together with reindexing the `‖u_{τ(i)}‖²` half along `τ`. -/
theorem sum_failMass_eq (u : V) (τ : Equiv.Perm Lab) :
    (∑ i, if τ i = i then (0 : ℝ) else ‖L.vec u i‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ i, ‖L.vec u i - L.vec u (τ i)‖ ^ 2 := by
  classical
  -- Split the displacement energy using orthogonality.
  have hsplit : ∀ i : Lab,
      ‖L.vec u i - L.vec u (τ i)‖ ^ 2 =
        (if τ i = i then (0 : ℝ) else ‖L.vec u i‖ ^ 2) +
          (if τ i = i then (0 : ℝ) else ‖L.vec u (τ i)‖ ^ 2) := by
    intro i
    by_cases h : τ i = i
    · simp [h]
    · simp only [h, ite_false]
      exact norm_sub_sq_of_ne L u (fun hEq => h hEq.symm)
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
  -- The second half is the first, reindexed along `τ`.
  have hreindex :
      (∑ i, if τ i = i then (0 : ℝ) else ‖L.vec u (τ i)‖ ^ 2) =
        ∑ i, if τ i = i then (0 : ℝ) else ‖L.vec u i‖ ^ 2 := by
    refine Fintype.sum_equiv τ _ _ ?_ |>.trans rfl
    intro i
    by_cases h : τ i = i
    · simp [h]
    · have h' : τ (τ i) ≠ τ i := fun hEq => h (τ.injective hEq)
      simp [h, h']
  rw [hreindex]
  ring

/-! ## `ρ` at the optimal relabelling -/

variable [Nonempty Lab]

omit [Nonempty Lab] [DecidableEq Lab] in
/-- Reindexing a displacement energy along a permutation. -/
theorem sum_dist_sq_comp (u v : V) (σ π : Equiv.Perm Lab) :
    (∑ i, ‖L.vec u (σ i) - L.vec v (π (σ i))‖ ^ 2) =
      ∑ j, ‖L.vec u j - L.vec v (π j)‖ ^ 2 :=
  Fintype.sum_equiv σ _ _ (fun _ => rfl)

omit [Nonempty Lab] in
/-- At the maximizing relabelling, half the displacement energy *is* `ρ`. -/
theorem half_sum_dist_sq_bestPerm (u v : V) :
    (1 / 2 : ℝ) * ∑ i, ‖L.vec u i - L.vec v (L.bestPerm u v i)‖ ^ 2 = L.rho u v := by
  rw [L.half_sum_dist_sq u v (L.bestPerm u v), L.corr_bestPerm u v]
  rfl

/-! ## Claim 2.7 -/

omit [Nonempty Lab] in
/-- **AKKSTV Claim 2.7.**

Conditioned on the pivot `u`, the rounding violates the constraint `π` on the edge `(v, w)` with
probability at most

`3 · (ρ(u,v) + η_e + ρ(u,w))`,

where `η_e = 1 − corr(v, w, π)` is the relaxation's defect on that edge.

The rounding sets `Λ(v) = σ_{uv}(i)` and `Λ(w) = σ_{uw}(i)` for `i` drawn with probability
`‖uᵢ‖²`, so the constraint holds exactly when `π(σ_{uv}(i)) = σ_{uw}(i)`. -/
theorem claim_2_7 (u v w : V) (π : Equiv.Perm Lab) :
    (∑ i, if π (L.bestPerm u v i) = L.bestPerm u w i then (0 : ℝ) else ‖L.vec u i‖ ^ 2) ≤
      3 * (L.rho u v + (1 - L.corr v w π) + L.rho u w) := by
  classical
  set s : Equiv.Perm Lab := L.bestPerm u v with hs
  set t : Equiv.Perm Lab := L.bestPerm u w with ht
  -- The constraint fails exactly where this permutation moves `i`.
  set τ : Equiv.Perm Lab := s.trans (π.trans t.symm) with hτ
  have hfix : ∀ i : Lab, (τ i = i) ↔ (π (s i) = t i) := by
    intro i
    constructor
    · intro h
      have : t.symm (π (s i)) = i := h
      exact (Equiv.symm_apply_eq t).mp this
    · intro h
      show t.symm (π (s i)) = i
      rw [h, Equiv.symm_apply_apply]
  -- Rewrite the failure mass and convert it to displacement energy.
  have hrw :
      (∑ i, if π (s i) = t i then (0 : ℝ) else ‖L.vec u i‖ ^ 2) =
        ∑ i, if τ i = i then (0 : ℝ) else ‖L.vec u i‖ ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    by_cases h : π (s i) = t i
    · simp [h, (hfix i).mpr h]
    · have h' : τ i ≠ i := fun hEq => h ((hfix i).mp hEq)
      simp [h, h']
  rw [hrw, sum_failMass_eq L u τ]
  -- Split each displacement through the two intermediate labellings.
  have hsplit : ∀ i : Lab,
      L.vec u i - L.vec u (τ i) =
        (L.vec u i - L.vec v (s i)) + (L.vec v (s i) - L.vec w (π (s i))) +
          (L.vec w (t (τ i)) - L.vec u (τ i)) := by
    intro i
    have hmid : t (τ i) = π (s i) := by
      show t (t.symm (π (s i))) = π (s i)
      exact Equiv.apply_symm_apply t _
    rw [hmid]
    abel
  have hterm : ∀ i : Lab,
      ‖L.vec u i - L.vec u (τ i)‖ ^ 2 ≤
        3 * (‖L.vec u i - L.vec v (s i)‖ ^ 2 + ‖L.vec v (s i) - L.vec w (π (s i))‖ ^ 2 +
          ‖L.vec w (t (τ i)) - L.vec u (τ i)‖ ^ 2) := by
    intro i
    rw [hsplit i]
    exact norm_add_three_sq_le _ _ _
  have hsum :
      (∑ i, ‖L.vec u i - L.vec u (τ i)‖ ^ 2) ≤
        3 * ((∑ i, ‖L.vec u i - L.vec v (s i)‖ ^ 2) +
          (∑ i, ‖L.vec v (s i) - L.vec w (π (s i))‖ ^ 2) +
          (∑ i, ‖L.vec w (t (τ i)) - L.vec u (τ i)‖ ^ 2)) := by
    calc
      (∑ i, ‖L.vec u i - L.vec u (τ i)‖ ^ 2)
          ≤ ∑ i, 3 * (‖L.vec u i - L.vec v (s i)‖ ^ 2 +
              ‖L.vec v (s i) - L.vec w (π (s i))‖ ^ 2 +
              ‖L.vec w (t (τ i)) - L.vec u (τ i)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Identify the three sums.
  have h1 : (∑ i, ‖L.vec u i - L.vec v (s i)‖ ^ 2) = 2 * L.rho u v := by
    have := half_sum_dist_sq_bestPerm L u v
    rw [hs]
    linarith [this]
  have h2 : (∑ i, ‖L.vec v (s i) - L.vec w (π (s i))‖ ^ 2) = 2 * (1 - L.corr v w π) := by
    rw [sum_dist_sq_comp L v w s π]
    have := L.half_sum_dist_sq v w π
    linarith [this]
  have h3 : (∑ i, ‖L.vec w (t (τ i)) - L.vec u (τ i)‖ ^ 2) = 2 * L.rho u w := by
    have hre : (∑ i, ‖L.vec w (t (τ i)) - L.vec u (τ i)‖ ^ 2) =
        ∑ j, ‖L.vec w (t j) - L.vec u j‖ ^ 2 :=
      Fintype.sum_equiv τ _ _ (fun _ => rfl)
    have hsym : ∀ j : Lab,
        ‖L.vec w (t j) - L.vec u j‖ ^ 2 = ‖L.vec u j - L.vec w (t j)‖ ^ 2 := by
      intro j
      rw [← norm_neg, neg_sub]
    rw [hre, Finset.sum_congr rfl (fun j _ => hsym j)]
    have := half_sum_dist_sq_bestPerm L u w
    rw [ht]
    linarith [this]
  rw [h1, h2, h3] at hsum
  linarith [hsum]

end

end UniqueGames.AKKSTV
