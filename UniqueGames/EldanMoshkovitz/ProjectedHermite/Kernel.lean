import UniqueGames.EldanMoshkovitz.OrthogonalDefectCovariance

/-!
# The unrestricted projected-Hermite kernel

The unrestricted term in the proof of Proposition 6.2.1 of Eldan–Moshkovitz, *Reduction From
Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), is

```text
h₃(x,y) = 𝔼_θ ⟪P_{θ^⊥} H⁽ᵏ⁾(x), P_{θ^⊥} H⁽ᵏ⁾(y)⟫.
```

`projectedHermiteKernel` is this kernel, with the inner product written as the sum over all tensor
indices.  The main result, `projectedHermiteKernel_invariant`, is its invariance under applying one
orthogonal matrix to both arguments; it follows from the rotation invariance of the sphere law and
the invariance of the contracted tensors for each fixed `θ`.  The two slab-limit kernels of the
`h₁` and `h₂` terms are treated in other files.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-! ## Finite-dimensional tensor algebra -/

/-- For an orthogonal `Q`, applying `Qᵀ` to every slot preserves the inner product of two tensors:
`∑_I (Qᵀ W)_I (Qᵀ Z)_I = ∑_I W_I Z_I`.  The proof polarizes the invariance of the squared
norm. -/
lemma sum_mul_applyTensor_transpose_coisometry {n k : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (W Z : (Fin k → Fin n) → ℝ) :
    ∑ I : Fin k → Fin n,
        (applyTensor Q.transpose W I) * (applyTensor Q.transpose Z I) =
      ∑ I : Fin k → Fin n, W I * Z I := by
  have hpolar (U V : (Fin k → Fin n) → ℝ) :
      2 * ∑ I : Fin k → Fin n, U I * V I =
        (∑ I : Fin k → Fin n, (U I + V I) ^ 2) -
          ∑ I : Fin k → Fin n, (U I) ^ 2 -
          ∑ I : Fin k → Fin n, (V I) ^ 2 := by
    calc
      2 * ∑ I : Fin k → Fin n, U I * V I =
          ∑ I : Fin k → Fin n, 2 * (U I * V I) := by
            rw [Finset.mul_sum]
      _ = ∑ I : Fin k → Fin n,
          ((U I + V I) ^ 2 - (U I) ^ 2 - (V I) ^ 2) := by
            apply Finset.sum_congr rfl
            intro I hI
            ring
      _ = (∑ I : Fin k → Fin n, (U I + V I) ^ 2) -
          ∑ I : Fin k → Fin n, (U I) ^ 2 -
          ∑ I : Fin k → Fin n, (V I) ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hlin :
      applyTensor Q.transpose (W + Z) =
        applyTensor Q.transpose W + applyTensor Q.transpose Z := by
    funext I
    simp only [applyTensor, Pi.add_apply, Finset.sum_add_distrib, add_mul]
  have hnorm (U : (Fin k → Fin n) → ℝ) :
      ∑ I : Fin k → Fin n, (applyTensor Q.transpose U I) ^ 2 =
        ∑ I : Fin k → Fin n, (U I) ^ 2 :=
    norm_sq_applyTensor_transpose hQ U
  have hplus :
      ∑ I : Fin k → Fin n,
          (applyTensor Q.transpose W I + applyTensor Q.transpose Z I) ^ 2 =
        ∑ I : Fin k → Fin n, (W I + Z I) ^ 2 := by
    calc
      ∑ I : Fin k → Fin n,
          (applyTensor Q.transpose W I + applyTensor Q.transpose Z I) ^ 2 =
          ∑ I : Fin k → Fin n, (applyTensor Q.transpose (W + Z) I) ^ 2 := by
            apply Finset.sum_congr rfl
            intro I hI
            simpa only [Pi.add_apply] using
              congrArg (fun x : ℝ => x ^ 2) (congrFun hlin I).symm
      _ = ∑ I : Fin k → Fin n, ((W + Z) I) ^ 2 := hnorm (W + Z)
      _ = ∑ I : Fin k → Fin n, (W I + Z I) ^ 2 := by
            apply Finset.sum_congr rfl
            intro I hI
            simp only [Pi.add_apply]
  have hleft := hpolar
    (applyTensor Q.transpose W) (applyTensor Q.transpose Z)
  have hright := hpolar W Z
  rw [hplus, hnorm W, hnorm Z] at hleft
  linarith

/-! ## The projected-Hermite kernel and its measurable integrand -/

/-- The kernel `h₃(x, y) = E_θ ∑_I (P_{θ^⊥} H^{(k)}(x))_I (P_{θ^⊥} H^{(k)}(y))_I` of the `h₃`
term of Proposition 6.2.1, with `θ` uniform on the unit sphere. -/
def projectedHermiteKernel {n k : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∫ θ : Fin n → ℝ,
    ∑ I : Fin k → Fin n,
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
      ∂(sphereLaw n)

lemma measurable_projPerpMatrix_prod {n k : ℕ} (I J : Fin k → Fin n) :
    Measurable (fun θ : Fin n → ℝ => ∏ j, projPerpMatrix θ (J j) (I j)) :=
  Finset.measurable_fun_prod Finset.univ fun j _ =>
    (measurable_matrix_entry (J j) (I j)).comp measurable_projPerpMatrix

lemma measurable_applyTensor_projPerpMatrix {n k : ℕ}
    (W : (Fin k → Fin n) → ℝ) (I : Fin k → Fin n) :
    Measurable (fun θ : Fin n → ℝ => applyTensor (projPerpMatrix θ) W I) := by
  unfold applyTensor
  exact Finset.measurable_fun_sum Finset.univ fun J _ =>
    (measurable_const (a := W J)).mul (measurable_projPerpMatrix_prod I J)

lemma measurable_projectedHermiteKernel_integrand {n k : ℕ} (x y : Fin n → ℝ) :
    Measurable (fun θ : Fin n → ℝ =>
      ∑ I : Fin k → Fin n,
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I) := by
  exact Finset.measurable_fun_sum Finset.univ fun I _ =>
    (measurable_applyTensor_projPerpMatrix (hermiteTensorEntry x) I).mul
      (measurable_applyTensor_projPerpMatrix (hermiteTensorEntry y) I)

/-! ## Covariance -/

/-- The Hermite tensor is orthogonally equivariant: for orthogonal `Q`,
`H^{(k)}(Q x) = applyTensor Qᵀ (H^{(k)}(x))`, i.e.
`H^{(k)}(Q x)_I = ∑_J H^{(k)}(x)_J ∏_j Q_{I_j J_j}`. -/
lemma hermiteTensorEntry_mulVec_transpose {n k : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (x : Fin n → ℝ) :
    hermiteTensorEntry (k := k) (Q *ᵥ x) =
      applyTensor Q.transpose (hermiteTensorEntry (k := k) x) := by
  funext I
  rw [hermiteTensorEntry_mulVec hQ x I]
  simp only [applyTensor, Matrix.transpose_apply]

/-- The kernel `h₃` is invariant under simultaneous orthogonal action:
`h₃(Q a, Q b) = h₃(a, b)` for every orthogonal `Q` and all `a, b` (not only unit vectors). -/
theorem projectedHermiteKernel_invariant {n k : ℕ} :
    ∀ Q : Matrix (Fin n) (Fin n) ℝ, IsCoIsometry Q → ∀ a b : Fin n → ℝ,
      projectedHermiteKernel (k := k) (Q *ᵥ a) (Q *ᵥ b) =
        projectedHermiteKernel (k := k) a b := by
  intro Q hQ a b
  let G : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin n,
      applyTensor (projPerpMatrix θ)
          (hermiteTensorEntry (k := k) (Q *ᵥ a)) I *
        applyTensor (projPerpMatrix θ)
          (hermiteTensorEntry (k := k) (Q *ᵥ b)) I
  let G0 : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin n,
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) a) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) b) I
  have hG : Measurable G := by
    dsimp [G]
    exact measurable_projectedHermiteKernel_integrand _ _
  have hchange := integral_comp_mulVec_sphereLaw (n := n) hQ hG
  have hconj (θ : Fin n → ℝ) :
      Q * projPerpMatrix θ * Q.transpose =
        projPerpMatrix (Q *ᵥ θ) := by
    simpa [Matrix.transpose_transpose] using
      (transpose_mul_projPerpMatrix_mul
        (Q := Q.transpose) (isCoIsometry_transpose hQ) θ)
  have hmat (θ : Fin n → ℝ) :
      Q.transpose * projPerpMatrix (Q *ᵥ θ) =
        projPerpMatrix θ * Q.transpose := by
    calc
      Q.transpose * projPerpMatrix (Q *ᵥ θ) =
          Q.transpose * (Q * projPerpMatrix θ * Q.transpose) := by rw [hconj]
      _ = (Q.transpose * Q) * projPerpMatrix θ * Q.transpose := by
        simp only [Matrix.mul_assoc]
      _ = projPerpMatrix θ * Q.transpose := by
        rw [mul_eq_one_comm.1 hQ, Matrix.one_mul]
  have hH (x : Fin n → ℝ) :
      hermiteTensorEntry (k := k) (Q *ᵥ x) =
        applyTensor Q.transpose (hermiteTensorEntry (k := k) x) :=
    hermiteTensorEntry_mulVec_transpose hQ x
  have hproject (x : Fin n → ℝ) (θ : Fin n → ℝ) :
      applyTensor (projPerpMatrix (Q *ᵥ θ))
          (hermiteTensorEntry (k := k) (Q *ᵥ x)) =
        applyTensor Q.transpose
          (applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x)) := by
    rw [hH]
    rw [applyTensor_comp]
    rw [hmat]
    rw [← applyTensor_comp]
  have hGcomp : ∀ θ : Fin n → ℝ, G (Q *ᵥ θ) = G0 θ := by
    intro θ
    dsimp [G, G0]
    calc
      ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix (Q *ᵥ θ))
              (hermiteTensorEntry (k := k) (Q *ᵥ a)) I *
            applyTensor (projPerpMatrix (Q *ᵥ θ))
              (hermiteTensorEntry (k := k) (Q *ᵥ b)) I =
          ∑ I : Fin k → Fin n,
            applyTensor Q.transpose
                (applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (k := k) a)) I *
              applyTensor Q.transpose
                (applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (k := k) b)) I := by
        apply Finset.sum_congr rfl
        intro I hI
        rw [hproject a θ, hproject b θ]
      _ = ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) a) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) b) I := by
        exact sum_mul_applyTensor_transpose_coisometry hQ _ _
  calc
    projectedHermiteKernel (k := k) (Q *ᵥ a) (Q *ᵥ b) =
        ∫ θ : Fin n → ℝ, G θ ∂(sphereLaw n) := by rfl
    _ = ∫ θ : Fin n → ℝ, G (Q *ᵥ θ) ∂(sphereLaw n) := by
      exact hchange.symm
    _ = ∫ θ : Fin n → ℝ, G0 θ ∂(sphereLaw n) := by
      apply integral_congr_ae
      filter_upwards [] with θ
      exact hGcomp θ
    _ = projectedHermiteKernel (k := k) a b := by rfl

end

end UniqueGames.EldanMoshkovitz
