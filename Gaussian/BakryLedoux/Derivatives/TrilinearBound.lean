import Gaussian.BakryLedoux.Curvature

/-!
# Coordinate expansion of the third derivative

`trilinear_bound_from_coord_bound`: if every third partial derivative of a `C³` function is
bounded by `C` at `x`, then `|D³f(x)(v, w, u)| ≤ C (∑ |vᵢ|)(∑ |wⱼ|)(∑ |uₖ|)`, by expanding each
argument in the standard basis.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- If every third partial derivative `eThirdDeriv f x i j k` of a `C³` function `f` at `x` is
bounded in absolute value by `C`, then
`‖D³f(x)(v, w, u)‖ ≤ C (∑ᵢ |vᵢ|)(∑ⱼ |wⱼ|)(∑ₖ |uₖ|)`.

Used in `iteratedFDeriv_3_le_n_sq_mul_max_eThirdDeriv`. -/
lemma trilinear_bound_from_coord_bound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) (v w u : GaussianSpaceEuc n)
    (C : ℝ) (h_bound : ∀ i j k, |eThirdDeriv f x i j k| ≤ C) :
    ‖(iteratedFDeriv ℝ 3 f x) ![v, w, u]‖ ≤
      C * (∑ i : Fin n, |v.ofLp i|) * (∑ j : Fin n, |w.ofLp j|) * (∑ k : Fin n, |u.ofLp k|) := by
  -- Case `n = 0`
  by_cases hn : n = 0
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    have h_zero : v = 0 := by ext i; exact Fin.elim0 i
    have h_arg_zero : ![v, w, u] 0 = 0 := by simp only [Matrix.cons_val_zero, h_zero]
    have h_map_zero : (iteratedFDeriv ℝ 3 f x) ![v, w, u] = 0 :=
      ContinuousMultilinearMap.map_coord_zero _ 0 h_arg_zero
    simp only [h_map_zero, norm_eq_abs, abs_zero, Std.le_refl]

  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  have hg : ContDiff ℝ 3 g := hf.comp PiLp.contDiff_toLp

  let e := Pi.basisFun ℝ (Fin n)

  -- Decompose `v.ofLp = ∑ᵢ vᵢ eᵢ` in the standard basis
  have h_decomp_v : v.ofLp = ∑ i : Fin n, v.ofLp i • e i := by
    conv_lhs => rw [← e.sum_repr v.ofLp]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Pi.basisFun_repr]
  have h_decomp_w : w.ofLp = ∑ j : Fin n, w.ofLp j • e j := by
    conv_lhs => rw [← e.sum_repr w.ofLp]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Pi.basisFun_repr]
  have h_decomp_u : u.ofLp = ∑ k : Fin n, u.ofLp k • e k := by
    conv_lhs => rw [← e.sum_repr u.ofLp]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Pi.basisFun_repr]


  let coords := x.ofLp
  let S := iteratedFDeriv ℝ 3 g coords

  -- Each basis entry `S ![e i, e j, e k]` is bounded by `C`; by `eThirdDeriv_eq_iteratedFDeriv`
  -- it equals `eThirdDeriv f x k j i` (indices reversed).
  have h_basis_bound : ∀ i j k : Fin n, |S ![e i, e j, e k]| ≤ C := by
    intro i j k
    have h := h_bound k j i
    have h_eq := eThirdDeriv_eq_iteratedFDeriv f hf x k j i
    simp only [Pi.basisFun_apply, e] at h_eq ⊢
    calc |S ![Pi.single i 1, Pi.single j 1, Pi.single k 1]|
        = |eThirdDeriv f x k j i| := by rw [← h_eq]
      _ ≤ C := h

  -- Transfer to `S`, the third derivative of `g = f ∘ L`, by the chain rule:
  -- `S ![a, b, c] = D³f x ![L a, L b, L c]`, and `L v.ofLp = v`.

  let L : (Fin n → ℝ) →L[ℝ] GaussianSpaceEuc n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

  have h_g_eq : g = f ∘ L := by ext y; rfl

  have h_transfer : ‖(iteratedFDeriv ℝ 3 f x) ![v, w, u]‖ = ‖S ![v.ofLp, w.ofLp, u.ofLp]‖ := by
    have h_chain := L.iteratedFDeriv_comp_right hf coords (le_refl 3)
    have h_Lcoords : L coords = x := rfl
    rw [h_Lcoords] at h_chain
    have h_S_eq : S = iteratedFDeriv ℝ 3 (f ∘ L) coords := rfl
    have h_app : ∀ m : Fin 3 → (Fin n → ℝ),
        S m = (iteratedFDeriv ℝ 3 f x) (fun i => L (m i)) := by
      intro m
      rw [h_S_eq, h_chain]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h_L_ofLp : ∀ z : GaussianSpaceEuc n, L z.ofLp = z := fun z => rfl
    congr 1
    rw [h_app]
    congr 1
    ext i; fin_cases i <;> rfl

  rw [h_transfer]

  -- Expand by multilinearity:
  -- S ![v.ofLp, w.ofLp, u.ofLp] = S ![∑ᵢ vᵢeᵢ, ∑ⱼ wⱼeⱼ, ∑ₖ uₖeₖ]
  --                             = ∑_{i,j,k} vᵢwⱼuₖ S ![eᵢ, eⱼ, eₖ]
  let a := v.ofLp
  let b := w.ofLp
  let c := u.ofLp

  -- Triangle inequality and `h_basis_bound`:
  -- |S(a, b, c)| ≤ ∑_{i,j,k} |aᵢ||bⱼ||cₖ||S(eᵢ, eⱼ, eₖ)|
  --             ≤ ∑_{i,j,k} |aᵢ||bⱼ||cₖ| C
  --             = C (∑ᵢ|aᵢ|)(∑ⱼ|bⱼ|)(∑ₖ|cₖ|)

  calc ‖S ![a, b, c]‖
      = |S ![a, b, c]| := Real.norm_eq_abs _
    _ ≤ C * (∑ i : Fin n, |a i|) * (∑ j : Fin n, |b j|) * (∑ k : Fin n, |c k|) := by
        have h_a : a = ∑ i : Fin n, a i • e i := h_decomp_v
        have h_b : b = ∑ j : Fin n, b j • e j := h_decomp_w
        have h_c : c = ∑ k : Fin n, c k • e k := h_decomp_u

        have h_trilinear_expand : S ![a, b, c] =
            ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, a i * b j * c k * S ![e i, e j, e k] := by
          -- First expand in argument 0, then 1, then 2, using map_smul for scalar factors
          rw [h_a, h_b, h_c]
          -- First coordinate expansion: S(∑ᵢ aᵢeᵢ, y, z) = ∑ᵢ aᵢ · S(eᵢ, y, z)
          rw [show (![∑ i, a i • e i, ∑ j, b j • e j, ∑ k, c k • e k] : Fin 3 → Fin n → ℝ) =
              Function.update ![0, ∑ j, b j • e j, ∑ k, c k • e k] 0 (∑ i, a i • e i) by
              ext m; fin_cases m <;> simp [Function.update, Matrix.cons_val_zero, Matrix.cons_val_one]]
          simp only [← ContinuousMultilinearMap.coe_coe]
          rw [S.toMultilinearMap.map_update_sum Finset.univ 0 (fun i => a i • e i)]
          simp_rw [S.toMultilinearMap.map_update_smul]
          simp only [ContinuousMultilinearMap.coe_coe]
          -- Second coordinate expansion
          simp_rw [show ∀ i, Function.update ![0, ∑ j, b j • e j, ∑ k, c k • e k] 0 (e i) =
              Function.update (Function.update ![0, 0, ∑ k, c k • e k] 0 (e i)) 1 (∑ j, b j • e j) by
              intro i; ext m; fin_cases m <;> simp [Function.update, Matrix.cons_val_zero, Matrix.cons_val_one]]
          simp only [← ContinuousMultilinearMap.coe_coe]
          simp_rw [S.toMultilinearMap.map_update_sum Finset.univ 1 (fun j => b j • e j)]
          simp_rw [S.toMultilinearMap.map_update_smul, Finset.smul_sum]
          simp only [ContinuousMultilinearMap.coe_coe]
          -- Third coordinate expansion
          simp_rw [show ∀ i j, Function.update (Function.update ![0, 0, ∑ k, c k • e k] 0 (e i)) 1 (e j) =
              Function.update (Function.update (Function.update ![0, 0, 0] 0 (e i)) 1 (e j)) 2 (∑ k, c k • e k) by
              intro i j; ext m; fin_cases m <;> simp [Function.update, Matrix.cons_val_one]]
          simp only [← ContinuousMultilinearMap.coe_coe]
          simp_rw [S.toMultilinearMap.map_update_sum Finset.univ 2 (fun k => c k • e k)]
          simp_rw [S.toMultilinearMap.map_update_smul, Finset.smul_sum, smul_smul]
          simp only [ContinuousMultilinearMap.coe_coe]
          apply Finset.sum_congr rfl; intro i' _
          apply Finset.sum_congr rfl; intro j' _
          apply Finset.sum_congr rfl; intro k' _
          simp only [RingHom.id_apply, smul_eq_mul]
          congr 1
          · -- the `i'`-th coordinate of `∑ₓ aₓ eₓ` is `a i'`
            have h_basis_i : (∑ x : Fin n, a x • e x) i' = a i' := by
              conv_lhs => rw [show (∑ x : Fin n, a x • e x) i' = ∑ x : Fin n, (a x • e x) i' from
                Finset.sum_apply i' Finset.univ (fun x => a x • e x)]
              simp only [Pi.smul_apply, e, Pi.basisFun_apply, Pi.single_apply, smul_eq_mul]
              simp_rw [mul_ite, mul_one, mul_zero]
              simp [Finset.mem_univ]
            have h_basis_j : (∑ x : Fin n, b x • e x) j' = b j' := by
              conv_lhs => rw [show (∑ x : Fin n, b x • e x) j' = ∑ x : Fin n, (b x • e x) j' from
                Finset.sum_apply j' Finset.univ (fun x => b x • e x)]
              simp only [Pi.smul_apply, e, Pi.basisFun_apply, Pi.single_apply, smul_eq_mul]
              simp_rw [mul_ite, mul_one, mul_zero]
              simp [Finset.mem_univ]
            have h_basis_k : (∑ x : Fin n, c x • e x) k' = c k' := by
              conv_lhs => rw [show (∑ x : Fin n, c x • e x) k' = ∑ x : Fin n, (c x • e x) k' from
                Finset.sum_apply k' Finset.univ (fun x => c x • e x)]
              simp only [Pi.smul_apply, e, Pi.basisFun_apply, Pi.single_apply, smul_eq_mul]
              simp_rw [mul_ite, mul_one, mul_zero]
              simp [Finset.mem_univ]
            rw [h_basis_i, h_basis_j, h_basis_k]; ring
          · congr 1
            ext m; fin_cases m <;> simp [Function.update, Matrix.cons_val_zero, Matrix.cons_val_one]

        calc |S ![a, b, c]|
            = |∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, a i * b j * c k * S ![e i, e j, e k]| := by
                rw [h_trilinear_expand]
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |a i * b j * c k * S ![e i, e j, e k]| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                apply Finset.sum_le_sum; intro i _
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                apply Finset.sum_le_sum; intro j _
                exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |a i| * |b j| * |c k| * |S ![e i, e j, e k]| := by
                apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro j _
                apply Finset.sum_congr rfl; intro k _
                simp only [abs_mul]
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |a i| * |b j| * |c k| * C := by
                apply Finset.sum_le_sum; intro i _
                apply Finset.sum_le_sum; intro j _
                apply Finset.sum_le_sum; intro k _
                have h_bd := h_basis_bound i j k
                have h_coef_nn : |a i| * |b j| * |c k| ≥ 0 := by positivity
                exact mul_le_mul_of_nonneg_left h_bd h_coef_nn
          _ = C * (∑ i : Fin n, |a i|) * (∑ j : Fin n, |b j|) * (∑ k : Fin n, |c k|) := by
                have h_rearrange : ∀ i j k, |a i| * |b j| * |c k| * C = (C * |a i|) * |b j| * |c k| := by
                  intros; ring
                simp_rw [h_rearrange]
                have h1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (C * |a i|) * |b j| * |c k| =
                    ∑ i : Fin n, ∑ j : Fin n, (C * |a i|) * |b j| * (∑ k : Fin n, |c k|) := by
                  apply Finset.sum_congr rfl; intro i _
                  apply Finset.sum_congr rfl; intro j _
                  rw [← Finset.mul_sum]
                rw [h1]
                have h2 : ∑ i : Fin n, ∑ j : Fin n, (C * |a i|) * |b j| * (∑ k : Fin n, |c k|) =
                    ∑ i : Fin n, (C * |a i|) * (∑ j : Fin n, |b j|) * (∑ k : Fin n, |c k|) := by
                  apply Finset.sum_congr rfl; intro i _
                  calc ∑ j : Fin n, (C * |a i|) * |b j| * (∑ k : Fin n, |c k|)
                      = ∑ j : Fin n, (C * |a i| * (∑ k, |c k|)) * |b j| := by
                          apply Finset.sum_congr rfl; intro j _; ring
                    _ = ∑ j : Fin n, |b j| * (C * |a i| * (∑ k, |c k|)) := by
                          apply Finset.sum_congr rfl; intro j _; ring
                    _ = (∑ j : Fin n, |b j|) * (C * |a i| * (∑ k, |c k|)) := (Finset.sum_mul _ _ _).symm
                    _ = (C * |a i|) * (∑ j : Fin n, |b j|) * (∑ k : Fin n, |c k|) := by ring
                rw [h2]
                have h3 : ∑ i : Fin n, (C * |a i|) * (∑ j : Fin n, |b j|) * (∑ k : Fin n, |c k|) =
                    C * (∑ i : Fin n, |a i|) * (∑ j : Fin n, |b j|) * (∑ k : Fin n, |c k|) := by
                  calc ∑ i : Fin n, (C * |a i|) * (∑ j, |b j|) * (∑ k, |c k|)
                      = ∑ i : Fin n, (C * (∑ j, |b j|) * (∑ k, |c k|)) * |a i| := by
                          apply Finset.sum_congr rfl; intro i _; ring
                    _ = ∑ i : Fin n, |a i| * (C * (∑ j, |b j|) * (∑ k, |c k|)) := by
                          apply Finset.sum_congr rfl; intro i _; ring
                    _ = (∑ i : Fin n, |a i|) * (C * (∑ j, |b j|) * (∑ k, |c k|)) := (Finset.sum_mul _ _ _).symm
                    _ = C * (∑ i : Fin n, |a i|) * (∑ j : Fin n, |b j|) * (∑ k : Fin n, |c k|) := by ring
                rw [h3]

end Gaussian
