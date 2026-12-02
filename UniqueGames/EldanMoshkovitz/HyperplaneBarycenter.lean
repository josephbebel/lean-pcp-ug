import UniqueGames.EldanMoshkovitz.Marginal

/-!
# The Gaussian on `θ^⊥` and the hyperplane barycenter `b_k(f; θ)`

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093),
§6.1, writes, for a unit vector `θ ∈ S^{n-1}`,

`dγ_θ(x) = (2π)^{-(n-1)/2} e^{-|x|²/2} 1_{⟨x,θ⟩ = 0} dH_{n-1}(x)`,  `b_k(f;θ) = ∫ H^{(k)}(x) f(x) dγ_θ`

and the quantity `Q_k(f) = 𝔼_{θ∼σ} ‖P_{θ^⊥}(b_k(f;θ) − b_k(f))‖²_HS` whose smallness is
Theorem 6.1.

## Normalization

`γ_θ` is the **standard** Gaussian of the `(n−1)`-dimensional Euclidean space `θ^⊥`, viewed as a
measure on `ℝⁿ` carried by the hyperplane: the factor `(2π)^{-(n-1)/2}` is exactly what makes it
a *probability* measure there, and the density is `e^{-|x|²/2}` with **no** rescaling of `x`, so
each of the `n−1` directions of `θ^⊥` has variance `1`, as in `γⁿ`.

The definition here is a *pushforward*, so no normalizing constant has to be chosen:

`gaussianHyperplane θ := γⁿ ∘ (P_{θ^⊥})⁻¹`   — the law of `P_{θ^⊥} X` for `X ∼ γⁿ`.

Two theorems pin this down as the paper's `γ_θ`.

* `gaussianHyperplane_single`: for `θ = e_l` it is the law of `(y₁,…,y_{l-1},0,y_{l+1},…,y_n)`
  with `y ∼ γⁿ` — i.e. literally the standard Gaussian in the `n−1` coordinates `≠ l`, unit
  variance in each, total mass `1`.  That is the paper's density and its `(2π)^{-(n-1)/2}`.
* `gaussianHyperplane_eq_map`: the general `θ` is an orthogonal image of that one.

The Hermite tensor in `b_k(f;θ)` is the **`n`-dimensional** one `H^{(k)}(x)`, evaluated at points
`x` of the hyperplane — as in the paper.  So `b_k(f;θ)` is a tensor on `ℝⁿ`, not on `θ^⊥`, and it
has nonzero entries in the `θ` directions: already at `k = 2`,
`b_2(f;θ)[e_l,e_l] = ∫ (x_l² − 1) f dγ_θ = −∫ f dγ_θ` when `θ = e_l`, because `x_l = 0` on the
hyperplane while `H^{(2)}(x) = x^{⊗2} − I_n` subtracts the **full** `n`-dimensional identity.
The paper's `Q_k(f)` always applies `P_{θ^⊥}` first, which removes exactly those entries.
`barycenterHyperplane_zero/one/two` record the three
low-`k` values against the paper's three printed examples of `H^{(k)}`.

## The identity that connects `b_k(f;θ)` to equation (15)

`P_{θ^⊥} b_k(f;θ) = b_k(f ∘ P_{θ^⊥})`   (`applyTensor_barycenterHyperplane`)

— the projected hyperplane barycenter is the ordinary barycenter of the `θ`-flat extension of
`f|_{θ^⊥}`.  Both halves of (15) go into its proof.  Combined with (15) itself,

`P_{θ^⊥}(b_k(f;θ) − b_k(f)) = b_k(f ∘ P_{θ^⊥} − f_θ)`   (`applyTensor_sub_barycenter`),

so the quantity Theorem 6.1 must bound is the barycenter of a *single* function: the difference
between restricting `f` to the hyperplane and averaging it along the `θ`-fibre.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

noncomputable section

variable {k n : ℕ}

/-! ## Measurability -/

lemma measurable_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun x : Fin n → ℝ => M *ᵥ x) := by
  refine Measurable.of_eval (fun i => ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).const_mul _)

lemma measurable_hermiteMulti (α : Fin n → ℕ) : Measurable (Gaussian.hermiteMulti (n := n) α) := by
  unfold Gaussian.hermiteMulti
  exact Finset.measurable_prod _
    (fun i _ => (Polynomial.continuous_aeval _).measurable.comp (measurable_pi_apply i))

lemma measurable_hermiteTensorEntry (I : Fin k → Fin n) :
    Measurable (fun x : Fin n → ℝ => hermiteTensorEntry x I) :=
  measurable_hermiteMulti (multIdx I)

/-! ## The Gaussian measure on `θ^⊥` -/

/-- **The paper's `γ_θ`**: the standard Gaussian of the hyperplane `θ^⊥`, presented as the law of
`P_{θ^⊥} X` for `X ∼ γⁿ`.  See the module docstring for why this is the paper's normalization. -/
def gaussianHyperplane (θ : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (gaussianPi n).map (fun x => projPerpMatrix θ *ᵥ x)

instance isProbabilityMeasure_gaussianHyperplane (θ : Fin n → ℝ) :
    IsProbabilityMeasure (gaussianHyperplane θ) := by
  dsimp [gaussianHyperplane]
  infer_instance

/-- `γ_θ` lives on the hyperplane: `⟨x, θ⟩ = 0` holds `γ_θ`-almost everywhere (indeed
everywhere on the range of `P_{θ^⊥}`). -/
theorem ae_dotProduct_gaussianHyperplane {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) :
    ∀ᵐ x ∂(gaussianHyperplane θ), θ ⬝ᵥ x = 0 := by
  rw [gaussianHyperplane, ae_map_iff (measurable_mulVec _).aemeasurable]
  · exact Filter.Eventually.of_forall (fun x => dotProduct_projPerpMatrix_mulVec hθ x)
  · exact measurableSet_eq_fun (by fun_prop) measurable_const

theorem integral_gaussianHyperplane (θ : Fin n → ℝ) {g : (Fin n → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g (gaussianHyperplane θ)) :
    ∫ x, g x ∂(gaussianHyperplane θ) = ∫ x, g (projPerpMatrix θ *ᵥ x) ∂(gaussianPi n) :=
  integral_map (measurable_mulVec _).aemeasurable hg

/-- **Normalization, in the axis frame.**  For `θ = e_l`, `γ_θ` is the law of a standard Gaussian
vector with its `l`-th coordinate set to `0`: the standard Gaussian of the `n−1` coordinates
`≠ l`, of total mass `1` and unit variance in each direction.  This is the paper's
`(2π)^{-(n-1)/2} e^{-|x|²/2} dH_{n-1}`. -/
theorem gaussianHyperplane_single (l : Fin n) :
    gaussianHyperplane (Pi.single l (1 : ℝ))
      = (gaussianPi n).map (fun y => Function.update y l 0) := by
  rw [gaussianHyperplane]
  congr 1
  funext x
  exact projPerpMatrix_single_mulVec l x

/-- Conjugating `P_{θ^⊥}` back to a coordinate projection. -/
lemma projPerpMatrix_mulVec_conj {θ : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsCoIsometry Q) {l : Fin n} (hQl : Q *ᵥ Pi.single l (1 : ℝ) = θ) (x : Fin n → ℝ) :
    projPerpMatrix θ *ᵥ x
      = Q *ᵥ (projPerpMatrix (Pi.single l (1 : ℝ)) *ᵥ (Q.transpose *ᵥ x)) := by
  have hQx : Q *ᵥ (Q.transpose *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hdot : (Pi.single l (1 : ℝ)) ⬝ᵥ (Q.transpose *ᵥ x) = θ ⬝ᵥ x := by
    have h := dotProduct_mulVec_mulVec hQ (Pi.single l (1 : ℝ)) (Q.transpose *ᵥ x)
    rw [hQl, hQx] at h
    exact h.symm
  rw [projPerpMatrix_mulVec, projPerpMatrix_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    hQl, hQx, hdot]

/-- **Normalization, general `θ`.**  Every `γ_θ` is an orthogonal image of the axis-frame one, so
`gaussianHyperplane_single` pins the normalization for all unit `θ`. -/
theorem gaussianHyperplane_eq_map {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) :
    ∃ (l : Fin n) (Q : Matrix (Fin n) (Fin n) ℝ), IsCoIsometry Q ∧ Q *ᵥ Pi.single l (1 : ℝ) = θ ∧
      gaussianHyperplane θ
        = (gaussianHyperplane (Pi.single l (1 : ℝ))).map (fun y => Q *ᵥ y) := by
  obtain ⟨l, Q, hQ, hQl⟩ := exists_axisRotation hθ
  refine ⟨l, Q, hQ, hQl, ?_⟩
  have hQT : IsCoIsometry Q.transpose := by
    have h : Q.transpose * Q.transpose.transpose = Q.transpose * Q := by
      rw [Matrix.transpose_transpose]
    rw [IsCoIsometry, h]
    exact mul_eq_one_comm.1 hQ
  have hmapT : (gaussianPi n).map (fun x : Fin n → ℝ => Q.transpose *ᵥ x) = gaussianPi n :=
    gaussianPi_map_mulVec hQT
  rw [gaussianHyperplane, gaussianHyperplane]
  have hfun : (fun x : Fin n → ℝ => projPerpMatrix θ *ᵥ x)
      = (fun y : Fin n → ℝ => Q *ᵥ y)
        ∘ ((fun z : Fin n → ℝ => projPerpMatrix (Pi.single l (1 : ℝ)) *ᵥ z)
          ∘ (fun x : Fin n → ℝ => Q.transpose *ᵥ x)) := by
    funext x
    exact projPerpMatrix_mulVec_conj hQ hQl x
  rw [hfun, ← Measure.map_map (measurable_mulVec _) ((measurable_mulVec _).comp
      (measurable_mulVec _)),
    ← Measure.map_map (measurable_mulVec _) (measurable_mulVec _), hmapT]

/-! ## The hyperplane barycenter -/

/-- **The paper's `b_k(f; θ) = ∫ H^{(k)}(x) f(x) dγ_θ`**, entrywise.  The Hermite tensor is the
`n`-dimensional one, evaluated on the hyperplane; see the module docstring. -/
def barycenterHyperplane (k : ℕ) (θ : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (I : Fin k → Fin n) : ℝ :=
  ∫ x, f x * hermiteTensorEntry x I ∂(gaussianHyperplane θ)

/-- `f` restricted to `θ^⊥` and extended back to `ℝⁿ` so as to be constant along `θ`. -/
def restrictPerp (θ : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => f (projPerpMatrix θ *ᵥ x)

lemma isProjInvariant_restrictPerp {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (f : (Fin n → ℝ) → ℝ) :
    IsProjInvariant θ (restrictPerp θ f) := by
  intro x
  simp only [restrictPerp, projPerpMatrix_mulVec_projPerpMatrix_mulVec hθ]

/-- Reading `b_k(f;θ)` as an integral against `γⁿ`. -/
theorem barycenterHyperplane_eq (θ : Fin n → ℝ) {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (I : Fin k → Fin n) :
    barycenterHyperplane k θ f I
      = ∫ x, restrictPerp θ f x
          * hermiteTensorEntry (projPerpMatrix θ *ᵥ x) I ∂(gaussianPi n) :=
  integral_gaussianHyperplane θ
    (hf.mul (measurable_hermiteTensorEntry I)).aestronglyMeasurable

/-! ### The three low-`k` checks against the paper's printed examples -/

/-- `H^{(0)} = 1`: `b_0(f;θ) = ∫ f dγ_θ`. -/
theorem barycenterHyperplane_zero (θ : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (I : Fin 0 → Fin n) :
    barycenterHyperplane 0 θ f I = ∫ x, f x ∂(gaussianHyperplane θ) := by
  simp [barycenterHyperplane]

/-- `H^{(1)}(x) = x`: `b_1(f;θ)_i = ∫ xᵢ f dγ_θ`. -/
theorem barycenterHyperplane_one (θ : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (I : Fin 1 → Fin n) :
    barycenterHyperplane 1 θ f I = ∫ x, f x * x (I 0) ∂(gaussianHyperplane θ) := by
  simp [barycenterHyperplane]

/-- `H^{(2)}(x) = x^{⊗2} − I_n`: `b_2(f;θ)_{ij} = ∫ (xᵢxⱼ − δᵢⱼ) f dγ_θ`, with the
`n`-dimensional identity, which produces the nonzero entries in the `θ` directions discussed in
the module docstring. -/
theorem barycenterHyperplane_two (θ : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (I : Fin 2 → Fin n) :
    barycenterHyperplane 2 θ f I
      = ∫ x, f x * (x (I 0) * x (I 1) - (if I 0 = I 1 then 1 else 0))
          ∂(gaussianHyperplane θ) := by
  classical
  simp only [barycenterHyperplane]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  show f x * hermiteTensorEntry x I
      = f x * (x (I 0) * x (I 1) - (if I 0 = I 1 then 1 else 0))
  rw [hermiteTensorEntry_two]

/-! ## `P_{θ^⊥} b_k(f;θ) = b_k(f ∘ P_{θ^⊥})`

Both halves of equation (15) go into this: the algebraic half replaces `H^{(k)}(P x)` by
`H^{(k)}(x)` under `P_{θ^⊥}`, and the analytic half then removes the `P_{θ^⊥}` altogether because
`f ∘ P_{θ^⊥}` is `P_{θ^⊥}`-invariant. -/

/-- Pulling the finite sum of `applyTensor` inside the integral defining `b_k(f;θ)`. -/
theorem applyTensor_barycenterHyperplane_apply (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hfint : ∀ α : Fin n → ℕ, Integrable (fun x => restrictPerp θ f x
      * Gaussian.hermiteMulti (n := n) α (projPerpMatrix θ *ᵥ x)) (gaussianPi n))
    (I : Fin k → Fin n) :
    applyTensor M (barycenterHyperplane k θ f) I
      = ∫ x, restrictPerp θ f x
          * (applyTensor M (hermiteTensorEntry (projPerpMatrix θ *ᵥ x)) I) ∂(gaussianPi n) := by
  classical
  have hswap : ∫ x, restrictPerp θ f x
        * (applyTensor M (hermiteTensorEntry (projPerpMatrix θ *ᵥ x)) I) ∂(gaussianPi n)
      = ∑ J : Fin k → Fin n,
          ∫ x, (restrictPerp θ f x * hermiteTensorEntry (projPerpMatrix θ *ᵥ x) J)
            * ∏ j : Fin k, M (J j) (I j) ∂(gaussianPi n) := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      simp only [applyTensor, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun J _ => by ring)
    · intro J _
      exact ((hfint (multIdx J)).mul_const _)
  rw [hswap]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [integral_mul_const, ← barycenterHyperplane_eq θ hf J]

/-- **`P_{θ^⊥} b_k(f;θ) = b_k(f ∘ P_{θ^⊥})`.** -/
theorem applyTensor_barycenterHyperplane {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hfP : ∀ α : Fin n → ℕ, Integrable (fun x => restrictPerp θ f x
      * Gaussian.hermiteMulti (n := n) α (projPerpMatrix θ *ᵥ x)) (gaussianPi n))
    (hfint : ∀ α : Fin n → ℕ,
      Integrable (fun x => restrictPerp θ f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n)) :
    applyTensor (projPerpMatrix θ) (barycenterHyperplane k θ f)
      = barycenter k (restrictPerp θ f) := by
  funext I
  rw [applyTensor_barycenterHyperplane_apply _ θ hf hfP I]
  -- Algebraic half: the projected Hermite tensor at `P x` is the one at `x`
  have hleaf1 : ∀ x : Fin n → ℝ,
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry (projPerpMatrix θ *ᵥ x)) I
        = applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I :=
    fun x => congrFun (applyTensor_hermiteTensorEntry_projPerp hθ x) I
  simp only [hleaf1]
  -- Analytic half: `f ∘ P` is `P`-invariant, so the projection may be dropped
  rw [integral_mul_applyTensor_hermiteTensorEntry hθ (restrictPerp θ f)
    (isProjInvariant_restrictPerp hθ f) hfint I]
  rfl

/-- **The quantity of Theorem 6.1 is the barycenter of a single function.**  Combining the
`applyTensor_barycenterHyperplane` with the paper's equation (15), `P_{θ^⊥}(b_k(f;θ) − b_k(f))` is the `k`-th
barycenter of `f∘P_{θ^⊥} − f_θ`: restriction to the hyperplane minus averaging along the
`θ`-fibre. -/
theorem applyTensor_sub_barycenter {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hfP : ∀ α : Fin n → ℕ, Integrable (fun x => restrictPerp θ f x
      * Gaussian.hermiteMulti (n := n) α (projPerpMatrix θ *ᵥ x)) (gaussianPi n))
    (hfRint : ∀ α : Fin n → ℕ,
      Integrable (fun x => restrictPerp θ f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n))
    (hfint : ∀ α : Fin n → ℕ, Integrable (fun x => f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n))
    (hfPint : ∀ I : Fin k → Fin n,
      Integrable (fun x => f x * (applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I))
        (gaussianPi n))
    (hm : ∀ α : Fin n → ℕ,
      Integrable (fun x => marginal θ f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n)) :
    (fun I : Fin k → Fin n =>
        applyTensor (projPerpMatrix θ) (barycenterHyperplane k θ f) I
          - applyTensor (projPerpMatrix θ) (barycenter k f) I)
      = fun I => barycenter k (restrictPerp θ f) I - barycenter k (marginal θ f) I := by
  funext I
  rw [applyTensor_barycenterHyperplane hθ hf hfP hfRint,
    projPerp_barycenter_eq_barycenter_marginal hθ f hfint hfPint hm]

end

end UniqueGames.EldanMoshkovitz
