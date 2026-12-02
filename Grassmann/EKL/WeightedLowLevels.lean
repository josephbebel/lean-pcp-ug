import Grassmann.EKL.RankLeOneOperator
import Grassmann.EKL.LevelOnePencils

/-!
# Explicit-constant bounds for the rank-at-most-one perturbation over `𝔽₂`

Over `𝔽₂` the spectral identity `⟨f, 𝒯 f⟩ = ∑_d 2^{-d} ‖f^{=d}‖²` for the operator
`𝒯 = rankOnePerturb` keeps the two lowest levels exactly: level `0` is `𝔼[f]²`
(`mom2_levelPart_zero_eq_mean_sq`), level `1` has eigenvalue `1/2`, and only the tail `d ≥ 2` is
bounded by `1/4` (`innerAvg_rankOnePerturb_le_weighted_zero_one`).  Bounding the level-one mass by
the cubic level-one inequalities then gives, for Boolean `(1, ε)`-restriction global `f`,
`⟨f, 𝒯 f⟩ ≤ (439/1024) 𝔼[f]` at `ε = 2^{-73/2}`
(`innerAvg_rankOnePerturb_le_of_global_one_weighted`) and `⟨f, 𝒯 f⟩ ≤ (25/64) 𝔼[f]` at
`ε = 2^{-9}` (`innerAvg_rankOnePerturb_le_of_global_one_binary`).
-/
noncomputable section
namespace Grassmann.EKL
open scoped Classical BigOperators

/-- Over `𝔽₂`, for Boolean `f`,
`⟨f, 𝒯 f⟩ ≤ (1/4) 𝔼[f] + (3/4) ‖f^{=0}‖² + (1/4) ‖f^{=1}‖²`. -/
theorem innerAvg_rankOnePerturb_le_weighted_zero_one {n m : ℕ}
    (ψ : AddChar (ZMod 2) ℂ) (hψ : ψ≠1)
    (f : Bil (ZMod 2) n m → ℝ) (h01 : ∀ X, f X=0 ∨ f X=1) :
    innerAvg f (rankOnePerturb f) ≤
      (1/4 : ℝ)*avgOn Finset.univ f+
      (3/4 : ℝ)*mom 2 (levelPart ψ 0 fun X => (f X : ℂ))+
      (1/4 : ℝ)*mom 2 (levelPart ψ 1 fun X => (f X : ℂ)) := by
  classical
  let F : Bil (ZMod 2) n m → ℂ := fun X => (f X : ℂ)
  let M (d : ℕ) := mom 2 (levelPart ψ d F)
  let R := Finset.range (min n m+1)
  have hnon (d : ℕ) : 0 ≤ M d := mom2_levelPart_nonneg ψ d F
  have hmass : (∑ d ∈ R, M d)=avgOn Finset.univ f := by
    rw [← mom2_eq_avgOn_of_boolean f h01]
    exact sum_mom2_levelPart ψ hψ F
  have hs : innerAvg f (rankOnePerturb f)=∑ d ∈ R, (2 : ℝ)^(-(d : ℤ))*M d := by
    simpa only [ZMod.card, Nat.cast_ofNat] using innerAvg_rankOnePerturb_eq_sum ψ hψ f
  have hpoint (d : ℕ) :
      (2 : ℝ)^(-(d : ℤ))*M d ≤ (1/4 : ℝ)*M d+
        (if d=0 then (3/4 : ℝ)*M 0 else 0)+
        (if d=1 then (1/4 : ℝ)*M 1 else 0) := by
    by_cases hd0 : d=0
    · subst d
      norm_num
      linarith
    · by_cases hd1 : d=1
      · subst d
        norm_num
        linarith
      · rw [ite_eq_right hd0,ite_eq_right hd1,add_zero,add_zero]
        apply mul_le_mul_of_nonneg_right _ (hnon d)
        calc
          _ ≤ (2 : ℝ)^(-(2 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = _ := by norm_num
  have hz : (∑ d ∈ R, if d=0 then (3/4 : ℝ)*M 0 else 0) ≤ (3/4 : ℝ)*M 0 := by
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hnon 0)
  have ho : (∑ d ∈ R, if d=1 then (1/4 : ℝ)*M 1 else 0) ≤ (1/4 : ℝ)*M 1 := by
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hnon 1)
  rw [hs]
  calc
    _ ≤ ∑ d ∈ R, ((1/4 : ℝ)*M d+
        (if d=0 then (3/4 : ℝ)*M 0 else 0)+
        (if d=1 then (1/4 : ℝ)*M 1 else 0)) :=
      Finset.sum_le_sum (fun d _ => hpoint d)
    _ = (1/4 : ℝ)*avgOn Finset.univ f+
        (∑ d ∈ R, if d=0 then (3/4 : ℝ)*M 0 else 0)+
        (∑ d ∈ R, if d=1 then (1/4 : ℝ)*M 1 else 0) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hmass]
    _ ≤ _ := add_le_add (add_le_add le_rfl hz) ho

/-- The level-zero mass is the squared mean: `‖f^{=0}‖² = 𝔼[f]²`. -/
theorem mom2_levelPart_zero_eq_mean_sq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n m : ℕ} (ψ : AddChar K ℂ) (f : Bil K n m → ℝ) :
    mom 2 (levelPart ψ 0 fun X => (f X : ℂ))=(avgOn Finset.univ f)^2 := by
  classical
  have hrankzero (S : Bil K n m) (hs : S.rank=0) : S=0 := by
    have hspan : Submodule.span K (Set.range S.col)=⊥ := by
      apply Submodule.finrank_eq_zero.mp
      rw [← Matrix.rank_eq_finrank_span_cols]
      exact hs
    ext i j
    have hj : S.col j ∈ (⊥ : Submodule K (Fin n → K)) := by
      rw [← hspan]
      exact Submodule.subset_span ⟨j,rfl⟩
    exact congrFun (show S.col j=0 from hj) i
  have hconst : levelPart ψ 0 (fun X => (f X : ℂ))=
      fun _ => (avgOn Finset.univ f : ℂ) := by
    funext X
    unfold levelPart
    rw [Finset.sum_eq_single 0]
    · simp [fourierCoeff,bilChar,bilPairing,cavg,avgOn]
    · intro S hS hne
      exact (hne (hrankzero S (Finset.mem_filter.mp hS).2)).elim
    · simp [Matrix.rank_zero]
  rw [hconst]
  have hcard : (Fintype.card (Bil K n m) : ℝ)≠0 := by positivity
  change avgOn Finset.univ (fun _ : Bil K n m => ‖(avgOn Finset.univ f : ℂ)‖^2)=_
  rw [show ‖(avgOn Finset.univ f : ℂ)‖^2=(avgOn Finset.univ f)^2 by
    simp [Complex.norm_real,Real.norm_eq_abs,sq_abs]]
  simp [avgOn,hcard]

/-- Over `𝔽₂`, a Boolean `(1, 2^{-73/2})`-restriction global `f` satisfies
`⟨f, 𝒯 f⟩ ≤ (439/1024) 𝔼[f]`.  The level-one mass is bounded by `levelOne_cubic_inequality`. -/
theorem innerAvg_rankOnePerturb_le_of_global_one_weighted {n m : ℕ}
    (f : Bil (ZMod 2) n m → ℝ) (h01 : ∀ X, f X=0 ∨ f X=1)
    (hg : IsRestrictionGlobal 1 ((2 : ℝ)^(-(73/2 : ℝ))) f) :
    innerAvg f (rankOnePerturb f) ≤ (439/1024 : ℝ)*avgOn Finset.univ f := by
  classical
  obtain ⟨ψ,hψ⟩ := exists_addChar_ne_one (K := ZMod 2)
  let μ := avgOn Finset.univ f
  let ε : ℝ := (2 : ℝ)^(-(73/2 : ℝ))
  let M := mom 2 (levelPart ψ 1 fun X => (f X : ℂ))
  have hmom := mom2_eq_avgOn_of_boolean f h01
  have hμ : 0 ≤ μ := by
    dsimp [μ]
    rw [← hmom]
    unfold mom avgOn
    positivity
  have hM : 0 ≤ M := mom2_levelPart_nonneg ψ 1 _
  have hzoom : zoomSet (0 : Matrix (Fin m) (Fin 0) (ZMod 2))
      (0 : Matrix (Fin n) (Fin 0) (ZMod 2))
      (0 : Matrix (Fin 0) (Fin n) (ZMod 2))
      (0 : Matrix (Fin 0) (Fin m) (ZMod 2))=Finset.univ := by
    ext X
    simp [zoomSet]
  have hμbound : μ ≤ ε := by
    have h := hg 0 0 (by norm_num)
      (0 : Matrix (Fin m) (Fin 0) (ZMod 2))
      (0 : Matrix (Fin n) (Fin 0) (ZMod 2))
      (0 : Matrix (Fin 0) (Fin n) (ZMod 2))
      (0 : Matrix (Fin 0) (Fin m) (ZMod 2)) (by rw [hzoom]; exact Finset.univ_nonempty)
    rw [hzoom] at h
    have hsquare (X : Bil (ZMod 2) n m) : f X^2=f X := by
      rcases h01 X with h | h <;> simp [h]
    simpa only [hsquare] using h
  have hcoef : (2 : ℝ)^35*ε ≤ (5/7 : ℝ)^3 := by
    dsimp [ε]
    rw [← Real.rpow_natCast (2 : ℝ) 35,← Real.rpow_add (by norm_num : (0 : ℝ)<2)]
    norm_num
    have hs : ((2 : ℝ)^(-(3/2 : ℝ)))^2=(1/8 : ℝ) := by
      rw [← Real.rpow_natCast ((2 : ℝ)^(-(3/2 : ℝ))) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 125/343)
      (by norm_num : (2 : ℕ)≠0)).mp
    rw [hs]
    norm_num
  have hcubic := levelOne_cubic_inequality (ZMod 2) ψ hψ n m ε f h01 hg
  rw [hmom] at hcubic
  simp only [ZMod.card,Nat.cast_ofNat] at hcubic
  have hMbound : M ≤ (5/7 : ℝ)*μ := by
    apply (pow_le_pow_iff_left₀ hM (by positivity) (by norm_num : (3 : ℕ)≠0)).mp
    calc
      M^3 ≤ (2 : ℝ)^35*ε*μ^3 := hcubic
      _ ≤ (5/7 : ℝ)^3*μ^3 := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  have hspectral := innerAvg_rankOnePerturb_le_weighted_zero_one ψ hψ f h01
  rw [mom2_levelPart_zero_eq_mean_sq ψ f] at hspectral
  have hsmall : ε ≤ (2 : ℝ)^(-(16 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hscalar : (1/4 : ℝ)+(3/4 : ℝ)*ε+(1/4 : ℝ)*(5/7) ≤ 439/1024 := by
    norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hsmall
    linarith only [hsmall]
  have hzero : μ^2 ≤ ε*μ := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hμbound hμ
  change innerAvg f (rankOnePerturb f) ≤ (439/1024 : ℝ)*μ
  calc
    _ ≤ (1/4 : ℝ)*μ+(3/4 : ℝ)*μ^2+(1/4 : ℝ)*M := hspectral
    _ ≤ (1/4 : ℝ)*μ+(3/4 : ℝ)*(ε*μ)+(1/4 : ℝ)*((5/7 : ℝ)*μ) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hzero (by norm_num)))
        (mul_le_mul_of_nonneg_left hMbound (by norm_num))
    _ = ((1/4 : ℝ)+(3/4 : ℝ)*ε+(1/4 : ℝ)*(5/7))*μ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscalar hμ

/-- Over `𝔽₂`, a Boolean `(1, 2^{-9})`-restriction global `f` satisfies
`⟨f, 𝒯 f⟩ ≤ (25/64) 𝔼[f]`.  The level-one mass is bounded by
`levelOne_binary_cubic_inequality`. -/
theorem innerAvg_rankOnePerturb_le_of_global_one_binary {n m : ℕ}
    (f : Bil (ZMod 2) n m → ℝ) (h01 : ∀ X, f X=0 ∨ f X=1)
    (hg : IsRestrictionGlobal 1 ((2 : ℝ)^(-(9 : ℝ))) f) :
    innerAvg f (rankOnePerturb f) ≤ (25/64 : ℝ)*avgOn Finset.univ f := by
  classical
  obtain ⟨ψ,hψ⟩ := exists_addChar_ne_one (K := ZMod 2)
  let μ := avgOn Finset.univ f
  let ε : ℝ := (2 : ℝ)^(-(9 : ℝ))
  let M := mom 2 (levelPart ψ 1 fun X => (f X : ℂ))
  have hmom := mom2_eq_avgOn_of_boolean f h01
  have hμ : 0 ≤ μ := by
    dsimp [μ]
    rw [← hmom]
    unfold mom avgOn
    positivity
  have hM : 0 ≤ M := mom2_levelPart_nonneg ψ 1 _
  have hzoom : zoomSet (0 : Matrix (Fin m) (Fin 0) (ZMod 2))
      (0 : Matrix (Fin n) (Fin 0) (ZMod 2))
      (0 : Matrix (Fin 0) (Fin n) (ZMod 2))
      (0 : Matrix (Fin 0) (Fin m) (ZMod 2))=Finset.univ := by
    ext X
    simp [zoomSet]
  have hμbound : μ ≤ ε := by
    have h := hg 0 0 (by norm_num)
      (0 : Matrix (Fin m) (Fin 0) (ZMod 2))
      (0 : Matrix (Fin n) (Fin 0) (ZMod 2))
      (0 : Matrix (Fin 0) (Fin n) (ZMod 2))
      (0 : Matrix (Fin 0) (Fin m) (ZMod 2)) (by rw [hzoom]; exact Finset.univ_nonempty)
    rw [hzoom] at h
    have hsquare (X : Bil (ZMod 2) n m) : f X^2=f X := by
      rcases h01 X with h | h <;> simp [h]
    simpa only [hsquare] using h
  have hcoef : (80 : ℝ)*ε ≤ (11/20 : ℝ)^3 := by
    norm_num [ε, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hcubic := levelOne_binary_cubic_inequality ψ hψ n m ε f h01 hg
  rw [hmom] at hcubic
  have hMbound : M ≤ (11/20 : ℝ)*μ := by
    apply (pow_le_pow_iff_left₀ hM (by positivity) (by norm_num : (3 : ℕ)≠0)).mp
    calc
      M^3 ≤ (80 : ℝ)*ε*μ^3 := hcubic
      _ ≤ (11/20 : ℝ)^3*μ^3 := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  have hspectral := innerAvg_rankOnePerturb_le_weighted_zero_one ψ hψ f h01
  rw [mom2_levelPart_zero_eq_mean_sq ψ f] at hspectral
  have hscalar : (1/4 : ℝ)+(3/4 : ℝ)*ε+(1/4 : ℝ)*(11/20) ≤ 25/64 := by
    norm_num [ε, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hzero : μ^2 ≤ ε*μ := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hμbound hμ
  change innerAvg f (rankOnePerturb f) ≤ (25/64 : ℝ)*μ
  calc
    _ ≤ (1/4 : ℝ)*μ+(3/4 : ℝ)*μ^2+(1/4 : ℝ)*M := hspectral
    _ ≤ (1/4 : ℝ)*μ+(3/4 : ℝ)*(ε*μ)+(1/4 : ℝ)*((11/20 : ℝ)*μ) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hzero (by norm_num)))
        (mul_le_mul_of_nonneg_left hMbound (by norm_num))
    _ = ((1/4 : ℝ)+(3/4 : ℝ)*ε+(1/4 : ℝ)*(11/20))*μ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscalar hμ

end Grassmann.EKL
