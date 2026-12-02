import Grassmann.EKL.LevelOneProduct

/-!
# The level-one inequality over `𝔽₂` via rank-one pencils

Over `K = 𝔽₂` the level-one inequality of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for
functions on spaces of linear maps* (EKL) holds with an absolute constant: for Boolean
`(1, ε)`-restriction global `f`, `(‖f^{=1}‖₂²)³ ≤ 80 ε (‖f‖₂²)³`
(`levelOne_binary_cubic_inequality`).

If `Y + Z = X` with `Y`, `Z`, `X` all of rank one, then `Y` and `Z` share the range of `X` or
share its kernel (`rank_one_add_common_range_or_kernel`); over `𝔽₂` a rank-one map is determined
by its range and kernel (`binary_rank_one_eq_of_range_ker`), so the two cases do not overlap.
Hence the rank-one Fourier coefficients of `(f^{=1})²` split into the contributions of the two
pencils, the hybrid Laplacians at `(range X, ⊤)` and at `(⊥, ker X)`
(`semanticLevel_one_product_rank_one_pencils`).  The fourth moment of each pencil is an average
of hybrid derivatives (`level_one_pencil_fourth_moment_eq_derivative_average`), which
globalness bounds; this gives `‖(f^{=1})²‖₂² ≤ 80 ε ‖f^{=1}‖₂²`
(`levelOne_semantic_fourth_moment_binary_le`).
-/

noncomputable section
namespace Grassmann.EKL
open scoped Classical BigOperators

section Pencils
variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K V] in
/-- If `Y + Z = X` and `Y`, `Z`, `X` all have rank one, then either `Y` and `Z` both have the
range of `X`, or both have the kernel of `X`. -/
theorem rank_one_add_common_range_or_kernel
    (Y Z X : W →ₗ[K] V)
    (hY : Module.finrank K (LinearMap.range Y) = 1)
    (hZ : Module.finrank K (LinearMap.range Z) = 1)
    (hX : Module.finrank K (LinearMap.range X) = 1)
    (hadd : Y + Z = X) :
    (LinearMap.range Y = LinearMap.range X ∧ LinearMap.range Z = LinearMap.range X) ∨
    (LinearMap.ker Y = LinearMap.ker X ∧ LinearMap.ker Z = LinearMap.ker X) := by
  by_cases hYZ : LinearMap.range Y = LinearMap.range Z
  · left
    have hle := LinearMap.range_add_le Y Z
    rw [hadd, ← hYZ, sup_idem] at hle
    have heq := Submodule.eq_of_le_of_finrank_eq hle (hX.trans hY.symm)
    exact ⟨heq.symm, hYZ.symm.trans heq.symm⟩
  right
  have hinf : LinearMap.range Y ⊓ LinearMap.range Z = ⊥ := by
    by_contra hn
    have hpos : 0 < Module.finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact hn (Submodule.finrank_eq_zero.mp hz)
    have hle : Module.finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) ≤ 1 := by
      exact (Submodule.finrank_mono inf_le_left).trans_eq hY
    have heq : LinearMap.range Y ⊓ LinearMap.range Z = LinearMap.range Y :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    have hyz : LinearMap.range Y ≤ LinearMap.range Z := by
      rw [← heq]
      exact inf_le_right
    exact hYZ (Submodule.eq_of_le_of_finrank_eq hyz (hY.trans hZ.symm))
  have hkerY : LinearMap.ker X ≤ LinearMap.ker Y := by
    intro w hw
    have hzero : Y w + Z w = 0 := by
      have hh := LinearMap.congr_fun hadd w
      simpa [LinearMap.mem_ker.mp hw] using hh
    have hmem : Y w ∈ LinearMap.range Y ⊓ LinearMap.range Z := by
      refine ⟨⟨w, rfl⟩, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hzero]
      exact (LinearMap.range Z).neg_mem ⟨w, rfl⟩
    rw [hinf] at hmem
    exact hmem
  have hkerZ : LinearMap.ker X ≤ LinearMap.ker Z := by
    intro w hw
    have hy : Y w = 0 := hkerY hw
    have hh := LinearMap.congr_fun hadd w
    simpa [hy, LinearMap.mem_ker.mp hw] using hh
  have hdimY : Module.finrank K (LinearMap.ker X) = Module.finrank K (LinearMap.ker Y) := by
    have hx := LinearMap.finrank_range_add_finrank_ker X
    have hy := LinearMap.finrank_range_add_finrank_ker Y
    omega
  have hdimZ : Module.finrank K (LinearMap.ker X) = Module.finrank K (LinearMap.ker Z) := by
    have hx := LinearMap.finrank_range_add_finrank_ker X
    have hz := LinearMap.finrank_range_add_finrank_ker Z
    omega
  exact ⟨(Submodule.eq_of_le_of_finrank_eq hkerY hdimY).symm,
    (Submodule.eq_of_le_of_finrank_eq hkerZ hdimZ).symm⟩

end Pencils

section Binary
variable {V W : Type*}
  [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

/-- Over `𝔽₂`, a rank-one map is determined by its range and kernel. -/
theorem binary_rank_one_eq_of_range_ker (X Y : W →ₗ[ZMod 2] V)
    (hX : Module.finrank (ZMod 2) (LinearMap.range X) = 1)
    (hr : LinearMap.range Y = LinearMap.range X)
    (hk : LinearMap.ker Y = LinearMap.ker X) : Y = X := by
  have hXne : X ≠ 0 := by
    intro hz
    rw [hz, LinearMap.range_zero, finrank_bot] at hX
    omega
  obtain ⟨w, hw⟩ : ∃ w : W, X w ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hXne
    ext w
    exact hn w
  have hspan : LinearMap.range X = (ZMod 2) ∙ X w := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨w, rfl⟩
    · rw [finrank_span_singleton hw, hX]
  have hline (x : V) (hx : x ∈ LinearMap.range X) : x = 0 ∨ x = X w := by
    rw [hspan] at hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    have hF2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hF2 a with rfl | rfl
    · left
      simpa only [zero_smul] using ha.symm
    · right
      simpa only [one_smul] using ha.symm
  have hzero (t : W) : Y t = 0 ↔ X t = 0 := by
    change t ∈ LinearMap.ker Y ↔ t ∈ LinearMap.ker X
    rw [hk]
  ext t
  rcases hline (X t) ⟨t, rfl⟩ with hx | hx
  · rw [hx]
    exact (hzero t).mpr hx
  · have hymem : Y t ∈ LinearMap.range X := hr ▸ (show Y t ∈ LinearMap.range Y from ⟨t, rfl⟩)
    rcases hline (Y t) hymem with hy | hy
    · exact (hw (hx.symm.trans ((hzero t).mp hy))).elim
    · exact hy.trans hx.symm

end Binary

section BinarySemantic
variable {V W : Type*}
  [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] [Finite V]
  [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W] [Finite W]

local instance : Finite (V →ₗ[ZMod 2] W) :=
  Finite.of_injective (fun f : V →ₗ[ZMod 2] W => (f : V → W)) DFunLike.coe_injective
local instance : Fintype (V →ₗ[ZMod 2] W) := Fintype.ofFinite _
local instance : Finite (W →ₗ[ZMod 2] V) :=
  Finite.of_injective (fun f : W →ₗ[ZMod 2] V => (f : W → V)) DFunLike.coe_injective
local instance : Fintype (W →ₗ[ZMod 2] V) := Fintype.ofFinite _
local instance (P : Submodule (ZMod 2) V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance (P : Submodule (ZMod 2) V) (Q : Submodule (ZMod 2) W) :
    Finite ((V ⧸ P) →ₗ[ZMod 2] Q) :=
  Finite.of_injective (fun f : (V ⧸ P) →ₗ[ZMod 2] Q => (f : (V ⧸ P) → Q))
    DFunLike.coe_injective
local instance (P : Submodule (ZMod 2) V) (Q : Submodule (ZMod 2) W) :
    Fintype ((V ⧸ P) →ₗ[ZMod 2] Q) := Fintype.ofFinite _
local instance : Fintype (Submodule (ZMod 2) V) := Fintype.ofFinite _
local instance : Fintype (Submodule (ZMod 2) W) := Fintype.ofFinite _

/-- Over `𝔽₂`, for `X` of rank one, the coefficient at `X` of `(f^{=1})²` is the sum of the
coefficients at `X` of the squares of the hybrid Laplacians `L_{range X, ⊤} f^{=1}` and
`L_{⊥, ker X} f^{=1}`. -/
theorem semanticLevel_one_product_rank_one_pencils
    (ψ : AddChar (ZMod 2) ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[ZMod 2] W) → ℂ)
    (X : W →ₗ[ZMod 2] V) (hX : Module.finrank (ZMod 2) (LinearMap.range X) = 1) :
    semanticCoeff ψ hψ (fun A => semanticLevel ψ hψ 1 f A * semanticLevel ψ hψ 1 f A) X =
      semanticCoeff ψ hψ (fun A =>
        hybridLaplacian ψ hψ (LinearMap.range X) ⊤ (semanticLevel ψ hψ 1 f) A *
        hybridLaplacian ψ hψ (LinearMap.range X) ⊤ (semanticLevel ψ hψ 1 f) A) X +
      semanticCoeff ψ hψ (fun A =>
        hybridLaplacian ψ hψ ⊥ (LinearMap.ker X) (semanticLevel ψ hψ 1 f) A *
        hybridLaplacian ψ hψ ⊥ (LinearMap.ker X) (semanticLevel ψ hψ 1 f) A) X := by
  classical
  let g := semanticLevel ψ hψ 1 f
  have hc (Y : W →ₗ[ZMod 2] V)
      (hY : Module.finrank (ZMod 2) (LinearMap.range Y) ≠ 1) :
      semanticCoeff ψ hψ g Y = 0 := by
    simp [g, semanticCoeff_semanticLevel, hY]
  simp_rw [semanticCoeff_mul, semanticCoeff_hybridLaplacian]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Y hYmem
  by_cases hy : Module.finrank (ZMod 2) (LinearMap.range Y) = 1
  · by_cases hz : Module.finrank (ZMod 2) (LinearMap.range (X-Y)) = 1
    · have hadd : Y+(X-Y)=X := by abel
      have hclass := rank_one_add_common_range_or_kernel Y (X-Y) X hy hz hX hadd
      have hflags :
          (derivativeRetained Y (LinearMap.range X) ⊤ ∧
            derivativeRetained (X-Y) (LinearMap.range X) ⊤) ∨
          (derivativeRetained Y ⊥ (LinearMap.ker X) ∧
            derivativeRetained (X-Y) ⊥ (LinearMap.ker X)) := by
        rcases hclass with ⟨hrY, hrZ⟩ | ⟨hkY, hkZ⟩
        · left
          exact ⟨⟨le_of_eq hrY.symm, le_top⟩, ⟨le_of_eq hrZ.symm, le_top⟩⟩
        · right
          constructor
          · refine ⟨bot_le, ?_⟩
            change LinearMap.ker Y ≤ LinearMap.ker X
            exact le_of_eq hkY
          · refine ⟨bot_le, ?_⟩
            change LinearMap.ker (X-Y) ≤ LinearMap.ker X
            exact le_of_eq hkZ
      have hno : ¬ (derivativeRetained Y (LinearMap.range X) ⊤ ∧
          derivativeRetained Y ⊥ (LinearMap.ker X)) := by
        rintro ⟨hr, hk⟩
        have hrYX : LinearMap.range Y = LinearMap.range X :=
          (Submodule.eq_of_le_of_finrank_eq hr.1 (hX.trans hy.symm)).symm
        have hkerle : LinearMap.ker Y ≤ LinearMap.ker X := hk.2
        have hkerdim : Module.finrank (ZMod 2) (LinearMap.ker Y) =
            Module.finrank (ZMod 2) (LinearMap.ker X) := by
          have hx := LinearMap.finrank_range_add_finrank_ker X
          have hy' := LinearMap.finrank_range_add_finrank_ker Y
          omega
        have hkYX : LinearMap.ker Y = LinearMap.ker X :=
          Submodule.eq_of_le_of_finrank_eq hkerle hkerdim
        have heq := binary_rank_one_eq_of_range_ker X Y hX hrYX hkYX
        rw [heq, sub_self, LinearMap.range_zero, finrank_bot] at hz
        omega
      split_ifs <;> simp_all
    · have hzero := hc (X-Y) hz
      dsimp only [g] at hzero
      split_ifs <;> simp [hzero]
  · have hzero := hc Y hy
    dsimp only [g] at hzero
    split_ifs <;> simp [hzero]

/-- Over `𝔽₂`, for `(P, Q)` of order `dim P + codim Q = 1`, the fourth moment of the hybrid
Laplacian `L_{P,Q} f^{=1}` equals the average over `T` of `(‖D_{P,Q,T} f^{=1}‖₂²)²`. -/
theorem level_one_pencil_fourth_moment_eq_derivative_average
    (ψ : AddChar (ZMod 2) ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[ZMod 2] W) → ℂ)
    (P : Submodule (ZMod 2) V) (Q : Submodule (ZMod 2) W)
    (hs : Module.finrank (ZMod 2) P +
      (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) Q) = 1) :
    l2NormSq (fun A => hybridLaplacian ψ hψ P Q (semanticLevel ψ hψ 1 f) A *
      hybridLaplacian ψ hψ P Q (semanticLevel ψ hψ 1 f) A) =
      (∑ T : V →ₗ[ZMod 2] W,
        (l2NormSq (hybridDerivative ψ hψ P Q T (semanticLevel ψ hψ 1 f)))^2) /
          (Fintype.card (V →ₗ[ZMod 2] W) : ℝ) := by
  have hpoint (T : V →ₗ[ZMod 2] W) :
      (l2NormSq (hybridDerivative ψ hψ P Q T (semanticLevel ψ hψ 1 f)))^2 =
      ‖hybridLaplacian ψ hψ P Q (semanticLevel ψ hψ 1 f) T *
        hybridLaplacian ψ hψ P Q (semanticLevel ψ hψ 1 f) T‖^2 := by
    let c := semanticCoeff ψ hψ (restrictFunction P Q T f) 0 - semanticCoeff ψ hψ f 0
    have hconst : hybridDerivative ψ hψ P Q T (semanticLevel ψ hψ 1 f) = fun _ => c :=
      hybridDerivative_level_one_eq_order_one ψ hψ f P Q T hs
    have hvalue : hybridLaplacian ψ hψ P Q (semanticLevel ψ hψ 1 f) T = c := by
      have hh := congrFun hconst 0
      rw [hybridDerivative_eq_restrict_hybridLaplacian] at hh
      simpa [restrictFunction] using hh
    rw [hconst, hvalue]
    have hcard : (Fintype.card ((V ⧸ P) →ₗ[ZMod 2] Q) : ℝ) ≠ 0 := by positivity
    simp [l2NormSq, hcard]
    ring
  unfold l2NormSq
  apply congrArg (fun r : ℝ => r / (Fintype.card (V →ₗ[ZMod 2] W) : ℝ))
  apply Finset.sum_congr rfl
  intro T hT
  exact (hpoint T).symm

/-- Over `𝔽₂`, the rank-one Fourier mass of `(f^{=1})²` is at most
`4 ∑_{P, Q} 𝔼_T (‖D_{P,Q,T} f^{=1}‖₂²)²`. -/
theorem semanticLevel_one_product_rank_one_mass_le
    (ψ : AddChar (ZMod 2) ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[ZMod 2] W) → ℂ) :
    (∑ X ∈ Finset.univ.filter (fun X : W →ₗ[ZMod 2] V =>
        Module.finrank (ZMod 2) (LinearMap.range X) = 1),
      ‖semanticCoeff ψ hψ (fun A => semanticLevel ψ hψ 1 f A *
        semanticLevel ψ hψ 1 f A) X‖^2) ≤
      4 * (∑ P : Submodule (ZMod 2) V, ∑ Q : Submodule (ZMod 2) W,
        (∑ T : V →ₗ[ZMod 2] W,
          (l2NormSq (hybridDerivative ψ hψ P Q T (semanticLevel ψ hψ 1 f)))^2) /
            (Fintype.card (V →ₗ[ZMod 2] W) : ℝ)) := by
  classical
  let g := semanticLevel ψ hψ 1 f
  let R := Finset.univ.filter (fun X : W →ₗ[ZMod 2] V =>
    Module.finrank (ZMod 2) (LinearMap.range X) = 1)
  let order (P : Submodule (ZMod 2) V) (Q : Submodule (ZMod 2) W) :=
    Module.finrank (ZMod 2) P +
      (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) Q)
  let a (P : Submodule (ZMod 2) V) (Q : Submodule (ZMod 2) W)
      (X : W →ₗ[ZMod 2] V) :=
    ‖semanticCoeff ψ hψ (fun A => hybridLaplacian ψ hψ P Q g A *
      hybridLaplacian ψ hψ P Q g A) X‖^2
  let D (P : Submodule (ZMod 2) V) (Q : Submodule (ZMod 2) W) :=
    (∑ T : V →ₗ[ZMod 2] W, (l2NormSq (hybridDerivative ψ hψ P Q T g))^2) /
      (Fintype.card (V →ₗ[ZMod 2] W) : ℝ)
  let M (X : W →ₗ[ZMod 2] V) :=
    ∑ P : Submodule (ZMod 2) V, ∑ Q : Submodule (ZMod 2) W,
      if order P Q = 1 then a P Q X else 0
  have hD (P : Submodule (ZMod 2) V) (Q : Submodule (ZMod 2) W) : 0 ≤ D P Q := by
    dsimp [D]
    positivity
  have hselected (P : Submodule (ZMod 2) V) (Q : Submodule (ZMod 2) W)
      (X : W →ₗ[ZMod 2] V) (hs : order P Q = 1) : a P Q X ≤ M X := by
    calc
      _ = (if order P Q = 1 then a P Q X else 0) := by rw [ite_eq_left hs]
      _ ≤ ∑ Q' : Submodule (ZMod 2) W,
          if order P Q' = 1 then a P Q' X else 0 :=
        Finset.single_le_sum (f := fun Q' : Submodule (ZMod 2) W =>
          if order P Q' = 1 then a P Q' X else 0)
          (fun Q' _ => by split_ifs <;> positivity)
          (Finset.mem_univ Q)
      _ ≤ M X := Finset.single_le_sum (f := fun P' : Submodule (ZMod 2) V =>
        ∑ Q' : Submodule (ZMod 2) W, if order P' Q' = 1 then a P' Q' X else 0)
        (fun P' _ => Finset.sum_nonneg (fun Q' _ => by split_ifs <;> positivity))
        (Finset.mem_univ P)
  have hpoint (X : W →ₗ[ZMod 2] V) (hXR : X ∈ R) :
      ‖semanticCoeff ψ hψ (fun A => g A * g A) X‖^2 ≤ 4 * M X := by
    have hx := (Finset.mem_filter.mp hXR).2
    have hrow : a (LinearMap.range X) ⊤ X ≤ M X := hselected _ _ X (by
      dsimp [order]
      simpa only [finrank_top, Nat.sub_self, add_zero] using hx)
    have hcol : a ⊥ (LinearMap.ker X) X ≤ M X := hselected _ _ X (by
      dsimp [order]
      rw [finrank_bot, zero_add]
      have hdim := LinearMap.finrank_range_add_finrank_ker X
      omega)
    rw [semanticLevel_one_product_rank_one_pencils ψ hψ f X hx]
    let b := semanticCoeff ψ hψ (fun A => hybridLaplacian ψ hψ (LinearMap.range X) ⊤ g A *
      hybridLaplacian ψ hψ (LinearMap.range X) ⊤ g A) X
    let c := semanticCoeff ψ hψ (fun A => hybridLaplacian ψ hψ ⊥ (LinearMap.ker X) g A *
      hybridLaplacian ψ hψ ⊥ (LinearMap.ker X) g A) X
    change ‖b+c‖^2 ≤ 4 * M X
    have hnorm := pow_le_pow_left₀ (norm_nonneg (b+c)) (norm_add_le b c) 2
    change ‖b‖^2 ≤ M X at hrow
    change ‖c‖^2 ≤ M X at hcol
    nlinarith only [hnorm, hrow, hcol, sq_nonneg (‖b‖-‖c‖)]
  have hpair (P : Submodule (ZMod 2) V) (Q : Submodule (ZMod 2) W) :
      (∑ X ∈ R, if order P Q = 1 then a P Q X else 0) ≤ D P Q := by
    by_cases hs : order P Q = 1
    · simp only [ite_eq_left hs]
      calc
        _ ≤ ∑ X : W →ₗ[ZMod 2] V, a P Q X :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun X _ _ => sq_nonneg _)
        _ = l2NormSq (fun A => hybridLaplacian ψ hψ P Q g A *
            hybridLaplacian ψ hψ P Q g A) := (semantic_parseval ψ hψ _).symm
        _ = D P Q := level_one_pencil_fourth_moment_eq_derivative_average ψ hψ f P Q hs
    · simpa only [ite_eq_right hs, Finset.sum_const_zero] using hD P Q
  change (∑ X ∈ R, _) ≤ 4 * ∑ P, ∑ Q, D P Q
  calc
    _ ≤ ∑ X ∈ R, 4 * M X := Finset.sum_le_sum hpoint
    _ = 4 * (∑ P : Submodule (ZMod 2) V, ∑ Q : Submodule (ZMod 2) W,
        ∑ X ∈ R, if order P Q = 1 then a P Q X else 0) := by
      rw [← Finset.mul_sum]
      congr 1
      dsimp only [M]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro P hP
      rw [Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun P _ => Finset.sum_le_sum (fun Q _ => hpair P Q))) (by norm_num)

/-- Over `𝔽₂`, for `(1, ε)`-restriction global `f`, `‖(f^{=1})²‖₂² ≤ 80 ε ‖f^{=1}‖₂²`. -/
theorem levelOne_semantic_fourth_moment_binary_le
    (ψ : AddChar (ZMod 2) ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[ZMod 2] W) → ℂ)
    (ε : ℝ) (hglobal : IsRestrictionGlobalSem 1 ε f) :
    l2NormSq (fun A => semanticLevel ψ hψ 1 f A * semanticLevel ψ hψ 1 f A) ≤
      80 * ε * l2NormSq (semanticLevel ψ hψ 1 f) := by
  let g := semanticLevel ψ hψ 1 f
  let H := ∑ P : Submodule (ZMod 2) V, ∑ Q : Submodule (ZMod 2) W,
    (∑ T : V →ₗ[ZMod 2] W, (l2NormSq (hybridDerivative ψ hψ P Q T g))^2) /
      (Fintype.card (V →ₗ[ZMod 2] W) : ℝ)
  have hsplit := semanticLevel_one_fourth_moment_le_rank_one_mass ψ hψ f
  have hrankone := semanticLevel_one_product_rank_one_mass_le ψ hψ f
  have hH : H ≤ 12 * ε * l2NormSq g :=
    levelOne_semantic_derivative_sum_le ψ hψ f ε hglobal
  have hn : 0 ≤ l2NormSq g := by unfold l2NormSq; positivity
  have hnorm : l2NormSq g ≤ ε := by
    have hh := hglobal ⊥ ⊤ 0 (by simp)
    rw [restrictFunction_bot_top_l2NormSq_eq] at hh
    exact (semanticLevel_l2NormSq_le ψ hψ 1 f).trans hh
  have hε : 0 ≤ ε := hn.trans hnorm
  have hsquare : (l2NormSq g)^2 ≤ ε * l2NormSq g := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hnorm hn
  have hpre : l2NormSq (fun A => g A * g A) ≤ 17 * (l2NormSq g)^2 + 4 * H := by
    have hc : 1 + (Nat.card (ZMod 2) : ℝ)^4 = 17 := by norm_num [Nat.card_eq_fintype_card]
    rw [hc] at hsplit
    exact hsplit.trans (add_le_add le_rfl hrankone)
  nlinarith only [hpre, hsquare, hH, mul_nonneg hε hn]

end BinarySemantic

/-- The level-one inequality over `𝔽₂`: if `f : Bil 𝔽₂ n m → {0, 1}` is `(1, ε)`-restriction
global, then `(‖f^{=1}‖₂²)³ ≤ 80 ε (‖f‖₂²)³`. -/
theorem levelOne_binary_cubic_inequality
    (ψ : AddChar (ZMod 2) ℂ) (hψ : ψ ≠ 1) (n m : ℕ) (ε : ℝ)
    (f : Bil (ZMod 2) n m → ℝ) (hf : ∀ X, f X = 0 ∨ f X = 1)
    (hglobal : IsRestrictionGlobal 1 ε f) :
    (mom 2 (levelPart ψ 1 fun X => (f X : ℂ)))^3 ≤
      80 * ε * (mom 2 (fun X => (f X : ℂ)))^3 := by
  let K := ZMod 2
  have : Finite ((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) :=
    Finite.of_surjective (⊥ : Submodule K (Fin m → K)).mkQ
      (⊥ : Submodule K (Fin m → K)).mkQ_surjective
  letI : Fintype ((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) := Fintype.ofFinite _
  have : Finite (((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) →ₗ[K]
      (⊤ : Submodule K (Fin n → K))) :=
    Finite.of_injective
      (fun L => (L : ((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) →
        (⊤ : Submodule K (Fin n → K)))) DFunLike.coe_injective
  letI : Fintype (((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) →ₗ[K]
      (⊤ : Submodule K (Fin n → K))) := Fintype.ofFinite _
  let F : Bil K n m → ℂ := fun X => (f X : ℂ)
  let G : ((Fin m → K) →ₗ[K] (Fin n → K)) → ℂ :=
    fun L => F (LinearMap.toMatrix' L)
  have hglobalSem := matrix_isRestrictionGlobal_to_semantic (K := K) hglobal
  have hsem := levelOne_semantic_fourth_moment_binary_le ψ hψ G ε hglobalSem
  let H : Bil K n m → ℂ := levelPart ψ 1 F
  have hleftfun :
      (fun A => semanticLevel ψ hψ 1 G A * semanticLevel ψ hψ 1 G A) =
        (fun L => H (LinearMap.toMatrix' L) * H (LinearMap.toMatrix' L)) := by
    funext L
    have hm := matrix_semanticLevel_eq_levelPart ψ hψ 1 F (LinearMap.toMatrix' L)
    simpa [G, H, F] using congrArg (fun z : ℂ => z * z) hm
  have hrightfun :
      semanticLevel ψ hψ 1 G=fun L => H (LinearMap.toMatrix' L) := by
    funext L
    have hm := matrix_semanticLevel_eq_levelPart ψ hψ 1 F (LinearMap.toMatrix' L)
    simpa [G,H,F] using hm
  have hsem' : mom 4 H ≤ (80 : ℝ)*ε*mom 2 H := by
    rw [← matrix_l4NormSq_eq_mom4 H, ← hleftfun,
      ← matrix_l2NormSq_eq_mom2 H, ← hrightfun]
    exact hsem
  have hholder := levelD_boolean_projection_holder ψ hψ 1 f hf
  have hμ : 0 ≤ mom 2 F := by unfold mom avgOn; positivity
  have hbase : (mom 2 H)^4 ≤ (80 : ℝ)*ε*mom 2 H*(mom 2 F)^3 :=
    hholder.trans (mul_le_mul_of_nonneg_right hsem' (by positivity))
  have hx : 0 ≤ mom 2 H := by unfold mom avgOn; positivity
  by_cases hzero : mom 2 H=0
  · have hε : 0 ≤ ε := by
      have h := hglobalSem ⊥ ⊤ 0 (by simp)
      exact (show 0 ≤ l2NormSq (restrictFunction ⊥ ⊤ 0 G) by
        unfold l2NormSq; positivity).trans h
    change (mom 2 H)^3 ≤ (80 : ℝ)*ε*(mom 2 F)^3
    rw [hzero]
    simp only [zero_pow (by norm_num : (3 : ℕ)≠0)]
    positivity
  · have hxpos : 0 < mom 2 H := lt_of_le_of_ne hx (Ne.symm hzero)
    have hm : (mom 2 H)^3*mom 2 H ≤
        ((80 : ℝ)*ε*(mom 2 F)^3)*mom 2 H := by
      convert hbase using 1 <;> ring
    have hc := (mul_le_mul_iff_left₀ hxpos).mp hm
    simpa [H,F,Nat.card_eq_fintype_card] using hc
end Grassmann.EKL
