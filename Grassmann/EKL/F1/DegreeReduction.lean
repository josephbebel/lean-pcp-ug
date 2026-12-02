import Grassmann.EKL.Derivative.Rank

/-!
# EKL Lemma F1: linear degree reduction

This file proves the linear-algebraic lemma of Section 5 ("The degree-reduction lemma") of
Ellis–Kindler–Lifshitz (EKL), *An analogue of Bonami's Lemma for functions on spaces of linear
maps, and 2-2 Games*, which shows that every pair `(Y, Z)` with `Y + Z = X` lies in one of the two
classes `𝓕₁(X)`, `𝓕₂(X)` of that section; we call it Lemma F1. In the form proved here
(`degreeReduction_F1`): if `Y + Z = X` in `𝓛(W, V)`, the images of `X, Y, Z` meet only in `0`,
and the kernels of `X, Y, Z` span `W`, then `X = Y' + Z'` with `Y' ≤ Y`, `Z' ≤ Z` (in the order
`MapLE`) and `rank X = rank Y' + rank Z'`.

As in the paper, `Z'` agrees with `Z` on `ker Y` and vanishes on `ker Z + ker X`, and symmetrically
for `Y'` (`degreeReduction_F1_construct`). In the proof the partial maps on these kernels are glued
with `LinearPMap.sup` and extended to all of `W` with `LinearMap.exists_extend`.
-/

noncomputable section

namespace Grassmann.EKL

variable {K V W : Type*} [DivisionRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- The maps of EKL Lemma F1. Under the hypotheses of `degreeReduction_F1`, there are `Y'`, `Z'`
with `Y' + Z' = X` such that `Y'` agrees with `Y` on `ker Z` and vanishes on `ker Y` and
`ker X`, `Z'` agrees with `Z` on `ker Y` and vanishes on `ker Z` and `ker X`, and every `Y' w`
(resp. `Z' w`) is `Y u` for some `u ∈ ker Z` with `w - u ∈ ker Y + ker X` (resp. `Z u`, with
`u ∈ ker Y`, `w - u ∈ ker Z + ker X`). -/
theorem degreeReduction_F1_construct
    (X Y Z : W →ₗ[K] V) (hXZ : Y + Z = X)
    (hI : LinearMap.range Y ⊓ LinearMap.range Z ⊓ LinearMap.range X = ⊥)
    (hK : LinearMap.ker Y ⊔ LinearMap.ker Z ⊔ LinearMap.ker X = ⊤) :
    ∃ Y' Z', Y' + Z' = X ∧
      (∀ w, w ∈ LinearMap.ker Z → Y' w = Y w) ∧
      (∀ w, w ∈ LinearMap.ker Y → Y' w = 0) ∧
      (∀ w, w ∈ LinearMap.ker X → Y' w = 0) ∧
      (∀ w, w ∈ LinearMap.ker Y → Z' w = Z w) ∧
      (∀ w, w ∈ LinearMap.ker Z → Z' w = 0) ∧
      (∀ w, w ∈ LinearMap.ker X → Z' w = 0) ∧
      (∀ w, ∃ u : LinearMap.ker Z,
        ∃ v : ↥(LinearMap.ker Y ⊔ LinearMap.ker X),
          (u : W) + (v : W) = w ∧ Y' w = Y (u : W)) ∧
      (∀ w, ∃ u : LinearMap.ker Y,
        ∃ v : ↥(LinearMap.ker Z ⊔ LinearMap.ker X),
          (u : W) + (v : W) = w ∧ Z' w = Z (u : W)) := by
  have hspanY : LinearMap.ker Z ⊔
      (LinearMap.ker Y ⊔ LinearMap.ker X) = ⊤ := by
    simpa [sup_assoc, sup_comm, sup_left_comm] using hK
  have hspanZ : LinearMap.ker Y ⊔
      (LinearMap.ker Z ⊔ LinearMap.ker X) = ⊤ := by
    simpa [sup_assoc, sup_comm, sup_left_comm] using hK
  have hzero : ∀ v : V, v ∈ LinearMap.range Y →
      v ∈ LinearMap.range Z → v ∈ LinearMap.range X → v = 0 := by
    intro v hvY hvZ hvX
    have hv : v ∈ (⊥ : Submodule K V) := by
      rw [← hI]
      exact ⟨⟨hvY, hvZ⟩, hvX⟩
    simpa using hv
  have hcompatY : ∀ (u : LinearMap.ker Z)
      (v : ↥(LinearMap.ker Y ⊔ LinearMap.ker X)),
      (u : W) = (v : W) → Y (u : W) = 0 := by
    intro u v huv
    rcases Submodule.mem_sup.mp v.property with ⟨y, hy, x, hx, hv⟩
    have hy0 : Y y = 0 := LinearMap.mem_ker.mp hy
    have hx0 : X x = 0 := LinearMap.mem_ker.mp hx
    have huv' : (u : W) = y + x := huv.trans hv.symm
    have hzy : Z y = - Z x := by
      have hh : 0 = Z y + Z x := by
        simpa [u.property] using congrArg Z huv'
      exact eq_neg_of_add_eq_zero_left hh.symm
    have hxy : Y x = - Z x := by
      rw [← hXZ] at hx0
      exact eq_neg_of_add_eq_zero_left (by simpa using hx0)
    have hyx : Y (u : W) = Y x := by
      rw [huv']
      simp [hy0]
    have hcommon : Z y = Y x := by rw [hzy, ← hxy]
    have hcommonY : Z y ∈ LinearMap.range Y := by
      rw [hcommon]
      exact ⟨x, rfl⟩
    have hcommonZ : Z y ∈ LinearMap.range Z := ⟨y, rfl⟩
    have hcommonX : Z y ∈ LinearMap.range X := by
      rw [← hXZ]
      exact ⟨y, by simp [hy0]⟩
    have hz : Z y = 0 := hzero _ hcommonY hcommonZ hcommonX
    have hxzero : Y x = 0 := hcommon.symm.trans hz
    exact hyx.trans hxzero
  have hcompatZ : ∀ (u : LinearMap.ker Y)
      (v : ↥(LinearMap.ker Z ⊔ LinearMap.ker X)),
      (u : W) = (v : W) → Z (u : W) = 0 := by
    intro u v huv
    rcases Submodule.mem_sup.mp v.property with ⟨z, hz, x, hx, hv⟩
    have hz0 : Z z = 0 := LinearMap.mem_ker.mp hz
    have hx0 : X x = 0 := LinearMap.mem_ker.mp hx
    have huv' : (u : W) = z + x := huv.trans hv.symm
    have hyz : Y z = - Y x := by
      have hh : 0 = Y z + Y x := by
        simpa [u.property] using congrArg Y huv'
      exact eq_neg_of_add_eq_zero_left hh.symm
    have hzx : Z x = - Y x := by
      rw [← hXZ] at hx0
      exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hx0)
    have hzu : Z (u : W) = Z x := by
      rw [huv']
      simp [hz0]
    have hcommon : Y z = Z x := by rw [hyz, ← hzx]
    have hcommonZ : Y z ∈ LinearMap.range Z := by
      rw [hcommon]
      exact ⟨x, rfl⟩
    have hcommonY : Y z ∈ LinearMap.range Y := ⟨z, rfl⟩
    have hcommonX : Y z ∈ LinearMap.range X := by
      rw [← hXZ]
      exact ⟨z, by simp [hz0]⟩
    have hyzero : Y z = 0 := hzero _ hcommonY hcommonZ hcommonX
    have hxzero : Z x = 0 := hcommon.symm.trans hyzero
    exact hzu.trans hxzero
  let pY : W →ₗ.[K] V :=
    ⟨LinearMap.ker Z, Y.comp (LinearMap.ker Z).subtype⟩
  let qY : W →ₗ.[K] V :=
    ⟨LinearMap.ker Y ⊔ LinearMap.ker X, 0⟩
  have hcY : ∀ (u : pY.domain) (v : qY.domain),
      (u : W) = (v : W) → (pY u : V) = (qY v : V) := by
    intro u v huv
    change Y (u : W) = 0
    apply hcompatY
    exact huv
  let pZ : W →ₗ.[K] V :=
    ⟨LinearMap.ker Y, Z.comp (LinearMap.ker Y).subtype⟩
  let qZ : W →ₗ.[K] V :=
    ⟨LinearMap.ker Z ⊔ LinearMap.ker X, 0⟩
  have hcZ : ∀ (u : pZ.domain) (v : qZ.domain),
      (u : W) = (v : W) → (pZ u : V) = (qZ v : V) := by
    intro u v huv
    change Z (u : W) = 0
    apply hcompatZ
    exact huv
  obtain ⟨Y', hYext⟩ : ∃ g : W →ₗ[K] V,
      g.comp (LinearMap.ker Z ⊔
        (LinearMap.ker Y ⊔ LinearMap.ker X)).subtype =
        (pY.sup qY hcY).toFun := by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (pY.sup qY hcY).toFun
    exact ⟨g, hg⟩
  obtain ⟨Z', hZext⟩ : ∃ g : W →ₗ[K] V,
      g.comp (LinearMap.ker Y ⊔
        (LinearMap.ker Z ⊔ LinearMap.ker X)).subtype =
        (pZ.sup qZ hcZ).toFun := by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (pZ.sup qZ hcZ).toFun
    exact ⟨g, hg⟩
  have hY_on_kerZ : ∀ w : W, w ∈ LinearMap.ker Z → Y' w = Y w := by
    intro w hw
    have hwS : w ∈ LinearMap.ker Z ⊔
        (LinearMap.ker Y ⊔ LinearMap.ker X) :=
      Submodule.mem_sup.mpr ⟨w, hw, 0, Submodule.zero_mem _, by simp⟩
    let zu : pY.domain := ⟨w, by simpa [pY] using hw⟩
    let zv : qY.domain := ⟨0, by simp [qY]⟩
    let zw : ↥(LinearMap.ker Z ⊔ (LinearMap.ker Y ⊔ LinearMap.ker X)) := ⟨w, hwS⟩
    have hs := LinearPMap.sup_apply hcY zu zv zw (by
      change (zu : W) + (zv : W) = (zw : W)
      dsimp [zu, zv, zw]
      simp)
    change (pY.sup qY hcY).toFun zw = (pY zu : V) + (qY zv : V) at hs
    have he := congrArg (fun f => f zw) hYext
    change Y' w = (pY.sup qY hcY).toFun zw at he
    rw [he, hs]
    simp [pY, qY, zu, zv]
  have hY_zero_kerY : ∀ w : W, w ∈ LinearMap.ker Y → Y' w = 0 := by
    intro w hw
    have hwS : w ∈ LinearMap.ker Z ⊔
        (LinearMap.ker Y ⊔ LinearMap.ker X) :=
      Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, w,
        Submodule.mem_sup_left hw, by simp⟩
    let zu : pY.domain := ⟨0, by simp [pY]⟩
    let zv : qY.domain := ⟨w, by simpa [qY] using Submodule.mem_sup_left hw⟩
    let zw : ↥(LinearMap.ker Z ⊔ (LinearMap.ker Y ⊔ LinearMap.ker X)) := ⟨w, hwS⟩
    have hs := LinearPMap.sup_apply hcY zu zv zw (by
      change (zu : W) + (zv : W) = (zw : W)
      dsimp [zu, zv, zw]
      simp)
    change (pY.sup qY hcY).toFun zw = (pY zu : V) + (qY zv : V) at hs
    have he := congrArg (fun f => f zw) hYext
    change Y' w = (pY.sup qY hcY).toFun zw at he
    rw [he, hs]
    simp [pY, qY, zu, zv]
  have hY_zero_kerX : ∀ w : W, w ∈ LinearMap.ker X → Y' w = 0 := by
    intro w hw
    have hwS : w ∈ LinearMap.ker Z ⊔
        (LinearMap.ker Y ⊔ LinearMap.ker X) :=
      Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, w,
        Submodule.mem_sup_right hw, by simp⟩
    let zu : pY.domain := ⟨0, by simp [pY]⟩
    let zv : qY.domain := ⟨w, by simpa [qY] using Submodule.mem_sup_right hw⟩
    let zw : ↥(LinearMap.ker Z ⊔ (LinearMap.ker Y ⊔ LinearMap.ker X)) := ⟨w, hwS⟩
    have hs := LinearPMap.sup_apply hcY zu zv zw (by
      change (zu : W) + (zv : W) = (zw : W)
      dsimp [zu, zv, zw]
      simp)
    change (pY.sup qY hcY).toFun zw = (pY zu : V) + (qY zv : V) at hs
    have he := congrArg (fun f => f zw) hYext
    change Y' w = (pY.sup qY hcY).toFun zw at he
    rw [he, hs]
    simp [pY, qY, zu, zv]
  have hZ_on_kerY : ∀ w : W, w ∈ LinearMap.ker Y → Z' w = Z w := by
    intro w hw
    have hwS : w ∈ LinearMap.ker Y ⊔
        (LinearMap.ker Z ⊔ LinearMap.ker X) :=
      Submodule.mem_sup.mpr ⟨w, hw, 0, Submodule.zero_mem _, by simp⟩
    let zu : pZ.domain := ⟨w, by simpa [pZ] using hw⟩
    let zv : qZ.domain := ⟨0, by simp [qZ]⟩
    let zw : ↥(LinearMap.ker Y ⊔ (LinearMap.ker Z ⊔ LinearMap.ker X)) := ⟨w, hwS⟩
    have hs := LinearPMap.sup_apply hcZ zu zv zw (by
      change (zu : W) + (zv : W) = (zw : W)
      dsimp [zu, zv, zw]
      simp)
    change (pZ.sup qZ hcZ).toFun zw = (pZ zu : V) + (qZ zv : V) at hs
    have he := congrArg (fun f => f zw) hZext
    change Z' w = (pZ.sup qZ hcZ).toFun zw at he
    rw [he, hs]
    simp [pZ, qZ, zu, zv]
  have hZ_zero_kerZ : ∀ w : W, w ∈ LinearMap.ker Z → Z' w = 0 := by
    intro w hw
    have hwS : w ∈ LinearMap.ker Y ⊔
        (LinearMap.ker Z ⊔ LinearMap.ker X) :=
      Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, w,
        Submodule.mem_sup_left hw, by simp⟩
    let zu : pZ.domain := ⟨0, by simp [pZ]⟩
    let zv : qZ.domain := ⟨w, by simpa [qZ] using Submodule.mem_sup_left hw⟩
    let zw : ↥(LinearMap.ker Y ⊔ (LinearMap.ker Z ⊔ LinearMap.ker X)) := ⟨w, hwS⟩
    have hs := LinearPMap.sup_apply hcZ zu zv zw (by
      change (zu : W) + (zv : W) = (zw : W)
      dsimp [zu, zv, zw]
      simp)
    change (pZ.sup qZ hcZ).toFun zw = (pZ zu : V) + (qZ zv : V) at hs
    have he := congrArg (fun f => f zw) hZext
    change Z' w = (pZ.sup qZ hcZ).toFun zw at he
    rw [he, hs]
    simp [pZ, qZ, zu, zv]
  have hZ_zero_kerX : ∀ w : W, w ∈ LinearMap.ker X → Z' w = 0 := by
    intro w hw
    have hwS : w ∈ LinearMap.ker Y ⊔
        (LinearMap.ker Z ⊔ LinearMap.ker X) :=
      Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, w,
        Submodule.mem_sup_right hw, by simp⟩
    let zu : pZ.domain := ⟨0, by simp [pZ]⟩
    let zv : qZ.domain := ⟨w, by simpa [qZ] using Submodule.mem_sup_right hw⟩
    let zw : ↥(LinearMap.ker Y ⊔ (LinearMap.ker Z ⊔ LinearMap.ker X)) := ⟨w, hwS⟩
    have hs := LinearPMap.sup_apply hcZ zu zv zw (by
      change (zu : W) + (zv : W) = (zw : W)
      dsimp [zu, zv, zw]
      simp)
    change (pZ.sup qZ hcZ).toFun zw = (pZ zu : V) + (qZ zv : V) at hs
    have he := congrArg (fun f => f zw) hZext
    change Z' w = (pZ.sup qZ hcZ).toFun zw at he
    rw [he, hs]
    simp [pZ, qZ, zu, zv]
  have hsum : Y' + Z' = X := by
    apply LinearMap.ext
    intro w
    have hw : w ∈ LinearMap.ker Y ⊔ LinearMap.ker Z ⊔ LinearMap.ker X := by
      rw [hK]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hw with ⟨ab, hab, d, hd, habd⟩
    rcases Submodule.mem_sup.mp hab with ⟨a, ha, c, hc, hac⟩
    have hYa := hY_zero_kerY a ha
    have hZa := hZ_on_kerY a ha
    have hYc := hY_on_kerZ c hc
    have hZc := hZ_zero_kerZ c hc
    have hYd := hY_zero_kerX d hd
    have hZd := hZ_zero_kerX d hd
    have hYa0 : Y a = 0 := LinearMap.mem_ker.mp ha
    have hZc0 : Z c = 0 := LinearMap.mem_ker.mp hc
    have hXd0 : X d = 0 := LinearMap.mem_ker.mp hd
    have hYdZd : Y d + Z d = 0 := by
      rw [← hXZ] at hXd0
      exact hXd0
    rw [← habd, map_add, ← hac, map_add, map_add]
    simp only [LinearMap.add_apply]
    rw [hYa, hZa, hYc, hZc, hYd, hZd]
    rw [← hXZ]
    simp only [LinearMap.add_apply]
    simp [hYa0, hZc0, hYdZd]
    ac_rfl
  have hYdecomp : ∀ w : W, ∃ u : pY.domain, ∃ v : qY.domain,
      (u : W) + (v : W) = w ∧ Y' w = Y (u : W) := by
    intro w
    have hwS : w ∈ LinearMap.ker Z ⊔
        (LinearMap.ker Y ⊔ LinearMap.ker X) := by
      rw [hspanY]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hwS with ⟨u, hu, v, hv, huv⟩
    let zu : pY.domain := ⟨u, by simpa [pY] using hu⟩
    let zv : qY.domain := ⟨v, by simpa [qY] using hv⟩
    let zw : ↥(LinearMap.ker Z ⊔
        (LinearMap.ker Y ⊔ LinearMap.ker X)) := ⟨w, hwS⟩
    have hs := LinearPMap.sup_apply hcY zu zv zw (by
      change (zu : W) + (zv : W) = (zw : W)
      dsimp [zu, zv, zw]
      exact huv)
    change (pY.sup qY hcY).toFun zw = (pY zu : V) + (qY zv : V) at hs
    have he := congrArg (fun f => f zw) hYext
    change Y' w = (pY.sup qY hcY).toFun zw at he
    refine ⟨zu, zv, huv, ?_⟩
    rw [he, hs]
    simp [pY, qY, zu, zv]
  have hZdecomp : ∀ w : W, ∃ u : pZ.domain, ∃ v : qZ.domain,
      (u : W) + (v : W) = w ∧ Z' w = Z (u : W) := by
    intro w
    have hwS : w ∈ LinearMap.ker Y ⊔
        (LinearMap.ker Z ⊔ LinearMap.ker X) := by
      rw [hspanZ]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hwS with ⟨u, hu, v, hv, huv⟩
    let zu : pZ.domain := ⟨u, by simpa [pZ] using hu⟩
    let zv : qZ.domain := ⟨v, by simpa [qZ] using hv⟩
    let zw : ↥(LinearMap.ker Y ⊔
        (LinearMap.ker Z ⊔ LinearMap.ker X)) := ⟨w, hwS⟩
    have hs := LinearPMap.sup_apply hcZ zu zv zw (by
      change (zu : W) + (zv : W) = (zw : W)
      dsimp [zu, zv, zw]
      exact huv)
    change (pZ.sup qZ hcZ).toFun zw = (pZ zu : V) + (qZ zv : V) at hs
    have he := congrArg (fun f => f zw) hZext
    change Z' w = (pZ.sup qZ hcZ).toFun zw at he
    refine ⟨zu, zv, huv, ?_⟩
    rw [he, hs]
    simp [pZ, qZ, zu, zv]
  have hYdecomp' : ∀ w, ∃ u : LinearMap.ker Z,
      ∃ v : ↥(LinearMap.ker Y ⊔ LinearMap.ker X),
        (u : W) + (v : W) = w ∧ Y' w = Y (u : W) := by
    intro w
    obtain ⟨u, v, huv, he⟩ := hYdecomp w
    exact ⟨⟨u, by simpa [pY] using u.property⟩,
      ⟨v, by simpa [qY] using v.property⟩, huv, he⟩
  have hZdecomp' : ∀ w, ∃ u : LinearMap.ker Y,
      ∃ v : ↥(LinearMap.ker Z ⊔ LinearMap.ker X),
        (u : W) + (v : W) = w ∧ Z' w = Z (u : W) := by
    intro w
    obtain ⟨u, v, huv, he⟩ := hZdecomp w
    exact ⟨⟨u, by simpa [pZ] using u.property⟩,
      ⟨v, by simpa [qZ] using v.property⟩, huv, he⟩
  exact ⟨Y', Z', hsum, hY_on_kerZ, hY_zero_kerY, hY_zero_kerX,
    hZ_on_kerY, hZ_zero_kerZ, hZ_zero_kerX, hYdecomp', hZdecomp'⟩

/-- **EKL Lemma F1.**  If `Y + Z = X`, `im Y ⊓ im Z ⊓ im X = ⊥` and
`ker Y ⊔ ker Z ⊔ ker X = ⊤`, then there are `Y' ≤ Y` and `Z' ≤ Z` (in the order `MapLE`) with
`Y' + Z' = X` and `rank X = rank Y' + rank Z'`. -/
theorem degreeReduction_F1
    (X Y Z : W →ₗ[K] V) (hXZ : Y + Z = X)
    (hI : LinearMap.range Y ⊓ LinearMap.range Z ⊓ LinearMap.range X = ⊥)
    (hK : LinearMap.ker Y ⊔ LinearMap.ker Z ⊔ LinearMap.ker X = ⊤) :
    ∃ Y' Z', MapLE Y' Y ∧ MapLE Z' Z ∧ Y' + Z' = X ∧
      Module.finrank K (LinearMap.range X) =
        Module.finrank K (LinearMap.range Y') +
          Module.finrank K (LinearMap.range Z') := by
  obtain ⟨Y', Z', hsum, hY_on_kerZ, hY_zero_kerY, hY_zero_kerX,
      hZ_on_kerY, hZ_zero_kerZ, hZ_zero_kerX, hYdecomp, hZdecomp⟩ :=
    degreeReduction_F1_construct X Y Z hXZ hI hK
  have hzero : ∀ v : V, v ∈ LinearMap.range Y →
      v ∈ LinearMap.range Z → v ∈ LinearMap.range X → v = 0 := by
    intro v hvY hvZ hvX
    have hv : v ∈ (⊥ : Submodule K V) := by
      rw [← hI]
      exact ⟨⟨hvY, hvZ⟩, hvX⟩
    simpa using hv
  have hrangeY : LinearMap.range Y' ≤ LinearMap.range Y := by
    rintro v ⟨w, rfl⟩
    obtain ⟨u, v', huv, he⟩ := hYdecomp w
    exact ⟨(u : W), he.symm⟩
  have hrangeZ : LinearMap.range Z' ≤ LinearMap.range Z := by
    rintro v ⟨w, rfl⟩
    obtain ⟨u, v', huv, he⟩ := hZdecomp w
    exact ⟨(u : W), he.symm⟩
  have hmapY : MapLE Y' Y := by
    refine ⟨hrangeY, ?_⟩
    intro w hw
    rcases hw with ⟨a, ha⟩
    obtain ⟨u, v, huv, he⟩ := hYdecomp a
    have hwu : Y w = Y (u : W) := ha.symm.trans he
    have hker : w - (u : W) ∈ LinearMap.ker Y := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, hwu, sub_self]
    have hde : w = (u : W) + (w - (u : W)) := by abel
    have hYu : Y' (u : W) = Y (u : W) := hY_on_kerZ _ u.property
    calc
      Y' w = Y' ((u : W) + (w - (u : W))) := congrArg Y' hde
      _ = Y' (u : W) + Y' (w - (u : W)) := by rw [map_add]
      _ = Y (u : W) := by rw [hYu, hY_zero_kerY _ hker, add_zero]
      _ = Y w := hwu.symm
  have hmapZ : MapLE Z' Z := by
    refine ⟨hrangeZ, ?_⟩
    intro w hw
    rcases hw with ⟨a, ha⟩
    obtain ⟨u, v, huv, he⟩ := hZdecomp a
    have hwu : Z w = Z (u : W) := ha.symm.trans he
    have hker : w - (u : W) ∈ LinearMap.ker Z := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, hwu, sub_self]
    have hde : w = (u : W) + (w - (u : W)) := by abel
    have hZu : Z' (u : W) = Z (u : W) := hZ_on_kerY _ u.property
    calc
      Z' w = Z' ((u : W) + (w - (u : W))) := congrArg Z' hde
      _ = Z' (u : W) + Z' (w - (u : W)) := by rw [map_add]
      _ = Z (u : W) := by rw [hZu, hZ_zero_kerZ _ hker, add_zero]
      _ = Z w := hwu.symm
  have hrangeYX : LinearMap.range Y' ≤ LinearMap.range X := by
    rintro v ⟨w, rfl⟩
    obtain ⟨u, v', huv, he⟩ := hYdecomp w
    refine ⟨(u : W), ?_⟩
    have huZ : Z (u : W) = 0 := LinearMap.mem_ker.mp u.property
    have hXu : X (u : W) = Y (u : W) := by
      rw [← hXZ]
      simp [LinearMap.add_apply, huZ]
    exact hXu.trans he.symm
  have hrangeZX : LinearMap.range Z' ≤ LinearMap.range X := by
    rintro v ⟨w, rfl⟩
    obtain ⟨u, v', huv, he⟩ := hZdecomp w
    refine ⟨(u : W), ?_⟩
    have huY : Y (u : W) = 0 := LinearMap.mem_ker.mp u.property
    have hXu : X (u : W) = Z (u : W) := by
      rw [← hXZ]
      simp [LinearMap.add_apply, huY]
    exact hXu.trans he.symm
  have hmapYX : MapLE Y' X := by
    refine ⟨hrangeYX, ?_⟩
    intro w hw
    rcases hw with ⟨a, ha⟩
    have hres : Z' w = X w - Y' w := by
      rw [← hsum]
      simp only [LinearMap.add_apply]
      abel
    have hXmem : X w ∈ LinearMap.range Y' := ⟨a, ha⟩
    have hYmem : Y' w ∈ LinearMap.range Y' := ⟨w, rfl⟩
    have hzmemY : Z' w ∈ LinearMap.range Y' := by
      rw [hres]
      exact (LinearMap.range Y').sub_mem hXmem hYmem
    have hz0 : Z' w = 0 := hzero _ (hrangeY hzmemY)
      (hrangeZ ⟨w, rfl⟩) (hrangeYX hzmemY)
    have heq := congrArg (fun f => f w) hsum
    rw [LinearMap.add_apply, hz0, add_zero] at heq
    exact heq
  have hdiff : X - Y' = Z' := by
    rw [← hsum]
    ext w
    simp only [LinearMap.sub_apply, LinearMap.add_apply]
    abel
  have hrank := (mapLE_iff_rank_add Y' X).mp hmapYX
  rw [hdiff] at hrank
  exact ⟨Y', Z', hmapY, hmapZ, hsum, hrank⟩

end Grassmann.EKL
