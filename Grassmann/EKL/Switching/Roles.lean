import Grassmann.EKL.Laplacian.Restriction

/-!
# Switching the roles: the linear-algebra part

The linear-algebra lemma of the appendix of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma
for functions on spaces of linear maps* (EKL) behind the proposition on switching the roles between
the derivatives. Let `X : W →ₗ[K] V` have image `V₁` and kernel `W₁`, with `V₁ ≤ V₂` and `W₂ ≤ W₁`,
and let `X ≤ Y` (`MapLE`). If `Y` restricted to `W₁ → V/V₁` covers `V₂/V₁` and pulls `V₂/V₁` back
into `W₂`, then `V₃ = range (Y - X) ⊓ V₂` and `W₃ = W₂ ⊔ ker (Y - X)` satisfy `V₃ ⊕ V₁ = V₂`,
`W₃ ⊔ W₁ = ⊤`, `W₃ ⊓ W₁ = W₂`, and `X(W₃, V/V₃) ≤ Y(W₃, V/V₃)` (`switching_canonical_restriction`).
Conversely, any such pair `(V₃, W₃)` equals this one (`switching_unique_submodules`).
-/

noncomputable section

namespace Grassmann.EKL

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- If `X ≤ Y`, the images of `X` and `Y - X` meet trivially. -/
lemma mapLE_range_sub_inf_eq_bot
    (X Y : W →ₗ[K] V) (hXY : MapLE X Y) :
    LinearMap.range X ⊓ LinearMap.range (Y - X) = ⊥ := by
  apply bot_unique
  intro v hv
  rcases hv.1 with ⟨u, rfl⟩
  rcases hv.2 with ⟨w, hw⟩
  have hYw : Y w ∈ LinearMap.range X := by
    rw [show Y w = X w + (Y - X) w by
      simp [sub_eq_add_neg, add_comm], hw]
    exact (LinearMap.range X).add_mem ⟨w, rfl⟩ ⟨u, rfl⟩
  have he : X w = Y w := hXY.2 w hYw
  have hzero : X u = 0 := by
    rw [← hw, show (Y - X) w = Y w - X w by rfl, he]
    simp
  exact hzero

/-- If `X ≤ Y`, the kernels of `X` and `Y - X` span `W`. -/
lemma mapLE_kernel_sub_sup_eq_top
    (X Y : W →ₗ[K] V) (hXY : MapLE X Y) :
    LinearMap.ker X ⊔ LinearMap.ker (Y - X) = ⊤ := by
  apply top_unique
  intro w _
  have hneg : -X w ∈ LinearMap.range Y := by
    apply hXY.1
    exact (LinearMap.range X).neg_mem ⟨w, rfl⟩
  rcases hneg with ⟨k, hk⟩
  have hXk : X k = Y k := hXY.2 k (by
    rw [hk]
    exact (LinearMap.range X).neg_mem ⟨w, rfl⟩)
  have hkD : k ∈ LinearMap.ker (Y - X) := by
    change (Y - X) k = 0
    rw [show (Y - X) k = Y k - X k by rfl, hXk]
    simp
  have hwX : w + k ∈ LinearMap.ker X := by
    change X (w + k) = 0
    rw [map_add, hXk, hk]
    simp
  apply Submodule.mem_sup.mpr
  refine ⟨w + k, hwX, -k, ?_, ?_⟩
  · exact LinearMap.ker (Y - X) |>.neg_mem hkD
  · abel

lemma switching_canonical_range
    (X Y : W →ₗ[K] V) (V₂ : Submodule K V) (hXY : MapLE X Y) :
    LinearMap.range (Y - X) ⊓ V₂ ≤ LinearMap.range Y := by
  intro v hv
  rcases hv.1 with ⟨w, rfl⟩
  exact (LinearMap.range Y).sub_mem ⟨w, rfl⟩ (hXY.1 ⟨w, rfl⟩)

lemma switching_canonical_preimage
    (X Y : W →ₗ[K] V) (V₁ V₂ : Submodule K V)
    (W₁ W₂ : Submodule K W)
    (hV₁ : LinearMap.range X = V₁)
    (hV : V₁ ≤ V₂)
    (hXY : MapLE X Y)
    (hcover : V₂ ≤ Submodule.map Y W₁ ⊔ V₁)
    (hpre : W₁ ⊓ Submodule.comap Y V₂ ≤ W₂) :
    Submodule.comap Y V₂ ≤
      W₂ ⊔ LinearMap.ker (Y - X) := by
  intro w hw
  rcases Submodule.mem_sup.mp (hcover hw) with ⟨y, hy, v₁, hv₁, hsum⟩
  rcases Submodule.mem_map.mp hy with ⟨a, ha, hYa⟩
  have hyV₂ : y ∈ V₂ := by
    have hv₁V₂ : v₁ ∈ V₂ := hV hv₁
    have hyEq : y = Y w - v₁ := (eq_sub_iff_add_eq).2 hsum
    rw [hyEq]
    exact V₂.sub_mem hw hv₁V₂
  have ha₂ : a ∈ W₂ := hpre ⟨ha, by
    change Y a ∈ V₂
    rw [hYa]
    exact hyV₂⟩
  have hv₁X : v₁ ∈ LinearMap.range X := by
    rw [hV₁]
    exact hv₁
  have he : X (w - a) = Y (w - a) := hXY.2 (w - a) (by
    have hYdiff : Y (w - a) = v₁ := by
      rw [map_sub]
      calc
        Y w - Y a = (y + v₁) - y := by rw [hsum, hYa]
        _ = v₁ := by abel
    rw [hYdiff]
    exact hv₁X)
  refine Submodule.mem_sup.mpr ⟨a, ha₂, w - a, ?_, ?_⟩
  · change (Y - X) (w - a) = 0
    rw [show (Y - X) (w - a) = Y (w - a) - X (w - a) by rfl, he]
    simp
  · abel

lemma switching_restricted_mapLE
    (X Y : W →ₗ[K] V) (V₃ : Submodule K V)
    (W₃ : Submodule K W)
    (hXY : MapLE X Y)
    (hV₃range : V₃ ≤ LinearMap.range (Y - X))
    (hkerD : LinearMap.ker (Y - X) ≤ W₃) :
    MapLE (K := K) (V := V ⧸ V₃) (W := W₃)
      (restrictionFrequency X V₃ W₃)
      (restrictionFrequency Y V₃ W₃) := by
  constructor
  · intro q hq
    rcases hq with ⟨w, rfl⟩
    rcases hXY.1 ⟨w, rfl⟩ with ⟨u, hu⟩
    have huD : u ∈ LinearMap.ker (Y - X) := by
      have hYu : Y u ∈ LinearMap.range X := by
        rw [hu]
        exact ⟨w, rfl⟩
      have hXu : X u = Y u := hXY.2 u hYu
      change (Y - X) u = 0
      rw [show (Y - X) u = Y u - X u by rfl, hXu]
      simp
    refine ⟨⟨u, hkerD huD⟩, ?_⟩
    change V₃.mkQ (Y u) = V₃.mkQ (X w)
    rw [hu]
  · intro w hw
    rcases hw with ⟨a, ha⟩
    have hquot : V₃.mkQ (Y w) = V₃.mkQ (X a) := by
      change V₃.mkQ (Y w) = V₃.mkQ (X a)
      exact ha.symm
    have hdiff : Y w - X a ∈ V₃ := by
      apply (Submodule.Quotient.mk_eq_zero V₃).1
      change V₃.mkQ (Y w - X a) = 0
      rw [map_sub, hquot]
      simp
    have hXdiff : X (w - a) ∈ LinearMap.range (Y - X) := by
      have heq : X (w - a) = (Y w - X a) - (Y - X) w := by
        simp [show (Y - X) w = Y w - X w by rfl,
          sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      rw [heq]
      exact (LinearMap.range (Y - X)).sub_mem
        (hV₃range hdiff) ⟨w, rfl⟩
    have hXdiff' : X (w - a) ∈ LinearMap.range X := ⟨w - a, rfl⟩
    have hdis : LinearMap.range (Y - X) ⊓ LinearMap.range X = ⊥ := by
      rw [inf_comm]
      exact mapLE_range_sub_inf_eq_bot X Y hXY
    have hzero : X (w - a) = 0 := by
      have hm : X (w - a) ∈
          LinearMap.range (Y - X) ⊓ LinearMap.range X :=
        ⟨hXdiff, hXdiff'⟩
      rw [hdis] at hm
      exact hm
    change V₃.mkQ (X w) = V₃.mkQ (Y w)
    have hXa : X w = X a := by
      rw [map_sub] at hzero
      exact sub_eq_zero.mp hzero
    rw [hXa, ← hquot]

theorem switching_canonical_submodules
    (X Y : W →ₗ[K] V) (V₁ V₂ : Submodule K V)
    (W₁ W₂ : Submodule K W)
    (hV₁ : LinearMap.range X = V₁)
    (hK₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (hXY : MapLE X Y)
    (hcover : V₂ ≤ Submodule.map Y W₁ ⊔ V₁)
    (hpre : W₁ ⊓ Submodule.comap Y V₂ ≤ W₂) :
    let V₃ := LinearMap.range (Y - X) ⊓ V₂
    let W₃ := W₂ ⊔ LinearMap.ker (Y - X)
    V₃ ⊔ V₁ = V₂ ∧ V₃ ⊓ V₁ = ⊥ ∧
      W₃ ⊔ W₁ = ⊤ ∧ W₃ ⊓ W₁ = W₂ := by
  let V₃ := LinearMap.range (Y - X) ⊓ V₂
  let W₃ := W₂ ⊔ LinearMap.ker (Y - X)
  have hVdis : LinearMap.range (Y - X) ⊓ V₁ = ⊥ := by
    simpa [hV₁, inf_comm] using mapLE_range_sub_inf_eq_bot X Y hXY
  have hVsum : V₃ ⊔ V₁ = V₂ := by
    apply le_antisymm
    · exact sup_le inf_le_right hV
    · intro v hv
      rcases Submodule.mem_sup.mp (hcover hv) with ⟨y, hy, v₁, hv₁, hsum⟩
      rcases Submodule.mem_map.mp hy with ⟨w, hw, hYw⟩
      have hXw : X w = 0 := by
        rw [← LinearMap.mem_ker, hK₁]
        exact hw
      have hDw : (Y - X) w = y := by
        rw [show (Y - X) w = Y w - X w by rfl, hYw, hXw]
        simp
      have hy₃ : y ∈ V₃ := by
        have hyV₂ : y ∈ V₂ := by
          have hyEq : y = v - v₁ := (eq_sub_iff_add_eq).2 hsum
          rw [hyEq]
          exact V₂.sub_mem hv (hV hv₁)
        exact ⟨⟨w, hDw⟩, hyV₂⟩
      exact Submodule.mem_sup.mpr ⟨y, hy₃, v₁, hv₁, hsum⟩
  have hWsum : W₃ ⊔ W₁ = ⊤ := by
    rw [show W₃ = W₂ ⊔ LinearMap.ker (Y - X) by rfl, sup_assoc,
      sup_comm (LinearMap.ker (Y - X)) W₁, ← sup_assoc,
      sup_eq_right.mpr hW, ← hK₁]
    exact mapLE_kernel_sub_sup_eq_top X Y hXY
  have hWinter : W₃ ⊓ W₁ = W₂ := by
    apply le_antisymm
    · intro w hw
      rcases Submodule.mem_sup.mp hw.1 with ⟨w₂, hw₂, k, hk, hsum⟩
      have hkW₁ : k ∈ W₁ := by
        rw [show k = w - w₂ by rw [← hsum]; abel]
        exact W₁.sub_mem hw.2 (hW hw₂)
      have hXk : X k = 0 := by
        rw [← LinearMap.mem_ker, hK₁]
        exact hkW₁
      have hDk : (Y - X) k = 0 := hk
      have hYk : Y k = 0 := by
        rw [show Y k = X k + (Y - X) k by
          simp [sub_eq_add_neg, add_comm], hXk, hDk]
        simp
      have hk₂ : k ∈ W₂ := hpre ⟨hkW₁, by
        change Y k ∈ V₂
        rw [hYk]
        exact V₂.zero_mem⟩
      rw [← hsum]
      exact W₂.add_mem hw₂ hk₂
    · intro w hw
      exact ⟨(show W₂ ≤ W₃ from le_sup_left) hw, hW hw⟩
  exact ⟨hVsum, by
    simpa [V₃, inf_assoc, inf_eq_right.mpr hV] using hVdis, hWsum, hWinter⟩

/-- Uniqueness in the appendix lemma: if `(V₃, W₃)` are complements as in the switching
proposition, `V₃ ≤ range Y`, `Y⁻¹(V₃) ≤ W₃` and `X(W₃, V/V₃) ≤ Y(W₃, V/V₃)`, then
`V₃ = range (Y - X) ⊓ V₂`, `W₃ = W₂ ⊔ ker (Y - X)`, `X ≤ Y`, and `Y` satisfies the two incidence
conditions relative to `(V₁, W₁)` and `(V₂, W₂)`. -/
theorem switching_unique_submodules
    (X Y : W →ₗ[K] V) (V₁ V₂ V₃ : Submodule K V)
    (W₁ W₂ W₃ : Submodule K W)
    (hV₁ : LinearMap.range X = V₁)
    (hK₁ : LinearMap.ker X = W₁)
    (hVsum : V₃ ⊔ V₁ = V₂) (hVdis : V₃ ⊓ V₁ = ⊥)
    (hWsum : W₃ ⊔ W₁ = ⊤) (hWinter : W₃ ⊓ W₁ = W₂)
    (hV₃Y : V₃ ≤ LinearMap.range Y)
    (hYpre : Submodule.comap Y V₃ ≤ W₃)
    (hR : MapLE (K := K) (V := V ⧸ V₃) (W := W₃)
      (restrictionFrequency X V₃ W₃)
      (restrictionFrequency Y V₃ W₃)) :
    V₃ = LinearMap.range (Y - X) ⊓ V₂ ∧
      W₃ = W₂ ⊔ LinearMap.ker (Y - X) ∧
      MapLE X Y ∧
      V₂ ≤ Submodule.map Y W₁ ⊔ V₁ ∧
      W₁ ⊓ Submodule.comap Y V₂ ≤ W₂ := by
  have hV₃V₂ : V₃ ≤ V₂ := by
    rw [← hVsum]
    exact le_sup_left
  have hV₃mapY : V₃ ≤ Submodule.map Y W₃ := by
    intro v hv
    rcases hV₃Y hv with ⟨w, hw⟩
    have hw₃ : w ∈ W₃ := hYpre (show w ∈ Submodule.comap Y V₃ by
      change Y w ∈ V₃
      rw [hw]
      exact hv)
    exact Submodule.mem_map.mpr ⟨w, hw₃, hw⟩
  have hmapX : Submodule.map X W₃ ≤ Submodule.map Y W₃ := by
    intro v hv
    rcases Submodule.mem_map.mp hv with ⟨w, hw, hXw⟩
    let qX := restrictionFrequency X V₃ W₃ ⟨w, hw⟩
    have hqX : qX ∈ LinearMap.range (restrictionFrequency X V₃ W₃) :=
      ⟨⟨w, hw⟩, rfl⟩
    let hYrange := hR.1 hqX
    let u : W₃ := Classical.choose hYrange
    have hq : restrictionFrequency Y V₃ W₃ u = qX :=
      Classical.choose_spec hYrange
    change V₃.mkQ (Y (u : W)) = V₃.mkQ (X (w : W)) at hq
    have hdiff : Y (u : W) - X (w : W) ∈ V₃ := by
      apply (Submodule.Quotient.mk_eq_zero V₃).1
      change V₃.mkQ (Y (u : W) - X (w : W)) = 0
      change V₃.mkQ (Y (u : W)) - V₃.mkQ (X (w : W)) = 0
      rw [hq]
      simp
    have hYu : Y (u : W) ∈ Submodule.map Y W₃ :=
      Submodule.mem_map.mpr ⟨u, u.property, rfl⟩
    have hdiff' : Y (u : W) - X (w : W) ∈ Submodule.map Y W₃ :=
      hV₃mapY hdiff
    have heq : X (w : W) = Y (u : W) -
        (Y (u : W) - X (w : W)) := by abel
    rw [← hXw, heq]
    exact (Submodule.map Y W₃).sub_mem hYu hdiff'
  have hrangeXmap : LinearMap.range X ≤ Submodule.map Y W₃ := by
    intro v hv
    rcases hv with ⟨w, rfl⟩
    have hwtop : w ∈ W₃ ⊔ LinearMap.ker X := by
      rw [hK₁, hWsum]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hwtop with ⟨w₃, hw₃, k, hk, hsum⟩
    rw [← hsum, map_add, LinearMap.mem_ker.mp hk, add_zero]
    exact hmapX ⟨w₃, hw₃, rfl⟩
  have hV₂mapY : V₂ ≤ Submodule.map Y W₃ := by
    rw [← hVsum]
    apply sup_le
    · exact hV₃mapY
    · rw [← hV₁]
      exact hrangeXmap
  have hV₃D : V₃ ≤ LinearMap.range (Y - X) := by
    intro v hv
    rcases Submodule.mem_map.mp (hV₃mapY hv) with ⟨w, hw, hYw⟩
    have hyzero : restrictionFrequency Y V₃ W₃ ⟨w, hw⟩ = 0 := by
      simp [restrictionFrequency, hYw, hv]
    have hag := hR.2 ⟨w, hw⟩ ⟨0, by rw [hyzero]; simp⟩
    have hxzero : restrictionFrequency X V₃ W₃ ⟨w, hw⟩ = 0 := by
      rw [hyzero] at hag
      exact hag
    have hxV₃ : X w ∈ V₃ := by
      apply (Submodule.Quotient.mk_eq_zero V₃).mp
      simpa [restrictionFrequency] using hxzero
    have hxV₁ : X w ∈ V₁ := by
      rw [← hV₁]
      exact ⟨w, rfl⟩
    have hxzero' : X w = 0 := by
      have hx : X w ∈ V₃ ⊓ V₁ := ⟨hxV₃, hxV₁⟩
      rw [hVdis] at hx
      exact hx
    refine ⟨w, ?_⟩
    rw [show (Y - X) w = Y w - X w by rfl, hYw, hxzero', sub_zero]
  have hkerY : LinearMap.ker Y ≤ W₃ := by
    intro w hw
    apply hYpre
    change Y w ∈ V₃
    rw [LinearMap.mem_ker.mp hw]
    exact V₃.zero_mem
  have hXY' : MapLE X Y := by
    constructor
    · intro v hv
      rcases hv with ⟨w, rfl⟩
      have hmap : X w ∈ Submodule.map Y W₃ := hrangeXmap ⟨w, rfl⟩
      rcases Submodule.mem_map.mp hmap with ⟨u, hu, hYu⟩
      exact ⟨u, hYu⟩
    · intro w hy
      rcases hy with ⟨a, ha⟩
      have hmap : X a ∈ Submodule.map Y W₃ := hrangeXmap ⟨a, rfl⟩
      rcases Submodule.mem_map.mp hmap with ⟨u, hu, hYu⟩
      have hwu : w - (u : W) ∈ LinearMap.ker Y := by
        change Y (w - (u : W)) = 0
        rw [map_sub, hYu, ha]
        simp
      have hw₃ : w ∈ W₃ := by
        rw [show w = (u : W) + (w - (u : W)) by abel]
        exact W₃.add_mem hu (hkerY hwu)
      have haTop : a ∈ W₃ ⊔ W₁ := by
        rw [hWsum]
        exact Submodule.mem_top
      rcases Submodule.mem_sup.mp haTop with ⟨b, hb, k, hk, hsum⟩
      have hXk : X k = 0 := by
        apply LinearMap.mem_ker.mp
        rw [hK₁]
        exact hk
      have hXb : X b = Y w := by
        rw [← hsum, map_add, hXk, add_zero] at ha
        exact ha
      have hcond : restrictionFrequency Y V₃ W₃ ⟨w, hw₃⟩ ∈
          LinearMap.range (restrictionFrequency X V₃ W₃) := by
        refine ⟨⟨b, hb⟩, ?_⟩
        change V₃.mkQ (X b) = V₃.mkQ (Y w)
        rw [hXb]
      have hagr := hR.2 ⟨w, hw₃⟩ hcond
      change V₃.mkQ (X w) = V₃.mkQ (Y w) at hagr
      have hdiff : Y w - X w ∈ V₃ := by
        apply (Submodule.Quotient.mk_eq_zero V₃).1
        change V₃.mkQ (Y w - X w) = 0
        change V₃.mkQ (Y w) - V₃.mkQ (X w) = 0
        rw [← hagr]
        simp
      have hdiffV₁ : Y w - X w ∈ V₁ := by
        exact V₁.sub_mem (by
          rw [← hV₁]
          exact ⟨a, ha⟩) (by
          rw [← hV₁]
          exact ⟨w, rfl⟩)
      have hzero : Y w - X w = 0 := by
        have hi : Y w - X w ∈ V₃ ⊓ V₁ := ⟨hdiff, hdiffV₁⟩
        rw [hVdis] at hi
        exact hi
      exact (sub_eq_zero.mp hzero).symm
  have hkerD : LinearMap.ker (Y - X) ≤ W₃ := by
    intro w hw
    have hYwX : Y w = X w := by
      apply sub_eq_zero.mp
      exact hw
    have hxmap : X w ∈ Submodule.map Y W₃ := hrangeXmap ⟨w, rfl⟩
    rcases Submodule.mem_map.mp hxmap with ⟨u, hu, hYu⟩
    have hwu : w - (u : W) ∈ LinearMap.ker Y := by
      change Y (w - (u : W)) = 0
      rw [map_sub, hYu, hYwX]
      simp
    rw [show w = (u : W) + (w - (u : W)) by abel]
    exact W₃.add_mem hu (hkerY hwu)
  have hVeq : V₃ = LinearMap.range (Y - X) ⊓ V₂ := by
    apply le_antisymm
    · intro v hv
      exact ⟨hV₃D hv, hV₃V₂ hv⟩
    · intro v hv
      rcases Submodule.mem_sup.mp (hVsum ▸ hv.2) with
        ⟨v₃, hv₃, v₁, hv₁, hsum⟩
      have hv₁D : v₁ ∈ LinearMap.range (Y - X) := by
        rw [show v₁ = v - v₃ by rw [← hsum]; abel]
        exact (LinearMap.range (Y - X)).sub_mem hv.1 (hV₃D hv₃)
      have hv₁zero : v₁ = 0 := by
        have hv₁inf : v₁ ∈ LinearMap.range (Y - X) ⊓ V₁ :=
          ⟨hv₁D, hv₁⟩
        have hinf : LinearMap.range (Y - X) ⊓ V₁ = ⊥ := by
          simpa [hV₁, inf_comm] using mapLE_range_sub_inf_eq_bot X Y hXY'
        rw [hinf] at hv₁inf
        exact hv₁inf
      rw [hv₁zero, add_zero] at hsum
      exact hsum ▸ hv₃
  have hWeq : W₃ = W₂ ⊔ LinearMap.ker (Y - X) := by
    apply le_antisymm
    · intro w hw
      have hwtop : w ∈ W₁ ⊔ LinearMap.ker (Y - X) := by
        rw [← hK₁, mapLE_kernel_sub_sup_eq_top X Y hXY']
        exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hwtop with ⟨a, ha, k, hk, hsum⟩
      have haW₃ : a ∈ W₃ := by
        rw [show a = w - k by rw [← hsum]; abel]
        exact W₃.sub_mem hw (hkerD hk)
      have haW₂ : a ∈ W₂ := by
        have hai : a ∈ W₃ ⊓ W₁ :=
          ⟨haW₃, ha⟩
        rw [hWinter] at hai
        exact hai
      exact Submodule.mem_sup.mpr ⟨a, haW₂, k, hk, hsum⟩
    · apply sup_le
      · rw [← hWinter]
        exact inf_le_left
      · exact hkerD
  have hcover' : V₂ ≤ Submodule.map Y W₁ ⊔ V₁ := by
    intro v hv
    rcases Submodule.mem_sup.mp (hVsum ▸ hv) with
      ⟨v₃, hv₃, v₁, hv₁, hsum⟩
    rcases hV₃Y hv₃ with ⟨a, ha⟩
    have haTop : a ∈ W₁ ⊔ LinearMap.ker (Y - X) := by
      rw [← hK₁, mapLE_kernel_sub_sup_eq_top X Y hXY']
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp haTop with ⟨a₁, ha₁, k, hk, hasum⟩
    have hXk : X k ∈ V₁ := by
      rw [← hV₁]
      exact ⟨k, rfl⟩
    have hYk : Y k ∈ V₁ := by
      have hDk : (Y - X) k = 0 := LinearMap.mem_ker.mp hk
      have hEq : Y k = X k := sub_eq_zero.mp hDk
      rw [hEq, ← hV₁]
      exact ⟨k, rfl⟩
    refine Submodule.mem_sup.mpr ⟨Y a₁,
      Submodule.mem_map.mpr ⟨a₁, ha₁, rfl⟩,
      Y k + v₁, V₁.add_mem hYk hv₁, ?_⟩
    have ha' := ha
    rw [← hasum, map_add] at ha'
    calc
      Y a₁ + (Y k + v₁) = (Y a₁ + Y k) + v₁ := by abel
      _ = v₃ + v₁ := by rw [ha']
      _ = v := hsum
  have hpre' : W₁ ⊓ Submodule.comap Y V₂ ≤ W₂ := by
    intro w hw
    rcases Submodule.mem_sup.mp (hVsum ▸ hw.2) with
      ⟨v₃, hv₃, v₁, hv₁, hsum⟩
    rcases hV₃Y hv₃ with ⟨a, ha⟩
    have ha₃ : a ∈ W₃ := hYpre (by
      change Y a ∈ V₃
      rw [ha]
      exact hv₃)
    have hYdiff : Y (w - a) = v₁ := by
      rw [map_sub]
      rw [← hsum, ha]
      abel
    have hXeq : X (w - a) = Y (w - a) :=
      hXY'.2 (w - a) (by
        rw [hYdiff]
        have hv₁' := hv₁
        rw [← hV₁] at hv₁'
        exact hv₁')
    have hDzero : (Y - X) (w - a) = 0 := by
      rw [show (Y - X) (w - a) = Y (w - a) - X (w - a) by rfl, hXeq]
      simp
    have hwa₃ : w - a ∈ W₃ := hkerD (LinearMap.mem_ker.mp hDzero)
    have hw₃ : w ∈ W₃ := by
      rw [show w = a + (w - a) by abel]
      exact W₃.add_mem ha₃ hwa₃
    have hw₂ : w ∈ W₂ := by
      have hi : w ∈ W₃ ⊓ W₁ := ⟨hw₃, hw.1⟩
      rw [hWinter] at hi
      exact hi
    exact hw₂
  exact ⟨hVeq, hWeq, hXY', hcover', hpre'⟩

/-- Existence in the appendix lemma: under the hypotheses `X ≤ Y`, `V₂ ≤ Y(W₁) ⊔ V₁` and
`W₁ ⊓ Y⁻¹(V₂) ≤ W₂`, the pair `V₃ = range (Y - X) ⊓ V₂`, `W₃ = W₂ ⊔ ker (Y - X)` has all the
properties required of a summand index in the switching proposition. -/
theorem switching_canonical_restriction
    (X Y : W →ₗ[K] V) (V₁ V₂ : Submodule K V)
    (W₁ W₂ : Submodule K W)
    (hV₁ : LinearMap.range X = V₁)
    (hK₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (hXY : MapLE X Y)
    (hcover : V₂ ≤ Submodule.map Y W₁ ⊔ V₁)
    (hpre : W₁ ⊓ Submodule.comap Y V₂ ≤ W₂) :
    let V₃ := LinearMap.range (Y - X) ⊓ V₂
    let W₃ := W₂ ⊔ LinearMap.ker (Y - X)
    V₃ ⊔ V₁ = V₂ ∧ V₃ ⊓ V₁ = ⊥ ∧
      W₃ ⊔ W₁ = ⊤ ∧ W₃ ⊓ W₁ = W₂ ∧
      MapLE (K := K) (V := V ⧸ V₃) (W := W₃)
        (restrictionFrequency X V₃ W₃)
        (restrictionFrequency Y V₃ W₃) ∧
      V₃ ≤ LinearMap.range Y ∧
      Submodule.comap Y V₃ ≤ W₃ := by
  let V₃ := LinearMap.range (Y - X) ⊓ V₂
  let W₃ := W₂ ⊔ LinearMap.ker (Y - X)
  have hsubs := switching_canonical_submodules X Y V₁ V₂ W₁ W₂
    hV₁ hK₁ hV hW hXY hcover hpre
  rcases hsubs with ⟨hVsum, hVdis, hWsum, hWinter⟩
  have hV₃D : V₃ ≤ LinearMap.range (Y - X) := inf_le_left
  have hV₃Y : V₃ ≤ LinearMap.range Y :=
    switching_canonical_range X Y V₂ hXY
  have hpre₂ := switching_canonical_preimage X Y V₁ V₂ W₁ W₂
    hV₁ hV hXY hcover hpre
  have hV₃V₂ : V₃ ≤ V₂ := inf_le_right
  have hpre₃ : Submodule.comap Y V₃ ≤ W₃ := by
    intro w hw
    apply hpre₂
    change Y w ∈ V₂
    exact hV₃V₂ hw
  have hkerD : LinearMap.ker (Y - X) ≤ W₃ := le_sup_right
  have hR := switching_restricted_mapLE X Y V₃ W₃ hXY hV₃D hkerD
  exact ⟨hVsum, hVdis, hWsum, hWinter, hR, hV₃Y, hpre₃⟩

/-- If `X` has image `V₁` and kernel `W₁`, and `V₃ ⊓ V₁ = ⊥`, `W₃ ⊔ W₁ = ⊤` and
`W₃ ⊓ W₁ = W₂`, the restriction `X(W₃, V/V₃) : W₃ →ₗ[K] (V ⧸ V₃)` has image the image of `V₁`
in `V ⧸ V₃` and kernel `W₂` (as a subspace of `W₃`). -/
theorem switching_restricted_range_kernel
    (X : W →ₗ[K] V) (V₁ V₃ : Submodule K V)
    (W₁ W₂ W₃ : Submodule K W)
    (hV₁ : LinearMap.range X = V₁)
    (hK₁ : LinearMap.ker X = W₁)
    (hVdis : V₃ ⊓ V₁ = ⊥)
    (hWsum : W₃ ⊔ W₁ = ⊤) (hWinter : W₃ ⊓ W₁ = W₂) :
    LinearMap.range (restrictionFrequency X V₃ W₃) =
        V₁.map V₃.mkQ ∧
      LinearMap.ker (restrictionFrequency X V₃ W₃) =
        Submodule.comap W₃.subtype W₂ := by
  constructor
  · apply le_antisymm
    · rintro q ⟨w, rfl⟩
      refine Submodule.mem_map.mpr ⟨X (w : W), ?_, rfl⟩
      rw [← hV₁]
      exact ⟨w, rfl⟩
    · intro q hq
      rcases Submodule.mem_map.mp hq with ⟨v, hv, hqv⟩
      rcases (show v ∈ LinearMap.range X by rw [hV₁]; exact hv) with ⟨w, hw⟩
      have hwtop : w ∈ W₃ ⊔ W₁ := by
        rw [hWsum]
        exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hwtop with ⟨w₃, hw₃, k, hk, hsum⟩
      have hXk : X k = 0 := by
        apply LinearMap.mem_ker.mp
        rw [hK₁]
        exact hk
      refine ⟨⟨w₃, hw₃⟩, ?_⟩
      change V₃.mkQ (X w₃) = q
      rw [← hqv, ← hw, ← hsum, map_add, hXk, add_zero]
  · apply le_antisymm
    · intro w hw
      have hxq : V₃.mkQ (X (w : W)) = 0 := by
        change restrictionFrequency X V₃ W₃ w = 0 at hw
        simpa [restrictionFrequency] using hw
      have hxV₃ : X (w : W) ∈ V₃ :=
        (Submodule.Quotient.mk_eq_zero V₃).mp hxq
      have hxV₁ : X (w : W) ∈ V₁ := by
        rw [← hV₁]
        exact ⟨w, rfl⟩
      have hxzero : X (w : W) = 0 := by
        have hi : X (w : W) ∈ V₃ ⊓ V₁ := ⟨hxV₃, hxV₁⟩
        rw [hVdis] at hi
        exact hi
      have hwW₁ : (w : W) ∈ W₁ := by
        rw [← hK₁]
        exact LinearMap.mem_ker.mpr hxzero
      have hwW₂ : (w : W) ∈ W₂ := by
        have hi : (w : W) ∈ W₃ ⊓ W₁ := ⟨w.property, hwW₁⟩
        rw [hWinter] at hi
        exact hi
      exact hwW₂
    · intro w hw
      have hW₂W₁ : W₂ ≤ W₁ := by
        rw [← hWinter]
        exact inf_le_right
      have hwW₁ : (w : W) ∈ W₁ := hW₂W₁ hw
      have hxzero : X (w : W) = 0 := by
        rw [← LinearMap.mem_ker, hK₁]
        exact hwW₁
      change restrictionFrequency X V₃ W₃ w = 0
      simp [restrictionFrequency, hxzero]

end Grassmann.EKL
