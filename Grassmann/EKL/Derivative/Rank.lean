import Mathlib

/-!
# The linear-algebra rank calculation behind EKL derivatives

The two rank identities of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on
spaces of linear maps* (EKL) §3 that make derivatives shift Fourier levels (`linearAlgebraic_rank`,
`linearAlgebraic2_rank`), together with the order `MapLE` on linear maps.
-/

noncomputable section

namespace Grassmann.EKL

variable {K V W : Type*} [DivisionRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- The order `X ≤ Y` on linear maps of EKL §3: `range X ⊆ range Y`, and `X w = Y w` whenever
`Y w ∈ range X`. -/

def MapLE (X Y : W →ₗ[K] V) : Prop :=
  LinearMap.range X ≤ LinearMap.range Y ∧
    ∀ w, Y w ∈ LinearMap.range X → X w = Y w

theorem mapLE_iff_rank_add
    (X Y : W →ₗ[K] V) :
    MapLE X Y ↔
      Module.finrank K (LinearMap.range Y) =
        Module.finrank K (LinearMap.range X) +
          Module.finrank K (LinearMap.range (Y - X)) := by
  constructor
  · rintro ⟨hXY, hagree⟩
    let RX : Submodule K V := LinearMap.range X
    let RY : Submodule K V := LinearMap.range Y
    let RD : Submodule K V := LinearMap.range (Y - X)
    have hD : RD ≤ RY := by
      rintro v ⟨w, rfl⟩
      change (Y - X) w ∈ RY
      rw [show (Y - X) w = Y w - X w by rfl]
      exact RY.sub_mem ⟨w, rfl⟩ (hXY ⟨w, rfl⟩)
    have hYsup : RY ≤ RX ⊔ RD := by
      rintro v ⟨w, rfl⟩
      rw [show Y w = X w + (Y - X) w by simp [sub_eq_add_neg, add_comm]]
      exact (RX ⊔ RD).add_mem ((le_sup_left : RX ≤ RX ⊔ RD) ⟨w, rfl⟩)
        ((le_sup_right : RD ≤ RX ⊔ RD) ⟨w, rfl⟩)
    have hInf : RX ⊓ RD = ⊥ := by
      apply bot_unique
      intro v hv
      rcases hv.1 with ⟨u, rfl⟩
      rcases hv.2 with ⟨w, hw⟩
      have hy : Y w ∈ RX := by
        rw [show Y w = X w + (Y - X) w by simp [sub_eq_add_neg, add_comm]]
        exact RX.add_mem ⟨w, rfl⟩ (by rw [hw]; exact ⟨u, rfl⟩)
      have he := hagree w hy
      rw [← hw]
      change Y w - X w = 0
      rw [he]
      simp
    have hsup_le : RX ⊔ RD ≤ RY := sup_le hXY hD
    have hsup : RX ⊔ RD = RY := by
      apply le_antisymm hsup_le hYsup
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq RX RD
    rw [hInf, finrank_bot, add_zero, hsup] at hdim
    exact hdim
  · intro h
    let RX : Submodule K V := LinearMap.range X
    let RY : Submodule K V := LinearMap.range Y
    let RD : Submodule K V := LinearMap.range (Y - X)
    change Module.finrank K RY = Module.finrank K RX + Module.finrank K RD at h
    have hYsup : RY ≤ RX ⊔ RD := by
      rintro v ⟨w, rfl⟩
      rw [show Y w = X w + (Y - X) w by simp [sub_eq_add_neg, add_comm]]
      exact (RX ⊔ RD).add_mem ((le_sup_left : RX ≤ RX ⊔ RD) ⟨w, rfl⟩)
        ((le_sup_right : RD ≤ RX ⊔ RD) ⟨w, rfl⟩)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq RX RD
    have hsupdim := Submodule.finrank_mono hYsup
    have hInfZero : Module.finrank K ↥(RX ⊓ RD) = 0 := by
      omega
    have hInf : RX ⊓ RD = ⊥ := (Submodule.finrank_eq_zero.mp hInfZero)
    have hsupEq : Module.finrank K ↥(RX ⊔ RD) = Module.finrank K RY := by
      omega
    have hsup : RX ⊔ RD = RY := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq hYsup
      exact hsupEq.symm
    have hD : RD ≤ RY := by
      rw [← hsup]
      exact le_sup_right
    have hX : RX ≤ RY := by
      rw [← hsup]
      exact le_sup_left
    have hagree : ∀ w, Y w ∈ RX → X w = Y w := by
      intro w hw
      have hdmem : (Y - X) w ∈ RX ⊓ RD := by
        refine ⟨?_, ⟨w, rfl⟩⟩
        rw [show (Y - X) w = Y w - X w by rfl]
        exact RX.sub_mem hw ⟨w, rfl⟩
      have hz : (Y - X) w = 0 := by
        rw [hInf] at hdmem
        exact hdmem
      rw [show (Y - X) w = Y w - X w by rfl] at hz
      exact sub_eq_zero.mp hz |>.symm
    exact ⟨hX, hagree⟩

/-- The first linear-algebra lemma of EKL §3: if `V₁ ⊆ range X` and `X⁻¹(V₁) ⊆ W₁`, then after
quotienting the target by `V₁` and restricting the source to `W₁` the rank of `X` drops by
`dim V₁ + codim W₁`. -/
theorem linearAlgebraic_rank
    (X : W →ₗ[K] V) (V₁ : Submodule K V) (W₁ : Submodule K W)
    (hV : V₁ ≤ LinearMap.range X)
    (hW : Submodule.comap X V₁ ≤ W₁) :
    Module.finrank K (LinearMap.range ((V₁.mkQ.comp X).comp W₁.subtype)) +
        Module.finrank K V₁ +
        (Module.finrank K W - Module.finrank K W₁) =
      Module.finrank K (LinearMap.range X) := by
  have hYker : LinearMap.ker (V₁.mkQ.comp X) = Submodule.comap X V₁ := by
    ext w
    simp [LinearMap.mem_ker, Submodule.mem_comap]
  have hWker : LinearMap.ker ((V₁.mkQ.comp X).comp W₁.subtype) =
      Submodule.comap W₁.subtype (Submodule.comap X V₁) := by
    rw [LinearMap.ker_comp, hYker]
  let P : Submodule K W := Submodule.comap X V₁
  let Z : P →ₗ[K] V₁ :=
    { toFun := fun w => ⟨X w.1, w.2⟩
      map_add' := by intro a b; ext; simp
      map_smul' := by intro a b; ext; simp }
  have hZsurj : Function.Surjective Z := by
    intro v
    obtain ⟨w, hw⟩ := hV v.property
    refine ⟨⟨w, ?_⟩, ?_⟩
    · change X w ∈ V₁
      rw [hw]
      exact v.property
    · exact Subtype.ext hw
  have hZrange : LinearMap.range Z = ⊤ := LinearMap.range_eq_top.2 hZsurj
  have hZker : LinearMap.ker Z = Submodule.comap P.subtype (LinearMap.ker X) := by
    ext w
    simp [Z, LinearMap.mem_ker, Submodule.mem_comap]
  have hkerXP : LinearMap.ker X ≤ P := by
    intro w hw
    change X w ∈ V₁
    rw [hw]
    exact V₁.zero_mem
  have hkerZdim : Module.finrank K (LinearMap.ker Z) =
      Module.finrank K (LinearMap.ker X) := by
    rw [hZker, ← LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hkerXP)]
  have hPdim : Module.finrank K P =
      Module.finrank K V₁ + Module.finrank K (LinearMap.ker X) := by
    have h := LinearMap.finrank_range_add_finrank_ker Z
    rw [hZrange, finrank_top, hkerZdim] at h
    omega
  have hYdim : Module.finrank K (LinearMap.ker ((V₁.mkQ.comp X).comp W₁.subtype)) =
      Module.finrank K P := by
    rw [hWker]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hW)
  have hXrank := LinearMap.finrank_range_add_finrank_ker X
  have hYrank := LinearMap.finrank_range_add_finrank_ker ((V₁.mkQ.comp X).comp W₁.subtype)
  rw [hYdim, hPdim] at hYrank
  have hW1dim := Submodule.finrank_le W₁
  omega

/-- The second linear-algebra lemma of EKL §3: if `MapLE X Y`, then quotienting the target by
`range X` and restricting the source to `ker X` removes exactly `rank X` from the rank of
`Y`. -/
theorem linearAlgebraic2_rank
    (X Y : W →ₗ[K] V) (hXY : MapLE X Y) :
    Module.finrank K
          (LinearMap.range (((LinearMap.range X).mkQ.comp Y).comp
            (LinearMap.ker X).subtype)) +
        Module.finrank K (LinearMap.range X) =
      Module.finrank K (LinearMap.range Y) := by
  have hkerY : LinearMap.ker Y ≤ LinearMap.ker X := by
    intro w hw
    have he := hXY.2 w (by rw [hw]; exact (LinearMap.range X).zero_mem)
    change X w = 0
    rw [he]
    exact hw
  have hker : LinearMap.ker (((LinearMap.range X).mkQ.comp Y).comp
      (LinearMap.ker X).subtype) =
      Submodule.comap (LinearMap.ker X).subtype (LinearMap.ker Y) := by
    ext w
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, Submodule.mem_comap]
    constructor
    · intro hw
      have hw' : Y w ∈ LinearMap.range X :=
        (Submodule.Quotient.mk_eq_zero _).1 hw
      have he := hXY.2 w hw'
      rw [← he]
      exact w.property
    · intro hw
      rw [hw]
      simp
  have hkerdim : Module.finrank K
      (LinearMap.ker (((LinearMap.range X).mkQ.comp Y).comp
        (LinearMap.ker X).subtype)) =
      Module.finrank K (LinearMap.ker Y) := by
    rw [hker]
    exact LinearEquiv.finrank_eq
      (Submodule.comapSubtypeEquivOfLe hkerY)
  have hR := LinearMap.finrank_range_add_finrank_ker
    (((LinearMap.range X).mkQ.comp Y).comp (LinearMap.ker X).subtype)
  have hX := LinearMap.finrank_range_add_finrank_ker X
  have hY := LinearMap.finrank_range_add_finrank_ker Y
  rw [hkerdim] at hR
  omega

end Grassmann.EKL
