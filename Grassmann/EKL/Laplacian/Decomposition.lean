import Grassmann.EKL.Derivative.Composition

/-!
# The decomposition behind restrictions of compositions of Laplacians

This file proves Lemma A.3 of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions
on spaces of linear maps* (EKL): if `Y : W → V` has `ker Y ≤ W₁` and `V₁ ≤ range Y`, there is a
unique triple `(W₂, V₂, X)` with `W₁ ≤ W₂`, `V₂ ≤ V₁`, `X : W₂ → V ⧸ V₂` of range `V₁ ⧸ V₂` and
kernel `W₁`, `Y⁻¹(V₂) ≤ W₂`, and `X ≤ Y|_{W₂}` (mod `V₂`) in the order `MapLE`
(`restrictionLaplacian_existsUnique`). The witness is `W₂ = Y⁻¹(V₁) + W₁`, `V₂ = Y(W₁) ⊓ V₁`, as in
the paper.

The map `X` is induced on `W₂ ⧸ W₁`; it is not the restriction of `Y` to `W₂`, which is in general
nonzero on `W₁`. -/

noncomputable section

namespace Grassmann.EKL

variable {K V W : Type*} [DivisionRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- The data of EKL Lemma A.3 for `Y`, `V₁`, `W₁`: subspaces `W₁ ≤ W₂` and `V₂ ≤ V₁` and a map
`X : W₂ → V ⧸ V₂` with range `V₁ ⧸ V₂` and kernel `W₁`, such that `Y⁻¹(V₂) ≤ W₂` and `X` lies below
the map `W₂ → V ⧸ V₂` induced by `Y` in the order `MapLE`. -/
structure LaplacianDecomposition (Y : W →ₗ[K] V)
    (V₁ : Submodule K V) (W₁ : Submodule K W) where
  W₂ : Submodule K W
  V₂ : Submodule K V
  hW : W₁ ≤ W₂
  hV : V₂ ≤ V₁
  X : W₂ →ₗ[K] (V ⧸ V₂)
  hXrange : LinearMap.range X = V₁.map V₂.mkQ
  hXker : LinearMap.ker X = Submodule.comap W₂.subtype W₁
  hY : Submodule.comap Y V₂ ≤ W₂
  hMap : MapLE X ((V₂.mkQ.comp Y).comp W₂.subtype)

namespace LaplacianDecomposition

variable (Y : W →ₗ[K] V) (V₁ : Submodule K V) (W₁ : Submodule K W)

/-- The preimage `Y⁻¹(V₁)`. -/
def pSub : Submodule K W := Submodule.comap Y V₁

/-- The subspace `W₂ = Y⁻¹(V₁) ⊔ W₁` of the canonical decomposition. -/
def wSup : Submodule K W := pSub Y V₁ ⊔ W₁

/-- The subspace `V₂ = Y(W₁) ⊓ V₁` of the canonical decomposition. -/
def vInf : Submodule K V := Submodule.map Y W₁ ⊓ V₁

/-- The map `Y⁻¹(V₁) ⧸ (Y⁻¹(V₁) ⊓ W₁) → V ⧸ V₂` induced by `Y`. -/
def inducedMap :
    (pSub Y V₁ ⧸ (Submodule.comap (pSub Y V₁).subtype (pSub Y V₁) ⊓
      Submodule.comap (pSub Y V₁).subtype W₁)) →ₗ[K] (V ⧸ vInf Y V₁ W₁) := by
  let f : pSub Y V₁ →ₗ[K] (V ⧸ vInf Y V₁ W₁) :=
    (vInf Y V₁ W₁).mkQ.comp (Y.comp (pSub Y V₁).subtype)
  have hf : Submodule.comap (pSub Y V₁).subtype (pSub Y V₁) ⊓
      Submodule.comap (pSub Y V₁).subtype W₁ ≤ LinearMap.ker f := by
    intro z hz
    change (vInf Y V₁ W₁).mkQ (Y z) = 0
    apply (Submodule.Quotient.mk_eq_zero _).2
    exact ⟨⟨(z : W), hz.2, rfl⟩, z.property⟩
  exact (Submodule.comap (pSub Y V₁).subtype (pSub Y V₁) ⊓
      Submodule.comap (pSub Y V₁).subtype W₁).liftQ f hf

/-- The map `X : W₂ → V ⧸ V₂` of the canonical decomposition: the composite
`W₂ → W₂ ⧸ W₁ ≅ Y⁻¹(V₁) ⧸ (Y⁻¹(V₁) ⊓ W₁) → V ⧸ V₂`. -/
def canonicalMap :
    (wSup Y V₁ W₁) →ₗ[K] (V ⧸ vInf Y V₁ W₁) := by
  let p0 := pSub Y V₁
  let w0 := wSup Y V₁ W₁
  let e := LinearMap.quotientInfEquivSupQuotient p0 W₁
  let qW : w0 →ₗ[K] (w0 ⧸ Submodule.comap w0.subtype W₁) :=
    (Submodule.comap w0.subtype W₁).mkQ
  exact (inducedMap Y V₁ W₁).comp (e.symm.toLinearMap.comp qW)

lemma canonicalMap_on_p (w : wSup Y V₁ W₁)
    (hw : (w : W) ∈ pSub Y V₁) :
    canonicalMap Y V₁ W₁ w = (vInf Y V₁ W₁).mkQ (Y w) := by
  change inducedMap Y V₁ W₁
      ((LinearMap.quotientInfEquivSupQuotient (pSub Y V₁) W₁).symm
        (Submodule.Quotient.mk w)) = _
  rw [LinearMap.quotientInfEquivSupQuotient_symm_apply_left
    (pSub Y V₁) W₁ w hw]
  rfl

lemma canonicalMap_on_W₁ (w : wSup Y V₁ W₁)
    (hw : (w : W) ∈ W₁) : canonicalMap Y V₁ W₁ w = 0 := by
  change inducedMap Y V₁ W₁
      ((LinearMap.quotientInfEquivSupQuotient (pSub Y V₁) W₁).symm
        (Submodule.Quotient.mk w)) = _
  rw [LinearMap.quotientInfEquivSupQuotient_symm_apply_right
    (p := pSub Y V₁) (p' := W₁) (x := w) hw, map_zero]

lemma canonicalMap_range (hV : V₁ ≤ LinearMap.range Y) :
    LinearMap.range (canonicalMap Y V₁ W₁) =
      V₁.map (vInf Y V₁ W₁).mkQ := by
  apply le_antisymm
  · rintro q ⟨w, rfl⟩
    rcases Submodule.mem_sup.mp w.property with ⟨z, hz, a, ha, hza⟩
    let wz : wSup Y V₁ W₁ := ⟨z, (le_sup_left : pSub Y V₁ ≤
      pSub Y V₁ ⊔ W₁) hz⟩
    let wa : wSup Y V₁ W₁ := ⟨a, (le_sup_right : W₁ ≤
      pSub Y V₁ ⊔ W₁) ha⟩
    have hsum : w = wz + wa := by
      apply Subtype.ext
      simpa only [wz, wa, Submodule.coe_add] using hza.symm
    have hwz : (wz : W) ∈ pSub Y V₁ := by
      simpa only [wz] using hz
    have hwa : (wa : W) ∈ W₁ := by
      simpa only [wa] using ha
    rw [hsum, map_add, canonicalMap_on_p Y V₁ W₁ wz hwz,
      canonicalMap_on_W₁ Y V₁ W₁ wa hwa, add_zero]
    exact ⟨Y z, hz, rfl⟩
  · intro q hq
    rcases Submodule.mem_map.mp hq with ⟨v, hv, rfl⟩
    obtain ⟨z, hz⟩ := hV hv
    have hzp : z ∈ pSub Y V₁ := by
      change Y z ∈ V₁
      rw [hz]
      exact hv
    let w : wSup Y V₁ W₁ := ⟨z, (le_sup_left : pSub Y V₁ ≤
      pSub Y V₁ ⊔ W₁) hzp⟩
    refine ⟨w, ?_⟩
    have hwp : (w : W) ∈ pSub Y V₁ := by simpa only [w] using hzp
    rw [canonicalMap_on_p Y V₁ W₁ w hwp, hz]

lemma canonicalMap_ker (hK : LinearMap.ker Y ≤ W₁) :
    LinearMap.ker (canonicalMap Y V₁ W₁) =
      Submodule.comap (wSup Y V₁ W₁).subtype W₁ := by
  apply le_antisymm
  · intro w hw
    rcases Submodule.mem_sup.mp w.property with ⟨z, hz, a, ha, hza⟩
    let wz : wSup Y V₁ W₁ := ⟨z, (le_sup_left : pSub Y V₁ ≤
      pSub Y V₁ ⊔ W₁) hz⟩
    let wa : wSup Y V₁ W₁ := ⟨a, (le_sup_right : W₁ ≤
      pSub Y V₁ ⊔ W₁) ha⟩
    have hsum : w = wz + wa := by
      apply Subtype.ext
      simpa only [wz, wa, Submodule.coe_add] using hza.symm
    have hwz : (wz : W) ∈ pSub Y V₁ := by simpa only [wz] using hz
    have hwa : (wa : W) ∈ W₁ := by simpa only [wa] using ha
    change canonicalMap Y V₁ W₁ w = 0 at hw
    rw [hsum, map_add, canonicalMap_on_p Y V₁ W₁ wz hwz,
      canonicalMap_on_W₁ Y V₁ W₁ wa hwa, add_zero] at hw
    have hYz : Y z ∈ vInf Y V₁ W₁ :=
      (Submodule.Quotient.mk_eq_zero _).1 hw
    rcases Submodule.mem_map.mp hYz.1 with ⟨u, hu, hZu⟩
    have hker : z - u ∈ LinearMap.ker Y := by
      change Y (z - u) = 0
      rw [map_sub, hZu]
      simp
    have hzu : z - u ∈ W₁ := hK hker
    have hzW : z ∈ W₁ := by
      simpa only [sub_add_cancel] using W₁.add_mem hzu hu
    change (w : W) ∈ W₁
    rw [← hza]
    exact W₁.add_mem hzW ha
  · intro w hw
    change (w : W) ∈ W₁ at hw
    exact canonicalMap_on_W₁ Y V₁ W₁ w hw

lemma canonicalMap_mapLE (hV : V₁ ≤ LinearMap.range Y) :
    MapLE (canonicalMap Y V₁ W₁)
      (((vInf Y V₁ W₁).mkQ.comp Y).comp (wSup Y V₁ W₁).subtype) := by
  have hR := canonicalMap_range Y V₁ W₁ hV
  constructor
  · intro q hq
    rw [hR] at hq
    rcases Submodule.mem_map.mp hq with ⟨v, hv, hqv⟩
    obtain ⟨z, hz⟩ := hV hv
    have hzp : z ∈ pSub Y V₁ := by
      change Y z ∈ V₁
      rw [hz]
      exact hv
    let w : wSup Y V₁ W₁ := ⟨z, (le_sup_left : pSub Y V₁ ≤
      pSub Y V₁ ⊔ W₁) hzp⟩
    refine ⟨w, ?_⟩
    have hwp : (w : W) ∈ pSub Y V₁ := by simpa only [w] using hzp
    change (vInf Y V₁ W₁).mkQ (Y w) = q
    have hwY : Y (w : W) = v := by simpa only [w] using hz
    rw [hwY, hqv]
  · intro w hw
    have hw' : ((vInf Y V₁ W₁).mkQ.comp Y).comp
        (wSup Y V₁ W₁).subtype w ∈ V₁.map (vInf Y V₁ W₁).mkQ := by
      rw [← hR]
      exact hw
    rcases Submodule.mem_map.mp hw' with ⟨v, hv, hqv⟩
    have hdiff : Y (w : W) - v ∈ vInf Y V₁ W₁ := by
      apply (Submodule.Quotient.mk_eq_zero _).1
      change (vInf Y V₁ W₁).mkQ (Y (w : W) - v) = 0
      rw [map_sub, hqv]
      simp
    have hwP : (w : W) ∈ pSub Y V₁ := by
      change Y (w : W) ∈ V₁
      have : Y (w : W) - v ∈ V₁ := hdiff.2
      simpa only [sub_add_cancel] using V₁.add_mem this hv
    rw [canonicalMap_on_p Y V₁ W₁ w hwP]
    change (vInf Y V₁ W₁).mkQ (Y (w : W)) = _
    rfl

/-- The canonical decomposition `(Y⁻¹(V₁) ⊔ W₁, Y(W₁) ⊓ V₁, canonicalMap)`, the existence part
of EKL Lemma A.3. -/
def canonicalDecomposition (hK : LinearMap.ker Y ≤ W₁)
    (hV : V₁ ≤ LinearMap.range Y) : LaplacianDecomposition Y V₁ W₁ := by
  let w0 := wSup Y V₁ W₁
  let v0 := vInf Y V₁ W₁
  let x0 := canonicalMap Y V₁ W₁
  have hw : W₁ ≤ w0 := by
    exact (le_sup_right : W₁ ≤ pSub Y V₁ ⊔ W₁)
  have hv : v0 ≤ V₁ := by
    exact inf_le_right
  have hy : Submodule.comap Y v0 ≤ w0 := by
    intro w hw'
    apply (le_sup_left : pSub Y V₁ ≤ pSub Y V₁ ⊔ W₁)
    change Y w ∈ V₁
    exact hv hw'
  let d : LaplacianDecomposition Y V₁ W₁ :=
    { W₂ := w0
      V₂ := v0
      hW := hw
      hV := hv
      X := x0
      hXrange := canonicalMap_range Y V₁ W₁ hV
      hXker := canonicalMap_ker Y V₁ W₁ hK
      hY := hy
      hMap := canonicalMap_mapLE Y V₁ W₁ hV }
  exact d

theorem restrictionLaplacian_exists (hK : LinearMap.ker Y ≤ W₁)
    (hV : V₁ ≤ LinearMap.range Y) :
    Nonempty (LaplacianDecomposition Y V₁ W₁) :=
  ⟨canonicalDecomposition Y V₁ W₁ hK hV⟩

theorem restrictionLaplacian_unique
    (hV : V₁ ≤ LinearMap.range Y)
    (d : LaplacianDecomposition Y V₁ W₁) :
    d.W₂ = wSup Y V₁ W₁ ∧ d.V₂ = vInf Y V₁ W₁ := by
  have hp : pSub Y V₁ ≤ d.W₂ := by
    intro w hw
    have hq : d.V₂.mkQ (Y w) ∈ V₁.map d.V₂.mkQ := ⟨Y w, hw, rfl⟩
    have hqX : d.V₂.mkQ (Y w) ∈ LinearMap.range d.X := by
      rw [d.hXrange]
      exact hq
    have hqY : d.V₂.mkQ (Y w) ∈ LinearMap.range
        ((d.V₂.mkQ.comp Y).comp d.W₂.subtype) := d.hMap.1 hqX
    rcases hqY with ⟨u, hu⟩
    have hdiff : w - (u : W) ∈ Submodule.comap Y d.V₂ := by
      change Y (w - (u : W)) ∈ d.V₂
      apply (Submodule.Quotient.mk_eq_zero _).1
      change d.V₂.mkQ (Y (w - (u : W))) = 0
      rw [map_sub]
      change d.V₂.mkQ (Y w) - d.V₂.mkQ (Y (u : W)) = 0
      change d.V₂.mkQ (Y (u : W)) = d.V₂.mkQ (Y w) at hu
      rw [hu]
      simp
    have hd : w - (u : W) ∈ d.W₂ := d.hY hdiff
    have hu' : (u : W) ∈ d.W₂ := u.property
    have : w ∈ d.W₂ := by
      simpa only [sub_add_cancel] using d.W₂.add_mem hd hu'
    exact this
  have hv2 : d.V₂ ≤ vInf Y V₁ W₁ := by
    intro v hv
    have hyv : v ∈ LinearMap.range Y := hV ((d.hV hv))
    rcases hyv with ⟨w, hw⟩
    have hw2 : w ∈ d.W₂ := d.hY (by
      change Y w ∈ d.V₂
      rw [hw]
      exact hv)
    let u : d.W₂ := ⟨w, hw2⟩
    have hzero : (d.V₂.mkQ.comp Y).comp d.W₂.subtype u = 0 := by
      change d.V₂.mkQ (Y w) = 0
      rw [hw]
      exact (Submodule.Quotient.mk_eq_zero _).2 hv
    have hXzero : d.X u = 0 := by
      have hm : ((d.V₂.mkQ.comp Y).comp d.W₂.subtype) u ∈
          LinearMap.range d.X := by
        rw [hzero]
        exact (LinearMap.range d.X).zero_mem
      have he := d.hMap.2 u hm
      rw [hzero] at he
      exact he
    have huW : (u : W) ∈ W₁ := by
      have : u ∈ LinearMap.ker d.X := hXzero
      rw [d.hXker] at this
      exact this
    refine ⟨?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨w, huW, hw⟩
    · exact d.hV hv
  have hv2' : vInf Y V₁ W₁ ≤ d.V₂ := by
    intro v hv
    rcases Submodule.mem_map.mp hv.1 with ⟨w, hw, hW⟩
    have hw' : w ∈ d.W₂ := d.hW hw
    let u : d.W₂ := ⟨w, hw'⟩
    have hq : ((d.V₂.mkQ.comp Y).comp d.W₂.subtype) u ∈
        LinearMap.range d.X := by
      rw [d.hXrange]
      apply Submodule.mem_map.mpr
      refine ⟨v, hv.2, ?_⟩
      change d.V₂.mkQ v = d.V₂.mkQ (Y w)
      rw [hW]
    have hX0 : d.X u = 0 := by
      have : u ∈ LinearMap.ker d.X := by
        rw [d.hXker]
        exact hw
      exact this
    have he := d.hMap.2 u hq
    have hY0 : ((d.V₂.mkQ.comp Y).comp d.W₂.subtype) u = 0 := by
      rw [← he, hX0]
    have : v ∈ d.V₂ := by
      apply (Submodule.Quotient.mk_eq_zero _).1
      change d.V₂.mkQ v = 0
      rw [← hW]
      exact hY0
    exact this
  have hsource : d.W₂ ≤ wSup Y V₁ W₁ := by
    intro w hw
    let u0 : d.W₂ := ⟨w, hw⟩
    have hqX : d.X u0 ∈ LinearMap.range d.X := ⟨u0, rfl⟩
    have hqY : d.X u0 ∈ LinearMap.range
        ((d.V₂.mkQ.comp Y).comp d.W₂.subtype) := d.hMap.1 hqX
    rcases hqY with ⟨u, hu⟩
    have hm : ((d.V₂.mkQ.comp Y).comp d.W₂.subtype) u ∈
        LinearMap.range d.X := by
      rw [hu]
      exact hqX
    have he := d.hMap.2 u hm
    have hXu : d.X u ∈ V₁.map d.V₂.mkQ := by
      rw [← d.hXrange]
      exact ⟨u, rfl⟩
    rw [he] at hXu
    rcases Submodule.mem_map.mp hXu with ⟨v, hv, hvq⟩
    have hYu : Y (u : W) ∈ V₁ := by
      have hdiff : Y (u : W) - v ∈ d.V₂ := by
        apply (Submodule.Quotient.mk_eq_zero _).1
        change d.V₂.mkQ (Y (u : W) - v) = 0
        rw [map_sub, hvq]
        simp
      have : Y (u : W) - v ∈ V₁ := hv2 hdiff |>.2
      simpa only [sub_add_cancel] using V₁.add_mem this hv
    have hup : (u : W) ∈ pSub Y V₁ := hYu
    have hdiffX : u0 - u ∈ LinearMap.ker d.X := by
      change d.X (u0 - u) = 0
      rw [map_sub]
      rw [he, hu]
      simp
    have hdiffW : ((u0 - u : d.W₂) : W) ∈ W₁ := by
      rw [d.hXker] at hdiffX
      exact hdiffX
    apply Submodule.mem_sup.mpr
    refine ⟨(u : W), hup, ((u0 - u : d.W₂) : W), hdiffW, ?_⟩
    simp [u0]
  have hW : d.W₂ = wSup Y V₁ W₁ := le_antisymm hsource (sup_le hp d.hW)
  exact ⟨hW, le_antisymm hv2 hv2'⟩

/-- **EKL Lemma A.3**: if `ker Y ≤ W₁` and `V₁ ≤ range Y`, there is exactly one
`LaplacianDecomposition Y V₁ W₁`. -/
theorem restrictionLaplacian_existsUnique (hK : LinearMap.ker Y ≤ W₁)
    (hV : V₁ ≤ LinearMap.range Y) :
    ∃! d : LaplacianDecomposition Y V₁ W₁, True := by
  let d0 := canonicalDecomposition Y V₁ W₁ hK hV
  refine ⟨d0, trivial, ?_⟩
  intro d _
  have hpairs := restrictionLaplacian_unique Y V₁ W₁ hV d
  rcases d with ⟨W₂', V₂', hW', hV', X', hR', hK', hY', hMap'⟩
  rcases hpairs with ⟨hW₂, hV₂⟩
  change W₂' = wSup Y V₁ W₁ at hW₂
  change V₂' = vInf Y V₁ W₁ at hV₂
  subst W₂'
  subst V₂'
  have hX : X' = canonicalMap Y V₁ W₁ := by
    ext w
    rcases Submodule.mem_sup.mp w.property with ⟨z, hz, a, ha, hza⟩
    let wz : wSup Y V₁ W₁ := ⟨z, (le_sup_left : pSub Y V₁ ≤
      pSub Y V₁ ⊔ W₁) hz⟩
    let wa : wSup Y V₁ W₁ := ⟨a, (le_sup_right : W₁ ≤
      pSub Y V₁ ⊔ W₁) ha⟩
    have hsum : w = wz + wa := by
      apply Subtype.ext
      simpa only [wz, wa, Submodule.coe_add] using hza.symm
    have hwz : (wz : W) ∈ pSub Y V₁ := by simpa only [wz] using hz
    have hwa : (wa : W) ∈ W₁ := by simpa only [wa] using ha
    have hq : (vInf Y V₁ W₁).mkQ (Y wz) ∈ LinearMap.range X' := by
      rw [hR']
      exact ⟨Y wz, hwz, rfl⟩
    have he : X' wz = (vInf Y V₁ W₁).mkQ (Y wz) := by
      exact hMap'.2 wz hq
    have he0 : X' wa = 0 := by
      have : wa ∈ LinearMap.ker X' := by
        rw [hK']
        exact hwa
      exact this
    calc
      X' w = X' (wz + wa) := by rw [hsum]
      _ = (vInf Y V₁ W₁).mkQ (Y wz) := by rw [map_add, he, he0, add_zero]
      _ = canonicalMap Y V₁ W₁ (wz + wa) := by
        rw [map_add, canonicalMap_on_p Y V₁ W₁ wz hwz,
          canonicalMap_on_W₁ Y V₁ W₁ wa hwa, add_zero]
      _ = canonicalMap Y V₁ W₁ w := by rw [← hsum]
  cases hX
  rfl

end LaplacianDecomposition

end Grassmann.EKL
