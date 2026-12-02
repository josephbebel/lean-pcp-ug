import Grassmann.EKL.Switching.FourthMoment
import Grassmann.EKL.Derivative.XFibre

/-!
# The switching fibre count

In the reindexing that follows the switching proposition of Ellis–Kindler–Lifshitz, *An analogue of
Bonami's lemma for functions on spaces of linear maps* (EKL), a fixed restricted frequency
`Y : W₃ →ₗ[K] (V ⧸ V₃)` arises from many triples `(V₂, W₂, X)`. This file defines that fibre
(`switchingFibre`) and bounds its size by `|K| ^ (3 d (i + j + k))` (`switchingFibre_card_le`),
where `i = dim V₂`, `j = codim W₂`, `k = rank X`, and `d ≥ dim V₃ + codim W₃ + k`.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance switchingFibreFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance switchingFibreFiniteQuotW (P : Submodule K W) : Finite (W ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance switchingFibreFiniteHom (E F : Type*) [AddCommGroup E] [Module K E]
    [Finite E] [AddCommGroup F] [Module K F] [Finite F] : Finite (E →ₗ[K] F) :=
  Finite.of_injective (fun f : E →ₗ[K] F => (f : E → F)) DFunLike.coe_injective
local instance switchingFibreFiniteSubmoduleV : Finite (Submodule K V) :=
  Finite.of_injective (fun P : Submodule K V => (P : Set V)) SetLike.coe_injective
local instance switchingFibreFiniteSubmoduleW : Finite (Submodule K W) :=
  Finite.of_injective (fun P : Submodule K W => (P : Set W)) SetLike.coe_injective
local instance switchingFibreFintypeSubmoduleV : Fintype (Submodule K V) :=
  Fintype.ofFinite _
local instance switchingFibreFintypeSubmoduleW : Fintype (Submodule K W) :=
  Fintype.ofFinite _

/-- The fibre over `Y : W₃ →ₗ[K] (V ⧸ V₃)`: triples `(V₂, W₂, X)` with `V₂ ≤ V₃` of dimension `i`,
`W₂ ≥ W₃` of codimension `j`, and `X : W₂ →ₗ[K] (V ⧸ V₂)` of rank `k` whose image meets
`V₃ / V₂` trivially, whose kernel together with `W₃` spans `W₂`, and which induces `Y` on
`W₃ → V ⧸ V₃`. -/
def switchingFibre (V₃ : Submodule K V) (W₃ : Submodule K W)
    (Y : W₃ →ₗ[K] (V ⧸ V₃)) (i j k : ℕ) :=
  Σ V₂ : {P : Submodule K V // P ≤ V₃ ∧ Module.finrank K P = i},
    Σ W₂ : {P : Submodule K W // W₃ ≤ P ∧ Module.finrank K (W ⧸ P) = j},
      {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
        Module.finrank K (LinearMap.range X) = k ∧
        LinearMap.range X ⊓ V₃.map V₂.1.mkQ = ⊥ ∧
        W₃.comap W₂.1.subtype ⊔ LinearMap.ker X = ⊤ ∧
        (Submodule.factor V₂.2.1).comp
            (X.comp (Submodule.inclusion W₂.2.1)) = Y}

/-- The part of `switchingFibre` with `V₂` and `W₂` fixed: maps `X : W₂ →ₗ[K] (V ⧸ V₂)` of rank `k`
satisfying the same incidence conditions and inducing `Y`. -/
def switchingFibreX (V₃ : Submodule K V) (W₃ : Submodule K W)
    (Y : W₃ →ₗ[K] (V ⧸ V₃)) (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV₂ : V₂ ≤ V₃) (hW₂ : W₃ ≤ W₂) (k : ℕ) :=
  {X : W₂ →ₗ[K] (V ⧸ V₂) //
    Module.finrank K (LinearMap.range X) = k ∧
    LinearMap.range X ⊓ V₃.map V₂.mkQ = ⊥ ∧
    W₃.comap W₂.subtype ⊔ LinearMap.ker X = ⊤ ∧
    (Submodule.factor hV₂).comp
        (X.comp (Submodule.inclusion hW₂)) = Y}

/-- For fixed `V₂` and `W₂`, if `rank Y = k` and `dim V₃ + codim W₃ + k ≤ d`, the fibre has at
most `|K| ^ (2 d k)` elements. -/
theorem switchingFibreX_card_le
    (V₃ : Submodule K V) (W₃ : Submodule K W)
    (Y : W₃ →ₗ[K] (V ⧸ V₃)) (V₂ : Submodule K V) (W₂ : Submodule K W)
    (i j k d : ℕ) (hV₂ : V₂ ≤ V₃) (hW₂ : W₃ ≤ W₂)
    (hV₂dim : Module.finrank K V₂ = i)
    (hW₂dim : Module.finrank K (W ⧸ W₂) = j)
    (hYdim : Module.finrank K (LinearMap.range Y) = k)
    (hsize : Module.finrank K V₃ + (Module.finrank K W -
      Module.finrank K W₃) + k ≤ d) :
    Nat.card (switchingFibreX V₃ W₃ Y V₂ W₂ hV₂ hW₂ k) ≤
      Nat.card K ^ (2 * d * k) := by
  let pi := Submodule.factor hV₂
  let U := (LinearMap.range Y).comap pi
  let inc := Submodule.inclusion hW₂
  let N := (LinearMap.ker Y).map inc
  have hXU (Z : switchingFibreX V₃ W₃ Y V₂ W₂ hV₂ hW₂ k) :
      ∀ w, Z.1 w ∈ U := by
    intro w
    have hs : W₃.comap W₂.subtype ⊔ LinearMap.ker Z.1 = ⊤ := Z.2.2.2.1
    have hwtop : w ∈ W₃.comap W₂.subtype ⊔ LinearMap.ker Z.1 := by
      rw [hs]
      trivial
    rcases Submodule.mem_sup.mp hwtop with ⟨a, ha, b, hb, hab⟩
    let a₃ : W₃ := ⟨(a : W), ha⟩
    have hrestr := LinearMap.congr_fun Z.2.2.2.2 a₃
    have hzero : Z.1 b = 0 := LinearMap.mem_ker.mp hb
    refine ⟨a₃, ?_⟩
    change Y a₃ = pi (Z.1 w)
    rw [← hab]
    rw [map_add, hzero, add_zero]
    have hinc : inc a₃ = a := by
      apply Subtype.ext
      rfl
    have hrestr' : pi (Z.1 (inc a₃)) = Y a₃ := by
      simpa [pi] using hrestr
    rw [hinc] at hrestr'
    exact hrestr'.symm
  have hNker (Z : switchingFibreX V₃ W₃ Y V₂ W₂ hV₂ hW₂ k) :
      N ≤ LinearMap.ker Z.1 := by
    rintro _ ⟨a, ha, rfl⟩
    change Z.1 (inc a) = 0
    have hrestr := LinearMap.congr_fun Z.2.2.2.2 a
    have hYa : Y a = 0 := LinearMap.mem_ker.mp ha
    have hkerpi : LinearMap.ker pi = V₃.map V₂.mkQ := by
      change LinearMap.ker (Submodule.mapQ V₂ V₃ LinearMap.id hV₂) = _
      rw [Submodule.ker_mapQ]
      simp
    have hXaV₃ : Z.1 (inc a) ∈ V₃.map V₂.mkQ := by
      have hp : pi (Z.1 (inc a)) = 0 := by
        simpa [pi, inc] using hrestr.trans hYa
      have hp' : Z.1 (inc a) ∈ LinearMap.ker pi := LinearMap.mem_ker.mpr hp
      simpa [hkerpi] using hp'
    have hXaV₂ : Z.1 (inc a) ∈ (⊥ : Submodule K (V ⧸ V₂)) := by
      have hmem : Z.1 (inc a) ∈ LinearMap.range Z.1 := ⟨inc a, rfl⟩
      have hz : Z.1 (inc a) ∈ LinearMap.range Z.1 ⊓ V₃.map V₂.mkQ := ⟨hmem, hXaV₃⟩
      simpa only [Z.2.2.1] using hz
    exact hXaV₂
  have hRU (Z : switchingFibreX V₃ W₃ Y V₂ W₂ hV₂ hW₂ k) :
      LinearMap.range Z.1 ≤ U := by
    rintro _ ⟨w, rfl⟩
    exact hXU Z w
  have hNdim : Module.finrank K N = Module.finrank K (LinearMap.ker Y) := by
    have hmap : Submodule.map W₂.subtype N =
        Submodule.map W₃.subtype (LinearMap.ker Y) := by
      dsimp [N]
      ext w
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨inc b, ⟨b, hb, rfl⟩, rfl⟩
    calc
      Module.finrank K N = Module.finrank K (Submodule.map W₂.subtype N) :=
        (Submodule.finrank_map_subtype_eq W₂ N).symm
      _ = Module.finrank K (Submodule.map W₃.subtype (LinearMap.ker Y)) :=
        congrArg (fun P : Submodule K W => Module.finrank K P) hmap
      _ = Module.finrank K (LinearMap.ker Y) :=
        Submodule.finrank_map_subtype_eq W₃ (LinearMap.ker Y)
  let G : U →ₗ[K] (LinearMap.range Y) :=
    LinearMap.codRestrict (LinearMap.range Y) (pi.comp U.subtype) (fun u => u.property)
  have hGsurj : LinearMap.range G = ⊤ := by
    apply top_unique
    rintro y -
    rcases y with ⟨y, hy⟩
    rcases hy with ⟨a, rfl⟩
    let v : V := Quotient.out (Y a)
    have hv : V₃.mkQ v = Y a := Quotient.out_eq (Y a)
    have hu : pi (V₂.mkQ v) ∈ LinearMap.range Y := by
      refine ⟨a, ?_⟩
      simpa [pi] using hv.symm
    let u : U := ⟨V₂.mkQ v, hu⟩
    refine ⟨u, ?_⟩
    apply Subtype.ext
    change pi (V₂.mkQ v) = Y a
    simpa [pi] using hv
  have hkerpi : LinearMap.ker pi = V₃.map V₂.mkQ := by
    change LinearMap.ker (Submodule.mapQ V₂ V₃ LinearMap.id hV₂) = _
    rw [Submodule.ker_mapQ]
    simp
  have hGker : Module.finrank K (LinearMap.ker G) =
      Module.finrank K (V₃.map V₂.mkQ) := by
    have hmap : Submodule.map U.subtype (LinearMap.ker G) = LinearMap.ker pi := by
      apply le_antisymm
      · rintro _ ⟨u, hu, rfl⟩
        exact LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hu))
      · intro q hq
        have hqu : q ∈ U := by
          change pi q ∈ LinearMap.range Y
          rw [LinearMap.mem_ker.mp hq]
          exact (LinearMap.range Y).zero_mem
        refine ⟨⟨q, hqu⟩, ?_, rfl⟩
        exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hq))
    calc
      Module.finrank K (LinearMap.ker G) =
          Module.finrank K (Submodule.map U.subtype (LinearMap.ker G)) :=
        (Submodule.finrank_map_subtype_eq U (LinearMap.ker G)).symm
      _ = Module.finrank K (LinearMap.ker pi) :=
        congrArg (fun P : Submodule K (V ⧸ V₂) => Module.finrank K P) hmap
      _ = Module.finrank K (V₃.map V₂.mkQ) :=
        congrArg (fun P : Submodule K (V ⧸ V₂) => Module.finrank K P) hkerpi
  let enc : switchingFibreX V₃ W₃ Y V₂ W₂ hV₂ hW₂ k →
      {A : (W₂ ⧸ N) →ₗ[K] U // Module.finrank K (LinearMap.range A) = k} :=
    fun Z => ⟨N.liftQ (LinearMap.codRestrict U Z.1 (hXU Z)) (by
      intro w hw
      exact LinearMap.mem_ker.mpr (by
        exact Subtype.ext (LinearMap.mem_ker.mp (hNker Z hw)))), by
        rw [Submodule.range_liftQ, LinearMap.range_codRestrict]
        exact (Submodule.comapSubtypeEquivOfLe (hRU Z)).finrank_eq.trans Z.2.1⟩
  have henc : Function.Injective enc := by
    intro A B h
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    have hh := congrArg
      (fun f : {A : (W₂ ⧸ N) →ₗ[K] U // Module.finrank K (LinearMap.range A) = k} =>
        (f.1 (N.mkQ w) : V ⧸ V₂)) h
    simpa [enc, Submodule.liftQ_mkQ] using hh
  have hcard := Nat.card_le_card_of_injective enc henc
  calc
    Nat.card (switchingFibreX V₃ W₃ Y V₂ W₂ hV₂ hW₂ k) ≤
        Nat.card {A : (W₂ ⧸ N) →ₗ[K] U //
          Module.finrank K (LinearMap.range A) = k} := hcard
    _ ≤ Nat.card K ^ ((Module.finrank K (W₂ ⧸ N) + Module.finrank K U) * k) :=
      linearMap_rank_card_le (W₂ ⧸ N) U k
    _ ≤ Nat.card K ^ (2 * d * k) := by
      gcongr
      · exact Nat.one_le_iff_ne_zero.mpr
          ((Nat.card_ne_zero).mpr ⟨inferInstance, inferInstance⟩)
      · have hqN := Submodule.finrank_quotient_add_finrank N
        have hqW₂ := Submodule.finrank_quotient_add_finrank W₂
        have hY := LinearMap.finrank_range_add_finrank_ker Y
        have hL := LinearMap.finrank_range_add_finrank_ker
          (V₂.mkQ.comp V₃.subtype)
        rw [LinearMap.range_comp, Submodule.range_subtype,
          LinearMap.ker_comp, Submodule.ker_mkQ] at hL
        have hLcomap : Module.finrank K (V₂.comap V₃.subtype) =
            Module.finrank K V₂ :=
          (Submodule.comapSubtypeEquivOfLe hV₂).finrank_eq
        rw [hLcomap] at hL
        have hG := LinearMap.finrank_range_add_finrank_ker G
        rw [hGsurj, finrank_top] at hG
        omega

/-- Every map in the fibre over `Y` has the same rank as `Y`. -/
theorem switchingFibreX_rank_eq
    (V₃ : Submodule K V) (W₃ : Submodule K W)
    (Y : W₃ →ₗ[K] (V ⧸ V₃)) (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV₂ : V₂ ≤ V₃) (hW₂ : W₃ ≤ W₂) (k : ℕ)
    (Z : switchingFibreX V₃ W₃ Y V₂ W₂ hV₂ hW₂ k) :
    Module.finrank K (LinearMap.range Y) =
      Module.finrank K (LinearMap.range Z.1) := by
  let inc := Submodule.inclusion hW₂
  let A := W₃.comap W₂.subtype
  let N := (LinearMap.ker Y).map inc
  have hNdim : Module.finrank K N = Module.finrank K (LinearMap.ker Y) := by
    have hmap : Submodule.map W₂.subtype N =
        Submodule.map W₃.subtype (LinearMap.ker Y) := by
      dsimp [N]
      ext w
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨inc b, ⟨b, hb, rfl⟩, rfl⟩
    calc
      Module.finrank K N = Module.finrank K (Submodule.map W₂.subtype N) :=
        (Submodule.finrank_map_subtype_eq W₂ N).symm
      _ = Module.finrank K (Submodule.map W₃.subtype (LinearMap.ker Y)) :=
        congrArg (fun P : Submodule K W => Module.finrank K P) hmap
      _ = Module.finrank K (LinearMap.ker Y) :=
        Submodule.finrank_map_subtype_eq W₃ (LinearMap.ker Y)
  have hkerpi : LinearMap.ker (Submodule.factor hV₂) =
      V₃.map V₂.mkQ := by
    change LinearMap.ker (Submodule.mapQ V₂ V₃ LinearMap.id hV₂) = _
    rw [Submodule.ker_mapQ]
    simp
  have hNker : N ≤ LinearMap.ker Z.1 := by
    rintro _ ⟨a, ha, rfl⟩
    change Z.1 (inc a) = 0
    have hrestr := LinearMap.congr_fun Z.2.2.2.2 a
    have hYa : Y a = 0 := LinearMap.mem_ker.mp ha
    have hp : (Submodule.factor hV₂) (Z.1 (inc a)) = 0 := by
      simpa using hrestr.trans hYa
    have hmem : Z.1 (inc a) ∈ V₃.map V₂.mkQ := by
      simpa only [hkerpi] using (LinearMap.mem_ker.mpr hp)
    have hz : Z.1 (inc a) ∈ LinearMap.range Z.1 ⊓ V₃.map V₂.mkQ :=
      ⟨⟨inc a, rfl⟩, hmem⟩
    simpa only [Z.2.2.1, Submodule.mem_bot] using hz
  have hinter : A ⊓ LinearMap.ker Z.1 = N := by
    apply le_antisymm
    · rintro w ⟨hwa, hwk⟩
      let a : W₃ := ⟨(w : W), hwa⟩
      have hrestr := LinearMap.congr_fun Z.2.2.2.2 a
      have hinc : inc a = w := by
        apply Subtype.ext
        rfl
      have hzero : Z.1 (inc a) = 0 := by simpa [hinc] using hwk
      have hYa : Y a = 0 := by
        have : (Submodule.factor hV₂) (Z.1 (inc a)) = Y a := by
          simpa using hrestr
        rw [hzero, map_zero] at this
        exact this.symm
      exact ⟨a, hYa, hinc.symm⟩
    · intro w hw
      exact ⟨by
        rcases hw with ⟨a, ha, rfl⟩
        exact a.property, hNker hw⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq A (LinearMap.ker Z.1)
  rw [Z.2.2.2.1, finrank_top, hinter, hNdim] at hsup
  have hAdim : Module.finrank K A = Module.finrank K W₃ := by
    exact (Submodule.comapSubtypeEquivOfLe hW₂).finrank_eq
  have hZ := LinearMap.finrank_range_add_finrank_ker Z.1
  have hY := LinearMap.finrank_range_add_finrank_ker Y
  rw [hAdim] at hsup
  omega

/-- The fibre over `Y` has at most `|K| ^ (3 d (i + j + k))` elements, provided
`dim V₃ + codim W₃ + k ≤ d`. -/
theorem switchingFibre_card_le
    (V₃ : Submodule K V) (W₃ : Submodule K W)
    (Y : W₃ →ₗ[K] (V ⧸ V₃)) (i j k d : ℕ)
    (hsize : Module.finrank K V₃ + (Module.finrank K W - Module.finrank K W₃) + k ≤ d) :
    Nat.card (switchingFibre V₃ W₃ Y i j k) ≤
      Nat.card K ^ (3 * d * (i + j + k)) := by
  classical
  let VI := {P : Submodule K V // P ≤ V₃ ∧ Module.finrank K P = i}
  let WI := {P : Submodule K W // W₃ ≤ P ∧
    Module.finrank K (W ⧸ P) = j}
  letI : Fintype VI := Fintype.ofFinite _
  letI : Fintype WI := Fintype.ofFinite _
  let encV : VI → {P : Submodule K V₃ // Module.finrank K P = i} := fun z =>
    ⟨z.1.comap V₃.subtype, by
      rw [(Submodule.comapSubtypeEquivOfLe z.2.1).finrank_eq]
      exact z.2.2⟩
  have hinjV : Function.Injective encV := by
    intro a b h
    apply Subtype.ext
    have hmap : Submodule.map V₃.subtype
        (a.1.comap V₃.subtype) = Submodule.map V₃.subtype
          (b.1.comap V₃.subtype) := congrArg (Submodule.map V₃.subtype)
            (congrArg Subtype.val h)
    rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype] at hmap
    rw [inf_eq_right.mpr a.2.1, inf_eq_right.mpr b.2.1] at hmap
    exact hmap
  have hVcard : Nat.card VI ≤ Nat.card K ^
      (Module.finrank K V₃ * i) := by
    have hcard := Nat.card_le_card_of_injective encV hinjV
    calc
      Nat.card VI ≤ Nat.card {P : Submodule K V₃ // Module.finrank K P = i} := hcard
      _ ≤ Nat.card K ^ (Module.finrank K V₃ * i) :=
        submodule_finrank_card_le (K := K) (E := V₃) i
  let encW : WI →
      {P : Submodule K (W ⧸ W₃) //
        Module.finrank K ((W ⧸ W₃) ⧸ P) = j} := fun z =>
    ⟨z.1.map W₃.mkQ, by
      let L := W₃.mkQ.comp z.1.subtype
      have hLrange : LinearMap.range L = z.1.map W₃.mkQ := by
        change LinearMap.range (W₃.mkQ.comp z.1.subtype) = z.1.map W₃.mkQ
        rw [LinearMap.range_comp, Submodule.range_subtype]
      have hLker : LinearMap.ker L = W₃.comap z.1.subtype := by
        change LinearMap.ker (W₃.mkQ.comp z.1.subtype) =
          W₃.comap z.1.subtype
        rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      have hLrank := LinearMap.finrank_range_add_finrank_ker L
      rw [hLrange, hLker] at hLrank
      have hcomap : Module.finrank K (W₃.comap z.1.subtype) =
          Module.finrank K W₃ := by
        exact (Submodule.comapSubtypeEquivOfLe z.2.1).finrank_eq
      rw [hcomap] at hLrank
      have hquotP := Submodule.finrank_quotient_add_finrank (z.1.map W₃.mkQ)
      have hquot3 := Submodule.finrank_quotient_add_finrank W₃
      have hquot2 := Submodule.finrank_quotient_add_finrank z.1
      omega⟩
  have hinjW : Function.Injective encW := by
    intro a b h
    apply Subtype.ext
    have hmap : Submodule.comap W₃.mkQ (a.1.map W₃.mkQ) =
        Submodule.comap W₃.mkQ (b.1.map W₃.mkQ) :=
      congrArg (Submodule.comap W₃.mkQ) (congrArg Subtype.val h)
    rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ] at hmap
    rw [sup_eq_right.mpr a.2.1, sup_eq_right.mpr b.2.1] at hmap
    exact hmap
  have hWcard : Nat.card WI ≤ Nat.card K ^
      ((Module.finrank K W - Module.finrank K W₃) * j) := by
    have hcard := Nat.card_le_card_of_injective encW hinjW
    calc
      Nat.card WI ≤ Nat.card {P : Submodule K (W ⧸ W₃) //
          Module.finrank K ((W ⧸ W₃) ⧸ P) = j} := hcard
      _ ≤ Nat.card K ^ (Module.finrank K (W ⧸ W₃) * j) :=
        quotient_finrank_card_le (K := K) (E := W ⧸ W₃) j
      _ = Nat.card K ^ ((Module.finrank K W - Module.finrank K W₃) * j) := by
        congr 2
        have hquot3 := Submodule.finrank_quotient_add_finrank W₃
        have hW₃le : Module.finrank K W₃ ≤ Module.finrank K W :=
          Submodule.finrank_le W₃
        omega
  let S := switchingFibre V₃ W₃ Y i j k
  let finiteX (zV : VI) (zW : WI) : Finite
      (switchingFibreX V₃ W₃ Y zV.1 zW.1 zV.2.1 zW.2.1 k) :=
    Finite.of_injective (fun X => (X.1 : zW.1 →ₗ[K] (V ⧸ zV.1)))
      (fun _ _ h => Subtype.ext h)
  letI : ∀ (zV : VI) (zW : WI), Finite
      (switchingFibreX V₃ W₃ Y zV.1 zW.1 zV.2.1 zW.2.1 k) := finiteX
  have hsum : Nat.card S = ∑ zV : VI, ∑ zW : WI,
      Nat.card (switchingFibreX V₃ W₃ Y zV.1 zW.1 zV.2.1 zW.2.1 k) := by
    rw [show S = Sigma (fun zV : VI => Sigma (fun zW : WI =>
      switchingFibreX V₃ W₃ Y zV.1 zW.1 zV.2.1 zW.2.1 k)) by rfl]
    rw [Nat.card_sigma]
    congr 1
    funext zV
    rw [Nat.card_sigma]
  have hpair (zV : VI) (zW : WI) :
      Nat.card (switchingFibreX V₃ W₃ Y zV.1 zW.1 zV.2.1 zW.2.1 k) ≤
        Nat.card K ^ (2 * d * k) :=
    by
      by_cases hYdim : (Module.finrank K (LinearMap.range Y) = k)
      · exact switchingFibreX_card_le V₃ W₃ Y zV.1 zW.1 i j k d
          zV.2.1 zW.2.1 zV.2.2 zW.2.2 hYdim hsize
      · letI : IsEmpty (switchingFibreX V₃ W₃ Y zV.1 zW.1
            zV.2.1 zW.2.1 k) := ⟨fun Z => hYdim
              ((switchingFibreX_rank_eq V₃ W₃ Y zV.1 zW.1
                zV.2.1 zW.2.1 k Z).trans Z.2.1)⟩
        simp
  calc
    Nat.card (switchingFibre V₃ W₃ Y i j k) = Nat.card S := by rfl
    _ = ∑ zV : VI, ∑ zW : WI,
        Nat.card (switchingFibreX V₃ W₃ Y zV.1 zW.1 zV.2.1 zW.2.1 k) := hsum
    _ ≤ ∑ _zV : VI, ∑ _zW : WI, Nat.card K ^ (2 * d * k) := by
      apply Finset.sum_le_sum
      intro zV hzV
      apply Finset.sum_le_sum
      intro zW hzW
      exact hpair zV zW
    _ = Nat.card VI * Nat.card WI * Nat.card K ^ (2 * d * k) := by
      simp [Nat.card_eq_fintype_card]
      ring
    _ ≤ Nat.card K ^ (3 * d * (i + j + k)) := by
      have hq := Nat.card_ne_zero (α := K)
      have hVdim : Module.finrank K V₃ ≤ d := by
        have hW₃le : Module.finrank K W₃ ≤ Module.finrank K W :=
          Submodule.finrank_le W₃
        omega
      have hWcodim : Module.finrank K W - Module.finrank K W₃ ≤ d := by
        omega
      have hbase : 1 ≤ Nat.card K :=
        Nat.one_le_iff_ne_zero.mpr (hq.mpr ⟨inferInstance, inferInstance⟩)
      have hexp : (Module.finrank K V₃ * i +
          (Module.finrank K W - Module.finrank K W₃) * j) + 2 * d * k ≤
            3 * d * (i + j + k) := by
        nlinarith
      have hprod : Nat.card VI * Nat.card WI * Nat.card K ^ (2 * d * k) ≤
          Nat.card K ^ (Module.finrank K V₃ * i +
            (Module.finrank K W - Module.finrank K W₃) * j + 2 * d * k) := by
        calc
          Nat.card VI * Nat.card WI * Nat.card K ^ (2 * d * k) ≤
              Nat.card K ^ (Module.finrank K V₃ * i) * Nat.card WI *
                Nat.card K ^ (2 * d * k) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hVcard)
          _ ≤ Nat.card K ^ (Module.finrank K V₃ * i) *
              Nat.card K ^ ((Module.finrank K W - Module.finrank K W₃) * j) *
                Nat.card K ^ (2 * d * k) := by
            exact Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ hWcard)
          _ = _ := by
            rw [← pow_add, ← pow_add]
      exact hprod.trans (Nat.pow_le_pow_right hbase hexp)

end Grassmann.EKL
