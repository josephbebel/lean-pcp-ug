import UniqueGames.DKKMS.Soundness.Players
import UniqueGames.DKKMS.TestSide.TrivialMeet

/-!
# Shears, and the per-class agreement bound of the test-side lemma

Step (b) of `maximal_respects_sideCondition` (the test-side lemma of Section 3.5 of DKKMS)
compares, inside a class `Y = L + H'`, the window members on which `g` agrees with the invariance
function against *all* window members of the class.  Both sides are counts of **complements** of
`H'` in `Y` containing `Q` — not of all `ℓ`-spaces — and estimating them through `grCard` would
lose the Gaussian-binomial constant `∏_j (1 - 2^{-j})^{-1} ≈ 3.46`, giving `3.46·2^{q-ℓ}` where
the paper claims `2^{q-ℓ}`.

This file instead uses an injection, which gets the constant exactly and never counts complements
at all.  Fix `v ∈ H' \ K`, where `K = ker(g|_Y - f)` is the agreement hyperplane.  For a
functional `ψ` vanishing on `Q` and at `v`, the **shear**

    shear v ψ : x ↦ x + ψ(x)·v

is an involution of `V` (characteristic two), fixes `Q` pointwise, and preserves `H'` setwise.
It therefore carries a window member of the class disjoint from `H'` to another one — and, because
`v ∉ K`, distinct pairs `(L, ψ|_L)` with `L ≤ K` give distinct images.  So the agreeing members
inject into the whole class with multiplicity `|{ψ}| / |{ψ vanishing on L}| = 2^{ℓ-q}`, which is
the paper's bound with no constant lost.

The parameter space is `annih (Q ⊔ ⟨v⟩)` from `UniqueGames.DKKMS.Soundness.Players`, whose
dimension is given by `finrank_annih_add`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]

/-! ## Characteristic two -/

/-- Every element of an `F₂`-module is its own negative. -/
theorem add_self_eq_zero_F2 {W : Type*} [AddCommGroup W] [Module F2 W] (w : W) : w + w = 0 := by
  have h : ((2 : ℕ) : F2) • w = (2 : ℕ) • w := Nat.cast_smul_eq_nsmul F2 2 w
  have h2 : ((2 : ℕ) : F2) = 0 := by decide
  rw [h2, zero_smul, two_nsmul] at h
  exact h.symm

/-- In characteristic two, `a + b = 0` says `a = b`. -/
theorem eq_of_add_eq_zero_F2 {W : Type*} [AddCommGroup W] [Module F2 W] {a b : W}
    (h : a + b = 0) : a = b := by
  have h2 := congrArg (fun y => y + b) h
  simpa [add_assoc, add_self_eq_zero_F2] using h2

/-! ## The shear -/

/-- **The shear along `v` with slope `ψ`**, `x ↦ x + ψ(x)·v`. -/
def shear (v : V) (ψ : V →ₗ[F2] F2) : V →ₗ[F2] V :=
  LinearMap.id + (LinearMap.toSpanSingleton F2 V v).comp ψ

omit [Finite V] [Module.Finite F2 V] in
@[simp] theorem shear_apply (v : V) (ψ : V →ₗ[F2] F2) (x : V) :
    shear v ψ x = x + ψ x • v := rfl

omit [Finite V] [Module.Finite F2 V] in
/-- **A shear along a vector its slope kills is an involution.**  This is where characteristic
two is used: the second application adds `ψ(x)·v` a second time. -/
theorem shear_shear {v : V} {ψ : V →ₗ[F2] F2} (hv : ψ v = 0) (x : V) :
    shear v ψ (shear v ψ x) = x := by
  have hψ : ψ (shear v ψ x) = ψ x := by
    rw [shear_apply, map_add, LinearMap.map_smul, hv, smul_zero, add_zero]
  rw [shear_apply, hψ, shear_apply, add_assoc, add_self_eq_zero_F2, add_zero]

omit [Finite V] [Module.Finite F2 V] in
theorem shear_involutive {v : V} {ψ : V →ₗ[F2] F2} (hv : ψ v = 0) :
    Function.Involutive (shear v ψ) := shear_shear hv

omit [Finite V] [Module.Finite F2 V] in
theorem shear_bijective {v : V} {ψ : V →ₗ[F2] F2} (hv : ψ v = 0) :
    Function.Bijective (shear v ψ) := (shear_involutive hv).bijective

omit [Finite V] [Module.Finite F2 V] in
theorem shear_injective {v : V} {ψ : V →ₗ[F2] F2} (hv : ψ v = 0) :
    Function.Injective (shear v ψ) := (shear_bijective hv).1

/-- The shear as a linear equivalence, for transporting dimensions. -/
def shearEquiv {v : V} {ψ : V →ₗ[F2] F2} (hv : ψ v = 0) : V ≃ₗ[F2] V :=
  LinearEquiv.ofBijective (shear v ψ) (shear_bijective hv)

omit [Finite V] [Module.Finite F2 V] in
@[simp] theorem shearEquiv_apply {v : V} {ψ : V →ₗ[F2] F2} (hv : ψ v = 0) (x : V) :
    shearEquiv hv x = x + ψ x • v := rfl

/-! ## What a shear does to subspaces -/

omit [Finite V] [Module.Finite F2 V] in
/-- **A shear fixes every subspace its slope annihilates, pointwise.** -/
theorem shear_eq_self_of_mem {v : V} {ψ : V →ₗ[F2] F2} {S : Submodule F2 V}
    (hψ : ψ ∈ annih S) {x : V} (hx : x ∈ S) : shear v ψ x = x := by
  rw [shear_apply, mem_annih.1 hψ x hx, zero_smul, add_zero]

omit [Finite V] [Module.Finite F2 V] in
/-- A subspace annihilated by the slope is carried onto itself. -/
theorem le_map_shear_of_annih {v : V} {ψ : V →ₗ[F2] F2} {Q L : Submodule F2 V}
    (hψ : ψ ∈ annih Q) (hQL : Q ≤ L) : Q ≤ L.map (shear v ψ) := by
  intro x hx
  exact ⟨x, hQL hx, shear_eq_self_of_mem hψ hx⟩

omit [Finite V] [Module.Finite F2 V] in
/-- **A shear along `v ∈ H` preserves `H`.** -/
theorem map_shear_le_of_mem {v : V} {ψ : V →ₗ[F2] F2} {H : Submodule F2 V} (hv : v ∈ H) :
    H.map (shear v ψ) ≤ H := by
  rintro _ ⟨x, hx, rfl⟩
  rw [shear_apply]
  exact H.add_mem hx (H.smul_mem _ hv)

omit [Finite V] [Module.Finite F2 V] in
/-- **A shear along `v ∈ H` preserves disjointness from `H`.**  The involution carries a witness
back into `H`, where the original disjointness applies. -/
theorem map_shear_inf_eq_bot {v : V} {ψ : V →ₗ[F2] F2} (hvψ : ψ v = 0) {H L : Submodule F2 V}
    (hv : v ∈ H) (hL : L ⊓ H = ⊥) : L.map (shear v ψ) ⊓ H = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro y ⟨⟨x, hx, rfl⟩, hyH⟩
  have hxH : x ∈ H := by
    have : shear v ψ (shear v ψ x) ∈ H.map (shear v ψ) := ⟨_, hyH, rfl⟩
    rw [shear_shear hvψ] at this
    exact map_shear_le_of_mem hv this
  have hx0 : x = 0 := by
    have : x ∈ (L ⊓ H : Submodule F2 V) := Submodule.mem_inf.2 ⟨hx, hxH⟩
    rw [hL] at this
    exact this
  rw [hx0, map_zero]

omit [Finite V] [Module.Finite F2 V] in
/-- **A shear preserves dimension.** -/
theorem finrank_map_shear {v : V} {ψ : V →ₗ[F2] F2} (hv : ψ v = 0) (L : Submodule F2 V) :
    Module.finrank F2 (L.map (shear v ψ)) = Module.finrank F2 L :=
  (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (shear v ψ) (shear_injective hv) L)).symm

/-! ## Distinct shears of distinct members are distinct

This is the step that uses `v ∉ K`: two window members below `K` differ from their shears by
an element of `⟨v⟩`, which meets `K` only in `0`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- **The shear is determined on a subspace below `K` by its image.** -/
theorem eq_of_map_shear_eq {v : V} {ψ ψ' : V →ₗ[F2] F2} {K L L' : Submodule F2 V}
    (hvK : v ∉ K) (hLK : L ≤ K) (hLK' : L' ≤ K)
    (h : L.map (shear v ψ) = L'.map (shear v ψ')) :
    L = L' ∧ ∀ x ∈ L, ψ x = ψ' x := by
  have key : ∀ {A B : Submodule F2 V} {φ φ' : V →ₗ[F2] F2}, A ≤ K → B ≤ K →
      A.map (shear v φ) ≤ B.map (shear v φ') → ∀ x ∈ A, x ∈ B ∧ φ x = φ' x := by
    intro A B φ φ' hA hB hsub x hx
    obtain ⟨x', hx', hxx⟩ := hsub ⟨x, hx, rfl⟩
    rw [shear_apply, shear_apply] at hxx
    -- `x + x' ∈ ⟨v⟩ ⊓ K`, and `v ∉ K`
    have hzero : (x + x') + (φ x • v + φ' x' • v) = 0 := by
      have hself : (x' + φ' x' • v) + (x + φ x • v) = 0 := by
        rw [hxx]
        exact add_self_eq_zero_F2 _
      rw [← hself]
      abel
    have hdiff : x + x' = (φ x + φ' x') • v := by
      rw [add_smul]
      exact eq_of_add_eq_zero_F2 hzero
    have hmemK : x + x' ∈ K := K.add_mem (hA hx) (hB hx')
    have hcoef : (φ x + φ' x' : F2) = 0 := by
      rcases (by decide : ∀ t : F2, t = 0 ∨ t = 1) (φ x + φ' x') with h0 | h1
      · exact h0
      · rw [h1, one_smul] at hdiff
        exact absurd (hdiff ▸ hmemK) hvK
    have hxx' : x = x' :=
      eq_of_add_eq_zero_F2 (by rw [hdiff, hcoef, zero_smul])
    refine ⟨hxx' ▸ hx', ?_⟩
    rw [hxx'] at hcoef ⊢
    exact eq_of_add_eq_zero_F2 hcoef
  refine ⟨le_antisymm ?_ ?_, fun x hx => (key hLK hLK' (le_of_eq h) x hx).2⟩
  · exact fun x hx => (key hLK hLK' (le_of_eq h) x hx).1
  · exact fun x hx => (key hLK' hLK (le_of_eq h.symm) x hx).1

/-! ## The shear orbit of a class member

Everything the counting below needs about a single member: its shears stay in the class, and two
slopes give the same shear exactly when they agree on it.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- A shear along `v ∈ Y` keeps subspaces of `Y` inside `Y`. -/
theorem map_shear_le {v : V} {ψ : V →ₗ[F2] F2} {Y L : Submodule F2 V} (hv : v ∈ Y)
    (hL : L ≤ Y) : L.map (shear v ψ) ≤ Y := by
  rintro _ ⟨x, hx, rfl⟩
  rw [shear_apply]
  exact Y.add_mem (hL hx) (Y.smul_mem _ hv)

omit [Finite V] [Module.Finite F2 V] in
/-- **Two slopes shear a subspace the same way exactly when they agree on it.**

The forward direction is `eq_of_map_shear_eq` at `K = L`, which is legitimate precisely because
a class member disjoint from `H'` does not contain `v`. -/
theorem map_shear_eq_iff {v : V} {ψ ψ' : V →ₗ[F2] F2} {L : Submodule F2 V} (hvL : v ∉ L) :
    L.map (shear v ψ) = L.map (shear v ψ') ↔ ∀ x ∈ L, ψ x = ψ' x := by
  constructor
  · intro h
    exact (eq_of_map_shear_eq (K := L) hvL le_rfl le_rfl h).2
  · intro h
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [shear_apply, shear_apply, h x hx]⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [shear_apply, shear_apply, h x hx]⟩

omit [Finite V] [Module.Finite F2 V] in
/-- **The slopes that fix a member are those vanishing on it.**  With `Q ≤ L` and `v ∉ L`, the
subspace `(Q ⊔ ⟨v⟩) ⊓ L` collapses to `Q`, which is what makes the orbit `2^{ℓ-q}` and not
smaller. -/
theorem sup_span_singleton_inf_eq {v : V} {Q L : Submodule F2 V} (hQL : Q ≤ L) (hvL : v ∉ L) :
    (Q ⊔ Submodule.span F2 {v}) ⊓ L = Q := by
  refine le_antisymm ?_ (le_inf le_sup_left hQL)
  rintro x ⟨hxs, hxL⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxs
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
  -- `t • v ∈ L`, and `v ∉ L`, so `t = 0`
  have hbL : t • v ∈ L := by
    have : (a + t • v) + a ∈ L := L.add_mem hxL (hQL ha)
    rwa [add_comm a (t • v), add_assoc, add_self_eq_zero_F2, add_zero] at this
  have ht : t = 0 := by
    rcases (by decide : ∀ t : F2, t = 0 ∨ t = 1) t with h0 | h1
    · exact h0
    · rw [h1, one_smul] at hbL
      exact absurd hbL hvL
  rw [ht, zero_smul, add_zero]
  exact ha

omit [Finite V] [Module.Finite F2 V] in
/-- **A shear carries a class member to a class member.**  All four defining conditions at once:
it stays inside `Y`, keeps `Q`, keeps its dimension, and stays disjoint from `H`. -/
theorem map_shear_mem_class {v : V} {ψ : V →ₗ[F2] F2} (hvψ : ψ v = 0)
    {Q H Y L : Submodule F2 V} (hψQ : ψ ∈ annih Q) (hvH : v ∈ H) (hvY : v ∈ Y)
    (hQL : Q ≤ L) (hLY : L ≤ Y) (hLH : L ⊓ H = ⊥) :
    Q ≤ L.map (shear v ψ) ∧ L.map (shear v ψ) ≤ Y ∧
      Module.finrank F2 (L.map (shear v ψ)) = Module.finrank F2 L ∧
      L.map (shear v ψ) ⊓ H = ⊥ :=
  ⟨le_map_shear_of_annih hψQ hQL, map_shear_le hvY hLY, finrank_map_shear hvψ L,
    map_shear_inf_eq_bot hvψ hvH hLH⟩

/-! ## The orbit, counted

`map_shear_eq_iff` says the shear map and the restriction map have the same fibres.  A map's image
size depends only on its fibres, so the orbit has as many members as there are restrictions, a
count given by `finrank_range_annihRes_add`.
-/

/-- **Two maps with the same fibres have images of the same size.**  Both images biject with the
image of the pair map. -/
theorem card_image_eq_card_image_of_fibre {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) :
    (s.image f).card = (s.image g).card := by
  classical
  have h1 : (s.image fun a => (f a, g a)).image Prod.fst = s.image f := by
    rw [Finset.image_image]; rfl
  have h2 : (s.image fun a => (f a, g a)).image Prod.snd = s.image g := by
    rw [Finset.image_image]; rfl
  have hkey : ∀ a ∈ s, ∀ b ∈ s, (f a, g a) = (f b, g b) ↔ (f a = f b ∨ g a = g b) := by
    intro a ha b hb
    constructor
    · intro hp; exact Or.inl (congrArg Prod.fst hp)
    · rintro (hp | hp)
      · exact Prod.ext hp ((h a ha b hb).1 hp)
      · exact Prod.ext ((h a ha b hb).2 hp) hp
  have hinj1 : Set.InjOn Prod.fst ((s.image fun a => (f a, g a) : Finset (β × γ)) : Set (β × γ)) := by
    intro p hp qq hq hpq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp hq
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, rfl⟩ := hq
    exact (hkey a ha b hb).2 (Or.inl hpq)
  have hinj2 : Set.InjOn Prod.snd ((s.image fun a => (f a, g a) : Finset (β × γ)) : Set (β × γ)) := by
    intro p hp qq hq hpq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp hq
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, rfl⟩ := hq
    exact (hkey a ha b hb).2 (Or.inr hpq)
  rw [← h1, ← h2, Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]

/-- The dual is finite (`instFiniteDual`), hence so is any annihilator. -/
noncomputable instance instFintypeAnnih (W : Submodule F2 V) : Fintype ↥(annih W) :=
  Fintype.ofFinite _

open Boolean
open Classical in
/-- The shear orbit of `L` under the slopes annihilating `W`. -/
def shearOrbit (v : V) (W L : Submodule F2 V) : Finset (Submodule F2 V) :=
  Finset.univ.image fun ψ : ↥(annih W) => L.map (shear v (ψ : V →ₗ[F2] F2))

open Boolean
omit [Module.Finite F2 V] in
open Classical in
theorem mem_shearOrbit {v : V} {W L M : Submodule F2 V} :
    M ∈ shearOrbit v W L ↔ ∃ ψ ∈ annih W, L.map (shear v ψ) = M := by
  simp [shearOrbit]

open Boolean
open Classical in
/-- **The orbit has exactly `2^{ℓ-q}` members.**  Its size is the number of restrictions of the
slopes to `L`, which is `2^{dim L - dim (W ⊓ L)}`, and `W ⊓ L = Q`. -/
theorem card_shearOrbit {v : V} {Q L : Submodule F2 V} (hQL : Q ≤ L) (hvL : v ∉ L)
    (hQ : Module.finrank F2 Q = q) (hL : Module.finrank F2 L = ell) :
    (shearOrbit v (Q ⊔ Submodule.span F2 {v}) L).card = 2 ^ (ell - q) := by
  classical
  set W := Q ⊔ Submodule.span F2 {v} with hW
  -- the shear map and the restriction map have the same fibres
  have hfib : ∀ ψ : ↥(annih W), ψ ∈ (Finset.univ : Finset ↥(annih W)) →
      ∀ ψ' : ↥(annih W), ψ' ∈ (Finset.univ : Finset ↥(annih W)) →
      (L.map (shear v (ψ : V →ₗ[F2] F2)) = L.map (shear v (ψ' : V →ₗ[F2] F2))
        ↔ annihRes W L ψ = annihRes W L ψ') := by
    intro ψ _ ψ' _
    rw [map_shear_eq_iff hvL]
    constructor
    · intro hagree
      rw [annihRes_apply, annihRes_apply]
      ext x
      exact hagree (x : V) x.2
    · intro heq x hx
      have := congrArg (fun f : LocalFun L => f ⟨x, hx⟩) heq
      simpa [annihRes_apply, globalRes] using this
  have hcard := card_image_eq_card_image_of_fibre (s := (Finset.univ : Finset ↥(annih W)))
    (f := fun ψ : ↥(annih W) => L.map (shear v (ψ : V →ₗ[F2] F2)))
    (g := fun ψ : ↥(annih W) => annihRes W L ψ) hfib
  rw [shearOrbit, hcard]
  -- the image of a linear map is its range
  have hrange : (Finset.univ.image fun ψ : ↥(annih W) => annihRes W L ψ)
      = (LinearMap.range (annihRes W L) : Set (LocalFun L)).toFinset := by
    ext f
    simp [LinearMap.mem_range]
  rw [hrange, Set.toFinset_card, ← Nat.card_eq_fintype_card]
  show Nat.card ↥(LinearMap.range (annihRes W L)) = 2 ^ (ell - q)
  rw [natCard_eq_two_pow_finrank (LinearMap.range (annihRes W L))]
  congr 1
  have hsum := finrank_range_annihRes_add W L
  have hinf : (W ⊓ L : Submodule F2 V) = Q := sup_span_singleton_inf_eq hQL hvL
  rw [hinf, hQ, hL] at hsum
  omega

/-! ## Shears preserve the class

`v ∈ H`, so a shear moves a subspace only within `L ⊔ H`.  This is what lets the step-(b) count
be run **without partitioning the window by class**: orbits of members in different classes are
disjoint automatically, and only members of the same class need the hyperplane argument.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- **A shear along `v ∈ H` does not change the class.** -/
theorem map_shear_sup_eq {v : V} {ψ : V →ₗ[F2] F2} (hvψ : ψ v = 0) {H L : Submodule F2 V}
    (hv : v ∈ H) : L.map (shear v ψ) ⊔ H = L ⊔ H := by
  have hvLH : v ∈ (L ⊔ H : Submodule F2 V) := (le_sup_right : H ≤ L ⊔ H) hv
  refine le_antisymm (sup_le (map_shear_le hvLH le_sup_left) le_sup_right) (sup_le ?_ le_sup_right)
  intro x hx
  have hinv : shear v ψ (shear v ψ x) = x := shear_shear hvψ x
  have hmem : shear v ψ x ∈ L.map (shear v ψ) := ⟨x, hx, rfl⟩
  rw [← hinv, shear_apply]
  exact Submodule.add_mem _ ((le_sup_left : L.map (shear v ψ) ≤ _) hmem)
    ((le_sup_right : H ≤ _) (H.smul_mem _ hv))

/-! ## The step-(b) inequality -/

omit [Finite V] [Module.Finite F2 V] in
/-- Annihilators are antitone. -/
theorem annih_mono {S T : Submodule F2 V} (h : S ≤ T) : annih T ≤ annih S :=
  fun _ hψ => mem_annih.2 fun x hx => mem_annih.1 hψ x (h hx)

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- **Distinct members below `K` have disjoint orbits.**  This is `eq_of_map_shear_eq`, and it is
where `v ∉ K` is spent: without it the orbits overlap and the count double-counts. -/
theorem shearOrbit_disjoint {v : V} {W K L L' : Submodule F2 V} (hvK : v ∉ K)
    (hLK : L ≤ K) (hLK' : L' ≤ K) (hne : L ≠ L') :
    Disjoint (shearOrbit v W L) (shearOrbit v W L') := by
  classical
  rw [Finset.disjoint_left]
  intro M hM hM'
  obtain ⟨ψ, -, hψM⟩ := mem_shearOrbit.1 hM
  obtain ⟨ψ', -, hψM'⟩ := mem_shearOrbit.1 hM'
  exact hne (eq_of_map_shear_eq hvK hLK hLK' (hψM.trans hψM'.symm)).1

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- **The orbit stays in the class.** -/
theorem shearOrbit_subset {v : V} {Q H Y L : Submodule F2 V}
    (hvH : v ∈ H) (hvY : v ∈ Y) (hQL : Q ≤ L) (hLY : L ≤ Y) (hLH : L ⊓ H = ⊥)
    {S : Finset (Submodule F2 V)}
    (hS : ∀ M : Submodule F2 V, Q ≤ M → M ≤ Y → Module.finrank F2 M = Module.finrank F2 L →
      M ⊓ H = ⊥ → M ∈ S) :
    shearOrbit v (Q ⊔ Submodule.span F2 {v}) L ⊆ S := by
  classical
  intro M hM
  obtain ⟨ψ, hψ, rfl⟩ := mem_shearOrbit.1 hM
  have hvW : v ∈ (Q ⊔ Submodule.span F2 {v} : Submodule F2 V) :=
    (le_sup_right : Submodule.span F2 {v} ≤ Q ⊔ Submodule.span F2 {v})
      (Submodule.mem_span_singleton_self v)
  have hvψ : ψ v = 0 := mem_annih.1 hψ v hvW
  have hψQ : ψ ∈ annih Q := annih_mono le_sup_left hψ
  obtain ⟨h1, h2, h3, h4⟩ := map_shear_mem_class hvψ hψQ hvH hvY hQL hLY hLH
  exact hS _ h1 h2 h3 h4

open Boolean
open Classical in
/-- **Step (b) of the test-side lemma.**  The class members below the agreement hyperplane `K`
are a `2^{q-ℓ}` share of the class.

`T` is the agreeing part, `S` the whole class.  The three hypotheses on `T` are what a class
member below `K` supplies: it contains `Q`, misses `v` (because it misses `H'`), and has
dimension `ℓ`. -/
theorem card_mul_pow_le_of_shearOrbit {v : V} {Q K : Submodule F2 V}
    (T S : Finset (Submodule F2 V)) (hvK : v ∉ K) (hQ : Module.finrank F2 Q = q)
    (hT : ∀ L ∈ T, L ≤ K ∧ Q ≤ L ∧ v ∉ L ∧ Module.finrank F2 L = ell)
    (hclosed : ∀ L ∈ T, shearOrbit v (Q ⊔ Submodule.span F2 {v}) L ⊆ S) :
    T.card * 2 ^ (ell - q) ≤ S.card := by
  classical
  set W := Q ⊔ Submodule.span F2 {v} with hW
  have hdisj : ∀ L ∈ T, ∀ L' ∈ T, L ≠ L' →
      Disjoint (shearOrbit v W L) (shearOrbit v W L') := fun L hL L' hL' hne =>
    shearOrbit_disjoint hvK (hT L hL).1 (hT L' hL').1 hne
  have hcard : (T.biUnion fun L => shearOrbit v W L).card
      = ∑ L ∈ T, (shearOrbit v W L).card := Finset.card_biUnion hdisj
  have hterm : ∀ L ∈ T, (shearOrbit v W L).card = 2 ^ (ell - q) := by
    intro L hL
    obtain ⟨-, hQL, hvL, hdim⟩ := hT L hL
    exact card_shearOrbit hQL hvL hQ hdim
  have hsub : (T.biUnion fun L => shearOrbit v W L) ⊆ S := by
    intro M hM
    obtain ⟨L, hL, hML⟩ := Finset.mem_biUnion.1 hM
    exact hclosed L hL hML
  calc T.card * 2 ^ (ell - q) = ∑ L ∈ T, (shearOrbit v W L).card := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    _ = (T.biUnion fun L => shearOrbit v W L).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card hsub

/-! ## The step-(b) inequality, with a class-dependent hyperplane

The first half of the test-side lemma needs this form: the agreement hyperplane `K` is built from
the *class function*, so it varies from class to class.  There is no single `K`.

No class partition is needed even so.  Two orbits that meet lie in the same class
(`map_shear_sup_eq`), so their hyperplanes agree, and `eq_of_map_shear_eq` then identifies the
members.  Orbits from different classes never meet at all.
-/

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- **Distinct members have disjoint orbits, for a class-dependent hyperplane.** -/
theorem shearOrbit_disjoint_class {v : V} {W H : Submodule F2 V}
    {K : Submodule F2 V → Submodule F2 V} (hvH : v ∈ H) (hvW : v ∈ W)
    {L L' : Submodule F2 V} (hvK : v ∉ K L)
    (hKclass : L ⊔ H = L' ⊔ H → K L = K L') (hLK : L ≤ K L) (hLK' : L' ≤ K L')
    (hne : L ≠ L') :
    Disjoint (shearOrbit v W L) (shearOrbit v W L') := by
  classical
  rw [Finset.disjoint_left]
  intro M hM hM'
  obtain ⟨ψ, hψ, hψM⟩ := mem_shearOrbit.1 hM
  obtain ⟨ψ', hψ', hψM'⟩ := mem_shearOrbit.1 hM'
  -- the two orbits meet, so the classes coincide
  have h1 : L.map (shear v ψ) ⊔ H = L ⊔ H := map_shear_sup_eq (mem_annih.1 hψ v hvW) hvH
  have h2 : L'.map (shear v ψ') ⊔ H = L' ⊔ H := map_shear_sup_eq (mem_annih.1 hψ' v hvW) hvH
  have hclass : L ⊔ H = L' ⊔ H := by rw [← h1, ← h2, hψM, hψM']
  have hKeq : K L = K L' := hKclass hclass
  exact hne (eq_of_map_shear_eq hvK hLK (hKeq ▸ hLK') (hψM.trans hψM'.symm)).1

open Boolean Grassmann
open Classical in
/-- **Step (b), with a class-dependent hyperplane.**  The form the first half of the test-side
lemma needs: `K L` is built from the class function of `L`'s class, so it is constant on
classes but not globally.

`hKclass` is the only thing tying the pieces together, and it is exactly "`K` depends on `L`
only through its class". -/
theorem card_mul_pow_le_of_shearOrbit_class {v : V} {Q H : Submodule F2 V}
    (T S : Finset (Submodule F2 V)) (K : Submodule F2 V → Submodule F2 V)
    (hvH : v ∈ H) (hQ : Module.finrank F2 Q = q)
    (hvK : ∀ L ∈ T, v ∉ K L)
    (hKclass : ∀ L ∈ T, ∀ L' ∈ T, L ⊔ H = L' ⊔ H → K L = K L')
    (hTK : ∀ L ∈ T, L ≤ K L)
    (hT : ∀ L ∈ T, Q ≤ L ∧ v ∉ L ∧ Module.finrank F2 L = ell)
    (hclosed : ∀ L ∈ T, shearOrbit v (Q ⊔ Submodule.span F2 {v}) L ⊆ S) :
    T.card * 2 ^ (ell - q) ≤ S.card := by
  classical
  set W := Q ⊔ Submodule.span F2 {v} with hW
  have hvW : v ∈ W :=
    (le_sup_right : Submodule.span F2 {v} ≤ Q ⊔ Submodule.span F2 {v})
      (Submodule.mem_span_singleton_self v)
  have hdisj : ∀ L ∈ T, ∀ L' ∈ T, L ≠ L' →
      Disjoint (shearOrbit v W L) (shearOrbit v W L') := fun L hL L' hL' hne =>
    shearOrbit_disjoint_class hvH hvW (hvK L hL) (hKclass L hL L' hL') (hTK L hL) (hTK L' hL') hne
  have hcard : (T.biUnion fun L => shearOrbit v W L).card
      = ∑ L ∈ T, (shearOrbit v W L).card := Finset.card_biUnion hdisj
  have hterm : ∀ L ∈ T, (shearOrbit v W L).card = 2 ^ (ell - q) := by
    intro L hL
    obtain ⟨hQL, hvL, hdim⟩ := hT L hL
    exact card_shearOrbit hQL hvL hQ hdim
  have hsub : (T.biUnion fun L => shearOrbit v W L) ⊆ S := by
    intro M hM
    obtain ⟨L, hL, hML⟩ := Finset.mem_biUnion.1 hM
    exact hclosed L hL hML
  calc T.card * 2 ^ (ell - q) = ∑ L ∈ T, (shearOrbit v W L).card := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    _ = (T.biUnion fun L => shearOrbit v W L).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card hsub

/-! ## The same, for windows of `GrVertex`

`zoom` is a `Finset (GrVertex ell V)` — subspaces bundled with their dimension — while the
counting above works with bare submodules.  Transporting along the injective coercion is
mechanical, but `hclosed` needs a member *rebuilt* as a `GrVertex`, which is why the dimension
clause travels as part of `shearOrbit_subset`'s conclusion rather than as a side condition.
-/

omit [Finite V] [Module.Finite F2 V] in
theorem grVertex_coe_injective :
    Function.Injective (fun L : GrVertex ell V => (L : Submodule F2 V)) :=
  fun _ _ hab => Subtype.ext hab

open Boolean Grassmann
open Classical in
/-- **Step (b) on a window of `GrVertex`.**  `T` is the agreeing part, `S` any set containing
every window member disjoint from `H`. -/
theorem card_mul_pow_le_of_shearOrbit_window {ell q : ℕ} {v : V} {Q W H : Submodule F2 V}
    (hvH : v ∈ H) (hvW : v ∈ W) (hv0 : v ≠ 0) (hQ : Module.finrank F2 Q = q)
    (T S : Finset (GrVertex ell V)) (K : Submodule F2 V → Submodule F2 V)
    (hvK : ∀ L ∈ T, v ∉ K (L : Submodule F2 V))
    (hKclass : ∀ L ∈ T, ∀ L' ∈ T, (L : Submodule F2 V) ⊔ H = (L' : Submodule F2 V) ⊔ H →
      K (L : Submodule F2 V) = K (L' : Submodule F2 V))
    (hTK : ∀ L ∈ T, (L : Submodule F2 V) ≤ K (L : Submodule F2 V))
    (hT : ∀ L ∈ T, Q ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ W ∧
      (L : Submodule F2 V) ⊓ H = ⊥)
    (hS : ∀ M : GrVertex ell V, Q ≤ (M : Submodule F2 V) → (M : Submodule F2 V) ≤ W →
      (M : Submodule F2 V) ⊓ H = ⊥ → M ∈ S) :
    T.card * 2 ^ (ell - q) ≤ S.card := by
  classical
  set co : GrVertex ell V → Submodule F2 V := fun L => (L : Submodule F2 V) with hco
  have hTcard : (T.image co).card = T.card :=
    Finset.card_image_of_injective _ grVertex_coe_injective
  have hScard : (S.image co).card = S.card :=
    Finset.card_image_of_injective _ grVertex_coe_injective
  -- a window member disjoint from `H` cannot contain `v`
  have hnotmem : ∀ (M : Submodule F2 V), M ⊓ H = ⊥ → v ∉ M := by
    intro M hM hv
    have : v ∈ (M ⊓ H : Submodule F2 V) := Submodule.mem_inf.2 ⟨hv, hvH⟩
    rw [hM] at this
    exact hv0 ((Submodule.mem_bot F2).1 this)
  rw [← hTcard, ← hScard]
  refine card_mul_pow_le_of_shearOrbit_class (H := H) _ _ K hvH hQ ?_ ?_ ?_ ?_ ?_
  · rintro L hL
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.1 hL
    exact hvK L₀ hL₀
  · rintro L hL L' hL' hcl
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.1 hL'
    exact hKclass L₀ hL₀ L₁ hL₁ hcl
  · rintro L hL
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.1 hL
    exact hTK L₀ hL₀
  · rintro L hL
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨hQL, -, hLH⟩ := hT L₀ hL₀
    exact ⟨hQL, hnotmem _ hLH, L₀.2⟩
  · rintro L hL
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨hQL, hLW, hLH⟩ := hT L₀ hL₀
    refine shearOrbit_subset hvH hvW hQL hLW hLH ?_
    intro M hQM hMW hdim hMH
    have hMell : Module.finrank F2 M = ell := by rw [hdim]; exact L₀.2
    exact Finset.mem_image.2 ⟨⟨M, hMell⟩, hS ⟨M, hMell⟩ hQM hMW hMH, rfl⟩

/-! ## Step (b) with an existentially quantified hyperplane

`card_mul_pow_le_of_shearOrbit_window` wants `K` as a *function* of the submodule.  In the proof
of `exists_ell0_agree_on_inf`, `K` is built from the class function, which is built from a
`GrVertex` — so supplying a function would mean choosing a `GrVertex` back out of a bare
submodule, i.e. a `Classical.choice` inside a definition, for no mathematical reason.

Stating the hypothesis existentially removes that: for each member of `T`, *some* hyperplane
contains it and every `T`-member of its class, and misses `v`.  That is exactly what the
disjointness argument uses, and it is what `agreeSpace` provides directly.
-/

open Boolean Grassmann
open Classical in
/-- **Step (b), in the form the first half of the test-side lemma supplies.**  Let `T` consist of
members `L` with `Q ≤ L ≤ W` and `L ⊓ H = ⊥`, each lying, together with the `T`-members of its
class, in some subspace `K` with `v ∉ K`, and let `S` contain every such member of the window.
Then `|T| · 2^{ℓ-q} ≤ |S|`. -/
theorem card_mul_pow_le_of_agree_hyperplane {ell q : ℕ} {v : V} {Q W H : Submodule F2 V}
    (hvH : v ∈ H) (hvW : v ∈ W) (hv0 : v ≠ 0) (hQ : Module.finrank F2 Q = q)
    (T S : Finset (GrVertex ell V))
    (hK : ∀ L ∈ T, ∃ K : Submodule F2 V, v ∉ K ∧ (L : Submodule F2 V) ≤ K ∧
      ∀ L' ∈ T, (L' : Submodule F2 V) ⊔ H = (L : Submodule F2 V) ⊔ H →
        (L' : Submodule F2 V) ≤ K)
    (hT : ∀ L ∈ T, Q ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ W ∧
      (L : Submodule F2 V) ⊓ H = ⊥)
    (hS : ∀ M : GrVertex ell V, Q ≤ (M : Submodule F2 V) → (M : Submodule F2 V) ≤ W →
      (M : Submodule F2 V) ⊓ H = ⊥ → M ∈ S) :
    T.card * 2 ^ (ell - q) ≤ S.card := by
  classical
  set A := Q ⊔ Submodule.span F2 {v} with hA
  have hvA : v ∈ A :=
    (le_sup_right : Submodule.span F2 {v} ≤ Q ⊔ Submodule.span F2 {v})
      (Submodule.mem_span_singleton_self v)
  have hnotmem : ∀ M : Submodule F2 V, M ⊓ H = ⊥ → v ∉ M := by
    intro M hM hv
    have : v ∈ (M ⊓ H : Submodule F2 V) := Submodule.mem_inf.2 ⟨hv, hvH⟩
    rw [hM] at this
    exact hv0 ((Submodule.mem_bot F2).1 this)
  set orb : GrVertex ell V → Finset (Submodule F2 V) :=
    fun L => shearOrbit v A (L : Submodule F2 V) with horb
  -- orbits of distinct members are disjoint
  have hdisj : ∀ L ∈ T, ∀ L' ∈ T, L ≠ L' → Disjoint (orb L) (orb L') := by
    intro L hL L' hL' hne
    obtain ⟨K, hvK, hLK, hclass⟩ := hK L hL
    rw [Finset.disjoint_left]
    intro M hM hM'
    obtain ⟨ψ, hψ, hψM⟩ := mem_shearOrbit.1 hM
    obtain ⟨ψ', hψ', hψM'⟩ := mem_shearOrbit.1 hM'
    have h1 : (L : Submodule F2 V).map (shear v ψ) ⊔ H = (L : Submodule F2 V) ⊔ H :=
      map_shear_sup_eq (mem_annih.1 hψ v hvA) hvH
    have h2 : (L' : Submodule F2 V).map (shear v ψ') ⊔ H = (L' : Submodule F2 V) ⊔ H :=
      map_shear_sup_eq (mem_annih.1 hψ' v hvA) hvH
    have hcl : (L' : Submodule F2 V) ⊔ H = (L : Submodule F2 V) ⊔ H := by
      rw [← h1, ← h2, hψM, hψM']
    refine hne (grVertex_coe_injective ?_)
    exact (eq_of_map_shear_eq hvK hLK (hclass L' hL' hcl) (hψM.trans hψM'.symm)).1
  -- each orbit has `2^{ℓ-q}` members and lands in `S`
  have hterm : ∀ L ∈ T, (orb L).card = 2 ^ (ell - q) := by
    intro L hL
    obtain ⟨hQL, -, hLH⟩ := hT L hL
    exact card_shearOrbit hQL (hnotmem _ hLH) hQ L.2
  have hsub : ∀ L ∈ T, orb L ⊆ S.image fun M : GrVertex ell V => (M : Submodule F2 V) := by
    intro L hL
    obtain ⟨hQL, hLW, hLH⟩ := hT L hL
    refine shearOrbit_subset hvH hvW hQL hLW hLH ?_
    intro M hQM hMW hdim hMH
    have hMell : Module.finrank F2 M = ell := by rw [hdim]; exact L.2
    exact Finset.mem_image.2 ⟨⟨M, hMell⟩, hS ⟨M, hMell⟩ hQM hMW hMH, rfl⟩
  have hcard : (T.biUnion orb).card = ∑ L ∈ T, (orb L).card := Finset.card_biUnion hdisj
  have hScard : (S.image fun M : GrVertex ell V => (M : Submodule F2 V)).card = S.card :=
    Finset.card_image_of_injective _ grVertex_coe_injective
  calc T.card * 2 ^ (ell - q) = ∑ L ∈ T, (orb L).card := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    _ = (T.biUnion orb).card := hcard.symm
    _ ≤ (S.image fun M : GrVertex ell V => (M : Submodule F2 V)).card :=
        Finset.card_le_card (Finset.biUnion_subset.2 hsub)
    _ = S.card := hScard

end UniqueGames.DKKMS
