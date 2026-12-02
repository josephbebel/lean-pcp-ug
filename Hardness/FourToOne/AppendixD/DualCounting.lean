import Hardness.FourToOne.AppendixD.GrassmannEdge

/-!
# Counting ambient functionals that agree with a prescribed one on a subspace

Theorem D.7 of TR26-179 (Fei, Minzer and Wang, "On the Hardness of 4-to-1 Games with Perfect
Completeness"), the linear-functional Grassmann decoding theorem, is proved by averaging over a
*uniformly random functional* `f ∈ (𝔽₂^n)*`, exactly as Lemma D.8 averages over a uniformly random
`σ ∈ Σ`.  The averaging uses two counting facts, which are the only place where the dual space
enters Appendix D:

* **Vertices** (Equation (D.5)).  `ℙ_f[f|_L = g|_L] = 2^{-dim L}` for any fixed functional `g`.
  Equivalently: the functionals agreeing with `g` on `L` form a coset of the annihilator of `L`,
  and there are `2^{n - dim L}` of them (`card_dual_agree`).
* **Edges** (the `2^{-ℓ-1}` of the proof of D.7).  If `g₁` and `g₂` agree on `L₁ ⊓ L₂`, then
  `ℙ_f[f|_{L₁} = g₁|_{L₁} ∧ f|_{L₂} = g₂|_{L₂}] = 2^{-dim (L₁ ⊔ L₂)}`, which for a Grassmann edge
  is `2^{-ℓ-1}`.  Only the `≥` direction is needed, and only it is proved
  (`card_dual_agree_pair_ge`).

The second rests on a **gluing** step: two ambient functionals agreeing on `L₁ ⊓ L₂` are both
restrictions of a single ambient functional.  For a Grassmann edge that is elementary and needs no
quotient: `dim(L₁ ⊓ L₂) = ℓ - 1 = dim L₁ - 1`, so `L₁ = (L₁ ⊓ L₂) ⊔ ⟪w⟫` for any `w ∈ L₁ \ L₂`,
and it is enough to correct `g₂` by a multiple of a functional that kills `L₂` and not `w`
(`Submodule.exists_le_ker_of_notMem`).

Everything is stated in the **ambient** encoding: a "functional on `L`" is an ambient
`𝔽₂^ι →ₗ 𝔽₂` read on `L`, the same convention as `AnswerableAlice` in the inner-game soundness
analysis.  This avoids the dependent type `L*`.
-/

noncomputable section

namespace Hardness.FourToOne

open scoped Classical
open Module (finrank)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The ambient dual space as a `Finset`

Mathlib has no `Fintype` instance for a space of linear maps, so `dualFinset` supplies one
locally (`Fintype.ofFinite`) rather than declaring a global instance. -/

/-- All ambient functionals `𝔽₂^ι → 𝔽₂`, as a `Finset`. -/
def dualFinset (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Finset (F2Vec ι →ₗ[ZMod 2] ZMod 2) :=
  @Finset.univ _ (Fintype.ofFinite _)

theorem mem_dualFinset (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) : f ∈ dualFinset ι :=
  @Finset.mem_univ _ (Fintype.ofFinite _) f

/-- The number of elements of a finite `𝔽₂`-space is `2^{dim}`. -/
theorem natCard_eq_two_pow_finrank (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Nat.card V = 2 ^ finrank (ZMod 2) V := by
  letI : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- `dim (𝔽₂^ι)* = |ι|`. -/
theorem finrank_dual_f2Vec : finrank (ZMod 2) (F2Vec ι →ₗ[ZMod 2] ZMod 2) = Fintype.card ι :=
  (Subspace.dual_finrank_eq (K := ZMod 2) (V := F2Vec ι)).trans
    (Module.finrank_fintype_fun_eq_card (ZMod 2))

theorem card_dualFinset : (dualFinset ι).card = 2 ^ Fintype.card ι := by
  have h : (dualFinset ι).card = Nat.card (F2Vec ι →ₗ[ZMod 2] ZMod 2) := by
    letI : Fintype (F2Vec ι →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, dualFinset, Finset.card_univ]
  rw [h, natCard_eq_two_pow_finrank, finrank_dual_f2Vec]

/-! ## The restriction fibre -/

/-- Restriction of ambient functionals to a subspace. -/
def dualRestrict (L : Submodule (ZMod 2) (F2Vec ι)) :
    (F2Vec ι →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (L →ₗ[ZMod 2] ZMod 2) :=
  L.subtype.dualMap

theorem mem_ker_dualRestrict {L : Submodule (ZMod 2) (F2Vec ι)}
    {h : F2Vec ι →ₗ[ZMod 2] ZMod 2} :
    h ∈ LinearMap.ker (dualRestrict L) ↔ ∀ x ∈ L, h x = 0 := by
  rw [LinearMap.mem_ker, dualRestrict]
  constructor
  · intro hh x hx
    simpa using LinearMap.congr_fun hh ⟨x, hx⟩
  · intro hh
    ext x
    simpa using hh x.1 x.2

/-- `dim (ker of restriction to L) = |ι| - dim L`: restriction of functionals is *surjective*
(every functional on a subspace extends), so rank-nullity gives the exact codimension. -/
theorem finrank_ker_dualRestrict (L : Submodule (ZMod 2) (F2Vec ι)) :
    finrank (ZMod 2) (LinearMap.ker (dualRestrict L)) = Fintype.card ι - finrank (ZMod 2) L := by
  have hsurj : Function.Surjective (dualRestrict L) :=
    LinearMap.dualMap_surjective_of_injective (Submodule.injective_subtype L)
  have hrange : LinearMap.range (dualRestrict L) = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker (dualRestrict L)
  rw [hrange, finrank_top, finrank_dual_f2Vec] at hrk
  have hdual : finrank (ZMod 2) (L →ₗ[ZMod 2] ZMod 2) = finrank (ZMod 2) L :=
    Subspace.dual_finrank_eq
  rw [hdual] at hrk
  omega

/-- **The restriction fibre is a coset of the annihilator.**  There are exactly
`2^{|ι| - dim L}` ambient functionals agreeing with a given `g` on `L`. -/
theorem card_dual_agree (L : Submodule (ZMod 2) (F2Vec ι)) (g : F2Vec ι →ₗ[ZMod 2] ZMod 2) :
    ((dualFinset ι).filter fun f => ∀ x ∈ L, f x = g x).card
      = 2 ^ (Fintype.card ι - finrank (ZMod 2) L) := by
  classical
  have hshift : ((dualFinset ι).filter fun f => ∀ x ∈ L, f x = g x).card
      = ((dualFinset ι).filter fun h => ∀ x ∈ L, h x = 0).card := by
    refine Finset.card_nbij' (fun f => f - g) (fun h => h + g) ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_filter] at hf
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_dualFinset _, fun x hx => ?_⟩)
      simpa using sub_eq_zero.2 (hf.2 x hx)
    · intro h hh
      rw [Finset.mem_coe, Finset.mem_filter] at hh
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_dualFinset _, fun x hx => ?_⟩)
      simpa using hh.2 x hx
    · intro f _; simp
    · intro h _; simp
  rw [hshift]
  have hcard : ((dualFinset ι).filter fun h => ∀ x ∈ L, h x = 0).card
      = Nat.card (LinearMap.ker (dualRestrict L)) := by
    letI : Fintype (F2Vec ι →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, dualFinset]
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine (Equiv.subtypeEquivRight ?_).trans (Equiv.refl _)
    intro h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe]
    exact (mem_ker_dualRestrict).symm
  rw [hcard, natCard_eq_two_pow_finrank, finrank_ker_dualRestrict]

/-! ## Gluing across a Grassmann edge -/

/-- **Gluing.**  If `(L₁, L₂)` is a Grassmann edge and two ambient functionals `g₁, g₂` agree on
`L₁ ⊓ L₂`, then a single ambient functional restricts to `g₁` on `L₁` and to `g₂` on `L₂`.

The proof picks `w ∈ L₁ \ L₂`, so that `L₁ = (L₁ ⊓ L₂) ⊔ ⟪w⟫`, and adds to `g₂` a multiple of a
functional that kills `L₂` but not `w`. -/
theorem exists_dual_glue {ell : ℕ} (hell : 1 ≤ ell)
    {L₁ L₂ : Submodule (ZMod 2) (F2Vec ι)}
    (h1 : finrank (ZMod 2) L₁ = ell) (h2 : finrank (ZMod 2) L₂ = ell)
    (hinf : finrank (ZMod 2) ↥(L₁ ⊓ L₂) = ell - 1)
    (g₁ g₂ : F2Vec ι →ₗ[ZMod 2] ZMod 2) (hag : ∀ x ∈ L₁ ⊓ L₂, g₁ x = g₂ x) :
    ∃ f₀ : F2Vec ι →ₗ[ZMod 2] ZMod 2,
      (∀ x ∈ L₁, f₀ x = g₁ x) ∧ (∀ x ∈ L₂, f₀ x = g₂ x) := by
  classical
  -- a vector of `L₁` outside `L₂`
  obtain ⟨w, hwL₁, hwL₂⟩ : ∃ w, w ∈ L₁ ∧ w ∉ L₂ := by
    by_contra hcon
    push_neg at hcon
    have hle : L₁ ≤ L₂ := fun x hx => hcon x hx
    have : L₁ ⊓ L₂ = L₁ := inf_eq_left.2 hle
    rw [this, h1] at hinf
    omega
  have hwinf : w ∉ L₁ ⊓ L₂ := fun h => hwL₂ h.2
  -- `L₁` is spanned by `L₁ ⊓ L₂` and `w`
  have hspan : L₁ = (L₁ ⊓ L₂) ⊔ (ZMod 2 ∙ w) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · exact sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem w L₁).2 hwL₁)
    · have hlt : (L₁ ⊓ L₂) < (L₁ ⊓ L₂) ⊔ (ZMod 2 ∙ w) := by
        refine lt_of_le_of_ne le_sup_left fun heq => hwinf ?_
        have hmem : w ∈ (L₁ ⊓ L₂) ⊔ (ZMod 2 ∙ w) :=
          Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
        rw [← heq] at hmem
        exact hmem
      have hstrict := Submodule.finrank_lt_finrank_of_lt hlt
      have hmono : finrank (ZMod 2) ↥((L₁ ⊓ L₂) ⊔ (ZMod 2 ∙ w)) ≤ finrank (ZMod 2) L₁ :=
        Submodule.finrank_mono
          (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem w L₁).2 hwL₁))
      rw [h1] at hmono ⊢
      omega
  -- a functional killing `L₂` but not `w`
  obtain ⟨e, hew, heL₂⟩ := Submodule.exists_le_ker_of_notMem hwL₂
  have hew1 : e w = 1 := by
    have hne : e w ≠ 0 := fun h => hew (LinearMap.mem_ker.2 h)
    have hz : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact hz _ hne
  set c : ZMod 2 := g₁ w - g₂ w with hc
  refine ⟨g₂ + c • e, ?_, ?_⟩
  · -- on `L₁`: `c • e - (g₁ - g₂)` kills both `L₁ ⊓ L₂` and `w`
    have hker : L₁ ≤ LinearMap.ker (c • e - (g₁ - g₂)) := by
      rw [hspan]
      refine sup_le ?_ ?_
      · intro x hx
        have hx2 : x ∈ L₂ := hx.2
        have he0 : e x = 0 := LinearMap.mem_ker.1 (heL₂ hx2)
        have hg : g₁ x = g₂ x := hag x hx
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, he0]
        rw [hg]
        simp
      · rw [Submodule.span_singleton_le_iff_mem]
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, hew1, hc]
        simp
    intro x hx
    have := LinearMap.mem_ker.1 (hker hx)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply] at this
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    have hsub : c • e x - (g₁ x - g₂ x) = 0 := this
    have : c • e x = g₁ x - g₂ x := by linear_combination hsub
    rw [this]
    ring
  · intro x hx
    have he0 : e x = 0 := LinearMap.mem_ker.1 (heL₂ hx)
    simp [he0]

/-- **The pair count.**  For a Grassmann edge `(L₁, L₂)` and functionals `g₁, g₂` agreeing on
`L₁ ⊓ L₂`, at least `2^{|ι| - ℓ - 1}` ambient functionals restrict to `g₁` on `L₁` and to `g₂` on
`L₂`.  (Equality holds; Theorem D.7 uses only this lower bound, which is what is proved.) -/
theorem card_dual_agree_pair_ge {ell : ℕ} (hell : 1 ≤ ell)
    {L₁ L₂ : Submodule (ZMod 2) (F2Vec ι)}
    (h1 : finrank (ZMod 2) L₁ = ell) (h2 : finrank (ZMod 2) L₂ = ell)
    (hinf : finrank (ZMod 2) ↥(L₁ ⊓ L₂) = ell - 1)
    (g₁ g₂ : F2Vec ι →ₗ[ZMod 2] ZMod 2) (hag : ∀ x ∈ L₁ ⊓ L₂, g₁ x = g₂ x) :
    2 ^ (Fintype.card ι - (ell + 1))
      ≤ ((dualFinset ι).filter
          fun f => (∀ x ∈ L₁, f x = g₁ x) ∧ (∀ x ∈ L₂, f x = g₂ x)).card := by
  classical
  obtain ⟨f₀, hf₁, hf₂⟩ := exists_dual_glue hell h1 h2 hinf g₁ g₂ hag
  have hsup : finrank (ZMod 2) ↥(L₁ ⊔ L₂) = ell + 1 :=
    finrank_sup_of_finrank_inf hell h1 h2 hinf
  have hsub : ((dualFinset ι).filter fun f => ∀ x ∈ L₁ ⊔ L₂, f x = f₀ x)
      ⊆ (dualFinset ι).filter
          fun f => (∀ x ∈ L₁, f x = g₁ x) ∧ (∀ x ∈ L₂, f x = g₂ x) := by
    intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨mem_dualFinset _, ?_, ?_⟩
    · intro x hx
      rw [hf.2 x ((le_sup_left : L₁ ≤ L₁ ⊔ L₂) hx), hf₁ x hx]
    · intro x hx
      rw [hf.2 x ((le_sup_right : L₂ ≤ L₁ ⊔ L₂) hx), hf₂ x hx]
  have hc := Finset.card_le_card hsub
  rwa [card_dual_agree (L₁ ⊔ L₂) f₀, hsup] at hc

end Hardness.FourToOne

end
