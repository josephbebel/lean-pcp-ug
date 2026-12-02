import Grassmann.EKL.Basic
import Hardness.FourToOne.AppendixD.ColumnFibration

/-!
# The edge half of the Appendix D sampling identity

The operator `𝒯` of Definition D.4 of TR26-179 (Fei, Minzer and Wang, "On the Hardness of 4-to-1
Games with Perfect Completeness") perturbs `X ∈ 𝔽₂^{n×ℓ}` by a rank-`≤ 1` matrix `Y₁Y₂`.  Appendix D
uses that, conditioned on `rank X = ℓ`, `Y₁ ∉ col X` and `Y₂ ≠ 0`, the pair `(col X, col(X + Y₁Y₂))`
is a uniformly random ordered edge of the Grassmann graph.

The inequality of Lemma D.6 needs only one half of that: a *lower* bound on the number of
triples `(X, Y₁, Y₂)` realising a given edge.  This file proves that bound
(`card_edgeFibre_ge`) by an explicit injection, and expresses `⟨f, 𝒯f⟩` as an average over
triples, so that for `f ≥ 0` a set of triples on which `f(X)·f(X + Y₁Y₂) ≥ 1` bounds it from
below (`innerAvg_rankOnePerturb_eq_triple_sum`, `le_innerAvg_of_certified`).

## The construction

Fix an edge `(L₁, L₂)`, so `dim L₁ = dim L₂ = ℓ` and `H := L₁ ⊓ L₂` has dimension `ℓ - 1`.
Given `X` with `col X = L₁`:

* `X.mulVecLin` is injective (its range has dimension `ℓ`), so `K := X⁻¹(H)` is a hyperplane of
  `𝔽₂^ℓ`; let `φ` be a functional with `ker φ = K` and `v` any vector with `φ v = 1`.
* For `u ∈ L₂ \ H` put `Y₂ := rowOf φ` and `Y₁ := colOf (X v + u)`.  Then
  `(X + Y₁Y₂) w = X w + φ(w)·(Xv + u)`, so the perturbed column space is `H ⊔ ⟪u⟫ = L₂`.

`(X, u) ↦ (X, Y₁, Y₂)` is injective because `X` determines `φ` and `v`, and `u` is recovered from
`Y₁`.  There are `|GL_ℓ(𝔽₂)|` choices of `X` (`Hardness.FourToOne.card_colFibre`) and
`|L₂| - |H| = 2^{ℓ-1}` of `u`, giving the bound `|GL_ℓ(𝔽₂)|·2^{ℓ-1}`.
-/

noncomputable section

namespace Hardness.FourToOne

open Finset
open scoped Classical

/-! ## Characteristic two -/

theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide +kernel

theorem zmod_two_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert h; revert a; decide +kernel

/-- Every vector of `𝔽₂^ι` is its own negative. -/
theorem f2Vec_add_self {ι : Type*} (z : ι → ZMod 2) : z + z = 0 := by
  funext i
  simpa using zmod_two_add_self (z i)

/-! ## Rank-one perturbations in coordinates -/

/-- The `1 × ℓ` matrix of a functional on `𝔽₂^ℓ`. -/
def rowOf {ell : ℕ} (φ : (Fin ell → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    Matrix (Fin 1) (Fin ell) (ZMod 2) :=
  Matrix.of fun _ j => φ (Pi.single j 1)

/-- The `n × 1` matrix of a vector of `𝔽₂^n`. -/
def colOf {n : ℕ} (y : Fin n → ZMod 2) : Matrix (Fin n) (Fin 1) (ZMod 2) :=
  Matrix.of fun i _ => y i

theorem rowOf_mulVec {ell : ℕ} (φ : (Fin ell → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (w : Fin ell → ZMod 2) : (rowOf φ).mulVec w = fun _ => φ w := by
  funext i
  simp only [Matrix.mulVec, dotProduct, rowOf, Matrix.of_apply]
  conv_rhs => rw [show w = ∑ j, w j • (Pi.single j (1 : ZMod 2)) by
    funext i; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

theorem colOf_mulVec {n : ℕ} (y : Fin n → ZMod 2) (z : Fin 1 → ZMod 2) :
    (colOf y).mulVec z = z 0 • y := by
  funext i
  simp [Matrix.mulVec, dotProduct, colOf, mul_comm]

/-- **The perturbed map in coordinates**: `(X + Y₁Y₂) w = X w + φ(w) · y`. -/
theorem mulVec_add_colOf_mul_rowOf {n ell : ℕ} (X : Grassmann.EKL.Bil (ZMod 2) n ell)
    (y : Fin n → ZMod 2) (φ : (Fin ell → ZMod 2) →ₗ[ZMod 2] ZMod 2) (w : Fin ell → ZMod 2) :
    (X + colOf y * rowOf φ).mulVec w = X.mulVec w + φ w • y := by
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, rowOf_mulVec, colOf_mulVec]

/-! ## The perturbed column space -/

/-- **The perturbed column space.**  If `φ` cuts out `K`, `X` maps `K` onto `H`, `φ v = 1` and
`y = X v + u`, then `col (X + colOf y · rowOf φ) = H ⊔ ⟪u⟫`. -/
theorem range_perturb {n ell : ℕ} (X : Grassmann.EKL.Bil (ZMod 2) n ell)
    (φ : (Fin ell → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (H : Submodule (ZMod 2) (F2Vec (Fin n))) (v : Fin ell → ZMod 2) (u : F2Vec (Fin n))
    (hmap : Submodule.map X.mulVecLin (LinearMap.ker φ) = H) (hv : φ v = 1) :
    LinearMap.range (X + colOf (X.mulVec v + u) * rowOf φ).mulVecLin = H ⊔ (ZMod 2 ∙ u) := by
  classical
  set y : F2Vec (Fin n) := X.mulVec v + u with hy
  have hval : ∀ w : Fin ell → ZMod 2,
      (X + colOf y * rowOf φ).mulVecLin w = X.mulVecLin w + φ w • y :=
    fun w => mulVec_add_colOf_mul_rowOf X y φ w
  have hlin : ∀ w : Fin ell → ZMod 2, X.mulVecLin w = X.mulVec w := fun _ => rfl
  refine le_antisymm ?_ ?_
  · rintro x ⟨w, rfl⟩
    rw [hval w]
    by_cases hw : φ w = 0
    · have hmem : X.mulVecLin w ∈ H := by
        rw [← hmap]; exact ⟨w, hw, rfl⟩
      simpa [hw] using Submodule.mem_sup_left hmem
    · have hw1 : φ w = 1 := zmod_two_eq_one_of_ne_zero hw
      have hker : w + v ∈ LinearMap.ker φ := by
        simp only [LinearMap.mem_ker, map_add, hw1, hv]
        decide +kernel
      have hHmem : X.mulVecLin (w + v) ∈ H := by
        rw [← hmap]; exact ⟨w + v, hker, rfl⟩
      have hrw : X.mulVecLin w + φ w • y = X.mulVecLin (w + v) + u := by
        rw [hw1, one_smul, hy, map_add, hlin, hlin, ← add_assoc]
      rw [hrw]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hHmem)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
  · refine sup_le ?_ ?_
    · rw [← hmap]
      rintro x ⟨w, hwK, rfl⟩
      exact ⟨w, by rw [hval w, (hwK : φ w = 0), zero_smul, add_zero]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨v, ?_⟩
      rw [hval v, hv, one_smul, hy, hlin, ← add_assoc, f2Vec_add_self, zero_add]

/-! ## A functional cutting out a hyperplane -/

/-- A subspace of codimension one is the kernel of a functional taking the value `1` somewhere. -/
theorem exists_functional_ker_eq {ell : ℕ} (K : Submodule (ZMod 2) (Fin ell → ZMod 2))
    (hK : Module.finrank (ZMod 2) ((Fin ell → ZMod 2) ⧸ K) = 1) :
    ∃ (φ : (Fin ell → ZMod 2) →ₗ[ZMod 2] ZMod 2) (v : Fin ell → ZMod 2),
      LinearMap.ker φ = K ∧ φ v = 1 := by
  classical
  have hfin : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self _
  let e : ((Fin ell → ZMod 2) ⧸ K) ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hK, hfin])
  refine ⟨(e : ((Fin ell → ZMod 2) ⧸ K) →ₗ[ZMod 2] ZMod 2).comp K.mkQ, ?_⟩
  have hker : LinearMap.ker ((e : ((Fin ell → ZMod 2) ⧸ K) →ₗ[ZMod 2] ZMod 2).comp K.mkQ) = K := by
    rw [LinearMap.ker_comp]
    simp [LinearEquiv.ker]
  have hne : K ≠ ⊤ := by
    intro htop
    have : Module.finrank (ZMod 2) ((Fin ell → ZMod 2) ⧸ K) = 0 := by
      subst htop
      have : Subsingleton ((Fin ell → ZMod 2) ⧸ (⊤ : Submodule (ZMod 2) (Fin ell → ZMod 2))) := by
        infer_instance
      exact Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨v, hv⟩ : ∃ v, v ∉ K := by
    by_contra hcon
    push_neg at hcon
    exact hne (eq_top_iff.2 fun x _ => hcon x)
  refine ⟨v, hker, ?_⟩
  refine zmod_two_eq_one_of_ne_zero ?_
  intro h0
  exact hv (hker ▸ (h0 : _ ∈ LinearMap.ker _))

/-! ## The per-matrix perturbation data -/

/-- **The construction.**  For every `X` with `col X = L₁` there is a rank-one perturbation datum
`(φ, v)` such that adjoining any `u ∈ L₂ \ (L₁ ⊓ L₂)` moves the column space to `L₂`. -/
theorem exists_perturb_data {n ell : ℕ} (hell : 1 ≤ ell)
    {L₁ L₂ : Submodule (ZMod 2) (F2Vec (Fin n))}
    (h1 : Module.finrank (ZMod 2) L₁ = ell) (h2 : Module.finrank (ZMod 2) L₂ = ell)
    (hinf : Module.finrank (ZMod 2) ↥(L₁ ⊓ L₂) = ell - 1)
    (X : Grassmann.EKL.Bil (ZMod 2) n ell) (hX : LinearMap.range X.mulVecLin = L₁) :
    ∃ (φ : (Fin ell → ZMod 2) →ₗ[ZMod 2] ZMod 2) (v : Fin ell → ZMod 2),
      ∀ u ∈ L₂, u ∉ L₁ ⊓ L₂ →
        LinearMap.range (X + colOf (X.mulVec v + u) * rowOf φ).mulVecLin = L₂ := by
  classical
  set H : Submodule (ZMod 2) (F2Vec (Fin n)) := L₁ ⊓ L₂ with hH
  -- `X.mulVecLin` is injective
  have hdim : Module.finrank (ZMod 2) (Fin ell → ZMod 2) = ell := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrk := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [hdim, hX, h1] at hrk
  have hkerbot : LinearMap.ker X.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.1 (by omega)
  have hinj : Function.Injective X.mulVecLin := LinearMap.ker_eq_bot.1 hkerbot
  -- the preimage of `H`
  have hmapK : Submodule.map X.mulVecLin (Submodule.comap X.mulVecLin H) = H := by
    rw [Submodule.map_comap_eq, hX]
    exact inf_eq_right.2 (hH ▸ inf_le_left)
  have hrankK : Module.finrank (ZMod 2) ↥(Submodule.comap X.mulVecLin H) = ell - 1 := by
    have hq := (Submodule.equivMapOfInjective X.mulVecLin hinj
      (Submodule.comap X.mulVecLin H)).finrank_eq
    rw [hmapK, hinf] at hq
    exact hq
  have hquot : Module.finrank (ZMod 2)
      ((Fin ell → ZMod 2) ⧸ Submodule.comap X.mulVecLin H) = 1 := by
    have hq := Submodule.finrank_quotient_add_finrank (Submodule.comap X.mulVecLin H)
    rw [hdim, hrankK] at hq
    omega
  obtain ⟨φ, v, hφ, hv⟩ := exists_functional_ker_eq _ hquot
  refine ⟨φ, v, fun u hu hnot => ?_⟩
  have hmap : Submodule.map X.mulVecLin (LinearMap.ker φ) = H := by rw [hφ]; exact hmapK
  rw [range_perturb X φ H v u hmap hv]
  -- `H ⊔ ⟪u⟫ = L₂`
  have hHL₂ : H ≤ L₂ := by rw [hH]; exact inf_le_right
  have hle : H ⊔ (ZMod 2 ∙ u) ≤ L₂ :=
    sup_le hHL₂ ((Submodule.span_singleton_le_iff_mem u L₂).2 hu)
  have hlt : H < H ⊔ (ZMod 2 ∙ u) := by
    refine lt_of_le_of_ne le_sup_left fun heq => hnot ?_
    have hmem : u ∈ H ⊔ (ZMod 2 ∙ u) :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    rw [← heq] at hmem
    exact hmem
  have hstrict : Module.finrank (ZMod 2) ↥H < Module.finrank (ZMod 2) ↥(H ⊔ (ZMod 2 ∙ u)) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hmono : Module.finrank (ZMod 2) ↥(H ⊔ (ZMod 2 ∙ u)) ≤ Module.finrank (ZMod 2) ↥L₂ :=
    Submodule.finrank_mono hle
  rw [h2] at hmono
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [h2]
  omega

/-! ## Counting the triples that realise an edge -/

theorem card_filter_mem_submodule {n : ℕ} (L : Submodule (ZMod 2) (F2Vec (Fin n))) :
    (Finset.univ.filter fun u : F2Vec (Fin n) => u ∈ L).card
      = 2 ^ Module.finrank (ZMod 2) L := by
  classical
  rw [← Fintype.card_subtype]
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥L)
  rw [h, ZMod.card]

theorem card_filter_mem_sdiff {n : ℕ} {L H : Submodule (ZMod 2) (F2Vec (Fin n))} (hHL : H ≤ L) :
    (Finset.univ.filter fun u : F2Vec (Fin n) => u ∈ L ∧ u ∉ H).card
      = 2 ^ Module.finrank (ZMod 2) L - 2 ^ Module.finrank (ZMod 2) H := by
  classical
  have hsplit : (Finset.univ.filter fun u : F2Vec (Fin n) => u ∈ L)
      = (Finset.univ.filter fun u : F2Vec (Fin n) => u ∈ L ∧ u ∉ H)
        ∪ (Finset.univ.filter fun u : F2Vec (Fin n) => u ∈ H) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu
      by_cases hH : u ∈ H
      · exact Or.inr hH
      · exact Or.inl ⟨hu, hH⟩
    · rintro (⟨hu, _⟩ | hu)
      · exact hu
      · exact hHL hu
  have hdisj : Disjoint (Finset.univ.filter fun u : F2Vec (Fin n) => u ∈ L ∧ u ∉ H)
      (Finset.univ.filter fun u : F2Vec (Fin n) => u ∈ H) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    exact (Finset.mem_filter.1 hu).2.2 (Finset.mem_filter.1 hu').2
  have hcards := Finset.card_union_of_disjoint hdisj
  rw [← hsplit, card_filter_mem_submodule, card_filter_mem_submodule] at hcards
  omega

theorem colOf_injective {n : ℕ} : Function.Injective (colOf (n := n)) := by
  intro y y' h
  funext i
  exact congrFun (congrFun h i) 0

/-- **The edge fibre lower bound** (the edge half of the Appendix D sampling identity).  For every
ordered Grassmann edge `(L₁, L₂)` there are at least `|GL_ℓ(𝔽₂)|·2^{ℓ-1}` triples `(X, Y₁, Y₂)`
with `col X = L₁` and `col (X + Y₁Y₂) = L₂`.  The bound comes from the injection
`(X, u) ↦ (X, colOf (X v + u), rowOf φ)` for `u ∈ L₂ \ (L₁ ⊓ L₂)`, with `φ`, `v` given by
`exists_perturb_data`. -/
theorem card_edgeFibre_ge {n ell : ℕ} (hell : 1 ≤ ell)
    {L₁ L₂ : Submodule (ZMod 2) (F2Vec (Fin n))}
    (h1 : Module.finrank (ZMod 2) L₁ = ell) (h2 : Module.finrank (ZMod 2) L₂ = ell)
    (hinf : Module.finrank (ZMod 2) ↥(L₁ ⊓ L₂) = ell - 1) :
    glCard ell * 2 ^ (ell - 1) ≤
      (Finset.univ.filter fun t : Grassmann.EKL.Bil (ZMod 2) n ell ×
          Matrix (Fin n) (Fin 1) (ZMod 2) × Matrix (Fin 1) (Fin ell) (ZMod 2) =>
        LinearMap.range t.1.mulVecLin = L₁ ∧
          LinearMap.range (t.1 + t.2.1 * t.2.2).mulVecLin = L₂).card := by
  classical
  -- the per-matrix perturbation data
  have hex : ∀ X : Grassmann.EKL.Bil (ZMod 2) n ell,
      ∃ (φ : (Fin ell → ZMod 2) →ₗ[ZMod 2] ZMod 2) (v : Fin ell → ZMod 2),
        LinearMap.range X.mulVecLin = L₁ → ∀ u ∈ L₂, u ∉ L₁ ⊓ L₂ →
          LinearMap.range (X + colOf (X.mulVec v + u) * rowOf φ).mulVecLin = L₂ := by
    intro X
    by_cases hX : LinearMap.range X.mulVecLin = L₁
    · obtain ⟨φ, v, hd⟩ := exists_perturb_data hell h1 h2 hinf X hX
      exact ⟨φ, v, fun _ => hd⟩
    · exact ⟨0, 0, fun h => absurd h hX⟩
  choose φ v hdata using hex
  -- the source of the injection
  set A : Finset (Grassmann.EKL.Bil (ZMod 2) n ell) :=
    Finset.univ.filter fun X => LinearMap.range X.mulVecLin = L₁ with hA
  set U : Finset (F2Vec (Fin n)) :=
    Finset.univ.filter fun u => u ∈ L₂ ∧ u ∉ L₁ ⊓ L₂ with hU
  have hAcard : A.card = glCard ell := card_colFibre L₁ h1
  have hUcard : U.card = 2 ^ (ell - 1) := by
    rw [hU, card_filter_mem_sdiff (inf_le_right : L₁ ⊓ L₂ ≤ L₂), h2, hinf]
    obtain ⟨k, rfl⟩ : ∃ k, ell = k + 1 := ⟨ell - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    omega
  rw [← hAcard, ← hUcard, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun p => (p.1, colOf (p.1.mulVec (v p.1) + p.2), rowOf (φ p.1))) ?_ ?_
  · rintro ⟨X, u⟩ hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    obtain ⟨hX, hu⟩ := hp
    rw [hA, Finset.mem_filter] at hX
    rw [hU, Finset.mem_filter] at hu
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hX.2, hdata X hX.2 u hu.2.1 hu.2.2⟩)
  · rintro ⟨X, u⟩ _ ⟨X', u'⟩ _ hEq
    have hX' : X = X' := congrArg Prod.fst hEq
    subst hX'
    have hcol : colOf (X.mulVec (v X) + u) = colOf (X.mulVec (v X) + u') :=
      congrArg (fun q => q.2.1) hEq
    have hsum := colOf_injective hcol
    have hu : u = u' := add_left_cancel hsum
    rw [hu]

/-! ## `⟨f, 𝒯f⟩` as a triple average -/

/-- `⟨f, 𝒯 f⟩` is the average of `f(X)·f(X + Y₁Y₂)` over all triples. -/
theorem innerAvg_rankOnePerturb_eq_triple_sum {n ell : ℕ} (f : Grassmann.EKL.Bil (ZMod 2) n ell → ℝ) :
    Grassmann.EKL.innerAvg f (Grassmann.EKL.rankOnePerturb f)
      = (∑ t : Grassmann.EKL.Bil (ZMod 2) n ell × Matrix (Fin n) (Fin 1) (ZMod 2)
              × Matrix (Fin 1) (Fin ell) (ZMod 2), f t.1 * f (t.1 + t.2.1 * t.2.2))
          / ((Fintype.card (Grassmann.EKL.Bil (ZMod 2) n ell) : ℝ)
              * (Fintype.card (Matrix (Fin n) (Fin 1) (ZMod 2)) : ℝ)
              * (Fintype.card (Matrix (Fin 1) (Fin ell) (ZMod 2)) : ℝ)) := by
  classical
  have hsum : (∑ t : Grassmann.EKL.Bil (ZMod 2) n ell × Matrix (Fin n) (Fin 1) (ZMod 2)
          × Matrix (Fin 1) (Fin ell) (ZMod 2), f t.1 * f (t.1 + t.2.1 * t.2.2))
      = ∑ X : Grassmann.EKL.Bil (ZMod 2) n ell, ∑ Y₁ : Matrix (Fin n) (Fin 1) (ZMod 2),
          ∑ Y₂ : Matrix (Fin 1) (Fin ell) (ZMod 2), f X * f (X + Y₁ * Y₂) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun X _ => Fintype.sum_prod_type _
  rw [hsum]
  unfold Grassmann.EKL.innerAvg Grassmann.EKL.rankOnePerturb Grassmann.EKL.avgOn
  simp only [Finset.card_univ]
  set N : ℝ := (Fintype.card (Grassmann.EKL.Bil (ZMod 2) n ell) : ℝ) with hN
  set N₁ : ℝ := (Fintype.card (Matrix (Fin n) (Fin 1) (ZMod 2)) : ℝ) with hN₁
  set N₂ : ℝ := (Fintype.card (Matrix (Fin 1) (Fin ell) (ZMod 2)) : ℝ) with hN₂
  have hstep : ∀ X : Grassmann.EKL.Bil (ZMod 2) n ell,
      f X * ((∑ Y₁ : Matrix (Fin n) (Fin 1) (ZMod 2),
          (∑ Y₂ : Matrix (Fin 1) (Fin ell) (ZMod 2), f (X + Y₁ * Y₂)) / N₂) / N₁)
        = (∑ Y₁ : Matrix (Fin n) (Fin 1) (ZMod 2),
            ∑ Y₂ : Matrix (Fin 1) (Fin ell) (ZMod 2), f X * f (X + Y₁ * Y₂)) / (N₁ * N₂) := by
    intro X
    rw [← Finset.sum_div, div_div, mul_comm N₂ N₁, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun Y₁ _ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl (fun X (_ : X ∈ Finset.univ) => hstep X), ← Finset.sum_div, div_div]
  congr 1
  ring

/-- **A lower bound on `⟨f, 𝒯f⟩` from a set of certified triples.**  If `f ≥ 0` and `S` is a set
of triples on which `f(X)·f(X + Y₁Y₂) ≥ 1`, then `⟨f, 𝒯f⟩ ≥ |S| / (2^{nℓ}·2^n·2^ℓ)`. -/
theorem le_innerAvg_of_certified {n ell : ℕ} (f : Grassmann.EKL.Bil (ZMod 2) n ell → ℝ)
    (hnn : ∀ X, 0 ≤ f X)
    (S : Finset (Grassmann.EKL.Bil (ZMod 2) n ell × Matrix (Fin n) (Fin 1) (ZMod 2)
        × Matrix (Fin 1) (Fin ell) (ZMod 2)))
    (hS : ∀ t ∈ S, 1 ≤ f t.1 * f (t.1 + t.2.1 * t.2.2)) :
    (S.card : ℝ) / ((Fintype.card (Grassmann.EKL.Bil (ZMod 2) n ell) : ℝ)
        * (Fintype.card (Matrix (Fin n) (Fin 1) (ZMod 2)) : ℝ)
        * (Fintype.card (Matrix (Fin 1) (Fin ell) (ZMod 2)) : ℝ))
      ≤ Grassmann.EKL.innerAvg f (Grassmann.EKL.rankOnePerturb f) := by
  classical
  rw [innerAvg_rankOnePerturb_eq_triple_sum]
  have hden : (0 : ℝ) < (Fintype.card (Grassmann.EKL.Bil (ZMod 2) n ell) : ℝ)
      * (Fintype.card (Matrix (Fin n) (Fin 1) (ZMod 2)) : ℝ)
      * (Fintype.card (Matrix (Fin 1) (Fin ell) (ZMod 2)) : ℝ) := by
    have h1 : (0 : ℝ) < (Fintype.card (Grassmann.EKL.Bil (ZMod 2) n ell) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Grassmann.EKL.Bil (ZMod 2) n ell)
    have h2 : (0 : ℝ) < (Fintype.card (Matrix (Fin n) (Fin 1) (ZMod 2)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Matrix (Fin n) (Fin 1) (ZMod 2))
    have h3 : (0 : ℝ) < (Fintype.card (Matrix (Fin 1) (Fin ell) (ZMod 2)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Matrix (Fin 1) (Fin ell) (ZMod 2))
    positivity
  refine div_le_div_of_nonneg_right ?_ hden.le
  calc (S.card : ℝ) = ∑ _t ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ S, f t.1 * f (t.1 + t.2.1 * t.2.2) := Finset.sum_le_sum hS
    _ ≤ ∑ t : Grassmann.EKL.Bil (ZMod 2) n ell × Matrix (Fin n) (Fin 1) (ZMod 2)
          × Matrix (Fin 1) (Fin ell) (ZMod 2), f t.1 * f (t.1 + t.2.1 * t.2.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun t _ _ => mul_nonneg (hnn _) (hnn _))

/-- A map whose fibre over every point of `s` has at least `D` points pulls `s` back to at least
`D · |s|` points. -/
theorem card_filter_mem_ge_of_card_fibre_ge {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (s : Finset β) (D : ℕ)
    (hD : ∀ b ∈ s, D ≤ (Finset.univ.filter fun a => g a = b).card) :
    D * s.card ≤ (Finset.univ.filter fun a => g a ∈ s).card := by
  classical
  have hmaps : Set.MapsTo g ↑(Finset.univ.filter fun a => g a ∈ s) ↑s := by
    intro a ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha
    exact ha.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ b ∈ s,
      D ≤ ((Finset.univ.filter fun a => g a ∈ s).filter fun a => g a = b).card := by
    intro b hb
    refine le_trans (hD b hb) (le_of_eq ?_)
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hb, h⟩, fun h => h.2⟩
  calc D * s.card = ∑ _b ∈ s, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum hfib

end Hardness.FourToOne

end
