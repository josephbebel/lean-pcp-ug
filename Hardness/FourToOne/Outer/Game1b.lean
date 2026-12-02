import Hardness.FourToOne.Outer.Game1a
import Hardness.FourToOne.Outer.Covering
import Probability.FDist.UnionBound
import Probability.FDist.Partition

/-!
# From joint satisfaction to bilinear forms: `Game1b` (TR26-179, Section 4.4)

This file formalizes Definition 4.22 and Lemmas 4.23-4.25 of TR26-179, "On the Hardness of 4-to-1
Games with Perfect Completeness": the game `game1b`, its completeness for 2-colourable `H`
(`value_game1b_eq_one_of_twoColorable`, Lemma 4.23), the comparison
`val(Game1a[…,2r,…]) ≥ 4^{-r²}(val(Game1b[…,r,…]) - 4^{q₁+q₂} r β)`
(`value_game1a_ge_value_game1b`, Lemma 4.24), and soundness (`value_game1b_le`, Lemma 4.25).

`Game1b[H,k,q₁,q₂,r,β]` has the same question distribution as `Game1a[H,k,q₁,q₂,r,β]`
(`game1aQuestions` of `Hardness.FourToOne.Outer.Game1a`); only the answers change.  Alice
returns a single symmetric NAE-satisfying bilinear form of rank at most `r`, and Bob a bilinear form
on `𝔽₂^{E'}`; the verifier accepts iff the restriction of Alice's form agrees with Bob's.

## Encoding

Just as `Game1a` presents a linear functional by its coefficient vector (Definition 4.10), `Game1b`
presents a bilinear form by its coefficient matrix `X_{uv} = f(e_u ⊗ e_v)` (Definition 4.11), so
the answer type is `MatAnswer V k = 𝒱(H,k) → 𝒱(H,k) → 𝔽₂`, which is a `Fintype`.  The dictionary
between matrices and forms is `bilinOfMat` / `coeffMat`, which are mutually inverse
(`coeffMat_bilinOfMat`, `bilinOfMat_coeffMat`), and restriction to `𝔽₂^{E'} ⊗ 𝔽₂^{E'}` becomes
`matProj E'`, which is `restrictBilin E'` in the matrix picture (`coeffMat_restrictBilin`).
-/

namespace Hardness.FourToOne.Outer

open scoped BigOperators
open Probability
open Games

noncomputable section

/-! ## Bilinear forms by their coefficient matrices (Definition 4.11) -/

section MatDict

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bilinear form with coefficient matrix `X` (Definition 4.11 of TR26-179):
`f(x ⊗ y) = ∑_{u,v} X_{uv} x_u y_v`. -/
def bilinOfMat (X : ι → ι → ZMod 2) : LinearMap.BilinForm (ZMod 2) (F2Vec ι) :=
  LinearMap.mk₂ (ZMod 2) (fun x y => ∑ u, ∑ v, X u v * (x u * y v))
    (fun x₁ x₂ y => by
      simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring)
    (fun x y₁ y₂ => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring)

@[simp] theorem bilinOfMat_apply (X : ι → ι → ZMod 2) (x y : F2Vec ι) :
    bilinOfMat X x y = ∑ u, ∑ v, X u v * (x u * y v) := rfl

/-- The coefficient matrix of `bilinOfMat X` is `X` (Definition 4.11 of TR26-179). -/
@[simp] theorem coeffMat_bilinOfMat (X : ι → ι → ZMod 2) : coeffMat (bilinOfMat X) = X := by
  funext u v
  rw [coeffMat, bilinOfMat_apply]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- `bilinOfMat` and `coeffMat` are mutually inverse (Definition 4.11 of TR26-179). -/
@[simp] theorem bilinOfMat_coeffMat (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    bilinOfMat (coeffMat f) = f :=
  LinearMap.ext fun x => LinearMap.ext fun y => (coeffMat_spec f x y).symm

theorem coeffMat_injective {f g : LinearMap.BilinForm (ZMod 2) (F2Vec ι)}
    (h : coeffMat f = coeffMat g) : f = g := by
  rw [← bilinOfMat_coeffMat f, ← bilinOfMat_coeffMat g, h]

/-- Restriction of a coefficient matrix to `S × S`; this is Definition 4.11's picture of
`f|_{𝔽₂^S ⊗ 𝔽₂^S}` (Remark 4.6 of TR26-179). -/
def matProj (S : Finset ι) (X : ι → ι → ZMod 2) : ι → ι → ZMod 2 :=
  fun u v => if u ∈ S then (if v ∈ S then X u v else 0) else 0

/-- The coordinate projection of a coordinate vector (Remark 4.6 of TR26-179). -/
theorem coordProj_single (S : Finset ι) (u : ι) :
    coordProj S (Pi.single u (1 : ZMod 2)) =
      if u ∈ S then (Pi.single u (1 : ZMod 2) : F2Vec ι) else 0 := by
  funext i
  by_cases hu : u ∈ S
  · by_cases hi : i = u
    · subst hi; simp [hu]
    · simp [hu, hi, Pi.single_apply, Ne.symm hi]
  · have : ∀ i ∈ S, (Pi.single u (1 : ZMod 2) : F2Vec ι) i = 0 := by
      intro i hi
      have : i ≠ u := fun h => hu (h ▸ hi)
      simp [Pi.single_apply, this]
    by_cases hi : i ∈ S
    · simp [hu, hi, this i hi]
    · simp [hu, hi]

/-- `matProj` is `restrictBilin` in the coefficient-matrix picture (Definition 4.11 and Remark 4.6
of TR26-179). -/
theorem coeffMat_restrictBilin (S : Finset ι) (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    coeffMat (restrictBilin S f) = matProj S (coeffMat f) := by
  funext u v
  rw [coeffMat, matProj, restrictBilin_apply, coordProj_single, coordProj_single]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, coeffMat]

theorem bilinOfMat_matProj (S : Finset ι) (X : ι → ι → ZMod 2) :
    bilinOfMat (matProj S X) = restrictBilin S (bilinOfMat X) := by
  refine coeffMat_injective ?_
  rw [coeffMat_bilinOfMat, coeffMat_restrictBilin, coeffMat_bilinOfMat]

/-- The coefficient matrix of a rank-one form (Definition 4.11 of TR26-179). -/
theorem coeffMat_rankOneForm (φ : F2Vec ι →ₗ[ZMod 2] ZMod 2) :
    coeffMat (rankOneForm φ) = fun u v => coeffVec φ u * coeffVec φ v := rfl

/-- A rank-one form has rank at most one; this is the bound Definition 4.22 asks of Alice's form
in the completeness case `r = 1` (Lemma 4.23 of TR26-179). -/
theorem bilinRank_rankOneForm_le_one (φ : F2Vec ι →ₗ[ZMod 2] ZMod 2) :
    bilinRank (rankOneForm φ) ≤ 1 := by
  by_cases hφ : φ = 0
  · subst hφ
    have hzero : rankOneForm (0 : F2Vec ι →ₗ[ZMod 2] ZMod 2) = 0 :=
      LinearMap.ext fun x => LinearMap.ext fun y => by simp
    rw [hzero, bilinRank, LinearMap.range_zero]
    simp
  · exact le_of_eq (bilinRank_rankOneForm hφ)

/-- A rank-one form is symmetric. -/
theorem isSymm_rankOneForm (φ : F2Vec ι →ₗ[ZMod 2] ZMod 2) : IsSymm (rankOneForm φ) :=
  fun x y => by simp [mul_comm]

end MatDict

/-! ## Fin-indexed tensor decompositions (Definition 4.12) -/

section TensorVec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Definition 4.12 of TR26-179 in the coefficient-vector encoding of `Game1a`: the tuple
`a⁽¹⁾, …, a⁽ʳ⁾` of coefficient vectors is a *tensor decomposition* of `f`. -/
def IsTensorDecompositionVec {r : ℕ} (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (a : Fin r → F2Vec ι) : Prop :=
  IsTensorDecomposition f (funsOfCoeffTuple a)

/-- Any list of the right length is the list of functionals of a coefficient tuple. -/
theorem exists_funsOfCoeffTuple_eq {n : ℕ} (L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (h : L.length = n) : ∃ a : Fin n → F2Vec ι, funsOfCoeffTuple a = L := by
  subst h
  refine ⟨fun t => coeffVec (L.get t), ?_⟩
  rw [funsOfCoeffTuple, List.map_ofFn]
  rw [show (funOfCoeff ∘ fun t : Fin L.length => coeffVec (L.get t))
      = fun t : Fin L.length => L.get t from
    funext fun t => funOfCoeff_coeffVec _]
  exact List.ofFn_get L

/-- Padding a tensor decomposition (Definition 4.12 of TR26-179) with zero functionals is again a
tensor decomposition.  This is what lets Alice's `Game1a` answer in Lemma 4.24 have exactly `2r`
entries while Lemma B.4 only guarantees at most `3r/2` of them. -/
theorem isTensorDecomposition_append_replicate_zero
    {f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)} {L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2)}
    (h : IsTensorDecomposition f L) (n : ℕ) :
    IsTensorDecomposition f (L ++ List.replicate n 0) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h.mem_range g hg
    · rw [List.eq_of_mem_replicate hg]
      exact Submodule.zero_mem _
  · intro x y
    rw [List.map_append, List.sum_append, ← h.sum_eq]
    have : (List.replicate n (0 : F2Vec ι →ₗ[ZMod 2] ZMod 2)).map (fun g => g x * g y)
        = List.replicate n (0 : ZMod 2) := by
      rw [List.map_replicate]
      simp
    rw [this]
    simp

/-- **Step 2 of the proof of Lemma 4.24 of TR26-179**: Alice's `Game1a[…,2r,…]` answer, derived
from her `Game1b[…,r,…]` answer.  A symmetric NAE-satisfying form of rank at most `r` has a tensor
decomposition into exactly `2r` linear functionals (Lemma B.4 gives at most `⌊3r/2⌋ ≤ 2r`, and the
rest are padded with zeros), and that tuple is jointly NAE-satisfying by Proposition 4.13. -/
theorem exists_jointlyNAEVec_isTensorDecompositionVec {r : ℕ} (E : Tripled ι)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (hsymm : IsSymm f)
    (hrank : bilinRank f ≤ r) (hf : NAESatisfyingBilin E f) :
    ∃ a : Fin (2 * r) → F2Vec ι,
      IsTensorDecompositionVec f a ∧ JointlyNAEVec E a := by
  obtain ⟨L, hL, hlen⟩ := exists_isTensorDecomposition f hsymm
  have hle : L.length ≤ 2 * r := by omega
  set L' : List (F2Vec ι →ₗ[ZMod 2] ZMod 2) := L ++ List.replicate (2 * r - L.length) 0 with hL'
  have hlen' : L'.length = 2 * r := by
    rw [hL', List.length_append, List.length_replicate]
    omega
  have hdec : IsTensorDecomposition f L' := isTensorDecomposition_append_replicate_zero hL _
  obtain ⟨a, ha⟩ := exists_funsOfCoeffTuple_eq L' hlen'
  refine ⟨a, ?_, ?_⟩
  · rw [IsTensorDecompositionVec, ha]; exact hdec
  · rw [jointlyNAEVec_iff, ha]
    exact jointlyNAESatisfying_of_isTensorDecomposition hdec hf

end TensorVec

/-! ## Definition 4.22: the game `Game1b[H,k,q₁,q₂,r,β]` -/

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The answer type of Definition 4.22 of TR26-179: a bilinear form, presented by its coefficient
matrix (Definition 4.11). -/
abbrev MatAnswer (V : Type*) (k : ℕ) : Type _ :=
  VertexIndex V k → VertexIndex V k → ZMod 2

/-- **Definition 4.22 of TR26-179**: the two-prover one-round game
`Game1b[H, k, q₁, q₂, r, β]`.

Questions are exactly as in Definition 4.16 (`game1aQuestions`), and as in `game1a` Bob is the
`X`/`A` prover and Alice the `Y`/`B` prover.  The verifier accepts iff Alice's form is symmetric,
NAE-satisfying for her tripled set `E` (Definition 4.11) and of rank at most `r`, and Bob's form is
the restriction `f|_{𝔽₂^{E'} ⊗ 𝔽₂^{E'}}` of Alice's. -/
def game1b (H : Hypergraph3 V) (k q₁ q₂ r : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] :
    Game (BobQuestion V k q₁ q₂) (AliceQuestion H k q₁ q₂) (MatAnswer V k) (MatAnswer V k) where
  q := game1aQuestions H k q₁ q₂ β hβ
  accept x y a b :=
    IsSymm (bilinOfMat b) ∧ NAESatisfyingBilin (questionTripled y) (bilinOfMat b) ∧
      bilinRank (bilinOfMat b) ≤ r ∧ a = matProj x.1 b

@[simp] theorem game1b_accept (H : Hypergraph3 V) (k q₁ q₂ r : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)] (x : BobQuestion V k q₁ q₂) (y : AliceQuestion H k q₁ q₂)
    (a b : MatAnswer V k) :
    (game1b H k q₁ q₂ r β hβ).accept x y a b ↔
      IsSymm (bilinOfMat b) ∧ NAESatisfyingBilin (questionTripled y) (bilinOfMat b) ∧
        bilinRank (bilinOfMat b) ≤ r ∧ a = matProj x.1 b :=
  Iff.rfl

/-! ## Lemma 4.23: completeness -/

/-- Alice's answer in Lemma 4.23 of TR26-179: the rank-one form `u ⊗ u` of the linear functional
encoding the 2-colouring (the functional used in Lemma 4.18). -/
def colorMat (k : ℕ) (χ : V → Bool) : MatAnswer V k :=
  fun u v => colorVec k χ u * colorVec k χ v

theorem bilinOfMat_colorMat (k : ℕ) (χ : V → Bool) :
    bilinOfMat (colorMat k χ) = rankOneForm (funOfCoeff (colorVec k χ)) := by
  refine coeffMat_injective ?_
  rw [coeffMat_bilinOfMat, coeffMat_rankOneForm]
  funext u v
  simp [colorMat]

/-- Corollary 4.15 of TR26-179 applied to the 2-colouring: the rank-one form of the colouring
functional is NAE-satisfying for every `E ∈ 𝓔(H,k)`. -/
theorem naeSatisfyingBilin_colorMat {H : Hypergraph3 V} {k : ℕ} {χ : V → Bool}
    (hχ : IsColoring H χ) (E : EdgeChoice H k) :
    NAESatisfyingBilin (tripledOf E) (bilinOfMat (colorMat k χ)) := by
  rw [bilinOfMat_colorMat]
  refine naeSatisfyingBilin_of_jointlyNAESatisfying
    (L := [funOfCoeff (colorVec k χ)]) (fun x y => by simp) ?_
  intro i
  have h := nae3_colorVec_eq_one hχ E i
  simpa using h

/-- **Lemma 4.23 (Game1b completeness) of TR26-179**: for a 2-colourable 3-uniform hypergraph `H`,
`val(Game1b[H, k, q₁, q₂, 1, β]) = 1`.

As in the paper this is Lemma 4.18 plus Corollary 4.15: the players use the rank-one form `u ⊗ u`
of the linear functional `u` encoding the 2-colouring, which is symmetric, NAE-satisfying and of
rank one, and whose restriction is what Bob returns. -/
theorem value_game1b_eq_one_of_twoColorable {H : Hypergraph3 V} {k q₁ q₂ : ℕ} {β : NNReal}
    (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)]
    (h2 : IsTwoColorable H) :
    (game1b H k q₁ q₂ 1 β hβ).value = 1 := by
  classical
  obtain ⟨χ, hχ⟩ := h2
  refine le_antisymm (Games.Game.value_le_one _) ?_
  set σ : Strategy (BobQuestion V k q₁ q₂) (AliceQuestion H k q₁ q₂)
      (MatAnswer V k) (MatAnswer V k) :=
    (fun x => matProj x.1 (colorMat k χ), fun _ => colorMat k χ) with hσ
  have hall : ∀ z : BobQuestion V k q₁ q₂ × AliceQuestion H k q₁ q₂,
      (game1b H k q₁ q₂ 1 β hβ).wins z.1 z.2 (σ.1 z.1) (σ.2 z.2) := by
    intro z
    refine ⟨?_, ?_, ?_, rfl⟩
    · rw [hσ]
      show IsSymm (bilinOfMat (colorMat k χ))
      rw [bilinOfMat_colorMat]
      exact isSymm_rankOneForm _
    · exact naeSatisfyingBilin_colorMat hχ z.2.1
    · show bilinRank (bilinOfMat (colorMat k χ)) ≤ 1
      rw [bilinOfMat_colorMat]
      exact bilinRank_rankOneForm_le_one _
  have hwin : (game1b H k q₁ q₂ 1 β hβ).winProb σ = 1 := by
    unfold Game.winProb
    rw [FDist.prob_congr _ (fun z => iff_of_true (hall z) trivial)]
    exact FDist.prob_true _
  rw [← hwin]
  exact Game.strategyValue_le_value _ σ

/-! ## Lemma 4.24: from a `Game1b` strategy to a `Game1a` strategy -/

section Lemma424

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Step 3 of the proof of Lemma 4.24 of TR26-179**, the application of Corollary B.2: on an
"excellent" pair of questions the rank of Alice's form does not drop, and then every functional in
`image(T_f)` — in particular every entry of a tensor decomposition of `f` — restricts on `𝔽₂^{E'}`
to a functional in `image(T_g)`, where `g = f|_{𝔽₂^{E'} ⊗ 𝔽₂^{E'}}`. -/
theorem exists_restrictBilin_apply_eq (S : Finset ι)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (hrk : bilinRankOn (coordSubspace S) f = bilinRank f)
    (h : F2Vec ι →ₗ[ZMod 2] ZMod 2) (hh : h ∈ LinearMap.range f) :
    ∃ w : F2Vec ι, restrictBilin S f w = h.comp (coordProj S) := by
  obtain ⟨v, rfl⟩ := hh
  obtain ⟨u, huS, hu⟩ := exists_mem_forall_apply_eq_of_bilinRankOn_eq (coordSubspace S) f hrk v
  refine ⟨u, LinearMap.ext fun x => ?_⟩
  rw [restrictBilin_apply, coordProj_eq_self_iff.2 huS, ← hu]
  rfl

/-- Every value of a restricted form is already supported on `S`: `T_g w` reads only the
coordinates of `𝔽₂^S` (Remark 4.6 of TR26-179). -/
theorem supportedOn_restrictBilin_apply (S : Finset ι)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (w : F2Vec ι) :
    SupportedOn S (restrictBilin S f w) := by
  unfold SupportedOn
  refine LinearMap.ext fun x => ?_
  show f (coordProj S w) (coordProj S (coordProj S x)) = f (coordProj S w) (coordProj S x)
  rw [coordProj_coordProj]

/-- `image(T_g)` has exactly `2^{rank g}` elements, the counting bound used in Step 3 of the proof
of Lemma 4.24 of TR26-179. -/
theorem card_range_le_two_pow_bilinRank (g : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    Fintype.card (LinearMap.range g) = 2 ^ bilinRank g := by
  classical
  have := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range g)
  simpa [bilinRank, ZMod.card] using this

/-! ### Rank under a change of subspace

The fact about `bilinRankOn` that Step 1 of the proof of Lemma 4.24 of TR26-179 needs besides
the monotonicity `bilinRankOn_mono` of `Hardness.FourToOne.Prelim.BilinearForms`: the
reduction of Corollary B.3's witness set to the support of the form. -/

/-- A transport estimate for `bilinRankOn` (the rank bookkeeping behind Proposition B.1 of
TR26-179): if a linear map `φ : U → W` preserves all the values of `f`, then
`rank (f|_{U ⊗ U}) ≤ rank (f|_{W ⊗ W})`. -/
theorem bilinRankOn_le_of_hom {U W : Submodule (ZMod 2) (F2Vec ι)}
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (φ : U →ₗ[ZMod 2] W)
    (h : ∀ x y : U, f (x : F2Vec ι) (y : F2Vec ι) = f ((φ x : W) : F2Vec ι) ((φ y : W) : F2Vec ι)) :
    bilinRankOn U f ≤ bilinRankOn W f := by
  have hfac : f.restrict U = φ.dualMap ∘ₗ ((f.restrict W) ∘ₗ φ) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    exact h x y
  rw [bilinRankOn, hfac]
  calc Module.finrank (ZMod 2) (LinearMap.range (φ.dualMap ∘ₗ ((f.restrict W) ∘ₗ φ)))
      ≤ Module.finrank (ZMod 2) (LinearMap.range ((f.restrict W) ∘ₗ φ)) :=
        finrank_range_comp_le_left _ _
    _ ≤ Module.finrank (ZMod 2) (LinearMap.range (f.restrict W)) :=
        finrank_range_comp_le_right _ _

/-- If `f` is supported on `T` (Remark 4.6 of TR26-179: `f` is a form on `𝔽₂^T ⊗ 𝔽₂^T`), then only
the part of `S` inside `T` contributes to `rank (f|_{𝔽₂^S ⊗ 𝔽₂^S})`. -/
theorem bilinRankOn_coordSubspace_le_inter (S T : Finset ι)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (hf : restrictBilin T f = f) :
    bilinRankOn (coordSubspace S) f ≤ bilinRankOn (coordSubspace (S ∩ T)) f := by
  have hmem : ∀ x ∈ coordSubspace S, coordProj T x ∈ coordSubspace (S ∩ T) := by
    intro x hx
    rw [mem_coordSubspace_iff] at hx ⊢
    intro i hi
    by_cases hiT : i ∈ T
    · have hiS : i ∉ S := fun hiS => hi (Finset.mem_inter.2 ⟨hiS, hiT⟩)
      simp [hiT, hx i hiS]
    · simp [hiT]
  refine bilinRankOn_le_of_hom f ((coordProj T).restrict hmem) (fun x y => ?_)
  have := congrArg (fun g : LinearMap.BilinForm (ZMod 2) (F2Vec ι) =>
    g (x : F2Vec ι) (y : F2Vec ι)) hf
  simpa using this.symm

/-- **Corollary B.3 of TR26-179 for a form supported on `T`**: the coordinate set on which the
rank is already attained can be taken inside `T`.  This is the form Step 1 of the proof of
Lemma 4.24 needs, since the witness must be a subset of Alice's tripled set `E`. -/
theorem exists_coord_subset_bilinRankOn_eq_of_supported (T : Finset ι)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (hsymm : IsSymm f)
    (hf : restrictBilin T f = f) :
    ∃ S : Finset ι, S ⊆ T ∧ S.card ≤ bilinRank f ∧
      bilinRankOn (coordSubspace S) f = bilinRank f := by
  obtain ⟨S, hcard, hrk⟩ := exists_coord_subset_bilinRankOn_eq f hsymm
  refine ⟨S ∩ T, Finset.inter_subset_right, ?_, ?_⟩
  · exact le_trans (Finset.card_le_card Finset.inter_subset_left) hcard.le
  · refine le_antisymm (bilinRankOn_le_bilinRank _ _) ?_
    rw [← hrk]
    exact bilinRankOn_coordSubspace_le_inter S T f hf

/-- The triples of a tripled set that meet a set `S` are at most `|S|` many (Definition 4.1 of
TR26-179: the triples are pairwise disjoint). -/
theorem card_triples_meeting_le (E : Tripled ι) (S : Finset ι) :
    ({i : Fin E.numTriples | (E.triple i ∩ S).Nonempty} : Finset _).card ≤ S.card := by
  classical
  set I : Finset (Fin E.numTriples) :=
    {i : Fin E.numTriples | (E.triple i ∩ S).Nonempty} with hI
  have hsub : (I.biUnion fun i => E.triple i ∩ S) ⊆ S := by
    intro v hv
    obtain ⟨i, -, hv⟩ := Finset.mem_biUnion.1 hv
    exact (Finset.mem_inter.1 hv).2
  have hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (E.triple i ∩ S) (E.triple j ∩ S) := by
    intro i _ j _ hij
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left
        (Tripled.triple_disjoint hij))
  have hcard : (I.biUnion fun i => E.triple i ∩ S).card = ∑ i ∈ I, (E.triple i ∩ S).card :=
    Finset.card_biUnion hdisj
  calc I.card = ∑ _i ∈ I, 1 := by simp
    _ ≤ ∑ i ∈ I, (E.triple i ∩ S).card := by
        refine Finset.sum_le_sum fun i hi => ?_
        have : (E.triple i ∩ S).Nonempty := by
          rw [hI] at hi
          simpa using hi
        exact Finset.card_pos.2 this
    _ = (I.biUnion fun i => E.triple i ∩ S).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card hsub

/-! ### Step 1 of Lemma 4.24: the rank does not drop -/

open Probability
open scoped Classical in
/-- **Step 1 of the proof of Lemma 4.24 of TR26-179, conditioned on the advice.**  For a fixed
symmetric form `f` of rank at most `r` supported on `E`, the probability that the rank of `f`
drops on `𝔽₂^{E'}` is at most `4^{q₁+q₂} r β`.

This is Corollary B.3 — in the supported form `exists_coord_subset_bilinRankOn_eq_of_supported` —
combined with Proposition 4.7(b) (`one_sub_le_prob_triple_subset`) and a union bound over the at
most `rank f ≤ r` triples of `E` that meet the witness set. -/
theorem cond_prob_bilinRankOn_ne_le {q₁ q₂ r : ℕ} (E : Tripled ι) {β : NNReal} (hβ : β < 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι)
    (hpos : (outerJoint E q₁ q₂ β hβ.le).probNNReal (AdviceEvent A₁ A₂) ≠ 0)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (hsymm : IsSymm f)
    (hsupp : restrictBilin E.carrier f = f) (hrank : bilinRank f ≤ r) :
    ((outerJoint E q₁ q₂ β hβ.le).cond (AdviceEvent A₁ A₂) hpos).prob
        (fun x => bilinRankOn (coordSubspace x.1) f ≠ bilinRank f)
      ≤ (4 : ℝ) ^ (q₁ + q₂) * r * β := by
  classical
  set μ := (outerJoint E q₁ q₂ β hβ.le).cond (AdviceEvent A₁ A₂) hpos with hμ
  obtain ⟨S, hST, hScard, hSrk⟩ :=
    exists_coord_subset_bilinRankOn_eq_of_supported E.carrier f hsymm hsupp
  have hβ0 : (0 : ℝ) ≤ (β : ℝ) := β.coe_nonneg
  have hfour : (0 : ℝ) ≤ (4 : ℝ) ^ (q₁ + q₂) := by positivity
  -- Step A: the rank can only drop if some triple meeting `S` is not kept.
  have hstepA : μ.prob (fun x => bilinRankOn (coordSubspace x.1) f ≠ bilinRank f)
      ≤ μ.prob (fun x => ∃ i : Fin E.numTriples,
          (E.triple i ∩ S).Nonempty ∧ ¬ (E.triple i ⊆ x.1)) := by
    refine FDist.prob_mono _ (fun x hx => ?_)
    by_contra hcon
    push_neg at hcon
    have hSsub : S ⊆ x.1 := by
      intro v hv
      obtain ⟨p, -, hp⟩ := Finset.mem_image.1 (hST hv)
      have hvt : v ∈ E.triple p.1 := by rw [← hp]; exact Tripled.mem_triple p.1 p.2
      exact hcon p.1 ⟨v, Finset.mem_inter.2 ⟨hvt, hv⟩⟩ hvt
    exact hx (le_antisymm (bilinRankOn_le_bilinRank _ _)
      (hSrk ▸ bilinRankOn_mono (coordSubspace_mono hSsub) f))
  -- Step B: the union bound.
  have hstepB : μ.prob (fun x => ∃ i : Fin E.numTriples,
        (E.triple i ∩ S).Nonempty ∧ ¬ (E.triple i ⊆ x.1))
      ≤ ∑ i : Fin E.numTriples, μ.prob (fun x =>
          (E.triple i ∩ S).Nonempty ∧ ¬ (E.triple i ⊆ x.1)) :=
    FDist.prob_exists_le_sum _ _
  -- Step C: each summand, via Proposition 4.7(b).
  have hstepC : ∀ i : Fin E.numTriples, μ.prob (fun x =>
      (E.triple i ∩ S).Nonempty ∧ ¬ (E.triple i ⊆ x.1))
      ≤ if (E.triple i ∩ S).Nonempty then (4 : ℝ) ^ (q₁ + q₂) * (β : ℝ) else 0 := by
    intro i
    by_cases hi : (E.triple i ∩ S).Nonempty
    · rw [if_pos hi]
      have hb := one_sub_le_prob_triple_subset E hβ A₁ A₂ hpos i
      rw [FDist.prob_map_preimage] at hb
      have hnot : μ.prob (fun x => ¬ (E.triple i ⊆ x.1))
          = 1 - μ.prob (fun x => E.triple i ⊆ x.1) :=
        FDist.prob_not_eq_one_sub_prob _ _
      have hmono : μ.prob (fun x => (E.triple i ∩ S).Nonempty ∧ ¬ (E.triple i ⊆ x.1))
          ≤ μ.prob (fun x => ¬ (E.triple i ⊆ x.1)) :=
        FDist.prob_mono _ (fun x hx => hx.2)
      rw [hnot] at hmono
      linarith
    · rw [if_neg hi]
      have : μ.prob (fun x => (E.triple i ∩ S).Nonempty ∧ ¬ (E.triple i ⊆ x.1))
          = μ.prob (fun _ : Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι) => False) :=
        FDist.prob_congr _ (fun x => ⟨fun h => hi h.1, fun h => absurd h not_false⟩)
      rw [this, FDist.prob_of_false]
  -- Step D: at most `|S| ≤ rank f ≤ r` triples meet `S`.
  have hsum : (∑ i : Fin E.numTriples,
        if (E.triple i ∩ S).Nonempty then (4 : ℝ) ^ (q₁ + q₂) * (β : ℝ) else 0)
      ≤ (r : ℝ) * ((4 : ℝ) ^ (q₁ + q₂) * (β : ℝ)) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hcard : (Finset.univ.filter
        fun i : Fin E.numTriples => (E.triple i ∩ S).Nonempty).card ≤ r := by
      have := card_triples_meeting_le E S
      omega
    have : ((Finset.univ.filter
        fun i : Fin E.numTriples => (E.triple i ∩ S).Nonempty).card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hfinal := le_trans hstepA (le_trans hstepB
    (le_trans (Finset.sum_le_sum fun i _ => hstepC i) hsum))
  calc μ.prob (fun x => bilinRankOn (coordSubspace x.1) f ≠ bilinRank f)
      ≤ (r : ℝ) * ((4 : ℝ) ^ (q₁ + q₂) * (β : ℝ)) := hfinal
    _ = (4 : ℝ) ^ (q₁ + q₂) * r * β := by ring

open Probability
open scoped Classical in
/-- **Step 1 of the proof of Lemma 4.24 of TR26-179**, averaged over the advice.  For any table of
bilinear forms supported on `E`, the probability that the form is symmetric of rank at most `r`
and yet its rank drops on `𝔽₂^{E'}` is at most `4^{q₁+q₂} r β`.

The hypothesis `hsupp` is Definition 4.22's requirement that Alice return a form
`f : 𝔽₂^E ⊗ 𝔽₂^E → 𝔽₂`; in the ambient encoding of `Hardness.FourToOne.Prelim.Ambient` that is
a side condition rather than a consequence of the answer type, and it cannot be dropped; see the
docstring of `SupportedTable`. -/
theorem prob_bilinRankOn_ne_le {q₁ q₂ r : ℕ} (E : Tripled ι) {β : NNReal} (hβ : β < 1)
    (Fb : (Fin q₁ → F2Vec ι) → (Fin q₂ → F2Vec ι) → LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (hsupp : ∀ A₁ A₂, restrictBilin E.carrier (Fb A₁ A₂) = Fb A₁ A₂) :
    (outerJoint E q₁ q₂ β hβ.le).prob
        (fun x => IsSymm (Fb x.2.1 x.2.2) ∧ bilinRank (Fb x.2.1 x.2.2) ≤ r ∧
          bilinRankOn (coordSubspace x.1) (Fb x.2.1 x.2.2) ≠ bilinRank (Fb x.2.1 x.2.2))
      ≤ (4 : ℝ) ^ (q₁ + q₂) * r * β := by
  classical
  set μ := outerJoint E q₁ q₂ β hβ.le with hμ
  set C : ℝ := (4 : ℝ) ^ (q₁ + q₂) * r * β with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; positivity
  set Bad : Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι) → Prop :=
    fun x => IsSymm (Fb x.2.1 x.2.2) ∧ bilinRank (Fb x.2.1 x.2.2) ≤ r ∧
      bilinRankOn (coordSubspace x.1) (Fb x.2.1 x.2.2) ≠ bilinRank (Fb x.2.1 x.2.2) with hBad
  -- each advice fibre contributes at most `C` times its mass
  have hterm : ∀ z : (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι),
      μ.prob (fun x => x.2 = z ∧ Bad x) ≤ μ.prob (fun x => x.2 = z) * C := by
    intro z
    have hadv : ∀ x : Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι),
        x.2 = z ↔ AdviceEvent z.1 z.2 x := by
      intro x
      constructor
      · intro h; exact ⟨by rw [h], by rw [h]⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
    by_cases hp : μ.probNNReal (AdviceEvent z.1 z.2) = 0
    · have hz : μ.prob (fun x => x.2 = z) = 0 := by
        rw [FDist.prob_congr _ hadv, FDist.prob, hp, NNReal.coe_zero]
      have hle : μ.prob (fun x => x.2 = z ∧ Bad x) ≤ μ.prob (fun x => x.2 = z) :=
        FDist.prob_mono _ (fun x hx => hx.1)
      rw [hz] at hle ⊢
      simpa using hle
    · -- restrict to the fixed form `Fb z.1 z.2`
      have hfix : μ.prob (fun x => x.2 = z ∧ Bad x)
          ≤ μ.prob (fun x => AdviceEvent z.1 z.2 x ∧
              (IsSymm (Fb z.1 z.2) ∧ bilinRank (Fb z.1 z.2) ≤ r ∧
                bilinRankOn (coordSubspace x.1) (Fb z.1 z.2) ≠ bilinRank (Fb z.1 z.2))) := by
        refine FDist.prob_mono _ (fun x hx => ?_)
        obtain ⟨hx1, hx2⟩ := hx
        refine ⟨(hadv x).1 hx1, ?_⟩
        have : Fb x.2.1 x.2.2 = Fb z.1 z.2 := by rw [hx1]
        rw [hBad] at hx2
        rw [this] at hx2
        exact hx2
      refine le_trans hfix ?_
      by_cases hok : IsSymm (Fb z.1 z.2) ∧ bilinRank (Fb z.1 z.2) ≤ r
      · have hcond := cond_prob_bilinRankOn_ne_le (r := r) E hβ z.1 z.2 hp (Fb z.1 z.2)
          hok.1 (hsupp z.1 z.2) hok.2
        have heq := FDist.cond_prob_eq μ (AdviceEvent z.1 z.2)
          (fun x => bilinRankOn (coordSubspace x.1) (Fb z.1 z.2) ≠ bilinRank (Fb z.1 z.2)) hp
        have hpr : (0 : ℝ) < μ.prob (AdviceEvent z.1 z.2) := by
          rcases lt_or_eq_of_le (μ.prob_nonneg (AdviceEvent z.1 z.2)) with h | h
          · exact h
          · exact absurd (by
              rw [FDist.prob] at h
              exact_mod_cast h.symm) hp
        have hsplit : μ.prob (fun x => AdviceEvent z.1 z.2 x ∧
            bilinRankOn (coordSubspace x.1) (Fb z.1 z.2) ≠ bilinRank (Fb z.1 z.2))
            ≤ C * μ.prob (AdviceEvent z.1 z.2) := by
          have hcond' : (μ.cond (AdviceEvent z.1 z.2) hp).prob
              (fun x => bilinRankOn (coordSubspace x.1) (Fb z.1 z.2) ≠ bilinRank (Fb z.1 z.2))
              ≤ (4 : ℝ) ^ (q₁ + q₂) * r * β := hcond
          clear hcond
          rename' hcond' => hcond
          rw [eq_div_iff (ne_of_gt hpr)] at heq
          rw [← heq, hC]
          exact mul_le_mul_of_nonneg_right hcond hpr.le
        have hmono2 : μ.prob (fun x => AdviceEvent z.1 z.2 x ∧
              (IsSymm (Fb z.1 z.2) ∧ bilinRank (Fb z.1 z.2) ≤ r ∧
                bilinRankOn (coordSubspace x.1) (Fb z.1 z.2) ≠ bilinRank (Fb z.1 z.2)))
            ≤ μ.prob (fun x => AdviceEvent z.1 z.2 x ∧
                bilinRankOn (coordSubspace x.1) (Fb z.1 z.2) ≠ bilinRank (Fb z.1 z.2)) :=
          FDist.prob_mono _ (fun x hx => ⟨hx.1, hx.2.2.2⟩)
        have hzz : μ.prob (fun x => x.2 = z) = μ.prob (AdviceEvent z.1 z.2) :=
          FDist.prob_congr _ hadv
        rw [hzz]
        calc _ ≤ _ := hmono2
          _ ≤ C * μ.prob (AdviceEvent z.1 z.2) := hsplit
          _ = μ.prob (AdviceEvent z.1 z.2) * C := by ring
      · have : μ.prob (fun x => AdviceEvent z.1 z.2 x ∧
              (IsSymm (Fb z.1 z.2) ∧ bilinRank (Fb z.1 z.2) ≤ r ∧
                bilinRankOn (coordSubspace x.1) (Fb z.1 z.2) ≠ bilinRank (Fb z.1 z.2)))
            = μ.prob (fun _ : Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι) => False) :=
          FDist.prob_congr _ (fun x =>
            ⟨fun h => hok ⟨h.2.1, h.2.2.1⟩, fun h => absurd h not_false⟩)
        rw [this, FDist.prob_of_false]
        have := μ.prob_nonneg (fun x => x.2 = z)
        positivity
  -- sum the fibres
  have hmass : (∑ z : (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι),
      μ.prob (fun x => x.2 = z)) = 1 := by
    have h := FDist.prob_split μ (fun x => x.2) (fun _ => True)
    rw [FDist.prob_true] at h
    rw [h]
    exact Finset.sum_congr rfl fun z _ =>
      FDist.prob_congr _ (fun x => ⟨fun hx => ⟨hx, trivial⟩, fun hx => hx.1⟩)
  calc μ.prob Bad = ∑ z, μ.prob (fun x => x.2 = z ∧ Bad x) :=
        FDist.prob_split μ (fun x => x.2) Bad
    _ ≤ ∑ z, μ.prob (fun x => x.2 = z) * C := Finset.sum_le_sum fun z _ => hterm z
    _ = (∑ z, μ.prob (fun x => x.2 = z)) * C := by rw [Finset.sum_mul]
    _ = C := by rw [hmass, one_mul]

end Lemma424

/-- Step 1 of the proof of Lemma 4.24 of TR26-179: a "good" pair of questions is one on which the
verifier of `Game1b` accepts the pair of strategies `(G, F)`. -/
def IsGoodPair {H : Hypergraph3 V} {k q₁ q₂ : ℕ}
    (G : BobQuestion V k q₁ q₂ → MatAnswer V k)
    (F : AliceQuestion H k q₁ q₂ → MatAnswer V k)
    (z : BobQuestion V k q₁ q₂ × AliceQuestion H k q₁ q₂) : Prop :=
  G z.1 = matProj z.1.1 (F z.2)

/-- Step 1 of the proof of Lemma 4.24 of TR26-179: a pair of questions is "excellent" if it is
good and the rank of Alice's form does not drop on Bob's space. -/
def IsExcellentPair {H : Hypergraph3 V} {k q₁ q₂ : ℕ}
    (G : BobQuestion V k q₁ q₂ → MatAnswer V k)
    (F : AliceQuestion H k q₁ q₂ → MatAnswer V k)
    (z : BobQuestion V k q₁ q₂ × AliceQuestion H k q₁ q₂) : Prop :=
  IsGoodPair G F z ∧
    bilinRankOn (coordSubspace z.1.1) (bilinOfMat (F z.2)) = bilinRank (bilinOfMat (F z.2))

/-- Alice's table returns only forms on `𝔽₂^E ⊗ 𝔽₂^E`: every answer matrix vanishes outside
`E × E`, where `E` is the tripled set of her question.

Definition 4.22 of TR26-179 asks Alice for a bilinear form `f : 𝔽₂^E ⊗ 𝔽₂^E → 𝔽₂`.  In the
ambient encoding (Remark 4.6, `Hardness.FourToOne.Prelim.Ambient`) her answer is a matrix over all
of `𝒱(H,k)`, so this is a side condition. Without it Step 1 of the proof of Lemma 4.24 fails:
adding `e_w ⊗ e_w` for a vertex `w ∉ E` to a rank-one NAE-satisfying form changes neither
symmetry, nor NAE-satisfaction (Definition 4.11 only reads the coordinates of `E`), nor Bob's
required answer `f|_{𝔽₂^{E'}}`, but it raises `rank f` by one while leaving
`rank (f|_{𝔽₂^{E'}})` unchanged, so the "excellent" event becomes null while the win probability
stays `1`.  Every strategy can be normalised to satisfy `SupportedTable` without decreasing its
win probability (`supportedTable_matProjTable`, `winProb_le_winProb_matProjTable`). -/
def SupportedTable {H : Hypergraph3 V} {k q₁ q₂ : ℕ}
    (F : AliceQuestion H k q₁ q₂ → MatAnswer V k) : Prop :=
  ∀ y, matProj (questionTripled y).carrier (F y) = F y

/-- Definition 4.4 of TR26-179: a thinning `E' ~ Thin_β(E)` is a subset of `E`, so every
`(E', A_in, A_mid)` in the support of `𝒥_out(E,q₁,q₂,β)` has `E' ⊆ E`. -/
theorem fst_subset_carrier_of_outerJoint {ι : Type*} [Fintype ι] [DecidableEq ι] {q₁ q₂ : ℕ}
    (E : Tripled ι) {β : NNReal} (hβ : β ≤ 1)
    {x : Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι)}
    (hx : (outerJoint E q₁ q₂ β hβ).p x ≠ 0) : x.1 ⊆ E.carrier := by
  classical
  rw [outerJoint, FDist.bind_apply] at hx
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨hS1, hS2⟩ := mul_ne_zero_iff.1 hS
  have hxS : x.1 = S := by
    rw [FDist.map_apply] at hS2
    obtain ⟨A, -, hA⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS2
    by_cases h : (S, A.1, A.2) = x
    · rw [← h]
    · simp [h] at hA
  rw [hxS, thin, FDist.map_apply] at *
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS1
  by_cases h : thinSet E c = S
  · rw [← h]; exact thinSet_subset_carrier E c
  · simp [h] at hc

/-- Step 2 of Definition 4.16 of TR26-179: Bob's set `E'` is always a subset of Alice's set `E`. -/
theorem fst_subset_carrier_of_game1aQuestions {H : Hypergraph3 V} {k q₁ q₂ : ℕ} {β : NNReal}
    (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)]
    {z : BobQuestion V k q₁ q₂ × AliceQuestion H k q₁ q₂}
    (hz : (game1aQuestions H k q₁ q₂ β hβ).p z ≠ 0) :
    z.1.1 ⊆ (questionTripled z.2).carrier := by
  classical
  rw [game1aQuestions, FDist.bind_apply] at hz
  obtain ⟨E, -, hE⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨-, h2⟩ := mul_ne_zero_iff.1 hE
  rw [FDist.map_apply] at h2
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  by_cases h : ((x.1, x.2.1, x.2.2), (E, x.2.1, x.2.2)) = z
  · rw [← h]
    exact fst_subset_carrier_of_outerJoint (tripledOf E) hβ (by simpa [h] using hx)
  · simp [h] at hx

/-! ### Normalising Alice's table to Definition 4.22's answer space -/

/-- `matProj` is idempotent. -/
theorem matProj_matProj {ι : Type*} [DecidableEq ι] (S : Finset ι) (X : ι → ι → ZMod 2) :
    matProj S (matProj S X) = matProj S X := by
  funext u v
  unfold matProj
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

/-- Projecting twice, to a smaller set second, is projecting once. -/
theorem matProj_matProj_of_subset {ι : Type*} [DecidableEq ι] {S T : Finset ι} (h : S ⊆ T)
    (X : ι → ι → ZMod 2) : matProj S (matProj T X) = matProj S X := by
  funext u v
  unfold matProj
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · simp [hu, hv, h hu, h hv]
    · simp [hu, hv]
  · simp [hu]

/-- Restriction does not increase the rank of a bilinear form (Proposition B.1 of TR26-179, in the
coordinate-projection picture). -/
theorem bilinRank_restrictBilin_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    bilinRank (restrictBilin S f) ≤ bilinRank f := by
  have hfac : restrictBilin S f = (coordProj S).dualMap ∘ₗ (f ∘ₗ coordProj S) :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  rw [bilinRank, hfac]
  calc Module.finrank (ZMod 2) (LinearMap.range ((coordProj S).dualMap ∘ₗ (f ∘ₗ coordProj S)))
      ≤ Module.finrank (ZMod 2) (LinearMap.range (f ∘ₗ coordProj S)) :=
        finrank_range_comp_le_left _ _
    _ ≤ Module.finrank (ZMod 2) (LinearMap.range f) := finrank_range_comp_le_right _ _

/-- A restriction of a symmetric form is symmetric. -/
theorem isSymm_restrictBilin {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    {f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)} (hf : IsSymm f) : IsSymm (restrictBilin S f) :=
  fun x y => hf _ _

/-- Definition 4.22 of TR26-179: Alice's table, normalised to return a form on `𝔽₂^E ⊗ 𝔽₂^E`. -/
def matProjTable {H : Hypergraph3 V} {k q₁ q₂ : ℕ}
    (F : AliceQuestion H k q₁ q₂ → MatAnswer V k) : AliceQuestion H k q₁ q₂ → MatAnswer V k :=
  fun y => matProj (questionTripled y).carrier (F y)

theorem supportedTable_matProjTable {H : Hypergraph3 V} {k q₁ q₂ : ℕ}
    (F : AliceQuestion H k q₁ q₂ → MatAnswer V k) : SupportedTable (matProjTable F) :=
  fun y => matProj_matProj _ _

/-- Normalising Alice's table to Definition 4.22's answer space does not lower the win
probability: Bob never sees a coordinate outside `E`, and restriction preserves symmetry and
NAE-satisfaction while not increasing the rank. -/
theorem winProb_le_winProb_matProjTable {H : Hypergraph3 V} {k q₁ q₂ r : ℕ} {β : NNReal}
    (hβ : β ≤ 1) [Nonempty (EdgeChoice H k)]
    (G : BobQuestion V k q₁ q₂ → MatAnswer V k) (F : AliceQuestion H k q₁ q₂ → MatAnswer V k) :
    (game1b H k q₁ q₂ r β hβ).winProb (G, F)
      ≤ (game1b H k q₁ q₂ r β hβ).winProb (G, matProjTable F) := by
  classical
  refine FDist.prob_mono_of_support _ (fun z hz hacc => ?_)
  have hacc2 : (game1b H k q₁ q₂ r β hβ).accept z.1 z.2 (G z.1) (F z.2) := hacc
  obtain ⟨hsymm, hnae, hrank, hproj⟩ := hacc2
  have hsub : z.1.1 ⊆ (questionTripled z.2).carrier :=
    fst_subset_carrier_of_game1aQuestions hβ hz
  have hb : bilinOfMat (matProjTable F z.2)
      = restrictBilin (questionTripled z.2).carrier (bilinOfMat (F z.2)) := by
    simp only [matProjTable]
    rw [bilinOfMat_matProj]
  show (game1b H k q₁ q₂ r β hβ).accept z.1 z.2 (G z.1) (matProjTable F z.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb]; exact isSymm_restrictBilin _ hsymm
  · intro i
    have hmem : ∀ j : Fin 3, (questionTripled z.2).vert i j ∈ (questionTripled z.2).carrier :=
      fun j => Tripled.mem_carrier i j
    have hcoeff : ∀ j j' : Fin 3,
        matProjTable F z.2 ((questionTripled z.2).vert i j) ((questionTripled z.2).vert i j')
          = F z.2 ((questionTripled z.2).vert i j) ((questionTripled z.2).vert i j') := by
      intro j j'
      simp [matProjTable, matProj, hmem j, hmem j']
    have h := hnae i
    rw [coeffMat_bilinOfMat] at h ⊢
    rw [naeMat, hcoeff 0 0, hcoeff 1 1, hcoeff 2 2, hcoeff 0 1, hcoeff 1 2, hcoeff 2 0]
    rw [naeMat] at h
    exact h
  · rw [hb]
    exact le_trans (bilinRank_restrictBilin_le _ _) hrank
  · rw [hproj]
    simp only [matProjTable]
    rw [matProj_matProj_of_subset hsub]

/-- Step 1 of the proof of Lemma 4.24 of TR26-179, in the form Steps 2 and 3 use: the pair of
questions is not merely "excellent" but *accepted*, so Alice's form is symmetric,
NAE-satisfying and of rank at most `r`. -/
def IsExcellentAccept {H : Hypergraph3 V} {k q₁ q₂ r : ℕ} {β : NNReal} (hβ : β ≤ 1)
    [Nonempty (EdgeChoice H k)]
    (G : BobQuestion V k q₁ q₂ → MatAnswer V k)
    (F : AliceQuestion H k q₁ q₂ → MatAnswer V k)
    (z : BobQuestion V k q₁ q₂ × AliceQuestion H k q₁ q₂) : Prop :=
  (game1b H k q₁ q₂ r β hβ).accept z.1 z.2 (G z.1) (F z.2) ∧
    bilinRankOn (coordSubspace z.1.1) (bilinOfMat (F z.2)) = bilinRank (bilinOfMat (F z.2))

open Probability
open scoped Classical in
/-- **Step 1 of the proof of Lemma 4.24 of TR26-179**: a random pair of questions is accepted and
"excellent" with probability at least `val(Game1b) - 4^{q₁+q₂} r β`.

The hypothesis `hF` is Definition 4.22's "Alice returns a form on `𝔽₂^E ⊗ 𝔽₂^E`"; see
`SupportedTable` for why it cannot be dropped in the ambient encoding. -/
theorem prob_isExcellentAccept_ge {H : Hypergraph3 V} {k q₁ q₂ r : ℕ} {β : NNReal} (hβ : β < 1)
    [Nonempty (EdgeChoice H k)]
    (G : BobQuestion V k q₁ q₂ → MatAnswer V k) (F : AliceQuestion H k q₁ q₂ → MatAnswer V k)
    (hF : SupportedTable F) :
    (game1b H k q₁ q₂ r β hβ.le).winProb (G, F) - (4 : ℝ) ^ (q₁ + q₂) * r * β
      ≤ (game1aQuestions H k q₁ q₂ β hβ.le).prob
          (fun z => IsExcellentAccept (r := r) hβ.le G F z) := by
  classical
  set μ := game1aQuestions H k q₁ q₂ β hβ.le with hμ
  set Bad : BobQuestion V k q₁ q₂ × AliceQuestion H k q₁ q₂ → Prop := fun z =>
    IsSymm (bilinOfMat (F z.2)) ∧ bilinRank (bilinOfMat (F z.2)) ≤ r ∧
      bilinRankOn (coordSubspace z.1.1) (bilinOfMat (F z.2)) ≠ bilinRank (bilinOfMat (F z.2))
    with hBadDef
  -- (i) the rank-drop event is rare
  have hBad : μ.prob Bad ≤ (4 : ℝ) ^ (q₁ + q₂) * r * β := by
    rw [hμ, game1aQuestions, FDist.prob_bind]
    refine FDist.weighted_sum_le _ _ (fun E => ?_)
    rw [FDist.prob_map_preimage]
    have hsupp : ∀ (A₁ : Fin q₁ → F2Vec (VertexIndex V k))
        (A₂ : Fin q₂ → F2Vec (VertexIndex V k)),
        restrictBilin (tripledOf E).carrier (bilinOfMat (F (E, A₁, A₂)))
          = bilinOfMat (F (E, A₁, A₂)) := by
      intro A₁ A₂
      rw [← bilinOfMat_matProj]
      exact congrArg bilinOfMat (hF (E, A₁, A₂))
    have := prob_bilinRankOn_ne_le (r := r) (tripledOf E) hβ
      (fun A₁ A₂ => bilinOfMat (F (E, A₁, A₂))) hsupp
    exact this
  -- (ii) an accepting pair which is not rank-dropping is excellent
  have himp : ∀ z, (game1b H k q₁ q₂ r β hβ.le).wins z.1 z.2 (G z.1) (F z.2) →
      IsExcellentAccept (r := r) hβ.le G F z ∨ Bad z := by
    intro z hz
    have hz' := hz
    obtain ⟨hsymm, -, hrank, -⟩ := hz'
    by_cases hrk : bilinRankOn (coordSubspace z.1.1) (bilinOfMat (F z.2))
        = bilinRank (bilinOfMat (F z.2))
    · exact Or.inl ⟨hz, hrk⟩
    · exact Or.inr ⟨hsymm, hrank, hrk⟩
  have hsplit : μ.prob (fun z => (game1b H k q₁ q₂ r β hβ.le).wins z.1 z.2 (G z.1) (F z.2))
      ≤ μ.prob (fun z => IsExcellentAccept (r := r) hβ.le G F z) + μ.prob Bad := by
    refine le_trans (FDist.prob_mono _ himp) ?_
    exact FDist.prob_or_le_add' μ (fun z => IsExcellentAccept (r := r) hβ.le G F z) Bad
  have hwin : (game1b H k q₁ q₂ r β hβ.le).winProb (G, F)
      = μ.prob (fun z => (game1b H k q₁ q₂ r β hβ.le).wins z.1 z.2 (G z.1) (F z.2)) := rfl
  rw [hwin]
  linarith

open Probability
open scoped Classical in
/-- **Step 1 of the proof of Lemma 4.24 of TR26-179**: a random pair of questions is "excellent"
with probability at least `val(Game1b) - 4^{q₁+q₂} r β`.

The hypothesis `hF` is Definition 4.22's "Alice returns a form on `𝔽₂^E ⊗ 𝔽₂^E`"; see
`SupportedTable` for why it cannot be dropped in the ambient encoding. -/
theorem prob_isExcellentPair_ge {H : Hypergraph3 V} {k q₁ q₂ r : ℕ} {β : NNReal} (hβ : β < 1)
    [Nonempty (EdgeChoice H k)]
    (G : BobQuestion V k q₁ q₂ → MatAnswer V k) (F : AliceQuestion H k q₁ q₂ → MatAnswer V k)
    (hF : SupportedTable F) :
    (game1b H k q₁ q₂ r β hβ.le).winProb (G, F) - (4 : ℝ) ^ (q₁ + q₂) * r * β
      ≤ (game1aQuestions H k q₁ q₂ β hβ.le).prob (fun z => IsExcellentPair G F z) := by
  classical
  refine le_trans (prob_isExcellentAccept_ge (r := r) hβ G F hF) ?_
  exact FDist.prob_mono _ (fun z hz => ⟨hz.1.2.2.2, hz.2⟩)

/-! ### Steps 2 and 3 of Lemma 4.24: Bob samples uniformly from `image(T_g)` -/

/-- The fibres of `T_g` are cosets of `ker T_g` (Step 3 of the proof of Lemma 4.24 of TR26-179). -/
def fiberEquivKer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (v₀ : F2Vec ι) :
    {v : F2Vec ι // g v = g v₀} ≃ LinearMap.ker g := by
  refine Equiv.mk (fun v => ⟨v.1 - v₀, ?_⟩) (fun x => ⟨x.1 + v₀, ?_⟩) ?_ ?_
  · have := v.2
    simp [LinearMap.mem_ker, map_sub, this]
  · have hx : g (x : F2Vec ι) = 0 := by simpa [LinearMap.mem_ker] using x.2
    simp [map_add, hx]
  · intro v; apply Subtype.ext; simp
  · intro x; apply Subtype.ext; simp

/-- Step 3 of the proof of Lemma 4.24 of TR26-179: a fibre of `T_g` takes up a `2^{-rank g}`
fraction of `𝔽₂^ι`. -/
theorem card_fiber_mul_two_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (v₀ : F2Vec ι)
    [DecidablePred fun v : F2Vec ι => g v = g v₀] :
    (Finset.univ.filter fun v : F2Vec ι => g v = g v₀).card * 2 ^ bilinRank g
      = Fintype.card (F2Vec ι) := by
  classical
  have hfil : (Finset.univ.filter fun v : F2Vec ι => g v = g v₀).card
      = Fintype.card (LinearMap.ker g) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (fiberEquivKer g v₀)
  have hker : Fintype.card (LinearMap.ker g)
      = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker g) := by
    simpa [ZMod.card] using
      Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker g)
  have hall : Fintype.card (F2Vec ι) = 2 ^ Module.finrank (ZMod 2) (F2Vec ι) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := F2Vec ι)
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hbr : bilinRank g = Module.finrank (ZMod 2) (LinearMap.range g) := rfl
  rw [hfil, hker, hall, hbr, ← pow_add]
  congr 1
  omega

/-- Step 3 of the proof of Lemma 4.24 of TR26-179: a uniform `w ∈ 𝔽₂^ι` lands in a prescribed
fibre of `T_g` with probability `2^{-rank g} ≥ 2^{-r}`. -/
theorem prob_uniform_fiber_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (g : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (hg : bilinRank g ≤ r) (v₀ : F2Vec ι) :
    1 / (2 : ℝ) ^ r ≤ (FDist.uniform (F2Vec ι)).prob (fun v => g v = g v₀) := by
  classical
  rw [FDist.uniform_prob_eq_average_indicator]
  have hsum : (∑ a : F2Vec ι, if g a = g v₀ then (1 : ℝ) else 0)
      = ((Finset.univ.filter fun v : F2Vec ι => g v = g v₀).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  rw [hsum]
  set N : ℕ := (Finset.univ.filter fun v : F2Vec ι => g v = g v₀).card with hN
  set C : ℕ := Fintype.card (F2Vec ι) with hC
  have hkey : N * 2 ^ bilinRank g = C := card_fiber_mul_two_pow g v₀
  have hCpos : (0 : ℝ) < (C : ℝ) := by
    rw [hC]; exact_mod_cast Fintype.card_pos
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [le_div_iff₀ hCpos, div_mul_eq_mul_div, div_le_iff₀ h2r, one_mul]
  have hle : (C : ℝ) ≤ (N : ℝ) * 2 ^ r := by
    have : (N : ℝ) * 2 ^ bilinRank g ≤ (N : ℝ) * 2 ^ r := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hg) (by positivity)
    calc (C : ℝ) = (N : ℝ) * 2 ^ bilinRank g := by exact_mod_cast hkey.symm
      _ ≤ (N : ℝ) * 2 ^ r := this
  linarith

/-- A `μ`-average of an indicator is the probability of the event. -/
theorem sum_mul_ite {α : Type*} [Fintype α] (μ : FDist α) (P : α → Prop) [DecidablePred P]
    (c : ℝ) : (∑ a, (μ.p a : ℝ) * (if P a then c else 0)) = c * μ.prob P := by
  classical
  rw [FDist.prob, FDist.probNNReal, NNReal.coe_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P a <;> simp [h, mul_comm]

/-- Restricting a linear functional to `𝔽₂^S` is `coordProj S` on coefficient vectors
(Remark 4.6 of TR26-179). -/
theorem coeffVec_comp_coordProj {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (h : F2Vec ι →ₗ[ZMod 2] ZMod 2) :
    coeffVec (h.comp (coordProj S)) = coordProj S (coeffVec h) := by
  funext u
  show h (coordProj S (Pi.single u 1)) = (if u ∈ S then coeffVec h u else 0)
  rw [coordProj_single]
  by_cases hu : u ∈ S
  · simp [hu, coeffVec]
  · simp [hu]

open Probability
open scoped Classical in
/-- Finite Fubini for a shared-randomness average of win probabilities, in game form. -/
theorem sum_winProb_comm {X Y A B R : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype R] (Gm : Game X Y A B) (ρ : FDist R) (sa : R → X → A) (sb : Y → B) :
    (∑ w, (ρ.p w : ℝ) * Gm.winProb (sa w, sb))
      = ∑ z, (Gm.q.p z : ℝ) * ρ.prob (fun w => Gm.wins z.1 z.2 (sa w z.1) (sb z.2)) := by
  classical
  exact FDist.sum_prob_comm ρ Gm.q (fun w z => Gm.wins z.1 z.2 (sa w z.1) (sb z.2))

open Probability
open scoped Classical in
/-- **Lemma 4.24 of TR26-179**:
`val(Game1a[H,k,q₁,q₂,2r,β]) ≥ 4^{-r²}(val(Game1b[H,k,q₁,q₂,r,β]) - 4^{q₁+q₂} r β)`.

The proof is the paper's three steps.  Step 1 is `prob_isExcellentAccept_ge`.  Step 2 turns an
optimal `Game1b` strategy into a `Game1a[…,2r,…]` strategy for Alice via Lemma B.4
(`exists_jointlyNAEVec_isTensorDecompositionVec`).  Step 3 has Bob sample `2r` functionals
uniformly from `image(T_g)`, realised as `w ↦ T_g w` on `2r` independent uniform vectors
(`prob_uniform_fiber_ge`, `FDist.prob_pi_forall`); `Game.randomized_strategies_do_not_help` then
converts the average over Bob's randomness into a lower bound on the value. -/
theorem value_game1a_ge_value_game1b {H : Hypergraph3 V} {k q₁ q₂ r : ℕ} {β : NNReal}
    (hβ : β < 1) [Nonempty (EdgeChoice H k)] (hr : 0 < r) :
    ((4 : ℝ) ^ (r * r))⁻¹ *
        ((game1b H k q₁ q₂ r β hβ.le).value - (4 : ℝ) ^ (q₁ + q₂) * r * β)
      ≤ (game1a H k q₁ q₂ (2 * r) β hβ.le).value := by
  classical
  obtain ⟨⟨G, F0⟩, hσ⟩ := Games.Game.exists_winProb_eq_value (game1b H k q₁ q₂ r β hβ.le)
  have hFsup : SupportedTable (matProjTable F0) := supportedTable_matProjTable F0
  have hstep1 : (game1b H k q₁ q₂ r β hβ.le).value - (4 : ℝ) ^ (q₁ + q₂) * r * β
      ≤ (game1aQuestions H k q₁ q₂ β hβ.le).prob
          (fun z => IsExcellentAccept (r := r) hβ.le G (matProjTable F0) z) := by
    refine le_trans ?_ (prob_isExcellentAccept_ge (r := r) hβ G (matProjTable F0) hFsup)
    have hval := winProb_le_winProb_matProjTable (r := r) hβ.le G F0
    rw [← hσ]
    linarith
  set F : AliceQuestion H k q₁ q₂ → MatAnswer V k := matProjTable F0 with hFdef
  set μ : FDist (BobQuestion V k q₁ q₂ × AliceQuestion H k q₁ q₂) :=
    game1aQuestions H k q₁ q₂ β hβ.le with hμ
  -- Step 2: Alice's derived strategy.
  have hex : ∀ y : AliceQuestion H k q₁ q₂, ∃ a : AnswerTuple V k (2 * r),
      (IsSymm (bilinOfMat (F y)) ∧
        NAESatisfyingBilin (questionTripled y) (bilinOfMat (F y)) ∧
        bilinRank (bilinOfMat (F y)) ≤ r) →
      (IsTensorDecompositionVec (bilinOfMat (F y)) a ∧ JointlyNAEVec (questionTripled y) a) := by
    intro y
    by_cases h : IsSymm (bilinOfMat (F y)) ∧
        NAESatisfyingBilin (questionTripled y) (bilinOfMat (F y)) ∧
        bilinRank (bilinOfMat (F y)) ≤ r
    · obtain ⟨a, ha1, ha2⟩ := exists_jointlyNAEVec_isTensorDecompositionVec
        (questionTripled y) (bilinOfMat (F y)) h.1 h.2.2 h.2.1
      exact ⟨a, fun _ => ⟨ha1, ha2⟩⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose alice halice using hex
  -- Step 3: Bob's derived (randomized) strategy.
  set ρ : FDist (Fin (2 * r) → F2Vec (VertexIndex V k)) :=
    FDist.pi (fun _ : Fin (2 * r) => FDist.uniform (F2Vec (VertexIndex V k))) with hρ
  set bob : (Fin (2 * r) → F2Vec (VertexIndex V k)) →
      BobQuestion V k q₁ q₂ → AnswerTuple V k (2 * r) :=
    fun w x i => coeffVec (bilinOfMat (G x) (w i)) with hbob
  have hpow : (0 : ℝ) < (4 : ℝ) ^ (r * r) := by positivity
  -- the per-question estimate of Step 3
  have hkey : ∀ z, IsExcellentAccept (r := r) hβ.le G F z →
      ((4 : ℝ) ^ (r * r))⁻¹ ≤ ρ.prob (fun w =>
        (game1a H k q₁ q₂ (2 * r) β hβ.le).wins z.1 z.2 (bob w z.1) (alice z.2)) := by
    intro z hz
    obtain ⟨hacc, hrk⟩ := hz
    obtain ⟨hsymm, hnae, hrank, hproj⟩ := hacc
    obtain ⟨hdec, hjoint⟩ := halice z.2 ⟨hsymm, hnae, hrank⟩
    have hdec' : IsTensorDecomposition (bilinOfMat (F z.2))
        (funsOfCoeffTuple (alice z.2)) := hdec
    have hg : bilinOfMat (G z.1) = restrictBilin z.1.1 (bilinOfMat (F z.2)) := by
      rw [hproj, bilinOfMat_matProj]
    have hw : ∀ i : Fin (2 * r), ∃ v : F2Vec (VertexIndex V k),
        restrictBilin z.1.1 (bilinOfMat (F z.2)) v
          = (funOfCoeff (alice z.2 i)).comp (coordProj z.1.1) := by
      intro i
      refine exists_restrictBilin_apply_eq z.1.1 (bilinOfMat (F z.2)) hrk _ ?_
      refine hdec'.mem_range _ ?_
      refine List.mem_map.2 ⟨alice z.2 i, ?_, rfl⟩
      exact List.mem_ofFn.2 ⟨i, rfl⟩
    choose w₀ hw₀ using hw
    have hsub : ∀ w : Fin (2 * r) → F2Vec (VertexIndex V k),
        (∀ i, bilinOfMat (G z.1) (w i) = bilinOfMat (G z.1) (w₀ i)) →
        (game1a H k q₁ q₂ (2 * r) β hβ.le).wins z.1 z.2 (bob w z.1) (alice z.2) := by
      intro w hwi
      refine ⟨hjoint, fun i => ?_⟩
      show coeffVec (bilinOfMat (G z.1) (w i)) = coordProj z.1.1 (alice z.2 i)
      rw [hwi i, hg, hw₀ i, coeffVec_comp_coordProj, coeffVec_funOfCoeff]
    refine le_trans ?_ (FDist.prob_mono _ hsub)
    have hgr : bilinRank (bilinOfMat (G z.1)) ≤ r := by
      rw [hg]
      exact le_trans (bilinRank_restrictBilin_le _ _) hrank
    have hprod : ρ.prob (fun w => ∀ i, bilinOfMat (G z.1) (w i) = bilinOfMat (G z.1) (w₀ i))
        = ∏ _i : Fin (2 * r), (FDist.uniform (F2Vec (VertexIndex V k))).prob
            (fun v => bilinOfMat (G z.1) v = bilinOfMat (G z.1) (w₀ _i)) := by
      rw [hρ]
      exact FDist.prob_pi_forall _ (fun i v => bilinOfMat (G z.1) v = bilinOfMat (G z.1) (w₀ i))
    rw [hprod]
    have h4 : (4 : ℝ) ^ (r * r) = ((2 : ℝ) ^ r) ^ (2 * r) := by
      have e1 : ((2 : ℝ) ^ r) ^ (2 * r) = (2 : ℝ) ^ (r * (2 * r)) := (pow_mul 2 r (2 * r)).symm
      have e2 : (2 : ℝ) ^ (2 * (r * r)) = (4 : ℝ) ^ (r * r) := by
        rw [pow_mul]; norm_num
      rw [e1, ← e2]
      congr 1
      ring
    have hconst : ((4 : ℝ) ^ (r * r))⁻¹ = ∏ _i : Fin (2 * r), 1 / (2 : ℝ) ^ r := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow, one_div, h4]
    rw [hconst]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
    exact prob_uniform_fiber_ge (bilinOfMat (G z.1)) hgr (w₀ i)
  -- Fubini, and the shared-randomness bound
  have hfub := sum_winProb_comm (game1a H k q₁ q₂ (2 * r) β hβ.le) ρ bob alice
  have hrand := Game.randomized_strategies_do_not_help
    (game1a H k q₁ q₂ (2 * r) β hβ.le) ρ bob (fun _ => alice)
  have hsum : ((4 : ℝ) ^ (r * r))⁻¹ * μ.prob (fun z => IsExcellentAccept (r := r) hβ.le G F z)
      ≤ ∑ z, (μ.p z : ℝ) * ρ.prob (fun w =>
          (game1a H k q₁ q₂ (2 * r) β hβ.le).wins z.1 z.2 (bob w z.1) (alice z.2)) := by
    rw [← sum_mul_ite μ (fun z => IsExcellentAccept (r := r) hβ.le G F z)
      (((4 : ℝ) ^ (r * r))⁻¹)]
    refine Finset.sum_le_sum fun z _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hz : IsExcellentAccept (r := r) hβ.le G F z
    · rw [if_pos hz]
      exact hkey z hz
    · rw [if_neg hz]
      exact ρ.prob_nonneg _
  calc ((4 : ℝ) ^ (r * r))⁻¹ *
        ((game1b H k q₁ q₂ r β hβ.le).value - (4 : ℝ) ^ (q₁ + q₂) * r * β)
      ≤ ((4 : ℝ) ^ (r * r))⁻¹ *
          μ.prob (fun z => IsExcellentAccept (r := r) hβ.le G F z) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ ≤ ∑ z, (μ.p z : ℝ) * ρ.prob (fun w =>
          (game1a H k q₁ q₂ (2 * r) β hβ.le).wins z.1 z.2 (bob w z.1) (alice z.2)) := hsum
    _ = ∑ w, (ρ.p w : ℝ) *
          (game1a H k q₁ q₂ (2 * r) β hβ.le).winProb (bob w, alice) := hfub.symm
    _ ≤ (game1a H k q₁ q₂ (2 * r) β hβ.le).value := hrand

/-! ## Lemma 4.25: soundness -/

/-- The advice term of the numeric estimate of Lemma 4.25 of TR26-179:
`4^{q₁+q₂} r β ≤ ½ k^{-1/2}` under Condition 3.9, for every `q₁ ≤ 6ℓ₁·4^{ℓ₁}`.

With `β = k^{-3/4}` this is `2·4^{q₁+q₂}·r ≤ k^{1/4}`, which follows from
`k ≥ ε^{-C}exp(exp ℓ₂) ≥ exp(exp ℓ₂)` once `4 + 5.6(q₁+q₂) + 4r ≤ exp ℓ₂`; the only term that is
not polynomial in the later parameters is the advice range `q₁ ≤ 6ℓ₁·4^{ℓ₁}`, and
`ℓ₂ ≥ Cq₂² ≥ C³ℓ₁⁴` dwarfs `38ℓ₁`. -/
theorem game1bBound_advice_le {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) :
    (4 : ℝ) ^ (q₁ + P.q₂) * P.r * P.β ≤ 1 / 2 * (P.k : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hk : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.k_pos
  have hℓ₁ : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have hq₂1 : (1 : ℝ) ≤ (P.q₂ : ℝ) := by exact_mod_cast P.q₂_pos
  have hq₁0 : (0 : ℝ) ≤ (q₁ : ℝ) := Nat.cast_nonneg _
  have hrr : (P.r : ℝ) = 2 * (P.q₂ : ℝ) + 1 := by rw [P.r_eq]; push_cast; ring
  have h1 : 40 * (P.ell₁ : ℝ) ≤ (P.q₂ : ℝ) := by
    have h := forty_mul_ell₁_sq_le_q₂ P
    nlinarith
  have h2 : 40 * (P.q₂ : ℝ) ≤ (P.ell₂ : ℝ) := by
    have h := forty_mul_q₂_sq_le_ell₂ P
    nlinarith
  -- `6 q₁ ≤ exp(187ℓ₁/5)`
  have h6q₁ : 6 * (q₁ : ℝ) ≤ Real.exp ((187 : ℝ) / 5 * (P.ell₁ : ℝ)) := by
    have hb : (q₁ : ℝ) ≤ 6 * (P.ell₁ : ℝ) * (4 : ℝ) ^ P.ell₁ := by
      exact_mod_cast hq₁
    have hA : (36 : ℝ) * (P.ell₁ : ℝ) ≤ Real.exp ((36 : ℝ) * (P.ell₁ : ℝ)) := self_le_exp _
    have hB : (4 : ℝ) ^ P.ell₁ ≤ Real.exp ((7 : ℝ) / 5 * (P.ell₁ : ℝ)) := four_pow_le_exp _
    calc 6 * (q₁ : ℝ) ≤ (36 * (P.ell₁ : ℝ)) * (4 : ℝ) ^ P.ell₁ := by nlinarith [hb]
      _ ≤ Real.exp ((36 : ℝ) * (P.ell₁ : ℝ)) * Real.exp ((7 : ℝ) / 5 * (P.ell₁ : ℝ)) :=
          mul_le_mul hA hB (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((187 : ℝ) / 5 * (P.ell₁ : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  set M : ℝ := (187 : ℝ) / 5 * (P.ell₁ : ℝ) + 14 * (P.q₂ : ℝ) + 8 with hM
  have hsum : 6 * (q₁ : ℝ) + 14 * (P.q₂ : ℝ) + 8 ≤ Real.exp (P.ell₂ : ℝ) := by
    have hA : 6 * (q₁ : ℝ) ≤ Real.exp M := by
      refine le_trans h6q₁ (Real.exp_le_exp.2 ?_)
      rw [hM]; linarith
    have hB : 14 * (P.q₂ : ℝ) + 8 ≤ Real.exp M := by
      refine le_trans (self_le_exp _) (Real.exp_le_exp.2 ?_)
      rw [hM]; linarith
    calc 6 * (q₁ : ℝ) + 14 * (P.q₂ : ℝ) + 8 ≤ 2 * Real.exp M := by linarith
      _ ≤ Real.exp 1 * Real.exp M :=
          mul_le_mul_of_nonneg_right two_le_exp_one (Real.exp_pos _).le
      _ = Real.exp (1 + M) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (P.ell₂ : ℝ) := Real.exp_le_exp.2 (by rw [hM]; linarith)
  have hexpb : 1 + (7 : ℝ) / 5 * ((q₁ : ℝ) + (P.q₂ : ℝ)) + (P.r : ℝ)
      ≤ 1 / 4 * Real.exp (P.ell₂ : ℝ) := by
    rw [hrr]; linarith
  have hlhs : 2 * (4 : ℝ) ^ (q₁ + P.q₂) * (P.r : ℝ)
      ≤ Real.exp (1 + (7 : ℝ) / 5 * ((q₁ : ℝ) + (P.q₂ : ℝ)) + (P.r : ℝ)) := by
    have hA := four_pow_le_exp (q₁ + P.q₂)
    have hcast : ((q₁ + P.q₂ : ℕ) : ℝ) = (q₁ : ℝ) + (P.q₂ : ℝ) := by push_cast; ring
    rw [hcast] at hA
    have hB : (P.r : ℝ) ≤ Real.exp (P.r : ℝ) := self_le_exp _
    calc 2 * (4 : ℝ) ^ (q₁ + P.q₂) * (P.r : ℝ)
        ≤ Real.exp 1 * Real.exp ((7 : ℝ) / 5 * ((q₁ : ℝ) + (P.q₂ : ℝ)))
            * Real.exp (P.r : ℝ) :=
          mul_le_mul (mul_le_mul two_le_exp_one hA (by positivity) (Real.exp_pos _).le)
            hB (by positivity) (by positivity)
      _ = Real.exp (1 + (7 : ℝ) / 5 * ((q₁ : ℝ) + (P.q₂ : ℝ)) + (P.r : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
  have hkq : Real.exp ((1 / 4 : ℝ) * Real.exp (P.ell₂ : ℝ)) ≤ (P.k : ℝ) ^ ((1 : ℝ) / 4) :=
    exp_mul_exp_ell₂_le_rpow_k P (by norm_num)
  have hmain : 2 * (4 : ℝ) ^ (q₁ + P.q₂) * (P.r : ℝ) ≤ (P.k : ℝ) ^ ((1 : ℝ) / 4) :=
    le_trans hlhs (le_trans (Real.exp_le_exp.2 hexpb) hkq)
  have hsplit : (P.k : ℝ) ^ (-(1 : ℝ) / 2)
      = (P.k : ℝ) ^ ((1 : ℝ) / 4) * (P.k : ℝ) ^ (-(3 : ℝ) / 4) := by
    rw [← Real.rpow_add hk]; norm_num
  have hβpos : (0 : ℝ) < (P.k : ℝ) ^ (-(3 : ℝ) / 4) := Real.rpow_pos_of_pos hk _
  rw [P.β_eq, hsplit]
  calc (4 : ℝ) ^ (q₁ + P.q₂) * (P.r : ℝ) * (P.k : ℝ) ^ (-(3 : ℝ) / 4)
      = 1 / 2 * (2 * (4 : ℝ) ^ (q₁ + P.q₂) * (P.r : ℝ)) * (P.k : ℝ) ^ (-(3 : ℝ) / 4) := by
        ring
    _ ≤ 1 / 2 * ((P.k : ℝ) ^ ((1 : ℝ) / 4)) * (P.k : ℝ) ^ (-(3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmain (by norm_num)) hβpos.le
    _ = 1 / 2 * ((P.k : ℝ) ^ ((1 : ℝ) / 4) * (P.k : ℝ) ^ (-(3 : ℝ) / 4)) := by ring

/-- The rank term of the numeric estimate of Lemma 4.25 of TR26-179:
`4^{r²} exp(-k^{1/5}) ≤ ½ k^{-1/2}` under Condition 3.9.

With `u = k^{1/10}` this is `2·4^{r²}·u⁵ ≤ exp(u²)`, which holds once `u ≥ 10 + r²`; and
`u ≥ exp(exp ℓ₂)^{1/10} ≥ exp(ℓ₂)/10 ≥ ℓ₂²/40 ≥ 40 q₂⁴`, while `r = 2q₂+1`. -/
theorem game1bBound_rank_le {C : ℝ} (P : Condition39 C) :
    (4 : ℝ) ^ (P.r * P.r) * Real.exp (-((P.k : ℝ) ^ ((1 : ℝ) / 5)))
      ≤ 1 / 2 * (P.k : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hk : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.k_pos
  set u : ℝ := (P.k : ℝ) ^ ((1 : ℝ) / 10) with hu
  have hu0 : (0 : ℝ) < u := Real.rpow_pos_of_pos hk _
  have hu2 : u ^ 2 = (P.k : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [hu, ← Real.rpow_natCast ((P.k : ℝ) ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hk.le]
    norm_num
  have hu5 : u ^ 5 = (P.k : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [hu, ← Real.rpow_natCast ((P.k : ℝ) ^ ((1 : ℝ) / 10)) 5, ← Real.rpow_mul hk.le]
    norm_num
  have hq₂1 : (1 : ℝ) ≤ (P.q₂ : ℝ) := by exact_mod_cast P.q₂_pos
  have hrr : (P.r : ℝ) = 2 * (P.q₂ : ℝ) + 1 := by rw [P.r_eq]; push_cast; ring
  have hℓ₂ : 40 * (P.q₂ : ℝ) ^ 2 ≤ (P.ell₂ : ℝ) := forty_mul_q₂_sq_le_ell₂ P
  have hℓ₂0 : (0 : ℝ) ≤ (P.ell₂ : ℝ) := Nat.cast_nonneg _
  have hexpsq : (P.ell₂ : ℝ) ^ 2 ≤ 4 * Real.exp (P.ell₂ : ℝ) := sq_le_four_mul_exp hℓ₂0
  have hube : Real.exp ((1 / 10 : ℝ) * Real.exp (P.ell₂ : ℝ)) ≤ u :=
    exp_mul_exp_ell₂_le_rpow_k P (by norm_num)
  have hu10 : (1 / 10 : ℝ) * Real.exp (P.ell₂ : ℝ) ≤ u := le_trans (self_le_exp _) hube
  have hsq : (40 * (P.q₂ : ℝ) ^ 2) ^ 2 ≤ (P.ell₂ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hℓ₂ 2
  have hfour : 40 * (P.q₂ : ℝ) ^ 4 ≤ (1 / 10 : ℝ) * Real.exp (P.ell₂ : ℝ) := by
    nlinarith [hexpsq, hsq]
  have hubig : 10 + (P.r : ℝ) ^ 2 ≤ u := by
    have e2 : (P.q₂ : ℝ) ≤ (P.q₂ : ℝ) ^ 2 := by nlinarith
    have e1 : (P.q₂ : ℝ) ^ 2 ≤ (P.q₂ : ℝ) ^ 4 := by nlinarith
    have hstep : 10 + (P.r : ℝ) ^ 2 ≤ 40 * (P.q₂ : ℝ) ^ 4 := by
      rw [hrr]; nlinarith [hq₂1, e1, e2]
    linarith
  have hlog : Real.log u ≤ u := le_trans (Real.log_le_sub_one_of_pos hu0) (by linarith)
  have hu5exp : u ^ 5 ≤ Real.exp (5 * u) := by
    have he : Real.exp ((5 : ℝ) * Real.log u) = u ^ 5 := by
      rw [show ((5 : ℝ)) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hu0]
    rw [← he]
    exact Real.exp_le_exp.2 (by linarith)
  have h4r : (4 : ℝ) ^ (P.r * P.r) ≤ Real.exp ((7 : ℝ) / 5 * ((P.r : ℝ) ^ 2)) := by
    have hA := four_pow_le_exp (P.r * P.r)
    have hcast : ((P.r * P.r : ℕ) : ℝ) = (P.r : ℝ) ^ 2 := by push_cast; ring
    rwa [hcast] at hA
  have hmul : u * (10 + (P.r : ℝ) ^ 2) ≤ u * u := mul_le_mul_of_nonneg_left hubig hu0.le
  have hkey : 2 * (4 : ℝ) ^ (P.r * P.r) * u ^ 5 ≤ Real.exp (u ^ 2) := by
    calc 2 * (4 : ℝ) ^ (P.r * P.r) * u ^ 5
        ≤ Real.exp 1 * Real.exp ((7 : ℝ) / 5 * ((P.r : ℝ) ^ 2)) * Real.exp (5 * u) :=
          mul_le_mul (mul_le_mul two_le_exp_one h4r (by positivity) (Real.exp_pos _).le)
            hu5exp (by positivity) (by positivity)
      _ = Real.exp (1 + (7 : ℝ) / 5 * ((P.r : ℝ) ^ 2) + 5 * u) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (u ^ 2) := Real.exp_le_exp.2 (by nlinarith [hmul, hubig, sq_nonneg (P.r : ℝ)])
  have hneg : (P.k : ℝ) ^ (-(1 : ℝ) / 2) = (u ^ 5)⁻¹ := by
    rw [hu5, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hk.le]
  have hexp0 : (0 : ℝ) < Real.exp (u ^ 2) := Real.exp_pos _
  have hu5pos : (0 : ℝ) < u ^ 5 := by positivity
  rw [hneg, ← hu2, Real.exp_neg, inv_eq_one_div, inv_eq_one_div, mul_one_div, mul_one_div,
    div_le_iff₀ hexp0, div_mul_eq_mul_div, le_div_iff₀ hu5pos]
  linarith [hkey]

/-- The numeric estimate of Lemma 4.25 of TR26-179: under Condition 3.9 and for
`q₁ ≤ 6ℓ₁·4^{ℓ₁}`, `4^{r²} exp(-k^{1/5}) + 4^{q₁+q₂} r β ≤ k^{-1/2}`. -/
theorem game1bBound_le {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) :
    (4 : ℝ) ^ (P.r * P.r) * Real.exp (-((P.k : ℝ) ^ ((1 : ℝ) / 5)))
        + (4 : ℝ) ^ (q₁ + P.q₂) * P.r * P.β
      ≤ (P.k : ℝ) ^ (-(1 : ℝ) / 2) := by
  linarith [game1bBound_rank_le P, game1bBound_advice_le P hq₁]

/-- **Lemma 4.25 (Game1b soundness) of TR26-179**: under Condition 3.9, if in every
`4^r`-colouring of `H` at least an `ε` fraction of the edges are monochromatic, then
`val(Game1b[H, k, q₁, q₂, r, β]) ≤ k^{-1/2}`.

This is the paper's combination of Lemmas 4.21 and 4.24:
`val(Game1b) ≤ 4^{r²} val(Game1a[…,2r,…]) + 4^{q₁+q₂} r β ≤ 4^{r²} exp(-k^{1/5}) + 4^{q₁+q₂} r β`,
and then the numeric estimate `game1bBound_le`. -/
theorem value_game1b_le {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V}
    [Nonempty (EdgeChoice H P.k)] (hHne : H.edges.Nonempty)
    (hH : NoCasePow H 4 P.r P.ε) :
    (game1b H P.k q₁ P.q₂ P.r (betaNN P) (betaNN_le_one P)).value
      ≤ (P.k : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hpow : (0 : ℝ) < (4 : ℝ) ^ (P.r * P.r) := by positivity
  have h24 := value_game1a_ge_value_game1b (H := H) (k := P.k) (q₁ := q₁) (q₂ := P.q₂)
    (r := P.r) (betaNN_lt_one P) P.r_pos
  have h21 := value_game1a_le_exp P hq₁ (H := H) hHne hH
  have hkey : (game1b H P.k q₁ P.q₂ P.r (betaNN P) (betaNN_le_one P)).value
      ≤ (4 : ℝ) ^ (P.r * P.r) * Real.exp (-((P.k : ℝ) ^ ((1 : ℝ) / 5)))
        + (4 : ℝ) ^ (q₁ + P.q₂) * P.r * P.β := by
    have h24' : (game1b H P.k q₁ P.q₂ P.r (betaNN P) (betaNN_le_one P)).value
        - (4 : ℝ) ^ (q₁ + P.q₂) * P.r * (betaNN P : ℝ)
        ≤ (4 : ℝ) ^ (P.r * P.r) *
            (game1a H P.k q₁ P.q₂ (2 * P.r) (betaNN P) (betaNN_le_one P)).value := by
      have h := mul_le_mul_of_nonneg_left h24 hpow.le
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpow), one_mul] at h
    have := mul_le_mul_of_nonneg_left h21 hpow.le
    rw [coe_betaNN] at h24'
    linarith
  exact le_trans hkey (game1bBound_le P hq₁)

end

end Hardness.FourToOne.Outer
