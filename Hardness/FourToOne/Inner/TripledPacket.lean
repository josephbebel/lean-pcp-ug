import Hardness.FourToOne.Outer.NAE
import Hardness.FourToOne.Middle.Distributions
import Probability.FDist.Pi.Basic

/-!
# Tripled packets (TR26-179, Section 6.1)

This file formalizes Section 6.1, including the thinning subsection 6.1.1, of TR26-179, "On the
Hardness of 4-to-1 Games with Perfect Completeness": Definitions 6.1 and 6.3-6.8 and
Propositions 6.2 and 6.9. The main objects are the tensor space and the subspaces
`𝒩(E) = 𝒩₁(E) + 𝒩₂(E)` of a tripled set `E`, SymNAE-satisfying functionals on `𝒩(E)` and their
existence and uniqueness (Proposition 6.2, `existsUnique_symNAESatisfying`), tripled packets
`(ℰ, 𝒰)` with their subspaces `𝒩(ℰ,𝒰)` and SNR-satisfying functionals (Definitions 6.5 and
6.6), the thinning law `Thin_{c,β}(ℰ)` (Definition 6.7), the inner joint distribution `𝒥_in`
(Definition 6.8), and the independence of the subspaces `U_j` under `𝒥_in` (Proposition 6.9,
`innerJoint_map_index_sub`).

## The tensor space, and the dictionary with bilinear forms

The module `Hardness.FourToOne.Prelim.Ambient` avoids `TensorProduct`: it identifies a
bilinear map `𝔽₂^E ⊗ 𝔽₂^E → 𝔽₂` with an element of `LinearMap.BilinForm (ZMod 2) (F2Vec ι)`.
Section 6 however needs the *tensor space itself* as a space of vectors, because subspaces
`L ⊆ 𝒱(ℰ')` and linear functionals defined only on such subspaces are the objects of the inner game.
We therefore realise

  `𝔽₂^ι ⊗ 𝔽₂^ι  :=  F2Vec (ι × ι)`,

the space of `ι × ι` matrices over `𝔽₂`, with `e_u ⊗ e_v` the indicator of the coordinate `(u,v)`
(`tensorOf_stdBasis`).  Concretely `tensorOf x y` is the matrix `(u,v) ↦ x_u y_v`, and `tensorMap`
is the corresponding bilinear map, so that `𝔽₂^E ⊗ 𝔽₂^E` is the coordinate subspace
`coordSubspace (E ×ˢ E)` of `Hardness.FourToOne.Prelim.Ambient`.

The dictionary between the two views is the linear equivalence

  `tensorEquivBilin : F2Vec (ι × ι) ≃ₗ[ZMod 2] LinearMap.BilinForm (ZMod 2) (F2Vec ι)`,

sending a matrix `X` to the form `(x, y) ↦ ∑_{u,v} X_{uv} x_u y_v` and a form `f` to its
coefficient matrix `coeffMat f` of Definition 4.11 (`Hardness.FourToOne.Outer.coeffMat`).  Under
this dictionary:

* a linear functional on the tensor space is `tensorFun f` for a unique bilinear form `f`, and
  `tensorFun f (x ⊗ y) = f x y` (`tensorFun_tensorOf`);
* `f` is symmetric if and only if `tensorFun f` kills every `x ⊗ y + y ⊗ x`
  (`tensorFun_symTensor`);
* `f` is NAE-satisfying in the sense of Definition 4.11 if and only if `tensorFun f` sends every
  generator of `𝒩₁(E)` to `1` (`tensorFun_naeTensor`).

The last two bullet points are exactly Definition 6.1(4), which is why Proposition 6.2's existence
half is *the same rank-one form* that Corollary 4.15 produces:
`symNAEFunctional E` is `tensorFun (rankOneForm (naeFunctional E))` restricted to `𝒩(E)`.

## `𝒱(ℰ')` (Definition 6.3)

For a sequence `ℰ' = (E'_1, …, E'_t)` of finite sets we take the ambient space to be
`F2Vec (Fin t × ι × ι)` and put

  `𝒱(ℰ') := coordSubspace {(j, u, v) | u, v ∈ E'_j}`.

This is the same choice as in `Hardness.FourToOne.Prelim.Ambient`: keeping one *non-dependent*
ambient type makes every `Fintype`/`DecidableEq` instance immediate (the literal
`Π j, F2Vec (E'_j × E'_j)` would be dependent on the sets `E'_j`, which are random in
Definitions 6.7 and 6.8), and subspaces of `𝒱(ℰ')` are then just submodules of one fixed ambient
space.  The block embedding `block j` maps the `j`-th summand `𝔽₂^{E'_j} ⊗ 𝔽₂^{E'_j}` into
`𝒱(ℰ')` (`block_mem_packetSpace`).
-/

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Probability Hardness.FourToOne.Outer Probability Hardness.FourToOne.Middle Probability

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The tensor space as `ι × ι` matrices -/

/-- Definition 6.1 of TR26-179: the standard basis vector `e_v ∈ 𝔽₂^ι`. -/
def stdBasis (v : ι) : F2Vec ι := Pi.single v 1

omit [Fintype ι] in
@[simp] theorem stdBasis_apply (v u : ι) : stdBasis v u = if u = v then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

theorem stdBasis_mem_coordSubspace {S : Finset ι} {v : ι} (hv : v ∈ S) :
    stdBasis v ∈ coordSubspace S := by
  rw [mem_coordSubspace_iff]
  intro i hi
  have : i ≠ v := fun h => hi (h ▸ hv)
  simp [this]

/-- The realisation of the pure tensor `x ⊗ y` inside `F2Vec (ι × ι)`: the matrix
`(u, v) ↦ x_u y_v`. -/
def tensorOf (x y : F2Vec ι) : F2Vec (ι × ι) := fun p => x p.1 * y p.2

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem tensorOf_apply (x y : F2Vec ι) (p : ι × ι) :
    tensorOf x y p = x p.1 * y p.2 := rfl

/-- The tensor map `x ⊗ y`, bundled as a bilinear map into `F2Vec (ι × ι)`. -/
def tensorMap : F2Vec ι →ₗ[ZMod 2] F2Vec ι →ₗ[ZMod 2] F2Vec (ι × ι) :=
  LinearMap.mk₂ (ZMod 2) tensorOf
    (fun x₁ x₂ y => by
      funext p; simp only [tensorOf_apply, Pi.add_apply]; ring)
    (fun c x y => by
      funext p; simp only [tensorOf_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y₁ y₂ => by
      funext p; simp only [tensorOf_apply, Pi.add_apply]; ring)
    (fun c x y => by
      funext p; simp only [tensorOf_apply, Pi.smul_apply, smul_eq_mul]; ring)

@[simp] theorem tensorMap_apply (x y : F2Vec ι) : tensorMap x y = tensorOf x y := rfl

/-- `e_u ⊗ e_v` is the indicator of the coordinate `(u, v)`, as in Definition 6.1. -/
theorem tensorOf_stdBasis (u v : ι) :
    tensorOf (stdBasis u) (stdBasis v) = (Pi.single (u, v) 1 : F2Vec (ι × ι)) := by
  funext p
  by_cases h1 : p.1 = u
  · by_cases h2 : p.2 = v
    · have hp : p = (u, v) := Prod.ext h1 h2
      simp [hp, stdBasis]
    · have hp : p ≠ (u, v) := fun h => h2 (by rw [h])
      simp [h2, hp]
  · have hp : p ≠ (u, v) := fun h => h1 (by rw [h])
    simp [h1, hp]

/-- A pure tensor of two vectors of `𝔽₂^S` lies in `𝔽₂^S ⊗ 𝔽₂^S = coordSubspace (S ×ˢ S)`. -/
theorem tensorOf_mem_coordSubspace {S : Finset ι} {x y : F2Vec ι}
    (hx : x ∈ coordSubspace S) (hy : y ∈ coordSubspace S) :
    tensorOf x y ∈ coordSubspace (S ×ˢ S) := by
  rw [mem_coordSubspace_iff] at hx hy ⊢
  intro p hp
  rw [Finset.mem_product] at hp
  rw [tensorOf_apply]
  by_cases h : p.1 ∈ S
  · have : p.2 ∉ S := fun h2 => hp ⟨h, h2⟩
    rw [hy _ this, mul_zero]
  · rw [hx _ h, zero_mul]

/-! ## The dictionary between `F2Vec (ι × ι)` and bilinear forms -/

/-- The bilinear form with coefficient matrix `X`, i.e. `(x, y) ↦ ∑_{u,v} X_{uv} x_u y_v`. -/
def bilinOfCoeff (X : F2Vec (ι × ι)) : LinearMap.BilinForm (ZMod 2) (F2Vec ι) :=
  tensorMap.compr₂ (funOfCoeff X)

@[simp] theorem bilinOfCoeff_apply (X : F2Vec (ι × ι)) (x y : F2Vec ι) :
    bilinOfCoeff X x y = ∑ p : ι × ι, X p * (x p.1 * y p.2) := rfl

theorem funOfCoeff_tensorOf (X : F2Vec (ι × ι)) (x y : F2Vec ι) :
    funOfCoeff X (tensorOf x y) = bilinOfCoeff X x y := rfl

/-- The dictionary of the module docstring: the space of `ι × ι` matrices over `𝔽₂`, our
realisation of `𝔽₂^ι ⊗ 𝔽₂^ι`, is linearly equivalent to the space of bilinear forms on `𝔽₂^ι`,
by `X ↦ ((x,y) ↦ ∑ X_{uv} x_u y_v)` with inverse the coefficient matrix `coeffMat` of
Definition 4.11. -/
def tensorEquivBilin : F2Vec (ι × ι) ≃ₗ[ZMod 2] LinearMap.BilinForm (ZMod 2) (F2Vec ι) where
  toFun := bilinOfCoeff
  map_add' X Y := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [bilinOfCoeff_apply, LinearMap.add_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  map_smul' c X := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [bilinOfCoeff_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  invFun f := fun p => coeffMat f p.1 p.2
  left_inv X := by
    funext p
    show bilinOfCoeff X (Pi.single p.1 1) (Pi.single p.2 1) = X p
    rw [bilinOfCoeff_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      by_cases h1 : q.1 = p.1
      · have h2 : q.2 ≠ p.2 := fun h => hq (Prod.ext h1 h)
        simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h1]
    · intro h
      exact absurd (Finset.mem_univ p) h
  right_inv f := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [bilinOfCoeff_apply]
    rw [Fintype.sum_prod_type]
    exact (coeffMat_spec f x y).symm

@[simp] theorem tensorEquivBilin_apply (X : F2Vec (ι × ι)) :
    tensorEquivBilin X = bilinOfCoeff X := rfl

@[simp] theorem tensorEquivBilin_symm_apply (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (p : ι × ι) : tensorEquivBilin.symm f p = coeffMat f p.1 p.2 := rfl

/-- The linear functional on the tensor space `F2Vec (ι × ι)` corresponding to a bilinear form. -/
def tensorFun (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) : F2Vec (ι × ι) →ₗ[ZMod 2] ZMod 2 :=
  funOfCoeff (tensorEquivBilin.symm f)

/-- The defining property of the dictionary: `tensorFun f (x ⊗ y) = f x y`. -/
@[simp] theorem tensorFun_tensorOf (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (x y : F2Vec ι) :
    tensorFun f (tensorOf x y) = f x y := by
  rw [tensorFun, funOfCoeff_tensorOf]
  exact congrFun (congrArg (fun g : LinearMap.BilinForm (ZMod 2) (F2Vec ι) => (g x : _ → _))
    (tensorEquivBilin.apply_symm_apply f)) y

/-- Every linear functional on the tensor space arises from a bilinear form. -/
theorem exists_tensorFun (φ : F2Vec (ι × ι) →ₗ[ZMod 2] ZMod 2) :
    ∃ f : LinearMap.BilinForm (ZMod 2) (F2Vec ι), tensorFun f = φ := by
  refine ⟨bilinOfCoeff (coeffVec φ), ?_⟩
  rw [tensorFun]
  have : tensorEquivBilin.symm (bilinOfCoeff (coeffVec φ)) = coeffVec φ :=
    tensorEquivBilin.symm_apply_apply (coeffVec φ)
  rw [this, funOfCoeff_coeffVec]

/-! ## Definition 6.1: `𝒩₁(E)`, `𝒩₂(E)`, `𝒩(E)` and SymNAE-satisfying functionals -/

/-- Definition 6.1(1) of TR26-179: the generator of `𝒩₁(E)` attached to the `i`-th triple
`{v₁, v₂, v₃}` of a tripled set, namely
`e_{v₁}⊗e_{v₁} + e_{v₂}⊗e_{v₂} + e_{v₃}⊗e_{v₃} + e_{v₁}⊗e_{v₂} + e_{v₂}⊗e_{v₃} + e_{v₃}⊗e_{v₁}`. -/
def naeTensor (E : Tripled ι) (i : Fin E.numTriples) : F2Vec (ι × ι) :=
  tensorOf (stdBasis (E.vert i 0)) (stdBasis (E.vert i 0))
    + tensorOf (stdBasis (E.vert i 1)) (stdBasis (E.vert i 1))
    + tensorOf (stdBasis (E.vert i 2)) (stdBasis (E.vert i 2))
    + tensorOf (stdBasis (E.vert i 0)) (stdBasis (E.vert i 1))
    + tensorOf (stdBasis (E.vert i 1)) (stdBasis (E.vert i 2))
    + tensorOf (stdBasis (E.vert i 2)) (stdBasis (E.vert i 0))

/-- The symmetrised tensor `x ⊗ y + y ⊗ x` of Definition 6.1(2). -/
def symTensor (x y : F2Vec ι) : F2Vec (ι × ι) := tensorOf x y + tensorOf y x

/-- The generating set of `𝒩₁(E)` (Definition 6.1(1)). -/
def naeGens (E : Tripled ι) : Set (F2Vec (ι × ι)) := Set.range (naeTensor E)

/-- The generating set of `𝒩₂` on a subspace `U` (Definition 6.1(2)): all `x ⊗ y + y ⊗ x` with
`x, y ∈ U`. -/
def symGens (U : Submodule (ZMod 2) (F2Vec ι)) : Set (F2Vec (ι × ι)) :=
  {z | ∃ x ∈ U, ∃ y ∈ U, z = symTensor x y}

/-- The generating set of `U ⊗ U` (Definition 6.4): all pure tensors `x ⊗ y` with `x, y ∈ U`. -/
def tensorGens (U : Submodule (ZMod 2) (F2Vec ι)) : Set (F2Vec (ι × ι)) :=
  {z | ∃ x ∈ U, ∃ y ∈ U, z = tensorOf x y}

/-- Definition 6.1(1) of TR26-179: `𝒩₁(E) ⊆ 𝔽₂^E ⊗ 𝔽₂^E`. -/
def N₁ (E : Tripled ι) : Submodule (ZMod 2) (F2Vec (ι × ι)) :=
  Submodule.span (ZMod 2) (naeGens E)

/-- Definition 6.1(2) of TR26-179: `𝒩₂(E) ⊆ 𝔽₂^E ⊗ 𝔽₂^E`, the span of the symmetrised tensors
of vectors of `𝔽₂^E`. -/
def N₂ (E : Tripled ι) : Submodule (ZMod 2) (F2Vec (ι × ι)) :=
  Submodule.span (ZMod 2) (symGens (coordSubspace E.carrier))

/-- Definition 6.1(3) of TR26-179: `𝒩(E) = 𝒩₁(E) + 𝒩₂(E)`. -/
def N (E : Tripled ι) : Submodule (ZMod 2) (F2Vec (ι × ι)) := N₁ E ⊔ N₂ E

/-- Definition 6.4 of TR26-179, one summand: the subspace `U ⊗ U ⊆ 𝔽₂^ι ⊗ 𝔽₂^ι`, realised as the
span of the pure tensors of vectors of `U`. -/
def tensorSquare (U : Submodule (ZMod 2) (F2Vec ι)) : Submodule (ZMod 2) (F2Vec (ι × ι)) :=
  Submodule.span (ZMod 2) (tensorGens U)

theorem tensorOf_mem_tensorSquare {U : Submodule (ZMod 2) (F2Vec ι)} {x y : F2Vec ι}
    (hx : x ∈ U) (hy : y ∈ U) : tensorOf x y ∈ tensorSquare U :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem naeTensor_mem_N (E : Tripled ι) (i : Fin E.numTriples) : naeTensor E i ∈ N E :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)

theorem symTensor_mem_N {E : Tripled ι} {x y : F2Vec ι} (hx : x ∈ coordSubspace E.carrier)
    (hy : y ∈ coordSubspace E.carrier) : symTensor x y ∈ N E :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨x, hx, y, hy, rfl⟩)

/-- Definition 6.1(3): `𝒩(E)` is the span of the two families of generators of (1) and (2). -/
theorem N_eq_span (E : Tripled ι) :
    N E = Submodule.span (ZMod 2) (naeGens E ∪ symGens (coordSubspace E.carrier)) := by
  rw [N, N₁, N₂, Submodule.span_union]

/-- `𝒩(E) ⊆ 𝔽₂^E ⊗ 𝔽₂^E`, as asserted in Definition 6.1. -/
theorem N_le_coordSubspace (E : Tripled ι) :
    N E ≤ coordSubspace (E.carrier ×ˢ E.carrier) := by
  rw [N_eq_span, Submodule.span_le]
  rintro z (⟨i, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
  · have hv : ∀ j : Fin 3, stdBasis (E.vert i j) ∈ coordSubspace E.carrier := fun j =>
      stdBasis_mem_coordSubspace (Tripled.mem_carrier i j)
    have h : ∀ j j' : Fin 3,
        tensorOf (stdBasis (E.vert i j)) (stdBasis (E.vert i j'))
          ∈ coordSubspace (E.carrier ×ˢ E.carrier) := fun j j' =>
      tensorOf_mem_coordSubspace (hv j) (hv j')
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (h 0 0) (h 1 1)) (h 2 2)) (h 0 1)) (h 1 2)) (h 2 0)
  · exact Submodule.add_mem _ (tensorOf_mem_coordSubspace hx hy)
      (tensorOf_mem_coordSubspace hy hx)

/-- Definition 6.1(4) of TR26-179: a linear map `f : 𝒩(E) → 𝔽₂` is *SymNAE-satisfying* when it
sends every generator of `𝒩₁(E)` to `1` and every generator of `𝒩₂(E)` to `0`. -/
structure SymNAESatisfying (E : Tripled ι) (f : N E →ₗ[ZMod 2] ZMod 2) : Prop where
  /-- The first condition of Definition 6.1(4). -/
  nae : ∀ i : Fin E.numTriples, f ⟨naeTensor E i, naeTensor_mem_N E i⟩ = 1
  /-- The second condition of Definition 6.1(4). -/
  symZero : ∀ (x y : F2Vec ι) (hx : x ∈ coordSubspace E.carrier)
      (hy : y ∈ coordSubspace E.carrier), f ⟨symTensor x y, symTensor_mem_N hx hy⟩ = 0

/-! ## Proposition 6.2 -/

/-- The value of `tensorFun f` on a generator of `𝒩₁(E)` is the left-hand side of the condition in
Definition 4.11: this is what identifies Definition 6.1(4)'s first condition with Definition
4.11's. -/
theorem tensorFun_naeTensor (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (E : Tripled ι)
    (i : Fin E.numTriples) :
    tensorFun f (naeTensor E i) = naeMat (coeffMat f) (E.vert i 0) (E.vert i 1) (E.vert i 2) := by
  simp only [naeTensor, map_add, tensorFun_tensorOf, naeMat]
  rfl

/-- The value of `tensorFun f` on a generator of `𝒩₂`: symmetric forms are exactly the ones whose
functional kills the symmetrised tensors. -/
theorem tensorFun_symTensor (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (x y : F2Vec ι) :
    tensorFun f (symTensor x y) = f x y + f y x := by
  simp [symTensor]

/-- Corollary 4.15's rank-one form `rankOneForm (naeFunctional E)` is NAE-satisfying; this is the
witness of `Hardness.FourToOne.Outer.exists_naeSatisfyingBilin_bilinRank_eq_one`. -/
theorem naeSatisfyingBilin_rankOneForm (E : Tripled ι) :
    NAESatisfyingBilin E (rankOneForm (naeFunctional E)) := by
  refine naeSatisfyingBilin_of_jointlyNAESatisfying (L := [naeFunctional E]) ?_
    (naeSatisfyingFun_naeFunctional E)
  intro x y
  simp

theorem isSymm_rankOneForm (φ : F2Vec ι →ₗ[ZMod 2] ZMod 2) : IsSymm (rankOneForm φ) := by
  intro x y
  simp [mul_comm]

/-- Proposition 6.2 of TR26-179, the witness: the ambient functional on the tensor space obtained
from the rank-one NAE-satisfying form of Corollary 4.15. -/
def symNAEAmbient (E : Tripled ι) : F2Vec (ι × ι) →ₗ[ZMod 2] ZMod 2 :=
  tensorFun (rankOneForm (naeFunctional E))

/-- Proposition 6.2 of TR26-179, the SymNAE-satisfying functional on `𝒩(E)`. -/
def symNAEFunctional (E : Tripled ι) : N E →ₗ[ZMod 2] ZMod 2 :=
  (symNAEAmbient E).domRestrict (N E)

@[simp] theorem symNAEFunctional_apply (E : Tripled ι) (z : N E) :
    symNAEFunctional E z = symNAEAmbient E (z : F2Vec (ι × ι)) := rfl

/-- Proposition 6.2 of TR26-179 (existence). -/
theorem symNAESatisfying_symNAEFunctional (E : Tripled ι) :
    SymNAESatisfying E (symNAEFunctional E) := by
  constructor
  · intro i
    rw [symNAEFunctional_apply, symNAEAmbient, tensorFun_naeTensor]
    exact naeSatisfyingBilin_rankOneForm E i
  · intro x y _ _
    rw [symNAEFunctional_apply, symNAEAmbient, tensorFun_symTensor,
      isSymm_rankOneForm (naeFunctional E) x y, CharTwo.add_self_eq_zero]

/-- A functional on a submodule is determined by its values on a spanning set. -/
theorem eq_of_forall_mem_gens {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {P : Submodule (ZMod 2) W} {s : Set W} (hP : P ≤ Submodule.span (ZMod 2) s)
    (hsP : s ⊆ (P : Set W)) {f₁ f₂ : P →ₗ[ZMod 2] ZMod 2}
    (h : ∀ z, ∀ hz : z ∈ P, z ∈ s → f₁ ⟨z, hz⟩ = f₂ ⟨z, hz⟩) : f₁ = f₂ := by
  set g := f₁ - f₂ with hg
  have hker : P ≤ Submodule.map P.subtype (LinearMap.ker g) := by
    refine hP.trans ?_
    rw [Submodule.span_le]
    intro z hz
    refine ⟨⟨z, hsP hz⟩, ?_, rfl⟩
    have := h z (hsP hz) hz
    simp [hg, LinearMap.sub_apply, this]
  refine sub_eq_zero.1 ?_
  refine LinearMap.ext fun w => ?_
  obtain ⟨u, hu, huw⟩ := hker w.2
  have : u = w := Subtype.ext huw
  subst this
  simpa [hg] using hu

/-- Proposition 6.2 of TR26-179 (uniqueness): two SymNAE-satisfying functionals agree, since the
generators of Definition 6.1(1) and (2) span `𝒩(E)`. -/
theorem symNAESatisfying_unique {E : Tripled ι} {f₁ f₂ : N E →ₗ[ZMod 2] ZMod 2}
    (h₁ : SymNAESatisfying E f₁) (h₂ : SymNAESatisfying E f₂) : f₁ = f₂ := by
  refine eq_of_forall_mem_gens (s := naeGens E ∪ symGens (coordSubspace E.carrier))
    (le_of_eq (N_eq_span E)) ?_ ?_
  · rw [← Submodule.span_le, ← N_eq_span E]
  · rintro z hz (⟨i, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
    · rw [show (⟨naeTensor E i, hz⟩ : N E) = ⟨naeTensor E i, naeTensor_mem_N E i⟩ from rfl,
        h₁.nae i, h₂.nae i]
    · rw [show (⟨symTensor x y, hz⟩ : N E) = ⟨symTensor x y, symTensor_mem_N hx hy⟩ from rfl,
        h₁.symZero x y hx hy, h₂.symZero x y hx hy]

/-- Proposition 6.2 of TR26-179: every SymNAE-satisfying functional *is* `symNAEFunctional E`,
i.e. the restriction to `𝒩(E)` of the rank-one NAE-satisfying form of Corollary 4.15. -/
theorem SymNAESatisfying.eq_symNAEFunctional {E : Tripled ι} {f : N E →ₗ[ZMod 2] ZMod 2}
    (hf : SymNAESatisfying E f) : f = symNAEFunctional E :=
  symNAESatisfying_unique hf (symNAESatisfying_symNAEFunctional E)

/-- **Proposition 6.2 of TR26-179**: for any tripled set `E` there is a unique SymNAE-satisfying
linear map `f : 𝒩(E) → 𝔽₂`.

Existence is the rank-one form of Corollary 4.15 read through the dictionary of this file;
uniqueness is immediate because `𝒩₁(E)` and `𝒩₂(E)` are spanned by the very vectors on which the
two conditions of Definition 6.1(4) prescribe `f`. -/
theorem existsUnique_symNAESatisfying (E : Tripled ι) :
    ∃! f : N E →ₗ[ZMod 2] ZMod 2, SymNAESatisfying E f :=
  ⟨symNAEFunctional E, symNAESatisfying_symNAEFunctional E, fun _ hf =>
    symNAESatisfying_unique hf (symNAESatisfying_symNAEFunctional E)⟩

/-! ## Definition 6.3: the space `𝒱(ℰ')` -/

/-- The block embedding of the `j`-th tensor summand into the ambient space of `𝒱(ℰ')`. -/
def block {t : ℕ} (j : Fin t) : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι) where
  toFun X := fun p => if p.1 = j then X p.2 else 0
  map_add' X Y := by funext p; by_cases h : p.1 = j <;> simp [h]
  map_smul' c X := by funext p; by_cases h : p.1 = j <;> simp [h]

@[simp] theorem block_apply {t : ℕ} (j : Fin t) (X : F2Vec (ι × ι)) (p : Fin t × ι × ι) :
    block j X p = if p.1 = j then X p.2 else 0 := rfl

/-- The coordinate set of `𝒱(ℰ')` inside the ambient `Fin t × ι × ι`. -/
def packetIndex {t : ℕ} (Es : Fin t → Finset ι) : Finset (Fin t × ι × ι) :=
  Finset.univ.filter fun p => p.2.1 ∈ Es p.1 ∧ p.2.2 ∈ Es p.1

theorem mem_packetIndex {t : ℕ} {Es : Fin t → Finset ι} {p : Fin t × ι × ι} :
    p ∈ packetIndex Es ↔ p.2.1 ∈ Es p.1 ∧ p.2.2 ∈ Es p.1 := by
  simp [packetIndex]

/-- **Definition 6.3 of TR26-179**: `𝒱(ℰ') = ⊕_{j=1}^t (𝔽₂^{E'_j} ⊗ 𝔽₂^{E'_j})`, realised as the
coordinate subspace of `F2Vec (Fin t × ι × ι)` on the coordinates `(j, u, v)` with `u, v ∈ E'_j`. -/
def packetSpace {t : ℕ} (Es : Fin t → Finset ι) : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  coordSubspace (packetIndex Es)

/-- The block embedding maps `𝔽₂^{E'_j} ⊗ 𝔽₂^{E'_j}` into `𝒱(ℰ')` (Definition 6.3). -/
theorem block_mem_packetSpace {t : ℕ} (Es : Fin t → Finset ι) (j : Fin t) {X : F2Vec (ι × ι)}
    (hX : X ∈ coordSubspace (Es j ×ˢ Es j)) : block j X ∈ packetSpace Es := by
  rw [mem_coordSubspace_iff] at hX
  rw [packetSpace, mem_coordSubspace_iff]
  intro p hp
  by_cases h : p.1 = j
  · have hval : block j X p = X p.2 := by simp [h]
    rw [hval]
    refine hX p.2 ?_
    rw [Finset.mem_product]
    intro hmem
    exact hp (mem_packetIndex.2 (by rw [h]; exact hmem))
  · simp [h]

/-! ## Definition 6.4: `⊕𝒰` -/

/-- **Definition 6.4 of TR26-179**: `⊕𝒰 = ⊕_{j=1}^t (U_j ⊗ U_j) ⊆ 𝒱(ℰ')`. -/
def oplusU {t : ℕ} (Us : Fin t → Submodule (ZMod 2) (F2Vec ι)) :
    Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  ⨆ j, Submodule.map (block j) (tensorSquare (Us j))

/-- Definition 6.4 of TR26-179: `⊕𝒰 ⊆ 𝒱(ℰ')` when each `U_j ⊆ 𝔽₂^{E'_j}`. -/
theorem oplusU_le_packetSpace {t : ℕ} (Es : Fin t → Finset ι)
    (Us : Fin t → Submodule (ZMod 2) (F2Vec ι)) (h : ∀ j, Us j ≤ coordSubspace (Es j)) :
    oplusU Us ≤ packetSpace Es := by
  refine iSup_le fun j => ?_
  rw [Submodule.map_le_iff_le_comap, tensorSquare, Submodule.span_le]
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact block_mem_packetSpace Es j (tensorOf_mem_coordSubspace (h j hx) (h j hy))

/-! ## Definition 6.5: tripled packets -/

/-- **Definition 6.5 of TR26-179**: a *tripled packet* is a pair `(ℰ, 𝒰)` with
`ℰ = (E_1, …, E_t)` a sequence of tripled sets and `𝒰 = (U_1, …, U_t)` a sequence of linear
subspaces with `U_j ⊆ 𝔽₂^{E_j}`. -/
structure TripledPacket (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The paper's `t`, the number of coordinates of the packet. -/
  size : ℕ
  /-- The paper's `ℰ = (E_1, …, E_t)`. -/
  tripled : Fin size → Tripled ι
  /-- The paper's `𝒰 = (U_1, …, U_t)`. -/
  sub : Fin size → Submodule (ZMod 2) (F2Vec ι)
  /-- The requirement `U_j ⊆ 𝔽₂^{E_j}` of Definition 6.5. -/
  sub_le : ∀ j, sub j ≤ coordSubspace (tripled j).carrier

namespace TripledPacket

variable (P : TripledPacket ι)

/-- The sequence of underlying finite sets of a tripled packet. -/
def sets : Fin P.size → Finset ι := fun j => (P.tripled j).carrier

/-- **Definition 6.5 of TR26-179**: `𝒩(ℰ,𝒰) = ⊕_{j=1}^t (𝒩(E_j) + U_j ⊗ U_j) ⊆ 𝒱(ℰ)`. -/
def packetN : Submodule (ZMod 2) (F2Vec (Fin P.size × ι × ι)) :=
  ⨆ j, Submodule.map (block j) (N (P.tripled j) ⊔ tensorSquare (P.sub j))

variable {P}

theorem block_N_mem_packetN (j : Fin P.size) {z : F2Vec (ι × ι)} (hz : z ∈ N (P.tripled j)) :
    block j z ∈ P.packetN :=
  le_iSup (fun j => Submodule.map (block j) (N (P.tripled j) ⊔ tensorSquare (P.sub j))) j
    ⟨z, Submodule.mem_sup_left hz, rfl⟩

theorem block_tensorSquare_mem_packetN (j : Fin P.size) {z : F2Vec (ι × ι)}
    (hz : z ∈ tensorSquare (P.sub j)) : block j z ∈ P.packetN :=
  le_iSup (fun j => Submodule.map (block j) (N (P.tripled j) ⊔ tensorSquare (P.sub j))) j
    ⟨z, Submodule.mem_sup_right hz, rfl⟩

variable (P)

/-- Definition 6.5 of TR26-179: `𝒩(ℰ,𝒰) ⊆ 𝒱(ℰ)`. -/
theorem packetN_le_packetSpace : P.packetN ≤ packetSpace P.sets := by
  refine iSup_le fun j => ?_
  rw [Submodule.map_le_iff_le_comap]
  refine sup_le ?_ ?_
  · intro z hz
    exact block_mem_packetSpace P.sets j (N_le_coordSubspace (P.tripled j) hz)
  · rw [tensorSquare, Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact block_mem_packetSpace P.sets j
      (tensorOf_mem_coordSubspace (P.sub_le j hx) (P.sub_le j hy))

/-- The inclusion `𝒩(E_j) ↪ 𝒩(ℰ,𝒰)` of the `j`-th block, used to state the first condition of
Definition 6.6. -/
def blockN (j : Fin P.size) : N (P.tripled j) →ₗ[ZMod 2] P.packetN :=
  (block j).restrict fun _ hz => block_N_mem_packetN j hz

@[simp] theorem blockN_coe (j : Fin P.size) (z : N (P.tripled j)) :
    (P.blockN j z : F2Vec (Fin P.size × ι × ι)) = block j (z : F2Vec (ι × ι)) := rfl

end TripledPacket

/-! ## Definition 6.6: SNR-satisfying functionals -/

/-- The bilinear form induced on `M` by a functional on a submodule `N ⊆ W` together with a
bilinear map `g : M × M → W` landing in `N`.  This is how `f|_{U ⊗ U}` is formed in
Definition 6.6: a linear functional on `U ⊗ U` *is* a bilinear form on `U`. -/
def bilinOfSubFun {M W : Type*} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup W]
    [Module (ZMod 2) W] {Q : Submodule (ZMod 2) W}
    (g : M →ₗ[ZMod 2] M →ₗ[ZMod 2] W) (hg : ∀ x y, g x y ∈ Q) (f : Q →ₗ[ZMod 2] ZMod 2) :
    LinearMap.BilinForm (ZMod 2) M :=
  LinearMap.mk₂ (ZMod 2) (fun x y => f ⟨g x y, hg x y⟩)
    (fun x₁ x₂ y => by
      rw [show (⟨g (x₁ + x₂) y, hg _ _⟩ : Q) = ⟨g x₁ y, hg _ _⟩ + ⟨g x₂ y, hg _ _⟩ from
        Subtype.ext (by simp), map_add])
    (fun c x y => by
      rw [show (⟨g (c • x) y, hg _ _⟩ : Q) = c • (⟨g x y, hg _ _⟩ : Q) from
        Subtype.ext (by simp), map_smul])
    (fun x y₁ y₂ => by
      rw [show (⟨g x (y₁ + y₂), hg _ _⟩ : Q) = ⟨g x y₁, hg _ _⟩ + ⟨g x y₂, hg _ _⟩ from
        Subtype.ext (by simp), map_add])
    (fun c x y => by
      rw [show (⟨g x (c • y), hg _ _⟩ : Q) = c • (⟨g x y, hg _ _⟩ : Q) from
        Subtype.ext (by simp), map_smul])

@[simp] theorem bilinOfSubFun_apply {M W : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup W] [Module (ZMod 2) W] {Q : Submodule (ZMod 2) W}
    (g : M →ₗ[ZMod 2] M →ₗ[ZMod 2] W) (hg : ∀ x y, g x y ∈ Q) (f : Q →ₗ[ZMod 2] ZMod 2)
    (x y : M) : bilinOfSubFun g hg f x y = f ⟨g x y, hg x y⟩ := rfl

/-- The rank of a bilinear form on an arbitrary `𝔽₂`-space, i.e. the rank of the paper's `T_f`.
(`Hardness.FourToOne.bilinRank` is the same notion, specialised to the ambient space `F2Vec ι`.) -/
def subBilinRank {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (g : LinearMap.BilinForm (ZMod 2) M) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range g)

namespace TripledPacket

variable (P : TripledPacket ι)

/-- The bilinear map `(x, y) ↦ (x ⊗ y)_j` from the `j`-th subspace `U_j` into the ambient space
of `𝒱(ℰ)`; its values lie in `𝒩(ℰ,𝒰)`. -/
def blockTensor (j : Fin P.size) :
    P.sub j →ₗ[ZMod 2] P.sub j →ₗ[ZMod 2] F2Vec (Fin P.size × ι × ι) :=
  (tensorMap.compr₂ (block j)).compl₁₂ (P.sub j).subtype (P.sub j).subtype

@[simp] theorem blockTensor_apply (j : Fin P.size) (x y : P.sub j) :
    P.blockTensor j x y = block j (tensorOf (x : F2Vec ι) (y : F2Vec ι)) := rfl

theorem blockTensor_mem (j : Fin P.size) (x y : P.sub j) : P.blockTensor j x y ∈ P.packetN := by
  rw [blockTensor_apply]
  exact block_tensorSquare_mem_packetN j (tensorOf_mem_tensorSquare x.2 y.2)

/-- `f|_{U_j ⊗ U_j}`, as the bilinear form on `U_j` that it is (Definition 6.6). -/
def restrictSub (f : P.packetN →ₗ[ZMod 2] ZMod 2) (j : Fin P.size) :
    LinearMap.BilinForm (ZMod 2) (P.sub j) :=
  bilinOfSubFun (P.blockTensor j) (P.blockTensor_mem j) f

@[simp] theorem restrictSub_apply (f : P.packetN →ₗ[ZMod 2] ZMod 2) (j : Fin P.size)
    (x y : P.sub j) :
    P.restrictSub f j x y =
      f ⟨block j (tensorOf (x : F2Vec ι) (y : F2Vec ι)), P.blockTensor_mem j x y⟩ := rfl

end TripledPacket

/-- **Definition 6.6 of TR26-179**: a linear map `f : 𝒩(ℰ,𝒰) → 𝔽₂` is *SNR-satisfying* when its
restriction to each `𝒩(E_j)` is SymNAE-satisfying and its restriction to each `U_j ⊗ U_j` — a
bilinear form on `U_j` — has rank at most one. -/
structure SNRSatisfying (P : TripledPacket ι) (f : P.packetN →ₗ[ZMod 2] ZMod 2) : Prop where
  /-- The first condition of Definition 6.6. -/
  symNAE : ∀ j : Fin P.size, SymNAESatisfying (P.tripled j) (f.comp (P.blockN j))
  /-- The second condition of Definition 6.6. -/
  rank_le_one : ∀ j : Fin P.size, subBilinRank (P.restrictSub f j) ≤ 1

/-! ## Definition 6.7: thinning of a sequence of tripled sets -/

/-- **Definition 6.7 of TR26-179**: the distribution `Thin_{c,β}(ℰ)`, which thins the `c`-th
tripled set of `ℰ = (E_1, …, E_t)` and leaves the others alone. -/
def thinAt {t : ℕ} (c : Fin t) (β : NNReal) (hβ : β ≤ 1) (Es : Fin t → Tripled ι) :
    FDist (Fin t → Finset ι) :=
  (thin β hβ (Es c)).map fun S => Function.update (fun j => (Es j).carrier) c S

/-- **Definition 6.7 of TR26-179**: a sequence `ℰ'` in the support of `Thin_{c,1/2}(ℰ)` is a
*`c`-critical descendant* of `ℰ`. -/
def IsCriticalDescendant {t : ℕ} (c : Fin t) (Es : Fin t → Tripled ι)
    (Es' : Fin t → Finset ι) : Prop :=
  (thinAt c (1 / 2 : NNReal) (by norm_num) Es).p Es' ≠ 0

/-- A `c`-critical descendant agrees with `ℰ` off the critical index (Definition 6.7). -/
theorem eq_of_isCriticalDescendant {t : ℕ} {c : Fin t} {Es : Fin t → Tripled ι}
    {Es' : Fin t → Finset ι} (h : IsCriticalDescendant c Es Es') {j : Fin t} (hj : j ≠ c) :
    Es' j = (Es j).carrier := by
  by_contra hne
  refine h ?_
  rw [thinAt, FDist.map_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  have : Function.update (fun j => (Es j).carrier) c S ≠ Es' := by
    intro hEq
    exact hne (by rw [← hEq]; exact Function.update_of_ne hj _ _)
  simp [this]

/-! ## Definition 6.8: the inner joint distribution `𝒥_in` -/

/-- The value type of `𝒥_mid(E, 0, 0, β, ℓ)`: a thinned set, two empty advice tuples, and the
subspace `U`.  Definition 6.8 samples one such tuple per index. -/
abbrev MidTuple (ι : Type*) [Fintype ι] [DecidableEq ι] : Type _ :=
  Finset ι × (Fin 0 → F2Vec ι) × (Fin 0 → F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)

/-- **Definition 6.8 of TR26-179**: the inner joint distribution `𝒥_in(ℰ, β, ℓ)`.

A uniformly random critical index `c ∈ [t]` is sampled independently of one sample
`(E'_j, empty, empty, U_j) ∼ 𝒥_mid(E_j, 0, 0, β, ℓ)` for *each* `j ∈ [t]`; the thinned set of the
critical index is kept (`E'_c`) while the non-critical indices revert to `E'_j = E_j` (their
thinned sets are the paper's "ghosts"), and a single extra uniform vector `x ∈ 𝔽₂^{E'_c}` enlarges
`U_c` to `U'_c = U_c + span(x)`.  The output is `(c, 𝒰, ℰ', 𝒰')`. -/
def innerJoint {t : ℕ} [NeZero t] (Es : Fin t → Tripled ι) (β : NNReal) (hβ : β ≤ 1) (ℓ : ℕ) :
    FDist (Fin t × (Fin t → Submodule (ZMod 2) (F2Vec ι)) × (Fin t → Finset ι) ×
      (Fin t → Submodule (ZMod 2) (F2Vec ι))) :=
  ((FDist.uniform (Fin t)).prod
      (FDist.pi fun j : Fin t => midJoint (Es j) 0 0 β hβ ℓ)).bind fun cm =>
    (uniformCoord (cm.2 cm.1).1).map fun x =>
      (cm.1, (fun j => (cm.2 j).2.2.2),
        (fun j => if j = cm.1 then (cm.2 j).1 else (Es j).carrier),
        Function.update (fun j => (cm.2 j).2.2.2) cm.1
          ((cm.2 cm.1).2.2.2 ⊔ Submodule.span (ZMod 2) {x}))

/-! ## Proposition 6.9 -/

/-- Pushing a finite product distribution through a coordinatewise map gives the product of the
pushforwards. -/
theorem pi_map_pointwise {t : ℕ} {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (κ : Fin t → FDist α) (f : α → β) :
    (FDist.pi κ).map (fun m => fun j => f (m j)) = FDist.pi fun j => (κ j).map f := by
  refine FDist.ext fun w => ?_
  have hforall := FDist.pi_probNNReal_forall (κ := κ) (E := fun j a => f a = w j)
  rw [FDist.map_apply, FDist.pi_apply]
  rw [show (∏ i, ((κ i).map f).p (w i)) = ∏ i, (κ i).probNNReal (fun a => f a = w i) from
    Finset.prod_congr rfl fun j _ => FDist.map_apply (κ j) f (w j), ← hforall]
  exact @FDist.probNNReal_congr _ _ (FDist.pi κ) _ _ _
    (fun _ => Fintype.decidableForallFintype)
    fun m => ⟨fun h j => congrFun h j, fun h => funext h⟩

/-- The `x`-sample of Definition 6.8 does not affect the pair `(c, 𝒰)`. -/
theorem innerJoint_map_index_sub_aux {t : ℕ} [NeZero t] (Es : Fin t → Tripled ι) (β : NNReal)
    (hβ : β ≤ 1) (ℓ : ℕ) :
    (innerJoint Es β hβ ℓ).map (fun ω => (ω.1, ω.2.1)) =
      ((FDist.uniform (Fin t)).prod
        (FDist.pi fun j : Fin t => midJoint (Es j) 0 0 β hβ ℓ)).map
          fun cm => (cm.1, fun j => (cm.2 j).2.2.2) := by
  rw [innerJoint, FDist.map_bind]
  have h : ∀ cm : Fin t × (Fin t → MidTuple ι),
      ((uniformCoord (cm.2 cm.1).1).map fun x =>
        (cm.1, (fun j => (cm.2 j).2.2.2),
          (fun j => if j = cm.1 then (cm.2 j).1 else (Es j).carrier),
          Function.update (fun j => (cm.2 j).2.2.2) cm.1
            ((cm.2 cm.1).2.2.2 ⊔ Submodule.span (ZMod 2) {x}))).map
        (fun ω => (ω.1, ω.2.1))
        = FDist.pure (cm.1, fun j => (cm.2 j).2.2.2) := by
    intro cm
    rw [FDist.map_map]
    exact FDist.map_const (uniformCoord (cm.2 cm.1).1)
      ((cm.1, fun j => (cm.2 j).2.2.2) : Fin t × (Fin t → Submodule (ZMod 2) (F2Vec ι)))
  simp only [h]
  exact FDist.bind_pure_comp _ _

/-- **Proposition 6.9 of TR26-179**: in the setting of Definition 6.8 the random subspaces
`U_1, …, U_t` are mutually independent, and jointly independent of the random critical index `c`.

The statement is that the law of the pair `(c, 𝒰)` under `𝒥_in(ℰ, β, ℓ)` is the product of the
uniform law on `[t]` with the product of the `t` marginal laws of `U_j` under
`𝒥_mid(E_j, 0, 0, β, ℓ)`. -/
theorem innerJoint_map_index_sub {t : ℕ} [NeZero t] (Es : Fin t → Tripled ι) (β : NNReal)
    (hβ : β ≤ 1) (ℓ : ℕ) :
    (innerJoint Es β hβ ℓ).map (fun ω => (ω.1, ω.2.1)) =
      (FDist.uniform (Fin t)).prod
        (FDist.pi fun j : Fin t => (midJoint (Es j) 0 0 β hβ ℓ).map fun T => T.2.2.2) := by
  have hpair :
      ((FDist.uniform (Fin t)).prod
          (FDist.pi fun j : Fin t => midJoint (Es j) 0 0 β hβ ℓ)).map
            (fun cm => (cm.1, fun j => (cm.2 j).2.2.2))
        = ((FDist.uniform (Fin t)).map (id : Fin t → Fin t)).prod
            ((FDist.pi fun j : Fin t => midJoint (Es j) 0 0 β hβ ℓ).map
              fun m : Fin t → MidTuple ι => fun j => (m j).2.2.2) :=
    FDist.prod_map_pair _ _ (id : Fin t → Fin t)
      (fun m : Fin t → MidTuple ι => fun j => (m j).2.2.2)
  rw [innerJoint_map_index_sub_aux, hpair, FDist.map_id,
    pi_map_pointwise (κ := fun j : Fin t => midJoint (Es j) 0 0 β hβ ℓ)
      (f := fun T : MidTuple ι => T.2.2.2)]

end

end Hardness.FourToOne.Inner
