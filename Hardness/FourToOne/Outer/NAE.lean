import Hardness.FourToOne.Outer.TripledSet
import Hardness.FourToOne.Prelim.BilinearForms

/-!
# The NAE predicate and satisfiability notions (TR26-179, Section 4.2)

This file formalizes Definitions 4.9-4.12, Propositions 4.13/4.14 and Corollary 4.15 of TR26-179,
"On the Hardness of 4-to-1 Games with Perfect Completeness": the not-all-equal predicate `nae3`,
jointly NAE-satisfying tuples of linear functionals, NAE-satisfying bilinear forms, the
equivalence of the two notions under a tensor decomposition, and the existence of a rank-one
NAE-satisfying form.

Following `Hardness.FourToOne.Prelim.Ambient`, a "linear functional on `𝔽₂^E`" is an ambient
functional `F2Vec ι →ₗ[ZMod 2] ZMod 2` and a "symmetric bilinear map `𝔽₂^E ⊗ 𝔽₂^E → 𝔽₂`" is a
`LinearMap.BilinForm (ZMod 2) (F2Vec ι)`; the paper's coefficient vector `a` of a functional and
coefficient matrix `X` of a bilinear form are `coeffVec` and `coeffMat` below, and the lemmas
`coeffVec_spec` / `coeffMat_spec` say that they are the vector and matrix described in
Definitions 4.10 and 4.11.

Tuples of functionals are indexed by a `List`, matching `Hardness.FourToOne.IsTensorDecomposition`
(Definition 4.12, in `Hardness.FourToOne.Prelim.BilinearForms`); the paper's `r` is `L.length`.
-/

namespace Hardness.FourToOne.Outer

open scoped BigOperators
open Games

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Definition 4.9: the NAE predicate -/

/-- Definition 4.9 of TR26-179: `NAE₃(x₁,x₂,x₃) = x₁+x₂+x₃+x₁x₂+x₂x₃+x₃x₁`. -/
def nae3 (x₁ x₂ x₃ : ZMod 2) : ZMod 2 :=
  x₁ + x₂ + x₃ + x₁ * x₂ + x₂ * x₃ + x₃ * x₁

/-- Definition 4.9 of TR26-179: `NAE₃(x₁,x₂,x₃) = 1` if and only if `x₁, x₂, x₃` are not all
equal. -/
theorem nae3_eq_one_iff (x₁ x₂ x₃ : ZMod 2) :
    nae3 x₁ x₂ x₃ = 1 ↔ ¬(x₁ = x₂ ∧ x₂ = x₃) := by
  revert x₁ x₂ x₃
  decide

@[simp] theorem nae3_one_zero_zero : nae3 1 0 0 = 1 := by decide

/-- Squaring is the identity on `𝔽₂`. -/
theorem zmodTwo_mul_self (x : ZMod 2) : x * x = x := by
  revert x
  decide

/-! ## Coefficient vectors and matrices -/

/-- The coefficient vector `a` of a linear functional on `𝔽₂^ι`, as in Definition 4.10 of
TR26-179: `a_v = f(e_v)`. -/
def coeffVec (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) : F2Vec ι :=
  fun v => f (Pi.single v 1)

/-- The coefficient matrix `X` of a bilinear form on `𝔽₂^ι`, as in Definition 4.11 of TR26-179:
`X_{uv} = f(e_u ⊗ e_v)`. -/
def coeffMat (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) : ι → ι → ZMod 2 :=
  fun u v => f (Pi.single u 1) (Pi.single v 1)

/-- The linear functional `x ↦ ∑_v a_v x_v` with prescribed coefficient vector `a`. -/
def funOfCoeff (a : F2Vec ι) : F2Vec ι →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ v, a v * x v
  map_add' x y := by
    simp only [Pi.add_apply, mul_add]
    rw [Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring

omit [DecidableEq ι] in
@[simp] theorem funOfCoeff_apply (a x : F2Vec ι) : funOfCoeff a x = ∑ v, a v * x v := rfl

@[simp] theorem coeffVec_funOfCoeff (a : F2Vec ι) : coeffVec (funOfCoeff a) = a := by
  funext v
  rw [coeffVec, funOfCoeff_apply, Finset.sum_eq_single v]
  · simp
  · intro u _ hu
    simp [hu]
  · intro h
    exact absurd (Finset.mem_univ v) h

/-- Definition 4.10 of TR26-179: `coeffVec f` is the unique vector `a` with
`f(x) = ∑_v a_v x_v`. -/
theorem coeffVec_spec (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (x : F2Vec ι) :
    f x = ∑ v, coeffVec f v * x v := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hx : (Pi.single v (x v) : F2Vec ι) = x v • (Pi.single v 1 : F2Vec ι) := by
    funext u
    by_cases h : u = v <;> simp [h]
  rw [hx, map_smul, smul_eq_mul, coeffVec, mul_comm]

theorem funOfCoeff_coeffVec (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) : funOfCoeff (coeffVec f) = f :=
  LinearMap.ext fun x => (coeffVec_spec f x).symm

/-- Definition 4.11 of TR26-179: `coeffMat f` is the unique matrix `X` with
`f(x ⊗ y) = ∑_{u,v} X_{uv} x_u y_v`. -/
theorem coeffMat_spec (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (x y : F2Vec ι) :
    f x y = ∑ u, ∑ v, coeffMat f u v * (x u * y v) := by
  have hcol : ∀ v : ι, coeffVec (f x) v = ∑ u, coeffMat f u v * x u := by
    intro v
    have h := coeffVec_spec (f.flip (Pi.single v 1)) x
    have hl : f.flip (Pi.single v 1) x = coeffVec (f x) v := rfl
    have hr : ∀ u : ι, coeffVec (f.flip (Pi.single v 1)) u = coeffMat f u v := fun u => rfl
    rw [hl] at h
    rw [h]
    exact Finset.sum_congr rfl fun u _ => by rw [hr u]
  rw [coeffVec_spec (f x) y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hcol v, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => by ring

/-! ## Definitions 4.10 and 4.11: NAE-satisfiability -/

/-- Definition 4.10 of TR26-179: the linear functionals in `L` (the paper's `f⁽¹⁾, …, f⁽ʳ⁾`, with
`r = L.length`) are *jointly NAE-satisfying* for the tripled set `E` when
`∑ᵢ NAE₃(a⁽ⁱ⁾_{v₁}, a⁽ⁱ⁾_{v₂}, a⁽ⁱ⁾_{v₃}) = 1` for every triple `{v₁,v₂,v₃}` of `E`. -/
def JointlyNAESatisfying (E : Tripled ι) (L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2)) : Prop :=
  ∀ i : Fin E.numTriples,
    (L.map fun g =>
      nae3 (coeffVec g (E.vert i 0)) (coeffVec g (E.vert i 1)) (coeffVec g (E.vert i 2))).sum = 1

/-- Definition 4.10 of TR26-179 in the case `r = 1`: a single linear functional is
*NAE-satisfying*. -/
def NAESatisfyingFun (E : Tripled ι) (g : F2Vec ι →ₗ[ZMod 2] ZMod 2) : Prop :=
  JointlyNAESatisfying E [g]

/-- The left-hand side of the condition in Definition 4.11 of TR26-179,
`X_{v₁v₁} + X_{v₂v₂} + X_{v₃v₃} + X_{v₁v₂} + X_{v₂v₃} + X_{v₃v₁}`. -/
def naeMat (X : ι → ι → ZMod 2) (u v w : ι) : ZMod 2 :=
  X u u + X v v + X w w + X u v + X v w + X w u

/-- Definition 4.11 of TR26-179: a bilinear map `f : 𝔽₂^E ⊗ 𝔽₂^E → 𝔽₂` is *NAE-satisfying* when
its coefficient matrix `X` satisfies
`X_{v₁v₁}+X_{v₂v₂}+X_{v₃v₃}+X_{v₁v₂}+X_{v₂v₃}+X_{v₃v₁} = 1` on every triple of `E`.  The paper
states this for symmetric maps; symmetry is not part of this definition and is assumed separately
where needed (`IsSymm`). -/
def NAESatisfyingBilin (E : Tripled ι) (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) : Prop :=
  ∀ i : Fin E.numTriples, naeMat (coeffMat f) (E.vert i 0) (E.vert i 1) (E.vert i 2) = 1

/-! ## Propositions 4.13 and 4.14 -/

omit [Fintype ι] [DecidableEq ι] in
theorem naeMat_add (X Y : ι → ι → ZMod 2) (u v w : ι) :
    naeMat (fun p q => X p q + Y p q) u v w = naeMat X u v w + naeMat Y u v w := by
  simp only [naeMat]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The rank-one case of the computation behind Propositions 4.13 and 4.14: for the matrix
`X_{pq} = a_p a_q` the combination of Definition 4.11 is exactly `NAE₃(a_u, a_v, a_w)`.  This is
where `a_p a_p = a_p` over `𝔽₂` is used. -/
theorem naeMat_mul_self (a : ι → ZMod 2) (u v w : ι) :
    naeMat (fun p q => a p * a q) u v w = nae3 (a u) (a v) (a w) := by
  simp only [naeMat, nae3, zmodTwo_mul_self]

omit [Fintype ι] in
/-- The computation behind Propositions 4.13 and 4.14: if the coefficient matrix `X` of `f` is
`X_{pq} = ∑ᵢ a⁽ⁱ⁾_p a⁽ⁱ⁾_q`, then the left-hand side of Definition 4.11 on a triple `(u,v,w)`
equals the left-hand side of Definition 4.10 on that triple. -/
theorem naeMat_sum_eq_sum_nae3 (L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2)) (u v w : ι) :
    naeMat (fun p q => (L.map fun g => coeffVec g p * coeffVec g q).sum) u v w
      = (L.map fun g => nae3 (coeffVec g u) (coeffVec g v) (coeffVec g w)).sum := by
  induction L with
  | nil => simp [naeMat, nae3]
  | cons g L ih =>
      have hsplit :
          (fun p q => ((g :: L).map fun h => coeffVec h p * coeffVec h q).sum)
            = fun p q => coeffVec g p * coeffVec g q
                + (L.map fun h => coeffVec h p * coeffVec h q).sum := by
        funext p q
        simp
      rw [hsplit, naeMat_add, naeMat_mul_self, ih]
      simp

omit [Fintype ι] in
/-- The coefficient matrix of a form satisfying Equation (4.2) of Definition 4.12. -/
theorem coeffMat_of_sum_eq {f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)}
    {L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2)}
    (h : ∀ x y, f x y = (L.map fun g => g x * g y).sum) (p q : ι) :
    coeffMat f p q = (L.map fun g => coeffVec g p * coeffVec g q).sum :=
  h _ _

omit [Fintype ι] in
/-- The two-sided form of Propositions 4.13 and 4.14 of TR26-179: whenever Equation (4.2) of
Definition 4.12 holds, the symmetric bilinear map `f` is NAE-satisfying (Definition 4.11) if and
only if the functionals of `L` are jointly NAE-satisfying (Definition 4.10). -/
theorem naeSatisfyingBilin_iff_jointlyNAE {E : Tripled ι}
    {f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)} {L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2)}
    (h : ∀ x y, f x y = (L.map fun g => g x * g y).sum) :
    NAESatisfyingBilin E f ↔ JointlyNAESatisfying E L := by
  have key : ∀ i : Fin E.numTriples,
      naeMat (coeffMat f) (E.vert i 0) (E.vert i 1) (E.vert i 2)
        = (L.map fun g => nae3 (coeffVec g (E.vert i 0)) (coeffVec g (E.vert i 1))
            (coeffVec g (E.vert i 2))).sum := by
    intro i
    have hX : coeffMat f = fun p q => (L.map fun g => coeffVec g p * coeffVec g q).sum := by
      funext p q
      exact coeffMat_of_sum_eq h p q
    rw [hX]
    exact naeMat_sum_eq_sum_nae3 L _ _ _
  constructor
  · intro hf i
    rw [← key i]
    exact hf i
  · intro hL i
    rw [key i]
    exact hL i

omit [Fintype ι] in
/-- Proposition 4.13 of TR26-179: any tensor decomposition of an NAE-satisfying symmetric bilinear
map is jointly NAE-satisfying. -/
theorem jointlyNAESatisfying_of_isTensorDecomposition {E : Tripled ι}
    {f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)} {L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2)}
    (hd : IsTensorDecomposition f L) (hf : NAESatisfyingBilin E f) :
    JointlyNAESatisfying E L :=
  (naeSatisfyingBilin_iff_jointlyNAE hd.sum_eq).1 hf

omit [Fintype ι] in
/-- Proposition 4.14 of TR26-179: conversely, if Equation (4.2) holds for jointly NAE-satisfying
linear functionals then the bilinear map is NAE-satisfying.  (Symmetry of `f` is not needed for
this implication.) -/
theorem naeSatisfyingBilin_of_jointlyNAESatisfying {E : Tripled ι}
    {f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)} {L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2)}
    (h : ∀ x y, f x y = (L.map fun g => g x * g y).sum) (hL : JointlyNAESatisfying E L) :
    NAESatisfyingBilin E f :=
  (naeSatisfyingBilin_iff_jointlyNAE h).2 hL

/-! ## Corollary 4.15 -/

/-- The coefficient vector used in Corollary 4.15 of TR26-179: the indicator of the set containing
exactly the first vertex of each triple.  On every triple it takes the values `1, 0, 0`, so it is
NAE-satisfying, and it is nonzero as soon as `E` has a triple. -/
def firstVertexIndicator (E : Tripled ι) : F2Vec ι :=
  fun v => if v ∈ Finset.univ.image (fun i : Fin E.numTriples => E.vert i 0) then 1 else 0

omit [Fintype ι] in
@[simp] theorem firstVertexIndicator_vert_zero (E : Tripled ι) (i : Fin E.numTriples) :
    firstVertexIndicator E (E.vert i 0) = 1 := by
  have : E.vert i 0 ∈ Finset.univ.image (fun i : Fin E.numTriples => E.vert i 0) :=
    Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  simp [firstVertexIndicator, this]

omit [Fintype ι] in
theorem firstVertexIndicator_vert_ne_zero (E : Tripled ι) (i : Fin E.numTriples) {j : Fin 3}
    (hj : j ≠ 0) : firstVertexIndicator E (E.vert i j) = 0 := by
  have hnot : E.vert i j ∉ Finset.univ.image (fun i : Fin E.numTriples => E.vert i 0) := by
    intro hmem
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 hmem
    have := E.vert_injective (a₁ := (i', 0)) (a₂ := (i, j)) hi'
    exact hj (congrArg Prod.snd this).symm
  simp [firstVertexIndicator, hnot]

/-- The functional of Corollary 4.15 of TR26-179: a nonzero NAE-satisfying linear functional on a
nonempty tripled set. -/
def naeFunctional (E : Tripled ι) : F2Vec ι →ₗ[ZMod 2] ZMod 2 :=
  funOfCoeff (firstVertexIndicator E)

theorem naeSatisfyingFun_naeFunctional (E : Tripled ι) :
    NAESatisfyingFun E (naeFunctional E) := by
  intro i
  have h0 : coeffVec (naeFunctional E) (E.vert i 0) = 1 := by
    simp [naeFunctional]
  have h1 : coeffVec (naeFunctional E) (E.vert i 1) = 0 := by
    simp only [naeFunctional, coeffVec_funOfCoeff]
    exact firstVertexIndicator_vert_ne_zero E i (by decide)
  have h2 : coeffVec (naeFunctional E) (E.vert i 2) = 0 := by
    simp only [naeFunctional, coeffVec_funOfCoeff]
    exact firstVertexIndicator_vert_ne_zero E i (by decide)
  simp [h0, h1, h2]

theorem naeFunctional_ne_zero {E : Tripled ι} (hE : 0 < E.numTriples) : naeFunctional E ≠ 0 := by
  intro h
  have h1 : coeffVec (naeFunctional E) (E.vert ⟨0, hE⟩ 0) = 1 := by simp [naeFunctional]
  rw [h] at h1
  simp [coeffVec] at h1

/-- The rank of the rank-one form `(x,y) ↦ φ(x)φ(y)` of a nonzero functional is `1`. -/
theorem bilinRank_rankOneForm {φ : F2Vec ι →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) :
    bilinRank (rankOneForm φ) = 1 := by
  have hone : ∃ x, φ x = 1 := by
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra hcon
      exact hφ (LinearMap.ext fun x => by simpa using not_exists.1 hcon x)
    rcases zmod_two_eq_zero_or_one (φ x) with h | h
    · exact absurd h hx
    · exact ⟨x, h⟩
  have hrange : LinearMap.range (rankOneForm φ) = Submodule.span (ZMod 2) {φ} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨φ x, rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨x, hx⟩ := hone
      exact ⟨x, by simp [rankOneForm, hx]⟩
  rw [bilinRank, hrange, finrank_span_singleton hφ]

/-- Corollary 4.15 of TR26-179: for a nonempty tripled set there is an NAE-satisfying symmetric
bilinear map `f : 𝔽₂^E ⊗ 𝔽₂^E → 𝔽₂` of rank one. -/
theorem exists_naeSatisfyingBilin_bilinRank_eq_one (E : Tripled ι) (hE : 0 < E.numTriples) :
    ∃ f : LinearMap.BilinForm (ZMod 2) (F2Vec ι),
      IsSymm f ∧ NAESatisfyingBilin E f ∧ bilinRank f = 1 := by
  refine ⟨rankOneForm (naeFunctional E), ?_, ?_, bilinRank_rankOneForm (naeFunctional_ne_zero hE)⟩
  · intro x y
    simp [mul_comm]
  · refine naeSatisfyingBilin_of_jointlyNAESatisfying (L := [naeFunctional E]) ?_
      (naeSatisfyingFun_naeFunctional E)
    intro x y
    simp

end

end Hardness.FourToOne.Outer
