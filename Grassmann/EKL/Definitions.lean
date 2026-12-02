import Mathlib

/-!
# Matrix model and Fourier definitions for EKL

Basic definitions for the formalization of Ellis, Kindler and Lifshitz (EKL), *An analogue of
Bonami's lemma for functions on spaces of linear maps*: the bilinear scheme `Bil K n m`, zoom
sets and restriction globalness, the pseudorandomness notion of Definition D.2 of Fei–Minzer–Wang,
*On the Hardness of 4-to-1 Games with Perfect Completeness* (ECCC TR26-179), and the trace
characters with the Fourier coefficients and level parts they define.
-/

noncomputable section

namespace Grassmann.EKL

open Finset

/-- The bilinear scheme: `n × m` matrices over `K`, i.e. `𝓛(K^m, K^n)`. -/
abbrev Bil (K : Type*) (n m : ℕ) := Matrix (Fin n) (Fin m) K

/-- Average of `f` over a finite set, with the junk value `0` on the empty set. -/
def avgOn {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

/-- The restriction of `f : (V →ₗ[K] W) → ℂ` to the affine family `A' ↦ ι ∘ A' ∘ π + T`,
where `π : V → V ⧸ V₁` is the quotient map, `ι : W₁ → W` the inclusion and `T` a fixed
shift; it is a function of `A' : (V ⧸ V₁) →ₗ[K] W₁`. -/

def restrictFunction {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (T : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    ((V ⧸ V₁) →ₗ[K] W₁) → ℂ :=
  fun A' => f (W₁.subtype.comp (A'.comp V₁.mkQ) + T)

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-! ## 1. Restrictions and globalness (EKL §1) -/

/-- The zoom-in / zoom-out set `{M | M * U = V and X * M = Y}` inside `Bil K n m`.

This is EKL's `d`-restriction domain for `d = i + j`: the zoom-in `M * U = V` fixes `M` on an
at-most-`i`-dimensional subspace of the source, and the zoom-out `X * M = Y` fixes `M` modulo an
at-most-`j`-codimensional subspace of the target. -/
def zoomSet {n m i j : ℕ} (U : Matrix (Fin m) (Fin i) K) (V : Matrix (Fin n) (Fin i) K)
    (X : Matrix (Fin j) (Fin n) K) (Y : Matrix (Fin j) (Fin m) K) :
    Finset (Bil K n m) :=
  Finset.univ.filter fun M => M * U = V ∧ X * M = Y

/-- **EKL `(d, ε)`-restriction globalness**.

`f` is `(d, ε)`-restriction global when every `d`-restriction of `f` has squared `L²`-norm at
most `ε`, the norm being taken with respect to the uniform measure on the restriction domain. -/
def IsRestrictionGlobal {n m : ℕ} (d : ℕ) (ε : ℝ) (f : Bil K n m → ℝ) : Prop :=
  ∀ i j : ℕ, i + j ≤ d →
    ∀ (U : Matrix (Fin m) (Fin i) K) (V : Matrix (Fin n) (Fin i) K)
      (X : Matrix (Fin j) (Fin n) K) (Y : Matrix (Fin j) (Fin m) K),
      (zoomSet U V X Y).Nonempty →
      avgOn (zoomSet U V X Y) (fun M => f M ^ 2) ≤ ε

/-- **TR26-179, Definition D.2** ("`f` is `(q, ε)`-pseudorandom").

Note the convention difference from `IsRestrictionGlobal`: TR26-179 pins `q` columns *and*
`q` rows, i.e. it fixes the two block widths at `q` each rather than bounding their sum.
TR26-179 also writes the conclusion as a conditional expectation rather than a squared
`L²`-norm; for `{0,1}`-valued `f` the two agree.  `isRestrictionGlobal_of_isPseudorandomFun`
compares the two notions. -/
def IsPseudorandomFun {n l : ℕ} (q : ℕ) (ε : ℝ) (f : Bil K n l → ℝ) : Prop :=
  ∀ (Y₁ : Matrix (Fin l) (Fin q) K) (Z₁ : Matrix (Fin n) (Fin q) K)
    (Y₂ : Matrix (Fin q) (Fin n) K) (Z₂ : Matrix (Fin q) (Fin l) K),
    (zoomSet Y₁ Z₁ Y₂ Z₂).Nonempty → avgOn (zoomSet Y₁ Z₁ Y₂ Z₂) f ≤ ε

/-- Zero-padding of a matrix on the right to `c` columns (columns beyond `b` are zero; if
`c < b`, the extra columns of `M` are dropped).  Used, with `padRows`, to compare the two
restriction notions. -/

def padCols {a b c : ℕ} (M : Matrix (Fin a) (Fin b) K) : Matrix (Fin a) (Fin c) K :=
  fun i j => if hj : j.val < b then M i ⟨j.val, hj⟩ else 0

/-- Zero-padding of a matrix at the bottom to `c` rows (rows beyond `a` are zero; if `c < a`, the
extra rows of `M` are dropped). -/
def padRows {a b c : ℕ} (M : Matrix (Fin a) (Fin b) K) : Matrix (Fin c) (Fin b) K :=
  fun i j => if hi : i.val < a then M ⟨i.val, hi⟩ j else 0

lemma mul_padCols {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) K)
    (M : Matrix (Fin b) (Fin c) K) :
    A * padCols (c := d) M = padCols (c := d) (A * M) := by
  ext i j
  by_cases hj : j.val < b
  · simp [padCols, Matrix.mul_apply]
  · simp [padCols, Matrix.mul_apply, mul_zero]

lemma padRows_mul {a b c d : ℕ} (M : Matrix (Fin a) (Fin b) K)
    (A : Matrix (Fin b) (Fin c) K) :
    padRows (c := d) M * A = padRows (c := d) (M * A) := by
  ext i j
  by_cases hi : i.val < a
  · simp [padRows, hi, Matrix.mul_apply]
  · simp [padRows, hi, Matrix.mul_apply, zero_mul]

/-- From TR26-179's Definition D.2 to EKL's restriction-globalness, at the *same* index.

Padding a zoom-in matrix with zero columns (and the corresponding target columns with zeros)
does not change the zoom set, and likewise for zoom-out rows; so an `(i, j)` restriction with
`i + j ≤ q` is also a `(q, q)` restriction in TR26-179's sense.  For `{0,1}`-valued `f` the mean
and the squared `L²`-norm coincide.

This lets Definition-D.2 pseudorandomness be fed to `levelD_inequality`, which together with the
outer-product spectrum gives `lemmaD5`. -/
theorem isRestrictionGlobal_of_isPseudorandomFun {n l q : ℕ} {ε : ℝ} {f : Bil K n l → ℝ}
    (h01 : ∀ X, f X = 0 ∨ f X = 1) (hf : IsPseudorandomFun q ε f) :
    IsRestrictionGlobal q ε f := by
  intro i j hij U V X Y hnon
  have hi : i ≤ q := by omega
  have hj : j ≤ q := by omega
  let Uq : Matrix (Fin l) (Fin q) K := padCols U
  let Vq : Matrix (Fin n) (Fin q) K := padCols V
  let Xq : Matrix (Fin q) (Fin n) K := padRows X
  let Yq : Matrix (Fin q) (Fin l) K := padRows Y
  have hpc : ∀ (A B : Matrix (Fin n) (Fin i) K),
      padCols (c := q) A = padCols (c := q) B ↔ A = B := by
    intro A B
    constructor
    · intro h
      ext a b
      have := congrFun (congrFun h a) (Fin.castLE hi b)
      simpa [padCols] using this
    · intro h
      rw [h]
  have hpr : ∀ (A B : Matrix (Fin j) (Fin l) K),
      padRows (c := q) A = padRows (c := q) B ↔ A = B := by
    intro A B
    constructor
    · intro h
      ext a b
      have := congrFun (congrFun h (Fin.castLE hj a)) b
      simpa [padRows] using this
    · intro h
      rw [h]
  have hset : zoomSet Uq Vq Xq Yq = zoomSet U V X Y := by
    ext M
    simp only [zoomSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mul_padCols, padRows_mul]
    simp only [Vq, Yq]
    rw [hpc, hpr]
  have hsq : ∀ M : Bil K n l, f M ^ 2 = f M := by
    intro M
    rcases h01 M with hM | hM <;> simp [hM]
  have hp := hf Uq Vq Xq Yq (by simpa [hset] using hnon)
  rw [hset] at hp
  simpa [hsq] using hp

/-! ## 2. Fourier analysis on the bilinear scheme (EKL §3) -/

/-- The nondegenerate pairing `⟨S, X⟩ = Tr(Sᵀ X) = ∑ᵢⱼ Sᵢⱼ Xᵢⱼ` on `Bil K n m`.

EKL index their characters by `X ∈ 𝓛(W, V)` and pair via `Tr(X A)`; transposing turns that into
this pairing on a single matrix space. -/
def bilPairing {n m : ℕ} (S X : Bil K n m) : K := Matrix.trace (S.transpose * X)

/-- The character `u_S(X) = ψ(⟨S, X⟩)` of the additive group of `Bil K n m`, for a nontrivial
additive character `ψ` of `K`.  EKL write `u_X(A) = ω^{τ(Tr(XA))}`. -/
def bilChar {n m : ℕ} (ψ : AddChar K ℂ) (S X : Bil K n m) : ℂ := ψ (bilPairing S X)

omit [DecidableEq K] in
/-- Every finite field carries a nontrivial additive character.  Because `bilPairing S ·` is
surjective onto `K` for every `S ≠ 0`, nontriviality of `ψ` already makes `{bilChar ψ S}_S` an
orthonormal basis; no primitivity hypothesis is needed. -/
theorem exists_addChar_ne_one : ∃ ψ : AddChar K ℂ, ψ ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (α := K) (a := 1)).2 one_ne_zero
  exact ⟨ψ, fun h => hψ (by simp [h])⟩

/-- Average of a complex-valued function over all of `Bil K n m`. -/
def cavg {n m : ℕ} (f : Bil K n m → ℂ) : ℂ :=
  (∑ X : Bil K n m, f X) / (Fintype.card (Bil K n m) : ℂ)

/-- `p`-th moment `‖f‖_p^p = 𝔼[|f|^p]` with respect to the uniform measure. -/
def mom {n m : ℕ} (p : ℕ) (f : Bil K n m → ℂ) : ℝ :=
  avgOn Finset.univ fun X => ‖f X‖ ^ p

/-- Fourier coefficient `f̂(S) = ⟨f, u_S⟩`. -/
def fourierCoeff {n m : ℕ} (ψ : AddChar K ℂ) (f : Bil K n m → ℂ) (S : Bil K n m) : ℂ :=
  cavg fun X => f X * star (bilChar ψ S X)

/-- The degree-`d` (level-`d`) part `f^{=d} = ∑_{rank S = d} f̂(S) u_S`.

EKL show that this rank grading agrees with their junta-degree grading. -/
def levelPart {n m : ℕ} (ψ : AddChar K ℂ) (d : ℕ) (f : Bil K n m → ℂ) : Bil K n m → ℂ :=
  fun X => ∑ S ∈ Finset.univ.filter fun S : Bil K n m => S.rank = d,
    fourierCoeff ψ f S * bilChar ψ S X

/-- The degree-`≤ d` truncation `f^{≤d}`. -/
def truncDeg {n m : ℕ} (ψ : AddChar K ℂ) (d : ℕ) (f : Bil K n m → ℂ) : Bil K n m → ℂ :=
  fun X => ∑ S ∈ Finset.univ.filter fun S : Bil K n m => S.rank ≤ d,
    fourierCoeff ψ f S * bilChar ψ S X
end Grassmann.EKL
end
