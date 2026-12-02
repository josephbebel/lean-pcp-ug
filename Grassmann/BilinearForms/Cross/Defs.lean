import Grassmann.BilinearForms.Sign

/-!
# Generalized crosses

The generalized crosses on `F₂^{p×q}`, the target class of the degree-one classification. A
generalized cross is one of three kinds of sign functions: a row sketch `T ↦ φ(uᵀ T)`, a column
sketch `T ↦ ψ(T v)`, or a mixed cross with `u, v ≠ 0`, which equals `φ(uᵀ T)` when
`v · (uᵀ T) = σ` and `ψ(T v)` otherwise. Row and column sketches are separate constructors rather
than special cases of the mixed formula. In a mixed cross, `φ` and `ψ` are functions on all of
`F₂^q` and `F₂^p`, but only their values on the half-space selected by `σ` matter. The file also
defines negation and transposition of crosses and the predicate `IsGeneralizedCross`.
-/

namespace Grassmann.BilinearForms
section

/-- Data presenting a generalized cross: a row sketch, a column sketch, or a mixed cross. -/
inductive Cross (p q : ℕ) where
  /-- A function depending only on one row readout `uᵀ T`. -/
  | rowSketch (u : Fin p → F2) (φ : (Fin q → F2) → Sign)
  /-- A function depending only on one column readout `T v`. -/
  | columnSketch (v : Fin q → F2) (ψ : (Fin p → F2) → Sign)
  /-- A mixed cross: `φ (uᵀ T)` when `v · (uᵀ T) = σ`, and `ψ (T v)` otherwise. -/
  | mixedCross (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
      (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)

namespace Cross

/-- Evaluate a generalized cross on a matrix. -/
def eval {p q : ℕ} : Cross p q → MatrixSpace p q → Sign
  | rowSketch u φ, T => φ (rowReadout u T)
  | columnSketch v ψ, T => ψ (columnReadout T v)
  | mixedCross u v _ _ σ φ ψ, T =>
      if dotProduct v (rowReadout u T) = σ then
        φ (rowReadout u T)
      else
        ψ (columnReadout T v)

instance {p q : ℕ} : CoeFun (Cross p q) (fun _ => MatrixSpace p q → Sign) :=
  ⟨eval⟩

@[simp] theorem rowSketch_apply {p q : ℕ} (u : Fin p → F2)
    (φ : (Fin q → F2) → Sign) (T : MatrixSpace p q) :
    rowSketch u φ T = φ (rowReadout u T) := by
  rfl

@[simp] theorem columnSketch_apply {p q : ℕ} (v : Fin q → F2)
    (ψ : (Fin p → F2) → Sign) (T : MatrixSpace p q) :
    columnSketch v ψ T = ψ (columnReadout T v) := by
  rfl

theorem mixedCross_apply_of_branch_eq {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (σ : F2) (φ : (Fin q → F2) → Sign)
    (ψ : (Fin p → F2) → Sign) (T : MatrixSpace p q)
    (hbranch : dotProduct v (rowReadout u T) = σ) :
    mixedCross u v hu hv σ φ ψ T = φ (rowReadout u T) := by
  simp [eval, hbranch]

theorem mixedCross_apply_of_branch_ne {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (σ : F2) (φ : (Fin q → F2) → Sign)
    (ψ : (Fin p → F2) → Sign) (T : MatrixSpace p q)
    (hbranch : dotProduct v (rowReadout u T) ≠ σ) :
    mixedCross u v hu hv σ φ ψ T = ψ (columnReadout T v) := by
  simp [eval, hbranch]

/-- Negate every output of a generalized cross. -/
def neg {p q : ℕ} : Cross p q → Cross p q
  | rowSketch u φ => rowSketch u (negateSignFunction φ)
  | columnSketch v ψ => columnSketch v (negateSignFunction ψ)
  | mixedCross u v hu hv σ φ ψ =>
      mixedCross u v hu hv σ (negateSignFunction φ) (negateSignFunction ψ)

instance {p q : ℕ} : Neg (Cross p q) := ⟨neg⟩

@[simp] theorem neg_apply {p q : ℕ} (G : Cross p q) (T : MatrixSpace p q) :
    (-G) T = -G T := by
  cases G with
  | rowSketch u φ => rfl
  | columnSketch v ψ => rfl
  | mixedCross u v hu hv σ φ ψ =>
      by_cases hbranch : dotProduct v (rowReadout u T) = σ
      · simp [Neg.neg, neg, eval, negateSignFunction, hbranch]
      · simp [Neg.neg, neg, eval, negateSignFunction, hbranch]

@[simp] theorem neg_neg_apply {p q : ℕ} (G : Cross p q)
    (T : MatrixSpace p q) :
    (- -G) T = G T := by
  simp

/-- Transpose a generalized cross.  A mixed cross swaps branches and flips `σ`. -/
def transpose {p q : ℕ} : Cross p q → Cross q p
  | rowSketch u φ => columnSketch u φ
  | columnSketch v ψ => rowSketch v ψ
  | mixedCross u v hu hv σ φ ψ => mixedCross v u hv hu (σ + 1) ψ φ

/-- Evaluation commutes with matrix transpose. -/
@[simp] theorem transpose_apply {p q : ℕ} (G : Cross p q)
    (T : MatrixSpace q p) :
    G.transpose T = G T.transpose := by
  cases G with
  | rowSketch u φ =>
      simp [transpose, eval]
  | columnSketch v ψ =>
      simp [transpose, eval]
  | mixedCross u v hu hv σ φ ψ =>
      simp only [transpose, eval, rowReadout_transpose, columnReadout_transpose]
      have hbit : dotProduct u (rowReadout v T) = dotProduct v (columnReadout T u) := by
        rw [← rowReadout_transpose]
        exact (dotProduct_rowReadout_transpose u v T).symm
      rw [hbit]
      by_cases hbranch : dotProduct v (columnReadout T u) = σ
      · simp [hbranch]
      · have hflip : dotProduct v (columnReadout T u) = σ + 1 :=
          (f2_eq_add_one_iff_ne _ _).mpr hbranch
        simp [hflip]

/-- Transposing twice recovers the same sign function. -/
@[simp] theorem transpose_transpose_apply {p q : ℕ} (G : Cross p q)
    (T : MatrixSpace p q) :
    G.transpose.transpose T = G T := by
  rw [transpose_apply, transpose_apply]
  rfl

/-- Negation and transposition commute as sign functions. -/
theorem transpose_neg_apply {p q : ℕ} (G : Cross p q) (T : MatrixSpace q p) :
    (-G).transpose T = -G.transpose T := by
  simp

end Cross

/-- A sign function is a generalized cross if it agrees everywhere with the evaluation of some
`Cross p q`. -/
def IsGeneralizedCross {p q : ℕ} (f : MatrixSpace p q → Sign) : Prop :=
  ∃ G : Cross p q, ∀ T, f T = G T

theorem IsGeneralizedCross.neg {p q : ℕ} {f : MatrixSpace p q → Sign}
    (hf : IsGeneralizedCross f) : IsGeneralizedCross (negateSignFunction f) := by
  rcases hf with ⟨G, hG⟩
  refine ⟨-G, ?_⟩
  intro T
  simp [negateSignFunction, hG]

theorem IsGeneralizedCross.transpose {p q : ℕ} {f : MatrixSpace p q → Sign}
    (hf : IsGeneralizedCross f) :
    IsGeneralizedCross (fun T : MatrixSpace q p => f T.transpose) := by
  rcases hf with ⟨G, hG⟩
  refine ⟨G.transpose, ?_⟩
  intro T
  simp [hG]

end
end Grassmann.BilinearForms
