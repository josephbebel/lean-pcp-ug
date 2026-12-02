import Mathlib

/-!
# Binary symmetric rank-one forms are squares

Over `𝔽₂`, a symmetric bilinear form of rank at most one is exactly a *square* `α ⊗ α`, and the
root `α` is uniquely determined: it can be read off the diagonal, since `α(u)² = α(u)`.

This is the algebraic fact that repairs Definition 6.29 of TR26-179, *On the Hardness of 4-to-1
Games with Perfect Completeness*. The paper's "at most 4-to-1" claim is false as stated
(`Hardness/FourToOne/ERRATA.md` E84, which gives a counterexample with a 16-element fiber):
adjoining one vector to `U_c` adds `2 dim U_c + 1` dimensions to the tensor square `U_c ⊗ U_c`,
not one, so the acceptance fiber `2^{dim B - dim S}` is not bounded by 4.

The repair changes Bob's *legal alphabet* rather than the dimension count: his answer is required
to be symmetric of rank at most one on each `U'_j ⊗ U'_j`. The allowed labels then no longer form a
subspace. By `eq_on_sup_singleton_of_diag`, a square form on `U' = U ⊔ span {x}` is determined by
its diagonal on `U` and its value at `x ⊗ x`, so a codimension-one inclusion admits at most two
square extensions of a given form, *including* when the form is zero. That is one bit, not one
dimension, and it is what makes the corrected game at most 4-to-1.

`isSquareForm_iff_forall` is the executable legality test: `b u v = b u u * b v v`, which on a
basis reads `M a b = M a a * M b b`, so legality is checkable without searching for a
decomposition.

The main tool for the corrected game's fiber bound is `eq_of_diag_eq_on_span`: a square form is
determined by its diagonal on any spanning set. That is what turns "agree on `U_c`, and agree at
`x ⊗ x`" into "agree on all of `U'_c ⊗ U'_c`". The file ends with the characterization
`isSquareForm_iff_isSymm_and_rank_le_one`.
-/

namespace Hardness.FourToOne

open scoped BigOperators

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- `x * x = x` in `𝔽₂`. -/
theorem zmodTwo_sq : ∀ x : ZMod 2, x * x = x := by decide

theorem zmodTwo_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem zmodTwo_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases zmodTwo_eq_zero_or_one x with h | h
  · exact absurd h hx
  · exact h

/-- The square form `α ⊗ α`, i.e. `(u,v) ↦ α u * α v`. -/
def squareForm (α : V →ₗ[ZMod 2] ZMod 2) : LinearMap.BilinForm (ZMod 2) V where
  toFun u := α u • α
  map_add' u u' := by simp [add_smul]
  map_smul' c u := by simp [mul_smul]

@[simp] theorem squareForm_apply (α : V →ₗ[ZMod 2] ZMod 2) (u v : V) :
    squareForm α u v = α u * α v := by
  show (α u • α) v = _
  simp [smul_eq_mul]

/-- The root is recovered from the diagonal: `(α ⊗ α)(u,u) = α u`. -/
@[simp] theorem squareForm_diag (α : V →ₗ[ZMod 2] ZMod 2) (u : V) :
    squareForm α u u = α u := by
  simp [zmodTwo_sq]

theorem squareForm_isSymm (α : V →ₗ[ZMod 2] ZMod 2) (u v : V) :
    squareForm α u v = squareForm α v u := by
  simp [mul_comm]

/-- `α ↦ α ⊗ α` is injective: the diagonal recovers `α`. -/
theorem squareForm_injective : Function.Injective (squareForm (V := V)) := by
  intro α β h
  ext u
  have hu := congrArg (fun b : LinearMap.BilinForm (ZMod 2) V => b u u) h
  simp only [squareForm_diag] at hu
  exact hu

/-- A bilinear form is a *square form* when it is `α ⊗ α` for some functional `α`.
This is the corrected Bob-legality condition of Definition 6.29. -/
def IsSquareForm (b : LinearMap.BilinForm (ZMod 2) V) : Prop :=
  ∃ α : V →ₗ[ZMod 2] ZMod 2, b = squareForm α

theorem IsSquareForm.isSymm {b : LinearMap.BilinForm (ZMod 2) V} (hb : IsSquareForm b) (u v : V) :
    b u v = b v u := by
  obtain ⟨α, rfl⟩ := hb; exact squareForm_isSymm α u v

@[simp] theorem isSquareForm_zero : IsSquareForm (0 : LinearMap.BilinForm (ZMod 2) V) :=
  ⟨0, by ext u v; simp⟩

theorem isSquareForm_squareForm (α : V →ₗ[ZMod 2] ZMod 2) : IsSquareForm (squareForm α) := ⟨α, rfl⟩

/-! ## The executable matrix criterion -/

/-- **The legality test.** Over `𝔽₂`, `b` is a square form iff `b u v = b u u * b v v`.
On a basis this reads `M a b = M a a * M b b`, so legality is checkable directly. -/
theorem isSquareForm_iff_forall (b : LinearMap.BilinForm (ZMod 2) V) :
    IsSquareForm b ↔ ∀ u v, b u v = b u u * b v v := by
  constructor
  · rintro ⟨α, rfl⟩ u v; simp [zmodTwo_sq]
  · intro h
    refine ⟨⟨⟨fun u => b u u, ?_⟩, ?_⟩, ?_⟩
    · intro u v
      have e1 : b (u + v) (u + v) = b u u + b u v + b v u + b v v := by
        simp [map_add, LinearMap.add_apply]; ring
      have h2 : (b u u * b v v) + (b u u * b v v) = 0 := CharTwo.add_self_eq_zero _
      rw [e1, h u v, h v u, mul_comm (b v v) (b u u)]
      linear_combination h2
    · intro c u
      simp only [RingHom.id_apply, smul_eq_mul]
      have hc : b (c • u) (c • u) = c * c * b u u := by simp [map_smul]; ring
      rw [hc, zmodTwo_sq]
    · ext u v
      simp only [squareForm_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact h u v

/-- The root of a square form, as a linear functional. -/
def sqRoot {b : LinearMap.BilinForm (ZMod 2) V} (hb : IsSquareForm b) :
    V →ₗ[ZMod 2] ZMod 2 :=
  hb.choose

theorem sqRoot_spec {b : LinearMap.BilinForm (ZMod 2) V} (hb : IsSquareForm b) :
    b = squareForm (sqRoot hb) := hb.choose_spec

@[simp] theorem sqRoot_apply {b : LinearMap.BilinForm (ZMod 2) V} (hb : IsSquareForm b) (u : V) :
    sqRoot hb u = b u u := by
  conv_rhs => rw [sqRoot_spec hb]
  simp only [squareForm_diag]

/-! ## A square form is determined by its diagonal on a spanning set

This is what replaces the paper's false dimension count in the corrected game's fiber bound. -/

/-- **Two square forms agreeing on the diagonal over a spanning set are equal.** -/
theorem eq_of_diag_eq_on_span {b₁ b₂ : LinearMap.BilinForm (ZMod 2) V}
    (h₁ : IsSquareForm b₁) (h₂ : IsSquareForm b₂) {S : Set V}
    (hspan : Submodule.span (ZMod 2) S = ⊤)
    (hdiag : ∀ u ∈ S, b₁ u u = b₂ u u) :
    b₁ = b₂ := by
  have hroot : sqRoot h₁ = sqRoot h₂ := by
    apply LinearMap.ext_on hspan
    intro u hu
    simpa using hdiag u hu
  rw [sqRoot_spec h₁, sqRoot_spec h₂, hroot]

/-- Two square forms whose diagonals agree on a submodule `U` and at one extra vector `x` agree
on all of `U ⊔ span {x}`.  This is the form in which the corrected game uses
`eq_of_diag_eq_on_span`. -/
theorem eq_on_sup_singleton_of_diag {b₁ b₂ : LinearMap.BilinForm (ZMod 2) V}
    (h₁ : IsSquareForm b₁) (h₂ : IsSquareForm b₂) {U : Submodule (ZMod 2) V} {x : V}
    (hU : ∀ u ∈ U, b₁ u u = b₂ u u) (hx : b₁ x x = b₂ x x) :
    ∀ u ∈ U ⊔ Submodule.span (ZMod 2) {x}, ∀ v ∈ U ⊔ Submodule.span (ZMod 2) {x},
      b₁ u v = b₂ u v := by
  have hspan : Submodule.span (ZMod 2) ((U : Set V) ∪ {x})
      = U ⊔ Submodule.span (ZMod 2) {x} := by
    rw [Submodule.span_union, Submodule.span_eq]
  have hEq : Set.EqOn (sqRoot h₁) (sqRoot h₂) ((U : Set V) ∪ {x}) := by
    rintro w (hw | hw)
    · simpa using hU w hw
    · simp only [Set.mem_singleton_iff] at hw
      subst hw
      simpa using hx
  have hroot : ∀ w ∈ U ⊔ Submodule.span (ZMod 2) {x}, sqRoot h₁ w = sqRoot h₂ w := by
    intro w hw
    rw [← hspan] at hw
    exact LinearMap.eqOn_span hEq hw
  intro u hu v hv
  rw [sqRoot_spec h₁, sqRoot_spec h₂]
  simp only [squareForm_apply]
  rw [hroot u hu, hroot v hv]

/-! ## Rank characterization -/

/-- A square form has rank at most one. -/
theorem finrank_range_squareForm_le_one [Module.Finite (ZMod 2) V]
    (α : V →ₗ[ZMod 2] ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.range (squareForm α)) ≤ 1 := by
  have hle : LinearMap.range (squareForm α) ≤ Submodule.span (ZMod 2) {α} := by
    rintro _ ⟨u, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨α u, rfl⟩
  rcases eq_or_ne α 0 with rfl | hα
  · have : LinearMap.range (squareForm (0 : V →ₗ[ZMod 2] ZMod 2)) = ⊥ := by
      rw [LinearMap.range_eq_bot]
      ext u v
      simp
    rw [this]
    simp
  · calc Module.finrank (ZMod 2) (LinearMap.range (squareForm α))
        ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {α}) :=
          Submodule.finrank_mono hle
      _ = 1 := finrank_span_singleton hα

/-- **The characterization.** Over `𝔽₂` a bilinear form is a square iff it is symmetric of rank at
most one. This is the statement that Bob's corrected legality condition is exactly the paper's
"symmetric of rank at most one". -/
theorem isSquareForm_iff_isSymm_and_rank_le_one [Module.Finite (ZMod 2) V]
    (b : LinearMap.BilinForm (ZMod 2) V) :
    IsSquareForm b ↔
      ((∀ u v, b u v = b v u) ∧ Module.finrank (ZMod 2) (LinearMap.range b) ≤ 1) := by
  constructor
  · rintro hb
    obtain ⟨α, rfl⟩ := hb
    exact ⟨squareForm_isSymm α, finrank_range_squareForm_le_one α⟩
  · rintro ⟨hsymm, hrank⟩
    rw [isSquareForm_iff_forall]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Module.Free (ZMod 2) (LinearMap.range b) :=
      Module.Free.of_divisionRing (ZMod 2) (LinearMap.range b)
    obtain ⟨φ, hφ⟩ := (Submodule.finrank_le_one_iff_isPrincipal _).1 hrank
    have hmem : ∀ u, ∃ c : ZMod 2, b u = c • φ := by
      intro u
      have hu : b u ∈ Submodule.span (ZMod 2) {φ} := by rw [← hφ]; exact ⟨u, rfl⟩
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hu
      exact ⟨a, ha.symm⟩
    choose c hc using hmem
    have hbuv : ∀ u v, b u v = c u * φ v := by
      intro u v; rw [hc u]; simp [smul_eq_mul]
    have hsym' : ∀ u v, c u * φ v = c v * φ u := by
      intro u v; rw [← hbuv, ← hbuv]; exact hsymm u v
    intro u v
    simp only [hbuv]
    by_cases hφ0 : ∀ w, φ w = 0
    · -- `φ = 0` forces `b = 0`, and the criterion reads `0 = 0 * 0`
      simp [hφ0]
    · push_neg at hφ0
      obtain ⟨w, hw⟩ := hφ0
      have hw1 : φ w = 1 := zmodTwo_eq_one_of_ne_zero hw
      -- symmetry against `w` pins `c` down: `c x = c w * φ x`
      have hcu : ∀ x, c x = c w * φ x := fun x => by
        have h := hsym' x w; rwa [hw1, mul_one] at h
      rcases zmodTwo_eq_zero_or_one (c w) with h0 | h1
      · -- `c ≡ 0`, so `b = 0`
        have hz : ∀ x, c x = 0 := fun x => by rw [hcu x, h0, zero_mul]
        simp [hz]
      · -- `c = φ`, so `b = φ ⊗ φ`; the only nonzero scalar over `𝔽₂` is `1`
        have he : ∀ x, c x = φ x := fun x => by rw [hcu x, h1, one_mul]
        simp only [he]
        rw [zmodTwo_sq, zmodTwo_sq]

end

end Hardness.FourToOne
