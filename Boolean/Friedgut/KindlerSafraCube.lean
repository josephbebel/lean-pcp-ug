import Boolean.Friedgut.Defs

/-!
# Friedgut: definitions for the `p`-biased Kindler–Safra theorem (Theorem 2.9)

This file defines Boolean functions, juntas and the Fourier tail weight on the `p`-biased cube,
with elementary facts about them, as used in the statement of the following theorem.
Friedgut, *On the measure of intersecting families, uniqueness and stability* (Combinatorica
2008), Theorem 2.9
(quoting Kindler–Safra, *Noise-resistant Boolean functions are juntas*, Theorem 3):

> Let `0 < p < 1` and `t ≥ 1` an integer. Then there exist `ε₀`, `c` and `K` such that the
> following holds. Let `ε < ε₀` and let `f : {0,1}ⁿ → {0,1}` be such that
> `∑_{|S|>t} f̂(S)² = ε`. Then there exists a function `g : {0,1}ⁿ → {0,1}` which depends on at
> most `K` coordinates and so that `‖f - g‖₂² < c ε`.

## Formalization choices

* The constants `ε₀ > 0`, `c > 0`, `K` are quantified after `p, t` and *before* `n` and `f`, so
  they depend on `p` and `t` only. The theorem itself, in the form uniform over `p ∈ [a,b]`
  (`Boolean.KindlerSafra.kindler_safra_cube_uniform`), and its pointwise case `kindler_safra_cube`
  (`a = b = p`) are stated and proved in `Boolean.KindlerSafra.Main`.
* Hypothesis: tail weight `≤ ε` rather than `= ε`. This is equivalent in strength: the `≤` form
  specialises to the `=` form, and conversely given tail weight `ε' ≤ ε < ε₀` the `=` form at `ε'`
  yields distance `≤ c ε' ≤ c ε`.
* Conclusion: `≤ c * ε`, not `< c * ε`. The strict form is false at `ε = 0`: e.g. `f` a
  dictator has tail weight `0` (for `t ≥ 1`), and `‖f - g‖² < 0` is impossible. With `≤`, the
  `ε = 0` case asks that a `{0,1}`-valued `f` of degree `≤ t` be *exactly* a `K`-junta; under
  `μ_p` the characters `χ_S` are products of affine functions of the `x_i`, so Fourier degree
  equals polynomial degree, and Nisan–Szegedy gives that `f` depends on at most `t · 2^(t-1)`
  coordinates, a bound independent of `n` and `p`.
-/

open Finset

namespace Boolean.Friedgut

noncomputable section

variable {n : ℕ}

/-- `f` takes only the values `0` and `1`. -/
def IsBoolean (f : Finset (Fin n) → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

/-- `g` depends only on the coordinates in `J`. -/
def DependsOn (J : Finset (Fin n)) (g : Finset (Fin n) → ℝ) : Prop :=
  ∀ x y : Finset (Fin n), (∀ i ∈ J, i ∈ x ↔ i ∈ y) → g x = g y

/-- `g` is a `K`-junta: it depends on at most `K` coordinates. -/
def DependsOnAtMost (K : ℕ) (g : Finset (Fin n) → ℝ) : Prop :=
  ∃ J : Finset (Fin n), J.card ≤ K ∧ DependsOn J g

/-- The `μ_p` Fourier weight of `f` above level `t`: `∑_{|S|>t} f̂(S)²`. -/
def tailWeight (p : ℝ) (t : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => t < S.card), fhat p f S ^ 2

/-! ## Elementary junta facts -/

theorem DependsOn.mono {J J' : Finset (Fin n)} {g : Finset (Fin n) → ℝ} (h : DependsOn J g)
    (hJ : J ⊆ J') : DependsOn J' g :=
  fun x y hxy => h x y fun i hi => hxy i (hJ hi)

theorem DependsOnAtMost.mono {K K' : ℕ} {g : Finset (Fin n) → ℝ} (h : DependsOnAtMost K g)
    (hK : K ≤ K') : DependsOnAtMost K' g := by
  obtain ⟨J, hJ, hg⟩ := h
  exact ⟨J, hJ.trans hK, hg⟩

theorem dependsOn_const (J : Finset (Fin n)) (a : ℝ) :
    DependsOn J (fun _ : Finset (Fin n) => a) :=
  fun _ _ _ => rfl

theorem dependsOnAtMost_const (K : ℕ) (a : ℝ) :
    DependsOnAtMost K (fun _ : Finset (Fin n) => a) :=
  ⟨∅, by simp, dependsOn_const _ a⟩

theorem isBoolean_zero : IsBoolean (fun _ : Finset (Fin n) => (0 : ℝ)) := fun _ => Or.inl rfl

theorem isBoolean_one : IsBoolean (fun _ : Finset (Fin n) => (1 : ℝ)) := fun _ => Or.inr rfl

/-- There are only finitely many `{0,1}`-valued functions on the cube. -/
theorem finite_isBoolean : {g : Finset (Fin n) → ℝ | IsBoolean g}.Finite := by
  have h : {g : Finset (Fin n) → ℝ | IsBoolean g} =
      Set.pi Set.univ (fun _ => ({0, 1} : Set ℝ)) := by
    ext g
    simp [IsBoolean]
  rw [h]
  exact Set.Finite.pi fun _ => Set.toFinite _

/-- The `{0,1}`-valued functions depending only on the coordinates in `J` form a finite set. -/
theorem finite_isBoolean_dependsOn (J : Finset (Fin n)) :
    {g : Finset (Fin n) → ℝ | IsBoolean g ∧ DependsOn J g}.Finite :=
  finite_isBoolean.subset fun _ hg => hg.1

/-- The `{0,1}`-valued `K`-juntas form a finite set (for fixed `n`). -/
theorem finite_isBoolean_dependsOnAtMost (K : ℕ) :
    {g : Finset (Fin n) → ℝ | IsBoolean g ∧ DependsOnAtMost K g}.Finite :=
  finite_isBoolean.subset fun _ hg => hg.1

end

end Boolean.Friedgut
