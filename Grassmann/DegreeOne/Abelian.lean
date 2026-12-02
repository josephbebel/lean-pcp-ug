import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Boolean degree-1 functions on finite product domains (folklore, Theorem 7.1)

Source: Filmus, Ihringer, *Boolean degree 1 functions on some classical association schemes*,
arXiv:1801.06034v4, §7 ("Graphs from groups"), the "Finite Abelian groups" paragraph,
Theorem 7.1.

The paper phrases this for `G = ∏_{i=1}^n ℤ_{m_i}`, but (as it remarks: "the same
argument is clearly valid for all product domains") the abelian group structure plays no role
in the statement or the proof; only finiteness of each factor is used. We formalize the
product-domain version directly: `f` on `∀ i, τ i` (`τ : Fin n → Type*`, each factor nonempty)
has *degree 1* if `f x = ∑ i, φ i (x i)` for some family of real-valued univariate functions
`φ i : τ i → ℝ`.

A degenerate case the paper's literal statement misses: at `n = 0`, the domain `∀ i : Fin 0,
τ i` has exactly one point, so any Boolean `f` is trivially "degree 1", but the paper's
conclusion `f(x) = φ_i(x_i)` for some `i ∈ [n]` is unsatisfiable since `[0] = ∅` has no
witness `i`. We add the hypothesis `0 < n` to rule this out.

## Main theorem

* `eq_coord_of_isBooleanDegreeOne`: Theorem 7.1.
-/

namespace Grassmann.DegreeOne

namespace Abelian

noncomputable section

open scoped BigOperators

variable {n : ℕ} {τ : Fin n → Type*}

/-- **Degree-1 function on a product domain** (the definition in the paragraph of Theorem 7.1,
without the group structure). `f` on `∀ i, τ i` has degree 1 if `f x = ∑ i, φ i (x i)` for some
family of real-valued univariate functions `φ`. -/
def IsDegreeOneProduct (f : (∀ i, τ i) → ℝ) : Prop :=
  ∃ φ : ∀ i, τ i → ℝ, ∀ x, f x = ∑ i, φ i (x i)

/-- The value of `∑ k, φ k` at a point updated at a single coordinate `i` to `b`, minus its
value at the same point updated at `i` to `a`, equals `φ i b - φ i a`. -/
private theorem sum_update_sub_sum_update [DecidableEq (Fin n)] (φ : ∀ i, τ i → ℝ)
    (x : ∀ i, τ i) (i : Fin n) (a b : τ i) :
    (∑ k, φ k (Function.update x i b k)) - (∑ k, φ k (Function.update x i a k)) =
      φ i b - φ i a := by
  have h0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ≠ i →
      φ k (Function.update x i b k) - φ k (Function.update x i a k) = 0 := by
    intro k _ hk; simp [hk]
  have h1 : i ∉ (Finset.univ : Finset (Fin n)) →
      φ i (Function.update x i b i) - φ i (Function.update x i a i) = 0 :=
    fun h => absurd (Finset.mem_univ i) h
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i h0 h1]
  simp

/-- **Core contradiction**: if `f = ∑ φ` is Boolean, two distinct coordinates `i ≠ j` cannot both
have a strictly increasing pair of values, since that would force three strictly increasing
real values `f p < f q < f r`, impossible for a `{0,1}`-valued `f`. -/
private theorem not_two_increasing [DecidableEq (Fin n)] [∀ i, Nonempty (τ i)]
    {f : (∀ i, τ i) → ℝ} (hbool : ∀ x, f x = 0 ∨ f x = 1) (φ : ∀ i, τ i → ℝ)
    (hf : ∀ x, f x = ∑ i, φ i (x i)) {i j : Fin n} (hij : i ≠ j) {yi zi : τ i}
    (hi : φ i yi < φ i zi) {yj zj : τ j} (hj : φ j yj < φ j zj) : False := by
  classical
  let base : ∀ k, τ k := fun k => Classical.arbitrary (τ k)
  let x1 : ∀ k, τ k := Function.update base j yj
  let p : ∀ k, τ k := Function.update x1 i yi
  let q : ∀ k, τ k := Function.update x1 i zi
  let r : ∀ k, τ k := Function.update q j zj
  have hqj : q j = yj := by
    have e1 : q j = x1 j := Function.update_of_ne hij.symm zi x1
    have e2 : x1 j = yj := Function.update_self j yj base
    exact e1.trans e2
  have hqeq : Function.update q j yj = q := by
    rw [← hqj]; exact Function.update_eq_self j q
  have epq : f q - f p = φ i zi - φ i yi := by
    rw [hf q, hf p]
    exact sum_update_sub_sum_update φ x1 i yi zi
  have eqr : f r - f q = φ j zj - φ j yj := by
    have hbase := sum_update_sub_sum_update φ q j yj zj
    rw [hqeq] at hbase
    rw [hf r, hf q]
    exact hbase
  have e1 : f p < f q := by linarith
  have e2 : f q < f r := by linarith
  rcases hbool p with h1 | h1 <;> rcases hbool q with h2 | h2 <;> rcases hbool r with h3 | h3 <;>
    linarith

/-- Given a coordinate `i₀` at which every *other* coordinate's summand is constant, `f` collapses
to a single Boolean univariate function of `x i₀`. -/
private theorem exists_psi_of_constant_elsewhere [DecidableEq (Fin n)] [∀ i, Nonempty (τ i)]
    {f : (∀ i, τ i) → ℝ} (hbool : ∀ x, f x = 0 ∨ f x = 1) (φ : ∀ i, τ i → ℝ)
    (hf : ∀ x, f x = ∑ i, φ i (x i)) (i₀ : Fin n)
    (hOther : ∀ k, k ≠ i₀ → ∀ y z : τ k, φ k y = φ k z) :
    ∃ ψ : τ i₀ → ℝ, (∀ t, ψ t = 0 ∨ ψ t = 1) ∧ ∀ x, f x = ψ (x i₀) := by
  classical
  set C : ℝ := ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i₀, φ k (Classical.arbitrary (τ k))
    with hC
  have hsplit : ∀ x : ∀ k, τ k,
      f x = φ i₀ (x i₀) + ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i₀, φ k (x k) := by
    intro x
    rw [hf x, ← Finset.add_sum_erase (Finset.univ) (fun k => φ k (x k)) (Finset.mem_univ i₀)]
  have hcollapse : ∀ x : ∀ k, τ k, f x = φ i₀ (x i₀) + C := by
    intro x
    rw [hsplit x, hC]
    congr 1
    exact Finset.sum_congr rfl fun k hk => hOther k (Finset.ne_of_mem_erase hk) (x k) _
  refine ⟨fun t => φ i₀ t + C, ?_, hcollapse⟩
  intro t
  show φ i₀ t + C = 0 ∨ φ i₀ t + C = 1
  let x0 : ∀ k, τ k := Function.update (fun k => Classical.arbitrary (τ k)) i₀ t
  have hx0i : x0 i₀ = t := Function.update_self i₀ t _
  have : f x0 = φ i₀ t + C := by rw [hcollapse x0, hx0i]
  rw [← this]
  exact hbool x0

/-- **Theorem 7.1 of Filmus–Ihringer.**

If `f` is a Boolean `{0,1}`-valued degree-1 function on a finite product domain `∀ i, τ i`
(`n > 0`, every `τ i` nonempty), then `f(x) = ψ(x i)` for a single coordinate `i` and a Boolean
`ψ : τ i → ℝ`. -/
theorem eq_coord_of_isBooleanDegreeOne (hn : 0 < n) [∀ i, Nonempty (τ i)]
    {f : (∀ i, τ i) → ℝ} (hbool : ∀ x, f x = 0 ∨ f x = 1) (hdeg : IsDegreeOneProduct f) :
    ∃ (i : Fin n) (ψ : τ i → ℝ), (∀ t, ψ t = 0 ∨ ψ t = 1) ∧ ∀ x, f x = ψ (x i) := by
  classical
  obtain ⟨φ, hf⟩ := hdeg
  have not_two_nonconst : ∀ {i j : Fin n} {yi zi : τ i} {yj zj : τ j}, i ≠ j →
      φ i yi ≠ φ i zi → φ j yj ≠ φ j zj → False := by
    intro i j yi zi yj zj hij hi' hj'
    rcases hi'.lt_or_gt with hi'' | hi'' <;> rcases hj'.lt_or_gt with hj'' | hj'' <;>
      exact not_two_increasing hbool φ hf hij hi'' hj''
  by_cases hex : ∃ i, ∃ y z : τ i, φ i y ≠ φ i z
  · obtain ⟨i₀, y₀, z₀, hy₀z₀⟩ := hex
    have hOther : ∀ k, k ≠ i₀ → ∀ y z : τ k, φ k y = φ k z := by
      intro k hk y z
      by_contra hyz
      exact not_two_nonconst hk hyz hy₀z₀
    obtain ⟨ψ, hψbool, hψ⟩ := exists_psi_of_constant_elsewhere hbool φ hf i₀ hOther
    exact ⟨i₀, ψ, hψbool, hψ⟩
  · push Not at hex
    have hall : ∀ k, ∀ y z : τ k, φ k y = φ k z := hex
    let i₀ : Fin n := ⟨0, hn⟩
    obtain ⟨ψ, hψbool, hψ⟩ :=
      exists_psi_of_constant_elsewhere hbool φ hf i₀ (fun k _ y z => hall k y z)
    exact ⟨i₀, ψ, hψbool, hψ⟩

end

end Abelian

end Grassmann.DegreeOne
