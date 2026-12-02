import Invariance.FKMW.PolySplit.AsPoly
import Invariance.FKMW.CubeGaussian.Swap.Basic
open Finset

/-!
# Variable support of multilinear polynomials and the split `q = A + x_k B`

Facts about the variables a multilinear polynomial depends on, used in the inductive proof of the
`2 → 4` (fourth-moment) bound on the mixed cube/Gaussian hybrid space. The predicate
`supportedOn q vars` says that every monomial of `q` uses only variables in `vars`. Every `q`
splits as `q = polySplitAPoly q k + x_k · polySplitBPoly q k` (`eval_split`); if `q` is supported
on `insert k vars`, both parts are supported on `vars`, and the squared coefficients of `q` are
the sum of those of the two parts (`sum_coeff_sq_split`). A polynomial supported on `∅` is the
constant `q.coeff ∅`, so its moments at any hybrid point are powers of that constant. None of this
depends on the bias `p`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ}

/-- Every monomial of `q` with nonzero coefficient uses only variables in `vars`. -/
def supportedOn (q : MultilinearPoly n) (vars : Finset (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), q.coeff S ≠ 0 → S ⊆ vars

lemma supportedOn_empty_iff (q : MultilinearPoly n) :
    supportedOn (n := n) q ∅ ↔ (∀ S : Finset (Fin n), S ≠ ∅ → q.coeff S = 0) := by
  constructor
  · intro h S hS
    by_contra hne
    have : S ⊆ (∅ : Finset (Fin n)) := h S (by simpa using hne)
    have : S = ∅ := (Finset.subset_empty).1 this
    exact hS this
  · intro h S hS
    have : S = ∅ := by
      by_contra hne
      have : q.coeff S = 0 := h S hne
      exact hS this
    subst this
    exact Finset.empty_subset _

lemma coeff_eq_zero_of_supportedOn_empty (q : MultilinearPoly n)
    (hsup : supportedOn (n := n) q ∅) :
    ∀ S : Finset (Fin n), S ≠ ∅ → q.coeff S = 0 := by
  intro S hS
  by_contra hne
  have hsub : S ⊆ (∅ : Finset (Fin n)) := hsup S hne
  have hSe : S = ∅ := (Finset.subset_empty).1 hsub
  exact hS hSe

lemma supportedOn_polySplitAPoly (q : MultilinearPoly n) (k : Fin n) (vars : Finset (Fin n))
    (hq : supportedOn (n := n) q (insert k vars)) :
    supportedOn (n := n) (PolySplitAsPoly.polySplitAPoly (n := n) q k) vars := by
  intro S hS
  by_cases hkS : k ∈ S
  ·
    have : (PolySplitAsPoly.polySplitAPoly (n := n) q k).coeff S = 0 := by
      simp [PolySplitAsPoly.polySplitAPoly, hkS]
    exfalso
    exact hS this
  ·
    have hqcoeff : q.coeff S ≠ 0 := by
      intro h0
      apply hS
      simp [PolySplitAsPoly.polySplitAPoly, hkS, h0]
    have hqS : S ⊆ insert k vars := hq S hqcoeff
    intro i hi
    have : i ∈ insert k vars := hqS hi
    have hik : i ≠ k := by
      intro hik
      subst hik
      exact hkS hi
    simpa [Finset.mem_insert, hik] using this

lemma supportedOn_polySplitBPoly (q : MultilinearPoly n) (k : Fin n) (vars : Finset (Fin n))
    (hq : supportedOn (n := n) q (insert k vars)) :
    supportedOn (n := n) (PolySplitAsPoly.polySplitBPoly (n := n) q k) vars := by
  intro S hS
  by_cases hkS : k ∈ S
  ·
    have : (PolySplitAsPoly.polySplitBPoly (n := n) q k).coeff S = 0 := by
      simp [PolySplitAsPoly.polySplitBPoly, hkS]
    exfalso
    exact hS this
  ·
    have hqcoeff : q.coeff (insert k S) ≠ 0 := by
      intro h0
      apply hS
      simp [PolySplitAsPoly.polySplitBPoly, hkS, h0]
    have hqS : insert k S ⊆ insert k vars := hq (insert k S) hqcoeff
    intro i hi
    have : i ∈ insert k vars := hqS (by
      have : i ∈ insert k S := by simp [hi]
      exact this)
    have hik : i ≠ k := by
      intro hik
      subst hik
      exact hkS hi
    simpa [Finset.mem_insert, hik] using this

lemma eval_split (q : MultilinearPoly n) (k : Fin n) (x : Fin n → ℝ) :
    q.eval x
      =
    (PolySplitAsPoly.polySplitAPoly (n := n) q k).eval x
      + x k * (PolySplitAsPoly.polySplitBPoly (n := n) q k).eval x := by
  have h := Lindeberg.polySplit_eval (p := q) (k := k) (x := x)
  simpa [PolySplitAsPoly.polySplitAPoly_eval (n := n) q k x,
    PolySplitAsPoly.polySplitBPoly_eval (n := n) q k x] using h

lemma sum_coeff_sq_split (q : MultilinearPoly n) (k : Fin n) :
    (∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ))
      =
    (∑ S : Finset (Fin n), ((PolySplitAsPoly.polySplitAPoly (n := n) q k).coeff S) ^ (2 : ℕ))
      +
    (∑ S : Finset (Fin n), ((PolySplitAsPoly.polySplitBPoly (n := n) q k).coeff S) ^ (2 : ℕ)) := by
  classical
  have hA :
      (∑ S : Finset (Fin n), ((PolySplitAsPoly.polySplitAPoly (n := n) q k).coeff S) ^ (2 : ℕ))
        =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∉ S), (q.coeff S) ^ (2 : ℕ) := by
    classical
    simp [PolySplitAsPoly.polySplitAPoly_coeff, Finset.sum_filter]
  have hB :
      (∑ S : Finset (Fin n), ((PolySplitAsPoly.polySplitBPoly (n := n) q k).coeff S) ^ (2 : ℕ))
        =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∉ S), (q.coeff (insert k S)) ^ (2 : ℕ) := by
    classical
    simp [PolySplitAsPoly.polySplitBPoly_coeff, Finset.sum_filter]
  have horig :
      (∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ))
        =
        (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∉ S), (q.coeff S) ^ (2 : ℕ))
        +
      (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∉ S), (q.coeff (insert k S)) ^ (2 : ℕ)) := by
    have hsplit :
        (∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ))
          =
        (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∉ S), (q.coeff S) ^ (2 : ℕ))
          +
        (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∈ S), (q.coeff S) ^ (2 : ℕ)) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        (Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ : Finset (Finset (Fin n))))
          (p := fun S : Finset (Fin n) => k ∈ S)
          (f := fun S : Finset (Fin n) => (q.coeff S) ^ (2 : ℕ))).symm
    rw [hsplit]
    have hbij :
        (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∈ S), (q.coeff S) ^ (2 : ℕ))
          =
        (∑ T ∈ (Finset.univ.filter fun T : Finset (Fin n) => k ∉ T), (q.coeff (insert k T)) ^ (2 : ℕ)) := by
      classical
      symm
      refine Finset.sum_bij' (fun T _ => insert k T) (fun S _ => S.erase k) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        exact Finset.mem_insert_self k T
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        exact Finset.notMem_erase k S
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact Finset.erase_insert hT
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact Finset.insert_erase hS
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        simp only
    simp [hbij]
  rw [hA, hB]
  simp [horig]

lemma eval_replaceOn_eq_const_of_supportedOn_empty
    (p0 : ℝ) (s : Finset (Fin n)) (q : MultilinearPoly n)
    (hsup : supportedOn (n := n) q ∅) :
    (fun ω : Ω n =>
        q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
      =
    fun _ : Ω n => q.coeff ∅ := by
  funext ω
  unfold MultilinearPoly.eval
  have hcoeff0 := coeff_eq_zero_of_supportedOn_empty (n := n) q hsup
  have :
      (∑ S' : Finset (Fin n), q.coeff S' * ∏ i ∈ S',
          (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) i)
        =
      q.coeff ∅ * (∏ i ∈ (∅ : Finset (Fin n)),
        (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) i) := by
    refine (Finset.sum_eq_single ∅ ?_ ?_).trans ?_
    · intro T hT hTne
      have : q.coeff T = 0 := hcoeff0 T (by simpa using hTne)
      simp [this]
    · intro hmem
      simp at hmem
    · simp
  simpa using this

lemma integral_eval_replaceOn_pow_eq_coeff_empty_pow
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (q : MultilinearPoly n)
    (hsup : supportedOn (n := n) q ∅) (m : ℕ) :
    (∫ ω : Ω n,
        (q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ m
        ∂(μΩ (n := n) p0))
      =
    (q.coeff ∅) ^ m := by
  have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have heval :
      (fun ω : Ω n =>
        q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
        =
      fun _ : Ω n => q.coeff ∅ :=
    eval_replaceOn_eq_const_of_supportedOn_empty (n := n) (p0 := p0) (s := s) q hsup
  have hcongr :
      (∫ ω : Ω n,
          (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ m
          ∂(μΩ (n := n) p0))
        =
      (∫ ω : Ω n, ((q.coeff ∅) ^ m) ∂(μΩ (n := n) p0)) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    have hω := congrFun heval ω
    simpa using congrArg (fun t : ℝ => t ^ m) hω
  rw [hcongr]
  simp

end CubeGaussian

end
