import Slice.Harmonic.Extension.Basic
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
import Slice.Complement
import Boolean.Polynomial.OneSub
open Finset

/-!
# Complement symmetry for harmonic extensions

`harmonicExtension_complFun`: under the complement map `Slice n r ≃ Slice n (n-r)`, the harmonic
extension transforms by `x ↦ 1 - x`. The invariance principle of Filmus, Kindler, Mossel and
Wimmer (*Invariance principle on the slice*) is stated for `p = r/n ≤ 1/2`; this identity
transfers results to the complementary slice (`Invariance.FKMW.Theorem.Complement`).
-/

namespace Slice
open Boolean

open scoped BigOperators

noncomputable section

/-- Complement symmetry: for `r ≤ n`, the harmonic extension of `f ∘ complement` on
`Slice n (n-r)` at `x` equals the harmonic extension of `f` at `1 - x`. Both sides satisfy
`IsHarmonicExtension` on the complementary slice, so they agree by uniqueness. -/
lemma harmonicExtension_complFun
    {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) (x : Fin n → ℝ) :
    harmonicExtension (n := n) (r := n - r) (Slice.complFun (n := n) (m := r) hrn f) x =
      harmonicExtension (n := n) (r := r) f (fun i => 1 - x i) := by
  classical
  let fC : Slice n (n - r) → ℝ := Slice.complFun (n := n) (m := r) hrn f
  -- Use uniqueness of harmonic extension on the complementary slice.
  have h1 : IsHarmonicExtension fC (harmonicExtension fC) :=
    harmonicExtension_spec fC
  have h2 : IsHarmonicExtension fC (fun x => harmonicExtension f (fun i => 1 - x i)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro T
      -- `1 - 1_T = 1_{Tᶜ}` and `Tᶜ` corresponds to `complInv hrn T`.
      have hind :
          (fun i => (1 : ℝ) - (if i ∈ T.1 then (1 : ℝ) else 0)) =
            (fun i => if i ∈ (Slice.complInv (n := n) (m := r) hrn T).1 then (1 : ℝ) else 0) := by
        ext i
        by_cases hi : i ∈ T.1
        · simp [Slice.complInv, hi]
        · simp [Slice.complInv, hi]
      -- Evaluate on the original slice via the complement inverse.
      simpa [fC, Slice.complFun, hind] using
        (harmonicExtension_slice_eq (n := n) (r := r) f (Slice.complInv (n := n) (m := r) hrn T))
    · intro i x t
      -- Multilinearity follows from multilinearity of `harmonicExtension f`,
      -- using the affine change `t ↦ 1-t`.
      let x' : Fin n → ℝ := fun j => 1 - x j
      have hx' :
          (fun j => 1 - Function.update x i t j) = Function.update x' i (1 - t) := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [x', Function.update_self]
        · simp [x', Function.update_of_ne hj]
      have hx'0 :
          (fun j => 1 - Function.update x i 0 j) = Function.update x' i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [x', Function.update_self]
        · simp [x', Function.update_of_ne hj]
      have hx'1 :
          (fun j => 1 - Function.update x i 1 j) = Function.update x' i 0 := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [x', Function.update_self]
        · simp [x', Function.update_of_ne hj]
      have hml :=
        (harmonicExtension_spec (n := n) (r := r) f).multilinear i x' (1 - t)
      have hml' :
          harmonicExtension f (Function.update x' i (1 - t)) =
            (1 - t) * harmonicExtension f (Function.update x' i 1) +
              t * harmonicExtension f (Function.update x' i 0) := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using hml
      simp [hx', hx'0, hx'1, x', hml', add_comm]
    · intro x
      -- Harmonicity is preserved, with a sign flip on each discrete derivative.
      let x' : Fin n → ℝ := fun j => 1 - x j
      have hharm :
          (∑ i : Fin n,
              (harmonicExtension f (Function.update x' i 1) -
                harmonicExtension f (Function.update x' i 0))) = 0 :=
        (harmonicExtension_spec (n := n) (r := r) f).harmonic x'
      -- Evaluate `1 - update` at the endpoints `0/1`.
      have hx0 : ∀ i : Fin n,
          (fun j => 1 - Function.update x i 0 j) = Function.update x' i 1 := by
        intro i
        ext j
        by_cases hj : j = i
        · subst hj
          simp [x', Function.update_self]
        · simp [x', Function.update_of_ne hj]
      have hx1 : ∀ i : Fin n,
          (fun j => 1 - Function.update x i 1 j) = Function.update x' i 0 := by
        intro i
        ext j
        by_cases hj : j = i
        · subst hj
          simp [x', Function.update_self]
        · simp [x', Function.update_of_ne hj]
      have hrewrite :
          (∑ i : Fin n,
              (harmonicExtension f (fun j => 1 - Function.update x i 1 j) -
                harmonicExtension f (fun j => 1 - Function.update x i 0 j)))
            =
          ∑ i : Fin n, (harmonicExtension f (Function.update x' i 0) -
            harmonicExtension f (Function.update x' i 1)) := by
        refine Fintype.sum_congr _ _ ?_
        intro i
        simp [hx0 i, hx1 i]
      have :
          (∑ i : Fin n, (harmonicExtension f (Function.update x' i 0) -
            harmonicExtension f (Function.update x' i 1))) = 0 := by
        -- The sum is the negative of the harmonicity sum at `x'`.
        have hneg :
            Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
                (harmonicExtension f (Function.update x' i 0) -
                  harmonicExtension f (Function.update x' i 1)))
              =
            - Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
                (harmonicExtension f (Function.update x' i 1) -
                  harmonicExtension f (Function.update x' i 0))) := by
          calc
            Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
                (harmonicExtension f (Function.update x' i 0) -
                  harmonicExtension f (Function.update x' i 1)))
                =
              Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
                - (harmonicExtension f (Function.update x' i 1) -
                  harmonicExtension f (Function.update x' i 0))) := by
                    refine Finset.sum_congr rfl ?_
                    intro i _hi
                    ring
            _ =
              - Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
                    (harmonicExtension f (Function.update x' i 1) -
                      harmonicExtension f (Function.update x' i 0))) := by
                  simp
        have hharm' :
            Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
                (harmonicExtension f (Function.update x' i 1) -
                  harmonicExtension f (Function.update x' i 0))) = 0 := by
          simpa using hharm
        simp [hneg, hharm']
      simpa [hrewrite] using this
    · -- Degree bound: `x ↦ harmonicExtension f (1-x)` is represented by `oneSub` of the
      -- representing polynomial.
      rcases (harmonicExtension_spec (n := n) (r := r) f).degree_le with ⟨p, hpdeg, hpeval⟩
      refine ⟨MultilinearPoly.oneSub p, ?_, ?_⟩
      · -- Degree is preserved under `oneSub`.
        have h :=
          MultilinearPoly.hasDegreeAtMost_oneSub (n := n) (p := p) (d := min r (n - r)) hpdeg
        -- `min (n-r) (n-(n-r)) = min (n-r) r = min r (n-r)`.
        simpa [Nat.sub_sub_self hrn, Nat.min_comm, Nat.min_left_comm, Nat.min_assoc] using h
      · intro x
        have honeSub := MultilinearPoly.eval_oneSub (n := n) p x
        simpa [hpeval] using honeSub
  have huniq :
      harmonicExtension (n := n) (r := n - r) fC =
        (fun x => harmonicExtension (n := n) (r := r) f (fun i => 1 - x i)) :=
    harmonicExtension_unique (n := n) (r := n - r) (Nat.sub_le n r) fC
      (harmonicExtension (n := n) (r := n - r) fC)
      (fun x => harmonicExtension (n := n) (r := r) f (fun i => 1 - x i)) h1 h2
  simpa [fC] using congrArg (fun F => F x) huniq

end

end Slice
