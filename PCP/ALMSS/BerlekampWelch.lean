import PCP.Polynomial.SchwartzZippel

/-!
# Scalar Berlekamp–Welch decoding

The algebraic core of the bivariate stitching in `PCP.ALMSS.BivariateStitch`. For injective
evaluation points `a i` and data `b i`, a polynomial `p` of degree `≤ r` is recovered from any
solution `(C, E)` of the Berlekamp–Welch equations `C(a i) = E(a i)·b i` with `deg C ≤ 3r`,
`deg E ≤ 2r`, provided `p` agrees with `b` on at least `3r+1` points.

* `bw_exists`: if `p` disagrees with `b` on at most `2r` points, the error-locator pair
  `(C, E) = (p·E, ∏_{bad}(X - a i))` solves the equations, with `E ≠ 0`.
* `bw_unique`: if `p` agrees with `b` on at least `3r+1` points, every solution satisfies
  `C = p·E`, so `p = C / E` is recovered.
-/

namespace PCP.ALMSS
section

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Berlekamp–Welch uniqueness.** If the evaluation points `a i` are distinct and `p`
(degree `≤ r`) agrees with `b` on at least `3r+1` of them, then every solution `(C, E)` of the
Berlekamp–Welch equations `C(a i) = E(a i)·b i` with `deg C ≤ 3r`, `deg E ≤ 2r` satisfies
`C = p·E`. -/
theorem bw_unique {N r : ℕ} (a : Fin N → F) (hnd : Function.Injective a) (b : Fin N → F)
    (p : Polynomial F) (hp : p.natDegree ≤ r)
    (hagree : 3 * r + 1 ≤ (Finset.univ.filter (fun i => p.eval (a i) = b i)).card)
    (C E : Polynomial F) (hC : C.natDegree ≤ 3 * r) (hE : E.natDegree ≤ 2 * r)
    (heq : ∀ i, C.eval (a i) = E.eval (a i) * b i) :
    C = p * E := by
  classical
  set H := C - p * E with hHdef
  have hHdeg : H.natDegree ≤ 3 * r := by
    rw [hHdef]
    refine le_trans (Polynomial.natDegree_sub_le C (p * E)) (max_le hC ?_)
    exact le_trans (Polynomial.natDegree_mul_le) (by omega)
  rcases eq_or_ne H 0 with hH0 | hH0
  · exact sub_eq_zero.mp hH0
  · exfalso
    set good := Finset.univ.filter (fun i => p.eval (a i) = b i) with hgood
    have hsub : good.image a ⊆ Finset.univ.filter (fun x : F => H.eval x = 0) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [hgood, Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hHdef]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul]
      rw [heq i, hi.2]; ring
    have hcard1 : 3 * r + 1 ≤ (good.image a).card := by
      rw [Finset.card_image_of_injective good hnd]; exact hagree
    have hcard2 := PCP.polynomial_rootSet_card_le_natDegree H hH0
    have hle : (good.image a).card ≤ 3 * r :=
      le_trans (Finset.card_le_card hsub) (le_trans hcard2 hHdeg)
    omega

omit [Fintype F] in
/-- **Berlekamp–Welch existence.** If `p` (degree `≤ r`) disagrees with `b` at at most `2r` of
the points `a i`, the Berlekamp–Welch equations have a solution `(C, E)` with `deg C ≤ 3r`,
`deg E ≤ 2r` and `E ≠ 0` (namely `E = ∏_{bad}(X - a i)`, `C = p·E`). -/
theorem bw_exists {N r : ℕ} (a : Fin N → F) (b : Fin N → F)
    (p : Polynomial F) (hp : p.natDegree ≤ r)
    (hbad : (Finset.univ.filter (fun i => p.eval (a i) ≠ b i)).card ≤ 2 * r) :
    ∃ C E : Polynomial F, C.natDegree ≤ 3 * r ∧ E.natDegree ≤ 2 * r ∧ E ≠ 0 ∧
      ∀ i, C.eval (a i) = E.eval (a i) * b i := by
  classical
  set bad := Finset.univ.filter (fun i => p.eval (a i) ≠ b i) with hbaddef
  set E : Polynomial F := ∏ i ∈ bad, (Polynomial.X - Polynomial.C (a i)) with hEdef
  have hEne : E ≠ 0 := by
    rw [hEdef]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero (a i))
  have hEdeg : E.natDegree ≤ 2 * r := by
    rw [hEdef, Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero (a i))]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact hbad
  refine ⟨p * E, E, ?_, hEdeg, hEne, ?_⟩
  · refine le_trans (Polynomial.natDegree_mul_le) ?_
    omega
  · intro i
    by_cases hi : p.eval (a i) = b i
    · simp only [Polynomial.eval_mul]
      rw [hi]; ring
    · have hzero : E.eval (a i) = 0 := by
        rw [hEdef, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) ?_
        simp
      simp only [Polynomial.eval_mul, hzero, mul_zero, zero_mul]

end

end
end PCP.ALMSS
