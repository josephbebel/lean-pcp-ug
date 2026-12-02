import PCP.ALMSS.LineChart
import Probability.Average.Fubini

/-!
# Claim 8.5: averaging over canonical lines

For a direction `y` with nonzero pivot coordinate `y i`, the affine section `{b | b i = 0}`
contains exactly one point of every line parallel to `y`. The equivalence
`canonicalLinePivotEquiv` `(t, b) ↦ b + t • y` turns the average over all base points into the
average over this section whenever the averaged quantity is invariant under moving the base point
along its line (`avg_lineInvariant_eq_avg_canonicalSection`). This is used in Claim 8.5 of §8.1 of
Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and
Applications to Coding*.
-/

namespace PCP.BGHSV04
section
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The pivot-zero section used to represent parallel affine lines. -/
abbrev canonicalLineSection {m : ℕ} (i : Fin m) : Type _ :=
  {b : Fin m → F // b i = 0}

/-- The affine coordinates `(t, b) ↦ b + t • y` on `F^m`, for a direction `y` with nonzero pivot
coordinate `y i` and `b` in the pivot-zero section. -/
def canonicalLinePivotEquiv {m : ℕ} (i : Fin m) (y : Fin m → F) (hy : y i ≠ 0) :
    F × canonicalLineSection (F := F) i ≃ (Fin m → F) :=
  { toFun := fun p => p.2.1 + p.1 • y
    invFun := fun x =>
      (x i / y i,
        ⟨x - (x i / y i) • y, by
          simp only [Pi.sub_apply, Pi.smul_apply, sub_eq_zero, smul_eq_mul]
          field_simp⟩)
    left_inv := by
      intro p
      apply Prod.ext
      · simp only [Pi.add_apply, Pi.smul_apply, p.2.2, smul_eq_mul]
        field_simp
        ring
      · apply Subtype.ext
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [p.2.2]
        field_simp [hy]
        ring
    right_inv := by
      intro x
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring }

/-- If `f` is constant along every line of direction `y` (with `y i ≠ 0`), the average of `f` over
`F^m` equals its average over the pivot-zero section `{b | b i = 0}`. -/
theorem avg_lineInvariant_eq_avg_canonicalSection {m : ℕ}
    (i : Fin m) (y : Fin m → F) (hy : y i ≠ 0)
    (f : (Fin m → F) → ℝ)
    (hinv : ∀ (x : Fin m → F) (t : F), f (x + t • y) = f x) :
    Probability.avg f =
      Probability.avg (fun b : canonicalLineSection (F := F) i => f b.1) := by
  let : Nonempty (canonicalLineSection (F := F) i) :=
    ⟨⟨(0 : Fin m → F), by simp⟩⟩
  let e := canonicalLinePivotEquiv i y hy
  have hreindex :
      Probability.avg (fun p : F × canonicalLineSection (F := F) i => f (e p)) = Probability.avg f := by
    exact Probability.avg_equiv e f
  have hcollapse :
      Probability.avg (fun p : F × canonicalLineSection (F := F) i => f (e p)) =
        Probability.avg (fun b : canonicalLineSection (F := F) i => f b.1) := by
    calc
      Probability.avg (fun p : F × canonicalLineSection (F := F) i => f (e p)) =
          Probability.avg (fun p : F × canonicalLineSection (F := F) i => f p.2.1) := by
            apply Probability.avg_eq_of_const
            intro p
            change f (p.2.1 + p.1 • y) = f p.2.1
            exact hinv p.2.1 p.1
      _ = Probability.avg (fun t : F =>
          Probability.avg (fun b : canonicalLineSection (F := F) i => f b.1)) := by
            simpa using (Probability.avg_prod_eq_avg_avg
              (fun _t : F => fun b : canonicalLineSection (F := F) i => f b.1))
      _ = Probability.avg (fun b : canonicalLineSection (F := F) i => f b.1) := by
            exact Probability.avg_const _
  exact hreindex.symm.trans hcollapse

end
end
end PCP.BGHSV04
