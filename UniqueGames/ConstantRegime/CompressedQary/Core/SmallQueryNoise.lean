import UniqueGames.ConstantRegime.CompressedQary.Incidence.TableEquiv

/-!
# Small-query `ρ`-noise kernel

The deterministic noisy incidence expansion needs a probability distribution on the
`SmallQuery q r` noise coordinate.  After choosing `SmallLabelSpace q r ≃ Fin R`, this is just the
ordinary long-code product noise kernel from the zero query.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

section

variable {q r R : ℕ} [NeZero q]

/-- The `ρ`-noise kernel on small queries, transported through `ιA`. -/
def _root_.UniqueGames.SmallQuery.noiseKernel
    (ιA : SmallLabelSpace q r ≃ Fin R) (ρ : ℝ) (η : SmallQuery q r) : ℝ :=
  longCodeKernel (q := q) (R := R) ρ 0
    (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
      (q := q) (r := r) ιA η)
open UniqueGames.SmallQuery

/-- The small-query `ρ`-noise kernel is nonnegative for `ρ ∈ [0,1]`. -/
theorem _root_.UniqueGames.SmallQuery.noiseKernel_nonneg_of_unitInterval
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (η : SmallQuery q r) :
    0 ≤ noiseKernel ιA ρ η := by
  exact longCodeKernel_nonneg_of_unitInterval hρ 0
    (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
      (q := q) (r := r) ιA η)

/-- The small-query `ρ`-noise kernel has total mass one. -/
theorem _root_.UniqueGames.SmallQuery.sum_noiseKernel_eq_one
    (ιA : SmallLabelSpace q r ≃ Fin R) (ρ : ℝ) :
    ∑ η : SmallQuery q r, noiseKernel ιA ρ η = 1 := by
  classical
  unfold noiseKernel
  have hsum :=
    Fintype.sum_equiv
      (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
        (q := q) (r := r) ιA)
      (fun η : SmallQuery q r =>
        longCodeKernel (q := q) (R := R) ρ 0
          (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
            (q := q) (r := r) ιA η))
      (fun x : LongCodePoint q R => longCodeKernel (q := q) (R := R) ρ 0 x)
      (by intro η; rfl)
  rw [hsum]
  exact sum_longCodeKernel_eq_one (q := q) (R := R) ρ 0

/-- The small-query `ρ`-noise kernel as an `NNReal` weight. -/
def _root_.UniqueGames.SmallQuery.noiseWeight
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (η : SmallQuery q r) : NNReal :=
  ⟨noiseKernel ιA ρ η, noiseKernel_nonneg_of_unitInterval ιA hρ η⟩

@[simp]
theorem _root_.UniqueGames.SmallQuery.noiseWeight_coe
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (η : SmallQuery q r) :
    (noiseWeight ιA hρ η : ℝ) = noiseKernel ιA ρ η :=
  rfl

/-- The `NNReal` small-query noise weights have total real mass one. -/
theorem _root_.UniqueGames.SmallQuery.sum_noiseWeight_eq_one
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ∑ η : SmallQuery q r, (noiseWeight ιA hρ η : ℝ) = 1 := by
  simpa using sum_noiseKernel_eq_one (q := q) (r := r) (R := R) ιA ρ

end

end

end UniqueGames.ConstantRegime
