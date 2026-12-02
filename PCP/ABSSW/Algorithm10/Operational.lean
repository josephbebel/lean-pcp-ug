import PCP.ABSSW.Algorithm10.Degree
import PCP.ABSSW.VanishingCertificate

/-!
# Appendix E, Algorithm 10: the certificate polynomial of the honest prover

For a polynomial `P` in `m` variables, the honest prover of Algorithm 10 in TR26-134 runs
`MultiDivide` by `Z_H(X_1), …, Z_H(X_m)` and forms the certificate polynomial
`M(X, Y) = Σ_i Q_i(X) · Y_i` from the quotients `Q_i`. This file proves the identities
`M(X, 0) = 0` and, when `P` vanishes on the grid `H^m`, `M(X, Z_H(X)) = P`, together with the
bound `deg M ≤ deg P`. The definitions come in two forms: indexed by `Fin (n + 1)`, the form the
division loop is stated in, and indexed by `Fin m` with `0 < m`, obtained by renaming.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The quotients `Q_i` of `MultiDivide` by `Z_H(X_0), …, Z_H(X_n)`, in increasing coordinate
order. -/
def appendixEAlgorithm10OperationalQuotients
    {n : ℕ} (H : Finset F) (P : MvPolynomial (Fin (n + 1)) F) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
  (appendixEAlgorithm10MultiDivide H
    (appendixEAlgorithm10CoordinateOrder n) P).1

/-- The certificate polynomial `Σ_i Q_i(X) · Y_i` built from the quotients of
`appendixEAlgorithm10OperationalQuotients`. -/
def appendixEAlgorithm10OperationalCertificate
    {n : ℕ} (H : Finset F) (P : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin ((n + 1) + (n + 1))) F :=
  zeroGridVanishingCertificate (appendixEAlgorithm10OperationalQuotients H P)

/-- Substituting `Y = Z_H(X)` into the certificate polynomial of `Q` gives `Σ_i Z_H(X_i) Q_i`. -/
theorem zeroGridVanishingCertificate_substitute_vanishingMap
    {m : ℕ} (H : Finset F) (Q : Fin m → MvPolynomial (Fin m) F) :
    zeroGridSubstitute (zeroGridVanishingCertificate Q)
        (zeroGridVanishingMap H) =
      ∑ i, zeroGridVanishingCoordinate H i * Q i := by
  unfold zeroGridSubstitute zeroGridVanishingCertificate
  simp only [map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [MvPolynomial.eval₂Hom_rename]
  simp [Fin.addCases, Function.comp_def, zeroGridVanishingMap, mul_comm]

theorem zeroGridVanishingCertificate_originSubstitute
    {m : ℕ} (Q : Fin m → MvPolynomial (Fin m) F) :
    zeroGridOriginSubstitute (zeroGridVanishingCertificate Q) = 0 := by
  unfold zeroGridOriginSubstitute zeroGridVanishingCertificate
  simp only [map_sum, map_mul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [MvPolynomial.eval₂Hom_rename]
  simp [Fin.addCases, Function.comp_def]

theorem appendixEAlgorithm10OperationalCertificate_originSubstitute
    {n : ℕ} (H : Finset F) (P : MvPolynomial (Fin (n + 1)) F) :
    zeroGridOriginSubstitute
        (appendixEAlgorithm10OperationalCertificate H P) = 0 := by
  unfold appendixEAlgorithm10OperationalCertificate
  exact zeroGridVanishingCertificate_originSubstitute _

/-- If `P` vanishes on the grid `H^(n+1)` and `H` is nonempty, substituting `Y = Z_H(X)` into
the certificate polynomial of `P` recovers `P`. -/
theorem appendixEAlgorithm10OperationalCertificate_graphSubstitute
    {n : ℕ} (H : Finset F) (hH : H.Nonempty)
    (P : MvPolynomial (Fin (n + 1)) F)
    (hP : ∀ a : Fin (n + 1) → F,
      (∀ i, a i ∈ H) → MvPolynomial.eval a P = 0) :
    zeroGridSubstitute
        (appendixEAlgorithm10OperationalCertificate H P)
        (zeroGridVanishingMap H) = P := by
  unfold appendixEAlgorithm10OperationalCertificate
  rw [zeroGridVanishingCertificate_substitute_vanishingMap]
  symm
  exact appendixEAlgorithm10CanonicalMultiDivide_certificate_identity H hH P hP

theorem zeroGridVanishingCoordinate_rename_equiv
    {m k : ℕ} (H : Finset F) (e : Fin m ≃ Fin k) (i : Fin m) :
    MvPolynomial.rename e (zeroGridVanishingCoordinate H i) =
      zeroGridVanishingCoordinate H (e i) := by
  unfold zeroGridVanishingCoordinate
  simp only [map_prod, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C]

/-- The quotients of `MultiDivide` for a polynomial in `m > 0` variables, obtained by renaming
`Fin m` to `Fin (m - 1 + 1)` and back. -/
noncomputable def appendixEAlgorithm10OperationalQuotientsOfPositiveDimension
    {m : ℕ} (hm : 0 < m) (H : Finset F)
    (P : MvPolynomial (Fin m) F) :
    Fin m → MvPolynomial (Fin m) F :=
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm)
  fun i => MvPolynomial.rename e
    (appendixEAlgorithm10OperationalQuotients H
      (MvPolynomial.rename e.symm P) (e.symm i))

/-- The certificate polynomial `Σ_i Q_i(X) · Y_i` for a polynomial in `m > 0` variables, built
from `appendixEAlgorithm10OperationalQuotientsOfPositiveDimension`. -/
noncomputable def appendixEAlgorithm10OperationalCertificateOfPositiveDimension
    {m : ℕ} (hm : 0 < m) (H : Finset F)
    (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin (m + m)) F :=
  zeroGridVanishingCertificate
    (appendixEAlgorithm10OperationalQuotientsOfPositiveDimension hm H P)

theorem appendixEAlgorithm10OperationalQuotientsOfPositiveDimension_term_totalDegree_le
    {m : ℕ} (hm : 0 < m) (H : Finset F)
    (P : MvPolynomial (Fin m) F) (d : ℕ)
    (hP : P.totalDegree ≤ d) :
    ∀ i : Fin m,
      (zeroGridVanishingCoordinate H i *
        appendixEAlgorithm10OperationalQuotientsOfPositiveDimension hm H P i).totalDegree ≤ d := by
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm)
  let P' := MvPolynomial.rename e.symm P
  have hP' : P'.totalDegree ≤ d := by
    have heq : P'.totalDegree = P.totalDegree := by
      simpa only [P', MvPolynomial.renameEquiv_apply] using
        (MvPolynomial.totalDegree_renameEquiv e.symm P)
    rw [heq]
    exact hP
  have hcanonical := appendixEAlgorithm10CanonicalMultiDivide_term_totalDegree_le
    H P' d hP'
  intro i
  let j := e.symm i
  have hj := hcanonical j
  have hrename :
      zeroGridVanishingCoordinate H i *
          MvPolynomial.rename e
            ((appendixEAlgorithm10OperationalQuotients H P' j)) =
        MvPolynomial.rename e
          (zeroGridVanishingCoordinate H j *
            appendixEAlgorithm10OperationalQuotients H P' j) := by
    rw [map_mul, zeroGridVanishingCoordinate_rename_equiv]
    simp [j]
  change (zeroGridVanishingCoordinate H i *
      MvPolynomial.rename e
        (appendixEAlgorithm10OperationalQuotients H P' (e.symm i))).totalDegree ≤ d
  dsimp [j] at hrename ⊢
  rw [hrename]
  calc
    (MvPolynomial.rename e
        (zeroGridVanishingCoordinate H (e.symm i) *
          appendixEAlgorithm10OperationalQuotients H P' (e.symm i))).totalDegree ≤
        (zeroGridVanishingCoordinate H (e.symm i) *
          appendixEAlgorithm10OperationalQuotients H P' (e.symm i)).totalDegree := by
      simpa only [MvPolynomial.renameEquiv_apply] using
        (MvPolynomial.totalDegree_renameEquiv e
          (zeroGridVanishingCoordinate H (e.symm i) *
            appendixEAlgorithm10OperationalQuotients H P' (e.symm i))).le
    _ ≤ d := hj

/-- The certificate polynomial has total degree at most `d` whenever `P` does (for nonempty
`H`). -/
theorem appendixEAlgorithm10OperationalCertificateOfPositiveDimension_totalDegree_le
    {m : ℕ} (hm : 0 < m) (H : Finset F) (hH : H.Nonempty)
    (P : MvPolynomial (Fin m) F) (d : ℕ)
    (hP : P.totalDegree ≤ d) :
    (appendixEAlgorithm10OperationalCertificateOfPositiveDimension hm H P).totalDegree ≤ d := by
  unfold appendixEAlgorithm10OperationalCertificateOfPositiveDimension
  exact zeroGridVanishingCertificate_totalDegree_le H hH
    (appendixEAlgorithm10OperationalQuotientsOfPositiveDimension hm H P)
    (appendixEAlgorithm10OperationalQuotientsOfPositiveDimension_term_totalDegree_le
      hm H P d hP)

/-- The division identity `P = Σ_i Z_H(X_i) Q_i` for a polynomial in `m > 0` variables that
vanishes on the grid `H^m`, with `H` nonempty. -/
theorem appendixEAlgorithm10OperationalCertificateOfPositiveDimension_identity
    {m : ℕ} (hm : 0 < m) (H : Finset F) (hH : H.Nonempty)
    (P : MvPolynomial (Fin m) F)
    (hP : ∀ a : Fin m → F, (∀ i, a i ∈ H) → MvPolynomial.eval a P = 0) :
    P = ∑ i, zeroGridVanishingCoordinate H i *
      appendixEAlgorithm10OperationalQuotientsOfPositiveDimension hm H P i := by
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm)
  let P' := MvPolynomial.rename e.symm P
  have hP' : ∀ a : Fin (m - 1 + 1) → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a P' = 0 := by
    intro a ha
    rw [show P' = MvPolynomial.rename e.symm P by rfl, MvPolynomial.eval_rename]
    apply hP
    intro i
    exact ha (e.symm i)
  have hid := appendixEAlgorithm10CanonicalMultiDivide_certificate_identity H hH P' hP'
  have hidenamed : P' = ∑ i : Fin (m - 1 + 1), zeroGridVanishingCoordinate H i *
      appendixEAlgorithm10OperationalQuotients H P' i := by
    simpa only [appendixEAlgorithm10OperationalQuotients] using hid
  let g : Fin m → MvPolynomial (Fin m) F := fun i =>
    zeroGridVanishingCoordinate H i *
      MvPolynomial.rename e
        (appendixEAlgorithm10OperationalQuotients H P' (e.symm i))
  have hsum :
      MvPolynomial.rename e
        (∑ i : Fin (m - 1 + 1), zeroGridVanishingCoordinate H i *
          appendixEAlgorithm10OperationalQuotients H P' i) =
        ∑ i : Fin m, zeroGridVanishingCoordinate H i *
          appendixEAlgorithm10OperationalQuotientsOfPositiveDimension hm H P i := by
    calc
      MvPolynomial.rename e
          (∑ i : Fin (m - 1 + 1), zeroGridVanishingCoordinate H i *
            appendixEAlgorithm10OperationalQuotients H P' i) =
          ∑ i : Fin (m - 1 + 1), g (e i) := by
            simp only [map_sum, map_mul]
            apply Finset.sum_congr rfl
            intro i hi
            change MvPolynomial.rename e (zeroGridVanishingCoordinate H i) *
                MvPolynomial.rename e
                  (appendixEAlgorithm10OperationalQuotients H P' i) =
              zeroGridVanishingCoordinate H (e i) *
                MvPolynomial.rename e
                  (appendixEAlgorithm10OperationalQuotients H P' (e.symm (e i)))
            rw [zeroGridVanishingCoordinate_rename_equiv]
            rw [Equiv.symm_apply_apply]
      _ = ∑ i : Fin m, g i := e.sum_comp g
      _ = ∑ i : Fin m, zeroGridVanishingCoordinate H i *
          appendixEAlgorithm10OperationalQuotientsOfPositiveDimension hm H P i := by
            apply Finset.sum_congr rfl
            intro i hi
            change zeroGridVanishingCoordinate H i *
                MvPolynomial.rename e
                  (appendixEAlgorithm10OperationalQuotients H P' (e.symm i)) =
              zeroGridVanishingCoordinate H i *
                MvPolynomial.rename e
                  (appendixEAlgorithm10OperationalQuotients H
                    (MvPolynomial.rename e.symm P) (e.symm i))
            rfl
  calc
    P = MvPolynomial.rename e (MvPolynomial.rename e.symm P) := by
      rw [MvPolynomial.rename_rename]
      have he : (e : Fin (m - 1 + 1) → Fin m) ∘ e.symm = id := by
        funext x
        exact e.apply_symm_apply x
      rw [he, MvPolynomial.rename_id_apply]
    _ = MvPolynomial.rename e P' := by rfl
    _ = MvPolynomial.rename e
        (∑ i : Fin (m - 1 + 1), zeroGridVanishingCoordinate H i *
          appendixEAlgorithm10OperationalQuotients H P' i) := by
      exact congrArg (MvPolynomial.rename e) hidenamed
    _ = _ := hsum

end

end
end PCP.ABSSW
