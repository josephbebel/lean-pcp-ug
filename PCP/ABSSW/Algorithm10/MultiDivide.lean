import PCP.ABSSW.Algorithm10.Division

/-!
# Appendix E, Algorithm 10: the `MultiDivide` loop

Algorithm 10 of TR26-134 (Amireddy–Behera–Srinivasan–Sudan–Willumsgaard) is the honest prover.
Its subroutine `MultiDivide(P, Z_1, …, Z_k)` divides `P` successively by the polynomials
`Z_H(X_i) = ∏_{γ ∈ H} (X_i - γ)`, each remainder becoming the input of the next division. This
file defines that loop. One division step is `PolyDivide`: the quotient and remainder are chosen
from `exists_appendixEAlgorithm10_coordinatePolyDivide`, so they are noncomputable, and their
defining equations are stated as theorems. The main result is
`appendixEAlgorithm10MultiDivide_identity`, the division identity
`P = Σ_i Z_H(X_i) Q_i + R`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The specification of one `PolyDivide` step by `Z_H(X_i)`: `P = Z_H(X_i) · Q + R`, and the
degree of `R` in `X_i` is less than that of `Z_H(X_i)`. -/
def appendixEAlgorithm10PolyDivideWitnessSpec
    {n : ℕ} (H : Finset F) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) F)
    (qr : MvPolynomial (Fin (n + 1)) F × MvPolynomial (Fin (n + 1)) F) : Prop :=
  P = zeroGridVanishingCoordinate H i * qr.1 + qr.2 ∧
    let e := Equiv.swap i 0
    (MvPolynomial.finSuccEquiv F n (MvPolynomial.rename e qr.2)).degree <
      (MvPolynomial.finSuccEquiv F n
        (MvPolynomial.rename e (zeroGridVanishingCoordinate H i))).degree

/-- A pair `(Q, R)` satisfying `appendixEAlgorithm10PolyDivideWitnessSpec`, chosen by
`Classical.choose`. -/
noncomputable def appendixEAlgorithm10PolyDivideWitness
    {n : ℕ} (H : Finset F) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin (n + 1)) F × MvPolynomial (Fin (n + 1)) F :=
  Classical.choose (show ∃ qr : MvPolynomial (Fin (n + 1)) F ×
      MvPolynomial (Fin (n + 1)) F,
      appendixEAlgorithm10PolyDivideWitnessSpec H i P qr by
    obtain ⟨Q, R, hQ, hR⟩ :=
      exists_appendixEAlgorithm10_coordinatePolyDivide H i P
    exact ⟨(Q, R), hQ, hR⟩)

theorem appendixEAlgorithm10PolyDivideWitness_spec
    {n : ℕ} (H : Finset F) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) F) :
    appendixEAlgorithm10PolyDivideWitnessSpec H i P
      (appendixEAlgorithm10PolyDivideWitness H i P) := by
  exact Classical.choose_spec (show ∃ qr : MvPolynomial (Fin (n + 1)) F ×
      MvPolynomial (Fin (n + 1)) F,
      appendixEAlgorithm10PolyDivideWitnessSpec H i P qr by
    obtain ⟨Q, R, hQ, hR⟩ :=
      exists_appendixEAlgorithm10_coordinatePolyDivide H i P
    exact ⟨(Q, R), hQ, hR⟩)

/-- The quotient `Q` of the `PolyDivide` step dividing `P` by `Z_H(X_i)`. -/
def appendixEAlgorithm10PolyDivideQuotient
    {n : ℕ} (H : Finset F) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) F) :
  MvPolynomial (Fin (n + 1)) F :=
  (appendixEAlgorithm10PolyDivideWitness H i P).1

/-- The remainder `R` of the `PolyDivide` step dividing `P` by `Z_H(X_i)`. -/
def appendixEAlgorithm10PolyDivideRemainder
    {n : ℕ} (H : Finset F) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin (n + 1)) F :=
  (appendixEAlgorithm10PolyDivideWitness H i P).2

/-- The division equation `P = Z_H(X_i) · Q + R` of one `PolyDivide` step. -/
theorem appendixEAlgorithm10PolyDivideQuotient_add_remainder
    {n : ℕ} (H : Finset F) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) F) :
    P = zeroGridVanishingCoordinate H i *
        appendixEAlgorithm10PolyDivideQuotient H i P +
      appendixEAlgorithm10PolyDivideRemainder H i P := by
  exact (appendixEAlgorithm10PolyDivideWitness_spec H i P).1

/-- The remainder of a `PolyDivide` step by `Z_H(X_i)` has smaller degree in `X_i` than
`Z_H(X_i)`. -/
theorem appendixEAlgorithm10PolyDivideRemainder_degree_lt
    {n : ℕ} (H : Finset F) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) F) :
    let e := Equiv.swap i 0
    (MvPolynomial.finSuccEquiv F n
      (MvPolynomial.rename e (appendixEAlgorithm10PolyDivideRemainder H i P))).degree <
      (MvPolynomial.finSuccEquiv F n
        (MvPolynomial.rename e (zeroGridVanishingCoordinate H i))).degree := by
  exact (appendixEAlgorithm10PolyDivideWitness_spec H i P).2

/-- The `MultiDivide` loop over a list of coordinates: it returns the quotient attached to each
coordinate (zero for coordinates not in the list) and the final remainder. The remainder of one
division is the input to the next. -/
def appendixEAlgorithm10MultiDivide
    {n : ℕ} (H : Finset F) :
    List (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) F →
      (Fin (n + 1) → MvPolynomial (Fin (n + 1)) F) ×
        MvPolynomial (Fin (n + 1)) F
  | [], P => (fun _ => 0, P)
  | i :: is, P =>
      let qr := appendixEAlgorithm10PolyDivideWitness H i P
      let tail := appendixEAlgorithm10MultiDivide H is qr.2
      (fun j => if j = i then qr.1 else tail.1 j, tail.2)

/-- The division identity of `MultiDivide`: for a duplicate-free list of coordinates, the input
is the sum of `Z_H(X_i)` times the quotient of coordinate `i`, plus the final remainder. -/
theorem appendixEAlgorithm10MultiDivide_identity
    {n : ℕ} (H : Finset F) (is : List (Fin (n + 1)))
    (hnodup : is.Nodup) (P : MvPolynomial (Fin (n + 1)) F) :
    let out := appendixEAlgorithm10MultiDivide H is P
    P = (∑ i ∈ is.toFinset, zeroGridVanishingCoordinate H i * out.1 i) + out.2 := by
  induction is generalizing P with
  | nil => simp [appendixEAlgorithm10MultiDivide]
  | cons i is ih =>
      simp only [List.nodup_cons] at hnodup
      let qr := appendixEAlgorithm10PolyDivideWitness H i P
      let tail := appendixEAlgorithm10MultiDivide H is qr.2
      have hhead : P = zeroGridVanishingCoordinate H i * qr.1 + qr.2 :=
        (appendixEAlgorithm10PolyDivideWitness_spec H i P).1
      have htail : qr.2 =
          (∑ j ∈ is.toFinset,
            zeroGridVanishingCoordinate H j * tail.1 j) + tail.2 := by
        simpa [tail] using ih hnodup.2 qr.2
      change P = (∑ j ∈ (i :: is).toFinset,
        zeroGridVanishingCoordinate H j *
          (if j = i then qr.1 else tail.1 j)) + tail.2
      rw [hhead, htail]
      have hsum : (∑ j ∈ is.toFinset,
          zeroGridVanishingCoordinate H j *
            (if j = i then qr.1 else tail.1 j)) =
          ∑ j ∈ is.toFinset,
            zeroGridVanishingCoordinate H j * tail.1 j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := by
          intro hji
          exact hnodup.1 (by simpa [hji] using hj)
        simp [hji]
      have hinsert :
          (∑ x ∈ (i :: is).toFinset,
            zeroGridVanishingCoordinate H x *
              (if x = i then qr.1 else tail.1 x)) =
            zeroGridVanishingCoordinate H i * qr.1 +
              ∑ x ∈ is.toFinset,
                zeroGridVanishingCoordinate H x * tail.1 x := by
        have hnot : i ∉ is.toFinset := by simpa using hnodup.1
        rw [List.toFinset_cons, Finset.sum_insert hnot]
        simp only [ite_eq_left]
        rw [hsum]
      rw [hinsert]
      ring

/-- The coordinate order `0, 1, …, n` in which Algorithm 10 runs its division loop.
`appendixEAlgorithm10MultiDivide_identity` holds for every duplicate-free order; this list fixes
the one used in the paper. -/

def appendixEAlgorithm10CoordinateOrder (n : ℕ) : List (Fin (n + 1)) :=
  List.ofFn (fun i : Fin (n + 1) => i)

theorem appendixEAlgorithm10CoordinateOrder_nodup (n : ℕ) :
    (appendixEAlgorithm10CoordinateOrder n).Nodup := by
  exact List.nodup_ofFn_ofInjective (fun _ _ h => h)

/-- The division identity of `MultiDivide` run over all coordinates in increasing order. -/
theorem appendixEAlgorithm10CanonicalMultiDivide_identity
    {n : ℕ} (H : Finset F) (P : MvPolynomial (Fin (n + 1)) F) :
    let out := appendixEAlgorithm10MultiDivide H
      (appendixEAlgorithm10CoordinateOrder n) P
    P =
      (∑ i ∈ (appendixEAlgorithm10CoordinateOrder n).toFinset,
        zeroGridVanishingCoordinate H i * out.1 i) + out.2 := by
  exact appendixEAlgorithm10MultiDivide_identity H
    (appendixEAlgorithm10CoordinateOrder n)
    (appendixEAlgorithm10CoordinateOrder_nodup n) P

end

end
end PCP.ABSSW
