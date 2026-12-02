import PCP.DFKRS.Linearization.CurveVerifier

/-!
# DFKRS Claim 5.28: active-part replacement

In the linearization step of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), the encoding identity
is stated on all `S.card` coordinates, while an original condensed equation uses only its first
`D` active coordinates.  This file proves Claim 5.28: evaluating the linear encoding at the
point whose first `D` coordinates are `α` and whose other coordinates are zero gives the old
active part.  The proof splits the finite sum into the first `D` terms and the zero tail.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The point used for the active part: the first `D` coordinates are `alpha`
and all remaining coordinates are zero. -/
def linearizationActivePoint {D : ℕ} (S : Finset F) (_hD : D ≤ S.card)
    (alpha : Fin D → F) : Fin S.card → F :=
  fun j => if h : j.val < D then alpha ⟨j.val, h⟩ else 0

omit [Fintype F] [DecidableEq F] in
theorem linearizationActivePoint_castLE {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : Fin D → F) (i : Fin D) :
    linearizationActivePoint S hD alpha (Fin.castLE hD i) = alpha i := by
  simp [linearizationActivePoint, i.isLt]

omit [Fintype F] [DecidableEq F] in
theorem linearizationActivePoint_tail {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : Fin D → F) (i : Fin (S.card - D)) :
    linearizationActivePoint S hD alpha
        (Fin.cast (Nat.add_sub_of_le hD) (Fin.natAdd D i)) = 0 := by
  simp [linearizationActivePoint]

/-! ### The finite active-prefix sum -/

omit [Fintype F] [DecidableEq F] in
theorem linearizationActivePoint_sum {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : Fin D → F) (c : Fin S.card → F) :
    (∑ j : Fin S.card,
      linearizationActivePoint S hD alpha j * c j) =
      ∑ i : Fin D, alpha i * c (Fin.castLE hD i) := by
  let h := Nat.add_sub_of_le hD
  let e : Fin (D + (S.card - D)) ≃ Fin S.card := finCongr h
  have hhead : ∀ i : Fin D,
      e (Fin.castAdd (S.card - D) i) = Fin.castLE hD i := by
    intro i
    apply Fin.ext
    rfl
  have htail : ∀ i : Fin (S.card - D),
      e (Fin.natAdd D i) =
        Fin.cast h (Fin.natAdd D i) := by
    intro i
    rfl
  have hhead_sum :
      (∑ i : Fin D,
          linearizationActivePoint S hD alpha
              (e (Fin.castAdd (S.card - D) i)) *
            c (e (Fin.castAdd (S.card - D) i))) =
        ∑ i : Fin D, alpha i * c (Fin.castLE hD i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hhead i, linearizationActivePoint_castLE]
  have htail_sum :
      (∑ i : Fin (S.card - D),
          linearizationActivePoint S hD alpha
              (e (Fin.natAdd D i)) *
            c (e (Fin.natAdd D i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [htail i, linearizationActivePoint_tail]
    simp
  calc
    (∑ j : Fin S.card,
        linearizationActivePoint S hD alpha j * c j) =
        ∑ k : Fin (D + (S.card - D)),
          linearizationActivePoint S hD alpha (e k) * c (e k) := by
      symm
      apply Fintype.sum_equiv e
      intro k
      rfl
    _ = (∑ i : Fin D,
          linearizationActivePoint S hD alpha
              (e (Fin.castAdd (S.card - D) i)) *
            c (e (Fin.castAdd (S.card - D) i))) +
        ∑ i : Fin (S.card - D),
          linearizationActivePoint S hD alpha (e (Fin.natAdd D i)) *
            c (e (Fin.natAdd D i)) := by
      rw [Fin.sum_univ_add]
    _ = ∑ i : Fin D, alpha i * c (Fin.castLE hD i) := by
      rw [hhead_sum, htail_sum, add_zero]

/-! ### Claim 5.28 -/

omit [Fintype F] [DecidableEq F] in
/-- **Claim 5.28.**  If the linear LDF `f` satisfies the encoding identity
`f(y) = ∑ᵢ yᵢ cᵢ` with the coefficients `cᵢ = linearizationEncodingCoefficients S g Γ i`, then
at the active point `(α, 0, …, 0)` it equals the old active part
`∑_{i < D} αᵢ · g(Γ(sᵢ))`, where `sᵢ` is the `i`-th element of `S`. -/
theorem linearizationActivePart_eval {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) {d r : ℕ} (f : LDF F S.card 1)
    (g : LDF F d r) (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hEq27 : ∀ y : Fin S.card → F,
      f.eval y = ∑ i : Fin S.card,
        y i * linearizationEncodingCoefficients S g Γ i)
    (alpha : Fin D → F) :
    f.eval (linearizationActivePoint S hD alpha) =
      ∑ i : Fin D, alpha i *
        g.eval (fun j =>
          MvPolynomial.eval
            (fun _ : Fin 1 =>
              ((Finset.equivFin S).symm (Fin.castLE hD i) : F)) (Γ j)) := by
  rw [hEq27, linearizationActivePoint_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

end
end
end PCP.DFKRS
