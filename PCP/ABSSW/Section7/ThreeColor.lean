import PCP.ABSSW.ZeroGridSoundness
import PCP.ABSSW.VanishingCertificate

/-!
# Three-colouring polynomials of Section 7

The polynomials Algorithm 8 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (A simple algebraic
proof of the PCP theorem, ECCC TR26-134) builds from a colour polynomial `chi`: the validity
polynomial `Val = chi³ - 1`, the colour difference `chi'(X, Y) = chi(X) - chi(Y)` and the
properness polynomial `Prop = Ê · (chi'³ - 1)`, where `Ê` is the edge polynomial. The file
proves Observations 7.1 and 7.2 (on the grid, `Val` vanishes exactly when `chi` takes values in
`{1, ω, ω²}`, and `Prop` vanishes when in addition `chi` differs at the endpoints of each edge),
their degree bounds, the Hadamard-query identities of Claim 3.7 for these polynomials, and the
zero-grid certificates of Corollary 2.10 for `Val` and `Prop`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The scalar validity expression `x³ - 1`, which vanishes exactly at the cube roots of
unity. -/
def threeColorValidity (x : F) : F := x ^ 3 - 1

/-- The valid-coloring polynomial `Val = chi^3 - 1` of Algorithm 8. -/
def threeColorValidityPolynomial {m : ℕ} (chi : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin m) F := chi ^ 3 - 1

/-- Evaluating `Val = chi³ - 1` at `a` gives `threeColorValidity (chi(a))`. -/
theorem threeColorValidityPolynomial_eval {m : ℕ}
    (chi : MvPolynomial (Fin m) F) (a : Fin m → F) :
    MvPolynomial.eval a (threeColorValidityPolynomial chi) =
      threeColorValidity (MvPolynomial.eval a chi) := by
  simp [threeColorValidityPolynomial, threeColorValidity]

/-- Claim 3.7 for `Val`: lifting a homogeneous degree-one Hadamard query through the
polynomial `X³ - 1` and answering it from the degree-three Hadamard encoding of `chi(a)` gives
the degree-one Hadamard encoding of `Val(a)`. -/
theorem threeColorValidity_hadamard_query_lift
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (chi : MvPolynomial (Fin m) F) (a : Fin m → F)
    (L : HomogeneousHadamardQuery t) :
    degreeHadamardEncode (basis.repr (MvPolynomial.eval a chi))
        (affineQueryLiftQuery (r := 3) basis (homogeneousHadamardFieldLinear basis L)
          (Polynomial.X ^ 3 - 1) 0 (by
            exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval a
        (threeColorValidityPolynomial chi)))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) L) := by
  rw [degreeHadamardEncode_affineQueryLift]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, add_zero]
  rw [homogeneousHadamardFieldLinear_apply]
  rw [degreeHadamardEncode_homogeneousHadamardDegreeQuery]
  change homogeneousHadamardFieldAddHom basis L
      (threeColorValidity (MvPolynomial.eval a chi)) = _
  rw [← threeColorValidityPolynomial_eval]
  rfl

/-- Observation 7.1 at one point: `x³ - 1 = 0` for `x ∈ {1, omega, omega²}` when
`omega³ = 1`. -/
theorem threeColorValidity_eq_zero_of_value
    (omega x : F) (homega : omega ^ 3 = 1)
    (hx : x = 1 ∨ x = omega ∨ x = omega ^ 2) :
    threeColorValidity x = 0 := by
  rcases hx with hx | hx | hx
  · simp [threeColorValidity, hx]
  · simp [threeColorValidity, hx, homega]
  · rw [hx, threeColorValidity,
      show (omega ^ 2) ^ 3 = (omega ^ 3) ^ 2 by ring, homega]
    norm_num

/-- The converse used in the soundness direction of Observation 7.1: if `omega` is a
nontrivial cube root of unity and `x³ = 1`, then `x ∈ {1, omega, omega²}`. -/
theorem threeColor_eq_root_of_cube_eq_one
    (omega x : F) (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hx : x ^ 3 - 1 = 0) :
    x = 1 ∨ x = omega ∨ x = omega ^ 2 := by
  have hsum : omega ^ 2 + omega + 1 = 0 := by
    have hfactor : (omega - 1) * (omega ^ 2 + omega + 1) = 0 := by
      calc
        (omega - 1) * (omega ^ 2 + omega + 1) = omega ^ 3 - 1 := by ring
        _ = 0 := by rw [homega]; ring
    rcases mul_eq_zero.mp hfactor with h | h
    · exact False.elim (hone (sub_eq_zero.mp h))
    · exact h
  have hfactor : (x - 1) * (x - omega) * (x - omega ^ 2) = 0 := by
    calc
      (x - 1) * (x - omega) * (x - omega ^ 2) =
          x ^ 3 - (omega ^ 2 + omega + 1) * x ^ 2 +
            (omega ^ 2 + omega + omega ^ 3) * x - omega ^ 3 := by ring
      _ = x ^ 3 - 1 := by rw [homega, hsum]; ring
      _ = 0 := hx
  rcases mul_eq_zero.mp hfactor with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

/-- Observation 7.1 at one point for a polynomial: if `chi(a) ∈ {1, omega, omega²}`, then
`Val(a) = 0`. -/
theorem threeColorValidityPolynomial_eval_eq_zero_of_value {m : ℕ}
    (chi : MvPolynomial (Fin m) F) (a : Fin m → F) (omega : F)
    (homega : omega ^ 3 = 1)
    (hcolor : MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
      MvPolynomial.eval a chi = omega ^ 2) :
    MvPolynomial.eval a (threeColorValidityPolynomial chi) = 0 := by
  rw [threeColorValidityPolynomial_eval]
  exact threeColorValidity_eq_zero_of_value omega _ homega hcolor

/-- Observation 7.1 on the grid: if `chi` takes values in `{1, omega, omega²}` on `H^m`, then
`Val` vanishes on `H^m`. -/
theorem threeColorValidityPolynomial_eval_eq_zero_on_grid {m : ℕ}
    (H : Finset F) (chi : MvPolynomial (Fin m) F) (omega : F)
    (homega : omega ^ 3 = 1)
    (hcolor : ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2)
    (a : Fin m → F) (ha : ∀ i, a i ∈ H) :
    MvPolynomial.eval a (threeColorValidityPolynomial chi) = 0 := by
  exact threeColorValidityPolynomial_eval_eq_zero_of_value chi a omega homega
    (hcolor a ha)

/-- The converse of Observation 7.1 at one point: if `Val(a) = 0` and `omega` is a nontrivial
cube root of unity, then `chi(a) ∈ {1, omega, omega²}`. -/
theorem threeColorValidityPolynomial_eval_eq_zero_implies_color {m : ℕ}
    (chi : MvPolynomial (Fin m) F) (a : Fin m → F) (omega : F)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hzero : MvPolynomial.eval a (threeColorValidityPolynomial chi) = 0) :
    MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
      MvPolynomial.eval a chi = omega ^ 2 := by
  rw [threeColorValidityPolynomial_eval, threeColorValidity] at hzero
  exact threeColor_eq_root_of_cube_eq_one omega _ homega hone hzero

/-- Corollary 2.10 for `Val`: if `chi` takes values in `{1, omega, omega²}` on `H^m`, there is a
zero-grid certificate `M` for `Val` of degree at most `deg Val`, as produced by
`exists_zeroGridVanishingCertificate`. -/
theorem exists_threeColorValidityCertificate {m : ℕ}
    (H : Finset F) (hH : H.Nonempty) (chi : MvPolynomial (Fin m) F) (omega : F)
    (homega : omega ^ 3 = 1)
    (hcolor : ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2) :
    ∃ M : MvPolynomial (Fin (m + m)) F,
      M.totalDegree ≤ (threeColorValidityPolynomial chi).totalDegree ∧
      (∀ a : Fin m → F, MvPolynomial.eval (zeroGridOrigin a) M = 0) ∧
      (∀ a : Fin m → F,
        MvPolynomial.eval
            (zeroGridGraphPoint
              (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a) M =
          MvPolynomial.eval a (threeColorValidityPolynomial chi)) := by
  apply exists_zeroGridVanishingCertificate H hH
  intro a ha
  exact threeColorValidityPolynomial_eval_eq_zero_on_grid H chi omega homega hcolor a ha

/-- `deg Val ≤ 3 deg chi`. -/
theorem threeColorValidityPolynomial_totalDegree_le {m : ℕ}
    (chi : MvPolynomial (Fin m) F) :
    (threeColorValidityPolynomial chi).totalDegree ≤ 3 * chi.totalDegree := by
  calc
    (threeColorValidityPolynomial chi).totalDegree ≤
        max (chi ^ 3).totalDegree (1 : MvPolynomial (Fin m) F).totalDegree := by
      exact MvPolynomial.totalDegree_sub _ _
    _ ≤ 3 * chi.totalDegree := by
      apply max_le
      · exact MvPolynomial.totalDegree_pow chi 3
      · simp

/-- In characteristic two, `-x = x`. -/
theorem neg_eq_self_of_charTwo [CharP F 2] (x : F) : -x = x := by
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc
    -x = -x + (2 : F) * x := by rw [htwo]; ring
    _ = x := by ring

/-- In characteristic two, the difference of two distinct elements of `{1, omega, omega²}` again
lies in that set (`omega` a nontrivial cube root of unity). This is the calculation behind
Observation 7.2. -/
theorem threeColorDifference_eq_root_of_distinct [CharP F 2]
    (omega x y : F) (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hx : x = 1 ∨ x = omega ∨ x = omega ^ 2)
    (hy : y = 1 ∨ y = omega ∨ y = omega ^ 2) (hxy : x ≠ y) :
    x - y = 1 ∨ x - y = omega ∨ x - y = omega ^ 2 := by
  have hsum : omega ^ 2 + omega + 1 = 0 := by
    have hfactor : (omega - 1) * (omega ^ 2 + omega + 1) = 0 := by
      calc
        (omega - 1) * (omega ^ 2 + omega + 1) = omega ^ 3 - 1 := by ring
        _ = 0 := by rw [homega]; ring
    rcases mul_eq_zero.mp hfactor with h | h
    · exact (hone (sub_eq_zero.mp h)).elim
    · exact h
  have hsub_comm : ∀ a b : F, a - b = b - a := by
    intro a b
    simp only [sub_eq_add_neg, neg_eq_self_of_charTwo]
    ac_rfl
  have hsumsq : omega + omega ^ 2 = 1 := by
    calc
      omega + omega ^ 2 = omega ^ 2 + omega := by ac_rfl
      _ = -1 := eq_neg_of_add_eq_zero_left hsum
      _ = 1 := neg_eq_self_of_charTwo 1
  have hone_omega : 1 - omega = omega ^ 2 := by
    rw [sub_eq_iff_eq_add]
    calc
      1 = -1 := (neg_eq_self_of_charTwo 1).symm
      _ = omega ^ 2 + omega := (eq_neg_of_add_eq_zero_left hsum).symm
  have hone_omega_sq : 1 - omega ^ 2 = omega := by
    rw [sub_eq_iff_eq_add]
    exact hsumsq.symm
  rcases hx with hx | hx | hx
  · rcases hy with hy | hy | hy
    · exact (hxy (hx.trans hy.symm)).elim
    · exact Or.inr (Or.inr (by rw [hx, hy, hone_omega]))
    · exact Or.inr (Or.inl (by rw [hx, hy, hone_omega_sq]))
  · rcases hy with hy | hy | hy
    · exact Or.inr (Or.inr (by
        rw [hx, hy]
        exact hsub_comm 1 omega |>.symm.trans hone_omega))
    · exact (hxy (hx.trans hy.symm)).elim
    · exact Or.inl (by
        rw [hx, hy]
        calc
          omega - omega ^ 2 = omega + -(omega ^ 2) := by ring
          _ = omega + omega ^ 2 := by rw [neg_eq_self_of_charTwo]
          _ = 1 := hsumsq)
  · rcases hy with hy | hy | hy
    · exact Or.inr (Or.inl (by
        rw [hx, hy]
        exact hsub_comm 1 (omega ^ 2) |>.symm.trans hone_omega_sq))
    · exact Or.inl (by
        rw [hx, hy]
        calc
          omega ^ 2 - omega = omega ^ 2 + -omega := by ring
          _ = omega ^ 2 + omega := by rw [neg_eq_self_of_charTwo]
          _ = 1 := by simpa only [add_comm] using hsumsq)
    · exact (hxy (hx.trans hy.symm)).elim

/-- The scalar properness expression `e · (d³ - 1)` of Observation 7.2, for an edge value `e`
and a colour difference `d`. -/
def threeColorProperness (edge colorDifference : F) : F :=
  edge * threeColorValidity colorDifference

/-- The properness polynomial `Prop = Ê · (chi'³ - 1)` of Algorithm 8, for an edge polynomial
`Ê` and a colour-difference polynomial `chi'`. -/
def threeColorPropernessPolynomial {n : ℕ}
    (edgeIndicator colorDifference : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) F :=
  edgeIndicator * threeColorValidityPolynomial colorDifference

/-- Evaluating `Prop` at `a` gives `threeColorProperness (Ê(a)) (chi'(a))`. -/
theorem threeColorPropernessPolynomial_eval {n : ℕ}
    (edgeIndicator colorDifference : MvPolynomial (Fin n) F) (a : Fin n → F) :
    MvPolynomial.eval a (threeColorPropernessPolynomial edgeIndicator colorDifference) =
      threeColorProperness (MvPolynomial.eval a edgeIndicator)
        (MvPolynomial.eval a colorDifference) := by
  simp [threeColorPropernessPolynomial, threeColorProperness,
    threeColorValidityPolynomial_eval]

/-- Claim 3.7 for `Prop` with an arbitrary colour-difference polynomial: lifting a homogeneous
degree-one Hadamard query through `Ê(a) · (X³ - 1)` and answering it from the degree-three
Hadamard encoding of `chi'(a)` gives the degree-one Hadamard encoding of `Prop(a)`.
`threeColorProperness_hadamard_query_lift` is the case `chi' = chi(X) - chi(Y)`. -/
theorem threeColorPropernessPolynomial_hadamard_query_lift
    [Algebra (ZMod 2) F] {n t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator colorDifference : MvPolynomial (Fin n) F)
    (a : Fin n → F) (L : HomogeneousHadamardQuery t) :
    degreeHadamardEncode (basis.repr (MvPolynomial.eval a colorDifference))
        (affineQueryLiftQuery (r := 3) basis (homogeneousHadamardFieldLinear basis L)
          (Polynomial.C (MvPolynomial.eval a edgeIndicator) *
            (Polynomial.X ^ 3 - 1)) 0
          (by
            refine Polynomial.natDegree_mul_le.trans ?_
            rw [Polynomial.natDegree_C, zero_add]
            exact (Polynomial.natDegree_sub_le _ _).trans
              (max_le (by norm_num) (by simp)))) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval a
        (threeColorPropernessPolynomial edgeIndicator colorDifference)))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) L) := by
  rw [degreeHadamardEncode_affineQueryLift]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, add_zero]
  rw [homogeneousHadamardFieldLinear_apply]
  rw [degreeHadamardEncode_homogeneousHadamardDegreeQuery]
  change homogeneousHadamardFieldAddHom basis L
      (threeColorProperness (MvPolynomial.eval a edgeIndicator)
        (MvPolynomial.eval a colorDifference)) = _
  rw [← threeColorPropernessPolynomial_eval]
  rfl

/-- Observation 7.2 at one point: `e · (d³ - 1) = 0` when `e = 0` or
`d ∈ {1, omega, omega²}`. -/
theorem threeColorProperness_eq_zero_of_value
    (omega edge colorDifference : F) (homega : omega ^ 3 = 1)
    (h : edge = 0 ∨ colorDifference = 1 ∨ colorDifference = omega ∨
      colorDifference = omega ^ 2) :
    threeColorProperness edge colorDifference = 0 := by
  rcases h with hedge | hcolor
  · simp [threeColorProperness, hedge]
  · rw [threeColorProperness,
      threeColorValidity_eq_zero_of_value omega colorDifference homega hcolor]
    ring

/-- Observation 7.2 at one point for polynomials: `Prop(a) = 0` when `Ê(a) = 0` or
`chi'(a) ∈ {1, omega, omega²}`. -/
theorem threeColorPropernessPolynomial_eval_eq_zero_of_value {n : ℕ}
    (edgeIndicator colorDifference : MvPolynomial (Fin n) F) (a : Fin n → F)
    (omega : F) (homega : omega ^ 3 = 1)
    (h : MvPolynomial.eval a edgeIndicator = 0 ∨
      MvPolynomial.eval a colorDifference = 1 ∨
      MvPolynomial.eval a colorDifference = omega ∨
      MvPolynomial.eval a colorDifference = omega ^ 2) :
    MvPolynomial.eval a (threeColorPropernessPolynomial edgeIndicator colorDifference) = 0 := by
  rw [threeColorPropernessPolynomial_eval]
  exact threeColorProperness_eq_zero_of_value omega _ _ homega h

/-- `deg Prop ≤ deg Ê + 3 deg chi'`. -/
theorem threeColorPropernessPolynomial_totalDegree_le {n : ℕ}
    (edgeIndicator colorDifference : MvPolynomial (Fin n) F) :
    (threeColorPropernessPolynomial edgeIndicator colorDifference).totalDegree ≤
      edgeIndicator.totalDegree + 3 * colorDifference.totalDegree := by
  calc
    (threeColorPropernessPolynomial edgeIndicator colorDifference).totalDegree ≤
        edgeIndicator.totalDegree +
          (threeColorValidityPolynomial colorDifference).totalDegree := by
      exact MvPolynomial.totalDegree_mul _ _
    _ ≤ edgeIndicator.totalDegree + 3 * colorDifference.totalDegree := by
      exact Nat.add_le_add_left
        (threeColorValidityPolynomial_totalDegree_le colorDifference) _

/-- The colour-difference polynomial `chi'(X, Y) = chi(X) - chi(Y)` in `m + m` variables. -/
def threeColorDifferencePolynomial {m : ℕ} (chi : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin (m + m)) F :=
  MvPolynomial.rename (Fin.castAdd m) chi - MvPolynomial.rename (Fin.natAdd m) chi

/-- `chi'(a, b) = chi(a) - chi(b)`. -/
theorem threeColorDifferencePolynomial_eval {m : ℕ}
    (chi : MvPolynomial (Fin m) F) (a b : Fin m → F) :
    MvPolynomial.eval (Fin.addCases a b) (threeColorDifferencePolynomial chi) =
      MvPolynomial.eval a chi - MvPolynomial.eval b chi := by
  have hleft : (Fin.addCases a b) ∘ Fin.castAdd m = a := by
    funext i
    simp only [Function.comp_apply, Fin.addCases_left]
  have hright : (Fin.addCases a b) ∘ Fin.natAdd m = b := by
    funext i
    simp only [Function.comp_apply, Fin.addCases_right]
  simp only [threeColorDifferencePolynomial, MvPolynomial.eval_sub,
    MvPolynomial.eval_rename, hleft, hright]

/-- Honest encodings pass Algorithm 8's consistency check between `chi'` and `chi`: at every
homogeneous degree-one query, the degree-Hadamard encoding of `chi'(a, b)` is the encoding of
`chi(a)` minus that of `chi(b)`. -/
theorem threeColorDifference_hadamard_consistency
    [Algebra (ZMod 2) F] {m t r : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (hr : 1 ≤ r) (chi : MvPolynomial (Fin m) F)
    (a b : Fin m → F) (L : HomogeneousHadamardQuery t) :
    degreeHadamardEncode
        (basis.repr (MvPolynomial.eval (Fin.addCases a b)
          (threeColorDifferencePolynomial chi)))
        (homogeneousHadamardDegreeQuery hr L) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval a chi))
        (homogeneousHadamardDegreeQuery hr L) -
      degreeHadamardEncode (basis.repr (MvPolynomial.eval b chi))
        (homogeneousHadamardDegreeQuery hr L) := by
  rw [degreeHadamardEncode_homogeneousHadamardDegreeQuery,
    degreeHadamardEncode_homogeneousHadamardDegreeQuery,
    degreeHadamardEncode_homogeneousHadamardDegreeQuery,
    threeColorDifferencePolynomial_eval]
  simpa only [homogeneousHadamardFieldAddHom_apply] using
    (homogeneousHadamardFieldAddHom basis L).map_sub
      (MvPolynomial.eval a chi) (MvPolynomial.eval b chi)

/-- `deg chi' ≤ deg chi`. -/
theorem threeColorDifferencePolynomial_totalDegree_le {m : ℕ}
    (chi : MvPolynomial (Fin m) F) :
    (threeColorDifferencePolynomial chi).totalDegree ≤ chi.totalDegree := by
  calc
    (threeColorDifferencePolynomial chi).totalDegree ≤
        max (MvPolynomial.rename (Fin.castAdd m) chi).totalDegree
          (MvPolynomial.rename (Fin.natAdd m) chi).totalDegree := by
      exact MvPolynomial.totalDegree_sub _ _
    _ ≤ chi.totalDegree := by
      exact max_le (MvPolynomial.totalDegree_rename_le _ _)
        (MvPolynomial.totalDegree_rename_le _ _)

/-- The properness polynomial `Ê · ((chi(X) - chi(Y))³ - 1)` of Section 7. -/
def threeColorPropernessFromColorPolynomial {m : ℕ}
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) : MvPolynomial (Fin (m + m)) F :=
  threeColorPropernessPolynomial edgeIndicator (threeColorDifferencePolynomial chi)

/-- The value of `threeColorPropernessFromColorPolynomial` at `(a, b)` is
`Ê(a, b) · ((chi(a) - chi(b))³ - 1)`. -/
theorem threeColorPropernessFromColorPolynomial_eval {m : ℕ}
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (a b : Fin m → F) :
    MvPolynomial.eval (Fin.addCases a b)
        (threeColorPropernessFromColorPolynomial edgeIndicator chi) =
      MvPolynomial.eval (Fin.addCases a b) edgeIndicator *
        ((MvPolynomial.eval a chi - MvPolynomial.eval b chi) ^ 3 - 1) := by
  rw [show threeColorPropernessFromColorPolynomial edgeIndicator chi =
    threeColorPropernessPolynomial edgeIndicator (threeColorDifferencePolynomial chi) by rfl,
    threeColorPropernessPolynomial_eval, threeColorProperness,
    threeColorValidity, threeColorDifferencePolynomial_eval]

/-- Claim 3.7 for `Prop` with `chi' = chi(X) - chi(Y)`: the case of
`threeColorPropernessPolynomial_hadamard_query_lift` used by Algorithm 8. -/
theorem threeColorProperness_hadamard_query_lift
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (a b : Fin m → F)
    (L : HomogeneousHadamardQuery t) :
    degreeHadamardEncode (basis.repr (MvPolynomial.eval (Fin.addCases a b)
      (threeColorDifferencePolynomial chi)))
        (affineQueryLiftQuery (r := 3) basis (homogeneousHadamardFieldLinear basis L)
          (Polynomial.C (MvPolynomial.eval (Fin.addCases a b) edgeIndicator) *
            (Polynomial.X ^ 3 - 1)) 0
          (by
            refine Polynomial.natDegree_mul_le.trans ?_
            rw [Polynomial.natDegree_C, zero_add]
            exact (Polynomial.natDegree_sub_le _ _).trans
              (max_le (by norm_num) (by simp)))) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval (Fin.addCases a b)
        (threeColorPropernessFromColorPolynomial edgeIndicator chi)))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) L) := by
  simpa only [threeColorPropernessFromColorPolynomial] using
    (threeColorPropernessPolynomial_hadamard_query_lift basis edgeIndicator
      (threeColorDifferencePolynomial chi) (Fin.addCases a b) L)

/-- `deg (Ê · ((chi(X) - chi(Y))³ - 1)) ≤ deg Ê + 3 deg chi`. -/
theorem threeColorPropernessFromColorPolynomial_totalDegree_le {m : ℕ}
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) :
    (threeColorPropernessFromColorPolynomial edgeIndicator chi).totalDegree ≤
      edgeIndicator.totalDegree + 3 * chi.totalDegree := by
  calc
    (threeColorPropernessFromColorPolynomial edgeIndicator chi).totalDegree ≤
        edgeIndicator.totalDegree +
          3 * (threeColorDifferencePolynomial chi).totalDegree := by
      exact threeColorPropernessPolynomial_totalDegree_le edgeIndicator
        (threeColorDifferencePolynomial chi)
    _ ≤ edgeIndicator.totalDegree + 3 * chi.totalDegree := by
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_left 3 (threeColorDifferencePolynomial_totalDegree_le chi)) _

/-- If `deg chi ≤ h m`, then `deg Val ≤ 5 h m`, the common degree bound of Section 7. -/
theorem threeColorValidityPolynomial_totalDegree_le_five_mul {m h : ℕ}
    (chi : MvPolynomial (Fin m) F) (hchi : chi.totalDegree ≤ h * m) :
    (threeColorValidityPolynomial chi).totalDegree ≤ 5 * h * m := by
  calc
    (threeColorValidityPolynomial chi).totalDegree ≤ 3 * chi.totalDegree :=
      threeColorValidityPolynomial_totalDegree_le chi
    _ ≤ 3 * (h * m) := Nat.mul_le_mul_left 3 hchi
    _ ≤ 5 * (h * m) := Nat.mul_le_mul_right (h * m) (by omega)
    _ = 5 * h * m := by ring

/-- If `deg chi ≤ h m` and `deg Ê ≤ 2 h m`, then the properness polynomial has degree at most
`5 h m`, the common degree bound of Section 7. -/
theorem threeColorPropernessFromColorPolynomial_totalDegree_le_five_mul
    {m h : ℕ} (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F)
    (hedge : edgeIndicator.totalDegree ≤ 2 * h * m)
    (hchi : chi.totalDegree ≤ h * m) :
    (threeColorPropernessFromColorPolynomial edgeIndicator chi).totalDegree ≤
      5 * h * m := by
  calc
    (threeColorPropernessFromColorPolynomial edgeIndicator chi).totalDegree ≤
        edgeIndicator.totalDegree + 3 * chi.totalDegree :=
      threeColorPropernessFromColorPolynomial_totalDegree_le edgeIndicator chi
    _ ≤ (2 * h * m) + 3 * (h * m) :=
      Nat.add_le_add hedge (Nat.mul_le_mul_left 3 hchi)
    _ = 5 * h * m := by ring

/-- Observation 7.2 at one pair: in characteristic two, if `chi(a)` and `chi(b)` lie in
`{1, omega, omega²}` and either `Ê(a, b) = 0` or `chi(a) ≠ chi(b)`, the properness polynomial
vanishes at `(a, b)`. -/
theorem threeColorPropernessFromColorPolynomial_eval_eq_zero_of_properValues
    [CharP F 2] {m : ℕ} (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (a b : Fin m → F) (omega : F)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hcolorA : MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
      MvPolynomial.eval a chi = omega ^ 2)
    (hcolorB : MvPolynomial.eval b chi = 1 ∨ MvPolynomial.eval b chi = omega ∨
      MvPolynomial.eval b chi = omega ^ 2)
    (hproper : MvPolynomial.eval (Fin.addCases a b) edgeIndicator = 0 ∨
      MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi) :
    MvPolynomial.eval (Fin.addCases a b)
        (threeColorPropernessFromColorPolynomial edgeIndicator chi) = 0 := by
  rw [threeColorPropernessFromColorPolynomial_eval]
  apply threeColorProperness_eq_zero_of_value omega
    (MvPolynomial.eval (Fin.addCases a b) edgeIndicator)
    (MvPolynomial.eval a chi - MvPolynomial.eval b chi) homega
  rcases hproper with hedge | hdistinct
  · exact Or.inl hedge
  · exact Or.inr (threeColorDifference_eq_root_of_distinct omega _ _ homega hone
      hcolorA hcolorB hdistinct)

/-- Observation 7.2 on the grid: if `chi` is a proper colouring with values in
`{1, omega, omega²}` on `H^m`, the properness polynomial vanishes on `H^(m+m)`. -/
theorem threeColorPropernessFromColorPolynomial_eval_eq_zero_on_grid
    [CharP F 2] {m : ℕ} (H : Finset F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (omega : F)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hcolor : ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2)
    (hproper : ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
      MvPolynomial.eval (Fin.addCases a b) edgeIndicator = 0 ∨
        MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi)
    (a b : Fin m → F) (ha : ∀ i, a i ∈ H) (hb : ∀ i, b i ∈ H) :
    MvPolynomial.eval (Fin.addCases a b)
        (threeColorPropernessFromColorPolynomial edgeIndicator chi) = 0 := by
  exact threeColorPropernessFromColorPolynomial_eval_eq_zero_of_properValues
    edgeIndicator chi a b omega homega hone (hcolor a ha) (hcolor b hb)
    (hproper a b ha hb)

/-- The converse of Observation 7.2 at one pair: if the properness polynomial vanishes at
`(a, b)` and `Ê(a, b) ≠ 0`, then `chi(a) ≠ chi(b)`. -/
theorem threeColorPropernessFromColorPolynomial_eval_eq_zero_implies_distinct
    {m : ℕ} (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (a b : Fin m → F)
    (hedge : MvPolynomial.eval (Fin.addCases a b) edgeIndicator ≠ 0)
    (hzero : MvPolynomial.eval (Fin.addCases a b)
      (threeColorPropernessFromColorPolynomial edgeIndicator chi) = 0) :
    MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi := by
  intro heq
  rw [threeColorPropernessFromColorPolynomial_eval, heq] at hzero
  apply hedge
  simpa using hzero

/-- If `Val` and the properness polynomial both vanish on the grid, then `chi` takes values in
`{1, omega, omega²}` on `H^m` and `chi(a) ≠ chi(b)` for grid points `a`, `b` with
`Ê(a, b) ≠ 0`. -/
theorem threeColor_grid_vanishing_implies_color_and_proper
    {m : ℕ} (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (omega : F)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hvalid : ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a (threeColorValidityPolynomial chi) = 0)
    (hproper : ∀ ab : Fin (m + m) → F, (∀ i, ab i ∈ H) →
      MvPolynomial.eval ab (threeColorPropernessFromColorPolynomial edgeIndicator chi) = 0) :
    (∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2) ∧
      ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
        MvPolynomial.eval (Fin.addCases a b) edgeIndicator ≠ 0 →
          MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi := by
  constructor
  · intro a ha
    exact threeColorValidityPolynomial_eval_eq_zero_implies_color chi a omega homega hone
      (hvalid a ha)
  · intro a b ha hb hedge
    have hab : ∀ i, Fin.addCases a b i ∈ H := by
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa only [Fin.addCases_left] using ha j
      · intro j
        simpa only [Fin.addCases_right] using hb j
    have hzero := hproper (Fin.addCases a b) hab
    exact threeColorPropernessFromColorPolynomial_eval_eq_zero_implies_distinct
      edgeIndicator chi a b hedge hzero

/-- `threeColor_grid_vanishing_implies_color_and_proper` for the properness polynomial built
from a polynomial `chiDoublePrime` that equals `chi(X) - chi(Y)`, the identity Claim 7.3
provides. -/
theorem threeColor_grid_vanishing_of_claim73_implies_color_and_proper
    {m : ℕ} (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (chiDoublePrime : MvPolynomial (Fin (m + m)) F)
    (omega : F) (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hclaim73 : chiDoublePrime = threeColorDifferencePolynomial chi)
    (hvalid : ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a (threeColorValidityPolynomial chi) = 0)
    (hproper : ∀ ab : Fin (m + m) → F, (∀ i, ab i ∈ H) →
      MvPolynomial.eval ab (threeColorPropernessPolynomial edgeIndicator chiDoublePrime) = 0) :
    (∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2) ∧
      ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
        MvPolynomial.eval (Fin.addCases a b) edgeIndicator ≠ 0 →
          MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi := by
  apply threeColor_grid_vanishing_implies_color_and_proper H edgeIndicator chi omega
    homega hone hvalid
  intro ab hab
  simpa only [threeColorPropernessFromColorPolynomial, hclaim73] using hproper ab hab

/-- Corollary 2.10 for the properness polynomial: in characteristic two, if `chi` is a proper
colouring with values in `{1, omega, omega²}` on `H^m`, there is a zero-grid certificate for
`Ê · ((chi(X) - chi(Y))³ - 1)` of no larger degree. -/
theorem exists_threeColorPropernessCertificate [CharP F 2] {m : ℕ}
    (H : Finset F) (hH : H.Nonempty)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (omega : F)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hcolor : ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2)
    (hproper : ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
      MvPolynomial.eval (Fin.addCases a b) edgeIndicator = 0 ∨
        MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi) :
    ∃ M : MvPolynomial (Fin ((m + m) + (m + m))) F,
      M.totalDegree ≤ (threeColorPropernessFromColorPolynomial edgeIndicator chi).totalDegree ∧
      (∀ a : Fin (m + m) → F, MvPolynomial.eval (zeroGridOrigin a) M = 0) ∧
      (∀ a : Fin (m + m) → F,
        MvPolynomial.eval
            (zeroGridGraphPoint
              (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a) M =
          MvPolynomial.eval a (threeColorPropernessFromColorPolynomial edgeIndicator chi)) := by
  apply exists_zeroGridVanishingCertificate H hH
  intro x hx
  let a : Fin m → F := fun i => x (Fin.castAdd m i)
  let b : Fin m → F := fun i => x (Fin.natAdd m i)
  have hsplit : Fin.addCases a b = x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.addCases_left]
    · intro j
      rw [Fin.addCases_right]
  have ha : ∀ i, a i ∈ H := by
    intro i
    exact hx (Fin.castAdd m i)
  have hb : ∀ i, b i ∈ H := by
    intro i
    exact hx (Fin.natAdd m i)
  rw [← hsplit]
  exact threeColorPropernessFromColorPolynomial_eval_eq_zero_on_grid H edgeIndicator chi omega
    homega hone hcolor hproper a b ha hb

end

end
end PCP.ABSSW
