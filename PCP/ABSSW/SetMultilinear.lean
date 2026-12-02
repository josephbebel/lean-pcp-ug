import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.Nat.Digits.Lemmas
import PCP.DFKRS.Foundations

/-!
# Set-multilinear encoding of univariate polynomials

Section 3.1 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (A simple algebraic proof of the
PCP theorem, ECCC TR26-134). Definition 3.1 encodes a univariate polynomial of degree below
`m1^c` as a polynomial in `c` blocks of `m1` variables: the monomial `Y^k` goes to the product
of one variable from each block, the `i`-th chosen by the `i`-th base-`m1` digit of `k`. Claim
3.2 says that the encoding, evaluated at the power point `Φ_{c,m1}(λ)`, recovers the original
polynomial at `λ`. The file also bounds the degree of a polynomial composed with `Φ_{c,m1}`.
-/

namespace PCP.ABSSW
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F]

/-- The `i`-th base-`m1` digit of `k`, padded to exactly `c` positions. -/
def paddedBaseDigit (m1 c k : ℕ) (i : Fin c) : ℕ :=
  (Nat.digitsAppend m1 c k).getD (i : ℕ) 0

/-- A padded digit is a valid index of a base-`m1` variable block. -/
theorem paddedBaseDigit_le (m1 c k : ℕ) (hm1 : 2 ≤ m1) (hk : k < m1 ^ c)
    (i : Fin c) : paddedBaseDigit m1 c k i ≤ m1 - 1 := by
  have hm1' : 1 < m1 := by omega
  have hlen := Nat.length_digitsAppend (n := k) hm1' c hk
  have hlt : (i : ℕ) < (Nat.digitsAppend m1 c k).length := by
    rw [hlen]
    exact i.isLt
  rw [paddedBaseDigit, List.getD_eq_getElem (l := Nat.digitsAppend m1 c k)
    (d := 0) hlt]
  have hmem : (Nat.digitsAppend m1 c k)[(i : ℕ)] ∈ Nat.digitsAppend m1 c k :=
    List.getElem_mem _
  have hltm1 : (Nat.digitsAppend m1 c k)[(i : ℕ)] < m1 :=
    Nat.lt_of_mem_digitsAppend (n := k) hm1' c _ hmem
  omega

private theorem list_sum_mapIdx_eq_fin_sum (L : List ℕ) (m1 : ℕ) :
    (L.mapIdx fun i a => a * m1 ^ i).sum =
      ∑ i : Fin L.length, L.getD (i : ℕ) 0 * m1 ^ (i : ℕ) := by
  rw [List.mapIdx_eq_ofFn]
  simp [List.sum_ofFn]

/-- Padded base-`m1` digits reconstruct an exponent below `m1^c`. -/
theorem paddedBaseDigit_expansion (m1 c k : ℕ) (hm1 : 2 ≤ m1)
    (hk : k < m1 ^ c) :
    k = ∑ i : Fin c, paddedBaseDigit m1 c k i * m1 ^ (i : ℕ) := by
  have hm1' : 1 < m1 := by omega
  have hofDigits : Nat.ofDigits m1 (Nat.digitsAppend m1 c k) = k :=
    (Nat.setInvOn_digitsAppend_ofDigits hm1' c).2 hk
  calc
    k = Nat.ofDigits m1 (Nat.digitsAppend m1 c k) := hofDigits.symm
    _ = (List.mapIdx (fun i a => a * m1 ^ i) (Nat.digitsAppend m1 c k)).sum := by
      rw [Nat.ofDigits_eq_sum_mapIdx]
    _ = ∑ i : Fin (Nat.digitsAppend m1 c k).length,
        (Nat.digitsAppend m1 c k).getD (i : ℕ) 0 * m1 ^ (i : ℕ) := by
      rw [list_sum_mapIdx_eq_fin_sum]
    _ = ∑ i : Fin c, paddedBaseDigit m1 c k i * m1 ^ (i : ℕ) := by
      rw [Nat.length_digitsAppend (n := k) hm1' c hk]
      rfl

/-- The `i`-th digit of `k` used by the encoding: the padded base-`m1` digit
`paddedBaseDigit m1 c k i`. -/
def setMultilinearDigit (m1 c k : ℕ) (i : Fin c) : ℕ :=
  paddedBaseDigit m1 c k i

/-- The `i`-th digit of `k` as an index into the `i`-th block of `m1` variables. It is reduced
mod `m1` so that the definition is total; for `k < m1^c` the digit is already below `m1`. -/
def setMultilinearDigitIndex (m1 c k : ℕ) (hm1 : 2 ≤ m1) (i : Fin c) : Fin m1 :=
  ⟨setMultilinearDigit m1 c k i % m1, Nat.mod_lt _ (by omega)⟩

/-- The set-multilinear image of `Y^k`: one selected variable from every block. -/
def setMultilinearMonomial (m1 c k : ℕ) (hm1 : 2 ≤ m1) :
    MvPolynomial (Fin c × Fin m1) F :=
  ∏ i : Fin c, MvPolynomial.X (i, setMultilinearDigitIndex m1 c k hm1 i)

/-- The power point `Φ_{c,m1}(λ)`, whose `(i, j)` coordinate is `λ^(j · m1^i)`. -/
def setMultilinearPoint (m1 c : ℕ) (x : F) : Fin c × Fin m1 → F :=
  fun ij => x ^ ((ij.2 : ℕ) * m1 ^ (ij.1 : ℕ))

/-- The univariate polynomial `Q(Φ_{c,m1}(Y))` obtained by substituting the power curve into a
polynomial on the set-multilinear coordinates. -/
def setMultilinearCompose (m1 c : ℕ) (Q : MvPolynomial (Fin c × Fin m1) F) :
    Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun ij => Polynomial.X ^ ((ij.2 : ℕ) * m1 ^ (ij.1 : ℕ))) Q

/-- `Q(Φ_{c,m1}(Y))` evaluated at `x` is `Q` evaluated at `Φ_{c,m1}(x)`. -/
theorem setMultilinearCompose_eval (m1 c : ℕ)
    (Q : MvPolynomial (Fin c × Fin m1) F) (x : F) :
    (setMultilinearCompose m1 c Q).eval x =
      MvPolynomial.eval (setMultilinearPoint m1 c x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [setMultilinearCompose]
  | add P Q hP hQ =>
      rw [show setMultilinearCompose m1 c (P + Q) =
          setMultilinearCompose m1 c P + setMultilinearCompose m1 c Q by
            simp [setMultilinearCompose], Polynomial.eval_add,
        MvPolynomial.eval_add, hP, hQ]
  | mul_X P i hP =>
      rw [show setMultilinearCompose m1 c (P * MvPolynomial.X i) =
          setMultilinearCompose m1 c P *
            Polynomial.X ^ ((i.2 : ℕ) * m1 ^ (i.1 : ℕ)) by
            simp [setMultilinearCompose], Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, MvPolynomial.eval_mul,
        MvPolynomial.eval_X, hP]
      rfl

/-- Each coordinate exponent `j · m1^i` of `Φ_{c,m1}` is at most `(m1 - 1) · m1^(c-1)`. -/
theorem setMultilinearPoint_coordinate_degree_le (m1 c : ℕ)
    (i : Fin c × Fin m1) :
    (i.2 : ℕ) * m1 ^ (i.1 : ℕ) ≤ (m1 - 1) * m1 ^ (c - 1) := by
  have hi2 : (i.2 : ℕ) ≤ m1 - 1 := Nat.le_pred_of_lt i.2.isLt
  have hi1 : (i.1 : ℕ) ≤ c - 1 := Nat.le_pred_of_lt i.1.isLt
  calc
    (i.2 : ℕ) * m1 ^ (i.1 : ℕ) ≤ (m1 - 1) * m1 ^ (i.1 : ℕ) :=
      Nat.mul_le_mul_right _ hi2
    _ ≤ (m1 - 1) * m1 ^ (c - 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi1)

/-- For a monomial with exponent vector `d`, the degree of its image under `Φ_{c,m1}` is at most
`|d| · (m1 - 1) · m1^(c-1)`. -/
theorem setMultilinearPoint_monomial_degree_le (m1 c : ℕ)
    (d : (Fin c × Fin m1) →₀ ℕ) :
    ∑ i ∈ d.support, d i * ((i.2 : ℕ) * m1 ^ (i.1 : ℕ)) ≤
      (∑ i ∈ d.support, d i) * ((m1 - 1) * m1 ^ (c - 1)) := by
  calc
    ∑ i ∈ d.support, d i * ((i.2 : ℕ) * m1 ^ (i.1 : ℕ)) ≤
        ∑ i ∈ d.support, d i * ((m1 - 1) * m1 ^ (c - 1)) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact Nat.mul_le_mul_left _ (setMultilinearPoint_coordinate_degree_le m1 c i)
    _ = (∑ i ∈ d.support, d i) * ((m1 - 1) * m1 ^ (c - 1)) := by
      rw [Finset.sum_mul]

/-- `deg Q(Φ_{c,m1}(Y)) ≤ deg Q · (m1 - 1) · m1^(c-1)`. -/
theorem setMultilinearCompose_natDegree_le (m1 c : ℕ)
    (Q : MvPolynomial (Fin c × Fin m1) F) :
    (setMultilinearCompose m1 c Q).natDegree ≤
      Q.totalDegree * ((m1 - 1) * m1 ^ (c - 1)) := by
  rw [show setMultilinearCompose m1 c Q =
      ∑ d ∈ Q.support, Polynomial.C ((Q).coeff (d)) *
        ∏ i ∈ d.support, (Polynomial.X ^ ((i.2 : ℕ) * m1 ^ (i.1 : ℕ))) ^ d i by
        unfold setMultilinearCompose
        rw [show MvPolynomial.eval₂Hom Polynomial.C
            (fun ij : Fin c × Fin m1 =>
              Polynomial.X ^ ((ij.2 : ℕ) * m1 ^ (ij.1 : ℕ))) Q =
            MvPolynomial.eval₂ Polynomial.C
              (fun ij : Fin c × Fin m1 =>
                Polynomial.X ^ ((ij.2 : ℕ) * m1 ^ (ij.1 : ℕ))) Q by rfl]
        rw [MvPolynomial.eval₂_eq]]
  refine (Polynomial.natDegree_sum_le Q.support fun d =>
    Polynomial.C ((Q).coeff (d)) *
      ∏ i ∈ d.support, (Polynomial.X ^ ((i.2 : ℕ) * m1 ^ (i.1 : ℕ))) ^ d i).trans ?_
  rw [Finset.fold_max_le]
  constructor
  · omega
  intro d hd
  calc
    (Polynomial.C ((Q).coeff (d)) *
        ∏ i ∈ d.support, (Polynomial.X ^ ((i.2 : ℕ) * m1 ^ (i.1 : ℕ))) ^ d i).natDegree ≤
        (∏ i ∈ d.support, (Polynomial.X ^ ((i.2 : ℕ) * m1 ^ (i.1 : ℕ))) ^ d i).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ i ∈ d.support,
        ((Polynomial.X ^ ((i.2 : ℕ) * m1 ^ (i.1 : ℕ))) ^ d i).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ d.support, d i * ((i.2 : ℕ) * m1 ^ (i.1 : ℕ)) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      calc
        ((Polynomial.X ^ ((i.2 : ℕ) * m1 ^ (i.1 : ℕ))) ^ d i).natDegree ≤
            d i * (Polynomial.X ^ ((i.2 : ℕ) * m1 ^ (i.1 : ℕ))).natDegree :=
          Polynomial.natDegree_pow_le
        _ = d i * ((i.2 : ℕ) * m1 ^ (i.1 : ℕ)) := by simp
    _ ≤ (∑ i ∈ d.support, d i) * ((m1 - 1) * m1 ^ (c - 1)) :=
      setMultilinearPoint_monomial_degree_le m1 c d
    _ ≤ Q.totalDegree * ((m1 - 1) * m1 ^ (c - 1)) := by
      apply Nat.mul_le_mul_right
      simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd

/-- Every encoded monomial has total degree at most the number of blocks. -/
theorem setMultilinearMonomial_totalDegree_le (m1 c k : ℕ) (hm1 : 2 ≤ m1) :
    (setMultilinearMonomial (F := F) m1 c k hm1).totalDegree ≤ c := by
  unfold setMultilinearMonomial
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i : Fin c, ((MvPolynomial.X (i, setMultilinearDigitIndex m1 c k hm1 i) :
          MvPolynomial (Fin c × Fin m1) F)).totalDegree ≤ ∑ _i : Fin c, 1 := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [MvPolynomial.totalDegree_X]
    _ = c := by simp

/-- Definition 3.1: the set-multilinear encoding `∑ₖ p_k · X_{0,k₀} ⋯ X_{c-1,k_{c-1}}` of a
univariate polynomial `p` of degree below `m1^c`, where `kᵢ` is the `i`-th base-`m1` digit of
`k`. -/
def setMultilinearEncode (m1 c : ℕ) (hm1 : 2 ≤ m1) (p : Polynomial F)
    (_hdegree : p.natDegree < m1 ^ c) : MvPolynomial (Fin c × Fin m1) F :=
  ∑ k ∈ p.support, MvPolynomial.C (p.coeff k) *
    setMultilinearMonomial m1 c k hm1

/-- The set-multilinear encoding has total degree at most `c`. -/
theorem setMultilinearEncode_totalDegree_le (m1 c : ℕ) (hm1 : 2 ≤ m1)
    (p : Polynomial F) (hdegree : p.natDegree < m1 ^ c) :
    (setMultilinearEncode (F := F) m1 c hm1 p hdegree).totalDegree ≤ c := by
  unfold setMultilinearEncode
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro k _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact setMultilinearMonomial_totalDegree_le m1 c k hm1

/-- For `k < m1^c`, the encoded monomial of `Y^k` evaluates to `x^k` at `Φ_{c,m1}(x)`. -/
theorem setMultilinearMonomial_eval (m1 c k : ℕ) (hm1 : 2 ≤ m1)
    (hk : k < m1 ^ c) (x : F) :
    MvPolynomial.eval (setMultilinearPoint m1 c x)
        (setMultilinearMonomial (F := F) m1 c k hm1) = x ^ k := by
  rw [setMultilinearMonomial, MvPolynomial.eval_prod]
  calc
    ∏ i : Fin c, MvPolynomial.eval (setMultilinearPoint m1 c x)
        (MvPolynomial.X (i, setMultilinearDigitIndex m1 c k hm1 i)) =
      ∏ i : Fin c, x ^ (setMultilinearDigit m1 c k i * m1 ^ (i : ℕ)) := by
        refine Finset.prod_congr rfl ?_
        intro i _
        have hdigit_lt : setMultilinearDigit m1 c k i < m1 := by
          change paddedBaseDigit m1 c k i < m1
          have hdigit_le : paddedBaseDigit m1 c k i ≤ m1 - 1 :=
            paddedBaseDigit_le m1 c k hm1 hk i
          exact lt_of_le_of_lt hdigit_le (Nat.sub_one_lt (by omega))
        simp only [MvPolynomial.eval_X, setMultilinearPoint,
          setMultilinearDigitIndex]
        change x ^ (paddedBaseDigit m1 c k i % m1 * m1 ^ (i : ℕ)) =
          x ^ (paddedBaseDigit m1 c k i * m1 ^ (i : ℕ))
        exact congrArg (fun n => x ^ (n * m1 ^ (i : ℕ)))
          (Nat.mod_eq_of_lt (by simpa [setMultilinearDigit] using hdigit_lt))
    _ = x ^ (∑ i : Fin c, setMultilinearDigit m1 c k i * m1 ^ (i : ℕ)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
    _ = x ^ k := by
      change x ^ (∑ i : Fin c, paddedBaseDigit m1 c k i * m1 ^ (i : ℕ)) = x ^ k
      rw [← paddedBaseDigit_expansion m1 c k hm1 hk]

/-- Claim 3.2: the set-multilinear encoding of `p` evaluated at `Φ_{c,m1}(x)` equals `p(x)`. -/
theorem setMultilinearEncode_eval (m1 c : ℕ) (hm1 : 2 ≤ m1) (p : Polynomial F)
    (hdegree : p.natDegree < m1 ^ c) (x : F) :
    MvPolynomial.eval (setMultilinearPoint m1 c x)
        (setMultilinearEncode (F := F) m1 c hm1 p hdegree) = p.eval x := by
  rw [setMultilinearEncode, MvPolynomial.eval_sum, Polynomial.eval_eq_sum]
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hklt : k < m1 ^ c := by
    calc
      k ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
      _ < m1 ^ c := hdegree
  rw [setMultilinearMonomial_eval m1 c k hm1 hklt x]

end

end
end PCP.ABSSW
