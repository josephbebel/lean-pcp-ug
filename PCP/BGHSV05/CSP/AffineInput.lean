import PCP.BGHSV05.CSP.FieldChoice

/-!
# The affine input directions for the univariate embedding

The Ben-Sasson–Sudan de Bruijn embedding writes a word `w : Fin k → Bool` into the coefficients
of `X^(s+1), …, X^(s+k)` (`wordPolynomial`). This file proves the linear-algebra fact needed when
this embedding is used to build a `UniAlgCSP` (Definition 6.1): for `q` monic irreducible of degree
greater than `s + k`, the field elements `α^(s+j+1)`, `j < k`, are linearly independent over
`ZMod 2` in `AdjoinRoot q` (`α` the root of `q`), since they are distinct elements of the power
basis. It also records that `wordPolynomial` turns coordinatewise `xor` of words into addition.
-/

namespace PCP.BGHSV05
section

noncomputable section

open PCP.BenSassonSudan

variable {s k : ℕ} {q : Polynomial (ZMod 2)}

/-- The element `α^(s+j+1)` of `AdjoinRoot q`, `α` the root of `q`: the direction along which bit
`j` of the word enters the embedding. -/
def rootPowerDirection (q : Polynomial (ZMod 2)) (s : ℕ) (j : Fin k) : AdjoinRoot q :=
  (AdjoinRoot.root q) ^ (s + j.val + 1)

/-- For `q` monic irreducible with `s + k < deg q`, the directions `α^(s+j+1)`, `j < k`, are
linearly independent over `ZMod 2`. -/
theorem rootPowerDirection_linearIndependent
    [Fact (Irreducible q)] (hq : q.Monic) (hqdeg : s + k < q.natDegree) :
    LinearIndependent (ZMod 2) (rootPowerDirection q s : Fin k → AdjoinRoot q) := by
  let : CommRing (ZMod 2) := (inferInstance : Field (ZMod 2)).toCommRing
  let pb := @AdjoinRoot.powerBasis' (ZMod 2) _ q hq
  have hdim : pb.dim = q.natDegree := by
    rfl
  let e : Fin k → Fin pb.dim := fun j =>
    ⟨s + j.val + 1, by rw [hdim]; omega⟩
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    have := congrArg Fin.val hij
    dsimp [e] at this
    omega
  have hb := pb.basis.linearIndependent
  have hcomp := hb.comp e he
  have hpoint (i : Fin k) :
      pb.basis (e i) =
        (AdjoinRoot.root q) ^ (s + i.val + 1) := by
    rw [pb.basis_eq_pow]
    change (AdjoinRoot.root q) ^ (s + i.val + 1) =
      (AdjoinRoot.root q) ^ (s + i.val + 1)
    rfl
  rw [linearIndependent_iff_injective_finsuppLinearCombination]
  intro a b hab
  apply hcomp
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  simp only [Function.comp_apply]
  simp_rw [hpoint]
  change
    (a.sum (fun i c => c • (AdjoinRoot.root q) ^ (s + i.val + 1))) =
      b.sum (fun i c => c • (AdjoinRoot.root q) ^ (s + i.val + 1))
  simpa [Finsupp.linearCombination_apply, rootPowerDirection] using hab

/-- The directions `rootPowerDirection q s j`, viewed as elements of the top subspace `⊤` of
`AdjoinRoot q`. -/
def rootPowerDirectionTop [Fact (Irreducible q)] (s : ℕ) (j : Fin k) :
    (⊤ : Submodule (ZMod 2) (AdjoinRoot q)) :=
  ⟨rootPowerDirection q s j, Submodule.mem_top⟩

theorem rootPowerDirectionTop_linearIndependent [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + k < q.natDegree) :
    LinearIndependent (ZMod 2)
      (rootPowerDirectionTop (q := q) s : Fin k →
        (⊤ : Submodule (ZMod 2) (AdjoinRoot q))) := by
  apply LinearIndependent.of_comp (Submodule.subtype (⊤ : Submodule (ZMod 2) (AdjoinRoot q)))
  change LinearIndependent (ZMod 2) (rootPowerDirection q s : Fin k → AdjoinRoot q)
  exact rootPowerDirection_linearIndependent (q := q) (s := s) (k := k) hq hqdeg

@[simp] theorem boolCoefficient_xor (a b : Bool) :
    boolCoefficient (xor a b) = boolCoefficient a + boolCoefficient b := by
  cases a <;> cases b <;> rfl

theorem wordSum_xor {k : ℕ} (w w' : Fin k → Bool) :
    wordSum (fun j => xor (w j) (w' j)) = wordSum w + wordSum w' := by
  classical
  unfold wordSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [boolCoefficient_xor]
  simp only [map_add, add_mul]

theorem wordPolynomial_xor {s k : ℕ} (w w' : Fin k → Bool) :
    wordPolynomial s (fun j => xor (w j) (w' j)) =
      wordPolynomial s w + wordPolynomial s w' := by
  unfold wordPolynomial
  rw [wordSum_xor]
  rw [mul_add]

theorem wordPolynomial_eq_bool_sum {s k : ℕ} (w : Fin k → Bool) :
    wordPolynomial s w =
      ∑ j : Fin k,
        Polynomial.C (boolCoefficient (w j)) *
          Polynomial.X ^ (s + j.val + 1) := by
  unfold wordPolynomial wordSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    Polynomial.X ^ s *
        (Polynomial.C (boolCoefficient (w j)) * Polynomial.X ^ (j.val + 1)) =
        Polynomial.C (boolCoefficient (w j)) *
          (Polynomial.X ^ s * Polynomial.X ^ (j.val + 1)) := by ring
    _ = Polynomial.C (boolCoefficient (w j)) *
          Polynomial.X ^ (s + (j.val + 1)) := by rw [← pow_add]
    _ = Polynomial.C (boolCoefficient (w j)) *
          Polynomial.X ^ (s + j.val + 1) := by simp [Nat.add_assoc]

end
end
end PCP.BGHSV05
