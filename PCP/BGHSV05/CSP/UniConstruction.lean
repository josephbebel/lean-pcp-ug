import PCP.BGHSV05.CSP.Universality

/-!
# Ingredients of the univariate §6.1 construction

Standalone versions of pieces of the `UniAlgCSP` construction of Definition 6.1 of
Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic
Time*. The declarations used by the construction itself are their `uni*`
counterparts in `PCP.BGHSV05.CSP.Universality` and `lowPowerSubmodule`.

* `AlgCircuit.polynomialCircuit`: an algebraic circuit computing a given `MvPolynomial`
  (`AlgCircuit.eval_polynomialCircuit`).
* The input directions: the `t` tail positions `3, …, t + 2` of the de Bruijn word give linearly
  independent generator powers (`scratchDirection_linearIndependent`), whose span `scratchSlin`
  is the linear part of the input subspace, and the affine input points agree with the embedded
  input vertices (`scratchPoint_eq_vertex`).
* `reversedNatBits` is a bijection from `Fin (2 ^ t)` onto `Fin t → Bool`.
* The low-power carrier spanned by the first powers of the quotient-field generator, which
  contains every embedded vertex (`scratchVertex_mem_lowPower`).
-/

namespace PCP.BGHSV05
section

noncomputable section

open PCP.BenSassonSudan
open PCP.BGHSV05.FixedAffineEmbedding

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

namespace AlgCircuit

variable {R : Type*} [CommRing R]

/-- The circuit computing the `k`-th power of the circuit `c`, as a chain of `k`
multiplications starting from the constant `1`. -/
def powerCircuit {n : ℕ} (c : AlgCircuit R n) : ℕ → AlgCircuit R n
  | 0 => .const 1
  | k + 1 => .mul (powerCircuit c k) c

/-- The circuit computing the product of a list of circuits (`1` for the empty list). -/
def listProduct {n : ℕ} : List (AlgCircuit R n) → AlgCircuit R n
  | [] => .const 1
  | c :: cs => .mul c (listProduct cs)

/-- The circuit computing the sum of a list of circuits (`0` for the empty list). -/
def listSum {n : ℕ} : List (AlgCircuit R n) → AlgCircuit R n
  | [] => .const 0
  | c :: cs => .add c (listSum cs)

/-- The circuit computing the monomial `c · ∏ᵢ xᵢ ^ (m i)`. -/
def monomialCircuit {n : ℕ} (m : Fin n →₀ ℕ) (c : R) : AlgCircuit R n :=
  .mul (.const c)
    (listProduct (List.ofFn fun i : Fin n => powerCircuit (.var i) (m i)))

/-- An algebraic circuit computing the polynomial `p`: the sum of the monomial circuits of its
support. -/
def polynomialCircuit {n : ℕ} (p : MvPolynomial (Fin n) R) : AlgCircuit R n :=
  listSum (p.support.toList.map (fun m => monomialCircuit m (p.coeff m)))

/-- The circuit `powerCircuit c k` evaluates to the `k`-th power of the value of `c`. -/
@[simp] theorem eval_powerCircuit {n : ℕ} (c : AlgCircuit R n) (k : ℕ)
    (x : Fin n → R) : (powerCircuit c k).eval x = c.eval x ^ k := by
  induction k with
  | zero => simp [powerCircuit, AlgCircuit.eval]
  | succ k ih => simp [powerCircuit, AlgCircuit.eval, ih, pow_succ]

@[simp] theorem eval_listProduct {n : ℕ} (cs : List (AlgCircuit R n))
    (x : Fin n → R) :
    (listProduct cs).eval x = (cs.map fun c => c.eval x).prod := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [listProduct, AlgCircuit.eval, ih]

@[simp] theorem eval_listSum {n : ℕ} (cs : List (AlgCircuit R n))
    (x : Fin n → R) :
    (listSum cs).eval x = (cs.map fun c => c.eval x).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [listSum, AlgCircuit.eval, ih]

theorem eval_monomialCircuit {n : ℕ} (m : Fin n →₀ ℕ) (c : R)
    (x : Fin n → R) :
    (monomialCircuit m c).eval x = c * m.prod (fun i k => x i ^ k) := by
  simp [monomialCircuit, AlgCircuit.eval, eval_listProduct, Fin.prod_ofFn]

/-- The circuit `polynomialCircuit p` evaluates to `p`. -/
theorem eval_polynomialCircuit {n : ℕ} (p : MvPolynomial (Fin n) R)
    (x : Fin n → R) :
    (polynomialCircuit p).eval x = MvPolynomial.eval x p := by
  classical
  rw [polynomialCircuit, eval_listSum]
  simp only [List.map_map]
  rw [MvPolynomial.eval_eq']
  simp [eval_monomialCircuit]

end AlgCircuit



section Field

variable {q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

/-- The power basis `1, X, …, X ^ (deg q - 1)` of `𝔽₂[X]/(q)`, viewed as a basis of the
submodule `⊤`. -/
def scratchFieldBasis (q : Polynomial (ZMod 2)) (hq : q.Monic) :
    Module.Basis (Fin q.natDegree) (ZMod 2) (⊤ : Submodule (ZMod 2) (AdjoinRoot q)) :=
  (@AdjoinRoot.powerBasis' (ZMod 2) _ q hq).basis.map Submodule.topEquiv.symm

theorem scratchFieldFinrank (hq : q.Monic) :
    Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (AdjoinRoot q)) = q.natDegree := by
  simpa [scratchFieldBasis] using
    Module.finrank_eq_card_basis (scratchFieldBasis q hq)

end Field

section Directions

/-- The position `3 + j` of the `j`-th varying input bit in a de Bruijn word of length `t + 3`.
The same map as `frameTailPosition`. -/
def scratchTailPosition (t : ℕ) (j : Fin t) : Fin (t + 3) :=
  ⟨3 + j.val, by omega⟩

theorem scratchTailPosition_injective (t : ℕ) :
    Function.Injective (scratchTailPosition t) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  dsimp [scratchTailPosition] at h
  omega

/-- The generator power `X ^ (s + 3 + j + 1)` attached to the `j`-th varying input bit. -/
def scratchDirection (q : Polynomial (ZMod 2)) (s t : ℕ) (j : Fin t) : AdjoinRoot q :=
  rootPowerDirection q s (scratchTailPosition t j)

theorem scratchDirection_linearIndependent
    (q : Polynomial (ZMod 2)) (s t : ℕ) [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree) :
    LinearIndependent (ZMod 2) (scratchDirection q s t) := by
  apply (rootPowerDirection_linearIndependent (q := q) (s := s) (k := t + 3) hq hqdeg).comp
  exact scratchTailPosition_injective t

end Directions

section InputEquiv

variable {q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

/-- The linear part of the affine input subspace: the `𝔽₂`-span of the `t` input directions. -/
def scratchSlin (q : Polynomial (ZMod 2)) (s t : ℕ) [Fact (Irreducible q)] :
    Submodule (ZMod 2) (AdjoinRoot q) :=
  Submodule.span (ZMod 2) (Set.range (scratchDirection q s t))

/-- The basis of `scratchSlin` given by the input directions. -/
def scratchSbasis (q : Polynomial (ZMod 2)) (s t : ℕ) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) [Fact (Irreducible q)] :
    Module.Basis (Fin t) (ZMod 2) (scratchSlin q s t) :=
  Module.Basis.span (scratchDirection_linearIndependent q s t hq hqdeg)

/-- The vector of `scratchSlin` whose coordinates in the direction basis are the bits
`reversedNatBits t i`. -/
def scratchDirectionVector (q : Polynomial (ZMod 2)) (s t : ℕ) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) [Fact (Irreducible q)]
    (i : Fin (2 ^ t)) : scratchSlin q s t :=
  (scratchSbasis q s t hq hqdeg).equivFun.symm
    (fun j => boolCoefficient (reversedNatBits t i j))

/-- The `i`-th input vertex: the de Bruijn field embedding of the word `frameInputBits t i` at
layer `0`. -/
def scratchVertex (q S : Polynomial (ZMod 2)) (s t : ℕ) (i : Fin (2 ^ t)) : AdjoinRoot q :=
  deBruijnFieldEmbedding (s := s) S q (frameInputBits t i) 0

/-- The offset of the affine input subspace: chosen so that the point indexed by `0` is the
input vertex indexed by `0`. -/
def scratchOffset (q S : Polynomial (ZMod 2)) (s t : ℕ) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) [Fact (Irreducible q)] : AdjoinRoot q :=
  scratchVertex q S s t ⟨0, by simp⟩ +
    scratchDirectionVector q s t hq hqdeg ⟨0, by simp⟩

/-- The `i`-th point of the affine input subspace: the offset plus the direction vector of `i`. -/
def scratchPoint (q S : Polynomial (ZMod 2)) (s t : ℕ) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) [Fact (Irreducible q)]
    (i : Fin (2 ^ t)) : AdjoinRoot q :=
  scratchOffset q S s t hq hqdeg + scratchDirectionVector q s t hq hqdeg i

theorem scratchDirectionVector_coe
    {q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree)
    (i : Fin (2 ^ t)) :
    (scratchDirectionVector q s t hq hqdeg i : AdjoinRoot q) =
      ∑ j : Fin t,
        boolCoefficient (reversedNatBits t i j) •
          rootPowerDirection q s (frameTailPosition t j) := by
  unfold scratchDirectionVector
  rw [Module.Basis.equivFun_symm_apply]
  have hcoe :
      (↑(∑ j : Fin t, boolCoefficient (reversedNatBits t i j) •
        (scratchSbasis q s t hq hqdeg j)) : AdjoinRoot q) =
        ∑ j : Fin t, boolCoefficient (reversedNatBits t i j) •
          ((scratchSbasis q s t hq hqdeg j : scratchSlin q s t) : AdjoinRoot q) := by
    change (scratchSlin q s t).subtype (∑ j : Fin t,
      boolCoefficient (reversedNatBits t i j) •
        scratchSbasis q s t hq hqdeg j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact Submodule.coe_smul _ _
  rw [hcoe]
  apply Finset.sum_congr rfl
  intro j hj
  have hB :
      ((scratchSbasis q s t hq hqdeg j : scratchSlin q s t) : AdjoinRoot q) =
        rootPowerDirection q s (frameTailPosition t j) := by
    change ((Module.Basis.span (scratchDirection_linearIndependent q s t hq hqdeg) j :
      scratchSlin q s t) : AdjoinRoot q) = scratchDirection q s t j
    exact Module.Basis.coe_span_apply
      (scratchDirection_linearIndependent q s t hq hqdeg) j
  rw [hB]

/-- The `i`-th point of the affine input subspace is the `i`-th embedded input vertex. -/
theorem scratchPoint_eq_vertex
    {S q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree)
    (i : Fin (2 ^ t)) :
    scratchPoint q S s t hq hqdeg i = scratchVertex q S s t i := by
  unfold scratchPoint scratchOffset scratchVertex
  rw [scratchDirectionVector_coe (q := q) (s := s) (t := t) hq hqdeg ⟨0, by simp⟩,
    scratchDirectionVector_coe (q := q) (s := s) (t := t) hq hqdeg i]
  rw [deBruijnFieldEmbedding_frameDifference (S := S) (q := q) (s := s) (t := t) i]
  rw [add_assoc]
  rw [← Finset.sum_add_distrib]
  apply congrArg (fun z => deBruijnFieldEmbedding S q (frameInputBits t ⟨0, by simp⟩) 0 + z)
  apply Finset.sum_congr rfl
  intro j hj
  rw [boolCoefficient_xor]
  rw [add_smul]
  abel

theorem scratchReversedNatBits_injective (t : ℕ) :
    Function.Injective (fun i : Fin (2 ^ t) => reversedNatBits t i) := by
  intro i j hij
  apply (finRotate (2 ^ t)).injective
  apply natBits_injective t
  funext k
  have h := congrFun hij ⟨t - 1 - k.val, by omega⟩
  change natBits t (finRotate (2 ^ t) i) ⟨t - 1 - (t - 1 - k.val), by omega⟩ =
    natBits t (finRotate (2 ^ t) j) ⟨t - 1 - (t - 1 - k.val), by omega⟩ at h
  have hk : k.val < t := k.isLt
  have ht : 0 < t := by omega
  have hrev : (⟨t - 1 - (t - 1 - k.val), by omega⟩ : Fin t) = k := by
    apply Fin.ext
    have hkle : k.val ≤ t - 1 := by omega
    apply (Nat.sub_eq_iff_eq_add (Nat.sub_le _ _)).2
    exact (Nat.add_sub_of_le hkle).symm
  rw [hrev] at h
  simpa [reversedNatBits] using h

theorem scratchReversedNatBits_surjective (t : ℕ) :
    Function.Surjective (fun i : Fin (2 ^ t) => reversedNatBits t i) := by
  intro b
  let br : Fin t → Bool := fun j => b ⟨t - 1 - j.val, by omega⟩
  let j : Fin (2 ^ t) := (natBitsEquiv t).symm br
  let i : Fin (2 ^ t) := (finRotate (2 ^ t)).symm j
  refine ⟨i, ?_⟩
  funext k
  have hj := congrFun ((natBitsEquiv t).apply_symm_apply br)
    ⟨t - 1 - k.val, by omega⟩
  change natBits t j ⟨t - 1 - k.val, by omega⟩ =
    br ⟨t - 1 - k.val, by omega⟩ at hj
  dsimp [br] at hj
  have hk : k.val < t := k.isLt
  have ht : 0 < t := by omega
  have hrot : finRotate (2 ^ t) i = j :=
    (finRotate (2 ^ t)).apply_symm_apply j
  change reversedNatBits t i k = b k
  rw [reversedNatBits, hrot]
  have hrev : (⟨t - 1 - (t - 1 - k.val), by omega⟩ : Fin t) = k := by
    apply Fin.ext
    have hkle : k.val ≤ t - 1 := by omega
    apply (Nat.sub_eq_iff_eq_add (Nat.sub_le _ _)).2
    exact (Nat.add_sub_of_le hkle).symm
  rw [hrev] at hj
  simpa [reversedNatBits, br] using hj

/-! ### The low-power carrier required by Definition 6.1

The paper uses as carrier the span of the first powers of the quotient-field generator.  This
section checks that carrier independently of the constraint-circuit construction: all
representatives used by the affine embedding have polynomial degree below `s + (t + 3) + 1`, hence
lie in the corresponding power span.
-/

section LowPowerCarrier

/-- The `𝔽₂`-span of the first `d` powers `1, X, …, X ^ (d - 1)` of the generator of
`𝔽₂[X]/(q)`. -/
def scratchLowPowerSubmodule (q : Polynomial (ZMod 2)) (d : ℕ) :
    Submodule (ZMod 2) (AdjoinRoot q) :=
  Submodule.span (ZMod 2)
    (Set.range fun i : Fin d => (AdjoinRoot.root q) ^ (i : ℕ))

theorem scratchLowPower_linearIndependent
    {q : Polynomial (ZMod 2)} (hq : q.Monic) {d : ℕ}
    (hd : d ≤ q.natDegree) :
    LinearIndependent (ZMod 2)
      (fun i : Fin d => (AdjoinRoot.root q) ^ (i : ℕ)) := by
  let : CommRing (ZMod 2) := (inferInstance : Field (ZMod 2)).toCommRing
  let pb := @AdjoinRoot.powerBasis' (ZMod 2) _ q hq
  let e : Fin d → Fin pb.dim := fun i =>
    ⟨i.val, by simpa [pb] using lt_of_lt_of_le i.isLt hd⟩
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    simpa [e] using congrArg Fin.val hij
  have hli := pb.basis.linearIndependent.comp e he
  rw [linearIndependent_iff_injective_finsuppLinearCombination]
  intro a b hab
  apply hli
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  simp only [Function.comp_apply]
  simp_rw [pb.basis_eq_pow]
  change
    (a.sum (fun i c => c • (AdjoinRoot.root q) ^ (i : ℕ))) =
      b.sum (fun i c => c • (AdjoinRoot.root q) ^ (i : ℕ))
  simpa [Finsupp.linearCombination_apply] using hab

/-- The basis `1, X, …, X ^ (d - 1)` of `scratchLowPowerSubmodule q d`, for `d ≤ deg q`. -/
def scratchLowPowerBasis
    {q : Polynomial (ZMod 2)} (hq : q.Monic) (d : ℕ)
    (hd : d ≤ q.natDegree) :
    Module.Basis (Fin d) (ZMod 2) (scratchLowPowerSubmodule q d) :=
  Module.Basis.span (scratchLowPower_linearIndependent hq hd)

theorem scratch_mk_mem_lowPower
    {q : Polynomial (ZMod 2)} {d : ℕ} (hd : d ≠ 0)
    {p : Polynomial (ZMod 2)} (hp : p.natDegree < d) :
    AdjoinRoot.mk q p ∈ scratchLowPowerSubmodule q d := by
  rw [scratchLowPowerSubmodule]
  rw [PowerBasis.mem_span_pow hd]
  exact ⟨p, hp, (AdjoinRoot.aeval_eq p).symm⟩

theorem scratch_quotientRepresentative_natDegree_le
    {s k : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (w : Fin k → Bool) (i : ℕ) :
    (quotientRepresentative (s := s) S w i).natDegree ≤ s + k := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact wordPolynomial_natDegree_le w
  · have hrem := wordRemainder_natDegree_lt hS hSdeg hs i
    omega

theorem scratch_deBruijnFieldEmbedding_mem_lowPower
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (w : Fin k → Bool) (i : ℕ) :
    deBruijnFieldEmbedding (s := s) S q w i ∈
      scratchLowPowerSubmodule q (s + k + 1) := by
  unfold deBruijnFieldEmbedding
  apply scratch_mk_mem_lowPower (by omega)
  exact (scratch_quotientRepresentative_natDegree_le hS hSdeg hs w i).trans_lt (by omega)

/-- Every embedded input vertex lies in the span of the first `s + t + 4` generator powers. -/
theorem scratchVertex_mem_lowPower
    {s t : ℕ} {S q : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (i : Fin (2 ^ t)) :
    scratchVertex q S s t i ∈
      scratchLowPowerSubmodule q (s + (t + 3) + 1) := by
  exact scratch_deBruijnFieldEmbedding_mem_lowPower hS hSdeg hs
    (frameInputBits t i) 0

end LowPowerCarrier

end InputEquiv

end
end
end PCP.BGHSV05
