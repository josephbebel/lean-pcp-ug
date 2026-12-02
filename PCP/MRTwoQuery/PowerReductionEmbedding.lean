import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The §12 power-reduction embedding φ (Lemma 8.4)

This file formalizes the power-substitution embedding of Moshkovitz–Raz, "Two Query PCP with
Sub-Constant Error", §12.1 ("A Power Reducing Embedding"), the algebraic part of Lemma 8.4
(power reduction).

Fix a field `F`, a small source dimension `m₁`, and a number of binary digits `b₁`
(in the paper `b₁ = ⌈log(d₁+1)⌉`).  Set `m₂ = m₁ · b₁`.  The embedding

  `φ : Fᵐ¹ → Fᵐ²`,  `φ(x)_{(i,j)} = x_i ^ (2^j)`

is realized as the substitution map `aeval ψ` for
`ψ (i,j) = X i ^ (2^j)`, and its **decoding pullback** `Q̃ ↦ Q̃ ∘ φ = aeval ψ Q̃`.

The two §12 facts proven here are:

* `aeval_powerSubst_totalDegree_le` — *decoding-degree preservation*: since each
  `ψ (i,j)` has total degree `2^j ≤ 2^{b₁-1}`, the pullback `aeval ψ Q̃` has total
  degree `≤ Q̃.totalDegree · 2^{b₁-1}`.  This is the §12 fact that
  `Q̃ ∘ φ ∈ 𝒟₁,dec` when `d₂' = ⌊d₁'/d₁⌋`.

* `aeval_powerSubst_mlift` — *encoding round-trip* `aeval ψ (mlift Q) = Q`: every
  degree-`< 2^{b₁}` polynomial `Q` lifts to the **multilinear** polynomial
  `mlift Q ∈ 𝒟₂,enc` (each monomial exponent split into its `b₁` binary digits)
  with `Q ≡ (mlift Q) ∘ φ` (the paper's `Q ≡ Q_φ ∘ φ`).  The multilinearity
  gives `(mlift Q).totalDegree ≤ m₂` (`mlift_totalDegree_le`).

In `PCP.MRTwoQuery.PowerReductionDomain` the round trip gives the hypothesis `hφ` of
`LeftTargetReaderLDRC.substSigmaA`, and degree preservation shows that the decoding pullback
`φdec` is well defined.
-/

namespace PCP.MRTwoQuery
section
namespace PowerReduction

open MvPolynomial
open scoped BigOperators

/-! ## Binary digit reconstruction -/

/-- `n = ∑_{j<b} bit_j(n) · 2^j` for every `n < 2^b`: the standard base-2
reconstruction underlying the power-substitution round-trip. -/
theorem bit_reconstruct (b : ℕ) : ∀ n : ℕ, n < 2 ^ b →
    ∑ j ∈ Finset.range b, (n.testBit j).toNat * 2 ^ j = n := by
  induction b with
  | zero => intro n hn; simp at hn; simp [hn]
  | succ b ih =>
    intro n hn
    rw [Finset.sum_range_succ']
    have key : ∀ j, (n.testBit (j + 1)).toNat * 2 ^ (j + 1)
        = 2 * ((n / 2).testBit j).toNat * 2 ^ j := by
      intro j; rw [Nat.testBit_succ]; ring
    simp only [key]
    rw [show (∑ j ∈ Finset.range b, 2 * ((n / 2).testBit j).toNat * 2 ^ j)
          = 2 * ∑ j ∈ Finset.range b, ((n / 2).testBit j).toNat * 2 ^ j by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring]
    have hn2 : n / 2 < 2 ^ b := by rw [pow_succ] at hn; omega
    rw [ih (n / 2) hn2]
    have h0 : (n.testBit 0).toNat = n % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [pow_zero, mul_one, h0]; omega

variable {F : Type*} [Field F]

/-! ## The power-substitution map ψ (the embedding φ on polynomials) -/

/-- The §12 power-substitution `ψ (i,j) = X i ^ (2^j)`, indexed by the product
`Fin m₁ × Fin b₁` of source coordinates and bit positions.  Substituting `ψ`
into a polynomial `R` over the product variables is precisely composing `R` with
the embedding `φ(x)_{(i,j)} = x_i^{2^j}`. -/
noncomputable def powerSubst (m₁ b₁ : ℕ) :
    Fin m₁ × Fin b₁ → MvPolynomial (Fin m₁) F :=
  fun v => X v.1 ^ (2 ^ (v.2 : ℕ))

@[simp]
theorem powerSubst_apply (m₁ b₁ : ℕ) (v : Fin m₁ × Fin b₁) :
    powerSubst (F := F) m₁ b₁ v = X v.1 ^ (2 ^ (v.2 : ℕ)) := rfl

/-- Each substituted polynomial `ψ (i,j) = X i^{2^j}` has total degree `≤ 2^{b₁-1}`
(it is `2^j` with `j < b₁`). -/
theorem powerSubst_totalDegree_le (m₁ b₁ : ℕ) (v : Fin m₁ × Fin b₁) :
    (powerSubst (F := F) m₁ b₁ v).totalDegree ≤ 2 ^ (b₁ - 1) := by
  rw [powerSubst, MvPolynomial.totalDegree_X_pow]
  exact Nat.pow_le_pow_right (by norm_num) (by have := v.2.2; omega)

/-! ## Decoding-degree preservation (`Q̃ ∘ φ` has bounded degree) -/

/-- **Generalized substitution degree bound.**  If every `σ i` has total degree
`≤ B`, then `aeval σ P` has total degree `≤ P.totalDegree · B`.  (Generalizes
`PCP.aeval_totalDegree_le`, which is the `B = 1` affine case.) -/
theorem aeval_totalDegree_mul_le {r : ℕ} {ι : Type*} (B : ℕ)
    (σ : ι → MvPolynomial (Fin r) F) (hσ : ∀ i, (σ i).totalDegree ≤ B)
    (P : MvPolynomial ι F) :
    (MvPolynomial.aeval σ P).totalDegree ≤ P.totalDegree * B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m' hm'
  have hterm :
      ((algebraMap F (MvPolynomial (Fin r) F)) (P.coeff m') *
          ∏ i ∈ m'.support, (σ i) ^ (m' i)).totalDegree ≤
        (∑ i ∈ m'.support, m' i) * B := by
    calc
      ((algebraMap F (MvPolynomial (Fin r) F)) (P.coeff m') *
          ∏ i ∈ m'.support, (σ i) ^ (m' i)).totalDegree
          ≤ ((algebraMap F (MvPolynomial (Fin r) F)) (P.coeff m')).totalDegree +
              (∏ i ∈ m'.support, (σ i) ^ (m' i)).totalDegree := totalDegree_mul _ _
      _ = (∏ i ∈ m'.support, (σ i) ^ (m' i)).totalDegree := by
            rw [MvPolynomial.algebraMap_eq, totalDegree_C]; omega
      _ ≤ ∑ i ∈ m'.support, ((σ i) ^ (m' i)).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ m'.support, m' i * B := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            calc ((σ i) ^ (m' i)).totalDegree ≤ (m' i) * (σ i).totalDegree :=
                  totalDegree_pow _ _
              _ ≤ (m' i) * B := Nat.mul_le_mul (le_refl _) (hσ i)
      _ = (∑ i ∈ m'.support, m' i) * B := by rw [Finset.sum_mul]
  refine hterm.trans ?_
  have := MvPolynomial.le_totalDegree (p := P) hm'
  apply Nat.mul_le_mul_right
  simpa [Finsupp.sum] using this

/-- **Decoding-degree preservation (§12).**  The power-substitution
pullback `aeval (powerSubst) Q̃` of a degree-`≤ d₂'` polynomial has total degree
`≤ d₂' · 2^{b₁-1}`. -/
theorem aeval_powerSubst_totalDegree_le {m₁ b₁ d₂' : ℕ}
    (Q : MvPolynomial (Fin (m₁ * b₁)) F)
    (hQ : (MvPolynomial.rename (finProdFinEquiv (m := m₁) (n := b₁)).symm Q).totalDegree ≤ d₂') :
    (MvPolynomial.aeval (powerSubst (F := F) m₁ b₁ ∘ (finProdFinEquiv).symm) Q).totalDegree
      ≤ d₂' * 2 ^ (b₁ - 1) := by
  rw [← MvPolynomial.aeval_rename]
  refine (aeval_totalDegree_mul_le (2 ^ (b₁ - 1)) _
    (fun v => powerSubst_totalDegree_le m₁ b₁ v) _).trans ?_
  exact Nat.mul_le_mul_right _ hQ

/-! ## The multilinear lift (`Q_φ`, encoding round-trip) -/

/-- The §12 multilinear lift of a single monomial `monomial s c`: replace
`∏_i X_i^{s_i}` by `c · ∏_i ∏_j X_{(i,j)}^{bit_j(s_i)}`, which is multilinear in
the product variables. -/
noncomputable def mliftMon {m₁ b₁ : ℕ} (s : Fin m₁ →₀ ℕ) (c : F) :
    MvPolynomial (Fin m₁ × Fin b₁) F :=
  C c * ∏ i : Fin m₁, ∏ j : Fin b₁, (X (i, j)) ^ (((s i).testBit j).toNat)

/-- The §12 multilinear lift `Q ↦ Q_φ`: lift each monomial of `Q`. -/
noncomputable def mlift {m₁ : ℕ} (b₁ : ℕ) (Q : MvPolynomial (Fin m₁) F) :
    MvPolynomial (Fin m₁ × Fin b₁) F :=
  ∑ s ∈ Q.support, mliftMon (b₁ := b₁) s (Q.coeff s)

/-- The power-substitution recovers a lifted monomial: `aeval ψ (mliftMon s c) =
monomial s c`, provided each exponent `s i < 2^{b₁}` (so its `b₁` binary digits
reconstruct it).  This is the per-monomial `Q ≡ Q_φ ∘ φ`. -/
theorem aeval_mliftMon {m₁ b₁ : ℕ} (s : Fin m₁ →₀ ℕ) (c : F) (hs : ∀ i, s i < 2 ^ b₁) :
    MvPolynomial.aeval (powerSubst (F := F) m₁ b₁) (mliftMon s c) = monomial s c := by
  unfold mliftMon
  rw [map_mul, map_prod, MvPolynomial.aeval_C]
  rw [show ∏ i : Fin m₁,
        (MvPolynomial.aeval (powerSubst (F := F) m₁ b₁))
          (∏ j : Fin b₁, (X (i, j)) ^ (((s i).testBit j).toNat))
        = ∏ i : Fin m₁, (X i : MvPolynomial (Fin m₁) F) ^ (s i) by
      apply Finset.prod_congr rfl; intro i _
      rw [map_prod]
      have hj : ∀ j : Fin b₁,
          (MvPolynomial.aeval (powerSubst (F := F) m₁ b₁))
              ((X (i, j) : MvPolynomial (Fin m₁ × Fin b₁) F) ^ (((s i).testBit j).toNat))
            = (X i : MvPolynomial (Fin m₁) F) ^ (((s i).testBit j).toNat * 2 ^ (j : ℕ)) := by
        intro j
        rw [map_pow, MvPolynomial.aeval_X, powerSubst_apply]
        simp [pow_mul, mul_comm]
      rw [Finset.prod_congr rfl (fun j _ => hj j), Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j => ((s i).testBit j).toNat * 2 ^ j) b₁]
      exact bit_reconstruct b₁ (s i) (hs i)]
  rw [MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype]; intro i; simp

/-- For each monomial exponent `s` in the support of `Q`, every coordinate
`s i ≤ Q.totalDegree`. -/
theorem support_coord_le_totalDegree {m₁ : ℕ} (Q : MvPolynomial (Fin m₁) F)
    {s : Fin m₁ →₀ ℕ} (hs : s ∈ Q.support) (i : Fin m₁) :
    s i ≤ Q.totalDegree := by
  have h1 : s i ≤ ∑ k ∈ s.support, s k := by
    by_cases hi : i ∈ s.support
    · exact Finset.single_le_sum (f := fun k => s k) (fun _ _ => Nat.zero_le _) hi
    · have h0 : s i = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hi
      simp [h0]
  refine h1.trans ?_
  have := MvPolynomial.le_totalDegree (p := Q) hs
  simpa [Finsupp.sum] using this

/-- **Encoding round-trip (§12, `Q ≡ Q_φ ∘ φ`).**  If every
monomial exponent of `Q` fits in `b₁` bits (`Q.totalDegree < 2^{b₁}`), then
substituting the embedding `φ` into the multilinear lift `mlift Q` recovers `Q`:
`aeval (powerSubst) (mlift Q) = Q`. -/
theorem aeval_powerSubst_mlift {m₁ b₁ : ℕ} (Q : MvPolynomial (Fin m₁) F)
    (hQ : Q.totalDegree < 2 ^ b₁) :
    MvPolynomial.aeval (powerSubst (F := F) m₁ b₁) (mlift b₁ Q) = Q := by
  unfold mlift
  rw [map_sum]
  rw [show (∑ s ∈ Q.support,
        MvPolynomial.aeval (powerSubst (F := F) m₁ b₁) (mliftMon s (Q.coeff s)))
      = ∑ s ∈ Q.support, monomial s (Q.coeff s) by
    apply Finset.sum_congr rfl
    intro s hs
    exact aeval_mliftMon s (Q.coeff s)
      (fun i => lt_of_le_of_lt (support_coord_le_totalDegree Q hs i) hQ)]
  exact (MvPolynomial.as_sum Q).symm

/-- The multilinear lift of a single monomial has total degree `≤ m₁ · b₁`
(each of the `m₁ · b₁` product variables appears to power `≤ 1`). -/
theorem mliftMon_totalDegree_le {m₁ b₁ : ℕ} (s : Fin m₁ →₀ ℕ) (c : F) :
    (mliftMon (b₁ := b₁) s c).totalDegree ≤ m₁ * b₁ := by
  unfold mliftMon
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have inner : ∀ i : Fin m₁,
      (∏ j : Fin b₁,
          (X (i, j) : MvPolynomial (Fin m₁ × Fin b₁) F) ^ (((s i).testBit j).toNat)).totalDegree
        ≤ b₁ := by
    intro i
    refine (totalDegree_finsetProd _ _).trans ?_
    have h1 : ∀ j : Fin b₁,
        (X (i, j) ^ ((s i).testBit (j : ℕ)).toNat
          : MvPolynomial (Fin m₁ × Fin b₁) F).totalDegree ≤ 1 := by
      intro j
      refine (totalDegree_pow _ _).trans ?_
      rw [totalDegree_X]
      have := Bool.toNat_le ((s i).testBit (j : ℕ)); omega
    refine (Finset.sum_le_sum (fun j _ => h1 j)).trans ?_
    simp
  refine (Finset.sum_le_sum (fun i _ => inner i)).trans ?_
  simp [Finset.sum_const]

/-- **Multilinearity of the lift (§12, `Q_φ ∈ 𝒟₂,enc`).**  `mlift Q` has total
degree `≤ m₁ · b₁ = m₂`, the encoding degree of `𝒟₂`. -/
theorem mlift_totalDegree_le {m₁ b₁ : ℕ} (Q : MvPolynomial (Fin m₁) F) :
    (mlift b₁ Q).totalDegree ≤ m₁ * b₁ := by
  unfold mlift
  exact totalDegree_finsetSum_le (fun s _ => mliftMon_totalDegree_le s (Q.coeff s))

end PowerReduction
end
end PCP.MRTwoQuery
