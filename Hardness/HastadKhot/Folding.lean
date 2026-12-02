import PCP.Hastad.Fourier

/-!
# Folding and conditioning of long-code tables

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*, §2.3.

The verifier cannot force a prover to write down an honest long code, but it *can* force two
structural properties by choosing how it reads the table:

* *folding over true*: `A(f) = −A(−f)`, obtained by picking one representative of each pair
  `{f, −f}` and negating when the other is wanted;
* *conditioning upon `h`*: `A(f) = A(f ∧ h)`, obtained by always reading `A(f ∧ h)`.

Both restrict the Fourier support, and the soundness analysis uses those restrictions.  This file
proves the paper's conditioning lemma (a conditioned table has nonzero Fourier coefficients only on
sets where `h` is true, `Conditioned.true_of_fhat_ne_zero`), and restates two lemmas of §2.3 that
are proved in `PCP.Hastad.Fourier` for the same Boolean long-code model: a folded table has
Fourier support on odd sets only (`folded_fhat_eq_zero_of_even`), and a nonempty character has
mean zero (`avg_chi_eq_zero_of_nonempty`).

## Encoding

A table is `A : BoolCube α → Bool`, characters are indexed by `Finset α`, and the paper's
`{−1, 1}` values are `Boolean.Cube.sgn`: `sgn true = −1`, `sgn false = 1`.  So Håstad's "`h(x)` is
true" is `h x = true`, and the pointwise `∧` on `{−1, 1}` (where `−1` is *true*) is Boolean `&&`.

Taking `α := BoolCube U` recovers the paper's setting exactly: tables are indexed by functions
`{−1,1}^U → {−1,1}` and characters by subsets `β ⊆ {−1,1}^U`.
-/

namespace Hardness.HastadKhot

open PCP
open scoped BigOperators

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Flipping one coordinate -/

/-- Flip a single coordinate of a cube point. -/
def flipAt (a : α) (x : BoolCube α) : BoolCube α := Function.update x a (!x a)

omit [Fintype α] in
@[simp]
theorem flipAt_self (a : α) (x : BoolCube α) : flipAt a x a = !x a := by
  simp [flipAt]

omit [Fintype α] in
@[simp]
theorem flipAt_of_ne {a b : α} (hab : b ≠ a) (x : BoolCube α) : flipAt a x b = x b := by
  simp [flipAt, hab]

omit [Fintype α] in
theorem flipAt_involutive (a : α) : Function.Involutive (flipAt (α := α) a) := by
  intro x
  funext b
  by_cases hb : b = a
  · subst hb
    simp [flipAt]
  · simp [flipAt_of_ne hb]

/-- Flipping one coordinate is an involutive bijection of the cube. -/
def flipAtEquiv (a : α) : BoolCube α ≃ BoolCube α :=
  (flipAt_involutive a).toPerm

omit [Fintype α] in
@[simp]
theorem flipAtEquiv_apply (a : α) (x : BoolCube α) : flipAtEquiv a x = flipAt a x := rfl

/-- Summing over the cube is invariant under flipping a coordinate. -/
theorem sum_comp_flipAt (a : α) (g : BoolCube α → ℝ) :
    (∑ x : BoolCube α, g (flipAt a x)) = ∑ x : BoolCube α, g x :=
  Fintype.sum_equiv (flipAtEquiv a) _ _ (fun _ => rfl)

omit [Fintype α] in
/-- **A character flips sign when a coordinate inside its set is flipped.** -/
theorem chi_flipAt_of_mem {S : Finset α} {a : α} (haS : a ∈ S) (x : BoolCube α) :
    Boolean.Cube.χ S (flipAt a x) = - Boolean.Cube.χ S x := by
  classical
  have hsplit : ∀ y : BoolCube α,
      Boolean.Cube.χ S y = Boolean.Cube.sgn (y a) * ∏ i ∈ S.erase a, Boolean.Cube.sgn (y i) := by
    intro y
    unfold Boolean.Cube.χ
    exact (Finset.mul_prod_erase S (fun i => Boolean.Cube.sgn (y i)) haS).symm
  have herase : (∏ i ∈ S.erase a, Boolean.Cube.sgn (flipAt a x i)) =
      ∏ i ∈ S.erase a, Boolean.Cube.sgn (x i) := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    rw [flipAt_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hsplit (flipAt a x), hsplit x, herase, flipAt_self]
  cases hxa : x a <;> simp

/-! ## Conditioning -/

/-- **`A` is conditioned upon `h`** (Håstad–Khot §2.3): reading the table at `f` is the same
as reading it at `f ∧ h`.  In the Boolean encoding the paper's `∧` on `{−1,1}` — where `−1` is
*true* — is `&&`. -/
def Conditioned (A : BoolCube α → Bool) (h : BoolCube α) : Prop :=
  ∀ f : BoolCube α, A f = A (fun a => f a && h a)

omit [Fintype α] in
/-- Conditioning makes the table blind to any coordinate on which `h` is false. -/
theorem Conditioned.eq_flipAt {A : BoolCube α → Bool} {h : BoolCube α}
    (hcond : Conditioned A h) {a : α} (hha : h a = false) (f : BoolCube α) :
    A (flipAt a f) = A f := by
  classical
  have hmask : (fun b => flipAt a f b && h b) = fun b => f b && h b := by
    funext b
    by_cases hb : b = a
    · subst hb
      simp [hha]
    · rw [flipAt_of_ne hb]
  rw [hcond (flipAt a f), hcond f, hmask]

/-- **The conditioning lemma of Håstad–Khot §2.3.**

If `A` is conditioned upon `h`, then every Fourier set with a nonzero coefficient consists of
points at which `h` is true.

Stated contrapositively: a set containing a point where `h` is false has zero coefficient.  The
proof pairs `f` with `f` flipped at that point: conditioning cannot see the flip, but the
character changes sign, so the two contributions cancel. -/
theorem conditioned_fhat_eq_zero_of_false {A : BoolCube α → Bool} {h : BoolCube α}
    (hcond : Conditioned A h) {S : Finset α} {a : α} (haS : a ∈ S) (hha : h a = false) :
    Boolean.Cube.fhat (BoolCube.signEval A) S = 0 := by
  classical
  set g : BoolCube α → ℝ := fun x => BoolCube.signEval A x * Boolean.Cube.χ S x with hg
  have hpoint : ∀ x : BoolCube α, g (flipAt a x) = -g x := by
    intro x
    have hA : BoolCube.signEval A (flipAt a x) = BoolCube.signEval A x := by
      unfold BoolCube.signEval
      rw [hcond.eq_flipAt hha x]
    rw [hg]
    simp only []
    rw [hA, chi_flipAt_of_mem haS x]
    ring
  have hsum : (∑ x : BoolCube α, g x) = -∑ x : BoolCube α, g x := by
    calc
      (∑ x : BoolCube α, g x) = ∑ x : BoolCube α, g (flipAt a x) :=
        (sum_comp_flipAt a g).symm
      _ = ∑ x : BoolCube α, -g x := Finset.sum_congr rfl fun x _ => hpoint x
      _ = -∑ x : BoolCube α, g x := by rw [Finset.sum_neg_distrib]
  have hzero : (∑ x : BoolCube α, g x) = 0 := by linarith
  unfold Boolean.Cube.fhat Boolean.Cube.ip Boolean.Cube.avg
  change (1 : ℝ) / Fintype.card (BoolCube α) * (∑ x : BoolCube α, g x) = 0
  rw [hzero, mul_zero]

/-- **The conditioning lemma in the paper's direction**: a nonzero Fourier coefficient forces `h`
to be true throughout the set. -/
theorem Conditioned.true_of_fhat_ne_zero {A : BoolCube α → Bool} {h : BoolCube α}
    (hcond : Conditioned A h) {S : Finset α}
    (hS : Boolean.Cube.fhat (BoolCube.signEval A) S ≠ 0) :
    ∀ a ∈ S, h a = true := by
  intro a haS
  by_contra hne
  exact hS (conditioned_fhat_eq_zero_of_false hcond haS (by simpa using hne))

/-! ## Folded tables and the mean of a character

These two lemmas of Håstad–Khot §2.3 are proved in `PCP.Hastad.Fourier` for this Boolean long-code
model; they are restated here. -/

/-- **The folding lemma of Håstad–Khot §2.3.**  A table folded over true has Fourier support on
odd-sized sets only; in particular the empty set has coefficient zero.

This is `PCP.Hastad.Fourier.folded_fhat_eq_zero_of_even`. -/
theorem folded_fhat_eq_zero_of_even {A : BoolCube α → Bool} (hA : BoolCube.Folded A)
    {S : Finset α} (hS : Even S.card) :
    Boolean.Cube.fhat (BoolCube.signEval A) S = 0 :=
  PCP.Hastad.Fourier.folded_fhat_eq_zero_of_even hA hS

/-- Folding kills the empty Fourier coefficient. -/
theorem folded_fhat_empty_eq_zero {A : BoolCube α → Bool} (hA : BoolCube.Folded A) :
    Boolean.Cube.fhat (BoolCube.signEval A) (∅ : Finset α) = 0 :=
  PCP.Hastad.Fourier.folded_fhat_empty_eq_zero hA

/-- **Håstad–Khot §2.3: a nonempty character has mean zero**, `E_f[χ_β(f)] = 0` for `β ≠ ∅`.

This is `PCP.Hastad.Fourier.cube_avg_chi_eq_zero_of_nonempty`, the orthogonality relation
`⟨χ_∅, χ_β⟩ = 0` read as an expectation; the soundness analysis uses it to make cross terms
vanish. -/
theorem avg_chi_eq_zero_of_nonempty {S : Finset α} (hS : S.Nonempty) :
    Boolean.Cube.avg (ι := α) (fun x : BoolCube α => Boolean.Cube.χ S x) = 0 :=
  PCP.Hastad.Fourier.cube_avg_chi_eq_zero_of_nonempty S hS

/-- The complementary case: the empty character is constantly `1`, so it averages to `1`. -/
theorem avg_chi_empty : Boolean.Cube.avg (ι := α) (fun x : BoolCube α => Boolean.Cube.χ (∅ : Finset α) x) = 1 := by
  have hchi : (fun x : BoolCube α => Boolean.Cube.χ (∅ : Finset α) x) = fun _ => (1 : ℝ) := by
    funext x
    simp [Boolean.Cube.χ]
  rw [hchi]
  simp [Boolean.Cube.avg, Finset.card_univ]

end

end Hardness.HastadKhot
