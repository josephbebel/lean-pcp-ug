import PCP.HPS.Basic

/-!
# Gap amplification for `QS_p` via an ε-biased set (HPS-93, Theorem 4.1)

This file formalizes the gap-amplification step in §4 ("Impossibility of good
approximation") of

> J. Håstad, S. Phillips, S. Safra,
> *A well-characterized approximation problem*,
> Information Processing Letters.

The argument (Theorem 4.1) takes an instance of the *exact* `QS_p` problem,
i.e. a system `Q₁,…,Q_s` of degree-`≤2` no-square equations, together with a set
`A ⊆ GF[p]^s` of small bias (an ε-biased / almost-`k`-wise-independent set, whose
existence is supplied by the constructions of Naor–Naor and
Alon–Goldreich–Håstad–Peralta), and forms the combined system whose
equations are the `|A|` linear combinations

  `∑_{j=1}^s aⱼ · Qⱼ(x) = 0`,  one for each `a ∈ A`.

The gap is:

* **Completeness.** If the assignment `x` satisfies *all* of `Q₁,…,Q_s`, then it
  satisfies *all* combined equations (each is a combination of zeros).

* **Soundness.** If `x` does *not* satisfy all of `Q₁,…,Q_s` — equivalently the
  value vector `t x := (eval x Qⱼ)ⱼ` is nonzero — then `x` satisfies at most a
  `(1/p + ε)`-fraction of the combined equations, *directly* from the small-bias
  property applied to `t x`.

## Implementation notes

The paper's combined equations `∑ⱼ aⱼ Qⱼ = 0` are degree-`≤2` no-square
polynomials over the *same* variables `x`.  We record this structural fact in
`combinedPoly_totalDegree_le` and `combinedPoly_degreeOf_le`.  However the
`QuadEq` structure of `PCP.HPS.Basic` additionally carries a *nonconstant*
invariant (`1 ≤ totalDegree`), which a linear combination may legitimately
violate (e.g. the combination indexed by the zero vector `a = 0` is the zero
polynomial).  Instead of imposing that invariant, we model the combined system as a
*raw* indexed family of `MvPolynomial (Fin n) (ZMod p)` together with the obvious
`eval = 0` satisfaction predicate.  This matches the paper: the combined system in
the paper is exactly such a family of polynomials, the satisfaction relation is
`∑ⱼ aⱼ Qⱼ(x) = 0`, and the completeness/soundness conclusions are stated about
*all* `|A|` equations, including degenerate ones. A degenerate `0 = 0` equation
is satisfied by every assignment; this only helps completeness, and the soundness
bound already counts it, since `bias` bounds (for each nonzero `t`) the fraction
of all `a ∈ A`, the zero vector included.
-/

namespace PCP.HPS

open scoped BigOperators
open MvPolynomial

noncomputable section

/-- An **ε-biased set** in `GF[p]^s` (an almost-`k`-wise-independent set, as constructed by
Naor–Naor and Alon–Goldreich–Håstad–Peralta). It is a nonempty finite set `A` of vectors in
`(Fin s → ZMod p)` with the *small-bias* property: for every nonzero linear functional `t`, the
fraction of `a ∈ A` lying in the hyperplane `∑ⱼ aⱼ tⱼ = 0` is at most `1/p + ε`.

The gap-amplification theorem takes a `BiasedSet` as input, as the paper does ("suppose we
have a set `A` … which has the property that …"). Concrete instances are constructed in
`PCP.HPS.BiasedSet` (`vandermondeBiasedSet`, `fullBiasedSet`). -/
structure BiasedSet (p s : ℕ) (ε : ℝ) where
  /-- The set of vectors. -/
  A : Finset (Fin s → ZMod p)
  /-- The set is nonempty (the paper's `A` is an explicit nonempty set). -/
  Anonempty : A.Nonempty
  /-- Small-bias property: for every nonzero `t`, at most a `1/p + ε` fraction of
  the vectors `a ∈ A` satisfy `∑ⱼ aⱼ tⱼ = 0`. -/
  bias : ∀ t : Fin s → ZMod p, t ≠ 0 →
    ((A.filter (fun a => ∑ j, a j * t j = 0)).card : ℝ)
      ≤ (1 / p + ε) * A.card

namespace BiasedSet

variable {p s : ℕ} {ε : ℝ}

theorem card_pos (B : BiasedSet p s ε) : 0 < B.A.card :=
  Finset.card_pos.mpr B.Anonempty

end BiasedSet

namespace QSystem

variable {p n s : ℕ}

/-- The **value vector** of an assignment `a` under the exact system `Q`: its
`j`-th entry is `eval a Qⱼ`.  The exact system is satisfied by `a` iff this
vector is `0`. -/
def valueVec (Q : QSystem p n s) (a : Fin n → ZMod p) : Fin s → ZMod p :=
  fun j => MvPolynomial.eval a (Q.eqs j).poly

/-- `a` fully satisfies `Q` iff its value vector is the zero vector. -/
theorem fullySat_iff_valueVec_eq_zero (Q : QSystem p n s) (a : Fin n → ZMod p) :
    Q.fullySat a ↔ Q.valueVec a = 0 := by
  unfold fullySat valueVec QuadEq.sat
  constructor
  · intro h; funext j; exact h j
  · intro h j; exact congrFun h j

/-- The **combined polynomial** for a coefficient vector `c ∈ GF[p]^s`:
`∑ⱼ cⱼ · Qⱼ`.  This is the left-hand side of one combined equation. -/
def combinedPoly (Q : QSystem p n s) (c : Fin s → ZMod p) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∑ j, c j • (Q.eqs j).poly

/-- Evaluating the combined polynomial at `a` gives the linear form
`∑ⱼ cⱼ · (value of Qⱼ at a)`.  This links the combined equations to the small-bias property. -/
theorem eval_combinedPoly (Q : QSystem p n s) (c : Fin s → ZMod p)
    (a : Fin n → ZMod p) :
    MvPolynomial.eval a (Q.combinedPoly c) = ∑ j, c j * Q.valueVec a j := by
  unfold combinedPoly valueVec
  rw [MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [MvPolynomial.smul_eval]

/-- The combined polynomial is degree `≤ 2` (a linear combination of degree-`≤2`
polynomials).  This is the degree condition of a `QS_p` instance. -/
theorem combinedPoly_totalDegree_le (Q : QSystem p n s) (c : Fin s → ZMod p) :
    (Q.combinedPoly c).totalDegree ≤ 2 := by
  unfold combinedPoly
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le ?_
  intro j _
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  exact (Q.eqs j).deg_le

/-- The combined polynomial has no square monomials: every variable occurs to
degree `≤ 1` (a linear combination preserves the no-square restriction). -/
theorem combinedPoly_degreeOf_le (Q : QSystem p n s) (c : Fin s → ZMod p)
    (i : Fin n) : (Q.combinedPoly c).degreeOf i ≤ 1 := by
  unfold combinedPoly
  refine le_trans (MvPolynomial.degreeOf_sum_le i _ _) ?_
  refine Finset.sup_le ?_
  intro j _
  have hsmul : c j • (Q.eqs j).poly = MvPolynomial.C (c j) * (Q.eqs j).poly := by
    rw [MvPolynomial.smul_eq_C_mul]
  rw [hsmul]
  refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
  have hC : (MvPolynomial.C (c j) : MvPolynomial (Fin n) (ZMod p)).degreeOf i = 0 := by
    simp [MvPolynomial.degreeOf_C]
  rw [hC, zero_add]
  exact (Q.eqs j).noSquares i

/-- An assignment `a` *satisfies the combined equation* indexed by `c` when the
combined polynomial vanishes at `a`. -/
def combinedSat (Q : QSystem p n s) (c : Fin s → ZMod p) (a : Fin n → ZMod p) :
    Prop :=
  MvPolynomial.eval a (Q.combinedPoly c) = 0

instance (Q : QSystem p n s) (c : Fin s → ZMod p) (a : Fin n → ZMod p) :
    Decidable (Q.combinedSat c a) := by
  unfold combinedSat; infer_instance

/-- `a` satisfies the combined equation indexed by `c` iff `∑ⱼ cⱼ · (t a)ⱼ = 0`,
where `t a` is the value vector — the precise hyperplane condition of the
small-bias property. -/
theorem combinedSat_iff (Q : QSystem p n s) (c : Fin s → ZMod p)
    (a : Fin n → ZMod p) :
    Q.combinedSat c a ↔ ∑ j, c j * Q.valueVec a j = 0 := by
  unfold combinedSat
  rw [eval_combinedPoly]

/-- The **fraction of combined equations satisfied** by `a`, where the combined
equations are indexed by the vectors of the ε-biased set `B.A`. -/
def combinedSatFrac {ε : ℝ} (Q : QSystem p n s) (B : BiasedSet p s ε)
    (a : Fin n → ZMod p) : ℝ :=
  ((B.A.filter (fun c => Q.combinedSat c a)).card : ℝ) / (B.A.card : ℝ)

/-! ### Theorem 4.1: completeness and soundness of the combined system -/

/-- **Completeness (Theorem 4.1).**  If `a` fully satisfies the exact system `Q`,
then it satisfies every combined equation: each combined polynomial evaluates to
a linear combination of zeros, hence to `0`. -/
theorem combinedSat_of_fullySat {ε : ℝ} (Q : QSystem p n s) (B : BiasedSet p s ε)
    (a : Fin n → ZMod p) (ha : Q.fullySat a) :
    ∀ c ∈ B.A, Q.combinedSat c a := by
  have hval : Q.valueVec a = 0 := (Q.fullySat_iff_valueVec_eq_zero a).mp ha
  intro c _
  rw [combinedSat_iff]
  refine Finset.sum_eq_zero ?_
  intro j _
  rw [show Q.valueVec a j = 0 from congrFun hval j, mul_zero]

/-- **Completeness, fraction form.**  If `a` fully satisfies `Q`, then it
satisfies the *whole* combined system: `combinedSatFrac = 1`. -/
theorem combinedSatFrac_eq_one_of_fullySat {ε : ℝ} (Q : QSystem p n s)
    (B : BiasedSet p s ε) (a : Fin n → ZMod p) (ha : Q.fullySat a) :
    Q.combinedSatFrac B a = 1 := by
  unfold combinedSatFrac
  have hfilter : B.A.filter (fun c => Q.combinedSat c a) = B.A :=
    Finset.filter_true_of_mem (Q.combinedSat_of_fullySat B a ha)
  rw [hfilter]
  have hpos : (B.A.card : ℝ) ≠ 0 := by
    exact_mod_cast (B.card_pos).ne'
  field_simp

/-- **Soundness (Theorem 4.1).**  If `a` does *not* fully satisfy `Q` (so its
value vector is nonzero), then the number of combined equations it satisfies is
at most `(1/p + ε) · |A|`.  This is a *direct* application of the small-bias
property `B.bias` to the value vector `t a`. -/
theorem card_combinedSat_le_of_not_fullySat {ε : ℝ} (Q : QSystem p n s)
    (B : BiasedSet p s ε) (a : Fin n → ZMod p) (ha : ¬ Q.fullySat a) :
    ((B.A.filter (fun c => Q.combinedSat c a)).card : ℝ)
      ≤ (1 / p + ε) * B.A.card := by
  have ht_ne : Q.valueVec a ≠ 0 := by
    intro h; exact ha ((Q.fullySat_iff_valueVec_eq_zero a).mpr h)
  -- the combined-satisfaction filter equals the hyperplane filter of `B.bias`
  have hfilter :
      B.A.filter (fun c => Q.combinedSat c a)
        = B.A.filter (fun c => ∑ j, c j * Q.valueVec a j = 0) := by
    apply Finset.filter_congr
    intro c _
    simp only [combinedSat_iff]
  rw [hfilter]
  exact B.bias (Q.valueVec a) ht_ne

/-- **Soundness, fraction form (Theorem 4.1).**  If `a` does not fully satisfy
`Q`, it satisfies at most a `(1/p + ε)`-fraction of the combined equations. -/
theorem combinedSatFrac_le_of_not_fullySat {ε : ℝ} (Q : QSystem p n s)
    (B : BiasedSet p s ε) (a : Fin n → ZMod p) (ha : ¬ Q.fullySat a) :
    Q.combinedSatFrac B a ≤ 1 / p + ε := by
  unfold combinedSatFrac
  have hpos : (0 : ℝ) < (B.A.card : ℝ) := by exact_mod_cast B.card_pos
  rw [div_le_iff₀ hpos]
  exact Q.card_combinedSat_le_of_not_fullySat B a ha

end QSystem

end

end PCP.HPS
