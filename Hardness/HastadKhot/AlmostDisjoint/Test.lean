import Hardness.HastadKhot.AlmostDisjoint.Decoding
import Hardness.HastadKhot.AlmostDisjoint.Fourier
import Hardness.HastadKhot.AlmostDisjoint.Factor

/-!
# The almost disjoint sets PCP — Håstad–Khot §3.2.1 and Theorem 3.3

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2.1.

The `k`-iterated **almost disjoint sets PCP** runs the basic test of §3 on the `k²` triples

`Z₀ = {(i, j, l) : i + j + l ≡ 0 (mod k)}`.

"The key property of this set of triples is that any two different triples have at most one
coordinate in common" — `Z0_almost_disjoint` below — which is what lets the paper fix all but one
`f`, one `f'` and one `(W, g, g')` and be left with a *single* basic-test expression.

(The paper indexes `i, j, l` by `{1, …, k}`; `Fin k` indexes by `{0, …, k−1}`.  The resulting
triple set is a translate of the paper's, so it has the same cardinality and the same
almost-disjointness property, and the test is the same up to renaming the query functions.)

This file proves:

* `card_Z0` — there are exactly `k²` triples, so the test reads `4k + k²` bits;
* `Z0_almost_disjoint` — the almost-disjointness property;
* `almostDisjoint_complete` — **perfect completeness**;
* `almostDisjoint_sound` / `almostDisjoint_gap` — **Theorem 3.3**: soundness `2^{-k²} + ε` for all
  large `u`.

The soundness derivation has four parts:

* the paper's two opening moves for a single term `Π_S` — fixing `f_i (i ≠ k)`, `f'_j (j ≠ k)` and
  `(W_l, g_l, g'_l) (l ≠ k)` so as not to decrease the conditional expectation, and the resulting
  factorisation of `Π_S` into `Acc(k,k,k)` and three products — are `exists_derived_factors`
  below, a two-line consequence of `exists_iter_factors` (in
  `Hardness.HastadKhot.AlmostDisjoint.Factor`); the only combinatorial input is `Z0_class_of_ne`;
* the Fourier chain proper — the expansion into four terms `B(h) A'(f) A''(f') C(g,g')`, their
  Fourier expansions and the two Cauchy–Schwarz steps — is
  `Hardness.HastadKhot.AlmostDisjoint.Fourier`, over the two-variable cube on which the coupled
  table `C(g,g')` lives;
* the Jensen step and the derived left table are here (`sq_le_of_abs_le_weighted`, `derivedTable`),
  which is what makes `exists_derived_left_table_TS_sq_le` a theorem;
* everything *after* the chain — the `S_δ` truncation, Håstad's Lemma 6.9, and the Fourier decoding
  that produces a strategy — is `Hardness.HastadKhot.AlmostDisjoint.Decoding`; so
  `exists_strategy_TS_pow` is a two-line consequence.
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators

noncomputable section

/-! ## The triple set `Z₀` -/

/-- If `a` and `b` are both `< k` and `a + s ≡ b + s ≡ 0 (mod k)` then `a = b`. -/
theorem eq_of_dvd_add {k a b s : ℕ} (ha : a < k) (hb : b < k)
    (h1 : k ∣ a + s) (h2 : k ∣ b + s) : a = b := by
  have key : ∀ p q : ℕ, p < k → k ∣ p + s → k ∣ q + s → p ≤ q := by
    intro p q hp hp1 hq1
    by_contra hcon
    push Not at hcon
    have hd : k ∣ (p + s) - (q + s) := Nat.dvd_sub hp1 hq1
    have he : (p + s) - (q + s) = p - q := by omega
    rw [he] at hd
    have hz : p - q = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  exact le_antisymm (key a b ha h1 h2) (key b a hb h2 h1)

/-- The unique `l` completing `(i, j)` to a triple of `Z₀`. -/
def thirdIdx {k : ℕ} (i j : Fin k) : Fin k :=
  ⟨(k - (i.val + j.val) % k) % k,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact absurd i.isLt (by omega)))⟩

theorem thirdIdx_val {k : ℕ} (i j : Fin k) :
    (thirdIdx i j).val = (k - (i.val + j.val) % k) % k := rfl

theorem thirdIdx_spec {k : ℕ} (i j : Fin k) :
    (i.val + j.val + (thirdIdx i j).val) % k = 0 := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact absurd i.isLt (by omega))
  have hr : (i.val + j.val) % k < k := Nat.mod_lt _ hk
  rw [thirdIdx_val, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl k)]
  rcases Nat.eq_zero_or_pos ((i.val + j.val) % k) with h0 | h0
  · rw [h0, Nat.sub_zero, Nat.mod_self]
    simp
  · rw [Nat.mod_eq_of_lt (by omega : k - (i.val + j.val) % k < k)]
    rw [show (i.val + j.val) % k + (k - (i.val + j.val) % k) = k by omega, Nat.mod_self]

/-- `Z₀` really is a graph over the first two coordinates. -/
theorem eq_thirdIdx_of {k : ℕ} {i j l : Fin k} (h : (i.val + j.val + l.val) % k = 0) :
    l = thirdIdx i j := by
  have h1 : k ∣ l.val + (i.val + j.val) := by
    refine Nat.dvd_iff_mod_eq_zero.mpr ?_
    rw [show l.val + (i.val + j.val) = i.val + j.val + l.val by ring]
    exact h
  have h2 : k ∣ (thirdIdx i j).val + (i.val + j.val) := by
    refine Nat.dvd_iff_mod_eq_zero.mpr ?_
    rw [show (thirdIdx i j).val + (i.val + j.val) = i.val + j.val + (thirdIdx i j).val by ring]
    exact thirdIdx_spec i j
  exact Fin.ext (eq_of_dvd_add l.isLt (thirdIdx i j).isLt h1 h2)

/-- **The triple set of the almost disjoint sets PCP**: `{(i,j,l) : i + j + l ≡ 0 (mod k)}`. -/
def Z0 (k : ℕ) : Finset (Fin k × Fin k × Fin k) :=
  Finset.univ.filter (fun t => (t.1.val + t.2.1.val + t.2.2.val) % k = 0)

theorem mem_Z0 {k : ℕ} {t : Fin k × Fin k × Fin k} :
    t ∈ Z0 k ↔ (t.1.val + t.2.1.val + t.2.2.val) % k = 0 := by
  simp [Z0]

/-- **The test reads `4k + k²` bits**: there are exactly `k²` triples. -/
theorem card_Z0 (k : ℕ) : (Z0 k).card = k * k := by
  classical
  have hbij : (Finset.univ : Finset (Fin k × Fin k)).card = (Z0 k).card := by
    refine Finset.card_bij (fun ij _ => (ij.1, ij.2, thirdIdx ij.1 ij.2)) ?_ ?_ ?_
    · intro ij _
      exact mem_Z0.mpr (thirdIdx_spec ij.1 ij.2)
    · intro ij _ ij' _ heq
      have h1 : ij.1 = ij'.1 := congrArg (fun t => t.1) heq
      have h2 : ij.2 = ij'.2 := congrArg (fun t => t.2.1) heq
      exact Prod.ext h1 h2
    · intro t ht
      refine ⟨(t.1, t.2.1), Finset.mem_univ _, ?_⟩
      have := eq_thirdIdx_of (mem_Z0.mp ht)
      rw [← this]
  rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- **The key property of `Z₀`** (Håstad–Khot §3.2): *any two different triples have at most one
coordinate in common*.  Equivalently: two triples of `Z₀` agreeing in two coordinates are equal,
since the third coordinate is determined modulo `k` by the other two. -/
theorem Z0_eq_of_two_coords {k : ℕ} {t t' : Fin k × Fin k × Fin k}
    (ht : t ∈ Z0 k) (ht' : t' ∈ Z0 k)
    (h : (t.1 = t'.1 ∧ t.2.1 = t'.2.1) ∨ (t.1 = t'.1 ∧ t.2.2 = t'.2.2) ∨
      (t.2.1 = t'.2.1 ∧ t.2.2 = t'.2.2)) : t = t' := by
  obtain ⟨i, j, l⟩ := t
  obtain ⟨i', j', l'⟩ := t'
  have hd : k ∣ i.val + j.val + l.val := Nat.dvd_iff_mod_eq_zero.mpr (mem_Z0.mp ht)
  have hd' : k ∣ i'.val + j'.val + l'.val := Nat.dvd_iff_mod_eq_zero.mpr (mem_Z0.mp ht')
  rcases h with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · simp only at h1 h2
    subst h1; subst h2
    have e : l = l' := Fin.ext (eq_of_dvd_add l.isLt l'.isLt
      (by rw [show l.val + (i.val + j.val) = i.val + j.val + l.val by ring]; exact hd)
      (by rw [show l'.val + (i.val + j.val) = i.val + j.val + l'.val by ring]; exact hd'))
    rw [e]
  · simp only at h1 h3
    subst h1; subst h3
    have e : j = j' := Fin.ext (eq_of_dvd_add j.isLt j'.isLt
      (by rw [show j.val + (i.val + l.val) = i.val + j.val + l.val by ring]; exact hd)
      (by rw [show j'.val + (i.val + l.val) = i.val + j'.val + l.val by ring]; exact hd'))
    rw [e]
  · simp only at h2 h3
    subst h2; subst h3
    have e : i = i' := Fin.ext (eq_of_dvd_add i.isLt i'.isLt
      (by rw [show i.val + (j.val + l.val) = i.val + j.val + l.val by ring]; exact hd)
      (by rw [show i'.val + (j.val + l.val) = i'.val + j.val + l.val by ring]; exact hd'))
    rw [e]

/-- The contrapositive reading of `Z0_eq_of_two_coords`: distinct triples of `Z₀` share **at most
one** coordinate. -/
theorem Z0_almost_disjoint {k : ℕ} {t t' : Fin k × Fin k × Fin k}
    (ht : t ∈ Z0 k) (ht' : t' ∈ Z0 k) (hne : t ≠ t') :
    ¬ (t.1 = t'.1 ∧ t.2.1 = t'.2.1) ∧ ¬ (t.1 = t'.1 ∧ t.2.2 = t'.2.2) ∧
      ¬ (t.2.1 = t'.2.1 ∧ t.2.2 = t'.2.2) :=
  ⟨fun h => hne (Z0_eq_of_two_coords ht ht' (Or.inl h)),
   fun h => hne (Z0_eq_of_two_coords ht ht' (Or.inr (Or.inl h))),
   fun h => hne (Z0_eq_of_two_coords ht ht' (Or.inr (Or.inr h)))⟩

/-- **The combinatorial content of the factorisation of `Π_S`.**  Relative to a fixed triple
`t₀ ∈ Z₀`, every other triple of `Z₀` falls into exactly one of four classes: it shares `t₀`'s first
coordinate only, its second only, its third only, or none of them.  In the paper's notation, once
`f_i` for `i ≠ i₀`, `f'_j` for `j ≠ j₀` and `(W_l, g_l, g'_l)` for `l ≠ l₀` are fixed, the factors
of the first class depend only on `f_{i₀}`, those of the second only on `f'_{j₀}`, those of the
third only on `(g_{l₀}, g'_{l₀})`, and those of the fourth are constants — which is exactly the
factorisation `Π_S = Acc(k,k,k) · A⁽¹⁾(f_k) · A⁽²⁾(f'_k) · B⁽¹⁾(g_k, g'_k)`. -/
theorem Z0_class_of_ne {k : ℕ} {t t₀ : Fin k × Fin k × Fin k}
    (ht : t ∈ Z0 k) (ht₀ : t₀ ∈ Z0 k) (hne : t ≠ t₀) :
    (t.1 = t₀.1 ∧ t.2.1 ≠ t₀.2.1 ∧ t.2.2 ≠ t₀.2.2) ∨
    (t.2.1 = t₀.2.1 ∧ t.1 ≠ t₀.1 ∧ t.2.2 ≠ t₀.2.2) ∨
    (t.2.2 = t₀.2.2 ∧ t.1 ≠ t₀.1 ∧ t.2.1 ≠ t₀.2.1) ∨
    (t.1 ≠ t₀.1 ∧ t.2.1 ≠ t₀.2.1 ∧ t.2.2 ≠ t₀.2.2) := by
  obtain ⟨h12, h13, h23⟩ := Z0_almost_disjoint ht ht₀ hne
  tauto

/-! ## Perfect completeness -/

section Complete

variable {Var : Type*} [Fintype Var] [DecidableEq Var]

/-- The coordinatewise honest strategy wins `2PP(u)` at every question pair in the support.  (The
same computation as in `outerAcceptProb_honest_eq_one`; it is what perfect completeness of *any*
of these tests reduces to.) -/
theorem honest_wins (φ : CNF3 Var) [NeZero φ.numClauses] {τ : Var → Bool} (hτ : φ.SatBy τ)
    (u : ℕ) (x : Fin u → Var) (y : Fin u → Fin φ.numClauses)
    (hq : (twoPP φ u).q.p (x, y) ≠ 0) :
    (ProjectionGame.coordinatewiseStrategy (honestStrategy φ τ) u).1 x
      = (twoPP φ u).proj x y
        ((ProjectionGame.coordinatewiseStrategy (honestStrategy φ τ) u).2 y) := by
  have hsupp : ∀ j, ∃ i, (φ.clause (y j)).var i = x j := by
    by_contra hcon
    exact hq (twoPP_q_eq_zero φ u hcon)
  funext j
  show τ (x j)
      = (φ.clause (y j)).repair (fun i => τ ((φ.clause (y j)).var i))
          ((φ.clause (y j)).posOf (x j))
  rw [Clause3.repair_of_satBy _ (hτ (y j))]
  exact congrArg τ ((φ.clause (y j)).var_posOf (hsupp j)).symm

/-- **Perfect completeness of the almost disjoint sets PCP** (Theorem 3.3, first half).
On a satisfiable formula the honest long-code proof is accepted with probability exactly `1`, for
every `k` and every `u`. -/
theorem almostDisjoint_complete (φ : CNF3 Var) [NeZero φ.numClauses] {τ : Var → Bool}
    (hτ : φ.SatBy τ) (u k : ℕ) :
    iterAcceptProb (twoPP φ u) (honestProof φ τ u) (Z0 k) = 1 :=
  iterAcceptProb_dictator_eq_one (twoPP φ u) _ (Z0 k) fun x y hq => honest_wins φ hτ u x y hq

end Complete

/-! ## The derived left table `A' = A · A⁽¹⁾`

The Fourier chain of `Hardness.HastadKhot.AlmostDisjoint.Fourier` produces the bound in terms of
the *real* function `f ↦ A(f) A⁽¹⁾(f)`, while `outerSqSum` — and the decoding of
`Hardness.HastadKhot.AlmostDisjoint.Decoding` — want a `Bool`-valued table.  Since `A⁽¹⁾` is a
product of `±1` values, the two are interchangeable: `derivedTable` reads off the sign. -/

section DerivedTable

variable {α : Type*}

/-- The derived left table `A'(f) = A(f) A⁽¹⁾(f)` of §3.2.1, as a `Bool`-valued table.  (`true` is
`−1`, so the table records whether the product is negative.) -/
def derivedTable (A0 : BoolCube α → Bool) (A1 : BoolCube α → ℝ) : BoolCube α → Bool :=
  fun f => decide (BoolCube.signEval A0 f * A1 f < 0)

/-- `derivedTable` has the intended sign values, provided `A⁽¹⁾` really is `±1`-valued. -/
theorem signEval_derivedTable {A0 : BoolCube α → Bool} {A1 : BoolCube α → ℝ}
    (hpm : ∀ f, A1 f = 1 ∨ A1 f = -1) (f : BoolCube α) :
    BoolCube.signEval (derivedTable A0 A1) f = BoolCube.signEval A0 f * A1 f := by
  unfold derivedTable BoolCube.signEval
  rcases hpm f with h | h <;> cases hA : A0 f <;> simp [h, hA, Boolean.Cube.sgn]

/-- **The derived left table is folded over true.**  The paper declines to claim this and pads
`P₂`'s strategy instead; here it is true and costs nothing, because `A⁽¹⁾` is *even* — negating `f`
negates both `A(f)` and every `B_l(h_{kjl})` (see the module docstring of
`Hardness.HastadKhot.AlmostDisjoint.Decoding`). -/
theorem folded_derivedTable {A0 : BoolCube α → Bool} {A1 : BoolCube α → ℝ}
    (hA0 : BoolCube.Folded A0) (heven : ∀ f, A1 (BoolCube.neg f) = A1 f)
    (hpm : ∀ f, A1 f = 1 ∨ A1 f = -1) :
    BoolCube.Folded (derivedTable A0 A1) := by
  intro f
  have hs : BoolCube.signEval A0 (BoolCube.neg f) = -BoolCube.signEval A0 f :=
    BoolCube.folded_signEval_neg hA0 f
  unfold derivedTable
  rw [heven f, hs]
  have hA : BoolCube.signEval A0 f = 1 ∨ BoolCube.signEval A0 f = -1 := by
    unfold BoolCube.signEval
    cases A0 f
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hA with h | h <;> rcases hpm f with h1 | h1 <;> rw [h, h1] <;> norm_num

end DerivedTable

/-! ## The core estimate

The fixing and the factorisation of `Π_S` are `exists_derived_factors`.  The Fourier chain proper —
the four-term expansion, the Fourier expansions and the two Cauchy–Schwarz steps — is proved in
`Hardness.HastadKhot.AlmostDisjoint.Fourier`; everything that follows it — `exists_strategy_TS_pow`
and the two halves of Theorem 3.3 — is proved using `exists_strategy_of_outerSqSum_pow`. -/

/-- The arithmetic that composes the fixing with the fixed-edge chain: from `|T| ≤ ∑ w |D|`,
`D² ≤ 4E` and a probability weight `w`, Jensen gives `T² ≤ 4 ∑ w E`. -/
theorem sq_le_of_abs_le_weighted {ι : Type*} [Fintype ι] (w D E : ι → ℝ) (T : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    (hT : |T| ≤ ∑ i, w i * |D i|)
    (hDE : ∀ i, D i ^ 2 ≤ 4 * E i) :
    T ^ 2 ≤ 4 * ∑ i, w i * E i := by
  classical
  have h1 : T ^ 2 ≤ (∑ i, w i * |D i|) ^ 2 := by
    rw [← sq_abs T]
    exact pow_le_pow_left₀ (abs_nonneg _) hT 2
  have h2 : (∑ i, w i * |D i|) ^ 2 ≤ ∑ i, w i * |D i| ^ 2 :=
    sq_weighted_sum_le w (fun i => |D i|) hw hsum
  have h3 : (∑ i, w i * |D i| ^ 2) ≤ ∑ i, w i * (4 * E i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_left (hDE i) (hw i)
  have h4 : (∑ i, w i * (4 * E i)) = 4 * ∑ i, w i * E i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **The fixing and the factorisation of `Π_S` in Håstad–Khot §3.2.1.**

*Statement.*  For a nonempty `S ⊆ Z₀` there are `±1`-valued derived functions `A⁽¹⁾_U`, `A⁽²⁾_U` on
the left cube and `B⁽¹⁾_{U,W}` on the pair of right cubes such that `|T_S|` is at most the
`q`-average over the question pair of

`|E_{f,f',g,g'}[Acc(k,k,k) · A⁽¹⁾(f) · A⁽²⁾(f') · B⁽¹⁾(g,g')]|`,

and `A⁽¹⁾` is *even*.  This is exactly the paper's two opening moves and nothing else: "let us fix
the values of `f_i`, `i ≠ k`, `f'_j`, `j ≠ k` and `(W_l, g_l, g'_l)` for `l ≠ k` in such a way that
the conditional expectation of `Π_S` remains at least `T_S`", and then — *because the sets in `Z₀`
only intersect in one point* (`Z0_class_of_ne` above) — the factorisation of `Π_S` into
`Acc(k,k,k)` and three products.

`exists_derived_left_table_TS_sq_le` below composes it with the Fourier chain of
`Hardness.HastadKhot.AlmostDisjoint.Fourier` (`sq_avg4_testProduct_mul_le`), Jensen
(`sq_weighted_sum_le`), and the derived-table construction above.

**Why `A⁽¹⁾` is even, and why `A⁽²⁾`/`B⁽¹⁾` need only be bounded.**  `A⁽¹⁾(f)` is a product of
factors `Acc(k,j,l)` with `j, l ≠ k`, each of which is
`B_l(h_{kjl}) B_l(g_l) A(f) (A(f'_j) ∧ B_l(g'_l))`; negating `f` negates `A(f)` and `h_{kjl}`
simultaneously, so each factor is unchanged.  That evenness is what makes the derived table
`A' = A · A⁽¹⁾` folded (`folded_derivedTable`).  `A⁽²⁾` and `B⁽¹⁾` enter the Fourier chain only
through `|A''| ≤ 1` and `|C| ≤ 1`, so no structure is claimed for them.

**The `±1` constant of the factorisation.**  The paper writes "we can, *up to a factor `±1`*, write
`Π_S` as …"; the factor is `∏` over the triples sharing *no* coordinate with `(k,k,k)`, which the
fixing has made constant.  Here it is absorbed into `A⁽¹⁾` — legitimately, since it is `±1`, does
not depend on `f`, and therefore does not disturb evenness.

**How it is proved.**  `Hardness.HastadKhot.AlmostDisjoint.Factor` does both steps for an arbitrary
triple set: (a) the *mixed* fixing — the `W_l` are drawn from `iterQ`, so `exists_fix_weighted`
applies to them, while the query functions are uniform, so `exists_fix_uavg` applies to those, and
the object being fixed is a function of `U`, since the `W_l` are (`exists_iter_factors_at`); and (b)
the product factorisation `prod_accSign_factor`, whose only input is that a triple of `S` other than
`t₀` shares at most one coordinate with it — supplied here by `Z0_class_of_ne` — together with the
observation that `accSign` at such a triple depends on exactly one of `f_{i₀}`, `f'_{j₀}`,
`(W_{l₀}, g_{l₀}, g'_{l₀})`.  `Equiv.funSplitAt` is what turns `Fin k → ·` into "one coordinate ×
the rest".

The statement involves no Fourier analysis. -/
theorem exists_derived_factors {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] (u k : ℕ)
    (P : PCP.Hastad.InnerProof (twoPP φ u))
    (hleft : ∀ x, BoolCube.Folded (P.left x)) (hright : ∀ y, BoolCube.Folded (P.right y))
    (S : Finset (Fin k × Fin k × Fin k)) (hS : S ⊆ Z0 k) (hSne : S.Nonempty) :
    ∃ (A1 A2 : (Fin u → Var) → BoolCube (Fin u → Bool) → ℝ)
      (B1 : (Fin u → Var) → (Fin u → Fin φ.numClauses) →
        BoolCube (Fin u → Fin 3 → Bool) → BoolCube (Fin u → Fin 3 → Bool) → ℝ),
      (∀ x f, A1 x f = 1 ∨ A1 x f = -1) ∧
      (∀ x f, A1 x (BoolCube.neg f) = A1 x f) ∧
      (∀ x f', |A2 x f'| ≤ 1) ∧
      (∀ x y g g', |B1 x y g g'| ≤ 1) ∧
      |TS (twoPP φ u) P S|
        ≤ ∑ xy : (Fin u → Var) × (Fin u → Fin φ.numClauses),
            ((twoPP φ u).q.p xy : ℝ) *
              |avg4 (fun f f' g g' =>
                testProduct ((twoPP φ u).proj xy.1 xy.2) (P.left xy.1) (P.right xy.2) f f' g g'
                  * A1 xy.1 f * A2 xy.1 f' * B1 xy.1 xy.2 g g')| := by
  classical
  have : Nonempty (Fin u → Fin φ.numClauses) :=
    ⟨fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne φ.numClauses)⟩⟩
  obtain ⟨t₀, ht₀⟩ := hSne
  obtain ⟨i₀, j₀, l₀⟩ := t₀
  have hz₀ : (i₀, j₀, l₀) ∈ Z0 k := hS ht₀
  have hc1 : ∀ t ∈ S, t ≠ (i₀, j₀, l₀) → t.1 = i₀ → t.2.1 ≠ j₀ ∧ t.2.2 ≠ l₀ := by
    intro t ht hne hi
    rcases Z0_class_of_ne (hS ht) hz₀ hne with h | h | h | h
    · exact ⟨h.2.1, h.2.2⟩
    · exact absurd hi h.2.1
    · exact absurd hi h.2.1
    · exact absurd hi h.1
  have hc2 : ∀ t ∈ S, t ≠ (i₀, j₀, l₀) → t.2.1 = j₀ → t.2.2 ≠ l₀ := by
    intro t ht hne hj
    rcases Z0_class_of_ne (hS ht) hz₀ hne with h | h | h | h
    · exact absurd hj h.2.1
    · exact h.2.2
    · exact absurd hj h.2.2
    · exact absurd hj h.2.1
  exact exists_iter_factors (twoPP φ u) P hleft hright S i₀ j₀ l₀ ht₀ hc1 hc2

/-- **The Fourier chain of Theorem 3.3** — Håstad–Khot §3.2.1, from the factorisation of `Π_S`
through the four-term expansion, its Fourier expansion, the two Cauchy–Schwarz steps and the
Jensen step that ends the displayed computation.

*Statement.*  For a nonempty `S ⊆ Z₀` there is a table family `A'` on the questions of `P₂`, folded
over true, with

`T_S² ≤ 4 · E_{U,W}[∑_β B̂_β² Â'²_{π₂(β)} 2^{−|π(β)|}]`,

the right-hand expectation being `outerSqSum (twoPP φ u) ⟨A', B⟩`.  This is exactly where the
paper's chain of displays stops; `Hardness.HastadKhot.AlmostDisjoint.Decoding` carries it the rest
of the way to a strategy.

*The paper's argument.*  Fix `(k,k,k) ∈ S` (relabelling) and fix `f_i (i ≠ k)`, `f'_j (j ≠ k)` and
`(W_l, g_l, g'_l)` for `l ≠ k` so as not to decrease the conditional expectation of `Π_S`.  Since
`Z₀` is almost disjoint (`Z0_almost_disjoint`), every remaining factor of `Π_S` involves at most
one of `f_k`, `f'_k`, `(g_k,g'_k)`, so `Π_S` factors as
`Acc(k,k,k) · A⁽¹⁾(f_k) · A⁽²⁾(f'_k) · B⁽¹⁾(g_k,g'_k)`.  Expanding the `∧` gives four terms
`B(h) A'(f) A''(f') C(g,g')`; the Fourier expansion of all factors except `A''` collapses, because
nonempty characters have mean zero (`avg_chi_eq_zero_of_nonempty`), to
`E_{U,W,f'}[∑_β Â'_{π₂β} B̂_β Ĉ_{β, β ∩ π⁻¹(f'⁻¹(−1))} A''(f')]`, and two Cauchy–Schwarz steps bound
this by `(∑_β B̂_β² Â'²_{π₂β} 2^{−|π(β)|})^{1/2}`.  Jensen (`E[X²] ≥ E[X]²`) then gives the
displayed inequality.

**Where the factor `4` comes from, and why it is not optional.**  The paper writes the conclusion
as `E_{U,W}[∑_β …] ≥ T_S²` with no constant (`Hardness/HastadKhot/ERRATA.md` E18), but
`x ∧ y = (1 + x + y − xy)/2` produces **four** terms `B(h) A'(f) A''(f') C(g,g')`, each with
coefficient `±1/2`, and the two Cauchy–Schwarz steps bound each of them by `M^{1/2}` with the
*same* `M = ∑_β B̂_β² Â'²_{π₂β} 2^{−|π(β)|}` — the table `A'` is `A · A⁽¹⁾` in all four, only `A''`
and `C` vary.  So the argument gives `|E[Π_S ∣ U,W]| ≤ 4 · (1/2) · M^{1/2} = 2 M^{1/2}`, i.e.
`E[Π_S ∣ U,W]² ≤ 4 M`, and Jensen then gives `T_S² ≤ 4 E_{U,W}[M]`.  Dropping the `4` would make
this statement stronger than what the paper's own chain proves, and there is no reason to believe
it: at `|T_S| = 1` it would force `E[M] ≥ 1`, whereas `M ≤ ∑_β B̂_β² = 1` with equality only in
degenerate cases.  The constant is absorbed by the exponent later (`exists_strategy_TS_pow`
doubles `C`), which is exactly what `|T_S|^{O(1)}` permits.

**How the three steps are proved.**  Steps (a) and (b) — the fixing and the factorisation — are
`exists_derived_factors` above, i.e. `Hardness.HastadKhot.AlmostDisjoint.Factor`.  Step (c), the
fixed-edge Fourier estimate with a *derived* left table and a `(g,g')`-coupled `C`, is
`sq_avg4_testProduct_mul_le` in `Hardness.HastadKhot.AlmostDisjoint.Fourier`, over the
two-variable cube on which `C` lives.  The Jensen step is `sq_weighted_sum_le` applied to the
probability weight `G.q` (`sum_q_eq_one`), and the derived table is `derivedTable` above.

Two points need care.

*The `U`-dependence of the fixing.*  The `W_l` for `l ≠ k` cannot literally be fixed independently
of `U`, since they are drawn from the conditional distribution given `U`; so `A⁽¹⁾` and `A⁽²⁾`
depend on `U` as well as on the fixed functions.  That is harmless, and is why the conclusion above
asks for a *family* `A' : (Fin u → Var) → BoolCube (Fin u → Bool) → Bool` indexed by `P₂`'s
question rather than a single table: the object being fixed is a function of `U`, which is data
`P₂` has.  (The randomized part of the extraction — `P₂` sampling his Fourier set — is handled
later by `Games.ProjectionGame.randomized_strategies_do_not_help`, inside
`PCP.Hastad.globalDecodedSatisfaction_le_value`.)

*The foldedness of `A'`.*  The paper declines to claim it, and pads `P₂`'s strategy instead.  It is
in fact true here: `A'(f) = A(f) A⁽¹⁾(f)`, and negating `f` negates both `A(f)` and each
`B_l(h_{kjl})`, so `A⁽¹⁾` is even and `A'` is odd.  See the module docstring of
`Hardness.HastadKhot.AlmostDisjoint.Decoding`. -/
theorem exists_derived_left_table_TS_sq_le {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] (u k : ℕ)
    (P : PCP.Hastad.InnerProof (twoPP φ u))
    (hleft : ∀ x, BoolCube.Folded (P.left x)) (hright : ∀ y, BoolCube.Folded (P.right y))
    (S : Finset (Fin k × Fin k × Fin k)) (hS : S ⊆ Z0 k) (hSne : S.Nonempty) :
    ∃ A' : (Fin u → Var) → BoolCube (Fin u → Bool) → Bool,
      (∀ x, BoolCube.Folded (A' x)) ∧
      TS (twoPP φ u) P S ^ 2 ≤ 4 * outerSqSum (twoPP φ u) ⟨A', P.right⟩ := by
  classical
  obtain ⟨A1, A2, B1, hpm, heven, hA2, hB1, hbound⟩ :=
    exists_derived_factors φ u k P hleft hright S hS hSne
  refine ⟨fun x => derivedTable (P.left x) (A1 x),
    fun x => folded_derivedTable (hleft x) (heven x) (hpm x), ?_⟩
  refine sq_le_of_abs_le_weighted (fun xy => ((twoPP φ u).q.p xy : ℝ))
    (fun xy => avg4 (fun f f' g g' =>
      testProduct ((twoPP φ u).proj xy.1 xy.2) (P.left xy.1) (P.right xy.2) f f' g g'
        * A1 xy.1 f * A2 xy.1 f' * B1 xy.1 xy.2 g g'))
    (fun xy => edgeSqSum (twoPP φ u)
      ⟨fun x => derivedTable (P.left x) (A1 x), P.right⟩ xy.1 xy.2)
    (TS (twoPP φ u) P S)
    (fun xy => q_nonneg _ xy) (sum_q_eq_one _) hbound ?_
  intro xy
  have h := sq_avg4_testProduct_mul_le ((twoPP φ u).proj xy.1 xy.2) (P.left xy.1) (P.right xy.2)
    (A1 xy.1) (A2 xy.1) (B1 xy.1 xy.2) (hA2 xy.1) (hB1 xy.1 xy.2)
  have hfun : (fun f => BoolCube.signEval (P.left xy.1) f * A1 xy.1 f)
      = BoolCube.signEval (derivedTable (P.left xy.1) (A1 xy.1)) :=
    funext fun f => (signEval_derivedTable (hpm xy.1) f).symm
  rw [hfun] at h
  have heq : derivedEdgeSum ((twoPP φ u).proj xy.1 xy.2)
        (BoolCube.signEval (derivedTable (P.left xy.1) (A1 xy.1))) (P.right xy.2)
      = edgeSqSum (twoPP φ u)
          ⟨fun x => derivedTable (P.left x) (A1 x), P.right⟩ xy.1 xy.2 := by
    unfold derivedEdgeSum edgeSqSum sqBetaTerm
    exact Finset.sum_congr rfl fun β _ => rfl
  rw [heq] at h
  exact h

/-- **The core estimate of Theorem 3.3** — Håstad–Khot §3.2.1 in the form the soundness proof
uses.

*Statement.*  There is an absolute exponent `C` such that for every nonempty `S ⊆ Z₀` a term `T_S`
of the expansion of the acceptance probability over subsets `S` yields a strategy for `2PP(u)` of
value at least `(|T_S|/2)^C`.  As in `basicTest_soundness_pow`, the bound is `(|T_S|/2)^C` rather
than `|T_S|^C` because at `|T_S| = 1` the latter would demand a strategy winning with probability
`1`; and `C` is quantified **outside** the variable type, the formula, `u`, `k`, the tables and
`S`, since the paper's `|T_S|^{O(1)}` is uniform in all of them.

It composes the Fourier chain `exists_derived_left_table_TS_sq_le` with
`exists_strategy_of_outerSqSum_pow`. The exponent doubles in the composition, which is where the
factor `4` of the Fourier chain is absorbed: instantiating `exists_strategy_of_outerSqSum_pow` at
`s = |T_S|/2` gives `(|T_S|/4)^C ≤ winProb`, and `(|T_S|/2)^{2C} = (T_S²/4)^C ≤ (|T_S|/4)^C`
because `|T_S| ≤ 1` (`abs_TS_le_one`). -/
theorem exists_strategy_TS_pow :
    ∃ C : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (u k : ℕ) (P : PCP.Hastad.InnerProof (twoPP φ u)),
      (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
      (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
      ∀ S : Finset (Fin k × Fin k × Fin k), S ⊆ Z0 k → S.Nonempty →
      ∃ σ : Strategy (Fin u → Var) (Fin u → Fin φ.numClauses) (Fin u → Bool)
          (Fin u → Fin 3 → Bool),
        (|TS (twoPP φ u) P S| / 2) ^ C ≤ (twoPP φ u).winProb σ := by
  obtain ⟨C, hC⟩ := exists_strategy_of_outerSqSum_pow
  refine ⟨2 * C, ?_⟩
  intro Var hFin hDec φ hNZ u k P hleft hright hcond S hS hSne
  obtain ⟨A', hA'fold, hA'⟩ :=
    exists_derived_left_table_TS_sq_le φ u k P hleft hright S hS hSne
  have habs := abs_TS_le_one (twoPP φ u) P S
  have habs0 : (0 : ℝ) ≤ |TS (twoPP φ u) P S| := abs_nonneg _
  obtain ⟨σ, hσ⟩ := hC Var hFin hDec φ hNZ u ⟨A', P.right⟩ hA'fold hright hcond
    (|TS (twoPP φ u) P S| / 2) (by positivity) (by linarith)
    (by rw [div_pow, sq_abs]; linarith)
  refine ⟨σ, le_trans ?_ hσ⟩
  have hbase : (|TS (twoPP φ u) P S| / 2) ^ 2 ≤ |TS (twoPP φ u) P S| / 2 / 2 := by
    rw [div_pow]
    have : |TS (twoPP φ u) P S| ^ 2 ≤ |TS (twoPP φ u) P S| := by nlinarith
    linarith
  calc (|TS (twoPP φ u) P S| / 2) ^ (2 * C)
      = ((|TS (twoPP φ u) P S| / 2) ^ 2) ^ C := by rw [pow_mul]
    _ ≤ (|TS (twoPP φ u) P S| / 2 / 2) ^ C := pow_le_pow_left₀ (by positivity) hbase C

/-! ## Theorem 3.3 -/

/-- **Theorem 3.3 of Håstad–Khot, soundness half.**  Fix `c < 1` and `ε > 0`.  For all large
`u` — a threshold depending on `c` and `ε` only, **not** on `k`, the formula or the proof — every
folded and conditioned proof for an at-most-`c`-satisfiable formula is accepted by the `k`-iterated
almost disjoint sets PCP with probability at most `2^{-k²} + ε`.

This is the paper's `2^{-k²} + d_c^{Ω(u)}` in the form the applications use: `d_c^{Ω(u)} → 0`. -/
theorem almostDisjoint_sound {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (k u : ℕ), u₀ ≤ u →
      (∀ τ : Var → Bool, φ.satFrac τ ≤ c) →
      ∀ P : PCP.Hastad.InnerProof (twoPP φ u),
        (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
        (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
        iterAcceptProb (twoPP φ u) P (Z0 k) ≤ (1 / 2 : ℝ) ^ (k * k) + ε := by
  obtain ⟨C, hC⟩ := exists_strategy_TS_pow
  obtain ⟨d, hd0, hd1, hval⟩ := twoPP_value_le hc0 hc1
  obtain ⟨u₀, hu₀⟩ : ∃ n : ℕ, d ^ n < (ε / 2) ^ C :=
    exists_pow_lt_of_lt_one (by positivity) hd1
  refine ⟨u₀, ?_⟩
  intro Var hFin hDec φ hNZ k u hu hsat P hleft hright hcond
  have hTS : ∀ S ∈ (Z0 k).powerset, S.Nonempty → |TS (twoPP φ u) P S| ≤ ε := by
    intro S hS hSne
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨σ, hσ⟩ := hC Var hFin hDec φ hNZ u k P hleft hright hcond S
      (Finset.mem_powerset.mp hS) hSne
    have h1 : (twoPP φ u).winProb σ ≤ (twoPP φ u).value :=
      ProjectionGame.strategyValue_le_value _ _
    have h2 : (twoPP φ u).value ≤ d ^ u := hval Var hFin hDec φ hNZ u hsat
    have h3 : d ^ u ≤ d ^ u₀ := pow_le_pow_of_le_one hd0 (le_of_lt hd1) hu
    have h4 : (ε / 2) ^ C ≤ (|TS (twoPP φ u) P S| / 2) ^ C :=
      pow_le_pow_left₀ (by positivity) (by linarith) C
    linarith
  have := iterAcceptProb_le_of_TS_le (twoPP φ u) P (Z0 k) (le_of_lt hε) hTS
  rwa [card_Z0] at this

/-- **Theorem 3.3 of Håstad–Khot**: the `k`-iterated almost disjoint sets PCP has completeness
`1` and soundness `2^{-k²} + ε`, for every `k` and every `ε > 0`, once `u` is large enough.

The two halves come from `almostDisjoint_complete` and `almostDisjoint_sound`; as in
`basicTest_gap` the completeness half also records that the honest proof really does satisfy the
folding and conditioning hypotheses the soundness half imposes, so the statement is not vacuous. -/
theorem almostDisjoint_gap {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (k u : ℕ), u₀ ≤ u →
      (∀ τ : Var → Bool, φ.SatBy τ →
          (∀ x, BoolCube.Folded ((honestProof φ τ u).left x)) ∧
          (∀ y, BoolCube.Folded ((honestProof φ τ u).right y)) ∧
          (∀ y, Conditioned ((honestProof φ τ u).right y) (satAnswers φ y)) ∧
          iterAcceptProb (twoPP φ u) (honestProof φ τ u) (Z0 k) = 1) ∧
      ((∀ τ : Var → Bool, φ.satFrac τ ≤ c) →
        ∀ P : PCP.Hastad.InnerProof (twoPP φ u),
          (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
          (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
          iterAcceptProb (twoPP φ u) P (Z0 k) ≤ (1 / 2 : ℝ) ^ (k * k) + ε) := by
  obtain ⟨u₀, hu₀⟩ := almostDisjoint_sound hc0 hc1 hε
  refine ⟨u₀, ?_⟩
  intro Var hFin hDec φ hNZ k u hu
  refine ⟨fun τ hτ => ?_, fun hsat P hleft hright hcond =>
    hu₀ Var hFin hDec φ hNZ k u hu hsat P hleft hright hcond⟩
  obtain ⟨h1, h2, h3⟩ := honestProof_folded_conditioned φ hτ u
  exact ⟨h1, h2, h3, almostDisjoint_complete φ hτ u k⟩

end

end Hardness.HastadKhot
