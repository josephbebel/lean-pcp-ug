import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# The `m`-round zero-propagation ladder (§6.3, Lemma 6.15)

The §6.3 verifier checks that `P_{i,0}` vanishes on `H^m` indirectly, through the sum-check-style
auxiliary oracles `P_{i,0}, …, P_{i,m}` linked by Equation (4):

```
P_{i,j}(x₁,…,x_m) = ∑_{k<|H|} P_{i,j-1}(x₁,…,x_{j-1}, h_k, x_{j+1},…,x_m) · x_j^k .
```

§6.3 states the resulting **Lemma 6.15**: under Equation (4),
`P_{i,j}` vanishes on `F^j × H^{m-j}` iff `P_{i,j-1}` vanishes on `F^{j-1} × H^{m-j+1}`; and hence,
after `m` rounds, `P_{i,m} ≡ 0` on all of `F^m` iff `P_{i,0} ≡ 0` on `H^m`. This file proves the
lemma and the ladder for every ambient dimension `m`.

The hard direction is where the field size enters: Equation (4) exhibits the `|H|` values
`P_{i,j-1}(…, h_k, …)` as the coefficients of a univariate polynomial in `x_j` of degree `< |H|`
which vanishes on all of `F`; since `|H| ≤ |F|`, all those coefficients vanish.

The bundled form Equation (7) (§8.2), which composes each auxiliary polynomial with
`S^{⌊i/h⌋+j-1}`, is treated in `PCP.BGHSV04.General.Zero.Readback`; composing with the bijection
`S^k` does not change any of the statements below.

## References

* E. Ben-Sasson, O. Goldreich, P. Harsha, M. Sudan, S. Vadhan, *Robust PCPs of Proximity, Shorter
  PCPs and Applications to Coding*.
-/

namespace PCP.BGHSV04
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- A univariate polynomial of degree below `|F|` that vanishes on all of `F` has zero
coefficients.  This is the finite-field input to the hard direction of Lemma 6.15. -/
theorem eq_zero_of_sum_pow_eval_eq_zero {h : ℕ} (a : Fin h → F)
    (hh : h ≤ Fintype.card F)
    (hzero : ∀ t : F, ∑ k : Fin h, a k * t ^ (k : ℕ) = 0) (j : Fin h) :
    a j = 0 := by
  classical
  set p : Polynomial F := ∑ k : Fin h, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ) with hp
  have heval : ∀ t : F, p.eval t = 0 := by
    intro t
    rw [hp, Polynomial.eval_finsetSum]
    simpa using hzero t
  have hdeg : p.natDegree < Fintype.card F := by
    have hle : p.natDegree ≤ h - 1 := by
      rw [hp]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro k _
      have hk : (Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ (k : ℕ) := by
        simpa using Polynomial.natDegree_C_mul_le (a k) (Polynomial.X ^ (k : ℕ))
      exact hk.trans (by omega)
    have hpos : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    omega
  have hzeroP : p = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p Function.injective_id
      (fun t => heval t) hdeg
  have hcoeff : p.coeff (j : ℕ) = a j := by
    rw [hp, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have hne : (j : ℕ) ≠ (k : ℕ) := fun hv => hk (Fin.ext hv.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [← hcoeff, hzeroP]
  simp

/-- The set `F^t × H^{m-t}`: points whose coordinates from index `t` on lie in the node set `H`
(given by an enumeration `nodes : Fin h → F`).

`t = 0` gives `H^m`, and `t = m` gives all of `F^m`. -/
def nodeTailSet {m h : ℕ} (nodes : Fin h → F) (t : ℕ) : Set (Fin m → F) :=
  {x | ∀ i : Fin m, t ≤ i.val → ∃ k : Fin h, x i = nodes k}

omit [Field F] [Fintype F] [DecidableEq F] in
/-- At `t = m` the tail condition is vacuous, so the set is all of `F^m`. -/
theorem nodeTailSet_top {m h : ℕ} (nodes : Fin h → F) :
    nodeTailSet (m := m) nodes m = Set.univ := by
  ext x
  simp only [nodeTailSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro i hi
  exact absurd i.isLt (by omega)

/-- **Equation (4) of §6.3** at coordinate `c`: `cur` is the `|H|`-term interpolation of `prev`
along coordinate `c`. -/
def ZeroPropagationRelation {m h : ℕ} (nodes : Fin h → F) (c : Fin m)
    (prev cur : (Fin m → F) → F) : Prop :=
  ∀ x : Fin m → F,
    cur x = ∑ k : Fin h, prev (Function.update x c (nodes k)) * (x c) ^ (k : ℕ)

omit [Fintype F] [DecidableEq F] in
/-- Lemma 6.15, easy direction: if the previous auxiliary polynomial vanishes on `F^c × H^{m-c}`
then the current one vanishes on `F^{c+1} × H^{m-c-1}`.  Every summand of Equation (4) is evaluated at a point
whose `c`-th coordinate has been forced into `H`. -/
theorem zeroPropagation_cur_vanishes {m h : ℕ} {nodes : Fin h → F} {c : Fin m}
    {prev cur : (Fin m → F) → F}
    (hrel : ZeroPropagationRelation nodes c prev cur)
    (hprev : ∀ x ∈ nodeTailSet (m := m) nodes c.val, prev x = 0) :
    ∀ x ∈ nodeTailSet (m := m) nodes (c.val + 1), cur x = 0 := by
  intro x hx
  rw [hrel x]
  apply Finset.sum_eq_zero
  intro k _
  have hmem : Function.update x c (nodes k) ∈ nodeTailSet (m := m) nodes c.val := by
    intro i hi
    by_cases hic : i = c
    · subst hic
      exact ⟨k, by simp⟩
    · have hne : i.val ≠ c.val := fun hv => hic (Fin.ext hv)
      rw [Function.update_of_ne hic]
      exact hx i (by omega)
  rw [hprev _ hmem, zero_mul]

omit [DecidableEq F] in
/-- Lemma 6.15, hard direction: if the current auxiliary polynomial vanishes on
`F^{c+1} × H^{m-c-1}` then the previous one vanishes on `F^c × H^{m-c}`.

Fixing all coordinates but `c`, Equation (4) presents the current polynomial restricted to the
`c`-th axis line as a univariate polynomial of degree `< |H|` whose coefficients are the previous
polynomial's values at the nodes.  It vanishes on all of `F`, and `|H| ≤ |F|`, so every coefficient
vanishes — in particular the one at the node the given point already sits on. -/
theorem zeroPropagation_prev_vanishes {m h : ℕ} {nodes : Fin h → F} {c : Fin m}
    {prev cur : (Fin m → F) → F}
    (hh : h ≤ Fintype.card F)
    (hrel : ZeroPropagationRelation nodes c prev cur)
    (hcur : ∀ x ∈ nodeTailSet (m := m) nodes (c.val + 1), cur x = 0) :
    ∀ x ∈ nodeTailSet (m := m) nodes c.val, prev x = 0 := by
  intro x hx
  have hall : ∀ t : F,
      ∑ k : Fin h, prev (Function.update x c (nodes k)) * t ^ (k : ℕ) = 0 := by
    intro t
    have hmem : Function.update x c t ∈ nodeTailSet (m := m) nodes (c.val + 1) := by
      intro i hi
      have hic : i ≠ c := by
        intro hv
        subst hv
        omega
      rw [Function.update_of_ne hic]
      exact hx i (by omega)
    have hzero := hcur _ hmem
    rw [hrel (Function.update x c t)] at hzero
    simpa [Function.update_idem, Function.update_self] using hzero
  obtain ⟨k₀, hk₀⟩ := hx c (le_refl _)
  have hcoeff := eq_zero_of_sum_pow_eval_eq_zero
    (fun k => prev (Function.update x c (nodes k))) hh hall k₀
  have hself : Function.update x c (nodes k₀) = x := by
    rw [← hk₀]
    exact Function.update_eq_self c x
  rwa [hself] at hcoeff

omit [DecidableEq F] in
/-- **Lemma 6.15** (§6.3): under Equation (4) at coordinate `c`, the current auxiliary polynomial
vanishes on `F^{c+1} × H^{m-c-1}` iff the previous one vanishes on `F^c × H^{m-c}`.
Requires `|H| ≤ |F|`. -/
theorem zeroPropagation_step_iff {m h : ℕ} {nodes : Fin h → F} {c : Fin m}
    {prev cur : (Fin m → F) → F}
    (hh : h ≤ Fintype.card F)
    (hrel : ZeroPropagationRelation nodes c prev cur) :
    (∀ x ∈ nodeTailSet (m := m) nodes (c.val + 1), cur x = 0) ↔
      (∀ x ∈ nodeTailSet (m := m) nodes c.val, prev x = 0) :=
  ⟨zeroPropagation_prev_vanishes hh hrel, zeroPropagation_cur_vanishes hrel⟩

omit [DecidableEq F] in
/-- **The `m`-round zero-propagation ladder** (§6.3).

If `|H| ≤ |F|` and the auxiliary polynomials `P 0, …, P m` satisfy Equation (4) at every
coordinate, then `P m` vanishes identically on `F^m` iff `P 0` vanishes on `H^m`.  This is how the
§6.3 verifier uses the ladder: the Identity Test forces `P m ≡ 0`, and the ladder converts that
into the vanishing of `P 0` on `H^m`, which is what Lemma 6.14 needs. -/
theorem zeroPropagation_ladder {m h : ℕ} {nodes : Fin h → F}
    (hh : h ≤ Fintype.card F)
    (P : ℕ → (Fin m → F) → F)
    (hrel : ∀ c : Fin m, ZeroPropagationRelation nodes c (P c.val) (P (c.val + 1))) :
    (∀ x, P m x = 0) ↔ (∀ x ∈ nodeTailSet (m := m) nodes 0, P 0 x = 0) := by
  have key : ∀ t : ℕ, t ≤ m →
      ((∀ x ∈ nodeTailSet (m := m) nodes t, P t x = 0) ↔
        (∀ x ∈ nodeTailSet (m := m) nodes 0, P 0 x = 0)) := by
    intro t
    induction t with
    | zero => intro _; exact Iff.rfl
    | succ t ih =>
        intro ht
        have hc : t < m := by omega
        have hstep := zeroPropagation_step_iff (m := m) (c := ⟨t, hc⟩) hh (hrel ⟨t, hc⟩)
        exact hstep.trans (ih (by omega))
  have hm := key m le_rfl
  rw [nodeTailSet_top] at hm
  simpa using hm

end

end
end PCP.BGHSV04
