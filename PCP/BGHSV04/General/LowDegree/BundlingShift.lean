import PCP.BGHSV04.LowDegree.TheoremB4
import PCP.BGHSV04.Bundle.Physical.Proof

/-!
# The cyclic shift of Equation (5) at general ambient dimension

Equation (5) of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, bundles the
`l` assignment oracles and the `2l(m+1)` constraint oracles into a single `Π : F^m → Σ` by

```text
Π(x)_i       = Ã_i (S^{⌊i/h⌋}(x))
Π(x)_(i,j,b) = P_{i,j}^{(b)} (S^{j + ⌊i/h⌋}(x))
```

where `S` is the right cyclic shift of `F^m`. `PCP.BGHSV04.bundledPhysicalFieldOracle` implements
this at general `m`.

At ambient dimension one `S` is the identity, so the bundle is the plain component bundle
(`bundledPhysicalFieldOracle_ambient_one`). For `m ≥ 2` the shift is a nontrivial permutation of
coordinates, and the paper handles it once:

> "We note that the distance of the polynomial `Ã_i : F^m → F` to being degree `k` (for any
> `k ∈ ℤ⁺`) is exactly the same as that of `Ã_i ∘ S^{⌊i/h⌋} : F^m → F` since `S^{⌊i/h⌋}` is an
> invertible linear transformation.  Hence, it is sufficient if we check that `Ã_i ∘ S^{⌊i/h⌋}` is
> low-degree.  The case with the `P_{i,j}^{(b)}`'s is similar."

This file proves that step: the shift is a coordinate permutation, so it acts on the ambient space
by an `Equiv`, maps polynomials of bounded total degree to polynomials of the same bound, and
therefore preserves farness. Combined with Claim 8.1 at general dimension
(`exists_claim81_lowDegreeTestConstant`), this gives the Low-Degree bound for the bundle
coordinate the verifier reads, from farness of the unshifted oracle
(`exists_claim81_shiftedBundleCoordinate_constant`).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.MRLowDegree

noncomputable section

/-- Equation (5)'s `S^k` as a permutation of the coordinate index set.

`rightCyclicShift` precomposes with `(finRotate m).symm`, so its `k`-th iterate precomposes with
the `k`-th power of that permutation. -/
def cyclicShiftPerm (m k : ℕ) : Equiv.Perm (Fin m) := ((finRotate m).symm) ^ k

theorem rightCyclicShiftIterate_eq_comp_cyclicShiftPerm
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) :
    rightCyclicShiftIterate k x = x ∘ (cyclicShiftPerm m k) := by
  induction k with
  | zero =>
      funext i
      simp [rightCyclicShiftIterate, cyclicShiftPerm]
  | succ k ih =>
      funext i
      have hstep : rightCyclicShiftIterate (k + 1) x =
          rightCyclicShift (rightCyclicShiftIterate k x) := by
        simp [rightCyclicShiftIterate, Function.iterate_succ_apply']
      rw [hstep, ih]
      change (x ∘ (cyclicShiftPerm m k)) ((finRotate m).symm i) =
        x (cyclicShiftPerm m (k + 1) i)
      have hperm : cyclicShiftPerm m (k + 1) i =
          (cyclicShiftPerm m k) ((finRotate m).symm i) := by
        change ((((finRotate m).symm) ^ (k + 1)) : Equiv.Perm (Fin m)) i = _
        rw [pow_succ]
        rfl
      rw [hperm]
      rfl

/-- The ambient action of Equation (5)'s `S^k`: precomposition with `cyclicShiftPerm m k`. -/
def cyclicShiftAmbientEquiv (F : Type*) (m k : ℕ) : (Fin m → F) ≃ (Fin m → F) :=
  Equiv.arrowCongr (cyclicShiftPerm m k).symm (Equiv.refl F)

theorem cyclicShiftAmbientEquiv_apply
    {F : Type*} {m k : ℕ} (x : Fin m → F) :
    cyclicShiftAmbientEquiv F m k x = rightCyclicShiftIterate k x := by
  rw [rightCyclicShiftIterate_eq_comp_cyclicShiftPerm]
  rfl

/-- **Shift invariance of farness.**  Composing with Equation (5)'s cyclic shift does not change
farness from the bounded-total-degree code, because the shift is an invertible coordinate
permutation: it carries every total-degree-`D` polynomial to a total-degree-`D` polynomial, and it
acts on `F^m` by a bijection, so it preserves the uniform measure. -/
theorem farFromTotalDegree_comp_rightCyclicShiftIterate
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m D : ℕ} {μ : ℝ}
    (A : (Fin m → F) → F) (k : ℕ) (hfar : farFromTotalDegree A D μ) :
    farFromTotalDegree (fun x => A (rightCyclicShiftIterate k x)) D μ := by
  classical
  intro p hp
  set σ : Equiv.Perm (Fin m) := cyclicShiftPerm m k with hσ
  set q : MvPolynomial (Fin m) F :=
    MvPolynomial.rename (σ.symm : Fin m → Fin m) p with hq
  have hqdeg : q.totalDegree ≤ D :=
    (MvPolynomial.totalDegree_rename_le _ p).trans hp
  have hrename : MvPolynomial.rename (σ : Fin m → Fin m) q = p := by
    rw [hq, MvPolynomial.rename_rename]
    have hcomp : ((σ : Fin m → Fin m) ∘ (σ.symm : Fin m → Fin m)) = id := by
      funext i
      simp
    rw [hcomp]
    simp
  have hpoint : ∀ x : Fin m → F,
      MvPolynomial.eval x p =
        MvPolynomial.eval (cyclicShiftAmbientEquiv F m k x) q := by
    intro x
    rw [cyclicShiftAmbientEquiv_apply, rightCyclicShiftIterate_eq_comp_cyclicShiftPerm,
      ← hrename, MvPolynomial.eval_rename]
  have hevent :
      Probability.eventProb (fun x : Fin m → F =>
          A (rightCyclicShiftIterate k x) ≠ MvPolynomial.eval x p) =
        Probability.eventProb (fun y : Fin m → F =>
          A y ≠ MvPolynomial.eval y q) := by
    apply Probability.eventProb_equiv (cyclicShiftAmbientEquiv F m k)
    intro x
    rw [hpoint x, cyclicShiftAmbientEquiv_apply]
  rw [hevent]
  exact hfar q hqdeg

/-- If `A` is at distance at least `μ` from the polynomials of total degree at most `D`, then so is
`A ∘ rightCyclicShift`. This is the code-distance form of
`farFromTotalDegree_comp_rightCyclicShiftIterate`. It is used to pass from the Edge Test's
globally shifted tables (see `bundledPhysicalFieldOracle_precomp_shift`) to the tables that
reconstruct the bundled proof. -/
theorem distanceToCode_comp_rightCyclicShift_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m D : ℕ} {μ : ℝ}
    (A : (Fin m → F) → F)
    (hfar : μ ≤
      distanceToCode
        {v : (Fin m → F) → F |
          ∃ Q : MvPolynomial (Fin m) F,
            Q.totalDegree ≤ D ∧ v = fun x => MvPolynomial.eval x Q} A) :
    μ ≤
      distanceToCode
        {v : (Fin m → F) → F |
          ∃ Q : MvPolynomial (Fin m) F,
            Q.totalDegree ≤ D ∧ v = fun x => MvPolynomial.eval x Q}
        (fun x => A (rightCyclicShift x)) := by
  apply distanceToCode_ge_of_farFromTotalDegree
  simpa [rightCyclicShiftIterate] using
    (farFromTotalDegree_comp_rightCyclicShiftIterate A 1
      (farFromTotalDegree_of_distanceToCode_ge A hfar))

/-- The coordinates of the bundled proof of Equation (5) are the shifted oracles:
`bundledPhysicalFieldOracle` is `bundledFieldOracle` applied to the assignment tables
`Ã_i ∘ S^{⌊i/h⌋}` and the constraint tables `P_{i,j}^{(b)} ∘ S^{j + ⌊i/h⌋}`. This holds by `rfl`;
at ambient dimension one `bundledPhysicalFieldOracle_ambient_one` removes the shift. -/
theorem bundledPhysicalFieldOracle_eq_bundledFieldOracle_shifted
    {F : Type*} {l m : ℕ} (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F) :
    bundledPhysicalFieldOracle shiftHeight assignment constraint =
      bundledFieldOracle
        (fun i x => assignment i (rightCyclicShiftIterate (i.val / shiftHeight) x))
        (fun i j b x =>
          constraint i j b (rightCyclicShiftIterate (j.val + i.val / shiftHeight) x)) := by
  funext x s
  cases s with
  | inl i => rfl
  | inr q =>
      rcases q with ⟨i, j, b⟩
      rfl

theorem rightCyclicShiftIterate_rightCyclicShift
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) :
    rightCyclicShiftIterate k (rightCyclicShift x) =
      rightCyclicShift (rightCyclicShiftIterate k x) := by
  change (rightCyclicShift (F := F))^[k] (rightCyclicShift x) =
    rightCyclicShift ((rightCyclicShift (F := F))^[k] x)
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

/-- The global relabeling `Π ↦ Π ∘ S`.

The Edge-Consistency readback holds with shift exponent `⌊i/h⌋` when the queried line is parallel
to the first axis (`structuredNeighborOneAt_shifted_update`) and with exponent `⌊i/h⌋ + 1` when it
is parallel to the last axis (`structuredNeighborOneAt_shifted_update_last`), the convention
`AlgebraicTestRandom.edgeFiber` uses. The two conventions differ by one global relabeling of the
bundled oracle, and this theorem identifies it: precomposing every component table with `S` is the
same as precomposing the whole bundle with `S`.

With `farFromTotalDegree_comp_rightCyclicShiftIterate`, the relabeling does not affect the
Low-Degree alternative: a component far from the bounded-total-degree code stays far. -/
theorem bundledPhysicalFieldOracle_precomp_shift
    {F : Type*} {l m : ℕ} (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) :
    bundledPhysicalFieldOracle shiftHeight
        (fun i z => assignment i (rightCyclicShift z))
        (fun i j b z => constraint i j b (rightCyclicShift z)) x =
      bundledPhysicalFieldOracle shiftHeight assignment constraint (rightCyclicShift x) := by
  funext s
  cases s with
  | inl i =>
      change assignment i (rightCyclicShift (rightCyclicShiftIterate _ x)) =
        assignment i (rightCyclicShiftIterate _ (rightCyclicShift x))
      rw [rightCyclicShiftIterate_rightCyclicShift]
  | inr q =>
      rcases q with ⟨i, j, b⟩
      change constraint i j b (rightCyclicShift (rightCyclicShiftIterate _ x)) =
        constraint i j b (rightCyclicShiftIterate _ (rightCyclicShift x))
      rw [rightCyclicShiftIterate_rightCyclicShift]

/-- Claim 8.1 for a shifted bundle coordinate at general ambient dimension.

The §8.2 case analysis (`lowDegreeAlternative_or_correctedTables`) supplies farness of an
assignment or constraint oracle `A` from the polynomials of total degree `(n + 1)·d`; the bundle
stores `A ∘ S^k`. There is `α > 0` such that, under the listed conditions and `2ε ≤ α`, if `A` is
`2³²·ε`-far from total degree `(n + 1)·d`, then the expected distance of `A ∘ S^k` restricted to a
random canonical line from degree-`d` line polynomials is at least `2ε`. The proof applies
`exists_claim81_lowDegreeTestConstant` to `A ∘ S^k`, which is far by
`farFromTotalDegree_comp_rightCyclicShiftIterate`.

Constants: the farness premise is `2³²·ε`, not the paper's `8ε`; the degree condition is
`5 * d ≤ |F|`, not `3 * d ≤ |F|`; and `|Y| ≤ |F|^(n+1)` is required. All three come from
`exists_claim81_lowDegreeTestConstant`, hence from `PCP.BGHSV04.exists_bsvwLowDegreeTestConstant`,
whose docstring explains each. -/
theorem exists_claim81_shiftedBundleCoordinate_constant :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (n d k : ℕ) (lambda ε : ℝ)
        (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
        (A : (Fin (n + 1) → F) → F),
        (∀ y : Y, direction y (pivot y) ≠ 0) →
        5 * d ≤ Fintype.card F →
        ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F →
        0 ≤ lambda →
        finiteFieldSmallBias (F := F) direction lambda →
        lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F) →
        (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1) →
        0 < ε →
        2 * ε ≤ α →
        (2 ^ 32 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin (n + 1) → F) → F |
              ∃ Q : MvPolynomial (Fin (n + 1)) F,
                Q.totalDegree ≤ (n + 1) * d ∧ v = fun x => MvPolynomial.eval x Q} A →
        2 * ε ≤
          Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
            distanceToCode
              {v : F → F | lowDegreeLineAccepts d v}
              (fun t =>
                A (rightCyclicShiftIterate k
                  (canonicalLinePoint direction pivot line t)))) := by
  obtain ⟨α, hα, hclaim⟩ := exists_claim81_lowDegreeTestConstant
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ Y _ _ n d k lambda ε direction pivot A hdir hd hdim hlambda0 hbias hlambda hcardY hε
    hεα hcodefar
  exact hclaim F Y n d lambda ε direction pivot
    (fun x => A (rightCyclicShiftIterate k x)) hdir hd hdim hlambda0 hbias hlambda hcardY hε hεα
    (farFromTotalDegree_comp_rightCyclicShiftIterate A k
      (farFromTotalDegree_of_distanceToCode_ge A hcodefar))

end

end
end PCP.BGHSV04
