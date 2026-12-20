import PCP.HarshaSudan.GapPCS.Circuit
import PCP.HarshaSudan.GapPCS.PolynomialEvolution
import PCP.Verifier.ThreeSAT

/-!
# Appendix B.2: hardness of `GapPCS` — Lemma 29 and Proposition 30

> Prahladh Harsha, Madhu Sudan, *Small PCPs with low query complexity*, ECCC TR00-061.

This file formalizes **Appendix B.2**: the bundling of the polynomial
evolution `p_0, …, p_{m+1}` into a single polynomial `p : 𝔽^{m+1} → 𝔽`,
**Lemma 29** and **Proposition 30**.  The corrected composition for **Lemma 10**, which reduces
from `AP′` directly, is in the module `PCP.HarshaSudan.AP.PrimeGapPCSCircuit`.

## Main definitions

* `PCP.HarshaSudan.peSelector` — the selectors `δ_i` of Appendix B.2, written directly as
  polynomials in the first variable of `𝔽^{m+1}` (see the modelling note below).
* `PCP.HarshaSudan.bundlePolynomials` — `p(v, x̄) = ∑_{i=0}^{m+1} δ_i(v)·p_i(x̄)`.
* `PCP.HarshaSudan.sliceCoord`, `PCP.HarshaSudan.peSlice` — the inverse operation, `p ↦ p(f_i, ·)`.
* `PCP.HarshaSudan.apGapPCSInstance` — the `GapPCS_{ε,m+1,b,q}` instance built from an `AP_{m,h}`
  instance.

## Main results

* `PCP.HarshaSudan.prop27_soundness_uniform` — Proposition 27's soundness with a **uniform**
  degree bound; see errata 4 below for why `PolynomialEvolution.prop27_soundness` cannot be used
  as stated.
* `PCP.HarshaSudan.prop30_completeness`, `PCP.HarshaSudan.prop30_soundness` — **Proposition 30**.
* `PCP.HarshaSudan.apInstance_reduces_to_gapPCS` — **Lemma 29**.

## Modelling notes

* **The selectors `δ_i`.**  Appendix B.2 specifies `δ_i` as "the unique polynomial of degree
  at most `m+1`" with `δ_i(f_i) = 1` and `δ_i|_{F_{m+1} - f_i} = 0`, i.e. the Lagrange basis
  polynomial for the `m+2` nodes `f_0, …, f_{m+1}`.  We write that basis polynomial out as the
  explicit product `∏_{j≠i} (v - f_j)/(f_i - f_j)` *directly* in the variable `X 0` of
  `MvPolynomial (Fin (m+1)) 𝔽`, rather than building a `Polynomial 𝔽` with
  `Lagrange.interpolate` and pushing it forward: the product form is exactly `Lagrange.basis`, and
  keeping it multivariate avoids a layer of `Polynomial.aeval`-transport in every proof below.
* **The soundness side speaks of `AcceptsOver`.**  Errata 2 of the module
  `PCP.HarshaSudan.GapPCS.PolynomialEvolution` shows that the `PE ⇒ AP` direction of Lemma 26
  is *false* as stated, because the
  polynomial `p_0` restricted to `H^m` is only an `𝔽`-valued assignment.  Everything built on it
  inherits this: Proposition 30's soundness and Lemma 29's soundness half conclude
  `I.AcceptsOver ι`, not `I.Accepts`.

## Errata in Appendix B.2

1. **The set `F_l`**: "`F_l = {f_0, …, f_{m+1}}`" — the subscript `l` is undefined (`l` is the
   number of rules of a `PE` instance, Definition 25); the set is called `F_{m+1}` two lines later.
2. **The degree of `p`**: "the polynomial `p` is of degree at most `cmh + m`" — it is `cmh + (m+1)`.
   There are `m+2` selectors `δ_0, …, δ_{m+1}`, and each is the Lagrange basis polynomial through
   `m+2` nodes, hence of degree `m+1` (as the paper itself says), not `m`.
   Combined with errata 5 of `PCP.HarshaSudan.GapPCS.PolynomialEvolution` (Proposition 27's
   completeness only gives `deg p_i ≤ (c+1)mh`, not `cmh`), the degree of the bundled
   polynomial is
   `d = (c+1)mh + (m+1)`, and the paper's chain `cmh + m ≤ 2cmh ≤ b` must be replaced by the
   hypothesis `(c+1)mh + (m+1) ≤ b`.  `apInstance_reduces_to_gapPCS` takes exactly that.
3. **Proof of Proposition 30**: the soundness chain "`ε ≥ b/q ≥ 2cmh/q ≥ (c+1)mh/q`" needs
   `2c ≥ c+1`, i.e. `c ≥ 1`.  `c` is the total degree of `ψ`, and Definition 7 does not exclude
   `c = 0` (a constant `ψ`: then `AP` is trivially satisfiable or trivially unsatisfiable, but it
   is still a legal instance).  The statements here take the threshold as an explicit hypothesis
   instead of the paper's chain, so they need no hypothesis `c ≥ 1`; the paper's displayed chain
   is invalid at `c = 0`.
4. **The bundling destroys the per-index degree bounds, and the paper's Proposition 30 soundness
   does not type-check against Proposition 27.**  Proposition 27's soundness (Appendix B.1)
   assumes `deg p_0 ≤ mh` and `deg p_1, …, deg p_{m+1} ≤ cmh`.  Proposition 30's soundness
   starts from a *bundled* `p` of total degree `≤ d`; all that gives about the
   slices `p_i = p(f_i, ·)` is `deg p_i ≤ d = cmh + (m+1)`, which is **larger** than both of
   Proposition 27's hypotheses (`mh` for `p_0`, `cmh` for the rest).  So Proposition 27 cannot be
   applied as stated, and the paper's remark "if at least `(c+1)mh/q` fraction of the constraints
   are satisfied, then the soundness condition in Proposition 27 implies …" is not justified.
   The fix used here is `prop27_soundness_uniform` below: soundness holds with a *uniform* degree
   bound `D` on all of `p_0, …, p_{m+1}`, at the raised Schwartz threshold
   `max(c·D, D + h)/q`.  Instantiated at `D = d ≈ (c+1)mh`, the threshold is
   `≈ c(c+1)mh/q`, so the field-size requirement becomes `q ≥ c(c+1)mh/ε` — *quadratic* in `c`,
   not the paper's `q ≥ 2cmh/ε`.
5. **Lemma 10 (§3.2) versus Lemma 29: an off-by-one in the dimension.**  Lemma 29 reduces
   `AP_{m,h}` to `GapPCS_{ε,m+1,b,q}`, so Lemma 8 followed by Lemma 29 produces a `GapPCS`
   instance in dimension `m+1`, whereas Lemma 10 claims dimension `m`.  Moreover Lemma 10's
   hypothesis `(b/m)^{m-c₁} ≥ n` absorbs Lemma 29's multiplicative constant (`b ≥ 2cmh`,
   i.e. `h ≈ b/(2cm)`) into the exponent offset `c₁`: substituting `h = b/(2cm)` into Lemma 8's
   `h^{m-c} ≥ n` gives `(b/(2cm))^{m-c} ≥ n`, which is *not* implied by `(b/m)^{m-c₁} ≥ n` for any
   fixed `c₁` (the factor `2c` is raised to the power `m - c`).
6. **Lemma 10 (§3.2)**: "`q(n)^{m(n)} = O(n^{1+o(n)})`" — `o(n)` is a typo for `o(1)`; compare
   the correct `n^{1+o(1)}` in §3.1 and Appendix A.3.  The statements here use the
   explicit cardinality `q^m` of the constraint index set instead, so no `o`-notation appears.
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators

noncomputable section

/-! ## The selectors `δ_i` and the bundled polynomial -/

section Bundle

variable {F : Type*} [Field F] [DecidableEq F] {m : ℕ}

/-- The selector `δ_i` of Appendix B.2: the Lagrange basis polynomial through the `m+2` nodes
`f_0, …, f_{m+1}`, written in the first variable of `𝔽^{m+1}`.  It has degree `m+1` and satisfies
`δ_i(f_j) = 1` if `j = i` and `0` otherwise. -/
def peSelector (m : ℕ) (fs : Fin (m + 2) → F) (i : Fin (m + 2)) : MvPolynomial (Fin (m + 1)) F :=
  ∏ j ∈ Finset.univ.erase i,
    MvPolynomial.C (fs i - fs j)⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C (fs j))

/-- `p(v, x̄) = ∑_{i=0}^{m+1} δ_i(v)·p_i(x̄)`. -/
def bundlePolynomials (m : ℕ) (fs : Fin (m + 2) → F)
    (p : Fin (m + 2) → MvPolynomial (Fin m) F) : MvPolynomial (Fin (m + 1)) F :=
  ∑ i, peSelector m fs i * MvPolynomial.rename Fin.succ (p i)

/-- The `v = a` slice of a polynomial on `𝔽^{m+1}`. -/
def sliceCoord (a : F) (p : MvPolynomial (Fin (m + 1)) F) : MvPolynomial (Fin m) F :=
  MvPolynomial.bind₁ (Fin.cases (MvPolynomial.C a) MvPolynomial.X) p

omit [DecidableEq F] in
theorem eval_sliceCoord (a : F) (p : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F) :
    MvPolynomial.eval x (sliceCoord a p) = MvPolynomial.eval (Fin.cons a x) p := by
  have hfun : (fun k : Fin (m + 1) => MvPolynomial.eval x
      ((Fin.cases (MvPolynomial.C a) MvPolynomial.X :
        Fin (m + 1) → MvPolynomial (Fin m) F) k))
      = (Fin.cons a x : Fin (m + 1) → F) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp
    · intro j; simp
  rw [sliceCoord, eval_bind₁', hfun]

omit [DecidableEq F] in
theorem totalDegree_sliceCoord_le (a : F) (p : MvPolynomial (Fin (m + 1)) F) :
    (sliceCoord a p).totalDegree ≤ p.totalDegree := by
  have hcoord : ∀ k : Fin (m + 1),
      ((Fin.cases (MvPolynomial.C a) MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin m) F)
        k).totalDegree ≤ 1 := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simp
    · intro j
      simp
  have h := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (R := F) (σ := Fin (m + 1)) (τ := Fin m)
    (Fin.cases (MvPolynomial.C a) MvPolynomial.X) (D := 1) hcoord p
  rw [MvPolynomial.aeval_eq_bind₁] at h
  simpa [sliceCoord] using h

omit [DecidableEq F] in
/-- Slicing the selector `δ_{i'}` at the node `f_i` gives `1` if `i' = i` and `0` otherwise. -/
theorem sliceCoord_peSelector (fs : Fin (m + 2) → F) (hfs : Function.Injective fs)
    (i i' : Fin (m + 2)) :
    sliceCoord (fs i) (peSelector m fs i') = if i' = i then 1 else 0 := by
  classical
  have hprod : sliceCoord (fs i) (peSelector m fs i')
      = ∏ j ∈ Finset.univ.erase i',
        MvPolynomial.C ((fs i' - fs j)⁻¹ * (fs i - fs j)) := by
    rw [peSelector, sliceCoord, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [map_mul, map_sub, mul_comm, MvPolynomial.bind₁_X_right]
  rw [hprod]
  by_cases hii : i' = i
  · subst hii
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun j hj => ?_
    have hne : fs i' - fs j ≠ 0 := by
      intro h
      exact (Finset.ne_of_mem_erase hj) (hfs (sub_eq_zero.mp h)).symm
    rw [inv_mul_cancel₀ hne, map_one]
  · rw [ite_eq_right hii]
    refine Finset.prod_eq_zero (i := i) (Finset.mem_erase.mpr ⟨fun h => hii h.symm, by simp⟩) ?_
    simp

omit [DecidableEq F] in
/-- The bundled polynomial recovers each `p_i`: its `f_i`-slice is `p_i`. -/
theorem sliceCoord_bundlePolynomials (fs : Fin (m + 2) → F) (hfs : Function.Injective fs)
    (p : Fin (m + 2) → MvPolynomial (Fin m) F) (i : Fin (m + 2)) :
    sliceCoord (fs i) (bundlePolynomials m fs p) = p i := by
  classical
  rw [bundlePolynomials, sliceCoord, map_sum]
  have hterm : ∀ i' : Fin (m + 2),
      MvPolynomial.bind₁ (Fin.cases (MvPolynomial.C (fs i)) MvPolynomial.X)
          (peSelector m fs i' * MvPolynomial.rename Fin.succ (p i'))
        = (if i' = i then 1 else 0) * p i' := by
    intro i'
    rw [map_mul]
    congr 1
    · exact sliceCoord_peSelector fs hfs i i'
    · rw [MvPolynomial.bind₁_rename]
      have : (fun k : Fin m =>
          (Fin.cases (MvPolynomial.C (fs i)) MvPolynomial.X :
            Fin (m + 1) → MvPolynomial (Fin m) F) (Fin.succ k)) = MvPolynomial.X := by
        funext k; simp
      rw [show ((Fin.cases (MvPolynomial.C (fs i)) MvPolynomial.X :
          Fin (m + 1) → MvPolynomial (Fin m) F) ∘ Fin.succ) = MvPolynomial.X from this]
      rw [MvPolynomial.bind₁_X_left]; simp
  rw [Finset.sum_congr rfl fun i' _ => hterm i']
  simp

omit [DecidableEq F] in
theorem eval_bundlePolynomials_at_node (fs : Fin (m + 2) → F) (hfs : Function.Injective fs)
    (p : Fin (m + 2) → MvPolynomial (Fin m) F) (i : Fin (m + 2)) (x : Fin m → F) :
    MvPolynomial.eval (Fin.cons (fs i) x) (bundlePolynomials m fs p)
      = MvPolynomial.eval x (p i) := by
  rw [← eval_sliceCoord, sliceCoord_bundlePolynomials fs hfs p i]

omit [DecidableEq F] in
theorem totalDegree_peSelector_le (fs : Fin (m + 2) → F) (i : Fin (m + 2)) :
    (peSelector m fs i).totalDegree ≤ m + 1 := by
  classical
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hfac : ∀ j ∈ Finset.univ.erase i,
      (MvPolynomial.C (fs i - fs j)⁻¹ *
        (MvPolynomial.X 0 - MvPolynomial.C (fs j) : MvPolynomial (Fin (m + 1)) F)).totalDegree
        ≤ 1 := by
    intro j _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.C (fs i - fs j)⁻¹ :
        MvPolynomial (Fin (m + 1)) F).totalDegree = 0 := MvPolynomial.totalDegree_C _
    have h2 : ((MvPolynomial.X 0 - MvPolynomial.C (fs j) :
        MvPolynomial (Fin (m + 1)) F)).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans ?_
      have hX : (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) F).totalDegree = 1 :=
        MvPolynomial.totalDegree_X _
      have hC : (MvPolynomial.C (fs j) : MvPolynomial (Fin (m + 1)) F).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      omega
    omega
  refine (Finset.sum_le_sum hfac).trans ?_
  simp [Finset.card_erase_of_mem]

omit [DecidableEq F] in
omit [DecidableEq F] in
theorem totalDegree_bundlePolynomials_le (fs : Fin (m + 2) → F)
    (p : Fin (m + 2) → MvPolynomial (Fin m) F) (D : ℕ) (hp : ∀ i, (p i).totalDegree ≤ D) :
    (bundlePolynomials m fs p).totalDegree ≤ D + (m + 1) := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_peSelector_le fs i
  have h2 : (MvPolynomial.rename Fin.succ (p i)).totalDegree ≤ D :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hp i)
  omega

/-- The nodes `f_0, …, f_{m+1}`, read as a function on `ℕ` (indices past `m+1` are clamped), so
that the evolution `p_0, …, p_{m+1}`, indexed by `ℕ` in
`PCP.HarshaSudan.GapPCS.PolynomialEvolution`, can be read off the bundled polynomial. -/
def fsNat (fs : Fin (m + 2) → F) (k : ℕ) : F := fs ⟨min k (m + 1), by omega⟩

omit [Field F] [DecidableEq F] in
@[simp] theorem fsNat_coe (fs : Fin (m + 2) → F) (i : Fin (m + 2)) :
    fsNat fs (i : ℕ) = fs i := by
  have hle : (i : ℕ) ≤ m + 1 := by omega
  simp only [fsNat, Nat.min_eq_left hle]

/-- The `k`-th polynomial of the evolution, read off the bundled polynomial. -/
def peSlice (fs : Fin (m + 2) → F) (p : MvPolynomial (Fin (m + 1)) F) (k : ℕ) :
    MvPolynomial (Fin m) F :=
  sliceCoord (fsNat fs k) p

omit [DecidableEq F] in
theorem totalDegree_peSlice_le (fs : Fin (m + 2) → F) (p : MvPolynomial (Fin (m + 1)) F)
    (k : ℕ) : (peSlice fs p k).totalDegree ≤ p.totalDegree :=
  totalDegree_sliceCoord_le _ _

omit [DecidableEq F] in
omit [DecidableEq F] in
theorem peSlice_bundlePolynomials (fs : Fin (m + 2) → F) (hfs : Function.Injective fs)
    (p : Fin (m + 2) → MvPolynomial (Fin m) F) (i : Fin (m + 2)) :
    peSlice fs (bundlePolynomials m fs p) (i : ℕ) = p i := by
  rw [peSlice, fsNat_coe, sliceCoord_bundlePolynomials fs hfs p i]

end Bundle

/-! ## Proposition 27's soundness with a uniform degree bound (errata 4) -/

section UniformSoundness

variable {H : Type*} [Field H] [Fintype H] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {m : ℕ}

/-- The forward direction of Lemma 26 (`PCP.HarshaSudan.apInstance_reduces_to_pe`) **without** any
degree hypothesis on `p₀`: the degree bound is discarded in that direction of the proof, but is
part of the statement there, and Proposition 30's soundness cannot supply it (errata 4). -/
theorem acceptsOver_of_peIterate_eq_zero (ι : H →+* F) (I : APInstance H m)
    (hHF : Fintype.card H < Fintype.card F) (p₀ : MvPolynomial (Fin m) F)
    (hzero : peIterate (apRules ι I) p₀ (m + 1) = 0) :
    I.AcceptsOver ι := by
  have hall : ∀ x ∈ Fintype.piFinset (apGrid ι m m),
      MvPolynomial.eval x (peIterate (apRules ι I) p₀ (m + 1)) = 0 := by
    intro x _
    rw [hzero]
    simp
  have h0 := (peIterate_apRules_vanishesOn_iff ι I hHF p₀ m le_rfl).1 hall
  rw [apGrid_zero, peIterate_apRules_one] at h0
  exact ⟨_, (apRules_zero_vanishesOn_grid_iff ι I p₀).1 h0⟩

/-- The Schwartz threshold of `prop27_soundness_uniform`: with a uniform degree bound `D` on all
of `p_0, …, p_{m+1}`, every `R_i^{p_{i-1}}` has degree at most `max (c·D) (D + h)`. -/
def peUniformThreshold (I : APInstance H m) (D : ℕ) : ℕ :=
  max (I.psiDeg * D) (D + Fintype.card H)

omit [Fintype F] in
theorem totalDegree_apRules_apply_le_uniform (ι : H →+* F) (I : APInstance H m) (D : ℕ)
    (hmh : m * Fintype.card H ≤ D) (p : ℕ → MvPolynomial (Fin m) F)
    (hD : ∀ k, k ≤ m + 1 → (p k).totalDegree ≤ D) (i : Fin (m + 1)) :
    (apRules ι I i (p (i : ℕ))).totalDegree ≤ peUniformThreshold I D := by
  refine Fin.cases ?_ ?_ i
  · have h := totalDegree_ruleOne_le (c := I.psiDeg) (e := D)
      (apThat ι I) (apPsiHat ι I) (apRhoHat ι I) (p 0)
      (totalDegree_apPsiHat_le ι I) ((totalDegree_apThat_le ι I).trans hmh)
      (hD 0 (by omega))
    rw [show ((0 : Fin (m + 1)) : ℕ) = 0 from rfl, apRules_zero]
    exact h.trans (le_max_left _ _)
  · intro j
    rw [apRules_succ]
    have hval : ((j.succ : Fin (m + 1)) : ℕ) = (j : ℕ) + 1 := rfl
    rw [hval]
    have h := totalDegree_zeroAmplifyRule_le (gridOf ι) (gridEnum ι) j (p ((j : ℕ) + 1))
    rw [card_gridOf] at h
    have h2 := hD ((j : ℕ) + 1) (by omega)
    exact (h.trans (by omega)).trans (le_max_right _ _)

/-- **Proposition 27, Soundness, with a uniform degree bound** (Appendix B.1, corrected;
see errata 4 in the module docstring).

`PCP.HarshaSudan.prop27_soundness` assumes the per-index bounds `deg p_0 ≤ mh` and
`deg p_i ≤ c·mh`, which the bundling of Lemma 29 cannot supply.  This variant assumes only a
single bound `D` on all the `p_k`, at the correspondingly raised Schwartz threshold. -/
theorem prop27_soundness_uniform (ι : H →+* F) (I : APInstance H m)
    (hHF : Fintype.card H < Fintype.card F) (D : ℕ) (hmh : m * Fintype.card H ≤ D)
    (p : ℕ → MvPolynomial (Fin m) F) (hD : ∀ k, k ≤ m + 1 → (p k).totalDegree ≤ D)
    (hstep : ∀ i : Fin (m + 1),
      ((peUniformThreshold I D : ℕ) : ℝ) / (Fintype.card F : ℝ)
        < Probability.eventProb (fun x : Fin m → F =>
            MvPolynomial.eval x (p ((i : ℕ) + 1))
              = MvPolynomial.eval x (apRules ι I i (p (i : ℕ)))))
    (hzero : ((peUniformThreshold I D : ℕ) : ℝ) / (Fintype.card F : ℝ)
        < Probability.eventProb (fun x : Fin m → F => MvPolynomial.eval x (p (m + 1)) = 0)) :
    I.AcceptsOver ι := by
  have hDθ : D ≤ peUniformThreshold I D := le_trans (by omega) (le_max_right _ _)
  -- Step 1: every step is an exact identity of polynomials (Schwartz's Lemma).
  have hEq : ∀ i : Fin (m + 1), p ((i : ℕ) + 1) = apRules ι I i (p (i : ℕ)) := by
    intro i
    refine eq_of_totalDegree_sub_le_of_eventProb_lt _ _ ?_ (hstep i)
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    have h1 := hD ((i : ℕ) + 1) (by omega)
    have h2 := totalDegree_apRules_apply_le_uniform ι I D hmh p hD i
    exact max_le (h1.trans hDθ) h2
  -- Step 2: the `p k` are exactly the evolution of `p 0`.
  have hchain : ∀ k, k ≤ m + 1 → p k = peIterate (apRules ι I) (p 0) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < m + 1 := by omega
      have hstepk := hEq ⟨k, hk'⟩
      rw [show ((⟨k, hk'⟩ : Fin (m + 1)) : ℕ) = k from rfl] at hstepk
      rw [hstepk, ih (by omega), peIterate_succ _ _ hk']
  -- Step 3: the final polynomial is identically zero.
  have hlast : p (m + 1) = 0 := by
    refine eq_zero_of_totalDegree_le_of_eventProb_lt _ ?_ hzero
    exact (hD (m + 1) le_rfl).trans hDθ
  refine acceptsOver_of_peIterate_eq_zero ι I hHF (p 0) ?_
  rw [← hchain (m + 1) le_rfl]
  exact hlast

end UniformSoundness

/-! ## The `GapPCS` instance of Lemma 29 -/

section Lemma29

variable {H : Type*} [Field H] [Fintype H] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {m : ℕ}

/-- The enumeration `h_1, …, h_{|H|}` of the grid, as plain field elements. -/
def apGridEnumVal (ι : H →+* F) (l : Fin (gridOf ι).card) : F :=
  ((gridEnum ι l : {x // x ∈ gridOf ι}) : F)

/-- The constraint index set of the `GapPCS` instance is `𝔽^m`, of size `t = q^m`. -/
def pointEquiv (m : ℕ) (F : Type*) [Fintype F] [DecidableEq F] :
    (Fin m → F) ≃ Fin (Fintype.card F ^ m) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin])

omit [Fintype F] [DecidableEq F] in
/-- Every exponent occurring in `ψ̂` is bounded by `deg ψ`. -/
theorem exponent_apPsiHat_le (ι : H →+* F) (I : APInstance H m)
    {d : Fin 7 →₀ ℕ} (hd : d ∈ (apPsiHat ι I).support) (i : Fin 7) : d i ≤ I.psiDeg :=
  ((MvPolynomial.monomial_le_degreeOf i hd).trans
    (MvPolynomial.degreeOf_le_totalDegree _ i)).trans (totalDegree_apPsiHat_le ι I)

/-- The circuit-size bound `s` of the `GapPCS` instance `apGapPCSInstance`: the bound
`gapPCSCircuitSizeBound` at `h = |H|`, `q = |F|` and the size of the circuit for `ψ̂`. -/
def apGapPCSSize (ι : H →+* F) (I : APInstance H m) : ℕ :=
  gapPCSCircuitSizeBound m (gridOf ι).card (Fintype.card F)
    ((apPsiHat ι I).support.card * (7 * (2 * I.psiDeg + 2) + 4) + 1)

/-- **The `GapPCS_{ε,m+1,b,q}` instance of Lemma 29**: one constraint
`C_x` per point `x ∈ 𝔽^m`. -/
def apGapPCSInstance (ι : H →+* F) (I : APInstance H m) (fs : Fin (m + 2) → F) :
    GapPCSInstance F (m + 1) (gapPCSQueryCount m (gridOf ι).card) (apGapPCSSize ι I)
      (Fintype.card F ^ m) where
  A j := gapPCSConstraintCircuit m (gridOf ι).card (apThat ι I) (apPsiHat ι I)
      ((pointEquiv m F).symm j)
  A_size_le := fun _ => size_gapPCSConstraintCircuit_le _ _ _ _ _ I.psiDeg
      (fun _ hd i => exponent_apPsiHat_le ι I hd i)
  x j := constraintQueryPoints m (gridOf ι).card fs (apGridEnumVal ι) (apRhoHat ι I)
      ((pointEquiv m F).symm j)

/-- The constraint `C_x`, phrased on the slices of the bundled polynomial: this is
the paper's `C_x`, verbatim. -/
def PEConstraintAt (ι : H →+* F) (I : APInstance H m) (fs : Fin (m + 2) → F)
    (p : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F) : Prop :=
  MvPolynomial.eval x (peSlice fs p (m + 1)) = 0 ∧
    ∀ i : Fin (m + 1), MvPolynomial.eval x (peSlice fs p ((i : ℕ) + 1))
      = MvPolynomial.eval x (apRules ι I i (peSlice fs p (i : ℕ)))

omit [Fintype F] in
/-- The constraint circuit's view of the bundled polynomial *is* the paper's constraint `C_x`
on the evolution `p_0, …, p_{m+1}`. -/
theorem constraintHolds_iff (ι : H →+* F) (I : APInstance H m) (fs : Fin (m + 2) → F)
    (p : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F)
    (w : QueryIdx m (gridOf ι).card → F)
    (hw : ∀ a, w a = MvPolynomial.eval
      (queryPoint m (gridOf ι).card fs (apGridEnumVal ι) (apRhoHat ι I) x a) p) :
    ConstraintHolds m (gridOf ι).card (apThat ι I) (apPsiHat ι I) x w
      ↔ PEConstraintAt ι I fs p x := by
  have hnode : ∀ (i : Fin (m + 2)) (y : Fin m → F),
      MvPolynomial.eval (Fin.cons (fs i) y) p
        = MvPolynomial.eval y (peSlice fs p (i : ℕ)) := by
    intro i y
    rw [peSlice, fsNat_coe, eval_sliceCoord]
  have hA : w (Sum.inl (Fin.last (m + 1)))
      = MvPolynomial.eval x (peSlice fs p (m + 1)) := by
    rw [hw]; exact hnode (Fin.last (m + 1)) x
  have hB : ∀ i : Fin (m + 1),
      w (Sum.inl i.succ) = MvPolynomial.eval x (peSlice fs p ((i : ℕ) + 1)) := by
    intro i; rw [hw]; exact hnode i.succ x
  have hC : ∀ i : Fin (m + 1),
      (Fin.cases (motive := fun _ : Fin (m + 1) => F)
        (MvPolynomial.eval
          (Fin.cons (MvPolynomial.eval x (apThat ι I))
            (fun j : Fin 6 => w (Sum.inr (Sum.inl j))) : Fin 7 → F) (apPsiHat ι I))
        (fun j : Fin m => ∑ l : Fin (gridOf ι).card,
          w (Sum.inr (Sum.inr (Sum.inl (j, l)))) * x j ^ ((l : ℕ) + 1))
        i)
      = MvPolynomial.eval x (apRules ι I i (peSlice fs p (i : ℕ))) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · have hfun : (Fin.cons (MvPolynomial.eval x (apThat ι I))
          (fun j : Fin 6 => w (Sum.inr (Sum.inl j))) : Fin 7 → F)
          = (Fin.cons (MvPolynomial.eval x (apThat ι I))
              (fun j : Fin 6 => MvPolynomial.eval ((apRhoHat ι I j).mulVec x)
                (peSlice fs p 0)) : Fin 7 → F) := by
        funext k
        refine Fin.cases ?_ ?_ k
        · simp
        · intro j
          simp only [Fin.cons_succ]
          rw [hw]
          exact hnode 0 _
      rw [Fin.cases_zero, hfun, show ((0 : Fin (m + 1)) : ℕ) = 0 from rfl, apRules_zero,
        eval_ruleOne]
    · intro j
      rw [Fin.cases_succ, show ((j.succ : Fin (m + 1)) : ℕ) = (j : ℕ) + 1 from rfl,
        apRules_succ, eval_zeroAmplifyRule]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hw]
      exact congrArg (fun z : F => z * x j ^ ((l : ℕ) + 1)) (hnode j.castSucc.succ _)
  constructor
  · rintro ⟨h0, hstep⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [← hA]; exact h0
    · rw [← hB i, ← hC i]; exact hstep i
  · rintro ⟨h0, hstep⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [hA]; exact h0
    · rw [hB i, hC i]; exact hstep i

theorem satisfiesAt_iff (ι : H →+* F) (I : APInstance H m) (fs : Fin (m + 2) → F)
    (p : MvPolynomial (Fin (m + 1)) F) (j : Fin (Fintype.card F ^ m)) :
    (apGapPCSInstance ι I fs).SatisfiesAt p j
      ↔ PEConstraintAt ι I fs p ((pointEquiv m F).symm j) := by
  refine Iff.trans ?_ (constraintHolds_iff ι I fs p ((pointEquiv m F).symm j) _ (fun a => rfl))
  exact eval_gapPCSConstraintCircuit m (gridOf ι).card (apThat ι I) (apPsiHat ι I)
    ((pointEquiv m F).symm j)
    (fun a => MvPolynomial.eval (queryPoint m (gridOf ι).card fs (apGridEnumVal ι)
      (apRhoHat ι I) ((pointEquiv m F).symm j) a) p)

theorem satisfiedFraction_eq (ι : H →+* F) (I : APInstance H m) (fs : Fin (m + 2) → F)
    (p : MvPolynomial (Fin (m + 1)) F) :
    (apGapPCSInstance ι I fs).satisfiedFraction p
      = Probability.eventProb (fun x : Fin m → F => PEConstraintAt ι I fs p x) := by
  refine (Probability.eventProb_equiv (pointEquiv m F) (fun x => PEConstraintAt ι I fs p x)
    ((apGapPCSInstance ι I fs).SatisfiesAt p) fun x => ?_).symm
  rw [satisfiesAt_iff, Equiv.symm_apply_apply]

/-! ## Proposition 30 -/

/-- **Proposition 30, Completeness**.  The degree bound is
`(c+1)mh + (m+1)`, not the paper's `cmh + m`; see errata 2 in the module docstring. -/
theorem prop30_completeness (ι : H →+* F) (hm : 0 < m) (I : APInstance H m)
    (fs : Fin (m + 2) → F) (hfs : Function.Injective fs)
    (hq : (I.psiDeg + 1) * m * Fintype.card H < Fintype.card F) (hI : I.Accepts) :
    (apGapPCSInstance ι I fs).IsYes ((I.psiDeg + 1) * m * Fintype.card H + (m + 1)) := by
  obtain ⟨p₀, hdeg, hall, hzero⟩ := prop27_completeness ι hm I hq hI
  set D := (I.psiDeg + 1) * m * Fintype.card H with hD
  set pf : Fin (m + 2) → MvPolynomial (Fin m) F :=
    fun i => peIterate (apRules ι I) p₀ (i : ℕ) with hpfdef
  have hpf : ∀ i : Fin (m + 2), (pf i).totalDegree ≤ D := by
    intro i
    have hlt : (i : ℕ) < m + 2 := i.isLt
    by_cases hi : (i : ℕ) = 0
    · have h0 : pf i = p₀ := by simp [hpfdef, hi]
      rw [h0]
      refine hdeg.trans ?_
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
    · obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
      have hkk : pf i = peIterate (apRules ι I) p₀ (k + 1) := by simp [hpfdef, hk]
      rw [hkk]
      exact hall k (by omega)
  refine ⟨bundlePolynomials m fs pf, totalDegree_bundlePolynomials_le fs pf D hpf, fun j => ?_⟩
  rw [satisfiesAt_iff]
  have hslice : ∀ i : Fin (m + 2),
      peSlice fs (bundlePolynomials m fs pf) (i : ℕ) = pf i :=
    fun i => peSlice_bundlePolynomials fs hfs pf i
  refine ⟨?_, fun i => ?_⟩
  · have h := hslice (Fin.last (m + 1))
    rw [show ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) = m + 1 from rfl] at h
    rw [h]
    have : pf (Fin.last (m + 1)) = 0 := by
      simpa [hpfdef, show ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) = m + 1 from rfl] using hzero
    rw [this]
    simp
  · have h1 := hslice i.succ
    have h2 := hslice i.castSucc
    rw [show ((i.succ : Fin (m + 2)) : ℕ) = (i : ℕ) + 1 from rfl] at h1
    rw [show ((i.castSucc : Fin (m + 2)) : ℕ) = (i : ℕ) from rfl] at h2
    rw [h1, h2]
    have hstep : pf i.succ = apRules ι I i (pf i.castSucc) := by
      have := peIterate_succ (apRules ι I) p₀ i.isLt
      simpa [hpfdef, show ((i.succ : Fin (m + 2)) : ℕ) = (i : ℕ) + 1 from rfl,
        show ((i.castSucc : Fin (m + 2)) : ℕ) = (i : ℕ) from rfl] using this
    rw [hstep]

/-- **Proposition 30, Soundness**, in the form that holds: if some polynomial `p` of total
degree at most `d` satisfies more than an `ε`-fraction of the constraints, then `I.AcceptsOver ι`.
The conclusion is the `𝔽`-valued relaxation `AcceptsOver` (errata 2 of
`PCP.HarshaSudan.GapPCS.PolynomialEvolution`), and the threshold is the uniform-degree threshold
of `prop27_soundness_uniform` (errata 4). -/
theorem prop30_soundness (ι : H →+* F) (I : APInstance H m) (fs : Fin (m + 2) → F)
    (hHF : Fintype.card H < Fintype.card F) (d : ℕ) (hmh : m * Fintype.card H ≤ d) (ε : ℝ)
    (hε : ((peUniformThreshold I d : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (p : MvPolynomial (Fin (m + 1)) F) (hp : p.totalDegree ≤ d)
    (hsat : ε < (apGapPCSInstance ι I fs).satisfiedFraction p) :
    I.AcceptsOver ι := by
  rw [satisfiedFraction_eq] at hsat
  refine prop27_soundness_uniform ι I hHF d hmh (peSlice fs p)
    (fun k _ => (totalDegree_peSlice_le fs p k).trans hp) (fun i => ?_) ?_
  · exact lt_of_le_of_lt hε (lt_of_lt_of_le hsat (Probability.eventProb_mono fun x hx => hx.2 i))
  · exact lt_of_le_of_lt hε (lt_of_lt_of_le hsat (Probability.eventProb_mono fun x hx => hx.1))

/-! ## Lemma 29 -/

/-- The degree `d` of the bundled polynomial (corrected: errata 2). -/
def apBundleDegree (I : APInstance H m) : ℕ :=
  (I.psiDeg + 1) * m * Fintype.card H + (m + 1)

/-- **Lemma 29**: `AP_{m,h}` reduces to `GapPCS_{ε,m+1,b,q}`.

Deviations from the paper's statement, all documented in the module docstring:

* the degree bound is `d = (c+1)mh + (m+1)` (errata 2), so the paper's `b ≥ 2cmh` becomes `hdb`;
* the size bound `s ≤ b` is the circuit size of `size_gapPCSConstraintCircuit_le`, which
  carries a `log q` factor and the size of `ψ̂`'s subcircuit (errata 1 and 2 of
  `PCP.HarshaSudan.GapPCS.Circuit`), so it is taken as the hypothesis `hsb` rather than derived
  from `k ≤ b`;
* the soundness half concludes `¬ I.AcceptsOver ι → IsNo`, with the `𝔽`-valued relaxation
  (errata 2 of `PCP.HarshaSudan.GapPCS.PolynomialEvolution`);
* the field-size hypothesis is `hεq`, `peUniformThreshold I d / q ≤ ε`, replacing the paper's
  `ε ≥ b/q ≥ 2cmh/q`; the threshold is `≈ c(c+1)mh`, quadratic in `c` (errata 4). -/
theorem apInstance_reduces_to_gapPCS (ι : H →+* F) (hm : 0 < m) (I : APInstance H m)
    (fs : Fin (m + 2) → F) (hfs : Function.Injective fs)
    (hq : (I.psiDeg + 1) * m * Fintype.card H < Fintype.card F)
    (b : ℕ) (ε : ℝ)
    (hdb : apBundleDegree I ≤ b)
    (hkb : gapPCSQueryCount m (Fintype.card H) ≤ b)
    (hsb : apGapPCSSize ι I ≤ b)
    (hεq : ((peUniformThreshold I (apBundleDegree I) : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    ∃ (d k s : ℕ) (J : GapPCSInstance F (m + 1) k s (Fintype.card F ^ m)),
      d ≤ b ∧ k ≤ b ∧ s ≤ b ∧
      (I.Accepts → J.IsYes d) ∧ (¬ I.AcceptsOver ι → J.IsNo d ε) := by
  have hHF : Fintype.card H < Fintype.card F := by
    refine lt_of_le_of_lt ?_ hq
    exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨apBundleDegree I, _, _, apGapPCSInstance ι I fs, hdb, ?_, hsb, ?_, ?_⟩
  · rw [card_gridOf]; exact hkb
  · intro hI
    exact prop30_completeness ι hm I fs hfs hq hI
  · intro hno p hp
    by_contra hgt
    push Not at hgt
    exact hno (prop30_soundness ι I fs hHF (apBundleDegree I) (by
      simp only [apBundleDegree]
      have : m * Fintype.card H ≤ (I.psiDeg + 1) * m * Fintype.card H :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
      omega) ε hεq p hp hgt)

end Lemma29

end

end
end PCP.HarshaSudan
