import PCP.HarshaSudan.Varieties
import PCP.HarshaSudan.PlanePointTest
import PCP.HarshaSudan.GapPCS.Basic
import PCP.Polynomial.SchwartzZippelGrid
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Harsha–Sudan §3.4: the three-prover MIP verifier for `GapPCS`, and Claim 12

This file formalizes §3.4 of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).

It covers the three-prover MIP (multi-prover interactive proof) verifier, its completeness, and
**Claim 12**, split into the five named steps the paper's proof uses.

## The corrected verifier

The randomness is `a, b, c ∈ 𝔽^m`, an independent plane coordinate `t ∈ 𝔽²`, and
`z ∈ (𝔽 - S)^r`, modelled as `MIPRand`.  The two extra field elements repair the mismatch
between the paper's plane-point test and its later fixed-basepoint verifier.  From them:

* `℘ = ℘_{a,b,c}` is the plane `HSPlane` of `PCP.HarshaSudan.PlanePointTest`;
* `j ∈ {1,…,t}` is computed from `b` (see the errata below);
* `x = ℘.pointAt t` is the tested point;
* `α` is chosen so that `𝒱(z) = x` for `𝒱 = 𝒱_{S,α,x⃗^{(j)}}` (`Varieties.alphaOf`), giving
  `mipVariety`;
* the verifier queries `f(x)`, `f_planes(℘)` and `f_varieties(𝒱)` and accepts iff (a) `g(t)`
  agrees with `f(x)`, (b) `h(z)` agrees with `f(x)`, (c) `A_j` accepts `h(z_1),…,h(z_k)`
  (`mipAccepts`).

`FullMIPRand` and `fullMIPAccepts` give a variant whose random coordinates all range over the
whole field (so that, for `|𝔽| = 2^f`, the randomness is a uniform bit string): it samples
`z ∈ 𝔽^r` and accepts outright when some coordinate of `z` lies in `S`.

## Claim 12

`claim12_soundness` is the headline bound

`Pr[MIP accepts a NO instance] ≤ δ + 4ε/δ + 4 r|S|d / (δ(q − |S|))`,

assembled by `Probability.eventProb_union3_le_of_bounds` from the three events of the proof
(`mipEvent1`, `mipEvent2`, `mipEvent3`), the list-size bound `claim12_heavyList_card_le`, and the
purely logical rejection step `claim12_reject_of_no_event`.  `claim12_full_soundness` is the same
bound for the full-field verifier, with the extra term `r|S|/q`.

## Errata in §3.4

* **A10 (Claim 12 and its proof) — the list-size hypothesis is too weak.**  Claim 12 assumes
  `δ ≥ 2√(d/q)` and asserts "`l ≤ 4/δ` since `δ ≥ 2√(d/q)`", where `l` counts the degree-`d`
  polynomials of agreement at least `δ/2` with `f`.  The Johnson/Plotkin list-decoding bound
  `#{agreement ≥ ρ} ≤ 2/ρ` (here `Codes.reedMuller_listDecoding_card_le_two_div`) has the
  hypothesis `4·(d/q) ≤ ρ²`.  At the relevant `ρ = δ/2` that reads `4(d/q) ≤ δ²/4`, i.e.
  `16(d/q) ≤ δ²`, i.e. `δ ≥ 4√(d/q)`, twice the paper's assumption.  Under the paper's
  `δ ≥ 2√(d/q)` one only gets `4(d/q) ≤ δ²`, and even the weaker second-moment bound
  `l(ρ² − d/q) ≤ 1` is vacuous at `ρ = δ/2` (it needs `δ²/4 > d/q`, which `δ ≥ 2√(d/q)` gives
  only as `δ²/4 ≥ d/q`, an equality-permitting bound yielding no finite `l`).  We therefore
  assume the corrected `16(d/q) ≤ δ²` (`claim12_heavyList_card_le`).

* **A11a (Event 3 in the proof of Claim 12) — Event 3 needs a degree bound on the variety oracle.**
  The Schwartz step compares `P_i|_𝒱` with `h = f_varieties(𝒱)` and concludes an agreement bound
  `r k^{1/r} d / (|𝔽| − |S|)`.  That requires `h` to be a polynomial of degree at most `r|S|d` as
  well; `f_varieties` is an arbitrary adversarial oracle, and nothing in the protocol enforces this.
  (The paper's answer-size claim in §3.4 implicitly assumes it.)  We assume
  `∀ V, (fv V).totalDegree ≤ r * |S| * d` as an explicit hypothesis; the honest oracle
  `honestVarietyOracle` satisfies it.

* **A11b (proof of Claim 12) — "we reinterpret the randomness" is a bijection that must be
  proved.**  In the verifier's own order `(a, z) ↦ α`, the variety `𝒱` — hence
  `h = f_varieties(𝒱)` — depends on `a`, so `h` is *not* independent of `a` and the Schwartz
  step over `z` alone is not available.  The reinterpretation is the measure-preserving
  bijection `reinterpretEquiv`, built from `PCP.HarshaSudan.anchorAlphaEquiv`, valid precisely
  because `Z_S(z) ≠ 0` on `(𝔽 − S)^r`.

* **A11c (MIP verifier, notation) — `|S| = k^{1/r}`** tacitly assumes `k` is a perfect `r`-th power
  and `k^{1/r} ≤ q`.  As in `PCP.HarshaSudan.Varieties` we take `S : Finset 𝔽` and the
  enumeration `E : Fin k ↪ (Fin r → S)` of the grid points as given data, so all degree bounds
  read `r|S|d` instead of `r k^{1/r} d`.

* **Step 2 of the MIP verifier — "use `b, c` to compute `j`".**  The corrected Lemma 10 instance has
  ambient dimension `M = m+3` and `t = q^(m+2)`, so there cannot be a bijection from all of
  `𝔽^M` to `Fin t`.  We instead use `UniformConstraintSelector`: an exact decomposition
  `𝔽^M ≃ Fin t × Fin e` with a common fibre `Fin e`.  The canonical `dropHead` selector drops
  one coordinate and enumerates the remaining tail.  Thus the uniformity the paper only asserts
  ("`j` is fixed given `b, c`, but is distributed uniformly") is proved by `eventProb_jSel`.

* **Proof of Claim 12, rejection step** — `A_j(P_i(x_1^{(j)}, …, P_i(x_k^{(j)}) ≠ 0` has unbalanced
  parentheses, twice (the inner `P_i(x_1^{(j)}` is never closed).

* **Base-point vs. pair-space plane-point test.**  Step 1 of the MIP verifier runs the low-degree
  test at the plane's *base* point `a`, while Theorem 11 samples the pair `(℘, t)`.  For a
  triple-indexed planes oracle the fixed-basepoint claim is false: the adversarial oracle can return
  the constant polynomial `f(a)` for every triple `(a,b,c)`.  The verifier here therefore samples an
  independent `t` and tests at `℘.pointAt t`; `claim12_soundness` uses the pair-space Theorem 11
  directly.

## The low-degree test

Theorem 11, the plane-point low-degree test, is `exists_planePointLowDegreeTest` in
`PCP.HarshaSudan.PlanePointTest`, which also proves the random-extension step, the Chebyshev
estimate, and Lemma 33.

## Main definitions and results

* `MIPRand`, `mipVariety`, `mipAccepts` — the MIP verifier.
* `mipAccepts_of_isYes`, `fullMIPAccepts_of_isYes` — completeness.
* `mipEvent1`, `mipEvent2`, `mipEvent3` — the three events of the proof of Claim 12.
* `claim12_heavyList_card_le`, `claim12_event1_le`, `claim12_event2_le`, `claim12_event3_le`,
  `claim12_reject_of_no_event`, `claim12_soundness` — Claim 12.
* `claim12_full_soundness` — Claim 12 for the full-field verifier.
-/

namespace PCP.HarshaSudan
section

open MvPolynomial DHK

open scoped BigOperators
open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m k s t r d : ℕ}

/-! ## Finite-probability lemmas -/

/-- An event over a product depending only on the first coordinate has the same probability over
the first marginal. -/
theorem eventProb_of_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (Q : A → Prop) :
    eventProb (fun ω : A × B => Q ω.1) = eventProb Q := by
  classical
  rw [eventProb_prod_eq_avg_right]
  show Probability.avg (fun a : A => eventProb (fun _ : B => Q a))
      = Probability.avg (fun a : A => propIndicator (Q a))
  exact Probability.avg_eq_of_const (fun a => eventProb_const (Q a))

/-- An event restricted to a finite condition has no more mass in the ambient uniform space than
its conditional probability on the corresponding subtype. -/
theorem eventProb_and_subtype_le {Ω : Type*} [Fintype Ω] (S E : Ω → Prop)
    [DecidablePred S] [DecidablePred E] :
    eventProb (fun ω => E ω ∧ S ω) ≤ eventProb (fun ω : {x // S x} => E ω.1) := by
  classical
  have hcard : Fintype.card {ω : Ω // E ω ∧ S ω} =
      Fintype.card {ω : {x // S x} // E ω.1} :=
    Fintype.card_congr
      { toFun := fun w => ⟨⟨w.1, w.2.2⟩, w.2.1⟩
        invFun := fun w => ⟨w.1.1, w.2, w.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [eventProb_eq_filter_card_div, eventProb_eq_filter_card_div,
    ← Fintype.card_subtype, ← Fintype.card_subtype, hcard]
  rcases Nat.eq_zero_or_pos (Fintype.card {x // S x}) with hzero | hpos
  · have hempty : IsEmpty {x // S x} := Fintype.card_eq_zero_iff.mp hzero
    have hnum : Fintype.card {ω : {x // S x} // E ω.1} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ω => (hempty.false ω.1).elim⟩
    rw [hnum]
    simp
  · have hle : (Fintype.card {x // S x} : ℝ) ≤ (Fintype.card Ω : ℝ) := by
      exact_mod_cast Fintype.card_subtype_le S
    have hpos' : (0 : ℝ) < Fintype.card {x // S x} := by
      exact_mod_cast hpos
    exact div_le_div_of_nonneg_left (by positivity) hpos' hle

/-- Union bound over a `Finset`-indexed family of events. -/
theorem eventProb_exists_mem_le_sum_finset {Ω α : Type*} [Fintype Ω]
    (L : Finset α) (E : α → Ω → Prop) :
    eventProb (fun ω : Ω => ∃ P ∈ L, E P ω) ≤ ∑ P ∈ L, eventProb (E P) := by
  classical
  have h1 : eventProb (fun ω : Ω => ∃ P ∈ L, E P ω)
      ≤ eventProb (fun ω : Ω => ∃ P : {x // x ∈ L}, E (P : α) ω) := by
    refine eventProb_mono ?_
    rintro ω ⟨P, hPL, hP⟩
    exact ⟨⟨P, hPL⟩, hP⟩
  refine h1.trans ?_
  refine (eventProb_exists_le_sum (fun (P : {x // x ∈ L}) (ω : Ω) => E (P : α) ω)).trans ?_
  exact le_of_eq (Finset.sum_coe_sort L (fun P : α => eventProb (E P)))

/-! ## Existence of the heavy list -/

omit [DecidableEq F] in
/-- **The heavy list in the proof of Claim 12 exists.**  Over a finite field there are only finitely
many polynomials of total degree at most `d` (mathlib's `MvPolynomial.restrictTotalDegree` is a
finite module), so the set of degree-`≤ d` polynomials of agreement at least `γ` with `f` is a
`Finset`.  This is what lets `claim12_soundness` be stated without taking `L` as an input. -/
theorem exists_isHeavyList (f : (Fin m → F) → F) (d : ℕ) (γ : ℝ) :
    ∃ L : Finset (MvPolynomial (Fin m) F), IsHeavyList f d γ L := by
  classical
  have hfinite : Finite (MvPolynomial.restrictTotalDegree (Fin m) F d) :=
    Module.finite_of_finite F
  have hfin : (SetLike.coe (MvPolynomial.restrictTotalDegree (Fin m) F d)).Finite :=
    Set.toFinite _
  have hsub : {P : MvPolynomial (Fin m) F | P.totalDegree ≤ d ∧ γ ≤ agreementFraction f P}
      ⊆ SetLike.coe (MvPolynomial.restrictTotalDegree (Fin m) F d) := by
    intro P hP
    exact (MvPolynomial.mem_restrictTotalDegree (σ := Fin m) (R := F) (m := d) P).mpr hP.1
  refine ⟨(hfin.subset hsub).toFinset, fun P => ?_⟩
  simp [Set.Finite.mem_toFinset]

/-! ## The verifier's randomness -/

/-- The corrected verifier randomness: a parametrized plane `℘`, an independent plane
coordinate `t`, and `z ∈ (𝔽 − S)^r`.  The tested point is `℘.pointAt t`, so the first component
is exactly the pair space used by Theorem 11.  This repairs the paper's mismatch between the
plane-point sampler in §3.3 and the fixed-basepoint verifier written in §3.4. -/
abbrev MIPRand (F : Type*) [Field F] [DecidableEq F] (m r : ℕ) (S : Finset F) : Type _ :=
  (HSPlane F m × (Fin 2 → F)) × { z : Fin r → F // ∀ i, z i ∉ S }

/-- Boolean-tape-compatible verifier randomness before excluding grid coordinates.  Unlike
`MIPRand`, every random coordinate ranges over the whole field. -/
abbrev FullMIPRand (F : Type*) [Field F] (m r : ℕ) : Type _ :=
  (HSPlane F m × (Fin 2 → F)) × (Fin r → F)

omit [DecidableEq F] in
/-- The complete §3.4 sample has `3m+2+r` field coordinates.  In a field of cardinality `2^f`
this is exactly the cardinality of an `f(3m+2+r)`-bit tape. -/
theorem card_fullMIPRand_of_card_eq_two_pow (f m r : ℕ)
    (hcard : Fintype.card F = 2 ^ f) :
    Fintype.card (FullMIPRand F m r) = 2 ^ (f * (3 * m + 2 + r)) := by
  simp only [FullMIPRand, HSPlane, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, hcard]
  ring

/-- The full-field sample lies in the off-grid region on which the §3.4 verifier is defined. -/
def FullMIPRand.OffGrid (S : Finset F) (ω : FullMIPRand F m r) : Prop :=
  ∀ i, ω.2 i ∉ S

/-- A uniform constraint selector: a bijection `split : 𝔽^m ≃ Fin t × Fin fiberSize` with
`0 < fiberSize`, used to compute the constraint index `j` from the sampled vector `b` (the paper's
"use `b` to compute `j`").  Every index has the same fibre size, so a uniform `b` gives a uniform
`j` (`eventProb_jSel`). -/
structure UniformConstraintSelector (F : Type*) [Fintype F] (m t : ℕ) where
  fiberSize : ℕ
  fiber_pos : 0 < fiberSize
  split : (Fin m → F) ≃ Fin t × Fin fiberSize

namespace UniformConstraintSelector

/-- The constraint index selected by `b`: the first coordinate of `J.split b`. -/
def index (J : UniformConstraintSelector F m t) (b : Fin m → F) : Fin t :=
  (J.split b).1

/-- The canonical selector for `t = |F|^u` constraints: drop the head coordinate of
`b : F^(u+1)`, enumerate its tail, and keep the head as the fibre coordinate. -/
def dropHead (F : Type*) [Fintype F] [Nonempty F] (u : ℕ)
    (headEquiv : F ≃ Fin (Fintype.card F) := Fintype.equivFin F)
    (tailEquiv : (Fin u → F) ≃ Fin (Fintype.card F ^ u) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin])) :
    UniformConstraintSelector F (u + 1) (Fintype.card F ^ u) where
  fiberSize := Fintype.card F
  fiber_pos := Fintype.card_pos
  split :=
    { toFun := fun b => (tailEquiv (fun i => b i.succ), headEquiv (b 0))
      invFun := fun z => Fin.cons (headEquiv.symm z.2) (tailEquiv.symm z.1)
      left_inv := by
        intro b
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp
      right_inv := by
        intro z
        apply Prod.ext <;> simp }

end UniformConstraintSelector

/-- The point shared by the plane test and the variety consistency check. -/
def mipPoint (ω : MIPRand F m r S) : Fin m → F :=
  ω.1.1.pointAt ω.1.2

omit [Field F] in
/-- The off-grid points `(𝔽 − S)^r` form a nonempty type as soon as `S ≠ 𝔽`. -/
theorem offGrid_nonempty (S : Finset F) (hS : S.card < Fintype.card F) :
    Nonempty { z : Fin r → F // ∀ i, z i ∉ S } := by
  classical
  have hex : ∃ w : F, w ∉ S := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset F) ⊆ S := fun x _ => hcon x
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨w, hw⟩ := hex
  exact ⟨⟨fun _ => w, fun _ => hw⟩⟩

/-- `(𝔽 − S)^r`, as a subtype of tuples, is the grid `(univ \ S)^r`. -/
def offGridEquiv (S : Finset F) :
    { z : Fin r → F // ∀ i, z i ∉ S } ≃ (Fin r → ((Sᶜ : Finset F))) where
  toFun z := fun i => ⟨z.1 i, Finset.mem_compl.mpr (z.2 i)⟩
  invFun w := ⟨fun i => (w i : F), fun i => Finset.mem_compl.mp (w i).2⟩
  left_inv _ := rfl
  right_inv _ := funext fun _ => Subtype.ext rfl

/-- Restricting the full-field sampler to its off-grid event recovers exactly the corrected
`MIPRand` sample space. -/
def fullMIPRandOffGridEquiv (S : Finset F) :
    {ω : FullMIPRand F m r // ω.OffGrid S} ≃ MIPRand F m r S where
  toFun ω := (ω.1.1, ⟨ω.1.2, ω.2⟩)
  invFun ω := ⟨(ω.1, ω.2.1), ω.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## The MIP verifier -/

/-- The variety `𝒱 = 𝒱_{S,α,x₁^{(j)},…,x_k^{(j)}}` the verifier queries, with `j` computed from
`b` and `α` chosen so that `𝒱(z)` is the plane test's sampled point. -/
def mipVariety (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (jSel : UniformConstraintSelector F m t) (ω : MIPRand F m r S) : Variety F r m :=
  varietySA S E (I.x (jSel.index ω.1.1.2.1))
    (alphaOf S E (I.x (jSel.index ω.1.1.2.1)) (ω.2 : Fin r → F) (mipPoint ω))

/-- The queried variety is anchored at the sampled plane point: `𝒱(z) = ℘.pointAt t`. -/
theorem mipVariety_evalAt (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (ω : MIPRand F m r S) :
    (mipVariety I S E jSel ω).evalAt (ω.2 : Fin r → F) = mipPoint ω :=
  varietySA_evalAt_alphaOf S E _ ω.2.2 (mipPoint ω)

theorem mipVariety_degreeLE (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (ω : MIPRand F m r S) :
    (mipVariety I S E jSel ω).DegreeLE (r * S.card) :=
  varietySA_degreeLE S E _ _

/-- **Acceptance of the corrected MIP verifier**: with `x = ℘.pointAt t`,
`g = f_planes(℘)`, and `h = f_varieties(𝒱)`, the verifier accepts iff

(a) `g(t) = f(x)`; (b) `h(z) = f(x)`, where `𝒱(z)=x`; and (c) `A_j` accepts
`h(z_1), …, h(z_k)`. -/
def mipAccepts (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (jSel : UniformConstraintSelector F m t) (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F) (ω : MIPRand F m r S) : Prop :=
  ldtAcceptsAt f fp ω.1.1 ω.1.2 ∧
    MvPolynomial.eval (ω.2 : Fin r → F) (fv (mipVariety I S E jSel ω)) = f (mipPoint ω) ∧
      (I.A (jSel.index ω.1.1.2.1)).eval
        (fun i => MvPolynomial.eval (node E i) (fv (mipVariety I S E jSel ω))) = 0

/-- The Boolean-tape-compatible verifier: sample every `z` coordinate from the whole field and
accept automatically when a coordinate lands in `S`; otherwise run the corrected off-grid
verifier.  Automatic acceptance preserves perfect completeness and costs exactly the on-grid
exceptional probability in soundness. -/
def fullMIPAccepts (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F) (ω : FullMIPRand F m r) : Prop :=
  ¬ ω.OffGrid S ∨ ∃ h : ω.OffGrid S,
    mipAccepts I S E jSel f fp fv (fullMIPRandOffGridEquiv S ⟨ω, h⟩)

omit [DecidableEq F] in
/-- A full-field `z ∈ F^r` sample hits the interpolation grid in some coordinate with probability
at most `r |S| / |F|`. -/
theorem eventProb_fullMIPRand_not_offGrid_le (S : Finset F) :
    eventProb (fun ω : FullMIPRand F m r => ¬ ω.OffGrid S) ≤
      (r : ℝ) * (S.card : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hcoord (i : Fin r) :
      eventProb (fun ω : FullMIPRand F m r => ω.2 i ∈ S) =
        (S.card : ℝ) / (Fintype.card F : ℝ) := by
    have hfun : eventProb (fun z : Fin r → F => z i ∈ S) =
        (S.card : ℝ) / (Fintype.card F : ℝ) := by
      calc
        eventProb (fun z : Fin r → F => z i ∈ S) =
            eventProb (fun z : F × ({j : Fin r // j ≠ i} → F) => z.1 ∈ S) :=
          eventProb_equiv (Probability.functionEvalSplitEquiv i) _ _ (fun _ => Iff.rfl)
        _ = eventProb (fun x : F => x ∈ S) := eventProb_of_fst _
        _ = (S.card : ℝ) / (Fintype.card F : ℝ) := eventProb_mem_finset S
    calc
      eventProb (fun ω : FullMIPRand F m r => ω.2 i ∈ S) =
          eventProb (fun ω : (Fin r → F) × (HSPlane F m × (Fin 2 → F)) =>
            ω.1 i ∈ S) :=
        eventProb_equiv (Equiv.prodComm _ _) _ _ (fun _ => Iff.rfl)
      _ = eventProb (fun z : Fin r → F => z i ∈ S) :=
        eventProb_of_fst (A := Fin r → F) (B := HSPlane F m × (Fin 2 → F))
          (fun z : Fin r → F => z i ∈ S)
      _ = (S.card : ℝ) / (Fintype.card F : ℝ) := hfun
  calc
    eventProb (fun ω : FullMIPRand F m r => ¬ ω.OffGrid S) ≤
        eventProb (fun ω : FullMIPRand F m r => ∃ i, ω.2 i ∈ S) := by
      refine eventProb_mono ?_
      intro ω hω
      simpa only [FullMIPRand.OffGrid, not_forall, not_not] using hω
    _ ≤ ∑ i : Fin r, eventProb (fun ω : FullMIPRand F m r => ω.2 i ∈ S) :=
      eventProb_exists_le_sum _
    _ = (r : ℝ) * (S.card : ℝ) / (Fintype.card F : ℝ) := by
      simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Moving from the paper's conditional off-grid sampler to the full-field sampler preserves the
off-grid acceptance bound and adds only the probability of hitting `S` in some coordinate. -/
theorem eventProb_fullMIPAccepts_le (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F) :
    eventProb (fullMIPAccepts I S E jSel f fp fv) ≤
      eventProb (mipAccepts I S E jSel f fp fv) +
        (r : ℝ) * (S.card : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hsplit : eventProb (fullMIPAccepts I S E jSel f fp fv) ≤
      eventProb (fun ω : FullMIPRand F m r => ¬ ω.OffGrid S) +
        eventProb (fun ω : FullMIPRand F m r =>
          fullMIPAccepts I S E jSel f fp fv ω ∧ ω.OffGrid S) := by
    refine (eventProb_mono (fun ω hω => ?_)).trans
      (eventProb_or_le
        (fun ω : FullMIPRand F m r => ¬ ω.OffGrid S)
        (fun ω : FullMIPRand F m r =>
          fullMIPAccepts I S E jSel f fp fv ω ∧ ω.OffGrid S))
    by_cases hoff : ω.OffGrid S
    · exact Or.inr ⟨hω, hoff⟩
    · exact Or.inl hoff
  have hgood : eventProb (fun ω : FullMIPRand F m r =>
      fullMIPAccepts I S E jSel f fp fv ω ∧ ω.OffGrid S) ≤
      eventProb (mipAccepts I S E jSel f fp fv) := by
    refine (eventProb_and_subtype_le
      (fun ω : FullMIPRand F m r => ω.OffGrid S)
      (fullMIPAccepts I S E jSel f fp fv)).trans ?_
    exact le_of_eq (eventProb_equiv (fullMIPRandOffGridEquiv S) _ _ fun ω => by
      simp [fullMIPAccepts, ω.2])
  have hsum := add_le_add
    (eventProb_fullMIPRand_not_offGrid_le (m := m) (r := r) S) hgood
  exact hsplit.trans (by simpa only [add_comm] using hsum)

/-! ## Completeness -/

open Probability
open scoped Classical in
/-- The honest variety oracle: the restriction of `p` to `𝒱`, cut off at degree `D` so that the
degree bound of erratum A11a holds unconditionally (only varieties of degree at most `r|S|` are
ever queried). -/
def honestVarietyOracle (D : ℕ) (p : MvPolynomial (Fin m) F) :
    Variety F r m → MvPolynomial (Fin r) F :=
  fun V => if V.DegreeLE D then V.restrict p else 0

omit [Fintype F] [DecidableEq F] in
theorem honestVarietyOracle_apply {D : ℕ} {p : MvPolynomial (Fin m) F} {V : Variety F r m}
    (hV : V.DegreeLE D) : honestVarietyOracle D p V = V.restrict p := by
  simp [honestVarietyOracle, hV]

omit [Fintype F] [DecidableEq F] in
theorem honestVarietyOracle_totalDegree_le {D : ℕ} {p : MvPolynomial (Fin m) F}
    (hp : p.totalDegree ≤ d) (V : Variety F r m) :
    (honestVarietyOracle (r := r) D p V).totalDegree ≤ D * d := by
  classical
  by_cases hV : V.DegreeLE D
  · rw [honestVarietyOracle_apply hV]
    refine (Variety.totalDegree_restrict_le hV p).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left D hp
  · simp [honestVarietyOracle, hV]

/-- **Completeness, core step**: a polynomial `p` satisfying every constraint,
together with the honest plane and variety oracles, is accepted on *every* random string. -/
theorem mipAccepts_of_satisfies (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t) (hr : 0 < r)
    {p : MvPolynomial (Fin m) F} (hp : I.Satisfies p) (ω : MIPRand F m r S) :
    mipAccepts I S E jSel (fun x => MvPolynomial.eval x p) (fun ℘ => ℘.restrict p)
      (honestVarietyOracle (r * S.card) p) ω := by
  classical
  have hVdeg : (mipVariety I S E jSel ω).DegreeLE (r * S.card) :=
    mipVariety_degreeLE I S E jSel ω
  have hfv : honestVarietyOracle (r * S.card) p (mipVariety I S E jSel ω)
      = (mipVariety I S E jSel ω).restrict p := honestVarietyOracle_apply hVdeg
  refine ⟨?_, ?_, ?_⟩
  · exact HSPlane.eval_restrict ω.1.1 p ω.1.2
  · rw [hfv, Variety.eval_restrict, mipVariety_evalAt]
  · rw [hfv]
    have hnode : ∀ i : Fin k,
        MvPolynomial.eval (node E i) ((mipVariety I S E jSel ω).restrict p)
          = MvPolynomial.eval (I.x (jSel.index ω.1.1.2.1) i) p := by
      intro i
      rw [Variety.eval_restrict,
        show (mipVariety I S E jSel ω).evalAt (node E i) = I.x (jSel.index ω.1.1.2.1) i from
          varietySA_evalAt_node S E _ _ i hr]
    simp only [hnode]
    exact hp (jSel.index ω.1.1.2.1)

/-- **Completeness**: on a YES instance there are oracles making the verifier
accept with probability one, and they satisfy the degree bounds the soundness analysis assumes
(`PlanesOracleDegreeLE` and erratum A11a). -/
theorem mipAccepts_of_isYes (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t) (hr : 0 < r)
    (hyes : I.IsYes d) :
    ∃ (f : (Fin m → F) → F) (fp : PlanesOracle F m)
      (fv : Variety F r m → MvPolynomial (Fin r) F),
      PlanesOracleDegreeLE fp d ∧
        (∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d) ∧
        ∀ ω : MIPRand F m r S, mipAccepts I S E jSel f fp fv ω := by
  obtain ⟨p, hpdeg, hpsat⟩ := hyes
  refine ⟨fun x => MvPolynomial.eval x p, fun ℘ => ℘.restrict p,
    honestVarietyOracle (r * S.card) p, ?_, ?_, ?_⟩
  · exact fun ℘ => (℘.totalDegree_restrict_le p).trans hpdeg
  · exact fun V => honestVarietyOracle_totalDegree_le hpdeg V
  · exact mipAccepts_of_satisfies I S E jSel hr hpsat

/-- Perfect completeness for the full-field sampler.  The honest provers pass the original
verifier off-grid, and the verifier accepts by definition when `z` hits the grid. -/
theorem fullMIPAccepts_of_isYes (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t) (hr : 0 < r)
    (hyes : I.IsYes d) :
    ∃ (f : (Fin m → F) → F) (fp : PlanesOracle F m)
      (fv : Variety F r m → MvPolynomial (Fin r) F),
      PlanesOracleDegreeLE fp d ∧
        (∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d) ∧
        ∀ ω : FullMIPRand F m r, fullMIPAccepts I S E jSel f fp fv ω := by
  obtain ⟨f, fp, fv, hfp, hfv, hacc⟩ := mipAccepts_of_isYes I S E jSel hr hyes
  refine ⟨f, fp, fv, hfp, hfv, ?_⟩
  intro ω
  by_cases hoff : ω.OffGrid S
  · exact Or.inr ⟨hoff, hacc (fullMIPRandOffGridEquiv S ⟨ω, hoff⟩)⟩
  · exact Or.inl hoff

/-! ## The three events in the proof of Claim 12 -/

/-- **Event 1**: at the sampled plane point `x`,
`f(x) ∉ {P₁(x),…,P_l(x)}` and the low-degree test accepts. -/
def mipEvent1 (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (L : Finset (MvPolynomial (Fin m) F)) (S : Finset F) (ω : MIPRand F m r S) : Prop :=
  outsideListAccepts f fp L ω.1

/-- **Event 2**: some heavy polynomial satisfies the sampled constraint. -/
def mipEvent2 (I : GapPCSInstance F m k s t) (jSel : UniformConstraintSelector F m t)
    (L : Finset (MvPolynomial (Fin m) F)) (S : Finset F) (ω : MIPRand F m r S) : Prop :=
  ∃ P ∈ L, I.SatisfiesAt P (jSel.index ω.1.1.2.1)

/-- **Event 3**: no heavy polynomial restricts to `h` on `𝒱`, yet the value of
`h` at the sampled point `x` lies in `{P₁(x),…,P_l(x)}`. -/
def mipEvent3 (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (jSel : UniformConstraintSelector F m t)
    (fv : Variety F r m → MvPolynomial (Fin r) F)
    (L : Finset (MvPolynomial (Fin m) F)) (ω : MIPRand F m r S) : Prop :=
  (∀ P ∈ L, (mipVariety I S E jSel ω).restrict P ≠ fv (mipVariety I S E jSel ω)) ∧
    ∃ P ∈ L, MvPolynomial.eval (ω.2 : Fin r → F) (fv (mipVariety I S E jSel ω))
      = MvPolynomial.eval (mipPoint ω) P

/-! ### Claim 12, step 5: the rejection paragraph -/

/-- **Claim 12, rejection step.**  "If none of the three events occur, then the MIP verifier
rejects" — contrapositively, acceptance forces one of the three events.  The argument is purely
logical.

With `x = ℘.pointAt t`: acceptance gives (a) the low-degree test accepts, so ¬Event 1 forces
`f(x) = P(x)` for some heavy `P`; acceptance gives (b) `h(z) = f(x) = P(x)`, so ¬Event 3 forces
`P'|_𝒱 = h` for some heavy `P'`; and then acceptance gives (c) `A_j(h(z_1),…,h(z_k)) = 0`, i.e.
`A_j(P'(x_1^{(j)}),…) = 0`, which is Event 2.  (`0 < r` is needed for `𝒱(z_i) = x_i`; see
`PCP.HarshaSudan.varietySA_evalAt_node`.) -/
theorem claim12_reject_of_no_event (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (fv : Variety F r m → MvPolynomial (Fin r) F)
    (L : Finset (MvPolynomial (Fin m) F)) (hr : 0 < r) (ω : MIPRand F m r S)
    (hacc : mipAccepts I S E jSel f fp fv ω) :
    mipEvent1 f fp L S ω ∨ mipEvent2 I jSel L S ω ∨ mipEvent3 I S E jSel fv L ω := by
  classical
  obtain ⟨hLDT, hval, hcirc⟩ := hacc
  by_cases hE1 : mipEvent1 f fp L S ω
  · exact Or.inl hE1
  by_cases hE3 : mipEvent3 I S E jSel fv L ω
  · exact Or.inr (Or.inr hE3)
  refine Or.inr (Or.inl ?_)
  -- ¬Event 1 and the accepting low-degree test give a heavy `P` with `f(x) = P(x)`.
  have hfa : ∃ P ∈ L, f (mipPoint ω) = MvPolynomial.eval (mipPoint ω) P := by
    by_contra hcon
    push Not at hcon
    exact hE1 ⟨hcon, hLDT⟩
  -- Hence the value of `h` at `x` lies in the list, so ¬Event 3 gives `P'|_𝒱 = h`.
  have hhit : ∃ P ∈ L, MvPolynomial.eval (ω.2 : Fin r → F) (fv (mipVariety I S E jSel ω))
      = MvPolynomial.eval (mipPoint ω) P := by
    obtain ⟨P, hPL, hP⟩ := hfa
    exact ⟨P, hPL, by rw [hval, hP]⟩
  have hrestr : ∃ P ∈ L, (mipVariety I S E jSel ω).restrict P
      = fv (mipVariety I S E jSel ω) := by
    by_contra hcon
    push Not at hcon
    exact hE3 ⟨hcon, hhit⟩
  obtain ⟨P, hPL, hPeq⟩ := hrestr
  refine ⟨P, hPL, ?_⟩
  -- `A_j` applied to `h(z_i) = P(x_i^{(j)})` vanishes, i.e. `P` satisfies constraint `j`.
  have hnode : ∀ i : Fin k,
      MvPolynomial.eval (node E i) (fv (mipVariety I S E jSel ω))
        = MvPolynomial.eval (I.x (jSel.index ω.1.1.2.1) i) P := by
    intro i
    rw [← hPeq, Variety.eval_restrict,
      show (mipVariety I S E jSel ω).evalAt (node E i) = I.x (jSel.index ω.1.1.2.1) i from
        varietySA_evalAt_node S E _ _ i hr]
  show (I.A (jSel.index ω.1.1.2.1)).eval
      (fun i => MvPolynomial.eval (I.x (jSel.index ω.1.1.2.1) i) P) = 0
  simpa only [hnode] using hcirc

/-! ### Claim 12, step 1: the list-size bound (erratum A10) -/

/-- **Claim 12, list-size bound** (erratum A10).  `l ≤ 4/δ`, from the Johnson/Plotkin
Reed–Muller list-decoding bound `Codes.reedMuller_listDecoding_card_le_two_div` at `ρ = δ/2`.

The paper's hypothesis `δ ≥ 2√(d/q)` is not enough: the list-decoding bound needs
`4(d/q) ≤ ρ² = δ²/4`, i.e. `16(d/q) ≤ δ²`, i.e. `δ ≥ 4√(d/q)`. -/
theorem claim12_heavyList_card_le (f : (Fin m → F) → F) {δ : ℝ} (hδ : 0 < δ)
    (hjohnson : 16 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ ^ 2)
    (L : Finset (MvPolynomial (Fin m) F)) (hL : IsHeavyList f d (δ / 2) L) :
    (L.card : ℝ) ≤ 4 / δ := by
  have hβ : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (δ / 2) ^ 2 := by
    have : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [this]
    linarith
  have h := heavyList_card_le (d := d) f (δ / 2) L hL (by linarith) hβ
  have : (2 : ℝ) / (δ / 2) = 4 / δ := by
    field_simp
    norm_num
  linarith [this ▸ h]

/-! ### Claim 12, step 2: Event 1 -/

/-- Event 1 depends only on the plane-point pair and is exactly Theorem 11's outside-list event. -/
theorem eventProb_mipEvent1 (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (L : Finset (MvPolynomial (Fin m) F)) (S : Finset F)
    (hne : Nonempty { z : Fin r → F // ∀ i, z i ∉ S }) :
    eventProb (mipEvent1 (r := r) f fp L S)
      = eventProb (outsideListAccepts f fp L) := by
  classical
  have := hne
  exact eventProb_of_fst (A := HSPlane F m × (Fin 2 → F))
    (B := { z : Fin r → F // ∀ i, z i ∉ S }) (outsideListAccepts f fp L)

/-- **Claim 12, Event 1**: `Pr[Event 1] ≤ δ`, from Theorem 11. -/
theorem claim12_event1_le (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (L : Finset (MvPolynomial (Fin m) F)) (S : Finset F) {δ : ℝ}
    (hne : Nonempty { z : Fin r → F // ∀ i, z i ∉ S })
    (hT11 : eventProb (outsideListAccepts f fp L) ≤ δ) :
    eventProb (mipEvent1 (r := r) f fp L S) ≤ δ := by
  rw [eventProb_mipEvent1 f fp L S hne]
  exact hT11

/-! ### Claim 12, step 3: Event 2 -/

/-- Rearranging the randomness so that `b` comes first. -/
def bFirstEquiv (S : Finset F) (m r : ℕ) :
    MIPRand F m r S ≃
      (Fin m → F) × ((Fin m → F) × (Fin m → F) × (Fin 2 → F) ×
        { z : Fin r → F // ∀ i, z i ∉ S }) where
  toFun ω := (ω.1.1.2.1, ω.1.1.1, ω.1.1.2.2, ω.1.2, ω.2)
  invFun q := (((q.2.1, q.1, q.2.2.1), q.2.2.2.1), q.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Step 2 of the MIP verifier: `j` is uniformly distributed.**  The selector explicitly reindexes
`b` as a uniform constraint index paired with a common fibre. -/
theorem eventProb_jSel (S : Finset F) (jSel : UniformConstraintSelector F m t)
    (Q : Fin t → Prop)
    (hne : Nonempty { z : Fin r → F // ∀ i, z i ∉ S }) :
    eventProb (fun ω : MIPRand F m r S => Q (jSel.index ω.1.1.2.1)) = eventProb Q := by
  classical
  have := hne
  let : NeZero jSel.fiberSize := ⟨Nat.ne_of_gt jSel.fiber_pos⟩
  calc eventProb (fun ω : MIPRand F m r S => Q (jSel.index ω.1.1.2.1))
      = eventProb (fun q : (Fin m → F) ×
            ((Fin m → F) × (Fin m → F) × (Fin 2 → F) ×
              { z : Fin r → F // ∀ i, z i ∉ S }) =>
          Q (jSel.index q.1)) :=
        eventProb_equiv (bFirstEquiv S m r) _ _ (fun _ => Iff.rfl)
    _ = eventProb (fun b : Fin m → F => Q (jSel.index b)) :=
        eventProb_of_fst (A := Fin m → F)
          (B := (Fin m → F) × (Fin m → F) × (Fin 2 → F) ×
            { z : Fin r → F // ∀ i, z i ∉ S })
          (fun b => Q (jSel.index b))
    _ = eventProb (fun z : Fin t × Fin jSel.fiberSize => Q z.1) :=
        eventProb_equiv jSel.split _ _ (fun _ => Iff.rfl)
    _ = eventProb Q := eventProb_of_fst Q

/-- **Claim 12, Event 2**: `Pr[Event 2] ≤ l·ε ≤ 4ε/δ`. -/
theorem claim12_event2_le (I : GapPCSInstance F m k s t) (S : Finset F)
    (jSel : UniformConstraintSelector F m t)
    (L : Finset (MvPolynomial (Fin m) F)) {ε δ : ℝ}
    (hne : Nonempty { z : Fin r → F // ∀ i, z i ∉ S })
    (hε : 0 ≤ ε) (hno : I.IsNo d ε)
    (hLdeg : ∀ P ∈ L, P.totalDegree ≤ d) (hcard : (L.card : ℝ) ≤ 4 / δ) :
    eventProb (mipEvent2 (r := r) I jSel L S) ≤ 4 * ε / δ := by
  classical
  have hterm : ∀ P ∈ L,
      eventProb (fun ω : MIPRand F m r S =>
        I.SatisfiesAt P (jSel.index ω.1.1.2.1)) ≤ ε := by
    intro P hP
    rw [eventProb_jSel S jSel (I.SatisfiesAt P) hne]
    exact hno P (hLdeg P hP)
  have hsum : eventProb (mipEvent2 (r := r) I jSel L S)
      ≤ ∑ _P ∈ L, ε := by
    refine (eventProb_exists_mem_le_sum_finset L
      (fun (P : MvPolynomial (Fin m) F) (ω : MIPRand F m r S) =>
        I.SatisfiesAt P (jSel.index ω.1.1.2.1))).trans ?_
    exact Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hmul : (L.card : ℝ) * ε ≤ (4 / δ) * ε := by
    exact mul_le_mul_of_nonneg_right hcard hε
  have : (4 / δ) * ε = 4 * ε / δ := by ring
  linarith

/-! ### Claim 12, step 4: Event 3 -/

/-- For fixed directions and plane coordinate, translating the plane basepoint to the tested
point is an affine bijection.  It is the first half of the change of variables
`reinterpretEquiv`. -/
def planeBaseToPointEquiv (b c : Fin m → F) (u : Fin 2 → F) :
    (Fin m → F) ≃ (Fin m → F) where
  toFun a := HSPlane.pointAt (a, b, c) u
  invFun x := fun i => x i - u 0 * b i - u 1 * c i
  left_inv a := by
    funext i
    simp only [HSPlane.pointAt]
    ring
  right_inv x := by
    funext i
    simp only [HSPlane.pointAt]
    ring

/-- With `b,c,t,z` fixed, mapping the plane basepoint `a` first to
`x = ℘_{a,b,c}(t)` and then to the unique variety coefficient `α` with `𝒱(z)=x` is a
bijection. -/
def planeBaseToAlphaEquiv (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (x : Fin k → Fin m → F) (b c : Fin m → F) (u : Fin 2 → F)
    {z : Fin r → F} (hz : ∀ i, z i ∉ S) : (Fin m → F) ≃ (Fin m → F) :=
  (planeBaseToPointEquiv b c u).trans (anchorAlphaEquiv S E x hz)

/-- **Proof of Claim 12: "we reinterpret the randomness of the MIP verifier"** (erratum A11b).

The corrected map `(a, b, c, t, z) ↦ (α, b, c, t, z)` is a bijection: first translate `a` to
the tested point `x = a+t₁b+t₂c`, then apply `PCP.HarshaSudan.anchorAlphaEquiv` to choose `α` with
`𝒱(z)=x`.  After the change of variables the variety no longer depends on `z`, and the tested
point is `𝒱(z)`, which makes the Schwartz step over `z` available. -/
def reinterpretEquiv (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (jSel : UniformConstraintSelector F m t) : MIPRand F m r S ≃ MIPRand F m r S where
  toFun ω :=
    ((((planeBaseToAlphaEquiv S E (I.x (jSel.index ω.1.1.2.1))
        ω.1.1.2.1 ω.1.1.2.2 ω.1.2 ω.2.2) ω.1.1.1,
      (ω.1.1.2.1, ω.1.1.2.2)), ω.1.2), ω.2)
  invFun ω :=
    ((((planeBaseToAlphaEquiv S E (I.x (jSel.index ω.1.1.2.1))
        ω.1.1.2.1 ω.1.1.2.2 ω.1.2 ω.2.2).symm ω.1.1.1,
      (ω.1.1.2.1, ω.1.1.2.2)), ω.1.2), ω.2)
  left_inv ω := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
    exact (planeBaseToAlphaEquiv S E (I.x (jSel.index ω.1.1.2.1))
      ω.1.1.2.1 ω.1.1.2.2 ω.1.2 ω.2.2).symm_apply_apply ω.1.1.1
  right_inv ω := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
    exact (planeBaseToAlphaEquiv S E (I.x (jSel.index ω.1.1.2.1))
      ω.1.1.2.1 ω.1.1.2.2 ω.1.2 ω.2.2).apply_symm_apply ω.1.1.1

/-- Under the Event 3 change of variables, the sampled plane point is the value of the fixed
variety at the still-random off-grid coordinate `z`. -/
theorem mipPoint_reinterpret (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (ω : MIPRand F m r S) :
    mipPoint ((reinterpretEquiv I S E jSel).symm ω) =
      (varietySA S E (I.x (jSel.index ω.1.1.2.1)) ω.1.1.1).evalAt (ω.2 : Fin r → F) := by
  change (planeBaseToPointEquiv ω.1.1.2.1 ω.1.1.2.2 ω.1.2)
      ((planeBaseToAlphaEquiv S E (I.x (jSel.index ω.1.1.2.1))
        ω.1.1.2.1 ω.1.1.2.2 ω.1.2 ω.2.2).symm ω.1.1.1) = _
  exact (planeBaseToPointEquiv ω.1.1.2.1 ω.1.1.2.2 ω.1.2).apply_symm_apply
    ((anchorAlphaEquiv S E (I.x (jSel.index ω.1.1.2.1)) ω.2.2).symm ω.1.1.1)

/-- After the reinterpretation, the queried variety is simply `𝒱_{S,α,x⃗^{(j)}}` with `α` the first
component of the (new) randomness — in particular it no longer depends on `z`. -/
theorem mipVariety_reinterpret (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (ω : MIPRand F m r S) :
    mipVariety I S E jSel ((reinterpretEquiv I S E jSel).symm ω)
      = varietySA S E (I.x (jSel.index ω.1.1.2.1)) ω.1.1.1 := by
  show varietySA S E (I.x (jSel.index ω.1.1.2.1))
      (alphaOf S E (I.x (jSel.index ω.1.1.2.1)) (ω.2 : Fin r → F)
        (mipPoint ((reinterpretEquiv I S E jSel).symm ω)))
    = varietySA S E (I.x (jSel.index ω.1.1.2.1)) ω.1.1.1
  rw [mipPoint_reinterpret]
  rw [alphaOf_varietySA_evalAt S E _ ω.2.2]

/-- The reinterpreted form of Event 3: for each heavy `P`, the polynomials
`P|_𝒱` and `h` are distinct yet agree at `z`. -/
def mipEvent3' (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (jSel : UniformConstraintSelector F m t)
    (fv : Variety F r m → MvPolynomial (Fin r) F)
    (L : Finset (MvPolynomial (Fin m) F)) (ω : MIPRand F m r S) : Prop :=
  ∃ P ∈ L,
    (varietySA S E (I.x (jSel.index ω.1.1.2.1)) ω.1.1.1).restrict P
        ≠ fv (varietySA S E (I.x (jSel.index ω.1.1.2.1)) ω.1.1.1) ∧
      MvPolynomial.eval (ω.2 : Fin r → F)
          ((varietySA S E (I.x (jSel.index ω.1.1.2.1)) ω.1.1.1).restrict P)
        = MvPolynomial.eval (ω.2 : Fin r → F)
            (fv (varietySA S E (I.x (jSel.index ω.1.1.2.1)) ω.1.1.1))

/-- Event 3 is bounded by its reinterpreted form. -/
theorem eventProb_mipEvent3_le (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (fv : Variety F r m → MvPolynomial (Fin r) F) (L : Finset (MvPolynomial (Fin m) F)) :
    eventProb (mipEvent3 I S E jSel fv L) ≤ eventProb (mipEvent3' I S E jSel fv L) := by
  classical
  have hrw : eventProb (mipEvent3 I S E jSel fv L)
      = eventProb (fun ω : MIPRand F m r S =>
          mipEvent3 I S E jSel fv L ((reinterpretEquiv I S E jSel).symm ω)) :=
    eventProb_equiv (reinterpretEquiv I S E jSel) _ _
      (fun ω => by rw [Equiv.symm_apply_apply])
  rw [hrw]
  refine eventProb_mono ?_
  intro ω hω
  obtain ⟨hne, P, hPL, hPeq⟩ := hω
  set V : Variety F r m := varietySA S E (I.x (jSel.index ω.1.1.2.1)) ω.1.1.1 with hV
  have hVar : mipVariety I S E jSel ((reinterpretEquiv I S E jSel).symm ω) = V :=
    mipVariety_reinterpret I S E jSel ω
  have hx : mipPoint ((reinterpretEquiv I S E jSel).symm ω) =
      V.evalAt (ω.2 : Fin r → F) := mipPoint_reinterpret I S E jSel ω
  have hz : (((reinterpretEquiv I S E jSel).symm ω).2 : Fin r → F) = (ω.2 : Fin r → F) := rfl
  refine ⟨P, hPL, ?_, ?_⟩
  · simpa only [hVar] using hne P hPL
  · rw [Variety.eval_restrict]
    rw [hVar, hx, hz] at hPeq
    exact hPeq.symm

/-- Arithmetic step for Event 3's union bound. -/
private theorem event3_arith {l D q δ : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hD : 0 ≤ D)
    (hl : l ≤ 4 / δ) :
    l * D / q ≤ 4 * D / (δ * q) := by
  rw [div_le_div_iff₀ hq (by positivity)]
  have h4 : l * δ ≤ 4 := by
    have := mul_le_mul_of_nonneg_right hl (le_of_lt hδ)
    rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at this
  nlinarith [mul_nonneg hD (le_of_lt hq)]

/-- **Proof of Claim 12: the Schwartz step, one fibre.**  With `b, c, α` fixed (so `𝒱` and hence
`h = f_varieties(𝒱)` are fixed), each heavy `P` with `P|_𝒱 ≠ h` agrees with `h` at a random
`z ∈ (𝔽 − S)^r` with probability at most `r|S|d / (q − |S|)`, by grid Schwartz–Zippel
(`PCP.mvPolynomial_agree_eventProb_le_degree_div_card_grid`). -/
theorem claim12_event3_fibre_le (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (x : Fin k → Fin m → F) (α : Fin m → F)
    (fv : Variety F r m → MvPolynomial (Fin r) F) (L : Finset (MvPolynomial (Fin m) F))
    (hLdeg : ∀ P ∈ L, P.totalDegree ≤ d)
    (hfv : ∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d)
    (hS : S.card < Fintype.card F) :
    eventProb (fun z : { z : Fin r → F // ∀ i, z i ∉ S } =>
        ∃ P ∈ L, (varietySA S E x α).restrict P ≠ fv (varietySA S E x α) ∧
          MvPolynomial.eval (z : Fin r → F) ((varietySA S E x α).restrict P)
            = MvPolynomial.eval (z : Fin r → F) (fv (varietySA S E x α)))
      ≤ (L.card : ℝ) * ((r * S.card * d : ℕ) : ℝ)
          / ((Fintype.card F : ℝ) - (S.card : ℝ)) := by
  classical
  set V : Variety F r m := varietySA S E x α with hV
  set G : Finset F := Sᶜ with hG
  have hGcard : G.card = Fintype.card F - S.card := by
    rw [hG, Finset.card_compl]
  have hGpos : 0 < G.card := by omega
  have hGne : G.Nonempty := Finset.card_pos.mp hGpos
  have hGcastR : (G.card : ℝ) = (Fintype.card F : ℝ) - (S.card : ℝ) := by
    rw [hGcard, Nat.cast_sub (le_of_lt hS)]
  have hVdeg : V.DegreeLE (r * S.card) := varietySA_degreeLE S E x α
  have hrestrdeg : ∀ P ∈ L, (V.restrict P).totalDegree ≤ r * S.card * d := by
    intro P hP
    refine (Variety.totalDegree_restrict_le hVdeg P).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (hLdeg P hP)
  -- union bound over the heavy list
  refine (eventProb_exists_mem_le_sum_finset L
    (fun (P : MvPolynomial (Fin m) F) (z : { z : Fin r → F // ∀ i, z i ∉ S }) =>
      V.restrict P ≠ fv V ∧
        MvPolynomial.eval (z : Fin r → F) (V.restrict P)
          = MvPolynomial.eval (z : Fin r → F) (fv V))).trans ?_
  have hterm : ∀ P ∈ L,
      eventProb (fun z : { z : Fin r → F // ∀ i, z i ∉ S } =>
        V.restrict P ≠ fv V ∧
          MvPolynomial.eval (z : Fin r → F) (V.restrict P)
            = MvPolynomial.eval (z : Fin r → F) (fv V))
        ≤ ((r * S.card * d : ℕ) : ℝ) / ((Fintype.card F : ℝ) - (S.card : ℝ)) := by
    intro P hP
    by_cases hne : V.restrict P = fv V
    · have : eventProb (fun z : { z : Fin r → F // ∀ i, z i ∉ S } =>
          V.restrict P ≠ fv V ∧
            MvPolynomial.eval (z : Fin r → F) (V.restrict P)
              = MvPolynomial.eval (z : Fin r → F) (fv V)) = 0 := by
        rw [show (fun z : { z : Fin r → F // ∀ i, z i ∉ S } =>
            V.restrict P ≠ fv V ∧
              MvPolynomial.eval (z : Fin r → F) (V.restrict P)
                = MvPolynomial.eval (z : Fin r → F) (fv V))
          = (fun _ : { z : Fin r → F // ∀ i, z i ∉ S } => False) from
            funext fun z => propext ⟨fun h => h.1 hne, False.elim⟩]
        exact eventProb_false
      rw [this]
      rw [← hGcastR]
      positivity
    · have hgrid := PCP.mvPolynomial_agree_eventProb_le_degree_div_card_grid
        (d := r * S.card * d) (n := r) G hGne (V.restrict P) (fv V) hne
        (hrestrdeg P hP) (hfv V)
      have hstep : eventProb (fun z : { z : Fin r → F // ∀ i, z i ∉ S } =>
          V.restrict P ≠ fv V ∧
            MvPolynomial.eval (z : Fin r → F) (V.restrict P)
              = MvPolynomial.eval (z : Fin r → F) (fv V))
          ≤ eventProb (fun w : Fin r → G =>
            MvPolynomial.eval (fun i => ((w i : F))) (V.restrict P)
              = MvPolynomial.eval (fun i => ((w i : F))) (fv V)) := by
        rw [eventProb_equiv (offGridEquiv (r := r) S)
          (fun z : { z : Fin r → F // ∀ i, z i ∉ S } =>
            V.restrict P ≠ fv V ∧
              MvPolynomial.eval (z : Fin r → F) (V.restrict P)
                = MvPolynomial.eval (z : Fin r → F) (fv V))
          (fun w : Fin r → G =>
            V.restrict P ≠ fv V ∧
              MvPolynomial.eval (fun i => ((w i : F))) (V.restrict P)
                = MvPolynomial.eval (fun i => ((w i : F))) (fv V))
          (fun _ => Iff.rfl)]
        exact eventProb_mono (fun _ h => h.2)
      refine hstep.trans ?_
      rw [← hGcastR]
      exact hgrid
  calc (∑ P ∈ L, eventProb (fun z : { z : Fin r → F // ∀ i, z i ∉ S } =>
          V.restrict P ≠ fv V ∧
            MvPolynomial.eval (z : Fin r → F) (V.restrict P)
              = MvPolynomial.eval (z : Fin r → F) (fv V)))
      ≤ ∑ _P ∈ L, ((r * S.card * d : ℕ) : ℝ) / ((Fintype.card F : ℝ) - (S.card : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (L.card : ℝ) * ((r * S.card * d : ℕ) : ℝ)
          / ((Fintype.card F : ℝ) - (S.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Claim 12, Event 3**: `Pr[Event 3] ≤ l·r|S|d/(q − |S|) ≤
4 r|S|d / (δ(q − |S|))`. -/
theorem claim12_event3_le (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (fv : Variety F r m → MvPolynomial (Fin r) F) (L : Finset (MvPolynomial (Fin m) F))
    {δ : ℝ} (hδ : 0 < δ) (hS : S.card < Fintype.card F)
    (hLdeg : ∀ P ∈ L, P.totalDegree ≤ d)
    (hfv : ∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d)
    (hcard : (L.card : ℝ) ≤ 4 / δ) :
    eventProb (mipEvent3 I S E jSel fv L)
      ≤ 4 * ((r * S.card * d : ℕ) : ℝ)
          / (δ * ((Fintype.card F : ℝ) - (S.card : ℝ))) := by
  classical
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) - (S.card : ℝ) := by
    have : (S.card : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hS
    linarith
  refine (eventProb_mipEvent3_le I S E jSel fv L).trans ?_
  refine (eventProb_prod_le_of_right_fiber_bound (mipEvent3' I S E jSel fv L)
    (δ := (L.card : ℝ) * ((r * S.card * d : ℕ) : ℝ)
        / ((Fintype.card F : ℝ) - (S.card : ℝ))) ?_).trans ?_
  · intro ℘
    exact claim12_event3_fibre_le S E (I.x (jSel.index ℘.1.2.1)) ℘.1.1 fv L hLdeg hfv hS
  · exact event3_arith hδ hqpos (by positivity) hcard

/-! ### Claim 12, assembled -/

/-- **Claim 12**.  There are constants `c₀, c₁` such that the MIP verifier accepts a NO
instance with probability at most `δ + 4ε/δ + 4 r|S|d / (δ(q − |S|))`.

The hypotheses are those of the pair-space Theorem 11 (`exists_planePointLowDegreeTest`: the
field-size conditions and the degree bound on the planes oracle), together with the two §3.4
corrections described in the module docstring: `16(d/q) ≤ δ²` for the heavy-list bound and the
degree bound `r|S|d` on the variety oracle. -/
theorem claim12_soundness :
    ∃ c₀ c₁ : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m k s t r d : ℕ)
      (_ : NeZero t) (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
      (jSel : UniformConstraintSelector F m t) (ε δ : ℝ),
      0 < δ → δ ≤ 1 → 0 ≤ ε → 0 < r → 0 < d →
      (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card F : ℝ) →
      (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card F : ℝ) →
      ((degreeLEPolynomialFinset F m d).card : ℝ) *
          Real.exp (-((δ / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
            (Real.log ((δ / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1 →
      16 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ ^ 2 →
      S.card < Fintype.card F →
      I.IsNo d ε →
      ∀ (f : (Fin m → F) → F) (fp : PlanesOracle F m)
        (fv : Variety F r m → MvPolynomial (Fin r) F),
        PlanesOracleDegreeLE fp d →
        (∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d) →
        Probability.eventProb (mipAccepts I S E jSel f fp fv) ≤
          δ + 4 * ε / δ + 4 * ((r * S.card * d : ℕ) : ℝ)
            / (δ * ((Fintype.card F : ℝ) - (S.card : ℝ))) := by
  classical
  obtain ⟨c₀, c₁, _hc₀, _hc₁, hT11⟩ := exists_planePointLowDegreeTest
  refine ⟨c₀, c₁, ?_⟩
  intro F _ _ _ m k s t r d _ I S E jSel ε δ hδ hδ1 hε hr hd hfield hmean hunion
    hjohnson hS hno f fp fv hfpdeg hfvdeg
  obtain ⟨L, hL⟩ := exists_isHeavyList (m := m) f d (δ / 2)
  have hne : Nonempty { z : Fin r → F // ∀ i, z i ∉ S } := offGrid_nonempty S hS
  have hLdeg : ∀ P ∈ L, P.totalDegree ≤ d := fun P hP => ((hL P).1 hP).1
  have hcard : (L.card : ℝ) ≤ 4 / δ := claim12_heavyList_card_le f hδ hjohnson L hL
  refine eventProb_union3_le_of_bounds
    (A := mipEvent1 (r := r) f fp L S) (B := mipEvent2 (r := r) I jSel L S)
    (C := mipEvent3 I S E jSel fv L)
    (fun ω hω => claim12_reject_of_no_event I S E jSel f fp fv L hr ω hω)
    ?_ ?_ ?_
  · exact claim12_event1_le f fp L S hne
      (hT11 F m d δ hδ hδ1 hd hfield hmean hunion f fp L hfpdeg hL)
  · exact claim12_event2_le I S jSel L hne hε hno hLdeg hcard
  · exact claim12_event3_le I S E jSel fv L hδ hS hLdeg hfvdeg hcard

/-- **Claim 12 for the full-field verifier.**  Under the hypotheses of `claim12_soundness`,
the verifier `fullMIPAccepts`, which samples `z` from all of `F^r` and accepts when `z` hits the
grid, accepts a NO instance with probability at most the bound of `claim12_soundness` plus
`r|S|/|F|`.  (Perfect completeness of this verifier is `fullMIPAccepts_of_isYes`.) -/
theorem claim12_full_soundness :
    ∃ c₀ c₁ : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m k s t r d : ℕ)
      (_ : NeZero t) (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
      (jSel : UniformConstraintSelector F m t) (ε δ : ℝ),
      0 < δ → δ ≤ 1 → 0 ≤ ε → 0 < r → 0 < d →
      (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card F : ℝ) →
      (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card F : ℝ) →
      ((degreeLEPolynomialFinset F m d).card : ℝ) *
          Real.exp (-((δ / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
            (Real.log ((δ / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1 →
      16 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ ^ 2 →
      S.card < Fintype.card F →
      I.IsNo d ε →
      ∀ (f : (Fin m → F) → F) (fp : PlanesOracle F m)
        (fv : Variety F r m → MvPolynomial (Fin r) F),
        PlanesOracleDegreeLE fp d →
        (∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d) →
        eventProb (fullMIPAccepts I S E jSel f fp fv) ≤
          δ + 4 * ε / δ + 4 * ((r * S.card * d : ℕ) : ℝ)
              / (δ * ((Fintype.card F : ℝ) - (S.card : ℝ))) +
            (r : ℝ) * (S.card : ℝ) / (Fintype.card F : ℝ) := by
  obtain ⟨c₀, c₁, hsound⟩ := claim12_soundness
  refine ⟨c₀, c₁, ?_⟩
  intro F _ _ _ m k s t r d _ I S E jSel ε δ hδ hδ1 hε hr hd hfield hmean hunion
    hjohnson hS hno f fp fv hfpdeg hfvdeg
  refine (eventProb_fullMIPAccepts_le I S E jSel f fp fv).trans ?_
  exact add_le_add
    (hsound F m k s t r d ‹NeZero t› I S E jSel ε δ hδ hδ1 hε hr hd hfield hmean
      hunion hjohnson hS hno f fp fv hfpdeg hfvdeg)
    (le_refl ((r : ℝ) * (S.card : ℝ) / (Fintype.card F : ℝ)))

end

end
end PCP.HarshaSudan
