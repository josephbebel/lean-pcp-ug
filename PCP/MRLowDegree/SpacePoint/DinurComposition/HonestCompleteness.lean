import PCP.MRLowDegree.SpacePoint.Subspace
import PCP.MRLowDegree.Degree.LinearSubstitution
import PCP.Polynomial.Arithmetization

/-!
# Honest-prover completeness for the deterministic SpacePoint oracle

The soundness/decoding direction of the subspace-vs-point test is
`PCP.MRLowDegree.subspaceVsPoint_soundness_decoding`.  This file proves the
*completeness* direction, "for a satisfiable instance, construct an oracle the test accepts",
for the deterministic SpacePoint tester
(`PCP.MRLowDegree.deterministicSpacePointNonzeroAccepts`, on the oracle type used by
`PCP.MRLowDegree.subspaceVsPoint_soundness_decoding`).

## The honest oracle

Given any *single fixed* global polynomial `Q : MvPolynomial (Fin m) F`, the
oracle `deterministicSpacePointOracleOfPolynomial Q d0 hQ` answers every
subspace-indexed query with `Q`'s evaluation at that point of `F^m`, ignoring
which basis representation `(z, y₁, y₂)` of the subspace was used to reach it:
an honest prover holding one global codeword, not a per-query construction.  Paired with
the matching point oracle `honestPointOracle Q` (`Q`'s own evaluation function), the
deterministic SpacePoint test
`deterministicSpacePointAccepts`/`deterministicSpacePointNonzeroAccepts`
accepts on *every* sample, not merely with high probability
(`deterministicSpacePointNonzeroAccepts_honestPointOracle`,
`eventProb_deterministicSpacePointNonzeroAccepts_honestPointOracle_eq_one`).
This is the SpacePoint analogue of Lemma 7.2 of Moshkovitz--Raz, "Sub-Constant Error
Probabilistically Checkable Proof of Almost-Linear Size".

## Connecting to a satisfying assignment

`honestCompleteness_of_circuit_satisfiable` ties the oracle to the instance: for a
*satisfiable* circuit `C`, the honest oracle is built by composing the above with the
arithmetization lemma `PCP.exists_lowDegreePolynomial_of_circuit_satisfiable`
(`PCP.Polynomial.Arithmetization`).  The resulting oracle's point answers, mapped back
along `algebraMap (ZMod p) F`, recover the satisfying `QSystem` assignment `a` of
`C.toQSystem` at the designated grid points `E i`, so `a` can be decoded from the oracle's
responses.  `C`, `a`, `E`, and the satisfiability witness are explicit outputs of the
theorem, not hidden behind an existential.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d0 : ℕ}

/-! ## The trivariate pullback of a global `m`-variable polynomial -/

/--
The trivariate linear substitution induced by a SpacePoint chart
representation `(z, y₁, y₂)`: the `i`-th ambient coordinate becomes the
linear form `a ↦ a₀ · z i + a₁ · y₁ i + a₂ · y₂ i` (subfield directions
embedded into `F`).
-/
def spacePointGlobalSubstitution
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) (i : Fin m) :
    MvPolynomial (Fin 3) F :=
  MvPolynomial.C (z i) * MvPolynomial.X 0 +
    MvPolynomial.C (embeddedDirection (F := F) y₁ i) * MvPolynomial.X 1 +
      MvPolynomial.C (embeddedDirection (F := F) y₂ i) * MvPolynomial.X 2

/-- Each coordinate of the SpacePoint chart substitution is affine-linear. -/
theorem spacePointGlobalSubstitution_totalDegree_le_one
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) (i : Fin m) :
    (spacePointGlobalSubstitution (K := K) (F := F) z y₁ y₂ i).totalDegree ≤ 1 := by
  let p0 : MvPolynomial (Fin 3) F := MvPolynomial.C (z i) * MvPolynomial.X 0
  let p1 : MvPolynomial (Fin 3) F :=
    MvPolynomial.C (embeddedDirection (F := F) y₁ i) * MvPolynomial.X 1
  let p2 : MvPolynomial (Fin 3) F :=
    MvPolynomial.C (embeddedDirection (F := F) y₂ i) * MvPolynomial.X 2
  have h0 : p0.totalDegree ≤ 1 := by
    calc
      p0.totalDegree ≤
          (MvPolynomial.C (z i) : MvPolynomial (Fin 3) F).totalDegree +
            (MvPolynomial.X 0 : MvPolynomial (Fin 3) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  have h1 : p1.totalDegree ≤ 1 := by
    calc
      p1.totalDegree ≤
          (MvPolynomial.C (embeddedDirection (F := F) y₁ i) :
              MvPolynomial (Fin 3) F).totalDegree +
            (MvPolynomial.X 1 : MvPolynomial (Fin 3) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  have h2 : p2.totalDegree ≤ 1 := by
    calc
      p2.totalDegree ≤
          (MvPolynomial.C (embeddedDirection (F := F) y₂ i) :
              MvPolynomial (Fin 3) F).totalDegree +
            (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  change (p0 + p1 + p2).totalDegree ≤ 1
  exact (MvPolynomial.totalDegree_add (p0 + p1) p2).trans
    (max_le ((MvPolynomial.totalDegree_add p0 p1).trans (max_le h0 h1)) h2)

/--
Pull back a global `m`-variable polynomial to the trivariate SpacePoint chart
determined by `(z, y₁, y₂)`.
-/
def spacePointGlobalPullback
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (Q : MvPolynomial (Fin m) F) : MvPolynomial (Fin 3) F :=
  MvPolynomial.aeval (spacePointGlobalSubstitution (K := K) (F := F) z y₁ y₂) Q

/-- The global pullback does not increase total degree. -/
theorem spacePointGlobalPullback_totalDegree_le
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (Q : MvPolynomial (Fin m) F) :
    (spacePointGlobalPullback (K := K) (F := F) z y₁ y₂ Q).totalDegree ≤ Q.totalDegree :=
  totalDegree_aeval_le_of_totalDegree_le_one
    (spacePointGlobalSubstitution (K := K) (F := F) z y₁ y₂)
    (spacePointGlobalSubstitution_totalDegree_le_one (K := K) (F := F) z y₁ y₂) Q

/-- Evaluating the global pullback is evaluating `Q` at the linear combination. -/
theorem eval_spacePointGlobalPullback
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (Q : MvPolynomial (Fin m) F) (a : Fin 3 → F) :
    MvPolynomial.eval a (spacePointGlobalPullback (K := K) (F := F) z y₁ y₂ Q) =
      MvPolynomial.eval (spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a) Q := by
  change
      MvPolynomial.aeval a
          (MvPolynomial.aeval (spacePointGlobalSubstitution (K := K) (F := F) z y₁ y₂) Q) =
        MvPolynomial.aeval (spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a) Q
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : Fin m → F => MvPolynomial.aeval f Q)
  funext i
  simp [spacePointGlobalSubstitution, spacePointLinearCombination, embeddedDirection,
    mul_comm]

/-! ## The honest oracle induced by a fixed global polynomial -/

/--
**The honest deterministic SpacePoint oracle.**  Given a single fixed global
polynomial `Q`, answer every subspace-indexed query with `Q`'s own evaluation
at that point of `F^m` — independent of which basis representation
`(z, y₁, y₂)` of the subspace was used.  Compare `theorem5LowRegimeGlobalRMLabelA`/`B` in
`PCP.MRTwoQuery.LowRegime.Boundary`, the analogous one-global-polynomial oracle for the
affine-pullback tester there.
-/
def deterministicSpacePointOracleOfPolynomial
    (Q : MvPolynomial (Fin m) F) (d0 : ℕ) (hQ : Q.totalDegree ≤ d0) :
    DeterministicSpacePointOracle K F m d0 where
  value := fun _S x => MvPolynomial.eval x.1 Q
  degree_le := by
    intro S z y₁ y₂ _hS
    refine ⟨spacePointGlobalPullback (K := K) (F := F) z y₁ y₂ Q,
      (spacePointGlobalPullback_totalDegree_le (K := K) (F := F) z y₁ y₂ Q).trans hQ, ?_⟩
    intro a
    exact (eval_spacePointGlobalPullback (K := K) (F := F) z y₁ y₂ Q a).symm

@[simp]
theorem deterministicSpacePointOracleOfPolynomial_value
    (Q : MvPolynomial (Fin m) F) (d0 : ℕ) (hQ : Q.totalDegree ≤ d0)
    (S : SpacePointSubspace K F m) (x : S.1) :
    (deterministicSpacePointOracleOfPolynomial (K := K) (F := F) Q d0 hQ).value S x =
      MvPolynomial.eval x.1 Q := rfl

/-- **The matching honest point oracle**: `Q`'s own evaluation function. -/
def honestPointOracle (Q : MvPolynomial (Fin m) F) : ManifoldAmbient F m → F :=
  fun x => MvPolynomial.eval x Q

@[simp]
theorem honestPointOracle_apply (Q : MvPolynomial (Fin m) F) (x : ManifoldAmbient F m) :
    honestPointOracle (F := F) Q x = MvPolynomial.eval x Q := rfl

/-! ## Completeness: the honest oracle is accepted with certainty -/

/--
The honest oracle pair `(honestPointOracle Q, deterministicSpacePointOracleOfPolynomial Q)`
is accepted on *every* sample of the full manifold sampler, not merely with
high probability: both branches of `deterministicSpacePointAccepts` reduce to
the same evaluation of `Q`.
-/
theorem deterministicSpacePointAccepts_honestPointOracle
    (Q : MvPolynomial (Fin m) F) (d0 : ℕ) (hQ : Q.totalDegree ≤ d0)
    (R : ManifoldLDTSample K F m) :
    deterministicSpacePointAccepts (K := K) (F := F) (m := m)
      (honestPointOracle (F := F) Q)
      (deterministicSpacePointOracleOfPolynomial (K := K) (F := F) Q d0 hQ) R := by
  right
  rfl

/--
**Completeness, nonzero sampler (the MR/Raz--Safra sampler of the paper).**
The honest oracle pair is accepted on *every* nonzero-`t₀` sample.
-/
theorem deterministicSpacePointNonzeroAccepts_honestPointOracle
    (Q : MvPolynomial (Fin m) F) (d0 : ℕ) (hQ : Q.totalDegree ≤ d0)
    (R : ManifoldLDTNonzeroSample K F m) :
    deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m)
      (honestPointOracle (F := F) Q)
      (deterministicSpacePointOracleOfPolynomial (K := K) (F := F) Q d0 hQ) R :=
  deterministicSpacePointAccepts_honestPointOracle (K := K) (F := F) Q d0 hQ
    (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)

/-- An always-true event has probability one (stated here so that this file does not import
`PCP.RazSafra`). -/
theorem eventProb_eq_one_of_forall {Ω : Type*} [Fintype Ω] [Nonempty Ω] {E : Ω → Prop}
    (h : ∀ ω, E ω) : Probability.eventProb E = 1 := by
  classical
  have hEq : E = fun _ : Ω => True := by
    funext ω; simp [h ω]
  rw [hEq, Probability.eventProb_const]
  simp [Probability.propIndicator]

/--
**Lemma-7.2-style completeness statement, in probabilistic form.**  For the
honest oracle pair, the deterministic SpacePoint test's acceptance
probability is exactly `1`.
-/
theorem eventProb_deterministicSpacePointNonzeroAccepts_honestPointOracle_eq_one
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (Q : MvPolynomial (Fin m) F) (d0 : ℕ) (hQ : Q.totalDegree ≤ d0) :
    Probability.eventProb (deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m)
        (honestPointOracle (F := F) Q)
        (deterministicSpacePointOracleOfPolynomial (K := K) (F := F) Q d0 hQ)) = 1 := by
  have : Nonempty (ManifoldLDTNonzeroSample K F m) :=
    ⟨(1 : Fˣ), (fun _ => 0), (fun _ => 0), (fun _ => 0), (0 : F), (0 : F)⟩
  exact eventProb_eq_one_of_forall (fun R =>
    deterministicSpacePointNonzeroAccepts_honestPointOracle (K := K) (F := F) Q d0 hQ R)

/-! ## Connection to a satisfying assignment -/

/--
Naturality of evaluation under `map (algebraMap K F)`: evaluating the
`F`-coefficient image of `Q` at the `algebraMap`-image of a point equals the
`algebraMap`-image of `Q`'s own evaluation at that point in `K`.  This is the
fact that lets the honest oracle's `F`-valued answers be decoded back to the
original `K`-valued (satisfying) assignment.
-/
theorem eval_map_algebraMap_comp
    (Q : MvPolynomial (Fin m) K) (x : Fin m → K) :
    MvPolynomial.eval (fun j => algebraMap K F (x j))
        (MvPolynomial.map (algebraMap K F) Q) =
      algebraMap K F (MvPolynomial.eval x Q) := by
  have h1 : MvPolynomial.eval x Q = Q.eval₂ (RingHom.id K) x :=
    (MvPolynomial.eval₂_id (g := x) Q).symm
  rw [h1, MvPolynomial.hom_eval₂, RingHom.comp_id, MvPolynomial.eval₂_eq_eval_map]

/--
**Honest SpacePoint-tester completeness from a satisfiable circuit.**

For a satisfiable circuit `C`, the arithmetization lemma
`PCP.exists_lowDegreePolynomial_of_circuit_satisfiable` produces an explicit
injective embedding `E`, a bounded-degree polynomial `Q` over `ZMod p`, and a
satisfying `QSystem` assignment `a` of `C.toQSystem`, with `Q`
recovering `a` exactly at every designated grid point `E i`.  Mapping `Q` into
any `F`-algebra extension of `ZMod p` and feeding it to
`deterministicSpacePointOracleOfPolynomial`/`honestPointOracle` produces an
honest SpacePoint oracle pair `(A, B)` that:

1. is accepted by the deterministic SpacePoint test on *every* sample
   (`deterministicSpacePointNonzeroAccepts`, hence with probability `1`);
2. has its point answers `B` recover the satisfying assignment `a`,
   via `algebraMap (ZMod p) F`, at every designated point `E i`.

Clause 2 ties the oracle to the instance: `C`, `a`, and `E` are explicit witnesses
in the conclusion, and the oracle's answers are the same data as the
satisfying assignment.
-/
theorem honestCompleteness_of_circuit_satisfiable
    {p : ℕ} [Fact p.Prime] {n : ℕ} (C : PCP.Circuit n) (hsat : C.Satisfiable)
    (H : Finset (ZMod p)) (m : ℕ) (hgrid : 2 * C.m ≤ H.card ^ m)
    (F : Type*) [Field F] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    (d0 : ℕ) (hd0 : m * (H.card - 1) ≤ d0) :
    ∃ (E : Fin (2 * C.m) ↪ (Fin m → H)) (Q : MvPolynomial (Fin m) (ZMod p))
      (a : Fin (2 * C.m) → ZMod p)
      (A : DeterministicSpacePointOracle (ZMod p) F m d0)
      (B : ManifoldAmbient F m → F),
      (C.toQSystem (p := p)).fullySat a ∧
        (∀ i, MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) Q = a i) ∧
        (∀ i, B (fun j => algebraMap (ZMod p) F ((E i : Fin m → H) j : ZMod p)) =
          algebraMap (ZMod p) F (a i)) ∧
        (∀ R : ManifoldLDTNonzeroSample (ZMod p) F m,
          deterministicSpacePointNonzeroAccepts (K := ZMod p) (F := F) (m := m) B A R) := by
  classical
  obtain ⟨E, Q, a, hfullysat, hQdeg, hQeval⟩ :=
    PCP.exists_lowDegreePolynomial_of_circuit_satisfiable C hsat H m hgrid
  have hQfdeg0 :
      (MvPolynomial.map (algebraMap (ZMod p) F) Q).totalDegree ≤ d0 := by
    have hmap :
        (MvPolynomial.map (algebraMap (ZMod p) F) Q).totalDegree ≤ Q.totalDegree := by
      unfold MvPolynomial.totalDegree
      exact Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap (ZMod p) F) Q)
    exact hmap.trans (hQdeg.trans hd0)
  set Qf : MvPolynomial (Fin m) F := MvPolynomial.map (algebraMap (ZMod p) F) Q with hQf
  have hQfdeg : Qf.totalDegree ≤ d0 := hQfdeg0
  refine ⟨E, Q, a,
    deterministicSpacePointOracleOfPolynomial (K := ZMod p) (F := F) Qf d0 hQfdeg,
    honestPointOracle (F := F) Qf, hfullysat, hQeval, ?_, ?_⟩
  · intro i
    show MvPolynomial.eval (fun j => algebraMap (ZMod p) F ((E i : Fin m → H) j : ZMod p)) Qf =
      algebraMap (ZMod p) F (a i)
    rw [hQf, eval_map_algebraMap_comp (K := ZMod p) (F := F) Q
      (fun j => ((E i : Fin m → H) j : ZMod p))]
    congr 1
    exact hQeval i
  · intro R
    exact deterministicSpacePointNonzeroAccepts_honestPointOracle
      (K := ZMod p) (F := F) Qf d0 hQfdeg R

end

end
end PCP.MRLowDegree
