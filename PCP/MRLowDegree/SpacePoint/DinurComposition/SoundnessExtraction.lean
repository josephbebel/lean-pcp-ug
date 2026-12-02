import PCP.MRLowDegree.Theorems
import PCP.MRLowDegree.SpacePoint.DinurComposition.HonestCompleteness
import PCP.LDT.PointCover
import PCP.HPS.SatReduction

/-!
# From the subspace-vs-point test to a soundness statement for circuits

This file relates the conclusion of the subspace-vs-point low degree test of Moshkovitz–Raz
(MR), *Sub-constant error low degree test of almost-linear size* ("the point oracle is close to
some global low-degree polynomial"), to soundness against unsatisfiable circuits, and shows that
the test alone does not give such soundness.  It uses:

* `PCP.MRLowDegree.subspaceVsPoint_soundness_listDecoding_fully_unconditional`, the list-decoding
  clause of MR Theorem 2: if the acceptance probability of a `DeterministicSpacePointOracle` is
  high enough, there is a list `L` of at most `2/δ'` polynomials of degree at most `d0` such
  that, with probability at least `1 - δcov`, either the sample disagrees with a fixed point
  oracle `a₀` or some `Q ∈ L` explains it;
* `PCP.exists_lowDegreePolynomial_of_circuit_satisfiable` and
  `PCP.MRLowDegree.honestCompleteness_of_circuit_satisfiable`, the arithmetization of a
  satisfying assignment and its honest oracle pair, whose grid embedding
  `E : Fin N ↪ GridPoint H m` and lift along `algebraMap (ZMod p) F` are used here.

## Main results

1. **Decoding** (`decodeAssignmentOfPolynomial`).  A polynomial `Q : MvPolynomial (Fin m) F`
   and a grid embedding `E` give an assignment `Fin N → K`: evaluate `Q` at the lifted grid
   point and pull the value back along the injective map `algebraMap K F`.  On the honest
   encoding this recovers the original values (`decodeAssignmentOfPolynomial_map_eq`).

2. **Decoding and unsatisfiability** (`not_fullySat_of_unsatisfiable`,
   `not_fullySat_decodeAssignmentOfPolynomial_of_unsatisfiable`).  By
   `Circuit.toQSystem_fullySat_iff_satisfiable` (`PCP.HPS.SatReduction`), if `C` is
   unsatisfiable then no assignment, in particular no decoded assignment of any polynomial,
   fully satisfies `C.toQSystem`.

3. **Union bound over the list.**  `eventProb_exists_mem_finset_le_sum` is the union bound over
   a `Finset`, and `consistency_le_delta_add_sum` combines it with the coupling bound
   `PCP.subspaceLDT_pointCover_ge` of MR §6.2: the consistency of the test with `a₀` is at most
   `δcov` plus the sum over `Q ∈ L` of the probability that `a₀` agrees with `Q` at the sampled
   point.

4. **The test alone is not sound for circuits** (`eventProb_pointCover_eq_one_honestPointOracle`).
   The per-candidate probability in 3 cannot be bounded using only the fact (2) that the decoded
   assignment of `Q` fails `C.toQSystem`: for any polynomial `Q` of degree at most `d0`, the
   point oracle `a₀ := honestPointOracle Q` agrees with `Q` everywhere, and the whole test then
   accepts with probability `1`
   (`eventProb_deterministicSpacePointNonzeroAccepts_honestPointOracle_eq_one`), whatever the
   circuit.  The low degree test checks only closeness to some low-degree polynomial, never the
   constraints at the circuit's grid positions, so a statement-dependent check must be composed
   with it.  The verifier of `PCP.MRLowDegree.SpacePoint.DinurComposition.Verifier` adds the
   outer verifier's decision predicate; its soundness is proved in
   `PCP.MRLowDegree.SpacePoint.DinurComposition.Soundness`.
-/

namespace PCP.MRLowDegree
section

open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m : ℕ}

/-! ## Decoding a candidate assignment from a polynomial -/

/-- **The assignment decoded from a polynomial.**  For a grid embedding
`E : Fin N ↪ GridPoint H m` (as produced by
`PCP.exists_lowDegreePolynomial_of_circuit_satisfiable`) and a polynomial
`Q : MvPolynomial (Fin m) F`, the `K`-valued assignment whose value at `i` is the preimage under
`algebraMap K F`, chosen by `Function.invFun`, of `Q` evaluated at the lifted grid point `E i`.
Since `algebraMap K F` is injective, this inverts the honest encoding
(`decodeAssignmentOfPolynomial_map_eq`). -/
def decodeAssignmentOfPolynomial {N : ℕ} (H : Finset K)
    (E : Fin N ↪ PCP.DHK.ReedMuller.LDE.GridPoint H m) (Q : MvPolynomial (Fin m) F) : Fin N → K :=
  fun i =>
    Function.invFun (algebraMap K F)
      (MvPolynomial.eval (fun j => algebraMap K F (PCP.DHK.ReedMuller.LDE.GridPoint.val (E i) j)) Q)

/-- **Decoding is exact on the honest encoding.**  If `Q₀ : MvPolynomial (Fin m) K` takes the
value `a i` at the designated point `E i`, then decoding `MvPolynomial.map (algebraMap K F) Q₀`
at `i` returns `a i`. -/
theorem decodeAssignmentOfPolynomial_map_eq {N : ℕ} (H : Finset K)
    (E : Fin N ↪ PCP.DHK.ReedMuller.LDE.GridPoint H m) (Q₀ : MvPolynomial (Fin m) K) (a : Fin N → K) (i : Fin N)
    (ha : MvPolynomial.eval (PCP.DHK.ReedMuller.LDE.GridPoint.val (E i)) Q₀ = a i) :
    decodeAssignmentOfPolynomial (K := K) (F := F) (m := m) H E
        (MvPolynomial.map (algebraMap K F) Q₀) i = a i := by
  unfold decodeAssignmentOfPolynomial
  rw [eval_map_algebraMap_comp (K := K) (F := F) Q₀ (PCP.DHK.ReedMuller.LDE.GridPoint.val (E i)), ha]
  exact Function.leftInverse_invFun (FaithfulSMul.algebraMap_injective K F) (a i)

/-! ## Decoding and unsatisfiability -/

/-- **Unsatisfiability rules out every assignment.**  The contrapositive of
`Circuit.toQSystem_fullySat_iff_satisfiable` (`PCP.HPS.SatReduction`): if `C` is unsatisfiable,
no assignment `a : Fin (2 * C.m) → ZMod p` fully satisfies the gadget system `C.toQSystem`. -/
theorem not_fullySat_of_unsatisfiable {p n' : ℕ} [Fact p.Prime] (C : PCP.Circuit n')
    (hunsat : ¬ C.Satisfiable) (a : Fin (2 * C.m) → ZMod p) :
    ¬ (C.toQSystem (p := p)).fullySat a := by
  intro hsat
  exact hunsat ((C.toQSystem_fullySat_iff_satisfiable (p := p)).mp ⟨a, hsat⟩)

/-- **No decoded assignment satisfies the arithmetization of an unsatisfiable circuit.**  For
`C` unsatisfiable, every polynomial `Q` decodes (via `decodeAssignmentOfPolynomial`, at any grid
embedding `E`) to an assignment that does not fully satisfy `C.toQSystem`.  For satisfiable `C`
this fails: the honest encoding of a satisfying assignment is a counterexample
(`PCP.MRLowDegree.honestCompleteness_of_circuit_satisfiable`). -/
theorem not_fullySat_decodeAssignmentOfPolynomial_of_unsatisfiable
    {p n' : ℕ} [Fact p.Prime] (C : PCP.Circuit n') (hunsat : ¬ C.Satisfiable)
    (H : Finset (ZMod p)) {m : ℕ} (E : Fin (2 * C.m) ↪ PCP.DHK.ReedMuller.LDE.GridPoint H m)
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    (Q : MvPolynomial (Fin m) F) :
    ¬ (C.toQSystem (p := p)).fullySat
      (decodeAssignmentOfPolynomial (K := ZMod p) (F := F) (m := m) H E Q) :=
  not_fullySat_of_unsatisfiable C hunsat _

/-! ## The union bound over the list, and why it does not give soundness

A union bound, its combination with the coupling bound `PCP.subspaceLDT_pointCover_ge` of MR
§6.2, and the example showing that the resulting per-candidate terms can equal `1`. -/

variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {d0 : ℕ}

omit [Field K] [Algebra K F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- **Union bound over a `Finset`.**  The probability that some `i ∈ L` has `E i ω` is at most
the sum of the probabilities.  This restates the private lemma `eventProb_exists_mem_le_sum` of
`PCP.LDT.SubspaceListDecoding`. -/
theorem eventProb_exists_mem_finset_le_sum {Ω ι : Type*} [Fintype Ω]
    (L : Finset ι) (E : ι → Ω → Prop) :
    eventProb (fun ω : Ω => ∃ i ∈ L, E i ω) ≤
      ∑ i ∈ L, eventProb (E i) := by
  classical
  have hsub :=
    eventProb_exists_le_sum (Ω := Ω) (ι := {i // i ∈ L})
      (fun i ω => E (i : ι) ω)
  have hev :
      eventProb (fun ω : Ω => ∃ i : {i // i ∈ L}, E (i : ι) ω) =
        eventProb (fun ω : Ω => ∃ i ∈ L, E i ω) := by
    congr 1
    funext ω
    apply propext
    constructor
    · rintro ⟨⟨i, hi⟩, hE⟩; exact ⟨i, hi, hE⟩
    · rintro ⟨i, hi, hE⟩; exact ⟨⟨i, hi⟩, hE⟩
  have hsum :
      (∑ i : {i // i ∈ L}, eventProb (E (i : ι))) =
        ∑ i ∈ L, eventProb (E i) := by
    rw [← Finset.sum_attach L (fun i => eventProb (E i))]
    rfl
  rw [hev] at hsub
  rw [hsum] at hsub
  exact hsub

/-- **Consistency is bounded by a sum over the list.**  Given the list-decoding coverage of `L`
against a point oracle `a₀` (the conclusion of
`subspaceVsPoint_soundness_listDecoding_fully_unconditional`), the consistency of the
subspace-vs-point system with `a₀` is at most `δcov` plus the sum, over `Q ∈ L`, of the
probability that `a₀` agrees with `Q` at the sampled point.  The proof combines
`PCP.subspaceLDT_pointCover_ge` with `eventProb_exists_mem_finset_le_sum`, specialized to
`spacePointSystemOfOracle`. -/
theorem consistency_le_delta_add_sum
    (A : DeterministicSpacePointOracle K F m d0)
    (a₀ : ManifoldAmbient F m → F)
    (L : Finset (MvPolynomial (Fin m) F)) {δcov : ℝ}
    (hcover : 1 - δcov ≤ eventProb (fun R :
          (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).Ω =>
        ¬ ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).localVal R =
              a₀ ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).pt R)) ∨
          ∃ Q ∈ L,
            (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).subExplains
              Q R)) :
    (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).consistency a₀ ≤
      δcov + ∑ Q ∈ L, eventProb (fun R :
          (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).Ω =>
        a₀ ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).pt R) =
          MvPolynomial.eval
            ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).pt R) Q) := by
  have hpc := PCP.subspaceLDT_pointCover_ge
    (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A) a₀ L hcover
  have hunion := eventProb_exists_mem_finset_le_sum
    (Ω := (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).Ω) (L := L)
    (E := fun Q R =>
      a₀ ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).pt R) =
        MvPolynomial.eval
          ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).pt R) Q)
  linarith [hpc, hunion]

/-- **The per-candidate term can equal `1`, whatever the circuit.**  For any polynomial `Q` of
degree at most `d0`, with the point oracle `a₀ := PCP.MRLowDegree.honestPointOracle Q` and the
matching honest subspace oracle, the per-candidate event in `consistency_le_delta_add_sum`
holds on every sample (both sides are the same evaluation of `Q`), so its probability is `1`.
Hence that probability cannot be bounded below `1` from the fact that the decoded assignment of
`Q` fails the circuit's constraints. -/
theorem eventProb_pointCover_eq_one_honestPointOracle
    (Q : MvPolynomial (Fin m) F) (hQ : Q.totalDegree ≤ d0) :
    eventProb (fun R :
        (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0)
            (deterministicSpacePointOracleOfPolynomial (K := K) (F := F) Q d0 hQ)).Ω =>
      honestPointOracle (F := F) Q
          ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0)
              (deterministicSpacePointOracleOfPolynomial (K := K) (F := F) Q d0 hQ)).pt R) =
        MvPolynomial.eval
          ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0)
              (deterministicSpacePointOracleOfPolynomial (K := K) (F := F) Q d0 hQ)).pt R)
          Q) = 1 := by
  have : Nonempty (ManifoldLDTNonzeroSample K F m) :=
    ⟨(1 : Fˣ), (fun _ => 0), (fun _ => 0), (fun _ => 0), (0 : F), (0 : F)⟩
  exact eventProb_eq_one_of_forall (fun R => rfl)

end

end
end PCP.MRLowDegree
