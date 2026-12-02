import PCP.MRLowDegree.Section7.Carrier.Agreement
import PCP.MRLowDegree.Section7.Carrier.CrossFamily
import PCP.MRLowDegree.Section7.Carrier.Frame
import PCP.MRLowDegree.Section7.Carrier.Coverage
import PCP.MRLowDegree.Section7.Frame.LinearChartCandidate
import PCP.MRLowDegree.Section7.Frame.SecondInstall
import PCP.MRLowDegree.Section7.Selection.DensityBridge
import PCP.MRLowDegree.Section7.Selection.RichFamilies
import PCP.MRLowDegree.Section8.Spotting.DistinctNonedge

/-!
# Moshkovitz–Raz Lemma 7.3: from a large clique to a polynomial

This file proves Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*: a large clique `U` in the consistency graph of local hyperplane decoders is
explained by a single polynomial `Q` of total degree `≤ 2d` (`largeClique_to_polynomial`).

Agreement is stated on carriers. Each represented hyperplane index `s` has a *carrier*, the
codimension-one affine flat `(plowDimFixedCoreSection8Hyperplane s).carrier`, and
`plowDimFixedCoreSection8PairExplains localPolynomial Q s` is the paper's `(Q ≡ A)(s)`: `Q`
agrees with the local decoder `A(s)` at every point of the carrier of `s`. An *install* is a
represented index `indexOfFrameBase frame base` built from a chosen frame and base point; the proof
replaces each selected clique member by an install with the same carrier, on whose chart the line
geometry can be computed.

The five steps of the paper are stated as named lemmas, and `largeClique_to_polynomial` composes
them:

1. random frame + Markov + Proposition 3.2 ⇒ a shared basis and two families in `U`
   (`exists_cliqueFrame`, which records the data in a `CliqueFrame`);
2. the Lagrange interpolant `Q` of `A(s₀), …, A(s_d)` along `y_k`, with `deg Q ≤ 2d` and
   `deg_{y_k} Q ≤ d` (also in `exists_cliqueFrame`);
3. `Q ≡ A` on every second-family member `s'_j` (Schwartz–Zippel on `y_k`-lines crossing the
   first family; `explains_secondFamily`);
4. `Q ≡ A` on every first-family member `s_j` (Schwartz–Zippel on `y₁`-lines crossing the
   second family; `explains_firstFamily`);
5. an arbitrary `s ∈ U` meets the two families on more than a `2d/|𝔽|` fraction of its carrier,
   so `Q ≡ A` on `s` by the multivariate Schwartz–Zippel lemma on the carrier
   (`explains_of_familyAgreement`).

The Schwartz–Zippel steps use
`plowDimFixedCoreSection8PairExplains_of_carrier_fraction_agreement`
(`PCP.MRLowDegree.Section7.Carrier.Agreement`, step 5) and
`eval_eq_eval_point_of_pairExplains_of_consistent` /
`plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement`
(`PCP.MRLowDegree.Section7.Carrier.CrossFamily`, steps 3-4).

All conclusions are per vertex and on the carrier. The stronger condition that `Q` agrees with
each target polynomial everywhere in the ambient space (`largeCliquePolynomialExplains`) cannot
hold for a clique with two transverse directions: the target polynomials
`ambientLift H_v (localPolynomial v)` differ from vertex to vertex, while
`eval_eq_on_all_points` would make each of them equal to `Q`.
-/

namespace PCP.MRLowDegree
section

namespace Lemma73Carrier

open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
variable {k : ℕ}
variable [Fintype (PlowDimRepresentedHyperplaneIndex K F k)]

omit [DecidableEq F] [Fintype (PlowDimRepresentedHyperplaneIndex K F k)] in
/--
**Per-crossing agreement** (the shared step of the proof of Lemma 7.3).

At a carrier point of `s` that also lies on a family member `f`'s carrier, where `Q`
explains `f` and `f` is clique-consistent with `s`, the candidate `Q` agrees with the
local decoder `A(s)`: `Q = A(f)` (`f`-explained) `= A(s)` (consistency at the shared
point).  This is the single crossing `l ∩ s_i` step, used both in the line
Schwartz–Zippel (steps 3-4) and the fraction Schwartz–Zippel (step 5).
-/
theorem agree_of_carrier_meet
    {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    (Q : MvPolynomial (Fin (k + 1)) F)
    (s f : PlowDimRepresentedHyperplaneIndex K F k)
    (hfexpl : plowDimFixedCoreSection8PairExplains (K := K) (F := F) (k := k) localPolynomial Q f)
    (hcons : plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial f s)
    (x : Fin k → F)
    (hmem :
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) f).carrier) :
    MvPolynomial.eval x (localPolynomial s) =
      MvPolynomial.eval
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x) Q := by
  classical
  set xi : Fin k → F :=
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) f).coordinateEquivCarrier.symm
      ⟨(plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x, hmem⟩ with hxi
  have hfpoint :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) f).point xi =
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x := by
    rw [hxi, ← SubfieldAffineFlat.coordinateEquivCarrier_apply, Equiv.apply_symm_apply]
  exact eval_eq_eval_point_of_pairExplains_of_consistent
    localPolynomial Q f s xi x hfpoint.symm hfexpl hcons

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
  [Fintype (PlowDimRepresentedHyperplaneIndex K F k)] in
/--
Clique consistency of two clique members, allowing the reflexive case `f = s`.
-/
theorem consistent_of_mem
    {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F k)}
    (hclique :
      ∀ s ∈ U, ∀ t ∈ U, s ≠ t →
        plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial s t)
    {f s : PlowDimRepresentedHyperplaneIndex K F k} (hf : f ∈ U) (hs : s ∈ U) :
    plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial f s := by
  by_cases hfs : f = s
  · subst hfs; intro y hyi hyj; rfl
  · exact hclique f hf s hs hfs

omit [DecidableEq F] [Fintype (PlowDimRepresentedHyperplaneIndex K F k)] in
/--
**Carrier-determination swap.**

If two represented indices `i`, `j` describe the same carrier and the decoder is
carrier-determined (`hsame`; in the paper `A` is assigned to affine subspaces), then
a candidate `Q` that explains `i` also explains `j`. This transfers explanations between a
selected clique member and the install with the same carrier. The proof applies
`agree_of_carrier_meet`: every chart point of `j`'s carrier lies on `i`'s carrier (they are
equal), where `Q = A(i) = A(j)`.
-/
theorem pairExplains_swap_of_sameCarrier
    {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    (hsame :
      Section8.DistinctNonedge.sameCarrierConsistent (K := K) (F := F) (k := k) localPolynomial)
    (Q : MvPolynomial (Fin (k + 1)) F)
    (i j : PlowDimRepresentedHyperplaneIndex K F k)
    (hcarrier :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier)
    (hi : plowDimFixedCoreSection8PairExplains (K := K) (F := F) (k := k) localPolynomial Q i) :
    plowDimFixedCoreSection8PairExplains (K := K) (F := F) (k := k) localPolynomial Q j := by
  intro y
  refine agree_of_carrier_meet Q j i hi (hsame i j hcarrier) y ?_
  rw [hcarrier]
  exact (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).point_mem_carrier y

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
  [Fintype (PlowDimRepresentedHyperplaneIndex K F k)] in
/--
Transport a clique-consistency edge across a same-carrier replacement on the
right.  This is used when the paper's selected second-family
member is represented by a shared-basis install with the same carrier.
-/
theorem consistent_swap_right_of_sameCarrier
    {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    (hsame :
      Section8.DistinctNonedge.sameCarrierConsistent (K := K) (F := F) (k := k) localPolynomial)
    {i j j' : PlowDimRepresentedHyperplaneIndex K F k}
    (hcarrier :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j').carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier)
    (hij : plowDimFixedCoreSection8Consistent
      (K := K) (F := F) (k := k) localPolynomial i j) :
    plowDimFixedCoreSection8Consistent
      (K := K) (F := F) (k := k) localPolynomial i j' := by
  intro x hxi hxj'
  have hxj :
      x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier := by
    rw [← hcarrier]
    exact hxj'
  have hjj' := hsame j j' hcarrier.symm
  calc
    plowDimFixedCoreSection8LocalValue
        (K := K) (F := F) (k := k) localPolynomial i x hxi =
      plowDimFixedCoreSection8LocalValue
        (K := K) (F := F) (k := k) localPolynomial j x hxj := hij x hxi hxj
    _ =
      plowDimFixedCoreSection8LocalValue
        (K := K) (F := F) (k := k) localPolynomial j' x hxj' := hjj' x hxj hxj'

omit [DecidableEq F] in
/--
**`Q` explains a selected first-family construction node via its install** (proof of
Lemma 7.3).

The candidate `Q` is the ambient Lagrange interpolant. The construction node `node` (one of
`c₀, …, c_d`) is realized by the first-family install
`inst := indexOfFrameBase (firstFamilyFrame n) base` (carrier transverse to the outer `y_k`
axis, base carrying the offset `firstCoord node`). `Q` explains `inst` by
`firstFamilyInstall_pairExplains`, and `pairExplains_swap_of_sameCarrier` transfers the
explanation to the selected member `firstNode`, which has the same carrier (`hcarrier`), using
the decoder's carrier-determination (`hsameCarrier`).

The remaining hypotheses are the offset base conditions (`hb1`/`hb2`), injectivity of the node
scalars (`hcoord`), the chart-pullback slice identity (`hslice`), and the carrier coincidence
(`hcarrier`) supplied by Proposition 3.2. -/
theorem candidate_explains_firstNode_of_install
    [DecidableEq K]
    {Node : Type*} [DecidableEq Node]
    {n : ℕ}
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (hsameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly : Node →
      MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (node : Node) (hnode : node ∈ firstNodes)
    (base : ManifoldAmbient F (n + 1 + 1))
    (hb1 : base (Fin.last (n + 1)) = algebraMap K F (firstCoord node))
    (hb2 : ∀ i : Fin (n + 1), base (Fin.castSucc i) = 0)
    (hslice : firstSlicePoly node =
      MvPolynomial.rename (innerChartEquiv n).symm
        (localPolynomial (indexOfFrameBase (K := K) (F := F) (n := n)
          (firstFamilyFrame (K := K) (F := F) n) base)))
    (firstNode : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hcarrier :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
          (indexOfFrameBase (K := K) (F := F) (n := n)
            (firstFamilyFrame (K := K) (F := F) n) base)).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) firstNode).carrier) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := n + 1) localPolynomial
      (largeCliqueAmbientCandidate (F := F) (Rest := Fin n) (k := n + 1)
        (largeCliqueCoordEquivLast n) firstNodes firstCoord firstSlicePoly)
      firstNode := by
  refine pairExplains_swap_of_sameCarrier (K := K) (F := F) (k := n + 1)
    hsameCarrier _
    (indexOfFrameBase (K := K) (F := F) (n := n) (firstFamilyFrame (K := K) (F := F) n) base)
    firstNode hcarrier ?_
  exact firstFamilyInstall_pairExplains (K := K) (F := F) (n := n)
    localPolynomial firstNodes firstCoord firstSlicePoly hcoord node hnode base hb1 hb2 hslice

/--
**Second-family carrier-determination swap from the shared-basis install**
(proof of Lemma 7.3).

`sharedBasisInstall_pairExplains` proves that the ambient Lagrange candidate explains
the installed second-family member.  If the installed member has the same carrier as
the selected clique member `secondNode`, then `sameCarrier` transports that
agreement to `secondNode`.  The same carrier equality also transports each
first/second clique-consistency edge to the installed representative beforehand.
-/
theorem candidate_explains_secondNode_of_sharedBasisInstall
    [DecidableEq K]
    {Node : Type*} [DecidableEq Node]
    {n : ℕ}
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (hsameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly : Node →
      MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (base : ManifoldAmbient F (n + 1 + 1))
    (hb1 : base (Fin.last (n + 1)) = 0)
    (hb2 : ∀ j : Fin n, base (Fin.castSucc (Fin.castSucc j)) = 0)
    {d : ℕ}
    {dir : RepresentedHyperplaneDirection K F (n + 1)}
    {A c₀ : ManifoldAmbient F (n + 1 + 1)}
    {hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir}
    (nodes : Finset (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir))
    (card_gt : d < nodes.card)
    (nodeOf : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir → Node)
    (hnodeOf : ∀ a ∈ nodes, nodeOf a ∈ firstNodes)
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (hcardNodes : firstNodes.card = d + 1)
    (chartParam : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir →
        (Fin (n + 1) → F) → LargeCliqueCoord (Fin n) → F)
    (hchart : ∀ a ∈ nodes, ∀ x : Fin (n + 1) → F,
      (fun cc : LargeCliqueCoord (LargeCliqueCoord (Fin n)) =>
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := n + 1) a.1)).point x ((largeCliqueCoordEquivLast n) cc)) =
        largeCliquePoint (chartParam a x) (algebraMap K F (firstCoord (nodeOf a))))
    (hlocal : ∀ a ∈ nodes, ∀ x : Fin (n + 1) → F,
      MvPolynomial.eval x
        (localPolynomial (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)) =
        MvPolynomial.eval (chartParam a x) (firstSlicePoly (nodeOf a)))
    (hlocalDeg : ∀ b : Fin (n + 1) → F,
      (coordinateLineRestriction (F := F) (k := n + 1) (Fin.last n) b
        (localPolynomial (indexOfFrameBase (K := K) (F := F) (n := n)
          (sharedBasisFrame (K := K) (F := F) n) base))).natDegree ≤ d)
    (secondNode : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hconsistentSelected : ∀ a ∈ nodes,
      plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial
        (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)
        secondNode)
    (hpoint : ∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
        (K := K) (F := F) (k := n + 1) dir),
      a ∈ nodes →
      ∃ xi : Fin (n + 1) → F,
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
            (indexOfFrameBase (K := K) (F := F) (n := n)
              (sharedBasisFrame (K := K) (F := F) n) base)).point
            (Function.update b (Fin.last n)
              (carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA a)) =
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
            (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := n + 1) a.1)).point xi)
    (hcarrier :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (indexOfFrameBase (K := K) (F := F) (n := n)
          (sharedBasisFrame (K := K) (F := F) n) base)).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) secondNode).carrier) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := n + 1) localPolynomial
      (largeCliqueAmbientCandidate (F := F) (Rest := Fin n) (k := n + 1)
        (largeCliqueCoordEquivLast n) firstNodes firstCoord firstSlicePoly)
      secondNode := by
  let install : PlowDimRepresentedHyperplaneIndex K F (n + 1) :=
    indexOfFrameBase (K := K) (F := F) (n := n)
      (sharedBasisFrame (K := K) (F := F) n) base
  refine pairExplains_swap_of_sameCarrier (K := K) (F := F) (k := n + 1)
    hsameCarrier _
    install secondNode ?_ ?_
  · dsimp [install]
    exact hcarrier
  · dsimp [install]
    exact LargeCliqueCarrierFrame.sharedBasisInstall_pairExplains
      (K := K) (F := F) (n := n)
      (localPolynomial := localPolynomial)
      (firstNodes := firstNodes) (firstCoord := firstCoord)
      (firstSlicePoly := firstSlicePoly) (d := d) (dir := dir)
      (A := A) (c₀ := c₀) (hA := hA)
      base hb1 hb2 nodes card_gt nodeOf hnodeOf hcoord hcardNodes
      chartParam hchart hlocal hlocalDeg
      (fun a ha =>
        consistent_swap_right_of_sameCarrier (K := K) (F := F) (k := n + 1)
          hsameCarrier hcarrier (hconsistentSelected a ha))
      hpoint

/--
**Output of steps 1-2** of the proof of Lemma 7.3.

The random-frame / Proposition 3.2 selection (a shared ambient basis and the two
`2d+1`-member families inside the clique `U`, with the `>2d/|𝔽|` Markov coverage of
every clique hyperplane), together with the ambient Lagrange candidate `Q` and its
agreement on the `d+1` construction nodes. Constructed by `exists_cliqueFrame` and used in
steps 3-5.
-/
structure CliqueFrame
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (U : Finset (PlowDimRepresentedHyperplaneIndex K F k))
    (d : ℕ) where
  /-- The candidate `Q` (Lagrange interpolation of `A(s₀)..A(s_d)` along `y_k`). -/
  candidate : MvPolynomial (Fin (k + 1)) F
  /-- `deg Q ≤ 2d`. -/
  candidate_totalDegree_le : candidate.totalDegree ≤ 2 * d
  /-- The `2d+1` first selected family members `s₀..s_{2d}` (`y_k`-offsets), all clique members. -/
  firstNode : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F k
  firstNode_mem : ∀ i, firstNode i ∈ U
  /-- The `2d+1` second selected family members `s'₀..s'_{2d}` (`y₁`-offsets), all clique
  members. -/
  secondNode : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F k
  secondNode_mem : ∀ j, secondNode j ∈ U
  /-- **Aligned installs of the second family** (the shared-basis realization).
  Each `secondInstall j` has the same carrier as `secondNode j`, but its `.point` chart is the
  aligned-frame chart on which the `y_k`-line / crossing geometry is provable. -/
  secondInstall : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F k
  /-- **Aligned installs of the first family** (the shared-basis realization).
  Each `firstInstall i` has the same carrier as `firstNode i`, with the aligned-frame chart. -/
  firstInstall : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F k
  /-- The second-family aligned install shares the carrier of the selected second member. -/
  secondInstall_carrier : ∀ j,
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondInstall j)).carrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier
  /-- The first-family aligned install shares the carrier of the selected first member. -/
  firstInstall_carrier : ∀ i,
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstInstall i)).carrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode i)).carrier
  /-- `(Q ≡ A)(s_i)` on the first `d+1` construction nodes (Lagrange interpolation). -/
  candidate_explains_construction :
    ∀ i : Fin (2 * d + 1), (i : ℕ) ≤ d →
      plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial candidate (firstNode i)
  /-- **Markov coverage** (used in step 5): every clique member's carrier
  meets the union of the two selected families on more than a `2d/|𝔽|` fraction. -/
  fraction_covered :
    ∀ s ∈ U,
      ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) <
        eventProb (fun x : ManifoldAmbient F k =>
          ∃ j : Fin (2 * d + 1),
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x ∈
                (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode j)).carrier ∨
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x ∈
                (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier)
  /-- (Step 3 geometry) The chart axis of the second family's `y_k`-lines. -/
  secondLineAxis : Fin k
  /-- The `>d` node coordinates of the second-family lines (the first-family crossings),
  per second-family install (the crossing coordinates depend on the install's base). -/
  secondNodeSet : Fin (2 * d + 1) → Finset F
  secondNodeSet_card : ∀ j, d < (secondNodeSet j).card
  /-- Along-line degree `≤ d` of the carrier difference: `Q` has `y_k`-degree `≤ d`,
  on the aligned install chart (where the `y_k`-line geometry is provable). -/
  second_alongLine_degree :
    ∀ (j : Fin (2 * d + 1)) (b : Fin k → F),
      (coordinateLineRestriction (F := F) (k := k) secondLineAxis b
          (localPolynomial (secondInstall j) -
            plowDimRepresentedHyperplanePullbackPolynomial
              (K := K) (F := F) (k := k) (secondInstall j) candidate)).natDegree ≤ d
  /-- Each second-family `y_k`-line node (on the install chart) crosses a first-family
  construction install (`i ≤ d`). -/
  second_crossing :
    ∀ (j : Fin (2 * d + 1)) (b : Fin k → F) (t : F), t ∈ secondNodeSet j →
      ∃ i : Fin (2 * d + 1), (i : ℕ) ≤ d ∧
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) (secondInstall j)).point
            (Function.update b secondLineAxis t) ∈
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstInstall i)).carrier
  /-- (Step 4 geometry) The chart axis of the first family's `y₁`-lines. -/
  firstLineAxis : Fin k
  /-- The `>2d` node coordinates of the first-family lines (the second-family crossings),
  per first-family install. -/
  firstNodeSet : Fin (2 * d + 1) → Finset F
  firstNodeSet_card : ∀ i, 2 * d < (firstNodeSet i).card
  /-- Along-line degree `≤ 2d` of the carrier difference (`deg Q ≤ 2d`),
  on the aligned install chart. -/
  first_alongLine_degree :
    ∀ (i : Fin (2 * d + 1)) (b : Fin k → F),
      (coordinateLineRestriction (F := F) (k := k) firstLineAxis b
          (localPolynomial (firstInstall i) -
            plowDimRepresentedHyperplanePullbackPolynomial
              (K := K) (F := F) (k := k) (firstInstall i) candidate)).natDegree ≤ 2 * d
  /-- Each first-family `y₁`-line node (on the install chart) crosses a second-family install. -/
  first_crossing :
    ∀ (i : Fin (2 * d + 1)) (b : Fin k → F) (t : F), t ∈ firstNodeSet i →
      ∃ j : Fin (2 * d + 1),
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) (firstInstall i)).point
            (Function.update b firstLineAxis t) ∈
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondInstall j)).carrier

/-! ## Selection: random frame, Markov, Prop 3.2

The density hypothesis `hlarge` is a density over the flat represented-index type;
the Markov/Prop 3.2 selection (`exists_selectedRichTransverseFamilies_of_finset_card_gt`)
needs a density over the carrier-vertex product `Direction × Slice`.
`selection_density_of_index_density` (`PCP.MRLowDegree.Section7.Selection.DensityBridge`)
converts between them by the many-to-one index↔fiber count, using the direction
count `card K ≤ card Direction` and the carrier-fiber uniformity
`|F|·|fiber| = M`. The Markov step (`PCP.MRLowDegree.Section7.Selection.Averaging`)
inside the selection then produces the two rich `2d+1`-member parallel families.

The lemma below takes the index-level density
`hlarge` (at `k = n + 1`, where the direction count is available) and produces the
`SelectedRichTransverseFamilies` over the carrier-vertex product `U' := U.image …`.
-/

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **Selection of the two families** (proof of Lemma 7.3). From the index-level
large-clique density `hlarge`, the carrier-vertex density conversion plus the
Markov/Prop 3.2 selection yield two rich `2d+1`-member parallel families over the
carrier-vertex product `U.image (toProd)`. The carrier-fiber uniformity
`|F|·|fiber| = M` is supplied by `cardF_mul_ofIndex_fiber_card`, so the only hypothesis is
`hlarge`. -/
theorem exists_selectedRichFamilies_of_largeClique
    {n : ℕ} {d : ℕ}
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1))}
    (hlarge :
      (((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) : ℝ) <
        (U.card : ℝ)) :
    Nonempty
      (SelectedRichTransverseFamilies
        (K := F) (V := ManifoldAmbient F (n + 1 + 1))
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
        (U.image (fun i =>
          (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := n + 1)
            (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1)))
            (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := n + 1) i)))
        (2 * d)) := by
  classical
  -- The carrier-vertex product equiv (`Direction × CommonSlice`, `|CommonSlice| = |F|`).
  set carrierEquiv :=
    plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := n + 1)
      (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1)) with hcarrierEquiv
  -- Density conversion: `hlarge` (over `Index`) ⇒ density over `Direction × Slice`.
  have hdensity :=
    selection_density_of_index_density (K := K) (F := F) (k := n + 1)
      (Slice := PlowDimFixedCoreSection8CarrierCommonSlice K F (n + 1))
      carrierEquiv (Fintype.card_fin _)
      (RepresentedHyperplaneDirection.card_le_card_direction (K := K) (F := F) (n := n))
      (fun V => le_of_eq (cardF_mul_ofIndex_fiber_card (K := K) (F := F) (k := n + 1) V)) hlarge
  -- The Markov / Prop 3.2 selection (`exists_selectedRichTransverseFamilies_of_finset_card_gt`).
  -- The directions are `F`-submodules of the `F`-vector space `ManifoldAmbient F (n+1+1)`,
  -- so the selection is instantiated with base field `F`.
  exact exists_selectedRichTransverseFamilies_of_finset_card_gt
    (K := F) (V := ManifoldAmbient F (n + 1 + 1))
    (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
    (fun dd => RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := n + 1) dd)
    (RepresentedHyperplaneDirection.dir_injective (K := K) (F := F) (k := n + 1))
    _ hdensity

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
  [Fintype (PlowDimRepresentedHyperplaneIndex K F k)] in
/-- **Node extraction** (index↔fiber correspondence, `U`-membership half).

For a single direction `dd` and a slice `t` selected in a family
(`(dd, t) ∈ U.image toProd`, where `toProd = carrierEquiv ∘ ofIndex`), there is a
clique member `i ∈ U` whose carrier vertex is exactly `carrierEquiv.symm (dd, t)`.
Any two such preimages share a carrier, so under `hsameCarrier` the choice does not affect
explanation or consistency. -/
theorem exists_node_in_U_of_mem_image
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F k)}
    {Slice : Type*} [DecidableEq Slice]
    (sliceEquiv :
      ∀ dd : RepresentedHyperplaneDirection K F k,
        PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) dd ≃ Slice)
    {dd : RepresentedHyperplaneDirection K F k} {t : Slice}
    (ht : (dd, t) ∈ U.image (fun i =>
      (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := k) sliceEquiv)
        (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i))) :
    ∃ i : PlowDimRepresentedHyperplaneIndex K F k, i ∈ U ∧
      PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i =
        (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := k) sliceEquiv).symm
          (dd, t) := by
  classical
  rw [Finset.mem_image] at ht
  obtain ⟨i, hiU, hi⟩ := ht
  exact ⟨i, hiU, by rw [← hi, Equiv.symm_apply_apply]⟩

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
  [Fintype (PlowDimRepresentedHyperplaneIndex K F k)] in
/-- **Node re-indexing** (the selection ⇒ `Fin (2d+1) → Index ∈ U` map).

A selected rich family contributes a `2d+1`-member slice finset `slices`
(`card = 2d+1`) whose members lie in `U.image toProd` (the `_mem` field at the
fixed selected direction `dir`).  Re-indexing `slices` by `Fin (2d+1)` via
`Finset.equivFinOfCardEq` and choosing, at each slice, a `U`-preimage clique member
(`exists_node_in_U_of_mem_image`) produces the `CliqueFrame.firstNode`/`secondNode`
data: a map `node : Fin (2d+1) → Index` with `node j ∈ U` and the carrier-vertex
identification `ofIndex (node j) = carrierEquiv.symm (dir, slices_j)`.  The latter
ties each node to its selected carrier vertex, as used by the install realization
(`PCP.MRLowDegree.Section7.Carrier.FrameRealization`). -/
theorem exists_node_map_of_selectedFamily
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F k)}
    {Slice : Type*} [DecidableEq Slice]
    (sliceEquiv :
      ∀ dd : RepresentedHyperplaneDirection K F k,
        PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) dd ≃ Slice)
    (dir : RepresentedHyperplaneDirection K F k)
    {d : ℕ} (slices : Finset Slice) (hcard : slices.card = 2 * d + 1)
    (hmem : ∀ t : Slice, t ∈ slices →
      (dir, t) ∈ U.image (fun i =>
        (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := k) sliceEquiv)
          (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i))) :
    ∃ node : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F k,
      (∀ j, node j ∈ U) ∧
      (∀ j, ∃ t : Slice, t ∈ slices ∧
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) (node j) =
          (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := k) sliceEquiv).symm
            (dir, t)) := by
  classical
  -- Re-index the `2d+1`-member slice finset by `Fin (2d+1)`.
  let e := slices.equivFinOfCardEq hcard
  -- For each index `j`, choose the `U`-preimage of the carrier vertex of the `j`-th slice.
  have hchoice : ∀ j : Fin (2 * d + 1),
      ∃ i : PlowDimRepresentedHyperplaneIndex K F k, i ∈ U ∧
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i =
          (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := k) sliceEquiv).symm
            (dir, ((e.symm j : { x // x ∈ slices }) : Slice)) := by
    intro j
    exact exists_node_in_U_of_mem_image (K := K) (F := F) (k := k) sliceEquiv
      (hmem _ (e.symm j).2)
  choose node hnodeU hnode using hchoice
  exact ⟨node, hnodeU, fun j => ⟨((e.symm j : { x // x ∈ slices }) : Slice), (e.symm j).2, hnode j⟩⟩

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
  [Fintype (PlowDimRepresentedHyperplaneIndex K F k)] in
/--
**Node re-indexing with the slice coordinates retained.**

The stronger form of `exists_node_map_of_selectedFamily` needed for the coverage and
transverse-coordinate fields of `CliqueFrame`: the selected family is re-indexed by an injective
map `sliceOf : Fin (2d+1) → Slice`, and each clique node is tied to exactly that slice in the
carrier-vertex product. `exists_node_map_of_selectedFamily` gives only an existential slice per
node, which suffices for membership but not for the `2d+1` distinct coordinates used in the
proof of Lemma 7.3.
-/
theorem exists_node_map_of_selectedFamily_with_sliceMap
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F k)}
    {Slice : Type*} [DecidableEq Slice]
    (sliceEquiv :
      ∀ dd : RepresentedHyperplaneDirection K F k,
        PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) dd ≃ Slice)
    (dir : RepresentedHyperplaneDirection K F k)
    {d : ℕ} (slices : Finset Slice) (hcard : slices.card = 2 * d + 1)
    (hmem : ∀ t : Slice, t ∈ slices →
      (dir, t) ∈ U.image (fun i =>
        (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := k) sliceEquiv)
          (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i))) :
    ∃ (sliceOf : Fin (2 * d + 1) → Slice)
      (node : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F k),
      Function.Injective sliceOf ∧
      (∀ j, sliceOf j ∈ slices) ∧
      (∀ j, node j ∈ U) ∧
      (∀ j,
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) (node j) =
          (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := k) sliceEquiv).symm
            (dir, sliceOf j)) := by
  classical
  let e := slices.equivFinOfCardEq hcard
  let sliceOf : Fin (2 * d + 1) → Slice :=
    fun j => ((e.symm j : { x // x ∈ slices }) : Slice)
  have hslice_mem : ∀ j, sliceOf j ∈ slices := by
    intro j
    exact (e.symm j).2
  have hslice_inj : Function.Injective sliceOf := by
    intro i j hij
    have hsub : e.symm i = e.symm j := Subtype.ext hij
    exact e.symm.injective hsub
  have hchoice : ∀ j : Fin (2 * d + 1),
      ∃ i : PlowDimRepresentedHyperplaneIndex K F k, i ∈ U ∧
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i =
          (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := k) sliceEquiv).symm
            (dir, sliceOf j) := by
    intro j
    exact exists_node_in_U_of_mem_image (K := K) (F := F) (k := k) sliceEquiv
      (hmem _ (hslice_mem j))
  choose node hnodeU hnode using hchoice
  exact ⟨sliceOf, node, hslice_inj, hslice_mem, hnodeU, hnode⟩

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **Selection → clique nodes** (proof of Lemma 7.3). Runs the probabilistic selection
(`exists_selectedRichFamilies_of_largeClique`) and re-indexes both selected
families by clique nodes (`exists_node_map_of_selectedFamily`), giving:
the two distinct selected directions `dFirst ≠ dSecond` (via `dir_injective`), the two
`2d+1`-member node maps `firstNode`/`secondNode` (all in `U`), and the carrier-vertex ties
`ofIndex (node j) = carrierEquiv.symm (dir, tⱼ)` identifying each node with its selected
carrier vertex. `exists_selectedNodes_of_largeClique_with_sliceMaps` is the variant that also
keeps the slice coordinates. -/
theorem exists_selectedNodes_of_largeClique
    {n d : ℕ}
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1))}
    (hlarge :
      (((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) : ℝ) <
        (U.card : ℝ)) :
    ∃ (dFirst dSecond : RepresentedHyperplaneDirection K F (n + 1))
      (firstNode secondNode :
        Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F (n + 1)),
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst ≠
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond ∧
      (∀ j, firstNode j ∈ U) ∧ (∀ j, secondNode j ∈ U) ∧
      (∀ j, ∃ t : PlowDimFixedCoreSection8CarrierCommonSlice K F (n + 1),
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := n + 1)
            (firstNode j) =
          (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := n + 1)
            (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))).symm
            (dFirst, t)) ∧
      (∀ j, ∃ t : PlowDimFixedCoreSection8CarrierCommonSlice K F (n + 1),
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := n + 1)
            (secondNode j) =
          (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := n + 1)
            (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))).symm
            (dSecond, t)) := by
  classical
  obtain ⟨Fsel⟩ := exists_selectedRichFamilies_of_largeClique (K := K) (F := F) (n := n) (d := d) hlarge
  -- Re-index both selected slice families by clique nodes.
  obtain ⟨firstNode, hfirstU, hfirstTie⟩ :=
    exists_node_map_of_selectedFamily (K := K) (F := F) (k := n + 1)
      (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))
      Fsel.first (d := d) Fsel.firstSlices Fsel.firstSlices_card Fsel.firstSlices_mem
  obtain ⟨secondNode, hsecondU, hsecondTie⟩ :=
    exists_node_map_of_selectedFamily (K := K) (F := F) (k := n + 1)
      (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))
      Fsel.second (d := d) Fsel.secondSlices Fsel.secondSlices_card Fsel.secondSlices_mem
  refine ⟨Fsel.first, Fsel.second, firstNode, secondNode, ?_, hfirstU, hsecondU, ?_, ?_⟩
  · -- distinct directions (carrier-faithful: `dir` is injective on directions)
    intro h
    exact Fsel.directions_distinct
      (RepresentedHyperplaneDirection.dir_injective (K := K) (F := F) (k := n + 1) h)
  · intro j; obtain ⟨t, _, ht⟩ := hfirstTie j; exact ⟨t, ht⟩
  · intro j; obtain ⟨t, _, ht⟩ := hsecondTie j; exact ⟨t, ht⟩

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/--
**Selection → clique nodes, with slice coordinates retained.**

This variant keeps the injective slice-coordinate maps for both selected
families.  Those maps are the source of the distinct `c_j`/`c'_j` offsets used by
the coverage and line-crossing fields of `CliqueFrame`.
-/
theorem exists_selectedNodes_of_largeClique_with_sliceMaps
    {n d : ℕ}
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1))}
    (hlarge :
      (((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) : ℝ) <
        (U.card : ℝ)) :
    ∃ (dFirst dSecond : RepresentedHyperplaneDirection K F (n + 1))
      (firstSlice secondSlice :
        Fin (2 * d + 1) → PlowDimFixedCoreSection8CarrierCommonSlice K F (n + 1))
      (firstNode secondNode :
        Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F (n + 1)),
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst ≠
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond ∧
      Function.Injective firstSlice ∧ Function.Injective secondSlice ∧
      (∀ j, firstNode j ∈ U) ∧ (∀ j, secondNode j ∈ U) ∧
      (∀ j,
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := n + 1)
            (firstNode j) =
          (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := n + 1)
            (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))).symm
            (dFirst, firstSlice j)) ∧
      (∀ j,
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := n + 1)
            (secondNode j) =
          (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := n + 1)
            (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))).symm
            (dSecond, secondSlice j)) := by
  classical
  obtain ⟨Fsel⟩ :=
    exists_selectedRichFamilies_of_largeClique (K := K) (F := F) (n := n) (d := d) hlarge
  obtain ⟨firstSlice, firstNode, hfirstSliceInj, _hfirstSliceMem, hfirstU, hfirstTie⟩ :=
    exists_node_map_of_selectedFamily_with_sliceMap (K := K) (F := F) (k := n + 1)
      (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))
      Fsel.first (d := d) Fsel.firstSlices Fsel.firstSlices_card Fsel.firstSlices_mem
  obtain ⟨secondSlice, secondNode, hsecondSliceInj, _hsecondSliceMem, hsecondU, hsecondTie⟩ :=
    exists_node_map_of_selectedFamily_with_sliceMap (K := K) (F := F) (k := n + 1)
      (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))
      Fsel.second (d := d) Fsel.secondSlices Fsel.secondSlices_card Fsel.secondSlices_mem
  refine ⟨Fsel.first, Fsel.second, firstSlice, secondSlice, firstNode, secondNode,
    ?_, hfirstSliceInj, hsecondSliceInj, hfirstU, hsecondU, hfirstTie, hsecondTie⟩
  intro h
  exact Fsel.directions_distinct
    (RepresentedHyperplaneDirection.dir_injective (K := K) (F := F) (k := n + 1) h)

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
  [Fintype (PlowDimRepresentedHyperplaneIndex K F k)] in
/-- A represented hyperplane direction is a proper codimension-one submodule, so
there is an ambient vector transverse to it. -/
theorem exists_transverseVector_of_representedDirection
    (d : RepresentedHyperplaneDirection K F k) :
    ∃ A : ManifoldAmbient F (k + 1),
      A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d := by
  classical
  have hproper :
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d ≠ ⊤ :=
    codim_one_ne_top
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d)
      (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := k) d)
  by_contra hnone
  apply hproper
  apply le_antisymm le_top
  intro x _
  by_contra hx
  exact hnone ⟨x, hx⟩

omit [Fintype Fˣ] [Fintype Kˣ] in
/--
**Coverage field from selected-node slice maps** (proof of Lemma 7.3).

The selected-node theorem with retained slice maps supplies clique nodes
and injective slice coordinates. Given transverse anchors for the two selected
directions, the carrier-product ties write each selected node's carrier as a
coset of the corresponding direction, and `carrierTransverseCoord_spec` supplies
the offset witness. This proves the `CliqueFrame.fraction_covered` condition
via `fraction_covered_of_transverse_data`.
-/
theorem fraction_covered_of_selectedNodeSliceMaps
    {n d : ℕ}
    (s : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (dFirst dSecond : RepresentedHyperplaneDirection K F (n + 1))
    (hdir_ne :
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst ≠
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond)
    (firstSlice secondSlice :
      Fin (2 * d + 1) → PlowDimFixedCoreSection8CarrierCommonSlice K F (n + 1))
    (hfirstSliceInj : Function.Injective firstSlice)
    (hsecondSliceInj : Function.Injective secondSlice)
    (firstNode secondNode :
      Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hfirstTie : ∀ j,
      PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := n + 1)
          (firstNode j) =
        (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := n + 1)
          (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))).symm
          (dFirst, firstSlice j))
    (hsecondTie : ∀ j,
      PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := n + 1)
          (secondNode j) =
        (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := n + 1)
          (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))).symm
          (dSecond, secondSlice j))
    (AFirst c₀First : ManifoldAmbient F (n + 1 + 1))
    (hAFirst : AFirst ∉
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst)
    (ASecond c₀Second : ManifoldAmbient F (n + 1 + 1))
    (hASecond : ASecond ∉
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond) :
    ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) <
      eventProb (fun x : ManifoldAmbient F (n + 1) =>
        ∃ j : Fin (2 * d + 1),
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s).point x ∈
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode j)).carrier ∨
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s).point x ∈
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier) := by
  classical
  let sliceEquiv :=
    plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1)
  let firstFiber :
      Fin (2 * d + 1) →
        PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) dFirst :=
    fun j => (sliceEquiv dFirst).symm (firstSlice j)
  let secondFiber :
      Fin (2 * d + 1) →
        PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) dSecond :=
    fun j => (sliceEquiv dSecond).symm (secondSlice j)
  let cFirst : Fin (2 * d + 1) → F :=
    fun j => carrierTransverseCoord (K := K) (F := F) (n := n)
      dFirst AFirst c₀First hAFirst (firstFiber j)
  let cSecond : Fin (2 * d + 1) → F :=
    fun j => carrierTransverseCoord (K := K) (F := F) (n := n)
      dSecond ASecond c₀Second hASecond (secondFiber j)
  let zFirst : Fin (2 * d + 1) → ManifoldAmbient F (n + 1 + 1) :=
    fun j => PlowDimFixedCoreSection8CarrierDirectionFiber.representativeBase
      (K := K) (F := F) (k := n + 1) dFirst (firstFiber j)
  let zSecond : Fin (2 * d + 1) → ManifoldAmbient F (n + 1 + 1) :=
    fun j => PlowDimFixedCoreSection8CarrierDirectionFiber.representativeBase
      (K := K) (F := F) (k := n + 1) dSecond (secondFiber j)
  have hcFirst : Function.Injective cFirst := by
    intro i j hij
    have hfib :
        firstFiber i = firstFiber j :=
      carrierTransverseCoord_injective (K := K) (F := F) (n := n)
        dFirst AFirst c₀First hAFirst hij
    have hslice : firstSlice i = firstSlice j := by
      have := congrArg (fun a => sliceEquiv dFirst a) hfib
      simpa [firstFiber, sliceEquiv] using this
    exact hfirstSliceInj hslice
  have hcSecond : Function.Injective cSecond := by
    intro i j hij
    have hfib :
        secondFiber i = secondFiber j :=
      carrierTransverseCoord_injective (K := K) (F := F) (n := n)
        dSecond ASecond c₀Second hASecond hij
    have hslice : secondSlice i = secondSlice j := by
      have := congrArg (fun a => sliceEquiv dSecond a) hfib
      simpa [secondFiber, sliceEquiv] using this
    exact hsecondSliceInj hslice
  have hcarrFirst : ∀ j,
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode j)).carrier =
        (fun w => zFirst j + w) ''
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst :
            Set (ManifoldAmbient F (n + 1 + 1))) := by
    intro j
    simpa [sliceEquiv, firstFiber, zFirst] using
      carrier_eq_base_add_dir_of_ofIndex_eq_product_symm
        (K := K) (F := F) (k := n + 1) sliceEquiv (hfirstTie j)
  have hcarrSecond : ∀ j,
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier =
        (fun w => zSecond j + w) ''
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond :
            Set (ManifoldAmbient F (n + 1 + 1))) := by
    intro j
    simpa [sliceEquiv, secondFiber, zSecond] using
      carrier_eq_base_add_dir_of_ofIndex_eq_product_symm
        (K := K) (F := F) (k := n + 1) sliceEquiv (hsecondTie j)
  have hzFirst : ∀ j,
      c₀First + (cFirst j) • AFirst - zFirst j ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst := by
    intro j
    simpa [cFirst, zFirst] using
      carrierTransverseCoord_spec (K := K) (F := F) (n := n)
        dFirst AFirst c₀First hAFirst (firstFiber j)
  have hzSecond : ∀ j,
      c₀Second + (cSecond j) • ASecond - zSecond j ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond := by
    intro j
    simpa [cSecond, zSecond] using
      carrierTransverseCoord_spec (K := K) (F := F) (n := n)
        dSecond ASecond c₀Second hASecond (secondFiber j)
  exact fraction_covered_of_transverse_data (K := K) (F := F) (k := n + 1)
    (d := d) s firstNode secondNode dFirst dSecond hdir_ne
    AFirst c₀First hAFirst cFirst hcFirst zFirst hcarrFirst hzFirst
    ASecond c₀Second hASecond cSecond hcSecond zSecond hcarrSecond hzSecond

omit [Fintype Fˣ] [Fintype Kˣ] in
/--
**Large-clique selection with the coverage field** (proof of Lemma 7.3).

Combines the density/Markov selection with retained slice maps and the coverage
lemma above. The result gives clique nodes, injective slice maps,
carrier-product ties, and the `CliqueFrame.fraction_covered` condition for all `s ∈ U`.
-/
theorem exists_selectedNodes_with_coverage_of_largeClique
    {n d : ℕ}
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1))}
    (hlarge :
      (((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) : ℝ) <
        (U.card : ℝ)) :
    ∃ (dFirst dSecond : RepresentedHyperplaneDirection K F (n + 1))
      (firstSlice secondSlice :
        Fin (2 * d + 1) → PlowDimFixedCoreSection8CarrierCommonSlice K F (n + 1))
      (firstNode secondNode :
        Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F (n + 1)),
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst ≠
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond ∧
      Function.Injective firstSlice ∧ Function.Injective secondSlice ∧
      (∀ j, firstNode j ∈ U) ∧ (∀ j, secondNode j ∈ U) ∧
      (∀ j,
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := n + 1)
            (firstNode j) =
          (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := n + 1)
            (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))).symm
            (dFirst, firstSlice j)) ∧
      (∀ j,
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := n + 1)
            (secondNode j) =
          (plowDimCarrierVertexEquivDirectionProduct (K := K) (F := F) (k := n + 1)
            (plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1))).symm
            (dSecond, secondSlice j)) ∧
      (∀ s ∈ U,
        ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) <
          eventProb (fun x : ManifoldAmbient F (n + 1) =>
            ∃ j : Fin (2 * d + 1),
              (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s).point x ∈
                  (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode j)).carrier ∨
              (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s).point x ∈
                  (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier)) := by
  classical
  obtain ⟨dFirst, dSecond, firstSlice, secondSlice, firstNode, secondNode, hdir_ne,
    hfirstSliceInj, hsecondSliceInj, hfirstU, hsecondU, hfirstTie, hsecondTie⟩ :=
    exists_selectedNodes_of_largeClique_with_sliceMaps
      (K := K) (F := F) (n := n) (d := d) hlarge
  obtain ⟨AFirst, hAFirst⟩ :=
    exists_transverseVector_of_representedDirection (K := K) (F := F) (k := n + 1) dFirst
  obtain ⟨ASecond, hASecond⟩ :=
    exists_transverseVector_of_representedDirection (K := K) (F := F) (k := n + 1) dSecond
  refine ⟨dFirst, dSecond, firstSlice, secondSlice, firstNode, secondNode,
    hdir_ne, hfirstSliceInj, hsecondSliceInj, hfirstU, hsecondU, hfirstTie, hsecondTie, ?_⟩
  intro s hs
  exact fraction_covered_of_selectedNodeSliceMaps
    (K := K) (F := F) (n := n) (d := d) s dFirst dSecond hdir_ne
    firstSlice secondSlice hfirstSliceInj hsecondSliceInj firstNode secondNode
    hfirstTie hsecondTie AFirst 0 hAFirst ASecond 0 hASecond

/--
**Steps 1-2** of the proof of Lemma 7.3: a large clique yields a `CliqueFrame`.

In the paper: choose random linearly independent `y₁..y_{k-1} ∈ ℍ^k` (here `K` plays the role
of the subfield `ℍ`); the fraction `X` of the `|𝔽|` induced hyperplanes lying in `U` has
`E[X] = |U|/|V| > 2d/|𝔽| + 1/|ℍ|`, so by Markov `Pr[X > 2d/|𝔽|] > 1/|ℍ|`; Proposition 3.2 then
supplies a basis `y₁..y_k` and the two `2d+1`-member families in `U`. The Lagrange
interpolant along `y_k` of the first `d + 1` first-family polynomials is the candidate.

The proof here:

* `exists_selectedNodes_with_coverage_of_largeClique` gives two distinct directions, two
  families of `2d + 1` clique members with injective slice maps, and the coverage field;
* `exists_sharedBasisFrames` gives one shared basis `y₁, …, y_k`, with frames spanning the two
  directions and `w = y_k` in the second direction but not the first;
* the candidate `Q` is `largeCliqueAmbientCandidateLinearChart` on the dual-basis chart
  `frameDualChart` of the first frame, interpolating the local polynomials of the first
  `d + 1` first-family installs;
* each selected member is replaced by an install with the same carrier, on whose chart the
  along-line degree bounds and the two family crossings are computed.

All agreement conclusions are carrier-local (`pairExplains`).
-/
theorem exists_cliqueFrame
    {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {d : ℕ}
    -- `k ≥ 1`, written `k = n + 1` in the proof (the paper has `k ≥ 2`). The selection needs an
    -- outer axis: `card_le_card_direction` fails at `k = 0`, where the only direction `⊥`
    -- undercounts `K`.
    (hk : 1 ≤ k)
    (hdeg : ∀ s, (localPolynomial s).totalDegree ≤ d)
    -- Carrier-determination: in the paper the decoder `A` is assigned to affine
    -- subspaces (carriers), not to indices carrying a frame. This lets the proof replace a
    -- selected member by an install with the same carrier.
    (hsameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent (K := K) (F := F) (k := k) localPolynomial)
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F k)}
    (hclique :
      ∀ s ∈ U, ∀ t ∈ U, s ≠ t →
        plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial s t)
    (hlarge :
      (((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) <
        (U.card : ℝ)) :
    Nonempty (CliqueFrame (K := K) (F := F) (k := k) localPolynomial U d) := by
  -- Write `k = n + 1` (`hk`), the form in which the selection and the family geometry
  -- are stated.
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let oldIndexFintype : Fintype (PlowDimRepresentedHyperplaneIndex K F (n + 1)) :=
    inferInstance
  let canonicalIndexFintype :
      Fintype (PlowDimRepresentedHyperplaneIndex K F (n + 1)) :=
    Fin.fintype
      (@Fintype.card (PlowDimRepresentedHyperplane K F (n + 1))
        (plowDimRepresentedHyperplaneFintype (K := K) (F := F) (k := n + 1)))
  have hcardIndex :
      (@Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) oldIndexFintype : ℕ) =
        @Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1))
          canonicalIndexFintype := by
    exact @Fintype.card_congr
      (PlowDimRepresentedHyperplaneIndex K F (n + 1))
      (PlowDimRepresentedHyperplaneIndex K F (n + 1))
      oldIndexFintype canonicalIndexFintype (Equiv.refl _)
  have hlargeSucc :
      (((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ)) *
          ((@Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1))
            canonicalIndexFintype : ℕ) : ℝ) <
        (U.card : ℝ) := by
    rw [← hcardIndex]
    simpa [Nat.succ_eq_add_one] using hlarge
  obtain ⟨dFirst, dSecond, firstSlice, secondSlice, firstNode, secondNode, hdir_ne,
      hfirstSliceInj, hsecondSliceInj, hfirstU, hsecondU, hfirstTie, hsecondTie,
      hfractionCovered⟩ :=
    exists_selectedNodes_with_coverage_of_largeClique
      (K := K) (F := F) (n := n) (d := d) (U := U) hlargeSucc
  have hdirections_ne : dFirst ≠ dSecond := by
    intro h
    exact hdir_ne (by rw [h])
  -- The shared `K`-basis: one ordered basis `y₁,…,y_k`
  -- realizing both families. `firstFrame` columns span `dFirst.dir`; `secondFrame`
  -- columns span `dSecond.dir`; `w = y_k ∈ dSecond.dir \ dFirst.dir` is the shared
  -- transverse vector.  `secondFrame`'s last column embeds to `w` (its other columns
  -- lie in `dFirst.dir`); `firstFrame`'s last column embeds outside `dSecond.dir`
  -- (its other columns lie in `dSecond.dir`).
  obtain ⟨firstFrame, secondFrame, w, hFspD, hFspE, hw_notin_first, hw_in_dSecond,
      hw_notin_dFirst, hsecondLast, hsecondOther, hfirstLast, hfirstOther⟩ :=
    exists_sharedBasisFrames (K := K) (F := F) (n := n) hdirections_ne
  -- The dual-basis chart `L'` of the first frame: inner coords = dual basis of
  -- `firstFrame` columns (= `y₁,…,y_{k-1}`), outer coord = the `w`(= y_k)-coefficient.
  let colEquiv : LargeCliqueCoord (Fin n) ≃ Fin (n + 1) := innerChartEquiv n
  let firstFullChart :=
    frameDualChart (fun i => embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 i))
      firstFrame.2 w hw_notin_first colEquiv
  let firstSliceEquiv :=
    plowDimFixedCoreSection8CarrierCommonSliceEquiv (K := K) (F := F) (k := n + 1)
  let firstFiber :
      Fin (2 * d + 1) →
        PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) dFirst :=
    fun j => (firstSliceEquiv dFirst).symm (firstSlice j)
  let secondFiber :
      Fin (2 * d + 1) →
        PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) dSecond :=
    fun j => (firstSliceEquiv dSecond).symm (secondSlice j)
  -- First-family installs: `s_i = indexOfFrameBase firstFrame (cᵢ • w)`
  -- with the `K`-rational (`F`-valued) node offset
  -- `cᵢ = carrierTransverseCoord dFirst w 0 (firstFiber i)`.
  let firstCoord : Fin (2 * d + 1) → F := fun j =>
    carrierTransverseCoord (K := K) (F := F) (n := n) dFirst w 0 hw_notin_dFirst (firstFiber j)
  let firstBase : Fin (2 * d + 1) → ManifoldAmbient F (n + 1 + 1) := fun j => firstCoord j • w
  let firstInstall : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F (n + 1) :=
    fun i => indexOfFrameBase (K := K) (F := F) (n := n) firstFrame (firstBase i)
  -- The first-family slice polynomial: the install's local decoder relabelled by `colEquiv`.
  let firstSlicePoly : Fin (2 * d + 1) → MvPolynomial (LargeCliqueCoord (Fin n)) F :=
    fun j => MvPolynomial.rename (innerChartEquiv n).symm (localPolynomial (firstInstall j))
  -- The candidate `Q` (linear chart, on the dual-basis chart `firstFullChart`).
  let firstNodes : Finset (Fin (2 * d + 1)) := Finset.filter (fun i => (i : ℕ) ≤ d) Finset.univ
  let Q : MvPolynomial (Fin (n + 1 + 1)) F :=
    largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
      firstFullChart firstNodes firstCoord firstSlicePoly
  -- First install carrier match: `s_i`'s carrier is `firstNode i`'s.
  have hfirstInstallCarrier : ∀ i : Fin (2 * d + 1),
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstInstall i)).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode i)).carrier := by
    intro i
    have hmatch :=
      carrier_smulBase_install_eq (K := K) (F := F) (n := n) dFirst w firstFrame hFspD
        hw_notin_dFirst (firstFiber i)
    have hcar : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode i)).carrier =
        (firstFiber i).1.1 := by
      have h1 : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode i)).carrier =
          (PlowDimFixedCoreSection8CarrierVertex.ofIndex
            (K := K) (F := F) (k := n + 1) (firstNode i)).1 := rfl
      rw [h1, hfirstTie i]; rfl
    show (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (indexOfFrameBase (K := K) (F := F) (n := n) firstFrame (firstCoord i • w))).carrier = _
    rw [hmatch, hcar]
    exact PlowDimFixedCoreSection8CarrierVertex.carrier_representative
      (K := K) (F := F) (k := n + 1) (firstFiber i).1
  -- Second-family installs: installed in the same shared
  -- basis (last column = `w = y_k`, an inner axis of `s'_j` since `w ∈ dSecond.dir`), with the
  -- crossing `hpoint` witnesses against the first family and the zero-`w`-coord base.
  have hsecondInstallData : ∀ j : Fin (2 * d + 1),
      ∃ base : ManifoldAmbient F (n + 1 + 1),
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
            (indexOfFrameBase (K := K) (F := F) (n := n) secondFrame base)).carrier =
          (secondFiber j).1.1 ∧
        (frameDualBasis (fun i => embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 i))
            firstFrame.2 w hw_notin_first).repr base (Fin.last (n + 1)) = 0 ∧
        (∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
            (K := K) (F := F) (k := n + 1) dFirst),
          ∃ xi : Fin (n + 1) → F,
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
                (indexOfFrameBase (K := K) (F := F) (n := n) secondFrame base)).point
                (Function.update b (Fin.last n)
                  (carrierTransverseCoord (K := K) (F := F) (n := n) dFirst w base
                    hw_notin_dFirst a)) =
              (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
                (PlowDimFixedCoreSection8CarrierVertex.representative
                  (K := K) (F := F) (k := n + 1) a.1)).point xi) := by
    intro j
    exact exists_secondFamilyInstall_sharedBasis (K := K) (F := F) (n := n)
      firstFrame secondFrame w hw_notin_first hw_notin_dFirst hFspE hsecondLast hsecondOther
      (secondFiber j)
  choose secondBase hsecondBaseCarrier hsecondBaseWzero secondHpoint using hsecondInstallData
  let secondInstall : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F (n + 1) :=
    fun j => indexOfFrameBase (K := K) (F := F) (n := n) secondFrame (secondBase j)
  have hsecondInstallCarrier : ∀ j : Fin (2 * d + 1),
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondInstall j)).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier := by
    intro j
    have hcar : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier =
        (secondFiber j).1.1 := by
      have h1 : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier =
          (PlowDimFixedCoreSection8CarrierVertex.ofIndex
            (K := K) (F := F) (k := n + 1) (secondNode j)).1 := rfl
      rw [h1, hsecondTie j]; rfl
    show (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (indexOfFrameBase (K := K) (F := F) (n := n) secondFrame (secondBase j))).carrier = _
    rw [hsecondBaseCarrier j, hcar]
  -- The `dSecond`-transverse anchor for the first family's `y₁`-line crossings:
  -- `firstFrame`'s last column embeds outside `dSecond.dir` (`hfirstLast`).
  let A_first : ManifoldAmbient F (n + 1 + 1) :=
    embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 (Fin.last n))
  have hA_first : A_first ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond :=
    hfirstLast
  -- First-family crossing `hpoint`: the first install's `Fin.last n`
  -- line crosses the second family (direction `dSecond`, transverse `A_first`).
  have hfirstHpoint : ∀ (i : Fin (2 * d + 1)) (b : Fin (n + 1) → F)
      (a : PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) dSecond),
      ∃ xi : Fin (n + 1) → F,
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) (firstInstall i)).point
            (Function.update b (Fin.last n)
              (carrierTransverseCoord (K := K) (F := F) (n := n) dSecond A_first (firstBase i)
                hA_first a)) =
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
            (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := n + 1) a.1)).point xi := by
    intro i
    refine hpoint_of_indexOfFrameBase_aligned (K := K) (F := F) (n := n)
      firstFrame (firstBase i) (Fin.last n) dSecond A_first (firstBase i) hA_first ?_ ?_ ?_
    · rw [sub_self]
      exact (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond).zero_mem
    · show embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 (Fin.last n)) - A_first ∈ _
      rw [sub_self]
      exact (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dSecond).zero_mem
    · exact hfirstOther
  -- `firstFiber` injective; the `d+1` construction nodes; node-scalar injectivity.
  have hfirstFiberInj : Function.Injective firstFiber := by
    intro a b hab
    exact hfirstSliceInj ((firstSliceEquiv dFirst).symm.injective hab)
  have hsecondFiberInj : Function.Injective secondFiber := by
    intro a b hab
    exact hsecondSliceInj ((firstSliceEquiv dSecond).symm.injective hab)
  have hfirstNodesCard : firstNodes.card = d + 1 := by
    have hbd : d < 2 * d + 1 := by omega
    have heq : firstNodes = Finset.Iic (⟨d, hbd⟩ : Fin (2 * d + 1)) := by
      ext i
      simp only [firstNodes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
        Fin.le_def]
    rw [heq, Fin.card_Iic]
  have hfirstCoordInj :
      Set.InjOn firstCoord (firstNodes : Set (Fin (2 * d + 1))) := by
    intro a _ b _ hab
    exact hfirstFiberInj
      (carrierTransverseCoord_injective (K := K) (F := F) (n := n)
        dFirst w 0 hw_notin_dFirst hab)
  have hfirstSliceDeg : ∀ i ∈ firstNodes, (firstSlicePoly i).totalDegree ≤ d := by
    intro i _
    rw [show firstSlicePoly i =
        MvPolynomial.rename (innerChartEquiv n).symm (localPolynomial (firstInstall i)) from rfl]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (hdeg (firstInstall i))
  refine ⟨{
    candidate := Q
    candidate_totalDegree_le := ?_
    firstNode := firstNode
    firstNode_mem := hfirstU
    secondNode := secondNode
    secondNode_mem := hsecondU
    secondInstall := secondInstall
    firstInstall := firstInstall
    secondInstall_carrier := hsecondInstallCarrier
    firstInstall_carrier := hfirstInstallCarrier
    candidate_explains_construction := ?_
    fraction_covered := hfractionCovered
    secondLineAxis := Fin.last n
    secondNodeSet := fun j => (firstNodes.image firstFiber).image
      (carrierTransverseCoord (K := K) (F := F) (n := n) dFirst w (secondBase j) hw_notin_dFirst)
    secondNodeSet_card := ?_
    second_alongLine_degree := ?_
    second_crossing := ?_
    firstLineAxis := Fin.last n
    firstNodeSet := fun i => (Finset.univ.image secondFiber).image
      (carrierTransverseCoord (K := K) (F := F) (n := n) dSecond A_first (firstBase i) hA_first)
    firstNodeSet_card := ?_
    first_alongLine_degree := ?_
    first_crossing := ?_ }⟩
  -- `candidate_totalDegree_le`
  · exact largeCliqueAmbientCandidateLinearChart_totalDegree_le (F := F) (n := n)
      firstFullChart firstNodes firstCoord firstSlicePoly
      hfirstCoordInj hfirstNodesCard hfirstSliceDeg
  -- `candidate_explains_construction`
  · intro i hile
    have hmem : i ∈ firstNodes := by
      simp only [firstNodes, Finset.mem_filter, Finset.mem_univ, true_and]; exact hile
    -- `Q` explains the shared-basis install `firstInstall i` via the dual-basis chart.
    have hexplInstall :
        plowDimFixedCoreSection8PairExplains (K := K) (F := F) (k := n + 1) localPolynomial Q
          (firstInstall i) := by
      refine largeCliqueAmbientCandidateLinearChart_pairExplains_node
        (K := K) (F := F) (n := n) localPolynomial firstFullChart
        firstNodes firstCoord firstSlicePoly hfirstCoordInj
        (firstInstall i) i hmem
        (fun x r => x (innerChartEquiv n r)) ?_ ?_
      · intro x
        exact frameDualChart_symm_point_indexOfFrameBase (K := K) (F := F) (n := n)
          (frame := firstFrame) (w := w) (hw := hw_notin_first) (colEquiv := colEquiv)
          (c := firstCoord i) (x := x)
      · intro x
        exact (eval_rename_innerChartEquiv (n := n)
          (localPolynomial (firstInstall i)) x).symm
    -- Swap from the install to the selected clique member `firstNode i` (same carrier).
    exact pairExplains_swap_of_sameCarrier (K := K) (F := F) (k := n + 1)
      hsameCarrier Q (firstInstall i) (firstNode i) (hfirstInstallCarrier i) hexplInstall
  -- `secondNodeSet_card`
  · intro j
    refine carrierTransverseCoord_image_card_gt (K := K) (F := F) (n := n)
      dFirst w (secondBase j) hw_notin_dFirst ?_
    rw [Finset.card_image_of_injOn (hfirstFiberInj.injOn), hfirstNodesCard]
    omega
  -- `second_alongLine_degree` (≤ d): the second install's `Fin.last n` (= y_k) line is a pure
  -- transverse line of the dual-basis chart `firstFullChart`, so the carrier difference
  -- restricts to the interpolant's `α_k`-degree (≤ d).
  · intro j b
    set v : Fin (n + 1) → ManifoldAmbient F (n + 1 + 1) :=
      fun i => embeddedSubfieldVector (K := K) (F := F) (firstFrame.1 i) with hv_def
    -- `span F (range v) = dFirst.dir` (the first-frame direction submodule).
    have hspan_v : Submodule.span F (Set.range v) =
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst := by
      rw [← hFspD]; rfl
    -- The dual-basis `last`-coordinate (= `w`-coefficient) vanishes on `span F (range v)`.
    have hrepr_last_zero_of_mem : ∀ p : ManifoldAmbient F (n + 1 + 1),
        p ∈ Submodule.span F (Set.range v) →
        (frameDualBasis v firstFrame.2 w hw_notin_first).repr p (Fin.last (n + 1)) = 0 := by
      intro p hp
      refine Submodule.span_induction
        (p := fun q _ => (frameDualBasis v firstFrame.2 w hw_notin_first).repr q
          (Fin.last (n + 1)) = 0) ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨i, rfl⟩
        rw [show v i = frameDualBasis v firstFrame.2 w hw_notin_first (Fin.castSucc i) from
          (frameDualBasis_castSucc v firstFrame.2 w hw_notin_first i).symm,
          (frameDualBasis v firstFrame.2 w hw_notin_first).repr_self_apply]
        rw [ite_eq_right (by exact (Fin.castSucc_lt_last i).ne)]
      · simp
      · intro x y _ _ hx hy; rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
      · intro a x _ hx; rw [map_smul, Finsupp.smul_apply, hx, smul_zero]
    -- The shared install's last column embeds to `w`.
    have hcolLast : frameCoordinateLinearMap (K := K) (F := F) (n := n) secondFrame
        (Pi.single (Fin.last n) (1 : F)) = w := by
      rw [frameCoordinateLinearMap_single_eq_embedded]; exact hsecondLast
    -- The constant part `frameCoordinateLinearMap secondFrame (update b last 0)` lies in span v.
    have hconst_mem : frameCoordinateLinearMap (K := K) (F := F) (n := n) secondFrame
        (Function.update b (Fin.last n) 0) ∈ Submodule.span F (Set.range v) := by
      have hsum : frameCoordinateLinearMap (K := K) (F := F) (n := n) secondFrame
          (Function.update b (Fin.last n) 0) =
          ∑ i, (Function.update b (Fin.last n) 0) i •
            embeddedSubfieldVector (K := K) (F := F) (secondFrame.1 i) := by
        funext jj
        rw [Finset.sum_apply]
        show (∑ i : Fin (n + 1), algebraMap K F (secondFrame.1 i jj) *
            (Function.update b (Fin.last n) 0) i) = _
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Pi.smul_apply, smul_eq_mul, embeddedSubfieldVector, mul_comm]
      rw [hsum]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      by_cases hi : i = Fin.last n
      · subst hi
        rw [Function.update_self, zero_smul]
        exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ ?_
        rw [hspan_v]; exact hsecondOther i hi
    -- Discharge the carrier-difference degree via the dual-basis `hQline` readouts.
    refine largeCliqueAmbientCandidateLinearChart_carrierDifference_coordinateLineRestriction_natDegree_le
      (K := K) (F := F) (n := n) localPolynomial firstFullChart firstNodes firstCoord firstSlicePoly
      (secondInstall j) (Fin.last n) hfirstCoordInj hfirstNodesCard b ?_ ?_
    · -- `hlocal_deg`: total-degree control of the second install's local decoder.
      exact (coordinateLineRestriction_natDegree_le_totalDegree (F := F) (k := n + 1)
        (Fin.last n) b _).trans (hdeg (secondInstall j))
    · -- `hQline`: the four dual-basis readouts for the shared second install.
      refine hQline_indexOfFrameBase_linearChart_of_linearReadouts
        (K := K) (F := F) (n := n) firstFullChart firstNodes firstCoord firstSlicePoly
        secondFrame (secondBase j) (Fin.last n) b
        (fun r => (firstFullChart.symm (secondBase j +
          frameCoordinateLinearMap (K := K) (F := F) (n := n) secondFrame
            (Function.update b (Fin.last n) 0))) (Sum.inl r)) ?_ ?_ ?_ ?_
      · -- htransConst: outer coord of the constant point is 0 (its `w`-coord is 0).
        refine frameDualChart_symm_outer_eq_zero_of_repr_last_zero (K := K) (F := F) (n := n)
          firstFrame w hw_notin_first colEquiv _ ?_
        rw [map_add, Finsupp.add_apply, hsecondBaseWzero j,
          hrepr_last_zero_of_mem _ hconst_mem, add_zero]
      · -- htransSlope: outer coord of the `last`-column (= `w`) is 1.
        exact (frameDualChart_symm_lineColumn (K := K) (F := F) (n := n) firstFrame w
          hw_notin_first colEquiv secondFrame hcolLast).1
      · -- hbaseConst: definitional (the chosen baseChart).
        intro r; rfl
      · -- hbaseSlope: inner coords of the `last`-column (= `w`) all vanish.
        exact (frameDualChart_symm_lineColumn (K := K) (F := F) (n := n) firstFrame w
          hw_notin_first colEquiv secondFrame hcolLast).2
  -- `second_crossing`
  · intro j b t ht
    obtain ⟨a, ha, hmem⟩ :=
      secondFamily_crossing_of_mem_nodeSet (K := K) (F := F) (n := n)
        (d := dFirst) (s' := secondInstall j) (A := w) (c₀ := secondBase j)
        hw_notin_dFirst (firstNodes.image firstFiber) (secondHpoint j) b t ht
    rw [Finset.mem_image] at ha
    obtain ⟨i, hi, hia⟩ := ha
    refine ⟨i, by simpa [firstNodes] using hi, ?_⟩
    -- transport from `carrier (representative a.1)` to `carrier (firstInstall i)`
    rw [hfirstInstallCarrier i]
    refine mem_carrier_node_of_ofIndex_eq (K := K) (F := F) (n := n) ?_ hmem
    -- `ofIndex (firstNode i) = a.1`, via the selection tie and `firstFiber i = a`
    rw [hfirstTie i, ← hia]
    rfl
  -- `firstNodeSet_card`
  · intro i
    refine carrierTransverseCoord_image_card_gt (K := K) (F := F) (n := n)
      dSecond A_first (firstBase i) hA_first ?_
    rw [Finset.card_image_of_injOn (hsecondFiberInj.injOn), Finset.card_univ, Fintype.card_fin]
    omega
  -- `first_alongLine_degree` (≤ 2d): plain total-degree control of the carrier difference.
  · intro i b
    have hQtot : Q.totalDegree ≤ 2 * d :=
      largeCliqueAmbientCandidateLinearChart_totalDegree_le (F := F) (n := n)
        firstFullChart firstNodes firstCoord firstSlicePoly
        hfirstCoordInj hfirstNodesCard hfirstSliceDeg
    refine (coordinateLineRestriction_natDegree_le_totalDegree (F := F) (k := n + 1)
      (Fin.last n) b _).trans ?_
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (hdeg (firstInstall i)).trans (by omega)
    · exact (plowDimRepresentedHyperplanePullbackPolynomial_totalDegree_le
        (K := K) (F := F) (k := n + 1) (firstInstall i) Q).trans hQtot
  -- `first_crossing`
  · intro i b t ht
    obtain ⟨a, ha, hmem⟩ :=
      secondFamily_crossing_of_mem_nodeSet (K := K) (F := F) (n := n)
        (d := dSecond) (s' := firstInstall i) (A := A_first) (c₀ := firstBase i)
        hA_first (Finset.univ.image secondFiber) (hfirstHpoint i) b t ht
    rw [Finset.mem_image] at ha
    obtain ⟨j, _hj, hja⟩ := ha
    refine ⟨j, ?_⟩
    rw [hsecondInstallCarrier j]
    refine mem_carrier_node_of_ofIndex_eq (K := K) (F := F) (n := n) ?_ hmem
    rw [hsecondTie j, ← hja]
    rfl

omit [Fintype (PlowDimRepresentedHyperplaneIndex K F k)] in
/--
**Step 3** of the proof of Lemma 7.3: `Q ≡ A` on every second-family member.

For each `s'_j` and each `y_k`-line `l ⊆ s'_j`, `Q|l` has degree `≤ d` and meets
`A(s'_j)` at the `d+1` crossings `l ∩ s_i` (`0 ≤ i ≤ d`), where
`Q|l = A(s_i)` (`candidate_explains_construction`) `= A(s'_j)`
(`hclique`, the point lies in `s_i ∩ s'_j`); univariate Schwartz–Zippel on `l` then
gives `Q ≡ A(s'_j)` on all of `s'_j`.

The proof derives this from `frame.candidate_explains_construction` and
`hclique`, using `eval_eq_eval_point_of_pairExplains_of_consistent` for each
crossing and `plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement`
for the line Schwartz–Zippel step.
-/
theorem explains_secondFamily
    {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F k)} {d : ℕ}
    (hsameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent (K := K) (F := F) (k := k) localPolynomial)
    (frame : CliqueFrame (K := K) (F := F) (k := k) localPolynomial U d)
    (hclique :
      ∀ s ∈ U, ∀ t ∈ U, s ≠ t →
        plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial s t) :
    ∀ j : Fin (2 * d + 1),
      plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial frame.candidate (frame.secondNode j) := by
  intro j
  -- `Q` explains each first install (swap construction-node explanation across the carrier).
  have hexplFirstInstall : ∀ i : Fin (2 * d + 1), (i : ℕ) ≤ d →
      plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial frame.candidate (frame.firstInstall i) := by
    intro i hile
    exact pairExplains_swap_of_sameCarrier (K := K) (F := F) (k := k) hsameCarrier
      frame.candidate (frame.firstNode i) (frame.firstInstall i)
      (frame.firstInstall_carrier i).symm (frame.candidate_explains_construction i hile)
  -- First/second installs are clique-consistent (transport from selected nodes via carriers).
  have hconsInstall : ∀ (i j : Fin (2 * d + 1)),
      plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial
        (frame.firstInstall i) (frame.secondInstall j) := by
    intro i j
    have hbase :=
      consistent_of_mem hclique (frame.firstNode_mem i) (frame.secondNode_mem j)
    have hright := consistent_swap_right_of_sameCarrier (K := K) (F := F) (k := k)
      hsameCarrier (frame.secondInstall_carrier j) hbase
    -- swap `firstNode i` for `firstInstall i` (same carrier)
    intro x hxi hxj
    have hxn :
        x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (frame.firstNode i)).carrier := by
      rw [← frame.firstInstall_carrier i]; exact hxi
    have hli := hsameCarrier (frame.firstInstall i) (frame.firstNode i)
      (frame.firstInstall_carrier i)
    calc
      plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial
          (frame.firstInstall i) x hxi =
        plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial
          (frame.firstNode i) x hxn := hli x hxi hxn
      _ = plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial
          (frame.secondInstall j) x hxj := hright x hxn hxj
  -- Line-by-line Schwartz–Zippel along the second family's `y_k`-axis on the install chart.
  have hexplInstall :
      plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial frame.candidate (frame.secondInstall j) := by
    refine plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement
      localPolynomial frame.candidate (frame.secondInstall j) frame.secondLineAxis
      (d := d) (S := frame.secondNodeSet j) (frame.secondNodeSet_card j)
      (frame.second_alongLine_degree j) ?_
    intro b t ht
    -- The node `t` is a crossing `l ∩ s_i` with a construction install (`i ≤ d`); there
    -- `Q = A(firstInstall i) = A(secondInstall j)`.
    obtain ⟨i, hile, hcross⟩ := frame.second_crossing j b t ht
    exact agree_of_carrier_meet frame.candidate (frame.secondInstall j) (frame.firstInstall i)
      (hexplFirstInstall i hile)
      (hconsInstall i j)
      (Function.update b frame.secondLineAxis t) hcross
  -- Transport the install explanation to the selected second member (same carrier).
  exact pairExplains_swap_of_sameCarrier (K := K) (F := F) (k := k) hsameCarrier
    frame.candidate (frame.secondInstall j) (frame.secondNode j)
    (frame.secondInstall_carrier j) hexplInstall

omit [Fintype (PlowDimRepresentedHyperplaneIndex K F k)] in
/--
**Step 4** of the proof of Lemma 7.3: `Q ≡ A` on every first-family member.

Symmetric to step 3 with the roles swapped: for each `s_j` and each `y₁`-line
`l ⊆ s_j`, `Q|l` has degree `≤ 2d` and meets `A(s_j)` at the `2d+1` crossings
`l ∩ s'_i`, where `Q|l = A(s'_i)` (step 3) `= A(s_j)` (`hclique`); univariate
Schwartz–Zippel on `l` (`2d+1 > 2d` points) gives `Q ≡ A(s_j)` on all of `s_j`.

The proof mirrors step 3 and uses `explains_secondFamily` for the crossings.
-/
theorem explains_firstFamily
    {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F k)} {d : ℕ}
    (hsameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent (K := K) (F := F) (k := k) localPolynomial)
    (frame : CliqueFrame (K := K) (F := F) (k := k) localPolynomial U d)
    (hclique :
      ∀ s ∈ U, ∀ t ∈ U, s ≠ t →
        plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial s t)
    (hsecond :
      ∀ j : Fin (2 * d + 1),
        plowDimFixedCoreSection8PairExplains
          (K := K) (F := F) (k := k) localPolynomial frame.candidate (frame.secondNode j)) :
    ∀ i : Fin (2 * d + 1),
      plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial frame.candidate (frame.firstNode i) := by
  intro i
  -- `Q` explains each second install (swap selected-member explanation across the carrier).
  have hexplSecondInstall : ∀ j : Fin (2 * d + 1),
      plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial frame.candidate (frame.secondInstall j) := by
    intro j
    exact pairExplains_swap_of_sameCarrier (K := K) (F := F) (k := k) hsameCarrier
      frame.candidate (frame.secondNode j) (frame.secondInstall j)
      (frame.secondInstall_carrier j).symm (hsecond j)
  -- Second/first installs are clique-consistent (transport from selected nodes via carriers).
  have hconsInstall : ∀ (j i : Fin (2 * d + 1)),
      plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial
        (frame.secondInstall j) (frame.firstInstall i) := by
    intro j i
    have hbase :=
      consistent_of_mem hclique (frame.secondNode_mem j) (frame.firstNode_mem i)
    have hright := consistent_swap_right_of_sameCarrier (K := K) (F := F) (k := k)
      hsameCarrier (frame.firstInstall_carrier i) hbase
    intro x hxj hxi
    have hxn :
        x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (frame.secondNode j)).carrier := by
      rw [← frame.secondInstall_carrier j]; exact hxj
    have hlj := hsameCarrier (frame.secondInstall j) (frame.secondNode j)
      (frame.secondInstall_carrier j)
    calc
      plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial
          (frame.secondInstall j) x hxj =
        plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial
          (frame.secondNode j) x hxn := hlj x hxj hxn
      _ = plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial
          (frame.firstInstall i) x hxi := hright x hxn hxi
  -- Line-by-line Schwartz–Zippel along the first family's `y₁`-axis on the install chart.
  have hexplInstall :
      plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial frame.candidate (frame.firstInstall i) := by
    refine plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement
      localPolynomial frame.candidate (frame.firstInstall i) frame.firstLineAxis
      (d := 2 * d) (S := frame.firstNodeSet i) (frame.firstNodeSet_card i)
      (frame.first_alongLine_degree i) ?_
    intro b t ht
    obtain ⟨j, hcross⟩ := frame.first_crossing i b t ht
    exact agree_of_carrier_meet frame.candidate (frame.firstInstall i) (frame.secondInstall j)
      (hexplSecondInstall j)
      (hconsInstall j i)
      (Function.update b frame.firstLineAxis t) hcross
  -- Transport the install explanation to the selected first member (same carrier).
  exact pairExplains_swap_of_sameCarrier (K := K) (F := F) (k := k) hsameCarrier
    frame.candidate (frame.firstInstall i) (frame.firstNode i)
    (frame.firstInstall_carrier i) hexplInstall

omit [Fintype (PlowDimRepresentedHyperplaneIndex K F k)] in
/--
**Step 5** of the proof of Lemma 7.3: `Q ≡ A` on every clique member.

Let `s ∈ U`.  By `frame.fraction_covered`, more than a `2d/|𝔽|` fraction of `s`'s
carrier meets a selected family member `f` (a `s_i` or `s'_j`); on that fraction
`Q ≡ A(f)` (steps 3-4) `= A(s)` (`hclique`, the point lies in `f ∩ s`), so `Q` and
`A(s)` agree on `> 2d/|𝔽|` of `s`'s carrier.  Both have degree `≤ 2d`, so the
multivariate Schwartz–Zippel lemma
`plowDimFixedCoreSection8PairExplains_of_carrier_fraction_agreement` gives `Q ≡ A(s)`
on all of `s`.

The proof uses `frame.fraction_covered` together with `hfirst`/`hsecond`
and `hclique` to establish the agreement event by monotonicity, then
applies `plowDimFixedCoreSection8PairExplains_of_carrier_fraction_agreement`.
-/
theorem explains_of_familyAgreement
    {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F k)} {d : ℕ}
    (hdeg : ∀ s, (localPolynomial s).totalDegree ≤ d)
    (frame : CliqueFrame (K := K) (F := F) (k := k) localPolynomial U d)
    (hclique :
      ∀ s ∈ U, ∀ t ∈ U, s ≠ t →
        plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial s t)
    (hfirst :
      ∀ i : Fin (2 * d + 1),
        plowDimFixedCoreSection8PairExplains
          (K := K) (F := F) (k := k) localPolynomial frame.candidate (frame.firstNode i))
    (hsecond :
      ∀ j : Fin (2 * d + 1),
        plowDimFixedCoreSection8PairExplains
          (K := K) (F := F) (k := k) localPolynomial frame.candidate (frame.secondNode j)) :
    ∀ s ∈ U,
      plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial frame.candidate s := by
  classical
  intro s hs
  -- At a carrier point shared with a family member `f` that `Q` explains, `Q` agrees with
  -- `A(s)`: `Q = A(f)` (`f`-explained) `= A(s)` (clique consistency at the shared point).
  have meet_imp :
      ∀ (f : PlowDimRepresentedHyperplaneIndex K F k), f ∈ U →
        plowDimFixedCoreSection8PairExplains
          (K := K) (F := F) (k := k) localPolynomial frame.candidate f →
        ∀ x : Fin k → F,
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x ∈
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) f).carrier →
            MvPolynomial.eval x (localPolynomial s) =
              MvPolynomial.eval
                ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x)
                frame.candidate := by
    intro f hfU hfexpl x hmem
    set xi : Fin k → F :=
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) f).coordinateEquivCarrier.symm
        ⟨(plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x, hmem⟩ with hxi
    -- The chosen chart coordinate `xi` reproduces the shared ambient point.
    have hfpoint :
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) f).point xi =
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x := by
      rw [hxi, ← SubfieldAffineFlat.coordinateEquivCarrier_apply, Equiv.apply_symm_apply]
    have hpoint :
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x =
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) f).point xi :=
      hfpoint.symm
    -- Clique consistency of the family member `f` with `s` (reflexive when `f = s`).
    have hcons :
        plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial f s := by
      by_cases hfs : f = s
      · subst hfs; intro y hyi hyj; rfl
      · exact hclique f hfU s hs hfs
    exact eval_eq_eval_point_of_pairExplains_of_consistent
      localPolynomial frame.candidate f s xi x hpoint hfexpl hcons
  -- The carrier lemma needs the agreement event to have fraction `> 2d/|𝔽|`; the meeting event does
  -- (`fraction_covered`) and sits inside the agreement event (`meet_imp`).
  refine plowDimFixedCoreSection8PairExplains_of_carrier_fraction_agreement
    localPolynomial frame.candidate s ((hdeg s).trans (by omega))
    frame.candidate_totalDegree_le ?_
  refine lt_of_lt_of_le (frame.fraction_covered s hs) (eventProb_mono ?_)
  intro x hx
  obtain ⟨j, hj⟩ := hx
  rcases hj with h1 | h2
  · exact meet_imp (frame.firstNode j) (frame.firstNode_mem j) (hfirst j) x h1
  · exact meet_imp (frame.secondNode j) (frame.secondNode_mem j) (hsecond j) x h2

/--
**Moshkovitz–Raz Lemma 7.3 (from large clique to polynomial), carrier form.**

Let `k ≥ 1`, let every local polynomial have total degree `≤ d`, and let the decoder be
carrier-determined (`hsameCarrier`: indices with the same carrier are consistent). If `U` is a
clique in the consistency graph with `|U| > (2d/|𝔽| + 1/|K|)·|V|`, where `V` is the set of
represented hyperplane indices and `K` plays the role of the paper's subfield `ℍ`, then there is
a polynomial `Q` of total degree `≤ 2d` that explains every clique member on its carrier
(`(Q ≡ A)(s)` for all `s ∈ U`).

The proof composes the paper's five steps: `exists_cliqueFrame` (1-2),
`explains_secondFamily` (3), `explains_firstFamily` (4), `explains_of_familyAgreement` (5).
-/
theorem largeClique_to_polynomial
    {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {d : ℕ}
    -- `k ≥ 1`; the proof writes `k = n + 1`.
    (hk : 1 ≤ k)
    (hdeg : ∀ s, (localPolynomial s).totalDegree ≤ d)
    -- Carrier-determination of the decoder (in the paper `A` is assigned to affine
    -- subspaces).
    (hsameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent (K := K) (F := F) (k := k) localPolynomial)
    {U : Finset (PlowDimRepresentedHyperplaneIndex K F k)}
    (hclique :
      ∀ s ∈ U, ∀ t ∈ U, s ≠ t →
        plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial s t)
    (hlarge :
      (((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) <
        (U.card : ℝ)) :
    ∃ Q : MvPolynomial (Fin (k + 1)) F,
      Q.totalDegree ≤ 2 * d ∧
        ∀ s ∈ U,
          plowDimFixedCoreSection8PairExplains
            (K := K) (F := F) (k := k) localPolynomial Q s := by
  obtain ⟨frame⟩ :=
    exists_cliqueFrame (K := K) (F := F) (k := k) hk hdeg hsameCarrier hclique hlarge
  refine ⟨frame.candidate, frame.candidate_totalDegree_le, ?_⟩
  have hsecond := explains_secondFamily (K := K) (F := F) (k := k) hsameCarrier frame hclique
  have hfirst := explains_firstFamily (K := K) (F := F) (k := k) hsameCarrier frame hclique hsecond
  exact explains_of_familyAgreement (K := K) (F := F) (k := k) hdeg frame hclique hfirst hsecond

end

end Lemma73Carrier

end
end PCP.MRLowDegree
