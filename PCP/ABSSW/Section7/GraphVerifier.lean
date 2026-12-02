import PCP.ABSSW.Section7.InputEmbedding
import PCP.ABSSW.Algorithm8.Corrected.FiniteVerifier

/-!
# The corrected Section 7 verifier for input graphs

The corrected Algorithm 8 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (A simple algebraic
proof of the PCP theorem, ECCC TR26-134) reads the input graph only through its edge polynomial,
the low-degree extension of the adjacency table over the grid `H^m × H^m`. This file defines
the verifier `section7CorrectedGraphVerifier` whose inputs are graphs on `Fin n`, shows that its
language is three-colourability, and proves a constant soundness gap under the field-size
conditions.
-/

namespace PCP.ABSSW
section

open PCP

noncomputable section

variable {F : Type*} [Field F]

/-- The edge polynomial of a graph `G` on `Fin n`: the low-degree extension
`section7EdgeIndicator` of its adjacency table, with vertices placed in `H^m` by
`section7VertexEmbedding`. -/
noncomputable def section7CorrectedGraphEdgeIndicator
    {m n : ℕ} [DecidableEq F]
    (H : Finset F) (hn : n ≤ H.card ^ m) :
    SimpleGraph (Fin n) → MvPolynomial (Fin (m + m)) F := by
  classical
  exact fun G => section7EdgeIndicator H G (section7VertexEmbedding H hn)

/-- `section7CorrectedGraphEdgeIndicator` unfolds to `section7EdgeIndicator` at the vertex
embedding `section7VertexEmbedding`. -/
theorem section7CorrectedGraphEdgeIndicator_apply
    {m n : ℕ} [DecidableEq F]
    (H : Finset F) (hn : n ≤ H.card ^ m) (G : SimpleGraph (Fin n)) :
    letI : DecidableRel G.Adj := Classical.decRel _
    section7CorrectedGraphEdgeIndicator H hn G =
      section7EdgeIndicator H G (section7VertexEmbedding H hn) := by
  classical
  unfold section7CorrectedGraphEdgeIndicator
  rfl

/-- The local acceptance predicate of the corrected Algorithm 8 on sample `s` and answers
`answers`, for the edge polynomial of `G`. It is a separate definition so that the edge
interpolation is not unfolded at each use. -/
def section7CorrectedGraphLocalAccept
    {m m1 c t n : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (hn : n ≤ H.card ^ m) (G : SimpleGraph (Fin n))
    (s : Algorithm8Sample (F := F) m m1 c t)
    (answers : Fin (20 * c + 131) → Fin (2 ^ 1)) : Prop :=
  algorithm8CorrectedLocalAccept H basis zeta
    (section7CorrectedGraphEdgeIndicator H hn G) s answers

/-- The corrected Algorithm 8 as a `QueryPCPVerifier` whose inputs are graphs on `Fin n`: it
makes `20c + 131` bit queries, its input-dependent edge polynomial is
`section7CorrectedGraphEdgeIndicator`, and its language is three-colourability. -/
noncomputable def section7CorrectedGraphVerifier
    {m m1 c t n : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (hn : n ≤ H.card ^ m) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    QueryPCPVerifier (SimpleGraph (Fin n))
      (algorithm8CorrectedProofSize (F := F) m m1 c t) 1 (20 * c + 131)
      (Algorithm8Sample (F := F) m m1 c t) := by
  classical
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  exact algorithm8CorrectedFiniteVerifierFamily H basis zeta
    (section7CorrectedGraphEdgeIndicator H hn) (fun G => G.Colorable 3)

/-- A graph has a valid proof for `section7CorrectedGraphVerifier` if and only if it is
three-colourable. -/
theorem section7CorrectedGraphVerifier_hasValidProof_iff
    {m m1 c t n : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (hn : n ≤ H.card ^ m) (G : SimpleGraph (Fin n)) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    (section7CorrectedGraphVerifier (m := m) (m1 := m1) (c := c) (t := t)
      H basis zeta hn).HasValidProof G ↔ G.Colorable 3 := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  constructor
  · rintro ⟨pi, hpi⟩
    exact hpi
  · intro hcolor
    exact ⟨fun _ => 0, hcolor⟩

/-- The graph verifier accepts proof `pi` on sample `s` if and only if the corrected global
rejection predicate fails for the decoded proof and the graph's edge polynomial. -/
theorem section7CorrectedGraphVerifier_accepts_iff
    {m m1 c t n : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (hn : n ≤ H.card ^ m) (G : SimpleGraph (Fin n))
    (s : Algorithm8Sample (F := F) m m1 c t)
    (pi : QueryProof (algorithm8CorrectedProofSize (F := F) m m1 c t) 1) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    (section7CorrectedGraphVerifier (m := m) (m1 := m1) (c := c) (t := t)
      H basis zeta hn).accepts G pi s ↔
      ¬ algorithm8CorrectedGlobalRejectOfProof H basis zeta
        (section7CorrectedGraphEdgeIndicator H hn G)
        (algorithm8CorrectedProofOfQueryProof pi) s := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  exact algorithm8CorrectedFiniteVerifierFamily_accepts_iff H basis zeta
    (section7CorrectedGraphEdgeIndicator H hn) (fun G => G.Colorable 3) G s pi

/-- A numerical margin valid throughout `[0, gamma]` proves the corresponding soundness
bound for the corrected graph verifier. -/
theorem section7CorrectedGraphVerifier_soundness_of_margins
    {m m1 c d t n : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8Line8Residual (F := F) m m1 c t)]
    [Nonempty (Algorithm8Line8Residual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta omega : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (hH : 1 ≤ H.card)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (hn : n ≤ H.card ^ m)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    {gamma : ℝ}
    (hmargins : ∀ G : ℝ, 0 ≤ G → G ≤ gamma →
      algorithm8CorrectedFiniteExactMargins (F := F) c d (2 * H.card * m) H G) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    (section7CorrectedGraphVerifier (m := m) (m1 := m1) (c := c) (t := t)
      H basis zeta hn).Soundness (1 - gamma) := by
  classical
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  intro G hvalid pi
  have hnotGraph : ¬ G.Colorable 3 := by
    intro hcolor
    apply hvalid
    exact (section7CorrectedGraphVerifier_hasValidProof_iff
      (m := m) (m1 := m1) (c := c) (t := t) H basis zeta hn G).mpr hcolor
  have hnotGrid : ¬ Algorithm8CorrectedGridThreeColorable H
      (section7CorrectedGraphEdgeIndicator H hn G) omega := by
    rw [section7CorrectedGraphEdgeIndicator_apply H hn G]
    exact section7_not_gridThreeColorable_of_not_graphColorable H G
      (section7VertexEmbedding H hn) omega homega hone hnotGraph
  have hedge : (section7CorrectedGraphEdgeIndicator H hn G).totalDegree ≤
      2 * H.card * m := by
    rw [section7CorrectedGraphEdgeIndicator_apply H hn G]
    exact section7EdgeIndicator_totalDegree_le H G (section7VertexEmbedding H hn)
  have hedgeDecoded :
      (algorithm8CorrectedOracleDataOfProof
        (section7CorrectedGraphEdgeIndicator H hn G)
        (algorithm8CorrectedProofOfQueryProof pi)).edgeIndicator.totalDegree ≤
        2 * H.card * m := by
    exact hedge
  have hrate : gamma <
      (algorithm8CorrectedOracleDataOfProof
        (section7CorrectedGraphEdgeIndicator H hn G)
        (algorithm8CorrectedProofOfQueryProof pi)).finiteGlobalRate H basis zeta :=
    lt_of_not_ge (by
      intro hrate
      apply hnotGrid
      obtain ⟨chi, _hdegree, hcolor, hproper⟩ :=
        algorithm8Corrected_soundness_of_finiteExactMargins hcEven hzeta homega hone
          hroom hfield H hH basis
          (algorithm8CorrectedOracleDataOfProof
            (section7CorrectedGraphEdgeIndicator H hn G)
            (algorithm8CorrectedProofOfQueryProof pi)) hedgeDecoded
          hc hcm hd htabfield
          ((algorithm8CorrectedOracleDataOfProof
            (section7CorrectedGraphEdgeIndicator H hn G)
            (algorithm8CorrectedProofOfQueryProof pi)).finiteGlobalRate H basis zeta) rfl
          (hmargins _
            ((algorithm8CorrectedOracleDataOfProof
              (section7CorrectedGraphEdgeIndicator H hn G)
              (algorithm8CorrectedProofOfQueryProof pi)).finiteGlobalRate_nonneg H basis zeta)
            hrate)
      exact ⟨chi, hcolor, hproper⟩)
  change (algorithm8CorrectedFiniteVerifierFamily H basis zeta
      (section7CorrectedGraphEdgeIndicator H hn) (fun G => G.Colorable 3)).acceptanceProb
      G pi ≤ 1 - gamma
  rw [algorithm8CorrectedFiniteVerifierFamily_acceptanceProb_eq H basis zeta
    (section7CorrectedGraphEdgeIndicator H hn) (fun G => G.Colorable 3) G hroom pi]
  linarith

/-- Soundness of the graph verifier: let `c` be even with `2 ≤ c ≤ m1`, `ζ` a primitive
`(c + 1)`-th root of unity, `ω` a nontrivial cube root of unity, `(m1 - 1)^c ≤ d`, and let `|F|`
satisfy the size conditions `hfield`, `htabfield` and `hcard`. Then there is `gamma > 0` such
that every non-three-colourable graph is accepted with probability at most `1 - gamma` by every
proof. -/
theorem exists_pos_section7CorrectedGraphVerifier_soundness
    {m m1 c d t n : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8Line8Residual (F := F) m m1 c t)]
    [Nonempty (Algorithm8Line8Residual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta omega : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (hH : 1 ≤ H.card)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (hn : n ≤ H.card ^ m)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (hcard :
      12 * (4 * c * d) +
          4 * max (max (4 * c * d) (12 * c * d))
            (max (4 * c * d) (2 * H.card * m + 12 * c * d)) * H.card + 2 ≤
        Fintype.card F) :
    ∃ gamma : ℝ, 0 < gamma ∧
      letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
        algorithm8SampleFintype m m1 c t
      (section7CorrectedGraphVerifier (m := m) (m1 := m1) (c := c) (t := t)
        H basis zeta hn).Soundness (1 - gamma) := by
  classical
  obtain ⟨gamma, hgamma, hmargins⟩ :=
    exists_pos_algorithm8CorrectedFiniteExactMargins_of_fieldGridBound
      (F := F) c d (2 * H.card * m) H hcard
  exact ⟨gamma, hgamma, section7CorrectedGraphVerifier_soundness_of_margins
    hcEven hzeta homega hone hroom hfield H hH basis hn hc hcm hd htabfield hmargins⟩

/-- `exists_pos_section7CorrectedGraphVerifier_soundness` with the field-size condition `hcard`
replaced by the Section 7 degree scale `2|H|m ≤ d ≤ c₂|H|m` and the explicit lower bound `hq`
on `|F|`. -/
theorem exists_pos_section7CorrectedGraphVerifier_soundness_of_section7DegreeScale
    {m m1 c d t n c2 : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8Line8Residual (F := F) m m1 c t)]
    [Nonempty (Algorithm8Line8Residual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta omega : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (hH : 1 ≤ H.card)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (hn : n ≤ H.card ^ m)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (hdscale : d ≤ c2 * H.card * m)
    (hedge : 2 * H.card * m ≤ d)
    (hq : 48 * c * c2 * H.card * m +
        4 * (12 * c + 1) * c2 * H.card * m * H.card + 2 ≤ Fintype.card F) :
    ∃ gamma : ℝ, 0 < gamma ∧
      letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
        algorithm8SampleFintype m m1 c t
      (section7CorrectedGraphVerifier (m := m) (m1 := m1) (c := c) (t := t)
        H basis zeta hn).Soundness (1 - gamma) := by
  apply exists_pos_section7CorrectedGraphVerifier_soundness
    hcEven hzeta homega hone hroom hfield H hH basis hn hc hcm hd htabfield
  exact algorithm8Corrected_fieldGridBound_of_section7DegreeScale c d
    (2 * H.card * m) H.card m c2 (Fintype.card F) hdscale hedge hq

end

end
end PCP.ABSSW
