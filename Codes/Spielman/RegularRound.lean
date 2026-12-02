import PCP.DinurReingold.Codes.Tanner
import Codes.Spielman.Round
import Codes.Spielman.Lemma18

/-!
# Spielman's correction round on a regular graph

The parallel correction round of Lemma 18 of Spielman, *Linear-time encodable and decodable
error-correcting codes*, for the Tanner code of a regular graph whose
edges are the message coordinates and whose vertices carry the local checks. The file builds the
two-incidence structure of the graph (each edge meets exactly two vertices), bounds the residual
errors by the expander mixing lemma (`regularResidualErrorSet_card_le_lemma18_mixing`), proves
the one-round bound of Lemma 18 (`regularCorrection_lemma18_bound`), shows that one round halves
the number of message errors when the check block is uncorrupted
(`regularCorrection_exactCheck_half`), and deduces that close messages with equal check words
are equal (`exactTannerWord_separation`).
-/

namespace Codes.Spielman

open PCP.RobustLTC
open PCP.DinurReingold.TannerCode

noncomputable section

open scoped BigOperators
open scoped Classical

/-- The Tanner graph of a `D`-regular graph `G`: message coordinates are the edges, check nodes
are the vertices, and the `i`-th neighbour of `v` is its `i`-th incident edge. -/
def regularGraphBipartiteGraph {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D : ℕ}
    (G : RegularGraph V E D) : OrderedBipartiteGraph E V D :=
  ⟨fun v i => (G.incident v i).1⟩

/-- Which endpoint of its edge the incidence `(v, i)` is: `0` if `v` is the edge's first
endpoint, `1` otherwise. -/
def regularIncidenceEndpoint {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D : ℕ}
    (G : RegularGraph V E D) (p : V × Fin D) : Fin 2 :=
  if G.fst (G.incident p.1 p.2).1 = p.1 then 0 else 1

/-- The incidence `(v, i)`, read from the edge side: the `i`-th edge at `v` together with the
endpoint index of `v` on it. -/
def regularIncidence {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D : ℕ}
    (G : RegularGraph V E D) : V × Fin D → E × Fin 2 :=
  fun p => ((G.incident p.1 p.2).1, regularIncidenceEndpoint G p)

/-- The inverse of `regularIncidence`: endpoint `j` of the edge `e`, with the position of `e` in
that endpoint's incidence order. -/
def regularIncidenceInv {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D : ℕ}
    (G : RegularGraph V E D) (q : E × Fin 2) : V × Fin D :=
  if q.2 = 0 then
    (G.fst q.1, (G.incident (G.fst q.1)).symm ⟨q.1, Or.inl rfl⟩)
  else
    (G.snd q.1, (G.incident (G.snd q.1)).symm ⟨q.1, Or.inr rfl⟩)

theorem regularIncidence_left_inv {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D : ℕ}
    (G : RegularGraph V E D) (p : V × Fin D) :
    regularIncidenceInv G (regularIncidence G p) = p := by
  rcases p with ⟨v, i⟩
  generalize heval : (G.incident v i).1 = e
  have hinc : G.fst e = v ∨ G.snd e = v := by
    rw [← heval]
    exact (G.incident v i).2
  by_cases hfst : G.fst e = v
  · have hcoord :
        (G.incident (G.fst e)).symm ⟨e, Or.inl rfl⟩ = i := by
      clear hinc
      cases hfst
      apply (G.incident (G.fst e)).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact heval.symm
    have hreg : regularIncidence G (v, i) = (e, 0) := by
      simp [regularIncidence, regularIncidenceEndpoint, heval, hfst]
    rw [hreg]
    simp [regularIncidenceInv]
    exact ⟨hfst, hcoord⟩
  · have hsnd : G.snd e = v := hinc.resolve_left hfst
    have hcoord :
        (G.incident (G.snd e)).symm ⟨e, Or.inr rfl⟩ = i := by
      clear hinc hfst
      cases hsnd
      apply (G.incident (G.snd e)).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact heval.symm
    have hreg : regularIncidence G (v, i) = (e, 1) := by
      simp [regularIncidence, regularIncidenceEndpoint, heval, hfst]
    rw [hreg]
    simp [regularIncidenceInv]
    exact ⟨hsnd, hcoord⟩

theorem regularIncidence_right_inv {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D : ℕ}
    (G : RegularGraph V E D) (q : E × Fin 2) :
    regularIncidence G (regularIncidenceInv G q) = q := by
  rcases q with ⟨e, j⟩
  by_cases hj : j = 0
  · subst j
    simp only [regularIncidenceInv, ↓reduceIte]
    simp only [regularIncidence, regularIncidenceEndpoint]
    simp only [Equiv.apply_symm_apply]
    simp
  · have hj' : j = 1 := by
      fin_cases j
      · contradiction
      · rfl
    subst j
    simp only [regularIncidenceInv]
    have hne : G.fst e ≠ G.snd e := G.fst_ne_snd e
    simp [regularIncidence, regularIncidenceEndpoint, hne]

/-- The bijection `V × Fin D ≃ E × Fin 2` between vertex incidences and edge endpoints. -/
def regularIncidenceEquiv {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D : ℕ}
    (G : RegularGraph V E D) : V × Fin D ≃ E × Fin 2 where
  toFun := regularIncidence G
  invFun := regularIncidenceInv G
  left_inv := regularIncidence_left_inv G
  right_inv := regularIncidence_right_inv G

/-- The two-incidence structure of the Tanner graph of `G`: every edge occurs in exactly two
vertex views, at its two endpoints. -/
def regularTwoIncidenceGraph {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D : ℕ}
    (G : RegularGraph V E D) :
    TwoIncidenceGraph (regularGraphBipartiteGraph G) where
  incidence := regularIncidenceEquiv G
  incidence_message := by
    intro p
    change (G.incident p.1 p.2).1 = (regularIncidence G p).1
    rfl

theorem endpointCluster_zero_eq_fst {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D : ℕ}
    (G : RegularGraph V E D) (e : E) :
    endpointCluster (regularGraphBipartiteGraph G) (regularTwoIncidenceGraph G) e 0 =
      G.fst e := by
  simp [endpointCluster, regularTwoIncidenceGraph, regularIncidenceEquiv,
    regularIncidenceInv]

theorem endpointCluster_one_eq_snd {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D : ℕ}
    (G : RegularGraph V E D) (e : E) :
    endpointCluster (regularGraphBipartiteGraph G) (regularTwoIncidenceGraph G) e 1 =
      G.snd e := by
  simp [endpointCluster, regularTwoIncidenceGraph, regularIncidenceEquiv,
    regularIncidenceInv]

/-- The message errors that the correction round does not flip. -/
def regularResidualErrorSet {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D k : ℕ}
    (G : RegularGraph V E D) (S : LocalBinaryCode D k)
    (r : E ⊕ (V × Fin k) → Bool) (x : E → Bool) (eps : ℝ) : Finset E :=
  messageErrorSet (regularGraphBipartiteGraph G) r x \
    flipSet (regularGraphBipartiteGraph G) S r eps

/-- The edges with both endpoints in the vertex set `U`. -/
def regularInducedEdgeSet {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D : ℕ}
    (G : RegularGraph V E D) (U : Finset V) : Finset E :=
  Finset.univ.filter (fun e => G.fst e ∈ U ∧ G.snd e ∈ U)

theorem regularResidualErrorSet_subset_induced
    {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D k : ℕ}
    (G : RegularGraph V E D) (S : LocalBinaryCode D k)
    (r : E ⊕ (V × Fin k) → Bool) (x : E → Bool) (eps : ℝ) :
    regularResidualErrorSet G S r x eps ⊆
      regularInducedEdgeSet G
        (unhelpfulClusterSet (regularGraphBipartiteGraph G) S r x eps) := by
  intro e he
  have herr : e ∈ messageErrorSet (regularGraphBipartiteGraph G) r x :=
    (Finset.mem_sdiff.mp he).1
  have hnotflip : e ∉ flipSet (regularGraphBipartiteGraph G) S r eps :=
    (Finset.mem_sdiff.mp he).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hzero := residualMessageError_endpoint_unhelpful
    (regularGraphBipartiteGraph G) (regularTwoIncidenceGraph G) S r x eps
    herr hnotflip (0 : Fin 2)
  have hone := residualMessageError_endpoint_unhelpful
    (regularGraphBipartiteGraph G) (regularTwoIncidenceGraph G) S r x eps
    herr hnotflip (1 : Fin 2)
  have hzero' : unhelpfulCluster (regularGraphBipartiteGraph G) S r x eps (G.fst e) := by
    simpa [endpointCluster_zero_eq_fst] using hzero
  have hone' : unhelpfulCluster (regularGraphBipartiteGraph G) S r x eps (G.snd e) := by
    simpa [endpointCluster_one_eq_snd] using hone
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero'⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hone'⟩⟩

theorem regularResidualErrorSet_card_le_induced_mixing
    {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D k : ℕ} {θ : ℝ}
    (G : RegularGraph V E D) (W : SpectralWitness G θ)
    (hD : 0 < D) (hθ : 0 ≤ θ)
    (S : LocalBinaryCode D k) (r : E ⊕ (V × Fin k) → Bool)
    (x : E → Bool) (eps : ℝ) :
    (regularResidualErrorSet G S r x eps).card ≤
      (D : ℝ) * Fintype.card V / 2 *
        (((unhelpfulClusterSet (regularGraphBipartiteGraph G) S r x eps).card /
            Fintype.card V) ^ 2 +
          θ * ((unhelpfulClusterSet (regularGraphBipartiteGraph G) S r x eps).card /
            Fintype.card V)) := by
  let U := unhelpfulClusterSet (regularGraphBipartiteGraph G) S r x eps
  have hsub := regularResidualErrorSet_subset_induced G S r x eps
  have hcard :
      (regularResidualErrorSet G S r x eps).card ≤
        (regularInducedEdgeSet G U).card := by
    exact Finset.card_le_card hsub
  have hmix := PCP.DinurReingold.TannerCode.inducedEdgeCount_le G W U
  have hcardR :
      ((regularResidualErrorSet G S r x eps).card : ℝ) ≤
        (regularInducedEdgeSet G U).card := by
    exact_mod_cast hcard
  have htwice :
      2 * ((regularResidualErrorSet G S r x eps).card : ℝ) ≤
        (D : ℝ) * U.card ^ 2 / Fintype.card V +
          (θ * D) * U.card * (1 - (U.card : ℝ) / Fintype.card V) := by
    have hmix' :
        2 * ((regularInducedEdgeSet G U).card : ℝ) ≤
          (D : ℝ) * U.card ^ 2 / Fintype.card V +
            (θ * D) * U.card * (1 - (U.card : ℝ) / Fintype.card V) := by
      simpa [regularInducedEdgeSet] using hmix
    nlinarith
  have hn : (0 : ℝ) < Fintype.card V := by
    have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨W.i₀⟩
    exact_mod_cast hV
  have hnonneg :
      0 ≤ (θ * (D : ℝ) * (U.card : ℝ) ^ 2) / Fintype.card V := by
    positivity
  have hid :
      (D : ℝ) * U.card ^ 2 / Fintype.card V +
          (θ * D) * U.card * (1 - (U.card : ℝ) / Fintype.card V) +
          (θ * (D : ℝ) * (U.card : ℝ) ^ 2) / Fintype.card V =
        (D : ℝ) * Fintype.card V *
          (((U.card : ℝ) / Fintype.card V) ^ 2 +
            θ * ((U.card : ℝ) / Fintype.card V)) := by
    field_simp [ne_of_gt hn]
    ring
  have hbound :
      (D : ℝ) * U.card ^ 2 / Fintype.card V +
          (θ * D) * U.card * (1 - (U.card : ℝ) / Fintype.card V) ≤
        (D : ℝ) * Fintype.card V *
          (((U.card : ℝ) / Fintype.card V) ^ 2 +
            θ * ((U.card : ℝ) / Fintype.card V)) := by
    nlinarith [hid, hnonneg]
  dsimp [U] at htwice hbound ⊢
  nlinarith [htwice, hbound]

theorem regularResidualErrorSet_card_le_lemma18_mixing
    {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D k : ℕ} {θ lam : ℝ}
    (G : RegularGraph V E D) (W : SpectralWitness G θ)
    (hD : 0 < D) (hθ : 0 ≤ θ) (hlam : lam = θ * D)
    (S : LocalBinaryCode D k) (r : E ⊕ (V × Fin k) → Bool)
    (x : E → Bool) (eps : ℝ) :
    (regularResidualErrorSet G S r x eps).card ≤
      (D : ℝ) * Fintype.card V / 2 *
        ((((unhelpfulClusterSet (regularGraphBipartiteGraph G) S r x eps).card : ℝ) /
            Fintype.card V) ^ 2 +
          lam / D *
            (((unhelpfulClusterSet (regularGraphBipartiteGraph G) S r x eps).card : ℝ) /
              Fintype.card V)) := by
  have h := regularResidualErrorSet_card_le_induced_mixing G W hD hθ S r x eps
  have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  rw [hlam]
  convert h using 1; field_simp [hDreal]

/-- One-round bound of Lemma 18 on a regular graph with spectral bound `θ`: if the message errors
number at most `α D |V| / 2` and the check errors at most `β D |V| / 2`, then after one
correction round at most `(2α + β) (1/5 + 9 (2α + β) / eps² + 3 lam / (eps D)) D |V| / 2`
message errors remain, where `lam = θ D`. -/
theorem regularCorrection_lemma18_bound
    {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D k : ℕ}
    {θ lam eps α β : ℝ}
    (G : RegularGraph V E D) (W : SpectralWitness G θ)
    (hD : 0 < D) (hθ : 0 ≤ θ) (heps : 0 < eps)
    (halpha : 0 ≤ α) (hbeta : 0 ≤ β) (hlam : lam = θ * D)
    (S : LocalBinaryCode D k)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (r : E ⊕ (V × Fin k) → Bool) (x : E → Bool)
    (hmsg :
      (messageErrorSet (regularGraphBipartiteGraph G) r x).card ≤
        α * D * Fintype.card V / 2)
    (hcheck :
      (checkErrorSet (regularGraphBipartiteGraph G) S r x).card ≤
        β * D * Fintype.card V / 2) :
    (messageErrorSet (regularGraphBipartiteGraph G)
        (correctedWord (regularGraphBipartiteGraph G) S r eps) x).card ≤
      (2 * α + β) *
        (1 / 5 + 9 * (2 * α + β) / eps ^ 2 + 3 * lam / (eps * D)) *
          D * Fintype.card V / 2 := by
  classical
  let G' := regularGraphBipartiteGraph G
  let H := regularTwoIncidenceGraph G
  let MErr := messageErrorSet G' r x
  let CErr := checkErrorSet G' S r x
  let Conf := confusedClusterSet G' S r x eps
  let Unhelp := unhelpfulClusterSet G' S r x eps
  let Clean := cleanFlipSet G' S r x eps
  let Residual := regularResidualErrorSet G S r x eps
  let Output := messageErrorSet G' (correctedWord G' S r eps) x
  have hsum :
      ∑ v : V, (localError G' S r x v : ℝ) =
        2 * MErr.card + CErr.card := by
    simpa [G', MErr, CErr, H] using
      (sum_localError_eq_two_mul_messageErrorSet_add_checkErrorSet G' H S r x)
  have hconf0 := confusedClusterSet_threshold_le_localError_sum
    G' S r x eps hSdist
  have hconf : (5 * eps * D / 6) * (Conf.card : ℝ) ≤
      2 * (MErr.card : ℝ) + (CErr.card : ℝ) := by
    calc
      (5 * eps * D / 6) * (Conf.card : ℝ) ≤
          ∑ v : V, (localError G' S r x v : ℝ) := by
        simpa [Conf] using hconf0
      _ = 2 * (MErr.card : ℝ) + (CErr.card : ℝ) := hsum
  have hunhelp0 := unhelpfulClusterSet_threshold_le_localError_sum
    G' S r x eps hSdist
  have hunhelp : (eps * D / 6) * (Unhelp.card : ℝ) ≤
      2 * (MErr.card : ℝ) + (CErr.card : ℝ) := by
    calc
      (eps * D / 6) * (Unhelp.card : ℝ) ≤
          ∑ v : V, (localError G' S r x v : ℝ) := by
        simpa [Unhelp] using hunhelp0
      _ = 2 * (MErr.card : ℝ) + (CErr.card : ℝ) := hsum
  have hclean0 := cleanFlipSet_card_cast_le_confused G' S r x eps
  have hclean : (Clean.card : ℝ) ≤ (eps * D / 6) * (Conf.card : ℝ) := by
    simpa [Clean, Conf] using hclean0
  have hmix0 := regularResidualErrorSet_card_le_lemma18_mixing
    G W hD hθ hlam S r x eps
  have hmix : (Residual.card : ℝ) ≤
      (D : ℝ) * Fintype.card V / 2 *
        (((Unhelp.card : ℝ) / Fintype.card V) ^ 2 +
          lam / D * ((Unhelp.card : ℝ) / Fintype.card V)) := by
    simpa [Residual, Unhelp] using hmix0
  have houtNat : Output.card ≤ Clean.card + Residual.card := by
    have hsub := correctedMessageErrorSet_subset_clean_union_residual G' S r x eps
    have hcard := Finset.card_le_card hsub
    let raw : Finset E :=
      @sdiff (Finset E)
        (@Finset.instSDiff E (fun a b => Classical.propDecidable (a = b)))
        (messageErrorSet G' r x) (flipSet G' S r eps)
    let unionRaw : Finset E :=
      @Max.max (Finset E)
        (@Finset.instMax E (fun a b => Classical.propDecidable (a = b)))
        (cleanFlipSet G' S r x eps) raw
    let unionResidual : Finset E :=
      cleanFlipSet G' S r x eps ∪ regularResidualErrorSet G S r x eps
    change Output.card ≤
      unionRaw.card at hcard
    have hcard' :
        unionRaw.card ≤ unionResidual.card := by
      apply Finset.card_le_card
      intro e he
      have he' : e ∈ cleanFlipSet G' S r x eps ∨ e ∈ raw := by
        simpa [unionRaw] using he
      rcases he' with hclean | hresidual
      · exact Finset.mem_union_left _ hclean
      · apply Finset.mem_union_right _
        simpa [raw, regularResidualErrorSet, G'] using hresidual
    have hcardUnion : unionResidual.card ≤
        (cleanFlipSet G' S r x eps).card +
          (regularResidualErrorSet G S r x eps).card := by
      simpa [unionResidual] using
        (Finset.card_union_le
          (cleanFlipSet G' S r x eps)
          (regularResidualErrorSet G S r x eps))
    simpa [Clean, Residual] using hcard.trans (hcard'.trans hcardUnion)
  have hout : (Output.card : ℝ) ≤ (Clean.card : ℝ) + (Residual.card : ℝ) := by
    exact_mod_cast houtNat
  have hM : (MErr.card : ℝ) ≤ α * D * Fintype.card V / 2 := by
    exact_mod_cast hmsg
  have hC : (CErr.card : ℝ) ≤ β * D * Fintype.card V / 2 := by
    exact_mod_cast hcheck
  have hU : 0 ≤ (Unhelp.card : ℝ) := by positivity
  have hnreal : (0 : ℝ) < Fintype.card V := by
    have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨W.i₀⟩
    exact_mod_cast hV
  have hlam_nonneg : 0 ≤ lam := by
    rw [hlam]
    have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
    positivity
  exact lemma18_numeric_bound
    eps D (Fintype.card V : ℝ) α β lam
    (MErr.card : ℝ) (CErr.card : ℝ) (Conf.card : ℝ) (Unhelp.card : ℝ)
    (Clean.card : ℝ) (Residual.card : ℝ) (Output.card : ℝ)
    heps (by exact_mod_cast hD) hnreal halpha hbeta hlam_nonneg hU hM hC
    hconf hclean hunhelp hmix hout

/-! ## The exact-check contraction -/

/-- With an uncorrupted check block, one parallel Lemma 18 round halves the number of message
errors. The proof normalizes with the current error count as `alpha` rather than with the fixed
threshold `gamma`; this is what lets the fixed-point argument of `exactTannerWord_separation`
force the error count to vanish. -/
theorem regularCorrection_exactCheck_half
    {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D k : ℕ}
    {theta eps gamma : ℝ}
    (G : RegularGraph V E D) (W : SpectralWitness G theta)
    (hD : 0 < D) (htheta : 0 ≤ theta) (heps : 0 < eps)
    (hparam : 1 / 5 + 18 * gamma / eps ^ 2 + 3 * theta / eps ≤ 1 / 4)
    (S : LocalBinaryCode D k)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (r : E ⊕ (V × Fin k) → Bool) (x : E → Bool)
    (hmsg :
      (messageErrorSet (regularGraphBipartiteGraph G) r x).card ≤
        gamma * D * Fintype.card V / 2)
    (hcheck :
      checkErrorSet (regularGraphBipartiteGraph G) S r x = ∅) :
    (messageErrorSet (regularGraphBipartiteGraph G)
        (correctedWord (regularGraphBipartiteGraph G) S r eps) x).card ≤
      ((messageErrorSet (regularGraphBipartiteGraph G) r x).card : ℝ) / 2 := by
  let t : ℝ := D * Fintype.card V
  let m : ℝ := (messageErrorSet (regularGraphBipartiteGraph G) r x).card
  let alpha : ℝ := 2 * m / t
  have ht : 0 < t := by
    dsimp [t]
    have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨W.i₀⟩
    exact mul_pos (by exact_mod_cast hD) (by exact_mod_cast hVpos)
  have hD' : (D : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hD)
  have halpha_nonneg : 0 ≤ alpha := by
    dsimp [alpha, m]
    positivity
  have halpha_le : alpha ≤ gamma := by
    apply (div_le_iff₀ ht).2
    dsimp [alpha, m, t]
    nlinarith [hmsg]
  have hmsg_alpha :
      (messageErrorSet (regularGraphBipartiteGraph G) r x).card ≤
        alpha * D * Fintype.card V / 2 := by
    have hV' : (Fintype.card V : ℝ) ≠ 0 := by
      have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨W.i₀⟩
      exact_mod_cast (Nat.ne_of_gt hVpos)
    dsimp [alpha, m, t]
    field_simp [hD', hV']
    exact le_rfl
  have hcheck_zero :
      (checkErrorSet (regularGraphBipartiteGraph G) S r x).card ≤
        (0 : ℝ) * D * Fintype.card V / 2 := by
    simp [hcheck]
  have h := regularCorrection_lemma18_bound (θ := theta) (lam := theta * D)
    G W hD htheta heps halpha_nonneg (by positivity) rfl
    S hSdist r x hmsg_alpha hcheck_zero
  have hrewrite : 3 * (theta * (D : ℝ)) / (eps * D) = 3 * theta / eps := by
    field_simp
  rw [hrewrite] at h
  have hQ :
      1 / 5 + 18 * alpha / eps ^ 2 + 3 * theta / eps ≤ 1 / 4 := by
    have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps
    have hmul : 18 * alpha / eps ^ 2 ≤ 18 * gamma / eps ^ 2 := by
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left halpha_le (by positivity)) (le_of_lt heps2))
    linarith
  have hhalf :
      (2 * alpha) * (1 / 5 + 18 * alpha / eps ^ 2 + 3 * theta / eps) *
          (t / 2) ≤ (2 * alpha) * (1 / 4) * (t / 2) := by
    have hnonneg : 0 ≤ (2 * alpha) * (t / 2) := by positivity
    calc
      (2 * alpha) * (1 / 5 + 18 * alpha / eps ^ 2 + 3 * theta / eps) *
          (t / 2) =
          ((2 * alpha) * (t / 2)) *
            (1 / 5 + 18 * alpha / eps ^ 2 + 3 * theta / eps) := by ring
      _ ≤ ((2 * alpha) * (t / 2)) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hQ hnonneg
      _ = (2 * alpha) * (1 / 4) * (t / 2) := by ring
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hhalf_eq : (2 * alpha) * (1 / 4) * (t / 2) = m / 2 := by
    dsimp [alpha]
    field_simp [ht_ne]
    ring
  have hout :
      ((messageErrorSet (regularGraphBipartiteGraph G)
        (correctedWord (regularGraphBipartiteGraph G) S r eps) x).card : ℝ) ≤ m / 2 := by
    calc
      _ ≤ (2 * alpha) *
          (1 / 5 + 18 * alpha / eps ^ 2 + 3 * theta / eps) * (t / 2) := by
            convert h using 1; ring
      _ ≤ (2 * alpha) * (1 / 4) * (t / 2) := hhalf
      _ = m / 2 := hhalf_eq
  exact hout

/-- Two messages `x` and `y` whose Tanner check words agree at every vertex, and which differ in
at most `gamma * D * |V| / 2` edges, are equal. This is the exact-check case of Spielman's
Definition 1, obtained from `regularCorrection_exactCheck_half` and the fact that the correction
round fixes the exact Tanner word of `y`. -/
theorem exactTannerWord_separation
    {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {D k : ℕ}
    {theta eps gamma : ℝ}
    (G : RegularGraph V E D) (W : SpectralWitness G theta)
    (hD : 0 < D) (htheta : 0 ≤ theta) (heps : 0 < eps)
    (hparam : 1 / 5 + 18 * gamma / eps ^ 2 + 3 * theta / eps ≤ 1 / 4)
    (S : LocalBinaryCode D k)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (x y : E → Bool)
    (hcheck : ∀ v q,
      S.check (OrderedBipartiteGraph.view (regularGraphBipartiteGraph G) y v) q =
        S.check (OrderedBipartiteGraph.view (regularGraphBipartiteGraph G) x v) q)
    (hmsg :
      (messageErrorSet (regularGraphBipartiteGraph G)
        (exactTannerWord (regularGraphBipartiteGraph G) S y) x).card ≤
        gamma * D * Fintype.card V / 2) :
    x = y := by
  have hcheck_zero :
      checkErrorSet (regularGraphBipartiteGraph G) S
        (exactTannerWord (regularGraphBipartiteGraph G) S y) x = ∅ := by
    apply (Finset.eq_empty_iff_forall_notMem).2
    intro p hp
    rcases p with ⟨v, q⟩
    have hp' := (Finset.mem_filter.mp hp).2
    apply hp'
    simp only [exactTannerWord, Sum.elim_inr]
    exact hcheck v q
  have hcontract := regularCorrection_exactCheck_half G W hD htheta heps hparam
    S hSdist (exactTannerWord (regularGraphBipartiteGraph G) S y) x hmsg hcheck_zero
  have hfixed := correctedWord_exactTanner (regularGraphBipartiteGraph G) S y eps heps
    hD hSdist
  rw [hfixed] at hcontract
  have hzero_real :
      ((messageErrorSet (regularGraphBipartiteGraph G)
        (exactTannerWord (regularGraphBipartiteGraph G) S y) x).card : ℝ) = 0 := by
    nlinarith [hcontract]
  have hzero :
      (messageErrorSet (regularGraphBipartiteGraph G)
        (exactTannerWord (regularGraphBipartiteGraph G) S y) x).card = 0 := by
    exact_mod_cast hzero_real
  have hset := Finset.card_eq_zero.mp hzero
  apply funext
  intro e
  by_contra hne
  have hem : e ∈ messageErrorSet (regularGraphBipartiteGraph G)
      (exactTannerWord (regularGraphBipartiteGraph G) S y) x := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact fun h => hne h.symm
  exact (by simp [hset] at hem)

end

end Codes.Spielman
