import Hardness.IndependentSetEncoding
import UniqueGames.DKKMS.EncodedGapReduction

/-!
# Khot–Minzer–Safra headline statements with polynomial-time reductions

Reference: Subhash Khot, Dor Minzer, Muli Safra, *On Independent Sets, 2-to-2 Games and Grassmann
Graphs* (KMS), ECCC TR16-124 (Revision 1).

`Hardness.IndependentSet` states the paper's Independent Set consequence as
`IndependentSetStatement`, built on `UniqueGames.DKKMS.GapReduces`.  That predicate quantifies over
an **arbitrary** function `S → T`, and `UniqueGames.DKKMS.gapReduces_of_degenerate` proves it is
discharged by the constant-style map `f s := if srcYes s then t⁺ else t⁻` whenever the source is a
promise problem and the target has one YES and one NO instance.  Both hypotheses hold here, so
`IndependentSetStatement` as literally stated is a theorem of ZFC rather than a formalization of
the paper's claim.

The paper is explicit that this is not what it means.  Its main theorem reads:

> there is a **polynomial time reduction** mapping a regular instance `(X, Eq)` of
> `Gap3Lin(1-ε, s*)` to an instance `G = (V, E, Φ, Σ)` of Transitive 2-to-2 Game

and its justification of that clause is a size argument (*"The parameter `k` is a constant, so
the size of the game is polynomial in the size of the `Gap3Lin` instance."*).

`EncodedGapReducesPoly` requires a CSLib Frontier `ComputableInPolyTime` map on encoded
instances. This file applies it to the KMS headline statements over `BundledGraph`:

* `BundledGraph.encode` / `decode?` and `bundledGraphEncoding` form the `InstanceEncoding`;
* `GapISHardnessPoly` and `IndependentSetStatementPoly` are the statements with a
  polynomial-time reduction, as in the paper;
* `independentSetStatement_of_poly` shows the polynomial-time form implies the form in
  `Hardness.IndependentSet`;
* `gapISHardness_of_degenerate` instantiates the degenerate-map argument at `GapIS`, recording
  that the `GapReduces` form alone is weak; and
* `GapVCYes` / `GapVCNo` / `VertexCoverStatementPoly`, with `gapVCYes_of_gapISYes` and
  `gapISNo_of_gapVCNo`, give the paper's Vertex Cover consequence, which `Hardness.IndependentSet`
  states only as the arithmetic identity `vertexCoverRatio_at_zero`.

Discharging `IndependentSetStatementPoly` requires a polynomial-time witness for the reduction
map.
-/

namespace Hardness

open UniqueGames.DKKMS
open Turing.MultiTapeTM

noncomputable section

/-! ## The statements with polynomial-time reductions -/

/-- **`GapIS(α, β)` hardness with a real complexity model.**

Identical to `GapISHardness` except that the reduction is required to be a polynomial-time
computable map on encoded instances, which is what the paper's main theorem asserts. -/
def GapISHardnessPoly {S : Type*} (ES : InstanceEncoding S) (srcYes srcNo : S → Prop)
    (α β : ℝ) : Prop :=
  EncodedGapReducesPoly ES bundledGraphEncoding srcYes srcNo (GapISYes α) (GapISNo β)

/-- **The paper's Independent Set consequence, stated with a real complexity model.** -/
def IndependentSetStatementPoly {S : Type*} (ES : InstanceEncoding S)
    (srcYes srcNo : S → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → GapISHardnessPoly ES srcYes srcNo (1 - 1 / Real.sqrt 2 - ε) ε

/-- The polynomial-time form implies the form recorded in `Hardness.IndependentSet`, so
strengthening the statement loses nothing. -/
theorem gapISHardness_of_poly {S : Type*} {ES : InstanceEncoding S}
    {srcYes srcNo : S → Prop} {α β : ℝ}
    (h : GapISHardnessPoly ES srcYes srcNo α β) : GapISHardness srcYes srcNo α β :=
  EncodedGapReducesPoly.gapReduces h

/-- Consequently the polynomial-time form of the headline statement implies
`IndependentSetStatement`. -/
theorem independentSetStatement_of_poly {S : Type*} {ES : InstanceEncoding S}
    {srcYes srcNo : S → Prop} (h : IndependentSetStatementPoly ES srcYes srcNo) :
    IndependentSetStatement srcYes srcNo :=
  fun ε hε => gapISHardness_of_poly (h ε hε)

/-! ## The Vertex Cover consequence, stated

`Hardness.IndependentSet` proves `vertexCoverRatio_at_zero` — the real-number identity
`(1 - 0)/(1 - (1 - 1/√2)) = √2` — but does not state the Vertex Cover hardness the paper claims.
The gap problem and its reduction from `GapIS` are given here, so the abstract's `√2` has a
hardness statement attached to it rather than only an arithmetic one. -/

/-- The YES side of `GapVC(α, β)`: some vertex cover has density at most `α`. -/
def GapVCYes (α : ℝ) (G : BundledGraph) : Prop :=
  ∃ C : Finset (Fin G.n), IsVertexCover G C ∧ (C.card : ℝ) ≤ α * (G.n : ℝ)

/-- The NO side of `GapVC(α, β)`: every vertex cover has density at least `β`. -/
def GapVCNo (β : ℝ) (G : BundledGraph) : Prop :=
  ∀ C : Finset (Fin G.n), IsVertexCover G C → β * (G.n : ℝ) ≤ (C.card : ℝ)

/-- Complementation carries a large independent set to a small vertex cover. -/
theorem gapVCYes_of_gapISYes {α : ℝ} {G : BundledGraph} (h : GapISYes α G) :
    GapVCYes (1 - α) G := by
  classical
  obtain ⟨S, hS, hcard⟩ := h
  refine ⟨Sᶜ, (isVertexCover_compl_iff G S).mpr hS, ?_⟩
  have hcompl : (Sᶜ.card : ℝ) = (G.n : ℝ) - (S.card : ℝ) := by
    have := Finset.card_compl S
    have hle : S.card ≤ G.n := by
      simpa using Finset.card_le_univ S
    rw [this]
    simp only [Fintype.card_fin]
    exact Nat.cast_sub hle
  rw [hcompl, sub_mul, one_mul]
  linarith

/-- Complementation carries "every vertex cover is large" to "every independent set is small". -/
theorem gapISNo_of_gapVCNo {β : ℝ} {G : BundledGraph} (h : GapVCNo (1 - β) G) :
    GapISNo β G := by
  classical
  intro S hS
  have hcov : IsVertexCover G Sᶜ := (isVertexCover_compl_iff G S).mpr hS
  have hge := h Sᶜ hcov
  have hle : S.card ≤ G.n := by simpa using Finset.card_le_univ S
  have hcompl : (Sᶜ.card : ℝ) = (G.n : ℝ) - (S.card : ℝ) := by
    have hc := Finset.card_compl S
    rw [hc]
    simp only [Fintype.card_fin]
    exact Nat.cast_sub hle
  rw [hcompl, sub_mul, one_mul] at hge
  linarith

/-- Complementation carries the `GapIS` NO promise to the `GapVC` NO promise.

The same transfer appears in `UniqueGames.KMS.IndependentSetChain`; this copy keeps the present
file independent of that one. -/
theorem gapVCNoPoly_of_gapISNo {β : ℝ} {G : BundledGraph} (h : GapISNo β G) :
    GapVCNo (1 - β) G := by
  classical
  intro C hC
  have hcov : IsVertexCover G (Cᶜ)ᶜ := by simpa using hC
  have hindep : IsIndependent G Cᶜ := (isVertexCover_compl_iff G Cᶜ).mp hcov
  have hle := h Cᶜ hindep
  have hCle : C.card ≤ G.n := by simpa using Finset.card_le_univ C
  have hcompl : (Cᶜ.card : ℝ) = (G.n : ℝ) - (C.card : ℝ) := by
    have hc := Finset.card_compl C
    rw [hc]
    simp only [Fintype.card_fin]
    exact Nat.cast_sub hCle
  rw [hcompl] at hle
  rw [sub_mul, one_mul]
  linarith

/-- **The paper's Vertex Cover consequence**, in gap form: hardness of `GapVC(1/√2 + ε, 1 - ε)`.

The densities are the complements of the Independent Set ones, which is where the abstract's
ratio `(1 - β)/(1 - α) → √2` comes from; `vertexCoverRatio_at_zero` in `Hardness.IndependentSet`
is the arithmetic half of that. -/
def VertexCoverStatementPoly {S : Type*} (ES : InstanceEncoding S)
    (srcYes srcNo : S → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    EncodedGapReducesPoly ES bundledGraphEncoding srcYes srcNo
      (GapVCYes (1 / Real.sqrt 2 + ε)) (GapVCNo (1 - ε))

/-- The paper's polynomial-time Independent Set consequence implies its Vertex Cover
consequence, by complementing each target witness while preserving the reduction map. -/
theorem vertexCoverStatementPoly_of_independentSetStatementPoly
    {S : Type*} {ES : InstanceEncoding S} {srcYes srcNo : S → Prop}
    (h : IndependentSetStatementPoly ES srcYes srcNo) :
    VertexCoverStatementPoly ES srcYes srcNo := by
  intro ε hε
  obtain ⟨f, hf, hyes, hno⟩ := h ε hε
  refine ⟨f, hf, ?_, ?_⟩
  · intro s hs
    obtain ⟨G, hfg, hIS⟩ := hyes s hs
    refine ⟨G, hfg, ?_⟩
    have hVC := gapVCYes_of_gapISYes hIS
    have hthr : 1 - (1 - 1 / Real.sqrt 2 - ε) = 1 / Real.sqrt 2 + ε := by
      ring
    rwa [hthr] at hVC
  · intro s hs
    obtain ⟨G, hfg, hIS⟩ := hno s hs
    exact ⟨G, hfg, gapVCNoPoly_of_gapISNo hIS⟩

/-! ## The defect, at `GapIS`

`UniqueGames.DKKMS.gapReduces_of_degenerate` instantiated at this target.  It says `GapISHardness` carries no
information beyond "some graph has a large independent set and some graph has none": the
constant-style map `f s := if srcYes s then G⁺ else G⁻` always witnesses it.  The hypotheses are
exactly what holds here — the source is a promise problem, so its sides are disjoint.

This is why `GapISHardnessPoly` is the statement to aim at.  It is recorded as a theorem so the
weakness cannot quietly be forgotten. -/
theorem gapISHardness_of_degenerate {S : Type*} {srcYes srcNo : S → Prop} {α β : ℝ}
    (hdisj : ∀ s, srcYes s → ¬ srcNo s) {Gp Gm : BundledGraph}
    (hp : GapISYes α Gp) (hm : GapISNo β Gm) :
    GapISHardness srcYes srcNo α β :=
  UniqueGames.DKKMS.gapReduces_of_degenerate hdisj hp hm

/-- A polynomial-time constant-style map with distinct outputs puts the source YES side in P. -/
theorem constStyle_computableInPolyTime_forces_yes_mem_P {S : Type*} {E : InstanceEncoding S}
    {srcYes : S → Prop} {Gp Gm : BundledGraph} (hG : Gp ≠ Gm)
    (h : ComputableInPolyTime
      (constStyleMap E srcYes (BundledGraph.encode Gp) (BundledGraph.encode Gm)) encBits encBits) :
    yesLanguage E srcYes ∈ Cslib.Complexity.P encBits :=
  yesLanguage_mem_P_of_constStyle_computableInPolyTime
    (fun he => hG (bundledGraphEncoding.encode_injective he)) h

end

end Hardness
