import UniqueGames.DKKMS.Applications.MaxCutGain
import Hardness.IndependentSetPoly
import UniqueGames.DKKMS.EncodedGapReduction

/-!
# The Max-Cut-Gain corollary with a polynomial-time reduction

`UniqueGames.DKKMS.Statements` states `MaxCutGainStatement` (the Max-Cut-Gain corollary in
Section 1.5 of the paper of Dinur, Khot, Kindler, Minzer and Safra) and
`UniqueGames.DKKMS.Applications.MaxCutGain` proves it, together with the sharper
`MaxCutGainStatementSharp`.  Both are phrased with `UniqueGames.DKKMS.GapReduces`, which quantifies
over an **arbitrary** set-theoretic function `S → T`.  That predicate is discharged by
`UniqueGames.DKKMS.gapReduces_of_degenerate` whenever the source promise problem has disjoint sides
and the target admits one YES and one NO instance, and both hypotheses hold at Max-Cut-Gain.  Thus
`MaxCutGainStatement` does not require a computable reduction map; the polynomial formulation adds
that requirement.

`UniqueGames.DKKMS.EncodedGapReduction` supplies `EncodedGapReducesPoly`, a Frontier
polynomial-time map on encoded instances, and
`Hardness.IndependentSetPoly` carries it to `BundledGraph`
(`Hardness.bundledGraphEncoding`).  This file does for Max-Cut-Gain what
`Hardness.IndependentSetPoly` does for Independent Set.

## What is proved here

* `MaxCutGainHardnessPoly`, `MaxCutGainStatementPoly`, `MaxCutGainStatementSharpPoly`: the
  Max-Cut-Gain statements with a Frontier polynomial-time reduction;
* `maxCutGainStatement_of_poly` / `maxCutGainStatementSharp_of_poly`: the poly forms imply
  `MaxCutGainStatement` and `MaxCutGainStatementSharp`, so the poly forms are stronger;
* `loopGraph`, `cutFraction_loopGraph`, `maxCutGain_of_degenerate`: the set-theoretic witness
  sends YES inputs to `K₂` and other inputs to the self-loop graph;
* `maxCutGainStatement_degenerate` and `maxCutGainSharp_degenerate`: both arbitrary-map
  statements admit that witness at `s = 1/2`, `ε₀ = 1/4`. Target separation does not rule it
  out, because the two promises are sent to different graphs;
* `constStyle_computableInPolyTime_forces_yes_mem_P` and
  `gap3Lin_yesLanguage_mem_P_of_constStyle_computableInPolyTime`:
  if this particular constant-style map were polynomial-time, the source YES language would be in P.

## The statement at a concrete encoding

`MaxCutGainSharpPolyObligation ES` is the statement at a specified encoding `ES`.
At `bundledThreeLinEncoding`, `TheoremB.maxCutGainSharp_frontier` proves it by composing
the Frontier Unique Games and Khot–O'Donnell reductions.

The polynomial-time formulation uses `MultWeightedGame`: unrestricted `WeightedBundledGame` admits
no `InstanceEncoding` (`no_instanceEncoding_weightedBundledGame`), since its weights include
arbitrary reals. Presenting a rounded chain of instances, with size bounds, does not by itself
supply a polynomial-time program. The claim universally quantified over encodings has an additional defect:
`InstanceEncoding` imposes no effectiveness requirement on its encode/decode data.
-/

namespace UniqueGames.DKKMS

open scoped BigOperators

noncomputable section

/-! ## The statements -/

/-- **Max-Cut-Gain hardness at `(c₁, ε)` with a real complexity model.**

The YES and NO predicates are exactly those of `MaxCutGainStatement`; the reduction is required to
be a polynomial-time computable map on encoded instances, which is what the informal statement
asserts.  Contrast `UniqueGames.DKKMS.GapReduces`, which `gapReduces_of_degenerate` discharges. -/
def MaxCutGainHardnessPoly {S : Type*} (ES : InstanceEncoding S) (srcYes srcNo : S → Prop)
    (c₁ ε : ℝ) : Prop :=
  EncodedGapReducesPoly ES Hardness.bundledGraphEncoding srcYes srcNo
    (fun G : BundledGraph => ∃ t, 1 / 2 + ε ≤ G.cutFraction t)
    (fun G : BundledGraph => ∀ t, G.cutFraction t ≤ 1 / 2 + c₁ * ε / Real.log (1 / ε))

/-- **The Max-Cut-Gain corollary, with a polynomial-time reduction.**

`MaxCutGainStatement` with `EncodedGapReducesPoly` in place of `GapReduces`.  The source promise problem
is abstract, as in `Hardness.IndependentSetStatementPoly`: `MaxCutGainStatement` fixes its source to
`(Gap3LinYes ε₀, Gap3LinNo s)`, and `maxCutGainStatement_of_poly` recovers that form by
instantiating `S := BundledThreeLin` and supplying `s` and `ε₀`. -/
def MaxCutGainStatementPoly {S : Type*} (ES : InstanceEncoding S) (srcYes srcNo : S → Prop) :
    Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → MaxCutGainHardnessPoly ES srcYes srcNo c₁ ε

/-- **The Max-Cut-Gain corollary, sharp form, with a polynomial-time reduction.**

`MaxCutGainStatementSharp` with `EncodedGapReducesPoly` in place of `GapReduces`: the target `ε` is
confined to `(0, εmax]` for a positive `εmax` chosen after `c₁`, which is the range the
Khot–O'Donnell construction serves. -/
def MaxCutGainStatementSharpPoly {S : Type*} (ES : InstanceEncoding S) (srcYes srcNo : S → Prop) :
    Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ εmax : ℝ, 0 < εmax ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ εmax → MaxCutGainHardnessPoly ES srcYes srcNo c₁ ε

/-! ## The poly forms imply the arbitrary-map forms -/

/-- The polynomial-time notion implies the arbitrary-function one, at the Max-Cut-Gain
predicates. -/
theorem maxCutGainHardness_of_poly {S : Type*} {ES : InstanceEncoding S}
    {srcYes srcNo : S → Prop} {c₁ ε : ℝ} (h : MaxCutGainHardnessPoly ES srcYes srcNo c₁ ε) :
    GapReduces srcYes srcNo
      (fun G : BundledGraph => ∃ t, 1 / 2 + ε ≤ G.cutFraction t)
      (fun G : BundledGraph => ∀ t, G.cutFraction t ≤ 1 / 2 + c₁ * ε / Real.log (1 / ε)) :=
  EncodedGapReducesPoly.gapReduces h

/-- **The poly form implies `MaxCutGainStatement`**, so strengthening the statement loses
nothing.  The source data `s` and `ε₀` are supplied here because `MaxCutGainStatement` fixes its
source to `Gap3Lin`, whereas `MaxCutGainStatementPoly` is stated over an abstract source. -/
theorem maxCutGainStatement_of_poly {ES : InstanceEncoding BundledThreeLin} {s ε₀ : ℝ}
    (hs1 : 1 / 2 ≤ s) (hs2 : s < 1) (hε₀ : 0 < ε₀)
    (h : MaxCutGainStatementPoly ES (Gap3LinYes ε₀) (Gap3LinNo s)) :
    MaxCutGainStatement := by
  obtain ⟨c₁, hc₁, hred⟩ := h
  exact ⟨s, hs1, hs2, c₁, hc₁, fun ε hε hε2 =>
    ⟨ε₀, hε₀, maxCutGainHardness_of_poly (hred ε hε hε2)⟩⟩

/-- **The poly form implies `MaxCutGainStatementSharp`.** -/
theorem maxCutGainStatementSharp_of_poly {ES : InstanceEncoding BundledThreeLin} {s ε₀ : ℝ}
    (hs1 : 1 / 2 ≤ s) (hs2 : s < 1) (hε₀ : 0 < ε₀)
    (h : MaxCutGainStatementSharpPoly ES (Gap3LinYes ε₀) (Gap3LinNo s)) :
    MaxCutGainStatementSharp := by
  obtain ⟨c₁, hc₁, εmax, hεmax, hred⟩ := h
  exact ⟨s, hs1, hs2, c₁, hc₁, εmax, hεmax, fun ε hε hle =>
    ⟨ε₀, hε₀, maxCutGainHardness_of_poly (hred ε hε hle)⟩⟩

/-! ## The NO witness: a single self-loop

`K₂` (`UniqueGames.DKKMS.K2`) is the YES witness, with `cutFraction_K2 = 1`.  The NO
witness has to be a graph none of whose cuts is large; the one-vertex graph with a single self-loop
is the smallest, since no assignment separates a vertex from itself. -/

/-- The one-vertex graph with a single self-loop.  No cut crosses its only edge. -/
def loopGraph : BundledGraph where
  n := 1
  edges := {((0 : Fin 1), (0 : Fin 1))}
  edges_nonempty := Finset.singleton_nonempty _

/-- **Every cut of `loopGraph` is empty.** -/
lemma cutFraction_loopGraph (t : Fin loopGraph.n → Bool) : loopGraph.cutFraction t = 0 := by
  classical
  rw [BundledGraph.cutFraction, Finset.filter_false_of_mem]
  · simp
  · intro e he
    have hE : e = ((0 : Fin 1), (0 : Fin 1)) := Finset.mem_singleton.mp he
    subst hE
    simp

/-- The NO bar `1/2 + c₁ε/log(1/ε)` is nonnegative on the range of interest, so `loopGraph`
satisfies the NO predicate. -/
lemma maxCutGainNo_loopGraph {c₁ ε : ℝ} (hc₁ : 0 ≤ c₁) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (t : Fin loopGraph.n → Bool) :
    loopGraph.cutFraction t ≤ 1 / 2 + c₁ * ε / Real.log (1 / ε) := by
  have hL : 0 < Real.log (1 / ε) := log_one_div_pos hε (by linarith)
  have hnn : 0 ≤ c₁ * ε / Real.log (1 / ε) := by positivity
  rw [cutFraction_loopGraph]
  linarith

/-- `K₂` satisfies the YES predicate for every `ε ≤ 1/2`, since its max cut is `1`. -/
lemma maxCutGainYes_K2 {ε : ℝ} (hε2 : ε ≤ 1 / 2) :
    ∃ t, 1 / 2 + ε ≤ K2.cutFraction t := by
  refine ⟨fun i => decide (i.val = 0), ?_⟩
  rw [cutFraction_K2]
  linarith

/-- `K₂` and `loopGraph` are distinct: they have different vertex counts. -/
lemma K2_ne_loopGraph : K2 ≠ loopGraph := by
  intro h
  have : K2.n = loopGraph.n := congrArg BundledGraph.n h
  simp [K2, loopGraph] at this

/-! ## The defect, at Max-Cut-Gain

`UniqueGames.DKKMS.gapReduces_of_degenerate` instantiated at this target.  It says the `GapReduces` of
`MaxCutGainStatement` carries no information beyond "some graph has a large cut and some graph has
none": the constant-style map `f s := if srcYes s then K₂ else loopGraph` always witnesses it.

It is recorded as a theorem to document how weak the `GapReduces` statements are. -/

/-- **The Max-Cut-Gain `GapReduces` is discharged by a degenerate witness.**  Only the
disjointness of the source promise is used; nothing about graphs, cuts or Khot–O'Donnell. -/
theorem maxCutGain_of_degenerate {S : Type*} {srcYes srcNo : S → Prop} {c₁ ε : ℝ}
    (hdisj : ∀ s, srcYes s → ¬ srcNo s) (hc₁ : 0 ≤ c₁) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    GapReduces srcYes srcNo
      (fun G : BundledGraph => ∃ t, 1 / 2 + ε ≤ G.cutFraction t)
      (fun G : BundledGraph => ∀ t, G.cutFraction t ≤ 1 / 2 + c₁ * ε / Real.log (1 / ε)) :=
  gapReduces_of_degenerate hdisj (tp := K2) (tm := loopGraph)
    (maxCutGainYes_K2 hε2) (fun t => maxCutGainNo_loopGraph hc₁ hε hε2 t)

/-- `Gap3Lin` is a promise problem with disjoint sides once `s < 1 - ε₀`: no instance is on both
sides. -/
theorem gap3Lin_disjoint {s ε₀ : ℝ} (h : s < 1 - ε₀) (I : BundledThreeLin) :
    Gap3LinYes ε₀ I → ¬ Gap3LinNo s I := by
  rintro ⟨x, hx⟩ hno
  linarith [hno x]

/-- **`MaxCutGainStatement` is a theorem of ZFC with no Khot–O'Donnell content.**

Witnesses: `s = 1/2`, `c₁ = 1`, `ε₀ = 1/4` (so `s = 1/2 < 3/4 = 1 - ε₀` and the source promise is
disjoint), and for each `ε` the constant-style map of `gapReduces_of_degenerate`.

This documents a weakness of the statement, not a hardness result.  It does not replace
`UniqueGames.DKKMS.maxCutGain_holds`, whose proof goes through the Khot–O'Donnell reduction; it
records that the *statement* `maxCutGain_holds` proves is too weak to distinguish the two.
`MaxCutGainStatementPoly` is the statement to aim at, and
`constStyle_computableInPolyTime_forces_yes_mem_P`
below shows this witness is unavailable to it. -/
theorem maxCutGainStatement_degenerate : MaxCutGainStatement := by
  refine ⟨1 / 2, le_rfl, by norm_num, 1, one_pos, fun ε hε hε2 => ⟨1 / 4, by norm_num, ?_⟩⟩
  exact maxCutGain_of_degenerate (gap3Lin_disjoint (by norm_num)) zero_le_one hε hε2.le

/-- **`MaxCutGainStatementSharp` is also a theorem of ZFC with no content**, at *exactly* the
constants `maxCutGainC1Sharp` and `maxCutGainEpsMax` that `UniqueGames.DKKMS.maxCutGainSharp_holds` uses.

It is stated separately because it settles a natural misreading of
`UniqueGames.DKKMS.maxCutGainSharp_separated`.  That theorem says no *single* graph satisfies both target
predicates on the sharp range — but the degenerate witness never asks one graph to do both: it
sends source YES instances to `K₂` and source NO instances to `loopGraph`.  Separation therefore
does not make the sharp statement non-degenerate; only requiring the map to lie in
a polynomial-time class does. -/
theorem maxCutGainSharp_degenerate : MaxCutGainStatementSharp := by
  refine ⟨1 / 2, le_rfl, by norm_num, maxCutGainC1Sharp, maxCutGainC1Sharp_pos,
    maxCutGainEpsMax, maxCutGainEpsMax_pos, fun ε hε hle => ⟨1 / 4, by norm_num, ?_⟩⟩
  have hε2 : ε ≤ 1 / 2 := by
    have := hle.trans maxCutGainEpsMax_le_small
    linarith
  exact maxCutGain_of_degenerate (gap3Lin_disjoint (by norm_num))
    maxCutGainC1Sharp_pos.le hε hε2

open Turing.MultiTapeTM in
/-- A polynomial-time map choosing between distinct fixed outputs decides the YES language. -/
theorem constStyle_computableInPolyTime_forces_yes_mem_P {S : Type*} {E : InstanceEncoding S}
    {srcYes : S → Prop}
    (h : ComputableInPolyTime
      (constStyleMap E srcYes (Hardness.BundledGraph.encode K2)
        (Hardness.BundledGraph.encode loopGraph)) encBits encBits) :
    yesLanguage E srcYes ∈ Cslib.Complexity.P encBits :=
  yesLanguage_mem_P_of_constStyle_computableInPolyTime
    (fun he => K2_ne_loopGraph (_root_.Hardness.bundledGraphEncoding.encode_injective he)) h

open Turing.MultiTapeTM in
/-- The same statement at the source `Gap3LinYes ε₀` that `MaxCutGainStatement` uses. -/
theorem gap3Lin_yesLanguage_mem_P_of_constStyle_computableInPolyTime
    {ES : InstanceEncoding BundledThreeLin}
    {ε₀ : ℝ}
    (h : ComputableInPolyTime
      (constStyleMap ES (Gap3LinYes ε₀) (Hardness.BundledGraph.encode K2)
        (Hardness.BundledGraph.encode loopGraph)) encBits encBits) :
    yesLanguage ES (Gap3LinYes ε₀) ∈ Cslib.Complexity.P encBits :=
  constStyle_computableInPolyTime_forces_yes_mem_P h

/-! ## The encoding-specific obligation

The concrete encoding and the universally quantified arbitrary-encoding claim have different
status. `InstanceEncoding` contains encode/decode data and a round-trip law, with no
computability requirement. An adversarial encoding can make the two infinite promise sets
recursively inseparable, preventing a polynomial-time reduction to a decidable separated target. -/

-- At the concrete encoding, `TheoremB.maxCutGainSharp_frontier` proves the obligation.
-- `TheoremB.gap3Lin_to_koGraph_encodedPoly` composes the Unique Games reduction with the
-- Khot–O'Donnell reduction.
-- The explicit graph writer requires a fixed source alphabet bound. See
-- `UniqueGames.KhotODonnell.not_computableInPolyTime_write_koGraphComputable_on_yes`.
-- The unary multiplicity encoding requires polynomial total multiplicity
-- (`TheoremB.sum_mult_le_of_gapReducesPoly`); polynomial output size alone does not bound the
-- running time.
-- The concrete source encoding has length `2n + 3m + 2mn + 6`.
-- `MaxCutGainSharpPolyObligation ES` is the encoding-specific proposition;
-- `MaxCutGainStatementSharpPolyClaim` is the universal claim, stated without being asserted.

/-- **The Max-Cut-Gain obligation at one encoding.**

`UniqueGames.DKKMS.maxCutGainSharp_holds` proves the same shape with `GapReduces`; this is the same shape with
`EncodedGapReducesPoly`, which certifies polynomial time on encoded instances in Frontier.

It is spelled out with `MaxCutGainHardnessPoly` rather than as
`MaxCutGainStatementSharpPoly ES (Gap3LinYes ε₀) (Gap3LinNo s)` because `MaxCutGainStatementSharp`
lets the source completeness `ε₀` depend on the target `ε`, and it does:
`UniqueGames.DKKMS.small_eps_reduction` produces `ε₀` from `ε`.  Fixing one `ε₀` for the whole range
would be a strictly stronger claim than the proof supports, so the dependency is kept.
`maxCutGainStatementSharp_of_poly` covers the uniform-`ε₀` case.

A `def` rather than a `theorem`, because it is stated for an arbitrary encoding `ES`.  At the
concrete encoding it is proved by `UniqueGames.DKKMS.maxCutGainSharpPolyObligation_bundled`. -/
def MaxCutGainSharpPolyObligation (ES : InstanceEncoding BundledThreeLin) : Prop :=
  ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ εmax : ℝ, 0 < εmax ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ εmax →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ MaxCutGainHardnessPoly ES (Gap3LinYes ε₀) (Gap3LinNo s) c₁ ε

/-- **The obligation at an *arbitrary* encoding, recorded without being asserted.**

This is a `def`, not a `theorem`: `InstanceEncoding` carries no computability requirement, so an
adversarial encoding can make the claim false, and nothing in this development claims it.

The statement at the concrete encoding is `MaxCutGainSharpPolyObligation bundledThreeLinEncoding`,
proved by `UniqueGames.DKKMS.maxCutGainSharpPolyObligation_bundled`. -/
def MaxCutGainStatementSharpPolyClaim : Prop :=
  ∀ ES : InstanceEncoding BundledThreeLin, MaxCutGainSharpPolyObligation ES

end

end UniqueGames.DKKMS
