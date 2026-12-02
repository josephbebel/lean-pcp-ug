import Invariance.Mossel.GaussianThreshold.ListMonotone

/-!
# Monotonicity under pointwise envelopes

The regularization argument in Mossel, "Gaussian bounds for noise correlation of functions"
(proof of Proposition 1.16), replaces functions by lower or upper envelopes. This file proves the
order facts used after that replacement: if two lists of functions are ordered entry by entry and
pointwise, then so are their pointwise products (for `[0,1]`-valued lists) and their means, and
the recursive Gaussian threshold profiles `stabThrMaxList` and `stabThrMinList` of the means are
ordered the same way.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

section Lists

variable {Ω : Type*}

/-- `listFunctionsPointwiseLe F G`: the lists `F` and `G` have the same length and each entry of
`F` is pointwise at most the corresponding entry of `G`. -/
def listFunctionsPointwiseLe : List (Ω → ℝ) → List (Ω → ℝ) → Prop
  | [], [] => True
  | f :: fs, g :: gs => (∀ ω : Ω, f ω ≤ g ω) ∧ listFunctionsPointwiseLe fs gs
  | _, _ => False

/-- Coordinatewise pointwise order forces the two observable lists to have the same length. -/
theorem listFunctionsPointwiseLe_length_eq :
    ∀ {F G : List (Ω → ℝ)}, listFunctionsPointwiseLe F G → F.length = G.length := by
  intro F
  induction F with
  | nil =>
      intro G h
      cases G with
      | nil => rfl
      | cons g gs => exact False.elim h
  | cons f fs ih =>
      intro G h
      cases G with
      | nil => exact False.elim h
      | cons g gs =>
          exact congrArg Nat.succ (ih h.2)

/-- If `F` is a list of `[0,1]`-valued functions and `F ≤ G` entrywise and pointwise, then the
pointwise product of `F` is at most that of `G`. -/
theorem listPointwiseProduct_mono_of_pointwiseLe :
    ∀ {F G : List (Ω → ℝ)}, listFunctionsMemIcc F →
      listFunctionsPointwiseLe F G →
      ∀ ω : Ω, listPointwiseProduct F ω ≤ listPointwiseProduct G ω := by
  intro F
  induction F with
  | nil =>
      intro G hF hFG ω
      cases G with
      | nil => simp
      | cons g gs => exact False.elim hFG
  | cons f fs ih =>
      intro G hF hFG ω
      cases G with
      | nil => exact False.elim hFG
      | cons g gs =>
          rcases hF with ⟨hf, hfs⟩
          rcases hFG with ⟨hfg, htail⟩
          have htail_mono :
              listPointwiseProduct fs ω ≤ listPointwiseProduct gs ω :=
            ih hfs htail ω
          have htail_nonneg : 0 ≤ listPointwiseProduct fs ω :=
            (listPointwiseProduct_mem_Icc hfs ω).1
          have hg_nonneg : 0 ≤ g ω :=
            (hf ω).1.trans (hfg ω)
          calc
            listPointwiseProduct (f :: fs) ω
                = f ω * listPointwiseProduct fs ω := by
                  simp
            _ ≤ g ω * listPointwiseProduct fs ω :=
                mul_le_mul_of_nonneg_right (hfg ω) htail_nonneg
            _ ≤ g ω * listPointwiseProduct gs ω :=
                mul_le_mul_of_nonneg_left htail_mono hg_nonneg
            _ = listPointwiseProduct (g :: gs) ω := by
                simp

end Lists

section Averages

variable {Ω : Type*} [Fintype Ω]

/-- Coordinatewise pointwise order transfers to coordinatewise order of means. -/
theorem listMeans_pointwiseLe
    (p : FiniteProbabilityMass Ω) :
    ∀ {F G : List (Ω → ℝ)}, listFunctionsPointwiseLe F G →
      meanListPointwiseLe (listMeans p F) (listMeans p G) := by
  intro F
  induction F with
  | nil =>
      intro G h
      cases G with
      | nil => trivial
      | cons g gs => exact False.elim h
  | cons f fs ih =>
      intro G h
      cases G with
      | nil => exact False.elim h
      | cons g gs =>
          exact ⟨p.avg_le_of_pointwise h.1, ih h.2⟩

/-- Means of a `[0,1]`-valued observable list lie in `[0,1]`. -/
theorem listMeans_mem_Icc
    (p : FiniteProbabilityMass Ω) {F : List (Ω → ℝ)}
    (hF : listFunctionsMemIcc F) :
    ∀ μ ∈ listMeans p F, 0 ≤ μ ∧ μ ≤ 1 := by
  intro μ hμ
  rw [listMeans, List.mem_map] at hμ
  rcases hμ with ⟨f, hf_mem, rfl⟩
  exact avg_mem_Icc p f (listFunctionsMemIcc_of_mem hF hf_mem)

/-- Expectation form of product monotonicity for pointwise ordered observable lists. -/
theorem avg_listPointwiseProduct_mono_of_pointwiseLe
    (p : FiniteProbabilityMass Ω) {F G : List (Ω → ℝ)}
    (hF : listFunctionsMemIcc F)
    (hFG : listFunctionsPointwiseLe F G) :
    p.avg (listPointwiseProduct F) ≤ p.avg (listPointwiseProduct G) :=
  p.avg_le_of_pointwise
    (listPointwiseProduct_mono_of_pointwiseLe hF hFG)

/--
If `F ≤ G` entrywise and pointwise and `stabThrMaxList ρs (E G) - ε ≤ E[∏ G]`, then
`stabThrMaxList ρs (E F) - ε ≤ E[∏ G]`, since `stabThrMaxList` is monotone in the means.
-/
theorem stabThrMaxList_lowerBound_transfer_of_pointwiseLe
    (p : FiniteProbabilityMass Ω) {ρs : List ℝ}
    {F G : List (Ω → ℝ)} {ε : ℝ}
    (hlen : ρs.length + 1 = F.length)
    (hρ : ∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1)
    (hFG : listFunctionsPointwiseLe F G)
    (hG :
      stabThrMaxList ρs (listMeans p G) - ε
        ≤ p.avg (listPointwiseProduct G)) :
    stabThrMaxList ρs (listMeans p F) - ε
      ≤ p.avg (listPointwiseProduct G) := by
  have hFGlen := listFunctionsPointwiseLe_length_eq hFG
  have hGlen : ρs.length + 1 = G.length := by
    simpa [hFGlen] using hlen
  have hmono :
      stabThrMaxList ρs (listMeans p F) ≤
        stabThrMaxList ρs (listMeans p G) :=
    stabThrMaxList_monotone ρs (listMeans p F) (listMeans p G)
      (by simpa [listMeans] using hlen)
      (by simpa [listMeans] using hGlen)
      hρ
      (listMeans_pointwiseLe p hFG)
  linarith

/--
If `F ≤ G` entrywise and pointwise for `[0,1]`-valued lists and
`E[∏ F] ≤ stabThrMinList ρs (E F) + ε`, then `E[∏ F] ≤ stabThrMinList ρs (E G) + ε`, since
`stabThrMinList` is monotone in the means.
-/
theorem stabThrMinList_upperBound_transfer_of_pointwiseLe
    (p : FiniteProbabilityMass Ω) {ρs : List ℝ}
    {F G : List (Ω → ℝ)} {ε : ℝ}
    (hlen : ρs.length + 1 = F.length)
    (hρ : ∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1)
    (hFmem : listFunctionsMemIcc F)
    (hGmem : listFunctionsMemIcc G)
    (hFG : listFunctionsPointwiseLe F G)
    (hFbound :
      p.avg (listPointwiseProduct F)
        ≤ stabThrMinList ρs (listMeans p F) + ε) :
    p.avg (listPointwiseProduct F)
      ≤ stabThrMinList ρs (listMeans p G) + ε := by
  have hFGlen := listFunctionsPointwiseLe_length_eq hFG
  have hGlen : ρs.length + 1 = G.length := by
    simpa [hFGlen] using hlen
  have hmono :
      stabThrMinList ρs (listMeans p F) ≤
        stabThrMinList ρs (listMeans p G) :=
    stabThrMinList_monotone ρs (listMeans p F) (listMeans p G)
      (by simpa [listMeans] using hlen)
      (by simpa [listMeans] using hGlen)
      hρ
      (listMeans_mem_Icc p hFmem)
      (listMeans_mem_Icc p hGmem)
      (listMeans_pointwiseLe p hFG)
  linarith

end Averages

end FiniteProbabilityMass

end

end Invariance.Mossel
