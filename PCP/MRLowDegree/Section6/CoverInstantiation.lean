import PCP.LDT.SubspaceListDecoding
import PCP.MRLowDegree.Section6.CoverSystem

/-!
# List-decoding coverage of §6.1 for the plane-point sampler

This file proves `hcover_concrete_planePoint`, the list-decoding coverage of Lemma 6.1 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, for a plane-point
`SubspaceLDTSystem`.  It specializes `PCP.subspaceLDT_listDecoding_of_decoding` and keeps two of
its conclusions: the degree bound on the list and the coverage probability bound used by the
§6.2 point-consistency consolidation (the list-size bound and the per-candidate agreement
bound are dropped).

The input is the decoding hypothesis `hDecode : PCP.IsSubspaceDecoder 𝒮 d' f`: consistency at
least `γ > 0` yields a single polynomial of degree `≤ d'` with point agreement at least `f γ`.
`subspaceLDT_listDecoding_of_decoding` derives list decoding from this single-polynomial
decoding statement.
-/

namespace PCP.MRLowDegree
section

open DHK

noncomputable section

/-- List-decoding coverage of §6.1 for a plane-point `SubspaceLDTSystem` `𝒮`.

Given the decoding hypothesis `hDecode : PCP.IsSubspaceDecoder 𝒮 d' f`, the subspace
Schwartz–Zippel bound `hSZ`, a point oracle `a₀`, and `δ` with
`√(d'/|F|) < δ < 1` and the margin conditions `hδ'`, `hδ'_pos` on `f`, there is a finite list
`L` of polynomials of degree `≤ d'` such that with probability at least `1 - δ` the local value
disagrees with `a₀` at the sampled point or some `Q ∈ L` explains the sample.  This is
`PCP.subspaceLDT_listDecoding_of_decoding` without its list-size and per-candidate agreement
conjuncts. -/
theorem hcover_concrete_planePoint
    {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    [Algebra K F] {m : ℕ}
    (𝒮 : PCP.SubspaceLDTSystem F m) {d' : ℕ}
    (hd' : d' + 3 ≤ Fintype.card F) (hd1 : 1 ≤ d') (hm1 : 1 ≤ m)
    {f : ℝ → ℝ}
    (hDecode : PCP.IsSubspaceDecoder 𝒮 d' f)
    (hSZ : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d' →
      Probability.eventProb (fun ω : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q ω ∧ MvPolynomial.eval (𝒮.pt ω) Q = 𝒮.localVal ω) ≤
        (d' : ℝ) / (Fintype.card F : ℝ))
    (a₀ : (Fin m → F) → F)
    {δ : ℝ}
    (hδ_lo : Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) < δ) (hδ_hi : δ < 1)
    (hδ' : 2 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
      f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 < f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) :
    ∃ L : Finset (MvPolynomial (Fin m) F),
      (∀ Q ∈ L, Q.totalDegree ≤ d') ∧
      1 - δ ≤ Probability.eventProb (fun ω : 𝒮.Ω =>
        ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω) := by
  obtain ⟨L, _hLcard, hLdeg, _hLheavy, hLcover⟩ :=
    PCP.subspaceLDT_listDecoding_of_decoding 𝒮 hd' hd1 hm1 hDecode hSZ a₀
      hδ_lo hδ_hi hδ' hδ'_pos
  exact ⟨L, hLdeg, hLcover⟩

end

end
end PCP.MRLowDegree
