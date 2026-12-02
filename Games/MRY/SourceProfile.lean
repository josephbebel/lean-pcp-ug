import Games.MRY.NoGo

/-!
# The source-indexed MRY size profile

In Moshkovitz–Ramnarayan–Yuen (MRY), the size profile `Φ(n)` of a repetition scheme is indexed
by the positive number `n` of base incidences (edges). The finite canonical presentation in
`Games.MRY.NoGo` uses `Fin (n + 1)` so that its internal index `n` never produces an empty edge
set. This file defines the source-indexed profile, shows that an arbitrary regular finite base
game is bounded by it, and restates the no-go theorem with it
(`Games.EdgeGame.mry_no_robust_embedding_of_scheme_of_biregular`).
-/

namespace Games.MRY

noncomputable section

section
open Games.EdgeGame Probability

open Classical
open MeasureTheory
open ProbabilityTheory

universe uA

/-- The size profile `Φ_{scheme,Σ}(n)` of MRY, indexed by the positive number `n` of base edges:
the canonical profile maximum at internal index `n - 1`. -/
noncomputable def _root_.Games.EdgeGame.mrySourceProfileSizeBlowup
    {Alphabet : Type uA} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {k : ℕ} (P : MRYFiniteRepeatedEdgeProfile Alphabet k) (n : ℕ) : ℝ :=
  mryFiniteProfileSizeBlowup P (n - 1)

theorem _root_.Games.EdgeGame.one_le_mrySourceProfileSizeBlowup
    {Alphabet : Type uA} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {k : ℕ} (P : MRYFiniteRepeatedEdgeProfile Alphabet k) (hk : 0 < k) (n : ℕ) :
    1 ≤ mrySourceProfileSizeBlowup P n := by
  simpa [mrySourceProfileSizeBlowup] using
    one_le_mryFiniteProfileSizeBlowup P (n - 1) hk

/-- For a uniform `d`-biregular base game `G` (`0 < d`), the size blowup of `scheme.repeated G` is
at most the source-indexed profile at the number of edges of `G`.

Every endpoint is hit by an edge, so both endpoint maps are surjective and the vertex sets have at
most `|E|` elements, which places `G` inside the canonical universe. The scheme's relabeling law
then transports its repeated game to the canonical presentation, where the profile maximum
applies. -/
theorem _root_.Games.EdgeGame.sizeBlowup_scheme_repeated_le_mrySourceProfileSizeBlowup
    {X0 Y0 E0 : Type}
    [Fintype X0] [Fintype Y0] [Fintype E0] [Nonempty E0]
    {Alphabet : Type uA} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {X Y E : Type}
    [Fintype X] [Fintype Y] [Fintype E] [Nonempty E]
    {k : ℕ}
    (scheme : MRYRepeatedEdgeScheme
      (X := X0) (Y := Y0) (A := Alphabet) (B := Alphabet) (E := E0) k)
    (G : EdgeGame X Y Alphabet Alphabet E)
    (d : ℕ) (hd : 0 < d)
    (huniform : G.q = FDist.uniform E)
    (hregular : G.IsBiregular d) :
    letI := scheme.carrierFintype G
    letI := scheme.carrierNonempty G
    sizeBlowup (scheme.repeated G) ≤
      mrySourceProfileSizeBlowup
        (mryFiniteRepeatedEdgeProfileOfScheme scheme) (Fintype.card E) := by
  let n : ℕ := Fintype.card E - 1
  have hsurjX : Function.Surjective G.left := by
    intro x
    have hpos : 0 < G.leftDegree x := by
      rw [hregular.1 x]
      exact hd
    have hne : (Finset.univ.filter (fun e => G.left e = x)).Nonempty := by
      apply Finset.card_pos.mp
      simpa [leftDegree] using hpos
    obtain ⟨e, he⟩ := hne
    exact ⟨e, (Finset.mem_filter.mp he).2⟩
  have hsurjY : Function.Surjective G.right := by
    intro y
    have hpos : 0 < G.rightDegree y := by
      rw [hregular.2 y]
      exact hd
    have hne : (Finset.univ.filter (fun e => G.right e = y)).Nonempty := by
      apply Finset.card_pos.mp
      simpa [rightDegree] using hpos
    obtain ⟨e, he⟩ := hne
    exact ⟨e, (Finset.mem_filter.mp he).2⟩
  have hcardX : Fintype.card X ≤ Fintype.card E :=
    Fintype.card_le_of_surjective G.left hsurjX
  have hcardY : Fintype.card Y ≤ Fintype.card E :=
    Fintype.card_le_of_surjective G.right hsurjY
  have hEpos : 0 < Fintype.card E := Fintype.card_pos
  have hcardE : Fintype.card E = n + 1 := by
    dsimp [n]
    omega
  let : Nonempty X :=
    ⟨G.left (Classical.choice (inferInstance : Nonempty E))⟩
  let : Nonempty Y :=
    ⟨G.right (Classical.choice (inferInstance : Nonempty E))⟩
  obtain ⟨x, y, ex, ey, ee, hcanon⟩ :=
    exists_mryFiniteCanonicalPresentation
      (n := n) G hcardE hcardX hcardY huniform
  let Gc : MRYFiniteCanonicalGame n Alphabet :=
    MRYFiniteCanonicalGame.ofEdgeGame G ex ey (Equiv.refl _) (Equiv.refl _) ee
  let P := mryFiniteRepeatedEdgeProfileOfScheme scheme
  let G' := relabelBasePresentation
    (MRYFiniteCanonicalGame.toEdgeGame Gc) ex ey
      (Equiv.refl _) (Equiv.refl _) ee
  let := P.carrierFintype n Gc
  let := P.carrierNonempty n Gc
  let := scheme.carrierFintype G'
  let := scheme.carrierNonempty G'
  let R' := scheme.repeated G'
  have hG' : G' = G := by
    simpa [G', Gc] using hcanon
  have hcomm :
      R' =
        relabelRepeatedPresentationWithCarrier
          (P.repeated n Gc) ex ey (Equiv.refl _) (Equiv.refl _) ee
          (scheme.relabelCarrierEquiv
            (MRYFiniteCanonicalGame.toEdgeGame Gc) ex ey
              (Equiv.refl _) (Equiv.refl _) ee) := by
    dsimp [R', P, G']
    simpa using
      (mryFiniteRepeatedEdgeProfileOfScheme_relabel_commutes
        scheme Gc ex ey (Equiv.refl _) (Equiv.refl _) ee)
  have hbound : sizeBlowup R' ≤ mryFiniteProfileSizeBlowup P n :=
    sizeBlowup_relabelled_finite_profile_le_of_commutes
      P Gc ex ey (Equiv.refl _) (Equiv.refl _) ee
      (scheme.relabelCarrierEquiv
        (MRYFiniteCanonicalGame.toEdgeGame Gc) ex ey
          (Equiv.refl _) (Equiv.refl _) ee)
      R' hcomm
  dsimp [G'] at hG'
  rw [← hG'] at *
  simpa [P, n, mrySourceProfileSizeBlowup] using hbound

set_option maxHeartbeats 5000000 in
/-- The MRY no-go theorem for an arbitrary regular finite base game, stated with the
source-indexed profile: under the regularity, mixing, fortification and value hypotheses, the
repeated game `scheme.repeated G` is not a robust embedding for any `γ` bounded by the value of
`G`. -/
theorem _root_.Games.EdgeGame.mry_no_robust_embedding_of_scheme_of_biregular
    {X0 Y0 E0 : Type}
    [Fintype X0] [Fintype Y0] [Fintype E0] [Nonempty E0]
    {Alphabet : Type uA} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {X Y E : Type}
    [Fintype X] [Fintype Y] [Fintype E] [Nonempty E]
    {k : ℕ}
    (scheme : MRYRepeatedEdgeScheme
      (X := X0) (Y := Y0) (A := Alphabet) (B := Alphabet) (E := E0) k)
    (G : EdgeGame X Y Alphabet Alphabet E)
    {δ ε : ℝ} {d : ℕ}
    (hk : 0 < k) (hd : 0 < d)
    (huniform : G.q = FDist.uniform E)
    (hregular : G.IsBiregular d)
    (hparallel : G.parallelEdgeFraction ≤ ε)
    (hmixing : G.HasMixing δ ε d)
    (hvalue : G.value ≤ 1 - 20 * ε)
    (hfortified : G.IsFortified δ ε)
    (hε : 0 < ε ∧ ε < 1 / 23)
    (hδ : 0 < δ)
    (hΦlarge : (512 : ℝ) ≤
      mrySourceProfileSizeBlowup
        (mryFiniteRepeatedEdgeProfileOfScheme scheme) (Fintype.card E))
    (hδbound : δ ≤
      (16 * mrySourceProfileSizeBlowup
        (mryFiniteRepeatedEdgeProfileOfScheme scheme) (Fintype.card E) *
        (log2 (mrySourceProfileSizeBlowup
          (mryFiniteRepeatedEdgeProfileOfScheme scheme) (Fintype.card E))) ^ 2)⁻¹) :
    letI := scheme.carrierFintype G
    letI := scheme.carrierNonempty G
    ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤ G.value) →
      ¬ IsRobustEmbedding (scheme.repeated G) γ ε := by
  let := scheme.carrierFintype G
  let := scheme.carrierNonempty G
  let P := mryFiniteRepeatedEdgeProfileOfScheme scheme
  let Φ := mrySourceProfileSizeBlowup P (Fintype.card E)
  have hsize : sizeBlowup (scheme.repeated G) ≤ Φ := by
    simpa [P, Φ] using
      sizeBlowup_scheme_repeated_le_mrySourceProfileSizeBlowup
        scheme G d hd huniform hregular
  have hz : 0 < sizeBlowup (scheme.repeated G) := by
    rw [sizeBlowup_eq_card_ratio]
    positivity
  have hfinite : 8 ≤ log2 (sizeBlowup (scheme.repeated G)) ∨
      δ ≤ (7 / 8 - 4 * ε) / (4 * (sizeBlowup (scheme.repeated G)) ^ 2) := by
    exact mry_finite_selector_of_size_threshold hz hΦlarge hε hδbound
  exact mry_no_robust_embedding G (scheme.repeated G)
    hk hd huniform hregular hparallel hmixing hvalue hfortified
    (scheme.uniformMarginals G) hsize hfinite hε hδ hδbound

end

end

end Games.MRY
