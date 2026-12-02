import Hardness.FourToOne.Middle.LinearDecoding

/-!
# Decoding with a spectral cutoff smaller than the zoom dimension

Theorem D.7 of TR26-179 ("On the Hardness of 4-to-1 Games with Perfect Completeness"), applied
at a spectral cutoff `r`, gives a dense `r`-dimensional zoom-in window. When `r ≤ q`, averaging
over refinements recovers a `q`-dimensional window, losing a factor of two in the density. The
paper's derivation of Theorem 3.2 from Theorem D.7 (set the table to `nil` on every `ℓ`-space
above a good `q`-space and apply Theorem D.7 to the modified table) then runs with
`q`-dimensional zoom-ins throughout, and its good-zoom probability keeps the exponent
`q + ℓ(q+1)`.

The file proves versions of Theorem D.7, Lemma D.8, Theorem 3.2 and Theorem 3.3 with such a
cutoff, applies them to the middle game (Equations (5.7) and (5.10) and `Game2a` soundness at the
threshold `2^{-q₂/16}`, with cutoff `q₂/6 + 7`), and collects in the namespace `DecodingCutoff`
the numeric checks for particular cutoffs. For `q ≥ 40`, the cutoff `r = ⌊q/20⌋ + 11` meets
Definition 6.47's threshold `exp(-q³)` (`DecodingCutoff.threshold_le`).
-/

namespace Hardness.FourToOne
open scoped BigOperators Classical
open Module
noncomputable section

/-- Theorem D.7 in finite coordinates with the spectral cutoff `r` separate from the zoom
dimension `q ≥ r`: an edge agreement above `2^{3-r}` gives a `q`-dimensional zoom-in on which a
single linear function agrees with density at least `2^{-513 r²}/2`. -/
theorem theoremD7_fin_of_cutoff_gt {n ell q r : ℕ}
    (F : Submodule (ZMod 2) (F2Vec (Fin n)) →
      Option (F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2))
    (hrq : r ≤ q) (hn : q+ell ≤ n) (hq : q+1 ≤ ell)
    (hagr : (2 : ℝ)^(3-(r : ℝ)) <
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees F)) :
    ∃ (f : F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2)
      (Q W : Submodule (ZMod 2) (F2Vec (Fin n))),
      Q ≤ W ∧ W ≤ coordSubspace Finset.univ ∧
      finrank (ZMod 2) Q = q ∧ finrank (ZMod 2) W = n-q ∧
      (2 : ℝ)^(-513*(r : ℝ)^2)/2 ≤
        finsetProb (zoomAmbient ell Q W) (TableAgrees F f) := by
  classical
  obtain ⟨f,Q,W,hQW,hWS,hQd,hWd,hdense⟩ :=
    theoremD7_of_grExpansionAt_gt (grassmannExpansion_513.{0}) (Finset.univ : Finset (Fin n)) ell r F
      (by simpa using (show r+ell ≤ n by omega)) (by omega) hagr
  by_contra h
  push Not at h
  simp only [Finset.card_univ,Fintype.card_fin] at h hWd
  let ε : ℝ := (2 : ℝ)^(-513*(r : ℝ)^2)/2
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  let family : Set (Submodule (ZMod 2) (F2Vec (Fin n))) :=
    {L | TableAgrees F f L}
  have hTR : Grassmann.MZ.IsPseudorandomFamilyTR n ell q ε family := by
    intro A B hA hB hAB
    rw [Grassmann.MZ.zoomMeasure,← zoomAmbient_eq_grInterval,avgOn_indicator_eq_finsetProb]
    exact (h f A B hAB (by rw [coordSubspace_univ_eq_top]; exact le_top) hA
      (Nat.eq_sub_of_add_eq hB)).le
  have hsmall := zoomMeasure_le_of_TR hεpos.le (by omega) (by omega) family hTR
    Q W (by omega) (by omega)
  rw [Grassmann.MZ.zoomMeasure,← zoomAmbient_eq_grInterval,avgOn_indicator_eq_finsetProb] at hsmall
  change finsetProb (zoomAmbient ell Q W) (TableAgrees F f) ≤ ε at hsmall
  dsimp [ε] at hsmall
  have hp : (0 : ℝ) < (2 : ℝ)^(-513*(r : ℝ)^2) := by positivity
  linarith



/-- The edge-agreement threshold for decoding at cutoff `r`: the strict D.7 margin
`spectralEdgeBound r` plus the nil-out losses at the two endpoints of an edge. -/
def spectralDecodingEdgeBound (ell q r : ℕ) : ℝ :=
  spectralEdgeBound r+(2 : ℝ)^(-(ell : ℝ))+
    2*(2 : ℝ)^(-((ell+q^2 : ℕ) : ℝ))

/-- The bound `spectralEdgeBound r + 3·2^{-q}` dominates `spectralDecodingEdgeBound`. -/
theorem spectralDecodingEdgeBound_le_coarse {ell q r : ℕ} (hq : q ≤ ell) :
    spectralDecodingEdgeBound ell q r ≤
      spectralEdgeBound r+3*(2 : ℝ)^(-(q : ℝ)) := by
  have hnil := nilOut_vertex_bound_le hq
  have he : (2 : ℝ)^(-(ell : ℝ)) ≤ (2 : ℝ)^(-(q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h : (q : ℝ) ≤ ell := by exact_mod_cast hq
      linarith)
  unfold spectralDecodingEdgeBound
  linarith only [hnil, he]

/-- The edge-agreement threshold for decoding with the weighted degree-one expansion bound
(edge margin `40/51`), plus the nil-out losses at the two endpoints of an edge. -/
def weightedOneDecodingEdgeBound (ell q : ℕ) : ℝ :=
  (40/51 : ℝ)+(2 : ℝ)^(-(ell : ℝ))+2*(2 : ℝ)^(-((ell+q^2 : ℕ) : ℝ))

/-- Theorem D.7 in finite coordinates from the weighted degree-one expansion bound: if more than a
`40/51` fraction of the `ℓ`-dimensional edges agree, then some `q`-dimensional zoom-in `(Q, W)`
with `codim W = q` has a single linear function agreeing with density at least `2^{-10}/2`. -/
theorem theoremD7_fin_of_weighted_one {n ell q : ℕ}
    (F : Submodule (ZMod 2) (F2Vec (Fin n)) →
      Option (F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2))
    (hell : 9 ≤ ell) (hnine : ell+9 ≤ n)
    (hqpos : 0<q) (hn : q+ell ≤ n) (hq : q+1 ≤ ell)
    (hagr : (40/51 : ℝ) <
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees F)) :
    ∃ (f : F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2)
      (Q W : Submodule (ZMod 2) (F2Vec (Fin n))),
      Q ≤ W ∧ W ≤ coordSubspace Finset.univ ∧
      finrank (ZMod 2) Q=q ∧ finrank (ZMod 2) W=n-q ∧
      (2 : ℝ)^(-(10 : ℝ))/2 ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f) := by
  classical
  have hone := theoremD7_of_expansion_bound (C := (10 : ℝ)) (b := (20/51 : ℝ))
    (by norm_num) (Finset.univ : Finset (Fin n)) ell 1 F
    (by simpa using (show 1+ell ≤ n by omega)) (by omega) (by norm_num)
    (fun L hL => by
      apply grExpansionFin_weighted_one hell hnine L
      intro Q W hQW hQd hWd
      simpa only [Nat.cast_one,one_pow,mul_one] using hL Q W hQW
        (by rw [coordSubspace_univ_eq_top]; exact le_top) hQd (by simpa using hWd))
    (by norm_num at hagr ⊢; exact hagr)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_one,one_pow,mul_one] at hone
  obtain ⟨f,Q,W,hQW,hWS,hQd,hWd,hdense⟩ := hone
  by_contra h
  push Not at h
  let ε : ℝ := (2 : ℝ)^(-(10 : ℝ))/2
  have hεpos : 0<ε := by dsimp [ε]; positivity
  let family : Set (Submodule (ZMod 2) (F2Vec (Fin n))) := {L | TableAgrees F f L}
  have hTR : Grassmann.MZ.IsPseudorandomFamilyTR n ell q ε family := by
    intro A B hA hB hAB
    rw [Grassmann.MZ.zoomMeasure,← zoomAmbient_eq_grInterval,avgOn_indicator_eq_finsetProb]
    exact (h f A B hAB (by rw [coordSubspace_univ_eq_top]; exact le_top) hA
      (Nat.eq_sub_of_add_eq hB)).le
  have hsmall := zoomMeasure_le_of_TR hεpos.le (by omega) (by omega) family hTR
    Q W (by omega) (by omega)
  rw [Grassmann.MZ.zoomMeasure,← zoomAmbient_eq_grInterval,avgOn_indicator_eq_finsetProb] at hsmall
  change finsetProb (zoomAmbient ell Q W) (TableAgrees F f) ≤ ε at hsmall
  dsimp [ε] at hsmall
  have hp : 0 < (2 : ℝ)^(-(10 : ℝ)) := by positivity
  norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hdense hsmall hp
  linarith

/-- Theorem 3.2 in finite coordinates from the weighted degree-one expansion bound: an edge
agreement of at least `weightedOneDecodingEdgeBound ℓ q` makes a `2^{-q-ℓ(q+1)}` fraction of the
`q`-dimensional subspaces `Q` good, i.e. extendable to a zoom-in on which one linear function has
density at least `2^{-10}/2`. -/
theorem theorem32_fin_of_weighted_one {n ell q : ℕ}
    (F : Submodule (ZMod 2) (F2Vec (Fin n)) →
      Option (F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2))
    (hell : 9 ≤ ell) (hnine : ell+9 ≤ n)
    (hqpos : 0<q) (hn : q+ell ≤ n) (hq : q+1 ≤ ell)
    (hagr : weightedOneDecodingEdgeBound ell q ≤
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees F)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)) ≤
      finsetProb (grAmbient (Finset.univ : Finset (Fin n)) q) (fun Q =>
        ∃ (f : F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2)
          (W : Submodule (ZMod 2) (F2Vec (Fin n))),
          Q ≤ W ∧ W ≤ coordSubspace Finset.univ ∧
          finrank (ZMod 2) W=n-q ∧
          (2 : ℝ)^(-(10 : ℝ))/2 ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f)) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    theorem32_of_decoding_at_edge_bound (Finset.univ : Finset (Fin n)) ell q
      ((2 : ℝ)^(-(10 : ℝ))/2) ((40/51 : ℝ)+(2 : ℝ)^(-(ell : ℝ)))
      (by positivity) hqpos F (by simpa using hn) hq (fun T hT => by
        have hstrict : (40/51 : ℝ) <
            finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees T) := by
          have hp : 0 < (2 : ℝ)^(-(ell : ℝ)) := by positivity
          linarith
        simpa only [Finset.card_univ,Fintype.card_fin] using
          theoremD7_fin_of_weighted_one T hell hnine hqpos hn hq hstrict) hagr

/-- Theorem 3.2 in an arbitrary ambient subspace `V₀`, from the weighted degree-one expansion
bound: answerability at density `2^{-10}/2`. -/
theorem theorem_3_2_answerable_of_weighted_one.{u}
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell q : ℕ) (η : ℝ) (T : SubTable ι)
    (hell : 9 ≤ ell) (hnine : ell+9 ≤ finrank (ZMod 2) V₀)
    (hqpos : 0<q) (hn : q+ell ≤ finrank (ZMod 2) V₀) (hq : q+1 ≤ ell)
    (hη : η ≤ (2 : ℝ)^(-(10 : ℝ))/2)
    (hagr : weightedOneDecodingEdgeBound ell q ≤ finsetProb (grEdgeOf V₀ ell) (SubEdgeAgrees T)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)) ≤
      finsetProb (grOf V₀ q) (AnswerableAt ell q η V₀ T) := by
  classical
  have hagr' : weightedOneDecodingEdgeBound ell q ≤
      finsetProb (grEdgeOf V₀ ell) (EdgeAgrees (ambientize T)) := by
    refine hagr.trans_eq (finsetProb_congr _ _ _ (fun p _ =>
      (edgeAgrees_ambientize_iff T p).symm))
  have hmain := theorem32Sub_of_fin_model q
    ((2 : ℝ)^(-(10 : ℝ))/2) (fun ell => weightedOneDecodingEdgeBound ell q)
    (fun ell => (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)))
    V₀ ell (fun F hn hq hF => theorem32_fin_of_weighted_one F hell hnine hqpos hn hq hF)
    (ambientize T) hn hq hagr'
  refine hmain.trans (finsetProb_mono _ _ _ (fun Q hQ hden => ?_))
  obtain ⟨-,hQd⟩ := mem_grOf.mp hQ
  obtain ⟨f,W,hQW,hWV,hWd,hdense⟩ := hden
  refine ⟨hQd,W,hWV,hQW,relCodim_eq_of_finrank (by omega) hWd,f,?_⟩
  rw [zoomProb_grAgrees_eq]
  exact hη.trans hdense

/-- Theorem D.7 in finite coordinates at spectral cutoff `r`: an edge agreement above
`spectralEdgeBound r` gives a `q`-dimensional zoom-in (`q ≥ r`) of density at least
`2^{-A r²}/2`, for any `A ≥ spectralDensityBound r`. -/
theorem theoremD7_fin_of_spectral_cutoff {A : ℝ} {n ell q r : ℕ} (hA : spectralDensityBound r ≤ A)
    (F : Submodule (ZMod 2) (F2Vec (Fin n)) →
      Option (F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2))
    (hrpos : 0 < r) (hq4 : 4 ≤ q) (hrq : r ≤ q) (hn : q+ell ≤ n) (hq : q+1 ≤ ell)
    (hagr : spectralEdgeBound r <
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees F)) :
    ∃ (f : F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2)
      (Q W : Submodule (ZMod 2) (F2Vec (Fin n))),
      Q ≤ W ∧ W ≤ coordSubspace Finset.univ ∧
      finrank (ZMod 2) Q = q ∧ finrank (ZMod 2) W = n-q ∧
      (2 : ℝ)^(-A*(r : ℝ)^2)/2 ≤
        finsetProb (zoomAmbient ell Q W) (TableAgrees F f) := by
  classical
  obtain ⟨f,Q,W,hQW,hWS,hQd,hWd,hdense⟩ :=
    theoremD7_spectral (q := r) hA (Finset.univ : Finset (Fin n)) ell F
      (by simpa using (show r+ell ≤ n by omega)) (by omega) hrpos (by omega)
      (by simpa using (show ell+4 ≤ n by omega)) hagr
  by_contra h
  push Not at h
  simp only [Finset.card_univ,Fintype.card_fin] at h hWd
  let ε : ℝ := (2 : ℝ)^(-A*(r : ℝ)^2)/2
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  let family : Set (Submodule (ZMod 2) (F2Vec (Fin n))) :=
    {L | TableAgrees F f L}
  have hTR : Grassmann.MZ.IsPseudorandomFamilyTR n ell q ε family := by
    intro A B hA hB hAB
    rw [Grassmann.MZ.zoomMeasure,← zoomAmbient_eq_grInterval,avgOn_indicator_eq_finsetProb]
    exact (h f A B hAB (by rw [coordSubspace_univ_eq_top]; exact le_top) hA
      (Nat.eq_sub_of_add_eq hB)).le
  have hsmall := zoomMeasure_le_of_TR hεpos.le (by omega) (by omega) family hTR
    Q W (by omega) (by omega)
  rw [Grassmann.MZ.zoomMeasure,← zoomAmbient_eq_grInterval,avgOn_indicator_eq_finsetProb] at hsmall
  change finsetProb (zoomAmbient ell Q W) (TableAgrees F f) ≤ ε at hsmall
  dsimp [ε] at hsmall
  have hp : (0 : ℝ) < (2 : ℝ)^(-A*(r : ℝ)^2) := by positivity
  linarith

/-- Theorem 3.2 in finite coordinates at spectral cutoff `r`, with edge threshold
`spectralDecodingEdgeBound ell q r`. -/
theorem theorem32_fin_of_spectral_cutoff {A : ℝ} {n ell q r : ℕ} (hA : spectralDensityBound r ≤ A)
    (F : Submodule (ZMod 2) (F2Vec (Fin n)) →
      Option (F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2))
    (hq4 : 4 ≤ q) (hrpos : 0 < r) (hrq : r ≤ q) (hn : q+ell ≤ n) (hq : q+1 ≤ ell)
    (hagr : spectralDecodingEdgeBound ell q r ≤
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees F)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)) ≤
      finsetProb (grAmbient (Finset.univ : Finset (Fin n)) q) (fun Q =>
        ∃ (f : F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2) (W : Submodule (ZMod 2) (F2Vec (Fin n))),
          Q ≤ W ∧ W ≤ coordSubspace Finset.univ ∧
          finrank (ZMod 2) W = n-q ∧
          (2 : ℝ)^(-A*(r : ℝ)^2)/2 ≤
            finsetProb (zoomAmbient ell Q W) (TableAgrees F f)) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    theorem32_of_decoding_at_edge_bound (Finset.univ : Finset (Fin n)) ell q
      ((2 : ℝ)^(-A*(r : ℝ)^2)/2) (spectralEdgeBound r+(2 : ℝ)^(-(ell : ℝ)))
      (by positivity) (by omega) F (by simpa using hn) hq (fun T hT => by
        have hstrict : spectralEdgeBound r <
            finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees T) := by
          have hp : 0 < (2 : ℝ)^(-(ell : ℝ)) := by positivity
          linarith
        simpa only [Finset.card_univ,Fintype.card_fin] using
          theoremD7_fin_of_spectral_cutoff hA T hrpos hq4 hrq hn hq hstrict) (by
        exact hagr)

/-- Theorem 3.2 in an arbitrary ambient subspace `V₀` at spectral cutoff `r`, with edge threshold
`spectralDecodingEdgeBound ell q r` and answerability density `2^{-A r²}/2`. -/
theorem theorem_3_2_answerable_of_spectral_cutoff.{u} {A : ℝ} {r : ℕ}
    (hA : spectralDensityBound r ≤ A)
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell q : ℕ) (η : ℝ) (T : SubTable ι)
    (hq4 : 4 ≤ q) (hrpos : 0 < r) (hrq : r ≤ q) (hn : q+ell ≤ finrank (ZMod 2) V₀) (hq : q+1 ≤ ell)
    (hη : η ≤ (2 : ℝ)^(-A*(r : ℝ)^2)/2)
    (hagr : spectralDecodingEdgeBound ell q r ≤ finsetProb (grEdgeOf V₀ ell) (SubEdgeAgrees T)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)) ≤
      finsetProb (grOf V₀ q) (AnswerableAt ell q η V₀ T) := by
  classical
  have hagr' : spectralDecodingEdgeBound ell q r ≤
      finsetProb (grEdgeOf V₀ ell) (EdgeAgrees (ambientize T)) := by
    refine hagr.trans_eq (finsetProb_congr _ _ _ (fun p _ =>
      (edgeAgrees_ambientize_iff T p).symm))
  have hmain := theorem32Sub_of_fin_model q
    ((2 : ℝ)^(-A*(r : ℝ)^2)/2) (fun ell => spectralDecodingEdgeBound ell q r)
    (fun ell => (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)))
    V₀ ell (fun F hn hq hF => theorem32_fin_of_spectral_cutoff hA F hq4 hrpos hrq hn hq hF)
    (ambientize T) hn hq hagr'
  refine hmain.trans (finsetProb_mono _ _ _ (fun Q hQ hden => ?_))
  obtain ⟨-,hQd⟩ := mem_grOf.mp hQ
  obtain ⟨f,W,hQW,hWV,hWd,hdense⟩ := hden
  refine ⟨hQd,W,hWV,hQW,relCodim_eq_of_finrank (by omega) hWd,f,?_⟩
  rw [zoomProb_grAgrees_eq]
  exact hη.trans hdense

/-- Theorem D.7 in finite coordinates at cutoff `r ≤ q`, with the non-strict edge threshold
`2^{4-r}`. -/
theorem theoremD7_fin_of_cutoff {n ell q r : ℕ}
    (F : Submodule (ZMod 2) (F2Vec (Fin n)) →
      Option (F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2))
    (hrq : r ≤ q) (hn : q+ell ≤ n) (hq : q+1 ≤ ell)
    (hagr : (2 : ℝ)^(4-(r : ℝ)) ≤
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees F)) :
    ∃ (f : F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2)
      (Q W : Submodule (ZMod 2) (F2Vec (Fin n))),
      Q ≤ W ∧ W ≤ coordSubspace Finset.univ ∧
      finrank (ZMod 2) Q = q ∧ finrank (ZMod 2) W = n-q ∧
      (2 : ℝ)^(-513*(r : ℝ)^2)/2 ≤
        finsetProb (zoomAmbient ell Q W) (TableAgrees F f) := by
  exact theoremD7_fin_of_cutoff_gt F hrq hn hq
    ((Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ)<2)
      (by linarith : (3 : ℝ)-(r : ℝ)<4-(r : ℝ))).trans_le hagr)

/-- The edge threshold `2^{5-r}` dominates `2^{3-r} + 3·2^{-q}` when `r ≤ q`. -/
theorem two_rpow_sharp_cutoff_budget {q r : ℕ} (hrq : r ≤ q) :
    (2 : ℝ)^(3-(r : ℝ))+3*(2 : ℝ)^(-(q : ℝ)) ≤ (2 : ℝ)^(5-(r : ℝ)) := by
  have hqR : (r : ℝ) ≤ q := by exact_mod_cast hrq
  have hh : (2 : ℝ)^(-(q : ℝ)) ≤ (2 : ℝ)^(-(r : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e3 : (2 : ℝ)^(3-(r : ℝ))=8*(2 : ℝ)^(-(r : ℝ)) := by
    have he := two_rpow_natSub 3 r
    norm_num at he ⊢
    rw [he]
  have e5 : (2 : ℝ)^(5-(r : ℝ))=32*(2 : ℝ)^(-(r : ℝ)) := by
    have he := two_rpow_natSub 5 r
    norm_num at he ⊢
    rw [he]
  rw [e3,e5]
  have hp : (0 : ℝ) ≤ (2 : ℝ)^(-(r : ℝ)) := by positivity
  linarith


/-! ## Alphabet decoding for the middle game -/

/-- Lemma D.8 at spectral cutoff `r`, refined to zoom dimension `q ≥ r`: an alphabet-valued table
with edge agreement at least `2^{3-r}` has a `q`-dimensional zoom-in on which one symbol has
density at least `2^{-513 r²}/2`. -/
theorem lemmaD8_of_cutoff.{u,v}
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q r : ℕ)
    (σ : Type v) [Fintype σ] [DecidableEq σ]
    (F : Submodule (ZMod 2) (F2Vec ι) → Option σ)
    (hrq : r ≤ q) (hn : q+ell ≤ S.card) (hq : q+1 ≤ ell)
    (hagr : (2 : ℝ)^(3-(r : ℝ)) ≤
      finsetProb (grEdgeAmbient S ell) (fun p => F p.1=F p.2 ∧ F p.1≠none)) :
    ∃ (s : σ) (Q W : Submodule (ZMod 2) (F2Vec ι)),
      Q ≤ W ∧ W ≤ coordSubspace S ∧ Module.finrank (ZMod 2) Q=q ∧
      Module.finrank (ZMod 2) W=S.card-q ∧
      (2 : ℝ)^(-513*(r : ℝ)^2)/2 ≤ finsetProb (zoomAmbient ell Q W) (fun U => F U=some s) := by
  classical
  obtain ⟨s,Q,W,hQW,hWS,hQd,hWd,hdense⟩ :=
    lemmaD8At_of_grExpansionAt (grassmannExpansion_513.{u}) S ell r σ F
      (by omega) (by omega) hagr
  by_contra h
  push Not at h
  let ε : ℝ := (2 : ℝ)^(-513*(r : ℝ)^2)/2
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  have hWle : Module.finrank (ZMod 2) W ≤ S.card := by rw [hWd]; omega
  have hsmall := avgOn_sliceFinset_le_of_refinements hεpos.le
    (by omega : q ≤ ell) (by omega : ell+q ≤ S.card) Q W hWle (by omega) (by omega)
    (fun U => @ite ℝ (F U=some s) (Classical.propDecidable _) 1 0) (by
      intro A B hQA hAB hBW hAd hBd
      have hB : B ≤ coordSubspace S := hBW.trans hWS
      have hh := (h s A B hAB hB hAd hBd).le
      have he : sliceFinset A B ell = zoomAmbient ell A B := by
        ext U
        simp [mem_sliceFinset,mem_zoomAmbient]
      calc
        _ = finsetProb (zoomAmbient ell A B) (fun U => F U=some s) := by
          simpa only [he] using avgOn_indicator_eq_finsetProb (zoomAmbient ell A B) (fun U => F U=some s)
        _ ≤ ε := hh)
  have he : sliceFinset Q W ell = zoomAmbient ell Q W := by
    ext U
    simp [mem_sliceFinset,mem_zoomAmbient]
  have heq : Grassmann.EKL.avgOn (sliceFinset Q W ell)
      (fun U => @ite ℝ (F U=some s) (Classical.propDecidable _) 1 0) =
      finsetProb (zoomAmbient ell Q W) (fun U => F U=some s) := by
    simpa only [he] using avgOn_indicator_eq_finsetProb (zoomAmbient ell Q W) (fun U => F U=some s)
  rw [heq] at hsmall
  dsimp [ε] at hsmall
  have hp : (0 : ℝ) < (2 : ℝ)^(-513*(r : ℝ)^2) := by positivity
  linarith
/-- Theorem 3.3 at alphabet cutoff `r ≤ q`: an alphabet-valued table with non-`none` edge
agreement at least `2^{4-r}` makes a `2^{-q-ℓ²}` fraction of the `q`-dimensional subspaces good,
each extendable to a zoom-in on which one symbol has density at least `2^{-513 r²}/2`. -/
theorem theorem33_of_cutoff.{u,v}
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q r : ℕ)
    (σ : Type v) [Fintype σ] [DecidableEq σ] (F : Submodule (ZMod 2) (F2Vec ι) → Option σ)
    (hrq : r ≤ q) (hn : q+ell ≤ S.card) (hq : q+1 ≤ ell)
    (hagr : (2 : ℝ)^(4-(r : ℝ)) ≤ finsetProb (grEdgeAmbient S ell) (fun p => F p.1=F p.2 ∧ F p.1≠none)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)^2) ≤ finsetProb (grAmbient S q) (fun Q =>
      ∃ (s : σ) (W : Submodule (ZMod 2) (F2Vec ι)), Q ≤ W ∧ W ≤ coordSubspace S ∧
        Module.finrank (ZMod 2) W=S.card-q ∧
        (2 : ℝ)^(-513*(r : ℝ)^2)/2 ≤ finsetProb (zoomAmbient ell Q W) (fun U => F U=some s)) :=
  theorem33_of_decoding S ell q r _ (by positivity) hrq σ F hn hq
    (fun T hT => lemmaD8_of_cutoff S ell q r σ T hrq hn hq hT) hagr

namespace Middle

open Games FourToOne.Outer Probability

/-- The quadratic dimension bound `ℓ ≥ 40 q²` (Condition 3.9's `ℓ₂ ≥ C q₂²` with `C ≥ 40`) leaves
room for the cutoff `q/6 + 7`: `q + 10 + 1026 (q/6 + 7)² < ℓ` once `q ≥ 840`. -/
theorem cutoff_dimension_gap {q ell : ℕ}
    (hq : 840 ≤ q) (hell : (40 : ℝ)*(q : ℝ)^2 ≤ (ell : ℝ)) :
    (q : ℝ)+10+1026*((q/6+7 : ℕ) : ℝ)^2 < (ell : ℝ) := by
  have hqR : (840 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdiv : ((q/6 : ℕ) : ℝ)*6 ≤ (q : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self q 6
  have hr : ((q/6+7 : ℕ) : ℝ) ≤ 7*(q : ℝ)/40 := by push_cast; linarith
  have hr0 : 0 ≤ ((q/6+7 : ℕ) : ℝ) := by positivity
  have hrsq : ((q/6+7 : ℕ) : ℝ)^2 ≤ (7*(q : ℝ)/40)^2 :=
    sq_le_sq₀ hr0 (by positivity) |>.2 hr
  nlinarith [sq_nonneg ((q : ℝ)-840)]

theorem cutoff_edge_budget {q ell : ℕ}
    (hq : 840 ≤ q) (hell : q ≤ ell) :
    (2 : ℝ)^(4-((q/6+7 : ℕ) : ℝ)) ≤
      (2 : ℝ)^(-(q : ℝ)/6) - (2 : ℝ)^(-(ell : ℝ)) := by
  have hdiv : (q : ℝ) < ((q/6 : ℕ) : ℝ)*6+6 := by
    have hh : q < (q/6)*6+6 := by omega
    exact_mod_cast hh
  have hdivle : ((q/6 : ℕ) : ℝ)*6 ≤ (q : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self q 6
  have hqR : (840 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hellR : (q : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell
  have h1 : (2 : ℝ)^(5-((q/6+7 : ℕ) : ℝ)) ≤ (2 : ℝ)^(-(q : ℝ)/6) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h2 : (2 : ℝ)^(-(ell : ℝ)) ≤ (2 : ℝ)^(4-((q/6+7 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h3 : (2 : ℝ)^(5-((q/6+7 : ℕ) : ℝ)) =
      2*(2 : ℝ)^(4-((q/6+7 : ℕ) : ℝ)) := by
    rw [show 5-((q/6+7 : ℕ) : ℝ)=1+(4-((q/6+7 : ℕ) : ℝ)) by ring,
      Real.rpow_add (by norm_num),Real.rpow_one]
  linarith

theorem cutoff_density_margin {q ell : ℕ}
    (hq : 840 ≤ q) (hell : (40 : ℝ)*(q : ℝ)^2 ≤ (ell : ℝ)) :
    (2 : ℝ)^(4-((ell : ℝ)-(q : ℝ))/2) <
      (2 : ℝ)^(-513*((q/6+7 : ℕ) : ℝ)^2)/2 := by
  have hgap := cutoff_dimension_gap hq hell
  have he : (2 : ℝ)^(-513*((q/6+7 : ℕ) : ℝ)^2)/2 =
      (2 : ℝ)^(-513*((q/6+7 : ℕ) : ℝ)^2-1) := by
    rw [Real.rpow_sub (by norm_num),Real.rpow_one]
  rw [he]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

theorem cutoff_remove_zoom_budget {q ell : ℕ}
    (hq : 840 ≤ q) (hell : (40 : ℝ)*(q : ℝ)^2 ≤ (ell : ℝ)) :
    (1 : ℝ)-(ell : ℝ)^2 ≤
      -513*((q/6+7 : ℕ) : ℝ)^2-1-(ell : ℝ)*((q : ℝ)+1) := by
  have hgap := cutoff_dimension_gap hq hell
  have hqR : (840 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hl : (1000 : ℝ) ≤ (ell : ℝ) := by nlinarith
  have hD : 0 ≤ 513*((q/6+7 : ℕ) : ℝ)^2+1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hgap.le (by linarith : 0 ≤ (ell : ℝ))
  have hDmul : 513*((q/6+7 : ℕ) : ℝ)^2+1 ≤
      (ell : ℝ)*(1026*((q/6+7 : ℕ) : ℝ)^2+2) := by nlinarith
  nlinarith

/-- Equation (5.7) of TR26-179 with alphabet cutoff `q₂/6 + 7`, at packet threshold
`2^{-q₂/12}` and for `q₂ ≥ 840`. The zoom dimension and the rank bound are still `q₂` and
`2 q₂ + 1`. -/
theorem prob_goodZoomIn_ge_of_cutoff.{u} {C : ℝ} {V : Type u} [Fintype V] [LinearOrder V]
    (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V}
    (hq₂ : 840 ≤ P.q₂)
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁) (G : BobTable V P.k q₁)
    (hF : SupportedAlice F)
    (E : EdgeChoice H P.k) (A_in : Fin q₁ → F2Vec (VertexIndex V P.k))
    (hVrf : (2 : ℝ) ^ (-(P.q₂ : ℝ) / 12)
      ≤ vrfIn H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G E A_in) :
    (2 : ℝ) ^ (-(P.q₂ : ℝ) - (P.ell₂ : ℝ) ^ 2)
      ≤ finsetProb (grAmbient (tripledOf E).carrier P.q₂) (fun Q =>
          ∃ s : MatAnswer V P.k,
            IsSymm (bilinOfMat s) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat s) ∧
            bilinRank (bilinOfMat s) ≤ 2 * P.q₂ + 1 ∧
            (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2)
              ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ Q)
                  (fun U => F.entry (E, A_in, U) = some s)) := by
  classical
  have hell : (40 : ℝ)*(P.q₂ : ℝ)^2 ≤ (P.ell₂ : ℝ) := by nlinarith [P.hC,P.ell₂_ge,sq_nonneg (P.q₂ : ℝ)]
  have hgap := cutoff_dimension_gap hq₂ hell
  have hq8 : (P.q₂ : ℝ)+8 < (P.ell₂ : ℝ) := by nlinarith [sq_nonneg (((P.q₂/6+7 : ℕ) : ℝ))]
  have hq8' : P.q₂ + 8 < P.ell₂ := by exact_mod_cast hq8
  have hkℓ : P.ell₂ ≤ P.k := by exact_mod_cast Condition39.ell₂_le_k P
  have hcard : (tripledOf E).carrier.card = 3 * P.k := Tripled.card_carrier
  have hqS : P.q₂ + P.ell₂ ≤ (tripledOf E).carrier.card := by rw [hcard]; omega
  have hq1ell : P.q₂ + 1 ≤ P.ell₂ := by omega
  -- Step 1a: the Grassmann equality test (Lemma 5.15 plus `two_rpow_four_sub_le`)
  have h515 := grassmannEqualityTest_ge P hq₁ F G hF E A_in
  have hsq : (2 : ℝ) ^ (-2 * (P.q₂ : ℝ) / 12)
      ≤ vrfIn H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G E A_in ^ 2 := by
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.q₂ : ℝ) / 12) := by positivity
    have : (2 : ℝ) ^ (-(P.q₂ : ℝ) / 12) * (2 : ℝ) ^ (-(P.q₂ : ℝ) / 12)
        = (2 : ℝ) ^ (-2 * (P.q₂ : ℝ) / 12) := by
      rw [← Real.rpow_add (by norm_num)]
      ring_nf
    rw [← this, sq]
    exact mul_le_mul hVrf hVrf hnn (le_trans hnn hVrf)
  have htest : (2 : ℝ) ^ ((4 : ℝ) - ((P.q₂/6+7 : ℕ) : ℝ))
      ≤ finsetProb (grEdgeAmbient (tripledOf E).carrier P.ell₂)
          (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
            F.entry (E, A_in, p.1) ≠ none) := by
    have hnum := cutoff_edge_budget hq₂ (by exact_mod_cast P.q₂_le_ell₂)
    have he : -2*(P.q₂ : ℝ)/12 = -(P.q₂ : ℝ)/6 := by ring
    rw [he] at hsq
    linarith
  -- Step 1b: Theorem 3.3
  have h33 := theorem33_of_cutoff (tripledOf E).carrier P.ell₂ P.q₂ (P.q₂/6+7) (MatAnswer V P.k)
    (fun U => F.entry (E,A_in,U)) (by omega) hqS hq1ell htest
  refine le_trans h33 (finsetProb_mono _ _ _ ?_)
  rintro Q hQ ⟨s, W, hQW, hWS, hWrk, hagree⟩
  have hQrk := (mem_grAmbient.1 hQ).2
  refine ⟨s,goodForm_of_dense_zoom P F hF E A_in Q W s _ (by omega)
    hQW hWS hQrk hWrk hagree (cutoff_density_margin hq₂ hell) ?_⟩
  have he : (2 : ℝ)^(-513*((P.q₂/6+7 : ℕ) : ℝ)^2)/2 =
      (2 : ℝ)^(-513*((P.q₂/6+7 : ℕ) : ℝ)^2-1) := by
    rw [Real.rpow_sub (by norm_num),Real.rpow_one]
  rw [he,← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith [cutoff_remove_zoom_budget hq₂ hell])


/-- Equation (5.10) of TR26-179 with alphabet cutoff `q₂/6 + 7`, at threshold `2^{1-q₂/12}`. -/
theorem prob_goodForms_nonempty_ge_of_cutoff.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6*P.ell₁*4^P.ell₁) {H : Hypergraph3 V}
    (hq₂ : 840 ≤ P.q₂) [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable H P.k q₁) (G : BobTable V P.k q₁) (hF : SupportedAlice F)
    (hVrf : (2 : ℝ)^(1-(P.q₂ : ℝ)/12) ≤
      vrfProb (ℓ₂ := P.ell₂) (q₂ := P.q₂) (hβ := betaNN_le_one P) F G) :
    (4 : ℝ)^(-(P.ell₂ : ℝ)^2)*(2 : ℝ)^(-(P.q₂ : ℝ)/12) ≤
      midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
        (fun w => (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          F w.1 w.2.1 w.2.2.1).Nonempty) := by
  refine prob_goodForms_nonempty_ge_of_cond P F G _ (by positivity) ?_ ?_
  · intro E A_in h
    exact prob_goodForms_nonempty_cond_ge_of_goodZoom P hq₁ F E A_in
      (midProb_ne_zero_of_midCond_pos (lt_of_lt_of_le (by positivity) h))
      (prob_goodZoomIn_ge_of_cutoff P hq₁ hq₂ F G hF E A_in h)
  · rw [show (1 : ℝ)-(P.q₂ : ℝ)/12 = 1+(-(P.q₂ : ℝ)/12) by ring,
      Real.rpow_add (by norm_num),Real.rpow_one] at hVrf
    exact hVrf

/-- Pruning at `2^{1-q/12}` costs at most `2^{-q/16}` when `q ≥ 840`. -/
theorem two_mul_prune_le_sixteenth {q : ℕ} (hq : 840 ≤ q) :
    2*(2 : ℝ)^(1-(q : ℝ)/12) ≤ (2 : ℝ)^(-(q : ℝ)/16) := by
  have hqR : (840 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have he : 2*(2 : ℝ)^(1-(q : ℝ)/12) = (2 : ℝ)^(2-(q : ℝ)/12) := by
    rw [show (2 : ℝ)-(q : ℝ)/12=1+(1-(q : ℝ)/12) by ring,
      Real.rpow_add (by norm_num),Real.rpow_one]
  rw [he]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- `Game2a` soundness with alphabet cutoff `q₂/6 + 7`: for `q₂ ≥ 840`, if in every
`4^r`-colouring of `H` at least an `ε` fraction of edges are monochromatic, then
`val(Game2a[H, k, ℓ₂, q₁, q₂, β]) ≤ 2^{-q₂/16}`. -/
theorem value_game2a_le_sixteenth.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6*P.ell₁*4^P.ell₁) {H : Hypergraph3 V}
    (hq₂ : 840 ≤ P.q₂) [Nonempty (EdgeChoice H P.k)]
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game2a H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)).value ≤
      (2 : ℝ)^(-(P.q₂ : ℝ)/16) := by
  classical
  have hqℓ : P.q₂ ≤ P.ell₂ := by exact_mod_cast P.q₂_le_ell₂
  refine value_game2a_le_of_forall_supported_tables hqℓ fun F G hFsup => ?_
  by_contra hcon
  rw [not_le] at hcon
  let η : ℝ := (2 : ℝ)^(1-(P.q₂ : ℝ)/12)
  have hηpos : 0 < η := by dsimp [η]; positivity
  let F' := pruneTable H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G η
  have h518 := vrfProb_pruneTable_ge (ℓ₂ := P.ell₂) (q₂ := P.q₂) (hβ := betaNN_le_one P) F G hηpos.le
  have hnum := two_mul_prune_le_sixteenth hq₂
  have hF'val : η ≤ vrfProb (ℓ₂ := P.ell₂) (q₂ := P.q₂) (hβ := betaNN_le_one P) F' G := by
    dsimp [F']
    linarith
  have hF'sup : SupportedAlice F' := supportedAlice_pruneTable F G η hFsup
  have h510 := prob_goodForms_nonempty_ge_of_cutoff P hq₁ hq₂ F' G hF'sup hF'val
  have hprune : (2 : ℝ)^(1-(P.q₂ : ℝ)/3) ≤ η :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have hqnn : (0 : ℝ) ≤ (P.q₂ : ℝ) := Nat.cast_nonneg _
      linarith)
  have hgood : (4 : ℝ)^(-(P.ell₂ : ℝ)^2)*(2 : ℝ)^(-(P.q₂ : ℝ)/3) ≤
      (4 : ℝ)^(-(P.ell₂ : ℝ)^2)*(2 : ℝ)^(-(P.q₂ : ℝ)/12) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have hqnn : (0 : ℝ) ≤ (P.q₂ : ℝ) := Nat.cast_nonneg _
      linarith)
  have hgt := value_game1b_gt_of_prob_goodForms P F' G
    (fun y hy => hprune.trans (vrfQ_pruneTable_ge F G y hy)) (hgood.trans h510)
  have h425 := value_game1b_le P hq₁ (H := H) hHne hH
  linarith

end Middle

/-- Theorem 3.2 in finite coordinates at cutoff `r ≤ q`, with edge threshold
`2^{3-r} + 3·2^{-q}` (the strict D.7 margin plus the nil-out loss). -/
theorem theorem32_fin_of_sharp_cutoff {n ell q r : ℕ}
    (F : Submodule (ZMod 2) (F2Vec (Fin n)) →
      Option (F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2))
    (hqpos : 0 < q) (hrq : r ≤ q) (hn : q+ell ≤ n) (hq : q+1 ≤ ell)
    (hagr : ((2 : ℝ)^(3-(r : ℝ))+3*(2 : ℝ)^(-(q : ℝ))) ≤
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees F)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)) ≤
      finsetProb (grAmbient (Finset.univ : Finset (Fin n)) q) (fun Q =>
        ∃ (f : F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2) (W : Submodule (ZMod 2) (F2Vec (Fin n))),
          Q ≤ W ∧ W ≤ coordSubspace Finset.univ ∧
          finrank (ZMod 2) W = n-q ∧
          (2 : ℝ)^(-513*(r : ℝ)^2)/2 ≤
            finsetProb (zoomAmbient ell Q W) (TableAgrees F f)) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    theorem32_of_decoding_at_edge_bound (Finset.univ : Finset (Fin n)) ell q
      ((2 : ℝ)^(-513*(r : ℝ)^2)/2) ((2 : ℝ)^(3-(r : ℝ))+(2 : ℝ)^(-(q : ℝ)))
      (by positivity) hqpos F (by simpa using hn) hq (fun T hT => by
        have hstrict : (2 : ℝ)^(3-(r : ℝ)) <
            finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees T) := by
          have hp : 0 < (2 : ℝ)^(-(q : ℝ)) := by positivity
          linarith
        simpa only [Finset.card_univ,Fintype.card_fin] using
          theoremD7_fin_of_cutoff_gt T hrq hn hq hstrict) (by
        have hnil := nilOut_vertex_bound_le (ell := ell) (q := q) (by omega)
        calc
          _ ≤ (2 : ℝ)^(3-(r : ℝ))+3*(2 : ℝ)^(-(q : ℝ)) := by
            linarith only [hnil]
          _ ≤ _ := hagr)

/-- Theorem 3.2 in an arbitrary ambient subspace `V₀` at cutoff `r ≤ q`, with edge threshold
`2^{3-r} + 3·2^{-q}` and answerability density `2^{-513 r²}/2`. -/
theorem theorem_3_2_answerable_of_sharp_cutoff.{u}
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell q r : ℕ) (η : ℝ) (T : SubTable ι)
    (hqpos : 0 < q) (hrq : r ≤ q) (hn : q+ell ≤ finrank (ZMod 2) V₀) (hq : q+1 ≤ ell)
    (hη : η ≤ (2 : ℝ)^(-513*(r : ℝ)^2)/2)
    (hagr : ((2 : ℝ)^(3-(r : ℝ))+3*(2 : ℝ)^(-(q : ℝ))) ≤ finsetProb (grEdgeOf V₀ ell) (SubEdgeAgrees T)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)) ≤
      finsetProb (grOf V₀ q) (AnswerableAt ell q η V₀ T) := by
  classical
  have hagr' : ((2 : ℝ)^(3-(r : ℝ))+3*(2 : ℝ)^(-(q : ℝ))) ≤
      finsetProb (grEdgeOf V₀ ell) (EdgeAgrees (ambientize T)) := by
    refine hagr.trans_eq (finsetProb_congr _ _ _ (fun p _ =>
      (edgeAgrees_ambientize_iff T p).symm))
  have hmain := theorem32Sub_of_fin_model q
    ((2 : ℝ)^(-513*(r : ℝ)^2)/2) (fun _ => (2 : ℝ)^(3-(r : ℝ))+3*(2 : ℝ)^(-(q : ℝ)))
    (fun ell => (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)))
    V₀ ell (fun F hn hq hF => theorem32_fin_of_sharp_cutoff F hqpos hrq hn hq hF)
    (ambientize T) hn hq hagr'
  refine hmain.trans (finsetProb_mono _ _ _ (fun Q hQ hden => ?_))
  obtain ⟨-,hQd⟩ := mem_grOf.mp hQ
  obtain ⟨f,W,hQW,hWV,hWd,hdense⟩ := hden
  refine ⟨hQd,W,hWV,hQW,relCodim_eq_of_finrank (by omega) hWd,f,?_⟩
  rw [zoomProb_grAgrees_eq]
  exact hη.trans hdense

/-- Theorem 3.2 in finite coordinates at cutoff `r ≤ q`, with edge threshold `2^{5-r}`. -/
theorem theorem32_fin_of_cutoff {n ell q r : ℕ}
    (F : Submodule (ZMod 2) (F2Vec (Fin n)) →
      Option (F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2))
    (hrq : r ≤ q) (hn : q+ell ≤ n) (hq : q+1 ≤ ell)
    (hagr : (2 : ℝ)^(5-(r : ℝ)) ≤
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees F)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)) ≤
      finsetProb (grAmbient (Finset.univ : Finset (Fin n)) q) (fun Q =>
        ∃ (f : F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2) (W : Submodule (ZMod 2) (F2Vec (Fin n))),
          Q ≤ W ∧ W ≤ coordSubspace Finset.univ ∧
          finrank (ZMod 2) W = n-q ∧
          (2 : ℝ)^(-513*(r : ℝ)^2)/2 ≤
            finsetProb (zoomAmbient ell Q W) (TableAgrees F f)) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    theorem32_of_decoding (Finset.univ : Finset (Fin n)) ell q r
      ((2 : ℝ)^(-513*(r : ℝ)^2)/2) (by positivity) hrq F
      (by simpa using hn) hq (fun T hT => by
        simpa only [Finset.card_univ,Fintype.card_fin] using theoremD7_fin_of_cutoff T hrq hn hq hT) hagr

/-- Theorem 3.2 in an arbitrary ambient subspace `V₀` at cutoff `r ≤ q`, with edge threshold
`2^{5-r}` and answerability density `2^{-513 r²}/2`. -/
theorem theorem_3_2_answerable_of_cutoff.{u}
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell q r : ℕ) (η : ℝ) (T : SubTable ι)
    (hrq : r ≤ q) (hn : q+ell ≤ finrank (ZMod 2) V₀) (hq : q+1 ≤ ell)
    (hη : η ≤ (2 : ℝ)^(-513*(r : ℝ)^2)/2)
    (hagr : (2 : ℝ)^(5-(r : ℝ)) ≤ finsetProb (grEdgeOf V₀ ell) (SubEdgeAgrees T)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)) ≤
      finsetProb (grOf V₀ q) (AnswerableAt ell q η V₀ T) := by
  classical
  have hagr' : (2 : ℝ)^(5-(r : ℝ)) ≤
      finsetProb (grEdgeOf V₀ ell) (EdgeAgrees (ambientize T)) := by
    refine hagr.trans_eq (finsetProb_congr _ _ _ (fun p _ =>
      (edgeAgrees_ambientize_iff T p).symm))
  have hmain := theorem32Sub_of_fin_model q
    ((2 : ℝ)^(-513*(r : ℝ)^2)/2) (fun _ => (2 : ℝ)^(5-(r : ℝ)))
    (fun ell => (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)))
    V₀ ell (fun F hn hq hF => theorem32_fin_of_cutoff F hrq hn hq hF)
    (ambientize T) hn hq hagr'
  refine hmain.trans (finsetProb_mono _ _ _ (fun Q hQ hden => ?_))
  obtain ⟨-,hQd⟩ := mem_grOf.mp hQ
  obtain ⟨f,W,hQW,hWV,hWd,hdense⟩ := hden
  refine ⟨hQd,W,hWV,hQW,relCodim_eq_of_finrank (by omega) hWd,f,?_⟩
  rw [zoomProb_grAgrees_eq]
  exact hη.trans hdense

namespace DecodingCutoff

/-- The weighted cutoff-one density `2^{-10}/2` is at least `exp(-q³)` for `q ≥ 2`. -/
theorem weighted_one_density {q : ℕ} (hq : 2 ≤ q) :
    Real.exp (-(q : ℝ)^3) ≤ (2 : ℝ)^(-(10 : ℝ))/2 := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hc := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hqR 3
  have hl : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have he : (2 : ℝ)^(-(10 : ℝ))/2 =
      Real.exp (Real.log 2*(-(10 : ℝ))-Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2),
      Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<2)]
  rw [he]
  exact Real.exp_le_exp.mpr (by nlinarith only [hc,hl])

/-- For `ℓ ≥ 16`, `weightedOneDecodingEdgeBound ℓ q ≤ (9/10)² - 2^{-ℓ}`. -/
theorem weighted_one_edge_budget {ell q : ℕ} (hell : 16 ≤ ell) :
    weightedOneDecodingEdgeBound ell q ≤
      (9/10 : ℝ)^2-(2 : ℝ)^(-(ell : ℝ)) := by
  have he : (2 : ℝ)^(-(ell : ℝ)) ≤ (2 : ℝ)^(-(16 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h : (16 : ℝ) ≤ ell := by exact_mod_cast hell
      linarith)
  have hnil : (2 : ℝ)^(-((ell+q^2 : ℕ) : ℝ)) ≤ (2 : ℝ)^(-(ell : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (ell : ℝ) ≤ ((ell+q^2 : ℕ) : ℝ) := by
      exact_mod_cast (show ell ≤ ell+q^2 by omega)
    linarith
  unfold weightedOneDecodingEdgeBound
  norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at he hnil ⊢
  linarith only [he,hnil]

/-- The cutoff-one density `2^{-89}/2` from the degree-one moment estimate is at least
`exp(-q³)` for `q ≥ 4`. -/
theorem fixed_one_density_89 {q : ℕ} (hq : 4 ≤ q) :
    Real.exp (-(q : ℝ)^3) ≤ (2 : ℝ)^(-89*(1 : ℝ)^2)/2 := by
  have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hc : (64 : ℝ) ≤ (q : ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg ((q : ℝ)-4)) (show 0 ≤ (q : ℝ)+8 by linarith)]
  have hl : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  rw [show Real.exp (Real.log 2*(-89*(1 : ℝ)^2))/2 =
    Real.exp (Real.log 2*(-89*(1 : ℝ)^2)-Real.log 2) by
      rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<2)]]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- At cutoff one, `spectralDecodingEdgeBound ℓ q 1 ≤ (4/5)² - 2^{-ℓ}` for `ℓ ≥ 8` and every
`q`. -/
theorem fixed_one_nilOut_edge_budget {q ell : ℕ} (hell : 8 ≤ ell) :
    spectralDecodingEdgeBound ell q 1 ≤
      (4/5 : ℝ)^2-(2 : ℝ)^(-(ell : ℝ)) := by
  have hlR : (8 : ℝ) ≤ ell := by exact_mod_cast hell
  have he : (2 : ℝ)^(-(ell : ℝ)) ≤ (2 : ℝ)^(-(8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hnil : (2 : ℝ)^(-((ell+q^2 : ℕ) : ℝ)) ≤ (2 : ℝ)^(-(ell : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (ell : ℝ) ≤ ((ell+q^2 : ℕ) : ℝ) := by
      exact_mod_cast (show ell ≤ ell+q^2 by omega)
    linarith
  unfold spectralDecodingEdgeBound
  norm_num [spectralEdgeBound, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at he hnil ⊢
  linarith only [he, hnil]

theorem fixed_one_four_edge_budget {q ell : ℕ} (hq : 4 ≤ q) (hell : 8 ≤ ell) :
    spectralEdgeBound 1+3*(2 : ℝ)^(-(q : ℝ)) ≤
      (9/10 : ℝ)^2-(2 : ℝ)^(-(ell : ℝ)) := by
  have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hlR : (8 : ℝ) ≤ ell := by exact_mod_cast hell
  have hqbound : (2 : ℝ)^(-(q : ℝ)) ≤ (2 : ℝ)^(-(4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlbound : (2 : ℝ)^(-(ell : ℝ)) ≤ (2 : ℝ)^(-(8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  norm_num [spectralEdgeBound, Real.rpow_neg (by norm_num : (0 : ℝ)≤2)] at hqbound hlbound ⊢
  linarith

/-- The cutoff-one density `2^{-153}/2` is at least `exp(-q³)` for
`q ≥ 5`. -/
theorem fixed_one_density_153 {q : ℕ} (hq : 5 ≤ q) :
    Real.exp (-(q : ℝ)^3) ≤ (2 : ℝ)^(-153*(1 : ℝ)^2)/2 := by
  have hqR : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hc : (125 : ℝ) ≤ (q : ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg ((q : ℝ)-5)) (show 0 ≤ (q : ℝ)+10 by linarith)]
  have hl : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  rw [show Real.exp (Real.log 2*(-153*(1 : ℝ)^2))/2 =
    Real.exp (Real.log 2*(-153*(1 : ℝ)^2)-Real.log 2) by
      rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<2)]]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem fixed_one_small_edge_budget {q ell : ℕ} (hq : 5 ≤ q) (hell : 8 ≤ ell) :
    spectralEdgeBound 1+3*(2 : ℝ)^(-(q : ℝ)) ≤
      (5/6 : ℝ)^2-(2 : ℝ)^(-(ell : ℝ)) := by
  have hqR : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hlR : (8 : ℝ) ≤ ell := by exact_mod_cast hell
  have hqbound : (2 : ℝ)^(-(q : ℝ)) ≤ (2 : ℝ)^(-(5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlbound : (2 : ℝ)^(-(ell : ℝ)) ≤ (2 : ℝ)^(-(8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  norm_num [spectralEdgeBound, Real.rpow_neg (by norm_num : (0 : ℝ)≤2)] at hqbound hlbound ⊢
  linarith

/-- At cutoff one, the density `2^{-513}/2` is at least `exp(-q³)` for `q ≥ 8`. -/
theorem fixed_one_threshold_le {q : ℕ} (hq : 8 ≤ q) :
    Real.exp (-(q : ℝ)^3) ≤ (2 : ℝ)^(-513*(1 : ℝ)^2)/2 := by
  have hqR : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hc : (512 : ℝ) ≤ (q : ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg ((q : ℝ)-8)) (show 0 ≤ (q : ℝ)+16 by linarith)]
  have hl : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  rw [show Real.exp (Real.log 2*(-513*(1 : ℝ)^2))/2 =
    Real.exp (Real.log 2*(-513*(1 : ℝ)^2)-Real.log 2) by
      rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<2)]]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem fixed_one_edge_budget {q ell : ℕ} (hq : 8 ≤ q) (hell : 16 ≤ ell) :
    spectralEdgeBound 1+3*(2 : ℝ)^(-(q : ℝ)) ≤
      (79/100 : ℝ)^2-(2 : ℝ)^(-(ell : ℝ)) := by
  have hqR : (8 : ℝ) ≤ q := by exact_mod_cast hq
  have hlR : (16 : ℝ) ≤ ell := by exact_mod_cast hell
  have hqbound : (2 : ℝ)^(-(q : ℝ)) ≤ (2 : ℝ)^(-(8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlbound : (2 : ℝ)^(-(ell : ℝ)) ≤ (2 : ℝ)^(-(8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  norm_num [spectralEdgeBound, Real.rpow_neg (by norm_num : (0 : ℝ)≤2)] at hqbound hlbound ⊢
  linarith

/-- At cutoff two, the density `2^{-513·4}/2` is at least `exp(-q³)` for `q ≥ 12`. -/
theorem fixed_two_threshold_le {q : ℕ} (hq : 12 ≤ q) :
    Real.exp (-(q : ℝ)^3) ≤ (2 : ℝ)^(-513*(2 : ℝ)^2)/2 := by
  have hqR : (12 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hc : (1728 : ℝ) ≤ (q : ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg ((q : ℝ)-12)) (show 0 ≤ (q : ℝ)+24 by linarith)]
  have hl : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  rw [show Real.exp (Real.log 2*(-513*(2 : ℝ)^2))/2 =
    Real.exp (Real.log 2*(-513*(2 : ℝ)^2)-Real.log 2) by
      rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<2)]]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem fixed_two_edge_budget {q ell : ℕ} (hq : 12 ≤ q) (hell : 16 ≤ ell) :
    spectralEdgeBound 2+3*(2 : ℝ)^(-(q : ℝ)) ≤
      (3/5 : ℝ)^2-(2 : ℝ)^(-(ell : ℝ)) := by
  have hqR : (12 : ℝ) ≤ q := by exact_mod_cast hq
  have hlR : (16 : ℝ) ≤ ell := by exact_mod_cast hell
  have hqbound : (2 : ℝ)^(-(q : ℝ)) ≤ (2 : ℝ)^(-(12 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlbound : (2 : ℝ)^(-(ell : ℝ)) ≤ (2 : ℝ)^(-(12 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  norm_num [spectralEdgeBound, Real.rpow_neg (by norm_num : (0 : ℝ)≤2)] at hqbound hlbound ⊢
  linarith

/-- At cutoff five, the density `2^{-513·25}/2` is at least `exp(-q³)` for `q ≥ 21`. -/
theorem fixed_five_threshold_le {q : ℕ} (hq : 21 ≤ q) :
    Real.exp (-(q : ℝ)^3) ≤ (2 : ℝ)^(-513*(5 : ℝ)^2)/2 := by
  have hqR : (21 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hc : (9261 : ℝ) ≤ (q : ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg ((q : ℝ)-21)) (show 0 ≤ (q : ℝ)+42 by linarith)]
  have hl : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  rw [show Real.exp (Real.log 2*(-513*(5 : ℝ)^2))/2 =
    Real.exp (Real.log 2*(-513*(5 : ℝ)^2)-Real.log 2) by
      rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<2)]]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem fixed_five_edge_budget {q ell : ℕ} (hq : 21 ≤ q) (hell : 16 ≤ ell) :
    (2 : ℝ)^(3-(5 : ℝ))+3*(2 : ℝ)^(-(q : ℝ)) ≤
      (129/256 : ℝ)^2-(2 : ℝ)^(-(ell : ℝ)) := by
  have hqR : (21 : ℝ) ≤ q := by exact_mod_cast hq
  have hlR : (16 : ℝ) ≤ ell := by exact_mod_cast hell
  have hqbound : (2 : ℝ)^(-(q : ℝ)) ≤ (2 : ℝ)^(-(16 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlbound : (2 : ℝ)^(-(ell : ℝ)) ≤ (2 : ℝ)^(-(16 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  norm_num [Real.rpow_neg (by norm_num : (0 : ℝ)≤2)] at hqbound hlbound ⊢
  linarith

/-- At cutoff seven, the density `2^{-513·49}/2` is at least `exp(-q³)` for `q ≥ 26`. -/
theorem fixed_seven_threshold_le {q : ℕ} (hq : 26 ≤ q) :
    Real.exp (-(q : ℝ)^3) ≤ (2 : ℝ)^(-513*(7 : ℝ)^2)/2 := by
  have hqR : (26 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hcube : (17576 : ℝ) ≤ (q : ℝ)^3 := by
    nlinarith [sq_nonneg ((q : ℝ)-26),mul_nonneg (sq_nonneg ((q : ℝ)-26)) (show 0 ≤ (q : ℝ)+52 by linarith)]
  have hlog : Real.log 2 ≤ (694/1000 : ℝ) := by linarith [Real.log_two_lt_d9]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  rw [show Real.exp (Real.log 2*(-513*(7 : ℝ)^2))/2 =
    Real.exp (Real.log 2*(-513*(7 : ℝ)^2)-Real.log 2) by
      rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<2)]]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem fixed_seven_edge_budget {ell : ℕ} (hell : 16 ≤ ell) :
    (2 : ℝ)^(5-(7 : ℝ)) ≤ (129/256 : ℝ)^2-(2 : ℝ)^(-(ell : ℝ)) := by
  have he : (2 : ℝ)^(-(ell : ℝ)) ≤ (2 : ℝ)^(-(16 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast neg_le_neg (show (16 : ℝ) ≤ ell by exact_mod_cast hell))
  norm_num [Real.rpow_neg (by norm_num : (0 : ℝ)≤2)] at he ⊢
  linarith

/-- At cutoff `⌊q/20⌋ + 11`, the density `2^{-513 r²}/2` is at least Definition 6.47's threshold
`exp(-q³)` for `q ≥ 40`. -/
theorem threshold_le {q : ℕ} (hq : 40 ≤ q) :
    Real.exp (-((q : ℝ)^3)) ≤
      (2 : ℝ)^(-513*((q/20+11 : ℕ) : ℝ)^2)/2 := by
  have hqR : (40 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdiv : 20*((q/20 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.mul_div_le q 20
  have hr : ((q/20+11 : ℕ) : ℝ) ≤ (13/40 : ℝ)*(q : ℝ) := by
    push_cast
    linarith
  have hrsq : ((q/20+11 : ℕ) : ℝ)^2 ≤ (169/1600 : ℝ)*(q : ℝ)^2 := by
    nlinarith [sq_nonneg (((q/20+11 : ℕ) : ℝ)-(13/40 : ℝ)*(q : ℝ))]
  have hlog : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hcubic : 40*(q : ℝ)^2 ≤ (q : ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (q : ℝ)) (sub_nonneg.mpr hqR)]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  rw [show Real.exp (Real.log 2 * (-513*((q/20+11 : ℕ) : ℝ)^2))/2 =
      Real.exp (Real.log 2 * (-513*((q/20+11 : ℕ) : ℝ)^2)-Real.log 2) by
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<2)]]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hlog
    (show 0 ≤ 513*((q/20+11 : ℕ) : ℝ)^2+1 by positivity)]

/-- The cutoff `⌊q/20⌋ + 11` is at most the zoom dimension `q` when `q ≥ 40`. -/
theorem le_zoom {q : ℕ} (hq : 40 ≤ q) : q/20+11 ≤ q := by
  have hdiv := Nat.mul_div_le q 20
  omega

/-- The squared packet verification threshold `(2^{-q/40-2})² - 2^{-ℓ}` dominates the edge
threshold `2^{5-r}` at cutoff `r = ⌊q/20⌋ + 11`. -/
theorem edge_budget {q ell : ℕ} (hq : 40 ≤ q) (hℓ : q ≤ ell) :
    (2 : ℝ)^(5-((q/20+11 : ℕ) : ℝ)) ≤
      ((2 : ℝ)^(-(q : ℝ)/40-2))^2-(2 : ℝ)^(-(ell : ℝ)) := by
  have hdiv : (q : ℝ) < 20*(((q/20 : ℕ) : ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ q (by norm_num : 0<20)
  have hrqR : ((q/20+11 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_zoom hq
  have hℓR : (q : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hℓ
  have hsquare : (2 : ℝ)^(6-((q/20+11 : ℕ) : ℝ)) ≤
      ((2 : ℝ)^(-(q : ℝ)/40-2))^2 := by
    rw [sq,← Real.rpow_add (by norm_num : (0 : ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have herr : (2 : ℝ)^(-(ell : ℝ)) ≤ (2 : ℝ)^(5-((q/20+11 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hdouble : (2 : ℝ)^(6-((q/20+11 : ℕ) : ℝ)) =
      2*(2 : ℝ)^(5-((q/20+11 : ℕ) : ℝ)) := by
    rw [show (6-((q/20+11 : ℕ) : ℝ)) =
      1+(5-((q/20+11 : ℕ) : ℝ)) by ring,Real.rpow_add (by norm_num),Real.rpow_one]
  rw [hdouble] at hsquare
  linarith


end DecodingCutoff

end
end Hardness.FourToOne
