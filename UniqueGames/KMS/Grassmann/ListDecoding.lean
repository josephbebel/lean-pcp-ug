import UniqueGames.DKKMS.AgreementTest.Assignment
import Grassmann.Counting.Containment
import Mathlib.Algebra.Order.Chebyshev

/-!
# KMS Theorem 2.6: conditional Grassmann list decoding

Theorem 2.6 of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann
Graphs*: if every `ell`-space `L` carries a list `F[L]` of at most `j` linear functions and `Q` is
a fixed `q`-space, then at most `jC / (C² - j·2^{-(ell-q)})` global linear functions `g` satisfy
`Pr[g|_L ∈ F[L] | Q ⊆ L] ≥ C` (`listDecoded_card_le`), and at most `8j/C` once
`j·2^{-(ell-q)} ≤ C²/8` (`listDecoded_card_le_eight_mul`).

The proof is the bipartite incidence count of the paper's Appendix C.2: global functions on the
left, list entries `(L, σ)` above `Q` on the right (`weightedIncidenceCard_le`).  The
single-label case without conditioning on `Q` is
`UniqueGames.DKKMS.ListDecoding.AgreementListMoment`; here the list entry stays explicit.
-/

noncomputable section

namespace UniqueGames.KMS

open scoped BigOperators
open Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-! ## The paper's list-valued assignment and conditional agreement -/

/-- A list-valued assignment to the `ell`-dimensional Grassmannian. -/
def ListAssignment (ell : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V] : Type u :=
  ∀ L : GrVertex ell V, Finset (Grassmann.LocalFun (L : Submodule F2 V))

variable {ell q : ℕ}

open Grassmann Boolean
open Classical in
/-- The conditional probability that a global function appears in the local list,
conditioned on the sampled `ell`-space containing `Q`. -/
def conditionalListAgreement [Finite V]
    (F : ListAssignment ell V) (Q : GrVertex q V) (g : V →ₗ[F2] F2) : ℝ :=
  Probability.avgOn (Grassmann.zoom ell (Q : Submodule F2 V) ⊤) (fun L =>
    if Grassmann.globalRes g (L : Submodule F2 V) ∈ F L then (1 : ℝ) else 0)

open Grassmann Boolean
open Classical in
/-- The finite list of global functions meeting the paper's conditional agreement threshold. -/
def listDecoded [Finite V]
    (F : ListAssignment ell V) (Q : GrVertex q V) (C : ℝ) :
    Finset (V →ₗ[F2] F2) :=
  let _ : Fintype (V →ₗ[F2] F2) := Fintype.ofFinite _
  Finset.univ.filter fun g => C ≤ conditionalListAgreement F Q g

/-! ## The weighted incidence count -/

open Boolean Grassmann
open Classical in
/--
The weighted bipartite incidence bound behind Theorem 2.6.  The paper removes edges so that every
left vertex has the same degree; here edges carry weights in `[0, 1]` instead.  If each left
vertex in `T` has total weight `C*N`, the right side `R` has at most `j*N` vertices, and any two
distinct left vertices share at most `d*N` right-side weight, then `|T| ≤ j*C/(C^2-j*d)`
(given `j*d < C^2`).
-/
theorem weightedIncidenceCard_le
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (R : Finset β) (w : α → β → ℝ)
    {C d j N : ℝ}
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hN : 0 < N)
    (hw0 : ∀ a r, 0 ≤ w a r) (hw1 : ∀ a r, w a r ≤ 1)
    (hleft : ∀ a ∈ T, ∑ r ∈ R, w a r = C * N)
    (hR : (R.card : ℝ) ≤ j * N)
    (hpair : ∀ a ∈ T, ∀ b ∈ T.erase a,
      ∑ r ∈ R, w a r * w b r ≤ d * N)
    (hden : j * d < C ^ 2) :
    (T.card : ℝ) ≤ j * C / (C ^ 2 - j * d) := by
  let m : ℝ := T.card
  let D : β → ℝ := fun r => ∑ a ∈ T, w a r
  have hj : 0 ≤ j := by
    have hcard : 0 ≤ (R.card : ℝ) := by positivity
    nlinarith
  have hR0 : 0 ≤ j * N := mul_nonneg hj hN.le
  have hE : (∑ a ∈ T, ∑ r ∈ R, w a r) = m * (C * N) := by
    calc
      (∑ a ∈ T, ∑ r ∈ R, w a r) = ∑ a ∈ T, C * N :=
        Finset.sum_congr rfl (fun a ha => hleft a ha)
      _ = m * (C * N) := by
        simp [m, Finset.sum_const, nsmul_eq_mul]
  have hcomm : (∑ a ∈ T, ∑ r ∈ R, w a r) = ∑ r ∈ R, D r := by
    simp only [D]
    rw [Finset.sum_comm]
  have hcs : (∑ r ∈ R, D r) ^ 2 ≤
      (R.card : ℝ) * ∑ r ∈ R, D r ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsq : ∑ r ∈ R, D r ^ 2 =
      ∑ a ∈ T, ∑ b ∈ T, ∑ r ∈ R, w a r * w b r := by
    calc
      ∑ r ∈ R, D r ^ 2 =
          ∑ r ∈ R, (∑ a ∈ T, w a r) * (∑ b ∈ T, w b r) := by
            apply Finset.sum_congr rfl
            intro r hr
            change (∑ a ∈ T, w a r) ^ 2 =
              (∑ a ∈ T, w a r) * (∑ b ∈ T, w b r)
            ring
      _ = ∑ r ∈ R, ∑ a ∈ T, ∑ b ∈ T, w a r * w b r := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_mul_sum]
      _ = ∑ a ∈ T, ∑ b ∈ T, ∑ r ∈ R, w a r * w b r := by
            calc
              (∑ r ∈ R, ∑ a ∈ T, ∑ b ∈ T, w a r * w b r) =
                  ∑ a ∈ T, ∑ r ∈ R, ∑ b ∈ T, w a r * w b r := by
                    rw [Finset.sum_comm]
              _ = ∑ a ∈ T, ∑ b ∈ T, ∑ r ∈ R, w a r * w b r := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    rw [Finset.sum_comm]
  let K : α → α → ℝ := fun a b => ∑ r ∈ R, w a r * w b r
  have hdecomp :
      (∑ a ∈ T, ∑ b ∈ T, K a b) =
        ∑ a ∈ T, (K a a + ∑ b ∈ T.erase a, K a b) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_erase_add T (K a) ha]
    ring
  have hdiag : ∀ a ∈ T, K a a ≤ C * N := by
    intro a ha
    calc
      K a a ≤ ∑ r ∈ R, w a r := by
        apply Finset.sum_le_sum
        intro r hr
        have h0 := hw0 a r
        have h1 := hw1 a r
        nlinarith
      _ = C * N := hleft a ha
  have hoff : ∀ a ∈ T,
      (∑ b ∈ T.erase a, K a b) ≤ ((m - 1) * (d * N)) := by
    intro a ha
    have hsum : (∑ b ∈ T.erase a, K a b) ≤
        ∑ b ∈ T.erase a, d * N :=
      Finset.sum_le_sum (fun b hb => hpair a ha b hb)
    calc
      (∑ b ∈ T.erase a, K a b) ≤ ∑ b ∈ T.erase a, d * N := hsum
      _ = ((T.erase a).card : ℝ) * (d * N) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (m - 1) * (d * N) := by
        rw [Finset.card_erase_of_mem ha]
        have hcard : 1 ≤ T.card := Finset.card_pos.mpr ⟨a, ha⟩
        rw [Nat.cast_sub hcard]
        simp [m]
  have hS2 : (∑ r ∈ R, D r ^ 2) ≤
      m * (C * N) + m * (m - 1) * (d * N) := by
    rw [hsq, hdecomp]
    calc
      (∑ a ∈ T, (K a a + ∑ b ∈ T.erase a, K a b)) ≤
          ∑ a ∈ T, (C * N + (m - 1) * (d * N)) := by
        apply Finset.sum_le_sum
        intro a ha
        exact add_le_add (hdiag a ha) (hoff a ha)
      _ = m * (C * N) + m * (m - 1) * (d * N) := by
        simp [m, Finset.sum_const, nsmul_eq_mul]
        ring
  have hS20 : 0 ≤ ∑ r ∈ R, D r ^ 2 := by
    positivity
  have hRmul : (R.card : ℝ) * ∑ r ∈ R, D r ^ 2 ≤
      (j * N) * ∑ r ∈ R, D r ^ 2 := by
    exact mul_le_mul_of_nonneg_right hR hS20
  have hjN0 : 0 ≤ j * N := hR0
  have hS2mul : (j * N) * ∑ r ∈ R, D r ^ 2 ≤
      (j * N) * (m * (C * N) + m * (m - 1) * (d * N)) :=
    mul_le_mul_of_nonneg_left hS2 hjN0
  have hmaster : (m * (C * N)) ^ 2 ≤
      (j * N) * (m * (C * N) + m * (m - 1) * (d * N)) := by
    calc
      (m * (C * N)) ^ 2 = (∑ r ∈ R, D r) ^ 2 := by rw [← hcomm, hE]
      _ ≤ (R.card : ℝ) * ∑ r ∈ R, D r ^ 2 := hcs
      _ ≤ (j * N) * ∑ r ∈ R, D r ^ 2 := hRmul
      _ ≤ _ := hS2mul
  have hden' : 0 < C ^ 2 - j * d := by linarith
  by_cases hm : T.card = 0
  · have hzero : (T.card : ℝ) = 0 := by exact_mod_cast hm
    rw [hzero]
    positivity
  · have hm0 : 0 < m := by
      dsimp [m]
      exact_mod_cast Nat.pos_of_ne_zero hm
    rw [le_div_iff₀ hden']
    have hfactor : m ^ 2 * N ^ 2 * (C ^ 2 - j * d) ≤
        j * m * N ^ 2 * (C - d) := by
      nlinarith [hmaster]
    have hfactor' : j * m * N ^ 2 * (C - d) ≤ j * m * N ^ 2 * C := by
      apply mul_le_mul_of_nonneg_left
      · linarith
      · positivity
    have hmain : m * (C ^ 2 - j * d) ≤ j * C := by
      by_contra hnot
      have hbad : j * C < m * (C ^ 2 - j * d) := lt_of_not_ge hnot
      have hbadmul := mul_lt_mul_of_pos_right hbad
        (mul_pos hm0 (sq_pos_of_pos hN))
      nlinarith [hfactor, hfactor', hbadmul]
    simpa [m] using hmain

/-! ## Local list entries above a fixed `Q` -/

/-- The finite collection of `ell`-spaces containing the fixed `q`-space `Q`. -/
abbrev ZoomSpace [Finite V] [Module.Finite F2 V] (Q : GrVertex q V) : Type u :=
  {L : GrVertex ell V // L ∈ Grassmann.zoom ell (Q : Submodule F2 V) ⊤}

noncomputable instance instFintypeZoomSpace [Finite V] [Module.Finite F2 V]
    (Q : GrVertex q V) : Fintype (ZoomSpace (ell := ell) Q) :=
  Fintype.ofFinite _

/-- The paper's right-side vertices `(L, σ)`, with `L ⊇ Q` and `σ` an entry of `F[L]`. -/
abbrev ListEntry [Finite V] [Module.Finite F2 V]
    (F : ListAssignment ell V) (Q : GrVertex q V) : Type u :=
  Σ L : ZoomSpace (ell := ell) Q,
    {σ : Grassmann.LocalFun (L.1 : Submodule F2 V) // σ ∈ F L.1}

open Boolean Grassmann
open Classical in
theorem listEntry_card_le [Finite V] [Module.Finite F2 V]
    (F : ListAssignment ell V) (Q : GrVertex q V) (j : ℕ)
    (hF : ∀ L : GrVertex ell V, (F L).card ≤ j) :
    (Fintype.card (ListEntry F Q) : ℝ) ≤
      (j : ℝ) * Fintype.card (ZoomSpace (ell := ell) Q) := by
  change (Fintype.card (Σ L : ZoomSpace (ell := ell) Q,
      {σ : Grassmann.LocalFun (L.1 : Submodule F2 V) // σ ∈ F L.1}) : ℝ) ≤ _
  rw [Fintype.card_sigma]
  have hsum : ∀ L : ZoomSpace (ell := ell) Q,
      Fintype.card {σ : Grassmann.LocalFun (L.1 : Submodule F2 V) // σ ∈ F L.1} ≤ j := by
    intro L
    rw [Fintype.card_coe]
    exact hF L.1
  have hnat :
      (∑ L : ZoomSpace (ell := ell) Q,
        Fintype.card {σ : Grassmann.LocalFun (L.1 : Submodule F2 V) // σ ∈ F L.1}) ≤
        ∑ _L : ZoomSpace (ell := ell) Q, j := by
    exact Finset.sum_le_sum fun L _ => hsum L
  push_cast
  calc
    (∑ L : ZoomSpace (ell := ell) Q,
        Fintype.card {σ : Grassmann.LocalFun (L.1 : Submodule F2 V) // σ ∈ F L.1} : ℝ) ≤
        ∑ _L : ZoomSpace (ell := ell) Q, (j : ℝ) := by exact_mod_cast hnat
    _ = (j : ℝ) * Fintype.card (ZoomSpace (ell := ell) Q) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

open Boolean Grassmann
open Classical in
/-- The right vertices incident to a global function `g`. -/
def matchingEntries [Finite V] [Module.Finite F2 V]
    (F : ListAssignment ell V) (Q : GrVertex q V) (g : V →ₗ[F2] F2) :
    Finset (ListEntry F Q) :=
  Finset.univ.filter fun e =>
    Grassmann.globalRes g (e.1.1 : Submodule F2 V) = e.2.1

open Boolean Grassmann
open Classical in
/-- The sampled spaces on which the local list contains the restriction of `g`. -/
def matchingSpaces [Finite V] [Module.Finite F2 V]
    (F : ListAssignment ell V) (Q : GrVertex q V) (g : V →ₗ[F2] F2) :
    Finset (GrVertex ell V) :=
  (Grassmann.zoom ell (Q : Submodule F2 V) ⊤).filter fun L =>
    Grassmann.globalRes g (L : Submodule F2 V) ∈ F L

open Boolean Grassmann
open Classical in
theorem matchingEntries_card_eq_matchingSpaces_card [Finite V] [Module.Finite F2 V]
    (F : ListAssignment ell V) (Q : GrVertex q V) (g : V →ₗ[F2] F2) :
    (matchingEntries F Q g).card = (matchingSpaces F Q g).card := by
  refine Finset.card_bij (fun e _ => e.1.1) ?_ ?_ ?_
  · intro e he
    rw [matchingSpaces, Finset.mem_filter]
    have he' := (Finset.mem_filter.1 he).2
    exact ⟨e.1.2, he'.symm ▸ e.2.2⟩
  · intro e₁ he₁ e₂ he₂ hL
    rcases e₁ with ⟨L₁, σ₁⟩
    rcases e₂ with ⟨L₂, σ₂⟩
    have hLL : L₁ = L₂ := Subtype.ext hL
    subst L₂
    have hσ₁ : Grassmann.globalRes g (L₁.1 : Submodule F2 V) = σ₁.1 :=
      (Finset.mem_filter.1 he₁).2
    have hσ₂ : Grassmann.globalRes g (L₁.1 : Submodule F2 V) = σ₂.1 :=
      (Finset.mem_filter.1 he₂).2
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (hσ₁.symm.trans hσ₂)))
  · intro L hL
    rw [matchingSpaces, Finset.mem_filter] at hL
    let z : ZoomSpace (ell := ell) Q := ⟨L, hL.1⟩
    let σ : {σ : Grassmann.LocalFun (z.1 : Submodule F2 V) // σ ∈ F z.1} :=
      ⟨Grassmann.globalRes g (L : Submodule F2 V), hL.2⟩
    refine ⟨⟨z, σ⟩, ?_, ?_⟩
    · rw [matchingEntries, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl⟩
    · rfl

open Boolean Grassmann
open Classical in
/-- The conditional agreement probability is the density of the incident right vertices. -/
theorem conditionalListAgreement_eq_matchingEntry_density [Finite V] [Module.Finite F2 V]
    (F : ListAssignment ell V) (Q : GrVertex q V) (g : V →ₗ[F2] F2) :
    conditionalListAgreement F Q g =
      (matchingEntries F Q g).card / (Fintype.card (ZoomSpace (ell := ell) Q) : ℝ) := by
  have hzoomcard : Fintype.card (ZoomSpace (ell := ell) Q) =
      (Grassmann.zoom ell (Q : Submodule F2 V) ⊤).card := by
    simpa [ZoomSpace] using
      (Fintype.card_coe (Grassmann.zoom ell (Q : Submodule F2 V) ⊤))
  by_cases hcard : (Grassmann.zoom ell (Q : Submodule F2 V) ⊤).card = 0
  · have hspaces : (matchingSpaces F Q g).card = 0 := by
      have hcard' : (grSlice ell (Q : Submodule F2 V) ⊤).card = 0 := by
        simpa [Grassmann.zoom_eq_grSlice] using hcard
      unfold matchingSpaces
      rw [Grassmann.zoom_eq_grSlice]
      have hle := Finset.card_filter_le (grSlice ell (Q : Submodule F2 V) ⊤)
        (fun L : GrVertex ell V =>
          Grassmann.globalRes g (L : Submodule F2 V) ∈ F L)
      rw [hcard'] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hentries : (matchingEntries F Q g).card = 0 := by
      rw [matchingEntries_card_eq_matchingSpaces_card]
      exact hspaces
    unfold conditionalListAgreement Probability.avgOn
    rw [dite_eq_left hcard]
    simp [hzoomcard, hentries]
  · unfold conditionalListAgreement Probability.avgOn
    rw [dite_eq_right hcard]
    have hsum :
        (∑ L ∈ Grassmann.zoom ell (Q : Submodule F2 V) ⊤,
          if Grassmann.globalRes g (L : Submodule F2 V) ∈ F L then (1 : ℝ) else 0) =
        (matchingSpaces F Q g).card := by
      change (∑ L ∈ Grassmann.zoom ell (Q : Submodule F2 V) ⊤,
          if Grassmann.globalRes g (L : Submodule F2 V) ∈ F L then (1 : ℝ) else 0) =
        (((Grassmann.zoom ell (Q : Submodule F2 V) ⊤).filter (fun L =>
          Grassmann.globalRes g (L : Submodule F2 V) ∈ F L)).card : ℝ)
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro L hL
      by_cases hp : Grassmann.globalRes g (L : Submodule F2 V) ∈ F L <;> simp [hp]
    rw [hsum]
    rw [matchingEntries_card_eq_matchingSpaces_card]
    simp [matchingSpaces, hzoomcard]

open Boolean Grassmann
open Classical in
/-- Right vertices incident to both of two global functions. -/
def commonEntries [Finite V] [Module.Finite F2 V]
    (F : ListAssignment ell V) (Q : GrVertex q V)
    (g h : V →ₗ[F2] F2) : Finset (ListEntry F Q) :=
  Finset.univ.filter fun e =>
    Grassmann.globalRes g (e.1.1 : Submodule F2 V) = e.2.1 ∧
    Grassmann.globalRes h (e.1.1 : Submodule F2 V) = e.2.1

open Boolean Grassmann
open Classical in
/-- Spaces in the zoom window on which two global functions have equal restrictions. -/
def agreementSpaces [Finite V] [Module.Finite F2 V]
    (Q : GrVertex q V)
    (g h : V →ₗ[F2] F2) : Finset (GrVertex ell V) :=
  (Grassmann.zoom ell (Q : Submodule F2 V) ⊤).filter fun L =>
    Grassmann.globalRes g (L : Submodule F2 V) = Grassmann.globalRes h (L : Submodule F2 V)

open Boolean Grassmann
open Classical in
/-- The projection `(L, σ) ↦ L` injects the common incidences into agreeing spaces. -/
theorem commonEntries_card_le_agreementSpaces_card [Finite V] [Module.Finite F2 V]
    (F : ListAssignment ell V) (Q : GrVertex q V)
    (g h : V →ₗ[F2] F2) :
    (commonEntries F Q g h).card ≤ (agreementSpaces (ell := ell) Q g h).card := by
  have himagecard :
      ((commonEntries F Q g h).image (fun e => e.1.1)).card =
        (commonEntries F Q g h).card := by
    apply (Finset.card_image_iff).2
    intro e₁ he₁ e₂ he₂ hL
    rcases e₁ with ⟨L₁, σ₁⟩
    rcases e₂ with ⟨L₂, σ₂⟩
    have hLL : L₁ = L₂ := Subtype.ext hL
    subst L₂
    have hσ₁ : Grassmann.globalRes g (L₁.1 : Submodule F2 V) = σ₁.1 :=
      (Finset.mem_filter.1 he₁).2.1
    have hσ₂ : Grassmann.globalRes g (L₁.1 : Submodule F2 V) = σ₂.1 :=
      (Finset.mem_filter.1 he₂).2.1
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (hσ₁.symm.trans hσ₂)))
  have himage :
      (commonEntries F Q g h).image (fun e => e.1.1) ⊆
        agreementSpaces (ell := ell) Q g h := by
    intro L hL
    rcases Finset.mem_image.1 hL with ⟨e, he, rfl⟩
    rw [agreementSpaces, Finset.mem_filter]
    have he' := (Finset.mem_filter.1 he).2
    exact ⟨e.1.2, he'.1.trans he'.2.symm⟩
  calc
    (commonEntries F Q g h).card =
        ((commonEntries F Q g h).image (fun e => e.1.1)).card := himagecard.symm
    _ ≤ (agreementSpaces (ell := ell) Q g h).card := Finset.card_le_card himage

open Boolean Grassmann
open Classical in
/-- Two distinct global functions agree on at most a `2^{q-ell}` fraction of
the `ell`-spaces containing `Q`.  The event is converted to containment in
the kernel of their nonzero difference, then `avgOn_zoom_below_le` supplies
the conditional Grassmann bound. -/
theorem conditionalRestrictionAgreement_le [Finite V] [Module.Finite F2 V]
    (hqell : q ≤ ell)
    (Q : GrVertex q V) (g h : V →ₗ[F2] F2) (hgh : g ≠ h) :
    Probability.avgOn (Grassmann.zoom ell (Q : Submodule F2 V) ⊤) (fun L =>
      if Grassmann.globalRes g (L : Submodule F2 V) =
          Grassmann.globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0) ≤
      1 / 2 ^ (ell - q) := by
  let d : V →ₗ[F2] F2 := g - h
  have hd : d ≠ 0 := sub_ne_zero.mpr hgh
  have hker : Module.finrank F2 (LinearMap.ker d) + 1 =
      Module.finrank F2 V :=
    Module.Dual.finrank_ker_add_one_of_ne_zero hd
  have hpoint : ∀ L : GrVertex ell V,
      (Grassmann.globalRes g (L : Submodule F2 V) =
          Grassmann.globalRes h (L : Submodule F2 V)) ↔
        (L : Submodule F2 V) ≤ LinearMap.ker d := by
    intro L
    constructor
    · intro heq x hx
      rw [LinearMap.mem_ker]
      have hx' := congrArg (fun u : Grassmann.LocalFun (L : Submodule F2 V) =>
        u ⟨x, hx⟩) heq
      have hx0 : g x - h x = 0 := sub_eq_zero.mpr hx'
      simpa [d] using hx0
    · intro hL
      ext x
      have hx := hL x.2
      rw [LinearMap.mem_ker] at hx
      simpa [d, Grassmann.globalRes_apply] using sub_eq_zero.mp hx
  by_cases hQ : (Q : Submodule F2 V) ≤ LinearMap.ker d
  · calc
      Probability.avgOn (Grassmann.zoom ell (Q : Submodule F2 V) ⊤) (fun L =>
          if Grassmann.globalRes g (L : Submodule F2 V) =
              Grassmann.globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0) =
          Probability.avgOn (Grassmann.zoom ell (Q : Submodule F2 V) ⊤) (fun L =>
            if (L : Submodule F2 V) ≤ LinearMap.ker d then (1 : ℝ) else 0) := by
        unfold Probability.avgOn
        by_cases hc : (Grassmann.zoom ell (Q : Submodule F2 V) ⊤).card = 0
        · have hc' : (grSlice ell (Q : Submodule F2 V) ⊤).card = 0 := by
            simpa [Grassmann.zoom_eq_grSlice] using hc
          simp [hc']
        · rw [dite_eq_right hc, dite_eq_right hc]
          congr 1
          exact Finset.sum_congr rfl (fun L hL => if_congr (hpoint L) rfl rfl)
      _ ≤ 1 / 2 ^ (1 * (ell - q)) := by
        apply Grassmann.avgOn_zoom_below_le hQ le_top Q.2 hqell
        rw [finrank_top]
        exact hker
      _ = 1 / 2 ^ (ell - q) := by simp
  · have hzero : ∀ L ∈ Grassmann.zoom ell (Q : Submodule F2 V) ⊤,
        (if Grassmann.globalRes g (L : Submodule F2 V) =
            Grassmann.globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0) = 0 := by
      intro L hL
      by_cases heq : Grassmann.globalRes g (L : Submodule F2 V) =
          Grassmann.globalRes h (L : Submodule F2 V)
      · exfalso
        apply hQ
        exact (Grassmann.mem_zoom.1 hL).1.trans ((hpoint L).1 heq)
      · simp [heq]
    unfold Probability.avgOn
    by_cases hcard : (Grassmann.zoom ell (Q : Submodule F2 V) ⊤).card = 0
    · rw [dite_eq_left hcard]
      norm_num
    · rw [dite_eq_right hcard]
      have hsum : ∑ L ∈ Grassmann.zoom ell (Q : Submodule F2 V) ⊤,
          (if Grassmann.globalRes g (L : Submodule F2 V) =
              Grassmann.globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0) = 0 := by
        exact Finset.sum_eq_zero (fun L hL => hzero L hL)
      rw [hsum]
      have hpow : (0 : ℝ) < 2 ^ (ell - q) := by positivity
      rw [zero_div]
      exact (one_div_pos.mpr hpow).le

open Boolean Grassmann
open Classical in
/-- The restriction-agreement average is the density of `agreementSpaces`. -/
theorem conditionalRestrictionAgreement_eq_agreementSpace_density
    [Finite V] [Module.Finite F2 V]
    (Q : GrVertex q V) (g h : V →ₗ[F2] F2) :
    Probability.avgOn (Grassmann.zoom ell (Q : Submodule F2 V) ⊤) (fun L =>
      if Grassmann.globalRes g (L : Submodule F2 V) =
          Grassmann.globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0) =
      (agreementSpaces (ell := ell) Q g h).card /
        (Fintype.card (ZoomSpace (ell := ell) Q) : ℝ) := by
  have hzoomcard : Fintype.card (ZoomSpace (ell := ell) Q) =
      (Grassmann.zoom ell (Q : Submodule F2 V) ⊤).card := by
    simpa [ZoomSpace] using
      (Fintype.card_coe (Grassmann.zoom ell (Q : Submodule F2 V) ⊤))
  have hsum :
      (∑ L ∈ Grassmann.zoom ell (Q : Submodule F2 V) ⊤,
        if Grassmann.globalRes g (L : Submodule F2 V) =
            Grassmann.globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0) =
      (agreementSpaces (ell := ell) Q g h).card := by
    change (∑ L ∈ Grassmann.zoom ell (Q : Submodule F2 V) ⊤,
        if Grassmann.globalRes g (L : Submodule F2 V) =
            Grassmann.globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0) =
      (((Grassmann.zoom ell (Q : Submodule F2 V) ⊤).filter (fun L : GrVertex ell V =>
        Grassmann.globalRes g (L : Submodule F2 V) =
          Grassmann.globalRes h (L : Submodule F2 V))).card : ℝ)
    rw [← Finset.sum_boole]
  by_cases hcard : (Grassmann.zoom ell (Q : Submodule F2 V) ⊤).card = 0
  · have hcard' : (grSlice ell (Q : Submodule F2 V) ⊤).card = 0 := by
      simpa [Grassmann.zoom_eq_grSlice] using hcard
    have hspaces : (agreementSpaces (ell := ell) Q g h).card = 0 := by
      unfold agreementSpaces
      rw [Grassmann.zoom_eq_grSlice]
      have hle := Finset.card_filter_le (grSlice ell (Q : Submodule F2 V) ⊤)
        (fun L : GrVertex ell V =>
          Grassmann.globalRes g (L : Submodule F2 V) =
            Grassmann.globalRes h (L : Submodule F2 V))
      rw [hcard'] at hle
      exact Nat.eq_zero_of_le_zero hle
    unfold Probability.avgOn
    rw [dite_eq_left hcard]
    simp [hzoomcard, hspaces]
  · unfold Probability.avgOn
    rw [dite_eq_right hcard, hsum, hzoomcard]

open Boolean Grassmann
open Classical in
/-- **KMS Theorem 2.6.**  If every list `F[L]` has at most `j` entries, `0 < C`,
`j·2^{-(ell-q)} < C²` and `q ≤ ell ≤ dim V`, then at most `jC / (C² - j·2^{-(ell-q)})` global
linear functions `g` have conditional list agreement `Pr[g|_L ∈ F[L] | Q ⊆ L] ≥ C`. -/
theorem listDecoded_card_le [Finite V] [Module.Finite F2 V]
    (hqell : q ≤ ell) (hell : ell ≤ Module.finrank F2 V)
    (F : ListAssignment ell V) (Q : GrVertex q V) (j : ℕ) (C : ℝ)
    (hF : ∀ L : GrVertex ell V, (F L).card ≤ j)
    (hC : 0 < C)
    (hden : (j : ℝ) * (1 / 2 ^ (ell - q)) < C ^ 2) :
    (listDecoded F Q C).card ≤
      (j : ℝ) * C / (C ^ 2 - (j : ℝ) * (1 / 2 ^ (ell - q))) := by
  let T : Finset (V →ₗ[F2] F2) := listDecoded F Q C
  let R : Finset (ListEntry F Q) := Finset.univ
  let N : ℝ := Fintype.card (ZoomSpace (ell := ell) Q)
  let d : ℝ := 1 / 2 ^ (ell - q)
  have hzoom : (Grassmann.zoom ell (Q : Submodule F2 V) ⊤).Nonempty := by
    exact Grassmann.zoom_nonempty le_top (Q.2.le.trans hqell) (by simpa using hell)
  have hzoomcard : Fintype.card (ZoomSpace (ell := ell) Q) =
      (Grassmann.zoom ell (Q : Submodule F2 V) ⊤).card := by
    simpa [ZoomSpace] using
      (Fintype.card_coe (Grassmann.zoom ell (Q : Submodule F2 V) ⊤))
  have hN : 0 < N := by
    dsimp [N]
    rw [hzoomcard]
    exact_mod_cast (Finset.card_pos.mpr hzoom)
  have hdecoded : ∀ g ∈ T, C ≤ conditionalListAgreement F Q g := by
    intro g hg
    have hg' : g ∈ listDecoded F Q C := by simpa [T] using hg
    exact (Finset.mem_filter.1 hg').2
  have hentry_lower : ∀ (g : V →ₗ[F2] F2) (hg : g ∈ T),
      C * N ≤ (matchingEntries F Q g).card := by
    intro g hg
    have hle := hdecoded g hg
    rw [conditionalListAgreement_eq_matchingEntry_density] at hle
    have hle' : C ≤ (matchingEntries F Q g).card / N := by
      simpa [N] using hle
    exact (le_div_iff₀ hN).mp hle'
  have hentry_ne : ∀ (g : V →ₗ[F2] F2) (hg : g ∈ T),
      (matchingEntries F Q g).card ≠ 0 := by
    intro g hg
    have hpos : (0 : ℝ) < (matchingEntries F Q g).card :=
      lt_of_lt_of_le (mul_pos hC hN) (hentry_lower g hg)
    intro hzero
    rw [hzero] at hpos
    norm_num at hpos
  let w : (V →ₗ[F2] F2) → ListEntry F Q → ℝ := fun g e =>
    if hg : g ∈ T then
      if e ∈ matchingEntries F Q g then
        C * N / (matchingEntries F Q g).card
      else 0
    else 0
  have hw0 : ∀ g e, 0 ≤ w g e := by
    intro g e
    by_cases hg : g ∈ T
    · by_cases he : e ∈ matchingEntries F Q g
      · simp only [w, dite_eq_left hg, ite_eq_left he]
        have hk : 0 < (matchingEntries F Q g).card :=
          (Nat.pos_iff_ne_zero.mpr (hentry_ne g hg))
        have hk' : (0 : ℝ) < (matchingEntries F Q g).card := by exact_mod_cast hk
        positivity
      · simp [w, hg, he]
    · simp [w, hg]
  have hw1 : ∀ g e, w g e ≤ 1 := by
    intro g e
    by_cases hg : g ∈ T
    · by_cases he : e ∈ matchingEntries F Q g
      · simp only [w, dite_eq_left hg, ite_eq_left he]
        have hk : (0 : ℝ) < (matchingEntries F Q g).card := by
          exact_mod_cast (Nat.pos_iff_ne_zero.mpr (hentry_ne g hg))
        apply (div_le_iff₀ hk).2
        simpa using hentry_lower g hg
      · simp [w, hg, he]
    · simp [w, hg]
  have hleft : ∀ g ∈ T, ∑ e ∈ R, w g e = C * N := by
    intro g hg
    have hk : (0 : ℝ) < (matchingEntries F Q g).card := by
      exact_mod_cast (Nat.pos_iff_ne_zero.mpr (hentry_ne g hg))
    calc
      (∑ e ∈ R, w g e) =
          ∑ e ∈ (Finset.univ : Finset (ListEntry F Q)),
            if e ∈ matchingEntries F Q g then
              C * N / (matchingEntries F Q g).card else 0 := by
        simp [R, w, hg]
      _ = (matchingEntries F Q g).card *
          (C * N / (matchingEntries F Q g).card) := by
        rw [Finset.sum_ite_mem]
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = C * N := by
        field_simp [ne_of_gt hk]
  have hR : (R.card : ℝ) ≤ (j : ℝ) * N := by
    have h := listEntry_card_le F Q j hF
    simpa [R, N] using h
  have hd : 0 ≤ d := by
    dsimp [d]
    positivity
  have hpair : ∀ g ∈ T, ∀ h ∈ T.erase g,
      ∑ e ∈ R, w g e * w h e ≤ d * N := by
    intro g hg h hh
    have hhT : h ∈ T := (Finset.mem_erase.1 hh).2
    have hne : g ≠ h := by
      intro heq
      exact (Finset.mem_erase.1 hh).1 heq.symm
    have hterm : ∀ e ∈ R,
        w g e * w h e ≤
          if e ∈ commonEntries F Q g h then (1 : ℝ) else 0 := by
      intro e he
      by_cases hge : e ∈ matchingEntries F Q g
      · by_cases hhe : e ∈ matchingEntries F Q h
        · have hc : e ∈ commonEntries F Q g h := by
            rw [commonEntries, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, (Finset.mem_filter.1 hge).2,
              (Finset.mem_filter.1 hhe).2⟩
          rw [ite_eq_left hc]
          calc
            w g e * w h e ≤ 1 * w h e :=
              mul_le_mul_of_nonneg_right (hw1 g e) (hw0 h e)
            _ ≤ 1 * 1 :=
              mul_le_mul_of_nonneg_left (hw1 h e) (by norm_num)
            _ = 1 := by norm_num
        · have hzero : w h e = 0 := by simp [w, hhT, hhe]
          rw [hzero, mul_zero]
          by_cases hc : e ∈ commonEntries F Q g h <;> simp [hc]
      · have hzero : w g e = 0 := by simp [w, hg, hge]
        rw [hzero, zero_mul]
        by_cases hc : e ∈ commonEntries F Q g h <;> simp [hc]
    have hsum_common :
        (∑ e ∈ R, if e ∈ commonEntries F Q g h then (1 : ℝ) else 0) =
          (commonEntries F Q g h).card := by
      dsimp [R]
      rw [Finset.sum_ite_mem]
      simp
    have hsum_le :
        (∑ e ∈ R, w g e * w h e) ≤ (commonEntries F Q g h).card := by
      calc
        (∑ e ∈ R, w g e * w h e) ≤
            ∑ e ∈ R, if e ∈ commonEntries F Q g h then (1 : ℝ) else 0 :=
          Finset.sum_le_sum (fun e he => hterm e he)
        _ = (commonEntries F Q g h).card := hsum_common
    have hcommon : (commonEntries F Q g h).card ≤
        (agreementSpaces (ell := ell) Q g h).card :=
      commonEntries_card_le_agreementSpaces_card F Q g h
    have hagree := conditionalRestrictionAgreement_le hqell Q g h hne
    rw [conditionalRestrictionAgreement_eq_agreementSpace_density] at hagree
    have hagree' : ((agreementSpaces (ell := ell) Q g h).card : ℝ) / N ≤ d := by
      simpa [N, d] using hagree
    have hagree_card : ((agreementSpaces (ell := ell) Q g h).card : ℝ) ≤ d * N :=
      (div_le_iff₀ hN).mp hagree'
    calc
      (∑ e ∈ R, w g e * w h e) ≤ (commonEntries F Q g h).card := hsum_le
      _ ≤ (agreementSpaces (ell := ell) Q g h).card := by exact_mod_cast hcommon
      _ ≤ d * N := hagree_card
  have hden' : (j : ℝ) * d < C ^ 2 := by simpa [d] using hden
  have hresult := weightedIncidenceCard_le (T := T) (R := R) w
    (C := C) (d := d) (j := (j : ℝ)) (N := N)
    hC.le hd hN hw0 hw1 hleft hR hpair hden'
  simpa [T, d, one_div] using hresult

open Boolean Grassmann
open Classical in
/-- The `8j/C` form of Theorem 2.6, used in the paper's soundness analysis (Section 5.3).

If `j·2^{-(ell-q)} ≤ C²/8`, the bound `j * C / (C^2 - j * 2^(-(ell-q)))` of
`listDecoded_card_le` is at most `8j/C`. -/
theorem listDecoded_card_le_eight_mul [Finite V] [Module.Finite F2 V]
    (hqell : q ≤ ell) (hell : ell ≤ Module.finrank F2 V)
    (F : ListAssignment ell V) (Q : GrVertex q V) (j : ℕ) (C : ℝ)
    (hF : ∀ L : GrVertex ell V, (F L).card ≤ j)
    (hC : 0 < C)
    (hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 8) :
    (listDecoded F Q C).card ≤ (8 * (j : ℝ)) / C := by
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  have hstrict : (j : ℝ) * (1 / 2 ^ (ell - q)) < C ^ 2 := by
    nlinarith
  have hmain := listDecoded_card_le hqell hell F Q j C hF hC hstrict
  have hdenom : 0 < C ^ 2 - (j : ℝ) * (1 / 2 ^ (ell - q)) :=
    sub_pos.mpr hstrict
  have hdenom_lower :
      (7 : ℝ) / 8 * C ^ 2 ≤ C ^ 2 - (j : ℝ) * (1 / 2 ^ (ell - q)) := by
    linarith
  have hscale : 0 ≤ 8 * (j : ℝ) / C := by positivity
  have hscale' := mul_le_mul_of_nonneg_left hdenom_lower hscale
  have hnormal :
      (8 * (j : ℝ) / C) * ((7 : ℝ) / 8 * C ^ 2) =
        7 * (j : ℝ) * C := by
    field_simp [ne_of_gt hC]
  have htarget :
      (j : ℝ) * C /
          (C ^ 2 - (j : ℝ) * (1 / 2 ^ (ell - q))) ≤
        (8 * (j : ℝ)) / C := by
    apply (div_le_iff₀ hdenom).2
    calc
      (j : ℝ) * C ≤ (8 * (j : ℝ) / C) * ((7 : ℝ) / 8 * C ^ 2) := by
        rw [hnormal]
        nlinarith [show 0 ≤ (j : ℝ) from by positivity, hC.le]
      _ ≤ (8 * (j : ℝ) / C) *
          (C ^ 2 - (j : ℝ) * (1 / 2 ^ (ell - q))) := hscale'
  exact hmain.trans htarget

end UniqueGames.KMS
