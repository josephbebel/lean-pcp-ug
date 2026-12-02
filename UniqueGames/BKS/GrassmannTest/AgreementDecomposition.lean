import UniqueGames.BKS.GrassmannTest.ChartAgreement
import UniqueGames.DKKMS.AgreementTest.AgrOn
import UniqueGames.DKKMS.Completeness.Counting
import UniqueGames.DKKMS.ListDecoding.FlagTriples

/-!
# Diagonal decomposition of the Grassmann agreement test

The agreement test `UniqueGames.DKKMS.agr` of Dinur–Khot–Kindler–Minzer–Safra (DKKMS) samples a
flag `(L₀, L₁, L₂)` with `L₀` of dimension `ell - 1` inside two `ell`-spaces.  This file
identifies the samples with `L₁ ≠ L₂` with the ordered Grassmann edges used by the shortcode
comparison of Barak–Kothari–Steurer (BKS): for such samples `L₀ = L₁ ⊓ L₂`.  Consequently `agr`
is a mixture of the self-loops, which always accept, and the uniform ordered-edge agreement
(`agr_eq_diag_mixture`), which gives bounds in both directions between `agr` and the edge
agreement.
-/

noncomputable section

namespace UniqueGames.BKS

open Boolean Grassmann Boolean Grassmann Boolean Grassmann
open UniqueGames.DKKMS

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V]

/-- The samples of the DKKMS agreement test whose two top spaces differ. -/
def offDiagonalFlagTriples (ell : ℕ) (V : Type u)
    [AddCommGroup V] [Module F2 V] [Finite V] :
    Finset (GrVertex (ell - 1) V × GrVertex ell V × GrVertex ell V) :=
  (flagTriples (ell - 1) ell (⊤ : Submodule F2 V)).filter
    fun t => t.2.1 ≠ t.2.2

/-- An off-diagonal flag triple has a unique bottom, namely the intersection
of its two tops, so forgetting the bottom is an equivalence with ordered
adjacent pairs. -/
def offDiagonalFlagTriplesEquivAdjacentPair {ell : ℕ} (hell : 0 < ell) :
    {t // t ∈ offDiagonalFlagTriples ell V} ≃ AdjacentPair ell V := by
  classical
  let toPair : {t // t ∈ offDiagonalFlagTriples ell V} → AdjacentPair ell V :=
    fun t => ⟨(t.1.2.1, t.1.2.2), by
      change Module.finrank F2
        (((t.1.2.1 : Submodule F2 V) ⊓ (t.1.2.2 : Submodule F2 V) :
          Submodule F2 V)) = ell - 1
      have ht := Finset.mem_filter.1 t.2
      have hflag := mem_flagTriples.1 ht.1
      have hbottom : (t.1.1 : Submodule F2 V) ≤
          (t.1.2.1 : Submodule F2 V) ⊓ (t.1.2.2 : Submodule F2 V) :=
        le_inf (mem_zoom.1 hflag.2.1).1 (mem_zoom.1 hflag.2.2).1
      have hinfNe :
          (t.1.2.1 : Submodule F2 V) ⊓ (t.1.2.2 : Submodule F2 V) ≠
            (t.1.2.1 : Submodule F2 V) := by
        intro hinf
        apply ht.2
        apply GrVertex.ext
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [← hinf]
          exact inf_le_right
        · rw [t.1.2.1.2, t.1.2.2.2]
      have hstrict :
          (t.1.2.1 : Submodule F2 V) ⊓ (t.1.2.2 : Submodule F2 V) <
            (t.1.2.1 : Submodule F2 V) :=
        lt_of_le_of_ne inf_le_left hinfNe
      have hlower := Submodule.finrank_mono hbottom
      have hupper := Submodule.finrank_lt_finrank_of_lt hstrict
      rw [t.1.1.2] at hlower
      rw [t.1.2.1.2] at hupper
      omega⟩
  have hbottomEq (t : {t // t ∈ offDiagonalFlagTriples ell V}) :
      (t.1.1 : Submodule F2 V) =
        (t.1.2.1 : Submodule F2 V) ⊓ (t.1.2.2 : Submodule F2 V) := by
    have ht := Finset.mem_filter.1 t.2
    have hflag := mem_flagTriples.1 ht.1
    apply Submodule.eq_of_le_of_finrank_eq
    · exact le_inf (mem_zoom.1 hflag.2.1).1 (mem_zoom.1 hflag.2.2).1
    · rw [t.1.1.2, (toPair t).2]
  refine Equiv.ofBijective toPair ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply Prod.ext
    · apply GrVertex.ext
      rw [hbottomEq x, hbottomEq y]
      exact congrArg
        (fun p : AdjacentPair ell V =>
          (p.1.1 : Submodule F2 V) ⊓ (p.1.2 : Submodule F2 V)) hxy
    · exact congrArg (fun p : AdjacentPair ell V => p.1) hxy
  · intro p
    let Lp : GrVertex (ell - 1) V :=
      ⟨(p.1.1 : Submodule F2 V) ⊓ (p.1.2 : Submodule F2 V), p.2⟩
    have hne : p.1.1 ≠ p.1.2 := by
      intro h
      have hsub : (p.1.1 : Submodule F2 V) = (p.1.2 : Submodule F2 V) :=
        congrArg (fun L : GrVertex ell V => (L : Submodule F2 V)) h
      have hadj := p.2
      change Module.finrank F2
        (((p.1.1 : Submodule F2 V) ⊓ (p.1.2 : Submodule F2 V) :
          Submodule F2 V)) = ell - 1 at hadj
      rw [hsub, inf_idem, p.1.2.2] at hadj
      omega
    let t : GrVertex (ell - 1) V × GrVertex ell V × GrVertex ell V :=
      (Lp, p.1.1, p.1.2)
    have ht : t ∈ offDiagonalFlagTriples ell V := by
      apply Finset.mem_filter.2
      refine ⟨mem_flagTriples.2 ⟨?_, ?_, ?_⟩, hne⟩
      · exact mem_zoom.2 ⟨bot_le, le_top⟩
      · exact mem_zoom.2 ⟨inf_le_left, le_top⟩
      · exact mem_zoom.2 ⟨inf_le_right, le_top⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    apply Subtype.ext
    rfl

/-- The bottom retained by an off-diagonal test sample is exactly the
intersection of its two top spaces. -/
theorem offDiagonalFlagTriple_bottom_eq_inf {ell : ℕ} (hell : 0 < ell)
    (t : {t // t ∈ offDiagonalFlagTriples ell V}) :
    (t.1.1 : Submodule F2 V) =
      (t.1.2.1 : Submodule F2 V) ⊓ (t.1.2.2 : Submodule F2 V) := by
  classical
  have ht := Finset.mem_filter.1 t.2
  have hflag := mem_flagTriples.1 ht.1
  have hbottom : (t.1.1 : Submodule F2 V) ≤
      (t.1.2.1 : Submodule F2 V) ⊓ (t.1.2.2 : Submodule F2 V) :=
    le_inf (mem_zoom.1 hflag.2.1).1 (mem_zoom.1 hflag.2.2).1
  apply Submodule.eq_of_le_of_finrank_eq
  · exact hbottom
  · have hinfNe :
        (t.1.2.1 : Submodule F2 V) ⊓ (t.1.2.2 : Submodule F2 V) ≠
          (t.1.2.1 : Submodule F2 V) := by
      intro hinf
      apply ht.2
      apply GrVertex.ext
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [← hinf]
        exact inf_le_right
      · rw [t.1.2.1.2, t.1.2.2.2]
    have hstrict :
        (t.1.2.1 : Submodule F2 V) ⊓ (t.1.2.2 : Submodule F2 V) <
          (t.1.2.1 : Submodule F2 V) :=
      lt_of_le_of_ne inf_le_left hinfNe
    have hlower := Submodule.finrank_mono hbottom
    have hupper := Submodule.finrank_lt_finrank_of_lt hstrict
    rw [t.1.1.2] at hlower
    rw [t.1.2.1.2] at hupper
    rw [t.1.1.2]
    omega

open Boolean Grassmann
open Classical in
/-- **The DKKMS agreement test is a mixture.**  Its samples split into the self-loops, on
which it always accepts and which carry weight `1 / grCard (n - (ell-1)) 1`, and the
off-diagonal samples, which are exactly the ordered Grassmann edges.  So
`agr F = (diagonal weight) + w · (uniform ordered-edge agreement)` with the two weights
summing to `1`.

Both bounds below are read off this identity: dropping the self-loops loses exactly the
diagonal weight, and `agr` dominates the edge average because it is a mixture of it with
`1`. -/
theorem agr_eq_diag_mixture
    {ell n : ℕ} (hell : 0 < ell) (helln : ell ≤ n)
    (hn : Module.finrank F2 V = n) (F : Assignment ell V) :
    ∃ w : ℝ, 0 ≤ w ∧ 1 / (grCard (n - (ell - 1)) 1 : ℝ) + w = 1 ∧
      agr F = 1 / (grCard (n - (ell - 1)) 1 : ℝ)
        + w * Probability.avg (edgeAgreement F) := by
  classical
  let T := flagTriples (ell - 1) ell (⊤ : Submodule F2 V)
  let D := T.filter fun t => t.2.1 = t.2.2
  let O := offDiagonalFlagTriples ell V
  let f : GrVertex (ell - 1) V × GrVertex ell V × GrVertex ell V → ℝ :=
    fun t => agreeOn F (t.1 : Submodule F2 V) t.2.1 t.2.2
  have hb : ell - 1 ≤ ell := by omega
  have hstep : ell - (ell - 1) = 1 := by omega
  have htop : ell ≤ Module.finrank F2 (⊤ : Submodule F2 V) := by
    simpa [finrank_top, hn] using helln
  have hBottom :
      (zoom (ell - 1) (⊥ : Submodule F2 V) (⊤ : Submodule F2 V)).Nonempty :=
    zoom_nonempty bot_le (by simp)
      (by simpa [finrank_top, hn] using (show ell - 1 ≤ n by omega))
  have hagr : agr F = Probability.avgOn T f := by
    have hflag := avgOn_flagTriples_eq
      (W := (⊤ : Submodule F2 V)) hb htop
      (fun Lp L₁ L₂ => agreeOn F (Lp : Submodule F2 V) L₁ L₂)
    rw [agr, agrT]
    change _ = Probability.avgOn
      (flagTriples (ell - 1) ell (⊤ : Submodule F2 V))
      (fun t => agreeOn F (t.1 : Submodule F2 V) t.2.1 t.2.2)
    simpa only [Soundness.zoom_bot_top, Soundness.avgOn_univ] using hflag.symm
  have hdiag : Probability.avgOn T
      (fun t => if t.2.1 = t.2.2 then (1 : ℝ) else 0) =
        1 / (grCard (n - (ell - 1)) 1 : ℝ) := by
    dsimp only [T]
    rw [avgOn_flagTriples_eq hb htop
      (fun _ L₁ L₂ => if L₁ = L₂ then (1 : ℝ) else 0)]
    calc
      Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 V) (⊤ : Submodule F2 V))
          (fun Lp => Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤)
            (fun L₁ => Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤)
              (fun L₂ => if L₁ = L₂ then (1 : ℝ) else 0))) =
          Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 V) (⊤ : Submodule F2 V))
            (fun _ => 1 / (grCard (n - (ell - 1)) 1 : ℝ)) := by
        apply avgOn_congr
        intro Lp hLp
        have hZ :
            (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)).Nonempty :=
          zoom_nonempty (mem_zoom.1 hLp).2 (by rw [Lp.2]; exact hb) htop
        have hcard :
            (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)).card =
              grCard (n - (ell - 1)) 1 := by
          simpa only [finrank_top, hn, hstep] using
            (card_zoom_eq_grCard (mem_zoom.1 hLp).2 Lp.2 hb)
        calc
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤)
              (fun L₁ => Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤)
                (fun L₂ => if L₁ = L₂ then (1 : ℝ) else 0)) =
              Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤)
                (fun _ => 1 / (grCard (n - (ell - 1)) 1 : ℝ)) := by
            apply avgOn_congr
            intro L₁ hL₁
            have hcardNe : (zoom ell (Lp : Submodule F2 V) ⊤).card ≠ 0 :=
              Finset.card_ne_zero.mpr hZ
            unfold Probability.avgOn
            rw [dite_eq_right hcardNe, Finset.sum_boole]
            have hfilter : (zoom ell (Lp : Submodule F2 V) ⊤).filter
                (fun L₂ => L₁ = L₂) = {L₁} := by
              ext L₂
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨_, h⟩
                exact h.symm
              · intro h
                subst L₂
                exact ⟨hL₁, rfl⟩
            rw [hfilter, Finset.card_singleton, hcard]
            norm_num
          _ = 1 / (grCard (n - (ell - 1)) 1 : ℝ) := avgOn_const hZ _
      _ = 1 / (grCard (n - (ell - 1)) 1 : ℝ) := avgOn_const hBottom _
  have hdiagCoeff : ((D.card : ℕ) : ℝ) / T.card =
      1 / (grCard (n - (ell - 1)) 1 : ℝ) := by
    calc
      ((D.card : ℕ) : ℝ) / T.card =
          Probability.avgOn T (fun t => if t.2.1 = t.2.2 then (1 : ℝ) else 0) := by
        simpa only [D] using
          (DKKMS.avgOn_indicator T (fun t => t.2.1 = t.2.2)).symm
      _ = 1 / (grCard (n - (ell - 1)) 1 : ℝ) := hdiag
  have hdiagNonempty : D.Nonempty := by
    obtain ⟨Lp, hLp⟩ := hBottom
    have hZ : (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)).Nonempty :=
      zoom_nonempty (mem_zoom.1 hLp).2 (by rw [Lp.2]; exact hb) htop
    obtain ⟨L, hL⟩ := hZ
    refine ⟨(Lp, L, L), ?_⟩
    apply Finset.mem_filter.2
    exact ⟨mem_flagTriples.2 ⟨hLp, hL, hL⟩, rfl⟩
  have hdiagOne : Probability.avgOn D f = 1 := by
    apply avgOn_eq_one_of_forall hdiagNonempty
    rintro ⟨Lp, L₁, L₂⟩ ht
    have ht' := Finset.mem_filter.1 ht
    have hflag := mem_flagTriples.1 ht'.1
    have hEq : L₁ = L₂ := ht'.2
    subst L₂
    apply (agreeOn_eq_one_iff F
      (mem_zoom.1 hflag.2.1).1 (mem_zoom.1 hflag.2.2).1).2
    rfl
  have hoffAvg : Probability.avgOn O f = Probability.avg (edgeAgreement F) := by
    let e := offDiagonalFlagTriplesEquivAdjacentPair (V := V) hell
    calc
      Probability.avgOn O f = Probability.avg (fun p : AdjacentPair ell V =>
          agreeOn F ((e.symm p).1.1 : Submodule F2 V)
            (e.symm p).1.2.1 (e.symm p).1.2.2) := by
        exact (avg_eq_avgOn_of_equiv e.symm f).symm
      _ = Probability.avg (edgeAgreement F) := by
        apply Probability.avg_eq_of_const
        intro p
        let t := e.symm p
        have hp : e t = p := e.apply_symm_apply p
        change agreeOn F (t.1.1 : Submodule F2 V) t.1.2.1 t.1.2.2 =
          edgeAgreement F p
        rw [← hp]
        change agreeOn F (t.1.1 : Submodule F2 V) t.1.2.1 t.1.2.2 =
          agreeOn F
            ((t.1.2.1 : Submodule F2 V) ⊓ (t.1.2.2 : Submodule F2 V))
            t.1.2.1 t.1.2.2
        rw [offDiagonalFlagTriple_bottom_eq_inf hell t]
  have hpartition : Probability.avgOn T f =
      ((D.card : ℕ) : ℝ) / T.card * Probability.avgOn D f +
        ((O.card : ℕ) : ℝ) / T.card * Probability.avgOn O f := by
    simpa only [D, O, offDiagonalFlagTriples, not_not] using
      (Probability.avgOn_filter_add_compl T (fun t => t.2.1 = t.2.2) f)
  have hTnonempty : T.Nonempty := by
    obtain ⟨Lp, hLp⟩ := hBottom
    have hZ : (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)).Nonempty :=
      zoom_nonempty (mem_zoom.1 hLp).2 (by rw [Lp.2]; exact hb) htop
    obtain ⟨L, hL⟩ := hZ
    exact ⟨(Lp, L, L), mem_flagTriples.2 ⟨hLp, hL, hL⟩⟩
  have hcoefLe : ((O.card : ℕ) : ℝ) / T.card ≤ 1 := by
    have hcard : O.card ≤ T.card := by
      apply Finset.card_le_card
      intro t ht
      exact (Finset.mem_filter.1 ht).1
    apply (div_le_one (by exact_mod_cast Finset.card_pos.mpr hTnonempty)).2
    exact_mod_cast hcard
  have hedgeNonneg : 0 ≤ Probability.avg (edgeAgreement F) := by
    unfold Probability.avg
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro p _
      exact agreeOn_nonneg F
        ((p.1.1 : Submodule F2 V) ⊓ (p.1.2 : Submodule F2 V)) p.1.1 p.1.2
    · positivity
  have hTcardPos : (0 : ℝ) < T.card := by
    exact_mod_cast Finset.card_pos.mpr hTnonempty
  -- the two weights sum to one, because `D` and `O` partition `T`
  have hweights : 1 / (grCard (n - (ell - 1)) 1 : ℝ) + ((O.card : ℕ) : ℝ) / T.card = 1 := by
    rw [← hdiagCoeff]
    have hcards : D.card + O.card = T.card := by
      simpa only [D, O, offDiagonalFlagTriples, not_not] using
        T.card_filter_add_card_filter_not (fun t => t.2.1 = t.2.2)
    field_simp
    exact_mod_cast hcards
  refine ⟨((O.card : ℕ) : ℝ) / T.card, by positivity, hweights, ?_⟩
  rw [hagr, hpartition, hdiagCoeff, hdiagOne, hoffAvg]
  ring

/-- Removing the self-loops from the DKKMS agreement test loses exactly the
reciprocal of the number of `ell`-extensions of one `(ell-1)`-space.  The
remaining mass is bounded by the uniform ordered-edge agreement. -/
theorem agr_sub_inv_extensionDegree_le_avg_edgeAgreement
    {ell n : ℕ} (hell : 0 < ell) (helln : ell ≤ n)
    (hn : Module.finrank F2 V = n) (F : Assignment ell V) :
    agr F - 1 / (grCard (n - (ell - 1)) 1 : ℝ) ≤
      Probability.avg (edgeAgreement F) := by
  obtain ⟨w, hw0, hwsum, hweq⟩ := agr_eq_diag_mixture hell helln hn F
  have hedgeNonneg : 0 ≤ Probability.avg (edgeAgreement F) := by
    unfold Probability.avg
    refine div_nonneg (Finset.sum_nonneg fun p _ => ?_) (by positivity)
    exact agreeOn_nonneg F
      ((p.1.1 : Submodule F2 V) ⊓ (p.1.2 : Submodule F2 V)) p.1.1 p.1.2
  have hd0 : (0 : ℝ) ≤ 1 / (grCard (n - (ell - 1)) 1 : ℝ) := by positivity
  have hw1 : w ≤ 1 := by linarith
  rw [hweq]
  nlinarith [mul_nonneg (sub_nonneg.mpr hw1) hedgeNonneg]

/-- **The DKKMS agreement test dominates the uniform ordered-edge agreement.**  The
self-loops it additionally samples always accept, so `agr` is a mixture of the edge average
with `1`.  This is the direction needed to pass from a bound on the *edge*
agreement (the Grassmann test as BKS state it) to `UniqueGames.DKKMS.MainHypothesis`. -/
theorem avg_edgeAgreement_le_agr
    {ell n : ℕ} (hell : 0 < ell) (helln : ell ≤ n)
    (hn : Module.finrank F2 V = n) (F : Assignment ell V) :
    Probability.avg (edgeAgreement F) ≤ agr F := by
  classical
  obtain ⟨w, hw0, hwsum, hweq⟩ := agr_eq_diag_mixture hell helln hn F
  have hone : ∀ p : AdjacentPair ell V, edgeAgreement F p ≤ 1 := by
    intro p
    unfold edgeAgreement agreeOn
    split_ifs <;> norm_num
  have hedgeLe : Probability.avg (edgeAgreement F) ≤ 1 := by
    unfold Probability.avg
    rcases Nat.eq_zero_or_pos (Fintype.card (AdjacentPair ell V)) with hz | hpos
    · rw [hz]; norm_num
    · have hposR : (0 : ℝ) < (Fintype.card (AdjacentPair ell V) : ℝ) := by exact_mod_cast hpos
      rw [div_le_one hposR]
      calc ∑ p : AdjacentPair ell V, edgeAgreement F p
          ≤ ∑ _p : AdjacentPair ell V, (1 : ℝ) := Finset.sum_le_sum fun p _ => hone p
        _ = (Fintype.card (AdjacentPair ell V) : ℝ) := by simp [Finset.card_univ]
  have hd0 : (0 : ℝ) ≤ 1 / (grCard (n - (ell - 1)) 1 : ℝ) := by positivity
  have hw1 : w ≤ 1 := by linarith
  -- `agr = d + w·e` with `d + w = 1`, so `agr - e = (1-w)(1-e) ≥ 0`.
  rw [hweq]
  nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hedgeLe)]

end UniqueGames.BKS
