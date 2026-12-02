import PCP.DHK.BLR.AgreementCharacters
import PCP.DHK.BLR.FiniteFieldCharacters
import PCP.DHK.BLR.FourierCoefficients
import PCP.DHK.BLR.GlobalAcceptanceCharacters
import PCP.DHK.BLR.ParsevalNormalization
import PCP.DHK.HadLintest.FoldedPatching
import PCP.DHK.HadLintest.LineTestInverse
import PCP.DHK.HadLintest.Linearity
import PCP.DHK.HadLintest.Statement
import PCP.DHK.SubspaceAgreement.LinearFunctionalCount
import PCP.LDT.Fourier.LineAverage
import PCP.LDT.Fourier.LineExpansion
import Probability.Events.Basic
import Probability.Events.Logic
import PCP.ABSSW.Hadamard
import PCP.DHK.BLR.FoldedGlobalUpper
import PCP.Composition.PaperSoundness

/-!
# Transport for the BLR test

This module connects the ABSSW Appendix B.1 test to DHK's Fourier upper bound
on `HadAmbient (ZMod 2) m`.
-/

namespace PCP.ABSSW

open scoped ComplexConjugate

noncomputable section

/-! The previously attempted claim that every binary word is homogeneous is
false: scalar zero forces the value at zero to vanish.  This exact
characterization preserves that diagnosis in compilable form. -/
theorem zmod2_homogeneousWord_iff_zero_scratch (m : ℕ)
    (f : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m → ZMod 2) :
    PCP.DHK.HadLintest.HomogeneousWord f ↔ f 0 = 0 := by
  constructor
  · exact PCP.DHK.HadLintest.HomogeneousWord.zero
  · intro hf a x
    fin_cases a
    · change f (0 • x) = 0 * f x
      simp [hf]
    · change f (1 • x) = 1 * f x
      simp

/-- Pending targeted artifact refresh: the direct complement step needed after
the DHK BLR upper bound. It stays in this unimported scratch module because
importing `PaperSoundness` into the production module exceeds its heartbeat
budget in the current LSP session. -/
theorem coordinate_accept_complement_scratch {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    let e := degreeHadamardQueryLinearEquiv t r
    Probability.eventProb (fun p :
        (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) ×
          (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) =>
        H (e.symm p.1 + e.symm p.2) = H (e.symm p.1) + H (e.symm p.2)) =
      1 - Probability.eventProb (degreeHadamardBLRReject H) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  dsimp only
  let e := degreeHadamardQueryLinearEquiv t r
  let E :
      (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) ×
        (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) → Prop :=
    fun p => H (e.symm p.1 + e.symm p.2) ≠ H (e.symm p.1) + H (e.symm p.2)
  have hgood :
      (fun p => H (e.symm p.1 + e.symm p.2) = H (e.symm p.1) + H (e.symm p.2)) =
        fun p => ¬ E p := by
    funext p
    simp only [E, not_not]
  rw [hgood, Probability.eventProb_not_eq_one_sub E]
  rw [degreeHadamardBLRReject_eventProb_eq_coordinate H]

/-- First ordinary (non-folded) Boolean Fourier step for the actual Theorem
B.1 route: every coefficient is real because negation is trivial in `ZMod 2`.
This is consumed by the Parseval and cubic coefficient algebra, not by the
rejected homogeneous-word route above. -/
theorem foldedComplexCoeff_zmod2_conj_scratch {m : ℕ}
    (f : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m → ZMod 2)
    (L : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :
    conj (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L) =
      PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
  have hψ : ∀ a : ZMod 2, conj (ψ a) = ψ a := by
    intro a
    rw [← AddChar.inv_apply_eq_conj]
    rw [← AddChar.map_neg_eq_inv]
    rw [ZMod.neg_eq_self_mod_two]
  rw [PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff, PCP.complexAvg]
  change star ((∑ x : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m,
    ψ (f x - L x)) / (Fintype.card (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m) : ℂ)) =
      (∑ x : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m, ψ (f x - L x)) /
        (Fintype.card (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m) : ℂ)
  rw [star_div₀, star_natCast, star_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _hx
  exact hψ _

/-- Boolean Parseval in the real coefficient form needed by the elementary
cubic maximum inequality. This consumes the preceding self-conjugacy fact and
the existing arbitrary-word complex Parseval theorem. -/
theorem foldedComplexCoeff_zmod2_sum_sq_scratch {m : ℕ}
    (f : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m → ZMod 2) :
    letI : Fintype (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :=
      Fintype.ofEquiv (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m)
        (PCP.DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) m).toEquiv
    (∑ L : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
      (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (2 : ℕ)) = 1 := by
  let _ : Fintype (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofEquiv (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m)
      (PCP.DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) m).toEquiv
  calc
    (∑ L : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
        (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (2 : ℕ)) =
      ∑ L : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
        Complex.normSq (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L) := by
      apply Finset.sum_congr rfl
      intro L _hL
      have him := Complex.conj_eq_iff_im.mp (foldedComplexCoeff_zmod2_conj_scratch f L)
      rw [Complex.normSq_apply, him]
      ring
    _ = 1 := PCP.DHK.HadLintest.BLRCharacters.sum_normSq_foldedComplexCoeff_eq_one f

/-- The arbitrary Boolean agreement identity: the coefficient's real part is
exactly twice linear agreement minus one. -/
theorem linearAgreementProb_zmod2_eq_coeff_scratch {m : ℕ}
    (f : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m → ZMod 2)
    (L : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :
    PCP.DHK.HadLintest.linearAgreementProb f L =
      (1 + (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re) / 2 := by
  apply Complex.ofReal_injective
  rw [PCP.DHK.HadLintest.BLRCharacters.linearAgreementProb_complex_eq_character_average]
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
  have herase : (Finset.univ : Finset (ZMod 2)).erase 0 = {1} := by
    ext a
    fin_cases a <;> aesop
  have hzero : PCP.complexAvg (fun x : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m =>
      ψ (0 * (f x - L x))) = 1 := by
    unfold PCP.complexAvg
    simp [AddChar.map_zero_eq_one]
  have hsum : (∑ a : ZMod 2,
      PCP.complexAvg (fun x : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m =>
        ψ (a * (f x - L x)))) =
      1 + PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L := by
    rw [← Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod 2)))
      (a := 0) (f := fun a => PCP.complexAvg
        (fun x : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m => ψ (a * (f x - L x))))
      (Finset.mem_univ 0), herase, Finset.sum_singleton, hzero]
    simp only [one_mul]
    rfl
  change (∑ a : ZMod 2,
      PCP.complexAvg (fun x : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m =>
        ψ (a * (f x - L x)))) / (Fintype.card (ZMod 2) : ℂ) =
      ((1 + (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re) / 2 : ℝ)
  rw [hsum]
  have hreal : (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L : ℂ) =
      (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re := by
    exact (Complex.conj_eq_iff_re.mp (foldedComplexCoeff_zmod2_conj_scratch f L)).symm
  rw [hreal]
  norm_num [ZMod.card]

/-- The arbitrary Boolean BLR acceptance identity.  This keeps the complete
pair average intact, expands only its field-character average into zero and
one terms, and then applies the existing Fourier cubic identity. -/
theorem globalBLRAcceptProb_zmod2_eq_coeff_scratch {m : ℕ}
    (f : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m → ZMod 2) :
    letI : Fintype (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :=
      Fintype.ofEquiv (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m)
        (PCP.DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) m).toEquiv
    PCP.DHK.HadLintest.globalBLRAcceptProb f =
      (1 + ∑ L : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
        (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (3 : ℕ)) / 2 := by
  let _ : Fintype (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofEquiv (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m)
      (PCP.DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) m).toEquiv
  apply Complex.ofReal_injective
  rw [PCP.DHK.HadLintest.BLRCharacters.globalBLRAcceptProb_complex_eq_character_average]
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
  let term : ZMod 2 → ℂ := fun a =>
    PCP.complexAvg (fun xy : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m ×
      PCP.DHK.HadLintest.HadAmbient (ZMod 2) m =>
      ψ (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2))))
  have herase : (Finset.univ : Finset (ZMod 2)).erase 0 = {1} := by
    ext a
    fin_cases a <;> aesop
  have hzero : term 0 = 1 := by
    dsimp [term]
    unfold PCP.complexAvg
    simp [AddChar.map_zero_eq_one]
  have hterm_one : term 1 =
      ∑ L : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
        ((PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (3 : ℕ) : ℂ) := by
    dsimp [term]
    rw [PCP.DHK.HadLintest.BLRCharacters.globalBLRCharacterTerm_eq_fourierCoeff_cubic]
    let toChar :
        (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) →
          AddChar (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m) ℂ :=
      PCP.DHK.HadLintest.BLRCharacters.hadLinearAddChar (F := ZMod 2) (m := m)
    have hbij : Function.Bijective toChar :=
      ⟨PCP.DHK.HadLintest.BLRCharacters.hadLinearAddChar_injective (F := ZMod 2) (m := m),
        PCP.DHK.HadLintest.BLRCharacters.hadLinearAddChar_surjective (F := ZMod 2) (m := m)⟩
    calc
      (∑ χ : AddChar (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m) ℂ,
          PCP.addCharFourierCoeff
              (PCP.DHK.HadLintest.BLRCharacters.blrPhase f 1) χ *
            PCP.addCharFourierCoeff
              (PCP.DHK.HadLintest.BLRCharacters.blrPhase f 1) χ *
              conj (PCP.addCharFourierCoeff
                (PCP.DHK.HadLintest.BLRCharacters.blrPhase f 1) χ)) =
          ∑ L : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
            PCP.addCharFourierCoeff
              (PCP.DHK.HadLintest.BLRCharacters.blrPhase f 1) (toChar L) *
              PCP.addCharFourierCoeff
              (PCP.DHK.HadLintest.BLRCharacters.blrPhase f 1) (toChar L) *
              conj (PCP.addCharFourierCoeff
                (PCP.DHK.HadLintest.BLRCharacters.blrPhase f 1) (toChar L)) := by
        symm
        exact Fintype.sum_bijective toChar hbij _ _ (fun _ => rfl)
      _ = ∑ L : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
          ((PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (3 : ℕ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro L _hL
        change
          PCP.addCharFourierCoeff
              (PCP.DHK.HadLintest.BLRCharacters.blrPhase f 1)
              (PCP.DHK.HadLintest.BLRCharacters.hadLinearAddChar L) *
            PCP.addCharFourierCoeff
              (PCP.DHK.HadLintest.BLRCharacters.blrPhase f 1)
              (PCP.DHK.HadLintest.BLRCharacters.hadLinearAddChar L) *
              conj (PCP.addCharFourierCoeff
                (PCP.DHK.HadLintest.BLRCharacters.blrPhase f 1)
                (PCP.DHK.HadLintest.BLRCharacters.hadLinearAddChar L)) = _
        rw [PCP.DHK.HadLintest.BLRCharacters.addCharFourierCoeff_blrPhase_one_hadLinearAddChar_eq_foldedComplexCoeff]
        rw [foldedComplexCoeff_zmod2_conj_scratch f L]
        have hreal : (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L : ℂ) =
            (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re := by
          exact (Complex.conj_eq_iff_re.mp (foldedComplexCoeff_zmod2_conj_scratch f L)).symm
        rw [hreal]
        simp only [Complex.ofReal_re]
        ring
  change (∑ a : ZMod 2, term a) / (Fintype.card (ZMod 2) : ℂ) =
      ((1 + ∑ L : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
        (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (3 : ℕ)) / 2 : ℝ)
  rw [← Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod 2)))
      (a := 0) (f := term) (Finset.mem_univ 0), herase,
    Finset.sum_singleton, hzero, hterm_one]
  norm_num [ZMod.card]

/-- The paper's arbitrary-word Boolean BLR upper bound.  The preceding
Parseval, cubic, and agreement identities instantiate DHK's finite cubic
maximum inequality without the false homogeneous-word premise. -/
theorem exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2_scratch
    {m : ℕ}
    (f : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m → ZMod 2) :
    ∃ L : PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
      PCP.DHK.HadLintest.globalBLRAcceptProb f ≤ PCP.DHK.HadLintest.linearAgreementProb f L := by
  let _ : Fintype (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofEquiv (PCP.DHK.HadLintest.HadAmbient (ZMod 2) m)
      (PCP.DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) m).toEquiv
  refine PCP.DHK.HadLintest.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_of_foldedFourierCoefficients
    f (fun L => (PCP.DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re)
    (foldedComplexCoeff_zmod2_sum_sq_scratch f) ?_ ?_
  · convert globalBLRAcceptProb_zmod2_eq_coeff_scratch f using 1;
      norm_num [ZMod.card]
  · intro L
    convert linearAgreementProb_zmod2_eq_coeff_scratch f L using 1;
      norm_num [ZMod.card]

/-- The Appendix B.1 BLR conclusion on the degree-bounded query carrier,
assembled from the arbitrary Boolean Fourier theorem and the already-proved
coordinate event transports. -/
theorem degreeHadamard_blr_linearity_scratch {t r : ℕ}
    (H : DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    ∃ A : DegreeHadamardQuery t r →+ ZMod 2,
      Probability.eventProb (fun Q => H Q ≠ A Q) ≤ Probability.eventProb (degreeHadamardBLRReject H) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let f := degreeHadamardCoordinateWord H
  obtain ⟨L, hL⟩ :=
    exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2_scratch f
  let A : DegreeHadamardQuery t r →+ ZMod 2 :=
    (L.comp (degreeHadamardQueryLinearEquiv t r).toLinearMap).toAddMonoidHom
  refine ⟨A, ?_⟩
  have haccept : PCP.DHK.HadLintest.globalBLRAcceptProb f =
      1 - Probability.eventProb (degreeHadamardBLRReject H) := by
    rw [PCP.DHK.HadLintest.globalBLRAcceptProb]
    change Probability.eventProb (fun p :
      (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) ×
        (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) =>
      H ((degreeHadamardQueryLinearEquiv t r).symm p.1) +
          H ((degreeHadamardQueryLinearEquiv t r).symm p.2) =
        H ((degreeHadamardQueryLinearEquiv t r).symm (p.1 + p.2))) = _
    have hadd :
        (fun p :
          (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) ×
            (Fin (Module.finrank (ZMod 2) (DegreeHadamardQuery t r)) → ZMod 2) =>
          H ((degreeHadamardQueryLinearEquiv t r).symm p.1) +
              H ((degreeHadamardQueryLinearEquiv t r).symm p.2) =
            H ((degreeHadamardQueryLinearEquiv t r).symm (p.1 + p.2))) =
          fun p => H ((degreeHadamardQueryLinearEquiv t r).symm p.1 +
            (degreeHadamardQueryLinearEquiv t r).symm p.2) =
              H ((degreeHadamardQueryLinearEquiv t r).symm p.1) +
                H ((degreeHadamardQueryLinearEquiv t r).symm p.2) := by
      funext p
      rw [(degreeHadamardQueryLinearEquiv t r).symm.map_add]
      apply propext
      exact eq_comm
    rw [hadd]
    exact coordinate_accept_complement_scratch H
  have hagreement : PCP.DHK.HadLintest.linearAgreementProb f L =
      1 - Probability.eventProb (fun x =>
        H ((degreeHadamardQueryLinearEquiv t r).symm x) ≠ L x) := by
    rw [PCP.DHK.HadLintest.linearAgreementProb]
    change Probability.eventProb (fun x =>
      H ((degreeHadamardQueryLinearEquiv t r).symm x) = L x) = _
    have hgood :
        (fun x => H ((degreeHadamardQueryLinearEquiv t r).symm x) = L x) =
          fun x => ¬ (H ((degreeHadamardQueryLinearEquiv t r).symm x) ≠ L x) := by
      funext x
      simp only [not_not]
    rw [hgood]
    exact Probability.eventProb_not_eq_one_sub _
  have hcoordinate : Probability.eventProb (fun x =>
      H ((degreeHadamardQueryLinearEquiv t r).symm x) ≠ L x) ≤
      Probability.eventProb (degreeHadamardBLRReject H) := by
    rw [haccept, hagreement] at hL
    linarith
  calc
    Probability.eventProb (fun Q => H Q ≠ A Q) =
        Probability.eventProb (fun x => H ((degreeHadamardQueryLinearEquiv t r).symm x) ≠ L x) := by
          exact degreeHadamard_eventProb_ne_linear_eq_coordinate H L
    _ ≤ Probability.eventProb (degreeHadamardBLRReject H) := hcoordinate

end

end PCP.ABSSW
