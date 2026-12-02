import PCP.QueryReduction.AlmostLinearSource
import PCP.Repetition.Independent
import PCP.Repetition.Sequential
import PCP.QueryReduction.Basic

/-!
# Two-query PCP from a low-error PCP and an LDRC

This file chains the two finite steps of the Moshkovitz–Raz query reduction (*Two Query PCP with
Sub-Constant Error*):

1. reduce the soundness of the base PCP by sequential repetition along a hitter;
2. apply the LDRC (locally decode/reject code) query-reduction theorem
   `BipartiteLDRC.queryReduction_from_LDRC` to obtain the final two-query projection PCP.

The almost-linear PCP and the LDRC are hypotheses of the theorems here.
-/

namespace PCP
section

noncomputable section

namespace QueryReduction

variable {Stmt Proof NewProof Rand RepeatRand CheckRand Candidate : Type*}
variable [Fintype Rand] [Fintype RepeatRand] [Fintype CheckRand] [Fintype Candidate]
variable {t : ℕ} {s εRepeat εLDRC εFinal : ℝ}

/--
Sequential repetition followed by query reduction.  If `V` has perfect completeness and
soundness `s`, `H` is a hitter for which sequential repetition has soundness `εRepeat`, and the
LDRC `C` is complete and `εLDRC`-sound against the repeated verifier, then the LDRC verifier
applied to the repeated verifier has perfect completeness and soundness `εFinal`, provided

`εLDRC + |Candidate| * εRepeat ≤ εFinal`.
-/
theorem main_from_hitter_repetition_and_LDRC
    [Nonempty NewProof] [Nonempty CheckRand]
    (V : PCPVerifier Stmt Proof Rand)
    (H : HitterSampler Rand RepeatRand t s εRepeat)
    (C : BipartiteLDRC Stmt Proof NewProof RepeatRand CheckRand Candidate)
    (hVcomplete : V.CompletenessOne)
    (hVsound : V.Soundness s)
    (hCcomplete : C.CompletenessOneAgainst (HitterSampler.sequentialRepeat V H))
    (hCsound : C.SoundnessAgainst (HitterSampler.sequentialRepeat V H) εLDRC)
    (hbudget : εLDRC + (Fintype.card Candidate : ℝ) * εRepeat ≤ εFinal) :
    (C.toPCP (HitterSampler.sequentialRepeat V H)).CompletenessOne ∧
      (C.toPCP (HitterSampler.sequentialRepeat V H)).Soundness εFinal := by
  have hrepComplete :
      (HitterSampler.sequentialRepeat V H).CompletenessOne :=
    HitterSampler.sequentialRepeat_completenessOne V H hVcomplete
  have hrepSound :
      (HitterSampler.sequentialRepeat V H).Soundness εRepeat :=
    HitterSampler.sequentialRepeat_soundness V H hVsound
  exact
    BipartiteLDRC.queryReduction_from_LDRC
      (V := HitterSampler.sequentialRepeat V H) (C := C)
      hrepComplete hrepSound hCcomplete hCsound hbudget

/--
The Moshkovitz–Raz chain from an almost-linear PCP source, with independent sequential
repetition:

`almost-linear PCP → low-error PCP by t-fold repetition → LDRC query reduction`.

If `source.soundness ^ t ≤ εRepeat`, the LDRC `C` is complete and `εLDRC`-sound against the
`t`-fold independently repeated verifier, and `εLDRC + |Candidate| * εRepeat ≤ εFinal`, then the
reduced verifier has perfect completeness and soundness `εFinal`.  The LDRC itself would come
from the Reed–Muller/Hadamard construction of the paper's Theorem 14, which is not formalized
here.
-/
theorem main_from_almostLinearSource_independentRepetition_and_LDRC
    [Nonempty NewProof] [Nonempty CheckRand]
    (source : AlmostLinearLowErrorPCPSource Stmt Proof Rand)
    (t : ℕ)
    (C : BipartiteLDRC Stmt Proof NewProof (Fin t → Rand) CheckRand Candidate)
    {εRepeat εLDRC εFinal : ℝ}
    (hpow : source.soundness ^ t ≤ εRepeat)
    (hCcomplete :
      C.CompletenessOneAgainst
        (HitterSampler.sequentialRepeat source.verifier
          (HitterSampler.independent (Rand := Rand) t hpow)))
    (hCsound :
      C.SoundnessAgainst
        (HitterSampler.sequentialRepeat source.verifier
          (HitterSampler.independent (Rand := Rand) t hpow)) εLDRC)
    (hbudget : εLDRC + (Fintype.card Candidate : ℝ) * εRepeat ≤ εFinal) :
    (C.toPCP
        (HitterSampler.sequentialRepeat source.verifier
          (HitterSampler.independent (Rand := Rand) t hpow))).CompletenessOne ∧
      (C.toPCP
        (HitterSampler.sequentialRepeat source.verifier
          (HitterSampler.independent (Rand := Rand) t hpow))).Soundness εFinal := by
  exact
    main_from_hitter_repetition_and_LDRC
      (V := source.verifier)
      (H := HitterSampler.independent (Rand := Rand) t hpow)
      (C := C)
      source.completenessOne source.soundnessBound hCcomplete hCsound hbudget

end QueryReduction

end

end
end PCP
