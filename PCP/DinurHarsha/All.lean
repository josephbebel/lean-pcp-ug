import PCP.DinurHarsha.AlphabetReduction
import PCP.DinurHarsha.Composition
import PCP.DinurHarsha.Definitions
import PCP.DinurHarsha.DegreeReduction
import PCP.DinurHarsha.DistributionalSoundness
import PCP.DinurHarsha.Lemma25
import PCP.DinurHarsha.ListDecoding
import PCP.DinurHarsha.Preliminaries
import PCP.DinurHarsha.ReducedVerifier
import PCP.DinurHarsha.Regularization
import PCP.DinurHarsha.Section6
import PCP.DinurHarsha.VerifierLift

/-!
# Dinur–Harsha, Composition of low-error 2-query PCPs using decodable PCPs (SICOMP 2013)

Imports every module of the `PCP.DinurHarsha` component, the formalization of Dinur and
Harsha's composition of low-error two-query PCPs with decodable PCPs: robust PCP verifiers and
their label-cover form (Lemma 2.5), the composition theorem (Theorem 4.1), the degree reduction,
alphabet reduction and regularization steps of Section 5, and the parameter statements of
Section 6 for Theorem 1.3.
-/
