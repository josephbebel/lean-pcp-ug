import Grassmann.NonExpanding.Appendix.B
import Grassmann.NonExpanding.Appendix.C
import Grassmann.NonExpanding.Appendix.D
import Grassmann.NonExpanding.Appendix.E
import Grassmann.NonExpanding.ApproxProjections
import Grassmann.NonExpanding.Basic
import Grassmann.NonExpanding.Counting
import Grassmann.NonExpanding.Eigenspaces
import Grassmann.NonExpanding.Eigenvalues
import Grassmann.NonExpanding.GaussianBinomial
import Grassmann.NonExpanding.Hypercube
import Grassmann.NonExpanding.Level1.Improved
import Grassmann.NonExpanding.Level1.Main
import Grassmann.NonExpanding.Level1.Moments
import Grassmann.NonExpanding.Level2.Main
import Grassmann.NonExpanding.Level2.Setup
import Grassmann.NonExpanding.Levels
import Grassmann.NonExpanding.MainStatements
import Grassmann.NonExpanding.Operator
import Grassmann.NonExpanding.Projections
import Grassmann.NonExpanding.Unconditional
import Grassmann.NonExpanding.Weights
import Grassmann.NonExpanding.Zoom

/-!
# Dinur–Khot–Kindler–Minzer–Safra, On Non-Optimally Expanding Sets in Grassmann Graphs

Imports every module of the `Grassmann/NonExpanding` component, which formalizes Dinur, Khot,
Kindler, Minzer and Safra, *On Non-Optimally Expanding Sets in Grassmann Graphs* (ECCC
TR17-094): the spectral theory of the Grassmann graph (the eigenspaces `J_{=i}` with
eigenvalues `λ_i ≈ 2^{-i}`, and exact and approximate level projections), and its consequences
that a `(1, ε)`-pseudorandom set has expansion `≥ 3/4 - η` (Theorem 1.8) and a
`(2, ε)`-pseudorandom set has expansion `≥ 7/8 - η` (Theorem 1.9).

The Grassmann graph, its degree, expansion, interval subgraphs and set-valued
pseudorandomness are taken from `Grassmann.Pseudorandom` rather than redefined here.

## Module map

| Module | Paper |
|---|---|
| `Basic` | the inner product on functions of `ℓ`-spaces, `μ(F)`, indicators |
| `GaussianBinomial`, `Counting` | Definition 2.10, Facts 2.11 and 2.12 |
| `Zoom` | Definitions 2.6, 2.8, 2.9, 3.1; Claim 2.7 |
| `Operator` | the operator `A_{G(V,ℓ)}`, Definition 1.2, equation (28) |
| `Levels` | Definitions 2.2, 2.4, 2.5; Fact 2.3; Claim 2.17 |
| `Eigenvalues` | Definition 2.13, Facts 2.14 and 2.15 |
| `Eigenspaces` | Claim 2.18, Lemmas 2.19–2.21, Theorem 2.16, Parseval |
| `Projections` | `f_1`, Lemma 2.22, Definitions 2.23 and 2.24, Claim 2.26 |
| `ApproxProjections` | Theorem 2.25 and Appendix A |
| `Appendix/B` | the sequence `a_d(m)`, Propositions B.1–B.3 |
| `Weights` | Definition 3.2, equation (1), the §3.1 spectral reduction |
| `MainStatements` | Hypothesis 1.7, Theorems 1.8, 1.9, 3.3, 3.5, 3.6, 3.7, Corollary 3.4 |
| `Hypercube` | §4: Fourier on `V`, Definition 4.1, Lemma 4.2 |
| `Level1/Moments` | §5.1: Lemma 5.1, Claims 5.2, 5.4, 5.5, Lemma 5.3 |
| `Level1/Main` | §5.2–§5.4: Lemmas 5.6, 5.7, the Theorem 3.3 dichotomy |
| `Level1/Improved` | §6: Claims 6.1, 6.2, Lemmas 6.3–6.5, equation (11), Proposition 6.7 |
| `Level2/Setup` | §7.1–§7.2: Definitions 7.1, 7.7, Claims 7.2, 7.3, 7.8–7.10, Lemma 7.4 |
| `Level2/Main` | §7.3–§7.5: Lemmas 7.13–7.16, the case bounds, equation (21), Theorem 7.17 |
| `Appendix/C` | Theorem 3.6's construction: Propositions C.1–C.3 |
| `Appendix/D` | the Grassmann test, Hypothesis 1.1, Fact D.1, Theorem 1.3 |
| `Appendix/E` | Proposition E.1 and §E.2 |
| `Unconditional` | Hypothesis 1.1 and Theorem 1.3 from other components |

The paper leaves Hypotheses 1.1 and 1.7 open and imports Theorem D.1 of Khot–Minzer–Safra,
*On Independent Sets, 2-to-2 Games and Grassmann Graphs* [KMS16].  All three are theorems
elsewhere in the library: `hypothesis17` (`MainStatements`) follows from Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006, formalized
in `Grassmann.Pseudorandom`), `hypothesis11` (`Unconditional`) from
`UniqueGames.DKKMS.mainHypothesis`, and `theorem13_unconditional` (`Unconditional`) discharges
the [KMS16, Theorem D.1] hypothesis of `theorem13` using `UniqueGames.KMS.agreement_ellVsT`.

Errors found in the paper, and the corrected statements proved instead, are listed in this
component's `ERRATA.md`.
-/
