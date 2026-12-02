import Grassmann.Pseudorandom.Paper.GrassmannSide
import Grassmann.Pseudorandom.Paper.Section1
import Grassmann.Pseudorandom.Paper.Section2
import Grassmann.Pseudorandom.Paper.Section3
import Grassmann.Pseudorandom.Paper.Section4
import Grassmann.Pseudorandom.Paper.Section5
import Grassmann.Pseudorandom.Paper.Section6
import Grassmann.Pseudorandom.Paper.Section7
import Grassmann.Pseudorandom.Paper.AppendixA
import Grassmann.Pseudorandom.FourCorrelation.Expansion
import Grassmann.Pseudorandom.FourCorrelation.PositiveNormal
import Grassmann.Pseudorandom.Eq30.TradedCorrelationBound
import Grassmann.Pseudorandom.Eq30.Final.GammaCauchy
import Grassmann.Pseudorandom.Eq30.TermOne
import Grassmann.Pseudorandom.Eq30.TermTwo
import Grassmann.Pseudorandom.Lemma72.PaperNativeFinish
import Grassmann.Pseudorandom.Basis26.Construction
import Grassmann.Graph.StarPseudorandom
import Grassmann.Graph.PseudorandomSet
import Grassmann.HGraph.Basic
import Grassmann.Pseudorandom.Expansion.SpectralStep
import Grassmann.Pseudorandom.Expansion.Theorem213
import Grassmann.Pseudorandom.FourWise.Endpoints
import Grassmann.Pseudorandom.Theorem215.GeneralCaseEndpoint
import Grassmann.Pseudorandom.AppendixA.Inequalities

/-!
# Khot–Minzer–Safra: the numbered results

Imports the numbered statements of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), together with the main named results they rest on, so
that its import closure contains the whole proof of the paper.

By paper section:

* Section 1 (`Paper.Section1`): Definition 1.5 (the Grassmann graph), Definition 1.6 (the
  interval subgraph and its co-order), Fact 1.7 (an exact finite form, the paper's asymptotic
  form, and a refutation of the printed form), and Theorem 1.8, the main result. The Grassmann
  graph itself is developed in the modules imported by `Grassmann.Pseudorandom.Paper.GrassmannSide`
  (`Grassmann.Graph.Adjacency`, `Grassmann.Graph.NeighborChart`, `Grassmann.Graph.Degree`,
  `Grassmann.Graph.Expansion`, `Grassmann.Graph.Interval`, `Grassmann.Pseudorandom.Fact17`,
  `Grassmann.Pseudorandom.Theorem18`, ...).
* Sections 2–7 and Appendix A (`Paper.Section2`, …, `Paper.Section7`, `Paper.AppendixA`):
  restatements of the paper's numbered lemmas and theorems, including Lemmas 5.1–5.4, 6.1–6.2,
  7.1–7.4 and A.1–A.5.
* Theorems 2.6 and 2.13 and the statements around Theorem 2.15
  (`FourCorrelation.Expansion`: `theorem26`, `theorem26_generatedSubspace`, `theorem213`,
  `exactLevel_generatedSubspace`, ...).
* The correlation bounds of `FourCorrelation.PositiveNormal`
  (`generatedSpanCorrelation_bound`, `positiveNormalLevelCorrelation_bound`).
* Equation (30) (`Eq30.TradedCorrelationBound`, `Eq30.Final.GammaCauchy`,
  `abs_cleanCoefficientAggregate_le_paperRolePostDelta`).
* Lemmas 7.2 and 7.3 (`Eq30.TermOne`, `Eq30.TermTwo`, `Lemma72.PaperNativeFinish`).
* The form-(18) normal form and basis (26) (`Basis26.Construction`).
* Lemma 2.8 (`Grassmann.Graph.StarPseudorandom`) and Definition 2.3
  (`Grassmann.Graph.PseudorandomSet`).
* The graph `H` (`Grassmann.HGraph.Basic`), the spectral step and the reduction to Theorem 2.13
  (`Expansion.SpectralStep`, `Expansion.Theorem213`), the four-wise statements
  (`FourWise.Endpoints`), the general case of Theorem 2.15 (`Theorem215.GeneralCaseEndpoint`),
  and the inequalities of Appendix A (`AppendixA.Inequalities`).
-/
