import PCP.MRTwoQuery.Statements.R2Producer
import PCP.MRTwoQuery.Statements.ProducerExternals
import PCP.MRTwoQuery.Statements.BalancedProducer
import PCP.MRTwoQuery.Theorem14.ListMax
import PCP.MRTwoQuery.Theorem14.BudgetLeaves
import PCP.MRTwoQuery.Theorem14.SizeBounds
import PCP.MRTwoQuery.Theorem14.SizeLeafFacts

/-!
# Lemma 9.5 constructions and Theorem 14 size lemmas

Imports the Lemma 9.5 construction data and the Theorem 14 size lemmas of Moshkovitz–Raz,
"Two Query PCP with Sub-Constant Error":

* `PCP.MRTwoQuery.Statements.R2Producer`: the §9.5 composition geometry over the Lemma 9.3
  and Lemma 9.4 outputs (`Lemma95R2ProducerData` and its accessors) and, on top of it, the
  realization and numeric matching data `Lemma95R1ProducerData`.
* `PCP.MRTwoQuery.Statements.ProducerExternals`: the §9.5 composition realization datum,
  `Lemma95Section96Externals` (and its balanced variant), `Lemma95InnerInputData`, and
  `lemma95_r2Realization`.
* `PCP.MRTwoQuery.Statements.BalancedProducer`: accessors for the balanced §9.3 outer output,
  the concrete §9.5 construction, `lemma95_compositionBridge` and
  `lemma95_finalRMHadLR_construction`.
* `PCP.MRTwoQuery.Theorem14.ListMax`: the uniform list-size constants and the `log |F|` bounds.
* `PCP.MRTwoQuery.Theorem14.BudgetLeaves`: bounds at the budget scale and the composed degree and
  alphabet constants.
* `PCP.MRTwoQuery.Theorem14.SizeBounds`: the composed size, degree and alphabet bounds and the
  almost-linear size bound.
* `PCP.MRTwoQuery.Theorem14.SizeLeafFacts`: the size facts 6–8 of Theorem 14.

The final Theorem 14 assembly (`theorem14AssemblyData`, `theorem14_bipartiteLDRC_construction`)
is in `PCP.MRTwoQuery.Theorem14.Assembly`.
-/
