import Hardness.Feige.BaseGame.Cells
import Hardness.Feige.BaseGame.Clauses
import Hardness.Feige.BaseGame.Coordinates
import Hardness.Feige.BaseGame.Encoder
import Hardness.Feige.BaseGame.GapBridge
import Hardness.Feige.BaseGame.LabelCoverSeam
import Hardness.Feige.BaseGame.Shape
import Hardness.Feige.BaseGame.Source
import Hardness.Feige.BaseGame.TwoProver
import Hardness.Feige.Basic
import Hardness.Feige.Dinur.Chain
import Hardness.Feige.Dinur.ClauseWire
import Hardness.Feige.Dinur.FrontierWriter
import Hardness.Feige.Dinur.FrontierCorrect
import Hardness.Feige.Dinur.FrontierDegree
import Hardness.Feige.Dinur.ArithmeticFrontier
import Hardness.Feige.Dinur.FrontierFinite
import Hardness.Feige.Dinur.ListCNF
import Hardness.Feige.Regularization.Cyclic
import Hardness.Feige.Regularization.Indexed
import Hardness.Feige.Regularization.Reduction
import Hardness.Feige.Regularization.Regular
import Hardness.Feige.Regularization.Soundness
import Hardness.Feige.Theorem211.BoundedOccurrence
import Hardness.Feige.Theorem211.Codec
import Hardness.Feige.Theorem211.FinCarrierSource
import Hardness.Feige.Theorem211.GapSource
import Hardness.Feige.Theorem211.GraphToCNF

/-!
# Feige, *A threshold of ln n for approximating set cover*: §§2.1–2.2

This file imports every module of the `Hardness/Feige` component: Theorem 2.1.1 (MAX 3SAT-B
hardness, `Hardness.Feige.maxThreeSatB_gapHard`, proved from Dinur's gap graph), the regularisation
of a bounded-occurrence 3CNF formula into a 3CNF-5 formula behind Proposition 2.1.2
(`Hardness.Feige.gapThreeCNF5_hard`), and the clause–variable two-prover game of §2.2 with its
label-cover form (`Hardness.Feige.gapLabelCover_hard`).
-/
