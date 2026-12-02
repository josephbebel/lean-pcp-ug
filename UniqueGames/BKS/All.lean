import UniqueGames.BKS.Chart.AffineDecoder
import UniqueGames.BKS.Chart.DecoderTransport
import UniqueGames.BKS.Chart.Expansion
import UniqueGames.BKS.Chart.Homomorphism
import UniqueGames.BKS.Chart.LocalDensity
import UniqueGames.BKS.Chart.NiceSets
import UniqueGames.BKS.Chart.PairOrbit
import UniqueGames.BKS.GrassmannTest.AdjacentPairIncidence
import UniqueGames.BKS.GrassmannTest.AgrWithTransport
import UniqueGames.BKS.GrassmannTest.AgreementDecomposition
import UniqueGames.BKS.GrassmannTest.ChartAgreement
import UniqueGames.BKS.GrassmannTest.ChartIncidence
import UniqueGames.BKS.GrassmannTest.DecoderFixedFlag
import UniqueGames.BKS.GrassmannTest.EdgeAgreementTransport
import UniqueGames.BKS.GrassmannTest.FixedFlagAveraging
import UniqueGames.BKS.GrassmannTest.IntervalDensity
import UniqueGames.BKS.GrassmannTest.ProjectionIncidence
import UniqueGames.BKS.MainHypothesis
import UniqueGames.BKS.Shortcode.ExpansionToSoundness
import UniqueGames.BKS.Shortcode.FiberAveraging
import UniqueGames.BKS.Shortcode.Graph
import UniqueGames.BKS.Shortcode.Hypotheses
import UniqueGames.BKS.Shortcode.NiceSet
import UniqueGames.BKS.Shortcode.Uniquifying

/-!
# Barak–Kothari–Steurer, Small-set expansion in shortcode graph and the 2-to-2 conjecture (ITCS 2019)

Imports every module of the `UniqueGames/BKS` component: the shortcode graph and its small-set
expansion, the comparison of the shortcode test with the Grassmann test, and the resulting proof
of the Grassmann agreement hypothesis of Dinur–Khot–Kindler–Minzer–Safra (DKKMS)
(`UniqueGames.BKS.mainHypothesis`).
-/
