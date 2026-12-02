import Games.MRY.ConstraintGraphBridge
import Games.MRY.ContrivedPowering
import Games.MRY.FullRepetition
import Games.MRY.HadamardCarrier
import Games.MRY.NoGo
import Games.MRY.PrefixRandomCSP
import Games.MRY.PrefixRepetition
import Games.MRY.SharedCarrier
import Games.MRY.SharedCarrierBridge
import Games.MRY.SharedSimpleCarrier
import Games.MRY.SourceProfile
import Games.MRY.SourceProfileFull
import Games.MRY.SourceProfilePrefix
import Games.MRY.VertexTest

/-!
# Moshkovitz–Ramnarayan–Yuen, A no-go theorem for derandomized parallel repetition: beyond Feige–Kilian (arXiv:1607.07130)

Imports every module of the `Games/MRY` component, which formalizes the MRY obstruction in an
explicit-edge setting: a regular, mixing, fortified base game of low value admits no robust
embedding into a repeated game of small size blowup (`Games.EdgeGame.mry_no_robust_embedding`),
together with the random-CSP instantiations and the appendix's contrived graph-powering example.
-/
