import UniqueGames.Makarychev.Basic
import UniqueGames.Makarychev.Grid
import UniqueGames.Makarychev.Main
import UniqueGames.Makarychev.Normalization
import UniqueGames.Makarychev.Rounding
import UniqueGames.Makarychev.Sampling

/-!
# Makarychev–Makarychev, how to play unique games on expanders (arXiv:0903.0367)

Imports every module of the `UniqueGames/Makarychev` component, the formalization of
K. Makarychev and Y. Makarychev, *How to Play Unique Games on Expanders*: given a solution of
SDP value `1 − ε` for a unique game with uniform vertex marginals and edge expansion `h`, with
`ε/λ` below a constant (`λ` the spectral gap), there is a labeling of value at least `1 − C·ε/h`
(`UniqueGames.Makarychev.main_theorem`).
-/
