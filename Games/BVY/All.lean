import Games.BVY.Biregular
import Games.BVY.BiregularGeneral
import Games.BVY.ClassicalFortification
import Games.BVY.Concat
import Games.BVY.ConcatBridge
import Games.BVY.ConcatTensor
import Games.BVY.EdgeRepeat
import Games.BVY.EdgeSubstrategy
import Games.BVY.ExpAverages
import Games.BVY.Expander
import Games.BVY.Fortified
import Games.BVY.InducedValue
import Games.BVY.MultiRound
import Games.BVY.PR1
import Games.BVY.PR2
import Games.BVY.Repetition
import Games.BVY.SpectralBridge
import Games.BVY.Substrategy

/-!
# Bavarian–Vidick–Yuen, parallel repetition via fortification

This file imports every module of the `Games/BVY` component, the classical sections of
Bavarian–Vidick–Yuen [BVY], *Parallel repetition via fortification: analytic view and the quantum
case* (arXiv:1603.05349): biregularization (Lemmas 2.8 and 2.10), analytic fortification
(Definition 3.1), concatenated games, the classical fortification theorem for spectral expanders
(Theorem 1.2), and the repetition results Theorem 3.3, Proposition 4.1 and Theorem 3.4.  The
quantum sections of the paper are not formalized.
-/
