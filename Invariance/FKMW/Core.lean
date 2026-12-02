import Invariance.FKMW.Main
import Invariance.FKMW.Theorem.TexCubeInfluence
import Invariance.FKMW.LevyDistance

/-!
# Invariance principle on the slice: core results

This module re-exports the core theorems of Filmus–Kindler–Mossel–Wimmer, *Invariance principle
on the slice* (CCC 2016): the invariance principle and the Lévy-distance corollary. It excludes
the CDF-distance corollaries, which also depend on the Carbery–Wright anti-concentration
inequality for Gaussian polynomials.

The re-exported theorems are:

* `Invariance.FKMW.thm_invariance`
* `Invariance.FKMW.thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_tex_cubeInfluence`
* `Invariance.FKMW.cor_levy_distance`
-/
