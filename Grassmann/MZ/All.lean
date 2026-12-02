import Grassmann.MZ.Basic
import Grassmann.MZ.Definitions
import Grassmann.MZ.NormalFormFiber
import Grassmann.MZ.PrefixNormalization
import Grassmann.MZ.RestrictionReduction
import Grassmann.MZ.RowConditioning
import Grassmann.MZ.RowProbability
import Grassmann.MZ.TR26179
import Grassmann.MZ.Transfer

/-!
# Minzer–Zheng, Near optimal alphabet-soundness tradeoff PCPs

Imports every module of the `Grassmann/MZ` component, which formalizes Lemma A.18 of
Minzer–Zheng (MZ), *Near optimal alphabet-soundness tradeoff PCPs* (JACM 73(4), 2026): Grassmann
pseudorandomness of a family of subspaces transfers to pseudorandomness of the induced function
on the bilinear scheme (`Grassmann.MZ.lemmaA18`).  It also proves the variant that Fei–Minzer–Wang,
*On the Hardness of 4-to-1 Games with Perfect Completeness* (ECCC TR26-179) cites as Lemma D.3
(`Grassmann.MZ.lemmaD3`), for that paper's two-sided pseudorandomness condition.
-/
