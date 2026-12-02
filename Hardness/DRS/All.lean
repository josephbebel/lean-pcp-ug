import Hardness.DRS.Alternation
import Hardness.DRS.Averaging
import Hardness.DRS.Cycle
import Hardness.DRS.CyclicStable
import Hardness.DRS.Kneser
import Hardness.DRS.OctahedralFan
import Hardness.DRS.Schrijver
import Hardness.DRS.Tucker

/-!
# Dinur–Regev–Smyth, §2: Kneser and Schrijver graphs

This file imports every module of the `Hardness/DRS` component, the formalization of §2 of
Irit Dinur, Oded Regev and Clifford Smyth, *The Hardness of 3-Uniform Hypergraph Coloring*:
Claim 2.1 (`Hardness.DRS.claim2_1`), the averaging Lemma 2.2 (`Hardness.DRS.lemma2_2`) and
Corollary 2.3 (`Hardness.DRS.corollary2_3`, and `Hardness.DRS.drs05_corollary2_3` in the form used
by `Hardness.FourToOne`).  These rest on Schrijver's theorem `Hardness.DRS.schrijver_lower_bound`
(`χ(SG(n,s)) ≥ n - 2s + 2`), proved by Meunier's combinatorial argument from the octahedral
Tucker lemma `Hardness.DRS.octahedral_tucker`, which is in turn derived from Ky Fan's lemma.
-/
