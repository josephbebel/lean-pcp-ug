import Expanders.Cheeger.BoundaryDifference
import Expanders.Cheeger.Finite

/-!
# Expanders: Cheeger's inequality for finite reversible Markov kernels

Imports every module of the `Expanders.Cheeger` component: finite reversible kernels, their
Dirichlet form and conductance, and the finite Cheeger inequality
(`Expanders.Cheeger.ReversibleKernel.cheegerInequalityAt_of_conductanceAtLeast`): conductance at
least `Φ` gives a Poincaré inequality with constant `Φ^2/2`.  This is the Cheeger lemma used in
Mossel's "Gaussian bounds for noise correlation of functions" (component `Invariance.Mossel`).
-/
