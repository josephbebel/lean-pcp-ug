-- The `β = 1` variant of the weight-moment bound (the main chain uses the β-scaled `D0` bound).
import Gaussian.RobustBorell.Weight.MomentBetaOneSharp
import Gaussian.RobustBorell.Weight.BetaOneSharp

-- The coarse Section 6 chain, with a weaker bound than the paper's.
import Gaussian.RobustBorell.Assembly.CoarseChain

-- The energy upper bound `E[‖∇v_t‖₂^2] ≤ (k_t(t))^2`.
import Gaussian.RobustBorell.Assembly.EnergySaturation

/-!
# Auxiliary robust one-function Borell modules

This file imports modules of the component that the main robust Borell theorem does not use: the
`β = 1` weight-moment variant, the coarse Section 6 chain, and the energy upper bound.
-/
