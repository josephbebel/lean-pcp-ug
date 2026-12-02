import Games.DinurSteurer.Collision
import Games.DinurSteurer.CorrelatedSampling
import Games.DinurSteurer.Edge.Collision
import Games.DinurSteurer.Edge.CorrelatedSampling
import Games.DinurSteurer.Edge.Relaxation
import Games.DinurSteurer.Edge.Repetition
import Games.DinurSteurer.Edge.Tensor
import Games.DinurSteurer.Relaxation
import Games.DinurSteurer.Repetition
import Games.DinurSteurer.Tensor
import Games.DinurSteurer.ValueWitness

/-!
# Dinur–Steurer, analytical approach to parallel repetition

This file imports every module of the `Games/DinurSteurer` component, a formalization of
Dinur–Steurer, *Analytical approach to parallel repetition* (arXiv:1305.1979), for projection
games and hidden-edge games: the collision value, its relaxation, the correlated-sampling rounding
step, and the decay of the collision value of the `k`-fold parallel repetition
(`dinurSteurer_collisionValueSq_parallelRepeat_le_phi_pow`).
-/
