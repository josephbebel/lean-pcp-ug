import Slice.EnergyUpper.ProfileUpperDeficit

/-!
# Energy upper bound on the slice

Entry point for the energy upper bound on the slice `Slice n r`. It imports
`Slice.EnergyUpper.ProfileUpperDeficit`, whose main result `energy_profile_upper_deficit` states
that for `g : Slice n r → [0, 1]` and `1 < r < n`,

  `energy g ≤ (n - 1) / (n (n - r)²) · n · ∑ᵢ (1 - αᵢ)`,

where `αᵢ` is the conditional mean of `g` on the slices containing `i`.
-/

namespace Slice
section

end
end Slice
