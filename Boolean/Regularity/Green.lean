import UniqueGames.KhotODonnell.Analytic.NegProbOperator
import Boolean.Fourier.Restriction

/-!
# Green's regularity lemma for `F_2^n`, in the ε-flatness form

Khot–O'Donnell (*SDP gaps and UGC-hardness for Max-Cut-Gain*, §7.3) need a way to force *two*
functions to share an influential coordinate.  The tool is a twist on Green's Szemerédi
Regularity Lemma for `(Z/2Z)^n`: for every `f` there is a **bounded** set of coordinates `J` such
that, after fixing them, almost every restriction of `f` has *all* its level-1 Fourier
coefficients small.  The paper calls this "`f` is `ε`-flat for `J`".

The lemma is useful independently of the Grothendieck-constant material of §7: it applies
whenever an argument produces an influential coordinate for each of two functions separately and
needs them to agree.

## Results

* `chi_mix`, `fhat_restrict_singleton` — how characters and level-1 coefficients behave under
  fixing a set of coordinates.  The second says
  `(f_{x_J})^(i) = ∑_{T ⊆ J} f̂(T ∪ {i}) χ_T(x)`, which is the whole content.
* `energy_insert_sub_eq_avg_sq` — **the increment identity**
  `Φ(J ∪ {i}) - Φ(J) = 𝔼_x[ (f_{x_J})^(i)² ]`, where `Φ(J) = ∑_{S ⊆ J} f̂(S)²` is the energy.
  Adding a coordinate to `J` buys exactly the average squared level-1 coefficient it carries.
* `isFlatFor_of_avg_level1Mass_lt` — **the stopping criterion**: once the total level-1 mass
  outside `J` drops below `ε³`, `f` is `ε`-flat for `J`.  Markov plus the observation that a
  single coefficient above `ε` already puts the total mass above `ε²`.
* `avg_level1Mass_ge_of_not_flat` — the converse: if `f` is not flat for `J`, there is `ε³` of
  energy still to buy.
* `energy_union_ge` — **superadditivity**: adjoining a *set* of coordinates gains at least the sum
  of what each gains alone, because the frequencies they contribute are pairwise disjoint.
* `exists_refine_of_not_flat` — **one round**: not flat for `J` ⟹ at most `2^{|J|}` new
  coordinates buy `ε³`.  The `2^{|J|}` is unavoidable and is where the tower comes from: a witness
  coordinate must be chosen for each *bad restriction*, and by `fhat_restrict_singleton` the
  restricted level-1 coefficients depend on `x` only through its `J`-coordinates, so there are at
  most `2^{|J|}` distinct choices.
* `exists_flat_coords` — **the regularity theorem of §7.3**, with `W ε = towerFrom 0 ⌈ε^{-3}⌉`:
  the energy is bounded by `1` and each round buys `ε³`, so there are at most `ε^{-3}` rounds,
  each of which can take `|J|` to `|J| + 2^{|J|}`.  That tower is why the paper states `W` as an
  abstract "universal function" rather than a formula.
-/

namespace Boolean
open UniqueGames.KhotODonnell

open Cube

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Fixing a set of coordinates

`Boolean.Cube.mix`, `Boolean.Cube.restrict` and `Boolean.Cube.chi_mix` live in
`Boolean.Fourier.Restriction`: they are generic (the cube is a product space) and are shared with
the independence results there. -/

/-! ## Level-1 coefficients of a restriction -/

/-- The frequencies `S` with `S \ J = {i}` are exactly `insert i T` for `T ⊆ J`. -/
lemma filter_sdiff_eq_singleton {J : Finset ι} {i : ι} (hi : i ∉ J) :
    (Finset.univ.filter fun S : Finset ι => S \ J = {i}) = J.powerset.image (insert i) := by
  classical
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powerset]
  constructor
  · intro h
    refine ⟨S ∩ J, Finset.inter_subset_right, ?_⟩
    rw [Finset.insert_eq]
    have hu := Finset.sdiff_union_inter S J
    rw [h] at hu
    exact hu
  · rintro ⟨T, hT, rfl⟩
    have hiT : i ∉ T := fun hc => hi (hT hc)
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj1, hj2⟩
      rcases hj1 with rfl | hj1
      · rfl
      · exact absurd (hT hj1) hj2
    · rintro rfl
      exact ⟨Or.inl rfl, hi⟩

/-- **How level-1 coefficients behave under fixing coordinates.**

`(f_{x_J})^(i) = ∑_{T ⊆ J} f̂(T ∪ {i}) χ_T(x)`: the restricted coefficient at `i` is itself a
function of `x` whose Fourier support sits inside `J`, with coefficients read off from the
level-`(|T|+1)` coefficients of `f`. -/
theorem fhat_restrict_singleton {J : Finset ι} {i : ι} (hi : i ∉ J) (f : Ω ι → ℝ) (x : Ω ι) :
    fhat (restrict J x f) ({i} : Finset ι)
      = ∑ T ∈ J.powerset, fhat f (insert i T) * χ T x := by
  classical
  have hexp : ∀ y : Ω ι, restrict J x f y * χ ({i} : Finset ι) y
      = ∑ S : Finset ι, fhat f S * χ (S ∩ J) x * (χ (S \ J) y * χ ({i} : Finset ι) y) := by
    intro y
    show f (mix J x y) * χ ({i} : Finset ι) y = _
    rw [show f (mix J x y) = ∑ S : Finset ι, fhat f S * χ S (mix J x y) from
      congrFun (fourier_expand f) (mix J x y), Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_mix]
    ring
  calc fhat (restrict J x f) ({i} : Finset ι)
      = avg (fun y => ∑ S : Finset ι,
          fhat f S * χ (S ∩ J) x * (χ (S \ J) y * χ ({i} : Finset ι) y)) :=
        congrArg avg (funext hexp)
    _ = ∑ S : Finset ι, avg (fun y =>
          fhat f S * χ (S ∩ J) x * (χ (S \ J) y * χ ({i} : Finset ι) y)) :=
        avg_sum Finset.univ _
    _ = ∑ S : Finset ι, fhat f S * χ (S ∩ J) x * (if S \ J = {i} then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [avg_const_mul, χ_orthonormal]
    _ = ∑ S ∈ Finset.univ.filter fun S : Finset ι => S \ J = {i},
          fhat f S * χ (S ∩ J) x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs <;> ring
    _ = ∑ T ∈ J.powerset, fhat f (insert i T) * χ T x := by
        rw [filter_sdiff_eq_singleton hi]
        rw [Finset.sum_image fun a ha b hb hab => by
          have hia : i ∉ a := fun hc => hi ((Finset.mem_powerset.mp ha) hc)
          have hib : i ∉ b := fun hc => hi ((Finset.mem_powerset.mp hb) hc)
          rw [← Finset.erase_insert hia, ← Finset.erase_insert hib, hab]]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hT' : T ⊆ J := Finset.mem_powerset.mp hT
        have hiT : i ∉ T := fun hc => hi (hT' hc)
        congr 2
        ext j
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hj1 | hj1, hj2⟩
          · exact absurd (hj1 ▸ hj2) hi
          · exact hj1
        · intro hj
          exact ⟨Or.inr hj, hT' hj⟩

/-! ## Energy -/

/-- The **energy** of `f` at `J`: the Fourier mass sitting inside `J`.  Equivalently the squared
`L²` norm of the conditional expectation of `f` given the `J`-coordinates. -/
def energy (f : Ω ι → ℝ) (J : Finset ι) : ℝ := ∑ S ∈ J.powerset, fhat f S ^ 2

lemma energy_nonneg (f : Ω ι → ℝ) (J : Finset ι) : 0 ≤ energy f J :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The energy never exceeds `‖f‖₂² ≤ 1`. -/
lemma energy_le_one {f : Ω ι → ℝ} (hf : ∀ x, |f x| ≤ 1) (J : Finset ι) : energy f J ≤ 1 := by
  classical
  have h1 : energy f J ≤ ∑ S : Finset ι, fhat f S ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [parseval_coeffs] at h1
  exact le_trans h1 (ip_self_le_one hf)

/-- Splitting the powerset when a coordinate is added. -/
lemma energy_insert {J : Finset ι} {i : ι} (hi : i ∉ J) (f : Ω ι → ℝ) :
    energy f (insert i J) = energy f J + ∑ T ∈ J.powerset, fhat f (insert i T) ^ 2 := by
  classical
  rw [energy, Finset.powerset_insert]
  rw [Finset.sum_union]
  · congr 1
    rw [Finset.sum_image fun a ha b hb hab => by
      have hia : i ∉ a := fun hc => hi ((Finset.mem_powerset.mp ha) hc)
      have hib : i ∉ b := fun hc => hi ((Finset.mem_powerset.mp hb) hc)
      rw [← Finset.erase_insert hia, ← Finset.erase_insert hib, hab]]
  · rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS'
    exact hi ((Finset.mem_powerset.mp hS) (Finset.mem_insert_self i T))

/-- **The increment identity.**  Adding a coordinate to `J` buys exactly the average squared
level-1 coefficient that coordinate carries in the restrictions. -/
theorem energy_insert_sub_eq_avg_sq {J : Finset ι} {i : ι} (hi : i ∉ J) (f : Ω ι → ℝ) :
    energy f (insert i J) - energy f J
      = avg (fun x => fhat (restrict J x f) ({i} : Finset ι) ^ 2) := by
  classical
  rw [energy_insert hi]
  have hsq : ∀ x : Ω ι, fhat (restrict J x f) ({i} : Finset ι) ^ 2
      = ∑ T ∈ J.powerset, ∑ T' ∈ J.powerset,
          (fhat f (insert i T) * fhat f (insert i T')) * (χ T x * χ T' x) := by
    intro x
    rw [fhat_restrict_singleton hi, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun T' _ => by ring
  rw [congrArg avg (funext hsq)]
  rw [avg_sum J.powerset _]
  have hinner : ∀ T ∈ J.powerset,
      avg (fun x => ∑ T' ∈ J.powerset,
        (fhat f (insert i T) * fhat f (insert i T')) * (χ T x * χ T' x))
        = fhat f (insert i T) ^ 2 := by
    intro T hT
    rw [avg_sum J.powerset _]
    rw [Finset.sum_eq_single T]
    · rw [avg_const_mul, χ_orthonormal]
      simp [sq]
    · intro T' _ hT'
      rw [avg_const_mul, χ_orthonormal]
      simp [Ne.symm hT']
    · intro hcon
      exact absurd hT hcon
  rw [Finset.sum_congr rfl hinner]
  ring

/-! ## Flatness and the stopping criterion -/

/-- The total level-1 mass of a restriction, outside `J`. -/
def level1Mass (J : Finset ι) (f : Ω ι → ℝ) (x : Ω ι) : ℝ :=
  ∑ i ∈ Jᶜ, fhat (restrict J x f) ({i} : Finset ι) ^ 2

lemma level1Mass_nonneg (J : Finset ι) (f : Ω ι → ℝ) (x : Ω ι) : 0 ≤ level1Mass J f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **`f` is `ε`-flat for `J`** (Khot–O'Donnell §7.3): for all but an `ε` fraction of the
restrictions `x_J`, every coordinate outside `J` has level-1 coefficient at most `ε`. -/
def IsFlatFor (f : Ω ι → ℝ) (eps : ℝ) (J : Finset ι) : Prop :=
  avg (fun x => if ∃ i ∈ Jᶜ, eps < |fhat (restrict J x f) ({i} : Finset ι)| then (1 : ℝ) else 0)
    ≤ eps

/-- Markov's inequality for the uniform average. -/
lemma avg_indicator_lt_of_avg_lt {g : Ω ι → ℝ} (hg : ∀ x, 0 ≤ g x) {c d : ℝ} (hc : 0 < c)
    (h : avg g < d) :
    avg (fun x => if c ≤ g x then (1 : ℝ) else 0) < d / c := by
  have hpt : ∀ x : Ω ι, (if c ≤ g x then (1 : ℝ) else 0) ≤ g x / c := by
    intro x
    split_ifs with hx
    · rw [le_div_iff₀ hc]; linarith
    · exact div_nonneg (hg x) (le_of_lt hc)
  have hle : avg (fun x => if c ≤ g x then (1 : ℝ) else 0) ≤ avg (fun x => g x / c) :=
    avg_le_avg hpt
  have heq : avg (fun x => g x / c) = avg g / c := by
    have h1 : (fun x : Ω ι => g x / c) = (fun x : Ω ι => c⁻¹ * g x) :=
      funext fun x => by ring
    rw [h1, avg_const_mul]
    ring
  rw [heq] at hle
  calc avg (fun x => if c ≤ g x then (1 : ℝ) else 0) ≤ avg g / c := hle
    _ < d / c := by exact div_lt_div_of_pos_right h hc

/-- **The stopping criterion.**  Once the average total level-1 mass outside `J` has dropped below
`ε³`, `f` is `ε`-flat for `J`.

Two steps: a single coefficient above `ε` already puts the whole mass above `ε²`, and Markov turns
an `ε³` bound on the average mass into an `ε` bound on the probability of exceeding `ε²`. -/
theorem isFlatFor_of_avg_level1Mass_lt {f : Ω ι → ℝ} {eps : ℝ} (heps : 0 < eps) {J : Finset ι}
    (h : avg (level1Mass J f) < eps ^ 3) : IsFlatFor f eps J := by
  classical
  have hpt : ∀ x : Ω ι,
      (if ∃ i ∈ Jᶜ, eps < |fhat (restrict J x f) ({i} : Finset ι)| then (1 : ℝ) else 0)
        ≤ if eps ^ 2 ≤ level1Mass J f x then (1 : ℝ) else 0 := by
    intro x
    split_ifs with h1 h2
    · exact le_refl 1
    · exfalso
      obtain ⟨i, hi, hgt⟩ := h1
      refine h2 ?_
      have hterm : eps ^ 2 ≤ fhat (restrict J x f) ({i} : Finset ι) ^ 2 := by
        nlinarith [abs_nonneg (fhat (restrict J x f) ({i} : Finset ι)),
          sq_abs (fhat (restrict J x f) ({i} : Finset ι)), heps]
      refine le_trans hterm ?_
      exact Finset.single_le_sum
        (f := fun j : ι => fhat (restrict J x f) ({j} : Finset ι) ^ 2)
        (fun j _ => sq_nonneg _) hi
    · norm_num
    · exact le_refl 0
  have hmarkov := avg_indicator_lt_of_avg_lt (g := level1Mass J f)
    (level1Mass_nonneg J f) (c := eps ^ 2) (d := eps ^ 3) (by positivity) h
  have hcube : eps ^ 3 / eps ^ 2 = eps := by
    field_simp
  rw [hcube] at hmarkov
  exact le_trans (avg_le_avg hpt) (le_of_lt hmarkov)

/-- **The energy-gain criterion**, the exact converse of `isFlatFor_of_avg_level1Mass_lt`.  If `f`
is *not* `ε`-flat for `J`, the average level-1 mass outside `J` is at least `ε³` — so by
`energy_insert_sub_eq_avg_sq` there is `ε³` of energy still to be bought.

Together the two lemmas are the full dichotomy the iteration runs on: at each stage either `f` is
already flat, or the energy can be increased by `ε³`, and the energy is bounded by `1`. -/
theorem avg_level1Mass_ge_of_not_flat {f : Ω ι → ℝ} {eps : ℝ} (heps : 0 < eps) {J : Finset ι}
    (h : ¬ IsFlatFor f eps J) : eps ^ 3 ≤ avg (level1Mass J f) := by
  classical
  have hgt : eps < avg (fun x =>
      if ∃ i ∈ Jᶜ, eps < |fhat (restrict J x f) ({i} : Finset ι)| then (1 : ℝ) else 0) :=
    not_le.mp h
  have hpt : ∀ x : Ω ι,
      eps ^ 2 * (if ∃ i ∈ Jᶜ, eps < |fhat (restrict J x f) ({i} : Finset ι)| then (1 : ℝ) else 0)
        ≤ level1Mass J f x := by
    intro x
    split_ifs with hx
    · obtain ⟨i, hi, hgti⟩ := hx
      have hterm : eps ^ 2 ≤ fhat (restrict J x f) ({i} : Finset ι) ^ 2 := by
        nlinarith [abs_nonneg (fhat (restrict J x f) ({i} : Finset ι)),
          sq_abs (fhat (restrict J x f) ({i} : Finset ι)), heps]
      refine le_trans (by linarith) (le_trans hterm ?_)
      exact Finset.single_le_sum
        (f := fun j : ι => fhat (restrict J x f) ({j} : Finset ι) ^ 2)
        (fun j _ => sq_nonneg _) hi
    · rw [mul_zero]
      exact level1Mass_nonneg J f x
  have havg := avg_le_avg hpt
  rw [avg_const_mul] at havg
  nlinarith [havg, hgt, heps]

/-! ## The iteration -/

omit [Fintype ι] in
/-- Restricting only looks at the coordinates in `J`. -/
lemma restrict_congr {J : Finset ι} {x y : Ω ι} (h : ∀ i ∈ J, x i = y i) (f : Ω ι → ℝ) :
    restrict J x f = restrict J y f := by
  funext z
  show f (mix J x z) = f (mix J y z)
  congr 1
  funext i
  by_cases hi : i ∈ J
  · simp [mix, hi, h i hi]
  · simp [mix, hi]

/-- **Superadditivity of the energy increment.**  Adjoining a whole set of new coordinates gains at
least the sum of what each would gain on its own, because the frequencies the coordinates
contribute are pairwise disjoint: a frequency `T ∪ {i}` with `T ⊆ J` determines `i`. -/
lemma energy_union_ge (f : Ω ι → ℝ) {J : Finset ι} :
    ∀ S : Finset ι, Disjoint J S →
      energy f J + ∑ i ∈ S, (energy f (insert i J) - energy f J) ≤ energy f (J ∪ S) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert j S' hj ih =>
      intro hdisj
      have hjJ : j ∉ J := fun hc =>
        (Finset.disjoint_left.mp hdisj) hc (Finset.mem_insert_self j S')
      have hdisj' : Disjoint J S' :=
        hdisj.mono_right (Finset.subset_insert j S')
      have hjJS : j ∉ J ∪ S' := by
        simp only [Finset.mem_union]
        rintro (hc | hc)
        · exact hjJ hc
        · exact hj hc
      have hgain : energy f (insert j J) - energy f J
          = ∑ T ∈ J.powerset, fhat f (insert j T) ^ 2 := by
        rw [energy_insert hjJ]; ring
      have hsub : ∑ T ∈ J.powerset, fhat f (insert j T) ^ 2
          ≤ ∑ T ∈ (J ∪ S').powerset, fhat f (insert j T) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.powerset_mono.mpr Finset.subset_union_left) fun _ _ _ => sq_nonneg _
      have hunion : J ∪ insert j S' = insert j (J ∪ S') := by
        ext a; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [hunion, energy_insert hjJS, Finset.sum_insert hj]
      have hih := ih hdisj'
      rw [hgain]
      linarith

/-- **One round of the refinement.**

If `f` is not `ε`-flat for `J`, then adjoining at most `2^{|J|}` new coordinates buys `ε³` of
energy.  The `2^{|J|}` is where the tower comes from: a witness coordinate has to be chosen for
each *bad restriction*, and the restricted level-1 coefficients depend on `x` only through its `J`
coordinates (`fhat_restrict_singleton`), so there are at most `2^{|J|}` distinct choices to make.

The `ε³` is `ε² · ε`: each bad restriction contributes at least `ε²` at its own witness, and an
`ε` fraction of restrictions are bad. -/
lemma exists_refine_of_not_flat {f : Ω ι → ℝ} {eps : ℝ} (heps : 0 < eps) {J : Finset ι}
    (h : ¬ IsFlatFor f eps J) :
    ∃ S : Finset ι, Disjoint J S ∧ S.card ≤ 2 ^ J.card ∧
      energy f J + eps ^ 3 ≤ energy f (J ∪ S) := by
  classical
  have hbadavg : eps < avg (fun x : Ω ι =>
      if ∃ i ∈ Jᶜ, eps < |fhat (restrict J x f) ({i} : Finset ι)| then (1 : ℝ) else 0) :=
    not_le.mp h
  -- at least one restriction is bad, which in particular inhabits `ι`
  obtain ⟨x₀, i₀, hi₀, -⟩ : ∃ x : Ω ι, ∃ i ∈ Jᶜ,
      eps < |fhat (restrict J x f) ({i} : Finset ι)| := by
    by_contra hcon
    have hzero : ∀ x : Ω ι,
        (if ∃ i ∈ Jᶜ, eps < |fhat (restrict J x f) ({i} : Finset ι)| then (1 : ℝ) else 0) = 0 := by
      intro x
      split_ifs with hp
      · exact absurd ⟨x, hp⟩ hcon
      · rfl
    rw [congrArg avg (funext hzero)] at hbadavg
    have hz : avg (fun _ : Ω ι => (0 : ℝ)) = 0 := by simp [avg]
    rw [hz] at hbadavg
    linarith
  clear x₀
  -- a witness coordinate for each bad *pattern* on `J`
  have hwit : ∀ A : Finset ι, ∃ i : ι,
      ((∃ i' ∈ Jᶜ, eps < |fhat (restrict J (fun j => decide (j ∈ A)) f) ({i'} : Finset ι)|) →
        i ∈ Jᶜ ∧ eps < |fhat (restrict J (fun j => decide (j ∈ A)) f) ({i} : Finset ι)|) := by
    intro A
    by_cases hb : ∃ i' ∈ Jᶜ, eps < |fhat (restrict J (fun j => decide (j ∈ A)) f) ({i'} : Finset ι)|
    · obtain ⟨i, hi, hlt⟩ := hb
      exact ⟨i, fun _ => ⟨hi, hlt⟩⟩
    · exact ⟨i₀, fun hc => absurd hc hb⟩
  choose w hw using hwit
  refine ⟨(J.powerset.filter fun A => ∃ i' ∈ Jᶜ,
      eps < |fhat (restrict J (fun j => decide (j ∈ A)) f) ({i'} : Finset ι)|).image w, ?_, ?_, ?_⟩
  · -- the new coordinates avoid `J`
    rw [Finset.disjoint_right]
    intro i hi hiJ
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_compl.mp (hw A (Finset.mem_filter.mp hA).2).1) hiJ
  · -- at most one new coordinate per pattern on `J`
    calc ((J.powerset.filter fun A => ∃ i' ∈ Jᶜ,
            eps < |fhat (restrict J (fun j => decide (j ∈ A)) f) ({i'} : Finset ι)|).image w).card
        ≤ (J.powerset.filter fun A => ∃ i' ∈ Jᶜ,
            eps < |fhat (restrict J (fun j => decide (j ∈ A)) f) ({i'} : Finset ι)|).card :=
          Finset.card_image_le
      _ ≤ J.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ J.card := Finset.card_powerset J
  · -- the energy gain
    set S : Finset ι := (J.powerset.filter fun A => ∃ i' ∈ Jᶜ,
      eps < |fhat (restrict J (fun j => decide (j ∈ A)) f) ({i'} : Finset ι)|).image w with hSdef
    have hSc : ∀ i ∈ S, i ∈ Jᶜ := by
      intro i hi
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hi
      exact (hw A (Finset.mem_filter.mp hA).2).1
    have hdisj : Disjoint J S := by
      rw [Finset.disjoint_right]
      exact fun i hi hiJ => (Finset.mem_compl.mp (hSc i hi)) hiJ
    have hpt : ∀ x : Ω ι, eps ^ 2 *
        (if ∃ i ∈ Jᶜ, eps < |fhat (restrict J x f) ({i} : Finset ι)| then (1 : ℝ) else 0)
          ≤ ∑ i ∈ S, fhat (restrict J x f) ({i} : Finset ι) ^ 2 := by
      intro x
      split_ifs with hb
      · rw [mul_one]
        have hagree : ∀ i ∈ J,
            (fun j => decide (j ∈ J.filter fun j => x j = true) : Ω ι) i = x i := by
          intro i hi
          by_cases hxi : x i = true <;> simp [Finset.mem_filter, hi, hxi]
        have hres : restrict J (fun j => decide (j ∈ J.filter fun j => x j = true)) f
            = restrict J x f := restrict_congr hagree f
        have hbA : ∃ i' ∈ Jᶜ, eps <
            |fhat (restrict J (fun j => decide (j ∈ J.filter fun j => x j = true)) f)
              ({i'} : Finset ι)| := by rw [hres]; exact hb
        have hmem : (J.filter fun j => x j = true) ∈ J.powerset.filter fun A =>
            ∃ i' ∈ Jᶜ, eps <
              |fhat (restrict J (fun j => decide (j ∈ A)) f) ({i'} : Finset ι)| :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hbA⟩
        have hwS : w (J.filter fun j => x j = true) ∈ S := Finset.mem_image_of_mem w hmem
        have hlt := (hw _ hbA).2
        rw [hres] at hlt
        have hsq : eps ^ 2
            ≤ fhat (restrict J x f) ({w (J.filter fun j => x j = true)} : Finset ι) ^ 2 := by
          nlinarith [abs_nonneg (fhat (restrict J x f)
              ({w (J.filter fun j => x j = true)} : Finset ι)),
            sq_abs (fhat (restrict J x f) ({w (J.filter fun j => x j = true)} : Finset ι)), heps]
        have hle := Finset.single_le_sum
          (f := fun j : ι => fhat (restrict J x f) ({j} : Finset ι) ^ 2)
          (fun j _ => sq_nonneg _) hwS
        exact le_trans hsq hle
      · rw [mul_zero]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have havg := avg_le_avg hpt
    rw [avg_const_mul, avg_sum S _] at havg
    have hgain : ∀ i ∈ S, avg (fun x => fhat (restrict J x f) ({i} : Finset ι) ^ 2)
        = energy f (insert i J) - energy f J := fun i hi =>
      (energy_insert_sub_eq_avg_sq (Finset.mem_compl.mp (hSc i hi)) f).symm
    rw [Finset.sum_congr rfl hgain] at havg
    have hkey : eps ^ 3 ≤ ∑ i ∈ S, (energy f (insert i J) - energy f J) := by
      nlinarith [havg, hbadavg, heps]
    have := energy_union_ge f S hdisj
    linarith

/-! ## The bound on `|J|`

Each round can multiply the size of `J` exponentially, and there are at most `ε^{-3}` rounds, so
the bound is a tower.  `towerFrom c k` is `c` after `k` rounds. -/

/-- `k` rounds of refinement starting from `c` coordinates. -/
def towerFrom : ℕ → ℕ → ℕ
  | c, 0 => c
  | c, (k + 1) => towerFrom (c + 2 ^ c) k

lemma le_towerFrom (c k : ℕ) : c ≤ towerFrom c k := by
  induction k generalizing c with
  | zero => exact le_rfl
  | succ k ih =>
      exact le_trans (Nat.le_add_right c (2 ^ c)) (ih (c + 2 ^ c))

lemma towerFrom_mono {c c' : ℕ} (h : c ≤ c') (k : ℕ) : towerFrom c k ≤ towerFrom c' k := by
  induction k generalizing c c' with
  | zero => exact h
  | succ k ih =>
      exact ih (Nat.add_le_add h (Nat.pow_le_pow_right (by norm_num) h))

/-- **The iteration.**  If `1 ≤ energy f J + k ε³`, then `f` is `ε`-flat for some set `J'` with
`|J'| ≤ towerFrom |J| k`.

The base case `k = 0` holds because `f` must already be flat: one more round of
`exists_refine_of_not_flat` would push the energy above `1`. -/
lemma exists_flat_of_energy_budget {f : Ω ι → ℝ} (hf : ∀ x, |f x| ≤ 1) {eps : ℝ} (heps : 0 < eps) :
    ∀ (k : ℕ) (J : Finset ι), 1 ≤ energy f J + (k : ℝ) * eps ^ 3 →
      ∃ J' : Finset ι, J'.card ≤ towerFrom J.card k ∧ IsFlatFor f eps J' := by
  intro k
  induction k with
  | zero =>
      intro J hJ
      refine ⟨J, le_rfl, ?_⟩
      by_contra hnf
      obtain ⟨S, -, -, hgain⟩ := exists_refine_of_not_flat heps hnf
      have hone := energy_le_one hf (J ∪ S)
      have h0 : (1 : ℝ) ≤ energy f J := by simpa using hJ
      have h3 : (0 : ℝ) < eps ^ 3 := by positivity
      linarith
  | succ k ih =>
      intro J hJ
      by_cases hflat : IsFlatFor f eps J
      · exact ⟨J, le_towerFrom _ _, hflat⟩
      · obtain ⟨S, hdisj, hcard, hgain⟩ := exists_refine_of_not_flat heps hflat
        have hnext : 1 ≤ energy f (J ∪ S) + (k : ℝ) * eps ^ 3 := by
          push_cast at hJ
          linarith
        obtain ⟨J', hJ'card, hJ'flat⟩ := ih (J ∪ S) hnext
        refine ⟨J', le_trans hJ'card ?_, hJ'flat⟩
        have hcu : (J ∪ S).card ≤ J.card + 2 ^ J.card :=
          le_trans (Finset.card_union_le J S) (Nat.add_le_add_left hcard _)
        exact towerFrom_mono hcu k

/-- **Green's regularity lemma in ε-flatness form** (Khot–O'Donnell, the regularity theorem of
§7.3).

There is a universal function `W` such that for `0 < ε < 1/2`, every `f : {±1}ⁿ → [-1,1]` is
`ε`-flat for some set of at most `W(ε)` coordinates.

`W ε = towerFrom 0 ⌈ε^{-3}⌉`: the energy is bounded by `1` and each round of
`exists_refine_of_not_flat` buys `ε³`, so there are at most `ε^{-3}` rounds; each round can take
`|J|` to `|J| + 2^{|J|}`, so the bound is a tower of that height.  This is why the paper states `W`
as an abstract "universal function" rather than a formula.

Stated over `Fin n` so that `W` is quantified once, outside the number of coordinates; a
per-`n` function would not be the theorem. -/
theorem exists_flat_coords :
    ∃ W : ℝ → ℕ, ∀ (n : ℕ) (f : Ω (Fin n) → ℝ), (∀ x, |f x| ≤ 1) →
      ∀ eps : ℝ, 0 < eps → eps < 1 / 2 →
        ∃ J : Finset (Fin n), J.card ≤ W eps ∧ IsFlatFor f eps J := by
  refine ⟨fun eps => towerFrom 0 ⌈1 / eps ^ 3⌉₊, ?_⟩
  intro n f hf eps heps _
  have h3 : (0 : ℝ) < eps ^ 3 := by positivity
  have hbudget : 1 ≤ energy f (∅ : Finset (Fin n)) + ((⌈1 / eps ^ 3⌉₊ : ℕ) : ℝ) * eps ^ 3 := by
    have h1 : (1 : ℝ) / eps ^ 3 ≤ ((⌈1 / eps ^ 3⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ h3] at h1
    have h4 : 0 ≤ energy f (∅ : Finset (Fin n)) := energy_nonneg f ∅
    linarith
  obtain ⟨J, hJcard, hJflat⟩ :=
    exists_flat_of_energy_budget hf heps ⌈1 / eps ^ 3⌉₊ (∅ : Finset (Fin n)) hbudget
  exact ⟨J, by simpa using hJcard, hJflat⟩

end

end Boolean
