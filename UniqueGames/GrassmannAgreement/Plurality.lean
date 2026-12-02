import UniqueGames.GrassmannAgreement.LocalMajorityConsistency

/-!
# Plurality decoding for agreement tests

This file proves the averaging step behind the plurality argument in the Grassmann agreement test,
for an abstract finite family of faces `S`, patches `W` over each face, and local values
`val S W`. If `plurality S` is a most frequent local value on each face, then the incidence
agreement with `plurality` (a random patch over a random face agrees with the plurality value) is
at least the pair agreement (two independent patches over a random face agree)
(`plurality_incidence_agreement_ge_pair_agreement_of_max`). Combined with
`finite_incidence_consistency_mass_ge_incidence_sq`, pair agreement at least `θ` gives
consistency mass at least `θ ^ 2` (`exists_plurality_local_consistency_mass_ge_pair_agreement_sq`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

/-- The fraction of patches `W` over the face `S` whose local value `val S W` equals `v`. -/
def faceValueMass
    {Face : Type*} [Fintype Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)]
    (Value : Face → Type*) [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (S : Face) (v : Value S) : ℝ :=
  Probability.avg fun W : PatchOver S => if v = val S W then (1 : ℝ) else 0

/-- Pair agreement obtained by sampling a face and two independent patches over it. -/
def dependentPairAgreement
    {Face : Type*} [Fintype Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)]
    (Value : Face → Type*) [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S) : ℝ :=
  Probability.avg fun S : Face =>
    Probability.avg fun W₁ : PatchOver S =>
      Probability.avg fun W₂ : PatchOver S =>
        if val S W₁ = val S W₂ then (1 : ℝ) else 0

/-- Incidence agreement with a face labelling `plurality`: the probability, over a uniform face
`S` and a uniform patch `W` over it, that `val S W = plurality S`. -/
def dependentIncidenceAgreement
    {Face : Type*} [Fintype Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)]
    (Value : Face → Type*) [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (plurality : ∀ S, Value S) : ℝ :=
  Probability.avg fun S : Face => faceValueMass PatchOver Value val S (plurality S)

lemma exists_faceValueMass_max
    {Face : Type*} [Fintype Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)]
    (Value : Face → Type*) [∀ S, Fintype (Value S)] [∀ S, Nonempty (Value S)]
    [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (S : Face) :
    ∃ v : Value S,
      ∀ w : Value S,
        faceValueMass PatchOver Value val S w ≤ faceValueMass PatchOver Value val S v := by
  classical
  rcases Finset.exists_max_image
      (s := (Finset.univ : Finset (Value S)))
      (f := fun v : Value S => faceValueMass PatchOver Value val S v)
      (h := Finset.univ_nonempty) with ⟨v, _hv, hmax⟩
  exact ⟨v, fun w => hmax w (Finset.mem_univ w)⟩

/-- A plurality value on the face `S`: a value of maximal `faceValueMass`, chosen with
`Classical.choose`. -/
noncomputable def dependentPlurality
    {Face : Type*} [Fintype Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)]
    (Value : Face → Type*) [∀ S, Fintype (Value S)] [∀ S, Nonempty (Value S)]
    [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (S : Face) : Value S :=
  Classical.choose (exists_faceValueMass_max PatchOver Value val S)

lemma dependentPlurality_spec
    {Face : Type*} [Fintype Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)]
    (Value : Face → Type*) [∀ S, Fintype (Value S)] [∀ S, Nonempty (Value S)]
    [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (S : Face) (v : Value S) :
    faceValueMass PatchOver Value val S v ≤
      faceValueMass PatchOver Value val S (dependentPlurality PatchOver Value val S) :=
  Classical.choose_spec (exists_faceValueMass_max PatchOver Value val S) v

lemma dependentPairAgreement_face_eq_avg_valueMass
    {Face : Type*} [Fintype Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)]
    (Value : Face → Type*) [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (S : Face) :
    Probability.avg (fun W₁ : PatchOver S =>
      Probability.avg (fun W₂ : PatchOver S =>
        if val S W₁ = val S W₂ then (1 : ℝ) else 0)) =
      Probability.avg (fun W₁ : PatchOver S =>
        faceValueMass PatchOver Value val S (val S W₁)) := by
  apply Probability.avg_eq_of_const
  intro W₁
  unfold faceValueMass
  apply Probability.avg_eq_of_const
  intro W₂
  by_cases h : val S W₁ = val S W₂
  · simp [h]
  · simp [h]

/--
Plurality dominates pair agreement once the chosen face value has at least the mass of every
other local value on that face.
-/
theorem plurality_incidence_agreement_ge_pair_agreement_of_max
    {Face : Type*} [Fintype Face] [Nonempty Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)] [∀ S, Nonempty (PatchOver S)]
    (Value : Face → Type*) [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (plurality : ∀ S, Value S)
    (hmax :
      ∀ S (v : Value S),
        faceValueMass PatchOver Value val S v ≤
          faceValueMass PatchOver Value val S (plurality S)) :
    dependentPairAgreement PatchOver Value val ≤
      dependentIncidenceAgreement PatchOver Value val plurality := by
  unfold dependentPairAgreement dependentIncidenceAgreement
  refine finiteAvg_le_of_forall_le ?_
  intro S
  calc
    Probability.avg (fun W₁ : PatchOver S =>
      Probability.avg (fun W₂ : PatchOver S =>
        if val S W₁ = val S W₂ then (1 : ℝ) else 0))
        =
      Probability.avg (fun W₁ : PatchOver S =>
        faceValueMass PatchOver Value val S (val S W₁)) := by
          exact dependentPairAgreement_face_eq_avg_valueMass PatchOver Value val S
    _ ≤ Probability.avg (fun _ : PatchOver S =>
        faceValueMass PatchOver Value val S (plurality S)) := by
          exact finiteAvg_le_of_forall_le (fun W₁ => hmax S (val S W₁))
    _ = faceValueMass PatchOver Value val S (plurality S) := by
          rw [finiteAvg_const]

/-- Choosing finite plurality labels makes incidence agreement dominate pair agreement. -/
theorem dependentPlurality_incidence_agreement_ge_pair_agreement
    {Face : Type*} [Fintype Face] [Nonempty Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)] [∀ S, Nonempty (PatchOver S)]
    (Value : Face → Type*) [∀ S, Fintype (Value S)] [∀ S, Nonempty (Value S)]
    [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S) :
    dependentPairAgreement PatchOver Value val ≤
      dependentIncidenceAgreement PatchOver Value val
        (dependentPlurality PatchOver Value val) := by
  exact plurality_incidence_agreement_ge_pair_agreement_of_max
    PatchOver Value val
    (dependentPlurality PatchOver Value val)
    (dependentPlurality_spec PatchOver Value val)

/-- There is a face labelling whose incidence agreement is at least the pair agreement. -/
theorem exists_plurality_incidence_agreement_ge_pair_agreement
    {Face : Type*} [Fintype Face] [Nonempty Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)] [∀ S, Nonempty (PatchOver S)]
    (Value : Face → Type*) [∀ S, Fintype (Value S)] [∀ S, Nonempty (Value S)]
    [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S) :
    ∃ plurality : ∀ S, Value S,
      dependentPairAgreement PatchOver Value val ≤
        dependentIncidenceAgreement PatchOver Value val plurality := by
  exact ⟨dependentPlurality PatchOver Value val,
    dependentPlurality_incidence_agreement_ge_pair_agreement PatchOver Value val⟩

/--
Finite pair-agreement to local-consistency step.  If the plurality choice dominates every value
on each face, and two patches agreeing with that plurality value are locally consistent, then pair
agreement at least `θ` forces consistency mass at least `θ ^ 2`.
-/
theorem plurality_local_consistency_mass_ge_pair_agreement_sq_of_max
    {Face : Type*} [Fintype Face] [Nonempty Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)] [∀ S, Nonempty (PatchOver S)]
    (Value : Face → Type*) [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (plurality : ∀ S, Value S)
    (Consistent : ∀ S, PatchOver S → PatchOver S → Prop)
    [∀ S W₁ W₂, Decidable (Consistent S W₁ W₂)]
    {θ : ℝ}
    (hθ0 : 0 ≤ θ)
    (hpair : θ ≤ dependentPairAgreement PatchOver Value val)
    (hmax :
      ∀ S (v : Value S),
        faceValueMass PatchOver Value val S v ≤
          faceValueMass PatchOver Value val S (plurality S))
    (hconsistent :
      ∀ S (W₁ W₂ : PatchOver S),
        plurality S = val S W₁ →
          plurality S = val S W₂ →
            Consistent S W₁ W₂) :
    θ ^ 2 ≤
      Probability.avg (fun S : Face =>
        Probability.avg (fun W₁ : PatchOver S =>
          Probability.avg (fun W₂ : PatchOver S =>
            if Consistent S W₁ W₂ then (1 : ℝ) else 0))) := by
  have hpair_to_incidence :
      dependentPairAgreement PatchOver Value val ≤
        dependentIncidenceAgreement PatchOver Value val plurality :=
    plurality_incidence_agreement_ge_pair_agreement_of_max
      PatchOver Value val plurality hmax
  have hinc :
      θ ≤ dependentIncidenceAgreement PatchOver Value val plurality :=
    le_trans hpair hpair_to_incidence
  unfold dependentIncidenceAgreement faceValueMass at hinc
  change
    θ ≤
      Probability.avg (fun S : Face =>
        incidenceDensity PatchOver (fun S W => plurality S = val S W) S) at hinc
  exact finite_incidence_consistency_mass_ge_incidence_sq
    PatchOver
    (fun S W => plurality S = val S W)
    Consistent
    hθ0
    hinc
    hconsistent

/--
Plurality decoding gives local consistency: if pair agreement is at least `θ ≥ 0`, and any two
patches over `S` whose values equal the plurality value `dependentPlurality … S` are
`Consistent`, then there is a labelling `plurality` with this consistency property such that
two independent patches over a random face are consistent with probability at least `θ ^ 2`.
-/
theorem exists_plurality_local_consistency_mass_ge_pair_agreement_sq
    {Face : Type*} [Fintype Face] [Nonempty Face]
    (PatchOver : Face → Type*) [∀ S, Fintype (PatchOver S)] [∀ S, Nonempty (PatchOver S)]
    (Value : Face → Type*) [∀ S, Fintype (Value S)] [∀ S, Nonempty (Value S)]
    [∀ S, DecidableEq (Value S)]
    (val : ∀ S, PatchOver S → Value S)
    (Consistent : ∀ S, PatchOver S → PatchOver S → Prop)
    [∀ S W₁ W₂, Decidable (Consistent S W₁ W₂)]
    {θ : ℝ}
    (hθ0 : 0 ≤ θ)
    (hpair : θ ≤ dependentPairAgreement PatchOver Value val)
    (hconsistent :
      ∀ S (W₁ W₂ : PatchOver S),
        dependentPlurality PatchOver Value val S = val S W₁ →
          dependentPlurality PatchOver Value val S = val S W₂ →
            Consistent S W₁ W₂) :
    ∃ plurality : ∀ S, Value S,
      (∀ S (W₁ W₂ : PatchOver S),
        plurality S = val S W₁ →
          plurality S = val S W₂ →
            Consistent S W₁ W₂) ∧
        θ ^ 2 ≤
          Probability.avg (fun S : Face =>
            Probability.avg (fun W₁ : PatchOver S =>
              Probability.avg (fun W₂ : PatchOver S =>
                if Consistent S W₁ W₂ then (1 : ℝ) else 0))) := by
  refine ⟨dependentPlurality PatchOver Value val, hconsistent, ?_⟩
  exact plurality_local_consistency_mass_ge_pair_agreement_sq_of_max
    PatchOver Value val
    (dependentPlurality PatchOver Value val)
    Consistent hθ0 hpair
    (dependentPlurality_spec PatchOver Value val)
    hconsistent

end GrassmannAgreement

end

end
end UniqueGames
