import UniqueGames.GrassmannAgreement.Concrete.F2Geometry

/-!
# Regular finite incidence swapping

This file proves the double-counting identity used as the `hswap` input in the
Grassmann agreement descent.  The theorem is stated for any finite bipartite
incidence relation whose left and right fibers have constant cardinalities, then
specialized to concrete Grassmann face/patch incidence.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

section AbstractIncidence

variable {Face Patch : Type*} [Fintype Face] [Fintype Patch]

/-- Patches incident to a fixed face. -/
abbrev IncidenceOver (Rel : Face → Patch → Prop) (S : Face) :=
  {W : Patch // Rel S W}

/-- Faces incident to a fixed patch. -/
abbrev IncidenceUnder (Rel : Face → Patch → Prop) (W : Patch) :=
  {S : Face // Rel S W}

/-- Swapping the two coordinates of an incidence pair. -/
def incidenceSwapEquiv (Rel : Face → Patch → Prop) :
    (Σ S : Face, IncidenceOver (Face := Face) (Patch := Patch) Rel S) ≃
      (Σ W : Patch, IncidenceUnder (Face := Face) (Patch := Patch) Rel W) where
  toFun p := ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
  invFun p := ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
  left_inv p := by
    cases p with
    | mk S W =>
      cases W
      rfl
  right_inv p := by
    cases p with
    | mk W S =>
      cases S
      rfl

lemma sigma_fiber_card_eq_mul_of_regular
    {β : Face → Type*} [∀ S, Fintype (β S)]
    (n : ℕ) (hcard : ∀ S : Face, Fintype.card (β S) = n) :
    Fintype.card (Σ S : Face, β S) = Fintype.card Face * n := by
  classical
  rw [Fintype.card_sigma]
  simp [hcard, Finset.sum_const]

lemma avg_avg_eq_sigma_sum_div_of_regular
    {β : Face → Type*} [∀ S, Fintype (β S)]
    (n : ℕ) (hcard : ∀ S : Face, Fintype.card (β S) = n)
    (F : ∀ S : Face, β S → ℝ) :
    Probability.avg (fun S : Face => Probability.avg (F S)) =
      (∑ p : Σ S : Face, β S, F p.1 p.2) / ((Fintype.card Face : ℝ) * (n : ℝ)) := by
  classical
  unfold Probability.avg
  rw [Fintype.sum_sigma]
  have hinner :
      ∀ S : Face,
        (∑ b : β S, F S b) / (Fintype.card (β S) : ℝ) =
          (∑ b : β S, F S b) / (n : ℝ) := by
    intro S
    rw [hcard S]
  calc
    (∑ S : Face, (∑ b : β S, F S b) / (Fintype.card (β S) : ℝ)) /
        (Fintype.card Face : ℝ)
        =
      (∑ S : Face, (∑ b : β S, F S b) / (n : ℝ)) /
        (Fintype.card Face : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl (fun S _ => hinner S)
    _ =
      ((∑ S : Face, ∑ b : β S, F S b) / (n : ℝ)) /
        (Fintype.card Face : ℝ) := by
          congr 1
          simp [div_eq_mul_inv, Finset.sum_mul]
    _ =
      (∑ S : Face, ∑ b : β S, F S b) /
        ((Fintype.card Face : ℝ) * (n : ℝ)) := by
          rw [div_div]
          ring_nf

lemma incidence_sigma_sum_swap
    (Rel : Face → Patch → Prop)
    [∀ S : Face, Fintype (IncidenceOver (Face := Face) (Patch := Patch) Rel S)]
    [∀ W : Patch, Fintype (IncidenceUnder (Face := Face) (Patch := Patch) Rel W)]
    (F : ∀ S : Face, IncidenceOver (Face := Face) (Patch := Patch) Rel S → ℝ) :
    (∑ p : Σ S : Face, IncidenceOver (Face := Face) (Patch := Patch) Rel S, F p.1 p.2)
      =
    ∑ p : Σ W : Patch, IncidenceUnder (Face := Face) (Patch := Patch) Rel W,
      F p.2.1 ⟨p.1, p.2.2⟩ := by
  classical
  let e := incidenceSwapEquiv (Face := Face) (Patch := Patch) Rel
  have h := (Equiv.sum_comp e
    (g := fun p : Σ W : Patch, IncidenceUnder (Face := Face) (Patch := Patch) Rel W =>
      F p.2.1 ⟨p.1, p.2.2⟩)).symm
  simpa [e, incidenceSwapEquiv] using h.symm

/--
Finite regular-incidence swap.  If every face has `nOver` containing patches and every patch has
`nUnder` contained faces, the face-first and patch-first uniform incidence samplers agree.
-/
theorem finite_incidence_swap_of_regular
    (Rel : Face → Patch → Prop)
    [∀ S : Face, Fintype (IncidenceOver (Face := Face) (Patch := Patch) Rel S)]
    [∀ W : Patch, Fintype (IncidenceUnder (Face := Face) (Patch := Patch) Rel W)]
    (nOver nUnder : ℕ)
    (hOver :
      ∀ S : Face,
        Fintype.card (IncidenceOver (Face := Face) (Patch := Patch) Rel S) = nOver)
    (hUnder :
      ∀ W : Patch,
        Fintype.card (IncidenceUnder (Face := Face) (Patch := Patch) Rel W) = nUnder)
    (F : ∀ S : Face, IncidenceOver (Face := Face) (Patch := Patch) Rel S → ℝ) :
    Probability.avg (fun S : Face =>
      Probability.avg (fun W : IncidenceOver (Face := Face) (Patch := Patch) Rel S =>
        F S W))
    =
    Probability.avg (fun W : Patch =>
      Probability.avg (fun S : IncidenceUnder (Face := Face) (Patch := Patch) Rel W =>
        F S.1 ⟨W, S.2⟩)) := by
  classical
  have hleft :=
    avg_avg_eq_sigma_sum_div_of_regular
      (Face := Face)
      (β := IncidenceOver (Face := Face) (Patch := Patch) Rel)
      nOver hOver F
  have hright :=
    avg_avg_eq_sigma_sum_div_of_regular
      (Face := Patch)
      (β := IncidenceUnder (Face := Face) (Patch := Patch) Rel)
      nUnder hUnder
      (fun W S => F S.1 ⟨W, S.2⟩)
  have hsum :
      (∑ p : Σ S : Face, IncidenceOver (Face := Face) (Patch := Patch) Rel S, F p.1 p.2)
        =
      ∑ p : Σ W : Patch, IncidenceUnder (Face := Face) (Patch := Patch) Rel W,
        F p.2.1 ⟨p.1, p.2.2⟩ :=
    incidence_sigma_sum_swap (Face := Face) (Patch := Patch) Rel F
  have hleft_card :
      Fintype.card
          (Σ S : Face, IncidenceOver (Face := Face) (Patch := Patch) Rel S) =
        Fintype.card Face * nOver :=
    sigma_fiber_card_eq_mul_of_regular
      (Face := Face)
      (β := IncidenceOver (Face := Face) (Patch := Patch) Rel)
      nOver hOver
  have hright_card :
      Fintype.card
          (Σ W : Patch, IncidenceUnder (Face := Face) (Patch := Patch) Rel W) =
        Fintype.card Patch * nUnder :=
    sigma_fiber_card_eq_mul_of_regular
      (Face := Patch)
      (β := IncidenceUnder (Face := Face) (Patch := Patch) Rel)
      nUnder hUnder
  have hden_nat : Fintype.card Face * nOver = Fintype.card Patch * nUnder := by
    rw [← hleft_card, ← hright_card]
    exact Fintype.card_congr (incidenceSwapEquiv (Face := Face) (Patch := Patch) Rel)
  have hden_real :
      (Fintype.card Face : ℝ) * (nOver : ℝ) =
        (Fintype.card Patch : ℝ) * (nUnder : ℝ) := by
    exact_mod_cast hden_nat
  calc
    Probability.avg (fun S : Face =>
      Probability.avg (fun W : IncidenceOver (Face := Face) (Patch := Patch) Rel S => F S W))
        =
      (∑ p : Σ S : Face, IncidenceOver (Face := Face) (Patch := Patch) Rel S,
          F p.1 p.2) / ((Fintype.card Face : ℝ) * (nOver : ℝ)) := hleft
    _ =
      (∑ p : Σ W : Patch, IncidenceUnder (Face := Face) (Patch := Patch) Rel W,
          F p.2.1 ⟨p.1, p.2.2⟩) /
        ((Fintype.card Patch : ℝ) * (nUnder : ℝ)) := by
          rw [hsum, hden_real]
    _ =
      Probability.avg (fun W : Patch =>
        Probability.avg (fun S : IncidenceUnder (Face := Face) (Patch := Patch) Rel W =>
          F S.1 ⟨W, S.2⟩)) := hright.symm

end AbstractIncidence

section GrassmannIncidence

variable (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/--
Regular-incidence swap for concrete Grassmann face/patch fibers, assuming that every `r`-face lies
in `nOver` patches of dimension `k` and every `k`-patch contains `nUnder` faces.  This is the
double-counting identity `hswap` assumed by the descent lemmas of
`UniqueGames.GrassmannAgreement.DimensionDescent`.
-/
theorem grassmann_incidence_swap_of_regular {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    (nOver nUnder : ℕ)
    (hOver :
      ∀ S : GrassmannSubspace 𝔽 V r,
        Fintype.card (GrassmannPatchOver 𝔽 V (k := k) S) = nOver)
    (hUnder :
      ∀ W : GrassmannSubspace 𝔽 V k,
        Fintype.card (GrassmannFaceUnder 𝔽 V (r := r) W) = nUnder)
    (F :
      ∀ S : GrassmannSubspace 𝔽 V r,
        GrassmannPatchOver 𝔽 V (k := k) S → ℝ) :
    Probability.avg (fun S : GrassmannSubspace 𝔽 V r =>
      Probability.avg (fun W : GrassmannPatchOver 𝔽 V (k := k) S =>
        F S W))
    =
    Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
      Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
        F S.1 ⟨W, S.2⟩)) := by
  exact finite_incidence_swap_of_regular
    (Face := GrassmannSubspace 𝔽 V r)
    (Patch := GrassmannSubspace 𝔽 V k)
    (Rel := GrassmannContains 𝔽 V)
    nOver nUnder hOver hUnder F

/--
Incidence-agreement sampler swap for Grassmann plurality decoding: under the same constant-fiber
hypotheses, the face-first incidence agreement `grassmannIncidenceAgreement f g` equals the
patch-first average of `incidenceDensity`.  This is the `hswap` equation taken by
`grassmann_pairAgreement_descend_of_plurality_geometry`.
-/
theorem grassmann_incidenceAgreement_eq_avg_incidenceDensity_of_regular {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [∀ W S, Decidable (grassmannGoodFace 𝔽 V (r := r) (k := k) f g W S)]
    (nOver nUnder : ℕ)
    (hOver :
      ∀ S : GrassmannSubspace 𝔽 V r,
        Fintype.card (GrassmannPatchOver 𝔽 V (k := k) S) = nOver)
    (hUnder :
      ∀ W : GrassmannSubspace 𝔽 V k,
        Fintype.card (GrassmannFaceUnder 𝔽 V (r := r) W) = nUnder) :
    grassmannIncidenceAgreement 𝔽 V (r := r) f g =
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        incidenceDensity
          (GrassmannFaceUnder 𝔽 V (r := r))
          (grassmannGoodFace 𝔽 V f g) W) := by
  classical
  let H :
      ∀ S : GrassmannSubspace 𝔽 V r,
        GrassmannPatchOver 𝔽 V (k := k) S → ℝ :=
    fun S W =>
      if grassmannGoodFace 𝔽 V (r := r) (k := k) f g W.1 ⟨S, W.property⟩ then
        (1 : ℝ)
      else
        0
  have hleft :
      grassmannIncidenceAgreement 𝔽 V (r := r) f g =
        Probability.avg (fun S : GrassmannSubspace 𝔽 V r =>
          Probability.avg (fun W : GrassmannPatchOver 𝔽 V (k := k) S => H S W)) := by
    unfold grassmannIncidenceAgreement dependentIncidenceAgreement faceValueMass
      grassmannPatchRestriction
    apply Probability.avg_eq_of_const
    intro S
    apply Probability.avg_eq_of_const
    intro W
    unfold H grassmannGoodFace
    by_cases h : g S = GrassmannFunctional.restrict W.property (f W.1) <;> simp [h]
  have hswap :
      Probability.avg (fun S : GrassmannSubspace 𝔽 V r =>
        Probability.avg (fun W : GrassmannPatchOver 𝔽 V (k := k) S => H S W))
      =
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W => H S.1 ⟨W, S.2⟩)) :=
    grassmann_incidence_swap_of_regular 𝔽 V nOver nUnder hOver hUnder H
  have hright :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W => H S.1 ⟨W, S.2⟩))
      =
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        incidenceDensity
          (GrassmannFaceUnder 𝔽 V (r := r))
          (grassmannGoodFace 𝔽 V f g) W) := by
    unfold incidenceDensity
    apply Probability.avg_eq_of_const
    intro W
    apply Probability.avg_eq_of_const
    intro S
    rfl
  exact hleft.trans (hswap.trans hright)

end GrassmannIncidence

end GrassmannAgreement

end

end
end UniqueGames
