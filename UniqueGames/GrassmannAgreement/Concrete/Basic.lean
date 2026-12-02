import UniqueGames.GrassmannAgreement.DimensionDescent
import UniqueGames.AffinePatch.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Grassmann agreement for linear functionals on subspaces

This file instantiates the abstract agreement and descent lemmas of
`UniqueGames.GrassmannAgreement.Plurality` and `UniqueGames.GrassmannAgreement.DimensionDescent`
with subspaces of a vector space `V` over a field `𝔽`.  A `GrassmannSubspace 𝔽 V k` is a
`k`-dimensional subspace; an assignment `f` gives each `k`-dimensional *patch* `W` a linear
functional on `W`.  Its pair agreement is the probability, over a uniform `r`-dimensional *face*
`S` and two independent uniform patches `W₁, W₂ ⊇ S`, that `f(W₁)` and `f(W₂)` agree on `S`.

The main results: plurality decoding on faces has incidence agreement at least the pair agreement
(`grassmannPlurality_incidenceAgreement_ge_pairAgreement`); pair agreement `θ` forces local
consistency mass `θ²` on two faces of one patch
(`grassmann_local_consistency_mass_ge_pairAgreement_sq_of_plurality_geometry`); and one step of
dimension descent, `(θ² − diag)/(1 − diag) ≤` the pair agreement one level lower
(`grassmann_pairAgreement_descend_of_plurality_geometry` and its variants).

The finiteness of the Grassmannians is taken as instance arguments
(`UniqueGames.GrassmannAgreement.Concrete.F2Geometry` supplies them over a finite ambient space).
The two counting identities `hswap` (double counting of face–patch incidences) and `hdecomp`
(the diagonal/off-diagonal split of two faces of one patch) are hypotheses of the descent
theorems; `grassmann_incidenceAgreement_eq_avg_incidenceDensity_of_regular` (in
`UniqueGames.GrassmannAgreement.Concrete.Incidence`) proves `hswap` for regular incidences.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

variable (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- The `k`-dimensional Grassmannian of `V`: subspaces with `finrank = k`. -/
structure GrassmannSubspace (k : ℕ) where
  carrier : Submodule 𝔽 V
  finrank_eq : Module.finrank 𝔽 carrier = k

namespace GrassmannSubspace

variable {𝔽 V}

instance (k : ℕ) : CoeOut (GrassmannSubspace 𝔽 V k) (Submodule 𝔽 V) :=
  ⟨GrassmannSubspace.carrier⟩

@[ext]
theorem ext {k : ℕ} {S T : GrassmannSubspace 𝔽 V k}
    (h : (S : Submodule 𝔽 V) = (T : Submodule 𝔽 V)) : S = T := by
  cases S
  cases T
  simp at h
  subst h
  rfl

end GrassmannSubspace

/-- Subspace containment `S ≤ W`, with dimensions allowed to differ. -/
def GrassmannContains {r k : ℕ}
    (S : GrassmannSubspace 𝔽 V r) (W : GrassmannSubspace 𝔽 V k) : Prop :=
  (S : Submodule 𝔽 V) ≤ (W : Submodule 𝔽 V)

/-- Patches of dimension `k` containing a fixed `r`-face. -/
abbrev GrassmannPatchOver {r k : ℕ} (S : GrassmannSubspace 𝔽 V r) :=
  {W : GrassmannSubspace 𝔽 V k // GrassmannContains 𝔽 V S W}

/-- Faces of dimension `r` contained in a fixed `k`-patch. -/
abbrev GrassmannFaceUnder {r k : ℕ} (W : GrassmannSubspace 𝔽 V k) :=
  {S : GrassmannSubspace 𝔽 V r // GrassmannContains 𝔽 V S W}

/--
An ordered pair of `r`-dimensional faces `S, T` together with the `k`-dimensional patch `W` they
span: both are contained in `W` and `S ⊔ T = W`.
-/
structure GrassmannAdjacentPair (r k : ℕ) where
  left : GrassmannSubspace 𝔽 V r
  right : GrassmannSubspace 𝔽 V r
  span : GrassmannSubspace 𝔽 V k
  left_le_span : GrassmannContains 𝔽 V left span
  right_le_span : GrassmannContains 𝔽 V right span
  span_eq_sup : (left : Submodule 𝔽 V) ⊔ (right : Submodule 𝔽 V) =
    (span : Submodule 𝔽 V)

/-- A local linear functional on a Grassmann subspace. -/
abbrev GrassmannFunctional {k : ℕ} (W : GrassmannSubspace 𝔽 V k) :=
  (W : Submodule 𝔽 V) →ₗ[𝔽] 𝔽

namespace GrassmannFunctional

variable {𝔽 V}

/-- Restrict a global linear functional to a Grassmann subspace. -/
def globalRestrict {k : ℕ} (ell : V →ₗ[𝔽] 𝔽) (W : GrassmannSubspace 𝔽 V k) :
    GrassmannFunctional 𝔽 V W :=
  ell.comp (Submodule.subtype (W : Submodule 𝔽 V))

/-- Restrict a functional on `W` to a contained subspace `S`. -/
def restrict {r k : ℕ} {S : GrassmannSubspace 𝔽 V r}
    {W : GrassmannSubspace 𝔽 V k}
    (hSW : GrassmannContains 𝔽 V S W)
    (f : GrassmannFunctional 𝔽 V W) :
    GrassmannFunctional 𝔽 V S where
  toFun x := f ⟨x.1, hSW x.2⟩
  map_add' x y := by
    exact f.map_add ⟨x.1, hSW x.2⟩ ⟨y.1, hSW y.2⟩
  map_smul' c x := by
    exact f.map_smul c ⟨x.1, hSW x.2⟩

/--
Two subspace functionals agree on the intersection of their carriers: `fS x = fT x` for every
`x ∈ S ∩ T`.  The intersection is not formed as a `GrassmannSubspace`, so its dimension need not
be known.
-/
def AgreeOnInf {r s : ℕ} {S : GrassmannSubspace 𝔽 V r}
    {T : GrassmannSubspace 𝔽 V s}
    (fS : GrassmannFunctional 𝔽 V S) (fT : GrassmannFunctional 𝔽 V T) : Prop :=
  ∀ x : V, (hxS : x ∈ (S : Submodule 𝔽 V)) → (hxT : x ∈ (T : Submodule 𝔽 V)) →
    fS ⟨x, hxS⟩ = fT ⟨x, hxT⟩

/--
Two-face gluing for linear functionals: if `S + T = W`, and a patch functional agrees with a
global functional on both `S` and `T`, then it agrees with that global functional on all of `W`.
-/
theorem eq_globalRestrict_of_eq_on_sup {r k : ℕ}
    {S T : GrassmannSubspace 𝔽 V r} {W : GrassmannSubspace 𝔽 V k}
    (hSW : GrassmannContains 𝔽 V S W)
    (hTW : GrassmannContains 𝔽 V T W)
    (hsup : (S : Submodule 𝔽 V) ⊔ (T : Submodule 𝔽 V) = (W : Submodule 𝔽 V))
    (fW : GrassmannFunctional 𝔽 V W) (ell : V →ₗ[𝔽] 𝔽)
    (hS : restrict hSW fW = globalRestrict ell S)
    (hT : restrict hTW fW = globalRestrict ell T) :
    fW = globalRestrict ell W := by
  ext x
  have hx : (x : V) ∈ (S : Submodule 𝔽 V) ⊔ (T : Submodule 𝔽 V) := by
    rw [hsup]
    exact x.2
  rw [Submodule.mem_sup] at hx
  rcases hx with ⟨y, hyS, z, hzT, hyz⟩
  have hy_eval : fW ⟨y, hSW hyS⟩ = ell y := by
    have h := LinearMap.congr_fun hS ⟨y, hyS⟩
    exact h
  have hz_eval : fW ⟨z, hTW hzT⟩ = ell z := by
    have h := LinearMap.congr_fun hT ⟨z, hzT⟩
    exact h
  have hx_sub : x = (⟨y, hSW hyS⟩ : (W : Submodule 𝔽 V)) + ⟨z, hTW hzT⟩ := by
    ext
    exact hyz.symm
  calc
    fW x = fW ((⟨y, hSW hyS⟩ : (W : Submodule 𝔽 V)) + ⟨z, hTW hzT⟩) := by
      rw [hx_sub]
    _ = fW ⟨y, hSW hyS⟩ + fW ⟨z, hTW hzT⟩ := by
      rw [map_add]
    _ = ell y + ell z := by
      rw [hy_eval, hz_eval]
    _ = ell (y + z) := by
      rw [map_add]
    _ = ell x := by
      rw [hyz]

end GrassmannFunctional

/-- The restriction `f(W)|_S` of the patch functional at a patch `W ⊇ S` to the face `S`. -/
def grassmannPatchRestriction {r k : ℕ}
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (S : GrassmannSubspace 𝔽 V r) (W : GrassmannPatchOver 𝔽 V (k := k) S) :
    GrassmannFunctional 𝔽 V S :=
  GrassmannFunctional.restrict W.property (f W.1)

/-- Pair agreement of an assignment `f` of functionals to `k`-patches: the probability, over a
uniform `r`-face `S` and independent uniform patches `W₁, W₂ ⊇ S`, that `f(W₁)|_S = f(W₂)|_S`. -/
def grassmannPairAgreement {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W) : ℝ :=
  dependentPairAgreement
    (GrassmannPatchOver 𝔽 V (k := k))
    (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
    (grassmannPatchRestriction 𝔽 V f)

/-- Incidence agreement of patch functionals `f` with face functionals `g`: the probability, over
a uniform `r`-face `S` and a uniform patch `W ⊇ S`, that `f(W)|_S = g(S)`. -/
def grassmannIncidenceAgreement {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S) : ℝ :=
  dependentIncidenceAgreement
    (GrassmannPatchOver 𝔽 V (k := k))
    (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
    (grassmannPatchRestriction 𝔽 V f)
    g

/-- Plurality decoding: at each `r`-face `S`, a most frequent restriction `f(W)|_S` over the
patches `W ⊇ S` (chosen by `dependentPlurality`). -/
noncomputable def grassmannPlurality {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (S : GrassmannSubspace 𝔽 V r) :
    GrassmannFunctional 𝔽 V S :=
  dependentPlurality
    (GrassmannPatchOver 𝔽 V (k := k))
    (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
    (grassmannPatchRestriction 𝔽 V f)
    S

lemma grassmannPlurality_spec {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (S : GrassmannSubspace 𝔽 V r) (v : GrassmannFunctional 𝔽 V S) :
    faceValueMass
        (GrassmannPatchOver 𝔽 V (k := k))
        (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
        (grassmannPatchRestriction 𝔽 V f) S v ≤
      faceValueMass
        (GrassmannPatchOver 𝔽 V (k := k))
        (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
        (grassmannPatchRestriction 𝔽 V f) S (grassmannPlurality 𝔽 V f S) :=
  dependentPlurality_spec
    (GrassmannPatchOver 𝔽 V (k := k))
    (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
    (grassmannPatchRestriction 𝔽 V f) S v

/-- The plurality decoding has incidence agreement with `f` at least the pair agreement of `f`. -/
theorem grassmannPlurality_incidenceAgreement_ge_pairAgreement {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W) :
    grassmannPairAgreement 𝔽 V (r := r) f ≤
      grassmannIncidenceAgreement 𝔽 V (r := r) f (grassmannPlurality 𝔽 V f) := by
  exact dependentPlurality_incidence_agreement_ge_pair_agreement
    (GrassmannPatchOver 𝔽 V (r := r) (k := k))
    (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
    (grassmannPatchRestriction 𝔽 V f)

/--
The face `S` of the patch `W` is good for `(f, g)` when `g(S) = f(W)|_S`.
-/
def grassmannGoodFace {r k : ℕ}
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (W : GrassmannSubspace 𝔽 V k) (S : GrassmannFaceUnder 𝔽 V (r := r) W) : Prop :=
  g S.1 = GrassmannFunctional.restrict S.property (f W)

/-- Two faces `S, T` of one patch are consistent for `g` when `g(S)` and `g(T)` agree on `S ∩ T`. -/
def grassmannFaceConsistent {r k : ℕ}
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (W : GrassmannSubspace 𝔽 V k)
    (S T : GrassmannFaceUnder 𝔽 V (r := r) W) : Prop :=
  GrassmannFunctional.AgreeOnInf (g S.1) (g T.1)

/-- The local agreement degree of a patch `W`: the fraction of its neighbors `N : Neighbor W` with
`Agree W N`. -/
def grassmannLocalAgreementDegree {k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)]
    (Neighbor : GrassmannSubspace 𝔽 V k → Type*)
    [∀ W, Fintype (Neighbor W)]
    (Agree : ∀ W, Neighbor W → Prop)
    [∀ W N, Decidable (Agree W N)]
    (W : GrassmannSubspace 𝔽 V k) : ℝ :=
  incidenceDensity Neighbor Agree W

/-- Mass of Grassmann patches whose local agreement degree is at least `β / 2`. -/
def grassmannAgreementCoreMass {k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)]
    (Neighbor : GrassmannSubspace 𝔽 V k → Type*)
    [∀ W, Fintype (Neighbor W)]
    (Agree : ∀ W, Neighbor W → Prop)
    [∀ W N, Decidable (Agree W N)]
    (β : ℝ) : ℝ :=
  Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
    if β / 2 ≤ grassmannLocalAgreementDegree 𝔽 V Neighbor Agree W then (1 : ℝ) else 0)

/-- If the average local agreement degree is at least `β > 0`, then patches of degree at least
`β / 2` have mass at least `β / 2`. -/
theorem grassmannAgreementCore_of_pairAgreement {k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    (Neighbor : GrassmannSubspace 𝔽 V k → Type*)
    [∀ W, Fintype (Neighbor W)] [∀ W, Nonempty (Neighbor W)]
    (Agree : ∀ W, Neighbor W → Prop)
    [∀ W N, Decidable (Agree W N)]
    {β : ℝ}
    (hβ0 : 0 < β)
    (hpair :
      β ≤ Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        grassmannLocalAgreementDegree 𝔽 V Neighbor Agree W)) :
    β / 2 ≤ grassmannAgreementCoreMass 𝔽 V Neighbor Agree β := by
  exact agreementCore_of_pairAgreement Neighbor Agree hβ0 hpair

lemma grassmann_good_faces_consistent {r k : ℕ}
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (W : GrassmannSubspace 𝔽 V k)
    (S T : GrassmannFaceUnder 𝔽 V (r := r) W)
    (hS : grassmannGoodFace 𝔽 V f g W S)
    (hT : grassmannGoodFace 𝔽 V f g W T) :
    grassmannFaceConsistent 𝔽 V g W S T := by
  intro x hxS hxT
  unfold grassmannGoodFace at hS hT
  rw [hS, hT]
  change f W ⟨x, S.property hxS⟩ = f W ⟨x, T.property hxT⟩
  congr 1

/--
If the pair agreement of `f` is at least `θ ≥ 0` and the incidence identity `hswap` holds, then,
for the plurality decoding `g`, two independent uniform faces of a uniform patch are consistent
for `g` with probability at least `θ²`.
-/
theorem grassmann_local_consistency_mass_ge_pairAgreement_sq_of_plurality_geometry {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    [∀ W S,
      Decidable
        (grassmannGoodFace 𝔽 V (r := r) (k := k) f (grassmannPlurality 𝔽 V f) W S)]
    [∀ W S T,
      Decidable
        (grassmannFaceConsistent 𝔽 V (r := r) (k := k) (grassmannPlurality 𝔽 V f) W S T)]
    {θ : ℝ}
    (hθ0 : 0 ≤ θ)
    (hpair : θ ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hswap :
      grassmannIncidenceAgreement 𝔽 V (r := r) f (grassmannPlurality 𝔽 V f) =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f (grassmannPlurality 𝔽 V f)) W)) :
    θ ^ 2 ≤
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k)
                (grassmannPlurality 𝔽 V f) W S T then (1 : ℝ)
            else 0))) := by
  exact local_consistency_mass_ge_pair_agreement_sq_of_regular_plurality
    (GrassmannPatchOver 𝔽 V (r := r) (k := k))
    (GrassmannFaceUnder 𝔽 V (r := r) (k := k))
    (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
    (grassmannPatchRestriction 𝔽 V f)
    (grassmannPlurality 𝔽 V f)
    (grassmannGoodFace 𝔽 V f (grassmannPlurality 𝔽 V f))
    (grassmannFaceConsistent 𝔽 V (grassmannPlurality 𝔽 V f))
    hθ0 hpair
    (grassmannPlurality_spec 𝔽 V f)
    hswap
    (grassmann_good_faces_consistent 𝔽 V f (grassmannPlurality 𝔽 V f))

/-- `(q − 1)/(q^k − 1)`: the probability that two independent uniform hyperplanes of a
`k`-dimensional space over `𝔽_q` coincide. -/
def grassmannDiagonalMass (q k : ℕ) : ℝ :=
  ((q : ℝ) - 1) / ((q : ℝ) ^ k - 1)

lemma grassmannDiagonalMass_nonneg {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    0 ≤ grassmannDiagonalMass q k := by
  unfold grassmannDiagonalMass
  have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hq)
  have hnum : 0 ≤ (q : ℝ) - 1 := by
    linarith
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk
  have hden : 0 ≤ (q : ℝ) ^ k - 1 := by
    have hpow : (1 : ℝ) ≤ (q : ℝ) ^ k := by
      calc
        (1 : ℝ) ≤ (q : ℝ) := hqR1
        _ ≤ (q : ℝ) ^ k := le_self_pow₀ hqR1 hk_ne
    linarith
  exact div_nonneg hnum hden

lemma grassmannDiagonalMass_lt_one {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) :
    grassmannDiagonalMass q k < 1 := by
  unfold grassmannDiagonalMass
  have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hq)
  have hqRgt1 : (1 : ℝ) < (q : ℝ) := by
    exact_mod_cast hq
  have hqRpos : 0 < (q : ℝ) := by
    linarith
  have hk_ne : k ≠ 0 := Nat.ne_of_gt (le_trans (by norm_num : 0 < 2) hk)
  have hden_pos : 0 < (q : ℝ) ^ k - 1 := by
    have hpow : (1 : ℝ) < (q : ℝ) ^ k := one_lt_pow₀ hqRgt1 hk_ne
    linarith
  rw [div_lt_iff₀ hden_pos]
  have hpow_ge_q2 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ k := by
    exact pow_le_pow_right₀ hqR1 hk
  have hq_sq_gt_q : (q : ℝ) < (q : ℝ) ^ 2 := by
    nlinarith [sq_pos_of_pos hqRpos]
  nlinarith

/-- The ambient space `F_q^m`, as `AffineLabelSpace q m`. -/
abbrev QaryGrassmannAmbient (q m : ℕ) [NeZero q] :=
  AffineLabelSpace q m

/-- The `k`-dimensional Grassmannian of `F_q^m`, for prime `q`. -/
abbrev QaryGrassmannSubspace (q m k : ℕ) [NeZero q] [Fact (Nat.Prime q)] :=
  GrassmannSubspace (ZMod q) (QaryGrassmannAmbient q m) k

/--
One step of Grassmann dimension descent.  Let `g` be a face labelling that maximizes, at every
face, the mass of agreeing patch restrictions (`hmax`).  If the pair agreement of `f` is at least
`θ ≥ 0`, `diag < 1`, and the two counting facts hold,

* `hswap`: the incidence agreement of `(f, g)` equals the average over patches of the fraction of
  good faces (double counting of face–patch incidences);
* `hdecomp`: the consistency mass of two faces of one patch is at most
  `diag + (1 − diag) · lowerPairAgreement`,

then `(θ² − diag)/(1 − diag) ≤ lowerPairAgreement`.
-/
theorem grassmann_pairAgreement_descend_of_plurality_geometry {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [∀ W S, Decidable (grassmannGoodFace 𝔽 V (r := r) (k := k) f g W S)]
    [∀ W S T, Decidable (grassmannFaceConsistent 𝔽 V (r := r) (k := k) g W S T)]
    {θ diag lowerPairAgreement : ℝ}
    (hθ0 : 0 ≤ θ)
    (hdiag_lt_one : diag < 1)
    (hpair : θ ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hmax :
      ∀ S (v : GrassmannFunctional 𝔽 V S),
        faceValueMass
            (GrassmannPatchOver 𝔽 V (k := k))
            (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
            (grassmannPatchRestriction 𝔽 V f) S v ≤
          faceValueMass
            (GrassmannPatchOver 𝔽 V (k := k))
            (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
            (grassmannPatchRestriction 𝔽 V f) S (g S))
    (hswap :
      dependentIncidenceAgreement
          (GrassmannPatchOver 𝔽 V (k := k))
          (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
          (grassmannPatchRestriction 𝔽 V f) g =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f g) W))
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k) g W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    (θ ^ 2 - diag) / (1 - diag) ≤ lowerPairAgreement := by
  exact pairAgreement_descend_of_regular_plurality
    (GrassmannPatchOver 𝔽 V (r := r) (k := k))
    (GrassmannFaceUnder 𝔽 V (r := r) (k := k))
    (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
    (grassmannPatchRestriction 𝔽 V f)
    g
    (grassmannGoodFace 𝔽 V f g)
    (grassmannFaceConsistent 𝔽 V g)
    hθ0 hdiag_lt_one hpair hmax hswap
    (grassmann_good_faces_consistent 𝔽 V f g)
    hdecomp

/-- `grassmann_pairAgreement_descend_of_plurality_geometry` for the plurality decoding
`grassmannPlurality`, for which `hmax` holds automatically. -/
theorem grassmann_pairAgreement_descend_of_concrete_plurality_geometry {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    [∀ W S,
      Decidable
        (grassmannGoodFace 𝔽 V (r := r) (k := k) f (grassmannPlurality 𝔽 V f) W S)]
    [∀ W S T,
      Decidable
        (grassmannFaceConsistent 𝔽 V (r := r) (k := k) (grassmannPlurality 𝔽 V f) W S T)]
    {θ diag lowerPairAgreement : ℝ}
    (hθ0 : 0 ≤ θ)
    (hdiag_lt_one : diag < 1)
    (hpair : θ ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hswap :
      grassmannIncidenceAgreement 𝔽 V (r := r) f (grassmannPlurality 𝔽 V f) =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f (grassmannPlurality 𝔽 V f)) W))
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k)
                (grassmannPlurality 𝔽 V f) W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    (θ ^ 2 - diag) / (1 - diag) ≤ lowerPairAgreement := by
  exact grassmann_pairAgreement_descend_of_plurality_geometry
    𝔽 V f (grassmannPlurality 𝔽 V f)
    hθ0 hdiag_lt_one hpair
    (grassmannPlurality_spec 𝔽 V f)
    hswap hdecomp

/-- One step of descent for the plurality decoding in the form
`descentAlpha diag θ = max 0 ((θ² − diag)/(1 − diag)) ≤ lowerPairAgreement`, assuming
`0 ≤ lowerPairAgreement`. -/
theorem grassmann_descentAlpha_le_pairAgreement_of_concrete_plurality_geometry {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    [∀ W S,
      Decidable
        (grassmannGoodFace 𝔽 V (r := r) (k := k) f (grassmannPlurality 𝔽 V f) W S)]
    [∀ W S T,
      Decidable
        (grassmannFaceConsistent 𝔽 V (r := r) (k := k) (grassmannPlurality 𝔽 V f) W S T)]
    {θ diag lowerPairAgreement : ℝ}
    (hlower_nonneg : 0 ≤ lowerPairAgreement)
    (hθ0 : 0 ≤ θ)
    (hdiag_lt_one : diag < 1)
    (hpair : θ ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hswap :
      grassmannIncidenceAgreement 𝔽 V (r := r) f (grassmannPlurality 𝔽 V f) =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f (grassmannPlurality 𝔽 V f)) W))
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k)
                (grassmannPlurality 𝔽 V f) W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    descentAlpha diag θ ≤ lowerPairAgreement := by
  have hdescend :
      (θ ^ 2 - diag) / (1 - diag) ≤ lowerPairAgreement :=
    grassmann_pairAgreement_descend_of_concrete_plurality_geometry
      𝔽 V f hθ0 hdiag_lt_one hpair hswap hdecomp
  exact descentAlpha_le_of_descend hlower_nonneg hdescend

/-- One step of descent losing a factor two: under the hypotheses of
`grassmann_pairAgreement_descend_of_plurality_geometry`, if also `0 ≤ diag ≤ θ²/2`, then
`θ²/2 ≤ lowerPairAgreement`. -/
theorem grassmann_pairAgreement_descend_half_of_plurality_geometry {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [∀ W S, Decidable (grassmannGoodFace 𝔽 V (r := r) (k := k) f g W S)]
    [∀ W S T, Decidable (grassmannFaceConsistent 𝔽 V (r := r) (k := k) g W S T)]
    {θ diag lowerPairAgreement : ℝ}
    (hθ0 : 0 ≤ θ)
    (hdiag_nonneg : 0 ≤ diag)
    (hdiag_lt_one : diag < 1)
    (hdiag_le : diag ≤ θ ^ 2 / 2)
    (hpair : θ ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hmax :
      ∀ S (v : GrassmannFunctional 𝔽 V S),
        faceValueMass
            (GrassmannPatchOver 𝔽 V (k := k))
            (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
            (grassmannPatchRestriction 𝔽 V f) S v ≤
          faceValueMass
            (GrassmannPatchOver 𝔽 V (k := k))
            (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
            (grassmannPatchRestriction 𝔽 V f) S (g S))
    (hswap :
      dependentIncidenceAgreement
          (GrassmannPatchOver 𝔽 V (k := k))
          (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
          (grassmannPatchRestriction 𝔽 V f) g =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f g) W))
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k) g W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    θ ^ 2 / 2 ≤ lowerPairAgreement := by
  have hdescend :
      (θ ^ 2 - diag) / (1 - diag) ≤ lowerPairAgreement :=
    grassmann_pairAgreement_descend_of_plurality_geometry
      𝔽 V f g hθ0 hdiag_lt_one hpair hmax hswap hdecomp
  exact pairAgreement_descend_half_of_diag_le
    hdiag_nonneg hdiag_lt_one hdiag_le hdescend

/-- `grassmann_pairAgreement_descend_half_of_plurality_geometry` for the plurality decoding
`grassmannPlurality`: if `0 ≤ diag ≤ θ²/2` and `diag < 1`, then `θ²/2 ≤ lowerPairAgreement`. -/
theorem grassmann_pairAgreement_descend_half_of_concrete_plurality_geometry {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    [∀ W S,
      Decidable
        (grassmannGoodFace 𝔽 V (r := r) (k := k) f (grassmannPlurality 𝔽 V f) W S)]
    [∀ W S T,
      Decidable
        (grassmannFaceConsistent 𝔽 V (r := r) (k := k) (grassmannPlurality 𝔽 V f) W S T)]
    {θ diag lowerPairAgreement : ℝ}
    (hθ0 : 0 ≤ θ)
    (hdiag_nonneg : 0 ≤ diag)
    (hdiag_lt_one : diag < 1)
    (hdiag_le : diag ≤ θ ^ 2 / 2)
    (hpair : θ ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hswap :
      grassmannIncidenceAgreement 𝔽 V (r := r) f (grassmannPlurality 𝔽 V f) =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f (grassmannPlurality 𝔽 V f)) W))
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k)
                (grassmannPlurality 𝔽 V f) W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    θ ^ 2 / 2 ≤ lowerPairAgreement := by
  have hdescend :
      (θ ^ 2 - diag) / (1 - diag) ≤ lowerPairAgreement :=
    grassmann_pairAgreement_descend_of_concrete_plurality_geometry
      𝔽 V f hθ0 hdiag_lt_one hpair hswap hdecomp
  exact pairAgreement_descend_half_of_diag_le
    hdiag_nonneg hdiag_lt_one hdiag_le hdescend

end GrassmannAgreement

end

end
end UniqueGames
