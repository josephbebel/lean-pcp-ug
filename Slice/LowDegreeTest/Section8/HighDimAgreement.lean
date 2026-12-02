import Slice.LowDegreeTest.Section8.Claim85Agreement
import Slice.LowDegreeTest.Matching.PermutationCount
import Slice.LowDegreeTest.Section8.ReverseUnionBound
import PCP.ALMSS.Plurality
import Probability.Events.Basic
import PCP.LDT.IncidenceSampler
import Probability.Average.Sigma
import Slice.Harmonic.Equivariant.Kernels

/-!
# TR26-152 Theorem 8.2: high-dimensional agreement

Theorem 8.2 of TR26-152 (Amireddy, Behera, Srinivasan, Sudan and Willumsgaard, *Low-Degree
Testing Over Boolean Slices*) is the agreement theorem of Dinur, Filmus and Harsha [DFH25,
Theorem 5.1]. A local family `L` assigns values to the supports of size at most `d` inside each
`ell`-subset of `[m]`. If two random carriers with overlap `3 ell / 4` disagree with probability
at most `γ`, then a popular majority assignment `M` agrees with `L` on all but a `K d · γ`
fraction of carriers (`claim82_highDimAgreement`). The proof follows DFH25: the one-step and
large-overlap couplings of carriers (`claim82OneStepState`, `claim82LargeOverlapState`), the
recursive vector-valued decoder of DFH25 Lemma 4.2 (`claim82_relativeDecoding`), the
majority-vote step, and the exact-support sewing estimates summed over support sizes at most `d`.

## Implementation notes

The file also contains declarations that the proof of `claim82_highDimAgreement` does not use:
a scalar-valued version of the relative decoder (`claim82RelativeState` and the lemmas about
it, ending in `claim82_relativeNotGood_bound`), the joint reindex `claim82RelativeJointSource`,
the successive-common-set coupling (`claim82CouplingState`), the fixed-order block unions
(`claim82Block`, `claim82SmallOverlapBlockUnion`), and the downgrade lemma
`claim82_relativeDisagreement_downgrade` (DFH25 Claim 4.3).
-/

namespace Slice.LowDegreeTest

noncomputable section

/-- The uniform family of `ell`-subsets of `[m]` in Theorem 8.2. -/
def claim82Carrier (m ell : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard ell

/-- Supports of size at most `d` contained in one local carrier. -/
def claim82LocalSupport {m : ℕ} (S : Finset (Fin m)) (d : ℕ) : Type :=
  {C : Finset (Fin m) // C ∈ S.powerset.filter (fun C => C.card ≤ d)}

/-- A local family: for each `ell`-carrier `S`, a function `L_S` from the supports of size at
most `d` inside `S` to `Alpha`. -/
def claim82LocalFamily (m ell d : ℕ) (Alpha : Type*) :=
  (S : claim82Carrier m ell) → claim82LocalSupport S.1 d → Alpha

/-- Lift a support from a common `T` into either containing local carrier. -/
lemma claim82_supportLift {m : ℕ} {T S : Finset (Fin m)} {d : ℕ}
    (hTS : T ⊆ S) {C : Finset (Fin m)}
    (hC : C ∈ T.powerset.filter (fun C => C.card ≤ d)) :
    C ∈ S.powerset.filter (fun C => C.card ≤ d) := by
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun x hx =>
      hTS ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hx)),
      (Finset.mem_filter.mp hC).2⟩

/-- Agreement of two local functions on every support over a common `T`. -/
def claim82RestrictionAgree
    {m ell t d : ℕ} {Alpha : Type*}
    (L : claim82LocalFamily m ell d Alpha)
    (T : claim82Carrier m t) (S1 S2 : claim82Carrier m ell)
    (hTS1 : T.1 ⊆ S1.1) (hTS2 : T.1 ⊆ S2.1) : Prop :=
  ∀ C : Finset (Fin m),
    ∀ hC : C ∈ T.1.powerset.filter (fun C => C.card ≤ d),
      L S1 ⟨C, claim82_supportLift hTS1 hC⟩ =
        L S2 ⟨C, claim82_supportLift hTS2 hC⟩

/-- The uniform conditioned `(T,S₁,S₂)` sample space from equation (29). -/
def claim82AgreementSample (m ell t : ℕ) :
    Finset (claim82Carrier m t × claim82Carrier m ell × claim82Carrier m ell) :=
  Finset.univ.filter (fun q =>
    q.1.1 ⊆ q.2.1.1 ∧ q.1.1 ⊆ q.2.2.1)

/-! The relative-decoding sample used in DFH25 Lemma 4.2. -/

/-- The uniform pair `(U,S)` with `|U| = t-d`, `|S| = ell`, and `U ⊆ S`. -/
def claim82RelativeSample (m ell t d : ℕ) :
    Finset (claim82Carrier m (t - d) × claim82Carrier m ell) :=
  Finset.univ.filter (fun p => p.1.1 ⊆ p.2.1)

/-- The disagreement event in the hypothesis of Theorem 8.2. -/
def claim82Disagreement
    {m ell t d : ℕ} {Alpha : Type*}
    (L : claim82LocalFamily m ell d Alpha)
    (q : claim82AgreementSample m ell t) : Prop :=
  ¬ claim82RestrictionAgree L q.1.1 q.1.2.1 q.1.2.2
    (Finset.mem_filter.mp q.2).2.1 (Finset.mem_filter.mp q.2).2.2

/-- The number of `ell`-carriers containing `A` whose local value is `v`. -/
noncomputable def claim82ValueCount
    {m ell d : ℕ} {Alpha : Type*}
    (L : claim82LocalFamily m ell d Alpha)
    (A : Finset (Fin m)) (hA : A.card ≤ d) (v : Alpha) : ℕ := by
  classical
  exact ((Finset.univ : Finset (claim82Carrier m ell)).filter
    (fun S =>
      ∃ hAS : A ⊆ S.1,
        L S ⟨A, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hAS, hA⟩⟩ = v)).card

/-- The value count is also the cardinality of the corresponding fiber after
conditioning on carriers containing the support.  This is the finite
incidence form needed by the majority-decoding step. -/
lemma claim82_valueCount_eq_conditioned_fiber_card
    {m ell d : ℕ} {Alpha : Type*} [Fintype Alpha]
    (L : claim82LocalFamily m ell d Alpha)
    (A : Finset (Fin m)) (hA : A.card ≤ d) (v : Alpha) :
    Fintype.card {S : {S : claim82Carrier m ell // A ⊆ S.1} //
      L S.1 ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr S.2, hA⟩⟩ = v} =
      claim82ValueCount L A hA v := by
  classical
  let Ω : Type := {S : claim82Carrier m ell // A ⊆ S.1}
  let f : Ω → Alpha := fun S =>
    L S.1 ⟨A, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr S.2, hA⟩⟩
  let rawV : Finset (claim82Carrier m ell) :=
    (Finset.univ : Finset (claim82Carrier m ell)).filter
      (fun S => ∃ hAS : A ⊆ S.1,
        L S ⟨A, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hAS, hA⟩⟩ = v)
  let : Fintype rawV := Fintype.subtype rawV (fun S => by simp)
  let e : {S : Ω // f S = v} ≃ rawV :=
    { toFun := fun S => ⟨S.1.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨S.1.2, by
          simpa [f] using S.2⟩⟩⟩
      invFun := fun S =>
        ⟨⟨S.1, (Finset.mem_filter.mp S.2).2.1⟩, by
          dsimp [f]
          rcases (Finset.mem_filter.mp S.2).2 with ⟨hAS, hval⟩
          simpa using hval⟩
      left_inv := by intro S; rfl
      right_inv := by intro S; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  rfl

/-- A candidate popular-vote function on all supports of size at most `d`. -/
def claim82Majority (m d : ℕ) (Alpha : Type*) :=
  {A : Finset (Fin m) // A.card ≤ d} → Alpha

/-- `M A` is a most frequent local value among carriers containing `A`. -/
def claim82IsPopular
    {m ell d : ℕ} {Alpha : Type*}
    (L : claim82LocalFamily m ell d Alpha)
    (M : claim82Majority m d Alpha) : Prop :=
  ∀ (A : {A : Finset (Fin m) // A.card ≤ d}) (v : Alpha),
    claim82ValueCount L A.1 A.2 v ≤
      claim82ValueCount L A.1 A.2 (M A)

/-- Equality of a local function with the popular vote on all its supports. -/
def claim82RestrictionAgreeMajority
    {m ell d : ℕ} {Alpha : Type*}
    (L : claim82LocalFamily m ell d Alpha)
    (S : claim82Carrier m ell) (M : claim82Majority m d Alpha) : Prop :=
  ∀ C : Finset (Fin m),
    ∀ hC : C ∈ S.1.powerset.filter (fun C => C.card ≤ d),
      L S ⟨C, hC⟩ = M ⟨C, (Finset.mem_filter.mp hC).2⟩

/-- Exact carrier-count numerator for the finite sampling measure: the number
of `ell`-subsets containing a fixed support `A`. -/
theorem claim82_carrierContaining_card
    {m ell : ℕ} {A : Finset (Fin m)} (hA : A.card ≤ ell) :
    ((claim82Carrier m ell).filter (fun S => A ⊆ S)).card =
      Nat.choose (m - A.card) (ell - A.card) := by
  classical
  unfold claim82Carrier
  simpa using (Finset.card_filter_powersetCard_subset A Finset.univ ell
    (Finset.subset_univ _) hA)

/-- Exact cardinality of the conditioned triple sample space in equation (29).
The dependent-sum reindex keeps `T` visible and exposes the two independent
extension fibers before taking their cardinalities. -/
theorem claim82_agreementSample_card
    {m ell t : ℕ} (htell : t ≤ ell) :
    Fintype.card (claim82AgreementSample m ell t) =
      Nat.choose m t * Nat.choose (m - t) (ell - t) ^ 2 := by
  classical
  have hExt : ∀ T : claim82Carrier m t,
      Fintype.card {S : claim82Carrier m ell // T.1 ⊆ S.1} =
        Nat.choose (m - t) (ell - t) := by
    intro T
    let raw : Type := (claim82Carrier m ell).filter (fun S => T.1 ⊆ S)
    let : Fintype raw :=
      Fintype.subtype
        ((claim82Carrier m ell).filter (fun S => T.1 ⊆ S))
        (fun x => by simp)
    let f : {S : claim82Carrier m ell // T.1 ⊆ S.1} → raw :=
      fun S => ⟨S.1.1, Finset.mem_filter.mpr ⟨S.1.2, S.2⟩⟩
    let g : raw → {S : claim82Carrier m ell // T.1 ⊆ S.1} :=
      fun S =>
        ⟨⟨S.1, (Finset.mem_filter.mp S.2).1⟩,
          (Finset.mem_filter.mp S.2).2⟩
    have hleft : Function.LeftInverse g f := by
      intro S
      apply Subtype.ext
      apply Subtype.ext
      rfl
    have hright : Function.RightInverse g f := by
      intro S
      apply Subtype.ext
      rfl
    have he : {S : claim82Carrier m ell // T.1 ⊆ S.1} ≃ raw :=
      Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
    rw [Fintype.card_congr he]
    unfold raw
    rw [Fintype.card_coe]
    have hTcard : T.1.card = t := (Finset.mem_powersetCard.mp T.2).2
    simpa [hTcard] using
      (claim82_carrierContaining_card (A := T.1) (by omega))
  let f :
      (Σ T : claim82Carrier m t,
        ({S : claim82Carrier m ell // T.1 ⊆ S.1} ×
          {S : claim82Carrier m ell // T.1 ⊆ S.1})) →
        claim82AgreementSample m ell t :=
    fun x =>
      ⟨(x.1, x.2.1.1, x.2.2.1),
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, x.2.1.2, x.2.2.2⟩⟩
  let g : claim82AgreementSample m ell t →
      (Σ T : claim82Carrier m t,
        ({S : claim82Carrier m ell // T.1 ⊆ S.1} ×
          {S : claim82Carrier m ell // T.1 ⊆ S.1})) :=
    fun q =>
      ⟨q.1.1, (⟨q.1.2.1, (Finset.mem_filter.mp q.2).2.1⟩,
        ⟨q.1.2.2, (Finset.mem_filter.mp q.2).2.2⟩)⟩
  have hleft : Function.LeftInverse g f := by
    intro x
    refine Sigma.ext rfl ?_
    exact heq_of_eq <| Prod.ext
      (Subtype.ext rfl) (Subtype.ext rfl)
  have hright : Function.RightInverse g f := by
    intro q
    apply Subtype.ext
    rfl
  have he :
      (Σ T : claim82Carrier m t,
        ({S : claim82Carrier m ell // T.1 ⊆ S.1} ×
          {S : claim82Carrier m ell // T.1 ⊆ S.1})) ≃
        claim82AgreementSample m ell t :=
    Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
  rw [← Fintype.card_congr he]
  simp only [Fintype.card_sigma, Fintype.card_prod]
  simp_rw [hExt]
  rw [Finset.sum_const]
  have hcard : Fintype.card (claim82Carrier m t) = Nat.choose m t := by
    rw [Fintype.card_coe]
    simp [claim82Carrier]
  have huniv : (Finset.univ : Finset (claim82Carrier m t)).card =
      Nat.choose m t := by
    simpa using hcard
  rw [huniv]
  simp [pow_succ]

lemma claim82_agreementSample_avg_eq_nested
    {m ell t : ℕ} (htell : t ≤ ell) (hellm : ell ≤ m)
    (H : claim82AgreementSample m ell t → ℝ) :
    Probability.avg H =
      Probability.avg (fun T : claim82Carrier m t =>
        Probability.avg (fun U : {S : claim82Carrier m ell // T.1 ⊆ S.1} =>
          Probability.avg (fun V : {S : claim82Carrier m ell // T.1 ⊆ S.1} =>
            H ⟨(T, U.1, V.1), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, U.2, V.2⟩⟩))) := by
  classical
  let Ext (T : claim82Carrier m t) : Type :=
    {S : claim82Carrier m ell // T.1 ⊆ S.1}
  let Ω : Type :=
    Σ T : claim82Carrier m t, Ext T × Ext T
  let mk : Ω → claim82AgreementSample m ell t :=
    fun z => ⟨(z.1, z.2.1.1, z.2.2.1), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, z.2.1.2, z.2.2.2⟩⟩
  let unmk : claim82AgreementSample m ell t → Ω :=
    fun q =>
      ⟨q.1.1, (⟨q.1.2.1, (Finset.mem_filter.mp q.2).2.1⟩,
        ⟨q.1.2.2, (Finset.mem_filter.mp q.2).2.2⟩)⟩
  have hleft : Function.LeftInverse unmk mk := by
    intro z
    refine Sigma.ext rfl ?_
    exact heq_of_eq <| Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  have hright : Function.RightInverse unmk mk := by
    intro q
    apply Subtype.ext
    rfl
  let e : Ω ≃ claim82AgreementSample m ell t :=
    Equiv.ofBijective mk ⟨hleft.injective, hright.surjective⟩
  have hExt : ∀ T : claim82Carrier m t,
      Fintype.card (Ext T) = Nat.choose (m - t) (ell - t) := by
    intro T
    dsimp [Ext]
    have hTcard : T.1.card = t :=
      (Finset.mem_powersetCard.mp T.2).2
    have hTle : T.1.card ≤ ell := by omega
    let raw : Type := (claim82Carrier m ell).filter (fun S => T.1 ⊆ S)
    let : Fintype raw :=
      Fintype.subtype
        ((claim82Carrier m ell).filter (fun S => T.1 ⊆ S))
        (fun x => by simp)
    let f : {S : claim82Carrier m ell // T.1 ⊆ S.1} → raw :=
      fun S => ⟨S.1.1, Finset.mem_filter.mpr ⟨S.1.2, S.2⟩⟩
    let g : raw → {S : claim82Carrier m ell // T.1 ⊆ S.1} :=
      fun S =>
        ⟨⟨S.1, (Finset.mem_filter.mp S.2).1⟩,
          (Finset.mem_filter.mp S.2).2⟩
    have hleft : Function.LeftInverse g f := by
      intro S
      apply Subtype.ext
      apply Subtype.ext
      rfl
    have hright : Function.RightInverse g f := by
      intro S
      apply Subtype.ext
      rfl
    let he : {S : claim82Carrier m ell // T.1 ⊆ S.1} ≃ raw :=
      Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
    rw [Fintype.card_congr he]
    unfold raw
    rw [Fintype.card_coe]
    simpa [hTcard] using
      (claim82_carrierContaining_card (A := T.1) hTle)
  have hApos : 0 < Nat.choose (m - t) (ell - t) := by
    apply Nat.choose_pos
    omega
  let : ∀ T : claim82Carrier m t, Nonempty (Ext T) := fun T =>
    Fintype.card_pos_iff.mp (by rw [hExt T]; exact hApos)
  let : Nonempty (claim82Carrier m t) := by
    rw [← Fintype.card_pos_iff]
    rw [Fintype.card_coe]
    simp [claim82Carrier]
    exact Nat.choose_pos (by omega)
  have hcard : ∀ T : claim82Carrier m t,
      Fintype.card (Ext T × Ext T) =
        Nat.choose (m - t) (ell - t) ^ 2 := by
    intro T
    simp [Fintype.card_prod, hExt, pow_two]
  have hsigma :=
    Probability.avg_sigma_eq_avg_avg_of_card_eq
      (α := claim82Carrier m t) (β := fun T => Ext T × Ext T)
      (Nat.choose (m - t) (ell - t) ^ 2) hcard
      (by positivity)
      (fun T z => H (mk ⟨T, z⟩))
  have hprod : ∀ T : claim82Carrier m t,
      Probability.avg (fun z : Ext T × Ext T => H (mk ⟨T, z⟩)) =
        Probability.avg (fun U : Ext T =>
          Probability.avg (fun V : Ext T => H (mk ⟨T, (U, V)⟩))) := by
    intro T
    exact Probability.avg_prod_eq_avg_avg (fun U V => H (mk ⟨T, (U, V)⟩))
  calc
    Probability.avg H = Probability.avg (fun z : Ω => H (mk z)) := by
      symm
      exact Probability.avg_equiv e H
    _ = Probability.avg (fun T : claim82Carrier m t =>
          Probability.avg (fun z : Ext T × Ext T => H (mk ⟨T, z⟩))) := hsigma
    _ = Probability.avg (fun T : claim82Carrier m t =>
          Probability.avg (fun U : Ext T =>
            Probability.avg (fun V : Ext T => H (mk ⟨T, (U, V)⟩)))) := by
      apply Probability.avg_eq_of_const
      intro T
      exact hprod T
    _ = _ := by
      apply Probability.avg_eq_of_const
      intro T
      apply Probability.avg_eq_of_const
      intro U
      apply Probability.avg_eq_of_const
      intro V
      rfl

/-! ### Relative-decoding sample normalization -/

/-- Exact cardinality of the relative-decoding sample in DFH25 Lemma 4.2.
The dependent-sum reindex keeps `U` visible and exposes the containing-carrier
fiber for `S`. -/
theorem claim82_relativeSample_card
    {m ell t d : ℕ} (hdt : d ≤ t) (htell : t ≤ ell) :
    Fintype.card (claim82RelativeSample m ell t d) =
      Nat.choose m (t - d) * Nat.choose (m - (t - d)) (ell - (t - d)) := by
  classical
  have hExt : ∀ U : claim82Carrier m (t - d),
      Fintype.card {S : claim82Carrier m ell // U.1 ⊆ S.1} =
        Nat.choose (m - (t - d)) (ell - (t - d)) := by
    intro U
    let raw : Type := (claim82Carrier m ell).filter (fun S => U.1 ⊆ S)
    let : Fintype raw :=
      Fintype.subtype
        ((claim82Carrier m ell).filter (fun S => U.1 ⊆ S))
        (fun x => by simp)
    let f : {S : claim82Carrier m ell // U.1 ⊆ S.1} → raw :=
      fun S => ⟨S.1.1, Finset.mem_filter.mpr ⟨S.1.2, S.2⟩⟩
    let g : raw → {S : claim82Carrier m ell // U.1 ⊆ S.1} :=
      fun S =>
        ⟨⟨S.1, (Finset.mem_filter.mp S.2).1⟩,
          (Finset.mem_filter.mp S.2).2⟩
    have hleft : Function.LeftInverse g f := by
      intro S
      apply Subtype.ext
      apply Subtype.ext
      rfl
    have hright : Function.RightInverse g f := by
      intro S
      apply Subtype.ext
      rfl
    have he : {S : claim82Carrier m ell // U.1 ⊆ S.1} ≃ raw :=
      Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
    rw [Fintype.card_congr he]
    unfold raw
    rw [Fintype.card_coe]
    have hUcard : U.1.card = t - d := (Finset.mem_powersetCard.mp U.2).2
    simpa [hUcard] using
      (claim82_carrierContaining_card (A := U.1)
        (by omega : U.1.card ≤ ell))
  let f :
      (Σ U : claim82Carrier m (t - d),
        {S : claim82Carrier m ell // U.1 ⊆ S.1}) →
        claim82RelativeSample m ell t d :=
    fun x =>
      ⟨(x.1, x.2.1),
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, x.2.2⟩⟩
  let g : claim82RelativeSample m ell t d →
      (Σ U : claim82Carrier m (t - d),
        {S : claim82Carrier m ell // U.1 ⊆ S.1}) :=
    fun p => ⟨p.1.1, ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩⟩
  have hleft : Function.LeftInverse g f := by
    intro x
    apply Sigma.ext rfl
    exact heq_of_eq rfl
  have hright : Function.RightInverse g f := by
    intro p
    apply Subtype.ext
    rfl
  have he :
      (Σ U : claim82Carrier m (t - d),
        {S : claim82Carrier m ell // U.1 ⊆ S.1}) ≃
        claim82RelativeSample m ell t d :=
    Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
  rw [← Fintype.card_congr he]
  simp only [Fintype.card_sigma]
  simp_rw [hExt]
  rw [Finset.sum_const]
  have hcard : Fintype.card (claim82Carrier m (t - d)) = Nat.choose m (t - d) := by
    rw [Fintype.card_coe]
    simp [claim82Carrier]
  have huniv : (Finset.univ : Finset (claim82Carrier m (t - d))).card =
      Nat.choose m (t - d) := by
    simpa using hcard
  rw [huniv]
  simp

/-- The relative-decoding sample is nonempty under the ordered parameter
conditions used by DFH25 Lemma 4.2. -/
theorem claim82_relativeSample_nonempty
    {m ell t d : ℕ} (hdt : d ≤ t) (htell : t ≤ ell) (hellm : ell ≤ m) :
    Nonempty (claim82RelativeSample m ell t d) := by
  rw [← Fintype.card_pos_iff, claim82_relativeSample_card hdt htell]
  apply Nat.mul_pos
  · exact Nat.choose_pos (by omega)
  · exact Nat.choose_pos (by omega)

/-- The paper's relative-decoding loss parameter
`ζ = min (1, t / (ell - t + 1))`. -/
noncomputable def claim82Zeta (ell t : ℕ) : ℝ :=
  min 1 ((t : ℝ) / ((ell - t + 1 : ℕ) : ℝ))

/-- Exact support level in one local carrier. -/
def claim82ExactSupport (m r : ℕ) (S : Finset (Fin m)) : Type :=
  {C : Finset (Fin m) // C ⊆ S ∧ C.card = r}

/-- An exact-level local ensemble, matching the input to DFH25 Lemma 4.2. -/
def claim82ExactFamily (m ell r : ℕ) (Alpha : Type*) :=
  (S : claim82Carrier m ell) → claim82ExactSupport m r S.1 → Alpha

/-- The exact-level family has a value under the parameter range of Lemma 4.2;
in particular, its alphabet is inhabited. -/
theorem claim82_exactFamily_nonempty
    {m ell r : ℕ} {Alpha : Type*}
    (hr : r ≤ ell) (hellm : ell ≤ m)
    (F : claim82ExactFamily m ell r Alpha) :
    Nonempty Alpha := by
  classical
  obtain ⟨C, hCsub, hCcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
      (by simpa using le_trans hr hellm)
  obtain ⟨S, hCS, hScard⟩ :=
    Finset.exists_superset_card_eq (s := C)
      (hCcard ▸ hr) (by simpa using hellm)
  let S' : claim82Carrier m ell :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩⟩
  let C' : claim82ExactSupport m r S'.1 :=
    ⟨C, ⟨hCS, hCcard⟩⟩
  exact ⟨F S' C'⟩

/-- Global exact `r`-supports, before imposing containment in a carrier. -/
def claim82GlobalExactSupport (m r : ℕ) :=
  {C : Finset (Fin m) // C.card = r}

/-- The carrier `S` disagrees with the global exact-level function `g`: some `r`-subset `C ⊆ S`
has `L S C ≠ g C`. -/
def claim82GlobalExactDisagreement
    {m ell d r : ℕ} {Alpha : Type*}
    (hrd : r ≤ d)
    (L : claim82LocalFamily m ell d Alpha)
    (g : claim82GlobalExactSupport m r → Alpha)
    (S : claim82Carrier m ell) : Prop :=
  ∃ C : claim82GlobalExactSupport m r,
    ∃ hCS : C.1 ⊆ S.1,
      L S ⟨C.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hCS,
          by simpa [C.2] using hrd⟩⟩ ≠ g C

/-- Triangle inequality for `claim82GlobalExactDisagreement`: if `L` disagrees with `g₂` on `S`,
then `L` disagrees with `g₁` on `S`, or `g₁` and `g₂` differ on some `r`-subset of `S`. -/
lemma claim82_globalExactDisagreement_triangle
    {m ell d r : ℕ} {Alpha : Type*}
    (hrd : r ≤ d)
    (L : claim82LocalFamily m ell d Alpha)
    (g₁ g₂ : claim82GlobalExactSupport m r → Alpha)
    (S : claim82Carrier m ell) :
    claim82GlobalExactDisagreement hrd L g₂ S →
      claim82GlobalExactDisagreement hrd L g₁ S ∨
        ∃ C : claim82GlobalExactSupport m r,
          C.1 ⊆ S.1 ∧ g₁ C ≠ g₂ C := by
  intro hS
  rcases hS with ⟨C, hCS, hneq⟩
  by_cases hlocal :
      L S ⟨C.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hCS,
          by simpa [C.2] using hrd⟩⟩ = g₁ C
  · right
    by_contra hNo
    apply hneq
    exact hlocal.trans (by
      by_contra hne
      exact hNo ⟨C, hCS, hne⟩)
  · left
    exact ⟨C, hCS, hlocal⟩

/-- The two global exact-level functions `g₁` and `g₂` differ on some `r`-subset of `S`. -/
def claim82GlobalExactPairDisagreement
    {m ell r : ℕ} {Alpha : Type*}
    (g₁ g₂ : claim82GlobalExactSupport m r → Alpha)
    (S : claim82Carrier m ell) : Prop :=
  ∃ C : claim82GlobalExactSupport m r,
    C.1 ⊆ S.1 ∧ g₁ C ≠ g₂ C

/-- If every `r`-subset of `S` lies in one of the carriers `T j`, then a mismatch of `g₁` and
`g₂` on `S` is a mismatch on some `T j`. -/
lemma claim82_globalExactPairDisagreement_of_cover
    {m ell r : ℕ} {Alpha : Type*}
    (g₁ g₂ : claim82GlobalExactSupport m r → Alpha)
    (S : claim82Carrier m ell)
    {J : Type*}
    (T : J → claim82Carrier m ell)
    (hcover :
      ∀ C : claim82GlobalExactSupport m r, C.1 ⊆ S.1 →
        ∃ j : J, C.1 ⊆ (T j).1) :
    claim82GlobalExactPairDisagreement g₁ g₂ S →
      ∃ j : J, claim82GlobalExactPairDisagreement g₁ g₂ (T j) := by
  rintro ⟨C, hCS, hneq⟩
  obtain ⟨j, hj⟩ := hcover C hCS
  exact ⟨j, C, hj, hneq⟩

/-- The index of the block containing position `x` when `Fin q` is cut into consecutive blocks of
length `b` (there are at most `p` blocks since `q ≤ p * b`). The small-overlap coupling of DFH25
partitions an ordered finite set into `3 * r` consecutive blocks and takes unions of `r` blocks. -/
def claim82BlockIndex {q p b : ℕ} (hb : 0 < b) (hq : q ≤ p * b)
    (x : Fin q) : Fin p :=
  ⟨x.1 / b, (Nat.div_lt_iff_lt_mul hb).2 (x.2.trans_le hq)⟩

/-- The positions `[i b, (i + 1) b)` of the `i`-th block of length `b` in `Fin q`. -/
def claim82BlockIndices (q p b : ℕ) (i : Fin p) : Finset (Fin q) :=
  (Finset.univ : Finset (Fin q)).filter
    (fun x => i.1 * b ≤ x.1 ∧ x.1 < (i.1 + 1) * b)

lemma claim82BlockIndices_card_le
    {q p : ℕ} (b : ℕ) (i : Fin p) :
    (claim82BlockIndices q p b i).card ≤ b := by
  let E : Fin q ↪ ℕ := ⟨fun x => x.1, Fin.val_injective⟩
  have hsub :
      (claim82BlockIndices q p b i).image E ⊆
        Finset.Ico (i.1 * b) ((i.1 + 1) * b) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
  have hcard :
      (claim82BlockIndices q p b i).card =
        ((claim82BlockIndices q p b i).image E).card := by
    symm
    exact Finset.card_image_of_injective _ E.injective
  calc
    (claim82BlockIndices q p b i).card =
        ((claim82BlockIndices q p b i).image E).card := hcard
    _ ≤ (Finset.Ico (i.1 * b) ((i.1 + 1) * b)).card :=
      Finset.card_le_card hsub
    _ = (i.1 + 1) * b - i.1 * b := by simp
    _ = b := by
      rw [Nat.add_mul]
      simp

/-- The `i`-th block of `X`: the points of `X` whose positions in the increasing enumeration of
`X` lie in `claim82BlockIndices q p b i`. -/
def claim82Block {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ) (i : Fin p) : Finset α :=
  (claim82BlockIndices q p b i).image
    (fun x => (X.orderIsoOfFin hX x).1)

/-- The union of the blocks of `X` with index in `J`. -/
def claim82BlockUnion {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ)
    (J : Finset (Fin p)) : Finset α :=
  J.biUnion (fun i => claim82Block X hX b i)

lemma claim82Block_subset {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ) (i : Fin p) :
    claim82Block X hX b i ⊆ X := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
  exact (X.orderIsoOfFin hX y).2

lemma claim82Block_card_le {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ) (i : Fin p) :
    (claim82Block X hX b i).card ≤ b := by
  have hinj : Function.Injective
      (fun x : Fin q => (X.orderIsoOfFin hX x).1) := by
    intro x y hxy
    apply (X.orderIsoOfFin hX).injective
    exact Subtype.ext hxy
  rw [claim82Block, Finset.card_image_of_injective _ hinj]
  exact claim82BlockIndices_card_le b i

lemma claim82BlockUnion_subset {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ) (J : Finset (Fin p)) :
    claim82BlockUnion X hX b J ⊆ X := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
  exact claim82Block_subset X hX b i hxi

lemma claim82BlockUnion_card_le {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ) (J : Finset (Fin p)) :
    (claim82BlockUnion X hX b J).card ≤ J.card * b := by
  calc
    (claim82BlockUnion X hX b J).card ≤
        ∑ i ∈ J, (claim82Block X hX b i).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ J, b := by
      exact Finset.sum_le_sum fun i hi => claim82Block_card_le X hX b i
    _ = J.card * b := by simp

lemma claim82BlockUnion_cover
    {α : Type*} [LinearOrder α]
    (X : Finset α) {q p b r : ℕ} (hX : X.card = q)
    (hb : 0 < b) (hq : q ≤ p * b) (hr : r ≤ p)
    (C : Finset α) (hCX : C ⊆ X) (hCr : C.card ≤ r) :
    ∃ J : Finset (Fin p), J.card = r ∧
      C ⊆ claim82BlockUnion X hX b J := by
  let e : Fin q ≃o X := X.orderIsoOfFin hX
  let fC : C → Fin p := fun x =>
    claim82BlockIndex hb hq (e.symm ⟨x.1, hCX x.2⟩)
  let I : Finset (Fin p) := C.attach.image fC
  have hIcard : I.card ≤ r := by
    calc
      I.card ≤ C.attach.card := Finset.card_image_le
      _ = C.card := Finset.card_attach
      _ ≤ r := hCr
  obtain ⟨J, hIJ, hJcard⟩ :=
    Finset.exists_superset_card_eq (s := I) hIcard (by simpa using hr)
  refine ⟨J, hJcard, ?_⟩
  intro x hxC
  let xC : C := ⟨x, hxC⟩
  let y : Fin q := e.symm ⟨xC.1, hCX xC.2⟩
  let i : Fin p := fC xC
  have hiI : i ∈ I := by
    exact Finset.mem_image.mpr ⟨xC, Finset.mem_attach C xC, rfl⟩
  have hiJ : i ∈ J := hIJ hiI
  have hiy : y ∈ claim82BlockIndices q p b i := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hindex : claim82BlockIndex hb hq y = i := by
      simp [i, fC, y, xC]
    rw [← hindex]
    constructor
    · exact Nat.div_mul_le_self y.1 b
    · exact (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self (y.1 / b))
  have hix : x ∈ claim82Block X hX b i := by
    apply Finset.mem_image.mpr
    refine ⟨y, hiy, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨xC.1, hCX xC.2⟩)
  exact Finset.mem_biUnion.mpr ⟨i, hiJ, hix⟩

/-- The `i`-th block of `X` after reordering its points by `σ`: the image of the positions
`[i b, (i + 1) b)` under `σ` followed by the increasing enumeration `Fin q ≃ X`. The paper
randomizes the order of the points before forming the block unions; here the block positions stay
fixed and `σ` permutes the ordered carrier. -/
def claim82PermutedBlock {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ) (σ : Equiv.Perm (Fin q))
    (i : Fin p) : Finset α :=
  (claim82BlockIndices q p b i).image
    (fun x => ((σ.trans (X.orderIsoOfFin hX).toEquiv) x).1)

/-- The union of the permuted blocks `claim82PermutedBlock X hX b σ i` over `i ∈ J`. -/
def claim82PermutedBlockUnion {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ) (σ : Equiv.Perm (Fin q))
    (J : Finset (Fin p)) : Finset α :=
  J.biUnion (fun i => claim82PermutedBlock X hX b σ i)

lemma claim82PermutedBlock_subset {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ) (σ : Equiv.Perm (Fin q))
    (i : Fin p) :
    claim82PermutedBlock X hX b σ i ⊆ X := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
  exact (σ.trans (X.orderIsoOfFin hX).toEquiv y).2

lemma claim82PermutedBlock_card_le {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ) (σ : Equiv.Perm (Fin q))
    (i : Fin p) :
    (claim82PermutedBlock X hX b σ i).card ≤ b := by
  have hinj : Function.Injective
      (fun x : Fin q =>
        ((σ.trans (X.orderIsoOfFin hX).toEquiv) x).1) := by
    intro x y hxy
    apply σ.injective
    apply (X.orderIsoOfFin hX).toEquiv.injective
    exact Subtype.ext hxy
  rw [claim82PermutedBlock, Finset.card_image_of_injective _ hinj]
  exact claim82BlockIndices_card_le b i

lemma claim82PermutedBlockUnion_subset {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ) (σ : Equiv.Perm (Fin q))
    (J : Finset (Fin p)) :
    claim82PermutedBlockUnion X hX b σ J ⊆ X := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
  exact claim82PermutedBlock_subset X hX b σ i hxi

lemma claim82PermutedBlockUnion_card_le {α : Type*} [LinearOrder α]
    (X : Finset α) {q p : ℕ} (hX : X.card = q) (b : ℕ) (σ : Equiv.Perm (Fin q))
    (J : Finset (Fin p)) :
    (claim82PermutedBlockUnion X hX b σ J).card ≤ J.card * b := by
  calc
    (claim82PermutedBlockUnion X hX b σ J).card ≤
        ∑ i ∈ J, (claim82PermutedBlock X hX b σ i).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ J, b := by
      exact Finset.sum_le_sum fun i hi =>
        claim82PermutedBlock_card_le X hX b σ i
    _ = J.card * b := by simp

lemma claim82PermutedBlockUnion_cover
    {α : Type*} [LinearOrder α]
    (X : Finset α) {q p b r : ℕ} (hX : X.card = q)
    (hb : 0 < b) (hq : q ≤ p * b) (hr : r ≤ p)
    (σ : Equiv.Perm (Fin q))
    (C : Finset α) (hCX : C ⊆ X) (hCr : C.card ≤ r) :
    ∃ J : Finset (Fin p), J.card = r ∧
      C ⊆ claim82PermutedBlockUnion X hX b σ J := by
  let e : Fin q ≃ ↥X :=
    σ.trans (X.orderIsoOfFin hX).toEquiv
  let fC : C → Fin p := fun x =>
    claim82BlockIndex hb hq (e.symm ⟨x.1, hCX x.2⟩)
  let I : Finset (Fin p) := C.attach.image fC
  have hIcard : I.card ≤ r := by
    calc
      I.card ≤ C.attach.card := Finset.card_image_le
      _ = C.card := Finset.card_attach
      _ ≤ r := hCr
  obtain ⟨J, hIJ, hJcard⟩ :=
    Finset.exists_superset_card_eq (s := I) hIcard (by simpa using hr)
  refine ⟨J, hJcard, ?_⟩
  intro x hxC
  let xC : C := ⟨x, hxC⟩
  let y : Fin q := e.symm ⟨xC.1, hCX xC.2⟩
  let i : Fin p := fC xC
  have hiI : i ∈ I := by
    exact Finset.mem_image.mpr ⟨xC, Finset.mem_attach C xC, rfl⟩
  have hiJ : i ∈ J := hIJ hiI
  have hiy : y ∈ claim82BlockIndices q p b i := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hindex : claim82BlockIndex hb hq y = i := by
      simp [i, fC, y]
    rw [← hindex]
    constructor
    · exact Nat.div_mul_le_self y.1 b
    · exact (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self (y.1 / b))
  have hix : x ∈ claim82PermutedBlock X hX b σ i := by
    apply Finset.mem_image.mpr
    refine ⟨y, hiy, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨xC.1, hCX xC.2⟩)
  exact Finset.mem_biUnion.mpr ⟨i, hiJ, hix⟩

/-- A fixed position subset becomes a uniform subset of the ordered carrier
after averaging over the random ordering. -/
lemma claim82_avg_perm_finset_image_eq_uniform
    {n h : ℕ} (P0 : Finset (Fin n)) (hP : P0.card = h)
    (f : Finset (Fin n) → ℝ) :
    Probability.avg (fun σ : Equiv.Perm (Fin n) => f (P0.image σ)) =
      Probability.avg (fun A : {A : Finset (Fin n) //
        A ∈ (Finset.univ : Finset (Fin n)).powersetCard h} => f A.1) := by
  let map : Equiv.Perm (Fin n) →
      {A : Finset (Fin n) //
        A ∈ (Finset.univ : Finset (Fin n)).powersetCard h} := fun σ =>
    ⟨P0.image σ, by
      rw [Finset.mem_powersetCard]
      constructor
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        exact Finset.mem_univ _
      · rw [Finset.card_image_of_injective _ σ.injective, hP]⟩
  let d : ℕ := Nat.factorial h * Nat.factorial (n - h)
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hreg : ∀ A : {A : Finset (Fin n) //
      A ∈ (Finset.univ : Finset (Fin n)).powersetCard h},
      Fintype.card {σ : Equiv.Perm (Fin n) // map σ = A} = d := by
    intro A
    have hA : A.1.card = h :=
      (Finset.mem_powersetCard.mp A.2).2
    let e : {σ : Equiv.Perm (Fin n) // map σ = A} ≃
        finsetPermImageFiber P0 A.1 :=
      { toFun := fun σ =>
          ⟨σ.1, by
            have hEq := congrArg Subtype.val σ.2
            simpa [map] using hEq⟩
        invFun := fun σ =>
          ⟨σ.1, by
            apply Subtype.ext
            simpa [map] using σ.2⟩
        left_inv := by intro σ; rfl
        right_inv := by intro σ; rfl }
    rw [Fintype.card_congr e]
    rw [finsetPermImageFiber_card P0 A.1 (hP.trans hA.symm)]
    simp [d, hP]
  have hdecomp := Probability.avg_eq_avg_fiber_avg_of_fiber_card_const_pos
    map (fun σ : Equiv.Perm (Fin n) => f (map σ)) hd hreg
  calc
    Probability.avg (fun σ : Equiv.Perm (Fin n) => f (P0.image σ)) =
        Probability.avg (fun σ : Equiv.Perm (Fin n) => f (map σ)) := by
      apply Probability.avg_eq_of_const
      intro σ
      rfl
    _ = Probability.avg (fun A : {A : Finset (Fin n) //
        A ∈ (Finset.univ : Finset (Fin n)).powersetCard h} =>
        Probability.avg (fun σ : {σ : Equiv.Perm (Fin n) // map σ = A} =>
          f (map σ.1))) := hdecomp
    _ = Probability.avg (fun A : {A : Finset (Fin n) //
        A ∈ (Finset.univ : Finset (Fin n)).powersetCard h} => f A.1) := by
      apply Probability.avg_eq_of_const
      intro A
      let : Nonempty {σ : Equiv.Perm (Fin n) // map σ = A} :=
        Fintype.card_pos_iff.mp (by rw [hreg A]; exact hd)
      calc
        Probability.avg (fun σ : {σ : Equiv.Perm (Fin n) // map σ = A} =>
            f (map σ.1)) =
            Probability.avg (fun _ : {σ : Equiv.Perm (Fin n) // map σ = A} =>
              f A.1) := by
          apply Probability.avg_eq_of_const
          intro σ
          exact congrArg (fun Z => f Z.1) σ.2
        _ = f A.1 := Probability.avg_const _

/-- The increasing enumeration of `X` transports the `h`-subsets of positions `Fin q` to the
`h`-subsets of `X`. -/
noncomputable def claim82_subsetsOfFinset_equiv
    {α : Type*} [LinearOrder α] [Fintype α]
    (X : Finset α) (q h : ℕ) (hX : X.card = q) :
    {A : Finset (Fin q) // A.card = h} ≃
      {R : Finset α // R ⊆ X ∧ R.card = h} := by
  classical
  let e : Fin q ≃ ↥X := (X.orderIsoOfFin hX).toEquiv
  let toX : Fin q → α := fun x => (e x).1
  have htoX : Function.Injective toX := by
    intro a b hab
    apply e.injective
    exact Subtype.ext hab
  have hpreimageCard : ∀ (R : Finset α), R ⊆ X →
      (R.preimage (fun x : ↥X => x.1) Subtype.val_injective.injOn).card = R.card := by
    intro R hRX
    rw [Finset.card_preimage]
    congr 1
    apply Finset.filter_eq_self.mpr
    intro x hx
    exact ⟨⟨x, hRX hx⟩, rfl⟩
  let f :
      {A : Finset (Fin q) // A.card = h} →
        {R : Finset α // R ⊆ X ∧ R.card = h} :=
    fun A =>
      ⟨A.1.image toX, by
        constructor
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          exact (e y).2
        · rw [Finset.card_image_of_injective _ htoX]
          exact A.2⟩
  let g :
      {R : Finset α // R ⊆ X ∧ R.card = h} →
        {A : Finset (Fin q) // A.card = h} :=
    fun R =>
      ⟨(R.1.preimage (fun x : ↥X => x.1) Subtype.val_injective.injOn).map
          e.symm.toEmbedding, by
        rw [Finset.card_map, hpreimageCard R.1 R.2.1]
        exact R.2.2⟩
  exact
    { toFun := f
      invFun := g
      left_inv := by
        intro A
        apply Subtype.ext
        dsimp [f, g]
        ext x
        simp [toX, e]
      right_inv := by
        intro R
        apply Subtype.ext
        dsimp [f, g]
        ext x
        constructor
        · intro hx
          simp only [Finset.mem_image, Finset.mem_map] at hx
          rcases hx with ⟨y, hy, hxy⟩
          rcases hy with ⟨z, hz, heq⟩
          rw [Finset.mem_preimage] at hz
          change e.symm z = y at heq
          have hzx : (z : α) = x := by
            calc
              (z : α) = toX (e.symm z) := by simp [toX]
              _ = toX y := by rw [heq]
              _ = x := hxy
          rw [← hzx]
          exact hz
        · intro hx
          have hxX : x ∈ X := R.2.1 hx
          let y : ↥X := ⟨x, hxX⟩
          have hy : y ∈
              R.1.preimage (fun z : ↥X => z.1) Subtype.val_injective.injOn := by
            rw [Finset.mem_preimage]
            simpa [y] using hx
          apply Finset.mem_image.mpr
          refine ⟨e.symm y, ?_, ?_⟩
          · exact Finset.mem_map.mpr
              ⟨y, hy, by
                change e.symm y = e.symm y
                rfl⟩
          · change (e (e.symm y)).1 = x
            simp [y] }

/-- The randomized block union is the image of one fixed position subset under
the carrier order followed by the random permutation. -/
lemma claim82_permutedBlockUnion_eq_position_image
    {α : Type*} [LinearOrder α]
    (X : Finset α) {q p b : ℕ} (hX : X.card = q)
    (J : Finset (Fin p))
    (σ : Equiv.Perm (Fin q)) :
    claim82PermutedBlockUnion X hX b σ J =
      ((J.biUnion (fun i => claim82BlockIndices q p b i)).image σ).image
        (fun x => (X.orderIsoOfFin hX x).1) := by
  simp only [claim82PermutedBlockUnion, claim82PermutedBlock,
    Finset.biUnion_image]
  exact Finset.biUnion_congr rfl (by
    intro i hi
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x hx
    rfl)

set_option maxHeartbeats 1000000 in
/-- Averaging a randomized block union is uniform over fixed-cardinality
subsets of the carrier.  This is the position-randomization step in the
small-overlap coupling. -/
lemma claim82_avg_permutedBlockUnion_eq_uniform
    {α : Type*} [LinearOrder α] [Fintype α]
    (X : Finset α) {q p b : ℕ} (hX : X.card = q)
    (J : Finset (Fin p))
    (f : Finset α → ℝ) :
    Probability.avg (fun σ : Equiv.Perm (Fin q) =>
      f (claim82PermutedBlockUnion X hX b σ J)) =
    Probability.avg (fun R : {R : Finset α // R ⊆ X ∧
        R.card = (J.biUnion (fun i => claim82BlockIndices q p b i)).card} =>
        f R.1) := by
  let P0 : Finset (Fin q) :=
    J.biUnion (fun i => claim82BlockIndices q p b i)
  let pos :
      {A : Finset (Fin q) //
        A ∈ (Finset.univ : Finset (Fin q)).powersetCard P0.card} ≃
      {A : Finset (Fin q) // A.card = P0.card} := by
    exact
      { toFun := fun A => ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
        invFun := fun A =>
          ⟨A.1, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, A.2⟩⟩
        left_inv := by intro A; rfl
        right_inv := by intro A; rfl }
  let subX := claim82_subsetsOfFinset_equiv X q P0.card hX
  let e := pos.trans subX
  have hperm := claim82_avg_perm_finset_image_eq_uniform
    P0 (by rfl) (fun A => f (A.image (fun x => (X.orderIsoOfFin hX x).1)))
  calc
    Probability.avg (fun σ : Equiv.Perm (Fin q) =>
        f (claim82PermutedBlockUnion X hX b σ J)) =
        Probability.avg (fun σ : Equiv.Perm (Fin q) =>
          f ((P0.image σ).image (fun x => (X.orderIsoOfFin hX x).1))) := by
            apply Probability.avg_eq_of_const
            intro σ
            rw [claim82_permutedBlockUnion_eq_position_image X hX J σ]
    _ = Probability.avg (fun A : {A : Finset (Fin q) //
        A ∈ (Finset.univ : Finset (Fin q)).powersetCard P0.card} =>
        f (A.1.image (fun x => (X.orderIsoOfFin hX x).1))) := hperm
    _ = Probability.avg (fun R : {R : Finset α // R ⊆ X ∧ R.card = P0.card} =>
        f R.1) := by
          rw [← Probability.avg_equiv e]
          apply Probability.avg_eq_of_const
          intro A
          simp [e, pos, subX, claim82_subsetsOfFinset_equiv]
          apply congrArg f
          ext x
          simp

/-- The image `σ(S)` of an `ell`-carrier `S` under a coordinate permutation `σ` of `Fin m`. -/
noncomputable def claim82CarrierPermImage
    {m ell : ℕ} (σ : Equiv.Perm (Fin m))
    (S : claim82Carrier m ell) : claim82Carrier m ell := by
  classical
  refine ⟨S.1.image σ, ?_⟩
  change S.1.image σ ∈ (Finset.univ : Finset (Fin m)).powersetCard ell
  rw [Finset.mem_powersetCard]
  constructor
  · intro x hx
    exact Finset.mem_univ _
  · rw [Finset.card_image_of_injective _ σ.injective]
    exact (Finset.mem_powersetCard.mp S.2).2

lemma claim82CarrierPermImage_symm
    {m ell : ℕ} (σ : Equiv.Perm (Fin m))
    (S : claim82Carrier m ell) :
    claim82CarrierPermImage σ.symm (claim82CarrierPermImage σ S) = S := by
  apply Subtype.ext
  simp [claim82CarrierPermImage, Finset.image_image]

/-- A coordinate permutation `σ` maps the `ell`-carriers containing `A ∪ B` bijectively onto
those containing `σ(A) ∪ σ(B)`. -/
noncomputable def claim82CompletionFiberPermEquiv
    {m ell : ℕ} (σ : Equiv.Perm (Fin m))
    (A B : Finset (Fin m)) :
    {T : claim82Carrier m ell // A ∪ B ⊆ T.1} ≃
      {T : claim82Carrier m ell //
        A.image σ ∪ B.image σ ⊆ T.1} := by
  let f :
      {T : claim82Carrier m ell // A ∪ B ⊆ T.1} →
        {T : claim82Carrier m ell //
          A.image σ ∪ B.image σ ⊆ T.1} := fun T =>
    ⟨claim82CarrierPermImage σ T.1, by
      rw [← Finset.image_union]
      exact Finset.image_subset_image T.2⟩
  let g :
      {T : claim82Carrier m ell //
          A.image σ ∪ B.image σ ⊆ T.1} →
        {T : claim82Carrier m ell // A ∪ B ⊆ T.1} := fun T =>
    ⟨claim82CarrierPermImage σ.symm T.1, by
      intro x hx
      have hx' : σ x ∈ A.image σ ∪ B.image σ := by
        rw [Finset.mem_union]
        rcases Finset.mem_union.mp hx with hxA | hxB
        · left
          exact Finset.mem_image.mpr ⟨x, hxA, rfl⟩
        · right
          exact Finset.mem_image.mpr ⟨x, hxB, rfl⟩
      have hTx : σ x ∈ T.1.1 := T.2 hx'
      exact Finset.mem_image.mpr ⟨σ x, hTx, by simp⟩⟩
  exact
    { toFun := f
      invFun := g
      left_inv := by
        intro T
        dsimp [f, g]
        apply Subtype.ext
        apply Subtype.ext
        simp [claim82CarrierPermImage, Finset.image_image]
      right_inv := by
        intro T
        dsimp [f, g]
        apply Subtype.ext
        apply Subtype.ext
        simp [claim82CarrierPermImage, Finset.image_image] }

/-- The block union of `S \ U` indexed by `J`: the set `S \ U`, of size `ell - (t - r)`, is cut
in its increasing order into `3 * r` consecutive blocks of length `⌈(ell - (t - r)) / (3 r)⌉`,
and the blocks with index in `J` are united. The small-overlap hypothesis `4 * t ≤ ell` is not
needed here; it is used to fit the common decoder base into an `ell`-carrier
(`claim82_smallOverlap_commonCarrier`). -/
noncomputable def claim82SmallOverlapBlockUnion
    {m ell t r : ℕ}
    (hrpos : 0 < r) (hrt : r ≤ t) (htell : t < ell)
    (U : claim82Carrier m (t - r))
    (S : claim82Carrier m ell)
    (hUS : U.1 ⊆ S.1)
    (J : Finset (Fin (3 * r))) : Finset (Fin m) := by
  let X : Finset (Fin m) := SDiff.sdiff S.1 U.1
  let q : ℕ := ell - (t - r)
  let p : ℕ := 3 * r
  let b : ℕ := (q + p - 1) / p
  have hSCard : S.1.card = ell :=
    (Finset.mem_powersetCard.mp S.2).2
  have hUCard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  have hXCard : X.card = q := by
    dsimp [X, q]
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hqpos : 0 < q := by
    dsimp [q]
    omega
  have hppos : 0 < p := by
    dsimp [p]
    omega
  have hbpos : 0 < b := by
    dsimp [b]
    apply Nat.div_pos
    · omega
    · exact hppos
  have hqbound : q ≤ p * b := by
    dsimp [b]
    have hmod : (q + p - 1) % p < p := Nat.mod_lt _ hppos
    have hdiv := Nat.div_add_mod (q + p - 1) p
    omega
  exact claim82BlockUnion X hXCard b J

/-- The block union of `claim82SmallOverlapBlockUnion` after reordering `S \ U` by the
permutation `σ`. Averaging over `σ` makes the order of the points of `S \ U` uniformly random, as
required for the common-extension marginal. -/
noncomputable def claim82SmallOverlapPermutedBlockUnion
    {m ell t r : ℕ}
    (hrpos : 0 < r) (hrt : r ≤ t) (htell : t < ell)
    (U : claim82Carrier m (t - r))
    (S : claim82Carrier m ell)
    (hUS : U.1 ⊆ S.1)
    (σ : Equiv.Perm (Fin (ell - (t - r))))
    (J : Finset (Fin (3 * r))) : Finset (Fin m) := by
  let X : Finset (Fin m) := SDiff.sdiff S.1 U.1
  let q : ℕ := ell - (t - r)
  let p : ℕ := 3 * r
  let b : ℕ := (q + p - 1) / p
  have hSCard : S.1.card = ell :=
    (Finset.mem_powersetCard.mp S.2).2
  have hUCard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  have hXCard : X.card = q := by
    dsimp [X, q]
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hqpos : 0 < q := by
    dsimp [q]
    omega
  have hppos : 0 < p := by
    dsimp [p]
    omega
  have hbpos : 0 < b := by
    dsimp [b]
    apply Nat.div_pos
    · omega
    · exact hppos
  have hqbound : q ≤ p * b := by
    dsimp [b]
    have hmod : (q + p - 1) % p < p := Nat.mod_lt _ hppos
    have hdiv := Nat.div_add_mod (q + p - 1) p
    omega
  exact claim82PermutedBlockUnion X hXCard b σ J

/-- The uniform average `Probability.avg` does not depend on the `Fintype` instance. -/
theorem claim82_avg_fintype_invariant
    {α : Type*} (i₁ i₂ : Fintype α) (g : α → ℝ) :
      @Probability.avg α i₁ g = @Probability.avg α i₂ g := by
  unfold Probability.avg
  have hsum :
      (@Finset.univ α i₁).sum g = (@Finset.univ α i₂).sum g := by
    exact @Fintype.sum_equiv α α ℝ i₁ i₂ inferInstance
      (Equiv.refl α) g g (fun x => rfl)
  have hcard :
      @Fintype.card α i₁ = @Fintype.card α i₂ := by
    exact @Fintype.card_congr α α i₁ i₂ (Equiv.refl α)
  rw [hsum, hcard]

/-- A normalized linear functional `L` on functions `α → ℝ` that is invariant under a transitive
family of permutations of `α` is the uniform average. -/
theorem claim82_avg_eq_of_transitive_invariant
    {α : Type*} [Fintype α] [Nonempty α]
    (L : (α → ℝ) → ℝ)
    (hsum : ∀ (g : α → α → ℝ),
      L (fun y => ∑ x, g x y) = ∑ x, L (fun y => g x y))
    (hmul : ∀ (c : ℝ) (g : α → ℝ),
      L (fun y => c * g y) = c * L g)
    (hone : L (fun _ => 1) = 1)
    (htransport : ∀ x y : α, ∃ e : Equiv.Perm α, e x = y ∧
      ∀ (g : α → ℝ), L (fun z => g (e z)) = L g)
    (f : α → ℝ) :
    L f = Probability.avg f := by
  classical
  let w : α → ℝ := fun x => L (fun y => if y = x then (1 : ℝ) else 0)
  have hw_eq (x y : α) : w x = w y := by
    obtain ⟨e, he, hinv⟩ := htransport x y
    have hfun :
        (fun z : α => if e z = y then (1 : ℝ) else 0) =
          (fun z : α => if z = x then (1 : ℝ) else 0) := by
      funext z
      by_cases hz : z = x
      · subst z
        simp [he]
      · have hne : e z ≠ y := by
          intro hzy
          apply hz
          exact e.injective (hzy.trans he.symm)
        simp [hz, hne]
    calc
      w x = L (fun z : α => if e z = y then (1 : ℝ) else 0) := by
        exact (congrArg L hfun).symm
      _ = L (fun z : α => if z = y then (1 : ℝ) else 0) := by
        simpa using hinv (fun z : α => if z = y then (1 : ℝ) else 0)
      _ = w y := by rfl
  let x₀ : α := Classical.choice (inferInstance : Nonempty α)
  have hw (x : α) : w x = w x₀ := hw_eq x x₀
  have hsumw : ∑ x : α, w x = 1 := by
    rw [← hone]
    rw [← hsum]
    congr 1
    funext y
    simp
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  have hwcard : (Fintype.card α : ℝ) * w x₀ = 1 := by
    simpa [hw, nsmul_eq_mul] using hsumw
  have hLf : L f = ∑ x : α, f x * w x := by
    calc
      L f = L (fun y => ∑ x : α, if y = x then f x else 0) := by
        congr 1
        funext y
        simp
      _ = ∑ x : α, L (fun y => if y = x then f x else 0) := hsum _
      _ = ∑ x : α, f x * w x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [show (fun y : α => if y = x then f x else 0) =
            (fun y : α => f x * (if y = x then (1 : ℝ) else 0)) by
              funext y
              by_cases h : y = x <;> simp [h]]
        rw [hmul]
  rw [hLf]
  simp_rw [hw]
  calc
    (∑ x : α, f x * w x₀) = w x₀ * ∑ x : α, f x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = Probability.avg f := by
      unfold Probability.avg
      apply (eq_div_iff hcard).2
      calc
        (w x₀ * ∑ x : α, f x) * (Fintype.card α : ℝ) =
            (∑ x : α, f x) * ((Fintype.card α : ℝ) * w x₀) := by ring
        _ = ∑ x : α, f x := by rw [hwcard]; ring

/-- The action of a permutation `σ` with `σ(B) = B` on the `ell`-carriers containing `B`. -/
noncomputable def claim82TargetPermEquiv
    {m ell : ℕ} (B : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (hB : B.image σ = B) :
    {T : claim82Carrier m ell // B ⊆ T.1} ≃
      {T : claim82Carrier m ell // B ⊆ T.1} := by
  have hBsymm : B.image σ.symm = B := by
    have h := congrArg (fun A : Finset (Fin m) => A.image σ.symm) hB
    simpa [Finset.image_image] using h.symm
  let f : {T : claim82Carrier m ell // B ⊆ T.1} →
      {T : claim82Carrier m ell // B ⊆ T.1} := fun T =>
    ⟨claim82CarrierPermImage σ T.1, by
      intro x hx
      have hx' : x ∈ B.image σ := by
        rw [hB]
        exact hx
      rcases Finset.mem_image.mp hx' with ⟨y, hy, rfl⟩
      exact Finset.mem_image.mpr ⟨y, T.2 hy, rfl⟩⟩
  let f' : {T : claim82Carrier m ell // B ⊆ T.1} →
      {T : claim82Carrier m ell // B ⊆ T.1} := fun T =>
    ⟨claim82CarrierPermImage σ.symm T.1, by
      intro x hx
      have hx' : x ∈ B.image σ.symm := by
        rw [hBsymm]
        exact hx
      rcases Finset.mem_image.mp hx' with ⟨y, hy, rfl⟩
      exact Finset.mem_image.mpr ⟨y, T.2 hy, rfl⟩⟩
  exact
    { toFun := f
      invFun := f'
      left_inv := by
        intro T
        apply Subtype.ext
        apply Subtype.ext
        simp [f, f', claim82CarrierPermImage, Finset.image_image]
      right_inv := by
        intro T
        apply Subtype.ext
        apply Subtype.ext
        simp [f, f', claim82CarrierPermImage, Finset.image_image] }

/-- The pointwise stabilizer of `B` acts transitively on the `ell`-carriers containing `B`: any
two of them are related by a permutation fixing every point of `B`. -/
theorem claim82_target_extension_transitive
    {m ell : ℕ} (B : Finset (Fin m))
    (T0 T1 : {T : claim82Carrier m ell // B ⊆ T.1}) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ x, x ∈ B → σ x = x) ∧
        claim82CarrierPermImage σ T0.1 = T1.1 := by
  classical
  let sumDiffEquiv : ∀ (A T : Finset (Fin m)), A ⊆ T →
      (↥A ⊕ ↥(T \ A)) ≃ ↥T := by
    intro A T hAT
    let f : (↥A ⊕ ↥(T \ A)) → ↥T := fun z =>
      match z with
      | Sum.inl a => ⟨a.1, hAT a.2⟩
      | Sum.inr b => ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩
    let g : ↥T → (↥A ⊕ ↥(T \ A)) := fun x =>
      if hx : x.1 ∈ A then Sum.inl ⟨x.1, hx⟩
      else Sum.inr ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    exact
      { toFun := f
        invFun := g
        left_inv := by
          intro z
          cases z with
          | inl a =>
              dsimp [f, g]
              simp [a.2]
          | inr b =>
              dsimp [f, g]
              simp [Finset.mem_sdiff.mp b.2 |>.2]
        right_inv := by
          intro x
          dsimp [f, g]
          by_cases hx : x.1 ∈ A
          · simp [hx]
          · simp [hx] }
  let e0 := sumDiffEquiv B T0.1.1 T0.2
  let e1 := sumDiffEquiv B T1.1.1 T1.2
  have hDcard : (T0.1.1 \ B).card = (T1.1.1 \ B).card := by
    have hT0 := (Finset.mem_powersetCard.mp T0.1.2).2
    have hT1 := (Finset.mem_powersetCard.mp T1.1.2).2
    rw [Finset.card_sdiff_of_subset T0.2, Finset.card_sdiff_of_subset T1.2]
    omega
  let eD : (↥(T0.1.1 \ B)) ≃ (↥(T1.1.1 \ B)) :=
    Fintype.equivOfCardEq (by
      simpa only [Fintype.card_coe] using hDcard)
  let eT : (↥T0.1.1) ≃ (↥T1.1.1) :=
    e0.symm.trans ((Equiv.sumCongr (Equiv.refl ↥B) eD).trans e1)
  let σ : Equiv.Perm (Fin m) := Equiv.extendSubtype eT
  have hfix (x : Fin m) (hx : x ∈ B) : σ x = x := by
    rw [Equiv.extendSubtype_apply_of_mem eT x (T0.2 hx)]
    dsimp [eT, e0, e1, sumDiffEquiv]
    simp [hx]
  refine ⟨σ, hfix, ?_⟩
  apply Subtype.ext
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rw [Equiv.extendSubtype_apply_of_mem eT y hy]
    exact (eT ⟨y, hy⟩).2
  · intro hx
    let y := (eT.symm ⟨x, hx⟩)
    have hy : y.1 ∈ T0.1.1 := y.2
    refine Finset.mem_image.mpr ⟨y.1, hy, ?_⟩
    dsimp [y]
    rw [Equiv.extendSubtype_apply_of_mem eT y hy]
    exact congrArg Subtype.val (eT.apply_symm_apply ⟨x, hx⟩)

set_option maxHeartbeats 1000000 in
/-- The fixed-block randomized completion has the uniform common-extension
marginal required by the small-overlap coupling. -/
theorem claim82SmallOverlap_completion_marginal
    {m ell t r : ℕ}
    (hrpos : 0 < r) (hrt : r ≤ t) (htell : t < ell)
    (hellm : ell ≤ m) (hsmall : 4 * t ≤ ell)
    (U₁ U₂ : claim82Carrier m (t - r))
    (J : Finset (Fin (3 * r))) (hJ : J.card = r)
    (f : claim82Carrier m ell → ℝ) :
    Probability.avg (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
      Probability.avg (fun σ : Equiv.Perm (Fin (ell - (t - r))) =>
        Probability.avg (fun T : {T : claim82Carrier m ell //
          U₁.1 ∪ U₂.1 ∪
            claim82SmallOverlapPermutedBlockUnion
              hrpos hrt htell U₁ S.1 S.2 σ J ⊆ T.1} =>
          f T.1))) =
    Probability.avg (fun T : {T : claim82Carrier m ell //
      U₁.1 ∪ U₂.1 ⊆ T.1} => f T.1) := by
  let B : Finset (Fin m) := U₁.1 ∪ U₂.1
  let q : ℕ := ell - (t - r)
  let p : ℕ := 3 * r
  let b : ℕ := (q + p - 1) / p
  let P0 : Finset (Fin q) := J.biUnion (fun i => claim82BlockIndices q p b i)
  let SourceS := {S : claim82Carrier m ell // U₁.1 ⊆ S.1}
  let X : SourceS → Finset (Fin m) := fun S => S.1.1 \ U₁.1
  have hrewrite :
      Probability.avg (fun S : SourceS =>
        Probability.avg (fun σ : Equiv.Perm (Fin q) =>
          Probability.avg (fun T : {T : claim82Carrier m ell //
            B ∪ claim82SmallOverlapPermutedBlockUnion
              hrpos hrt htell U₁ S.1 S.2 σ J ⊆ T.1} =>
            f T.1))) =
      Probability.avg (fun S : SourceS =>
        Probability.avg (fun R : {R : Finset (Fin m) // R ⊆ X S ∧
            R.card = P0.card} =>
          Probability.avg (fun T : {T : claim82Carrier m ell // B ∪ R.1 ⊆ T.1} =>
            f T.1))) := by
    apply Probability.avg_eq_of_const
    intro S
    have hSCard : S.1.1.card = ell :=
      (Finset.mem_powersetCard.mp S.1.2).2
    have hUCard : U₁.1.card = t - r :=
      (Finset.mem_powersetCard.mp U₁.2).2
    have hX : (X S).card = q := by
      dsimp [X, q]
      rw [@Finset.card_sdiff_of_subset (Fin m) U₁.1 S.1
        (instDecidableEqFin m) S.2, hSCard, hUCard]
    have hqpos : 0 < q := by
      dsimp [q]
      omega
    have hppos : 0 < p := by
      dsimp [p]
      omega
    have hbpos : 0 < b := by
      dsimp [b]
      apply Nat.div_pos
      · omega
      · exact hppos
    have hqbound : q ≤ p * b := by
      dsimp [b]
      have hmod : (q + p - 1) % p < p := Nat.mod_lt _ hppos
      have hdiv := Nat.div_add_mod (q + p - 1) p
      omega
    have hcand (σ : Equiv.Perm (Fin q)) :
        claim82SmallOverlapPermutedBlockUnion
            hrpos hrt htell U₁ S.1 S.2 σ J =
          claim82PermutedBlockUnion (X S) hX b σ J := by
      unfold claim82SmallOverlapPermutedBlockUnion
      dsimp [X]
    have hperm := claim82_avg_permutedBlockUnion_eq_uniform
      (X := X S) (q := q) (p := p) (b := b) hX J
      (fun R : Finset (Fin m) =>
        Probability.avg (fun T : {T : claim82Carrier m ell // B ∪ R ⊆ T.1} =>
          f T.1))
    calc
      Probability.avg (fun σ : Equiv.Perm (Fin q) =>
          Probability.avg (fun T : {T : claim82Carrier m ell //
              B ∪ claim82SmallOverlapPermutedBlockUnion
              hrpos hrt htell U₁ S.1 S.2 σ J ⊆ T.1} =>
            f T.1)) =
          Probability.avg (fun σ : Equiv.Perm (Fin q) =>
            Probability.avg (fun T : {T : claim82Carrier m ell //
              B ∪ claim82PermutedBlockUnion (X S) hX b σ J ⊆ T.1} =>
              f T.1)) := by
              apply Probability.avg_eq_of_const
              intro σ
              rw [hcand σ]
      _ = Probability.avg (fun R : {R : Finset (Fin m) // R ⊆ X S ∧
          R.card = (J.biUnion (fun i => claim82BlockIndices q p b i)).card} =>
          Probability.avg (fun T : {T : claim82Carrier m ell // B ∪ R.1 ⊆ T.1} =>
            f T.1)) := by
        exact hperm.trans (claim82_avg_fintype_invariant _ _ _)
  calc
    _ = Probability.avg (fun S : SourceS =>
        Probability.avg (fun R : {R : Finset (Fin m) // R ⊆ X S ∧
            R.card = P0.card} =>
          Probability.avg (fun T : {T : claim82Carrier m ell // B ∪ R.1 ⊆ T.1} =>
            f T.1))) := by
      simpa [SourceS, B, q, P0] using hrewrite
    _ = _ := by
      let Target := {T : claim82Carrier m ell // B ⊆ T.1}
      let RType : SourceS → Type := fun S =>
        {R : Finset (Fin m) // R ⊆ X S ∧ R.card = P0.card}
      let TType : Finset (Fin m) → Type := fun R =>
        {T : claim82Carrier m ell // B ∪ R ⊆ T.1}
      let toTarget : ∀ R, TType R → Target := fun R T =>
        ⟨T.1, fun x hx => T.2 (Finset.mem_union_left _ hx)⟩
      have hqpos : 0 < q := by
        dsimp [q]
        omega
      have hppos : 0 < p := by
        dsimp [p]
        omega
      have hbpos : 0 < b := by
        dsimp [b]
        apply Nat.div_pos
        · omega
        · exact hppos
      have hU₁card : U₁.1.card = t - r :=
        (Finset.mem_powersetCard.mp U₁.2).2
      have hU₂card : U₂.1.card = t - r :=
        (Finset.mem_powersetCard.mp U₂.2).2
      have hBcard : B.card ≤ 2 * (t - r) := by
        dsimp [B]
        calc
          (U₁.1 ∪ U₂.1).card ≤ U₁.1.card + U₂.1.card :=
            Finset.card_union_le _ _
          _ = 2 * (t - r) := by rw [hU₁card, hU₂card]; omega
      have hP0card : P0.card ≤ J.card * b := by
        dsimp [P0]
        calc
          (J.biUnion (fun i => claim82BlockIndices q p b i)).card ≤
              ∑ i ∈ J, (claim82BlockIndices q p b i).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ J, b := by
            exact Finset.sum_le_sum fun i hi =>
              claim82BlockIndices_card_le b i
          _ = J.card * b := by simp
      have hP0card' : P0.card ≤ r * b := by
        simpa [hJ] using hP0card
      have hXcard (S : SourceS) : (X S).card = q := by
        have hSCard : S.1.1.card = ell :=
          (Finset.mem_powersetCard.mp S.1.2).2
        dsimp [X, q]
        rw [Finset.card_sdiff_of_subset S.2, hSCard, hU₁card]
      have hTargetNonempty : Nonempty Target := by
        have hBC : B.card ≤ ell := by omega
        obtain ⟨T, hBT, hTcard⟩ :=
          Finset.exists_superset_card_eq hBC (by simpa using hellm)
        refine ⟨⟨⟨T, ?_⟩, ?_⟩⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩
        · exact hBT
      have hSourceNonempty : Nonempty SourceS := by
        have hUC : U₁.1.card ≤ ell := by rw [hU₁card]; omega
        obtain ⟨S, hUS, hScard⟩ :=
          Finset.exists_superset_card_eq hUC (by simpa using hellm)
        refine ⟨⟨⟨S, ?_⟩, ?_⟩⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
        · exact hUS
      let : Nonempty Target := hTargetNonempty
      let : Nonempty SourceS := hSourceNonempty
      have hRNonempty (S : SourceS) : Nonempty (RType S) := by
        let e : (Fin q ≃o X S) := (X S).orderIsoOfFin (hXcard S)
        let R0 : Finset (Fin m) :=
          P0.image (fun x : Fin q => (e x).1)
        have hR0sub : R0 ⊆ X S := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          exact (e y).2
        have hR0card : R0.card = P0.card := by
          dsimp [R0]
          rw [Finset.card_image_of_injective _]
          intro x y hxy
          apply e.toEquiv.injective
          exact Subtype.ext hxy
        exact ⟨⟨R0, hR0sub, hR0card⟩⟩
      have hTNonempty (S : SourceS) (R : RType S) :
          Nonempty (TType R.1) := by
        have hBRcard : (B ∪ R.1).card ≤ ell := by
          calc
            (B ∪ R.1).card ≤ B.card + R.1.card :=
              Finset.card_union_le _ _
            _ ≤ 2 * (t - r) + r * b := by
              rw [R.2.2]
              omega
            _ ≤ ell := by
              have hdiv : 3 * r * b ≤ q + 3 * r - 1 := by
                dsimp [b]
                exact Nat.mul_div_le _ _
              have hdiv' : 3 * (r * b) ≤ q + 3 * r - 1 := by
                simpa [mul_assoc] using hdiv
              have hqeq : q + (t - r) = ell := by
                dsimp [q]
                omega
              have htarget : 2 * (t - r) + r * b ≤ ell := by
                omega
              exact htarget
        obtain ⟨T, hBRT, hTcard⟩ :=
          Finset.exists_superset_card_eq hBRcard (by simpa using hellm)
        refine ⟨⟨⟨T, ?_⟩, ?_⟩⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩
        · exact hBRT
      let : ∀ S : SourceS, Nonempty (RType S) := fun S => hRNonempty S
      let : ∀ (S : SourceS) (R : RType S), Nonempty (TType R.1) :=
        fun S R => hTNonempty S R
      let L : (Target → ℝ) → ℝ := fun g =>
        Probability.avg (fun S : SourceS =>
          Probability.avg (fun R : RType S =>
            Probability.avg (fun T : TType R.1 => g (toTarget R.1 T))))
      have hsumL : ∀ (g : Target → Target → ℝ),
          L (fun y => ∑ x, g x y) = ∑ x, L (fun y => g x y) := by
        intro g
        dsimp [L]
        calc
          Probability.avg (fun S : SourceS =>
              Probability.avg (fun R : RType S =>
                Probability.avg (fun T : TType R.1 =>
                  ∑ x, g x (toTarget R.1 T)))) =
              Probability.avg (fun S : SourceS =>
                Probability.avg (fun R : RType S =>
                  ∑ x, Probability.avg (fun T : TType R.1 =>
                    g x (toTarget R.1 T)))) := by
            apply Probability.avg_eq_of_const
            intro S
            apply Probability.avg_eq_of_const
            intro R
            exact Probability.avg_sum_comm _
          _ = Probability.avg (fun S : SourceS =>
                ∑ x, Probability.avg (fun R : RType S =>
                  Probability.avg (fun T : TType R.1 =>
                    g x (toTarget R.1 T)))) := by
            apply Probability.avg_eq_of_const
            intro S
            exact Probability.avg_sum_comm _
          _ = ∑ x, Probability.avg (fun S : SourceS =>
                Probability.avg (fun R : RType S =>
                  Probability.avg (fun T : TType R.1 =>
                    g x (toTarget R.1 T)))) := by
            exact Probability.avg_sum_comm _
      have hmulL : ∀ (c : ℝ) (g : Target → ℝ),
          L (fun y => c * g y) = c * L g := by
        intro c g
        dsimp [L]
        calc
          Probability.avg (fun S : SourceS =>
              Probability.avg (fun R : RType S =>
                Probability.avg (fun T : TType R.1 =>
                  c * g (toTarget R.1 T)))) =
              Probability.avg (fun S : SourceS =>
                Probability.avg (fun R : RType S =>
                  c * Probability.avg (fun T : TType R.1 =>
                    g (toTarget R.1 T)))) := by
            apply Probability.avg_eq_of_const
            intro S
            apply Probability.avg_eq_of_const
            intro R
            exact Probability.avg_mul_left c _
          _ = Probability.avg (fun S : SourceS =>
                c * Probability.avg (fun R : RType S =>
                  Probability.avg (fun T : TType R.1 =>
                    g (toTarget R.1 T)))) := by
            apply Probability.avg_eq_of_const
            intro S
            exact Probability.avg_mul_left c _
          _ = c * Probability.avg (fun S : SourceS =>
                Probability.avg (fun R : RType S =>
                  Probability.avg (fun T : TType R.1 =>
                    g (toTarget R.1 T)))) := by
            exact Probability.avg_mul_left c _
      have honeL : L (fun _ => 1) = 1 := by
        dsimp [L]
        calc
          Probability.avg (fun S : SourceS =>
              Probability.avg (fun R : RType S =>
                Probability.avg (fun T : TType R.1 => (1 : ℝ)))) =
              Probability.avg (fun S : SourceS => Probability.avg (fun R : RType S => 1)) := by
            apply Probability.avg_eq_of_const
            intro S
            apply Probability.avg_eq_of_const
            intro R
            exact Probability.avg_const 1
          _ = Probability.avg (fun S : SourceS => 1) := by
            apply Probability.avg_eq_of_const
            intro S
            exact Probability.avg_const 1
          _ = 1 := Probability.avg_const 1
      have htransportL : ∀ x y : Target, ∃ e : Equiv.Perm Target,
          e x = y ∧ ∀ (g : Target → ℝ),
            L (fun z => g (e z)) = L g := by
        intro x y
        obtain ⟨σ, hfix, hxy⟩ := claim82_target_extension_transitive B x y
        have hB : B.image σ = B := by
          ext z
          constructor
          · intro hz
            rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
            rw [hfix w hw]
            exact hw
          · intro hz
            exact Finset.mem_image.mpr ⟨z, hz, hfix z hz⟩
        have hBsymm : B.image σ.symm = B := by
          have h := congrArg (fun A : Finset (Fin m) => A.image σ.symm) hB
          simpa [Finset.image_image] using h.symm
        have hU : U₁.1.image σ = U₁.1 := by
          ext z
          constructor
          · intro hz
            rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
            have hwB : w ∈ B := by
              simpa [B] using (Finset.mem_union_left U₂.1 hw)
            simpa [hfix w hwB] using hw
          · intro hz
            have hzB : z ∈ B := by
              simpa [B] using (Finset.mem_union_left U₂.1 hz)
            exact Finset.mem_image.mpr ⟨z, hz, hfix z hzB⟩
        have hUsymm : U₁.1.image σ.symm = U₁.1 := by
          ext z
          constructor
          · intro hz
            rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
            have hw' : σ.symm w = w := by
              have hwB : w ∈ B := by
                simpa [B] using (Finset.mem_union_left U₂.1 hw)
              have := congrArg σ.symm (hfix w hwB)
              simpa using this.symm
            simpa [hw'] using hw
          · intro hz
            have hz' : σ.symm z = z := by
              have hzB : z ∈ B := by
                simpa [B] using (Finset.mem_union_left U₂.1 hz)
              have := congrArg σ.symm (hfix z hzB)
              simpa using this.symm
            exact Finset.mem_image.mpr ⟨z, hz, hz'⟩
        let eTarget : Equiv.Perm Target := claim82TargetPermEquiv B σ hB
        refine ⟨eTarget, ?_, ?_⟩
        · apply Subtype.ext
          apply Subtype.ext
          simpa [eTarget, claim82TargetPermEquiv, claim82CarrierPermImage] using
            congrArg Subtype.val hxy
        · intro g
          let eS : SourceS ≃ SourceS := by
            let f : SourceS → SourceS := fun S =>
              ⟨claim82CarrierPermImage σ.symm S.1, by
                intro x hx
                have hσxU : σ x ∈ U₁.1 := by
                  rw [← hU]
                  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
                have hσxS : σ x ∈ S.1.1 := S.2 hσxU
                exact Finset.mem_image.mpr ⟨σ x, hσxS, by simp⟩⟩
            let f' : SourceS → SourceS := fun S =>
              ⟨claim82CarrierPermImage σ S.1, by
                intro x hx
                have hσsymmxU : σ.symm x ∈ U₁.1 := by
                  rw [← hUsymm]
                  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
                have hσsymmxS : σ.symm x ∈ S.1.1 := S.2 hσsymmxU
                exact Finset.mem_image.mpr ⟨σ.symm x, hσsymmxS, by simp⟩⟩
            exact
              { toFun := f
                invFun := f'
                left_inv := by
                  intro S
                  apply Subtype.ext
                  apply Subtype.ext
                  simp [f, f', claim82CarrierPermImage, Finset.image_image]
                right_inv := by
                  intro S
                  apply Subtype.ext
                  apply Subtype.ext
                  simp [f, f', claim82CarrierPermImage, Finset.image_image] }
          have hXaction (S : SourceS) :
              X (eS S) = (X S).image σ.symm := by
            change S.1.1.image σ.symm \ U₁.1 =
              (S.1.1 \ U₁.1).image σ.symm
            have h₁ : S.1.1.image σ.symm \ U₁.1 =
                S.1.1.image σ.symm \ U₁.1.image σ.symm :=
              congrArg (fun A : Finset (Fin m) => S.1.1.image σ.symm \ A)
                hUsymm.symm
            exact h₁.trans (Slice.image_perm_sdiff σ.symm S.1.1 U₁.1)
          let eR : ∀ S : SourceS, RType S ≃ RType (eS S) := fun S => by
            let f : RType S → RType (eS S) := fun R =>
              ⟨R.1.image σ.symm, by
                constructor
                · rw [hXaction S]
                  exact Finset.image_subset_image R.2.1
                · rw [Finset.card_image_of_injective _ σ.symm.injective]
                  exact R.2.2⟩
            let f' : RType (eS S) → RType S := fun R =>
              ⟨R.1.image σ, by
                constructor
                · have hXinv : (X (eS S)).image σ = X S := by
                    rw [hXaction S, Finset.image_image]
                    simp
                  exact (Finset.image_subset_image R.2.1).trans_eq hXinv
                · rw [Finset.card_image_of_injective _ σ.injective]
                  exact R.2.2⟩
            exact
              { toFun := f
                invFun := f'
                left_inv := by
                  intro R
                  apply Subtype.ext
                  simp [f, f', Finset.image_image]
                right_inv := by
                  intro R
                  apply Subtype.ext
                  simp [f, f', Finset.image_image] }
          let eT : ∀ (S : SourceS) (R : RType S),
              TType R.1 ≃ TType (eR S R).1 := fun S R => by
            let f : TType R.1 → TType (eR S R).1 := fun T =>
              ⟨claim82CarrierPermImage σ.symm T.1, by
                calc
                  B ∪ R.1.image σ.symm =
                      B.image σ.symm ∪ R.1.image σ.symm := by rw [hBsymm]
                  _ = (B ∪ R.1).image σ.symm := by
                    simp [B, Finset.image_union, Finset.union_assoc]
                  _ ⊆ T.1.1.image σ.symm := Finset.image_subset_image T.2⟩
            let f' : TType (eR S R).1 → TType R.1 := fun T =>
              ⟨claim82CarrierPermImage σ T.1, by
                calc
                  B ∪ R.1 = B.image σ ∪ (R.1.image σ.symm).image σ := by
                    rw [hB, Finset.image_image]
                    simp
                  _ = (B ∪ R.1.image σ.symm).image σ := by
                    simp [B, Finset.image_union, Finset.union_assoc]
                  _ ⊆ T.1.1.image σ := Finset.image_subset_image T.2⟩
            exact
              { toFun := f
                invFun := f'
                left_inv := by
                  intro T
                  apply Subtype.ext
                  apply Subtype.ext
                  simp [f, f', claim82CarrierPermImage, Finset.image_image]
                right_inv := by
                  intro T
                  apply Subtype.ext
                  apply Subtype.ext
                  simp [f, f', claim82CarrierPermImage, Finset.image_image] }
          have htoTarget (S : SourceS) (R : RType S) (T : TType R.1) :
              eTarget (toTarget (eR S R).1 ((eT S R) T)) =
                toTarget R.1 T := by
            apply Subtype.ext
            apply Subtype.ext
            simp [eTarget, eT, toTarget, claim82TargetPermEquiv,
              claim82CarrierPermImage, Finset.image_image]
          have hinnerT (S : SourceS) (R : RType S) :
              Probability.avg (fun T : TType (eR S R).1 =>
                g (eTarget (toTarget (eR S R).1 T))) =
              Probability.avg (fun T : TType R.1 => g (toTarget R.1 T)) := by
            calc
              Probability.avg (fun T : TType (eR S R).1 =>
                  g (eTarget (toTarget (eR S R).1 T))) =
                  Probability.avg (fun T : TType R.1 =>
                    g (eTarget (toTarget (eR S R).1 ((eT S R) T)))) :=
                (Probability.avg_equiv (eT S R)
                  (fun T : TType (eR S R).1 =>
                    g (eTarget (toTarget (eR S R).1 T)))).symm
              _ = Probability.avg (fun T : TType R.1 =>
                    g (toTarget R.1 T)) := by
                apply Probability.avg_eq_of_const
                intro T
                rw [htoTarget]
          have hinnerR (S : SourceS) :
              Probability.avg (fun R : RType (eS S) =>
                Probability.avg (fun T : TType R.1 =>
                  g (eTarget (toTarget R.1 T)))) =
              Probability.avg (fun R : RType S =>
                Probability.avg (fun T : TType R.1 => g (toTarget R.1 T))) := by
            let H : RType (eS S) → ℝ := fun R =>
              Probability.avg (fun T : TType R.1 =>
                g (eTarget (toTarget R.1 T)))
            calc
              Probability.avg (fun R : RType (eS S) => H R) =
                  Probability.avg (fun R : RType S => H (eR S R)) :=
                (Probability.avg_equiv (eR S) H).symm
              _ = Probability.avg (fun R : RType S =>
                    Probability.avg (fun T : TType R.1 => g (toTarget R.1 T))) := by
                apply Probability.avg_eq_of_const
                intro R
                exact hinnerT S R
          let F : SourceS → ℝ := fun S =>
            Probability.avg (fun R : RType S =>
              Probability.avg (fun T : TType R.1 =>
                g (eTarget (toTarget R.1 T))))
          calc
            L (fun z => g (eTarget z)) = Probability.avg F := by
              rfl
            _ = Probability.avg (fun S : SourceS => F (eS S)) :=
              (Probability.avg_equiv eS F).symm
            _ = Probability.avg (fun S : SourceS =>
                  Probability.avg (fun R : RType S =>
                    Probability.avg (fun T : TType R.1 =>
                      g (toTarget R.1 T)))) := by
              apply Probability.avg_eq_of_const
              intro S
              exact hinnerR S
            _ = L g := by rfl
      have havg := claim82_avg_eq_of_transitive_invariant L hsumL hmulL
        honeL htransportL (fun T : Target => f T.1)
      simpa [L, Target, RType, TType, toTarget, B, X, P0] using havg

lemma claim82SmallOverlapBlockUnion_cover
    {m ell t r : ℕ}
    (hrpos : 0 < r) (hrt : r ≤ t) (htell : t < ell)
    (U : claim82Carrier m (t - r))
    (S : claim82Carrier m ell)
    (hUS : U.1 ⊆ S.1)
    (C : claim82GlobalExactSupport m r)
    (hCS : C.1 ⊆ S.1) :
    ∃ J : Finset (Fin (3 * r)), J.card = r ∧
      SDiff.sdiff C.1 U.1 ⊆ claim82SmallOverlapBlockUnion
        hrpos hrt htell U S hUS J := by
  let X : Finset (Fin m) := SDiff.sdiff S.1 U.1
  let q : ℕ := ell - (t - r)
  let p : ℕ := 3 * r
  let b : ℕ := (q + p - 1) / p
  have hSCard : S.1.card = ell :=
    (Finset.mem_powersetCard.mp S.2).2
  have hUCard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  have hXCard : X.card = q := by
    dsimp [X, q]
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hqpos : 0 < q := by
    dsimp [q]
    omega
  have hppos : 0 < p := by
    dsimp [p]
    omega
  have hbpos : 0 < b := by
    dsimp [b]
    apply Nat.div_pos
    · omega
    · exact hppos
  have hqbound : q ≤ p * b := by
    dsimp [b]
    have hmod : (q + p - 1) % p < p := Nat.mod_lt _ hppos
    have hdiv := Nat.div_add_mod (q + p - 1) p
    omega
  have hCsubX : SDiff.sdiff C.1 U.1 ⊆ X := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨hCS (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  have hCcard : (SDiff.sdiff C.1 U.1).card ≤ r := by
    calc
      (SDiff.sdiff C.1 U.1).card ≤ C.1.card :=
        Finset.card_le_card Finset.sdiff_subset
      _ = r := C.2
  obtain ⟨J, hJcard, hR⟩ :=
    claim82BlockUnion_cover X hXCard hbpos hqbound
      (by dsimp [p]; omega) (SDiff.sdiff C.1 U.1) hCsubX hCcard
  refine ⟨J, hJcard, ?_⟩
  simpa [claim82SmallOverlapBlockUnion, X, q, p, b] using hR

/-- The small-overlap hypothesis is exactly what lets the two relative bases
and one block-union candidate fit inside one common `ell`-carrier. -/
lemma claim82_smallOverlap_commonCarrier
    {m ell t r : ℕ}
    (hrpos : 0 < r) (hrt : r ≤ t) (htell : t < ell)
    (hellm : ell ≤ m) (hsmall : 4 * t ≤ ell)
    (U₁ U₂ : claim82Carrier m (t - r))
    (S : claim82Carrier m ell) (hUS : U₁.1 ⊆ S.1)
    (C : claim82GlobalExactSupport m r) (hCS : C.1 ⊆ S.1) :
    ∃ J : Finset (Fin (3 * r)), J.card = r ∧
      ∃ T : claim82Carrier m ell,
        U₁.1 ∪ U₂.1 ⊆ T.1 ∧
        claim82SmallOverlapBlockUnion hrpos hrt htell U₁ S hUS J ⊆ T.1 ∧
        C.1 ⊆ T.1 := by
  let X : Finset (Fin m) := SDiff.sdiff S.1 U₁.1
  let q : ℕ := ell - (t - r)
  let p : ℕ := 3 * r
  let b : ℕ := (q + p - 1) / p
  have hSCard : S.1.card = ell :=
    (Finset.mem_powersetCard.mp S.2).2
  have hUCard : U₁.1.card = t - r :=
    (Finset.mem_powersetCard.mp U₁.2).2
  have hXCard : X.card = q := by
    dsimp [X, q]
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hqpos : 0 < q := by
    dsimp [q]
    omega
  have hppos : 0 < p := by
    dsimp [p]
    omega
  have hbpos : 0 < b := by
    dsimp [b]
    apply Nat.div_pos
    · omega
    · exact hppos
  have hqbound : q ≤ p * b := by
    dsimp [b]
    have hmod : (q + p - 1) % p < p := Nat.mod_lt _ hppos
    have hdiv := Nat.div_add_mod (q + p - 1) p
    omega
  obtain ⟨J, hJcard, hRcover⟩ :=
    claim82SmallOverlapBlockUnion_cover hrpos hrt htell
      U₁ S hUS C hCS
  let R : Finset (Fin m) :=
    claim82SmallOverlapBlockUnion hrpos hrt htell U₁ S hUS J
  have hRsubX : R ⊆ X := by
    change claim82BlockUnion X hXCard b J ⊆ X
    exact claim82BlockUnion_subset X hXCard b J
  have hRcard : R.card ≤ r * b := by
    change (claim82BlockUnion X hXCard b J).card ≤ r * b
    calc
      (claim82BlockUnion X hXCard b J).card ≤ J.card * b :=
        claim82BlockUnion_card_le X hXCard b J
      _ = r * b := by rw [hJcard]
  have hCunion : C.1 ⊆ U₁.1 ∪ R := by
    intro x hx
    by_cases hxU : x ∈ U₁.1
    · exact Finset.mem_union.mpr (Or.inl hxU)
    · exact Finset.mem_union.mpr
        (Or.inr (hRcover (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)))
  let B : Finset (Fin m) := U₁.1 ∪ U₂.1 ∪ R
  have hBcard : B.card ≤ ell := by
    have hbase : U₁.1.card + U₂.1.card + r * b ≤ ell := by
      rw [hUCard, (Finset.mem_powersetCard.mp U₂.2).2]
      have hprod :
          3 * (r * b) ≤ (ell - (t - r)) + 3 * r - 1 := by
        dsimp [b]
        calc
          3 * (r * (((ell - (t - r)) + 3 * r - 1) / (3 * r))) =
              (3 * r) * (((ell - (t - r)) + 3 * r - 1) / (3 * r)) := by ring
          _ ≤ (ell - (t - r)) + 3 * r - 1 := by
            simpa [Nat.mul_comm] using
              (Nat.div_mul_le_self ((ell - (t - r)) + 3 * r - 1) (3 * r))
      omega
    change (U₁.1 ∪ U₂.1 ∪ R).card ≤ ell
    calc
      (U₁.1 ∪ U₂.1 ∪ R).card ≤
          (U₁.1 ∪ U₂.1).card + R.card :=
        Finset.card_union_le (U₁.1 ∪ U₂.1) R
      _ ≤ (U₁.1.card + U₂.1.card) + R.card := by
        exact Nat.add_le_add_right (Finset.card_union_le U₁.1 U₂.1) _
      _ ≤ U₁.1.card + U₂.1.card + r * b := by
        exact Nat.add_le_add_left hRcard _
      _ ≤ ell := hbase
  obtain ⟨Traw, hBT, hTcard⟩ :=
    Finset.exists_superset_card_eq (s := B) hBcard (by simpa using hellm)
  let T : claim82Carrier m ell :=
    ⟨Traw, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩
  have hU12B : U₁.1 ∪ U₂.1 ⊆ B := by
    change U₁.1 ∪ U₂.1 ⊆ U₁.1 ∪ U₂.1 ∪ R
    exact Finset.subset_union_left
  have hRB : R ⊆ B := by
    change R ⊆ U₁.1 ∪ U₂.1 ∪ R
    exact Finset.subset_union_right
  have hCB : C.1 ⊆ B := hCunion.trans (by
    change U₁.1 ∪ R ⊆ U₁.1 ∪ U₂.1 ∪ R
    apply Finset.union_subset
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right)
  refine ⟨J, hJcard, T, ?_, ?_, ?_⟩
  · exact hU12B.trans hBT
  · exact hRB.trans hBT
  · exact hCB.trans hBT

/-- Every randomized block candidate has a nonempty completion fiber: some `ell`-carrier contains
`U₁ ∪ U₂` together with the block union. This is the cardinality part of the small-overlap
coupling. -/
lemma claim82SmallOverlap_completion_fiber_nonempty
    {m ell t r : ℕ}
    (hrpos : 0 < r) (hrt : r ≤ t) (htell : t < ell)
    (hellm : ell ≤ m) (hsmall : 4 * t ≤ ell)
    (U₁ U₂ : claim82Carrier m (t - r))
    (S : claim82Carrier m ell) (hUS : U₁.1 ⊆ S.1)
    (σ : Equiv.Perm (Fin (ell - (t - r))))
    (J : Finset (Fin (3 * r))) (hJ : J.card = r) :
    Nonempty {T : claim82Carrier m ell //
      U₁.1 ∪ U₂.1 ∪
        claim82SmallOverlapPermutedBlockUnion
          hrpos hrt htell U₁ S hUS σ J ⊆ T.1} := by
  classical
  let X : Finset (Fin m) := S.1 \ U₁.1
  let q : ℕ := ell - (t - r)
  let p : ℕ := 3 * r
  let b : ℕ := (q + p - 1) / p
  have hSCard : S.1.card = ell :=
    (Finset.mem_powersetCard.mp S.2).2
  have hU₁Card : U₁.1.card = t - r :=
    (Finset.mem_powersetCard.mp U₁.2).2
  have hU₂Card : U₂.1.card = t - r :=
    (Finset.mem_powersetCard.mp U₂.2).2
  have hXCard : X.card = q := by
    dsimp [X, q]
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hU₁Card]
  have hqpos : 0 < q := by
    dsimp [q]
    omega
  have hppos : 0 < p := by
    dsimp [p]
    omega
  have hbpos : 0 < b := by
    dsimp [b]
    apply Nat.div_pos
    · omega
    · exact hppos
  have hqbound : q ≤ p * b := by
    dsimp [b]
    have hmod : (q + p - 1) % p < p := Nat.mod_lt _ hppos
    have hdiv := Nat.div_add_mod (q + p - 1) p
    omega
  have hcandidate :
      claim82SmallOverlapPermutedBlockUnion
          hrpos hrt htell U₁ S hUS σ J =
          claim82PermutedBlockUnion X hXCard b σ J := by
    unfold claim82SmallOverlapPermutedBlockUnion
    dsimp [X]
  let R : Finset (Fin m) :=
    claim82SmallOverlapPermutedBlockUnion
      hrpos hrt htell U₁ S hUS σ J
  have hRsubX : R ⊆ X := by
    dsimp [R]
    rw [hcandidate]
    exact claim82PermutedBlockUnion_subset X hXCard b σ J
  have hRcard : R.card ≤ r * b := by
    dsimp [R]
    rw [hcandidate]
    calc
      (claim82PermutedBlockUnion X hXCard b σ J).card ≤
          J.card * b :=
        claim82PermutedBlockUnion_card_le X hXCard b σ J
      _ = r * b := by rw [hJ]
  let B : Finset (Fin m) := U₁.1 ∪ U₂.1
  have hBcard : B.card ≤ 2 * (t - r) := by
    dsimp [B]
    calc
      (U₁.1 ∪ U₂.1).card ≤ U₁.1.card + U₂.1.card :=
        Finset.card_union_le _ _
      _ = 2 * (t - r) := by rw [hU₁Card, hU₂Card]; omega
  have hBRcard : (B ∪ R).card ≤ ell := by
    calc
      (B ∪ R).card ≤ B.card + R.card := Finset.card_union_le _ _
      _ ≤ 2 * (t - r) + r * b := by omega
      _ ≤ ell := by
        have hdiv : 3 * r * b ≤ q + 3 * r - 1 := by
          dsimp [b]
          exact Nat.mul_div_le _ _
        have hdiv' : 3 * (r * b) ≤ q + 3 * r - 1 := by
          simpa [mul_assoc] using hdiv
        have hqeq : q + (t - r) = ell := by
          dsimp [q]
          omega
        omega
  obtain ⟨T, hBT, hTcard⟩ :=
    Finset.exists_superset_card_eq hBRcard (by simpa using hellm)
  refine ⟨⟨⟨T, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hTcard⟩⟩, ?_⟩⟩
  change B ∪ R ⊆ T
  exact hBT

set_option maxHeartbeats 1000000 in
/-- DFH25 Lemma 4.6, bounded-in-`d`-part coupling at the exact-support level.
A disagreement witness on `S` survives in every completion belonging to a
block candidate that covers its part outside `U₁`. -/
lemma claim82SmallOverlap_pairDisagreement_coupling
    {m ell t r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrpos : 0 < r) (hrt : r ≤ t) (htell : t < ell)
    (hellm : ell ≤ m) (hsmall : 4 * t ≤ ell)
    (U₁ U₂ : claim82Carrier m (t - r))
    (g₁ g₂ : claim82GlobalExactSupport m r → Alpha) :
    Probability.eventProb
        (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
          claim82GlobalExactPairDisagreement g₁ g₂ S.1) ≤
      (Nat.choose (3 * r) r : ℝ) *
        Probability.eventProb
          (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
            claim82GlobalExactPairDisagreement g₁ g₂ T.1) := by
  classical
  let Source : Type :=
    {S : claim82Carrier m ell // U₁.1 ⊆ S.1}
  let Target : Type :=
    {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1}
  let JType : Type :=
    {J : Finset (Fin (3 * r)) //
      J ∈ (Finset.univ : Finset (Fin (3 * r))).powersetCard r}
  let q : ℕ := ell - (t - r)
  let Pair : claim82Carrier m ell → Prop :=
    claim82GlobalExactPairDisagreement g₁ g₂
  let indicator : claim82Carrier m ell → ℝ :=
    fun S => if Pair S then (1 : ℝ) else 0
  let TType : Source → Equiv.Perm (Fin q) → JType → Type :=
    fun S σ J =>
      {T : claim82Carrier m ell //
        U₁.1 ∪ U₂.1 ∪
          claim82SmallOverlapPermutedBlockUnion
            hrpos hrt htell U₁ S.1 S.2 σ J.1 ⊆ T.1}
  let H : Source → Equiv.Perm (Fin q) → JType → ℝ :=
    fun S σ J => Probability.avg (fun T : TType S σ J => indicator T.1)
  let : Nonempty (Equiv.Perm (Fin q)) := ⟨Equiv.refl _⟩
  have hTnonempty (S : Source) (σ : Equiv.Perm (Fin q)) (J : JType) :
      Nonempty (TType S σ J) := by
    dsimp [TType, Source, JType]
    exact claim82SmallOverlap_completion_fiber_nonempty
      hrpos hrt htell hellm hsmall U₁ U₂ S.1 S.2 σ J.1
        (Finset.mem_powersetCard.mp J.2).2
  let : ∀ (S : Source) (σ : Equiv.Perm (Fin q)) (J : JType),
      Nonempty (TType S σ J) := hTnonempty
  have hJTypeCard : Fintype.card JType = Nat.choose (3 * r) r := by
    dsimp [JType]
    rw [Fintype.card_coe, Finset.card_powersetCard]
    simp
  have hHnonneg (S : Source) (σ : Equiv.Perm (Fin q)) (J : JType) :
      0 ≤ H S σ J := by
    dsimp [H]
    apply Probability.avg_nonneg
    intro T
    dsimp [indicator]
    split <;> norm_num
  have hinner (S : Source) (σ : Equiv.Perm (Fin q)) :
      indicator S.1 ≤ ∑ J : JType, H S σ J := by
    by_cases hpair : Pair S.1
    · have hSCard : S.1.1.card = ell :=
        (Finset.mem_powersetCard.mp S.1.2).2
      have hUCard : U₁.1.card = t - r :=
        (Finset.mem_powersetCard.mp U₁.2).2
      let X : Finset (Fin m) := S.1.1 \ U₁.1
      let p : ℕ := 3 * r
      let b : ℕ := (q + p - 1) / p
      have hXCard : X.card = q := by
        dsimp [X, q]
        rw [Finset.card_sdiff_of_subset S.2, hSCard, hUCard]
      have hqpos : 0 < q := by
        dsimp [q]
        omega
      have hppos : 0 < p := by
        dsimp [p]
        omega
      have hbpos : 0 < b := by
        dsimp [b]
        apply Nat.div_pos
        · omega
        · exact hppos
      have hqbound : q ≤ p * b := by
        dsimp [b]
        have hmod : (q + p - 1) % p < p := Nat.mod_lt _ hppos
        have hdiv := Nat.div_add_mod (q + p - 1) p
        omega
      have hPair : Pair S.1 := hpair
      rcases hpair with ⟨C, hCS, hneq⟩
      have hCsubX : C.1 \ U₁.1 ⊆ X := by
        intro x hx
        exact Finset.mem_sdiff.mpr
          ⟨hCS ((Finset.mem_sdiff.mp hx).1), (Finset.mem_sdiff.mp hx).2⟩
      have hCcard : (C.1 \ U₁.1).card ≤ r := by
        calc
          (C.1 \ U₁.1).card ≤ C.1.card :=
            Finset.card_le_card Finset.sdiff_subset
          _ = r := C.2
      obtain ⟨J₀, hJ₀card, hcover⟩ :=
        claim82PermutedBlockUnion_cover X hXCard hbpos hqbound
          (by dsimp [p]; omega) σ (C.1 \ U₁.1) hCsubX hCcard
      have hcandidate :
          claim82SmallOverlapPermutedBlockUnion
              hrpos hrt htell U₁ S.1 S.2 σ J₀ =
            claim82PermutedBlockUnion X hXCard b σ J₀ := by
        unfold claim82SmallOverlapPermutedBlockUnion
        dsimp [X]
      have hcover' : C.1 \ U₁.1 ⊆
          claim82SmallOverlapPermutedBlockUnion
            hrpos hrt htell U₁ S.1 S.2 σ J₀ := by
        rw [hcandidate]
        exact hcover
      let J' : JType :=
        ⟨J₀, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hJ₀card⟩⟩
      have hJ'card : J'.1.card = r :=
        (Finset.mem_powersetCard.mp J'.2).2
      have hAll : ∀ T : TType S σ J', Pair T.1 := by
        intro T
        refine ⟨C, ?_, hneq⟩
        intro x hx
        by_cases hxU : x ∈ U₁.1
        · exact T.2 (Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr (Or.inl hxU))))
        · exact T.2 (Finset.mem_union.mpr
            (Or.inr (hcover' (Finset.mem_sdiff.mpr ⟨hx, hxU⟩))))
      have hHone : H S σ J' = 1 := by
        dsimp [H]
        calc
          Probability.avg (fun T : TType S σ J' => indicator T.1) =
              Probability.avg (fun _T : TType S σ J' => (1 : ℝ)) := by
            apply Probability.avg_eq_of_const
            intro T
            simp [indicator, hAll T]
          _ = 1 := Probability.avg_const _
      have hsum : 1 ≤ ∑ J : JType, H S σ J := by
        calc
          1 = H S σ J' := hHone.symm
          _ ≤ ∑ J : JType, H S σ J := by
            exact Finset.single_le_sum
              (fun J _ => hHnonneg S σ J) (Finset.mem_univ _)
      simpa [indicator, hPair] using hsum
    · have hnonneg : 0 ≤ ∑ J : JType, H S σ J := by
        exact Finset.sum_nonneg fun J _ => hHnonneg S σ J
      simpa [indicator, hpair] using hnonneg
  have hsourceavg :
      Probability.avg (fun S : Source => indicator S.1) ≤
        Probability.avg (fun S : Source =>
          Probability.avg (fun σ : Equiv.Perm (Fin q) =>
            ∑ J : JType, H S σ J)) := by
    apply Probability.avg_le_avg
    intro S
    calc
      indicator S.1 = Probability.avg (fun _σ : Equiv.Perm (Fin q) => indicator S.1) :=
        (Probability.avg_const _).symm
      _ ≤ Probability.avg (fun σ : Equiv.Perm (Fin q) =>
          ∑ J : JType, H S σ J) :=
        Probability.avg_le_avg (fun σ => hinner S σ)
  have hsum_reindex :
      Probability.avg (fun S : Source =>
          Probability.avg (fun σ : Equiv.Perm (Fin q) =>
            ∑ J : JType, H S σ J)) =
        ∑ J : JType, Probability.avg (fun S : Source =>
          Probability.avg (fun σ : Equiv.Perm (Fin q) => H S σ J)) := by
    calc
      Probability.avg (fun S : Source =>
          Probability.avg (fun σ : Equiv.Perm (Fin q) =>
            ∑ J : JType, H S σ J)) =
          Probability.avg (fun S : Source =>
            ∑ J : JType, Probability.avg (fun σ : Equiv.Perm (Fin q) => H S σ J)) := by
        apply Probability.avg_eq_of_const
        intro S
        exact Probability.avg_sum_comm _
      _ = ∑ J : JType, Probability.avg (fun S : Source =>
          Probability.avg (fun σ : Equiv.Perm (Fin q) => H S σ J)) := by
        exact Probability.avg_sum_comm _
  have hcompletion (J : JType) :
      Probability.avg (fun S : Source =>
          Probability.avg (fun σ : Equiv.Perm (Fin q) => H S σ J)) =
        Probability.avg (fun T : Target => indicator T.1) := by
    have hJ : J.1.card = r :=
      (Finset.mem_powersetCard.mp J.2).2
    simpa [H, TType, Source, Target] using
      (claim82SmallOverlap_completion_marginal
        hrpos hrt htell hellm hsmall U₁ U₂ J.1 hJ indicator)
  have hsum_completion :
      (∑ J : JType, Probability.avg (fun S : Source =>
          Probability.avg (fun σ : Equiv.Perm (Fin q) => H S σ J))) =
        ∑ J : JType, Probability.avg (fun T : Target => indicator T.1) := by
    exact Finset.sum_congr rfl fun J _ => hcompletion J
  change Probability.avg (fun S : Source => indicator S.1) ≤
    (Nat.choose (3 * r) r : ℝ) *
      Probability.avg (fun T : Target => indicator T.1)
  calc
    Probability.avg (fun S : Source => indicator S.1) ≤
        Probability.avg (fun S : Source =>
          Probability.avg (fun σ : Equiv.Perm (Fin q) =>
            ∑ J : JType, H S σ J)) := hsourceavg
    _ = ∑ J : JType, Probability.avg (fun S : Source =>
          Probability.avg (fun σ : Equiv.Perm (Fin q) => H S σ J)) := hsum_reindex
    _ = ∑ J : JType, Probability.avg (fun T : Target => indicator T.1) :=
      hsum_completion
    _ = (Nat.choose (3 * r) r : ℝ) *
        Probability.avg (fun T : Target => indicator T.1) := by
      rw [show (∑ _J : JType, Probability.avg
          (fun T : Target => indicator T.1)) =
          (Fintype.card JType : ℝ) * Probability.avg
            (fun T : Target => indicator T.1) by
        simp [nsmul_eq_mul]]
      rw [hJTypeCard]

/-- The outer base average of the bounded-in-`d`-part coupling.  This is the
aggregate form used by the common-target decoder comparison. -/
lemma claim82SmallOverlap_pairDisagreement_outer_coupling
    {m ell t r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrpos : 0 < r) (hrt : r ≤ t) (htell : t < ell)
    (hellm : ell ≤ m) (hsmall : 4 * t ≤ ell)
    (g : claim82Carrier m (t - r) →
      claim82GlobalExactSupport m r → Alpha) :
    Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
      Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
        Probability.eventProb
          (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
            claim82GlobalExactPairDisagreement (g U₁) (g U₂) S.1))) ≤
      (Nat.choose (3 * r) r : ℝ) *
        Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
            Probability.eventProb
              (fun T :
                  {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
                claim82GlobalExactPairDisagreement (g U₁) (g U₂) T.1))) := by
  classical
  have hpoint : ∀ U₁ U₂ : claim82Carrier m (t - r),
      Probability.eventProb
          (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
            claim82GlobalExactPairDisagreement (g U₁) (g U₂) S.1) ≤
        (Nat.choose (3 * r) r : ℝ) *
          Probability.eventProb
            (fun T :
                {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
              claim82GlobalExactPairDisagreement (g U₁) (g U₂) T.1) := by
    intro U₁ U₂
    exact claim82SmallOverlap_pairDisagreement_coupling
      hrpos hrt htell hellm hsmall U₁ U₂ (g U₁) (g U₂)
  calc
    Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
        Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
          Probability.eventProb
            (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
              claim82GlobalExactPairDisagreement (g U₁) (g U₂) S.1))) ≤
        Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
            (Nat.choose (3 * r) r : ℝ) *
              Probability.eventProb
                (fun T :
                    {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
                  claim82GlobalExactPairDisagreement (g U₁) (g U₂) T.1))) := by
      apply Probability.avg_le_avg
      intro U₁
      apply Probability.avg_le_avg
      intro U₂
      exact hpoint U₁ U₂
    _ = Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          (Nat.choose (3 * r) r : ℝ) *
            Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
              Probability.eventProb
                (fun T :
                    {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
                  claim82GlobalExactPairDisagreement (g U₁) (g U₂) T.1))) := by
      apply congrArg Probability.avg
      funext U₁
      rw [Probability.avg_mul_left]
    _ = (Nat.choose (3 * r) r : ℝ) *
          Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
            Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
              Probability.eventProb
                (fun T :
                    {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
                  claim82GlobalExactPairDisagreement (g U₁) (g U₂) T.1))) := by
      rw [Probability.avg_mul_left]

/-- The part of an exact support which lies outside the fixed relative carrier. -/
def claim82OutsideSupport {m r : ℕ} (U : Finset (Fin m))
    (C : claim82GlobalExactSupport m r) : Finset (Fin m) :=
  C.1 \ U

/-- Outside witnesses of size `j`, reindexed by the enlarged common carrier. -/
abbrev claim82RelativeAddedOutside
    {m u j : ℕ} (U : claim82Carrier m u) : Type :=
  {L : Finset (Fin m) //
    L ⊆ (Finset.univ : Finset (Fin m)) \ (U.1) ∧ L.card = j}

/-- The paper's `(U,L) ↔ (T,U)` common-carrier reindex, with `T = U ∪ L`. -/
noncomputable def claim82_relativeAddedOutside_equiv
    {m t r j : ℕ} :
    (Σ U : claim82Carrier m (t - r),
      claim82RelativeAddedOutside (j := j) U) ≃
      (Σ T : claim82Carrier m (t - r + j),
        {U : claim82Carrier m (t - r) // U.1 ⊆ T.1}) := by
  classical
  let f :
      (Σ U : claim82Carrier m (t - r),
        claim82RelativeAddedOutside (j := j) U) →
        (Σ T : claim82Carrier m (t - r + j),
          {U : claim82Carrier m (t - r) // U.1 ⊆ T.1}) :=
    fun x =>
      let hdisj : Disjoint x.1.1 x.2.1 := by
        refine Finset.disjoint_left.2 ?_
        intro z hzU hzL
        exact (Finset.mem_sdiff.mp (x.2.2.1 hzL)).2 hzU
      let hcard : (x.1.1 ∪ x.2.1).card = t - r + j := by
        rw [Finset.card_union_of_disjoint hdisj]
        have hUcard : x.1.1.card = t - r :=
          (Finset.mem_powersetCard.mp x.1.2).2
        have hLcard : x.2.1.card = j := x.2.2.2
        omega
      ⟨⟨x.1.1 ∪ x.2.1,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩,
        ⟨x.1, Finset.subset_union_left⟩⟩
  let g :
      (Σ T : claim82Carrier m (t - r + j),
        {U : claim82Carrier m (t - r) // U.1 ⊆ T.1}) →
        (Σ U : claim82Carrier m (t - r),
          claim82RelativeAddedOutside (j := j) U) :=
    fun y =>
      ⟨y.2.1,
        ⟨(y.1.1) \ (y.2.1.1), by
          constructor
          · intro z hz
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩
          · have hTcard : y.1.1.card = t - r + j :=
              (Finset.mem_powersetCard.mp y.1.2).2
            have hUcard : y.2.1.1.card = t - r :=
              (Finset.mem_powersetCard.mp y.2.1.2).2
            rw [Finset.card_sdiff_of_subset y.2.2, hTcard, hUcard]
            omega⟩⟩
  have hleft : Function.LeftInverse g f := by
    intro x
    let hdisj : Disjoint x.1.1 x.2.1 := by
      refine Finset.disjoint_left.2 ?_
      intro z hzU hzL
      exact (Finset.mem_sdiff.mp (x.2.2.1 hzL)).2 hzU
    have hL : (g (f x)).snd.val = x.snd.val := by
      dsimp [f, g]
      exact Finset.union_sdiff_cancel_left hdisj
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    apply Subtype.ext
    exact hL
  have hright : Function.RightInverse g f := by
    intro y
    have hT : (f (g y)).fst = y.fst := by
      apply Subtype.ext
      dsimp [f, g]
      exact Finset.union_sdiff_of_subset y.2.2
    refine Sigma.ext hT ?_
    have hType :
        {U : claim82Carrier m (t - r) // U.1 ⊆ (f (g y)).fst.1} =
          {U : claim82Carrier m (t - r) // U.1 ⊆ y.fst.1} := by
      rw [hT]
    have hPred : ∀ U : claim82Carrier m (t - r),
        U.1 ⊆ (f (g y)).fst.1 ↔ U.1 ⊆ y.fst.1 := by
      intro V
      rw [hT]
    apply heq_of_cast_eq hType
    apply (cast_eq_iff_heq).2
    apply (Subtype.heq_iff_coe_eq hPred).2
    rfl
  exact Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

/-- The two extension carriers retained by the joint Claim 4.4 reindex. -/
abbrev claim82RelativeExtensionPair {m ell : ℕ} : Type :=
  claim82Carrier m ell × claim82Carrier m ell

/-- Raw source data for the joint `(U,L,D,S₁,S₂)` finite reindex. -/
abbrev claim82RelativeJointRawSource
    {m ell t r : ℕ} : Type :=
  claim82Carrier m (t - r) ×
    Finset (Fin m) ×
      (Finset (Fin m) × claim82RelativeExtensionPair (m := m) (ell := ell))

/-- Raw target data for the joint `(T,U,D,S₁,S₂)` finite reindex. -/
abbrev claim82RelativeJointRawTarget
    {m ell t r j : ℕ} : Type :=
  claim82Carrier m (t - r + j) ×
    claim82Carrier m (t - r) ×
      (Finset (Fin m) × claim82RelativeExtensionPair (m := m) (ell := ell))

/-- The exact source domain, retaining the outside witness, inside support,
and both extension carriers. -/
def claim82RelativeJointSource
    {m ell t r j : ℕ} : Type :=
  {x : claim82RelativeJointRawSource (m := m) (ell := ell) (t := t) (r := r) //
    x.2.1 ⊆ (Finset.univ : Finset (Fin m)) \ x.1.1 ∧
    x.2.1.card = j ∧
    x.2.2.1 ⊆ x.1.1 ∧
    x.2.2.1.card = r - j ∧
    x.1.1 ∪ x.2.1 ⊆ x.2.2.2.1.1 ∧
    x.1.1 ∪ x.2.1 ⊆ x.2.2.2.2.1}

/-- The inside part of an exact support in the fixed relative carrier. -/
abbrev claim82RelativeInsideSupport
    {m t r j : ℕ} (U : claim82Carrier m (t - r)) : Type :=
  {D : Finset (Fin m) // D ⊆ U.1 ∧ D.card = r - j}

/-! For fixed outside data `L`, the Claim 4.4 vote is a restriction-valued
function of the inside support `D`, rather than a separate vote for each
exact support `D ∪ L`. -/

/-- Extensions containing the common carrier `U ∪ L`. -/
abbrev claim82RelativeCommonExtension
    {m ell t r j : ℕ} (U : claim82Carrier m (t - r))
    (L : claim82RelativeAddedOutside (j := j) U) : Type :=
  {S : claim82Carrier m ell // U.1 ∪ L.1 ⊆ S.1}

/-- The exact `r`-support `D ∪ L` of a carrier `S ⊇ U ∪ L`, formed from an outside `j`-set `L`
and an inside `(r - j)`-subset `D ⊆ U`. -/
noncomputable def claim82RelativeLiftExactSupport
    {m ell t r j : ℕ}
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeAddedOutside (j := j) U)
    (D : claim82RelativeInsideSupport (j := j) U)
    (hj : j ≤ r)
    (S : claim82RelativeCommonExtension (ell := ell) (j := j) U L) :
    claim82ExactSupport m r S.1 := by
  have hdisj : Disjoint D.1 L.1 := by
    refine Finset.disjoint_left.2 ?_
    intro x hxD hxL
    exact (Finset.mem_sdiff.mp (L.2.1 hxL)).2 (D.2.1 hxD)
  have hcard : (D.1 ∪ L.1).card = r := by
    rw [Finset.card_union_of_disjoint hdisj, D.2.2, L.2.2]
    omega
  have hsub : D.1 ∪ L.1 ⊆ S.1 := by
    intro x hx
    exact S.2 (Finset.mem_union.mpr (by
      rcases Finset.mem_union.mp hx with hxD | hxL
      · left
        exact D.2.1 hxD
      · right
        exact hxL))
  exact ⟨D.1 ∪ L.1, hsub, hcard⟩

/-- The value of a carrier on the whole restriction indexed by `L`. -/
noncomputable def claim82RelativeVectorLocalValue
    {m ell t r j : ℕ} {Alpha : Type*}
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeAddedOutside (j := j) U)
    (hj : j ≤ r)
    (S : claim82RelativeCommonExtension (ell := ell) (j := j) U L) :
    claim82RelativeInsideSupport (j := j) U → Alpha :=
  fun D => F S.1 (claim82RelativeLiftExactSupport U L D hj S)

lemma claim82_relativeVectorLocalValue_eq_iff
    {m ell t r j : ℕ} {Alpha : Type*}
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeAddedOutside (j := j) U)
    (hj : j ≤ r)
    (S₁ S₂ : claim82RelativeCommonExtension (ell := ell) (j := j) U L) :
    claim82RelativeVectorLocalValue F U L hj S₁ =
        claim82RelativeVectorLocalValue F U L hj S₂ ↔
      ∀ D : claim82RelativeInsideSupport (j := j) U,
        F S₁.1 (claim82RelativeLiftExactSupport U L D hj S₁) =
          F S₂.1 (claim82RelativeLiftExactSupport U L D hj S₂) := by
  constructor
  · intro h D
    exact congrFun h D
  · intro h
    funext D
    exact h D

lemma claim82_relativeVectorLocalValue_ne_iff_exists
    {m ell t r j : ℕ} {Alpha : Type*}
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeAddedOutside (j := j) U)
    (hj : j ≤ r)
    (S₁ S₂ : claim82RelativeCommonExtension (ell := ell) (j := j) U L) :
    claim82RelativeVectorLocalValue F U L hj S₁ ≠
        claim82RelativeVectorLocalValue F U L hj S₂ ↔
      ∃ D : claim82RelativeInsideSupport (j := j) U,
        F S₁.1 (claim82RelativeLiftExactSupport U L D hj S₁) ≠
          F S₂.1 (claim82RelativeLiftExactSupport U L D hj S₂) := by
  constructor
  · intro h
    by_contra hNo
    apply h
    apply (claim82_relativeVectorLocalValue_eq_iff F U L hj S₁ S₂).2
    intro D
    by_contra hneq
    apply hNo
    exact ⟨D, hneq⟩
  · rintro ⟨D, hD⟩ hEq
    exact hD (congrFun hEq D)

/-- The two extension carriers over a fixed common carrier `U ∪ L`. -/
abbrev claim82RelativeJointSourceFiber
    {m ell t r j : ℕ} (U : claim82Carrier m (t - r))
    (L : claim82RelativeAddedOutside (j := j) U) : Type :=
  {p : claim82RelativeExtensionPair (m := m) (ell := ell) //
    U.1 ∪ L.1 ⊆ p.1.1 ∧ U.1 ∪ L.1 ⊆ p.2.1}

/-- The source domain as the nested finite sum used by the Claim 4.4
aggregate. -/
abbrev claim82RelativeJointSourceSigma
    {m ell t r j : ℕ} : Type :=
  Σ U : claim82Carrier m (t - r),
    Σ L : claim82RelativeAddedOutside (j := j) U,
      claim82RelativeInsideSupport (j := j) U ×
        claim82RelativeJointSourceFiber (ell := ell) (j := j) U L

/-- The nested source sum is exactly the joint source domain. -/
noncomputable def claim82_relativeJointSource_sigmaEquiv
    {m ell t r j : ℕ} :
    claim82RelativeJointSourceSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j) ≃
      claim82RelativeJointSource
        (m := m) (ell := ell) (t := t) (r := r) (j := j) := by
  classical
  let f : claim82RelativeJointSourceSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j) →
      claim82RelativeJointSource
        (m := m) (ell := ell) (t := t) (r := r) (j := j) :=
    fun z =>
      ⟨⟨z.1, (z.2.1.1, (z.2.2.1.1, z.2.2.2.1))⟩,
        ⟨z.2.1.2.1, z.2.1.2.2,
          z.2.2.1.2.1, z.2.2.1.2.2,
          z.2.2.2.2.1, z.2.2.2.2.2⟩⟩
  let g : claim82RelativeJointSource
      (m := m) (ell := ell) (t := t) (r := r) (j := j) →
      claim82RelativeJointSourceSigma
        (m := m) (ell := ell) (t := t) (r := r) (j := j) :=
    fun x =>
      ⟨x.1.1,
        ⟨⟨x.1.2.1, ⟨x.2.1, x.2.2.1⟩⟩,
          ⟨⟨x.1.2.2.1, ⟨x.2.2.2.1, x.2.2.2.2.1⟩⟩,
            ⟨x.1.2.2.2,
              ⟨x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩⟩⟩⟩⟩
  have hleft : Function.LeftInverse g f := by
    intro z
    dsimp [f, g]
  have hright : Function.RightInverse g f := by
    intro x
    apply Subtype.ext
    dsimp [f, g]
  exact Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

/-- The exact target domain after exposing the common carrier `T = U ∪ L`. -/
def claim82RelativeJointTarget
    {m ell t r j : ℕ} : Type :=
  {y : claim82RelativeJointRawTarget
      (m := m) (ell := ell) (t := t) (r := r) (j := j) //
    y.2.1.1 ⊆ y.1.1 ∧
    y.2.2.1 ⊆ y.2.1.1 ∧
    y.2.2.1.card = r - j ∧
    y.1.1 ⊆ y.2.2.2.1.1 ∧
    y.1.1 ⊆ y.2.2.2.2.1}

/-- The `(U,D)` fiber over a target common-set sample. -/
abbrev claim82RelativeJointTargetFiber
    {m ell t r j : ℕ}
    (q : claim82AgreementSample m ell (t - r + j)) : Type :=
  {z : claim82Carrier m (t - r) × Finset (Fin m) //
    z.1.1 ⊆ q.1.1.1 ∧ z.2 ⊆ z.1.1 ∧ z.2.card = r - j}

noncomputable instance claim82RelativeJointTargetFiber.instFintype
    {m ell t r j : ℕ}
    (q : claim82AgreementSample m ell (t - r + j)) :
    Fintype (claim82RelativeJointTargetFiber q) := by
  classical
  letI : Fintype (Finset (Fin m)) := Fintype.ofFinite _
  letI : Fintype (claim82Carrier m (t - r)) := Fintype.ofFinite _
  letI : Fintype (claim82AgreementSample m ell (t - r + j)) :=
    Fintype.ofFinite _
  letI : Finite (claim82RelativeJointTargetFiber q) :=
    Finite.of_injective (fun z => z.1) Subtype.val_injective
  exact Fintype.ofFinite _

noncomputable instance claim82RelativeJointSource.instFintype
    {m ell t r j : ℕ} :
    Fintype (claim82RelativeJointSource
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) := by
  classical
  letI : Fintype (Finset (Fin m)) := Fintype.ofFinite _
  letI : Fintype (claim82Carrier m (t - r)) := Fintype.ofFinite _
  letI : Fintype (claim82RelativeJointRawSource
      (m := m) (ell := ell) (t := t) (r := r)) :=
    Fintype.ofFinite _
  letI : Finite (claim82RelativeJointSource
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :=
    Finite.of_injective (fun x => x.1) Subtype.val_injective
  exact Fintype.ofFinite _

noncomputable instance claim82RelativeJointTarget.instFintype
    {m ell t r j : ℕ} :
    Fintype (claim82RelativeJointTarget
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) := by
  classical
  letI : Fintype (Finset (Fin m)) := Fintype.ofFinite _
  letI : Fintype (claim82Carrier m (t - r + j)) := Fintype.ofFinite _
  letI : Fintype (claim82Carrier m (t - r)) := Fintype.ofFinite _
  letI : Fintype (claim82RelativeJointRawTarget
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :=
    Fintype.ofFinite _
  letI : Finite (claim82RelativeJointTarget
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :=
    Finite.of_injective (fun y => y.1) Subtype.val_injective
  exact Fintype.ofFinite _

/-- The target joint domain is the sigma of its common-set sample and `(U,D)`
fiber. -/
noncomputable def claim82_relativeJointTarget_sigmaEquiv
    {m ell t r j : ℕ} :
    claim82RelativeJointTarget
      (m := m) (ell := ell) (t := t) (r := r) (j := j) ≃
      (Σ q : claim82AgreementSample m ell (t - r + j),
        claim82RelativeJointTargetFiber q) := by
  classical
  let f :
      claim82RelativeJointTarget
        (m := m) (ell := ell) (t := t) (r := r) (j := j) →
        (Σ q : claim82AgreementSample m ell (t - r + j),
          claim82RelativeJointTargetFiber q) :=
    fun y =>
      let q : claim82AgreementSample m ell (t - r + j) :=
        ⟨(y.1.1, (y.1.2.2.2.1, y.1.2.2.2.2)), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact ⟨y.2.2.2.2.1, y.2.2.2.2.2⟩⟩
      let z : claim82RelativeJointTargetFiber q :=
        ⟨(y.1.2.1, y.1.2.2.1), ⟨y.2.1, y.2.2.1, y.2.2.2.1⟩⟩
      ⟨q, z⟩
  let g :
      (Σ q : claim82AgreementSample m ell (t - r + j),
        claim82RelativeJointTargetFiber q) →
      claim82RelativeJointTarget
        (m := m) (ell := ell) (t := t) (r := r) (j := j) :=
    fun z =>
      ⟨⟨z.1.1.1,
          (z.2.1.1, (z.2.1.2, (z.1.1.2.1, z.1.1.2.2)))⟩,
        z.2.2.1, z.2.2.2.1, z.2.2.2.2,
        (Finset.mem_filter.mp z.1.2).2.1,
        (Finset.mem_filter.mp z.1.2).2.2⟩
  have hleft : Function.LeftInverse g f := by
    intro y
    apply Subtype.ext
    rfl
  have hright : Function.RightInverse g f := by
    intro z
    apply Sigma.ext rfl
    exact heq_of_eq <| Subtype.ext rfl
  exact Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

/-- The target `(U,D)` fiber has the product cardinality of its two subset
choices; the formula also records when the fiber is empty. -/
lemma claim82_relativeJointTargetFiber_card
    {m ell t r j : ℕ}
    (q : claim82AgreementSample m ell (t - r + j)) :
    Fintype.card (claim82RelativeJointTargetFiber q) =
      Nat.choose (t - r + j) (t - r) * Nat.choose (t - r) (r - j) := by
  classical
  let Utype : Type :=
    {U : claim82Carrier m (t - r) // U.1 ⊆ q.1.1.1}
  let Dtype : Utype → Type :=
    fun U => {D : Finset (Fin m) // D ⊆ U.1.1 ∧ D.card = r - j}
  let f : claim82RelativeJointTargetFiber q →
      (Σ U : Utype, Dtype U) :=
    fun z =>
      ⟨⟨z.1.1, z.2.1⟩,
        ⟨z.1.2, ⟨z.2.2.1, z.2.2.2⟩⟩⟩
  let g : (Σ U : Utype, Dtype U) →
      claim82RelativeJointTargetFiber q :=
    fun z => ⟨(z.1.1, z.2.1),
      ⟨z.1.2, z.2.2.1, z.2.2.2⟩⟩
  have hleft : Function.LeftInverse g f := by
    intro z
    apply Subtype.ext
    rfl
  have hright : Function.RightInverse g f := by
    intro z
    apply Sigma.ext rfl
    exact heq_of_eq <| Subtype.ext rfl
  let he : claim82RelativeJointTargetFiber q ≃
      (Σ U : Utype, Dtype U) :=
    Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
  rw [Fintype.card_congr he]
  simp only [Fintype.card_sigma]
  have hDcard : ∀ U : Utype, Fintype.card (Dtype U) =
      Nat.choose (t - r) (r - j) := by
    intro U
    let raw : Finset (Finset (Fin m)) := U.1.1.powersetCard (r - j)
    let : Fintype raw :=
      Fintype.subtype raw (fun D => by simp)
    let fD : Dtype U → raw :=
      fun D => ⟨D.1, Finset.mem_powersetCard.mpr ⟨D.2.1, D.2.2⟩⟩
    let gD : raw → Dtype U :=
      fun D => ⟨D.1, Finset.mem_powersetCard.mp D.2⟩
    have hleftD : Function.LeftInverse gD fD := by
      intro D
      apply Subtype.ext
      rfl
    have hrightD : Function.RightInverse gD fD := by
      intro D
      apply Subtype.ext
      rfl
    have heD : Dtype U ≃ raw :=
      Equiv.ofBijective fD ⟨hleftD.injective, hrightD.surjective⟩
    rw [Fintype.card_congr heD]
    rw [Fintype.card_coe, Finset.card_powersetCard]
    have hUcard : U.1.1.card = t - r :=
      (Finset.mem_powersetCard.mp U.1.2).2
    simp [hUcard]
  simp_rw [hDcard]
  rw [Finset.sum_const]
  have hUfiberCard : Fintype.card Utype =
      Nat.choose (t - r + j) (t - r) := by
    let raw : Finset (Finset (Fin m)) :=
      q.1.1.1.powersetCard (t - r)
    let : Fintype raw :=
      Fintype.subtype raw (fun U => by simp)
    let fU : Utype → raw :=
      fun U => ⟨U.1.1, Finset.mem_powersetCard.mpr
        ⟨U.2, (Finset.mem_powersetCard.mp U.1.2).2⟩⟩
    let gU : raw → Utype :=
      fun U =>
        let hmem := Finset.mem_powersetCard.mp U.2
        ⟨⟨U.1, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hmem.2⟩⟩, hmem.1⟩
    have hleftU : Function.LeftInverse gU fU := by
      intro U
      apply Subtype.ext
      apply Subtype.ext
      rfl
    have hrightU : Function.RightInverse gU fU := by
      intro U
      apply Subtype.ext
      rfl
    have heU : Utype ≃ raw :=
      Equiv.ofBijective fU ⟨hleftU.injective, hrightU.surjective⟩
    rw [Fintype.card_congr heU]
    rw [Fintype.card_coe, Finset.card_powersetCard]
    have hTcard : q.1.1.1.card = t - r + j :=
      (Finset.mem_powersetCard.mp q.1.1.2).2
    simp [hTcard]
  rw [Finset.card_univ, hUfiberCard]
  simp

/-- The paper's full `(U,L,D,S₁,S₂) ↔ (T,U,D,S₁,S₂)` reindex.  The
source support is `C = D ∪ L`, while the target source is the same support
written as `D ∪ (T \ U)`. -/
noncomputable def claim82_relativeJointReindex
    {m ell t r j : ℕ} :
    claim82RelativeJointSource (m := m) (ell := ell) (t := t) (r := r) (j := j) ≃
      claim82RelativeJointTarget (m := m) (ell := ell) (t := t) (r := r) (j := j) := by
  classical
  let f :
      claim82RelativeJointSource (m := m) (ell := ell) (t := t) (r := r) (j := j) →
        claim82RelativeJointTarget (m := m) (ell := ell) (t := t) (r := r) (j := j) :=
    fun x =>
      let hdisj : Disjoint x.1.1.1 x.1.2.1 := by
        refine Finset.disjoint_left.2 ?_
        intro z hzU hzL
        exact (Finset.mem_sdiff.mp (x.2.1 hzL)).2 hzU
      let hcard : (x.1.1.1 ∪ x.1.2.1).card = t - r + j := by
        rw [Finset.card_union_of_disjoint hdisj]
        have hUcard : x.1.1.1.card = t - r :=
          (Finset.mem_powersetCard.mp x.1.1.2).2
        have hLcard : x.1.2.1.card = j := x.2.2.1
        omega
      ⟨⟨⟨x.1.1.1 ∪ x.1.2.1,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩,
        (x.1.1, (x.1.2.2.1, x.1.2.2.2))⟩,
        Finset.subset_union_left,
        x.2.2.2.1,
        x.2.2.2.2.1,
        x.2.2.2.2.2.1,
        x.2.2.2.2.2.2⟩
  let g :
      claim82RelativeJointTarget (m := m) (ell := ell) (t := t) (r := r) (j := j) →
        claim82RelativeJointSource (m := m) (ell := ell) (t := t) (r := r) (j := j) :=
    fun y =>
      let hT : y.1.2.1.1 ∪ (y.1.1.1 \ y.1.2.1.1) = y.1.1.1 :=
        Finset.union_sdiff_of_subset y.2.1
      ⟨⟨y.1.2.1,
        (y.1.1.1 \ y.1.2.1.1, (y.1.2.2.1, y.1.2.2.2))⟩,
        by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro z hz
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩
          · have hTcard : y.1.1.1.card = t - r + j :=
              (Finset.mem_powersetCard.mp y.1.1.2).2
            have hUcard : y.1.2.1.1.card = t - r :=
              (Finset.mem_powersetCard.mp y.1.2.1.2).2
            calc
              (y.1.1.1 \ y.1.2.1.1).card =
                  y.1.1.1.card - y.1.2.1.1.card :=
                Finset.card_sdiff_of_subset y.2.1
              _ = (t - r + j) - (t - r) := by rw [hTcard, hUcard]
              _ = j := by omega
          · exact y.2.2.1
          · exact y.2.2.2.1
          · rw [hT]
            exact y.2.2.2.2.1
          · rw [hT]
            exact y.2.2.2.2.2⟩
  have hleft : Function.LeftInverse g f := by
    intro x
    apply Subtype.ext
    dsimp [f, g]
    apply Prod.ext
    · rfl
    apply Prod.ext
    · let hdisj : Disjoint x.1.1.1 x.1.2.1 := by
        refine Finset.disjoint_left.2 ?_
        intro z hzU hzL
        exact (Finset.mem_sdiff.mp (x.2.1 hzL)).2 hzU
      exact Finset.union_sdiff_cancel_left hdisj
    · apply Prod.ext
      · rfl
      · rfl
  have hright : Function.RightInverse g f := by
    intro y
    apply Subtype.ext
    have hT : (f (g y)).1.1.1 = y.1.1.1 := by
      dsimp [f, g]
      exact Finset.union_sdiff_of_subset y.2.1
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      exact hT
    · rfl
  exact Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

/-- The exact support `C = D ∪ L` carried by a source point. -/
def claim82RelativeJointSourceSupport
    {m ell t r j : ℕ} (hj : j ≤ r)
    (x : claim82RelativeJointSource (m := m) (ell := ell) (t := t) (r := r) (j := j)) :
    claim82GlobalExactSupport m r := by
  let hdisj : Disjoint x.1.2.2.1 x.1.2.1 := by
    refine Finset.disjoint_left.2 ?_
    intro z hzD hzL
    exact (Finset.mem_sdiff.mp (x.2.1 hzL)).2 (x.2.2.2.1 hzD)
  refine ⟨x.1.2.2.1 ∪ x.1.2.1, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj]
  have hDcard : x.1.2.2.1.card = r - j := x.2.2.2.2.1
  have hLcard : x.1.2.1.card = j := x.2.2.1
  rw [hDcard, hLcard]
  omega

/-- The exact support `C = D ∪ (T \ U)` carried by a target point. -/
def claim82RelativeJointTargetSupport
    {m ell t r j : ℕ} (hj : j ≤ r)
    (y : claim82RelativeJointTarget
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :
    claim82GlobalExactSupport m r := by
  let hdisj : Disjoint y.1.2.2.1 (y.1.1.1 \ y.1.2.1.1) := by
    refine Finset.disjoint_left.2 ?_
    intro z hzD hzL
    exact (Finset.mem_sdiff.mp hzL).2 (y.2.2.1 hzD)
  refine ⟨y.1.2.2.1 ∪ (y.1.1.1 \ y.1.2.1.1), ?_⟩
  rw [Finset.card_union_of_disjoint hdisj]
  have hTcard : y.1.1.1.card = t - r + j :=
    (Finset.mem_powersetCard.mp y.1.1.2).2
  have hUcard : y.1.2.1.1.card = t - r :=
    (Finset.mem_powersetCard.mp y.1.2.1.2).2
  have hLcard : (y.1.1.1 \ y.1.2.1.1).card = j := by
    calc
      (y.1.1.1 \ y.1.2.1.1).card =
          y.1.1.1.card - y.1.2.1.1.card :=
        Finset.card_sdiff_of_subset y.2.1
      _ = (t - r + j) - (t - r) := by rw [hTcard, hUcard]
      _ = j := by omega
  rw [y.2.2.2.1, hLcard]
  omega

/-- The joint reindex preserves the exact support used by the collision event. -/
lemma claim82_relativeJointReindex_support_eq
    {m ell t r j : ℕ} (hj : j ≤ r)
    (x : claim82RelativeJointSource
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :
    claim82RelativeJointTargetSupport hj
        (claim82_relativeJointReindex x) =
      claim82RelativeJointSourceSupport hj x := by
  have hT :
      (claim82_relativeJointReindex x).1.1.1 =
        x.1.1.1 ∪ x.1.2.1 := by
    rfl
  have hU :
      (claim82_relativeJointReindex x).1.2.1.1 =
        x.1.1.1 := by
    rfl
  have hD :
      (claim82_relativeJointReindex x).1.2.2.1 =
        x.1.2.2.1 := by
    rfl
  apply Subtype.ext
  dsimp [claim82RelativeJointTargetSupport,
    claim82RelativeJointSourceSupport]
  rw [hD, hT, hU]
  let hdisj : Disjoint x.1.1.1 x.1.2.1 := by
    refine Finset.disjoint_left.2 ?_
    intro z hzU hzL
    exact (Finset.mem_sdiff.mp (x.2.1 hzL)).2 hzU
  rw [Finset.union_sdiff_cancel_left hdisj]

/-- Lift the source support into the first extension carrier. -/
def claim82RelativeJointSourceLiftLeft
    {m ell t r j : ℕ} (hj : j ≤ r)
    (x : claim82RelativeJointSource
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :
    claim82ExactSupport m r x.1.2.2.2.1 := by
  let C := claim82RelativeJointSourceSupport hj x
  have hC : C.1 ⊆ x.1.2.2.2.1.1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzD | hzL
    · exact x.2.2.2.2.2.1
        (Finset.mem_union.mpr (Or.inl (x.2.2.2.1 hzD)))
    · exact x.2.2.2.2.2.1
        (Finset.mem_union.mpr (Or.inr hzL))
  exact ⟨C.1, ⟨hC, C.2⟩⟩

/-- Lift the source support into the second extension carrier. -/
def claim82RelativeJointSourceLiftRight
    {m ell t r j : ℕ} (hj : j ≤ r)
    (x : claim82RelativeJointSource
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :
    claim82ExactSupport m r x.1.2.2.2.2 := by
  let C := claim82RelativeJointSourceSupport hj x
  have hC : C.1 ⊆ x.1.2.2.2.2.1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzD | hzL
    · exact x.2.2.2.2.2.2
        (Finset.mem_union.mpr (Or.inl (x.2.2.2.1 hzD)))
    · exact x.2.2.2.2.2.2
        (Finset.mem_union.mpr (Or.inr hzL))
  exact ⟨C.1, ⟨hC, C.2⟩⟩

/-- Lift the target support into the first extension carrier. -/
def claim82RelativeJointTargetLiftLeft
    {m ell t r j : ℕ} (hj : j ≤ r)
    (y : claim82RelativeJointTarget
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :
    claim82ExactSupport m r y.1.2.2.2.1 := by
  let C := claim82RelativeJointTargetSupport hj y
  have hDsub : y.1.2.2.1 ⊆ y.1.2.1.1 := y.2.2.1
  have hUT : y.1.2.1.1 ⊆ y.1.1.1 := y.2.1
  have hC : C.1 ⊆ y.1.2.2.2.1.1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzD | hzL
    · exact y.2.2.2.2.1 (hUT (hDsub hzD))
    · exact y.2.2.2.2.1 (Finset.sdiff_subset hzL)
  exact ⟨C.1, ⟨hC, C.2⟩⟩

/-- Lift the target support into the second extension carrier. -/
def claim82RelativeJointTargetLiftRight
    {m ell t r j : ℕ} (hj : j ≤ r)
    (y : claim82RelativeJointTarget
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :
    claim82ExactSupport m r y.1.2.2.2.2 := by
  let C := claim82RelativeJointTargetSupport hj y
  have hDsub : y.1.2.2.1 ⊆ y.1.2.1.1 := y.2.2.1
  have hUT : y.1.2.1.1 ⊆ y.1.1.1 := y.2.1
  have hC : C.1 ⊆ y.1.2.2.2.2.1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzD | hzL
    · exact y.2.2.2.2.2 (hUT (hDsub hzD))
    · exact y.2.2.2.2.2 (Finset.sdiff_subset hzL)
  exact ⟨C.1, ⟨hC, C.2⟩⟩

/-- The recursive state for the paper's functions `g_U[L]`, with scalar values. At stage `j`,
`value` is defined on exact supports whose part outside `U` has size at most `j`; `excellent`
records the corresponding levelwise carrier predicate. The proof of `claim82_relativeDecoding`
uses the vector-valued recursion `claim82RelativeVectorState` instead. -/
structure claim82RelativeState
    (m ell t r : ℕ) (Alpha : Type*)
    (U : claim82Carrier m (t - r)) (j : ℕ) where
  value :
    {C : claim82GlobalExactSupport m r //
      (claim82OutsideSupport U.1 C).card ≤ j} → Alpha
  good :
    ∀ i : ℕ, i ≤ j → claim82Carrier m ell → Prop
  excellent :
    ∀ i : ℕ, i ≤ j → claim82Carrier m ell → Prop

/-- A plurality value with the paper's arbitrary-value convention on an empty
fiber. -/
noncomputable def claim82RelativeVote
    {Omega Alpha : Type*} [Fintype Omega] [Fintype Alpha] [Nonempty Alpha]
    (f : Omega → Alpha) : Alpha := by
  classical
  by_cases hOmega : Nonempty Omega
  · letI : Nonempty Omega := hOmega
    exact PCP.ALMSS.pluralityValue f
  · exact Classical.choice (inferInstance : Nonempty Alpha)

/-- The level-zero decoder votes over all carriers containing `U`. -/
noncomputable def claim82RelativeStateBase
    {m ell t r : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r)) :
    claim82RelativeState m ell t r Alpha U 0 := by
  classical
  let Omega : Type := {S : claim82Carrier m ell // U.1 ⊆ S.1}
  letI : Fintype Omega := Fintype.ofFinite Omega
  let newValue :
      {C : claim82GlobalExactSupport m r //
        (claim82OutsideSupport U.1 C).card ≤ 0} → Alpha :=
    fun C => by
      have hdiff : C.1.1 \ U.1 = ∅ := by
        apply Finset.card_eq_zero.mp
        exact Nat.eq_zero_of_le_zero C.2
      have hCU : C.1.1 ⊆ U.1 := by
        intro x hx
        by_contra hxU
        have hmem : x ∈ C.1.1 \ U.1 :=
          Finset.mem_sdiff.mpr ⟨hx, hxU⟩
        rw [hdiff] at hmem
        simp at hmem
      exact claim82RelativeVote (fun S : Omega =>
        F S.1 ⟨C.1.1, ⟨hCU.trans S.2, C.1.2⟩⟩)
  exact
    { value := newValue
      good := fun i hi S => True
      excellent := fun i hi S => by
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst i
        exact True ∧
          ∀ (C : claim82GlobalExactSupport m r)
            (hOut : (claim82OutsideSupport U.1 C).card ≤ 0)
            (hCS : C.1 ⊆ S.1),
            F S ⟨C.1, ⟨hCS, C.2⟩⟩ = newValue ⟨C, hOut⟩ }

/-- The conditional carrier fiber used by the next recursive vote. -/
abbrev claim82RelativeVoteFiber
    {m ell t r j : ℕ} {Alpha : Type*}
    (U : claim82Carrier m (t - r))
    (prev : claim82RelativeState m ell t r Alpha U j)
    (C : claim82GlobalExactSupport m r) : Type :=
  {S : claim82Carrier m ell //
    U.1 ⊆ S.1 ∧ claim82OutsideSupport U.1 C ⊆ S.1 ∧
      prev.excellent j (le_refl j) S}

noncomputable instance claim82RelativeVoteFiber.instFintype
    {m ell t r j : ℕ} {Alpha : Type*}
    (U : claim82Carrier m (t - r))
    (prev : claim82RelativeState m ell t r Alpha U j)
    (C : claim82GlobalExactSupport m r) :
    Fintype (claim82RelativeVoteFiber U prev C) := by
  classical
  exact Fintype.subtype
    ((Finset.univ : Finset (claim82Carrier m ell)).filter
      (fun S =>
        U.1 ⊆ S.1 ∧ claim82OutsideSupport U.1 C ⊆ S.1 ∧
          prev.excellent j (le_refl j) S))
    (fun S => by simp)

/-- One paper recursion step: vote on the new outside-support fiber and retain
the previous decoder values. -/
noncomputable def claim82RelativeStateStep
    {m ell t r : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r)) (j : ℕ)
    (prev : claim82RelativeState m ell t r Alpha U j) :
    claim82RelativeState m ell t r Alpha U (j + 1) := by
  classical
  let newValue :
      {C : claim82GlobalExactSupport m r //
        (claim82OutsideSupport U.1 C).card ≤ j + 1} → Alpha :=
    fun C => by
      by_cases hOld : (claim82OutsideSupport U.1 C.1).card ≤ j
      · exact prev.value ⟨C.1, hOld⟩
      · let Omega : Type :=
          claim82RelativeVoteFiber U prev C.1
        letI : Fintype Omega :=
          claim82RelativeVoteFiber.instFintype U prev C.1
        exact claim82RelativeVote (fun S : Omega =>
          let hsub : C.1.1 ⊆ S.1 := by
            intro x hx
            by_cases hxU : x ∈ U.1
            · exact S.2.1 hxU
            · exact S.2.2.1
                (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)
          F S.1 ⟨C.1.1, ⟨hsub, C.1.2⟩⟩)
  let goodCarrier : claim82Carrier m ell → Prop :=
    fun S =>
      prev.excellent j (le_refl j) S ∧
      ¬ ∃ L : Finset (Fin m),
        L ⊆ S.1 \ U.1 ∧ L.card = j + 1 ∧
        2 * ((Finset.univ : Finset (claim82Carrier m ell)).filter
          (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1 ∧
            prev.excellent j (le_refl j) R)).card <
        ((Finset.univ : Finset (claim82Carrier m ell)).filter
          (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1)).card
  exact
    { value := newValue
      good := fun i hi S => by
        by_cases hOld : i ≤ j
        · exact prev.good i hOld S
        · exact goodCarrier S
      excellent := fun i hi S => by
        by_cases hOld : i ≤ j
        · exact prev.excellent i hOld S
        · exact goodCarrier S ∧
            ∀ (C : claim82GlobalExactSupport m r)
              (hOut : (claim82OutsideSupport U.1 C).card ≤ j + 1)
              (hCS : C.1 ⊆ S.1),
              F S ⟨C.1, ⟨hCS, C.2⟩⟩ =
                newValue ⟨C, hOut⟩ }

/-- The full finite recursion of the relative decoder state. -/
noncomputable def claim82RelativeStateFamily
    {m ell t r : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r)) (j : ℕ) :
    claim82RelativeState m ell t r Alpha U j :=
  Nat.rec (claim82RelativeStateBase F U)
    (fun j prev => claim82RelativeStateStep F U j prev) j

/-- Eligibility for the scalar vote at level `j`: every carrier when `j = 0`, and the
`(j - 1)`-excellent carriers when `j > 0`. The paper treats every carrier as `(-1)`-excellent. -/
def claim82RelativePreviousExcellent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (S : claim82Carrier m ell) : Prop :=
  j = 0 ∨
    (claim82RelativeStateFamily F U (j - 1)).excellent
      (j - 1) (le_refl (j - 1)) S

/-- The source conditional collision event before the common-carrier reindex. -/
def claim82RelativeJointSourceCollisionEvent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r)
    (x : claim82RelativeJointSource
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) : Prop :=
  claim82RelativePreviousExcellent (j := j) F x.1.1 x.1.2.2.2.1 ∧
    claim82RelativePreviousExcellent (j := j) F x.1.1 x.1.2.2.2.2 ∧
    F x.1.2.2.2.1 (claim82RelativeJointSourceLiftLeft hj x) ≠
      F x.1.2.2.2.2 (claim82RelativeJointSourceLiftRight hj x)

/-- The reindexed conditional collision event on a common carrier `T`. -/
def claim82RelativeJointTargetCollisionEvent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r)
    (y : claim82RelativeJointTarget
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) : Prop :=
  claim82RelativePreviousExcellent (j := j) F y.1.2.1 y.1.2.2.2.1 ∧
    claim82RelativePreviousExcellent (j := j) F y.1.2.1 y.1.2.2.2.2 ∧
    F y.1.2.2.2.1 (claim82RelativeJointTargetLiftLeft hj y) ≠
      F y.1.2.2.2.2 (claim82RelativeJointTargetLiftRight hj y)

/-- The joint reindex preserves the conditional collision event pointwise. -/
lemma claim82_relativeJointCollisionEvent_reindex
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r)
    (x : claim82RelativeJointSource
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :
    claim82RelativeJointSourceCollisionEvent F hj x ↔
      claim82RelativeJointTargetCollisionEvent F hj
        (claim82_relativeJointReindex x) := by
  classical
  have eval_transport :
      ∀ {S S' : claim82Carrier m ell}
        {C C' : claim82GlobalExactSupport m r}
        (hS : S' = S) (hC : C' = C)
        (hCS : C.1 ⊆ S.1) (hCS' : C'.1 ⊆ S'.1),
        F S ⟨C.1, ⟨hCS, C.2⟩⟩ =
          F S' ⟨C'.1, ⟨hCS', C'.2⟩⟩ := by
    intro S S' C C' hS hC hCS hCS'
    cases hS
    cases hC
    rfl
  let C := claim82RelativeJointSourceSupport hj x
  let C' := claim82RelativeJointTargetSupport hj
    (claim82_relativeJointReindex x)
  have hC : C' = C := by
    exact claim82_relativeJointReindex_support_eq hj x
  have hS₁ :
      (claim82_relativeJointReindex x).1.2.2.2.1 =
        x.1.2.2.2.1 := by
    rfl
  have hS₂ :
      (claim82_relativeJointReindex x).1.2.2.2.2 =
        x.1.2.2.2.2 := by
    rfl
  have hCS : C.1 ⊆ x.1.2.2.2.1.1 :=
    (claim82RelativeJointSourceLiftLeft hj x).property.1
  have hCS' : C'.1 ⊆
      (claim82_relativeJointReindex x).1.2.2.2.1 :=
    (claim82RelativeJointTargetLiftLeft hj
      (claim82_relativeJointReindex x)).property.1
  have hEval₁ :
      F (claim82_relativeJointReindex x).1.2.2.2.1
          (claim82RelativeJointTargetLiftLeft hj
            (claim82_relativeJointReindex x)) =
        F x.1.2.2.2.1
          (claim82RelativeJointSourceLiftLeft hj x) := by
    change
      F (claim82_relativeJointReindex x).1.2.2.2.1
          ⟨C'.1, ⟨hCS', C'.2⟩⟩ =
        F x.1.2.2.2.1 ⟨C.1, ⟨hCS, C.2⟩⟩
    exact eval_transport hS₁.symm hC.symm hCS' hCS
  have hCS₂ : C'.1 ⊆
      (claim82_relativeJointReindex x).1.2.2.2.2.1 :=
    (claim82RelativeJointTargetLiftRight hj
      (claim82_relativeJointReindex x)).property.1
  have hCS₂source : C.1 ⊆ x.1.2.2.2.2.1 :=
    (claim82RelativeJointSourceLiftRight hj x).property.1
  have hEval₂ :
      F (claim82_relativeJointReindex x).1.2.2.2.2
          (claim82RelativeJointTargetLiftRight hj
            (claim82_relativeJointReindex x)) =
        F x.1.2.2.2.2
          (claim82RelativeJointSourceLiftRight hj x) := by
    change
      F (claim82_relativeJointReindex x).1.2.2.2.2
          ⟨C'.1, ⟨hCS₂, C'.2⟩⟩ =
        F x.1.2.2.2.2 ⟨C.1, ⟨hCS₂source, C.2⟩⟩
    exact eval_transport hS₂.symm hC.symm hCS₂ hCS₂source
  unfold claim82RelativeJointSourceCollisionEvent
    claim82RelativeJointTargetCollisionEvent
  change
    (claim82RelativePreviousExcellent (j := j) F x.1.1
        x.1.2.2.2.1 ∧
      claim82RelativePreviousExcellent (j := j) F x.1.1
        x.1.2.2.2.2 ∧
      F x.1.2.2.2.1 (claim82RelativeJointSourceLiftLeft hj x) ≠
      F x.1.2.2.2.2 (claim82RelativeJointSourceLiftRight hj x)) ↔
    (claim82RelativePreviousExcellent (j := j) F x.1.1
        x.1.2.2.2.1 ∧
      claim82RelativePreviousExcellent (j := j) F x.1.1
        x.1.2.2.2.2 ∧
      F (claim82_relativeJointReindex x).1.2.2.2.1
          (claim82RelativeJointTargetLiftLeft hj
            (claim82_relativeJointReindex x)) ≠
        F (claim82_relativeJointReindex x).1.2.2.2.2
          (claim82RelativeJointTargetLiftRight hj
            (claim82_relativeJointReindex x)))
  rw [hEval₁, hEval₂]

/-- The joint reindex preserves the finite probability of the collision event. -/
lemma claim82_relativeJointCollisionEvent_eventProb_reindex
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r) :
    Probability.eventProb
        (fun x : claim82RelativeJointSource
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
          claim82RelativeJointSourceCollisionEvent F hj x) =
      Probability.eventProb
        (fun y : claim82RelativeJointTarget
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
          claim82RelativeJointTargetCollisionEvent F hj y) := by
  apply Probability.eventProb_equiv (claim82_relativeJointReindex (m := m)
    (ell := ell) (t := t) (r := r) (j := j))
  intro x
  exact claim82_relativeJointCollisionEvent_reindex F hj x

/-- The new recursive value is the plurality on the retained conditional fiber. -/
lemma claim82_relativeStateStep_value_new
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (C : claim82GlobalExactSupport m r)
    (hC : (claim82OutsideSupport U.1 C).card ≤ j + 1)
    (hOld : ¬ (claim82OutsideSupport U.1 C).card ≤ j) :
    (claim82RelativeStateStep F U j
      (claim82RelativeStateFamily F U j)).value ⟨C, hC⟩ =
      claim82RelativeVote (fun S : claim82RelativeVoteFiber U
          (claim82RelativeStateFamily F U j) C =>
          let hsub : C.1 ⊆ S.1.1 := by
            intro x hx
            by_cases hxU : x ∈ U.1
            · exact S.2.1 hxU
            · exact S.2.2.1
                (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)
          F S.1 ⟨C.1, ⟨hsub, C.2⟩⟩) := by
  classical
  dsimp [claim82RelativeStateStep]
  simp only [dite_eq_right hOld]

lemma claim82_relativeStateFamily_excellent_agrees
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (S : claim82Carrier m ell)
    (hExcellent :
      (claim82RelativeStateFamily F U j).excellent j (le_refl j) S)
    (C : claim82GlobalExactSupport m r)
    (hOut : (claim82OutsideSupport U.1 C).card ≤ j)
    (hCS : C.1 ⊆ S.1) :
    F S ⟨C.1, ⟨hCS, C.2⟩⟩ =
      (claim82RelativeStateFamily F U j).value ⟨C, hOut⟩ := by
  induction j with
  | zero =>
      change (claim82RelativeStateBase F U).excellent 0 (le_refl 0) S at hExcellent
      change True ∧
        ∀ (C : claim82GlobalExactSupport m r)
          (hOut : (claim82OutsideSupport U.1 C).card ≤ 0)
          (hCS : C.1 ⊆ S.1),
          F S ⟨C.1, ⟨hCS, C.2⟩⟩ =
            (claim82RelativeStateBase F U).value ⟨C, hOut⟩ at hExcellent
      exact hExcellent.2 C hOut hCS
  | succ j ih =>
      change
        (claim82RelativeStateStep F U j
          (claim82RelativeStateFamily F U j)).excellent
            (j + 1) (le_refl (j + 1)) S at hExcellent
      have hnot : ¬ j + 1 ≤ j := by omega
      simp [claim82RelativeStateStep, hnot] at hExcellent
      change F S ⟨C.1, ⟨hCS, C.2⟩⟩ =
        (claim82RelativeStateStep F U j
          (claim82RelativeStateFamily F U j)).value ⟨C, hOut⟩
      exact hExcellent.2 C hOut hCS

/-- The relative decoder `g_U` is the final value layer of the recursion. -/
noncomputable def claim82RelativeDecoder
    {m ell t r : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r)) :
    claim82GlobalExactSupport m r → Alpha :=
  fun C =>
    (claim82RelativeStateFamily F U r).value ⟨C, by
      calc
        (claim82OutsideSupport U.1 C).card ≤ C.1.card :=
          Finset.card_le_card Finset.sdiff_subset
        _ = r := C.2⟩

/-- The terminal excellent predicate supplies the exact support agreement
needed by the relative-decoding theorem. -/
lemma claim82_relativeDecoder_agrees_of_excellent
    {m ell t r : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (S : claim82Carrier m ell)
    (hExcellent :
      (claim82RelativeStateFamily F U r).excellent r (le_refl r) S)
    (C : claim82GlobalExactSupport m r) (hCS : C.1 ⊆ S.1) :
    F S ⟨C.1, ⟨hCS, C.2⟩⟩ = claim82RelativeDecoder F U C := by
  have hOut : (claim82OutsideSupport U.1 C).card ≤ r := by
    calc
      (claim82OutsideSupport U.1 C).card ≤ C.1.card :=
        Finset.card_le_card Finset.sdiff_subset
      _ = r := C.2
  exact claim82_relativeStateFamily_excellent_agrees F U S hExcellent C hOut hCS

/-- Package the recursively defined `g_U` into the exact function type used by
the relative-agreement predicate. -/
noncomputable def claim82RelativeDecoderEnsemble
    {m ell t r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
    (F : claim82ExactFamily m ell r Alpha) :
    claim82Carrier m (t - r) →
      ({C : Finset (Fin m) // C.card = r} → Alpha) := by
  letI : Nonempty Alpha :=
    claim82_exactFamily_nonempty
      (hrt.trans (Nat.le_of_lt htell)) hellm F
  exact fun U C => claim82RelativeDecoder F U ⟨C, C.2⟩

/-- Exact-level agreement of two local functions on a common carrier. -/
def claim82ExactRestrictionAgree
    {m ell t r : ℕ} {Alpha : Type*}
    (F : claim82ExactFamily m ell r Alpha)
    (T : claim82Carrier m t) (S1 S2 : claim82Carrier m ell)
    (hTS1 : T.1 ⊆ S1.1) (hTS2 : T.1 ⊆ S2.1) : Prop :=
  ∀ C : claim82ExactSupport m r T.1,
    F S1 ⟨C.1, C.2.1.trans hTS1, C.2.2⟩ =
      F S2 ⟨C.1, C.2.1.trans hTS2, C.2.2⟩

/-- Exact-level agreement descends when the common carrier is restricted. -/
lemma claim82_exactRestrictionAgree_of_subset
    {m ell tSmall tBig r : ℕ} {Alpha : Type*}
    {F : claim82ExactFamily m ell r Alpha}
    {TSmall : claim82Carrier m tSmall}
    {TBig : claim82Carrier m tBig}
    {S1 S2 : claim82Carrier m ell}
    (hT : TSmall.1 ⊆ TBig.1)
    (hSmall1 : TSmall.1 ⊆ S1.1) (hSmall2 : TSmall.1 ⊆ S2.1)
    (hBig1 : TBig.1 ⊆ S1.1) (hBig2 : TBig.1 ⊆ S2.1)
    (hAgree : claim82ExactRestrictionAgree F TBig S1 S2 hBig1 hBig2) :
    claim82ExactRestrictionAgree F TSmall S1 S2 hSmall1 hSmall2 := by
  intro C
  have hCbig : C.1 ⊆ TBig.1 := C.2.1.trans hT
  have h := hAgree ⟨C.1, ⟨hCbig, C.2.2⟩⟩
  simpa using h

/-- The exact-level disagreement event in the conditioned triple sample. -/
def claim82ExactDisagreement
    {m ell t r : ℕ} {Alpha : Type*}
    (F : claim82ExactFamily m ell r Alpha)
    (q : claim82AgreementSample m ell t) : Prop :=
  ¬ claim82ExactRestrictionAgree F q.1.1 q.1.2.1 q.1.2.2
    (Finset.mem_filter.mp q.2).2.1 (Finset.mem_filter.mp q.2).2.2

/-- The exact-support disagreement event is contained in the full disagreement
event at the same common-set level. -/
lemma claim82_inducedExactDisagreement_eventProb_le
    {m ell d t r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrd : r ≤ d)
    (L : claim82LocalFamily m ell d Alpha) :
    Probability.eventProb
        (fun q : claim82AgreementSample m ell t =>
          claim82ExactDisagreement
            (fun S : claim82Carrier m ell =>
              fun C : claim82ExactSupport m r S.1 =>
                L S ⟨C.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr C.2.1,
                    by simpa [C.2.2] using hrd⟩⟩) q) ≤
      Probability.eventProb (fun q : claim82AgreementSample m ell t =>
        claim82Disagreement L q) := by
  apply Probability.eventProb_mono
  intro q hExact
  unfold claim82ExactDisagreement at hExact
  unfold claim82Disagreement
  by_contra hNot
  have hAgree : claim82RestrictionAgree L q.1.1 q.1.2.1 q.1.2.2
      (Finset.mem_filter.mp q.2).2.1 (Finset.mem_filter.mp q.2).2.2 :=
    hNot
  apply hExact
  intro C
  have hCmem :
      C.1 ∈ q.1.1.1.powerset.filter (fun C => C.card ≤ d) := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr C.2.1,
        by simpa [C.2.2] using hrd⟩
  have h := hAgree C.1 hCmem
  simpa only using h

/-- Ordered choices from the complement of a forbidden finset.  This is the
sampling fiber used for each paper complement choice `W_i` together with its
distinguished new element `a'_i`. -/
abbrev claim82OrderedAvoiding {m u : ℕ} (p : Finset (Fin m)) : Type :=
  {b : Fin u → Fin m // Function.Injective b ∧ ∀ i, b i ∉ p}

/-- Equal-cardinality forbidden sets have equivalent ordered-avoiding fibers.
The equivalence is induced by the finite permutation action on
`Fin m`; it is the symmetry step needed before counting the paper coupling's
dependent sampling fibers. -/
noncomputable def claim82_orderedAvoiding_equiv_of_card_eq
    {m u : ℕ} {p q : Finset (Fin m)} (hpq : p.card = q.card) :
    claim82OrderedAvoiding (u := u) p ≃ claim82OrderedAvoiding (u := u) q := by
  have hex := Slice.SliceKernel.exists_perm_image_eq_of_card_eq p q hpq
  let σ : Equiv.Perm (Fin m) := Classical.choose hex
  have hσ : p.image σ = q := Classical.choose_spec hex
  let f : claim82OrderedAvoiding (u := u) p → claim82OrderedAvoiding (u := u) q :=
    fun b => ⟨σ ∘ b.1, σ.injective.comp b.2.1, by
      intro i hiQ
      change σ (b.1 i) ∈ q at hiQ
      apply b.2.2 i
      rw [← hσ] at hiQ
      rcases Finset.mem_image.mp hiQ with ⟨x, hxp, hxeq⟩
      have hxb : x = b.1 i := σ.injective hxeq
      simpa [hxb] using hxp⟩
  let g : claim82OrderedAvoiding (u := u) q → claim82OrderedAvoiding (u := u) p :=
    fun b => ⟨σ.symm ∘ b.1, σ.symm.injective.comp b.2.1, by
      intro i hiP
      change σ.symm (b.1 i) ∈ p at hiP
      apply b.2.2 i
      have hImage : σ (σ.symm (b.1 i)) ∈ p.image σ := by
        exact Finset.mem_image.mpr ⟨σ.symm (b.1 i), hiP, rfl⟩
      have hQ : σ (σ.symm (b.1 i)) ∈ q := by
        simpa only [hσ] using hImage
      simpa using hQ⟩
  have hleft : Function.LeftInverse g f := by
    intro b
    apply Subtype.ext
    funext i
    simp [f, g]
  have hright : Function.RightInverse g f := by
    intro b
    apply Subtype.ext
    funext i
    simp [f, g]
  exact Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

/-- Exact count of ordered injective choices avoiding a forbidden finset.
The fiber is the embedding fiber into the complement of the forbidden set;
this is the count used for each dependent complement choice in the paper
coupling. -/
lemma claim82_orderedAvoiding_card
    {m u : ℕ} (p : Finset (Fin m)) :
    Fintype.card (claim82OrderedAvoiding (u := u) p) =
      (m - p.card).descFactorial u := by
  classical
  let c : Finset (Fin m) := (Finset.univ : Finset (Fin m)) \ p
  let e : (Fin u ↪ (↥c)) ≃ claim82OrderedAvoiding (u := u) p :=
    { toFun := fun b =>
        ⟨fun i => (b i).1, ⟨by
          intro i j h
          apply b.injective
          exact Subtype.ext h, by
          intro i
          exact (Finset.mem_sdiff.mp (b i).2).2⟩⟩
      invFun := fun b =>
        { toFun := fun i =>
            ⟨b.1 i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, b.2.2 i⟩⟩
          inj' := by
            intro i j h
            apply b.2.1
            exact congrArg Subtype.val h }
      left_inv := by
        intro b
        exact Function.Embedding.ext (fun i => rfl)
      right_inv := by
        intro b
        apply Subtype.ext
        funext i
        rfl }
  rw [← Fintype.card_congr e]
  rw [Fintype.card_embedding_eq]
  simp [c]

/-- The paper's stage-`i` forbidden set: earlier primed heads together with
future original heads. -/
def claim82CouplingForbidden
    {m t j : ℕ} (hjt : j ≤ t)
    (a : Fin (t + 1) → Fin m) (ap : Fin (j + 1) → Fin m)
    (i : Fin (j + 1)) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin i)).image
      (fun h => ap (Fin.castLE i.isLt.le h)) ∪
    (Finset.univ : Finset (Fin (t - i.val))).image
      (fun k => a ⟨i.val + 1 + k.val, by omega⟩)

/-- Under the recursive avoidance condition, every stage forbidden set has
exactly `t` elements.  This is the disjointness/cardinality input for the
ordered choice `(a'_i,W_i)`. -/
lemma claim82_couplingForbidden_card
    {m t j : ℕ} (hjt : j ≤ t)
    (a : Fin (t + 1) → Fin m) (ap : Fin (j + 1) → Fin m)
    (ha : Function.Injective a) (hap : Function.Injective ap)
    (hcross : ∀ {h : Fin (j + 1)} {k : Fin (t + 1)},
      h.val < k.val → ap h ≠ a k) :
    ∀ i : Fin (j + 1), (claim82CouplingForbidden hjt a ap i).card = t := by
  intro i
  let prev : Finset (Fin m) :=
    (Finset.univ : Finset (Fin i)).image
      (fun h => ap (Fin.castLE i.isLt.le h))
  let future : Finset (Fin m) :=
    (Finset.univ : Finset (Fin (t - i.val))).image
      (fun k => a ⟨i.val + 1 + k.val, by omega⟩)
  have hprev : prev.card = i.val := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      apply Fin.ext
      simpa using congrArg Fin.val (hap hxy)
  have hfuture : future.card = t - i.val := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      apply Fin.ext
      have hidx := ha hxy
      simpa using congrArg Fin.val hidx
  have hdisj : Disjoint prev future := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxprev hxfuture
    rcases Finset.mem_image.mp hxprev with ⟨h, _, rfl⟩
    rcases Finset.mem_image.mp hxfuture with ⟨k, _, heq⟩
    apply hcross (h := Fin.castLE i.isLt.le h)
      (k := ⟨i.val + 1 + k.val, by omega⟩)
    · dsimp
      omega
    · exact heq.symm
  change (prev ∪ future).card = t
  rw [Finset.card_union_of_disjoint hdisj, hprev, hfuture]
  omega

/-- The distinguished head of a stage tuple `(a'_i,W_i)`. -/
def claim82CouplingHead
    {m ell t j : ℕ} (htell : t < ell)
    (b : Fin (j + 1) → Fin (ell - t) → Fin m) (i : Fin (j + 1)) : Fin m :=
  b i ⟨0, Nat.sub_pos_of_lt htell⟩

/-- Raw data for the paper's successive-common-set coupling. -/
structure claim82CouplingRawState (m ell t j : ℕ) where
  a : Fin (t + 1) → Fin m
  b : Fin (j + 1) → Fin (ell - t) → Fin m
  w : Fin (ell - t - 1) → Fin m

/-- Valid finite states in the paper coupling: `a` is the original ordered
sample, `b i` is `(a'_i,W_i)`, and `w` is `W_{-1}`.  The predicates are the
sequential sampling constraints themselves. -/
def claim82CouplingState
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t) : Type :=
  {x : claim82CouplingRawState m ell t j //
    Function.Injective x.a ∧
    (∀ i, Function.Injective (x.b i)) ∧
    (∀ i q,
      x.b i q ∉
        claim82CouplingForbidden hjt x.a
          (claim82CouplingHead htell x.b) i) ∧
    Function.Injective (claim82CouplingHead htell x.b) ∧
    Function.Injective x.w ∧
    (∀ q, x.w q ∉ Finset.univ.image x.a)}

/-- The explicit successive coupling has at least one valid state whenever
there are enough ambient points.  The coordinates use the initial segment
for the original tuple, the stage index for each primed head, and a disjoint
high segment for the remaining ordered choices. -/
lemma claim82_couplingState_nonempty
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (hellm : ell ≤ m) :
    Nonempty (claim82CouplingState (m := m) htell hjt) := by
  let L := ell - t
  let a : Fin (t + 1) → Fin m := fun k => ⟨k.val, by omega⟩
  let b : Fin (j + 1) → Fin L → Fin m := fun i q =>
    if hq : q.val = 0 then ⟨i.val, by omega⟩ else ⟨t + q.val, by omega⟩
  let w : Fin (L - 1) → Fin m := fun q => ⟨t + 1 + q.val, by omega⟩
  have ha : Function.Injective a := by
    intro x y hxy
    apply Fin.ext
    simpa [a] using congrArg Fin.val hxy
  have hb : ∀ i : Fin (j + 1), Function.Injective (b i) := by
    intro i x y hxy
    by_cases hx : x.val = 0
    · by_cases hy : y.val = 0
      · apply Fin.ext
        omega
      · simp [b, hx, hy] at hxy
        omega
    · by_cases hy : y.val = 0
      · simp [b, hx, hy] at hxy
        omega
      · apply Fin.ext
        simp [b, hx, hy] at hxy
        omega
  have hhead : ∀ i : Fin (j + 1),
      claim82CouplingHead htell b i = ⟨i.val, by omega⟩ := by
    intro i
    simp [claim82CouplingHead, b]
  have hhead_inj : Function.Injective (claim82CouplingHead htell b) := by
    intro i i' h
    apply Fin.ext
    have h' := congrArg Fin.val h
    simp only [hhead] at h'
    exact h'
  have havoid : ∀ (i : Fin (j + 1)) (q : Fin L),
      b i q ∉ claim82CouplingForbidden hjt a
        (claim82CouplingHead htell b) i := by
    intro i q hmem
    rcases Finset.mem_union.mp hmem with hprev | hfuture
    · rcases Finset.mem_image.mp hprev with ⟨h, _, heq⟩
      have hlt : h.val < i.val := h.isLt
      have heq' := congrArg Fin.val heq
      rw [hhead (Fin.castLE i.isLt.le h)] at heq'
      by_cases hq : q.val = 0
      · simp [b, hq] at heq'
        omega
      · simp [b, hq] at heq'
        omega
    · rcases Finset.mem_image.mp hfuture with ⟨k, _, heq⟩
      have hk : k.val < t - i.val := k.isLt
      have hval := congrArg Fin.val heq
      by_cases hq : q.val = 0
      · simp [a, b, hq] at hval
        omega
      · simp [a, b, hq] at hval
        omega
  have hw : Function.Injective w := by
    intro x y hxy
    apply Fin.ext
    simpa [w] using congrArg Fin.val hxy
  have hwavoid : ∀ q : Fin (L - 1),
      w q ∉ Finset.univ.image a := by
    intro q hmem
    rcases Finset.mem_image.mp hmem with ⟨k, _, heq⟩
    have hval := congrArg Fin.val heq
    simp [a, w] at hval
    omega
  refine ⟨⟨{ a := a, b := b, w := w }, ?_⟩⟩
  exact ⟨ha, hb, havoid, hhead_inj, hw, hwavoid⟩

/-- The initial carrier `S_{-1}` in the successive coupling. -/
def claim82CouplingInitialCarrier
    {m ell t j : ℕ} (x : claim82CouplingRawState m ell t j) : Finset (Fin m) :=
  Finset.univ.image x.a ∪ Finset.univ.image x.w

/-- The common carrier `T_i` in the successive coupling. -/
def claim82CouplingCommonCarrier
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingRawState m ell t j) (i : Fin (j + 1)) : Finset (Fin m) :=
  claim82CouplingForbidden hjt x.a (claim82CouplingHead htell x.b) i

/-- The stage carrier `S_i`, formed from its common carrier and its ordered
complement tuple `(a'_i,W_i)`. -/
def claim82CouplingStageCarrier
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingRawState m ell t j) (i : Fin (j + 1)) : Finset (Fin m) :=
  claim82CouplingCommonCarrier htell hjt x i ∪ Finset.univ.image (x.b i)

/-- The terminal carrier `R` in the successive coupling. -/
def claim82CouplingTerminalCarrier
    {m t j : ℕ} (hjt : j ≤ t) (a : Fin (t + 1) → Fin m) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin (t - j))).image
    (fun k => a ⟨j + 1 + k.val, by omega⟩)

/-- Each stage head avoids every future original head, as required by the
recursive choice rule in the paper. -/
lemma claim82_couplingState_head_future_avoid
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) :
    ∀ {h : Fin (j + 1)} {k : Fin (t + 1)},
      h.val < k.val →
        claim82CouplingHead htell x.1.b h ≠ x.1.a k := by
  intro h k hhk heq
  apply x.2.2.2.1 h ⟨0, Nat.sub_pos_of_lt htell⟩
  have hmem :
      x.1.a k ∈
        claim82CouplingForbidden hjt x.1.a
          (claim82CouplingHead htell x.1.b) h := by
    refine Finset.mem_union.mpr (Or.inr ?_)
    refine Finset.mem_image.mpr
      ⟨⟨k.val - (h.val + 1), by omega⟩, Finset.mem_univ _, ?_⟩
    apply congrArg x.1.a
    apply Fin.ext
    dsimp
    omega
  change claim82CouplingHead htell x.1.b h ∈
    claim82CouplingForbidden hjt x.1.a
      (claim82CouplingHead htell x.1.b) h
  rw [heq]
  exact hmem

/-- The initial carrier `S_{-1}` has the paper's size `ell`. -/
lemma claim82_couplingInitialCarrier_card
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) :
    (claim82CouplingInitialCarrier (m := m) x.1).card = ell := by
  have haCard : (Finset.univ.image x.1.a).card = t + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · exact x.2.1
  have hwCard : (Finset.univ.image x.1.w).card = ell - t - 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · exact x.2.2.2.2.2.1
  have hdisj : Disjoint (Finset.univ.image x.1.a) (Finset.univ.image x.1.w) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hza hzw
    rcases Finset.mem_image.mp hza with ⟨i, _, hi⟩
    rcases Finset.mem_image.mp hzw with ⟨q, _, hq⟩
    apply x.2.2.2.2.2.2 q
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.trans hq.symm⟩
  change (Finset.univ.image x.1.a ∪ Finset.univ.image x.1.w).card = ell
  rw [Finset.card_union_of_disjoint hdisj, haCard, hwCard]
  omega

/-- Every stage carrier `S_i` has size `ell`. -/
lemma claim82_couplingStageCarrier_card
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) (i : Fin (j + 1)) :
    (claim82CouplingStageCarrier (m := m) htell hjt x.1 i).card = ell := by
  have hT :
      (claim82CouplingCommonCarrier (m := m) htell hjt x.1 i).card = t := by
    exact claim82_couplingForbidden_card hjt x.1.a
      (claim82CouplingHead htell x.1.b) x.2.1
      x.2.2.2.2.1
      (claim82_couplingState_head_future_avoid htell hjt x)
      i
  have hbCard : (Finset.univ.image (x.1.b i)).card = ell - t := by
    rw [Finset.card_image_of_injective]
    · simp
    · exact x.2.2.1 i
  have hdisj :
      Disjoint (claim82CouplingCommonCarrier (m := m) htell hjt x.1 i)
        (Finset.univ.image (x.1.b i)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzt hzb
    rcases Finset.mem_image.mp hzb with ⟨q, _, hq⟩
    apply (x.2.2.2.1 i q)
    have hmem :
        x.1.b i q ∈ claim82CouplingForbidden hjt x.1.a
          (claim82CouplingHead htell x.1.b) i := by
      rw [hq]
      simpa [claim82CouplingCommonCarrier] using hzt
    exact hmem
  change
    (claim82CouplingCommonCarrier (m := m) htell hjt x.1 i ∪
      Finset.univ.image (x.1.b i)).card = ell
  rw [Finset.card_union_of_disjoint hdisj, hT, hbCard]
  omega

/-- The terminal future-original carrier has the paper's size `t-j`. -/
lemma claim82_couplingTerminalCarrier_card
    {m t j : ℕ} (hjt : j ≤ t) (a : Fin (t + 1) → Fin m)
    (ha : Function.Injective a) :
    (claim82CouplingTerminalCarrier (m := m) hjt a).card = t - j := by
  change
    (Finset.univ.image
      (fun k : Fin (t - j) => a ⟨j + 1 + k.val, by omega⟩)).card = t - j
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    apply Fin.ext
    have hidx := ha hxy
    simpa using congrArg Fin.val hidx

/-- The common carrier `T_i` has the paper's size `t`. -/
lemma claim82_couplingCommonCarrier_card
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) (i : Fin (j + 1)) :
    (claim82CouplingCommonCarrier (m := m) htell hjt x.1 i).card = t := by
  exact claim82_couplingForbidden_card hjt x.1.a
    (claim82CouplingHead htell x.1.b) x.2.1
    x.2.2.2.2.1
    (claim82_couplingState_head_future_avoid htell hjt x)
    i

/-- The common carrier lifted to the paper's `claim82Carrier` type. -/
def claim82CouplingCommonSlice
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) (i : Fin (j + 1)) :
    claim82Carrier m t :=
  ⟨claim82CouplingCommonCarrier htell hjt x.1 i, by
    unfold claim82Carrier
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, claim82_couplingCommonCarrier_card htell hjt x i⟩⟩

/-- The initial carrier lifted to the paper's `claim82Carrier` type. -/
def claim82CouplingInitialSlice
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) :
    claim82Carrier m ell :=
  ⟨claim82CouplingInitialCarrier x.1, by
    unfold claim82Carrier
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, claim82_couplingInitialCarrier_card htell hjt x⟩⟩

/-- A stage carrier lifted to the paper's `claim82Carrier` type. -/
def claim82CouplingStageSlice
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) (i : Fin (j + 1)) :
    claim82Carrier m ell :=
  ⟨claim82CouplingStageCarrier htell hjt x.1 i, by
    unfold claim82Carrier
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, claim82_couplingStageCarrier_card htell hjt x i⟩⟩

/-- The terminal carrier lifted to the paper's `claim82Carrier` type. -/
def claim82CouplingTerminalSlice
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) :
    claim82Carrier m (t - j) :=
  ⟨claim82CouplingTerminalCarrier hjt x.1.a, by
    unfold claim82Carrier
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,
        claim82_couplingTerminalCarrier_card hjt x.1.a x.2.1⟩⟩

/-- The carrier immediately preceding `T_i`: `S_{-1}` for `i=0`, and
`S_{i-1}` thereafter. -/
def claim82CouplingPreviousRawCarrier
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) (i : Fin (j + 1)) :
    Finset (Fin m) :=
  i.cases
    (claim82CouplingInitialCarrier x.1)
    (fun h => claim82CouplingStageCarrier htell hjt x.1 ⟨h.val, by omega⟩)

/-- The full carrier sequence `S_{-1},S_0,…,S_j`. -/
def claim82CouplingFullRawCarrier
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) (i : Fin (j + 2)) :
    Finset (Fin m) :=
  i.cases
    (claim82CouplingInitialCarrier x.1)
    (fun h => claim82CouplingStageCarrier htell hjt x.1 h)

/-- The predecessor carrier has size `ell` in every position. -/
lemma claim82_couplingPreviousRawCarrier_card
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) (i : Fin (j + 1)) :
    (claim82CouplingPreviousRawCarrier htell hjt x i).card = ell := by
  refine Fin.cases ?_ ?_ i
  · exact claim82_couplingInitialCarrier_card htell hjt x
  · intro h
    exact claim82_couplingStageCarrier_card htell hjt x
      ⟨h.val, by omega⟩

/-- Every common carrier `T_i` is contained in its predecessor carrier. -/
lemma claim82_couplingCommonCarrier_subset_previous
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) (i : Fin (j + 1)) :
    claim82CouplingCommonCarrier (m := m) htell hjt x.1 i ⊆
      claim82CouplingPreviousRawCarrier htell hjt x i := by
  refine Fin.cases ?_ ?_ i
  · intro z hz
    rcases Finset.mem_union.mp hz with hzprev | hzfuture
    · simp at hzprev
    · rcases Finset.mem_image.mp hzfuture with ⟨k, _, hzk⟩
      refine Finset.mem_union.mpr (Or.inl ?_)
      refine Finset.mem_image.mpr
        ⟨⟨1 + k.val, by omega⟩, Finset.mem_univ _, ?_⟩
      exact hzk
  · intro h
    let pred : Fin (j + 1) := ⟨h.val, by omega⟩
    change claim82CouplingCommonCarrier (m := m) htell hjt x.1 (Fin.succ h) ⊆
      claim82CouplingStageCarrier (m := m) htell hjt x.1 pred
    intro z hz
    rcases Finset.mem_union.mp hz with hzprev | hzfuture
    · rcases Finset.mem_image.mp hzprev with ⟨u, _, huz⟩
      by_cases hu : u.val < h.val
      · refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_image.mpr
          ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
        exact huz
      · have huLt : u.val < h.val + 1 := u.isLt
        have huEq : u.val = h.val := by omega
        refine Finset.mem_union.mpr (Or.inr ?_)
        refine Finset.mem_image.mpr
          ⟨⟨0, Nat.sub_pos_of_lt htell⟩, Finset.mem_univ _, ?_⟩
        have hhead :
            claim82CouplingHead htell x.1.b pred =
              claim82CouplingHead htell x.1.b
                (Fin.castLE (Fin.succ h).isLt.le u) := by
          apply congrArg (claim82CouplingHead htell x.1.b)
          apply Fin.ext
          dsimp [pred]
          omega
        change claim82CouplingHead htell x.1.b pred = z
        exact hhead.trans huz
    · rcases Finset.mem_image.mp hzfuture with ⟨k, _, hzk⟩
      have hk : k.val < t - (h.val + 1) := k.isLt
      refine Finset.mem_union.mpr (Or.inl ?_)
      refine Finset.mem_union.mpr (Or.inr ?_)
      refine Finset.mem_image.mpr
        ⟨⟨k.val + 1, by dsimp [pred]; omega⟩, Finset.mem_univ _, ?_⟩
      rw [← hzk]
      apply congrArg x.1.a
      apply Fin.ext
      dsimp [pred]
      omega

/-- The predecessor carrier lifted to the paper's slice type. -/
def claim82CouplingPreviousSlice
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) (i : Fin (j + 1)) :
    claim82Carrier m ell :=
  ⟨claim82CouplingPreviousRawCarrier htell hjt x i, by
    unfold claim82Carrier
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, claim82_couplingPreviousRawCarrier_card htell hjt x i⟩⟩

/-- The full carrier sequence lifted to the paper's slice type. -/
def claim82CouplingFullSlice
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) (i : Fin (j + 2)) :
    claim82Carrier m ell := by
  let s := claim82CouplingFullRawCarrier htell hjt x i
  have hs : s.card = ell := by
    dsimp [s, claim82CouplingFullRawCarrier]
    refine Fin.cases ?_ ?_ i
    · exact claim82_couplingInitialCarrier_card htell hjt x
    · intro h
      exact claim82_couplingStageCarrier_card htell hjt x h
  exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩

/-- For `i>0`, the common carrier `T_i` is contained in the preceding
stage carrier: the only new previous head is the preceding stage's head. -/
lemma claim82_couplingCommonCarrier_succ_subset_prevStage
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt)
    (i : Fin (j + 1)) (hi : 0 < i.val) :
    claim82CouplingCommonCarrier (m := m) htell hjt x.1 i ⊆
      claim82CouplingStageCarrier (m := m) htell hjt x.1
        ⟨i.val - 1, by omega⟩ := by
  let pred : Fin (j + 1) := ⟨i.val - 1, by omega⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hzprev | hzfuture
  · rcases Finset.mem_image.mp hzprev with ⟨h, _, hzh⟩
    by_cases hh : h.val < i.val - 1
    · refine Finset.mem_union.mpr (Or.inl ?_)
      refine Finset.mem_union.mpr (Or.inl ?_)
      refine Finset.mem_image.mpr
        ⟨⟨h.val, by omega⟩, Finset.mem_univ _, ?_⟩
      exact hzh
    · have hEq : h.val = i.val - 1 := by omega
      refine Finset.mem_union.mpr (Or.inr ?_)
      refine Finset.mem_image.mpr
        ⟨⟨0, Nat.sub_pos_of_lt htell⟩, Finset.mem_univ _, ?_⟩
      have hhead :
          claim82CouplingHead htell x.1.b pred =
            claim82CouplingHead htell x.1.b
              (Fin.castLE i.isLt.le h) := by
        apply congrArg (claim82CouplingHead htell x.1.b)
        apply Fin.ext
        dsimp [pred]
        omega
      change claim82CouplingHead htell x.1.b pred = z
      exact hhead.trans hzh
  · rcases Finset.mem_image.mp hzfuture with ⟨k, _, hzk⟩
    refine Finset.mem_union.mpr (Or.inl ?_)
    refine Finset.mem_union.mpr (Or.inr ?_)
    refine Finset.mem_image.mpr
      ⟨⟨i.val + 1 + k.val - (pred.val + 1), by dsimp [pred]; omega⟩,
        Finset.mem_univ _, ?_⟩
    rw [← hzk]
    apply congrArg x.1.a
    apply Fin.ext
    dsimp [pred]
    omega

/-- The first common carrier `T_0` lies in the initial carrier `S_{-1}`. -/
lemma claim82_couplingCommonCarrier_zero_subset_initial
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) :
    claim82CouplingCommonCarrier (m := m) htell hjt x.1 ⟨0, by omega⟩ ⊆
      claim82CouplingInitialCarrier (m := m) x.1 := by
  intro z hz
  rcases Finset.mem_union.mp hz with hzprev | hzfuture
  · simp at hzprev
  · rcases Finset.mem_image.mp hzfuture with ⟨k, _, hzk⟩
    refine Finset.mem_union.mpr (Or.inl ?_)
    refine Finset.mem_image.mpr
      ⟨⟨1 + k.val, by omega⟩, Finset.mem_univ _, ?_⟩
    exact hzk

/-- The terminal carrier `R` lies in the initial carrier `S_{-1}`. -/
lemma claim82_couplingTerminalCarrier_subset_initial
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) :
    claim82CouplingTerminalCarrier (m := m) hjt x.1.a ⊆
      claim82CouplingInitialCarrier (m := m) x.1 := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨k, _, hzk⟩
  refine Finset.mem_union.mpr (Or.inl ?_)
  refine Finset.mem_image.mpr
    ⟨⟨j + 1 + k.val, by omega⟩, Finset.mem_univ _, ?_⟩
  exact hzk

/-- The terminal carrier `R` lies in every stage carrier `S_i`. -/
lemma claim82_couplingTerminalCarrier_subset_stage
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt)
    (i : Fin (j + 1)) :
    claim82CouplingTerminalCarrier (m := m) hjt x.1.a ⊆
      claim82CouplingStageCarrier (m := m) htell hjt x.1 i := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨k, _, hzk⟩
  refine Finset.mem_union.mpr (Or.inl ?_)
  refine Finset.mem_union.mpr (Or.inr ?_)
  refine Finset.mem_image.mpr
    ⟨⟨j + 1 + k.val - (i.val + 1), by omega⟩, Finset.mem_univ _, ?_⟩
  rw [← hzk]
  apply congrArg x.1.a
  apply Fin.ext
  dsimp
  omega

/-- The adjacent target sample induced by a valid coupling state. -/
def claim82CouplingTargetSample
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) (i : Fin (j + 1)) :
    claim82AgreementSample m ell t := by
  let common := claim82CouplingCommonSlice htell hjt x i
  let prev := claim82CouplingPreviousSlice htell hjt x i
  let stage := claim82CouplingStageSlice htell hjt x i
  refine ⟨(common, prev, stage), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change
    claim82CouplingCommonCarrier htell hjt x.1 i ⊆
        claim82CouplingPreviousRawCarrier htell hjt x i ∧
      claim82CouplingCommonCarrier htell hjt x.1 i ⊆
        claim82CouplingStageCarrier htell hjt x.1 i
  exact ⟨claim82_couplingCommonCarrier_subset_previous htell hjt x i, by
    intro z hz
    exact Finset.mem_union.mpr (Or.inl hz)⟩

/-- The terminal source sample induced by a valid coupling state. -/
def claim82CouplingSourceSample
    {m ell t j : ℕ} (htell : t < ell) (hjt : j ≤ t)
    (x : claim82CouplingState (m := m) htell hjt) :
    claim82AgreementSample m ell (t - j) := by
  let terminal := claim82CouplingTerminalSlice htell hjt x
  let initial := claim82CouplingInitialSlice htell hjt x
  let stage := claim82CouplingStageSlice htell hjt x (Fin.last j)
  refine ⟨(terminal, initial, stage), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change
    claim82CouplingTerminalCarrier hjt x.1.a ⊆
        claim82CouplingInitialCarrier x.1 ∧
      claim82CouplingTerminalCarrier hjt x.1.a ⊆
        claim82CouplingStageCarrier htell hjt x.1 (Fin.last j)
  exact ⟨claim82_couplingTerminalCarrier_subset_initial htell hjt x,
    claim82_couplingTerminalCarrier_subset_stage htell hjt x (Fin.last j)⟩

/-- The raw data of the one-step coupling: a source triple `(R, U, V)` with `|R| = s - 1`, two
points `x`, `y`, and a bridge carrier `W`. The source triple is sampled first and the bridge
carrier is then chosen to contain `R` and the two exposed new elements. -/
structure claim82OneStepRawState (m ell s : ℕ) where
  source : claim82AgreementSample m ell (s - 1)
  x : Fin m
  y : Fin m
  bridge : claim82Carrier m ell

/-- Valid states of the one-step coupling: for the source triple `(R, U, V)`, the points satisfy
`x ∈ U \ R` and `y ∈ V \ R`, and the bridge `W` contains `R ∪ {x, y}`. -/
def claim82OneStepState
    {m ell s : ℕ} : Type :=
  {z : claim82OneStepRawState m ell s //
    z.x ∈ z.source.1.2.1.1 \ z.source.1.1.1 ∧
      z.y ∈ z.source.1.2.2.1 \ z.source.1.1.1 ∧
      z.source.1.1.1 ∪ {z.x, z.y} ⊆ z.bridge.1}

noncomputable instance claim82OneStepState.instFintype
    {m ell s : ℕ} :
    Fintype (claim82OneStepState (m := m) (ell := ell) (s := s)) := by
  let e :
      (claim82AgreementSample m ell (s - 1) ×
        (Fin m × (Fin m × claim82Carrier m ell))) ≃
        claim82OneStepRawState m ell s :=
    { toFun := fun z =>
        { source := z.1, x := z.2.1, y := z.2.2.1, bridge := z.2.2.2 }
      invFun := fun z => ⟨z.source, ⟨z.x, ⟨z.y, z.bridge⟩⟩⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; cases z; rfl }
  letI : Fintype (claim82OneStepRawState m ell s) := Fintype.ofEquiv _ e
  classical
  exact Fintype.subtype
    ((Finset.univ : Finset (claim82OneStepRawState m ell s)).filter (fun z =>
      z.x ∈ z.source.1.2.1.1 \ z.source.1.1.1 ∧
        z.y ∈ z.source.1.2.2.1 \ z.source.1.1.1 ∧
        z.source.1.1.1 ∪ {z.x, z.y} ⊆ z.bridge.1))
    (by intro z; simp)

/-- The left target sample `(R ∪ {x}, U, W)` of a one-step coupling state. -/
def claim82OneStepTargetLeft
    {m ell s : ℕ} (hs : 0 < s)
    (z : claim82OneStepState (m := m) (ell := ell) (s := s)) :
    claim82AgreementSample m ell s := by
  let q := z.1.source
  let R := q.1.1.1
  let U := q.1.2.1
  let W := z.1.bridge
  let Traw := R ∪ {z.1.x}
  have hRcard : R.card = s - 1 :=
    (Finset.mem_powersetCard.mp q.1.1.2).2
  have hxR : z.1.x ∉ R := (Finset.mem_sdiff.mp z.2.1).2
  have hdisj : Disjoint R {z.1.x} :=
    Finset.disjoint_singleton_right.mpr hxR
  have hTcard : Traw.card = s := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  let T : claim82Carrier m s :=
    ⟨Traw, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩
  have hRT : R ⊆ Traw := Finset.subset_union_left
  have hUT : Traw ⊆ U.1 := by
    intro a ha
    rcases Finset.mem_union.mp ha with haR | hax
    · exact (Finset.mem_filter.mp q.2).2.1 haR
    · have hax' : a = z.1.x := by simpa using hax
      simpa [hax'] using (Finset.mem_sdiff.mp z.2.1).1
  have hWT : Traw ⊆ W.1 := by
    intro a ha
    rcases Finset.mem_union.mp ha with haR | hax
    · exact z.2.2.2 (Finset.mem_union_left _ haR)
    · have hax' : a = z.1.x := by simpa using hax
      exact z.2.2.2 (Finset.mem_union_right _ (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl hax'))
  refine ⟨(T, U, W), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact ⟨hUT, hWT⟩

/-- The right target sample `(R ∪ {y}, W, V)` of a one-step coupling state. -/
def claim82OneStepTargetRight
    {m ell s : ℕ} (hs : 0 < s)
    (z : claim82OneStepState (m := m) (ell := ell) (s := s)) :
    claim82AgreementSample m ell s := by
  let q := z.1.source
  let R := q.1.1.1
  let V := q.1.2.2
  let W := z.1.bridge
  let Traw := R ∪ {z.1.y}
  have hRcard : R.card = s - 1 :=
    (Finset.mem_powersetCard.mp q.1.1.2).2
  have hyR : z.1.y ∉ R := (Finset.mem_sdiff.mp z.2.2.1).2
  have hdisj : Disjoint R {z.1.y} :=
    Finset.disjoint_singleton_right.mpr hyR
  have hTcard : Traw.card = s := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  let T : claim82Carrier m s :=
    ⟨Traw, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩
  have hRT : R ⊆ Traw := Finset.subset_union_left
  have hWT : Traw ⊆ W.1 := by
    intro a ha
    rcases Finset.mem_union.mp ha with haR | hay
    · exact z.2.2.2 (Finset.mem_union_left _ haR)
    · exact z.2.2.2 (Finset.mem_union_right _ (by simp [hay]))
  have hVT : Traw ⊆ V.1 := by
    intro a ha
    rcases Finset.mem_union.mp ha with haR | hay
    · exact (Finset.mem_filter.mp q.2).2.2 haR
    · have hay' : a = z.1.y := by simpa using hay
      simpa [hay'] using (Finset.mem_sdiff.mp z.2.2.1).1
  refine ⟨(T, W, V), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact ⟨hWT, hVT⟩

/-- The choices of the new point `x ∈ U \ R` for a source triple `(R, U, V)` of the one-step
coupling. -/
abbrev claim82OneStepXChoice
    {m ell s : ℕ} (q : claim82AgreementSample m ell (s - 1)) : Type :=
  {x : Fin m // x ∈ q.1.2.1.1 \ q.1.1.1}

/-- The choices of the new point `y ∈ V \ R` for a source triple `(R, U, V)` of the one-step
coupling. -/
abbrev claim82OneStepYChoice
    {m ell s : ℕ} (q : claim82AgreementSample m ell (s - 1)) : Type :=
  {y : Fin m // y ∈ q.1.2.2.1 \ q.1.1.1}

lemma claim82_oneStep_xChoice_card
    {m ell s : ℕ} (hs : 0 < s) (hsell : s ≤ ell)
    (q : claim82AgreementSample m ell (s - 1)) :
    Fintype.card (claim82OneStepXChoice q) = ell - s + 1 := by
  have hUcard : q.1.2.1.1.card = ell :=
    (Finset.mem_powersetCard.mp q.1.2.1.2).2
  have hRcard : q.1.1.1.card = s - 1 :=
    (Finset.mem_powersetCard.mp q.1.1.2).2
  have hs1 : 1 ≤ s := by omega
  have hsub : s - 1 + 1 = s := Nat.sub_add_cancel hs1
  have hRU : q.1.1.1 ⊆ q.1.2.1.1 :=
    (Finset.mem_filter.mp q.2).2.1
  change Fintype.card (↥(q.1.2.1.1 \ q.1.1.1)) = _
  rw [Fintype.card_coe, Finset.card_sdiff_of_subset hRU, hUcard, hRcard]
  omega

lemma claim82_oneStep_yChoice_card
    {m ell s : ℕ} (hs : 0 < s) (hsell : s ≤ ell)
    (q : claim82AgreementSample m ell (s - 1)) :
    Fintype.card (claim82OneStepYChoice q) = ell - s + 1 := by
  have hVcard : q.1.2.2.1.card = ell :=
    (Finset.mem_powersetCard.mp q.1.2.2.2).2
  have hRcard : q.1.1.1.card = s - 1 :=
    (Finset.mem_powersetCard.mp q.1.1.2).2
  have hs1 : 1 ≤ s := by omega
  have hsub : s - 1 + 1 = s := Nat.sub_add_cancel hs1
  have hRV : q.1.1.1 ⊆ q.1.2.2.1 :=
    (Finset.mem_filter.mp q.2).2.2
  change Fintype.card (↥(q.1.2.2.1 \ q.1.1.1)) = _
  rw [Fintype.card_coe, Finset.card_sdiff_of_subset hRV, hVcard, hRcard]
  omega

/-- The bridge carriers `W ⊇ R ∪ {x, y}` for a source triple and chosen new points `x`, `y`. -/
abbrev claim82OneStepBridgeChoice
    {m ell s : ℕ} (q : claim82AgreementSample m ell (s - 1))
    (x : claim82OneStepXChoice q) (y : claim82OneStepYChoice q) : Type :=
  {W : claim82Carrier m ell // q.1.1.1 ∪ {x.1, y.1} ⊆ W.1}

lemma claim82_carrierContaining_subtype_card
    {m ell : ℕ} (A : Finset (Fin m)) (hA : A.card ≤ ell) :
    Fintype.card {S : claim82Carrier m ell // A ⊆ S.1} =
      Nat.choose (m - A.card) (ell - A.card) := by
  classical
  let raw : Type := (claim82Carrier m ell).filter (fun S => A ⊆ S)
  let : Fintype raw :=
    Fintype.subtype
      ((claim82Carrier m ell).filter (fun S => A ⊆ S))
      (fun x => by simp)
  let f : {S : claim82Carrier m ell // A ⊆ S.1} → raw :=
    fun S => ⟨S.1.1, Finset.mem_filter.mpr ⟨S.1.2, S.2⟩⟩
  let g : raw → {S : claim82Carrier m ell // A ⊆ S.1} :=
    fun S =>
      ⟨⟨S.1, (Finset.mem_filter.mp S.2).1⟩,
        (Finset.mem_filter.mp S.2).2⟩
  have hleft : Function.LeftInverse g f := by
    intro S
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have hright : Function.RightInverse g f := by
    intro S
    apply Subtype.ext
    rfl
  have he : {S : claim82Carrier m ell // A ⊆ S.1} ≃ raw :=
    Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
  rw [Fintype.card_congr he]
  unfold raw
  rw [Fintype.card_coe]
  exact claim82_carrierContaining_card hA

lemma claim82_oneStep_bridgeChoice_card
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell)
    (q : claim82AgreementSample m ell (s - 1))
    (x : claim82OneStepXChoice q) (y : claim82OneStepYChoice q) :
    Fintype.card (claim82OneStepBridgeChoice q x y) =
      Nat.choose (m - (q.1.1.1 ∪ {x.1, y.1}).card)
        (ell - (q.1.1.1 ∪ {x.1, y.1}).card) := by
  have hRcard : q.1.1.1.card = s - 1 :=
    (Finset.mem_powersetCard.mp q.1.1.2).2
  have hpair : ({x.1, y.1} : Finset (Fin m)).card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hA : (q.1.1.1 ∪ {x.1, y.1}).card ≤ ell := by
    calc
      (q.1.1.1 ∪ {x.1, y.1}).card ≤
          q.1.1.1.card + ({x.1, y.1} : Finset (Fin m)).card :=
        Finset.card_union_le _ _
      _ ≤ (s - 1) + 2 := by rw [hRcard]; exact Nat.add_le_add_left hpair _
      _ ≤ ell := by omega
  exact claim82_carrierContaining_subtype_card
    (A := q.1.1.1 ∪ {x.1, y.1}) hA

/-- The `ell`-carriers containing `R`. -/
abbrev claim82OneStepVExtension
    {m ell s : ℕ} (R : claim82Carrier m (s - 1)) : Type :=
  {V : claim82Carrier m ell // R.1 ⊆ V.1}

/-- The points outside `R`. -/
abbrev claim82OneStepOutside
    {m s : ℕ} (R : claim82Carrier m (s - 1)) : Type :=
  {y : Fin m // y ∉ R.1}

/-- The incidence relation `y ∈ V` between `ell`-carriers `V ⊇ R` and points `y ∉ R`. -/
def claim82OneStepIncidence
    {m ell s : ℕ} (R : claim82Carrier m (s - 1)) :
    PCP.IncidenceSampler.Incidence
      (claim82OneStepVExtension (ell := ell) R)
      (claim82OneStepOutside R) where
  contains V y := y.1 ∈ V.1.1

lemma claim82_oneStep_incidence_viewFiber_card
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell)
    (R : claim82Carrier m (s - 1))
    (V : claim82OneStepVExtension (ell := ell) R) :
    Fintype.card
        ((PCP.IncidenceSampler.Incidence.ViewFiber
          (claim82OneStepIncidence (ell := ell) R)) V) = ell - s + 1 := by
  let Vraw : Finset (Fin m) := V.1.1
  let Rraw : Finset (Fin m) := R.1
  let e :
      (PCP.IncidenceSampler.Incidence.ViewFiber
        (claim82OneStepIncidence (ell := ell) R)) V ≃
      {y : Fin m // y ∈ (Vraw \ Rraw)} :=
    { toFun := fun p => ⟨p.1.1, by
        apply Finset.mem_sdiff.mpr
        constructor
        · simpa [claim82OneStepIncidence, Vraw] using p.2
        · exact p.1.2⟩
      invFun := fun y => ⟨⟨y.1, by
          simpa only [Finset.mem_compl] using
            (Finset.mem_sdiff.mp y.2).2⟩, by
          simpa [claim82OneStepIncidence, Vraw] using
            (Finset.mem_sdiff.mp y.2).1⟩
      left_inv := by intro p; apply Subtype.ext; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  have hVcard : Vraw.card = ell := by
    simpa [Vraw] using (Finset.mem_powersetCard.mp V.1.2).2
  have hRcard : Rraw.card = s - 1 := by
    simpa [Rraw] using (Finset.mem_powersetCard.mp R.2).2
  have hsub : Rraw ⊆ Vraw := by simpa [Rraw, Vraw] using V.2
  rw [Finset.card_sdiff_of_subset hsub, hVcard, hRcard]
  omega

lemma claim82_oneStep_incidence_pointFiber_card
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell)
    (R : claim82Carrier m (s - 1))
    (y : claim82OneStepOutside R) :
    Fintype.card
        ((PCP.IncidenceSampler.Incidence.PointFiber
          (claim82OneStepIncidence (ell := ell) R)) y) =
      Nat.choose (m - s) (ell - s) := by
  let e :
      (PCP.IncidenceSampler.Incidence.PointFiber
        (claim82OneStepIncidence (ell := ell) R)) y ≃
      {V : claim82Carrier m ell // R.1 ∪ {y.1} ⊆ V.1} :=
    { toFun := fun p => ⟨p.1.1, by
        intro z hz
        rcases Finset.mem_union.mp hz with hzR | hzy
        · exact p.1.2 hzR
        · have hzy' : z = y.1 := by simpa using hzy
          subst z
          simpa [claim82OneStepIncidence] using p.2⟩
      invFun := fun T =>
        let Vext : claim82OneStepVExtension (ell := ell) R :=
          ⟨T.1, by
            intro z hz
            exact T.2 (Finset.mem_union_left _ hz)⟩
        ⟨Vext, by
          simpa [claim82OneStepIncidence] using
            T.2 (Finset.mem_union_right _ (by simp))⟩
      left_inv := by intro p; apply Subtype.ext; rfl
      right_inv := by intro T; apply Subtype.ext; rfl }
  rw [Fintype.card_congr e]
  have hRcard : R.1.card = s - 1 :=
    (Finset.mem_powersetCard.mp R.2).2
  have hyR : y.1 ∉ R.1 := y.2
  have hAcard : (R.1 ∪ {y.1}).card = s := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_singleton_right.mpr hyR), Finset.card_singleton, hRcard]
    omega
  have hA : (R.1 ∪ {y.1}).card ≤ ell := by omega
  have hcard := claim82_carrierContaining_subtype_card
    (A := R.1 ∪ {y.1}) hA
  have hAcard' : (insert y.1 R.1).card = s := by
    rw [Finset.card_insert_of_notMem hyR, hRcard]
    omega
  simpa [hAcard'] using hcard

lemma claim82_oneStep_vExtension_card
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell) (hellm : ell ≤ m)
    (R : claim82Carrier m (s - 1)) :
    Fintype.card (claim82OneStepVExtension (ell := ell) R) =
      Nat.choose (m - s + 1) (ell - s + 1) := by
  have hRcard : R.1.card = s - 1 :=
    (Finset.mem_powersetCard.mp R.2).2
  have hR : R.1.card ≤ ell := by
    omega
  have hcard := claim82_carrierContaining_subtype_card (A := R.1) hR
  rw [hRcard] at hcard
  have hRle : R.1.card ≤ m := by
    calc
      R.1.card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_card (Finset.subset_univ R.1)
      _ = m := by simp
  have hsle : s - 1 ≤ m := by
    rw [← hRcard]
    exact hRle
  have hm : m - (s - 1) = m - s + 1 := by omega
  have hell : ell - (s - 1) = ell - s + 1 := by omega
  rw [hm, hell] at hcard
  exact hcard

lemma claim82_carrier_outside_card
    {m k : ℕ} (A : claim82Carrier m k) :
    Fintype.card {y : Fin m // y ∉ A.1} = m - k := by
  let e : {y : Fin m // y ∉ A.1} ≃
      {y : Fin m // y ∈ ((Finset.univ : Finset (Fin m)) \ A.1)} :=
    { toFun := fun y => ⟨y.1, by
        apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_univ _, y.2⟩⟩
      invFun := fun y => ⟨y.1, by
        simpa only [Finset.mem_compl] using
          (Finset.mem_sdiff.mp y.2).2⟩
      left_inv := by intro y; apply Subtype.ext; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  simp [Finset.mem_powersetCard.mp A.2 |>.2]

lemma claim82_oneStep_source_incidence_avg_eq_outside_avg
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell) (hellm : ell ≤ m)
    (R : claim82Carrier m (s - 1))
    (H : claim82OneStepVExtension (ell := ell) R →
      claim82OneStepOutside R → ℝ) :
    Probability.avg (fun V : claim82OneStepVExtension (ell := ell) R =>
      Probability.avg (fun y :
          (PCP.IncidenceSampler.Incidence.ViewFiber
            (claim82OneStepIncidence (ell := ell) R)) V =>
        H V y.1)) =
      Probability.avg (fun y : claim82OneStepOutside R =>
        Probability.avg (fun V :
            (PCP.IncidenceSampler.Incidence.PointFiber
              (claim82OneStepIncidence (ell := ell) R)) y =>
          H V.1 y)) := by
  let I := claim82OneStepIncidence (ell := ell) R
  have hVCard := claim82_oneStep_vExtension_card hs hsell hellm R
  have hVPos : 0 < Fintype.card
      (claim82OneStepVExtension (ell := ell) R) := by
    rw [hVCard]
    exact Nat.choose_pos (by omega)
  let : Nonempty (claim82OneStepVExtension (ell := ell) R) :=
    Fintype.card_pos_iff.mp hVPos
  have hOutsideCard := claim82_carrier_outside_card R
  have hOutsidePos : 0 < Fintype.card
      (claim82OneStepOutside R) := by
    rw [hOutsideCard]
    omega
  let : Nonempty (claim82OneStepOutside R) :=
    Fintype.card_pos_iff.mp hOutsidePos
  have hViewCard : ∀ V : claim82OneStepVExtension (ell := ell) R,
      Fintype.card (I.ViewFiber V) = ell - s + 1 := by
    intro V
    simpa [I] using claim82_oneStep_incidence_viewFiber_card hs hsell R V
  have hPointCard : ∀ y : claim82OneStepOutside R,
      Fintype.card (I.PointFiber y) =
        Nat.choose (m - s) (ell - s) := by
    intro y
    simpa [I] using claim82_oneStep_incidence_pointFiber_card hs hsell R y
  have hViewPos : 0 < ell - s + 1 := by omega
  have hPointPos : 0 < Nat.choose (m - s) (ell - s) := by
    apply Nat.choose_pos
    omega
  let : ∀ V : claim82OneStepVExtension (ell := ell) R,
      Nonempty (I.ViewFiber V) := fun V =>
    Fintype.card_pos_iff.mp (by rw [hViewCard V]; exact hViewPos)
  let : ∀ y : claim82OneStepOutside R,
      Nonempty (I.PointFiber y) := fun y =>
    Fintype.card_pos_iff.mp (by rw [hPointCard y]; exact hPointPos)
  have hview :=
    Probability.avg_sigma_eq_avg_avg_of_card_eq
      (α := claim82OneStepVExtension (ell := ell) R) (β := I.ViewFiber)
      (ell - s + 1) hViewCard hViewPos
      (fun V : claim82OneStepVExtension (ell := ell) R =>
        fun y : I.ViewFiber V => H V y.1)
  have hpoint :=
    Probability.avg_sigma_eq_avg_avg_of_card_eq
      (α := claim82OneStepOutside R) (β := I.PointFiber)
      (Nat.choose (m - s) (ell - s)) hPointCard hPointPos
      (fun _y : claim82OneStepOutside R =>
        fun V : I.PointFiber _y => H V.1 _y)
  have hequiv := Probability.avg_equiv I.viewPointEquiv
    (fun z : I.PointSample => H z.2.1 z.1)
  calc
    Probability.avg (fun V : claim82OneStepVExtension (ell := ell) R =>
        Probability.avg (fun y : I.ViewFiber V => H V y.1)) =
        Probability.avg (fun z : I.ViewSample => H z.1 z.2.1) := hview.symm
    _ = Probability.avg (fun z : I.PointSample => H z.2.1 z.1) := by
      simpa [I, PCP.IncidenceSampler.Incidence.viewPointEquiv] using hequiv
    _ = Probability.avg (fun y : claim82OneStepOutside R =>
        Probability.avg (fun V : I.PointFiber y => H V.1 y)) := hpoint

/-- The `ell`-carriers containing the `s`-carrier `T`. -/
abbrev claim82OneStepTargetBridge
    {m ell s : ℕ} (T : claim82Carrier m s) : Type :=
  {W : claim82Carrier m ell // T.1 ⊆ W.1}

/-- The points outside `T`. -/
abbrev claim82OneStepTargetOutside
    {m s : ℕ} (T : claim82Carrier m s) : Type :=
  {y : Fin m // y ∉ T.1}

/-- The incidence relation `y ∈ W` between `ell`-carriers `W ⊇ T` and points `y ∉ T`. -/
def claim82OneStepTargetIncidence
    {m ell s : ℕ} (T : claim82Carrier m s) :
    PCP.IncidenceSampler.Incidence
      (claim82OneStepTargetBridge (ell := ell) T)
      (claim82OneStepTargetOutside T) where
  contains W y := y.1 ∈ W.1.1

lemma claim82_oneStep_target_viewFiber_card
    {m ell s : ℕ} (T : claim82Carrier m s)
    (W : claim82OneStepTargetBridge (ell := ell) T) :
    Fintype.card
        ((PCP.IncidenceSampler.Incidence.ViewFiber
          (claim82OneStepTargetIncidence (ell := ell) T)) W) = ell - s := by
  let Wraw : Finset (Fin m) := W.1.1
  let Traw : Finset (Fin m) := T.1
  let e :
      (PCP.IncidenceSampler.Incidence.ViewFiber
        (claim82OneStepTargetIncidence (ell := ell) T)) W ≃
      {y : Fin m // y ∈ (Wraw \ Traw)} :=
    { toFun := fun p => ⟨p.1.1, by
        apply Finset.mem_sdiff.mpr
        constructor
        · simpa [claim82OneStepTargetIncidence, Wraw] using p.2
        · exact p.1.2⟩
      invFun := fun y => ⟨⟨y.1, by
          simpa only [Finset.mem_compl] using
            (Finset.mem_sdiff.mp y.2).2⟩, by
          simpa [claim82OneStepTargetIncidence, Wraw] using
            (Finset.mem_sdiff.mp y.2).1⟩
      left_inv := by intro p; apply Subtype.ext; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  have hWcard : W.1.1.card = ell :=
    (Finset.mem_powersetCard.mp W.1.2).2
  have hTcard : T.1.card = s :=
    (Finset.mem_powersetCard.mp T.2).2
  have hsub : T.1 ⊆ W.1.1 := W.2
  rw [Finset.card_sdiff_of_subset hsub, hWcard, hTcard]

lemma claim82_oneStep_target_pointFiber_card
    {m ell s : ℕ} (hsell : s < ell)
    (T : claim82Carrier m s)
    (y : claim82OneStepTargetOutside T) :
    Fintype.card
        ((PCP.IncidenceSampler.Incidence.PointFiber
          (claim82OneStepTargetIncidence (ell := ell) T)) y) =
      Nat.choose (m - s - 1) (ell - s - 1) := by
  let e :
      (PCP.IncidenceSampler.Incidence.PointFiber
        (claim82OneStepTargetIncidence (ell := ell) T)) y ≃
      {W : claim82Carrier m ell // T.1 ∪ {y.1} ⊆ W.1} :=
    { toFun := fun p => ⟨p.1.1, by
        intro z hz
        rcases Finset.mem_union.mp hz with hzT | hzy
        · exact p.1.2 hzT
        · have hzy' : z = y.1 := by simpa using hzy
          subst z
          simpa [claim82OneStepTargetIncidence] using p.2⟩
      invFun := fun S =>
        let W : claim82OneStepTargetBridge (ell := ell) T :=
          ⟨S.1, by
            intro z hz
            exact S.2 (Finset.mem_union_left _ hz)⟩
        ⟨W, by
          simpa [claim82OneStepTargetIncidence] using
            S.2 (Finset.mem_union_right _ (by simp))⟩
      left_inv := by intro p; apply Subtype.ext; rfl
      right_inv := by intro S; apply Subtype.ext; rfl }
  rw [Fintype.card_congr e]
  have hTcard : T.1.card = s :=
    (Finset.mem_powersetCard.mp T.2).2
  have hyT : y.1 ∉ T.1 := y.2
  have hAcard : (T.1 ∪ {y.1}).card = s + 1 := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_singleton_right.mpr hyT), Finset.card_singleton, hTcard]
  have hA : (T.1 ∪ {y.1}).card ≤ ell := by omega
  have hcard := claim82_carrierContaining_subtype_card
    (A := T.1 ∪ {y.1}) hA
  rw [hAcard] at hcard
  have hm : m - (s + 1) = m - s - 1 := by omega
  have hell : ell - (s + 1) = ell - s - 1 := by omega
  rw [hm, hell] at hcard
  exact hcard

lemma claim82_oneStep_target_outside_card
    {m s : ℕ} (T : claim82Carrier m s) :
    Fintype.card (claim82OneStepTargetOutside T) = m - s := by
  let e : claim82OneStepTargetOutside T ≃
      {y : Fin m // y ∈ ((Finset.univ : Finset (Fin m)) \ T.1)} :=
    { toFun := fun y => ⟨y.1, by
        apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_univ _, y.2⟩⟩
      invFun := fun y => ⟨y.1, by
        simpa only [Finset.mem_compl] using
          (Finset.mem_sdiff.mp y.2).2⟩
      left_inv := by intro y; apply Subtype.ext; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  simp [Finset.mem_powersetCard.mp T.2 |>.2]

lemma claim82_oneStep_target_bridge_card
    {m ell s : ℕ} (hsell : s < ell)
    (T : claim82Carrier m s) :
    Fintype.card (claim82OneStepTargetBridge (ell := ell) T) =
      Nat.choose (m - s) (ell - s) := by
  have hT : T.1.card ≤ ell := by
    have hTcard := (Finset.mem_powersetCard.mp T.2).2
    omega
  have hcard := claim82_carrierContaining_subtype_card (A := T.1) hT
  rw [(Finset.mem_powersetCard.mp T.2).2] at hcard
  exact hcard

lemma claim82_oneStep_target_bridge_avg_eq_outside_avg
    {m ell s : ℕ} (hsell : s < ell) (hellm : ell ≤ m)
    (T : claim82Carrier m s)
    (G : claim82OneStepTargetBridge (ell := ell) T → ℝ) :
    Probability.avg G =
      Probability.avg (fun y : claim82OneStepTargetOutside T =>
        Probability.avg (fun W :
            (PCP.IncidenceSampler.Incidence.PointFiber
              (claim82OneStepTargetIncidence (ell := ell) T)) y =>
          G W.1)) := by
  let I := claim82OneStepTargetIncidence (ell := ell) T
  have hbridgeCard := claim82_oneStep_target_bridge_card hsell T
  have hbridgePos : 0 < Fintype.card
      (claim82OneStepTargetBridge (ell := ell) T) := by
    rw [hbridgeCard]
    exact Nat.choose_pos (by omega)
  let : Nonempty (claim82OneStepTargetBridge (ell := ell) T) :=
    Fintype.card_pos_iff.mp hbridgePos
  have houtsideCard := claim82_oneStep_target_outside_card T
  have houtsidePos : 0 < Fintype.card
      (claim82OneStepTargetOutside T) := by
    rw [houtsideCard]
    omega
  let : Nonempty (claim82OneStepTargetOutside T) :=
    Fintype.card_pos_iff.mp houtsidePos
  have hviewCard : ∀ W : claim82OneStepTargetBridge (ell := ell) T,
      Fintype.card (I.ViewFiber W) = ell - s := by
    intro W
    simpa [I] using claim82_oneStep_target_viewFiber_card T W
  have hpointCard : ∀ y : claim82OneStepTargetOutside T,
      Fintype.card (I.PointFiber y) =
        Nat.choose (m - s - 1) (ell - s - 1) := by
    intro y
    simpa [I] using claim82_oneStep_target_pointFiber_card hsell T y
  have hviewPos : 0 < ell - s := by omega
  have hpointPos : 0 < Nat.choose (m - s - 1) (ell - s - 1) := by
    apply Nat.choose_pos
    omega
  let : ∀ W : claim82OneStepTargetBridge (ell := ell) T,
      Nonempty (I.ViewFiber W) := fun W =>
    Fintype.card_pos_iff.mp (by rw [hviewCard W]; exact hviewPos)
  let : ∀ y : claim82OneStepTargetOutside T,
      Nonempty (I.PointFiber y) := fun y =>
    Fintype.card_pos_iff.mp (by rw [hpointCard y]; exact hpointPos)
  have hview :=
    Probability.avg_sigma_eq_avg_avg_of_card_eq
      (α := claim82OneStepTargetBridge (ell := ell) T) (β := I.ViewFiber)
      (ell - s) hviewCard hviewPos
      (fun W : claim82OneStepTargetBridge (ell := ell) T =>
        fun _y : I.ViewFiber W => G W)
  have hpoint :=
    Probability.avg_sigma_eq_avg_avg_of_card_eq
      (α := claim82OneStepTargetOutside T) (β := I.PointFiber)
      (Nat.choose (m - s - 1) (ell - s - 1)) hpointCard hpointPos
      (fun _y : claim82OneStepTargetOutside T =>
        fun W : I.PointFiber _y => G W.1)
  have hequiv := Probability.avg_equiv I.viewPointEquiv
    (fun z : I.PointSample => G z.2.1)
  have hviewG :
      Probability.avg (fun z : I.ViewSample => G z.1) =
        Probability.avg G := by
    rw [hview]
    apply Probability.avg_eq_of_const
    intro W
    exact Probability.avg_const _
  have hpointG :
      Probability.avg (fun z : I.PointSample => G z.2.1) =
        Probability.avg (fun y : claim82OneStepTargetOutside T =>
          Probability.avg (fun W : I.PointFiber y => G W.1)) := hpoint
  calc
    Probability.avg G = Probability.avg (fun z : I.ViewSample => G z.1) := hviewG.symm
    _ = Probability.avg (fun z : I.PointSample => G z.2.1) := by
      simpa [I, PCP.IncidenceSampler.Incidence.viewPointEquiv] using hequiv
    _ = _ := hpointG

/-- The one-step coupling state assembled from a source triple and successive choices of `x`, `y`
and the bridge. -/
def claim82OneStepStateOfChoices
    {m ell s : ℕ} (q : claim82AgreementSample m ell (s - 1))
    (x : claim82OneStepXChoice q) (y : claim82OneStepYChoice q)
    (W : claim82OneStepBridgeChoice q x y) :
    claim82OneStepState (m := m) (ell := ell) (s := s) :=
  ⟨{source := q, x := x.1, y := y.1, bridge := W.1},
    ⟨x.2, y.2, W.2⟩⟩

lemma claim82_oneStep_nested_source_eventProb_eq_avg
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell) (hellm : ell ≤ m)
    (E : claim82AgreementSample m ell (s - 1) → Prop) :
    Probability.eventProb E =
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
              Probability.propIndicator
                (E (claim82OneStepStateOfChoices q x y W).1.source))))) := by
  classical
  have hsourcePos :
      0 < Fintype.card (claim82AgreementSample m ell (s - 1)) := by
    rw [claim82_agreementSample_card (by omega)]
    apply Nat.mul_pos
    · exact Nat.choose_pos (by omega)
    · exact pow_pos (Nat.choose_pos (by omega)) 2
  let : Nonempty (claim82AgreementSample m ell (s - 1)) :=
    Fintype.card_pos_iff.mp hsourcePos
  have hchoicePos : 0 < ell - s + 1 := by omega
  let : ∀ q : claim82AgreementSample m ell (s - 1),
      Nonempty (claim82OneStepXChoice q) := fun q =>
    Fintype.card_pos_iff.mp (by
      rw [claim82_oneStep_xChoice_card hs (by omega) q]
      exact hchoicePos)
  let : ∀ q : claim82AgreementSample m ell (s - 1),
      Nonempty (claim82OneStepYChoice q) := fun q =>
    Fintype.card_pos_iff.mp (by
      rw [claim82_oneStep_yChoice_card hs (by omega) q]
      exact hchoicePos)
  have hbridgePos : ∀ (q : claim82AgreementSample m ell (s - 1))
      (x : claim82OneStepXChoice q) (y : claim82OneStepYChoice q),
      0 < Fintype.card (claim82OneStepBridgeChoice q x y) := by
    intro q x y
    rw [claim82_oneStep_bridgeChoice_card hs hsell q x y]
    apply Nat.choose_pos
    have hRcard : q.1.1.1.card = s - 1 :=
      (Finset.mem_powersetCard.mp q.1.1.2).2
    have hpair : ({x.1, y.1} : Finset (Fin m)).card ≤ 2 := by
      exact (Finset.card_insert_le _ _).trans (by simp)
    have hA : (q.1.1.1 ∪ {x.1, y.1}).card ≤ ell := by
      calc
        (q.1.1.1 ∪ {x.1, y.1}).card ≤
            q.1.1.1.card + ({x.1, y.1} : Finset (Fin m)).card :=
          Finset.card_union_le _ _
        _ ≤ (s - 1) + 2 := by
          rw [hRcard]
          exact Nat.add_le_add_left hpair _
        _ ≤ ell := by omega
    omega
  let : ∀ (q : claim82AgreementSample m ell (s - 1))
      (x : claim82OneStepXChoice q) (y : claim82OneStepYChoice q),
      Nonempty (claim82OneStepBridgeChoice q x y) := fun q x y =>
    Fintype.card_pos_iff.mp (hbridgePos q x y)
  have hindicator :
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        if E q then (1 : ℝ) else 0) =
        Probability.avg (fun q => Probability.propIndicator (E q)) := by
    apply Probability.avg_eq_of_const
    intro q
    simp [Probability.propIndicator]
  unfold Probability.eventProb
  rw [hindicator]
  apply Probability.avg_eq_of_const
  intro q
  simp only [claim82OneStepStateOfChoices]
  simp_rw [Probability.avg_const]

lemma claim82_oneStep_bridge_normalization
    {m ell s : ℕ} (hsell : s < ell) (hellm : ell ≤ m) :
    (1 / (((m - s : ℕ) : ℝ) + 1)) *
        (1 / (Nat.choose (m - s) (ell - s) : ℝ) +
          ((ell - s : ℕ) : ℝ) /
            (Nat.choose (m - s - 1) (ell - s - 1) : ℝ)) =
      1 / (Nat.choose (m - s) (ell - s) : ℝ) := by
  let N := m - s
  let k := ell - s
  have hk : 0 < k := by dsimp [k]; omega
  have hkN : k ≤ N := by dsimp [k, N]; omega
  have hN : 0 < N := Nat.lt_of_lt_of_le hk hkN
  have hApos : 0 < Nat.choose N k := Nat.choose_pos hkN
  have hBpos : 0 < Nat.choose (N - 1) (k - 1) := Nat.choose_pos (by omega)
  have hAne : (Nat.choose N k : ℝ) ≠ 0 := by positivity
  have hBne : (Nat.choose (N - 1) (k - 1) : ℝ) ≠ 0 := by positivity
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hratio := Slice.UniqueTester.binomial_ratio N k hk hkN
  have hkey :
      (Nat.choose (N - 1) (k - 1) : ℝ) * N =
        (Nat.choose N k : ℝ) * k := by
    field_simp [hAne, hNne] at hratio
    nlinarith
  change (1 / ((N : ℝ) + 1)) *
        (1 / (Nat.choose N k : ℝ) +
          (k : ℝ) / (Nat.choose (N - 1) (k - 1) : ℝ)) =
      1 / (Nat.choose N k : ℝ)
  have hNplusne : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hAne, hBne, hNplusne]
  nlinarith

set_option maxHeartbeats 800000 in
lemma claim82_oneStep_fixed_bridge_avg_eq_target
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell) (hellm : ell ≤ m)
    (R : claim82Carrier m (s - 1)) (x : Fin m) (hx : x ∉ R.1)
    (T : claim82Carrier m s) (hT : T.1 = R.1 ∪ {x})
    (H : claim82Carrier m ell → ℝ) :
    Probability.avg (fun y : claim82OneStepOutside R =>
      Probability.avg (fun W : {W : claim82Carrier m ell //
          R.1 ∪ {x, y.1} ⊆ W.1} => H W.1)) =
      Probability.avg (fun W : claim82OneStepTargetBridge (ell := ell) T => H W.1) := by
  classical
  let I := claim82OneStepTargetIncidence (ell := ell) T
  let OutsideR := claim82OneStepOutside R
  let OutsideT := claim82OneStepTargetOutside T
  let Target := claim82OneStepTargetBridge (ell := ell) T
  let xR : OutsideR := ⟨x, hx⟩
  have hxT : x ∈ T.1 := by
    rw [hT]
    simp
  have hRsubT : R.1 ⊆ T.1 := by
    intro z hz
    exact hT.symm ▸ Finset.mem_union_left _ hz
  let yR : OutsideT → OutsideR := fun y =>
    ⟨y.1, by
      intro hyR
      apply y.2
      exact hRsubT hyR⟩
  let eSame :
      {W : claim82Carrier m ell // R.1 ∪ {x, x} ⊆ W.1} ≃ Target :=
    { toFun := fun W =>
        ⟨W.1, by
          intro z hz
          have hz' : z ∈ R.1 ∪ {x} := hT ▸ hz
          rcases Finset.mem_union.mp hz' with hzR | hzx
          · exact W.2 (Finset.mem_union_left _ hzR)
          · have hzx' : z = x := by simpa using hzx
            subst z
            exact W.2 (Finset.mem_union_right _ (by simp))⟩
      invFun := fun W =>
        ⟨W.1, by
          intro z hz
          rcases Finset.mem_union.mp hz with hzR | hzx
          · exact W.2 (hT.symm ▸ Finset.mem_union_left _ hzR)
          · have hzx' : z = x := by simpa using hzx
            subst z
            exact W.2 (hT.symm ▸ Finset.mem_union_right _ (by simp))⟩
      left_inv := by
        intro W
        apply Subtype.ext
        rfl
      right_inv := by
        intro W
        apply Subtype.ext
        rfl }
  have hSame :
      Probability.avg (fun W : {W : claim82Carrier m ell //
          R.1 ∪ {x, x} ⊆ W.1} => H W.1) =
        Probability.avg (fun W : Target => H W.1) := by
    simpa [eSame] using Probability.avg_equiv eSame (fun W : Target => H W.1)
  let ePoint : (y : OutsideT) →
      {W : claim82Carrier m ell // R.1 ∪ {x, y.1} ⊆ W.1} ≃ I.PointFiber y :=
    fun y =>
      { toFun := fun W =>
          ⟨⟨W.1, by
              intro z hz
              have hz' : z ∈ R.1 ∪ {x} := hT ▸ hz
              rcases Finset.mem_union.mp hz' with hzR | hzx
              · exact W.2 (Finset.mem_union_left _ hzR)
              · have hzx' : z = x := by simpa using hzx
                subst z
                exact W.2 (Finset.mem_union_right _ (by simp))⟩, by
            change y.1 ∈ W.1.1
            exact W.2 (Finset.mem_union_right _ (by simp))⟩
        invFun := fun W =>
          ⟨W.1.1, by
            intro z hz
            rcases Finset.mem_union.mp hz with hzR | hzx
            · have hzT : z ∈ T.1 := by
                exact hT.symm ▸ Finset.mem_union_left _ hzR
              exact W.1.2 hzT
            · rcases Finset.mem_insert.mp hzx with hzx | hzy
              · have hzT : z ∈ T.1 := by
                  exact hT.symm ▸ Finset.mem_union_right _ (by
                    simp only [Finset.mem_singleton]
                    exact hzx)
                exact W.1.2 hzT
              · have hyW : y.1 ∈ W.1.1.1 := by
                  have h := W.2
                  change y.1 ∈ W.1.1.1 at h
                  exact h
                have hzy' : z = (yR y).1 := by simpa [yR] using hzy
                subst z
                simpa [yR] using hyW⟩
        left_inv := by
          intro W
          apply Subtype.ext
          rfl
        right_inv := by
          intro W
          apply Subtype.ext
          rfl }
  let f : OutsideR → ℝ := fun y =>
    Probability.avg (fun W : {W : claim82Carrier m ell //
      R.1 ∪ {x, y.1} ⊆ W.1} => H W.1)
  have hfSame : f xR = Probability.avg (fun W : Target => H W.1) := by
    simpa [f, xR] using hSame
  have hfPoint (y : OutsideT) :
      f (yR y) =
        Probability.avg (fun W : I.PointFiber y => H ((W.1).1)) := by
    calc
      f (yR y) = Probability.avg (fun W : {W : claim82Carrier m ell //
          R.1 ∪ {x, y.1} ⊆ W.1} => H W.1) := by rfl
      _ = Probability.avg (fun W : {W : claim82Carrier m ell //
          R.1 ∪ {x, y.1} ⊆ W.1} => H ((ePoint y W).1.1)) := by
        apply Probability.avg_eq_of_const
        intro W
        rfl
      _ = Probability.avg (fun W : I.PointFiber y => H ((W.1).1)) := by
        exact Probability.avg_equiv (ePoint y)
          (fun W : I.PointFiber y => H ((W.1).1))
  let eSplit : Option OutsideT ≃ OutsideR :=
    { toFun := fun o =>
        match o with
        | none => xR
        | some y => yR y
      invFun := fun z =>
        if hz : z.1 = x then none else
          some ⟨z.1, by
            intro hzT
            have hz' : z.1 ∈ R.1 ∪ {x} := hT ▸ hzT
            rcases Finset.mem_union.mp hz' with hzR | hzx
            · exact z.2 hzR
            · exact hz (by simpa using hzx)⟩
      left_inv := by
        intro o
        cases o with
        | none =>
            simp [xR]
        | some y =>
            have hyx : y.1 ≠ x := by
              intro hy
              apply y.2
              simpa [hy] using hxT
            have hryx : (yR y).1 ≠ x := by simpa [yR] using hyx
            simp only [dite_eq_right hryx]
            apply congrArg some
            apply Subtype.ext
            rfl
      right_inv := by
        intro z
        by_cases hz : z.1 = x
        · simp [hz, xR]
          apply Subtype.ext
          exact hz.symm
        · simp [hz]
          apply Subtype.ext
          rfl }
  have hsum :
      (∑ y : OutsideR, f y) = f xR + ∑ y : OutsideT, f (yR y) := by
    rw [← eSplit.sum_comp]
    simp [eSplit]
  have hcardR : Fintype.card OutsideR = m - s + 1 := by
    have h := claim82_carrier_outside_card R
    dsimp [OutsideR]
    rw [h]
    omega
  have hcardT : Fintype.card OutsideT = m - s := by
    dsimp [OutsideT]
    exact claim82_oneStep_target_outside_card T
  have hcardRpos : 0 < Fintype.card OutsideR := by
    rw [hcardR]
    omega
  have hcardTpos : 0 < Fintype.card OutsideT := by
    rw [hcardT]
    omega
  let : Nonempty OutsideT := Fintype.card_pos_iff.mp hcardTpos
  have hTarget :
      Probability.avg (fun W : Target => H W.1) =
        Probability.avg (fun y : OutsideT =>
          Probability.avg (fun W : I.PointFiber y => H ((W.1).1))) := by
    simpa [I, Target, OutsideT] using
      (claim82_oneStep_target_bridge_avg_eq_outside_avg
        hsell hellm T (fun W : Target => H W.1))
  have hsumPoint :
      (∑ y : OutsideT, f (yR y)) =
        ∑ y : OutsideT, Probability.avg (fun W : I.PointFiber y => H ((W.1).1)) := by
    apply Finset.sum_congr rfl
    intro y hy
    exact hfPoint y
  have hsumP :
      (∑ y : OutsideT, Probability.avg
          (fun W : I.PointFiber y => H ((W.1).1))) =
        (Fintype.card OutsideT : ℝ) *
          Probability.avg (fun W : Target => H W.1) := by
    calc
      (∑ y : OutsideT, Probability.avg
          (fun W : I.PointFiber y => H ((W.1).1))) =
          (Fintype.card OutsideT : ℝ) *
            Probability.avg (fun y : OutsideT =>
              Probability.avg (fun W : I.PointFiber y => H ((W.1).1))) := by
        unfold Probability.avg
        have hcardTne : (Fintype.card OutsideT : ℝ) ≠ 0 := by
          positivity
        field_simp [hcardTne]
      _ = (Fintype.card OutsideT : ℝ) *
          Probability.avg (fun W : Target => H W.1) := by rw [hTarget]
  have hcardRel : Fintype.card OutsideR = Fintype.card OutsideT + 1 := by
    rw [hcardR, hcardT]
  have hcardTarget : Fintype.card Target = Nat.choose (m - s) (ell - s) := by
    dsimp [Target]
    exact claim82_oneStep_target_bridge_card hsell T
  have hcardTargetpos : 0 < Fintype.card Target := by
    rw [hcardTarget]
    exact Nat.choose_pos (by omega)
  change Probability.avg f = Probability.avg (fun W : Target => H W.1)
  unfold Probability.avg
  rw [hsum, hfSame, hsumPoint, hsumP]
  unfold Probability.avg
  have hcardRne : (Fintype.card OutsideR : ℝ) ≠ 0 := by
    positivity
  have hcardTargetne : (Fintype.card Target : ℝ) ≠ 0 := by
    positivity
  rw [hcardRel]
  field_simp [hcardRne, hcardTargetne]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

set_option maxHeartbeats 1000000 in
lemma claim82_oneStep_targetLeft_V_avg_eq_target_bridge
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell) (hellm : ell ≤ m)
    (R : claim82Carrier m (s - 1))
    (U : {S : claim82Carrier m ell // R.1 ⊆ S.1})
    (x : {x : Fin m // x ∈ U.1.1 \ R.1})
    (T : claim82Carrier m s) (hT : T.1 = R.1 ∪ {x.1})
    (H : claim82Carrier m ell → ℝ) :
    Probability.avg (fun V : claim82OneStepVExtension (ell := ell) R =>
      Probability.avg (fun y : {y : Fin m // y ∈ V.1.1 \ R.1} =>
        Probability.avg (fun W : {W : claim82Carrier m ell //
            R.1 ∪ {x.1, y.1} ⊆ W.1} => H W.1))) =
      Probability.avg (fun W : claim82OneStepTargetBridge (ell := ell) T => H W.1) := by
  classical
  let I := claim82OneStepIncidence (ell := ell) R
  let OutsideR := claim82OneStepOutside R
  let Hbase : OutsideR → ℝ := fun y =>
    Probability.avg (fun W : {W : claim82Carrier m ell //
        R.1 ∪ {x.1, y.1} ⊆ W.1} => H W.1)
  let Hinc : (claim82OneStepVExtension (ell := ell) R) →
      OutsideR → ℝ := fun _V y => Hbase y
  have hpointCard : ∀ y : OutsideR,
      Fintype.card (I.PointFiber y) = Nat.choose (m - s) (ell - s) := by
    intro y
    simpa [I] using claim82_oneStep_incidence_pointFiber_card hs hsell R y
  have hpointPos : 0 < Nat.choose (m - s) (ell - s) := by
    apply Nat.choose_pos
    omega
  let : ∀ y : OutsideR, Nonempty (I.PointFiber y) := fun y =>
    Fintype.card_pos_iff.mp (by rw [hpointCard y]; exact hpointPos)
  have hYavg : ∀ V : claim82OneStepVExtension (ell := ell) R,
      Probability.avg (fun y : {y : Fin m // y ∈ V.1.1 \ R.1} =>
        Hbase ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩) =
      Probability.avg (fun y : I.ViewFiber V => Hinc V y.1) := by
    intro V
    let eY : {y : Fin m // y ∈ V.1.1 \ R.1} ≃ I.ViewFiber V :=
      { toFun := fun y =>
          ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩,
            (Finset.mem_sdiff.mp y.2).1⟩
        invFun := fun y =>
          ⟨y.1.1, Finset.mem_sdiff.mpr ⟨y.2, y.1.2⟩⟩
        left_inv := by intro y; apply Subtype.ext; rfl
        right_inv := by intro y; apply Subtype.ext; rfl }
    calc
      Probability.avg (fun y : {y : Fin m // y ∈ V.1.1 \ R.1} =>
          Hbase ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩) =
          Probability.avg (fun y : {y : Fin m // y ∈ V.1.1 \ R.1} =>
            Hbase (eY y).1) := by
        apply Probability.avg_eq_of_const
        intro y
        rfl
      _ = Probability.avg (fun y : I.ViewFiber V => Hinc V y.1) := by
        simpa [Hinc] using Probability.avg_equiv eY
          (fun y : I.ViewFiber V => Hinc V y.1)
  have hInc := claim82_oneStep_source_incidence_avg_eq_outside_avg
    hs hsell hellm R Hinc
  have hInc' :
      Probability.avg (fun V : claim82OneStepVExtension (ell := ell) R =>
        Probability.avg (fun y : {y : Fin m // y ∈ V.1.1 \ R.1} =>
          Hbase ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩)) =
        Probability.avg (fun y : OutsideR => Hbase y) := by
    calc
      _ = Probability.avg (fun V : claim82OneStepVExtension (ell := ell) R =>
          Probability.avg (fun y : I.ViewFiber V => Hinc V y.1)) := by
        apply Probability.avg_eq_of_const
        intro V
        exact hYavg V
      _ = Probability.avg (fun y : OutsideR =>
          Probability.avg (fun V : I.PointFiber y => Hinc V.1 y)) := by
        simpa [I] using hInc
      _ = Probability.avg (fun y : OutsideR => Hbase y) := by
        apply Probability.avg_eq_of_const
        intro y
        calc
          Probability.avg (fun V : I.PointFiber y => Hinc V.1 y) =
              Probability.avg (fun _V : I.PointFiber y => Hbase y) := by
            apply Probability.avg_eq_of_const
            intro V
            rfl
          _ = Hbase y := Probability.avg_const _
  have hFixed := claim82_oneStep_fixed_bridge_avg_eq_target
    hs hsell hellm R x.1 (Finset.mem_sdiff.mp x.2).2 T hT H
  calc
    Probability.avg (fun V : claim82OneStepVExtension (ell := ell) R =>
        Probability.avg (fun y : {y : Fin m // y ∈ V.1.1 \ R.1} =>
          Probability.avg (fun W : {W : claim82Carrier m ell //
              R.1 ∪ {x.1, y.1} ⊆ W.1} => H W.1))) =
        Probability.avg (fun V : claim82OneStepVExtension (ell := ell) R =>
          Probability.avg (fun y : {y : Fin m // y ∈ V.1.1 \ R.1} =>
            Hbase ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩)) := by
      apply Probability.avg_eq_of_const
      intro V
      apply Probability.avg_eq_of_const
      intro y
      rfl
    _ = Probability.avg (fun y : OutsideR => Hbase y) := hInc'
    _ = Probability.avg (fun W : claim82OneStepTargetBridge (ell := ell) T => H W.1) := by
      simpa [Hbase, OutsideR] using hFixed

set_option maxHeartbeats 1000000 in
lemma claim82_oneStep_outer_carrier_reindex
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell) (hellm : ell ≤ m)
    (K : (T : claim82Carrier m s) →
      {S : claim82Carrier m ell // T.1 ⊆ S.1} → ℝ) :
    Probability.avg (fun R : claim82Carrier m (s - 1) =>
      Probability.avg (fun U : {S : claim82Carrier m ell // R.1 ⊆ S.1} =>
        Probability.avg (fun x : {x : Fin m // x ∈ U.1.1 \ R.1} =>
          K (⟨R.1 ∪ {x.1}, by
            refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_union_of_disjoint
              (Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp x.2).2),
              Finset.card_singleton]
            have hRcard : R.1.card = s - 1 :=
              (Finset.mem_powersetCard.mp R.2).2
            omega⟩)
            (⟨U.1, by
              intro z hz
              have hz' : z ∈ R.1 ∪ {x.1} := hz
              rcases Finset.mem_union.mp hz' with hzR | hzx
              · exact U.2 hzR
              · have hzx' : z = x.1 := by simpa using hzx
                simpa [hzx'] using (Finset.mem_sdiff.mp x.2).1⟩)))) =
      Probability.avg (fun T : claim82Carrier m s =>
        Probability.avg (fun U : {S : claim82Carrier m ell // T.1 ⊆ S.1} => K T U)) := by
  classical
  let Ext (R : claim82Carrier m (s - 1)) : Type :=
    {S : claim82Carrier m ell // R.1 ⊆ S.1}
  let X (R : claim82Carrier m (s - 1)) (U : Ext R) : Type :=
    {x : Fin m // x ∈ U.1.1 \ R.1}
  let TExt (T : claim82Carrier m s) : Type :=
    {S : claim82Carrier m ell // T.1 ⊆ S.1}
  let Inside (T : claim82Carrier m s) : Type :=
    {x : Fin m // x ∈ T.1}
  let mkT (R : claim82Carrier m (s - 1)) (x : Fin m) (hx : x ∉ R.1) :
      claim82Carrier m s :=
    ⟨R.1 ∪ {x}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_singleton_right.mpr hx), Finset.card_singleton]
      have hRcard : R.1.card = s - 1 :=
        (Finset.mem_powersetCard.mp R.2).2
      omega⟩⟩
  let A : Type := Σ R : claim82Carrier m (s - 1), Σ U : Ext R, X R U
  let B : Type := Σ T : claim82Carrier m s, Inside T × TExt T
  have hExtCard : ∀ R : claim82Carrier m (s - 1),
      Fintype.card (Ext R) = Nat.choose (m - s + 1) (ell - s + 1) := by
    intro R
    simpa [Ext] using claim82_oneStep_vExtension_card hs hsell hellm R
  have hXCard : ∀ (R : claim82Carrier m (s - 1)) (U : Ext R),
      Fintype.card (X R U) = ell - s + 1 := by
    intro R U
    let V : Ext R := Classical.choice (Fintype.card_pos_iff.mp (by
      rw [hExtCard R]
      apply Nat.choose_pos
      omega))
    change Fintype.card {x : Fin m // x ∈ U.1.1 \ R.1} = ell - s + 1
    simpa only [X] using claim82_oneStep_xChoice_card hs (by omega)
      ⟨(R, U.1, V.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.2, V.2⟩⟩
  have hTCard : ∀ T : claim82Carrier m s,
      Fintype.card (TExt T) = Nat.choose (m - s) (ell - s) := by
    intro T
    simpa [TExt] using claim82_oneStep_target_bridge_card hsell T
  have hInsideCard : ∀ T : claim82Carrier m s,
      Fintype.card (Inside T) = s := by
    intro T
    rw [Fintype.card_subtype]
    simpa [Inside] using (Finset.mem_powersetCard.mp T.2).2
  have hExtPos : 0 < Nat.choose (m - s + 1) (ell - s + 1) := by
    apply Nat.choose_pos
    omega
  have hXPos : 0 < ell - s + 1 := by omega
  have hTPos : 0 < Nat.choose (m - s) (ell - s) := by
    apply Nat.choose_pos
    omega
  let : ∀ R : claim82Carrier m (s - 1), Nonempty (Ext R) := fun R =>
    Fintype.card_pos_iff.mp (by rw [hExtCard R]; exact hExtPos)
  let : ∀ (R : claim82Carrier m (s - 1)) (U : Ext R),
      Nonempty (X R U) := fun R U =>
    Fintype.card_pos_iff.mp (by rw [hXCard R U]; exact hXPos)
  let : ∀ T : claim82Carrier m s, Nonempty (TExt T) := fun T =>
    Fintype.card_pos_iff.mp (by rw [hTCard T]; exact hTPos)
  let : ∀ T : claim82Carrier m s, Nonempty (Inside T) := fun T =>
    Fintype.card_pos_iff.mp (by rw [hInsideCard T]; exact hs)
  let toB : A → B := fun z =>
    let R := z.1
    let U := z.2.1
    let x := z.2.2
    let T := mkT R x.1 (Finset.mem_sdiff.mp x.2).2
    ⟨T, (⟨x.1, by simp [T, mkT]⟩,
      ⟨U.1, by
        intro z hz
        have hz' : z ∈ R.1 ∪ {x.1} := by simpa [T, mkT] using hz
        rcases Finset.mem_union.mp hz' with hzR | hzx
        · exact U.2 hzR
        · have hzx' : z = x.1 := by simpa using hzx
          simpa [hzx'] using (Finset.mem_sdiff.mp x.2).1⟩)⟩
  let toA : B → A := fun z =>
    let T := z.1
    let x := z.2.1
    let U := z.2.2
    let R : claim82Carrier m (s - 1) :=
      ⟨T.1.erase x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        have hTcard : T.1.card = s :=
          (Finset.mem_powersetCard.mp T.2).2
        rw [Finset.card_erase_of_mem x.2, hTcard]
        ⟩⟩
    ⟨R, ⟨⟨U.1, by
        intro z hz
        have hz' : z ∈ T.1.erase x.1 := by simpa [R] using hz
        exact U.2 (Finset.mem_erase.mp hz').2⟩,
      ⟨x.1, Finset.mem_sdiff.mpr ⟨by
          exact U.2 x.2,
        by
          intro hx
          exact (Finset.mem_erase.mp hx).1 rfl⟩⟩⟩⟩
  have hleft : Function.LeftInverse toA toB := by
    intro z
    rcases z with ⟨R, U, x⟩
    dsimp [toA, toB]
    let R' : claim82Carrier m (s - 1) :=
      ⟨(R.1 ∪ {x.1}).erase x.1, by
        have hRcard : R.1.card = s - 1 :=
          (Finset.mem_powersetCard.mp R.2).2
        apply Finset.mem_powersetCard.mpr
        constructor
        · exact Finset.subset_univ _
        · rw [Finset.card_erase_of_mem (by simp),
            Finset.card_union_of_disjoint
              (Finset.disjoint_singleton_right.mpr
                (Finset.mem_sdiff.mp x.2).2),
            Finset.card_singleton, hRcard]
          omega⟩
    have hR : R' = R := by
      apply Subtype.ext
      dsimp [R']
      simp [Finset.mem_sdiff.mp x.2 |>.2]
    let F : (R : claim82Carrier m (s - 1)) → Type :=
      fun R => Σ U : Ext R, X R U
    let lhs : F R' :=
      ⟨⟨U.1, by
          intro z hz
          have hz' : z ∈ (R.1 ∪ {x.1}).erase x.1 := by
            simpa [R'] using hz
          rcases Finset.mem_erase.mp hz' with ⟨hzx, hzU⟩
          rcases Finset.mem_union.mp hzU with hzR | hzx'
          · exact U.2 hzR
          · exact (hzx (by simpa using hzx')).elim⟩,
        ⟨x.1, by
          apply Finset.mem_sdiff.mpr
          constructor
          · exact (Finset.mem_sdiff.mp x.2).1
          · intro hx
            simp [R'] at hx⟩⟩
    have htransport :
        ∀ (R₁ R₂ : claim82Carrier m (s - 1)) (h : R₁ = R₂)
          (u₁ : Ext R₁) (x₁ : X R₁ u₁)
          (u₂ : Ext R₂) (x₂ : X R₂ u₂),
          u₁.1 = u₂.1 → x₁.1 = x₂.1 →
          cast (congrArg F h) (⟨u₁, x₁⟩ : F R₁) = ⟨u₂, x₂⟩ := by
      intro R₁ R₂ h u₁ x₁ u₂ x₂ hu hx
      cases h
      have hu' : u₁ = u₂ := by
        apply Subtype.ext
        exact hu
      cases hu'
      rw [cast_eq]
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Subtype.ext
        exact hx
    have hpair : HEq lhs (⟨U, x⟩ : F R) := by
      apply (cast_heq (congrArg F hR) lhs).symm.trans
      apply heq_of_eq
      apply htransport R' R hR lhs.1 lhs.2 U x
      · rfl
      · rfl
    apply Sigma.ext hR
    exact hpair
  have hright : Function.RightInverse toA toB := by
    intro z
    rcases z with ⟨T, x, U⟩
    dsimp [toA, toB]
    let R : claim82Carrier m (s - 1) :=
      ⟨T.1.erase x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        have hTcard : T.1.card = s :=
          (Finset.mem_powersetCard.mp T.2).2
        rw [Finset.card_erase_of_mem x.2, hTcard]
        ⟩⟩
    have hT : mkT R x.1 (by simp [R]) = T := by
      apply Subtype.ext
      simp [mkT, R]
    apply Sigma.ext hT
    let G : (T : claim82Carrier m s) → Type :=
      fun T => Inside T × TExt T
    have htransportB :
        ∀ (T₁ T₂ : claim82Carrier m s) (h : T₁ = T₂)
          (x₁ : Inside T₁) (u₁ : TExt T₁)
          (x₂ : Inside T₂) (u₂ : TExt T₂),
          x₁.1 = x₂.1 → u₁.1 = u₂.1 →
          cast (congrArg G h) (x₁, u₁) = (x₂, u₂) := by
      intro T₁ T₂ h x₁ u₁ x₂ u₂ hx hu
      cases h
      have hx' : x₁ = x₂ := by
        apply Subtype.ext
        exact hx
      have hu' : u₁ = u₂ := by
        apply Subtype.ext
        exact hu
      cases hx'
      cases hu'
      rw [cast_eq]
    let x' : Inside (mkT R x.1 (by simp [R])) :=
      ⟨x.1, by simp [mkT]⟩
    let U' : TExt (mkT R x.1 (by simp [R])) :=
      ⟨U.1, by
        intro z hz
        exact U.2 (hT ▸ hz)⟩
    have hpair : HEq (x', U') (x, U) := by
      apply (cast_heq (congrArg G hT) (x', U')).symm.trans
      apply heq_of_eq
      apply htransportB _ _ hT x' U' x U
      · rfl
      · rfl
    exact hpair
  let fA : A → ℝ := fun z => K (toB z).1 (toB z).2.2
  let fB : B → ℝ := fun z => K z.1 z.2.2
  have hA_sigma_card : ∀ R : claim82Carrier m (s - 1),
      Fintype.card (Σ U : Ext R, X R U) =
        Nat.choose (m - s + 1) (ell - s + 1) * (ell - s + 1) := by
    intro R
    rw [Fintype.card_sigma]
    simp [hExtCard R, hXCard]
  have hA_sigma_pos :
      0 < Nat.choose (m - s + 1) (ell - s + 1) * (ell - s + 1) :=
    Nat.mul_pos hExtPos hXPos
  have hA_inner : ∀ (R : claim82Carrier m (s - 1)),
      Probability.avg (fun z : Σ U : Ext R, X R U => fA ⟨R, z⟩) =
        Probability.avg (fun U : Ext R =>
          Probability.avg (fun x : X R U => fA ⟨R, ⟨U, x⟩⟩)) := by
    intro R
    exact Probability.avg_sigma_eq_avg_avg_of_card_eq (ell - s + 1)
      (hXCard R) hXPos (fun U x => fA ⟨R, ⟨U, x⟩⟩)
  let : Nonempty (claim82Carrier m (s - 1)) := by
    rw [← Fintype.card_pos_iff]
    rw [Fintype.card_coe]
    simp [claim82Carrier]
    exact Nat.choose_pos (by omega)
  have hA :
      Probability.avg fA =
        Probability.avg (fun R : claim82Carrier m (s - 1) =>
          Probability.avg (fun U : Ext R =>
            Probability.avg (fun x : X R U => fA ⟨R, ⟨U, x⟩⟩))) := by
    calc
      Probability.avg fA =
          Probability.avg (fun R : claim82Carrier m (s - 1) =>
            Probability.avg (fun z : Σ U : Ext R, X R U => fA ⟨R, z⟩)) := by
        simpa [A] using
          (Probability.avg_sigma_eq_avg_avg_of_card_eq
            (α := claim82Carrier m (s - 1))
            (β := fun R => Σ U : Ext R, X R U)
            (Nat.choose (m - s + 1) (ell - s + 1) * (ell - s + 1))
            hA_sigma_card hA_sigma_pos
            (fun R z => fA ⟨R, z⟩))
      _ = Probability.avg (fun R : claim82Carrier m (s - 1) =>
          Probability.avg (fun U : Ext R =>
            Probability.avg (fun x : X R U => fA ⟨R, ⟨U, x⟩⟩))) := by
        apply Probability.avg_eq_of_const
        intro R
        exact hA_inner R
  have hB_sigma_card : ∀ T : claim82Carrier m s,
      Fintype.card (Inside T × TExt T) =
        s * Nat.choose (m - s) (ell - s) := by
    intro T
    rw [Fintype.card_prod]
    rw [hInsideCard T, hTCard T]
  have hB_sigma_pos :
      0 < s * Nat.choose (m - s) (ell - s) := Nat.mul_pos hs hTPos
  let : Nonempty (claim82Carrier m s) := by
    rw [← Fintype.card_pos_iff]
    rw [Fintype.card_coe]
    simp [claim82Carrier]
    exact Nat.choose_pos (by omega)
  have hB : Probability.avg fB =
      Probability.avg (fun T : claim82Carrier m s =>
        Probability.avg (fun U : TExt T => K T U)) := by
    calc
      Probability.avg fB =
          Probability.avg (fun T : claim82Carrier m s =>
            Probability.avg (fun p : Inside T × TExt T => fB ⟨T, p⟩)) := by
        simpa [B] using
          (Probability.avg_sigma_eq_avg_avg_of_card_eq
            (α := claim82Carrier m s)
            (β := fun T => Inside T × TExt T)
            (s * Nat.choose (m - s) (ell - s))
            hB_sigma_card hB_sigma_pos
            (fun T p => fB ⟨T, p⟩))
      _ = Probability.avg (fun T : claim82Carrier m s =>
          Probability.avg (fun U : TExt T => K T U)) := by
        apply Probability.avg_eq_of_const
        intro T
        calc
          Probability.avg (fun p : Inside T × TExt T => fB ⟨T, p⟩) =
              Probability.avg (fun x : Inside T =>
                Probability.avg (fun U : TExt T => K T U)) := by
            simpa [fB] using
              (Probability.avg_prod_eq_avg_avg
                (fun _x : Inside T => fun U : TExt T => K T U))
          _ = Probability.avg (fun U : TExt T => K T U) := by
            calc
              Probability.avg (fun x : Inside T =>
                  Probability.avg (fun U : TExt T => K T U)) =
                  Probability.avg (fun _x : Inside T =>
                    Probability.avg (fun U : TExt T => K T U)) := rfl
              _ = Probability.avg (fun U : TExt T => K T U) := Probability.avg_const _
  let e : A ≃ B :=
    { toFun := toB
      invFun := toA
      left_inv := hleft
      right_inv := hright }
  have hAB : Probability.avg fA = Probability.avg fB := by
    calc
      Probability.avg fA = Probability.avg (fun z : A => fB (toB z)) := by
        apply congrArg Probability.avg
        funext z
        rfl
      _ = Probability.avg fB := by
        simpa [e] using Probability.avg_equiv e fB
  calc
    Probability.avg (fun R : claim82Carrier m (s - 1) =>
        Probability.avg (fun U : Ext R =>
          Probability.avg (fun x : X R U =>
            K (mkT R x.1 (Finset.mem_sdiff.mp x.2).2)
              ⟨U.1, by
                intro z hz
                have hz' : z ∈ R.1 ∪ {x.1} := hz
                rcases Finset.mem_union.mp hz' with hzR | hzx
                · exact U.2 hzR
                · have hzx' : z = x.1 := by simpa using hzx
                  simpa [hzx'] using (Finset.mem_sdiff.mp x.2).1⟩))) =
        Probability.avg (fun R : claim82Carrier m (s - 1) =>
          Probability.avg (fun U : Ext R =>
            Probability.avg (fun x : X R U => fA ⟨R, ⟨U, x⟩⟩))) := by
      simp [fA, toB]
    _ = Probability.avg fA := hA.symm
    _ = Probability.avg fB := hAB
    _ = Probability.avg (fun T : claim82Carrier m s =>
        Probability.avg (fun U : TExt T => K T U)) := hB

lemma claim82_oneStep_targetLeft_eq_canonical
    {m ell s : ℕ} (hs : 0 < s)
    (q : claim82AgreementSample m ell (s - 1))
    (x : claim82OneStepXChoice q) (y : claim82OneStepYChoice q)
    (W : claim82OneStepBridgeChoice q x y)
    (T : claim82Carrier m s)
    (hT : T.1 = q.1.1.1 ∪ {x.1}) :
    claim82OneStepTargetLeft hs
        (claim82OneStepStateOfChoices q x y W) =
      ⟨(T, q.1.2.1, W.1), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        constructor
        · intro a ha
          have ha' : a ∈ q.1.1.1 ∪ {x.1} := hT ▸ ha
          rcases Finset.mem_union.mp ha' with haR | hax
          · exact (Finset.mem_filter.mp q.2).2.1 haR
          · have hax' : a = x.1 := by simpa using hax
            simpa [hax'] using (Finset.mem_sdiff.mp x.2).1
        · intro a ha
          have ha' : a ∈ q.1.1.1 ∪ {x.1} := hT ▸ ha
          rcases Finset.mem_union.mp ha' with haR | hax
          · exact W.2 (Finset.mem_union_left _ haR)
          · have hax' : a = x.1 := by simpa using hax
            exact W.2 (Finset.mem_union_right _ (by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact Or.inl hax'))⟩ := by
  apply Subtype.ext
  dsimp [claim82OneStepTargetLeft, claim82OneStepStateOfChoices]
  apply Prod.ext
  · apply Subtype.ext
    exact hT.symm
  · rfl

lemma claim82_oneStep_targetRight_eq_canonical
    {m ell s : ℕ} (hs : 0 < s)
    (q : claim82AgreementSample m ell (s - 1))
    (x : claim82OneStepXChoice q) (y : claim82OneStepYChoice q)
    (W : claim82OneStepBridgeChoice q x y)
    (T : claim82Carrier m s)
    (hT : T.1 = q.1.1.1 ∪ {y.1}) :
    claim82OneStepTargetRight hs
        (claim82OneStepStateOfChoices q x y W) =
      ⟨(T, W.1, q.1.2.2), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        constructor
        · intro a ha
          have ha' : a ∈ q.1.1.1 ∪ {y.1} := hT ▸ ha
          rcases Finset.mem_union.mp ha' with haR | hay
          · exact W.2 (Finset.mem_union_left _ haR)
          · have hay' : a = y.1 := by simpa using hay
            have hyW : y.1 ∈ W.1.1 :=
              W.2 (Finset.mem_union_right _ (by simp))
            simpa [hay'] using hyW
        · intro a ha
          have ha' : a ∈ q.1.1.1 ∪ {y.1} := hT ▸ ha
          rcases Finset.mem_union.mp ha' with haR | hay
          · exact (Finset.mem_filter.mp q.2).2.2 haR
          · have hay' : a = y.1 := by simpa using hay
            simpa [hay'] using (Finset.mem_sdiff.mp y.2).1⟩ := by
  apply Subtype.ext
  dsimp [claim82OneStepTargetRight, claim82OneStepStateOfChoices]
  apply Prod.ext
  · apply Subtype.ext
    exact hT.symm
  · rfl

/-- A source disagreement must survive in at least one of the two adjacent
target samples.  The proof descends each target agreement to the source
common carrier and composes the resulting agreements through the bridge. -/
lemma claim82_exactDisagreement_oneStep_subset
    {m ell s r : ℕ} {Alpha : Type*}
    (F : claim82ExactFamily m ell r Alpha)
    (hs : 0 < s)
    (q : claim82AgreementSample m ell (s - 1))
    (x : claim82OneStepXChoice q)
    (y : claim82OneStepYChoice q)
    (W : claim82OneStepBridgeChoice q x y) :
    claim82ExactDisagreement F q →
      claim82ExactDisagreement F
        (claim82OneStepTargetLeft hs
          (claim82OneStepStateOfChoices q x y W)) ∨
      claim82ExactDisagreement F
        (claim82OneStepTargetRight hs
          (claim82OneStepStateOfChoices q x y W)) := by
  let z := claim82OneStepStateOfChoices q x y W
  let L := claim82OneStepTargetLeft hs z
  let R := claim82OneStepTargetRight hs z
  intro hsource
  by_contra htargets
  have hnotL : ¬ claim82ExactDisagreement F L := by
    intro hL
    apply htargets
    exact Or.inl hL
  have hnotR : ¬ claim82ExactDisagreement F R := by
    intro hR
    apply htargets
    exact Or.inr hR
  have hAgreeL :
      claim82ExactRestrictionAgree F L.1.1 L.1.2.1 L.1.2.2
        (Finset.mem_filter.mp L.2).2.1
        (Finset.mem_filter.mp L.2).2.2 := by
    exact Classical.not_not.mp (by
      simpa [claim82ExactDisagreement] using hnotL)
  have hAgreeR :
      claim82ExactRestrictionAgree F R.1.1 R.1.2.1 R.1.2.2
        (Finset.mem_filter.mp R.2).2.1
        (Finset.mem_filter.mp R.2).2.2 := by
    exact Classical.not_not.mp (by
      simpa [claim82ExactDisagreement] using hnotR)
  have hRL : q.1.1.1 ⊆ L.1.1.1 := by
    dsimp [L, z, claim82OneStepTargetLeft, claim82OneStepStateOfChoices]
    exact Finset.subset_union_left
  have hRR : q.1.1.1 ⊆ R.1.1.1 := by
    dsimp [R, z, claim82OneStepTargetRight, claim82OneStepStateOfChoices]
    exact Finset.subset_union_left
  have hqU : q.1.1.1 ⊆ q.1.2.1.1 :=
    (Finset.mem_filter.mp q.2).2.1
  have hqV : q.1.1.1 ⊆ q.1.2.2.1 :=
    (Finset.mem_filter.mp q.2).2.2
  have hqW : q.1.1.1 ⊆ W.1.1 := by
    intro a ha
    exact W.2 (Finset.mem_union_left _ ha)
  have hBigLU : L.1.1.1 ⊆ q.1.2.1.1 := by
    dsimp [L, z, claim82OneStepTargetLeft, claim82OneStepStateOfChoices]
    intro a ha
    rcases Finset.mem_union.mp ha with haR | hax
    · exact hqU haR
    · have hax' : a = x.1 := by simpa using hax
      simpa [hax'] using (Finset.mem_sdiff.mp x.2).1
  have hBigLW : L.1.1.1 ⊆ W.1.1 := by
    dsimp [L, z, claim82OneStepTargetLeft, claim82OneStepStateOfChoices]
    exact (by
      intro a ha
      exact W.2 (by
        rcases Finset.mem_union.mp ha with haR | hax
        · exact Finset.mem_union_left _ haR
        · have hax' : a = x.1 := by simpa using hax
          exact Finset.mem_union_right _ (by simp [hax'])))
  have hBigRW : R.1.1.1 ⊆ W.1.1 := by
    dsimp [R, z, claim82OneStepTargetRight, claim82OneStepStateOfChoices]
    exact (by
      intro a ha
      exact W.2 (by
        rcases Finset.mem_union.mp ha with haR | hay
        · exact Finset.mem_union_left _ haR
        · have hay' : a = y.1 := by simpa using hay
          exact Finset.mem_union_right _ (by simp [hay'])))
  have hBigRV : R.1.1.1 ⊆ q.1.2.2.1 := by
    dsimp [R, z, claim82OneStepTargetRight, claim82OneStepStateOfChoices]
    intro a ha
    rcases Finset.mem_union.mp ha with haR | hay
    · exact hqV haR
    · have hay' : a = y.1 := by simpa using hay
      simpa [hay'] using (Finset.mem_sdiff.mp y.2).1
  have hAgreeL0 :
      claim82ExactRestrictionAgree F L.1.1 q.1.2.1 W.1 hBigLU hBigLW := by
    simpa [L, z, claim82OneStepTargetLeft, claim82OneStepStateOfChoices] using hAgreeL
  have hAgreeR0 :
      claim82ExactRestrictionAgree F R.1.1 W.1 q.1.2.2 hBigRW hBigRV := by
    simpa [R, z, claim82OneStepTargetRight, claim82OneStepStateOfChoices] using hAgreeR
  have hAgreeL' :
      claim82ExactRestrictionAgree F q.1.1 q.1.2.1 W.1 hqU hqW := by
    exact claim82_exactRestrictionAgree_of_subset
      (F := F) (TSmall := q.1.1) (TBig := L.1.1)
      (S1 := q.1.2.1) (S2 := W.1)
      hRL hqU hqW hBigLU hBigLW hAgreeL0
  have hAgreeR' :
      claim82ExactRestrictionAgree F q.1.1 W.1 q.1.2.2 hqW hqV := by
    exact claim82_exactRestrictionAgree_of_subset
      (F := F) (TSmall := q.1.1) (TBig := R.1.1)
      (S1 := W.1) (S2 := q.1.2.2)
      hRR hqW hqV hBigRW hBigRV hAgreeR0
  have hsourceAgree :
      claim82ExactRestrictionAgree F q.1.1 q.1.2.1 q.1.2.2 hqU hqV := by
    intro C
    have hL := hAgreeL' C
    have hR := hAgreeR' C
    exact hL.trans hR
  exact hsource hsourceAgree

/-- The same one-step restriction argument applies to the full local
disagreement event, without fixing an exact support cardinality. -/
lemma claim82_disagreement_oneStep_subset
    {m ell s d : ℕ} {Alpha : Type*}
    (L : claim82LocalFamily m ell d Alpha)
    (hs : 0 < s)
    (q : claim82AgreementSample m ell (s - 1))
    (x : claim82OneStepXChoice q)
    (y : claim82OneStepYChoice q)
    (W : claim82OneStepBridgeChoice q x y) :
    claim82Disagreement L q →
      claim82Disagreement L
        (claim82OneStepTargetLeft hs
          (claim82OneStepStateOfChoices q x y W)) ∨
      claim82Disagreement L
        (claim82OneStepTargetRight hs
          (claim82OneStepStateOfChoices q x y W)) := by
  let z := claim82OneStepStateOfChoices q x y W
  let TL := claim82OneStepTargetLeft hs z
  let TR := claim82OneStepTargetRight hs z
  intro hsource
  by_contra htargets
  have hnotL : ¬ claim82Disagreement L TL := by
    intro hL
    apply htargets
    exact Or.inl hL
  have hnotR : ¬ claim82Disagreement L TR := by
    intro hR
    apply htargets
    exact Or.inr hR
  have hAgreeL :
      claim82RestrictionAgree L TL.1.1 TL.1.2.1 TL.1.2.2
        (Finset.mem_filter.mp TL.2).2.1
        (Finset.mem_filter.mp TL.2).2.2 := by
    exact Classical.not_not.mp (by
      simpa [claim82Disagreement] using hnotL)
  have hAgreeR :
      claim82RestrictionAgree L TR.1.1 TR.1.2.1 TR.1.2.2
        (Finset.mem_filter.mp TR.2).2.1
        (Finset.mem_filter.mp TR.2).2.2 := by
    exact Classical.not_not.mp (by
      simpa [claim82Disagreement] using hnotR)
  have hRL : q.1.1.1 ⊆ TL.1.1.1 := by
    dsimp [TL, z, claim82OneStepTargetLeft, claim82OneStepStateOfChoices]
    exact Finset.subset_union_left
  have hRR : q.1.1.1 ⊆ TR.1.1.1 := by
    dsimp [TR, z, claim82OneStepTargetRight, claim82OneStepStateOfChoices]
    exact Finset.subset_union_left
  have hqU : q.1.1.1 ⊆ q.1.2.1.1 :=
    (Finset.mem_filter.mp q.2).2.1
  have hqV : q.1.1.1 ⊆ q.1.2.2.1 :=
    (Finset.mem_filter.mp q.2).2.2
  have hqW : q.1.1.1 ⊆ W.1.1 := by
    intro a ha
    exact W.2 (Finset.mem_union_left _ ha)
  have hBigLU : TL.1.1.1 ⊆ q.1.2.1.1 := by
    dsimp [TL, z, claim82OneStepTargetLeft, claim82OneStepStateOfChoices]
    intro a ha
    rcases Finset.mem_union.mp ha with haR | hax
    · exact hqU haR
    · have hax' : a = x.1 := by simpa using hax
      simpa [hax'] using (Finset.mem_sdiff.mp x.2).1
  have hBigLW : TL.1.1.1 ⊆ W.1.1 := by
    dsimp [TL, z, claim82OneStepTargetLeft, claim82OneStepStateOfChoices]
    exact (by
      intro a ha
      exact W.2 (by
        rcases Finset.mem_union.mp ha with haR | hax
        · exact Finset.mem_union_left _ haR
        · have hax' : a = x.1 := by simpa using hax
          exact Finset.mem_union_right _ (by simp [hax'])))
  have hBigRW : TR.1.1.1 ⊆ W.1.1 := by
    dsimp [TR, z, claim82OneStepTargetRight, claim82OneStepStateOfChoices]
    exact (by
      intro a ha
      exact W.2 (by
        rcases Finset.mem_union.mp ha with haR | hay
        · exact Finset.mem_union_left _ haR
        · have hay' : a = y.1 := by simpa using hay
          exact Finset.mem_union_right _ (by simp [hay'])))
  have hBigRV : TR.1.1.1 ⊆ q.1.2.2.1 := by
    dsimp [TR, z, claim82OneStepTargetRight, claim82OneStepStateOfChoices]
    intro a ha
    rcases Finset.mem_union.mp ha with haR | hay
    · exact hqV haR
    · have hay' : a = y.1 := by simpa using hay
      simpa [hay'] using (Finset.mem_sdiff.mp y.2).1
  have hAgreeL0 :
      claim82RestrictionAgree L TL.1.1 q.1.2.1 W.1 hBigLU hBigLW := by
    simpa [TL, z, claim82OneStepTargetLeft, claim82OneStepStateOfChoices] using hAgreeL
  have hAgreeR0 :
      claim82RestrictionAgree L TR.1.1 W.1 q.1.2.2 hBigRW hBigRV := by
    simpa [TR, z, claim82OneStepTargetRight, claim82OneStepStateOfChoices] using hAgreeR
  have hAgreeL' :
      claim82RestrictionAgree L q.1.1 q.1.2.1 W.1 hqU hqW := by
    intro C hC
    have hCL : C ∈ TL.1.1.1.powerset.filter (fun C => C.card ≤ d) :=
      claim82_supportLift hRL hC
    have h := hAgreeL0 C hCL
    simpa using h
  have hAgreeR' :
      claim82RestrictionAgree L q.1.1 W.1 q.1.2.2 hqW hqV := by
    intro C hC
    have hCR : C ∈ TR.1.1.1.powerset.filter (fun C => C.card ≤ d) :=
      claim82_supportLift hRR hC
    have h := hAgreeR0 C hCR
    simpa using h
  have hsourceAgree :
      claim82RestrictionAgree L q.1.1 q.1.2.1 q.1.2.2 hqU hqV := by
    intro C hC
    exact (hAgreeL' C hC).trans (hAgreeR' C hC)
  exact hsource hsourceAgree

/-- The `t`-carriers `X` with `R ⊆ X ⊆ U`. -/
abbrev claim82LargeOverlapChoice
    {m ell r t : ℕ} (R : claim82Carrier m r)
    (U : claim82Carrier m ell) : Type :=
  {X : claim82Carrier m t // R.1 ⊆ X.1 ∧ X.1 ⊆ U.1}

/-- The choices of the intermediate carrier `X` with `R ⊆ X ⊆ U` for a source triple `(R, U, V)`
of the large-overlap coupling. -/
abbrev claim82LargeOverlapXChoice
    {m ell r t : ℕ} (q : claim82AgreementSample m ell r) : Type :=
  claim82LargeOverlapChoice (t := t) q.1.1 q.1.2.1

/-- The choices of the intermediate carrier `Y` with `R ⊆ Y ⊆ V` for a source triple `(R, U, V)`
of the large-overlap coupling. -/
abbrev claim82LargeOverlapYChoice
    {m ell r t : ℕ} (q : claim82AgreementSample m ell r) : Type :=
  claim82LargeOverlapChoice (t := t) q.1.1 q.1.2.2

/-- The bridge carriers `W ⊇ X ∪ Y` for chosen intermediate carriers `X` and `Y`. -/
abbrev claim82LargeOverlapBridgeChoice
    {m ell r t : ℕ} (q : claim82AgreementSample m ell r)
    (x : claim82LargeOverlapXChoice (t := t) q)
    (y : claim82LargeOverlapYChoice (t := t) q) : Type :=
  {W : claim82Carrier m ell // x.1.1 ∪ y.1.1 ⊆ W.1}

/-- A state of the large-overlap coupling: a source triple `(R, U, V)` with `|R| = r`,
`t`-carriers `X` and `Y` with `R ⊆ X ⊆ U` and `R ⊆ Y ⊆ V`, and a bridge `ell`-carrier
`W ⊇ X ∪ Y`. Its two target samples are `(X, U, W)` and `(Y, W, V)`. -/
structure claim82LargeOverlapState (m ell r t : ℕ) where
  source : claim82AgreementSample m ell r
  x : claim82Carrier m t
  y : claim82Carrier m t
  bridge : claim82Carrier m ell
  hSourceX : source.1.1.1 ⊆ x.1
  hSourceY : source.1.1.1 ⊆ y.1
  hXLeft : x.1 ⊆ source.1.2.1.1
  hYRight : y.1 ⊆ source.1.2.2.1
  hXYBridge : x.1 ∪ y.1 ⊆ bridge.1

/-- The large-overlap coupling state assembled from a source triple and successive choices of
`X`, `Y` and the bridge. -/
def claim82LargeOverlapStateOfChoices
    {m ell r t : ℕ} (q : claim82AgreementSample m ell r)
    (x : claim82LargeOverlapXChoice (t := t) q)
    (y : claim82LargeOverlapYChoice (t := t) q)
    (W : claim82LargeOverlapBridgeChoice (t := t) q x y) :
    claim82LargeOverlapState m ell r t :=
  ⟨q, x.1, y.1, W.1, x.2.1, y.2.1, x.2.2, y.2.2, W.2⟩

lemma claim82_largeOverlap_choice_card
    {m ell r t : ℕ} (hrt : r ≤ t)
    (R : claim82Carrier m r) (U : claim82Carrier m ell)
    (hRU : R.1 ⊆ U.1) :
    Fintype.card (claim82LargeOverlapChoice (t := t) R U) =
      Nat.choose (ell - r) (t - r) := by
  let raw : Finset (Finset (Fin m)) :=
    (U.1.powersetCard t).filter (fun X => R.1 ⊆ X)
  let : Fintype raw :=
    Fintype.subtype raw (fun X => by simp)
  let e : claim82LargeOverlapChoice (t := t) R U ≃ raw :=
    { toFun := fun X =>
        ⟨X.1.1, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr
            ⟨X.2.2, (Finset.mem_powersetCard.mp X.1.2).2⟩,
            X.2.1⟩⟩
      invFun := fun X =>
        ⟨⟨X.1, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp
              (Finset.mem_filter.mp X.2).1).2⟩⟩,
          ⟨(Finset.mem_filter.mp X.2).2,
            (Finset.mem_powersetCard.mp
              (Finset.mem_filter.mp X.2).1).1⟩⟩
      left_inv := by intro X; rfl
      right_inv := by intro X; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  have hRcard : R.1.card = r :=
    (Finset.mem_powersetCard.mp R.2).2
  have hUcard : U.1.card = ell :=
    (Finset.mem_powersetCard.mp U.2).2
  rw [Finset.card_filter_powersetCard_subset R.1 U.1 t hRU
    (by simpa [hRcard] using hrt)]
  rw [hUcard, hRcard]

lemma claim82_largeOverlap_bridge_nonempty
    {m ell r t : ℕ} (hlarge : 2 * t - r ≤ ell)
    (hellm : ell ≤ m) (q : claim82AgreementSample m ell r)
    (x : claim82LargeOverlapXChoice (t := t) q)
    (y : claim82LargeOverlapYChoice (t := t) q) :
    Nonempty (claim82LargeOverlapBridgeChoice (t := t) q x y) := by
  have hRcard : q.1.1.1.card = r :=
    (Finset.mem_powersetCard.mp q.1.1.2).2
  have hxcard : x.1.1.card = t :=
    (Finset.mem_powersetCard.mp x.1.2).2
  have hycard : y.1.1.card = t :=
    (Finset.mem_powersetCard.mp y.1.2).2
  have hRint : q.1.1.1 ⊆ x.1.1 ∩ y.1.1 :=
    Finset.subset_inter x.2.1 y.2.1
  have hRintcard : r ≤ (x.1.1 ∩ y.1.1).card := by
    calc
      r = q.1.1.1.card := hRcard.symm
      _ ≤ (x.1.1 ∩ y.1.1).card := Finset.card_le_card hRint
  have hUnion : (x.1.1 ∪ y.1.1).card ≤ ell := by
    have hcard := Finset.card_union_add_card_inter x.1.1 y.1.1
    omega
  rw [← Fintype.card_pos_iff]
  rw [claim82_carrierContaining_subtype_card
    (A := x.1.1 ∪ y.1.1) hUnion]
  exact Nat.choose_pos (by omega)

lemma claim82_largeOverlap_nested_source_eventProb_eq_avg
    {m ell r t : ℕ} (hrt : r ≤ t) (htell : t < ell)
    (hlarge : 2 * t - r ≤ ell) (hellm : ell ≤ m)
    (E : claim82AgreementSample m ell r → Prop) :
    Probability.eventProb E =
      Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              Probability.propIndicator
                (E (claim82LargeOverlapStateOfChoices q x y W).source))))) := by
  classical
  have hsourcePos :
      0 < Fintype.card (claim82AgreementSample m ell r) := by
    rw [claim82_agreementSample_card (by omega)]
    apply Nat.mul_pos
    · exact Nat.choose_pos (by omega)
    · exact pow_pos (Nat.choose_pos (by omega)) 2
  let : Nonempty (claim82AgreementSample m ell r) :=
    Fintype.card_pos_iff.mp hsourcePos
  let : ∀ q : claim82AgreementSample m ell r,
      Nonempty (claim82LargeOverlapXChoice (t := t) q) := fun q => by
    apply Fintype.card_pos_iff.mp
    rw [claim82_largeOverlap_choice_card hrt q.1.1 q.1.2.1
      ((Finset.mem_filter.mp q.2).2.1)]
    exact Nat.choose_pos (by omega)
  let : ∀ q : claim82AgreementSample m ell r,
      Nonempty (claim82LargeOverlapYChoice (t := t) q) := fun q => by
    apply Fintype.card_pos_iff.mp
    rw [claim82_largeOverlap_choice_card hrt q.1.1 q.1.2.2
      ((Finset.mem_filter.mp q.2).2.2)]
    exact Nat.choose_pos (by omega)
  let : ∀ q : claim82AgreementSample m ell r,
      ∀ x : claim82LargeOverlapXChoice (t := t) q,
      ∀ y : claim82LargeOverlapYChoice (t := t) q,
      Nonempty (claim82LargeOverlapBridgeChoice (t := t) q x y) :=
    fun q x y => claim82_largeOverlap_bridge_nonempty hlarge hellm q x y
  calc
    Probability.eventProb E =
        Probability.avg (fun q : claim82AgreementSample m ell r =>
          Probability.propIndicator (E q)) := by
      rfl
    _ = Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              Probability.propIndicator
                (E (claim82LargeOverlapStateOfChoices q x y W).source))))) := by
      apply congrArg Probability.avg
      funext q
      simp only [claim82LargeOverlapStateOfChoices]
      simp_rw [Probability.avg_const]

set_option maxHeartbeats 1000000 in
/-- The fixed-source bridge marginal is the arbitrary-level analogue of the
one-element target bridge reindex.  Its proof uses the coordinate
permutation action only after the full `Y` and bridge averages remain
visible. -/
lemma claim82_largeOverlap_fixed_source_bridge_avg_eq_target
    {m ell r t : ℕ}
    (hrt : r ≤ t) (htell : t < ell)
    (hlarge : 2 * t - r ≤ ell) (hellm : ell ≤ m)
    (R : claim82Carrier m r) (X : claim82Carrier m t)
    (hRX : R.1 ⊆ X.1)
    (H : claim82Carrier m ell → ℝ) :
    Probability.avg (fun Y : {Y : claim82Carrier m t // R.1 ⊆ Y.1} =>
      Probability.avg (fun W : {W : claim82Carrier m ell // X.1 ∪ Y.1 ⊆ W.1} =>
        H W.1)) =
      Probability.avg (fun W : {W : claim82Carrier m ell // X.1 ⊆ W.1} => H W.1) := by
  classical
  let YType := {Y : claim82Carrier m t // R.1 ⊆ Y.1}
  let Target := {W : claim82Carrier m ell // X.1 ⊆ W.1}
  let WType : YType → Type :=
    fun Y => {W : claim82Carrier m ell // X.1 ∪ Y.1 ⊆ W.1}
  have hRcard : R.1.card = r :=
    (Finset.mem_powersetCard.mp R.2).2
  have hXcard : X.1.card = t :=
    (Finset.mem_powersetCard.mp X.2).2
  have hYCard : ∀ Y : YType, Y.1.1.card = t := by
    intro Y
    exact (Finset.mem_powersetCard.mp Y.1.2).2
  have hYTypeCard : Fintype.card YType =
      Nat.choose (m - r) (t - r) := by
    dsimp [YType]
    simpa [hRcard] using
      (claim82_carrierContaining_subtype_card (ell := t) R.1 (by
        rw [hRcard]
        omega))
  have hTargetCard : Fintype.card Target =
      Nat.choose (m - t) (ell - t) := by
    dsimp [Target]
    simpa [hXcard] using
      (claim82_carrierContaining_subtype_card (ell := ell) X.1 (by
        rw [hXcard]
        omega))
  have hUnion : ∀ Y : YType, (X.1 ∪ Y.1.1).card ≤ ell := by
    intro Y
    have hRY : R.1 ⊆ Y.1.1 := Y.2
    have hInt : r ≤ (X.1 ∩ Y.1.1).card := by
      calc
        r = R.1.card := hRcard.symm
        _ ≤ (X.1 ∩ Y.1.1).card :=
          Finset.card_le_card (Finset.subset_inter hRX hRY)
    have hUnionCard := Finset.card_union_add_card_inter X.1 Y.1.1
    rw [hXcard, hYCard Y] at hUnionCard
    omega
  have hWCard : ∀ Y : YType, Fintype.card (WType Y) =
      Nat.choose (m - (X.1 ∪ Y.1.1).card)
        (ell - (X.1 ∪ Y.1.1).card) := by
    intro Y
    dsimp [WType]
    exact claim82_carrierContaining_subtype_card
      (X.1 ∪ Y.1.1) (hUnion Y)
  have hYPos : 0 < Nat.choose (m - r) (t - r) := by
    apply Nat.choose_pos
    omega
  have hTargetPos : 0 < Nat.choose (m - t) (ell - t) := by
    apply Nat.choose_pos
    omega
  have hWPos : ∀ Y : YType, 0 < Fintype.card (WType Y) := by
    intro Y
    rw [hWCard Y]
    apply Nat.choose_pos
    omega
  let : Nonempty YType :=
    Fintype.card_pos_iff.mp (by rw [hYTypeCard]; exact hYPos)
  let : Nonempty Target :=
    Fintype.card_pos_iff.mp (by rw [hTargetCard]; exact hTargetPos)
  let : ∀ Y : YType, Nonempty (WType Y) :=
    fun Y => Fintype.card_pos_iff.mp (hWPos Y)
  let L : (Target → ℝ) → ℝ := fun f =>
    Probability.avg (fun Y : YType =>
      Probability.avg (fun W : WType Y =>
        f ⟨W.1, Finset.subset_union_left.trans W.2⟩))
  have hsum : ∀ (g : Target → Target → ℝ),
      L (fun y => ∑ x, g x y) = ∑ x, L (fun y => g x y) := by
    intro g
    dsimp [L]
    calc
      Probability.avg (fun Y : YType =>
          Probability.avg (fun W : WType Y =>
            ∑ x : Target, g x ⟨W.1, Finset.subset_union_left.trans W.2⟩)) =
          Probability.avg (fun Y : YType =>
            ∑ x : Target, Probability.avg (fun W : WType Y =>
              g x ⟨W.1, Finset.subset_union_left.trans W.2⟩)) := by
        apply Probability.avg_eq_of_const
        intro Y
        exact Probability.avg_sum_comm _
      _ = ∑ x : Target, Probability.avg (fun Y : YType =>
          Probability.avg (fun W : WType Y =>
            g x ⟨W.1, Finset.subset_union_left.trans W.2⟩)) := by
        exact Probability.avg_sum_comm _
      _ = ∑ x : Target, L (fun y => g x y) := by
        apply Finset.sum_congr rfl
        intro x hx
        rfl
  have hmul : ∀ (c : ℝ) (g : Target → ℝ),
      L (fun y => c * g y) = c * L g := by
    intro c g
    dsimp [L]
    calc
      Probability.avg (fun Y : YType =>
          Probability.avg (fun W : WType Y =>
            c * g ⟨W.1, Finset.subset_union_left.trans W.2⟩)) =
          Probability.avg (fun Y : YType =>
            c * Probability.avg (fun W : WType Y =>
              g ⟨W.1, Finset.subset_union_left.trans W.2⟩)) := by
        apply Probability.avg_eq_of_const
        intro Y
        exact Probability.avg_mul_left c _
      _ = c * Probability.avg (fun Y : YType =>
          Probability.avg (fun W : WType Y =>
            g ⟨W.1, Finset.subset_union_left.trans W.2⟩)) := by
        exact Probability.avg_mul_left c _
      _ = c * L g := by rfl
  have hone : L (fun _ => 1) = 1 := by
    dsimp [L]
    calc
      Probability.avg (fun Y : YType =>
          Probability.avg (fun _W : WType Y => (1 : ℝ))) =
          Probability.avg (fun Y : YType => (1 : ℝ)) := by
        apply Probability.avg_eq_of_const
        intro Y
        exact Probability.avg_const _
      _ = 1 := Probability.avg_const _
  have htransport : ∀ a b : Target,
      ∃ e : Equiv.Perm Target, e a = b ∧
        ∀ (g : Target → ℝ), L (fun z => g (e z)) = L g := by
    intro a b
    obtain ⟨σ, hfix, hmap⟩ :=
      claim82_target_extension_transitive X.1 a b
    have hX : X.1.image σ = X.1 := by
      apply Finset.Subset.antisymm
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, hzy⟩
        rw [← hzy, hfix y hy]
        exact hy
      · intro z hz
        exact Finset.mem_image.mpr ⟨z, hz, hfix z hz⟩
    have hR : R.1.image σ = R.1 := by
      apply Finset.Subset.antisymm
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, hzy⟩
        rw [← hzy, hfix y (hRX hy)]
        exact hy
      · intro z hz
        exact Finset.mem_image.mpr ⟨z, hz, hfix z (hRX hz)⟩
    let eY : YType ≃ YType :=
      claim82TargetPermEquiv R.1 σ hR
    let eT : Target ≃ Target :=
      claim82TargetPermEquiv X.1 σ hX
    let eW : ∀ Y : YType, WType Y ≃ WType (eY Y) := fun Y => by
      let eW0 := claim82CompletionFiberPermEquiv
        (ell := ell) σ X.1 Y.1
      have hrel : X.1.image σ ∪ Y.1.1.image σ =
          X.1 ∪ (eY Y).1.1 := by
        rw [hX]
        rfl
      refine
        { toFun := fun W => ⟨(eW0 W).1, ?_⟩
          invFun := fun W =>
            let W' : {T : claim82Carrier m ell //
                X.1.image σ ∪ Y.1.1.image σ ⊆ T.1} :=
              ⟨W.1, by rw [hrel]; exact W.2⟩
            ⟨(eW0.symm W').1, (eW0.symm W').2⟩
          left_inv := ?_
          right_inv := ?_ }
      · rw [← hrel]
        exact (eW0 W).2
      · intro W
        apply Subtype.ext
        apply Subtype.ext
        simp [eW0]
      · intro W
        apply Subtype.ext
        apply Subtype.ext
        simp [eW0]
    have heTarget : eT a = b := by
      apply Subtype.ext
      change claim82CarrierPermImage σ a.1 = b.1
      exact hmap
    have hInvariant : ∀ (g : Target → ℝ),
        L (fun z => g (eT z)) = L g := by
      intro g
      calc
        L (fun z => g (eT z)) =
            Probability.avg (fun Y : YType =>
              Probability.avg (fun W : WType Y =>
                g (eT ⟨W.1, Finset.subset_union_left.trans W.2⟩))) := by
          rfl
        _ = Probability.avg (fun Y : YType =>
              Probability.avg (fun W : WType Y =>
                g ⟨(eW Y W).1,
                  Finset.subset_union_left.trans (eW Y W).2⟩)) := by
          apply Probability.avg_eq_of_const
          intro Y
          apply Probability.avg_eq_of_const
          intro W
          apply congrArg g
          apply Subtype.ext
          rfl
        _ = Probability.avg (fun Y : YType =>
              Probability.avg (fun W : WType (eY Y) =>
                g ⟨W.1, Finset.subset_union_left.trans W.2⟩)) := by
          apply Probability.avg_eq_of_const
          intro Y
          simpa using
            (Probability.avg_equiv (eW Y)
              (fun W : WType (eY Y) =>
                g ⟨W.1, Finset.subset_union_left.trans W.2⟩))
        _ = Probability.avg (fun Y : YType =>
              Probability.avg (fun W : WType Y =>
                g ⟨W.1, Finset.subset_union_left.trans W.2⟩)) := by
          simpa using
            (Probability.avg_equiv eY
              (fun Y : YType =>
                Probability.avg (fun W : WType Y =>
                  g ⟨W.1, Finset.subset_union_left.trans W.2⟩)))
        _ = L g := by rfl
    exact ⟨eT, heTarget, hInvariant⟩
  have hInv := claim82_avg_eq_of_transitive_invariant
    L hsum hmul hone htransport
    (fun W : Target => H W.1)
  exact hInv

set_option maxHeartbeats 1000000 in
/-- The independent ell-extension `V` has a uniform t-carrier marginal when
the latter is sampled inside `V` over a fixed r-carrier `R`. -/
lemma claim82_largeOverlap_VY_avg_eq_Y_avg
    {m ell r t : ℕ} (hrt : r ≤ t) (htell : t ≤ ell)
    (hellm : ell ≤ m) (R : claim82Carrier m r)
    (G : {Y : claim82Carrier m t // R.1 ⊆ Y.1} → ℝ) :
    Probability.avg (fun V : {V : claim82Carrier m ell // R.1 ⊆ V.1} =>
      Probability.avg (fun Y : claim82LargeOverlapChoice (t := t) R V.1 =>
        G ⟨Y.1, Y.2.1⟩)) =
      Probability.avg (fun Y : {Y : claim82Carrier m t // R.1 ⊆ Y.1} => G Y) := by
  classical
  let VType := {V : claim82Carrier m ell // R.1 ⊆ V.1}
  let YType := {Y : claim82Carrier m t // R.1 ⊆ Y.1}
  let YInV (V : VType) := {Y : YType // Y.1.1 ⊆ V.1.1}
  let I : PCP.IncidenceSampler.Incidence VType YType :=
    { contains := fun (V : VType) (Y : YType) =>
        Y.1.1 ⊆ V.1.1 }
  have hRcard : R.1.card = r :=
    (Finset.mem_powersetCard.mp R.2).2
  have hVCard : Fintype.card VType = Nat.choose (m - r) (ell - r) := by
    dsimp [VType]
    simpa [hRcard] using
      (claim82_carrierContaining_subtype_card (ell := ell) R.1 (by
        rw [hRcard]
        omega))
  have hYCard : Fintype.card YType = Nat.choose (m - r) (t - r) := by
    dsimp [YType]
    simpa [hRcard] using
      (claim82_carrierContaining_subtype_card (ell := t) R.1 (by
        rw [hRcard]
        omega))
  have hVPos : 0 < Nat.choose (m - r) (ell - r) := by
    apply Nat.choose_pos
    omega
  have hYPos : 0 < Nat.choose (m - r) (t - r) := by
    apply Nat.choose_pos
    omega
  let : Nonempty VType :=
    Fintype.card_pos_iff.mp (by rw [hVCard]; exact hVPos)
  let : Nonempty YType :=
    Fintype.card_pos_iff.mp (by rw [hYCard]; exact hYPos)
  have hViewCard : ∀ V : VType,
      Fintype.card (I.ViewFiber V) = Nat.choose (ell - r) (t - r) := by
    intro V
    let eView : I.ViewFiber V ≃ claim82LargeOverlapChoice
        (t := t) R V.1 := by
      refine
        { toFun := fun Y => ⟨Y.1.1, ⟨Y.1.2, ?_⟩⟩
          invFun := fun Y => ⟨⟨Y.1, Y.2.1⟩, ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · exact Y.2
      · exact Y.2.2
      · intro Y
        apply Subtype.ext
        rfl
      · intro Y
        apply Subtype.ext
        rfl
    rw [Fintype.card_congr eView]
    exact claim82_largeOverlap_choice_card hrt R V.1 V.2
  have hPointCard : ∀ Y : YType,
      Fintype.card (I.PointFiber Y) =
        Nat.choose (m - t) (ell - t) := by
    intro Y
    let ePoint : I.PointFiber Y ≃
        {V : claim82Carrier m ell // Y.1.1 ⊆ V.1} := by
      refine
        { toFun := fun V => ⟨V.1.1, ?_⟩
          invFun := fun V => ⟨⟨V.1, ?_⟩, ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · exact V.2
      · exact Y.2.trans V.2
      · exact V.2
      · intro V
        apply Subtype.ext
        rfl
      · intro V
        apply Subtype.ext
        rfl
    rw [Fintype.card_congr ePoint]
    have hYcard : Y.1.1.card = t :=
      (Finset.mem_powersetCard.mp Y.1.2).2
    simpa [hYcard] using
      (claim82_carrierContaining_subtype_card (ell := ell) Y.1.1 (by
        rw [hYcard]
        omega))
  have hViewPos : 0 < Nat.choose (ell - r) (t - r) := by
    apply Nat.choose_pos
    omega
  have hPointPos : 0 < Nat.choose (m - t) (ell - t) := by
    apply Nat.choose_pos
    omega
  let : ∀ V : VType, Nonempty (I.ViewFiber V) := fun V =>
    Fintype.card_pos_iff.mp (by rw [hViewCard V]; exact hViewPos)
  let : ∀ Y : YType, Nonempty (I.PointFiber Y) := fun Y =>
    Fintype.card_pos_iff.mp (by rw [hPointCard Y]; exact hPointPos)
  have hview := Probability.avg_sigma_eq_avg_avg_of_card_eq
    (α := VType) (β := I.ViewFiber)
    (Nat.choose (ell - r) (t - r)) hViewCard hViewPos
    (fun V : VType => fun Y : I.ViewFiber V => G Y.1)
  have hpoint := Probability.avg_sigma_eq_avg_avg_of_card_eq
    (α := YType) (β := I.PointFiber)
    (Nat.choose (m - t) (ell - t)) hPointCard hPointPos
    (fun Y : YType => fun _V : I.PointFiber Y => G Y)
  have hequiv := Probability.avg_equiv I.viewPointEquiv
    (fun z : I.PointSample => G z.1)
  have hF : ∀ V : VType,
      Probability.avg (fun Y : I.ViewFiber V => G Y.1) =
        Probability.avg (fun Y : YInV V => G Y.1) := by
    intro V
    exact claim82_avg_fintype_invariant
      (inferInstance : Fintype (I.ViewFiber V))
      (inferInstance : Fintype (YInV V)) (fun Y => G Y.1)
  calc
    Probability.avg (fun V : {V : claim82Carrier m ell // R.1 ⊆ V.1} =>
        Probability.avg (fun Y : claim82LargeOverlapChoice (t := t) R V.1 =>
          G ⟨Y.1, Y.2.1⟩)) =
        Probability.avg (fun V : VType =>
          Probability.avg (fun Y : YInV V => G Y.1)) := by
      apply Probability.avg_eq_of_const
      intro V
      let e : claim82LargeOverlapChoice (t := t) R V.1 ≃ YInV V := by
        refine
          { toFun := fun Y => ⟨⟨Y.1, Y.2.1⟩, Y.2.2⟩
            invFun := fun Y => ⟨Y.1.1, ⟨Y.1.2, Y.2⟩⟩
            left_inv := ?_
            right_inv := ?_ }
        · intro Y
          apply Subtype.ext
          rfl
        · intro Y
          apply Subtype.ext
          rfl
      have he := Probability.avg_equiv e
        (fun Y : YInV V => G Y.1)
      simpa [YInV, e] using he
    _ = Probability.avg (fun V : VType =>
        Probability.avg (fun Y : I.ViewFiber V => G Y.1)) := by
      apply Probability.avg_eq_of_const
      intro V
      exact (hF V).symm
    _ = Probability.avg (fun z : I.ViewSample => G z.2.1) := hview.symm
    _ = Probability.avg (fun z : I.PointSample => G z.1) := by
      simpa [I, PCP.IncidenceSampler.Incidence.viewPointEquiv] using hequiv
    _ = Probability.avg (fun Y : YType =>
        Probability.avg (fun V : I.PointFiber Y => G Y)) := hpoint
    _ = Probability.avg G := by
      apply Probability.avg_eq_of_const
      intro Y
      exact Probability.avg_const _

set_option maxHeartbeats 1000000 in
/-- The outer `X ⊆ U` incidence reindex must retain the dependence on both
carriers: the target-left event still sees the source extension `U`. -/
lemma claim82_largeOverlap_outer_UX_reindex
    {m ell r t : ℕ} (hrt : r ≤ t) (htell : t ≤ ell)
    (hellm : ell ≤ m) (R : claim82Carrier m r)
    (F : (U : {U : claim82Carrier m ell // R.1 ⊆ U.1}) →
      claim82LargeOverlapChoice (t := t) R U.1 → ℝ) :
    Probability.avg (fun U : {U : claim82Carrier m ell // R.1 ⊆ U.1} =>
      Probability.avg (fun X : claim82LargeOverlapChoice (t := t) R U.1 =>
        F U X)) =
      Probability.avg (fun X : {X : claim82Carrier m t // R.1 ⊆ X.1} =>
        Probability.avg (fun U : {U : claim82Carrier m ell // X.1.1 ⊆ U.1} =>
          F ⟨U.1, X.2.trans U.2⟩
            ⟨X.1, ⟨X.2, U.2⟩⟩)) := by
  classical
  let UType := {U : claim82Carrier m ell // R.1 ⊆ U.1}
  let XType := {X : claim82Carrier m t // R.1 ⊆ X.1}
  let UExt (X : XType) := {U : claim82Carrier m ell // X.1.1 ⊆ U.1}
  let I : PCP.IncidenceSampler.Incidence UType XType :=
    { contains := fun (U : UType) (X : XType) =>
        X.1.1 ⊆ U.1.1 }
  have hRcard : R.1.card = r :=
    (Finset.mem_powersetCard.mp R.2).2
  have hUCard : Fintype.card UType = Nat.choose (m - r) (ell - r) := by
    dsimp [UType]
    simpa [hRcard] using
      (claim82_carrierContaining_subtype_card (ell := ell) R.1 (by
        rw [hRcard]
        omega))
  have hXCard : Fintype.card XType = Nat.choose (m - r) (t - r) := by
    dsimp [XType]
    simpa [hRcard] using
      (claim82_carrierContaining_subtype_card (ell := t) R.1 (by
        rw [hRcard]
        omega))
  have hUPos : 0 < Nat.choose (m - r) (ell - r) := by
    apply Nat.choose_pos
    omega
  have hXPos : 0 < Nat.choose (m - r) (t - r) := by
    apply Nat.choose_pos
    omega
  let : Nonempty UType :=
    Fintype.card_pos_iff.mp (by rw [hUCard]; exact hUPos)
  let : Nonempty XType :=
    Fintype.card_pos_iff.mp (by rw [hXCard]; exact hXPos)
  have hViewCard : ∀ U : UType,
      Fintype.card (I.ViewFiber U) = Nat.choose (ell - r) (t - r) := by
    intro U
    let eView : I.ViewFiber U ≃ claim82LargeOverlapChoice
        (t := t) R U.1 := by
      refine
        { toFun := fun X => ⟨X.1.1, ⟨X.1.2, ?_⟩⟩
          invFun := fun X => ⟨⟨X.1, X.2.1⟩, ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · exact X.2
      · exact X.2.2
      · intro X
        apply Subtype.ext
        rfl
      · intro X
        apply Subtype.ext
        rfl
    rw [Fintype.card_congr eView]
    exact claim82_largeOverlap_choice_card hrt R U.1 U.2
  have hPointCard : ∀ X : XType,
      Fintype.card (I.PointFiber X) =
        Nat.choose (m - t) (ell - t) := by
    intro X
    let ePoint : I.PointFiber X ≃ UExt X := by
      refine
        { toFun := fun U => ⟨U.1.1, ?_⟩
          invFun := fun U => ⟨⟨U.1, ?_⟩, ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · exact U.2
      · exact X.2.trans U.2
      · exact U.2
      · intro U
        apply Subtype.ext
        rfl
      · intro U
        apply Subtype.ext
        rfl
    rw [Fintype.card_congr ePoint]
    have hXcard : X.1.1.card = t :=
      (Finset.mem_powersetCard.mp X.1.2).2
    simpa [hXcard] using
      (claim82_carrierContaining_subtype_card (ell := ell) X.1.1 (by
        rw [hXcard]
        omega))
  have hViewPos : 0 < Nat.choose (ell - r) (t - r) := by
    apply Nat.choose_pos
    omega
  have hPointPos : 0 < Nat.choose (m - t) (ell - t) := by
    apply Nat.choose_pos
    omega
  let : ∀ U : UType, Nonempty (I.ViewFiber U) := fun U =>
    Fintype.card_pos_iff.mp (by rw [hViewCard U]; exact hViewPos)
  let : ∀ X : XType, Nonempty (I.PointFiber X) := fun X =>
    Fintype.card_pos_iff.mp (by rw [hPointCard X]; exact hPointPos)
  have hview := Probability.avg_sigma_eq_avg_avg_of_card_eq
    (α := UType) (β := I.ViewFiber)
    (Nat.choose (ell - r) (t - r)) hViewCard hViewPos
    (fun U : UType => fun X : I.ViewFiber U =>
      F U ⟨X.1.1, ⟨X.1.2, X.2⟩⟩)
  have hpoint := Probability.avg_sigma_eq_avg_avg_of_card_eq
    (α := XType) (β := I.PointFiber)
    (Nat.choose (m - t) (ell - t)) hPointCard hPointPos
    (fun X : XType => fun U : I.PointFiber X =>
      F ⟨U.1.1, X.2.trans U.2⟩
        ⟨X.1, ⟨X.2, U.2⟩⟩)
  have hequiv := Probability.avg_equiv I.viewPointEquiv
    (fun z : I.PointSample =>
      F ⟨z.2.1.1, z.1.2.trans z.2.2⟩
        ⟨z.1.1, ⟨z.1.2, z.2.2⟩⟩)
  calc
    Probability.avg (fun U : {U : claim82Carrier m ell // R.1 ⊆ U.1} =>
        Probability.avg (fun X : claim82LargeOverlapChoice (t := t) R U.1 =>
          F U X)) =
        Probability.avg (fun U : UType =>
          Probability.avg (fun X : I.ViewFiber U =>
            F U ⟨X.1.1, ⟨X.1.2, X.2⟩⟩)) := by
      apply Probability.avg_eq_of_const
      intro U
      let e : claim82LargeOverlapChoice (t := t) R U.1 ≃ I.ViewFiber U := by
        refine
          { toFun := fun X => ⟨⟨X.1, X.2.1⟩, X.2.2⟩
            invFun := fun X => ⟨X.1.1, ⟨X.1.2, X.2⟩⟩
            left_inv := ?_
            right_inv := ?_ }
        · intro X
          apply Subtype.ext
          rfl
        · intro X
          apply Subtype.ext
          rfl
      let f : I.ViewFiber U → ℝ := fun X =>
        F U ⟨X.1.1, ⟨X.1.2, X.2⟩⟩
      have he := Probability.avg_equiv e f
      have hchoice : ∀ X : claim82LargeOverlapChoice (t := t) R U.1,
          (⟨(e X).1.1, ⟨(e X).1.2, (e X).2⟩⟩ :
            claim82LargeOverlapChoice (t := t) R U.1) = X := by
        intro X
        apply Subtype.ext
        rfl
      calc
        Probability.avg (fun X : claim82LargeOverlapChoice (t := t) R U.1 =>
            F U X) =
            Probability.avg (fun X : claim82LargeOverlapChoice (t := t) R U.1 =>
              f (e X)) := by
          apply Probability.avg_eq_of_const
          intro X
          dsimp [f]
          exact congrArg (F U) (hchoice X).symm
        _ = Probability.avg f := he
        _ = Probability.avg (fun X : I.ViewFiber U =>
            F U ⟨X.1.1, ⟨X.1.2, X.2⟩⟩) := by rfl
    _ = Probability.avg (fun z : I.ViewSample =>
        F z.1
          ⟨z.2.1.1, ⟨z.2.1.2, z.2.2⟩⟩) := hview.symm
    _ = Probability.avg (fun z : I.PointSample =>
        F ⟨z.2.1.1, z.1.2.trans z.2.2⟩
          ⟨z.1.1, ⟨z.1.2, z.2.2⟩⟩) := by
      simpa [I, PCP.IncidenceSampler.Incidence.viewPointEquiv] using hequiv
    _ = Probability.avg (fun X : XType =>
        Probability.avg (fun U : I.PointFiber X =>
          F ⟨U.1.1, X.2.trans U.2⟩
            ⟨X.1, ⟨X.2, U.2⟩⟩)) := hpoint
    _ = Probability.avg (fun X : XType =>
        Probability.avg (fun U : UExt X =>
          F ⟨U.1, X.2.trans U.2⟩
            ⟨X.1, ⟨X.2, U.2⟩⟩)) := by
      apply Probability.avg_eq_of_const
      intro X
      let ePoint : I.PointFiber X ≃ UExt X := by
        refine
          { toFun := fun U => ⟨U.1.1, ?_⟩
            invFun := fun U => ⟨⟨U.1, ?_⟩, ?_⟩
            left_inv := ?_
            right_inv := ?_ }
        · exact U.2
        · exact X.2.trans U.2
        · exact U.2
        · intro U
          apply Subtype.ext
          rfl
        · intro U
          apply Subtype.ext
          rfl
      let f : UExt X → ℝ := fun U =>
        F ⟨U.1, X.2.trans U.2⟩
          ⟨X.1, ⟨X.2, U.2⟩⟩
      have he := Probability.avg_equiv ePoint f
      have hpointwise : ∀ U : I.PointFiber X,
          F ⟨U.1.1, X.2.trans U.2⟩
              ⟨X.1, ⟨X.2, U.2⟩⟩ =
            f (ePoint U) := by
        intro U
        dsimp [f, ePoint]
        congr
      calc
        Probability.avg (fun U : I.PointFiber X =>
            F ⟨U.1.1, X.2.trans U.2⟩
              ⟨X.1, ⟨X.2, U.2⟩⟩) =
            Probability.avg (fun U : I.PointFiber X => f (ePoint U)) := by
          apply Probability.avg_eq_of_const
          exact hpointwise
        _ = Probability.avg f := he
    _ = Probability.avg (fun X : {X : claim82Carrier m t // R.1 ⊆ X.1} =>
        Probability.avg (fun U : {U : claim82Carrier m ell // X.1.1 ⊆ U.1} =>
          F ⟨U.1, X.2.trans U.2⟩
            ⟨X.1, ⟨X.2, U.2⟩⟩)) := by
      rfl

set_option maxHeartbeats 1000000 in
/-- The common `r`-carrier has a uniform marginal after sampling a containing
`t`-carrier. -/
lemma claim82_largeOverlap_RX_avg_eq_X_avg
    {m r t : ℕ} (hrt : r ≤ t) (htm : t ≤ m)
    (G : claim82Carrier m t → ℝ) :
    Probability.avg (fun R : claim82Carrier m r =>
      Probability.avg (fun X : {X : claim82Carrier m t // R.1 ⊆ X.1} =>
        G X.1)) =
      Probability.avg G := by
  classical
  let RType := claim82Carrier m r
  let XType := claim82Carrier m t
  let I : PCP.IncidenceSampler.Incidence RType XType :=
    { contains := fun (R : RType) (X : XType) =>
        R.1 ⊆ X.1 }
  have hRCard : Fintype.card RType = Nat.choose m r := by
    dsimp [RType]
    rw [Fintype.card_coe]
    simp [claim82Carrier]
  have hXCard : Fintype.card XType = Nat.choose m t := by
    dsimp [XType]
    rw [Fintype.card_coe]
    simp [claim82Carrier]
  have hRPos : 0 < Nat.choose m r := by
    apply Nat.choose_pos
    omega
  have hXPos : 0 < Nat.choose m t := by
    apply Nat.choose_pos
    omega
  let : Nonempty RType :=
    Fintype.card_pos_iff.mp (by rw [hRCard]; exact hRPos)
  let : Nonempty XType :=
    Fintype.card_pos_iff.mp (by rw [hXCard]; exact hXPos)
  have hViewCard : ∀ R : RType,
      Fintype.card (I.ViewFiber R) = Nat.choose (m - r) (t - r) := by
    intro R
    let eView : I.ViewFiber R ≃
        {X : claim82Carrier m t // R.1 ⊆ X.1} := by
      refine
        { toFun := fun X => ⟨X.1, X.2⟩
          invFun := fun X => ⟨X.1, X.2⟩
          left_inv := ?_
          right_inv := ?_ }
      · intro X
        apply Subtype.ext
        rfl
      · intro X
        apply Subtype.ext
        rfl
    rw [Fintype.card_congr eView]
    have hRcard : R.1.card = r :=
      (Finset.mem_powersetCard.mp R.2).2
    simpa [hRcard] using
      (claim82_carrierContaining_subtype_card (ell := t) R.1 (by
        rw [hRcard]
        omega))
  have hPointCard : ∀ X : XType,
      Fintype.card (I.PointFiber X) = Nat.choose t r := by
    intro X
    let raw : Finset (Finset (Fin m)) := X.1.powersetCard r
    let : Fintype raw := Fintype.subtype raw (fun y => by simp)
    let e : I.PointFiber X ≃ raw := by
      refine
        { toFun := fun R => ⟨R.1, Finset.mem_powersetCard.mpr
              ⟨R.2, (Finset.mem_powersetCard.mp R.1.2).2⟩⟩
          invFun := fun R => ⟨⟨R.1, Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp R.2).2⟩⟩,
            (Finset.mem_powersetCard.mp R.2).1⟩
          left_inv := ?_
          right_inv := ?_ }
      · intro R
        apply Subtype.ext
        rfl
      · intro R
        apply Subtype.ext
        rfl
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
    have hXcard : X.1.card = t :=
      (Finset.mem_powersetCard.mp X.2).2
    simp [hXcard]
  have hViewPos : 0 < Nat.choose (m - r) (t - r) := by
    apply Nat.choose_pos
    omega
  have hPointPos : 0 < Nat.choose t r := by
    apply Nat.choose_pos
    omega
  let : ∀ R : RType, Nonempty (I.ViewFiber R) := fun R =>
    Fintype.card_pos_iff.mp (by rw [hViewCard R]; exact hViewPos)
  let : ∀ X : XType, Nonempty (I.PointFiber X) := fun X =>
    Fintype.card_pos_iff.mp (by rw [hPointCard X]; exact hPointPos)
  have hview := Probability.avg_sigma_eq_avg_avg_of_card_eq
    (α := RType) (β := I.ViewFiber)
    (Nat.choose (m - r) (t - r)) hViewCard hViewPos
    (fun R : RType => fun X : I.ViewFiber R => G X.1)
  have hpoint := Probability.avg_sigma_eq_avg_avg_of_card_eq
    (α := XType) (β := I.PointFiber)
    (Nat.choose t r) hPointCard hPointPos
    (fun X : XType => fun _R : I.PointFiber X => G X)
  have hequiv := Probability.avg_equiv I.viewPointEquiv
    (fun z : I.PointSample => G z.1)
  calc
    Probability.avg (fun R : claim82Carrier m r =>
        Probability.avg (fun X : {X : claim82Carrier m t // R.1 ⊆ X.1} =>
          G X.1)) =
        Probability.avg (fun R : RType =>
          Probability.avg (fun X : I.ViewFiber R => G X.1)) := by
      apply Probability.avg_eq_of_const
      intro R
      let e : {X : claim82Carrier m t // R.1 ⊆ X.1} ≃ I.ViewFiber R := by
        refine
          { toFun := fun X => ⟨X.1, X.2⟩
            invFun := fun X => ⟨X.1, X.2⟩
            left_inv := ?_
            right_inv := ?_ }
        · intro X
          apply Subtype.ext
          rfl
        · intro X
          apply Subtype.ext
          rfl
      let f : I.ViewFiber R → ℝ := fun X => G X.1
      have he := Probability.avg_equiv e f
      have hpointwise : ∀ X : {X : claim82Carrier m t // R.1 ⊆ X.1},
          G X.1 = f (e X) := by
        intro X
        dsimp [f]
        have hXeq : (e X).1 = X.1 := by
          apply Subtype.ext
          rfl
        exact congrArg G hXeq.symm
      calc
        Probability.avg (fun X : {X : claim82Carrier m t // R.1 ⊆ X.1} =>
            G X.1) =
            Probability.avg (fun X : {X : claim82Carrier m t // R.1 ⊆ X.1} =>
              f (e X)) := by
          apply Probability.avg_eq_of_const
          exact hpointwise
        _ = Probability.avg f := he
    _ = Probability.avg (fun z : I.ViewSample => G z.2.1) := hview.symm
    _ = Probability.avg (fun z : I.PointSample => G z.1) := by
      simpa [I, PCP.IncidenceSampler.Incidence.viewPointEquiv] using hequiv
    _ = Probability.avg (fun X : XType =>
        Probability.avg (fun _R : I.PointFiber X => G X)) := hpoint
    _ = Probability.avg G := by
      apply Probability.avg_eq_of_const
      intro X
      exact Probability.avg_const _

/-- The uniform source sample expands to the nested coupling variables without
changing the real-valued integrand. -/
lemma claim82_largeOverlap_source_avg_reindex
    {m ell r t : ℕ} (hrt : r ≤ t) (htell : t ≤ ell) (hellm : ell ≤ m)
    (K : claim82Carrier m t → claim82Carrier m ell → claim82Carrier m ell → ℝ) :
    Probability.avg (fun q : claim82AgreementSample m ell r =>
      Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
          Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
            K x.1 q.1.2.1 W.1)))) =
      Probability.avg (fun R : claim82Carrier m r =>
        Probability.avg (fun U : {U : claim82Carrier m ell // R.1 ⊆ U.1} =>
          Probability.avg (fun V : {V : claim82Carrier m ell // R.1 ⊆ V.1} =>
            Probability.avg (fun x : claim82LargeOverlapChoice (t := t) R U.1 =>
              Probability.avg (fun y : claim82LargeOverlapChoice (t := t) R V.1 =>
                Probability.avg (fun W : {W : claim82Carrier m ell //
                    x.1.1 ∪ y.1.1 ⊆ W.1} =>
                  K x.1 U.1 W.1)))))) := by
  classical
  let hsource : claim82AgreementSample m ell r → ℝ := fun q =>
    Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
      Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
        Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
          K x.1 q.1.2.1 W.1)))
  have hshape :
      Probability.avg (fun q : claim82AgreementSample m ell r => hsource q) =
        Probability.avg (fun q : claim82AgreementSample m ell r =>
          Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
            Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
              Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
                K x.1 q.1.2.1 W.1)))) := by
    apply Probability.avg_eq_of_const
    intro q
    rfl
  have hnested :=
    claim82_agreementSample_avg_eq_nested
      (m := m) (ell := ell) (t := r)
      (htell := hrt.trans htell) (hellm := hellm) hsource
  let Ext (R : claim82Carrier m r) : Type :=
    {S : claim82Carrier m ell // R.1 ⊆ S.1}
  let mkQ (R : claim82Carrier m r) (U V : Ext R) :
      claim82AgreementSample m ell r :=
    ⟨(R, U.1, V.1), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, U.2, V.2⟩⟩
  have hnested' :
      Probability.avg (fun q : claim82AgreementSample m ell r => hsource q) =
        Probability.avg (fun R : claim82Carrier m r =>
          Probability.avg (fun U : Ext R =>
            Probability.avg (fun V : Ext R => hsource (mkQ R U V)))) := by
    simpa [Ext, mkQ] using hnested
  rw [← hshape, hnested']

set_option maxHeartbeats 5000000 in
/-- The direct coupling has the uniform target-left marginal after the full
source, intermediate-carrier, bridge, and outer incidence reindex. -/
lemma claim82_largeOverlap_leftTarget_marginal
    {m ell r t : ℕ} (hrt : r ≤ t) (htell : t < ell)
    (hlarge : 2 * t - r ≤ ell) (hellm : ell ≤ m)
    (K : claim82Carrier m t → claim82Carrier m ell → claim82Carrier m ell → ℝ) :
    Probability.avg (fun q : claim82AgreementSample m ell r =>
      Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
          Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
            K x.1 q.1.2.1 W.1)))) =
      Probability.avg (fun X : claim82Carrier m t =>
        Probability.avg (fun U : {U : claim82Carrier m ell // X.1 ⊆ U.1} =>
          Probability.avg (fun W : {W : claim82Carrier m ell // X.1 ⊆ W.1} =>
            K X U.1 W.1))) := by
  classical
  let Ext (R : claim82Carrier m r) : Type :=
    {S : claim82Carrier m ell // R.1 ⊆ S.1}
  let XChoice (R : claim82Carrier m r) (U : Ext R) : Type :=
    claim82LargeOverlapChoice (t := t) R U.1
  let YType (R : claim82Carrier m r) : Type :=
    {Y : claim82Carrier m t // R.1 ⊆ Y.1}
  let TargetW (X : claim82Carrier m t) : Type :=
    {W : claim82Carrier m ell // X.1 ⊆ W.1}
  let B (R : claim82Carrier m r) (U V : Ext R)
      (x : XChoice R U)
      (y : claim82LargeOverlapChoice (t := t) R V.1) : ℝ :=
    Probability.avg (fun W : {W : claim82Carrier m ell //
        x.1.1 ∪ y.1.1 ⊆ W.1} => K x.1 U.1 W.1)
  let C (R : claim82Carrier m r) (U : Ext R)
      (x : XChoice R U) (Y : YType R) : ℝ :=
    Probability.avg (fun W : {W : claim82Carrier m ell //
        x.1.1 ∪ Y.1.1 ⊆ W.1} => K x.1 U.1 W.1)
  let D (R : claim82Carrier m r) (U : Ext R)
      (x : XChoice R U) : ℝ :=
    Probability.avg (fun W : TargetW x.1 => K x.1 U.1 W.1)
  let T (X : claim82Carrier m t) : ℝ :=
    Probability.avg (fun U : {U : claim82Carrier m ell // X.1 ⊆ U.1} =>
      Probability.avg (fun W : {W : claim82Carrier m ell // X.1 ⊆ W.1} =>
        K X U.1 W.1))
  let Source : ℝ :=
    Probability.avg (fun q : claim82AgreementSample m ell r =>
      Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
          Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
            K x.1 q.1.2.1 W.1))))
  let Expanded : ℝ :=
    Probability.avg (fun R : claim82Carrier m r =>
      Probability.avg (fun U : Ext R =>
        Probability.avg (fun V : Ext R =>
          Probability.avg (fun x : XChoice R U =>
            Probability.avg (fun y : claim82LargeOverlapChoice (t := t) R V.1 =>
              B R U V x y)))))
  let Swapped : ℝ :=
    Probability.avg (fun R : claim82Carrier m r =>
      Probability.avg (fun U : Ext R =>
        Probability.avg (fun x : XChoice R U =>
          Probability.avg (fun V : Ext R =>
            Probability.avg (fun y : claim82LargeOverlapChoice (t := t) R V.1 =>
              B R U V x y)))))
  let YMarginal : ℝ :=
    Probability.avg (fun R : claim82Carrier m r =>
      Probability.avg (fun U : Ext R =>
        Probability.avg (fun x : XChoice R U =>
          Probability.avg (fun Y : YType R => C R U x Y))))
  let BridgeMarginal : ℝ :=
    Probability.avg (fun R : claim82Carrier m r =>
      Probability.avg (fun U : Ext R =>
        Probability.avg (fun x : XChoice R U => D R U x)))
  let Outer : ℝ :=
    Probability.avg (fun R : claim82Carrier m r =>
      Probability.avg (fun X : {X : claim82Carrier m t // R.1 ⊆ X.1} =>
        Probability.avg (fun U : {U : claim82Carrier m ell // X.1.1 ⊆ U.1} =>
          D R ⟨U.1, X.2.trans U.2⟩
            ⟨X.1, ⟨X.2, U.2⟩⟩)))
  let XR : ℝ :=
    Probability.avg (fun R : claim82Carrier m r =>
      Probability.avg (fun X : {X : claim82Carrier m t // R.1 ⊆ X.1} => T X.1))
  let Target : ℝ := Probability.avg T
  have hsource := claim82_largeOverlap_source_avg_reindex
    hrt htell.le hellm K
  have hsource' : Source = Expanded := by
    simpa [Source, Expanded, B] using hsource
  have hswap :
      ∀ (R : claim82Carrier m r) (U : Ext R),
        Probability.avg (fun V : Ext R =>
          Probability.avg (fun x : XChoice R U =>
            Probability.avg (fun y : claim82LargeOverlapChoice (t := t) R V.1 =>
              B R U V x y))) =
        Probability.avg (fun x : XChoice R U =>
          Probability.avg (fun V : Ext R =>
            Probability.avg (fun y : claim82LargeOverlapChoice (t := t) R V.1 =>
              B R U V x y))) := by
    intro R U
    have hRcard : R.1.card = r :=
      (Finset.mem_powersetCard.mp R.2).2
    have hExtCard : Fintype.card (Ext R) = Nat.choose (m - r) (ell - r) := by
      dsimp [Ext]
      simpa [hRcard] using
        (claim82_carrierContaining_subtype_card (ell := ell) R.1 (by
          rw [hRcard]
          omega))
    have hExtPos : 0 < Nat.choose (m - r) (ell - r) := by
      apply Nat.choose_pos
      omega
    let : Nonempty (Ext R) :=
      Fintype.card_pos_iff.mp (by rw [hExtCard]; exact hExtPos)
    have hXCard : Fintype.card (XChoice R U) =
        Nat.choose (ell - r) (t - r) := by
      dsimp [XChoice]
      exact claim82_largeOverlap_choice_card hrt R U.1 U.2
    have hXPos : 0 < Nat.choose (ell - r) (t - r) := by
      apply Nat.choose_pos
      omega
    let : Nonempty (XChoice R U) :=
      Fintype.card_pos_iff.mp (by rw [hXCard]; exact hXPos)
    let H : Ext R → (XChoice R U) → ℝ := fun V x =>
      Probability.avg (fun y : claim82LargeOverlapChoice (t := t) R V.1 =>
        B R U V x y)
    have hp1 :
        Probability.avg (fun V : Ext R => Probability.avg (fun x : XChoice R U => H V x)) =
          Probability.avg (fun z : Ext R × XChoice R U => H z.1 z.2) :=
      (Probability.avg_prod_eq_avg_avg (fun V x => H V x)).symm
    have hp2 :
        Probability.avg (fun z : XChoice R U × Ext R => H z.2 z.1) =
          Probability.avg (fun x : XChoice R U =>
            Probability.avg (fun V : Ext R => H V x)) := by
      exact Probability.avg_prod_eq_avg_avg (fun x V => H V x)
    let e : (Ext R × XChoice R U) ≃ (XChoice R U × Ext R) :=
      Equiv.prodComm _ _
    have he :
        Probability.avg (fun z : Ext R × XChoice R U => H z.1 z.2) =
          Probability.avg (fun z : XChoice R U × Ext R => H z.2 z.1) := by
      simpa [e] using Probability.avg_equiv e
        (fun z : XChoice R U × Ext R => H z.2 z.1)
    calc
      Probability.avg (fun V : Ext R =>
          Probability.avg (fun x : XChoice R U =>
            Probability.avg (fun y : claim82LargeOverlapChoice (t := t) R V.1 =>
              B R U V x y))) =
          Probability.avg (fun V : Ext R => Probability.avg (fun x : XChoice R U => H V x)) := by
        rfl
      _ = Probability.avg (fun z : Ext R × XChoice R U => H z.1 z.2) := hp1
      _ = Probability.avg (fun z : XChoice R U × Ext R => H z.2 z.1) := he
      _ = Probability.avg (fun x : XChoice R U =>
          Probability.avg (fun V : Ext R => H V x)) := hp2
      _ = Probability.avg (fun x : XChoice R U =>
          Probability.avg (fun V : Ext R =>
            Probability.avg (fun y : claim82LargeOverlapChoice (t := t) R V.1 =>
              B R U V x y))) := by
        rfl
  have hswap' : Expanded = Swapped := by
    dsimp [Expanded, Swapped]
    apply Probability.avg_eq_of_const
    intro R
    apply Probability.avg_eq_of_const
    intro U
    exact hswap R U
  have hVY :
      ∀ (R : claim82Carrier m r) (U : Ext R) (x : XChoice R U),
        Probability.avg (fun V : Ext R =>
          Probability.avg (fun y : claim82LargeOverlapChoice (t := t) R V.1 =>
            B R U V x y)) =
        Probability.avg (fun Y : YType R => C R U x Y) := by
    intro R U x
    let G : YType R → ℝ := fun Y => C R U x Y
    have h := claim82_largeOverlap_VY_avg_eq_Y_avg
      hrt htell.le hellm R G
    simpa [Ext, YType, B, C, G] using h
  have hVY' : Swapped = YMarginal := by
    dsimp [Swapped, YMarginal]
    apply Probability.avg_eq_of_const
    intro R
    apply Probability.avg_eq_of_const
    intro U
    apply Probability.avg_eq_of_const
    intro x
    exact hVY R U x
  have hbridge :
      ∀ (R : claim82Carrier m r) (U : Ext R) (x : XChoice R U),
        Probability.avg (fun Y : YType R => C R U x Y) = D R U x := by
    intro R U x
    simpa [YType, TargetW, C, D] using
      (claim82_largeOverlap_fixed_source_bridge_avg_eq_target
        hrt htell hlarge hellm R x.1 x.2.1
        (fun W : claim82Carrier m ell => K x.1 U.1 W))
  have hbridge' : YMarginal = BridgeMarginal := by
    dsimp [YMarginal, BridgeMarginal]
    apply Probability.avg_eq_of_const
    intro R
    apply Probability.avg_eq_of_const
    intro U
    apply Probability.avg_eq_of_const
    intro x
    exact hbridge R U x
  have houter :
      ∀ (R : claim82Carrier m r),
        Probability.avg (fun U : Ext R =>
          Probability.avg (fun x : XChoice R U => D R U x)) =
        Probability.avg (fun X : {X : claim82Carrier m t // R.1 ⊆ X.1} =>
          Probability.avg (fun U : {U : claim82Carrier m ell // X.1.1 ⊆ U.1} =>
            D R ⟨U.1, X.2.trans U.2⟩
              ⟨X.1, ⟨X.2, U.2⟩⟩)) := by
    intro R
    let F : (U : Ext R) → XChoice R U → ℝ := fun U x => D R U x
    have h := claim82_largeOverlap_outer_UX_reindex
      hrt htell.le hellm R F
    simpa [Ext, XChoice, D, TargetW, F] using h
  have houter' : BridgeMarginal = Outer := by
    dsimp [BridgeMarginal, Outer]
    apply Probability.avg_eq_of_const
    intro R
    exact houter R
  have houterXR : Outer = XR := by
    dsimp [Outer, XR, T, D, TargetW]
  have htm : t ≤ m := by omega
  have hRX : XR = Target := by
    dsimp [XR, Target]
    exact claim82_largeOverlap_RX_avg_eq_X_avg hrt htm T
  have hchain : Source = Target :=
    hsource'.trans (hswap'.trans (hVY'.trans
      (hbridge'.trans (houter'.trans (houterXR.trans hRX)))))
  simpa [Source, Target, T] using hchain

/-- The left target sample `(X, U, W)` of a large-overlap coupling state. -/
def claim82LargeOverlapTargetLeft
    {m ell r t : ℕ} (z : claim82LargeOverlapState m ell r t) :
    claim82AgreementSample m ell t := by
  refine ⟨(z.x, z.source.1.2.1, z.bridge), ?_⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, z.hXLeft,
    Finset.subset_union_left.trans z.hXYBridge⟩

/-- The right target sample `(Y, W, V)` of a large-overlap coupling state. -/
def claim82LargeOverlapTargetRight
    {m ell r t : ℕ} (z : claim82LargeOverlapState m ell r t) :
    claim82AgreementSample m ell t := by
  refine ⟨(z.y, z.bridge, z.source.1.2.2), ?_⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,
    Finset.subset_union_right.trans z.hXYBridge, z.hYRight⟩

lemma claim82_largeOverlap_disagreement_subset
    {m ell r t d : ℕ} {Alpha : Type*}
    (L : claim82LocalFamily m ell d Alpha)
    (z : claim82LargeOverlapState m ell r t) :
    claim82Disagreement L z.source →
      claim82Disagreement L (claim82LargeOverlapTargetLeft z) ∨
      claim82Disagreement L (claim82LargeOverlapTargetRight z) := by
  intro hsource
  by_contra htargets
  have hnotL : ¬ claim82Disagreement L (claim82LargeOverlapTargetLeft z) := by
    intro hL
    apply htargets
    exact Or.inl hL
  have hnotR : ¬ claim82Disagreement L (claim82LargeOverlapTargetRight z) := by
    intro hR
    apply htargets
    exact Or.inr hR
  have hAgreeL :
      claim82RestrictionAgree L
        (claim82LargeOverlapTargetLeft z).1.1
        (claim82LargeOverlapTargetLeft z).1.2.1
        (claim82LargeOverlapTargetLeft z).1.2.2
        (Finset.mem_filter.mp (claim82LargeOverlapTargetLeft z).2).2.1
        (Finset.mem_filter.mp (claim82LargeOverlapTargetLeft z).2).2.2 := by
    exact Classical.not_not.mp (by
      simpa [claim82Disagreement] using hnotL)
  have hAgreeR :
      claim82RestrictionAgree L
        (claim82LargeOverlapTargetRight z).1.1
        (claim82LargeOverlapTargetRight z).1.2.1
        (claim82LargeOverlapTargetRight z).1.2.2
        (Finset.mem_filter.mp (claim82LargeOverlapTargetRight z).2).2.1
        (Finset.mem_filter.mp (claim82LargeOverlapTargetRight z).2).2.2 := by
    exact Classical.not_not.mp (by
      simpa [claim82Disagreement] using hnotR)
  have hRX : z.source.1.1.1 ⊆
      (claim82LargeOverlapTargetLeft z).1.1.1 := by
    dsimp [claim82LargeOverlapTargetLeft]
    exact z.hSourceX
  have hXW : (claim82LargeOverlapTargetLeft z).1.1.1 ⊆ z.bridge.1 := by
    dsimp [claim82LargeOverlapTargetLeft]
    exact Finset.subset_union_left.trans z.hXYBridge
  have hRY : z.source.1.1.1 ⊆
      (claim82LargeOverlapTargetRight z).1.1.1 := by
    dsimp [claim82LargeOverlapTargetRight]
    exact z.hSourceY
  have hYW : (claim82LargeOverlapTargetRight z).1.1.1 ⊆ z.bridge.1 := by
    dsimp [claim82LargeOverlapTargetRight]
    exact Finset.subset_union_right.trans z.hXYBridge
  have hRU : z.source.1.1.1 ⊆ z.source.1.2.1.1 :=
    (Finset.mem_filter.mp z.source.2).2.1
  have hRV : z.source.1.1.1 ⊆ z.source.1.2.2.1 :=
    (Finset.mem_filter.mp z.source.2).2.2
  have hAgreeL' :
      claim82RestrictionAgree L z.source.1.1 z.source.1.2.1 z.bridge hRU
        (hRX.trans hXW) := by
    intro C hC
    have hCX : C ∈
        (claim82LargeOverlapTargetLeft z).1.1.1.powerset.filter
          (fun C => C.card ≤ d) :=
      claim82_supportLift hRX hC
    have h := hAgreeL C hCX
    simpa [claim82LargeOverlapTargetLeft] using h
  have hAgreeR' :
      claim82RestrictionAgree L z.source.1.1 z.bridge z.source.1.2.2
        (hRY.trans hYW) hRV := by
    intro C hC
    have hCY : C ∈
        (claim82LargeOverlapTargetRight z).1.1.1.powerset.filter
          (fun C => C.card ≤ d) :=
      claim82_supportLift hRY hC
    have h := hAgreeR C hCY
    simpa [claim82LargeOverlapTargetRight] using h
  exact hsource (fun C hC => (hAgreeL' C hC).trans (hAgreeR' C hC))

set_option maxHeartbeats 5000000 in
/-- The arbitrary-integrand marginal specializes to the target-left event
without expanding the disagreement predicate. -/
lemma claim82_largeOverlap_nested_targetLeft_eventProb_eq_avg
    {m ell r t : ℕ} (hrt : r ≤ t) (htell : t < ell)
    (hlarge : 2 * t - r ≤ ell) (hellm : ell ≤ m)
    (E : claim82AgreementSample m ell t → Prop) :
    Probability.eventProb E =
      Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              Probability.propIndicator
                (E (claim82LargeOverlapTargetLeft
                  (claim82LargeOverlapStateOfChoices q x y W))))))) := by
  classical
  let K : claim82Carrier m t → claim82Carrier m ell →
      claim82Carrier m ell → ℝ := fun X U W =>
    if hX : X.1 ⊆ U.1 then
      if hW : X.1 ⊆ W.1 then
        Probability.propIndicator (E
          ⟨(X, U, W), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hX, hW⟩⟩)
      else 0
    else 0
  have hsource := claim82_largeOverlap_leftTarget_marginal
    hrt htell hlarge hellm K
  have hcanonical : ∀ (X : claim82Carrier m t)
      (U : {U : claim82Carrier m ell // X.1 ⊆ U.1})
      (W : {W : claim82Carrier m ell // X.1 ⊆ W.1}),
      K X U.1 W.1 =
        Probability.propIndicator (E
          ⟨(X, U.1, W.1), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, U.2, W.2⟩⟩) := by
    intro X U W
    simp [K, U.2, W.2]
  have hpoint : ∀ (q : claim82AgreementSample m ell r)
      (x : claim82LargeOverlapXChoice (t := t) q)
      (y : claim82LargeOverlapYChoice (t := t) q)
      (W : claim82LargeOverlapBridgeChoice (t := t) q x y),
      K x.1 q.1.2.1 W.1 =
        Probability.propIndicator
          (E (claim82LargeOverlapTargetLeft
            (claim82LargeOverlapStateOfChoices q x y W))) := by
    intro q x y W
    have hxU : x.1.1 ⊆ q.1.2.1.1 := x.2.2
    have hxW : x.1.1 ⊆ W.1.1 :=
      Finset.subset_union_left.trans W.2
    simp [K, hxU, hxW, claim82LargeOverlapTargetLeft,
      claim82LargeOverlapStateOfChoices]
  have hsource_pointwise :
      Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              Probability.propIndicator
                (E (claim82LargeOverlapTargetLeft
                  (claim82LargeOverlapStateOfChoices q x y W))))))) =
      Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              K x.1 q.1.2.1 W.1)))) := by
    apply congrArg Probability.avg
    funext q
    apply Probability.avg_eq_of_const
    intro x
    apply Probability.avg_eq_of_const
    intro y
    apply Probability.avg_eq_of_const
    intro W
    exact (hpoint q x y W).symm
  have htarget_indicator :
      Probability.eventProb E =
        Probability.avg (fun q : claim82AgreementSample m ell t =>
          Probability.propIndicator (E q)) := by
    unfold Probability.eventProb
    apply Probability.avg_eq_of_const
    intro q
    simp [Probability.propIndicator]
  have htarget_nested :=
    claim82_agreementSample_avg_eq_nested
      (m := m) (ell := ell) (t := t)
      (htell := htell.le) (hellm := hellm)
      (fun q : claim82AgreementSample m ell t =>
        Probability.propIndicator (E q))
  have htarget_pointwise :
      Probability.avg (fun X : claim82Carrier m t =>
        Probability.avg (fun U : {U : claim82Carrier m ell // X.1 ⊆ U.1} =>
          Probability.avg (fun W : {W : claim82Carrier m ell // X.1 ⊆ W.1} =>
            Probability.propIndicator (E
              ⟨(X, U.1, W.1), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, U.2, W.2⟩⟩)))) =
      Probability.avg (fun X : claim82Carrier m t =>
        Probability.avg (fun U : {U : claim82Carrier m ell // X.1 ⊆ U.1} =>
          Probability.avg (fun W : {W : claim82Carrier m ell // X.1 ⊆ W.1} =>
            K X U.1 W.1))) := by
    apply Probability.avg_eq_of_const
    intro X
    apply Probability.avg_eq_of_const
    intro U
    apply Probability.avg_eq_of_const
    intro W
    exact (hcanonical X U W).symm
  calc
    Probability.eventProb E =
        Probability.avg (fun q : claim82AgreementSample m ell t =>
          Probability.propIndicator (E q)) := htarget_indicator
    _ = Probability.avg (fun X : claim82Carrier m t =>
        Probability.avg (fun U : {U : claim82Carrier m ell // X.1 ⊆ U.1} =>
          Probability.avg (fun W : {W : claim82Carrier m ell // X.1 ⊆ W.1} =>
            Probability.propIndicator (E
              ⟨(X, U.1, W.1), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, U.2, W.2⟩⟩)))) := by
      simpa using htarget_nested
    _ = Probability.avg (fun X : claim82Carrier m t =>
        Probability.avg (fun U : {U : claim82Carrier m ell // X.1 ⊆ U.1} =>
          Probability.avg (fun W : {W : claim82Carrier m ell // X.1 ⊆ W.1} =>
            K X U.1 W.1))) := htarget_pointwise
    _ = Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              K x.1 q.1.2.1 W.1)))) := hsource.symm
    _ = Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              Probability.propIndicator
                (E (claim82LargeOverlapTargetLeft
                  (claim82LargeOverlapStateOfChoices q x y W))))))) :=
      hsource_pointwise.symm

/-- The swap `(T, S₁, S₂) ↦ (T, S₂, S₁)` of the two carriers of an agreement sample. -/
def claim82AgreementSample_swap
    {m ell t : ℕ} (q : claim82AgreementSample m ell t) :
    claim82AgreementSample m ell t := by
  refine ⟨(q.1.1, q.1.2.2, q.1.2.1), ?_⟩
  rcases Finset.mem_filter.mp q.2 with ⟨_, hq1, hq2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2, hq1⟩

/-- `claim82AgreementSample_swap` as an involutive equivalence. -/
noncomputable def claim82AgreementSample_swapEquiv
    {m ell t : ℕ} :
    claim82AgreementSample m ell t ≃ claim82AgreementSample m ell t :=
  { toFun := claim82AgreementSample_swap
    invFun := claim82AgreementSample_swap
    left_inv := by intro q; apply Subtype.ext; rfl
    right_inv := by intro q; apply Subtype.ext; rfl }

set_option maxHeartbeats 5000000 in
lemma claim82_largeOverlap_inner_swap
    {m ell r t : ℕ} (hrt : r ≤ t) (htell : t < ell)
    (E : claim82AgreementSample m ell t → Prop) :
    Probability.avg (fun q : claim82AgreementSample m ell r =>
      Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
          Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
            Probability.propIndicator
              (E (claim82AgreementSample_swap
                (claim82LargeOverlapTargetLeft
                  (claim82LargeOverlapStateOfChoices q x y W)))))))) =
    Probability.avg (fun q : claim82AgreementSample m ell r =>
      Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
          Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
            Probability.propIndicator
              (E (claim82LargeOverlapTargetRight
                (claim82LargeOverlapStateOfChoices q x y W))))))) := by
  classical
  let inner : claim82AgreementSample m ell r → ℝ := fun q =>
    Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
      Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
        Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
          Probability.propIndicator
            (E (claim82AgreementSample_swap
              (claim82LargeOverlapTargetLeft
                (claim82LargeOverlapStateOfChoices q x y W)))))))
  let rightInner : claim82AgreementSample m ell r → ℝ := fun q =>
    Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
      Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
        Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
          Probability.propIndicator
            (E (claim82LargeOverlapTargetRight
              (claim82LargeOverlapStateOfChoices q x y W))))))
  have hinner : ∀ q : claim82AgreementSample m ell r,
      inner (claim82AgreementSample_swap q) = rightInner q := by
    intro q
    let eX (q : claim82AgreementSample m ell r) :
        claim82LargeOverlapYChoice (t := t) q ≃
          claim82LargeOverlapXChoice (t := t)
            (claim82AgreementSample_swap q) :=
      { toFun := fun y => ⟨y.1, y.2⟩
        invFun := fun y => ⟨y.1, y.2⟩
        left_inv := by intro y; apply Subtype.ext; rfl
        right_inv := by intro y; apply Subtype.ext; rfl }
    let eY (q : claim82AgreementSample m ell r) :
        claim82LargeOverlapXChoice (t := t) q ≃
          claim82LargeOverlapYChoice (t := t)
            (claim82AgreementSample_swap q) :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := by intro x; apply Subtype.ext; rfl
        right_inv := by intro x; apply Subtype.ext; rfl }
    let eW (q : claim82AgreementSample m ell r)
        (x : claim82LargeOverlapXChoice (t := t) q)
        (y : claim82LargeOverlapYChoice (t := t) q) :
        claim82LargeOverlapBridgeChoice (t := t) q x y ≃
          claim82LargeOverlapBridgeChoice (t := t)
            (claim82AgreementSample_swap q) (eX q y) (eY q x) :=
      { toFun := fun W =>
          ⟨W.1, by simpa [eX, eY, Finset.union_comm] using W.2⟩
        invFun := fun W =>
          ⟨W.1, by simpa [eX, eY, Finset.union_comm] using W.2⟩
        left_inv := by intro W; apply Subtype.ext; rfl
        right_inv := by intro W; apply Subtype.ext; rfl }
    have hstate (x : claim82LargeOverlapXChoice (t := t) q)
        (y : claim82LargeOverlapYChoice (t := t) q)
        (W : claim82LargeOverlapBridgeChoice (t := t) q x y) :
        claim82AgreementSample_swap
            (claim82LargeOverlapTargetLeft
              (claim82LargeOverlapStateOfChoices
                (claim82AgreementSample_swap q) (eX q y) (eY q x)
                  (eW q x y W))) =
          claim82LargeOverlapTargetRight
            (claim82LargeOverlapStateOfChoices q x y W) := by
      apply Subtype.ext
      rfl
    let rightKernel : claim82LargeOverlapYChoice (t := t) q →
        claim82LargeOverlapXChoice (t := t) q → ℝ := fun y x =>
      Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
        Probability.propIndicator
          (E (claim82LargeOverlapTargetRight
            (claim82LargeOverlapStateOfChoices q x y W))))
    let swappedKernel : claim82LargeOverlapXChoice (t := t)
          (claim82AgreementSample_swap q) →
        claim82LargeOverlapYChoice (t := t)
          (claim82AgreementSample_swap q) → ℝ := fun x y =>
      Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t)
          (claim82AgreementSample_swap q) x y =>
        Probability.propIndicator
          (E (claim82AgreementSample_swap
            (claim82LargeOverlapTargetLeft
              (claim82LargeOverlapStateOfChoices
                (claim82AgreementSample_swap q) x y W)))))
    have hXcard : Fintype.card
        (claim82LargeOverlapXChoice (t := t) q) =
        Nat.choose (ell - r) (t - r) :=
      claim82_largeOverlap_choice_card hrt q.1.1 q.1.2.1
        (Finset.mem_filter.mp q.2).2.1
    have hYcard : Fintype.card
        (claim82LargeOverlapYChoice (t := t) q) =
        Nat.choose (ell - r) (t - r) :=
      claim82_largeOverlap_choice_card hrt q.1.1 q.1.2.2
        (Finset.mem_filter.mp q.2).2.2
    have hchoicePos : 0 < Nat.choose (ell - r) (t - r) := by
      apply Nat.choose_pos
      omega
    let : Nonempty (claim82LargeOverlapXChoice (t := t) q) :=
      Fintype.card_pos_iff.mp (by rw [hXcard]; exact hchoicePos)
    let : Nonempty (claim82LargeOverlapYChoice (t := t) q) :=
      Fintype.card_pos_iff.mp (by rw [hYcard]; exact hchoicePos)
    have hxy :
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
          Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
            rightKernel y x)) =
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            rightKernel y x)) := by
      let e : (claim82LargeOverlapYChoice (t := t) q ×
          claim82LargeOverlapXChoice (t := t) q) ≃
          (claim82LargeOverlapXChoice (t := t) q ×
            claim82LargeOverlapYChoice (t := t) q) :=
        Equiv.prodComm _ _
      calc
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
              rightKernel y x)) =
            Probability.avg (fun z :
                claim82LargeOverlapYChoice (t := t) q ×
                  claim82LargeOverlapXChoice (t := t) q =>
              rightKernel z.1 z.2) := by
          exact (Probability.avg_prod_eq_avg_avg (fun y x => rightKernel y x)).symm
        _ = Probability.avg (fun z :
              claim82LargeOverlapXChoice (t := t) q ×
                claim82LargeOverlapYChoice (t := t) q =>
              rightKernel z.2 z.1) := by
          simpa [e] using
            Probability.avg_equiv e
              (fun z :
                claim82LargeOverlapXChoice (t := t) q ×
                  claim82LargeOverlapYChoice (t := t) q =>
                rightKernel z.2 z.1)
        _ = Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
            Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
              rightKernel y x)) :=
          Probability.avg_prod_eq_avg_avg
            (α := claim82LargeOverlapXChoice (t := t) q)
            (β := claim82LargeOverlapYChoice (t := t) q)
            (fun x y => rightKernel y x)
    have hx :
        Probability.avg (fun x :
            claim82LargeOverlapXChoice (t := t)
              (claim82AgreementSample_swap q) =>
          Probability.avg (fun y :
              claim82LargeOverlapYChoice (t := t)
                (claim82AgreementSample_swap q) =>
            swappedKernel x y)) =
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
          Probability.avg (fun y' :
              claim82LargeOverlapYChoice (t := t)
                (claim82AgreementSample_swap q) =>
            swappedKernel (eX q y) y')) := by
      let f : claim82LargeOverlapXChoice (t := t)
          (claim82AgreementSample_swap q) → ℝ := fun x =>
        Probability.avg (fun y :
          claim82LargeOverlapYChoice (t := t)
            (claim82AgreementSample_swap q) => swappedKernel x y)
      have he := (Probability.avg_equiv (eX q) f).symm
      simpa [f] using he
    have hy :
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
          Probability.avg (fun y' :
              claim82LargeOverlapYChoice (t := t)
                (claim82AgreementSample_swap q) =>
            swappedKernel (eX q y) y')) =
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
          Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
            swappedKernel (eX q y) (eY q x))) := by
      apply Probability.avg_eq_of_const
      intro y
      let f : claim82LargeOverlapYChoice (t := t)
          (claim82AgreementSample_swap q) → ℝ := fun y' =>
        swappedKernel (eX q y) y'
      have he := (Probability.avg_equiv (eY q) f).symm
      simpa [f] using he
    have hw :
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
          Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
            Probability.avg (fun W' :
                claim82LargeOverlapBridgeChoice (t := t)
                  (claim82AgreementSample_swap q) (eX q y) (eY q x) =>
              Probability.propIndicator
                (E (claim82AgreementSample_swap
                  (claim82LargeOverlapTargetLeft
                    (claim82LargeOverlapStateOfChoices
                    (claim82AgreementSample_swap q) (eX q y) (eY q x) W'))))))) =
        Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
          Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              Probability.propIndicator
                (E (claim82LargeOverlapTargetRight
                  (claim82LargeOverlapStateOfChoices q x y W)))))) := by
      apply Probability.avg_eq_of_const
      intro y
      apply Probability.avg_eq_of_const
      intro x
      let f : claim82LargeOverlapBridgeChoice (t := t)
          (claim82AgreementSample_swap q) (eX q y) (eY q x) → ℝ :=
        fun W' =>
          Probability.propIndicator
            (E (claim82AgreementSample_swap
              (claim82LargeOverlapTargetLeft
                (claim82LargeOverlapStateOfChoices
                  (claim82AgreementSample_swap q) (eX q y) (eY q x) W'))))
      have he := (Probability.avg_equiv (eW q x y) f).symm
      calc
        Probability.avg (fun W' =>
            f W') =
            Probability.avg (fun W => f (eW q x y W)) := by
          simpa using he
        _ = Probability.avg (fun W =>
              Probability.propIndicator
                (E (claim82LargeOverlapTargetRight
                  (claim82LargeOverlapStateOfChoices q x y W)))) := by
          apply Probability.avg_eq_of_const
          intro W
          have hval := congrArg
            (fun z : claim82AgreementSample m ell t =>
              Probability.propIndicator (E z))
            (hstate x y W)
          simpa [f] using hval
    have hinner' :
        inner (claim82AgreementSample_swap q) = rightInner q := by
      calc
        inner (claim82AgreementSample_swap q) =
            Probability.avg (fun x :
                claim82LargeOverlapXChoice (t := t)
                  (claim82AgreementSample_swap q) =>
              Probability.avg (fun y :
                  claim82LargeOverlapYChoice (t := t)
                    (claim82AgreementSample_swap q) =>
                swappedKernel x y)) := by
          rfl
        _ = Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun y' :
                claim82LargeOverlapYChoice (t := t)
                  (claim82AgreementSample_swap q) =>
              swappedKernel (eX q y) y')) := hx
        _ = Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
              swappedKernel (eX q y) (eY q x))) := hy
        _ = Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
              rightKernel y x)) := hw
        _ = Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
            Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
              rightKernel y x)) := hxy
        _ = rightInner q := by
          rfl
    exact hinner'
  have hqswap :
      Probability.avg (fun q : claim82AgreementSample m ell r => inner q) =
        Probability.avg (fun q : claim82AgreementSample m ell r =>
          inner (claim82AgreementSample_swap q)) := by
    have hAvg := Probability.avg_equiv
      (claim82AgreementSample_swapEquiv (m := m) (ell := ell) (t := r))
      (fun q : claim82AgreementSample m ell r => inner q)
    simpa [claim82AgreementSample_swapEquiv, claim82AgreementSample_swap] using hAvg.symm
  have hinner_avg :
      Probability.avg (fun q : claim82AgreementSample m ell r => inner q) =
        Probability.avg (fun q : claim82AgreementSample m ell r => rightInner q) := by
    calc
      Probability.avg (fun q : claim82AgreementSample m ell r => inner q) =
          Probability.avg (fun q : claim82AgreementSample m ell r =>
            inner (claim82AgreementSample_swap q)) := hqswap
      _ = Probability.avg (fun q : claim82AgreementSample m ell r => rightInner q) := by
        apply congrArg Probability.avg
        funext q
        exact hinner q
  simpa [inner, rightInner] using hinner_avg

set_option maxHeartbeats 5000000 in
lemma claim82_largeOverlap_nested_targetRight_eventProb_eq_avg
    {m ell r t : ℕ} (hrt : r ≤ t) (htell : t < ell)
    (hlarge : 2 * t - r ≤ ell) (hellm : ell ≤ m)
    (E : claim82AgreementSample m ell t → Prop) :
    Probability.eventProb E =
      Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              Probability.propIndicator
                (E (claim82LargeOverlapTargetRight
                  (claim82LargeOverlapStateOfChoices q x y W))))))) := by
  classical
  let Eswap : claim82AgreementSample m ell t → Prop := fun q =>
    E (claim82AgreementSample_swap q)
  have hEventSwap : Probability.eventProb E = Probability.eventProb Eswap := by
    apply Probability.eventProb_equiv
      (claim82AgreementSample_swapEquiv (m := m) (ell := ell) (t := t))
    intro q
    have hsq : claim82AgreementSample_swap
        (claim82AgreementSample_swap q) = q := by
      apply Subtype.ext
      rfl
    change E q ↔ E (claim82AgreementSample_swap
      (claim82AgreementSample_swap q))
    rw [hsq]
  have hleft := claim82_largeOverlap_nested_targetLeft_eventProb_eq_avg
    hrt htell hlarge hellm Eswap
  have hinner := claim82_largeOverlap_inner_swap hrt htell E
  calc
    Probability.eventProb E = Probability.eventProb Eswap := hEventSwap
    _ = Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              Probability.propIndicator
                (E (claim82AgreementSample_swap
                  (claim82LargeOverlapTargetLeft
                    (claim82LargeOverlapStateOfChoices q x y W)))))))) := by
      simpa [Eswap] using hleft
    _ = _ := hinner

set_option maxHeartbeats 5000000 in
/-- The large-overlap coupling averages the full disagreement inclusion. -/
lemma claim82_largeOverlap_disagreement_le_double
    {m ell r t d : ℕ} {Alpha : Type*}
    (L : claim82LocalFamily m ell d Alpha)
    (hrt : r ≤ t) (htell : t < ell)
    (hlarge : 2 * t - r ≤ ell) (hellm : ell ≤ m) :
    Probability.eventProb (fun q : claim82AgreementSample m ell r =>
      claim82Disagreement L q) ≤
      2 * Probability.eventProb (fun q : claim82AgreementSample m ell t =>
        claim82Disagreement L q) := by
  let A := fun (q : claim82AgreementSample m ell r)
      (x : claim82LargeOverlapXChoice (t := t) q)
      (y : claim82LargeOverlapYChoice (t := t) q)
      (W : claim82LargeOverlapBridgeChoice (t := t) q x y) =>
    Probability.propIndicator (claim82Disagreement L q)
  let B := fun (q : claim82AgreementSample m ell r)
      (x : claim82LargeOverlapXChoice (t := t) q)
      (y : claim82LargeOverlapYChoice (t := t) q)
      (W : claim82LargeOverlapBridgeChoice (t := t) q x y) =>
    Probability.propIndicator
      (claim82Disagreement L
        (claim82LargeOverlapTargetLeft
          (claim82LargeOverlapStateOfChoices q x y W)))
  let C := fun (q : claim82AgreementSample m ell r)
      (x : claim82LargeOverlapXChoice (t := t) q)
      (y : claim82LargeOverlapYChoice (t := t) q)
      (W : claim82LargeOverlapBridgeChoice (t := t) q x y) =>
    Probability.propIndicator
      (claim82Disagreement L
        (claim82LargeOverlapTargetRight
          (claim82LargeOverlapStateOfChoices q x y W)))
  have hpoint : ∀ (q : claim82AgreementSample m ell r)
      (x : claim82LargeOverlapXChoice (t := t) q)
      (y : claim82LargeOverlapYChoice (t := t) q)
      (W : claim82LargeOverlapBridgeChoice (t := t) q x y),
      A q x y W ≤ B q x y W + C q x y W := by
    intro q x y W
    by_cases hq : claim82Disagreement L q
    · rcases claim82_largeOverlap_disagreement_subset L
          (claim82LargeOverlapStateOfChoices q x y W) hq with hL | hR
      · have htarget : claim82Disagreement L
            (claim82LargeOverlapTargetLeft
              (claim82LargeOverlapStateOfChoices q x y W)) := hL
        simp [A, B, C, Probability.propIndicator, hq, htarget]
        split <;> norm_num
      · have htarget : claim82Disagreement L
            (claim82LargeOverlapTargetRight
              (claim82LargeOverlapStateOfChoices q x y W)) := hR
        simp [A, B, C, Probability.propIndicator, hq, htarget]
        split <;> norm_num
    · simp [A, B, C, Probability.propIndicator, hq]
      split <;> split <;> norm_num
  have hAvg :
      Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              A q x y W)))) ≤
      Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              B q x y W + C q x y W)))) := by
    apply Probability.avg_le_avg
    intro q
    apply Probability.avg_le_avg
    intro x
    apply Probability.avg_le_avg
    intro y
    apply Probability.avg_le_avg
    intro W
    exact hpoint q x y W
  have hsource := claim82_largeOverlap_nested_source_eventProb_eq_avg
    hrt htell hlarge hellm
      (fun q : claim82AgreementSample m ell r =>
        claim82Disagreement L q)
  have hleft := claim82_largeOverlap_nested_targetLeft_eventProb_eq_avg
    hrt htell hlarge hellm
      (fun q : claim82AgreementSample m ell t =>
        claim82Disagreement L q)
  have hright := claim82_largeOverlap_nested_targetRight_eventProb_eq_avg
    hrt htell hlarge hellm
      (fun q : claim82AgreementSample m ell t =>
        claim82Disagreement L q)
  calc
    Probability.eventProb (fun q : claim82AgreementSample m ell r =>
        claim82Disagreement L q) =
        Probability.avg (fun q : claim82AgreementSample m ell r =>
          Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
            Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
              Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
                A q x y W)))) := by
      simpa [A, claim82LargeOverlapStateOfChoices] using hsource
    _ ≤ Probability.avg (fun q : claim82AgreementSample m ell r =>
        Probability.avg (fun x : claim82LargeOverlapXChoice (t := t) q =>
          Probability.avg (fun y : claim82LargeOverlapYChoice (t := t) q =>
            Probability.avg (fun W : claim82LargeOverlapBridgeChoice (t := t) q x y =>
              B q x y W + C q x y W)))) := hAvg
    _ = Probability.eventProb (fun q : claim82AgreementSample m ell t =>
          claim82Disagreement L q) +
        Probability.eventProb (fun q : claim82AgreementSample m ell t =>
          claim82Disagreement L q) := by
      simp_rw [Probability.avg_add]
      simpa [B, C] using
        congrArg₂ (fun a b : ℝ => a + b) hleft.symm hright.symm
    _ = 2 * Probability.eventProb (fun q : claim82AgreementSample m ell t =>
        claim82Disagreement L q) := by ring

set_option maxHeartbeats 5000000 in
/-- Iterating the large-overlap factor-2 step keeps the full disagreement
predicate and every intermediate common-set level visible. -/
lemma claim82_largeOverlap_iterated_disagreement_le
    {m ell t j d : ℕ} {Alpha : Type*}
    (L : claim82LocalFamily m ell d Alpha)
    (hj : j ≤ t) (htell : t < ell) (hellm : ell ≤ m) :
    Probability.eventProb (fun q : claim82AgreementSample m ell (t - j) =>
      claim82Disagreement L q) ≤
      (2 : ℝ) ^ j *
        Probability.eventProb (fun q : claim82AgreementSample m ell t =>
          claim82Disagreement L q) := by
  induction j with
  | zero =>
      simp
  | succ j ih =>
      have hprev : j ≤ t := by omega
      have hstep := claim82_largeOverlap_disagreement_le_double
        (m := m) (ell := ell) (r := (t - j) - 1) (t := t - j) L
        (by omega) (by omega) (by omega) hellm
      have hsub : (t - j) - 1 = t - (j + 1) := by omega
      have hprev' := ih hprev
      calc
        Probability.eventProb (fun q : claim82AgreementSample m ell (t - (j + 1)) =>
            claim82Disagreement L q) =
            Probability.eventProb (fun q : claim82AgreementSample m ell ((t - j) - 1) =>
              claim82Disagreement L q) := by rw [hsub]
        _ ≤ 2 * Probability.eventProb (fun q : claim82AgreementSample m ell (t - j) =>
              claim82Disagreement L q) := hstep
        _ ≤ 2 * ((2 : ℝ) ^ j *
              Probability.eventProb (fun q : claim82AgreementSample m ell t =>
                claim82Disagreement L q)) := by
          exact mul_le_mul_of_nonneg_left hprev' (by norm_num)
        _ = (2 : ℝ) ^ (j + 1) *
              Probability.eventProb (fun q : claim82AgreementSample m ell t =>
                claim82Disagreement L q) := by
          rw [pow_succ]
          ring

/-- The fixed `3*ell/4` input reaches every exact level below it by the
two-jump/direct-jump split used in DFH25 Lemma 4.6. -/
lemma claim82_highDim_geometric_disagreement_le_four
    {m ell d r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (L : claim82LocalFamily m ell d Alpha)
    (hr : r ≤ 3 * ell / 4)
    (htell : 3 * ell / 4 < ell) (hellm : ell ≤ m) :
    Probability.eventProb (fun q : claim82AgreementSample m ell r =>
      claim82Disagreement L q) ≤
      4 * Probability.eventProb
        (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
          claim82Disagreement L q) := by
  by_cases hlow : r ≤ ell / 2
  · have hmid := claim82_largeOverlap_disagreement_le_double
      (m := m) (ell := ell) (r := ell / 2) (t := 3 * ell / 4) L
      (by omega) htell (by omega) hellm
    have hlow' := claim82_largeOverlap_disagreement_le_double
      (m := m) (ell := ell) (r := r) (t := ell / 2) L
      hlow (by omega) (by omega) hellm
    calc
      Probability.eventProb (fun q : claim82AgreementSample m ell r =>
          claim82Disagreement L q) ≤
          2 * Probability.eventProb (fun q : claim82AgreementSample m ell (ell / 2) =>
            claim82Disagreement L q) := hlow'
      _ ≤ 2 * (2 * Probability.eventProb
          (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
            claim82Disagreement L q)) := by
        exact mul_le_mul_of_nonneg_left hmid (by norm_num)
      _ = 4 * Probability.eventProb
          (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
            claim82Disagreement L q) := by ring
  · have hdirect := claim82_largeOverlap_disagreement_le_double
      (m := m) (ell := ell) (r := r) (t := 3 * ell / 4) L
      hr htell (by omega) hellm
    calc
      Probability.eventProb (fun q : claim82AgreementSample m ell r =>
          claim82Disagreement L q) ≤
          2 * Probability.eventProb
            (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
              claim82Disagreement L q) := hdirect
      _ ≤ 4 * Probability.eventProb
          (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
            claim82Disagreement L q) := by
        exact mul_le_mul_of_nonneg_right (by norm_num)
          (Probability.eventProb_nonneg _)

/-- The geometric reduction and the fixed-level support comparison compose
into the exact-event premise used by small-overlap sewing. -/
lemma claim82_highDim_inducedExactDisagreement_le_four
    {m ell d r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrd : r ≤ d) (hr : r ≤ 3 * ell / 4)
    (htell : 3 * ell / 4 < ell) (hellm : ell ≤ m)
    (L : claim82LocalFamily m ell d Alpha) :
    Probability.eventProb
        (fun q : claim82AgreementSample m ell r =>
          claim82ExactDisagreement
            (fun S : claim82Carrier m ell =>
              fun C : claim82ExactSupport m r S.1 =>
                L S ⟨C.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr C.2.1,
                    by simpa [C.2.2] using hrd⟩⟩) q) ≤
      4 * Probability.eventProb
        (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
          claim82Disagreement L q) := by
  calc
    Probability.eventProb
        (fun q : claim82AgreementSample m ell r =>
          claim82ExactDisagreement
            (fun S : claim82Carrier m ell =>
              fun C : claim82ExactSupport m r S.1 =>
                L S ⟨C.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr C.2.1,
                    by simpa [C.2.2] using hrd⟩⟩) q) ≤
        Probability.eventProb
          (fun q : claim82AgreementSample m ell r =>
            claim82Disagreement L q) :=
      claim82_inducedExactDisagreement_eventProb_le (t := r) hrd L
    _ ≤ 4 * Probability.eventProb
        (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
          claim82Disagreement L q) :=
      claim82_highDim_geometric_disagreement_le_four L hr htell hellm

/-- A choice of `y` for `q`, viewed as a choice of `x` for the swapped sample. -/
def claim82_oneStep_swapX
    {m ell s : ℕ} (q : claim82AgreementSample m ell (s - 1))
    (y : claim82OneStepYChoice q) :
    claim82OneStepXChoice (claim82AgreementSample_swap q) :=
  ⟨y.1, y.2⟩

/-- A choice of `x` for `q`, viewed as a choice of `y` for the swapped sample. -/
def claim82_oneStep_swapY
    {m ell s : ℕ} (q : claim82AgreementSample m ell (s - 1))
    (x : claim82OneStepXChoice q) :
    claim82OneStepYChoice (claim82AgreementSample_swap q) :=
  ⟨x.1, x.2⟩

/-- A bridge choice for `(q, x, y)`, viewed as a bridge choice for the swapped data. -/
def claim82_oneStep_swapBridge
    {m ell s : ℕ} (q : claim82AgreementSample m ell (s - 1))
    (x : claim82OneStepXChoice q) (y : claim82OneStepYChoice q)
    (W : claim82OneStepBridgeChoice q x y) :
    claim82OneStepBridgeChoice (claim82AgreementSample_swap q)
      (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x) :=
  ⟨W.1, by
    change q.1.1.1 ∪ {y.1, x.1} ⊆ W.1
    simpa [Finset.pair_comm] using W.2⟩

/-- `claim82_oneStep_swapX` as an equivalence. -/
noncomputable def claim82_oneStep_swapXEquiv
    {m ell s : ℕ} (q : claim82AgreementSample m ell (s - 1)) :
    claim82OneStepYChoice q ≃
      claim82OneStepXChoice (claim82AgreementSample_swap q) := by
  refine { toFun := fun y => claim82_oneStep_swapX q y,
           invFun := fun x => ⟨x.1, x.2⟩,
           left_inv := ?_, right_inv := ?_ }
  · intro y
    apply Subtype.ext
    rfl
  · intro x
    apply Subtype.ext
    rfl

/-- `claim82_oneStep_swapY` as an equivalence. -/
noncomputable def claim82_oneStep_swapYEquiv
    {m ell s : ℕ} (q : claim82AgreementSample m ell (s - 1)) :
    claim82OneStepXChoice q ≃
      claim82OneStepYChoice (claim82AgreementSample_swap q) := by
  refine { toFun := fun x => claim82_oneStep_swapY q x,
           invFun := fun y => ⟨y.1, y.2⟩,
           left_inv := ?_, right_inv := ?_ }
  · intro x
    apply Subtype.ext
    rfl
  · intro y
    apply Subtype.ext
    rfl

/-- `claim82_oneStep_swapBridge` as an equivalence. -/
noncomputable def claim82_oneStep_swapBridgeEquiv
    {m ell s : ℕ} (q : claim82AgreementSample m ell (s - 1))
    (x : claim82OneStepXChoice q) (y : claim82OneStepYChoice q) :
    claim82OneStepBridgeChoice q x y ≃
      claim82OneStepBridgeChoice (claim82AgreementSample_swap q)
        (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x) := by
  refine { toFun := fun W => claim82_oneStep_swapBridge q x y W,
           invFun := fun W => ⟨W.1, ?_⟩,
           left_inv := ?_, right_inv := ?_ }
  · simpa [claim82AgreementSample_swap, claim82_oneStep_swapX,
      claim82_oneStep_swapY, Finset.pair_comm] using W.2
  · intro W
    apply Subtype.ext
    rfl
  · intro W
    apply Subtype.ext
    rfl

lemma claim82_oneStep_targetRight_swap
    {m ell s : ℕ} (hs : 0 < s)
    (q : claim82AgreementSample m ell (s - 1))
    (x : claim82OneStepXChoice q) (y : claim82OneStepYChoice q)
    (W : claim82OneStepBridgeChoice q x y) :
    claim82OneStepTargetRight hs
        (claim82OneStepStateOfChoices (claim82AgreementSample_swap q)
          (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x)
          (claim82_oneStep_swapBridge q x y W)) =
      claim82AgreementSample_swap
        (claim82OneStepTargetLeft hs
          (claim82OneStepStateOfChoices q x y W)) := by
  apply Subtype.ext
  simp [claim82OneStepTargetRight, claim82OneStepTargetLeft,
    claim82OneStepStateOfChoices, claim82AgreementSample_swap,
    claim82_oneStep_swapX, claim82_oneStep_swapY,
    claim82_oneStep_swapBridge]

/-- The nested average, over the choices of `x`, `y` and the bridge, of the indicator of `E` at
the right target sample of the one-step coupling. -/
def claim82_oneStep_targetRightAverage
    {m ell s : ℕ} (hs : 0 < s)
    (E : claim82AgreementSample m ell s → Prop)
    (q : claim82AgreementSample m ell (s - 1)) : ℝ :=
  Probability.avg (fun x : claim82OneStepXChoice q =>
    Probability.avg (fun y : claim82OneStepYChoice q =>
      Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
        Probability.propIndicator
          (E (claim82OneStepTargetRight hs
            (claim82OneStepStateOfChoices q x y W))))))

/-- The nested average, over the choices of `x`, `y` and the bridge, of the indicator of `E` at
the swapped left target sample of the one-step coupling. -/
def claim82_oneStep_swappedTargetLeftAverage
    {m ell s : ℕ} (hs : 0 < s)
    (E : claim82AgreementSample m ell s → Prop)
    (q : claim82AgreementSample m ell (s - 1)) : ℝ :=
  Probability.avg (fun x : claim82OneStepXChoice q =>
    Probability.avg (fun y : claim82OneStepYChoice q =>
      Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
        Probability.propIndicator
          (E (claim82AgreementSample_swap
            (claim82OneStepTargetLeft hs
              (claim82OneStepStateOfChoices q x y W)))))))

lemma claim82_oneStep_targetRightAverage_swap
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell)
    (E : claim82AgreementSample m ell s → Prop)
    (q : claim82AgreementSample m ell (s - 1)) :
    claim82_oneStep_targetRightAverage hs E
        (claim82AgreementSample_swap q) =
      claim82_oneStep_swappedTargetLeftAverage hs E q := by
  have hpos : 0 < ell - s + 1 := by omega
  let : Nonempty (claim82OneStepXChoice q) :=
    Fintype.card_pos_iff.mp (by
      rw [claim82_oneStep_xChoice_card hs (by omega) q]
      exact hpos)
  let : Nonempty (claim82OneStepYChoice q) :=
    Fintype.card_pos_iff.mp (by
      rw [claim82_oneStep_yChoice_card hs (by omega) q]
      exact hpos)
  let G : (x : claim82OneStepXChoice q) →
      (y : claim82OneStepYChoice q) →
      claim82OneStepBridgeChoice q x y → ℝ :=
    fun x y W =>
      Probability.propIndicator
        (E (claim82AgreementSample_swap
            (claim82OneStepTargetLeft hs
              (claim82OneStepStateOfChoices q x y W))))
  let Gswap : (x : claim82OneStepXChoice (claim82AgreementSample_swap q)) →
      (y : claim82OneStepYChoice (claim82AgreementSample_swap q)) →
      claim82OneStepBridgeChoice (claim82AgreementSample_swap q) x y → ℝ :=
    fun x y W =>
      Probability.propIndicator
        (E (claim82OneStepTargetRight hs
          (claim82OneStepStateOfChoices (claim82AgreementSample_swap q)
            x y W)))
  let eX : claim82OneStepYChoice q ≃
      claim82OneStepXChoice (claim82AgreementSample_swap q) :=
    { toFun := fun y => claim82_oneStep_swapX q y
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := by intro y; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl }
  let eY : claim82OneStepXChoice q ≃
      claim82OneStepYChoice (claim82AgreementSample_swap q) :=
    { toFun := fun x => claim82_oneStep_swapY q x
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
  have hW : ∀ (x : claim82OneStepXChoice q)
      (y : claim82OneStepYChoice q),
      Probability.avg (fun W : claim82OneStepBridgeChoice (claim82AgreementSample_swap q)
          (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x) =>
        Gswap (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x) W) =
      Probability.avg (fun W : claim82OneStepBridgeChoice q x y => G x y W) := by
    intro x y
    let eW := claim82_oneStep_swapBridgeEquiv q x y
    let f : claim82OneStepBridgeChoice (claim82AgreementSample_swap q)
        (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x) → ℝ := fun W =>
      Gswap (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x) W
    have hAvg := Probability.avg_equiv eW f
    calc
      Probability.avg (fun W : claim82OneStepBridgeChoice
          (claim82AgreementSample_swap q)
          (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x) =>
        Gswap (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x) W) =
          Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
            Gswap (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x)
              (eW W)) := by
        simpa [f, eW] using hAvg.symm
      _ = Probability.avg (fun W : claim82OneStepBridgeChoice q x y => G x y W) := by
        apply Probability.avg_eq_of_const
        intro W
        dsimp [G, Gswap]
        have h := claim82_oneStep_targetRight_swap hs q x y W
        have h' : claim82OneStepTargetRight hs
              (claim82OneStepStateOfChoices (claim82AgreementSample_swap q)
                (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x)
                (eW W)) =
            claim82AgreementSample_swap
              (claim82OneStepTargetLeft hs
                (claim82OneStepStateOfChoices q x y W)) := by
          simpa [eW, claim82_oneStep_swapBridgeEquiv] using h
        exact congrArg (fun z => Probability.propIndicator (E z)) h'
  have hXY :
      Probability.avg (fun y : claim82OneStepYChoice q =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun W : claim82OneStepBridgeChoice q x y => G x y W))) =
      Probability.avg (fun x : claim82OneStepXChoice q =>
        Probability.avg (fun y : claim82OneStepYChoice q =>
          Probability.avg (fun W : claim82OneStepBridgeChoice q x y => G x y W))) := by
    let H : claim82OneStepYChoice q → claim82OneStepXChoice q → ℝ :=
      fun y x => Probability.avg (fun W : claim82OneStepBridgeChoice q x y => G x y W)
    have hprod :
        Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun x : claim82OneStepXChoice q => H y x)) =
          Probability.avg (fun x : claim82OneStepXChoice q =>
            Probability.avg (fun y : claim82OneStepYChoice q => H y x)) := by
      let e : (claim82OneStepYChoice q × claim82OneStepXChoice q) ≃
          (claim82OneStepXChoice q × claim82OneStepYChoice q) :=
        Equiv.prodComm _ _
      calc
        Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun x : claim82OneStepXChoice q => H y x)) =
            Probability.avg (fun z : claim82OneStepYChoice q ×
                claim82OneStepXChoice q => H z.1 z.2) := by
          exact (Probability.avg_prod_eq_avg_avg (fun y x => H y x)).symm
        _ = Probability.avg (fun z : claim82OneStepXChoice q ×
                claim82OneStepYChoice q => H z.2 z.1) := by
          simpa [e] using Probability.avg_equiv e
            (fun z : claim82OneStepXChoice q × claim82OneStepYChoice q =>
              H z.2 z.1)
        _ = Probability.avg (fun x : claim82OneStepXChoice q =>
            Probability.avg (fun y : claim82OneStepYChoice q => H y x)) := by
          exact Probability.avg_prod_eq_avg_avg (fun x y => H y x)
    calc
      Probability.avg (fun y : claim82OneStepYChoice q =>
          Probability.avg (fun x : claim82OneStepXChoice q =>
            Probability.avg (fun W : claim82OneStepBridgeChoice q x y => G x y W))) =
          Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun x : claim82OneStepXChoice q => H y x)) := by
        apply Probability.avg_eq_of_const
        intro y
        rfl
      _ = Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun W : claim82OneStepBridgeChoice q x y => G x y W))) := hprod
  calc
    claim82_oneStep_targetRightAverage hs E
        (claim82AgreementSample_swap q) =
        Probability.avg (fun x : claim82OneStepXChoice
            (claim82AgreementSample_swap q) =>
          Probability.avg (fun y : claim82OneStepYChoice
              (claim82AgreementSample_swap q) =>
            Probability.avg (fun W : claim82OneStepBridgeChoice
                (claim82AgreementSample_swap q) x y => Gswap x y W))) := by
      rfl
    _ = Probability.avg (fun y : claim82OneStepYChoice q =>
        Probability.avg (fun y' : claim82OneStepYChoice
            (claim82AgreementSample_swap q) =>
          Probability.avg (fun W : claim82OneStepBridgeChoice
              (claim82AgreementSample_swap q)
              (claim82_oneStep_swapX q y) y' =>
            Gswap (claim82_oneStep_swapX q y) y' W))) := by
      simpa [eX] using
        (Probability.avg_equiv eX
          (fun x : claim82OneStepXChoice
              (claim82AgreementSample_swap q) =>
            Probability.avg (fun y' : claim82OneStepYChoice
                (claim82AgreementSample_swap q) =>
              Probability.avg (fun W : claim82OneStepBridgeChoice
                  (claim82AgreementSample_swap q) x y' =>
                Gswap x y' W)))).symm
    _ = Probability.avg (fun y : claim82OneStepYChoice q =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun W : claim82OneStepBridgeChoice
              (claim82AgreementSample_swap q)
              (claim82_oneStep_swapX q y) (claim82_oneStep_swapY q x) =>
            Gswap (claim82_oneStep_swapX q y)
              (claim82_oneStep_swapY q x) W))) := by
      apply Probability.avg_eq_of_const
      intro y
      simpa [eY] using
        (Probability.avg_equiv eY
          (fun y' : claim82OneStepYChoice
              (claim82AgreementSample_swap q) =>
            Probability.avg (fun W : claim82OneStepBridgeChoice
                (claim82AgreementSample_swap q)
                (claim82_oneStep_swapX q y) y' =>
              Gswap (claim82_oneStep_swapX q y) y' W))).symm
    _ = Probability.avg (fun y : claim82OneStepYChoice q =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun W : claim82OneStepBridgeChoice q x y => G x y W))) := by
      apply Probability.avg_eq_of_const
      intro y
      apply Probability.avg_eq_of_const
      intro x
      exact hW x y
    _ = Probability.avg (fun x : claim82OneStepXChoice q =>
        Probability.avg (fun y : claim82OneStepYChoice q =>
          Probability.avg (fun W : claim82OneStepBridgeChoice q x y => G x y W))) := hXY
    _ = claim82_oneStep_swappedTargetLeftAverage hs E q := by
      rfl

lemma claim82_oneStep_nested_targetLeft_eventProb_eq_avg
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell) (hellm : ell ≤ m)
    (E : claim82AgreementSample m ell s → Prop) :
    Probability.eventProb E =
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
              Probability.propIndicator
                (E (claim82OneStepTargetLeft hs
                  (claim82OneStepStateOfChoices q x y W))))))) := by
  classical
  let Ext (R : claim82Carrier m (s - 1)) : Type :=
    {S : claim82Carrier m ell // R.1 ⊆ S.1}
  let X (R : claim82Carrier m (s - 1)) (U : Ext R) : Type :=
    {x : Fin m // x ∈ U.1.1 \ R.1}
  let Y (R : claim82Carrier m (s - 1)) (V : Ext R) : Type :=
    {y : Fin m // y ∈ V.1.1 \ R.1}
  let mkQ (R : claim82Carrier m (s - 1)) (U V : Ext R) :
      claim82AgreementSample m ell (s - 1) :=
    ⟨(R, U.1, V.1), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, U.2, V.2⟩⟩
  let hsource : claim82AgreementSample m ell (s - 1) → ℝ := fun q =>
    Probability.avg (fun x : claim82OneStepXChoice q =>
      Probability.avg (fun y : claim82OneStepYChoice q =>
        Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
          Probability.propIndicator
            (E (claim82OneStepTargetLeft hs
              (claim82OneStepStateOfChoices q x y W))))))
  have hsource_shape :
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) => hsource q) =
        Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
          Probability.avg (fun x : claim82OneStepXChoice q =>
            Probability.avg (fun y : claim82OneStepYChoice q =>
              Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
                Probability.propIndicator
                  (E (claim82OneStepTargetLeft hs
                    (claim82OneStepStateOfChoices q x y W))))))) := by
    apply Probability.avg_eq_of_const
    intro q
    rfl
  have hsource_nested :=
    claim82_agreementSample_avg_eq_nested
      (htell := by omega) (hellm := hellm) hsource
  have hsource_nested' :
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) => hsource q) =
        Probability.avg (fun R : claim82Carrier m (s - 1) =>
          Probability.avg (fun U : Ext R =>
            Probability.avg (fun V : Ext R => hsource (mkQ R U V)))) := by
    simpa [Ext, mkQ] using hsource_nested
  have htarget_indicator :
      Probability.eventProb E =
        Probability.avg (fun q : claim82AgreementSample m ell s =>
          Probability.propIndicator (E q)) := by
    unfold Probability.eventProb
    apply Probability.avg_eq_of_const
    intro q
    simp [Probability.propIndicator]
  have htarget_nested :=
    claim82_agreementSample_avg_eq_nested
      (htell := by omega) (hellm := hellm)
      (fun q : claim82AgreementSample m ell s => Probability.propIndicator (E q))
  let mkT (R : claim82Carrier m (s - 1)) (x : Fin m) (hx : x ∉ R.1) :
      claim82Carrier m s :=
    ⟨R.1 ∪ {x}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_singleton_right.mpr hx), Finset.card_singleton]
      have hRcard : R.1.card = s - 1 :=
        (Finset.mem_powersetCard.mp R.2).2
      omega⟩⟩
  let mkSample (T : claim82Carrier m s)
      (U W : {S : claim82Carrier m ell // T.1 ⊆ S.1}) :
      claim82AgreementSample m ell s :=
    ⟨(T, U.1, W.1), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, U.2, W.2⟩⟩
  have hExtCard : ∀ R : claim82Carrier m (s - 1),
      Fintype.card (Ext R) = Nat.choose (m - s + 1) (ell - s + 1) := by
    intro R
    simpa [Ext] using claim82_oneStep_vExtension_card hs hsell hellm R
  have hExtPos : 0 < Nat.choose (m - s + 1) (ell - s + 1) := by
    apply Nat.choose_pos
    omega
  let : ∀ R : claim82Carrier m (s - 1), Nonempty (Ext R) := fun R =>
    Fintype.card_pos_iff.mp (by rw [hExtCard R]; exact hExtPos)
  have hXCard : ∀ (R : claim82Carrier m (s - 1)) (U : Ext R),
      Fintype.card (X R U) = ell - s + 1 := by
    intro R U
    let V : Ext R := Classical.choice (inferInstance : Nonempty (Ext R))
    change Fintype.card {x : Fin m // x ∈ U.1.1 \ R.1} = ell - s + 1
    simpa only [X, mkQ] using claim82_oneStep_xChoice_card hs (by omega)
      (mkQ R U V)
  have hYCard : ∀ (R : claim82Carrier m (s - 1)) (V : Ext R),
      Fintype.card (Y R V) = ell - s + 1 := by
    intro R V
    let U : Ext R := Classical.choice (inferInstance : Nonempty (Ext R))
    change Fintype.card {y : Fin m // y ∈ V.1.1 \ R.1} = ell - s + 1
    simpa only [Y, mkQ] using claim82_oneStep_yChoice_card hs (by omega)
      (mkQ R U V)
  have hXPos : 0 < ell - s + 1 := by omega
  let : ∀ (R : claim82Carrier m (s - 1)) (U : Ext R),
      Nonempty (X R U) := fun R U =>
    Fintype.card_pos_iff.mp (by rw [hXCard R U]; exact hXPos)
  let : ∀ (R : claim82Carrier m (s - 1)) (V : Ext R),
      Nonempty (Y R V) := fun R V =>
    Fintype.card_pos_iff.mp (by rw [hYCard R V]; exact hXPos)
  have hsource_ext : ∀ (R : claim82Carrier m (s - 1))
      (U V : Ext R) (x : X R U) (y : Y R V),
      Probability.avg (fun W : {W : claim82Carrier m ell //
          R.1 ∪ {x.1, y.1} ⊆ W.1} =>
        Probability.propIndicator
          (E (claim82OneStepTargetLeft hs
            (claim82OneStepStateOfChoices (mkQ R U V)
              ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ W)))) =
      Probability.avg (fun W : {W : claim82Carrier m ell //
          R.1 ∪ {x.1, y.1} ⊆ W.1} =>
        Probability.propIndicator
          (E (mkSample (mkT R x.1 (Finset.mem_sdiff.mp x.2).2)
            ⟨U.1, by
              intro z hz
              have hz' : z ∈ R.1 ∪ {x.1} := hz
              rcases Finset.mem_union.mp hz' with hzR | hzx
              · exact U.2 hzR
              · have hzx' : z = x.1 := by simpa using hzx
                simpa [hzx'] using (Finset.mem_sdiff.mp x.2).1⟩
            ⟨W.1, by
              intro z hz
              have hz' : z ∈ R.1 ∪ {x.1} := by simpa [mkT] using hz
              rcases Finset.mem_union.mp hz' with hzR | hzx
              · exact W.2 (Finset.mem_union_left _ hzR)
              · exact W.2 (Finset.mem_union_right _ (by
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact Or.inl (by simpa using hzx)))⟩))) := by
    intro R U V x y
    apply Probability.avg_eq_of_const
    intro W
    apply congrArg Probability.propIndicator
    apply congrArg E
    apply claim82_oneStep_targetLeft_eq_canonical hs
      (mkQ R U V) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ W
      (mkT R x.1 (Finset.mem_sdiff.mp x.2).2)
    rfl
  let A (R : claim82Carrier m (s - 1)) (U V : Ext R)
      (x : X R U) : ℝ :=
    Probability.avg (fun y : Y R V =>
      Probability.avg (fun W : {W : claim82Carrier m ell //
          R.1 ∪ {x.1, y.1} ⊆ W.1} =>
        Probability.propIndicator
          (E (claim82OneStepTargetLeft hs
            (claim82OneStepStateOfChoices (mkQ R U V)
              ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ W)))))
  have hsource_A : ∀ (R : claim82Carrier m (s - 1)) (U V : Ext R),
      hsource (mkQ R U V) = Probability.avg (fun x : X R U => A R U V x) := by
    intro R U V
    rfl
  have hJ : ∀ (R : claim82Carrier m (s - 1)) (U : Ext R) (x : X R U),
      Probability.avg (fun V : Ext R => A R U V x) =
        Probability.avg (fun W : claim82OneStepTargetBridge (ell := ell)
            (mkT R x.1 (Finset.mem_sdiff.mp x.2).2) =>
          Probability.propIndicator
            (E (mkSample (mkT R x.1 (Finset.mem_sdiff.mp x.2).2)
              ⟨U.1, by
                intro z hz
                have hz' : z ∈ R.1 ∪ {x.1} := by simpa [mkT] using hz
                rcases Finset.mem_union.mp hz' with hzR | hzx
                · exact U.2 hzR
                · have hzx' : z = x.1 := by simpa using hzx
                  simpa [hzx'] using (Finset.mem_sdiff.mp x.2).1⟩ W))) := by
    intro R U x
    let T := mkT R x.1 (Finset.mem_sdiff.mp x.2).2
    let Ut : {S : claim82Carrier m ell // T.1 ⊆ S.1} :=
      ⟨U.1, by
        intro z hz
        have hz' : z ∈ R.1 ∪ {x.1} := by simpa [T, mkT] using hz
        rcases Finset.mem_union.mp hz' with hzR | hzx
        · exact U.2 hzR
        · have hzx' : z = x.1 := by simpa using hzx
          simpa [hzx'] using (Finset.mem_sdiff.mp x.2).1⟩
    let H : claim82Carrier m ell → ℝ := fun W =>
      if hTW : T.1 ⊆ W.1 then
        Probability.propIndicator (E (mkSample T Ut ⟨W, hTW⟩))
      else 0
    have hAeq : ∀ V : Ext R,
        A R U V x = Probability.avg (fun y : Y R V =>
          Probability.avg (fun W : {W : claim82Carrier m ell //
              R.1 ∪ {x.1, y.1} ⊆ W.1} => H W.1)) := by
      intro V
      calc
        A R U V x = Probability.avg (fun y : Y R V =>
            Probability.avg (fun W : {W : claim82Carrier m ell //
                R.1 ∪ {x.1, y.1} ⊆ W.1} =>
              Probability.propIndicator
                (E (claim82OneStepTargetLeft hs
                  (claim82OneStepStateOfChoices (mkQ R U V)
                    ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ W))))) := by
          apply Probability.avg_eq_of_const
          intro y
          rfl
        _ = Probability.avg (fun y : Y R V =>
            Probability.avg (fun W : {W : claim82Carrier m ell //
                R.1 ∪ {x.1, y.1} ⊆ W.1} => H W.1)) := by
          apply Probability.avg_eq_of_const
          intro y
          have hcan := hsource_ext R U V x y
          calc
            _ = Probability.avg (fun W : {W : claim82Carrier m ell //
                R.1 ∪ {x.1, y.1} ⊆ W.1} =>
                  Probability.propIndicator (E (mkSample T Ut
                    ⟨W.1, by
                      intro z hz
                      have hz' : z ∈ R.1 ∪ {x.1} := by
                        simpa [T, mkT] using hz
                      rcases Finset.mem_union.mp hz' with hzR | hzx
                      · exact W.2 (Finset.mem_union_left _ hzR)
                      · have hzx' : z = x.1 := by simpa using hzx
                        exact W.2 (Finset.mem_union_right _ (by
                          simp only [Finset.mem_insert, Finset.mem_singleton]
                          exact Or.inl hzx'))⟩))) := by
              simpa [T, Ut, mkSample] using hcan
            _ = Probability.avg (fun W : {W : claim82Carrier m ell //
                R.1 ∪ {x.1, y.1} ⊆ W.1} => H W.1) := by
              apply Probability.avg_eq_of_const
              intro W
              have hTW : T.1 ⊆ W.1 := by
                intro z hz
                have hz' : z ∈ R.1 ∪ {x.1} := by simpa [T, mkT] using hz
                rcases Finset.mem_union.mp hz' with hzR | hzx
                · exact W.2 (Finset.mem_union_left _ hzR)
                · have hzx' : z = x.1 := by simpa using hzx
                  exact W.2 (Finset.mem_union_right _ (by
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    exact Or.inl hzx'))
              simp [H, hTW, Ut, mkSample]
    have hbridge := claim82_oneStep_targetLeft_V_avg_eq_target_bridge
      hs hsell hellm R U x T (by rfl) H
    calc
      Probability.avg (fun V : Ext R => A R U V x) =
          Probability.avg (fun V : Ext R =>
            Probability.avg (fun y : Y R V =>
              Probability.avg (fun W : {W : claim82Carrier m ell //
                  R.1 ∪ {x.1, y.1} ⊆ W.1} => H W.1))) := by
        apply Probability.avg_eq_of_const
        intro V
        exact hAeq V
      _ = Probability.avg (fun W : claim82OneStepTargetBridge (ell := ell) T => H W.1) := by
        simpa [Ext, Y] using hbridge
      _ = Probability.avg (fun W : claim82OneStepTargetBridge (ell := ell) T =>
          Probability.propIndicator (E (mkSample T Ut W))) := by
        apply Probability.avg_eq_of_const
        intro W
        have hTW : T.1 ⊆ W.1 := W.2
        simp [H, hTW, Ut, mkSample]
      _ = _ := by
        rfl
  have hsource_expand :
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) => hsource q) =
        Probability.avg (fun R : claim82Carrier m (s - 1) =>
          Probability.avg (fun U : Ext R =>
            Probability.avg (fun V : Ext R =>
              Probability.avg (fun x : X R U => A R U V x)))) := by
    calc
      _ = Probability.avg (fun R : claim82Carrier m (s - 1) =>
          Probability.avg (fun U : Ext R =>
            Probability.avg (fun V : Ext R => hsource (mkQ R U V)))) :=
        hsource_nested'
      _ = _ := by
        apply Probability.avg_eq_of_const
        intro R
        apply Probability.avg_eq_of_const
        intro U
        apply Probability.avg_eq_of_const
        intro V
        exact hsource_A R U V
  have hswap :
      Probability.avg (fun R : claim82Carrier m (s - 1) =>
          Probability.avg (fun U : Ext R =>
            Probability.avg (fun V : Ext R =>
              Probability.avg (fun x : X R U => A R U V x)))) =
        Probability.avg (fun R : claim82Carrier m (s - 1) =>
          Probability.avg (fun U : Ext R =>
            Probability.avg (fun x : X R U =>
              Probability.avg (fun V : Ext R => A R U V x)))) := by
    apply Probability.avg_eq_of_const
    intro R
    apply Probability.avg_eq_of_const
    intro U
    let e : (Ext R × X R U) ≃ (X R U × Ext R) := Equiv.prodComm _ _
    calc
      Probability.avg (fun V : Ext R =>
          Probability.avg (fun x : X R U => A R U V x)) =
          Probability.avg (fun z : Ext R × X R U => A R U z.1 z.2) := by
        exact (Probability.avg_prod_eq_avg_avg (fun V x => A R U V x)).symm
      _ = Probability.avg (fun z : X R U × Ext R => A R U z.2 z.1) := by
        simpa [e] using
          Probability.avg_equiv e (fun z : X R U × Ext R => A R U z.2 z.1)
      _ = Probability.avg (fun x : X R U =>
          Probability.avg (fun V : Ext R => A R U V x)) :=
        Probability.avg_prod_eq_avg_avg
          (α := X R U) (β := Ext R) (fun x V => A R U V x)
  let K : (T : claim82Carrier m s) →
      {S : claim82Carrier m ell // T.1 ⊆ S.1} → ℝ := fun T U =>
    Probability.avg (fun W : claim82OneStepTargetBridge (ell := ell) T =>
      Probability.propIndicator (E (mkSample T U W)))
  have hOuter := claim82_oneStep_outer_carrier_reindex hs hsell hellm K
  calc
    Probability.eventProb E = Probability.avg (fun q : claim82AgreementSample m ell s =>
        Probability.propIndicator (E q)) := htarget_indicator
    _ = Probability.avg (fun T : claim82Carrier m s =>
        Probability.avg (fun U : {S : claim82Carrier m ell // T.1 ⊆ S.1} => K T U)) := by
      calc
        Probability.avg (fun q : claim82AgreementSample m ell s =>
            Probability.propIndicator (E q)) =
            Probability.avg (fun T : claim82Carrier m s =>
              Probability.avg (fun U : {S : claim82Carrier m ell // T.1 ⊆ S.1} =>
                Probability.avg (fun W : {S : claim82Carrier m ell // T.1 ⊆ S.1} =>
                  Probability.propIndicator (E (mkSample T U W))))) := by
          simpa [mkSample] using htarget_nested
        _ = _ := by
          apply Probability.avg_eq_of_const
          intro T
          apply Probability.avg_eq_of_const
          intro U
          rfl
    _ = Probability.avg (fun R : claim82Carrier m (s - 1) =>
        Probability.avg (fun U : Ext R =>
          Probability.avg (fun x : X R U =>
            Probability.avg (fun V : Ext R => A R U V x)))) := by
      rw [← hOuter]
      apply Probability.avg_eq_of_const
      intro R
      apply Probability.avg_eq_of_const
      intro U
      apply Probability.avg_eq_of_const
      intro x
      exact (hJ R U x).symm
    _ = Probability.avg (fun R : claim82Carrier m (s - 1) =>
        Probability.avg (fun U : Ext R =>
          Probability.avg (fun V : Ext R =>
            Probability.avg (fun x : X R U => A R U V x)))) := hswap.symm
    _ = Probability.avg (fun q : claim82AgreementSample m ell (s - 1) => hsource q) :=
      hsource_expand.symm
    _ = _ := hsource_shape.symm

lemma claim82_oneStep_nested_targetRight_eventProb_eq_avg
    {m ell s : ℕ} (hs : 0 < s) (hsell : s < ell) (hellm : ell ≤ m)
    (E : claim82AgreementSample m ell s → Prop) :
    Probability.eventProb E =
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
              Probability.propIndicator
                (E (claim82OneStepTargetRight hs
                  (claim82OneStepStateOfChoices q x y W))))))) := by
  classical
  let Eswap : claim82AgreementSample m ell s → Prop := fun q =>
    E (claim82AgreementSample_swap q)
  have hEventSwap : Probability.eventProb E = Probability.eventProb Eswap := by
    apply Probability.eventProb_equiv
      (claim82AgreementSample_swapEquiv (m := m) (ell := ell) (t := s))
    intro q
    have hsq : claim82AgreementSample_swap
        (claim82AgreementSample_swap q) = q := by
      apply Subtype.ext
      rfl
    change E q ↔ E (claim82AgreementSample_swap
      (claim82AgreementSample_swap q))
    rw [hsq]
  have hleft := claim82_oneStep_nested_targetLeft_eventProb_eq_avg
    hs hsell hellm Eswap
  have hleft' : Probability.eventProb Eswap =
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82_oneStep_swappedTargetLeftAverage hs E q) := by
    simpa [Eswap, claim82_oneStep_swappedTargetLeftAverage] using hleft
  have hswapInner :
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82_oneStep_targetRightAverage hs E
          (claim82AgreementSample_swap q)) =
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82_oneStep_swappedTargetLeftAverage hs E q) := by
    apply Probability.avg_eq_of_const
    intro q
    exact claim82_oneStep_targetRightAverage_swap hs hsell E q
  have hsourceSwap :
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82_oneStep_targetRightAverage hs E
          (claim82AgreementSample_swap q)) =
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82_oneStep_targetRightAverage hs E q) := by
    have hAvg := Probability.avg_equiv
      (claim82AgreementSample_swapEquiv (m := m) (ell := ell) (t := s - 1))
      (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82_oneStep_targetRightAverage hs E q)
    simpa [claim82AgreementSample_swapEquiv, claim82AgreementSample_swap] using hAvg
  calc
    Probability.eventProb E = Probability.eventProb Eswap := hEventSwap
    _ = Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82_oneStep_swappedTargetLeftAverage hs E q) := hleft'
    _ = Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82_oneStep_targetRightAverage hs E
          (claim82AgreementSample_swap q)) := hswapInner.symm
    _ = Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82_oneStep_targetRightAverage hs E q) := hsourceSwap
    _ = _ := by
      rfl

/-- The paper's successive-common-set coupling turns a disagreement on the
smaller terminal carrier into a disagreement on one adjacent common carrier.
The distributional construction of the coupling is separate; this lemma is
the event implication used by its union-bound step. -/
lemma claim82_exactDisagreement_coupling_subset
    {m ell t r j : ℕ} {Alpha : Type*}
    (F : claim82ExactFamily m ell r Alpha)
    (S : Fin (j + 2) → claim82Carrier m ell)
    (T : Fin (j + 1) → claim82Carrier m t)
    (R : claim82Carrier m (t - j))
    (hadj : ∀ i : Fin (j + 1),
      (T i).1 ⊆ (S i.castSucc).1 ∧ (T i).1 ⊆ (S i.succ).1)
    (hRT : ∀ i : Fin (j + 1), R.1 ⊆ (T i).1)
    (hRS : ∀ i : Fin (j + 2), R.1 ⊆ (S i).1) :
    claim82ExactDisagreement F
        ⟨(R, S 0, S (Fin.last (j + 1))), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact ⟨hRS 0, hRS (Fin.last (j + 1))⟩⟩ →
      ∃ i : Fin (j + 1), claim82ExactDisagreement F
        ⟨(T i, S i.castSucc, S i.succ), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact ⟨(hadj i).1, (hadj i).2⟩⟩ := by
  classical
  intro hRbad
  by_contra hnone
  have hNo : ∀ i : Fin (j + 1), ¬ claim82ExactDisagreement F
        ⟨(T i, S i.castSucc, S i.succ), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact ⟨(hadj i).1, (hadj i).2⟩⟩ := by
    intro i hi
    exact hnone ⟨i, hi⟩
  have hAgree : ∀ i : Fin (j + 1),
      claim82ExactRestrictionAgree F (T i)
        (S i.castSucc) (S i.succ) (hadj i).1 (hadj i).2 := by
    intro i
    exact Classical.not_not.mp (by
      simpa [claim82ExactDisagreement] using hNo i)
  have hStep : ∀ i : Fin (j + 1),
      claim82ExactRestrictionAgree F R (S i.castSucc) (S i.succ)
        (hRS i.castSucc) (hRS i.succ) := by
    intro i
    exact claim82_exactRestrictionAgree_of_subset
      (F := F) (TSmall := R) (TBig := T i)
      (hT := hRT i)
      (hSmall1 := hRS i.castSucc) (hSmall2 := hRS i.succ)
      (hBig1 := (hadj i).1) (hBig2 := (hadj i).2) (hAgree i)
  have hChain : ∀ i : Fin (j + 2),
      claim82ExactRestrictionAgree F R (S 0) (S i)
        (hRS 0) (hRS i) := by
    intro i
    induction i using Fin.induction with
    | zero =>
        intro C
        rfl
    | @succ i hi =>
        intro C
        have hPrev := hi C
        have hNext := hStep i C
        exact hPrev.trans hNext
  have hRagree := hChain (Fin.last (j + 1))
  exact hRbad hRagree

/-- The one-step inequality obtained from the coupling: the exact-level disagreement probability
at common-set size `s - 1` is at most twice that at size `s`. Iterating it over the `j` exposed
common-set extensions gives the `2^j` downgrade. -/
lemma claim82_oneStep_relativeDisagreement_le_double
    {m ell s r : ℕ} {Alpha : Type*}
    (F : claim82ExactFamily m ell r Alpha)
    (hs : 0 < s) (hsell : s < ell) (hellm : ell ≤ m) :
    Probability.eventProb (fun q : claim82AgreementSample m ell (s - 1) =>
      claim82ExactDisagreement F q) ≤
      2 * Probability.eventProb (fun q : claim82AgreementSample m ell s =>
        claim82ExactDisagreement F q) := by
  let A := fun (q : claim82AgreementSample m ell (s - 1))
      (x : claim82OneStepXChoice q)
      (y : claim82OneStepYChoice q)
      (W : claim82OneStepBridgeChoice q x y) =>
    Probability.propIndicator (claim82ExactDisagreement F q)
  let B := fun (q : claim82AgreementSample m ell (s - 1))
      (x : claim82OneStepXChoice q)
      (y : claim82OneStepYChoice q)
      (W : claim82OneStepBridgeChoice q x y) =>
    Probability.propIndicator
      (claim82ExactDisagreement F
        (claim82OneStepTargetLeft hs
          (claim82OneStepStateOfChoices q x y W)))
  let C := fun (q : claim82AgreementSample m ell (s - 1))
      (x : claim82OneStepXChoice q)
      (y : claim82OneStepYChoice q)
      (W : claim82OneStepBridgeChoice q x y) =>
    Probability.propIndicator
      (claim82ExactDisagreement F
        (claim82OneStepTargetRight hs
          (claim82OneStepStateOfChoices q x y W)))
  have hpoint : ∀ (q : claim82AgreementSample m ell (s - 1))
      (x : claim82OneStepXChoice q)
      (y : claim82OneStepYChoice q)
      (W : claim82OneStepBridgeChoice q x y),
      A q x y W ≤ B q x y W + C q x y W := by
    intro q x y W
    by_cases hq : claim82ExactDisagreement F q
    · rcases claim82_exactDisagreement_oneStep_subset F hs q x y W hq with hL | hR
      · have htarget : claim82ExactDisagreement F
            (claim82OneStepTargetLeft hs
              (claim82OneStepStateOfChoices q x y W)) := hL
        simp [A, B, C, Probability.propIndicator, hq, htarget]
        split <;> norm_num
      · have htarget : claim82ExactDisagreement F
            (claim82OneStepTargetRight hs
              (claim82OneStepStateOfChoices q x y W)) := hR
        simp [A, B, C, Probability.propIndicator, hq, htarget]
        split <;> norm_num
    · simp [A, B, C, Probability.propIndicator, hq]
      split <;> split <;> norm_num
  have hAvg :
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
              A q x y W)))) ≤
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
              B q x y W + C q x y W)))) := by
    apply Probability.avg_le_avg
    intro q
    apply Probability.avg_le_avg
    intro x
    apply Probability.avg_le_avg
    intro y
    apply Probability.avg_le_avg
    intro W
    exact hpoint q x y W
  have hsource := claim82_oneStep_nested_source_eventProb_eq_avg
    hs hsell hellm
      (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82ExactDisagreement F q)
  have hleft := claim82_oneStep_nested_targetLeft_eventProb_eq_avg
    hs hsell hellm
      (fun q : claim82AgreementSample m ell s =>
        claim82ExactDisagreement F q)
  have hright := claim82_oneStep_nested_targetRight_eventProb_eq_avg
    hs hsell hellm
      (fun q : claim82AgreementSample m ell s =>
        claim82ExactDisagreement F q)
  calc
    Probability.eventProb (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82ExactDisagreement F q) =
        Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
          Probability.avg (fun x : claim82OneStepXChoice q =>
            Probability.avg (fun y : claim82OneStepYChoice q =>
              Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
                A q x y W)))) := by
      simpa [A, claim82OneStepStateOfChoices] using hsource
    _ ≤ Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
              B q x y W + C q x y W)))) := hAvg
    _ = Probability.eventProb (fun q : claim82AgreementSample m ell s =>
          claim82ExactDisagreement F q) +
        Probability.eventProb (fun q : claim82AgreementSample m ell s =>
          claim82ExactDisagreement F q) := by
      simp_rw [Probability.avg_add]
      simpa [B, C] using
        congrArg₂ (fun a b : ℝ => a + b) hleft.symm hright.symm
    _ = 2 * Probability.eventProb (fun q : claim82AgreementSample m ell s =>
        claim82ExactDisagreement F q) := by ring

/-- The full disagreement event obeys the same one-step union bound. -/
lemma claim82_oneStep_disagreement_le_double
    {m ell s d : ℕ} {Alpha : Type*}
    (L : claim82LocalFamily m ell d Alpha)
    (hs : 0 < s) (hsell : s < ell) (hellm : ell ≤ m) :
    Probability.eventProb (fun q : claim82AgreementSample m ell (s - 1) =>
      claim82Disagreement L q) ≤
      2 * Probability.eventProb (fun q : claim82AgreementSample m ell s =>
        claim82Disagreement L q) := by
  let A := fun (q : claim82AgreementSample m ell (s - 1))
      (x : claim82OneStepXChoice q)
      (y : claim82OneStepYChoice q)
      (W : claim82OneStepBridgeChoice q x y) =>
    Probability.propIndicator (claim82Disagreement L q)
  let B := fun (q : claim82AgreementSample m ell (s - 1))
      (x : claim82OneStepXChoice q)
      (y : claim82OneStepYChoice q)
      (W : claim82OneStepBridgeChoice q x y) =>
    Probability.propIndicator
      (claim82Disagreement L
        (claim82OneStepTargetLeft hs
          (claim82OneStepStateOfChoices q x y W)))
  let C := fun (q : claim82AgreementSample m ell (s - 1))
      (x : claim82OneStepXChoice q)
      (y : claim82OneStepYChoice q)
      (W : claim82OneStepBridgeChoice q x y) =>
    Probability.propIndicator
      (claim82Disagreement L
        (claim82OneStepTargetRight hs
          (claim82OneStepStateOfChoices q x y W)))
  have hpoint : ∀ (q : claim82AgreementSample m ell (s - 1))
      (x : claim82OneStepXChoice q)
      (y : claim82OneStepYChoice q)
      (W : claim82OneStepBridgeChoice q x y),
      A q x y W ≤ B q x y W + C q x y W := by
    intro q x y W
    by_cases hq : claim82Disagreement L q
    · rcases claim82_disagreement_oneStep_subset L hs q x y W hq with hL | hR
      · have htarget : claim82Disagreement L
            (claim82OneStepTargetLeft hs
              (claim82OneStepStateOfChoices q x y W)) := hL
        simp [A, B, C, Probability.propIndicator, hq, htarget]
        split <;> norm_num
      · have htarget : claim82Disagreement L
            (claim82OneStepTargetRight hs
              (claim82OneStepStateOfChoices q x y W)) := hR
        simp [A, B, C, Probability.propIndicator, hq, htarget]
        split <;> norm_num
    · simp [A, B, C, Probability.propIndicator, hq]
      split <;> split <;> norm_num
  have hAvg :
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
              A q x y W)))) ≤
      Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
              B q x y W + C q x y W)))) := by
    apply Probability.avg_le_avg
    intro q
    apply Probability.avg_le_avg
    intro x
    apply Probability.avg_le_avg
    intro y
    apply Probability.avg_le_avg
    intro W
    exact hpoint q x y W
  have hsource := claim82_oneStep_nested_source_eventProb_eq_avg
    hs hsell hellm
      (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82Disagreement L q)
  have hleft := claim82_oneStep_nested_targetLeft_eventProb_eq_avg
    hs hsell hellm
      (fun q : claim82AgreementSample m ell s =>
        claim82Disagreement L q)
  have hright := claim82_oneStep_nested_targetRight_eventProb_eq_avg
    hs hsell hellm
      (fun q : claim82AgreementSample m ell s =>
        claim82Disagreement L q)
  calc
    Probability.eventProb (fun q : claim82AgreementSample m ell (s - 1) =>
        claim82Disagreement L q) =
        Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
          Probability.avg (fun x : claim82OneStepXChoice q =>
            Probability.avg (fun y : claim82OneStepYChoice q =>
              Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
                A q x y W)))) := by
      simpa [A, claim82OneStepStateOfChoices] using hsource
    _ ≤ Probability.avg (fun q : claim82AgreementSample m ell (s - 1) =>
        Probability.avg (fun x : claim82OneStepXChoice q =>
          Probability.avg (fun y : claim82OneStepYChoice q =>
            Probability.avg (fun W : claim82OneStepBridgeChoice q x y =>
              B q x y W + C q x y W)))) := hAvg
    _ = Probability.eventProb (fun q : claim82AgreementSample m ell s =>
          claim82Disagreement L q) +
        Probability.eventProb (fun q : claim82AgreementSample m ell s =>
          claim82Disagreement L q) := by
      simp_rw [Probability.avg_add]
      simpa [B, C] using
        congrArg₂ (fun a b : ℝ => a + b) hleft.symm hright.symm
    _ = 2 * Probability.eventProb (fun q : claim82AgreementSample m ell s =>
        claim82Disagreement L q) := by ring

/-- Iterating the one-step coupling gives the paper's `2^j` downgrade while
keeping every intermediate common-set level in the induction. -/
lemma claim82_relativeDisagreement_iterated_le
    {m ell t r j : ℕ} {Alpha : Type*}
    (hrpos : 0 < r) (hj : j ≤ r)
    (htell : t < ell) (hellm : ell ≤ m)
    (hsmall : r ≤ t - j)
    (F : claim82ExactFamily m ell r Alpha) :
    Probability.eventProb (fun q : claim82AgreementSample m ell (t - j) =>
      claim82ExactDisagreement F q) ≤
      (2 : ℝ) ^ j *
        Probability.eventProb (fun q : claim82AgreementSample m ell t =>
          claim82ExactDisagreement F q) := by
  induction j with
  | zero =>
      simp
  | succ j ih =>
      have hsmallPrev : r ≤ t - j := by omega
      have hpos : 0 < t - j := by omega
      have hstep := claim82_oneStep_relativeDisagreement_le_double
        (m := m) (ell := ell) (s := t - j) (r := r) F hpos (by omega) hellm
      have hsub : (t - j) - 1 = t - (j + 1) := by omega
      have hprev := ih (by omega) hsmallPrev
      calc
        Probability.eventProb (fun q : claim82AgreementSample m ell (t - (j + 1)) =>
            claim82ExactDisagreement F q) =
            Probability.eventProb (fun q : claim82AgreementSample m ell ((t - j) - 1) =>
              claim82ExactDisagreement F q) := by rw [hsub]
        _ ≤ 2 * Probability.eventProb (fun q : claim82AgreementSample m ell (t - j) =>
              claim82ExactDisagreement F q) := hstep
        _ ≤ 2 * ((2 : ℝ) ^ j *
              Probability.eventProb (fun q : claim82AgreementSample m ell t =>
                claim82ExactDisagreement F q)) := by
          exact mul_le_mul_of_nonneg_left hprev (by norm_num)
        _ = (2 : ℝ) ^ (j + 1) *
              Probability.eventProb (fun q : claim82AgreementSample m ell t =>
                claim82ExactDisagreement F q) := by
          rw [pow_succ]
          ring

/-- A target collision is witnessed by exact-level disagreement on its common
carrier. -/
lemma claim82_relativeJointTargetCollisionEvent_implies_exactDisagreement
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r)
    (y : claim82RelativeJointTarget
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :
    claim82RelativeJointTargetCollisionEvent F hj y →
      claim82ExactDisagreement F
        ⟨(y.1.1, (y.1.2.2.2.1, y.1.2.2.2.2)), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact ⟨y.2.2.2.2.1, y.2.2.2.2.2⟩⟩ := by
  intro hEvent hAgree
  let C := claim82RelativeJointTargetSupport hj y
  have hDsubU : y.1.2.2.1 ⊆ y.1.2.1.1 := y.2.2.1
  have hUsubT : y.1.2.1.1 ⊆ y.1.1.1 := y.2.1
  have hCsubT : C.1 ⊆ y.1.1.1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzD | hzL
    · exact hUsubT (hDsubU hzD)
    · exact Finset.sdiff_subset hzL
  have hAgreeC := hAgree
    ⟨C.1, ⟨hCsubT, C.2⟩⟩
  have hneq := hEvent.2.2
  apply hneq
  change
    F y.1.2.2.2.1
        ⟨C.1, ⟨hCsubT.trans y.2.2.2.2.1, C.2⟩⟩ =
      F y.1.2.2.2.2
        ⟨C.1, ⟨hCsubT.trans y.2.2.2.2.2, C.2⟩⟩
  exact hAgreeC

/-- In the nonempty `(U,D)`-fiber regime, target collision probability is
bounded by exact disagreement on the common-set sample. -/
lemma claim82_relativeJointTargetCollisionEvent_eventProb_le_exactDisagreement
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
    (hj : j ≤ r) (hD : r - j ≤ t - r)
    (F : claim82ExactFamily m ell r Alpha) :
    Probability.eventProb
        (fun y : claim82RelativeJointTarget
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
          claim82RelativeJointTargetCollisionEvent F hj y) ≤
      Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
        claim82ExactDisagreement F q) := by
  classical
  let e := claim82_relativeJointTarget_sigmaEquiv
    (m := m) (ell := ell) (t := t) (r := r) (j := j)
  have hkell : t - r + j ≤ ell := by omega
  have hQcard : 0 < Fintype.card (claim82AgreementSample m ell (t - r + j)) := by
    rw [claim82_agreementSample_card hkell]
    apply Nat.mul_pos
    · exact Nat.choose_pos (by omega)
    · exact pow_pos (Nat.choose_pos (by omega)) 2
  let : Nonempty (claim82AgreementSample m ell (t - r + j)) := by
    rw [← Fintype.card_pos_iff]
    exact hQcard
  have hFiberPos :
      0 < Nat.choose (t - r + j) (t - r) *
        Nat.choose (t - r) (r - j) := by
    apply Nat.mul_pos
    · exact Nat.choose_pos (by omega)
    · exact Nat.choose_pos hD
  have hpush :
      Probability.eventProb
          (fun y : claim82RelativeJointTarget
            (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
            claim82RelativeJointTargetCollisionEvent F hj y) =
        Probability.eventProb
          (fun z : (Σ q : claim82AgreementSample m ell (t - r + j),
              claim82RelativeJointTargetFiber q) =>
            claim82RelativeJointTargetCollisionEvent F hj (e.symm z)) := by
    apply Probability.eventProb_equiv e
    intro y
    rw [e.symm_apply_apply]
  have hSigma :=
    Probability.avg_sigma_eq_avg_avg_of_card_eq
      (fiberCard :=
        Nat.choose (t - r + j) (t - r) * Nat.choose (t - r) (r - j))
      (fun q => claim82_relativeJointTargetFiber_card q) hFiberPos
      (fun q z =>
        if claim82RelativeJointTargetCollisionEvent F hj (e.symm ⟨q, z⟩) then
          (1 : ℝ) else 0)
  let targetSample :
      claim82RelativeJointTarget
        (m := m) (ell := ell) (t := t) (r := r) (j := j) →
        claim82AgreementSample m ell (t - r + j) :=
    fun y =>
      ⟨(y.1.1, (y.1.2.2.2.1, y.1.2.2.2.2)), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact ⟨y.2.2.2.2.1, y.2.2.2.2.2⟩⟩
  have hinner : ∀ q : claim82AgreementSample m ell (t - r + j),
      Probability.eventProb
          (fun z : claim82RelativeJointTargetFiber q =>
            claim82RelativeJointTargetCollisionEvent F hj (e.symm ⟨q, z⟩)) ≤
        if claim82ExactDisagreement F q then (1 : ℝ) else 0 := by
    intro q
    by_cases hq : claim82ExactDisagreement F q
    · have hcard : 0 < Fintype.card
          (claim82RelativeJointTargetFiber q) := by
        rw [claim82_relativeJointTargetFiber_card]
        exact hFiberPos
      let : Nonempty (claim82RelativeJointTargetFiber q) := by
        rw [← Fintype.card_pos_iff]
        exact hcard
      have hle := Probability.eventProb_mono (Ω :=
        claim82RelativeJointTargetFiber q)
        (E := fun z =>
          claim82RelativeJointTargetCollisionEvent F hj (e.symm ⟨q, z⟩))
        (F := fun _ => True) (fun _ _ => trivial)
      have htrue :
          Probability.eventProb (fun _ : claim82RelativeJointTargetFiber q => True) =
            1 := by
        rw [Probability.eventProb_const]
        simp [Probability.propIndicator]
      simpa [hq, htrue] using hle
    · have hfalse : ∀ z : claim82RelativeJointTargetFiber q,
          ¬ claim82RelativeJointTargetCollisionEvent F hj (e.symm ⟨q, z⟩) := by
        intro z hz
        have hy := claim82_relativeJointTargetCollisionEvent_implies_exactDisagreement
          F hj (e.symm ⟨q, z⟩) hz
        have hyEq : e (e.symm ⟨q, z⟩) = ⟨q, z⟩ :=
          e.apply_symm_apply ⟨q, z⟩
        have hqEq : targetSample (e.symm ⟨q, z⟩) = q := by
          change (e (e.symm ⟨q, z⟩)).1 = q
          exact congrArg Sigma.fst hyEq
        have hy' : claim82ExactDisagreement F
            (targetSample (e.symm ⟨q, z⟩)) := by
          simpa [targetSample] using hy
        rw [hqEq] at hy'
        exact hq hy'
      have hzero :
          Probability.eventProb
              (fun z : claim82RelativeJointTargetFiber q =>
                claim82RelativeJointTargetCollisionEvent F hj (e.symm ⟨q, z⟩)) =
            0 := by
        have hfun :
            (fun z : claim82RelativeJointTargetFiber q =>
              claim82RelativeJointTargetCollisionEvent F hj (e.symm ⟨q, z⟩)) =
            (fun _ => False) := by
          funext z
          simp [hfalse z]
        rw [hfun, Probability.eventProb_false]
      simp [hq, hzero]
  calc
    Probability.eventProb
          (fun y : claim82RelativeJointTarget
            (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
            claim82RelativeJointTargetCollisionEvent F hj y) =
        Probability.avg (fun z : (Σ q : claim82AgreementSample m ell (t - r + j),
            claim82RelativeJointTargetFiber q) =>
          if claim82RelativeJointTargetCollisionEvent F hj (e.symm z) then
            (1 : ℝ) else 0) := by
      simpa [Probability.eventProb] using hpush
    _ = Probability.avg (fun q : claim82AgreementSample m ell (t - r + j) =>
          Probability.avg (fun z : claim82RelativeJointTargetFiber q =>
            if claim82RelativeJointTargetCollisionEvent F hj (e.symm ⟨q, z⟩) then
              (1 : ℝ) else 0)) := hSigma
    _ ≤ Probability.avg (fun q : claim82AgreementSample m ell (t - r + j) =>
          if claim82ExactDisagreement F q then (1 : ℝ) else 0) := by
      exact Probability.avg_le_avg hinner
    _ = Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
          claim82ExactDisagreement F q) := by
      rfl

/-- If the required `(r-j)`-support cannot fit inside `U`, the target domain is
empty and so is its collision event. -/
lemma claim82_relativeJointTargetCollisionEvent_eventProb_eq_zero_of_not
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (hj : j ≤ r) (hnot : ¬ r - j ≤ t - r)
    (F : claim82ExactFamily m ell r Alpha) :
    Probability.eventProb
        (fun y : claim82RelativeJointTarget
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
          claim82RelativeJointTargetCollisionEvent F hj y) = 0 := by
  classical
  have hfalse : ∀ y : claim82RelativeJointTarget
      (m := m) (ell := ell) (t := t) (r := r) (j := j),
      ¬ claim82RelativeJointTargetCollisionEvent F hj y := by
    intro y _
    have hDcard : y.1.2.2.1.card = r - j := y.2.2.2.1
    have hUcard : y.1.2.1.1.card = t - r :=
      (Finset.mem_powersetCard.mp y.1.2.1.2).2
    have hlecard : y.1.2.2.1.card ≤ y.1.2.1.1.card :=
      Finset.card_le_card y.2.2.1
    exfalso
    apply hnot
    omega
  have hfun :
      (fun y : claim82RelativeJointTarget
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
        claim82RelativeJointTargetCollisionEvent F hj y) =
      (fun _ => False) := by
    funext y
    simp [hfalse y]
  rw [hfun, Probability.eventProb_false]

/-- The target collision probability is always bounded by disagreement on the
common-set sample, including the empty-fiber parameter regime. -/
lemma claim82_relativeJointTargetCollisionEvent_eventProb_le_exactDisagreement_of_parameters
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
    (hj : j ≤ r)
    (F : claim82ExactFamily m ell r Alpha) :
    Probability.eventProb
        (fun y : claim82RelativeJointTarget
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
          claim82RelativeJointTargetCollisionEvent F hj y) ≤
      Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
        claim82ExactDisagreement F q) := by
  by_cases hD : r - j ≤ t - r
  · exact claim82_relativeJointTargetCollisionEvent_eventProb_le_exactDisagreement
      hrt htell hellm hj hD F
  · rw [claim82_relativeJointTargetCollisionEvent_eventProb_eq_zero_of_not
      hj hD F]
    exact Probability.eventProb_nonneg _

/-- The conditioned extension fiber used by the fixed-`U` part of the
reverse-union-bound argument. -/
abbrev claim82RelativeExtension
    {m ell u : ℕ} (U : claim82Carrier m u) : Type :=
  {S : claim82Carrier m ell // U.1 ⊆ S.1}

/-- The complement of a fixed base carrier is coordinatized by the smaller
slice ground set used in the reverse-union argument. -/
noncomputable def claim82_complement_equiv_fin
    {m t r : ℕ} (U : claim82Carrier m (t - r)) :
    Fin (m - (t - r)) ≃
      ↥((Finset.univ : Finset (Fin m)) \ U.1) := by
  classical
  have hUcard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  have hcard : Fintype.card
      (↥((Finset.univ : Finset (Fin m)) \ U.1)) =
      m - (t - r) := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset
      (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hUcard]
  exact (Fintype.orderIsoFinOfCardEq
    (↥((Finset.univ : Finset (Fin m)) \ U.1)) hcard).toEquiv

/-- The fixed-`U` extension fiber is a uniform slice on the complement of
`U`.  This is the finite transport used by the reverse-union estimate. -/
noncomputable def claim82_relativeExtension_equiv_uniformSlice
    {m ell t r : ℕ}
    (hrt : r ≤ t) (htell : t ≤ ell)
    (U : claim82Carrier m (t - r)) :
    claim82RelativeExtension (ell := ell) U ≃
      uniformSlice (m - (t - r)) (ell - (t - r)) := by
  classical
  let C : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)) \ U.1
  let e : Fin (m - (t - r)) ≃ C := claim82_complement_equiv_fin U
  let f : Fin (m - (t - r)) → Fin m := fun x => (e x).1
  have hf : Function.Injective f := by
    intro x y hxy
    apply e.injective
    exact Subtype.ext hxy
  have hfrange : ∀ x : Fin m, x ∈ C ↔ x ∈ Set.range f := by
    intro x
    constructor
    · intro hx
      let y : C := ⟨x, hx⟩
      exact ⟨e.symm y, by simp [f, y]⟩
    · rintro ⟨y, rfl⟩
      exact (e y).2
  have hUcard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  let fwd : claim82RelativeExtension (ell := ell) U →
      uniformSlice (m - (t - r)) (ell - (t - r)) := fun S => by
    have hSsub : S.1.1 \ U.1 ⊆ C := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        (Finset.mem_sdiff.mp hx).2⟩
    have hSCard : (S.1.1 \ U.1).card = ell - (t - r) := by
      have hEll : S.1.1.card = ell :=
        (Finset.mem_powersetCard.mp S.1.2).2
      rw [Finset.card_sdiff_of_subset S.2, hEll, hUcard]
    have hfilter :
        (S.1.1 \ U.1).filter (fun x => x ∈ Set.range f) = S.1.1 \ U.1 := by
      ext x
      constructor
      · intro hx
        exact (Finset.mem_filter.mp hx).1
      · intro hx
        exact Finset.mem_filter.mpr ⟨hx, (hfrange x).1 (hSsub hx)⟩
    have hQ :
        (S.1.1 \ U.1).preimage f (hf.injOn) ∈
          (Finset.univ : Finset (Fin (m - (t - r)))).powersetCard
            (ell - (t - r)) := by
      apply Finset.mem_powersetCard.mpr
      constructor
      · exact Finset.subset_univ _
      · calc
          ((S.1.1 \ U.1).preimage f (hf.injOn)).card =
              ((S.1.1 \ U.1).filter (fun x => x ∈ Set.range f)).card :=
            Finset.card_preimage (S.1.1 \ U.1) f (hf.injOn)
          _ = (S.1.1 \ U.1).card := by rw [hfilter]
          _ = ell - (t - r) := hSCard
    exact ⟨(S.1.1 \ U.1).preimage f (hf.injOn), hQ⟩
  let g : uniformSlice (m - (t - r)) (ell - (t - r)) →
      claim82RelativeExtension (ell := ell) U := fun R => by
    let M := R.1.image f
    have hMsub : M ⊆ C := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact (e y).2
    have hMcard : M.card = R.1.card :=
      Finset.card_image_iff.mpr hf.injOn
    have hRcard : R.1.card = ell - (t - r) :=
      (Finset.mem_powersetCard.mp R.2).2
    have hdisj : Disjoint U.1 M := by
      refine Finset.disjoint_left.2 ?_
      intro x hxU hxM
      exact (Finset.mem_sdiff.mp (hMsub hxM)).2 hxU
    have hScard : (U.1 ∪ M).card = ell := by
      rw [Finset.card_union_of_disjoint hdisj, hUcard, hMcard, hRcard]
      omega
    have hS : U.1 ∪ M ∈ claim82Carrier m ell := by
      apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.subset_univ _, hScard⟩
    refine ⟨⟨U.1 ∪ M, hS⟩, ?_⟩
    exact Finset.subset_union_left
  have hleft : Function.LeftInverse g fwd := by
    intro S
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change x ∈ U.1 ∪ Finset.image f (fwd S).1 ↔ x ∈ S.1.1
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxU | hxM
      · exact S.2 hxU
      · rcases Finset.mem_image.mp hxM with ⟨y, hy, hfy⟩
        have hy' : f y ∈ S.1.1 \ U.1 :=
          Finset.mem_preimage.mp (by
            change y ∈ (S.1.1 \ U.1).preimage f (hf.injOn) at hy
            exact hy)
        simpa [hfy] using (Finset.mem_sdiff.mp hy').1
    · intro hxS
      by_cases hxU : x ∈ U.1
      · exact Finset.mem_union.mpr (Or.inl hxU)
      · apply Finset.mem_union.mpr (Or.inr ?_)
        apply Finset.mem_image.mpr
        have hxC : x ∈ C := by
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩
        obtain ⟨y, hy⟩ := (hfrange x).1 hxC
        refine ⟨y, ?_, hy⟩
        have hy' : y ∈ (S.1.1 \ U.1).preimage f (hf.injOn) := by
          apply Finset.mem_preimage.mpr
          have hfyS : f y ∈ S.1.1 := by simpa [hy] using hxS
          have hfyU : f y ∉ U.1 := by simpa [hy] using hxU
          exact Finset.mem_sdiff.mpr ⟨hfyS, hfyU⟩
        simpa [fwd] using hy'
  have hright : Function.RightInverse g fwd := by
    intro R
    apply Subtype.ext
    ext x
    dsimp [fwd, g]
    change x ∈ ((g R).1.1 \ U.1).preimage f (hf.injOn) ↔ x ∈ R.1
    constructor
    · intro hx
      rcases Finset.mem_preimage.mp hx with hxf
      rcases Finset.mem_sdiff.mp hxf with hxUnion
      rcases Finset.mem_union.mp hxUnion.1 with hxU | hxM
      · exact False.elim (hxUnion.2 hxU)
      · rcases Finset.mem_image.mp hxM with ⟨y, hy, hfy⟩
        have hxy : y = x := hf hfy
        simpa [hxy] using hy
    · intro hx
      apply Finset.mem_preimage.mpr
      apply Finset.mem_sdiff.mpr
      refine ⟨?_, ?_⟩
      · apply Finset.mem_union.mpr (Or.inr _)
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      · intro hxU
        exact (Finset.mem_sdiff.mp
          ((hfrange (f x)).2 ⟨x, rfl⟩)).2 hxU
  exact Equiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩

/-! ### Vector-valued relative state

At stage `j`, the paper's decoder retains every outside level `q ≤ j`.  For a
fixed outside set `L`, its value is a function of the complementary inside
support `D`; plurality is taken in this function-valued alphabet. -/

/-- An outside set together with its exact level and the bounds needed to form
the degree-`r` support `D ∪ L`. -/
abbrev claim82RelativeVectorLevel
    {m t r j : ℕ} (U : claim82Carrier m (t - r)) : Type :=
  Σ q : {q : ℕ // q ≤ j ∧ q ≤ r},
    claim82RelativeAddedOutside (j := q.1) U

/-- The inside supports `D ⊆ U` of size `r - q` matching an outside set `L` of level `q`. -/
abbrev claim82RelativeVectorLevelInside
    {m t r j : ℕ} (U : claim82Carrier m (t - r))
    (L : claim82RelativeVectorLevel (j := j) U) : Type :=
  claim82RelativeInsideSupport (j := L.1.1) U

/-- The exact `r`-support `D ∪ L` of a carrier `S ⊇ D ∪ L`, for an outside set `L` of some level
and a matching inside support `D`. -/
noncomputable def claim82RelativeVectorLiftSupport
    {m ell t r j : ℕ}
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeVectorLevel (j := j) U)
    (D : claim82RelativeVectorLevelInside U L)
    (S : claim82Carrier m ell)
    (hDS : D.1 ∪ L.2.1 ⊆ S.1) :
    claim82ExactSupport m r S.1 := by
  have hdisj : Disjoint D.1 L.2.1 := by
    refine Finset.disjoint_left.2 ?_
    intro x hxD hxL
    exact (Finset.mem_sdiff.mp (L.2.2.1 hxL)).2 (D.2.1 hxD)
  have hcard : (D.1 ∪ L.2.1).card = r := by
    rw [Finset.card_union_of_disjoint hdisj, D.2.2, L.2.2.2]
    have hq : L.1.1 ≤ r := L.1.2.2
    omega
  exact ⟨D.1 ∪ L.2.1, hDS, hcard⟩

/-- The value `F S (D ∪ L)` of the local family on the support `D ∪ L` of an extension
`S ⊇ U ∪ L`. -/
noncomputable def claim82RelativeVectorValueAt
    {m ell t r j : ℕ} {Alpha : Type*}
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeVectorLevel (j := j) U)
    (D : claim82RelativeVectorLevelInside U L)
    (S : claim82RelativeExtension (ell := ell) U)
    (hLS : L.2.1 ⊆ S.1.1) : Alpha :=
  F S.1 (claim82RelativeVectorLiftSupport U L D S.1 (by
    intro x hx
    rcases Finset.mem_union.mp hx with hxD | hxL
    · exact S.2 (D.2.1 hxD)
    · exact hLS hxL))

/-- The state of the vector-valued recursion for the decoder `g_U[L]` at stage `j`. For each
outside set `L` of level at most `j`, `value L` is a function of the inside support `D`; `good i`
and `excellent i` are the level-`i` carrier predicates for `i ≤ j`. -/
structure claim82RelativeVectorState
    (m ell t r : ℕ) (Alpha : Type*)
    (U : claim82Carrier m (t - r)) (j : ℕ) where
  value :
    ∀ L : claim82RelativeVectorLevel (j := j) U,
      claim82RelativeVectorLevelInside U L → Alpha
  good :
    ∀ i : ℕ, i ≤ j → claim82RelativeExtension (ell := ell) U → Prop
  excellent :
    ∀ i : ℕ, i ≤ j → claim82RelativeExtension (ell := ell) U → Prop

/-- Stage `0` of the vector recursion: for the empty outside set, `value` is the plurality over
all extensions `S ⊇ U` of the function `D ↦ F S D`. Every extension is `0`-good, and it is
`0`-excellent when it agrees with this plurality. -/
noncomputable def claim82RelativeVectorStateBase
    {m ell t r : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r)) :
    claim82RelativeVectorState m ell t r Alpha U 0 := by
  classical
  let newValue :
      ∀ L : claim82RelativeVectorLevel (j := 0) U,
        claim82RelativeVectorLevelInside U L → Alpha :=
    fun L => by
      have hq : L.1.1 = 0 := Nat.eq_zero_of_le_zero L.1.2.1
      have hLzero : L.2.1 = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [L.2.2.2, hq]
      exact claim82RelativeVote (fun S : claim82RelativeExtension (ell := ell) U =>
        fun D => claim82RelativeVectorValueAt F U L D S (by simp [hLzero]))
  exact
    { value := newValue
      good := fun i hi S => True
      excellent := fun i hi S => by
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst i
        exact True ∧ ∀ (L : claim82RelativeVectorLevel (j := 0) U),
          ∀ hLS : L.2.1 ⊆ S.1.1,
          ∀ D : claim82RelativeVectorLevelInside U L,
            claim82RelativeVectorValueAt F U L D S hLS =
              newValue L D }

/-- The vote fiber of an outside set `L` at level `j + 1`: the `j`-excellent extensions of `U`
containing `L`. -/
abbrev claim82RelativeVectorVoteFiber
    {m ell t r j : ℕ} {Alpha : Type*}
    (U : claim82Carrier m (t - r))
    (prev : claim82RelativeVectorState m ell t r Alpha U j)
    (L : claim82RelativeVectorLevel (j := j + 1) U) : Type :=
  {S : claim82RelativeExtension (ell := ell) U //
    L.2.1 ⊆ S.1.1 ∧ prev.excellent j (le_refl j) S}

noncomputable instance claim82RelativeVectorVoteFiber.instFintype
    {m ell t r j : ℕ} {Alpha : Type*}
    (U : claim82Carrier m (t - r))
    (prev : claim82RelativeVectorState m ell t r Alpha U j)
    (L : claim82RelativeVectorLevel (j := j + 1) U) :
    Fintype (claim82RelativeVectorVoteFiber U prev L) := by
  classical
  exact Fintype.subtype
    ((Finset.univ : Finset (claim82RelativeExtension (ell := ell) U)).filter
      (fun S => L.2.1 ⊆ S.1.1 ∧ prev.excellent j (le_refl j) S))
    (fun S => by simp)

/-- One step of the vector recursion, from stage `j` to stage `j + 1`. Values at levels at most
`j` are kept; for a new outside `(j + 1)`-set `L`, `value L` is the plurality of
`D ↦ F S (D ∪ L)` over the vote fiber of `L`. An extension is `(j + 1)`-good if it is
`j`-excellent and no outside `(j + 1)`-set `L ⊆ S \ U` has fewer than half of its containing
extensions `j`-excellent; it is `(j + 1)`-excellent if it is `(j + 1)`-good and agrees with
`value L` for every outside set `L ⊆ S` of level at most `j + 1`. -/
noncomputable def claim82RelativeVectorStateStep
    {m ell t r : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r)) (j : ℕ)
    (prev : claim82RelativeVectorState m ell t r Alpha U j) :
    claim82RelativeVectorState m ell t r Alpha U (j + 1) := by
  classical
  let newValue :
      ∀ L : claim82RelativeVectorLevel (j := j + 1) U,
        claim82RelativeVectorLevelInside U L → Alpha :=
    fun L => by
      by_cases hOld : L.1.1 ≤ j
      · let Lprev : claim82RelativeVectorLevel (j := j) U :=
          ⟨⟨L.1.1, ⟨hOld, L.1.2.2⟩⟩, L.2⟩
        exact prev.value Lprev
      · exact claim82RelativeVote (fun S : claim82RelativeVectorVoteFiber U prev L =>
          fun D => claim82RelativeVectorValueAt F U L D S.1 S.2.1)
  let goodCarrier : claim82RelativeExtension (ell := ell) U → Prop :=
    fun S =>
      prev.excellent j (le_refl j) S ∧
      ¬ ∃ L : claim82RelativeAddedOutside (j := j + 1) U,
        L.1 ⊆ S.1.1 \ U.1 ∧
        2 * ((Finset.univ : Finset (claim82RelativeExtension (ell := ell) U)).filter
          (fun R => L.1 ⊆ R.1.1 ∧
            prev.excellent j (le_refl j) R)).card <
        ((Finset.univ : Finset (claim82RelativeExtension (ell := ell) U)).filter
          (fun R => L.1 ⊆ R.1.1)).card
  exact
    { value := newValue
      good := fun i hi S => by
        by_cases hOld : i ≤ j
        · exact prev.good i hOld S
        · exact goodCarrier S
      excellent := fun i hi S => by
        by_cases hOld : i ≤ j
        · exact prev.excellent i hOld S
        · exact goodCarrier S ∧
            ∀ L : claim82RelativeVectorLevel (j := j + 1) U,
              ∀ hLS : L.2.1 ⊆ S.1.1,
              ∀ D : claim82RelativeVectorLevelInside U L,
                claim82RelativeVectorValueAt F U L D S hLS =
                  newValue L D }

/-- The vector recursion run for `j` stages from `claim82RelativeVectorStateBase`. -/
noncomputable def claim82RelativeVectorStateFamily
    {m ell t r : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r)) (j : ℕ) :
    claim82RelativeVectorState m ell t r Alpha U j :=
  Nat.rec (claim82RelativeVectorStateBase F U)
    (fun j prev => claim82RelativeVectorStateStep F U j prev) j

/-- Eligibility for the vector-valued vote at level `j`: every carrier when `j = 0`, and the
`(j - 1)`-excellent carriers of the vector recursion when `j > 0`. The paper treats every carrier
as `(-1)`-excellent. -/
def claim82RelativeVectorPreviousExcellent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (S : claim82RelativeExtension (ell := ell) U) : Prop :=
  j = 0 ∨
    (claim82RelativeVectorStateFamily F U (j - 1)).excellent
      (j - 1) (le_refl (j - 1)) S

lemma claim82_relativeVectorStateFamily_excellent_agrees
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (S : claim82RelativeExtension (ell := ell) U)
    (hExcellent :
      (claim82RelativeVectorStateFamily F U j).excellent
        j (le_refl j) S)
    (L : claim82RelativeVectorLevel (j := j) U)
    (hLS : L.2.1 ⊆ S.1.1) :
    (fun D : claim82RelativeVectorLevelInside U L =>
      claim82RelativeVectorValueAt F U L D S hLS) =
      (claim82RelativeVectorStateFamily F U j).value L := by
  induction j with
  | zero =>
      change (claim82RelativeVectorStateBase F U).excellent
        0 (le_refl 0) S at hExcellent
      change True ∧
        ∀ (L : claim82RelativeVectorLevel (j := 0) U)
          (hLS : L.2.1 ⊆ S.1.1)
          (D : claim82RelativeVectorLevelInside U L),
          claim82RelativeVectorValueAt F U L D S hLS =
            (claim82RelativeVectorStateBase F U).value L D at hExcellent
      funext D
      exact hExcellent.2 L hLS D
  | succ j ih =>
      change
        (claim82RelativeVectorStateStep F U j
          (claim82RelativeVectorStateFamily F U j)).excellent
            (j + 1) (le_refl (j + 1)) S at hExcellent
      have hnot : ¬ j + 1 ≤ j := by omega
      dsimp [claim82RelativeVectorStateStep] at hExcellent
      simp only [dite_eq_right hnot] at hExcellent
      funext D
      exact hExcellent.2 L hLS D

lemma claim82_relativeVectorGoodNotExcellent_witness
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (S : claim82RelativeExtension (ell := ell) U) :
    (claim82RelativeVectorStateFamily F U j).good j (le_refl j) S ∧
        ¬ (claim82RelativeVectorStateFamily F U j).excellent
          j (le_refl j) S →
      ∃ L : claim82RelativeVectorLevel (j := j) U,
        L.1.1 = j ∧
          ∃ hLS : L.2.1 ⊆ S.1.1,
            claim82RelativeVectorPreviousExcellent (j := j) F U S ∧
              (fun D : claim82RelativeVectorLevelInside U L =>
                claim82RelativeVectorValueAt F U L D S hLS) ≠
                (claim82RelativeVectorStateFamily F U j).value L := by
  induction j with
  | zero =>
      intro hBad
      change
        (True ∧
          ¬ (True ∧
            ∀ (L : claim82RelativeVectorLevel (j := 0) U)
              (hLS : L.2.1 ⊆ S.1.1)
              (D : claim82RelativeVectorLevelInside U L),
              claim82RelativeVectorValueAt F U L D S hLS =
                (claim82RelativeVectorStateBase F U).value L D))
        at hBad
      by_contra hNo
      apply hBad.2
      constructor
      · trivial
      · intro L hLS D
        have hEq :
            (fun D : claim82RelativeVectorLevelInside U L =>
              claim82RelativeVectorValueAt F U L D S hLS) =
              (claim82RelativeVectorStateBase F U).value L := by
          by_contra hneq
          apply hNo
          refine ⟨L, ?_, hLS, ?_, hneq⟩
          · exact Nat.eq_zero_of_le_zero L.1.2.1
          · exact Or.inl rfl
        exact congrFun hEq D
  | succ j ih =>
      change
        (claim82RelativeVectorStateStep F U j
          (claim82RelativeVectorStateFamily F U j)).good
            (j + 1) (le_refl (j + 1)) S ∧
          ¬ (claim82RelativeVectorStateStep F U j
            (claim82RelativeVectorStateFamily F U j)).excellent
              (j + 1) (le_refl (j + 1)) S →
        ∃ L : claim82RelativeVectorLevel (j := j + 1) U,
          L.1.1 = j + 1 ∧
            ∃ hLS : L.2.1 ⊆ S.1.1,
              claim82RelativeVectorPreviousExcellent (j := j + 1) F U S ∧
                (fun D : claim82RelativeVectorLevelInside U L =>
                  claim82RelativeVectorValueAt F U L D S hLS) ≠
                (claim82RelativeVectorStateStep F U j
                  (claim82RelativeVectorStateFamily F U j)).value L
      intro hBad
      have hnot : ¬ j + 1 ≤ j := by omega
      dsimp [claim82RelativeVectorStateStep] at hBad
      simp only [dite_eq_right hnot] at hBad
      by_contra hNo
      apply hBad.2
      constructor
      · exact hBad.1
      · intro L hLS D
        by_cases hOld : L.1.1 ≤ j
        · rw [dite_eq_left hOld]
          let Lprev : claim82RelativeVectorLevel (j := j) U :=
            ⟨⟨L.1.1, ⟨hOld, L.1.2.2⟩⟩, L.2⟩
          have hprev :=
            claim82_relativeVectorStateFamily_excellent_agrees
              F U S hBad.1.1 Lprev hLS
          exact congrFun hprev D
        · have hle : L.1.1 ≤ j + 1 := L.1.2.1
          have hEq : L.1.1 = j + 1 := by omega
          rw [dite_eq_right hOld]
          by_contra hneq
          apply hNo
          refine ⟨L, hEq, hLS, ?_, ?_⟩
          · exact Or.inr hBad.1.1
          · intro hfun
            apply hneq
            have hstepValue :
                (claim82RelativeVectorStateStep F U j
                  (claim82RelativeVectorStateFamily F U j)).value L =
                claim82RelativeVote (fun S :
                    claim82RelativeVectorVoteFiber U
                      (claim82RelativeVectorStateFamily F U j) L =>
                  fun D => claim82RelativeVectorValueAt F U L D S.1 S.2.1) := by
              dsimp [claim82RelativeVectorStateStep]
              simp only [dite_eq_right hOld]
            rw [hstepValue] at hfun
            exact congrFun hfun D

/-- An outside `j`-set, viewed as a vector level of level exactly `j`. -/
def claim82RelativeVectorExactLevel
    {m t r j : ℕ}
    (U : claim82Carrier m (t - r))
    (hj : j ≤ r)
    (L : claim82RelativeAddedOutside (j := j) U) :
    claim82RelativeVectorLevel (j := j) U :=
  ⟨⟨j, ⟨le_refl j, hj⟩⟩, L⟩

/-- The vector levels whose level is exactly `j`. -/
abbrev claim82RelativeVectorExactLevelIndex
    {m t r j : ℕ} (U : claim82Carrier m (t - r)) : Type :=
  {L : claim82RelativeVectorLevel (j := j) U // L.1.1 = j}

noncomputable instance claim82RelativeVectorExactLevelIndex.instFintype
    {m t r j : ℕ} (U : claim82Carrier m (t - r)) :
    Fintype (claim82RelativeVectorExactLevelIndex (j := j) U) := by
  classical
  letI : Finite {q : ℕ // q ≤ j ∧ q ≤ r} := by
    let f : {q : ℕ // q ≤ j ∧ q ≤ r} → Fin (j + 1) :=
      fun q => ⟨q.1, by omega⟩
    exact Finite.of_injective f (by
      intro q q' h
      apply Subtype.ext
      exact congrArg Fin.val h)
  letI (q : {q : ℕ // q ≤ j ∧ q ≤ r}) :
      Finite (claim82RelativeAddedOutside (j := q.1) U) := by
    exact Finite.of_injective (fun L => L.1) Subtype.val_injective
  exact Fintype.ofFinite _

/-- The mismatch event for one exact-level outside set `L` at stage `j`: the extension `S` is
`j`-good, contains `L`, is eligible at level `j`, and its restriction function `D ↦ F S (D ∪ L)`
differs from the decoder value at `L`. -/
def claim82RelativeVectorMismatchAt
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeVectorExactLevelIndex (j := j) U)
    (S : claim82RelativeExtension (ell := ell) U) : Prop :=
  (claim82RelativeVectorStateFamily F U j).good j (le_refl j) S ∧
    ∃ hLS : L.1.2.1 ⊆ S.1.1,
      claim82RelativeVectorPreviousExcellent (j := j) F U S ∧
        (fun D : claim82RelativeVectorLevelInside U L.1 =>
          claim82RelativeVectorValueAt F U L.1 D S hLS) ≠
        (claim82RelativeVectorStateFamily F U j).value L.1

lemma claim82_relativeVectorGoodNotExcellent_extension_union
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r)) :
    Probability.eventProb
        (fun S : claim82RelativeExtension (ell := ell) U =>
          (claim82RelativeVectorStateFamily F U j).good j (le_refl j) S ∧
            ¬ (claim82RelativeVectorStateFamily F U j).excellent
              j (le_refl j) S) ≤
      ∑ L : claim82RelativeVectorExactLevelIndex (j := j) U,
        Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
          claim82RelativeVectorMismatchAt F U L S) := by
  classical
  apply le_trans
    (Probability.eventProb_mono (fun S hS => by
      obtain ⟨L, hLevel, hLS, hPrev, hneq⟩ :=
        claim82_relativeVectorGoodNotExcellent_witness F U S hS
      refine ⟨⟨L, hLevel⟩, hS.1, hLS, hPrev, hneq⟩))
    (Probability.eventProb_exists_le_sum
      (fun L : claim82RelativeVectorExactLevelIndex (j := j) U =>
        claim82RelativeVectorMismatchAt F U L))

/-- The first collision step for the vector-valued recursion.  The alphabet
is the whole inside-support restriction, so this retains the paper's
function-level mismatch before exposing any coordinate `D`. -/
lemma claim82_relativeVectorStateStep_mismatch_le_collision
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeVectorLevel (j := j + 1) U)
    (hOld : ¬ L.1.1 ≤ j)
    [Nonempty (claim82RelativeVectorVoteFiber U
      (claim82RelativeVectorStateFamily F U j) L)] :
    Probability.eventProb (fun S : claim82RelativeVectorVoteFiber U
        (claim82RelativeVectorStateFamily F U j) L =>
      (fun D => claim82RelativeVectorValueAt F U L D S.1 S.2.1) ≠
        (claim82RelativeVectorStateStep F U j
          (claim82RelativeVectorStateFamily F U j)).value L) ≤
      Probability.eventProb (fun p : claim82RelativeVectorVoteFiber U
          (claim82RelativeVectorStateFamily F U j) L ×
          claim82RelativeVectorVoteFiber U
            (claim82RelativeVectorStateFamily F U j) L =>
        (fun D => claim82RelativeVectorValueAt F U L D p.1.1 p.1.2.1) ≠
          (fun D => claim82RelativeVectorValueAt F U L D p.2.1 p.2.2.1)) := by
  classical
  let f : claim82RelativeVectorVoteFiber U
      (claim82RelativeVectorStateFamily F U j) L →
      claim82RelativeVectorLevelInside U L → Alpha :=
    fun S D => claim82RelativeVectorValueAt F U L D S.1 S.2.1
  let : DecidableEq (claim82RelativeVectorLevelInside U L → Alpha) :=
    Classical.decEq _
  have hvote : claim82RelativeVote f = PCP.ALMSS.pluralityValue f := by
    unfold claim82RelativeVote
    split
    · rfl
    · next h => exact (h inferInstance).elim
  have hpoint : ∀ b : claim82RelativeVectorVoteFiber U
      (claim82RelativeVectorStateFamily F U j) L,
      Probability.eventProb (fun a => f a ≠ claim82RelativeVote f) ≤
        Probability.eventProb (fun a => f a ≠ f b) := by
    intro b
    have hmax := PCP.ALMSS.fiber_card_le_pluralityValue f (f b)
    have hmaxprob :
        Probability.eventProb (fun a => f a = f b) ≤
          Probability.eventProb (fun a => f a = claim82RelativeVote f) := by
      rw [Probability.eventProb_eq_filter_card_div,
        Probability.eventProb_eq_filter_card_div, hvote]
      have hmax' :
          (((Finset.univ.filter (fun a => f a = f b)).card : ℝ)) ≤
            (((Finset.univ.filter
              (fun a => f a = PCP.ALMSS.pluralityValue f)).card : ℝ)) := by
        exact_mod_cast hmax
      exact (div_le_div_iff_of_pos_right (by positivity :
        (Fintype.card (claim82RelativeVectorVoteFiber U
          (claim82RelativeVectorStateFamily F U j) L) : ℝ) > 0)).2 hmax'
    rw [Probability.eventProb_not_eq_one_sub,
      Probability.eventProb_not_eq_one_sub]
    linarith
  have hcollision : Probability.eventProb (fun a => f a ≠ claim82RelativeVote f) ≤
      Probability.eventProb (fun p :
          claim82RelativeVectorVoteFiber U
            (claim82RelativeVectorStateFamily F U j) L ×
          claim82RelativeVectorVoteFiber U
            (claim82RelativeVectorStateFamily F U j) L =>
        f p.1 ≠ f p.2) := by
    calc
      Probability.eventProb (fun a => f a ≠ claim82RelativeVote f) ≤
          Probability.avg (fun b => Probability.eventProb (fun a => f a ≠ f b)) := by
        calc
          Probability.eventProb (fun a => f a ≠ claim82RelativeVote f) =
              Probability.avg (fun _b =>
                Probability.eventProb (fun a => f a ≠ claim82RelativeVote f)) := by
            exact (Probability.avg_const _).symm
          _ ≤ Probability.avg (fun b => Probability.eventProb (fun a => f a ≠ f b)) :=
            Probability.avg_le_avg hpoint
      _ = Probability.eventProb (fun p :
          claim82RelativeVectorVoteFiber U
            (claim82RelativeVectorStateFamily F U j) L ×
          claim82RelativeVectorVoteFiber U
            (claim82RelativeVectorStateFamily F U j) L =>
            f p.1 ≠ f p.2) := by
        rw [Probability.eventProb_prod_eq_avg_left]
  have hvalue :
      (claim82RelativeVectorStateStep F U j
        (claim82RelativeVectorStateFamily F U j)).value L =
        claim82RelativeVote f := by
    dsimp [claim82RelativeVectorStateStep]
    simp only [dite_eq_right hOld]
    rfl
  rw [hvalue]
  simpa [f] using hcollision

/-- Goodness at a new vector level leaves at least half of the common
fiber in the predecessor-excellent set. -/
lemma claim82_relativeVectorPreviousExcellent_half_on_commonFiber
    {m ell t r k : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeVectorLevel (j := k + 1) U)
    (hLevel : L.1.1 = k + 1)
    (S : claim82Carrier m ell)
    (hUS : U.1 ⊆ S.1)
    (hLS : L.2.1 ⊆ S.1)
    (hGood : (claim82RelativeVectorStateFamily F U (k + 1)).good
      (k + 1) (le_refl (k + 1)) ⟨S, hUS⟩) :
    (1 : ℝ) / 2 ≤
      Probability.eventProb
        (fun R : {R : claim82RelativeExtension (ell := ell) U //
          L.2.1 ⊆ R.1.1} =>
          (claim82RelativeVectorStateFamily F U k).excellent
            k (le_refl k) R.1) := by
  classical
  have hnot : ¬ k + 1 ≤ k := by omega
  change (claim82RelativeVectorStateStep F U k
    (claim82RelativeVectorStateFamily F U k)).good
      (k + 1) (le_refl (k + 1)) ⟨S, hUS⟩ at hGood
  dsimp [claim82RelativeVectorStateStep] at hGood
  simp only [dite_eq_right hnot] at hGood
  let Lraw : claim82RelativeAddedOutside (j := k + 1) U :=
    ⟨L.2.1, ⟨L.2.2.1, by simpa [hLevel] using L.2.2.2⟩⟩
  have hLsubSdiff : Lraw.1 ⊆ S.1 \ U.1 := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hLS hx, (Finset.mem_sdiff.mp (L.2.2.1 hx)).2⟩
  let goodCount :=
    ((Finset.univ : Finset (claim82RelativeExtension (ell := ell) U)).filter
      (fun R => L.2.1 ⊆ R.1.1 ∧
        (claim82RelativeVectorStateFamily F U k).excellent
          k (le_refl k) R)).card
  let allCount :=
    ((Finset.univ : Finset (claim82RelativeExtension (ell := ell) U)).filter
      (fun R => L.2.1 ⊆ R.1.1)).card
  have hnotbad : ¬ 2 * goodCount < allCount := by
    intro hbad
    apply hGood.2
    exact ⟨Lraw, hLsubSdiff, by simpa [goodCount, allCount, Lraw] using hbad⟩
  let rawAll : Finset (claim82RelativeExtension (ell := ell) U) :=
    Finset.univ.filter (fun R => L.2.1 ⊆ R.1.1)
  let : Fintype rawAll := Fintype.subtype rawAll (fun R => by simp)
  let eAll :
      {R : claim82RelativeExtension (ell := ell) U // L.2.1 ⊆ R.1.1} ≃
        rawAll :=
    { toFun := fun R => ⟨R.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, R.2⟩⟩
      invFun := fun R => ⟨R.1, (Finset.mem_filter.mp R.2).2⟩
      left_inv := by intro R; rfl
      right_inv := by intro R; rfl }
  have hAllCard :
      Fintype.card
          {R : claim82RelativeExtension (ell := ell) U // L.2.1 ⊆ R.1.1} =
        allCount := by
    rw [Fintype.card_congr eAll]
    rw [Fintype.card_coe]
  let rawGood : Finset (claim82RelativeExtension (ell := ell) U) :=
    Finset.univ.filter (fun R => L.2.1 ⊆ R.1.1 ∧
      (claim82RelativeVectorStateFamily F U k).excellent
        k (le_refl k) R)
  let : Fintype rawGood := Fintype.subtype rawGood (fun R => by simp)
  let eGood : {R :
      {R : claim82RelativeExtension (ell := ell) U // L.2.1 ⊆ R.1.1} //
      (claim82RelativeVectorStateFamily F U k).excellent k (le_refl k) R.1} ≃
      rawGood :=
    { toFun := fun R => ⟨R.1.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, R.1.2, R.2⟩⟩
      invFun := fun R => ⟨⟨R.1, (Finset.mem_filter.mp R.2).2.1⟩,
        (Finset.mem_filter.mp R.2).2.2⟩
      left_inv := by intro R; rfl
      right_inv := by intro R; rfl }
  have hGoodCard : Fintype.card {R :
      {R : claim82RelativeExtension (ell := ell) U // L.2.1 ⊆ R.1.1} //
      (claim82RelativeVectorStateFamily F U k).excellent k (le_refl k) R.1} =
      goodCount := by
    rw [Fintype.card_congr eGood]
    rw [Fintype.card_coe]
  have hprob : Probability.eventProb
      (fun R :
          {R : claim82RelativeExtension (ell := ell) U // L.2.1 ⊆ R.1.1} =>
        (claim82RelativeVectorStateFamily F U k).excellent k (le_refl k) R.1) =
      (goodCount : ℝ) / allCount := by
    rw [Probability.eventProb_eq_filter_card_div, ← Fintype.card_subtype,
      hGoodCard, hAllCard]
  have hAllPos : 0 < allCount := by
    dsimp [allCount]
    apply Finset.card_pos.mpr
    refine ⟨⟨S, hUS⟩, Finset.mem_filter.mpr ?_⟩
    exact ⟨Finset.mem_univ _, hLS⟩
  have hAllPosR : (0 : ℝ) < allCount := by exact_mod_cast hAllPos
  have hineq : allCount ≤ 2 * goodCount := Nat.le_of_not_gt hnotbad
  have hineqR : (allCount : ℝ) ≤ 2 * goodCount := by exact_mod_cast hineq
  have hratio : (1 : ℝ) / 2 ≤ (goodCount : ℝ) / allCount := by
    rw [le_div_iff₀ hAllPosR]
    nlinarith
  rw [hprob]
  exact hratio

/-- Fubini for the relative-decoding sample: its uniform average is the
uniform average over `U` of the uniform extension-fiber averages. -/
theorem claim82_relativeSample_eventProb_eq_avg_extension
    {m ell t r : ℕ} (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
    (E : claim82RelativeSample m ell t r → Prop) :
    Probability.eventProb E =
      Probability.avg (fun U : claim82Carrier m (t - r) =>
        Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
          E ⟨(U, S.1), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, S.2⟩⟩)) := by
  classical
  have hbaseCard :
      Fintype.card (claim82Carrier m (t - r)) = Nat.choose m (t - r) := by
    rw [Fintype.card_coe]
    simp [claim82Carrier]
  have hbase : Nonempty (claim82Carrier m (t - r)) := by
    rw [← Fintype.card_pos_iff, hbaseCard]
    exact Nat.choose_pos (by omega)
  let : Nonempty (claim82Carrier m (t - r)) := hbase
  have hExt : ∀ U : claim82Carrier m (t - r),
      Fintype.card (claim82RelativeExtension (ell := ell) U) =
        Nat.choose (m - (t - r)) (ell - (t - r)) := by
    intro U
    let raw : Type := (claim82Carrier m ell).filter (fun S => U.1 ⊆ S)
    let : Fintype raw :=
      Fintype.subtype
        ((claim82Carrier m ell).filter (fun S => U.1 ⊆ S))
        (fun x => by simp)
    let f : claim82RelativeExtension (ell := ell) U → raw :=
      fun S => ⟨S.1.1, Finset.mem_filter.mpr ⟨S.1.2, S.2⟩⟩
    let g : raw → claim82RelativeExtension (ell := ell) U :=
      fun S =>
        ⟨⟨S.1, (Finset.mem_filter.mp S.2).1⟩,
          (Finset.mem_filter.mp S.2).2⟩
    have hleft : Function.LeftInverse g f := by
      intro S
      apply Subtype.ext
      apply Subtype.ext
      rfl
    have hright : Function.RightInverse g f := by
      intro S
      apply Subtype.ext
      rfl
    have he : claim82RelativeExtension (ell := ell) U ≃ raw :=
      Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
    rw [Fintype.card_congr he]
    unfold raw
    rw [Fintype.card_coe]
    have hUcard : U.1.card = t - r :=
      (Finset.mem_powersetCard.mp U.2).2
    simpa [hUcard] using
      (claim82_carrierContaining_card (A := U.1)
        (by omega : U.1.card ≤ ell))
  let f :
      (Σ U : claim82Carrier m (t - r),
        claim82RelativeExtension (ell := ell) U) →
        claim82RelativeSample m ell t r :=
    fun x =>
      ⟨(x.1, x.2.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.2⟩⟩
  let g : claim82RelativeSample m ell t r →
      (Σ U : claim82Carrier m (t - r),
        claim82RelativeExtension (ell := ell) U) :=
    fun p => ⟨p.1.1, ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩⟩
  have hleft : Function.LeftInverse g f := by
    intro x
    apply Sigma.ext rfl
    exact heq_of_eq rfl
  have hright : Function.RightInverse g f := by
    intro p
    apply Subtype.ext
    rfl
  have hbij : Function.Bijective f := ⟨hleft.injective, hright.surjective⟩
  let he :
      (Σ U : claim82Carrier m (t - r),
        claim82RelativeExtension (ell := ell) U) ≃
        claim82RelativeSample m ell t r :=
    Equiv.ofBijective f hbij
  have hfiberPos :
      0 < Nat.choose (m - (t - r)) (ell - (t - r)) := by
    exact Nat.choose_pos (by omega)
  have hSigma := Probability.avg_sigma_eq_avg_avg_of_card_eq
    (fiberCard := Nat.choose (m - (t - r)) (ell - (t - r)))
    hExt hfiberPos
    (fun U S => if E (f ⟨U, S⟩) then (1 : ℝ) else 0)
  have hpush :
      Probability.eventProb (fun z : (Σ U : claim82Carrier m (t - r),
        claim82RelativeExtension (ell := ell) U) => E (f z)) =
        Probability.eventProb E := by
    apply Probability.eventProb_equiv he
    intro z
    change E (f z) ↔ E ((Equiv.ofBijective f hbij) z)
    rw [Equiv.ofBijective_apply f hbij z]
  rw [← hpush]
  change Probability.avg (fun z : (Σ U : claim82Carrier m (t - r),
      claim82RelativeExtension (ell := ell) U) =>
        if E (f z) then (1 : ℝ) else 0) =
      Probability.avg (fun U : claim82Carrier m (t - r) =>
      Probability.avg (fun S : claim82RelativeExtension (ell := ell) U =>
        if E (f ⟨U, S⟩) then (1 : ℝ) else 0))
  exact hSigma

set_option maxHeartbeats 1000000 in
/-- The relative sample has the uniform marginal on its `ell`-carrier. -/
theorem claim82_relativeSample_carrier_marginal
    {m ell t r : ℕ} (hrt : r ≤ t) (htell : t < ell)
    (hellm : ell ≤ m)
    (E : claim82Carrier m ell → Prop) :
    Probability.eventProb
        (fun p : claim82RelativeSample m ell t r => E p.1.2) =
      Probability.eventProb E := by
  classical
  have hcarrier : Nonempty (claim82Carrier m ell) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    simp [claim82Carrier]
    exact Nat.choose_pos (by omega)
  let : Nonempty (claim82Carrier m ell) := hcarrier
  have hbase : Nonempty (claim82Carrier m (t - r)) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    simp [claim82Carrier]
    exact Nat.choose_pos (by omega)
  let : Nonempty (claim82Carrier m (t - r)) := hbase
  have htarget (U : claim82Carrier m (t - r)) :
      Nonempty {S : claim82Carrier m ell // U.1 ⊆ S.1} := by
    have hUcard : U.1.card = t - r :=
      (Finset.mem_powersetCard.mp U.2).2
    obtain ⟨S, hUS, hScard⟩ :=
      Finset.exists_superset_card_eq (s := U.1)
        (by omega : U.1.card ≤ ell) (by simpa using hellm)
    exact ⟨⟨⟨S, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hScard⟩⟩, hUS⟩⟩
  let L : (claim82Carrier m ell → ℝ) → ℝ := fun f =>
    Probability.avg (fun U : claim82Carrier m (t - r) =>
      Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
        f S.1))
  have hsum : ∀ (g : claim82Carrier m ell → claim82Carrier m ell → ℝ),
      L (fun y => ∑ x, g x y) =
        ∑ x, L (fun y => g x y) := by
    intro g
    dsimp [L]
    calc
      Probability.avg (fun U : claim82Carrier m (t - r) =>
          Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
            ∑ x : claim82Carrier m ell, g x S.1)) =
          Probability.avg (fun U : claim82Carrier m (t - r) =>
            ∑ x : claim82Carrier m ell,
              Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
                g x S.1)) := by
        apply Probability.avg_eq_of_const
        intro U
        exact Probability.avg_sum_comm _
      _ = ∑ x : claim82Carrier m ell,
          Probability.avg (fun U : claim82Carrier m (t - r) =>
            Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
              g x S.1)) := by
        exact Probability.avg_sum_comm _
      _ = ∑ x, L (fun y => g x y) := by
        rfl
  have hmul : ∀ (c : ℝ) (g : claim82Carrier m ell → ℝ),
      L (fun y => c * g y) = c * L g := by
    intro c g
    dsimp [L]
    calc
      Probability.avg (fun U : claim82Carrier m (t - r) =>
          Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
            c * g S.1)) =
          Probability.avg (fun U : claim82Carrier m (t - r) =>
            c * Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
              g S.1)) := by
        apply Probability.avg_eq_of_const
        intro U
        exact Probability.avg_mul_left c _
      _ = c * Probability.avg (fun U : claim82Carrier m (t - r) =>
          Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
            g S.1)) := by
        exact Probability.avg_mul_left c _
  have hone : L (fun _ => (1 : ℝ)) = 1 := by
    dsimp [L]
    calc
      Probability.avg (fun U : claim82Carrier m (t - r) =>
          Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
            (1 : ℝ))) =
          Probability.avg (fun _ : claim82Carrier m (t - r) => (1 : ℝ)) := by
        apply Probability.avg_eq_of_const
        intro U
        exact Probability.avg_const 1
      _ = 1 := Probability.avg_const 1
  have htransport : ∀ x y : claim82Carrier m ell, ∃ e : Equiv.Perm
      (claim82Carrier m ell), e x = y ∧
        ∀ (g : claim82Carrier m ell → ℝ),
          L (fun z => g (e z)) = L g := by
    intro x y
    let x' : {T : claim82Carrier m ell // (∅ : Finset (Fin m)) ⊆ T.1} :=
      ⟨x, by simp⟩
    let y' : {T : claim82Carrier m ell // (∅ : Finset (Fin m)) ⊆ T.1} :=
      ⟨y, by simp⟩
    obtain ⟨σ, _, hxy⟩ := claim82_target_extension_transitive (B := ∅) x' y'
    let e : Equiv.Perm (claim82Carrier m ell) := by
      let f : claim82Carrier m ell → claim82Carrier m ell := fun S =>
        claim82CarrierPermImage σ S
      let f' : claim82Carrier m ell → claim82Carrier m ell := fun S =>
        claim82CarrierPermImage σ.symm S
      exact
        { toFun := f
          invFun := f'
          left_inv := by
            intro S
            exact claim82CarrierPermImage_symm σ S
          right_inv := by
            intro S
            exact claim82CarrierPermImage_symm σ.symm S }
    let eU : claim82Carrier m (t - r) ≃ claim82Carrier m (t - r) := by
      let f : claim82Carrier m (t - r) → claim82Carrier m (t - r) := fun U =>
        claim82CarrierPermImage σ U
      let f' : claim82Carrier m (t - r) → claim82Carrier m (t - r) := fun U =>
        claim82CarrierPermImage σ.symm U
      exact
        { toFun := f
          invFun := f'
          left_inv := by
            intro U
            exact claim82CarrierPermImage_symm σ U
          right_inv := by
            intro U
            exact claim82CarrierPermImage_symm σ.symm U }
    let eExt : ∀ U : claim82Carrier m (t - r),
        {S : claim82Carrier m ell // U.1 ⊆ S.1} ≃
          {S : claim82Carrier m ell // (eU U).1 ⊆ S.1} := fun U => by
      let f : {S : claim82Carrier m ell // U.1 ⊆ S.1} →
          {S : claim82Carrier m ell // (eU U).1 ⊆ S.1} := fun S =>
        ⟨claim82CarrierPermImage σ S.1, by
          change U.1.image σ ⊆ S.1.1.image σ
          exact Finset.image_subset_image S.2⟩
      let f' : {S : claim82Carrier m ell // (eU U).1 ⊆ S.1} →
          {S : claim82Carrier m ell // U.1 ⊆ S.1} := fun S =>
        ⟨claim82CarrierPermImage σ.symm S.1, by
          intro z hz
          have hz' : σ z ∈ S.1.1 :=
            S.2 (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
          exact Finset.mem_image.mpr ⟨σ z, hz', by simp⟩⟩
      exact
        { toFun := f
          invFun := f'
          left_inv := by
            intro S
            apply Subtype.ext
            apply Subtype.ext
            simp [f, f', claim82CarrierPermImage, Finset.image_image]
          right_inv := by
            intro S
            apply Subtype.ext
            apply Subtype.ext
            simp [f, f', claim82CarrierPermImage, Finset.image_image] }
    refine ⟨e, ?_, ?_⟩
    · apply Subtype.ext
      simpa [e] using hxy
    · intro g
      let H : claim82Carrier m (t - r) → ℝ := fun U =>
        Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
          g S.1)
      have hinner (U : claim82Carrier m (t - r)) :
          Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
            g (e S.1)) = H (eU U) := by
        calc
          Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
              g (e S.1)) =
              Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
                g ((eExt U S).1)) := by
            apply Probability.avg_eq_of_const
            intro S
            rfl
          _ = Probability.avg (fun S : {S : claim82Carrier m ell // (eU U).1 ⊆ S.1} =>
              g S.1) := by
            exact Probability.avg_equiv (eExt U)
              (fun S : {S : claim82Carrier m ell // (eU U).1 ⊆ S.1} =>
                g S.1)
      calc
        L (fun z => g (e z)) =
            Probability.avg (fun U : claim82Carrier m (t - r) =>
              Probability.avg (fun S : {S : claim82Carrier m ell // U.1 ⊆ S.1} =>
                g (e S.1))) := by
          rfl
        _ = Probability.avg (fun U : claim82Carrier m (t - r) => H (eU U)) := by
          apply Probability.avg_eq_of_const
          intro U
          exact hinner U
        _ = Probability.avg H := Probability.avg_equiv eU H
        _ = L g := by
          rfl
  have havg := claim82_avg_eq_of_transitive_invariant L hsum hmul hone
    htransport (fun S : claim82Carrier m ell =>
      if E S then (1 : ℝ) else 0)
  rw [claim82_relativeSample_eventProb_eq_avg_extension
    hrt htell hellm (E := fun p : claim82RelativeSample m ell t r => E p.1.2)]
  unfold Probability.eventProb
  simpa [L] using havg

set_option maxHeartbeats 1000000 in
/-- The common-target marginal is the ordinary relative-sample law.  The
common-extension fibers are not constant in `(U₁,U₂)`, so the proof uses
the stabilizer of `U₁` rather than flattening the dependent average. -/
theorem claim82_commonTarget_eventProb_eq_relativeSample
    {m ell t r : ℕ} (hrt : r ≤ t) (htell : t < ell)
    (hellm : ell ≤ m) (hsmall : 4 * t ≤ ell)
    (E : claim82RelativeSample m ell t r → Prop) :
    Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
      Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
        Probability.eventProb
          (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
            E ⟨(U₁, T.1), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _,
                Finset.subset_union_left.trans T.2⟩⟩))) =
      Probability.eventProb E := by
  classical
  have hbase : Nonempty (claim82Carrier m (t - r)) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    simp [claim82Carrier]
    exact Nat.choose_pos (by omega)
  let : Nonempty (claim82Carrier m (t - r)) := hbase
  have htarget (U₁ : claim82Carrier m (t - r)) :
      Nonempty {T : claim82Carrier m ell // U₁.1 ⊆ T.1} := by
    have hUcard : U₁.1.card = t - r :=
      (Finset.mem_powersetCard.mp U₁.2).2
    have hUle : U₁.1.card ≤ ell := by omega
    obtain ⟨T, hUT, hTcard⟩ :=
      Finset.exists_superset_card_eq
        (s := U₁.1) hUle (by simpa using hellm)
    exact ⟨⟨⟨T, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hTcard⟩⟩, hUT⟩⟩
  have hcommon (U₁ U₂ : claim82Carrier m (t - r)) :
      Nonempty {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} := by
    have hU₁card : U₁.1.card = t - r :=
      (Finset.mem_powersetCard.mp U₁.2).2
    have hU₂card : U₂.1.card = t - r :=
      (Finset.mem_powersetCard.mp U₂.2).2
    have hbaseCard : (U₁.1 ∪ U₂.1).card ≤ ell := by
      calc
        (U₁.1 ∪ U₂.1).card ≤ U₁.1.card + U₂.1.card :=
          Finset.card_union_le _ _
        _ = 2 * (t - r) := by rw [hU₁card, hU₂card]; omega
        _ ≤ ell := by omega
    obtain ⟨T, hUT, hTcard⟩ :=
      Finset.exists_superset_card_eq hbaseCard (by simpa using hellm)
    exact ⟨⟨⟨T, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hTcard⟩⟩, hUT⟩⟩
  have hfixed : ∀ U₁ : claim82Carrier m (t - r),
      Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
        Probability.eventProb
          (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
            E ⟨(U₁, T.1), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _,
                  Finset.subset_union_left.trans T.2⟩⟩)) =
        Probability.eventProb
          (fun T : {T : claim82Carrier m ell // U₁.1 ⊆ T.1} =>
            E ⟨(U₁, T.1), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, T.2⟩⟩) := by
    intro U₁
    let Target : Type :=
      {T : claim82Carrier m ell // U₁.1 ⊆ T.1}
    let Common : claim82Carrier m (t - r) → Type := fun U₂ =>
      {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1}
    let toTarget : ∀ U₂ : claim82Carrier m (t - r), Common U₂ → Target :=
      fun U₂ T =>
        ⟨T.1, Finset.subset_union_left.trans T.2⟩
    let L : (Target → ℝ) → ℝ := fun f =>
      Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
        Probability.avg (fun T : Common U₂ => f (toTarget U₂ T)))
    let : Nonempty Target := by
      exact htarget U₁
    let : ∀ U₂ : claim82Carrier m (t - r), Nonempty (Common U₂) :=
      hcommon U₁
    have hsumL : ∀ (g : Target → Target → ℝ),
        L (fun y => ∑ x, g x y) =
          ∑ x, L (fun y => g x y) := by
      intro g
      dsimp [L]
      calc
        Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
            Probability.avg (fun T : Common U₂ =>
              ∑ x : Target, g x (toTarget U₂ T))) =
            Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
              ∑ x : Target, Probability.avg (fun T : Common U₂ =>
                g x (toTarget U₂ T))) := by
          apply Probability.avg_eq_of_const
          intro U₂
          exact Probability.avg_sum_comm _
        _ = ∑ x : Target, Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
              Probability.avg (fun T : Common U₂ =>
                g x (toTarget U₂ T))) := by
          exact Probability.avg_sum_comm _
        _ = ∑ x, L (fun y => g x y) := by
          rfl
    have hmulL : ∀ (c : ℝ) (g : Target → ℝ),
        L (fun y => c * g y) = c * L g := by
      intro c g
      dsimp [L]
      calc
        Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
            Probability.avg (fun T : Common U₂ => c * g (toTarget U₂ T))) =
            Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
              c * Probability.avg (fun T : Common U₂ => g (toTarget U₂ T))) := by
          apply Probability.avg_eq_of_const
          intro U₂
          exact Probability.avg_mul_left c _
        _ = c * Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
              Probability.avg (fun T : Common U₂ => g (toTarget U₂ T))) := by
          exact Probability.avg_mul_left c _
    have honeL : L (fun _ => (1 : ℝ)) = 1 := by
      dsimp [L]
      calc
        Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
            Probability.avg (fun T : Common U₂ => (1 : ℝ))) =
            Probability.avg (fun U₂ : claim82Carrier m (t - r) => (1 : ℝ)) := by
          apply Probability.avg_eq_of_const
          intro U₂
          exact Probability.avg_const 1
        _ = 1 := Probability.avg_const 1
    have htransportL : ∀ x y : Target, ∃ e : Equiv.Perm Target,
        e x = y ∧ ∀ (g : Target → ℝ),
          L (fun z => g (e z)) = L g := by
      intro x y
      obtain ⟨σ, hfix, hxy⟩ := claim82_target_extension_transitive U₁.1 x y
      have hU₁ : U₁.1.image σ = U₁.1 := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
          rw [hfix w hw]
          exact hw
        · intro hz
          exact Finset.mem_image.mpr ⟨z, hz, hfix z hz⟩
      have hU₁symm : U₁.1.image σ.symm = U₁.1 := by
        have h := congrArg (fun A : Finset (Fin m) => A.image σ.symm) hU₁
        simpa [Finset.image_image] using h.symm
      let eTarget : Equiv.Perm Target :=
        claim82TargetPermEquiv U₁.1 σ hU₁
      let eU₂ : claim82Carrier m (t - r) ≃
          claim82Carrier m (t - r) := by
        let f : claim82Carrier m (t - r) →
            claim82Carrier m (t - r) := fun U₂ =>
          claim82CarrierPermImage σ U₂
        let f' : claim82Carrier m (t - r) →
            claim82Carrier m (t - r) := fun U₂ =>
          claim82CarrierPermImage σ.symm U₂
        exact
          { toFun := f
            invFun := f'
            left_inv := by
              intro U₂
              exact claim82CarrierPermImage_symm σ U₂
            right_inv := by
              intro U₂
              exact claim82CarrierPermImage_symm σ.symm U₂ }
      let eCommon : ∀ U₂ : claim82Carrier m (t - r),
          Common U₂ ≃ Common (eU₂ U₂) := fun U₂ => by
        let f : Common U₂ → Common (eU₂ U₂) := fun T =>
          ⟨claim82CarrierPermImage σ T.1, by
            change U₁.1 ∪ U₂.1.image σ ⊆ T.1.1.image σ
            have hbase :
                U₁.1 ∪ U₂.1.image σ = U₁.1.image σ ∪ U₂.1.image σ := by
              rw [hU₁]
            have hsubset :
                U₁.1.image σ ∪ U₂.1.image σ ⊆ T.1.1.image σ := by
              simpa only [Finset.image_union] using
                (Finset.image_subset_image T.2)
            exact hbase ▸ hsubset⟩
        let f' : Common (eU₂ U₂) → Common U₂ := fun T =>
          ⟨claim82CarrierPermImage σ.symm T.1, by
            change U₁.1 ∪ U₂.1 ⊆ T.1.1.image σ.symm
            have hbase :
                (U₁.1 ∪ U₂.1.image σ).image σ.symm = U₁.1 ∪ U₂.1 := by
              simp [Finset.image_union, hU₁symm, Finset.image_image]
            rw [← hbase]
            exact Finset.image_subset_image T.2⟩
        exact
          { toFun := f
            invFun := f'
            left_inv := by
              intro T
              apply Subtype.ext
              apply Subtype.ext
              simp [f, f', claim82CarrierPermImage,
                Finset.image_image]
            right_inv := by
              intro T
              apply Subtype.ext
              apply Subtype.ext
              simp [f, f', eU₂, claim82CarrierPermImage,
                Finset.image_image] }
      have htoTarget (U₂ : claim82Carrier m (t - r)) (T : Common U₂) :
          toTarget (eU₂ U₂) (eCommon U₂ T) =
            eTarget (toTarget U₂ T) := by
        apply Subtype.ext
        apply Subtype.ext
        change T.1.1.image σ = T.1.1.image σ
        rfl
      refine ⟨eTarget, ?_, ?_⟩
      · apply Subtype.ext
        apply Subtype.ext
        simpa [eTarget, claim82TargetPermEquiv, claim82CarrierPermImage] using
          congrArg Subtype.val hxy
      · intro g
        let H : claim82Carrier m (t - r) → ℝ := fun U₂ =>
          Probability.avg (fun T : Common U₂ => g (toTarget U₂ T))
        have hinner (U₂ : claim82Carrier m (t - r)) :
            Probability.avg (fun T : Common U₂ =>
              g (eTarget (toTarget U₂ T))) = H (eU₂ U₂) := by
          calc
            Probability.avg (fun T : Common U₂ =>
                g (eTarget (toTarget U₂ T))) =
                Probability.avg (fun T : Common U₂ =>
                  g (toTarget (eU₂ U₂) (eCommon U₂ T))) := by
              apply Probability.avg_eq_of_const
              intro T
              rw [htoTarget]
            _ = Probability.avg (fun T : Common (eU₂ U₂) =>
                g (toTarget (eU₂ U₂) T)) := by
              exact Probability.avg_equiv (eCommon U₂)
                (fun T : Common (eU₂ U₂) =>
                  g (toTarget (eU₂ U₂) T))
        calc
          L (fun z => g (eTarget z)) =
              Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
                Probability.avg (fun T : Common U₂ =>
                  g (eTarget (toTarget U₂ T)))) := by
            rfl
          _ = Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
                H (eU₂ U₂)) := by
            apply Probability.avg_eq_of_const
            intro U₂
            exact hinner U₂
          _ = Probability.avg H := Probability.avg_equiv eU₂ H
          _ = L g := by
            rfl
    have havg := claim82_avg_eq_of_transitive_invariant L hsumL hmulL
      honeL htransportL (fun T : Target =>
        if E ⟨(U₁, T.1), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, T.2⟩⟩ then (1 : ℝ) else 0)
    unfold Probability.eventProb
    simpa [L, Target, Common, toTarget] using havg
  calc
    Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
        Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
          Probability.eventProb
            (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
              E ⟨(U₁, T.1), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _,
                  Finset.subset_union_left.trans T.2⟩⟩))) =
        Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          Probability.eventProb
            (fun T : {T : claim82Carrier m ell // U₁.1 ⊆ T.1} =>
              E ⟨(U₁, T.1), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, T.2⟩⟩)) := by
      apply Probability.avg_eq_of_const
      intro U₁
      exact hfixed U₁
    _ = Probability.eventProb E := by
      symm
      exact claim82_relativeSample_eventProb_eq_avg_extension
        hrt htell hellm E

/-- Uniform finite conditioning factors a joint event into the probability of
the conditioning event and the uniform probability on its subtype. -/
lemma claim82_eventProb_and_subtype_eq_mul
    {Omega : Type*} [Fintype Omega]
    (A E : Omega → Prop)
    [Fintype {x : Omega // A x}]
    (hA : Nonempty {x : Omega // A x}) :
    Probability.eventProb (fun x : Omega => A x ∧ E x) =
      Probability.eventProb A *
        Probability.eventProb (fun x : {x : Omega // A x} => E x.1) := by
  classical
  let e : {x : Omega // A x ∧ E x} ≃
      {x : {x : Omega // A x} // E x.1} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  let : Nonempty Omega := by
    rcases hA with ⟨x⟩
    exact ⟨x.1⟩
  have hcard := Fintype.card_congr e
  have hOmega : (Fintype.card Omega : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Omega ≠ 0)
  have hAcard : (Fintype.card {x : Omega // A x} : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card {x : Omega // A x} ≠ 0)
  rw [Probability.eventProb_eq_filter_card_div, Probability.eventProb_eq_filter_card_div,
    Probability.eventProb_eq_filter_card_div]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype]
  rw [hcard]
  field_simp

/-- Independent finite product events multiply under the uniform measure. -/
lemma claim82_eventProb_prod_and_eq_mul
    {A B : Type*} [Fintype A] [Fintype B]
    (E : A → Prop) (G : B → Prop) :
    Probability.eventProb (fun p : A × B => E p.1 ∧ G p.2) =
      Probability.eventProb E * Probability.eventProb G := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right]
  have hfiber : ∀ a : A,
      Probability.eventProb (fun b : B => E a ∧ G b) =
        (if E a then (1 : ℝ) else 0) * Probability.eventProb G := by
    intro a
    by_cases ha : E a
    · simp [ha]
    · simp [ha, Probability.eventProb_false]
  calc
    Probability.avg (fun a : A => Probability.eventProb (fun b : B => E a ∧ G b)) =
        Probability.avg (fun a : A => (if E a then (1 : ℝ) else 0) *
          Probability.eventProb G) := by
      exact Probability.avg_eq_of_const hfiber
    _ = Probability.eventProb E * Probability.eventProb G := by
      unfold Probability.eventProb Probability.avg
      rw [← Finset.sum_mul]
      ring

/-- The pair version exposes the exact normalization used for a collision
event conditioned on both coordinates lying in the same finite fiber. -/
lemma claim82_eventProb_pair_conditioning_eq
    {Omega : Type*} [Fintype Omega]
    (A : Omega → Prop)
    [Fintype {x : Omega // A x}]
    (hA : Nonempty {x : Omega // A x})
    (R : {x : Omega // A x} × {x : Omega // A x} → Prop) :
    Probability.eventProb (fun p : Omega × Omega =>
        A p.1 ∧ A p.2 ∧
          ∃ h1 : A p.1, ∃ h2 : A p.2,
            R (⟨p.1, h1⟩, ⟨p.2, h2⟩)) =
      Probability.eventProb A ^ 2 * Probability.eventProb R := by
  classical
  let Aprod : Omega × Omega → Prop := fun p => A p.1 ∧ A p.2
  let Eprod : Omega × Omega → Prop := fun p =>
    ∃ h1 : A p.1, ∃ h2 : A p.2,
      R (⟨p.1, h1⟩, ⟨p.2, h2⟩)
  have hAprod : Nonempty {p : Omega × Omega // Aprod p} := by
    rcases hA with ⟨x⟩
    exact ⟨⟨(x.1, x.1), ⟨x.2, x.2⟩⟩⟩
  let : Fintype {p : Omega × Omega // Aprod p} := Fintype.ofFinite _
  have hprod := claim82_eventProb_and_subtype_eq_mul Aprod Eprod hAprod
  have hAprodprob : Probability.eventProb Aprod = Probability.eventProb A ^ 2 := by
    rw [show Aprod = fun p : Omega × Omega => A p.1 ∧ A p.2 by
      funext p; rfl, claim82_eventProb_prod_and_eq_mul]
    ring
  let e : {p : Omega × Omega // Aprod p} ≃
      ({x : Omega // A x} × {x : Omega // A x}) :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  have hR : Probability.eventProb (fun p : {p : Omega × Omega // Aprod p} =>
      Eprod p.1) = Probability.eventProb R := by
    apply Probability.eventProb_equiv e
    intro p
    constructor
    · rintro ⟨h1, h2, hR⟩
      change R (⟨p.1.1, h1⟩, ⟨p.1.2, h2⟩)
      simpa [e] using hR
    · intro hR
      exact ⟨p.2.1, p.2.2, hR⟩
  have hfinal : Probability.eventProb (fun p : Omega × Omega =>
      Aprod p ∧ Eprod p) = Probability.eventProb A ^ 2 * Probability.eventProb R := by
    rw [hprod, hAprodprob]
    congr 1
  simpa [Aprod, Eprod, and_assoc] using hfinal

/-- A half-dense conditioned fiber turns the plurality mismatch estimate into
the paper's factor-two unconditioned collision estimate. -/
lemma claim82_eventProb_half_conditioned_mismatch_le_two_pair
    {Omega Alpha : Type*} [Fintype Omega] [Fintype Alpha]
    [Nonempty Omega] [Nonempty Alpha] [DecidableEq Alpha]
    (A : Omega → Prop) [Fintype {x : Omega // A x}]
    (hA : Nonempty {x : Omega // A x})
    (f : Omega → Alpha)
    (hhalf : (1 : ℝ) / 2 ≤ Probability.eventProb A) :
    Probability.eventProb (fun x : Omega =>
        A x ∧ f x ≠ claim82RelativeVote
          (fun y : {x : Omega // A x} => f y.1)) ≤
      2 * Probability.eventProb (fun p : Omega × Omega =>
        A p.1 ∧ A p.2 ∧ f p.1 ≠ f p.2) := by
  classical
  let : DecidableEq Alpha := Classical.decEq Alpha
  let fA : {x : Omega // A x} → Alpha := fun x => f x.1
  let R : {x : Omega // A x} × {x : Omega // A x} → Prop :=
    fun p => fA p.1 ≠ fA p.2
  have hcond := claim82_eventProb_and_subtype_eq_mul A
    (fun x : Omega => f x ≠ claim82RelativeVote fA) hA
  have hvote : Probability.eventProb (fun x : {x : Omega // A x} =>
      fA x ≠ claim82RelativeVote fA) ≤ Probability.eventProb R := by
    have hvoteEq : claim82RelativeVote fA = PCP.ALMSS.pluralityValue fA := by
      have hOmega : Nonempty {x : Omega // A x} := hA
      simp [claim82RelativeVote, hOmega]
    have hpoint : ∀ b : {x : Omega // A x},
        Probability.eventProb (fun a : {x : Omega // A x} =>
          fA a ≠ claim82RelativeVote fA) ≤
          Probability.eventProb (fun a : {x : Omega // A x} => fA a ≠ fA b) := by
      intro b
      have hmax := PCP.ALMSS.fiber_card_le_pluralityValue fA (fA b)
      have hmaxprob :
          Probability.eventProb (fun a : {x : Omega // A x} => fA a = fA b) ≤
            Probability.eventProb (fun a : {x : Omega // A x} =>
              fA a = claim82RelativeVote fA) := by
        rw [Probability.eventProb_eq_filter_card_div,
          Probability.eventProb_eq_filter_card_div, hvoteEq]
        have hmax' :
            (((Finset.univ.filter
              (fun a : {x : Omega // A x} => fA a = fA b)).card : ℝ)) ≤
              (((Finset.univ.filter
                (fun a : {x : Omega // A x} =>
                  fA a = PCP.ALMSS.pluralityValue fA)).card : ℝ)) := by
          exact_mod_cast hmax
        exact (div_le_div_iff_of_pos_right (by positivity :
          (Fintype.card {x : Omega // A x} : ℝ) > 0)).2 hmax'
      rw [Probability.eventProb_not_eq_one_sub,
        Probability.eventProb_not_eq_one_sub]
      linarith
    calc
      Probability.eventProb (fun x : {x : Omega // A x} =>
          fA x ≠ claim82RelativeVote fA) =
          Probability.avg (fun _b : {x : Omega // A x} =>
            Probability.eventProb (fun a : {x : Omega // A x} =>
              fA a ≠ claim82RelativeVote fA)) := by
        exact (Probability.avg_const _).symm
      _ ≤ Probability.avg (fun b : {x : Omega // A x} =>
            Probability.eventProb (fun a : {x : Omega // A x} => fA a ≠ fA b)) :=
        Probability.avg_le_avg hpoint
      _ = Probability.eventProb R := by
        rw [Probability.eventProb_prod_eq_avg_left]
  have hpair := claim82_eventProb_pair_conditioning_eq A hA R
  have hpair' :
      Probability.eventProb (fun p : Omega × Omega =>
        A p.1 ∧ A p.2 ∧ f p.1 ≠ f p.2) =
        Probability.eventProb A ^ 2 * Probability.eventProb R := by
    simpa [R, fA, and_assoc, and_left_comm, and_comm] using hpair
  have hnonnegA : 0 ≤ Probability.eventProb A := Probability.eventProb_nonneg _
  have hnonnegR : 0 ≤ Probability.eventProb R := Probability.eventProb_nonneg _
  have hstep : Probability.eventProb A * Probability.eventProb R ≤
      2 * (Probability.eventProb A ^ 2 * Probability.eventProb R) := by
    have hfactor : 0 ≤ Probability.eventProb A * Probability.eventProb R :=
      mul_nonneg hnonnegA hnonnegR
    have hfactor' : 0 ≤ 2 * Probability.eventProb A - 1 := by linarith
    have hprod := mul_nonneg hfactor hfactor'
    nlinarith
  calc
    Probability.eventProb (fun x : Omega =>
        A x ∧ f x ≠ claim82RelativeVote fA) =
        Probability.eventProb A * Probability.eventProb
          (fun x : {x : Omega // A x} => fA x ≠ claim82RelativeVote fA) := hcond
    _ ≤ Probability.eventProb A * Probability.eventProb R := by
      exact mul_le_mul_of_nonneg_left hvote hnonnegA
    _ ≤ 2 * (Probability.eventProb A ^ 2 * Probability.eventProb R) := hstep
    _ = 2 * Probability.eventProb (fun p : Omega × Omega =>
        A p.1 ∧ A p.2 ∧ f p.1 ≠ f p.2) := by rw [hpair']

/-- A half-dense conditioned fiber turns an arbitrary decoder-value mismatch
into the paper's factor-two unconditioned collision estimate. -/
lemma claim82_eventProb_half_conditioned_value_le_two_pair
    {Omega Alpha : Type*} [Fintype Omega] [Fintype Alpha]
    [Nonempty Alpha]
    (A : Omega → Prop)
    [Fintype {x : Omega // A x}]
    (hA : Nonempty {x : Omega // A x})
    (f : Omega → Alpha) (b : Alpha)
    (hhalf : (1 : ℝ) / 2 ≤ Probability.eventProb A)
    (hcond :
      Probability.eventProb (fun x : {x : Omega // A x} => f x.1 ≠ b) ≤
        Probability.eventProb (fun p : {x : Omega // A x} × {x : Omega // A x} =>
          f p.1.1 ≠ f p.2.1)) :
    Probability.eventProb (fun x : Omega => A x ∧ f x ≠ b) ≤
      2 * Probability.eventProb (fun p : Omega × Omega =>
        A p.1 ∧ A p.2 ∧ f p.1 ≠ f p.2) := by
  classical
  have hfactor := claim82_eventProb_and_subtype_eq_mul A
    (fun x : Omega => f x ≠ b) hA
  let R : {x : Omega // A x} × {x : Omega // A x} → Prop :=
    fun p => f p.1.1 ≠ f p.2.1
  have hpair := claim82_eventProb_pair_conditioning_eq A hA R
  have hpair' : Probability.eventProb (fun p : Omega × Omega =>
      A p.1 ∧ A p.2 ∧ f p.1 ≠ f p.2) =
      Probability.eventProb A ^ 2 * Probability.eventProb R := by
    have hevent : (fun p : Omega × Omega =>
        A p.1 ∧ A p.2 ∧ f p.1 ≠ f p.2) =
        (fun p : Omega × Omega =>
          A p.1 ∧ A p.2 ∧
            ∃ h1 : A p.1, ∃ h2 : A p.2,
              R (⟨p.1, h1⟩, ⟨p.2, h2⟩)) := by
      funext p
      apply propext
      constructor
      · rintro ⟨hp1, hp2, hneq⟩
        exact ⟨hp1, hp2, hp1, hp2, by simpa [R] using hneq⟩
      · rintro ⟨hp1, hp2, h1, h2, hneq⟩
        exact ⟨hp1, hp2, by simpa [R] using hneq⟩
    rw [hevent]
    exact hpair
  have hnonnegA : 0 ≤ Probability.eventProb A := Probability.eventProb_nonneg _
  have hnonnegR : 0 ≤ Probability.eventProb R := Probability.eventProb_nonneg _
  have hstep : Probability.eventProb A * Probability.eventProb R ≤
      2 * (Probability.eventProb A ^ 2 * Probability.eventProb R) := by
    have hfactor' : 0 ≤ 2 * Probability.eventProb A - 1 := by linarith
    have hprod : 0 ≤
        (Probability.eventProb A * Probability.eventProb R) *
          (2 * Probability.eventProb A - 1) := by positivity
    nlinarith
  calc
    Probability.eventProb (fun x : Omega => A x ∧ f x ≠ b) =
        Probability.eventProb A * Probability.eventProb
          (fun x : {x : Omega // A x} => f x.1 ≠ b) := hfactor
    _ ≤ Probability.eventProb A * Probability.eventProb R :=
      mul_le_mul_of_nonneg_left hcond hnonnegA
    _ ≤ 2 * (Probability.eventProb A ^ 2 * Probability.eventProb R) := hstep
    _ = 2 * Probability.eventProb (fun p : Omega × Omega =>
        A p.1 ∧ A p.2 ∧ f p.1 ≠ f p.2) := by rw [hpair']

/-- The successor-level Claim 4.4 mismatch event is bounded on the complete
restriction-function fiber. -/
lemma claim82_relativeVectorMismatchAt_succ_le_source_pair
    {m ell t r k : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeVectorLevel (j := k + 1) U)
    (hLevel : L.1.1 = k + 1) :
    Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
        claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S) ≤
      2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
        L.2.1 ⊆ S.1.1) *
      Probability.eventProb (fun p :
          ({S : claim82RelativeExtension (ell := ell) U //
              L.2.1 ⊆ S.1.1} ×
            {S : claim82RelativeExtension (ell := ell) U //
              L.2.1 ⊆ S.1.1}) =>
        (claim82RelativeVectorStateFamily F U k).excellent
            k (le_refl k) p.1.1 ∧
          (claim82RelativeVectorStateFamily F U k).excellent
            k (le_refl k) p.2.1 ∧
          (fun D : claim82RelativeVectorLevelInside U L =>
            claim82RelativeVectorValueAt F U L D p.1.1 p.1.2) ≠
          (fun D : claim82RelativeVectorLevelInside U L =>
            claim82RelativeVectorValueAt F U L D p.2.1 p.2.2)) := by
  classical
  let Ext : Type := claim82RelativeExtension (ell := ell) U
  let B : Ext → Prop := fun S => L.2.1 ⊆ S.1.1
  let BType : Type := {S : Ext // B S}
  let A : BType → Prop := fun S =>
    (claim82RelativeVectorStateFamily F U k).excellent
      k (le_refl k) S.1
  let FunType := claim82RelativeVectorLevelInside U L → Alpha
  let f : Ext → FunType := fun S =>
    dite (B S)
      (fun h => fun D => claim82RelativeVectorValueAt F U L D S h)
      (fun _ => Classical.choice (inferInstance : Nonempty FunType))
  let b : FunType :=
    (claim82RelativeVectorStateStep F U k
      (claim82RelativeVectorStateFamily F U k)).value L
  have hOld : ¬ L.1.1 ≤ k := by omega
  by_cases hsource : ∃ S : Ext,
      claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S
  · obtain ⟨S, hS⟩ := hsource
    rcases hS with ⟨hGood, hMismatch⟩
    rcases hMismatch with ⟨hLS, hPrev, hneq⟩
    have hPrevK :
        (claim82RelativeVectorStateFamily F U k).excellent
          k (le_refl k) S := by
      rcases hPrev with hzero | hPrev
      · omega
      · simpa using hPrev
    have hB : Nonempty BType := by
      exact ⟨⟨S, hLS⟩⟩
    have hA : Nonempty {S : BType // A S} := by
      exact ⟨⟨⟨S, hLS⟩, hPrevK⟩⟩
    have hhalf' :=
      claim82_relativeVectorPreviousExcellent_half_on_commonFiber
        F U L hLevel S.1 S.2 hLS hGood
    have hhalf : (1 : ℝ) / 2 ≤ Probability.eventProb A := by
      simpa [A, B, BType, Ext] using hhalf'
    let Vote : Type := claim82RelativeVectorVoteFiber U
      (claim82RelativeVectorStateFamily F U k) L
    let AB : Type := {S : BType // A S}
    let fB : BType → FunType := fun S => f S.1
    let fVote : Vote → FunType := fun S =>
      fun D => claim82RelativeVectorValueAt F U L D S.1 S.2.1
    let eVote : AB ≃ Vote :=
      { toFun := fun S => ⟨S.1, ⟨S.1.2, S.2⟩⟩
        invFun := fun S => ⟨⟨S.1, S.2.1⟩, S.2.2⟩
        left_inv := by intro S; rfl
        right_inv := by intro S; rfl }
    let : Nonempty Vote := ⟨eVote (Classical.choice hA)⟩
    have hcollision :=
      claim82_relativeVectorStateStep_mismatch_le_collision F U L hOld
    have hcollision' : Probability.eventProb (fun S : Vote => fVote S ≠ b) ≤
        Probability.eventProb (fun p : Vote × Vote => fVote p.1 ≠ fVote p.2) := by
      simpa [fVote, b, Vote] using hcollision
    have hfB : ∀ S : BType,
        fB S = (fun D : claim82RelativeVectorLevelInside U L =>
          claim82RelativeVectorValueAt F U L D S.1 S.2) := by
      intro S
      funext D
      simp [fB, f, B, S.2]
    have hfeval : ∀ S : AB, fB S.1 = fVote (eVote S) := by
      intro S
      simp [fVote, eVote, hfB S.1]
    let eVotePair : (AB × AB) ≃ (Vote × Vote) :=
      { toFun := fun p => (eVote p.1, eVote p.2)
        invFun := fun p => (eVote.symm p.1, eVote.symm p.2)
        left_inv := by intro p; rfl
        right_inv := by intro p; rfl }
    have hleft : Probability.eventProb (fun S : AB =>
        fB S.1 ≠ b) = Probability.eventProb (fun S : Vote =>
          fVote S ≠ b) := by
      apply Probability.eventProb_equiv eVote
      intro S
      rw [hfeval]
    have hpair : Probability.eventProb (fun p : AB × AB =>
        fB p.1.1 ≠ fB p.2.1) = Probability.eventProb (fun p : Vote × Vote =>
        fVote p.1 ≠ fVote p.2) := by
      apply Probability.eventProb_equiv eVotePair
      intro p
      simp [eVotePair, hfeval]
    have hcond : Probability.eventProb (fun S : AB =>
        fB S.1 ≠ b) ≤ Probability.eventProb (fun p : AB × AB =>
        fB p.1.1 ≠ fB p.2.1) := by
      rw [hleft, hpair]
      exact hcollision'
    have hgeneric := claim82_eventProb_half_conditioned_value_le_two_pair
      (Omega := BType) (Alpha := FunType) A hA fB b hhalf hcond
    let E0 : Ext → Prop := fun S =>
      (claim82RelativeVectorStateFamily F U k).excellent
          k (le_refl k) S ∧ f S ≠ b
    have houter := claim82_eventProb_and_subtype_eq_mul B
      (fun S : Ext => E0 S) hB
    have houter' : Probability.eventProb (fun S : Ext =>
        B S ∧ E0 S) = Probability.eventProb B *
          Probability.eventProb (fun S : BType => A S ∧ fB S ≠ b) := by
      calc
        Probability.eventProb (fun S : Ext => B S ∧ E0 S) =
            Probability.eventProb B * Probability.eventProb
              (fun S : BType => E0 S.1) := houter
        _ = Probability.eventProb B * Probability.eventProb
            (fun S : BType => A S ∧ fB S ≠ b) := by
          congr 1
    have hpairTarget : Probability.eventProb (fun p : BType × BType =>
        A p.1 ∧ A p.2 ∧ fB p.1 ≠ fB p.2) =
        Probability.eventProb (fun p : BType × BType =>
          (claim82RelativeVectorStateFamily F U k).excellent
              k (le_refl k) p.1.1 ∧
            (claim82RelativeVectorStateFamily F U k).excellent
              k (le_refl k) p.2.1 ∧
            (fun D : claim82RelativeVectorLevelInside U L =>
              claim82RelativeVectorValueAt F U L D p.1.1 p.1.2) ≠
            (fun D : claim82RelativeVectorLevelInside U L =>
              claim82RelativeVectorValueAt F U L D p.2.1 p.2.2)) := by
      apply congrArg Probability.eventProb
      funext p
      apply propext
      constructor
      · rintro ⟨h1, h2, hneq⟩
        refine ⟨?_, ?_, ?_⟩
        · simpa [A] using h1
        · simpa [A] using h2
        · simpa [hfB p.1, hfB p.2] using hneq
      · rintro ⟨h1, h2, hneq⟩
        refine ⟨?_, ?_, ?_⟩
        · simpa [A] using h1
        · simpa [A] using h2
        · simpa [hfB p.1, hfB p.2] using hneq
    have hvalue :
        (claim82RelativeVectorStateFamily F U (k + 1)).value
            L = b := by
      rfl
    have hmono : Probability.eventProb (fun S : Ext =>
        claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S) ≤
        Probability.eventProb (fun S : Ext => B S ∧ E0 S) := by
      apply Probability.eventProb_mono
      intro S hS
      rcases hS.2 with ⟨hLS', hPrev, hneq⟩
      have hPrevK :
          (claim82RelativeVectorStateFamily F U k).excellent
            k (le_refl k) S := by
        rcases hPrev with hzero | hPrev
        · omega
        · simpa using hPrev
      have hneq' := hneq
      rw [hvalue] at hneq'
      refine ⟨?_, ⟨hPrevK, ?_⟩⟩
      · exact hLS'
      · simpa [f, B, hLS'] using hneq'
    calc
      Probability.eventProb (fun S : Ext =>
          claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S) ≤
          Probability.eventProb (fun S : Ext => B S ∧ E0 S) := hmono
      _ = Probability.eventProb B * Probability.eventProb
            (fun S : BType => A S ∧ fB S ≠ b) := houter'
      _ ≤ Probability.eventProb B *
          (2 * Probability.eventProb (fun p : BType × BType =>
            A p.1 ∧ A p.2 ∧ fB p.1 ≠ fB p.2)) := by
        exact mul_le_mul_of_nonneg_left hgeneric
          (Probability.eventProb_nonneg B)
      _ = 2 * Probability.eventProb B *
          Probability.eventProb (fun p : BType × BType =>
            A p.1 ∧ A p.2 ∧ fB p.1 ≠ fB p.2) := by ring
      _ = _ := by
        rw [hpairTarget]
  · have hfalse : ∀ S : Ext,
        ¬ claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S := by
      intro S hS
      exact hsource ⟨S, hS⟩
    have hevent : (fun S : Ext =>
        claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S) =
        (fun _ : Ext => False) := by
      funext S
      apply propext
      exact ⟨hfalse S, False.elim⟩
    rw [hevent, Probability.eventProb_false]
    apply mul_nonneg
    · exact mul_nonneg (by norm_num) (Probability.eventProb_nonneg _)
    · exact Probability.eventProb_nonneg _

/-- The base-level exact vector mismatch is controlled by the full extension
fiber; at level zero the previous-excellent predicate is vacuous. -/
lemma claim82_relativeVectorMismatchAt_zero_le_base_pair
    {m ell t r : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeVectorLevel (j := 0) U)
    (hLevel : L.1.1 = 0) :
    Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
        claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S) ≤
      2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
        L.2.1 ⊆ S.1.1) *
      Probability.eventProb (fun p :
          ({S : claim82RelativeExtension (ell := ell) U //
              L.2.1 ⊆ S.1.1} ×
            {S : claim82RelativeExtension (ell := ell) U //
              L.2.1 ⊆ S.1.1}) =>
        (fun D : claim82RelativeVectorLevelInside U L =>
          claim82RelativeVectorValueAt F U L D p.1.1 p.1.2) ≠
        (fun D : claim82RelativeVectorLevelInside U L =>
          claim82RelativeVectorValueAt F U L D p.2.1 p.2.2)) := by
  classical
  let Ext : Type := claim82RelativeExtension (ell := ell) U
  let B : Ext → Prop := fun S => L.2.1 ⊆ S.1.1
  let BType : Type := {S : Ext // B S}
  let FunType := claim82RelativeVectorLevelInside U L → Alpha
  have hLzero : L.2.1 = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [L.2.2.2, hLevel]
  have hB : ∀ S : Ext, B S := by
    intro S
    simp [B, hLzero]
  let eB : BType ≃ Ext :=
    { toFun := fun S => S.1
      invFun := fun S => ⟨S, hB S⟩
      left_inv := by intro S; rfl
      right_inv := by intro S; rfl }
  let f : Ext → FunType := fun S =>
    fun D => claim82RelativeVectorValueAt F U L D S (by
      simp [hLzero])
  let b : FunType :=
    (claim82RelativeVectorStateFamily F U 0).value L
  by_cases hsource : ∃ S : Ext,
      claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S
  · obtain ⟨S, hS⟩ := hsource
    let : Nonempty Ext := ⟨S⟩
    have hBType : Nonempty BType := by
      exact ⟨⟨S, hB S⟩⟩
    have hvalue : b = claim82RelativeVote f := by
      rfl
    let : DecidableEq FunType := Classical.decEq _
    have hvote : claim82RelativeVote f = PCP.ALMSS.pluralityValue f := by
      unfold claim82RelativeVote
      split
      · rfl
      · next h => exact (h inferInstance).elim
    have hpoint : ∀ b' : Ext,
        Probability.eventProb (fun a : Ext => f a ≠ claim82RelativeVote f) ≤
          Probability.eventProb (fun a : Ext => f a ≠ f b') := by
      intro b'
      have hmax := PCP.ALMSS.fiber_card_le_pluralityValue f (f b')
      have hmaxprob :
          Probability.eventProb (fun a : Ext => f a = f b') ≤
            Probability.eventProb (fun a : Ext => f a = claim82RelativeVote f) := by
        rw [Probability.eventProb_eq_filter_card_div,
          Probability.eventProb_eq_filter_card_div, hvote]
        have hmax' :
            (((Finset.univ.filter (fun a : Ext => f a = f b')).card : ℝ)) ≤
              (((Finset.univ.filter
                (fun a : Ext => f a = PCP.ALMSS.pluralityValue f)).card : ℝ)) := by
          exact_mod_cast hmax
        exact (div_le_div_iff_of_pos_right (by positivity :
          (Fintype.card Ext : ℝ) > 0)).2 hmax'
      rw [Probability.eventProb_not_eq_one_sub,
        Probability.eventProb_not_eq_one_sub]
      linarith
    have hcollision : Probability.eventProb (fun a : Ext =>
        f a ≠ claim82RelativeVote f) ≤
        Probability.eventProb (fun p : Ext × Ext => f p.1 ≠ f p.2) := by
      calc
        Probability.eventProb (fun a : Ext => f a ≠ claim82RelativeVote f) ≤
            Probability.avg (fun b' : Ext =>
              Probability.eventProb (fun a : Ext => f a ≠ f b')) := by
          calc
            Probability.eventProb (fun a : Ext => f a ≠ claim82RelativeVote f) =
                Probability.avg (fun _b' : Ext =>
                  Probability.eventProb (fun a : Ext => f a ≠ claim82RelativeVote f)) := by
              exact (Probability.avg_const _).symm
            _ ≤ Probability.avg (fun b' : Ext =>
                Probability.eventProb (fun a : Ext => f a ≠ f b')) :=
              Probability.avg_le_avg hpoint
        _ = Probability.eventProb (fun p : Ext × Ext => f p.1 ≠ f p.2) := by
          rw [Probability.eventProb_prod_eq_avg_left]
    have hfeval : ∀ S : BType, f S.1 =
        (fun D : claim82RelativeVectorLevelInside U L =>
          claim82RelativeVectorValueAt F U L D S.1 S.2) := by
      intro S
      funext D
      simp [f]
    let eBPair : (BType × BType) ≃ (Ext × Ext) :=
      { toFun := fun p => (eB p.1, eB p.2)
        invFun := fun p => (eB.symm p.1, eB.symm p.2)
        left_inv := by intro p; rfl
        right_inv := by intro p; rfl }
    have hleft : Probability.eventProb (fun S : BType =>
        f S.1 ≠ claim82RelativeVote f) =
        Probability.eventProb (fun S : Ext => f S ≠ claim82RelativeVote f) := by
      apply Probability.eventProb_equiv eB
      intro S
      rfl
    have hpair : Probability.eventProb (fun p : BType × BType =>
        f p.1.1 ≠ f p.2.1) =
        Probability.eventProb (fun p : Ext × Ext => f p.1 ≠ f p.2) := by
      apply Probability.eventProb_equiv eBPair
      intro p
      rfl
    have hcond : Probability.eventProb (fun S : BType =>
        f S.1 ≠ claim82RelativeVote f) ≤
        Probability.eventProb (fun p : BType × BType =>
          f p.1.1 ≠ f p.2.1) := by
      rw [hleft, hpair]
      exact hcollision
    have hmono : Probability.eventProb (fun S : Ext =>
        claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S) ≤
        Probability.eventProb (fun S : Ext =>
          B S ∧ f S ≠ claim82RelativeVote f) := by
      apply Probability.eventProb_mono
      intro S hS
      rcases hS.2 with ⟨hLS, hPrev, hneq⟩
      have hneq' : (fun D : claim82RelativeVectorLevelInside U L =>
          claim82RelativeVectorValueAt F U L D S hLS) ≠ b := by
        change (fun D : claim82RelativeVectorLevelInside U L =>
            claim82RelativeVectorValueAt F U L D S hLS) ≠
          (claim82RelativeVectorStateFamily F U 0).value L
        exact hneq
      refine ⟨hB S, ?_⟩
      simpa [f, hvalue, hLzero] using hneq'
    have hpairTarget : Probability.eventProb (fun p : BType × BType =>
        f p.1.1 ≠ f p.2.1) =
        Probability.eventProb (fun p : BType × BType =>
          (fun D : claim82RelativeVectorLevelInside U L =>
            claim82RelativeVectorValueAt F U L D p.1.1 p.1.2) ≠
          (fun D : claim82RelativeVectorLevelInside U L =>
            claim82RelativeVectorValueAt F U L D p.2.1 p.2.2)) := by
      apply congrArg Probability.eventProb
      funext p
      apply propext
      constructor
      · intro hneq
        simpa [hfeval p.1, hfeval p.2] using hneq
      · intro hneq
        simpa [hfeval p.1, hfeval p.2] using hneq
    calc
      Probability.eventProb (fun S : Ext =>
          claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S) ≤
          Probability.eventProb (fun S : Ext =>
            B S ∧ f S ≠ claim82RelativeVote f) := hmono
      _ = Probability.eventProb B * Probability.eventProb (fun S : BType =>
          f S.1 ≠ claim82RelativeVote f) := by
        exact claim82_eventProb_and_subtype_eq_mul B
          (fun S : Ext => f S ≠ claim82RelativeVote f) hBType
      _ ≤ Probability.eventProb B * Probability.eventProb (fun p : BType × BType =>
          f p.1.1 ≠ f p.2.1) := by
        exact mul_le_mul_of_nonneg_left hcond
          (Probability.eventProb_nonneg B)
      _ = Probability.eventProb B * Probability.eventProb (fun p : BType × BType =>
          (fun D : claim82RelativeVectorLevelInside U L =>
            claim82RelativeVectorValueAt F U L D p.1.1 p.1.2) ≠
          (fun D : claim82RelativeVectorLevelInside U L =>
            claim82RelativeVectorValueAt F U L D p.2.1 p.2.2)) := by
        rw [hpairTarget]
      _ ≤ 2 * Probability.eventProb B * Probability.eventProb (fun p : BType × BType =>
          (fun D : claim82RelativeVectorLevelInside U L =>
            claim82RelativeVectorValueAt F U L D p.1.1 p.1.2) ≠
          (fun D : claim82RelativeVectorLevelInside U L =>
            claim82RelativeVectorValueAt F U L D p.2.1 p.2.2)) := by
        have hBprob : Probability.eventProb B = 1 := by
          rw [show B = (fun _ : Ext => True) by
            funext R
            apply propext
            exact ⟨fun _ => trivial, fun _ => hB R⟩]
          rw [Probability.eventProb_const]
          simp [Probability.propIndicator]
        rw [hBprob]
        have hnonneg := Probability.eventProb_nonneg (fun p : BType × BType =>
          (fun D : claim82RelativeVectorLevelInside U L =>
            claim82RelativeVectorValueAt F U L D p.1.1 p.1.2) ≠
          (fun D : claim82RelativeVectorLevelInside U L =>
            claim82RelativeVectorValueAt F U L D p.2.1 p.2.2))
        nlinarith
  · have hfalse : ∀ S : Ext,
        ¬ claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S := by
      intro S hS
      exact hsource ⟨S, hS⟩
    have hevent : (fun S : Ext =>
        claim82RelativeVectorMismatchAt F U ⟨L, hLevel⟩ S) =
        (fun _ : Ext => False) := by
      funext S
      apply propext
      exact ⟨hfalse S, False.elim⟩
    rw [hevent, Probability.eventProb_false]
    apply mul_nonneg
    · exact mul_nonneg (by norm_num) (Probability.eventProb_nonneg _)
    · exact Probability.eventProb_nonneg _

/-- The exact-level collision estimates aggregate over the vector index before
any reindex of the underlying supports. -/
lemma claim82_relativeVectorGoodNotExcellent_collision_sum
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (hj : j ≤ r) :
    Probability.eventProb
        (fun S : claim82RelativeExtension (ell := ell) U =>
          (claim82RelativeVectorStateFamily F U j).good j (le_refl j) S ∧
            ¬ (claim82RelativeVectorStateFamily F U j).excellent
              j (le_refl j) S) ≤
      ∑ L : claim82RelativeVectorExactLevelIndex (j := j) U,
        2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
          L.1.2.1 ⊆ S.1.1) *
        Probability.eventProb (fun p :
            ({S : claim82RelativeExtension (ell := ell) U //
                L.1.2.1 ⊆ S.1.1} ×
              {S : claim82RelativeExtension (ell := ell) U //
                L.1.2.1 ⊆ S.1.1}) =>
          claim82RelativeVectorPreviousExcellent (j := j) F U p.1.1 ∧
          claim82RelativeVectorPreviousExcellent (j := j) F U p.2.1 ∧
          (fun D : claim82RelativeVectorLevelInside U L.1 =>
            claim82RelativeVectorValueAt F U L.1 D p.1.1 p.1.2) ≠
          (fun D : claim82RelativeVectorLevelInside U L.1 =>
            claim82RelativeVectorValueAt F U L.1 D p.2.1 p.2.2)) := by
  classical
  calc
    Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            (claim82RelativeVectorStateFamily F U j).good j (le_refl j) S ∧
              ¬ (claim82RelativeVectorStateFamily F U j).excellent
                j (le_refl j) S) ≤
        ∑ L : claim82RelativeVectorExactLevelIndex (j := j) U,
          Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
            claim82RelativeVectorMismatchAt F U L S) :=
      claim82_relativeVectorGoodNotExcellent_extension_union F U
    _ ≤
        ∑ L : claim82RelativeVectorExactLevelIndex (j := j) U,
          2 * Probability.eventProb
              (fun S : claim82RelativeExtension (ell := ell) U =>
                L.1.2.1 ⊆ S.1.1) *
            Probability.eventProb (fun p :
                ({S : claim82RelativeExtension (ell := ell) U //
                    L.1.2.1 ⊆ S.1.1} ×
                  {S : claim82RelativeExtension (ell := ell) U //
                    L.1.2.1 ⊆ S.1.1}) =>
              claim82RelativeVectorPreviousExcellent (j := j) F U p.1.1 ∧
              claim82RelativeVectorPreviousExcellent (j := j) F U p.2.1 ∧
              (fun D : claim82RelativeVectorLevelInside U L.1 =>
                claim82RelativeVectorValueAt F U L.1 D p.1.1 p.1.2) ≠
              (fun D : claim82RelativeVectorLevelInside U L.1 =>
                claim82RelativeVectorValueAt F U L.1 D p.2.1 p.2.2)) := by
      apply Finset.sum_le_sum
      intro L hL
      have hLevel : L.1.1 = j := L.2
      by_cases hj0 : j = 0
      · subst j
        have hbase := claim82_relativeVectorMismatchAt_zero_le_base_pair
          F U L.1 hLevel
        simpa [claim82RelativeVectorPreviousExcellent] using hbase
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        subst j
        have hsucc := claim82_relativeVectorMismatchAt_succ_le_source_pair
          F U L.1 hLevel
        simpa [claim82RelativeVectorPreviousExcellent] using hsucc

/-- The exact-level vector indices correspond to the outside `j`-sets. -/
noncomputable def claim82_relativeVectorExactLevelIndex_equiv
    {m t r j : ℕ} (hj : j ≤ r)
    (U : claim82Carrier m (t - r)) :
    claim82RelativeVectorExactLevelIndex (j := j) U ≃
      claim82RelativeAddedOutside (j := j) U := by
  classical
  let f : claim82RelativeVectorExactLevelIndex (j := j) U →
      claim82RelativeAddedOutside (j := j) U := fun L =>
    ⟨L.1.2.1, L.1.2.2.1, by simpa [L.2] using L.1.2.2.2⟩
  let g : claim82RelativeAddedOutside (j := j) U →
      claim82RelativeVectorExactLevelIndex (j := j) U := fun L =>
    ⟨claim82RelativeVectorExactLevel U hj L, rfl⟩
  have hleft : Function.LeftInverse g f := by
    intro L
    rcases L with ⟨⟨q, L⟩, hq⟩
    have hq' : q = ⟨j, ⟨le_refl j, hj⟩⟩ := by
      apply Subtype.ext
      exact hq
    subst q
    apply Subtype.ext
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    rfl
  have hright : Function.RightInverse g f := by
    intro L
    apply Subtype.ext
    rfl
  exact Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

lemma claim82_relativeVectorExactLevelIndex_card
    {m t r j : ℕ} (hj : j ≤ r)
    (U : claim82Carrier m (t - r)) :
    Fintype.card (claim82RelativeVectorExactLevelIndex (j := j) U) =
      Nat.choose (m - (t - r)) j := by
  rw [Fintype.card_congr (claim82_relativeVectorExactLevelIndex_equiv hj U)]
  classical
  let raw : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)) \ U.1).powersetCard j
  let : Fintype raw := Fintype.subtype raw (fun L => by simp)
  let f : claim82RelativeAddedOutside (j := j) U → raw :=
    fun L => ⟨L.1, Finset.mem_powersetCard.mpr ⟨L.2.1, L.2.2⟩⟩
  let g : raw → claim82RelativeAddedOutside (j := j) U :=
    fun L => ⟨L.1, Finset.mem_powersetCard.mp L.2⟩
  have hleft : Function.LeftInverse g f := by
    intro L
    apply Subtype.ext
    rfl
  have hright : Function.RightInverse g f := by
    intro L
    apply Subtype.ext
    rfl
  let he : claim82RelativeAddedOutside (j := j) U ≃ raw :=
    Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
  rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_powersetCard]
  have hUcard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, hUcard]

/-! ### D-free common-carrier reindex

The vector collision event retains the entire restriction function.  Its
source therefore has `(U,L,S₁,S₂)` but no independently sampled inside
support; the target retains `U ⊆ T` only as the multiplicity of the
`T = U ∪ L` reindex. -/

/-- Raw source data `(L, S₁, S₂)` over `U` for the vector collision aggregate: an outside `j`-set
and two extensions of `U`. -/
abbrev claim82RelativeVectorPairSourceRaw
    {m ell u j : ℕ}
    (U : claim82Carrier m u) : Type :=
  claim82RelativeAddedOutside (j := j) U ×
    (claim82RelativeExtension (ell := ell) U ×
      claim82RelativeExtension (ell := ell) U)

/-- The source domain of the vector collision aggregate: tuples `(U, L, S₁, S₂)` with `L ⊆ S₁`
and `L ⊆ S₂`. -/
abbrev claim82RelativeVectorPairSourceSigma
    {m ell t r j : ℕ} : Type :=
  {z : Σ U : claim82Carrier m (t - r),
      claim82RelativeVectorPairSourceRaw (ell := ell) (u := t - r) (j := j) U //
    z.2.1.1 ⊆ z.2.2.1.1.1 ∧ z.2.1.1 ⊆ z.2.2.2.1.1}

/-- Raw target data `(U, S₁, S₂)`: a `u`-carrier and two `ell`-carriers. -/
abbrev claim82RelativeVectorPairTargetRaw
    {m ell u : ℕ}
    : Type :=
  claim82Carrier m u ×
    (claim82Carrier m ell × claim82Carrier m ell)

/-- The target domain of the vector collision aggregate: tuples `(T, U, S₁, S₂)` with `U ⊆ T`,
`T ⊆ S₁` and `T ⊆ S₂`. -/
abbrev claim82RelativeVectorPairTargetSigma
    {m ell t r j : ℕ} : Type :=
  {z : claim82Carrier m (t - r + j) ×
      claim82RelativeVectorPairTargetRaw (m := m) (ell := ell) (u := t - r) //
    z.2.1.1 ⊆ z.1.1 ∧ z.1.1 ⊆ z.2.2.1.1 ∧ z.1.1 ⊆ z.2.2.2.1}

/-- The common-carrier reindex `(U, L, S₁, S₂) ↦ (U ∪ L, U, S₁, S₂)` from the source to the
target domain of the vector collision aggregate. -/
noncomputable def claim82_relativeVectorPair_sigmaEquiv
    {m ell t r j : ℕ} :
    claim82RelativeVectorPairSourceSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j) ≃
    claim82RelativeVectorPairTargetSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j) := by
  classical
  let f : claim82RelativeVectorPairSourceSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j) →
      claim82RelativeVectorPairTargetSigma
        (m := m) (ell := ell) (t := t) (r := r) (j := j) := fun z => by
    let U := z.1.1
    let L := z.1.2.1
    let p := z.1.2.2
    let hdisj : Disjoint U.1 L.1 := by
      refine Finset.disjoint_left.2 ?_
      intro x hxU hxL
      exact (Finset.mem_sdiff.mp (L.2.1 hxL)).2 hxU
    let hUcard : U.1.card = t - r :=
      (Finset.mem_powersetCard.mp U.2).2
    let hLcard : L.1.card = j := L.2.2
    let hTcard : (U.1 ∪ L.1).card = t - r + j := by
      rw [Finset.card_union_of_disjoint hdisj, hUcard, hLcard]
    let T : claim82Carrier m (t - r + j) :=
      ⟨U.1 ∪ L.1,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩
    let hTarget : claim82RelativeVectorPairTargetRaw (m := m) (ell := ell) :=
      ⟨U, (p.1.1, p.2.1)⟩
    exact ⟨⟨T, hTarget⟩, by
      refine ⟨Finset.subset_union_left, ?_, ?_⟩
      · exact Finset.union_subset p.1.2 z.2.1
      · exact Finset.union_subset p.2.2 z.2.2⟩
  let g : claim82RelativeVectorPairTargetSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j) →
      claim82RelativeVectorPairSourceSigma
        (m := m) (ell := ell) (t := t) (r := r) (j := j) := fun z => by
    let T := z.1.1
    let U := z.1.2.1
    let hTcard : T.1.card = t - r + j :=
      (Finset.mem_powersetCard.mp T.2).2
    let hUcard : U.1.card = t - r :=
      (Finset.mem_powersetCard.mp U.2).2
    let hLsub : T.1 \ U.1 ⊆
        (Finset.univ : Finset (Fin m)) \ U.1 := by
      intro x hx
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    let hLcard : (T.1 \ U.1).card = j := by
      rw [Finset.card_sdiff_of_subset z.2.1, hTcard, hUcard]
      omega
    let Lbase : claim82RelativeAddedOutside (j := j) U :=
      ⟨T.1 \ U.1, ⟨hLsub, hLcard⟩⟩
    let hS1 : claim82RelativeExtension (ell := ell) U :=
      ⟨z.1.2.2.1, z.2.1.trans z.2.2.1⟩
    let hS2 : claim82RelativeExtension (ell := ell) U :=
      ⟨z.1.2.2.2, z.2.1.trans z.2.2.2⟩
    exact ⟨⟨U, (Lbase, (hS1, hS2))⟩, by
      refine ⟨?_, ?_⟩
      · exact (Finset.sdiff_subset) |>.trans z.2.2.1
      · exact (Finset.sdiff_subset) |>.trans z.2.2.2⟩
  have hleft : Function.LeftInverse g f := by
    intro z
    apply Subtype.ext
    rcases z with ⟨⟨U, p⟩, hz⟩
    let hdisj : Disjoint U.1 p.1.1 := by
      refine Finset.disjoint_left.2 ?_
      intro x hxU hxL
      exact (Finset.mem_sdiff.mp (p.1.2.1 hxL)).2 hxU
    dsimp [f, g]
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    apply Prod.ext
    · apply Subtype.ext
      exact Finset.union_sdiff_cancel_left hdisj
    · apply Prod.ext
      · apply Subtype.ext
        rfl
      · apply Subtype.ext
        rfl
  have hright : Function.RightInverse g f := by
    intro z
    apply Subtype.ext
    rcases z with ⟨⟨T, p⟩, hz⟩
    let hT : p.1.1 ∪ (T.1 \ p.1.1) = T.1 :=
      Finset.union_sdiff_of_subset hz.1
    dsimp [f, g]
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      exact hT
    · apply Prod.ext
      · rfl
      · apply Prod.ext <;> rfl
  exact Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

/-- The source fiber for the vector collision aggregate is the pair of
extensions containing the retained outside set. -/
abbrev claim82RelativeVectorPairSourceFiber
    {m ell t r j : ℕ}
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeAddedOutside (j := j) U) : Type :=
  {S : claim82RelativeExtension (ell := ell) U // L.1 ⊆ S.1} ×
    {S : claim82RelativeExtension (ell := ell) U // L.1 ⊆ S.1}

/-- The source domain of the vector collision aggregate as a nested dependent sum: over `U`, then
the outside set `L`, then the pair of extensions containing `L`. -/
abbrev claim82RelativeVectorPairSourceNested
    {m ell t r j : ℕ} : Type :=
  Σ U : claim82Carrier m (t - r),
    Σ L : claim82RelativeAddedOutside (j := j) U,
      claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L

/-- The nested source sum is equivalent to `claim82RelativeVectorPairSourceSigma`. -/
noncomputable def claim82_relativeVectorPairSourceNested_equiv
    {m ell t r j : ℕ} :
    claim82RelativeVectorPairSourceNested
      (m := m) (ell := ell) (t := t) (r := r) (j := j) ≃
    claim82RelativeVectorPairSourceSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j) := by
  classical
  let f : claim82RelativeVectorPairSourceNested
      (m := m) (ell := ell) (t := t) (r := r) (j := j) →
      claim82RelativeVectorPairSourceSigma
        (m := m) (ell := ell) (t := t) (r := r) (j := j) := fun z =>
    ⟨⟨z.1, (z.2.1, (z.2.2.1.1, z.2.2.2.1))⟩,
      ⟨z.2.2.1.2, z.2.2.2.2⟩⟩
  let g : claim82RelativeVectorPairSourceSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j) →
      claim82RelativeVectorPairSourceNested
        (m := m) (ell := ell) (t := t) (r := r) (j := j) := fun z =>
    ⟨z.1.1,
      ⟨z.1.2.1,
        ⟨⟨z.1.2.2.1, z.2.1⟩, ⟨z.1.2.2.2, z.2.2⟩⟩⟩⟩
  have hleft : Function.LeftInverse g f := by
    intro z
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  have hright : Function.RightInverse g f := by
    intro z
    apply Subtype.ext
    rfl
  exact Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

/-- The vector collision event at a nested source point `(U, L, S₁, S₂)`: both extensions are
eligible at level `j`, and their restriction functions `D ↦ F Sᵢ (D ∪ L)` differ. -/
def claim82RelativeVectorSourceCollisionEvent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r)
    (z : claim82RelativeVectorPairSourceNested
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) : Prop :=
  claim82RelativeVectorPreviousExcellent (j := j) F z.1 z.2.2.1.1 ∧
    claim82RelativeVectorPreviousExcellent (j := j) F z.1 z.2.2.2.1 ∧
    (fun D : claim82RelativeVectorLevelInside z.1
        (claim82RelativeVectorExactLevel z.1 hj z.2.1) =>
      claim82RelativeVectorValueAt F z.1
        (claim82RelativeVectorExactLevel z.1 hj z.2.1) D
        z.2.2.1.1 (by
          simpa [claim82RelativeVectorExactLevel] using z.2.2.1.2)) ≠
        (fun D : claim82RelativeVectorLevelInside z.1
            (claim82RelativeVectorExactLevel z.1 hj z.2.1) =>
          claim82RelativeVectorValueAt F z.1
            (claim82RelativeVectorExactLevel z.1 hj z.2.1) D
            z.2.2.2.1 (by
              simpa [claim82RelativeVectorExactLevel] using z.2.2.2.2))

/-- The exact-index collision event is transported to the ordinary outside-set
representative without expanding the retained restriction function. -/
lemma claim82_relativeVectorExactIndex_collision_eventProb_eq_source
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r)) (hj : j ≤ r)
    (Lidx : claim82RelativeVectorExactLevelIndex (j := j) U) :
    let Lraw := claim82_relativeVectorExactLevelIndex_equiv hj U Lidx
    Probability.eventProb (fun p :
        ({S : claim82RelativeExtension (ell := ell) U //
            Lidx.1.2.1 ⊆ S.1} ×
          {S : claim82RelativeExtension (ell := ell) U //
            Lidx.1.2.1 ⊆ S.1}) =>
      claim82RelativeVectorPreviousExcellent (j := j) F U p.1.1 ∧
      claim82RelativeVectorPreviousExcellent (j := j) F U p.2.1 ∧
      (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
        claim82RelativeVectorValueAt F U Lidx.1 D p.1.1 p.1.2) ≠
      (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
        claim82RelativeVectorValueAt F U Lidx.1 D p.2.1 p.2.2)) =
      Probability.eventProb (fun p :
        claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U Lraw =>
          claim82RelativeVectorSourceCollisionEvent F hj ⟨U, Lraw, p⟩) := by
  classical
  dsimp
  let Lraw := claim82_relativeVectorExactLevelIndex_equiv hj U Lidx
  let Lcan := claim82RelativeVectorExactLevel U hj Lraw
  have hLraw0 :
      (claim82_relativeVectorExactLevelIndex_equiv hj U Lidx).1 =
        Lidx.1.2.1 := by
    rcases Lidx with ⟨⟨q, Lraw⟩, hq⟩
    rcases q with ⟨q, hqBounds⟩
    have hqValue : q = j := hq
    subst q
    rfl
  have hLraw : Lraw.1 = Lidx.1.2.1 := by
    simpa [Lraw] using hLraw0
  have hLcan : Lcan.2.1 = Lidx.1.2.1 := by
    simpa [Lcan, Lraw, claim82RelativeVectorExactLevel] using hLraw0
  let eD : claim82RelativeVectorLevelInside U Lidx.1 ≃
      claim82RelativeVectorLevelInside U Lcan :=
    { toFun := fun D =>
        ⟨D.1, ⟨D.2.1, by
          simpa [Lcan, claim82RelativeVectorExactLevel, Lidx.2] using D.2.2⟩⟩
      invFun := fun D =>
        ⟨D.1, ⟨D.2.1, by
          simpa [Lcan, claim82RelativeVectorExactLevel, Lidx.2] using D.2.2⟩⟩
      left_inv := by intro D; rfl
      right_inv := by intro D; rfl }
  let PairExact : Type :=
    ({S : claim82RelativeExtension (ell := ell) U //
        Lidx.1.2.1 ⊆ S.1} ×
      {S : claim82RelativeExtension (ell := ell) U //
        Lidx.1.2.1 ⊆ S.1})
  let PairSource : Type :=
    claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U Lraw
  let ePair : PairExact ≃ PairSource :=
    { toFun := fun p =>
        ⟨⟨p.1.1, by simpa [hLraw] using p.1.2⟩,
          ⟨p.2.1, by simpa [hLraw] using p.2.2⟩⟩
      invFun := fun p =>
        ⟨⟨p.1.1, by simpa [hLraw] using p.1.2⟩,
          ⟨p.2.1, by simpa [hLraw] using p.2.2⟩⟩
      left_inv := by
        intro p
        apply Prod.ext <;> apply Subtype.ext <;> rfl
      right_inv := by
        intro p
        apply Prod.ext <;> apply Subtype.ext <;> rfl }
  have hvalue1 : ∀ (p : PairExact)
      (D : claim82RelativeVectorLevelInside U Lidx.1),
      claim82RelativeVectorValueAt F U Lidx.1 D p.1.1 p.1.2 =
        claim82RelativeVectorValueAt F U Lcan (eD D)
          (ePair p).1.1 (ePair p).1.2 := by
    intro p D
    simp [claim82RelativeVectorValueAt, claim82RelativeVectorLiftSupport,
      eD, ePair, hLcan]
  have hvalue2 : ∀ (p : PairExact)
      (D : claim82RelativeVectorLevelInside U Lidx.1),
      claim82RelativeVectorValueAt F U Lidx.1 D p.2.1 p.2.2 =
        claim82RelativeVectorValueAt F U Lcan (eD D)
          (ePair p).2.1 (ePair p).2.2 := by
    intro p D
    simp [claim82RelativeVectorValueAt, claim82RelativeVectorLiftSupport,
      eD, ePair, hLcan]
  have hevent : ∀ p : PairExact,
      (claim82RelativeVectorPreviousExcellent (j := j) F U p.1.1 ∧
        claim82RelativeVectorPreviousExcellent (j := j) F U p.2.1 ∧
        (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
          claim82RelativeVectorValueAt F U Lidx.1 D p.1.1 p.1.2) ≠
        (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
          claim82RelativeVectorValueAt F U Lidx.1 D p.2.1 p.2.2)) ↔
      claim82RelativeVectorSourceCollisionEvent F hj ⟨U, Lraw, ePair p⟩ := by
    intro p
    dsimp [claim82RelativeVectorSourceCollisionEvent]
    have hneq :
        (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
          claim82RelativeVectorValueAt F U Lidx.1 D p.1.1 p.1.2) ≠
        (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
          claim82RelativeVectorValueAt F U Lidx.1 D p.2.1 p.2.2) ↔
        (fun D : claim82RelativeVectorLevelInside U Lcan =>
          claim82RelativeVectorValueAt F U Lcan D
            (ePair p).1.1 (ePair p).1.2) ≠
        (fun D : claim82RelativeVectorLevelInside U Lcan =>
          claim82RelativeVectorValueAt F U Lcan D
            (ePair p).2.1 (ePair p).2.2) := by
      constructor
      · intro hneq hEq
        apply hneq
        funext D
        rw [hvalue1 p D, hvalue2 p D]
        exact congrFun hEq (eD D)
      · intro hneq hEq
        apply hneq
        funext D
        obtain ⟨D', rfl⟩ := eD.surjective D
        calc
          claim82RelativeVectorValueAt F U Lcan (eD D')
                (ePair p).1.1 (ePair p).1.2 =
              claim82RelativeVectorValueAt F U Lidx.1 D' p.1.1 p.1.2 :=
            (hvalue1 p D').symm
          _ = claim82RelativeVectorValueAt F U Lidx.1 D' p.2.1 p.2.2 :=
            congrFun hEq D'
          _ = claim82RelativeVectorValueAt F U Lcan (eD D')
                (ePair p).2.1 (ePair p).2.2 :=
            hvalue2 p D'
    constructor
    · rintro ⟨hp1, hp2, hneq0⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [ePair] using hp1
      · simpa [ePair] using hp2
      · exact hneq.mp hneq0
    · rintro ⟨hp1, hp2, hneq0⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [ePair] using hp1
      · simpa [ePair] using hp2
      · exact hneq.mpr hneq0
  apply Probability.eventProb_equiv ePair
  intro p
  exact hevent p

/-- The vector collision event at a target point `(T, U, S₁, S₂)`: for some outside `j`-set `L`
with `T = U ∪ L`, both extensions are eligible at level `j` and their restriction functions
`D ↦ F Sᵢ (D ∪ L)` differ. The existential form keeps the reindex independent of proof-term
choices. -/
def claim82RelativeVectorTargetCollisionEvent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r)
    (z : claim82RelativeVectorPairTargetSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) : Prop :=
  let T := z.1.1
  let U := z.1.2.1
  let S1 : claim82RelativeExtension (ell := ell) U :=
    ⟨z.1.2.2.1, z.2.1.trans z.2.2.1⟩
  let S2 : claim82RelativeExtension (ell := ell) U :=
    ⟨z.1.2.2.2, z.2.1.trans z.2.2.2⟩
  ∃ L : claim82RelativeAddedOutside (j := j) U,
    ∃ hL1 : L.1 ⊆ S1.1,
      ∃ hL2 : L.1 ⊆ S2.1,
        T.1 = U.1 ∪ L.1 ∧
        claim82RelativeVectorPreviousExcellent (j := j) F U S1 ∧
        claim82RelativeVectorPreviousExcellent (j := j) F U S2 ∧
        (fun D : claim82RelativeVectorLevelInside U
            (claim82RelativeVectorExactLevel U hj L) =>
          claim82RelativeVectorValueAt F U
            (claim82RelativeVectorExactLevel U hj L) D S1 hL1) ≠
        (fun D : claim82RelativeVectorLevelInside U
            (claim82RelativeVectorExactLevel U hj L) =>
          claim82RelativeVectorValueAt F U
            (claim82RelativeVectorExactLevel U hj L) D S2 hL2)

/-- The nested source collision maps into the target collision event under the
common-carrier reindex. -/
lemma claim82_relativeVectorSourceCollisionEvent_comp_implies_target
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r)
    (z : claim82RelativeVectorPairSourceNested
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :
    claim82RelativeVectorSourceCollisionEvent F hj z →
      claim82RelativeVectorTargetCollisionEvent F hj
        (((claim82_relativeVectorPairSourceNested_equiv
          (m := m) (ell := ell) (t := t) (r := r) (j := j)).trans
          (claim82_relativeVectorPair_sigmaEquiv)) z) := by
  classical
  let U := z.1
  let L := z.2.1
  let p := z.2.2
  have hdisj : Disjoint U.1 L.1 := by
    refine Finset.disjoint_left.2 ?_
    intro x hxU hxL
    exact (Finset.mem_sdiff.mp (L.2.1 hxL)).2 hxU
  have hUcard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  have hLcard : L.1.card = j := L.2.2
  have hTcard : (U.1 ∪ L.1).card = t - r + j := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard, hLcard]
  let T : claim82Carrier m (t - r + j) :=
    ⟨U.1 ∪ L.1,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩
  let y0 : claim82RelativeVectorPairTargetSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j) :=
    ⟨⟨T, (U, (p.1.1, p.2.1))⟩,
      ⟨Finset.subset_union_left,
        Finset.union_subset p.1.1.2 p.1.2,
        Finset.union_subset p.2.1.2 p.2.2⟩⟩
  let e :=
    (claim82_relativeVectorPairSourceNested_equiv
      (m := m) (ell := ell) (t := t) (r := r) (j := j)).trans
      (claim82_relativeVectorPair_sigmaEquiv)
  have hy : e z = y0 := by
    apply Subtype.ext
    rfl
  intro hsrc
  dsimp [claim82RelativeVectorSourceCollisionEvent] at hsrc
  rw [hy]
  dsimp [claim82RelativeVectorTargetCollisionEvent, y0, T, U, L, p]
  refine ⟨z.2.1, z.2.2.1.2, z.2.2.2.2, rfl, ?_, ?_, ?_⟩
  · simpa using hsrc.1
  · simpa using hsrc.2.1
  · simpa using hsrc.2.2

lemma claim82_relativeVectorTargetCollisionEvent_implies_exactDisagreement
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r)
    (z : claim82RelativeVectorPairTargetSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j)) :
    claim82RelativeVectorTargetCollisionEvent F hj z →
      claim82ExactDisagreement F
        ⟨(z.1.1, (z.1.2.2.1, z.1.2.2.2)), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact ⟨z.2.2.1, z.2.2.2⟩⟩ := by
  classical
  intro hEvent hAgree
  dsimp [claim82RelativeVectorTargetCollisionEvent] at hEvent
  rcases hEvent with ⟨L, hL1, hL2, hT, _, _, hneq⟩
  apply hneq
  funext D
  let U := z.1.2.1
  let S1 : claim82RelativeExtension (ell := ell) U :=
    ⟨z.1.2.2.1, z.2.1.trans z.2.2.1⟩
  let S2 : claim82RelativeExtension (ell := ell) U :=
    ⟨z.1.2.2.2, z.2.1.trans z.2.2.2⟩
  let Lvec := claim82RelativeVectorExactLevel U hj L
  have hdisj : Disjoint D.1 L.1 := by
    refine Finset.disjoint_left.2 ?_
    intro x hxD hxL
    exact (Finset.mem_sdiff.mp (L.2.1 hxL)).2 (D.2.1 hxD)
  have hDcard : D.1.card = r - j := by
    simpa [Lvec, claim82RelativeVectorExactLevel] using D.2.2
  have hLcard : L.1.card = j := L.2.2
  have hcard : (D.1 ∪ L.1).card = r := by
    rw [Finset.card_union_of_disjoint hdisj, hDcard, hLcard]
    omega
  have hDU : D.1 ⊆ U.1 := by
    simpa [U] using D.2.1
  have hTsub : U.1 ∪ L.1 ⊆ z.1.1.1 := by
    rw [hT]
  have hUL : D.1 ∪ L.1 ⊆ U.1 ∪ L.1 := by
    apply Finset.union_subset
    · intro x hx
      exact Finset.mem_union.mpr (Or.inl (hDU hx))
    · intro x hx
      exact Finset.mem_union.mpr (Or.inr hx)
  have hsub : D.1 ∪ L.1 ⊆ z.1.1.1 := hUL.trans hTsub
  let C : claim82ExactSupport m r z.1.1.1 := ⟨D.1 ∪ L.1, hsub, hcard⟩
  have hC := hAgree C
  simpa [claim82RelativeVectorValueAt, claim82RelativeVectorLiftSupport,
    S1, S2, Lvec, claim82RelativeVectorExactLevel] using hC

/-- The fiber of `(t - r)`-subsets `U` of the common carrier `T` of a target sample; its size is
the multiplicity of the reindex `T = U ∪ L`. -/
abbrev claim82RelativeVectorTargetFiber
    {m ell t r j : ℕ}
    (q : claim82AgreementSample m ell (t - r + j)) : Type :=
  {U : claim82Carrier m (t - r) // U.1 ⊆ q.1.1.1}

lemma claim82_relativeVectorTargetFiber_card
    {m ell t r j : ℕ}
    (q : claim82AgreementSample m ell (t - r + j)) :
    Fintype.card (claim82RelativeVectorTargetFiber q) =
      Nat.choose (t - r + j) (t - r) := by
  classical
  let raw : Type := q.1.1.1.powersetCard (t - r)
  let : Fintype raw :=
    Fintype.subtype (q.1.1.1.powersetCard (t - r)) (fun x => by simp)
  let f : claim82RelativeVectorTargetFiber q → raw := fun U =>
    ⟨U.1.1, Finset.mem_powersetCard.mpr
      ⟨U.2, (Finset.mem_powersetCard.mp U.1.2).2⟩⟩
  let g : raw → claim82RelativeVectorTargetFiber q := fun U =>
    ⟨⟨U.1, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp U.2).2⟩⟩,
      (Finset.mem_powersetCard.mp U.2).1⟩
  have hleft : Function.LeftInverse g f := by
    intro U
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have hright : Function.RightInverse g f := by
    intro U
    apply Subtype.ext
    rfl
  let e : claim82RelativeVectorTargetFiber q ≃ raw :=
    Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
  have hTcard : q.1.1.1.card = t - r + j :=
    (Finset.mem_powersetCard.mp q.1.1.2).2
  simp [hTcard]

/-- The target domain as a dependent sum, over agreement samples `(T, S₁, S₂)`, of the
`(t - r)`-subsets `U ⊆ T`. -/
noncomputable def claim82_relativeVectorTargetSigma_equiv
    {m ell t r j : ℕ} :
    claim82RelativeVectorPairTargetSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j) ≃
    (Σ q : claim82AgreementSample m ell (t - r + j),
      claim82RelativeVectorTargetFiber q) := by
  classical
  let f : claim82RelativeVectorPairTargetSigma
      (m := m) (ell := ell) (t := t) (r := r) (j := j) →
      (Σ q : claim82AgreementSample m ell (t - r + j),
        claim82RelativeVectorTargetFiber q) :=
    fun y =>
      let q : claim82AgreementSample m ell (t - r + j) :=
        ⟨(y.1.1, y.1.2.2.1, y.1.2.2.2), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact ⟨y.2.2.1, y.2.2.2⟩⟩
      ⟨q, ⟨y.1.2.1, y.2.1⟩⟩
  let g :
      (Σ q : claim82AgreementSample m ell (t - r + j),
        claim82RelativeVectorTargetFiber q) →
      claim82RelativeVectorPairTargetSigma
        (m := m) (ell := ell) (t := t) (r := r) (j := j) :=
    fun z =>
      ⟨⟨z.1.1.1, (z.2.1, (z.1.1.2.1, z.1.1.2.2))⟩,
        ⟨z.2.2, (Finset.mem_filter.mp z.1.2).2.1,
          (Finset.mem_filter.mp z.1.2).2.2⟩⟩
  have hleft : Function.LeftInverse g f := by
    intro y
    apply Subtype.ext
    rfl
  have hright : Function.RightInverse g f := by
    intro z
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    rfl
  exact Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

/-- If the target collision occurs while a fixed exact support `C` disagrees,
the canonical outside part `T \ U` must lie inside `C`.  This is the
preceding-excellence step which retains the target fiber factor. -/
lemma claim82_relativeVectorTargetEvent_outside_subset_of_exact_disagreement
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r)
    (q : claim82AgreementSample m ell (t - r + j))
    (C : claim82ExactSupport m r q.1.1.1)
    (hC : F q.1.2.1
        ⟨C.1, C.2.1.trans (Finset.mem_filter.mp q.2).2.1, C.2.2⟩ ≠
      F q.1.2.2
        ⟨C.1, C.2.1.trans (Finset.mem_filter.mp q.2).2.2, C.2.2⟩)
    (z : claim82RelativeVectorTargetFiber q)
    (hEvent :
      claim82RelativeVectorTargetCollisionEvent F hj
        ((claim82_relativeVectorTargetSigma_equiv
          (m := m) (ell := ell) (t := t) (r := r) (j := j)).symm ⟨q, z⟩)) :
    q.1.1.1 \ (z.1 : claim82Carrier m (t - r)).1 ⊆ C.1 := by
  let U : claim82Carrier m (t - r) := z.1
  have hUsub : U.1 ⊆ q.1.1.1 := z.2
  have hTcard : q.1.1.1.card = t - r + j :=
    (Finset.mem_powersetCard.mp q.1.1.2).2
  have hUcard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  have hdiffcard : (q.1.1.1 \ U.1).card = j := by
    rw [Finset.card_sdiff_of_subset hUsub, hTcard, hUcard]
    omega
  by_cases hj0 : j = 0
  · have hdiff : q.1.1.1 \ U.1 = ∅ :=
      Finset.card_eq_zero.mp (by simpa [hj0] using hdiffcard)
    simp [U, hdiff]
  · let e := claim82_relativeVectorTargetSigma_equiv
      (m := m) (ell := ell) (t := t) (r := r) (j := j)
    let S1 : claim82RelativeExtension (ell := ell) U :=
      ⟨q.1.2.1, hUsub.trans (Finset.mem_filter.mp q.2).2.1⟩
    let S2 : claim82RelativeExtension (ell := ell) U :=
      ⟨q.1.2.2, hUsub.trans (Finset.mem_filter.mp q.2).2.2⟩
    let y0 : claim82RelativeVectorPairTargetSigma
        (m := m) (ell := ell) (t := t) (r := r) (j := j) :=
      ⟨⟨q.1.1, (U, (q.1.2.1, q.1.2.2))⟩,
        ⟨hUsub, (Finset.mem_filter.mp q.2).2.1,
          (Finset.mem_filter.mp q.2).2.2⟩⟩
    have hy0 : e y0 = ⟨q, z⟩ := by
      apply Sigma.ext rfl
      apply heq_of_eq
      apply Subtype.ext
      rfl
    have hy : e.symm ⟨q, z⟩ = y0 := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact hy0
    have hEvent0 : claim82RelativeVectorTargetCollisionEvent F hj y0 := by
      rw [← hy]
      exact hEvent
    change (∃ L : claim82RelativeAddedOutside (j := j) U,
      ∃ hL1 : L.1 ⊆ S1.1,
        ∃ hL2 : L.1 ⊆ S2.1,
          q.1.1.1 = U.1 ∪ L.1 ∧
          claim82RelativeVectorPreviousExcellent (j := j) F U S1 ∧
          claim82RelativeVectorPreviousExcellent (j := j) F U S2 ∧
          (fun D : claim82RelativeVectorLevelInside U
              (claim82RelativeVectorExactLevel U hj L) =>
            claim82RelativeVectorValueAt F U
              (claim82RelativeVectorExactLevel U hj L) D S1 hL1) ≠
          (fun D : claim82RelativeVectorLevelInside U
              (claim82RelativeVectorExactLevel U hj L) =>
            claim82RelativeVectorValueAt F U
              (claim82RelativeVectorExactLevel U hj L) D S2 hL2)) at hEvent0
    rcases hEvent0 with ⟨L, hL1, hL2, hT, hPrev1, hPrev2, _hneq⟩
    have hdisj : Disjoint U.1 L.1 := by
      refine Finset.disjoint_left.2 ?_
      intro x hxU hxL
      exact (Finset.mem_sdiff.mp (L.2.1 hxL)).2 hxU
    have hLcan : q.1.1.1 \ U.1 = L.1 := by
      calc
        q.1.1.1 \ U.1 = (U.1 ∪ L.1) \ U.1 :=
          congrArg (fun W : Finset (Fin m) => W \ U.1) hT
        _ = L.1 := Finset.union_sdiff_cancel_left hdisj
    intro x hx
    have hxL : x ∈ L.1 := by
      have hx' : x ∈ q.1.1.1 \ U.1 := by simpa [U] using hx
      rw [hLcan] at hx'
      exact hx'
    by_contra hxC
    let A : Finset (Fin m) := C.1 \ U.1
    let qA : ℕ := A.card
    have hAsub : A ⊆ q.1.1.1 \ U.1 := by
      intro y hyA
      exact Finset.mem_sdiff.mpr
        ⟨C.2.1 (Finset.mem_sdiff.mp hyA).1,
          (Finset.mem_sdiff.mp hyA).2⟩
    have hAcard_lt : qA < j := by
      have hAstr : A ⊂ q.1.1.1 \ U.1 := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · exact hAsub
        · intro hEq
          apply hxC
          have hxTarget : x ∈ q.1.1.1 \ U.1 := by
            rw [hLcan]
            exact hxL
          have hxA : x ∈ A := hEq ▸ hxTarget
          exact (Finset.mem_sdiff.mp hxA).1
      have hcard := Finset.card_lt_card hAstr
      simpa [qA, hdiffcard] using hcard
    have hA_le_r : qA ≤ r := by
      dsimp [qA, A]
      calc
        (C.1 \ U.1).card ≤ C.1.card :=
          Finset.card_le_card (Finset.sdiff_subset)
        _ = r := C.2.2
    have hAout : A ⊆ (Finset.univ : Finset (Fin m)) \ U.1 := by
      intro y hyA
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hyA).2⟩
    have hqA_le : qA ≤ j - 1 := by omega
    let Lprev : claim82RelativeVectorLevel (j := j - 1) U :=
      ⟨⟨qA, ⟨hqA_le, hA_le_r⟩⟩, ⟨A, ⟨hAout, rfl⟩⟩⟩
    let Dset : Finset (Fin m) := C.1 ∩ U.1
    have hDcard : Dset.card = r - qA := by
      have hsum := Finset.card_sdiff_add_card_inter C.1 U.1
      have hsum' : (C.1 \ U.1).card + (C.1 ∩ U.1).card = r :=
        hsum.trans C.2.2
      dsimp [A, qA, Dset]
      omega
    let Dprev : claim82RelativeVectorLevelInside U Lprev :=
      ⟨Dset, ⟨Finset.inter_subset_right, hDcard⟩⟩
    have hAL : A ⊆ L.1 := by
      intro y hyA
      have hyT : y ∈ q.1.1.1 := C.2.1 (Finset.mem_sdiff.mp hyA).1
      rw [hT] at hyT
      rcases Finset.mem_union.mp hyT with hyU | hyL
      · exact ((Finset.mem_sdiff.mp hyA).2 hyU).elim
      · exact hyL
    have hLS1 : Lprev.2.1 ⊆ S1.1 := hAL.trans hL1
    have hLS2 : Lprev.2.1 ⊆ S2.1 := hAL.trans hL2
    have hExcellent1 :
        (claim82RelativeVectorStateFamily F U (j - 1)).excellent
          (j - 1) (le_refl (j - 1)) S1 :=
      hPrev1.resolve_left hj0
    have hExcellent2 :
        (claim82RelativeVectorStateFamily F U (j - 1)).excellent
          (j - 1) (le_refl (j - 1)) S2 :=
      hPrev2.resolve_left hj0
    have hAgree1 := claim82_relativeVectorStateFamily_excellent_agrees
      F U S1 hExcellent1 Lprev hLS1
    have hAgree2 := claim82_relativeVectorStateFamily_excellent_agrees
      F U S2 hExcellent2 Lprev hLS2
    have hCset : C.1 = Dset ∪ A := by
      ext y
      by_cases hyC : y ∈ C.1 <;> by_cases hyU : y ∈ U.1 <;>
        simp [hyC, hyU, Dset, A]
    have hEq :
        F S1.1
            ⟨C.1, C.2.1.trans (Finset.mem_filter.mp q.2).2.1, C.2.2⟩ =
          F S2.1
            ⟨C.1, C.2.1.trans (Finset.mem_filter.mp q.2).2.2, C.2.2⟩ := by
      calc
        F S1.1
              ⟨C.1, C.2.1.trans (Finset.mem_filter.mp q.2).2.1, C.2.2⟩ =
            claim82RelativeVectorValueAt F U Lprev Dprev S1 hLS1 := by
              simp only [claim82RelativeVectorValueAt,
                claim82RelativeVectorLiftSupport]
              congr 2
        _ = (claim82RelativeVectorStateFamily F U (j - 1)).value Lprev Dprev :=
          congrFun hAgree1 Dprev
        _ = claim82RelativeVectorValueAt F U Lprev Dprev S2 hLS2 :=
          (congrFun hAgree2 Dprev).symm
        _ = F S2.1
              ⟨C.1, C.2.1.trans (Finset.mem_filter.mp q.2).2.2, C.2.2⟩ := by
              simp only [claim82RelativeVectorValueAt,
                claim82RelativeVectorLiftSupport]
              congr 2
              exact hCset.symm
    exact hC (by simpa [S1, S2] using hEq)

/-- The target collision probability is bounded by disagreement after exposing
the uniform `U ⊆ T` fiber. -/
lemma claim82_relativeVectorTargetCollisionEvent_eventProb_le_exactDisagreement
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r)
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m) :
    Probability.eventProb
        (fun z : claim82RelativeVectorPairTargetSigma
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
          claim82RelativeVectorTargetCollisionEvent F hj z) ≤
      Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
        claim82ExactDisagreement F q) := by
  classical
  let e := claim82_relativeVectorTargetSigma_equiv
    (m := m) (ell := ell) (t := t) (r := r) (j := j)
  have hkell : t - r + j ≤ ell := by omega
  have hQcard : 0 < Fintype.card
      (claim82AgreementSample m ell (t - r + j)) := by
    rw [claim82_agreementSample_card hkell]
    apply Nat.mul_pos
    · exact Nat.choose_pos (by omega)
    · exact pow_pos (Nat.choose_pos (by omega)) 2
  let : Nonempty (claim82AgreementSample m ell (t - r + j)) := by
    rw [← Fintype.card_pos_iff]
    exact hQcard
  have hFiberPos : 0 < Nat.choose (t - r + j) (t - r) :=
    Nat.choose_pos (by omega)
  have hpush :
      Probability.eventProb
          (fun z : claim82RelativeVectorPairTargetSigma
            (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
            claim82RelativeVectorTargetCollisionEvent F hj z) =
        Probability.eventProb
          (fun z : (Σ q : claim82AgreementSample m ell (t - r + j),
            claim82RelativeVectorTargetFiber q) =>
            claim82RelativeVectorTargetCollisionEvent F hj (e.symm z)) := by
    apply Probability.eventProb_equiv e
    intro z
    rw [e.symm_apply_apply]
  have hSigma :=
    Probability.avg_sigma_eq_avg_avg_of_card_eq
      (fiberCard := Nat.choose (t - r + j) (t - r))
      (fun q => claim82_relativeVectorTargetFiber_card q) hFiberPos
      (fun q z =>
        if claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩) then
          (1 : ℝ) else 0)
  let targetSample :
      claim82RelativeVectorPairTargetSigma
        (m := m) (ell := ell) (t := t) (r := r) (j := j) →
        claim82AgreementSample m ell (t - r + j) :=
    fun y =>
      ⟨(y.1.1, (y.1.2.2.1, y.1.2.2.2)), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact ⟨y.2.2.1, y.2.2.2⟩⟩
  have hinner : ∀ q : claim82AgreementSample m ell (t - r + j),
      Probability.eventProb
          (fun z : claim82RelativeVectorTargetFiber q =>
            claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩)) ≤
        if claim82ExactDisagreement F q then (1 : ℝ) else 0 := by
    intro q
    by_cases hq : claim82ExactDisagreement F q
    · have hcard : 0 < Fintype.card
          (claim82RelativeVectorTargetFiber q) := by
        rw [claim82_relativeVectorTargetFiber_card]
        exact hFiberPos
      let : Nonempty (claim82RelativeVectorTargetFiber q) := by
        rw [← Fintype.card_pos_iff]
        exact hcard
      have hle := Probability.eventProb_mono (Ω :=
        claim82RelativeVectorTargetFiber q)
        (E := fun z =>
          claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩))
        (F := fun _ => True) (fun _ _ => trivial)
      have htrue :
          Probability.eventProb
              (fun _ : claim82RelativeVectorTargetFiber q => True) = 1 := by
        rw [Probability.eventProb_const]
        simp [Probability.propIndicator]
      simpa [hq, htrue] using hle
    · have hfalse : ∀ z : claim82RelativeVectorTargetFiber q,
          ¬ claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩) := by
        intro z hz
        have hy := claim82_relativeVectorTargetCollisionEvent_implies_exactDisagreement
          F hj (e.symm ⟨q, z⟩) hz
        have hyEq : e (e.symm ⟨q, z⟩) = ⟨q, z⟩ :=
          e.apply_symm_apply ⟨q, z⟩
        have hqEq : targetSample (e.symm ⟨q, z⟩) = q := by
          change (e (e.symm ⟨q, z⟩)).1 = q
          exact congrArg Sigma.fst hyEq
        have hy' : claim82ExactDisagreement F
            (targetSample (e.symm ⟨q, z⟩)) := by
          simpa [targetSample] using hy
        rw [hqEq] at hy'
        exact hq hy'
      have hzero :
          Probability.eventProb
              (fun z : claim82RelativeVectorTargetFiber q =>
                claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩)) =
            0 := by
        have hfun :
            (fun z : claim82RelativeVectorTargetFiber q =>
              claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩)) =
            (fun _ => False) := by
          funext z
          simp [hfalse z]
        rw [hfun, Probability.eventProb_false]
      simp [hq, hzero]
  calc
    Probability.eventProb
          (fun z : claim82RelativeVectorPairTargetSigma
            (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
            claim82RelativeVectorTargetCollisionEvent F hj z) =
        Probability.avg (fun z : (Σ q : claim82AgreementSample m ell (t - r + j),
            claim82RelativeVectorTargetFiber q) =>
          if claim82RelativeVectorTargetCollisionEvent F hj (e.symm z) then
            (1 : ℝ) else 0) := by
      simpa [Probability.eventProb] using hpush
    _ = Probability.avg (fun q : claim82AgreementSample m ell (t - r + j) =>
          Probability.avg (fun z : claim82RelativeVectorTargetFiber q =>
            if claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩) then
              (1 : ℝ) else 0)) := hSigma
    _ ≤ Probability.avg (fun q : claim82AgreementSample m ell (t - r + j) =>
          if claim82ExactDisagreement F q then (1 : ℝ) else 0) := by
      exact Probability.avg_le_avg hinner
    _ = Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
          claim82ExactDisagreement F q) := by
      rfl

/-- For a fixed exact disagreement support `C ⊆ T`, the target fiber choices
whose canonical outside set `T \ U` lies in `C` are counted by `choose r j`.
This is the finite fiber factor retained in the paper's Claim 4.4 bound. -/
lemma claim82_relativeVectorTargetFiber_outside_subset_card
    {m ell t r j : ℕ}
    (q : claim82AgreementSample m ell (t - r + j))
    (C : claim82ExactSupport m r q.1.1.1) :
    Fintype.card {z : claim82RelativeVectorTargetFiber q //
      q.1.1.1 \ (z.1 : claim82Carrier m (t - r)).1 ⊆ C.1} = Nat.choose r j := by
  classical
  let outside : claim82RelativeVectorTargetFiber q → Finset (Fin m) :=
    fun z => q.1.1.1 \ (((z.1 : claim82Carrier m (t - r)).1))
  let E : Type := {z : claim82RelativeVectorTargetFiber q // outside z ⊆ C.1}
  let raw : Finset (Finset (Fin m)) := C.1.powersetCard j
  let : Fintype raw := Fintype.subtype raw (fun x => by simp)
  have hTcard : q.1.1.1.card = t - r + j :=
    (Finset.mem_powersetCard.mp q.1.1.2).2
  let f : E → raw := fun z =>
    ⟨outside z.1, Finset.mem_powersetCard.mpr ⟨z.2, by
      have hUcard :
          (((z.1 : claim82RelativeVectorTargetFiber q).1 :
            claim82Carrier m (t - r)).1).card = t - r :=
        (Finset.mem_powersetCard.mp
          (((z.1 : claim82RelativeVectorTargetFiber q).1 :
            claim82Carrier m (t - r)).2)).2
      change (q.1.1.1 \ (((z.1 : claim82RelativeVectorTargetFiber q).1 :
        claim82Carrier m (t - r)).1)).card = j
      rw [Finset.card_sdiff_of_subset z.1.2, hTcard, hUcard]
      omega⟩⟩
  let g : raw → E := fun L => by
    have hTL : L.1 ⊆ q.1.1.1 := by
      exact (Finset.mem_powersetCard.mp L.2).1.trans C.2.1
    have hLcard : L.1.card = j :=
      (Finset.mem_powersetCard.mp L.2).2
    have hUcard : (q.1.1.1 \ L.1).card = t - r := by
      rw [Finset.card_sdiff_of_subset hTL, hTcard, hLcard]
      omega
    let Uset : Finset (Fin m) := q.1.1.1 \ L.1
    have hUcard' : Uset.card = t - r := by simpa [Uset] using hUcard
    let U : claim82Carrier m (t - r) :=
      ⟨Uset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUcard'⟩⟩
    have hUsub : U.1 ⊆ q.1.1.1 := by
      dsimp [U]
      exact Finset.sdiff_subset
    refine ⟨⟨U, hUsub⟩, ?_⟩
    change q.1.1.1 \ Uset ⊆ C.1
    intro x hx
    have hxT : x ∈ q.1.1.1 := (Finset.mem_sdiff.mp hx).1
    have hxnotU : x ∉ Uset := (Finset.mem_sdiff.mp hx).2
    have hxL : x ∈ L.1 := by
      by_contra hxL
      apply hxnotU
      exact Finset.mem_sdiff.mpr ⟨hxT, hxL⟩
    exact (Finset.mem_powersetCard.mp L.2).1 hxL
  have hleft : Function.LeftInverse g f := by
    intro z
    let zTarget : claim82RelativeVectorTargetFiber q := z.1
    let zCarrier : claim82Carrier m (t - r) := zTarget.1
    have hdiff : q.1.1.1 \ (q.1.1.1 \ zCarrier.1) = zCarrier.1 := by
      ext x
      by_cases hxT : x ∈ q.1.1.1
      · by_cases hxU : x ∈ zCarrier.1
        · simp [hxT, hxU]
        · simp [hxT, hxU]
      · by_cases hxU : x ∈ zCarrier.1
        · exfalso
          exact hxT (zTarget.2 hxU)
        · simp [hxT, hxU]
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simp [f, g, outside, zTarget, zCarrier, hdiff]
  have hright : Function.RightInverse g f := by
    intro L
    have hTL : L.1 ⊆ q.1.1.1 := by
      exact (Finset.mem_powersetCard.mp L.2).1.trans C.2.1
    have hdiff : q.1.1.1 \ (q.1.1.1 \ L.1) = L.1 := by
      ext x
      by_cases hxT : x ∈ q.1.1.1 <;>
        by_cases hxL : x ∈ L.1 <;>
        simp [hxL, hTL]
    apply Subtype.ext
    simp [f, g, outside, hdiff]
  let e : E ≃ raw := Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
  change Fintype.card E = Nat.choose r j
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
  simp [C.2.2]

/-- The common-extension probability is the ratio of the two exact carrier
counts used in the aggregate normalization. -/
lemma claim82_relativeExtension_eventProb_eq_ratio
    {m ell t r j : ℕ}
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeAddedOutside (j := j) U)
    (hj : j ≤ r) (hrt : r ≤ t) (htell : t < ell) :
    Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
      L.1 ⊆ S.1) =
      (Nat.choose (m - (t - r) - j) (ell - (t - r) - j) : ℝ) /
        Nat.choose (m - (t - r)) (ell - (t - r)) := by
  classical
  have hUcard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  have hLcard : L.1.card = j := L.2.2
  have hdisj : Disjoint U.1 L.1 := by
    refine Finset.disjoint_left.2 ?_
    intro x hxU hxL
    exact (Finset.mem_sdiff.mp (L.2.1 hxL)).2 hxU
  have hTcard : (U.1 ∪ L.1).card = t - r + j := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard, hLcard]
  have hA : (U.1 ∪ L.1).card ≤ ell := by
    calc
      (U.1 ∪ L.1).card = t - r + j := hTcard
      _ ≤ ell := by omega
  let e : {S : claim82RelativeExtension (ell := ell) U // L.1 ⊆ S.1} ≃
      {S : claim82Carrier m ell // U.1 ∪ L.1 ⊆ S.1} :=
    { toFun := fun S => ⟨S.1.1, Finset.union_subset S.1.2 S.2⟩
      invFun := fun S => ⟨⟨S.1, Finset.subset_union_left.trans S.2⟩,
        Finset.subset_union_right.trans S.2⟩
      left_inv := by intro S; rfl
      right_inv := by intro S; rfl }
  have hfiber :
      Fintype.card {S : claim82RelativeExtension (ell := ell) U // L.1 ⊆ S.1} =
        Nat.choose (m - (t - r + j)) (ell - (t - r + j)) := by
    rw [Fintype.card_congr e]
    simpa [hTcard] using
      claim82_carrierContaining_subtype_card (U.1 ∪ L.1) hA
  have hbase :
      Fintype.card (claim82RelativeExtension (ell := ell) U) =
        Nat.choose (m - (t - r)) (ell - (t - r)) := by
    simpa [hUcard] using
      claim82_carrierContaining_subtype_card U.1 (by omega)
  have hsub1 : m - (t - r + j) = m - (t - r) - j := by omega
  have hsub2 : ell - (t - r + j) = ell - (t - r) - j := by omega
  rw [Probability.eventProb_eq_filter_card_div, ← Fintype.card_subtype,
    hfiber, hbase, hsub1, hsub2]

/-- The exact `r`-supports `C` whose part `C \ U` outside `U` has size `j`. -/
abbrev claim82RelativeExactWitness
    {m t r j : ℕ} (U : claim82Carrier m (t - r)) : Type :=
  {C : claim82GlobalExactSupport m r //
    (claim82OutsideSupport U.1 C).card = j}

noncomputable instance claim82RelativeExactWitness.instFintype
    {m t r j : ℕ} (U : claim82Carrier m (t - r)) :
    Fintype (claim82RelativeExactWitness (j := j) U) := by
  classical
  letI : Fintype (Finset (Fin m)) := Fintype.ofFinite _
  letI : Finite (claim82GlobalExactSupport m r) :=
    Finite.of_injective (fun C => C.1) Subtype.val_injective
  letI : Fintype (claim82GlobalExactSupport m r) := Fintype.ofFinite _
  letI : Finite (claim82RelativeExactWitness (j := j) U) :=
    Finite.of_injective (fun C => C.1) Subtype.val_injective
  exact Fintype.ofFinite _

lemma claim82_relativeOutside_union
    {m : ℕ} (U D L : Finset (Fin m))
    (hD : D ⊆ U)
    (hL : L ⊆ (Finset.univ : Finset (Fin m)) \ U) :
    (D ∪ L) \ U = L := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_sdiff.mp hx with hxDL
    rcases Finset.mem_union.mp hxDL.1 with hxD | hxL
    · exact False.elim (hxDL.2 (hD hxD))
    · exact hxL
  · intro hxL
    apply Finset.mem_sdiff.mpr
    exact ⟨Finset.mem_union.mpr (Or.inr hxL),
      (Finset.mem_sdiff.mp (hL hxL)).2⟩

lemma claim82_relativeSdiff_sdiff_union
    {m : ℕ} (C U : Finset (Fin m)) :
    (C \ (C \ U)) ∪ (C \ U) = C := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with hxD | hxL
    · exact (Finset.mem_sdiff.mp hxD).1
    · exact (Finset.mem_sdiff.mp hxL).1
  · intro hxC
    apply Finset.mem_union.mpr
    by_cases hxU : x ∈ U
    · left
      apply Finset.mem_sdiff.mpr
      exact ⟨hxC, by
        intro hxL
        exact (Finset.mem_sdiff.mp hxL).2 hxU⟩
    · right
      exact Finset.mem_sdiff.mpr ⟨hxC, hxU⟩

/-- Pairs `(L, D)` of an outside `j`-set and an inside `(r - j)`-subset of `U`. -/
abbrev claim82RelativeWitnessSigma
    {m t r j : ℕ} (U : claim82Carrier m (t - r)) : Type :=
  claim82RelativeAddedOutside (j := j) U ×
    claim82RelativeInsideSupport (j := j) U

/-- The pairs `(L, D)` correspond to the exact witnesses `C = D ∪ L`. -/
noncomputable def claim82_relativeWitness_sigmaEquiv
    {m t r j : ℕ} (hj : j ≤ r) (U : claim82Carrier m (t - r)) :
    claim82RelativeWitnessSigma (t := t) (r := r) (j := j) U ≃
      claim82RelativeExactWitness (j := j) U := by
  classical
  let f : claim82RelativeWitnessSigma (t := t) (r := r) (j := j) U →
      claim82RelativeExactWitness (j := j) U :=
    fun z =>
      let hdisj : Disjoint z.2.1 z.1.1 := by
        refine Finset.disjoint_left.2 ?_
        intro x hxD hxL
        exact (Finset.mem_sdiff.mp (z.1.2.1 hxL)).2 (z.2.2.1 hxD)
      let hcard : (z.2.1 ∪ z.1.1).card = r := by
        rw [Finset.card_union_of_disjoint hdisj, z.2.2.2, z.1.2.2]
        omega
      let C : claim82GlobalExactSupport m r := ⟨z.2.1 ∪ z.1.1, hcard⟩
      have hOut : (claim82OutsideSupport U.1 C).card = j := by
        have hEq : claim82OutsideSupport U.1 C = z.1.1 := by
          change (z.2.1 ∪ z.1.1) \ U.1 = z.1.1
          exact claim82_relativeOutside_union U.1 z.2.1 z.1.1
            z.2.2.1 z.1.2.1
        rw [hEq]
        exact z.1.2.2
      ⟨C, hOut⟩
  let g : claim82RelativeExactWitness (j := j) U →
      claim82RelativeWitnessSigma (t := t) (r := r) (j := j) U :=
    fun C =>
      let L : claim82RelativeAddedOutside (j := j) U :=
        ⟨claim82OutsideSupport U.1 C.1,
          by
            constructor
            · intro x hx
              exact Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
            · exact C.2⟩
      let D : claim82RelativeInsideSupport (j := j) U :=
        ⟨C.1.1 \ claim82OutsideSupport U.1 C.1,
          by
            constructor
            · intro x hx
              by_contra hxU
              have hx' := Finset.mem_sdiff.mp hx
              exact hx'.2 (Finset.mem_sdiff.mpr ⟨hx'.1, hxU⟩)
            · have hLsub : claim82OutsideSupport U.1 C.1 ⊆ C.1.1 :=
                Finset.sdiff_subset
              rw [Finset.card_sdiff_of_subset hLsub]
              rw [C.1.2, C.2]
              ⟩
      ⟨L, D⟩
  have hleft : Function.LeftInverse g f := by
    intro z
    dsimp [f, g]
    have hdisj : Disjoint z.2.1 z.1.1 := by
      refine Finset.disjoint_left.2 ?_
      intro x hxD hxL
      exact (Finset.mem_sdiff.mp (z.1.2.1 hxL)).2
        (z.2.2.1 hxD)
    have hcard : (z.2.1 ∪ z.1.1).card = r := by
      rw [Finset.card_union_of_disjoint hdisj, z.2.2.2, z.1.2.2]
      omega
    have hOutside : claim82OutsideSupport U.1
        (⟨z.2.1 ∪ z.1.1, hcard⟩ : claim82GlobalExactSupport m r) =
        z.1.1 := by
      change (z.2.1 ∪ z.1.1) \ U.1 = z.1.1
      exact claim82_relativeOutside_union U.1 z.2.1 z.1.1
        z.2.2.1 z.1.2.1
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      ext x
      constructor
      · intro hx
        rcases Finset.mem_sdiff.mp hx with hxC
        rcases Finset.mem_union.mp hxC.1 with hxD | hxL
        · exact False.elim ((Finset.mem_sdiff.mp hx).2 (z.2.2.1 hxD))
        · exact hxL
      · intro hx
        apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_union.mpr (Or.inr hx),
          (Finset.mem_sdiff.mp (z.1.2.1 hx)).2⟩
    · apply Subtype.ext
      ext x
      constructor
      · intro hx
        rcases Finset.mem_sdiff.mp hx with hxDL
        rcases Finset.mem_union.mp hxDL.1 with hxD | hxL
        · exact hxD
        · have hxL' : x ∈ claim82OutsideSupport U.1
              (⟨z.2.1 ∪ z.1.1, hcard⟩ : claim82GlobalExactSupport m r) := by
            apply Finset.mem_sdiff.mpr
            exact ⟨Finset.mem_union.mpr (Or.inr hxL),
              (Finset.mem_sdiff.mp (z.1.2.1 hxL)).2⟩
          exact False.elim (hxDL.2 hxL')
      · intro hxD
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_union.mpr (Or.inl hxD), ?_⟩
        intro hxL
        exact (Finset.mem_sdiff.mp hxL).2 (z.2.2.1 hxD)
  have hright : Function.RightInverse g f := by
    intro C
    apply Subtype.ext
    dsimp [f, g]
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxD | hxL
      · exact (Finset.mem_sdiff.mp hxD).1
      · exact (Finset.mem_sdiff.mp hxL).1
    · intro hxC
      apply Finset.mem_union.mpr
      by_cases hxU : x ∈ U.1
      · left
        exact Finset.mem_sdiff.mpr ⟨hxC, by
            intro hxL
            exact (Finset.mem_sdiff.mp hxL).2 hxU⟩
      · right
        exact Finset.mem_sdiff.mpr ⟨hxC, hxU⟩
  exact Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

lemma claim82_relativeAddedOutside_card
    {m t r j : ℕ} (U : claim82Carrier m (t - r)) :
    Fintype.card (claim82RelativeAddedOutside (j := j) U) =
      Nat.choose (m - (t - r)) j := by
  classical
  let raw : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)) \ U.1).powersetCard j
  let : Fintype raw := Fintype.subtype raw (fun L => by simp)
  let f : claim82RelativeAddedOutside (j := j) U → raw :=
    fun L => ⟨L.1, Finset.mem_powersetCard.mpr ⟨L.2.1, L.2.2⟩⟩
  let g : raw → claim82RelativeAddedOutside (j := j) U :=
    fun L => ⟨L.1, Finset.mem_powersetCard.mp L.2⟩
  have hleft : Function.LeftInverse g f := by
    intro L
    apply Subtype.ext
    rfl
  have hright : Function.RightInverse g f := by
    intro L
    apply Subtype.ext
    rfl
  have he : claim82RelativeAddedOutside (j := j) U ≃ raw :=
    Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
  rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_powersetCard]
  have hUcard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, hUcard]

/-- The outside-set and common-extension fiber counts satisfy the paper's
double-counting identity. -/
lemma claim82_relativeFiber_count_identity
    {m ell t r j : ℕ}
    (hj : j ≤ r) (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m) :
    Nat.choose (m - (t - r)) (ell - (t - r)) *
        Nat.choose (ell - (t - r)) j =
      Nat.choose (m - (t - r)) j *
        Nat.choose (m - (t - r) - j) (ell - (t - r) - j) := by
  have hjell : j ≤ ell - (t - r) := by omega
  have hrell : ell - (t - r) ≤ m - (t - r) := by omega
  have h := ForMathlib.choose_mul_choose_eq
    (n := m - (t - r)) (r := ell - (t - r)) (J := j)
    hjell hrell
  simpa [Nat.mul_comm] using h.symm

/-- The ordinary outside-set representative has the same dependent vector
level as any exact-level index carrying it. -/
lemma claim82_relativeVectorExactLevelIndex_canonical
    {m t r j : ℕ} (hj : j ≤ r)
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeVectorExactLevelIndex (j := j) U) :
    claim82RelativeVectorExactLevel U hj
        ((claim82_relativeVectorExactLevelIndex_equiv hj U) L) = L.1 := by
  rcases L with ⟨⟨q, Lraw⟩, hq⟩
  rcases q with ⟨q, hqBounds⟩
  have hqValue : q = j := hq
  subst q
  rfl

/-- The pair of extensions in a fixed outside fiber has the square of the
common-extension count. -/
lemma claim82_relativeVectorPairSourceFiber_card
    {m ell t r j : ℕ}
    (U : claim82Carrier m (t - r))
    (L : claim82RelativeAddedOutside (j := j) U)
    (hj : j ≤ r) (hrt : r ≤ t) (htell : t < ell) :
    Fintype.card
      (claim82RelativeVectorPairSourceFiber
        (ell := ell) (j := j) U L) =
      Nat.choose (m - (t - r) - j) (ell - (t - r) - j) ^ 2 := by
  classical
  have hUcard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  have hLcard : L.1.card = j := L.2.2
  have hdisj : Disjoint U.1 L.1 := by
    refine Finset.disjoint_left.2 ?_
    intro x hxU hxL
    exact (Finset.mem_sdiff.mp (L.2.1 hxL)).2 hxU
  have hTcard : (U.1 ∪ L.1).card = t - r + j := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard, hLcard]
  have hA : (U.1 ∪ L.1).card ≤ ell := by
    calc
      (U.1 ∪ L.1).card = t - r + j := hTcard
      _ ≤ ell := by omega
  let e : {S : claim82RelativeExtension (ell := ell) U // L.1 ⊆ S.1} ≃
      {S : claim82Carrier m ell // U.1 ∪ L.1 ⊆ S.1} :=
    { toFun := fun S => ⟨S.1.1, Finset.union_subset S.1.2 S.2⟩
      invFun := fun S => ⟨⟨S.1, Finset.subset_union_left.trans S.2⟩,
        Finset.subset_union_right.trans S.2⟩
      left_inv := by intro S; rfl
      right_inv := by intro S; rfl }
  have hsingle :
      Fintype.card {S : claim82RelativeExtension (ell := ell) U // L.1 ⊆ S.1} =
        Nat.choose (m - (t - r) - j) (ell - (t - r) - j) := by
    rw [Fintype.card_congr e]
    simpa [hTcard, Nat.sub_sub] using
      claim82_carrierContaining_subtype_card (U.1 ∪ L.1) hA
  rw [Fintype.card_prod, hsingle]
  ring

/-- The nested source fiber has the product cardinality needed for the
paper's successive uniform averages over `L` and the two extensions. -/
lemma claim82_relativeVectorPairSourceNested_fiber_card
    {m ell t r j : ℕ}
    (hj : j ≤ r) (hrt : r ≤ t) (htell : t < ell)
    (U : claim82Carrier m (t - r)) :
    Fintype.card
        (Σ L : claim82RelativeAddedOutside (j := j) U,
          claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L) =
      Nat.choose (m - (t - r)) j *
        Nat.choose (m - (t - r) - j) (ell - (t - r) - j) ^ 2 := by
  rw [Fintype.card_sigma]
  simp_rw [claim82_relativeVectorPairSourceFiber_card U _ hj hrt htell]
  rw [Finset.sum_const]
  change Fintype.card (claim82RelativeAddedOutside (j := j) U) •
      (Nat.choose (m - (t - r) - j) (ell - (t - r) - j) ^ 2) =
    Nat.choose (m - (t - r)) j *
      Nat.choose (m - (t - r) - j) (ell - (t - r) - j) ^ 2
  rw [claim82_relativeAddedOutside_card U]
  simp

/-- The source collision probability is the successive uniform average over
the retained carrier, outside set, and pair of extensions. -/
lemma claim82_relativeVectorSourceCollision_eventProb_eq_nested_avg
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (hj : j ≤ r) (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m) :
    Probability.eventProb
        (fun z : claim82RelativeVectorPairSourceNested
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
          claim82RelativeVectorSourceCollisionEvent F hj z) =
      Probability.avg (fun U : claim82Carrier m (t - r) =>
        Probability.avg (fun L : claim82RelativeAddedOutside (j := j) U =>
          Probability.avg (fun p :
              claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L =>
            if claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩
            then (1 : ℝ) else 0))) := by
  classical
  have hbaseCard :
      Fintype.card (claim82Carrier m (t - r)) = Nat.choose m (t - r) := by
    rw [Fintype.card_coe]
    simp [claim82Carrier]
  have hbase : Nonempty (claim82Carrier m (t - r)) := by
    rw [← Fintype.card_pos_iff, hbaseCard]
    exact Nat.choose_pos (by omega)
  let : Nonempty (claim82Carrier m (t - r)) := hbase
  let K := Nat.choose (m - (t - r)) j
  let A := Nat.choose (m - (t - r) - j) (ell - (t - r) - j)
  have hK : 0 < K := by
    dsimp [K]
    exact Nat.choose_pos (by omega)
  have hA : 0 < A := by
    dsimp [A]
    exact Nat.choose_pos (by omega)
  have hFiber : 0 < K * A ^ 2 := Nat.mul_pos hK (pow_pos hA 2)
  have hOuterCard : ∀ U : claim82Carrier m (t - r),
      Fintype.card
          (Σ L : claim82RelativeAddedOutside (j := j) U,
            claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L) =
        K * A ^ 2 := by
    intro U
    simpa [K, A] using
      claim82_relativeVectorPairSourceNested_fiber_card hj hrt htell U
  have hOuter := Probability.avg_sigma_eq_avg_avg_of_card_eq
    (K * A ^ 2) hOuterCard hFiber
    (fun U z =>
      if claim82RelativeVectorSourceCollisionEvent F hj ⟨U, z.1, z.2⟩
      then (1 : ℝ) else 0)
  have hInner : ∀ U : claim82Carrier m (t - r),
      Probability.avg (fun z :
          Σ L : claim82RelativeAddedOutside (j := j) U,
            claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L =>
        if claim82RelativeVectorSourceCollisionEvent F hj ⟨U, z.1, z.2⟩
        then (1 : ℝ) else 0) =
      Probability.avg (fun L : claim82RelativeAddedOutside (j := j) U =>
        Probability.avg (fun p :
            claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L =>
          if claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩
          then (1 : ℝ) else 0)) := by
    intro U
    have hLCard :
        Fintype.card (claim82RelativeAddedOutside (j := j) U) =
          Nat.choose (m - (t - r)) j :=
      claim82_relativeAddedOutside_card U
    have hL : Nonempty (claim82RelativeAddedOutside (j := j) U) := by
      rw [← Fintype.card_pos_iff, hLCard]
      exact hK
    let : Nonempty (claim82RelativeAddedOutside (j := j) U) := hL
    have hInnerCard : ∀ L : claim82RelativeAddedOutside (j := j) U,
        Fintype.card
            (claim82RelativeVectorPairSourceFiber
              (ell := ell) (j := j) U L) = A ^ 2 := by
      intro L
      simpa [A] using
        claim82_relativeVectorPairSourceFiber_card U L hj hrt htell
    have hInnerPos : 0 < A ^ 2 := pow_pos hA 2
    have h := Probability.avg_sigma_eq_avg_avg_of_card_eq
      (A ^ 2) hInnerCard hInnerPos
      (fun L p =>
        if claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩
        then (1 : ℝ) else 0)
    simpa using h
  change Probability.avg (fun z :
      claim82RelativeVectorPairSourceNested
        (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
      if claim82RelativeVectorSourceCollisionEvent F hj z
      then (1 : ℝ) else 0) = _
  rw [hOuter]
  simp_rw [hInner]

/-- The exact vector-level index sum is the same sum over ordinary outside
`j`-sets, with the complete source collision event retained. -/
lemma claim82_relativeVector_collision_sum_reindex
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r)) (hj : j ≤ r) :
    (∑ Lidx : claim82RelativeVectorExactLevelIndex (j := j) U,
      2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
        Lidx.1.2.1 ⊆ S.1) *
      Probability.eventProb (fun p :
          ({S : claim82RelativeExtension (ell := ell) U //
              Lidx.1.2.1 ⊆ S.1.1} ×
            {S : claim82RelativeExtension (ell := ell) U //
              Lidx.1.2.1 ⊆ S.1.1}) =>
        claim82RelativeVectorPreviousExcellent (j := j) F U p.1.1 ∧
        claim82RelativeVectorPreviousExcellent (j := j) F U p.2.1 ∧
        (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
          claim82RelativeVectorValueAt F U Lidx.1 D p.1.1 p.1.2) ≠
        (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
          claim82RelativeVectorValueAt F U Lidx.1 D p.2.1 p.2.2))) =
    (Finset.univ.sum (fun Lraw : claim82RelativeAddedOutside (j := j) U =>
      2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
          Lraw.1 ⊆ S.1) *
        Probability.eventProb (fun p :
            (claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U Lraw) =>
          claim82RelativeVectorSourceCollisionEvent F hj ⟨U, Lraw, p⟩))) := by
  classical
  let e := claim82_relativeVectorExactLevelIndex_equiv hj U
  have hL : ∀ Lidx : claim82RelativeVectorExactLevelIndex (j := j) U,
      (e Lidx).1 = Lidx.1.2.1 := by
    intro Lidx
    rcases Lidx with ⟨⟨q, Lraw⟩, hq⟩
    rcases q with ⟨q, hqBounds⟩
    have hqValue : q = j := hq
    subst q
    rfl
  have hterm : ∀ Lidx : claim82RelativeVectorExactLevelIndex (j := j) U,
      2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
          Lidx.1.2.1 ⊆ S.1) *
        Probability.eventProb (fun p :
            ({S : claim82RelativeExtension (ell := ell) U //
                Lidx.1.2.1 ⊆ S.1.1} ×
              {S : claim82RelativeExtension (ell := ell) U //
                Lidx.1.2.1 ⊆ S.1.1}) =>
          claim82RelativeVectorPreviousExcellent (j := j) F U p.1.1 ∧
          claim82RelativeVectorPreviousExcellent (j := j) F U p.2.1 ∧
          (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
            claim82RelativeVectorValueAt F U Lidx.1 D p.1.1 p.1.2) ≠
          (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
            claim82RelativeVectorValueAt F U Lidx.1 D p.2.1 p.2.2)) =
      2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
          (e Lidx).1 ⊆ S.1) *
        Probability.eventProb (fun p :
            (claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U (e Lidx)) =>
          claim82RelativeVectorSourceCollisionEvent F hj ⟨U, e Lidx, p⟩) := by
    intro Lidx
    have hExt : Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            Lidx.1.2.1 ⊆ S.1) =
        Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
          (e Lidx).1 ⊆ S.1) := by
      apply congrArg Probability.eventProb
      funext S
      rw [hL Lidx]
    have hidx :=
      claim82_relativeVectorExactIndex_collision_eventProb_eq_source F U hj Lidx
    change Probability.eventProb (fun p :
          ({S : claim82RelativeExtension (ell := ell) U //
              Lidx.1.2.1 ⊆ S.1.1} ×
            {S : claim82RelativeExtension (ell := ell) U //
              Lidx.1.2.1 ⊆ S.1.1}) =>
        claim82RelativeVectorPreviousExcellent (j := j) F U p.1.1 ∧
        claim82RelativeVectorPreviousExcellent (j := j) F U p.2.1 ∧
        (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
          claim82RelativeVectorValueAt F U Lidx.1 D p.1.1 p.1.2) ≠
        (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
          claim82RelativeVectorValueAt F U Lidx.1 D p.2.1 p.2.2)) =
      Probability.eventProb (fun p :
          claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U (e Lidx) =>
        claim82RelativeVectorSourceCollisionEvent F hj ⟨U, e Lidx, p⟩) at hidx
    rw [hExt, hidx]
  let g : claim82RelativeAddedOutside (j := j) U → ℝ := fun Lraw =>
    2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
      Lraw.1 ⊆ S.1) *
    Probability.eventProb (fun p :
        (claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U Lraw) =>
      claim82RelativeVectorSourceCollisionEvent F hj ⟨U, Lraw, p⟩)
  calc
    (∑ Lidx : claim82RelativeVectorExactLevelIndex (j := j) U,
        2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
          Lidx.1.2.1 ⊆ S.1) *
        Probability.eventProb (fun p :
            ({S : claim82RelativeExtension (ell := ell) U //
                Lidx.1.2.1 ⊆ S.1.1} ×
              {S : claim82RelativeExtension (ell := ell) U //
                Lidx.1.2.1 ⊆ S.1.1}) =>
          claim82RelativeVectorPreviousExcellent (j := j) F U p.1.1 ∧
          claim82RelativeVectorPreviousExcellent (j := j) F U p.2.1 ∧
          (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
            claim82RelativeVectorValueAt F U Lidx.1 D p.1.1 p.1.2) ≠
          (fun D : claim82RelativeVectorLevelInside U Lidx.1 =>
            claim82RelativeVectorValueAt F U Lidx.1 D p.2.1 p.2.2))) =
        (∑ Lidx, g (e Lidx)) := by
          apply Finset.sum_congr rfl
          intro Lidx hLidx
          exact hterm Lidx
    _ = (∑ Lraw, g Lraw) := e.sum_comp g

/-- After the exact-index reindex, the extension weight is constant in `L`.
The resulting coefficient is the paper's `choose (ell-(t-r)) j`. -/
lemma claim82_relativeVector_weighted_source_avg
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (hj : j ≤ r) (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m) :
    (∑ L : claim82RelativeAddedOutside (j := j) U,
      2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
        L.1 ⊆ S.1) *
      Probability.eventProb (fun p :
          (claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L) =>
        claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩)) =
      2 * (Nat.choose (ell - (t - r)) j : ℝ) *
        Probability.avg (fun L : claim82RelativeAddedOutside (j := j) U =>
          Probability.eventProb (fun p :
              (claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L) =>
            claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩)) := by
  classical
  let K := Nat.choose (m - (t - r)) j
  let A := Nat.choose (m - (t - r) - j) (ell - (t - r) - j)
  let B := Nat.choose (m - (t - r)) (ell - (t - r))
  let C := Nat.choose (ell - (t - r)) j
  have hK : 0 < K := by
    dsimp [K]
    exact Nat.choose_pos (by omega)
  have hA : 0 < A := by
    dsimp [A]
    exact Nat.choose_pos (by omega)
  have hB : 0 < B := by
    dsimp [B]
    exact Nat.choose_pos (by omega)
  have hCard :
      Fintype.card (claim82RelativeAddedOutside (j := j) U) = K := by
    simpa [K] using claim82_relativeAddedOutside_card U
  have hL : Nonempty (claim82RelativeAddedOutside (j := j) U) := by
    rw [← Fintype.card_pos_iff, hCard]
    exact hK
  let : Nonempty (claim82RelativeAddedOutside (j := j) U) := hL
  let p : claim82RelativeAddedOutside (j := j) U → ℝ := fun L =>
    Probability.eventProb (fun p :
        (claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L) =>
      claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩)
  change (∑ L : claim82RelativeAddedOutside (j := j) U,
      2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
        L.1 ⊆ S.1) * p L) =
    2 * (C : ℝ) * Probability.avg p
  have hExt : ∀ L : claim82RelativeAddedOutside (j := j) U,
      Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
        L.1 ⊆ S.1) = (A : ℝ) / B := by
    intro L
    simpa [A, B] using
      claim82_relativeExtension_eventProb_eq_ratio U L hj hrt htell
  have hsum :
      (∑ L : claim82RelativeAddedOutside (j := j) U,
        2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
          L.1 ⊆ S.1) * p L) =
        2 * ((A : ℝ) / B) * ∑ L : claim82RelativeAddedOutside (j := j) U, p L := by
    calc
      (∑ L : claim82RelativeAddedOutside (j := j) U,
          2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
            L.1 ⊆ S.1) * p L) =
          ∑ L : claim82RelativeAddedOutside (j := j) U,
            2 * ((A : ℝ) / B) * p L := by
              apply Finset.sum_congr rfl
              intro L hL
              rw [hExt L]
      _ = 2 * ((A : ℝ) / B) *
            ∑ L : claim82RelativeAddedOutside (j := j) U, p L := by
              rw [Finset.mul_sum]
  have hsumAvg :
      (∑ L : claim82RelativeAddedOutside (j := j) U, p L) =
        (K : ℝ) * Probability.avg p := by
    unfold Probability.avg
    rw [hCard]
    field_simp
  have hNat : B * C = K * A := by
    dsimp [B, C, K, A]
    exact claim82_relativeFiber_count_identity hj hrt htell hellm
  have hEq : (B : ℝ) * C = (K : ℝ) * A := by
    exact_mod_cast hNat
  have hCoeff : (K : ℝ) * A / B = C := by
    field_simp [ne_of_gt (Nat.cast_pos.mpr hB)]
    exact hEq.symm
  calc
    (∑ L : claim82RelativeAddedOutside (j := j) U,
        2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
          L.1 ⊆ S.1) * p L) =
        2 * ((A : ℝ) / B) * ∑ L : claim82RelativeAddedOutside (j := j) U, p L := hsum
    _ = 2 * ((A : ℝ) / B) * ((K : ℝ) * Probability.avg p) := by
          rw [hsumAvg]
    _ = 2 * ((K : ℝ) * A / B) * Probability.avg p := by
          ring
    _ = 2 * (C : ℝ) * Probability.avg p := by
          rw [hCoeff]

/-- The sharp target estimate retains the `L`-fiber multiplicity.  For a
fixed disagreement witness `C`, the preceding-excellence implication
restricts the canonical outside set to the `choose r j` allowed choices. -/
lemma claim82_relativeVectorTargetCollisionEvent_eventProb_le_sharp
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) (hj : j ≤ r)
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m) :
    Probability.eventProb
        (fun z : claim82RelativeVectorPairTargetSigma
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
          claim82RelativeVectorTargetCollisionEvent F hj z) ≤
      ((Nat.choose r j : ℝ) /
          (Nat.choose (t - r + j) (t - r) : ℝ)) *
        Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
          claim82ExactDisagreement F q) := by
  classical
  let e := claim82_relativeVectorTargetSigma_equiv
    (m := m) (ell := ell) (t := t) (r := r) (j := j)
  let ratio : ℝ :=
    (Nat.choose r j : ℝ) /
      (Nat.choose (t - r + j) (t - r) : ℝ)
  have hkell : t - r + j ≤ ell := by omega
  have hQcard : 0 < Fintype.card
      (claim82AgreementSample m ell (t - r + j)) := by
    rw [claim82_agreementSample_card hkell]
    apply Nat.mul_pos
    · exact Nat.choose_pos (by omega)
    · exact pow_pos (Nat.choose_pos (by omega)) 2
  let : Nonempty (claim82AgreementSample m ell (t - r + j)) := by
    rw [← Fintype.card_pos_iff]
    exact hQcard
  have hFiberPos : 0 < Nat.choose (t - r + j) (t - r) :=
    Nat.choose_pos (by omega)
  have hpush :
      Probability.eventProb
          (fun z : claim82RelativeVectorPairTargetSigma
            (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
            claim82RelativeVectorTargetCollisionEvent F hj z) =
        Probability.eventProb
          (fun z : (Σ q : claim82AgreementSample m ell (t - r + j),
            claim82RelativeVectorTargetFiber q) =>
            claim82RelativeVectorTargetCollisionEvent F hj (e.symm z)) := by
    apply Probability.eventProb_equiv e
    intro z
    rw [e.symm_apply_apply]
  have hSigma :=
    Probability.avg_sigma_eq_avg_avg_of_card_eq
      (fiberCard := Nat.choose (t - r + j) (t - r))
      (fun q => claim82_relativeVectorTargetFiber_card q) hFiberPos
      (fun q z =>
        if claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩) then
          (1 : ℝ) else 0)
  let targetSample :
      claim82RelativeVectorPairTargetSigma
        (m := m) (ell := ell) (t := t) (r := r) (j := j) →
        claim82AgreementSample m ell (t - r + j) :=
    fun y =>
      ⟨(y.1.1, (y.1.2.2.1, y.1.2.2.2)), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact ⟨y.2.2.1, y.2.2.2⟩⟩
  have hinner : ∀ q : claim82AgreementSample m ell (t - r + j),
      Probability.eventProb
          (fun z : claim82RelativeVectorTargetFiber q =>
            claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩)) ≤
        ratio * if claim82ExactDisagreement F q then (1 : ℝ) else 0 := by
    intro q
    by_cases hq : claim82ExactDisagreement F q
    · obtain ⟨C, hC⟩ : ∃ C : claim82ExactSupport m r q.1.1.1,
          F q.1.2.1
              ⟨C.1, C.2.1.trans (Finset.mem_filter.mp q.2).2.1, C.2.2⟩ ≠
            F q.1.2.2
              ⟨C.1, C.2.1.trans (Finset.mem_filter.mp q.2).2.2, C.2.2⟩ := by
        simpa [claim82ExactDisagreement, claim82ExactRestrictionAgree] using hq
      let p : claim82RelativeVectorTargetFiber q → Prop := fun z =>
        q.1.1.1 \ (z.1 : claim82Carrier m (t - r)).1 ⊆ C.1
      have hsub : ∀ z : claim82RelativeVectorTargetFiber q,
          claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩) →
            p z := by
        intro z hz
        simpa [p] using
          claim82_relativeVectorTargetEvent_outside_subset_of_exact_disagreement
            F hj q C hC z hz
      have hle := Probability.eventProb_mono (Ω :=
        claim82RelativeVectorTargetFiber q)
        (E := fun z =>
          claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩))
        (F := p) hsub
      have hcardP : Fintype.card
          {z : claim82RelativeVectorTargetFiber q // p z} = Nat.choose r j := by
        simpa [p] using
          claim82_relativeVectorTargetFiber_outside_subset_card q C
      have hp : Probability.eventProb p = ratio := by
        rw [Probability.eventProb_eq_filter_card_div]
        have hfilter :
            (@Finset.filter (claim82RelativeVectorTargetFiber q) p
              (Classical.decPred p) Finset.univ).card = Nat.choose r j := by
          have hsubcard := Fintype.card_of_subtype (p := p)
            (@Finset.filter (claim82RelativeVectorTargetFiber q) p
              (Classical.decPred p) Finset.univ)
            (fun z => by simp)
          exact hcardP ▸ hsubcard.symm
        rw [hfilter, claim82_relativeVectorTargetFiber_card]
      calc
        Probability.eventProb
              (fun z : claim82RelativeVectorTargetFiber q =>
                claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩)) ≤
            Probability.eventProb p := hle
        _ = ratio := hp
        _ = ratio * if claim82ExactDisagreement F q then (1 : ℝ) else 0 := by
          simp [hq]
    · have hfalse : ∀ z : claim82RelativeVectorTargetFiber q,
          ¬ claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩) := by
        intro z hz
        have hy := claim82_relativeVectorTargetCollisionEvent_implies_exactDisagreement
          F hj (e.symm ⟨q, z⟩) hz
        have hyEq : e (e.symm ⟨q, z⟩) = ⟨q, z⟩ :=
          e.apply_symm_apply ⟨q, z⟩
        have hqEq : targetSample (e.symm ⟨q, z⟩) = q := by
          change (e (e.symm ⟨q, z⟩)).1 = q
          exact congrArg Sigma.fst hyEq
        have hy' : claim82ExactDisagreement F
            (targetSample (e.symm ⟨q, z⟩)) := by
          simpa [targetSample] using hy
        rw [hqEq] at hy'
        exact hq hy'
      have hzero :
          Probability.eventProb
              (fun z : claim82RelativeVectorTargetFiber q =>
                claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩)) =
            0 := by
        have hfun :
            (fun z : claim82RelativeVectorTargetFiber q =>
              claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩)) =
            (fun _ => False) := by
          funext z
          simp [hfalse z]
        rw [hfun, Probability.eventProb_false]
      simp [hq, hzero]
  calc
    Probability.eventProb
          (fun z : claim82RelativeVectorPairTargetSigma
            (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
            claim82RelativeVectorTargetCollisionEvent F hj z) =
        Probability.avg (fun z : (Σ q : claim82AgreementSample m ell (t - r + j),
            claim82RelativeVectorTargetFiber q) =>
          if claim82RelativeVectorTargetCollisionEvent F hj (e.symm z) then
            (1 : ℝ) else 0) := by
      simpa [Probability.eventProb] using hpush
    _ = Probability.avg (fun q : claim82AgreementSample m ell (t - r + j) =>
          Probability.avg (fun z : claim82RelativeVectorTargetFiber q =>
            if claim82RelativeVectorTargetCollisionEvent F hj (e.symm ⟨q, z⟩) then
              (1 : ℝ) else 0)) := hSigma
    _ ≤ Probability.avg (fun q : claim82AgreementSample m ell (t - r + j) =>
          ratio * if claim82ExactDisagreement F q then (1 : ℝ) else 0) := by
      exact Probability.avg_le_avg hinner
    _ = ratio * Probability.avg (fun q : claim82AgreementSample m ell (t - r + j) =>
          if claim82ExactDisagreement F q then (1 : ℝ) else 0) := by
      rw [Probability.avg_mul_left]
    _ = ratio * Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
          claim82ExactDisagreement F q) := by
      rfl
    _ = ((Nat.choose r j : ℝ) /
          (Nat.choose (t - r + j) (t - r) : ℝ)) *
          Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
            claim82ExactDisagreement F q) := by
      rfl

/-- The event that the extension in the relative sample `(U, S)` is `j`-good but not
`j`-excellent for the vector-valued recursion. -/
def claim82RelativeGoodNotExcellent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (p : claim82RelativeSample m ell t r) : Prop :=
  let S : claim82RelativeExtension (ell := ell) p.1.1 :=
    ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩
  let state := claim82RelativeVectorStateFamily F p.1.1 j
  state.good j (le_refl j) S ∧ ¬ state.excellent j (le_refl j) S

/-- The fixed-`U` collision estimate combines with the source reindex to give
the aggregate form of Claim 4.4 before the final downgrade. -/
lemma claim82_relativeGoodNotExcellent_aggregate
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (hj : j ≤ r) (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m) :
    Probability.eventProb
        (fun p : claim82RelativeSample m ell t r =>
          claim82RelativeGoodNotExcellent (j := j) F p) ≤
      2 * (Nat.choose (ell - (t - r)) j : ℝ) *
        ((Nat.choose r j : ℝ) /
          (Nat.choose (t - r + j) (t - r) : ℝ)) *
        Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
          claim82ExactDisagreement F q) := by
  classical
  let C : ℝ := Nat.choose (ell - (t - r)) j
  have hsample := claim82_relativeSample_eventProb_eq_avg_extension
    (hrt := hrt) (htell := htell) (hellm := hellm)
    (E := fun p : claim82RelativeSample m ell t r =>
      claim82RelativeGoodNotExcellent (j := j) F p)
  have hfixed : ∀ U : claim82Carrier m (t - r),
      Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
        (claim82RelativeVectorStateFamily F U j).good j (le_refl j) S ∧
          ¬ (claim82RelativeVectorStateFamily F U j).excellent
            j (le_refl j) S) ≤
        2 * C * Probability.avg (fun L : claim82RelativeAddedOutside (j := j) U =>
          Probability.eventProb (fun p :
              claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L =>
            claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩)) := by
    intro U
    calc
      Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
          (claim82RelativeVectorStateFamily F U j).good j (le_refl j) S ∧
            ¬ (claim82RelativeVectorStateFamily F U j).excellent
              j (le_refl j) S) ≤
          ∑ L : claim82RelativeVectorExactLevelIndex (j := j) U,
            2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
              L.1.2.1 ⊆ S.1) *
            Probability.eventProb (fun p :
                ({S : claim82RelativeExtension (ell := ell) U //
                    L.1.2.1 ⊆ S.1.1} ×
                  {S : claim82RelativeExtension (ell := ell) U //
                    L.1.2.1 ⊆ S.1.1}) =>
              claim82RelativeVectorPreviousExcellent (j := j) F U p.1.1 ∧
              claim82RelativeVectorPreviousExcellent (j := j) F U p.2.1 ∧
              (fun D : claim82RelativeVectorLevelInside U L.1 =>
                claim82RelativeVectorValueAt F U L.1 D p.1.1 p.1.2) ≠
              (fun D : claim82RelativeVectorLevelInside U L.1 =>
                claim82RelativeVectorValueAt F U L.1 D p.2.1 p.2.2)) :=
        claim82_relativeVectorGoodNotExcellent_collision_sum F U hj
      _ = ∑ L : claim82RelativeAddedOutside (j := j) U,
            2 * Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
              L.1 ⊆ S.1) *
            Probability.eventProb (fun p :
                claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L =>
              claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩) :=
        claim82_relativeVector_collision_sum_reindex F U hj
      _ = 2 * (Nat.choose (ell - (t - r)) j : ℝ) *
            Probability.avg (fun L : claim82RelativeAddedOutside (j := j) U =>
              Probability.eventProb (fun p :
                  claim82RelativeVectorPairSourceFiber
                    (ell := ell) (j := j) U L =>
                claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩)) := by
        simpa [C] using
          claim82_relativeVector_weighted_source_avg F U hj hrt htell hellm
  have hsource :
      Probability.avg (fun U : claim82Carrier m (t - r) =>
        Probability.avg (fun L : claim82RelativeAddedOutside (j := j) U =>
          Probability.eventProb (fun p :
              claim82RelativeVectorPairSourceFiber (ell := ell) (j := j) U L =>
            claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩))) =
      Probability.eventProb (fun z : claim82RelativeVectorPairSourceNested
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
        claim82RelativeVectorSourceCollisionEvent F hj z) := by
    simpa [Probability.eventProb] using
      (claim82_relativeVectorSourceCollision_eventProb_eq_nested_avg
        F hj hrt htell hellm).symm
  let e :=
    (claim82_relativeVectorPairSourceNested_equiv
      (m := m) (ell := ell) (t := t) (r := r) (j := j)).trans
      (claim82_relativeVectorPair_sigmaEquiv)
  have hsourceTarget :
      Probability.eventProb (fun z : claim82RelativeVectorPairSourceNested
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
        claim82RelativeVectorSourceCollisionEvent F hj z) ≤
      Probability.eventProb (fun z : claim82RelativeVectorPairTargetSigma
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
        claim82RelativeVectorTargetCollisionEvent F hj z) := by
    have heq :
        Probability.eventProb (fun z : claim82RelativeVectorPairSourceNested
            (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
          claim82RelativeVectorSourceCollisionEvent F hj z) =
          Probability.eventProb (fun z : claim82RelativeVectorPairTargetSigma
            (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
            claim82RelativeVectorSourceCollisionEvent F hj (e.symm z)) := by
      apply Probability.eventProb_equiv e
      intro z
      rw [e.symm_apply_apply]
    calc
      Probability.eventProb (fun z : claim82RelativeVectorPairSourceNested
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
            claim82RelativeVectorSourceCollisionEvent F hj z) =
          Probability.eventProb (fun z : claim82RelativeVectorPairTargetSigma
            (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
              claim82RelativeVectorSourceCollisionEvent F hj (e.symm z)) := heq
      _ ≤ Probability.eventProb (fun z : claim82RelativeVectorPairTargetSigma
          (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
            claim82RelativeVectorTargetCollisionEvent F hj z) := by
        apply Probability.eventProb_mono
        intro z hz
        have hz' := claim82_relativeVectorSourceCollisionEvent_comp_implies_target
          F hj (e.symm z) hz
        simpa [e] using hz'
  have htarget := claim82_relativeVectorTargetCollisionEvent_eventProb_le_sharp
    F hj hrt htell hellm
  calc
    Probability.eventProb
        (fun p : claim82RelativeSample m ell t r =>
          claim82RelativeGoodNotExcellent (j := j) F p) =
        Probability.avg (fun U : claim82Carrier m (t - r) =>
          Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
            (claim82RelativeVectorStateFamily F U j).good j (le_refl j) S ∧
              ¬ (claim82RelativeVectorStateFamily F U j).excellent
                j (le_refl j) S)) := by
      simpa [claim82RelativeGoodNotExcellent] using hsample
    _ ≤ Probability.avg (fun U : claim82Carrier m (t - r) =>
          2 * C * Probability.avg (fun L : claim82RelativeAddedOutside (j := j) U =>
            Probability.eventProb (fun p :
                claim82RelativeVectorPairSourceFiber
                  (ell := ell) (j := j) U L =>
              claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩))) :=
      Probability.avg_le_avg hfixed
    _ = 2 * C * Probability.avg (fun U : claim82Carrier m (t - r) =>
          Probability.avg (fun L : claim82RelativeAddedOutside (j := j) U =>
            Probability.eventProb (fun p :
                claim82RelativeVectorPairSourceFiber
                  (ell := ell) (j := j) U L =>
              claim82RelativeVectorSourceCollisionEvent F hj ⟨U, L, p⟩))) := by
      rw [Probability.avg_mul_left]
    _ = 2 * C * Probability.eventProb (fun z :
          claim82RelativeVectorPairSourceNested
            (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
          claim82RelativeVectorSourceCollisionEvent F hj z) := by
      rw [hsource]
    _ ≤ 2 * C * Probability.eventProb (fun z :
          claim82RelativeVectorPairTargetSigma
            (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
          claim82RelativeVectorTargetCollisionEvent F hj z) := by
      exact mul_le_mul_of_nonneg_left hsourceTarget (by positivity)
    _ ≤ 2 * C *
          ((Nat.choose r j : ℝ) /
            (Nat.choose (t - r + j) (t - r) : ℝ)) *
          Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
            claim82ExactDisagreement F q) := by
      have hC : 0 ≤ C := by
        dsimp [C]
        positivity
      calc
        2 * C * Probability.eventProb (fun z :
            claim82RelativeVectorPairTargetSigma
              (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
            claim82RelativeVectorTargetCollisionEvent F hj z) =
            (2 * C) * Probability.eventProb (fun z :
              claim82RelativeVectorPairTargetSigma
                (m := m) (ell := ell) (t := t) (r := r) (j := j) =>
              claim82RelativeVectorTargetCollisionEvent F hj z) := by ring
        _ ≤ (2 * C) *
            (((Nat.choose r j : ℝ) /
              (Nat.choose (t - r + j) (t - r) : ℝ)) *
              Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
                claim82ExactDisagreement F q)) :=
          mul_le_mul_of_nonneg_left htarget (mul_nonneg (by norm_num) hC)
        _ = 2 * C *
            ((Nat.choose r j : ℝ) /
              (Nat.choose (t - r + j) (t - r) : ℝ)) *
            Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
              claim82ExactDisagreement F q) := by ring
    _ = 2 * C *
          ((Nat.choose r j : ℝ) /
            (Nat.choose (t - r + j) (t - r) : ℝ)) *
          Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
            claim82ExactDisagreement F q) := by
      rfl

lemma claim82_relativeInsideSupport_card
    {m t r j : ℕ} (U : claim82Carrier m (t - r)) :
    Fintype.card (claim82RelativeInsideSupport (j := j) U) =
      Nat.choose (t - r) (r - j) := by
  classical
  let raw : Finset (Finset (Fin m)) := U.1.powersetCard (r - j)
  let : Fintype raw := Fintype.subtype raw (fun D => by simp)
  let f : claim82RelativeInsideSupport (j := j) U → raw :=
    fun D => ⟨D.1, Finset.mem_powersetCard.mpr ⟨D.2.1, D.2.2⟩⟩
  let g : raw → claim82RelativeInsideSupport (j := j) U :=
    fun D => ⟨D.1, Finset.mem_powersetCard.mp D.2⟩
  have hleft : Function.LeftInverse g f := by
    intro D
    apply Subtype.ext
    rfl
  have hright : Function.RightInverse g f := by
    intro D
    apply Subtype.ext
    rfl
  have he : claim82RelativeInsideSupport (j := j) U ≃ raw :=
    Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
  rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_powersetCard]
  simp [show U.1.card = t - r from (Finset.mem_powersetCard.mp U.2).2]

lemma claim82_relativeJointSourceFiber_card
    {m ell t r j : ℕ} (U : claim82Carrier m (t - r))
    (L : claim82RelativeAddedOutside (j := j) U)
    (hTsize : t - r + j ≤ ell) :
    Fintype.card (claim82RelativeJointSourceFiber (ell := ell) (j := j) U L) =
      Nat.choose (m - (t - r + j)) (ell - (t - r + j)) ^ 2 := by
  classical
  let f : claim82RelativeJointSourceFiber (ell := ell) (j := j) U L →
      ({S : claim82Carrier m ell // U.1 ∪ L.1 ⊆ S.1} ×
        {S : claim82Carrier m ell // U.1 ∪ L.1 ⊆ S.1}) := fun p =>
    (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  let g : ({S : claim82Carrier m ell // U.1 ∪ L.1 ⊆ S.1} ×
      {S : claim82Carrier m ell // U.1 ∪ L.1 ⊆ S.1}) →
      claim82RelativeJointSourceFiber (ell := ell) (j := j) U L :=
    fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
  have hleft : Function.LeftInverse g f := by
    intro p
    apply Subtype.ext
    rfl
  have hright : Function.RightInverse g f := by
    intro p
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  let he : claim82RelativeJointSourceFiber (ell := ell) (j := j) U L ≃
      ({S : claim82Carrier m ell // U.1 ∪ L.1 ⊆ S.1} ×
        {S : claim82Carrier m ell // U.1 ∪ L.1 ⊆ S.1}) :=
    Equiv.ofBijective f ⟨hleft.injective, hright.surjective⟩
  have hUcard : U.1.card = t - r :=
    (Finset.mem_powersetCard.mp U.2).2
  have hLcard : L.1.card = j := L.2.2
  have hdisj : Disjoint U.1 L.1 := by
    refine Finset.disjoint_left.2 ?_
    intro x hxU hxL
    exact (Finset.mem_sdiff.mp (L.2.1 hxL)).2 hxU
  have hTcard : (U.1 ∪ L.1).card = t - r + j := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard, hLcard]
  have hA : (U.1 ∪ L.1).card ≤ ell := by
    rw [hTcard]
    exact hTsize
  have hOmega : Fintype.card
      {S : claim82Carrier m ell // U.1 ∪ L.1 ⊆ S.1} =
      Nat.choose (m - (t - r + j)) (ell - (t - r + j)) := by
    have hcard := claim82_carrierContaining_subtype_card
      (A := U.1 ∪ L.1) hA
    rw [hTcard] at hcard
    exact hcard
  rw [Fintype.card_congr he, Fintype.card_prod, hOmega]
  simp [pow_two]

lemma claim82_relativePreviousExcellent_half_on_commonFiber
    {m ell t r k : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (C : claim82GlobalExactSupport m r)
    (S : claim82Carrier m ell)
    (hOut : (claim82OutsideSupport U.1 C).card = k + 1)
    (hUS : U.1 ⊆ S.1)
    (hCS : C.1 ⊆ S.1)
    (hGood : (claim82RelativeStateFamily F U (k + 1)).good
      (k + 1) (le_refl (k + 1)) S) :
    (1 : ℝ) / 2 ≤
      Probability.eventProb
        (fun R : {R : claim82Carrier m ell //
          U.1 ∪ claim82OutsideSupport U.1 C ⊆ R.1} =>
          (claim82RelativeStateFamily F U k).excellent
            k (le_refl k) R.1) := by
  classical
  have hnot : ¬ k + 1 ≤ k := by omega
  change (claim82RelativeStateStep F U k
    (claim82RelativeStateFamily F U k)).good
      (k + 1) (le_refl (k + 1)) S at hGood
  dsimp [claim82RelativeStateStep] at hGood
  simp only [dite_eq_right hnot] at hGood
  let L : Finset (Fin m) := claim82OutsideSupport U.1 C
  let goodCount :=
    ((Finset.univ : Finset (claim82Carrier m ell)).filter
      (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1 ∧
        (claim82RelativeStateFamily F U k).excellent
          k (le_refl k) R)).card
  let allCount :=
    ((Finset.univ : Finset (claim82Carrier m ell)).filter
      (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1)).card
  have hLsub : L ⊆ S.1 := by
    intro x hx
    exact hCS (Finset.sdiff_subset hx)
  have hLsubSdiff : L ⊆ S.1 \ U.1 := by
    intro x hx
    have hxC : x ∈ C.1 := (Finset.mem_sdiff.mp hx).1
    have hxU : x ∉ U.1 := (Finset.mem_sdiff.mp hx).2
    exact Finset.mem_sdiff.mpr ⟨hCS hxC, hxU⟩
  have hnotbad : ¬ 2 * goodCount < allCount := by
    intro hbad
    apply hGood.2
    exact ⟨L, by simpa [L] using hLsubSdiff, by simpa [L] using hOut,
      by simpa [goodCount, allCount] using hbad⟩
  let Omega : Type := {R : claim82Carrier m ell // U.1 ∪ L ⊆ R.1}
  let rawAll : Finset (claim82Carrier m ell) :=
    Finset.univ.filter (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1)
  let : Fintype rawAll := Fintype.subtype rawAll (fun R => by simp)
  let eAll : Omega ≃ rawAll :=
    { toFun := fun R => ⟨R.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,
            fun x hx => R.2 (Finset.mem_union.mpr (Or.inl hx)),
            fun x hx => R.2 (Finset.mem_union.mpr (Or.inr hx))⟩⟩
      invFun := fun R => ⟨R.1, by
        intro x hx
        rcases Finset.mem_union.mp hx with hxU | hxL
        · exact (Finset.mem_filter.mp R.2).2.1 hxU
        · exact (Finset.mem_filter.mp R.2).2.2 hxL⟩
      left_inv := by intro R; rfl
      right_inv := by intro R; rfl }
  have hAllCard : Fintype.card Omega = allCount := by
    rw [Fintype.card_congr eAll]
    rw [Fintype.card_coe]
  let rawGood : Finset (claim82Carrier m ell) :=
    Finset.univ.filter (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1 ∧
      (claim82RelativeStateFamily F U k).excellent k (le_refl k) R)
  let : Fintype rawGood := Fintype.subtype rawGood (fun R => by simp)
  let eGood : {R : Omega //
      (claim82RelativeStateFamily F U k).excellent k (le_refl k) R.1} ≃ rawGood :=
    { toFun := fun R => ⟨R.1.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,
            fun x hx => R.1.2 (Finset.mem_union.mpr (Or.inl hx)),
            fun x hx => R.1.2 (Finset.mem_union.mpr (Or.inr hx)), R.2⟩⟩
      invFun := fun R => ⟨⟨R.1, by
          intro x hx
          rcases Finset.mem_union.mp hx with hxU | hxL
          · exact (Finset.mem_filter.mp R.2).2.1 hxU
          · exact (Finset.mem_filter.mp R.2).2.2.1 hxL⟩,
        (Finset.mem_filter.mp R.2).2.2.2⟩
      left_inv := by intro R; rfl
      right_inv := by intro R; rfl }
  have hGoodCard : Fintype.card {R : Omega //
      (claim82RelativeStateFamily F U k).excellent k (le_refl k) R.1} =
      goodCount := by
    rw [Fintype.card_congr eGood]
    rw [Fintype.card_coe]
  have hprob : Probability.eventProb
      (fun R : Omega =>
        (claim82RelativeStateFamily F U k).excellent k (le_refl k) R.1) =
      (goodCount : ℝ) / allCount := by
    rw [Probability.eventProb_eq_filter_card_div, ← Fintype.card_subtype,
      hGoodCard, hAllCard]
  have hAllPos : 0 < allCount := by
    dsimp [allCount]
    apply Finset.card_pos.mpr
    refine ⟨S, Finset.mem_filter.mpr ?_⟩
    exact ⟨Finset.mem_univ _, hUS, hLsub⟩
  have hAllPosR : (0 : ℝ) < allCount := by exact_mod_cast hAllPos
  have hineq : allCount ≤ 2 * goodCount := Nat.le_of_not_gt hnotbad
  have hineqR : (allCount : ℝ) ≤ 2 * goodCount := by exact_mod_cast hineq
  have hratio : (1 : ℝ) / 2 ≤ (goodCount : ℝ) / allCount := by
    rw [le_div_iff₀ hAllPosR]
    nlinarith
  have hratio' : (1 : ℝ) / 2 ≤ Probability.eventProb
      (fun R : Omega =>
        (claim82RelativeStateFamily F U k).excellent k (le_refl k) R.1) := by
    rw [hprob]
    exact hratio
  simpa [Omega, L] using hratio'

/-- The plurality mismatch estimate on a nonempty conditional fiber. -/
lemma claim82_relativeVote_indicator_ne_le_two_mul
    {Omega Alpha : Type*} [Fintype Omega] [Fintype Alpha]
    [Nonempty Omega] [Nonempty Alpha] [DecidableEq Alpha]
    (f : Omega → Alpha) (b : Alpha) :
    (if claim82RelativeVote f ≠ b then (1 : ℝ) else 0) ≤
      2 * Probability.eventProb (fun ω : Omega => f ω ≠ b) := by
  classical
  let : DecidableEq Alpha := Classical.decEq Alpha
  have hOmega : Nonempty Omega := inferInstance
  have hvote :
      claim82RelativeVote f = PCP.ALMSS.pluralityValue f := by
    simp [claim82RelativeVote, hOmega]
  rw [hvote]
  split_ifs with hb
  · have hhalf := PCP.ALMSS.eventProb_eq_le_half_of_pluralityValue_ne f hb
    have hcompl :
        Probability.eventProb (fun ω : Omega => f ω ≠ b) =
          1 - Probability.eventProb (fun ω : Omega => f ω = b) :=
      Probability.eventProb_not_eq_one_sub (fun ω : Omega => f ω = b)
    rw [hcompl]
    linarith
  · have hnonneg := Probability.eventProb_nonneg (fun ω : Omega => f ω ≠ b)
    linarith

/-- Averaging the plurality mismatch estimate over the target value gives the
collision bound used by the conditional good-fiber argument. -/
lemma claim82_relativeVote_ne_le_collision
    {Omega Alpha : Type*} [Fintype Omega] [Fintype Alpha]
    [Nonempty Omega] [Nonempty Alpha] [DecidableEq Alpha]
    (f : Omega → Alpha) :
    Probability.eventProb (fun ω : Omega => f ω ≠ claim82RelativeVote f) ≤
      Probability.eventProb (fun p : Omega × Omega => f p.1 ≠ f p.2) := by
  classical
  let : DecidableEq Alpha := Classical.decEq Alpha
  have hvote : claim82RelativeVote f = PCP.ALMSS.pluralityValue f := by
    unfold claim82RelativeVote
    split
    · rfl
    · next h => exact (h inferInstance).elim
  have hpoint : ∀ b : Omega,
      Probability.eventProb (fun a : Omega => f a ≠ claim82RelativeVote f) ≤
        Probability.eventProb (fun a : Omega => f a ≠ f b) := by
    intro b
    have hmax := PCP.ALMSS.fiber_card_le_pluralityValue f (f b)
    have hmaxprob :
        Probability.eventProb (fun a : Omega => f a = f b) ≤
          Probability.eventProb (fun a : Omega => f a = claim82RelativeVote f) := by
      rw [Probability.eventProb_eq_filter_card_div,
        Probability.eventProb_eq_filter_card_div, hvote]
      have hmax' :
          (((Finset.univ.filter (fun a : Omega => f a = f b)).card : ℝ)) ≤
            (((Finset.univ.filter
              (fun a : Omega => f a = PCP.ALMSS.pluralityValue f)).card : ℝ)) := by
        exact_mod_cast hmax
      exact (div_le_div_iff_of_pos_right (by positivity :
        (Fintype.card Omega : ℝ) > 0)).2 hmax'
    rw [Probability.eventProb_not_eq_one_sub,
      Probability.eventProb_not_eq_one_sub]
    linarith
  calc
    Probability.eventProb (fun ω : Omega => f ω ≠ claim82RelativeVote f) ≤
        Probability.avg (fun b : Omega =>
          Probability.eventProb (fun a : Omega => f a ≠ f b)) := by
      calc
        Probability.eventProb (fun ω : Omega => f ω ≠ claim82RelativeVote f) =
            Probability.avg (fun _b : Omega =>
              Probability.eventProb (fun a : Omega => f a ≠ claim82RelativeVote f)) := by
          exact (Probability.avg_const _).symm
        _ ≤ Probability.avg (fun b : Omega =>
              Probability.eventProb (fun a : Omega => f a ≠ f b)) :=
          Probability.avg_le_avg hpoint
    _ = Probability.eventProb (fun p : Omega × Omega => f p.1 ≠ f p.2) := by
      rw [Probability.eventProb_prod_eq_avg_left]

/-- A new-level decoder mismatch is controlled by collisions on its vote fiber. -/
lemma claim82_relativeStateStep_mismatch_le_collision
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (C : claim82GlobalExactSupport m r)
    (hC : (claim82OutsideSupport U.1 C).card ≤ j + 1)
    (hOld : ¬ (claim82OutsideSupport U.1 C).card ≤ j)
    [Nonempty (claim82RelativeVoteFiber U
      (claim82RelativeStateFamily F U j) C)] :
    Probability.eventProb (fun S : claim82RelativeVoteFiber U
        (claim82RelativeStateFamily F U j) C =>
      F S.1 ⟨C.1, by
        refine ⟨?_, C.2⟩
        intro x hx
        by_cases hxU : x ∈ U.1
        · exact S.2.1 hxU
        · exact S.2.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)⟩ ≠
      (claim82RelativeStateStep F U j
        (claim82RelativeStateFamily F U j)).value ⟨C, hC⟩) ≤
      Probability.eventProb (fun p :
          claim82RelativeVoteFiber U
            (claim82RelativeStateFamily F U j) C ×
            claim82RelativeVoteFiber U
              (claim82RelativeStateFamily F U j) C =>
        F p.1.1 ⟨C.1, by
          refine ⟨?_, C.2⟩
          intro x hx
          by_cases hxU : x ∈ U.1
          · exact p.1.2.1 hxU
          · exact p.1.2.2.1
              (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)⟩ ≠
        F p.2.1 ⟨C.1, by
          refine ⟨?_, C.2⟩
          intro x hx
          by_cases hxU : x ∈ U.1
          · exact p.2.2.1 hxU
          · exact p.2.2.2.1
              (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)⟩) := by
  classical
  let f : claim82RelativeVoteFiber U
      (claim82RelativeStateFamily F U j) C → Alpha :=
    fun S =>
      F S.1 ⟨C.1, by
        refine ⟨?_, C.2⟩
        intro x hx
        by_cases hxU : x ∈ U.1
        · exact S.2.1 hxU
        · exact S.2.2.1
            (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)⟩
  have hcollision := claim82_relativeVote_ne_le_collision f
  rw [claim82_relativeStateStep_value_new F U C hC hOld]
  simpa [f] using hcollision

/-- Goodness makes the previous-excellent vote fiber nonempty. -/
lemma claim82_relativeVoteFiber_nonempty_of_good
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (C : claim82GlobalExactSupport m r)
    (S : claim82Carrier m ell)
    (hUS : U.1 ⊆ S.1)
    (hOut : (claim82OutsideSupport U.1 C).card = j + 1)
    (hCS : C.1 ⊆ S.1)
    (hGood :
      (claim82RelativeStateStep F U j
        (claim82RelativeStateFamily F U j)).good
          (j + 1) (le_refl (j + 1)) S) :
    Nonempty (claim82RelativeVoteFiber U
      (claim82RelativeStateFamily F U j) C) := by
  classical
  have hnot : ¬ j + 1 ≤ j := by omega
  dsimp [claim82RelativeStateStep] at hGood
  simp only [dite_eq_right hnot] at hGood
  let L : Finset (Fin m) := claim82OutsideSupport U.1 C
  let goodCount :=
    ((Finset.univ : Finset (claim82Carrier m ell)).filter
      (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1 ∧
        (claim82RelativeStateFamily F U j).excellent
          j (le_refl j) R)).card
  let allCount :=
    ((Finset.univ : Finset (claim82Carrier m ell)).filter
      (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1)).card
  have hLsub : L ⊆ S.1 := by
    intro x hx
    exact hCS (Finset.sdiff_subset hx)
  have hLsubSdiff : L ⊆ S.1 \ U.1 := by
    intro x hx
    have hxC : x ∈ C.1 := (Finset.mem_sdiff.mp hx).1
    have hxU : x ∉ U.1 := (Finset.mem_sdiff.mp hx).2
    exact Finset.mem_sdiff.mpr ⟨hCS hxC, hxU⟩
  have hnotbad : ¬ 2 * goodCount < allCount := by
    intro hbad
    apply hGood.2
    exact ⟨L, by simpa [L] using hLsubSdiff, by simpa [L] using hOut,
      by simpa [goodCount, allCount] using hbad⟩
  have hAllPos : 0 < allCount := by
    dsimp [allCount]
    apply Finset.card_pos.mpr
    refine ⟨S, Finset.mem_filter.mpr ?_⟩
    exact ⟨Finset.mem_univ _, hUS, hLsub⟩
  have hGoodPos : 0 < goodCount := by
    by_contra hzero
    have hzero' : goodCount = 0 := Nat.eq_zero_of_not_pos hzero
    omega
  obtain ⟨R, hR⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ :
      Finset (claim82Carrier m ell)).filter
        (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1 ∧
          (claim82RelativeStateFamily F U j).excellent
            j (le_refl j) R)).card by
      simpa [goodCount] using hGoodPos)
  refine ⟨⟨R, ?_⟩⟩
  exact Finset.mem_filter.mp hR |>.2

/-- A good-but-not-excellent carrier has a disagreement witness on the new
outside-support level.  This is the exact-level event decomposition used by
the Claim 4.4 union bound; the converse is intentionally not asserted, since
an exact-level disagreement does not by itself imply goodness. -/
lemma claim82_relativeGoodNotExcellent_witness
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (S : claim82Carrier m ell) :
    (claim82RelativeStateFamily F U j).good j (le_refl j) S ∧
        ¬ (claim82RelativeStateFamily F U j).excellent j (le_refl j) S →
      ∃ C : claim82GlobalExactSupport m r,
        ∃ hOut : (claim82OutsideSupport U.1 C).card = j,
        ∃ hCS : C.1 ⊆ S.1,
          F S ⟨C.1, ⟨hCS, C.2⟩⟩ ≠
            (claim82RelativeStateFamily F U j).value
              ⟨C, Nat.le_of_eq hOut⟩ := by
  induction j with
  | zero =>
      change
        (True ∧
          ¬ (True ∧
            ∀ (C : claim82GlobalExactSupport m r)
              (hOut : (claim82OutsideSupport U.1 C).card ≤ 0)
              (hCS : C.1 ⊆ S.1),
              F S ⟨C.1, ⟨hCS, C.2⟩⟩ =
                (claim82RelativeStateBase F U).value ⟨C, hOut⟩)) →
        ∃ C : claim82GlobalExactSupport m r,
          ∃ hOut : (claim82OutsideSupport U.1 C).card = 0,
          ∃ hCS : C.1 ⊆ S.1,
            F S ⟨C.1, ⟨hCS, C.2⟩⟩ ≠
              (claim82RelativeStateBase F U).value
                ⟨C, Nat.le_of_eq hOut⟩
      intro h
      by_contra hNo
      apply h.2
      constructor
      · exact h.1
      · intro C hOut hCS
        by_contra hneq
        apply hNo
        exact ⟨C, Nat.eq_zero_of_le_zero hOut, hCS, hneq⟩
  | succ j ih =>
      change
        ((claim82RelativeStateStep F U j
          (claim82RelativeStateFamily F U j)).good
            (j + 1) (le_refl (j + 1)) S ∧
          ¬ (claim82RelativeStateStep F U j
            (claim82RelativeStateFamily F U j)).excellent
              (j + 1) (le_refl (j + 1)) S) →
        ∃ C : claim82GlobalExactSupport m r,
          ∃ hOut : (claim82OutsideSupport U.1 C).card = j + 1,
          ∃ hCS : C.1 ⊆ S.1,
            F S ⟨C.1, ⟨hCS, C.2⟩⟩ ≠
              (claim82RelativeStateStep F U j
                (claim82RelativeStateFamily F U j)).value
                ⟨C, Nat.le_of_eq hOut⟩
      dsimp [claim82RelativeStateStep]
      have hnot : ¬ j + 1 ≤ j := by omega
      simp only [dite_eq_right hnot]
      intro h
      by_contra hNo
      apply h.2
      constructor
      · exact h.1
      · intro C hOut hCS
        by_cases hOld : (claim82OutsideSupport U.1 C).card ≤ j
        · rw [dite_eq_left hOld]
          exact claim82_relativeStateFamily_excellent_agrees F U S h.1.1 C hOld hCS
        · have hEq : (claim82OutsideSupport U.1 C).card = j + 1 := by omega
          rw [dite_eq_right hOld]
          by_contra hneq
          apply hNo
          exact ⟨C, hEq, hCS, by simpa only [dite_eq_right hOld] using hneq⟩

/-- A level-`j` good carrier is eligible for the plurality used at level `j`.
At level zero this is the base convention that every carrier is eligible. -/
lemma claim82_relativeGood_implies_previousExcellent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (S : claim82Carrier m ell)
    (hGood :
      (claim82RelativeStateFamily F U j).good j (le_refl j) S) :
    claim82RelativePreviousExcellent (j := j) F U S := by
  by_cases hj0 : j = 0
  · exact Or.inl hj0
  · right
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    change
      (claim82RelativeStateStep F U k
        (claim82RelativeStateFamily F U k)).good
          (k + 1) (le_refl (k + 1)) S at hGood
    change
      (claim82RelativeStateFamily F U k).excellent
        k (le_refl k) S
    dsimp [claim82RelativeStateStep] at hGood
    have hnot : ¬ k + 1 ≤ k := by omega
    simp only [dite_eq_right hnot] at hGood
    exact hGood.1

/-- The exact-support mismatch event used for one summand of the levelwise
union bound.  It retains the `j`-good witness needed to invoke the paper's
prior-excellent density estimate. -/
def claim82RelativeMismatchAt
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (C : claim82RelativeExactWitness (j := j) U)
    (S : claim82RelativeExtension (ell := ell) U) : Prop :=
    (claim82RelativeStateFamily F U j).good j (le_refl j) S.1 ∧
      ∃ hCS : C.1.1 ⊆ S.1,
        claim82RelativePreviousExcellent (j := j) F U S.1 ∧
          F S.1 ⟨C.1.1, ⟨hCS, C.1.2⟩⟩ ≠
            (claim82RelativeStateFamily F U j).value
              ⟨C.1, Nat.le_of_eq C.2⟩

/-- The fixed-witness part of Claim 4.4: after conditioning on the outside
witness, prior-excellence gives the factor-two collision bound. -/
lemma claim82_relativeMismatchAt_succ_le_source_pair
    {m ell t r k : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (C : claim82GlobalExactSupport m r)
    (hOut : (claim82OutsideSupport U.1 C).card = k + 1)
    (S : claim82Carrier m ell)
    (hUS : U.1 ⊆ S.1)
    (hCS : C.1 ⊆ S.1)
    (hGood : (claim82RelativeStateFamily F U (k + 1)).good
      (k + 1) (le_refl (k + 1)) S) :
    Probability.eventProb (fun R : claim82RelativeExtension (ell := ell) U =>
        claim82RelativeMismatchAt (j := k + 1) F U ⟨C, hOut⟩ R) ≤
      2 * Probability.eventProb (fun R : claim82RelativeExtension (ell := ell) U =>
        claim82OutsideSupport U.1 C ⊆ R.1) *
      Probability.eventProb (fun p :
          ({R : claim82RelativeExtension (ell := ell) U //
              claim82OutsideSupport U.1 C ⊆ R.1} ×
            {R : claim82RelativeExtension (ell := ell) U //
              claim82OutsideSupport U.1 C ⊆ R.1}) =>
        (claim82RelativeStateFamily F U k).excellent k (le_refl k)
            p.1.1.1 ∧
          (claim82RelativeStateFamily F U k).excellent k (le_refl k)
            p.2.1.1 ∧
          ∃ h1 : C.1 ⊆ p.1.1.1, ∃ h2 : C.1 ⊆ p.2.1.1,
            F p.1.1.1 ⟨C.1, ⟨h1, C.2⟩⟩ ≠
              F p.2.1.1 ⟨C.1, ⟨h2, C.2⟩⟩) := by
  classical
  let Ext : Type := claim82RelativeExtension (ell := ell) U
  let B : Ext → Prop := fun R => claim82OutsideSupport U.1 C ⊆ R.1
  let BType : Type := {R : Ext // B R}
  let A : BType → Prop := fun R =>
    (claim82RelativeStateFamily F U k).excellent k (le_refl k) R.1.1
  let f : Ext → Alpha := fun R =>
    dite (C.1 ⊆ R.1)
      (fun h => F R.1 ⟨C.1, ⟨h, C.2⟩⟩)
      (fun _ => Classical.choice (inferInstance : Nonempty Alpha))
  let b : Alpha :=
    (claim82RelativeStateStep F U k
      (claim82RelativeStateFamily F U k)).value
      ⟨C, Nat.le_of_eq hOut⟩
  have hGoodStep :
      (claim82RelativeStateStep F U k
        (claim82RelativeStateFamily F U k)).good
          (k + 1) (le_refl (k + 1)) S := by
    change (claim82RelativeStateStep F U k
      (claim82RelativeStateFamily F U k)).good
        (k + 1) (le_refl (k + 1)) S at hGood
    exact hGood
  dsimp [claim82RelativeStateStep] at hGoodStep
  have hnot : ¬ k + 1 ≤ k := by omega
  simp only [dite_eq_right hnot] at hGoodStep
  have hPrevS :
      (claim82RelativeStateFamily F U k).excellent k (le_refl k) S :=
    hGoodStep.1
  have hLsub : claim82OutsideSupport U.1 C ⊆ S.1 := by
    intro x hx
    exact hCS (Finset.sdiff_subset hx)
  have hB : Nonempty BType := by
    exact ⟨⟨⟨S, hUS⟩, hLsub⟩⟩
  have hA : Nonempty {R : BType // A R} := by
    refine ⟨⟨⟨S, hUS⟩, hLsub⟩, ?_⟩
    exact hPrevS
  let Omega : Type := {R : claim82Carrier m ell //
    U.1 ∪ claim82OutsideSupport U.1 C ⊆ R.1}
  let eCommon : BType ≃ Omega :=
    { toFun := fun R => ⟨R.1.1, by
          intro x hx
          rcases Finset.mem_union.mp hx with hxU | hxL
          · exact R.1.2 hxU
          · exact R.2 hxL⟩
      invFun := fun R =>
        ⟨⟨R.1, by
            intro x hx
            exact R.2 (Finset.mem_union.mpr (Or.inl hx))⟩,
          by
            intro x hx
            exact R.2 (Finset.mem_union.mpr (Or.inr hx))⟩
      left_inv := by intro R; rfl
      right_inv := by intro R; rfl }
  have hhalfCommon :=
    claim82_relativePreviousExcellent_half_on_commonFiber
      F U C S hOut hUS hCS hGood
  have hhalf : (1 : ℝ) / 2 ≤ Probability.eventProb A := by
    have hevent : Probability.eventProb A = Probability.eventProb
        (fun R : Omega =>
          (claim82RelativeStateFamily F U k).excellent k (le_refl k) R.1) := by
      apply Probability.eventProb_equiv eCommon
      intro R
      rfl
    rw [hevent]
    exact hhalfCommon
  let AB : Type := {R : BType // A R}
  let Vote : Type := claim82RelativeVoteFiber U
      (claim82RelativeStateFamily F U k) C
  let fB : BType → Alpha := fun R => f R.1
  let fVote : Vote → Alpha := fun R =>
    F R.1 ⟨C.1, ⟨by
      intro x hx
      by_cases hxU : x ∈ U.1
      · exact R.2.1 hxU
      · exact R.2.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxU⟩), C.2⟩⟩
  let eVote : AB ≃ Vote :=
    { toFun := fun R =>
        ⟨R.1.1.1, ⟨R.1.1.2, R.1.2, R.2⟩⟩
      invFun := fun R =>
        ⟨⟨⟨R.1, R.2.1⟩, R.2.2.1⟩, R.2.2.2⟩
      left_inv := by intro R; rfl
      right_inv := by intro R; rfl }
  let : Nonempty Vote := ⟨eVote (Classical.choice hA)⟩
  have hvalue :
      (claim82RelativeStateFamily F U (k + 1)).value
          ⟨C, Nat.le_of_eq hOut⟩ = b := by
    rfl
  have hcollision := claim82_relativeStateStep_mismatch_le_collision
    F U C (Nat.le_of_eq hOut) (by omega)
  have hcollision' : Probability.eventProb (fun R : Vote =>
      fVote R ≠ b) ≤ Probability.eventProb (fun p : Vote × Vote =>
        fVote p.1 ≠ fVote p.2) := by
    simpa [fVote, b] using hcollision
  have hCsub : ∀ R : BType, C.1 ⊆ R.1.1 := by
    intro R x hx
    by_cases hxU : x ∈ U.1
    · exact R.1.2 hxU
    · exact R.2 (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)
  have hfB : ∀ R : BType,
      fB R = F R.1.1 ⟨C.1, ⟨hCsub R, C.2⟩⟩ := by
    intro R
    simp [fB, f, hCsub R]
  have hfeval : ∀ R : AB, fB R.1 = fVote (eVote R) := by
    intro R
    simp [fVote, eVote, hfB R.1]
  let eVotePair : (AB × AB) ≃ (Vote × Vote) :=
    { toFun := fun p => (eVote p.1, eVote p.2)
      invFun := fun p => (eVote.symm p.1, eVote.symm p.2)
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  have hleft : Probability.eventProb (fun R : AB =>
      fB R.1 ≠ b) = Probability.eventProb (fun R : Vote =>
        fVote R ≠ b) := by
    apply Probability.eventProb_equiv eVote
    intro R
    rw [hfeval]
  have hpair : Probability.eventProb (fun p : AB × AB =>
      fB p.1.1 ≠ fB p.2.1) = Probability.eventProb (fun p : Vote × Vote =>
        fVote p.1 ≠ fVote p.2) := by
    apply Probability.eventProb_equiv eVotePair
    intro p
    simp [eVotePair, hfeval]
  have hcond : Probability.eventProb (fun R : AB =>
      fB R.1 ≠ b) ≤ Probability.eventProb (fun p : AB × AB =>
        fB p.1.1 ≠ fB p.2.1) := by
    rw [hleft, hpair]
    exact hcollision'
  have hgeneric := claim82_eventProb_half_conditioned_value_le_two_pair
    (Omega := BType) (Alpha := Alpha) A hA fB b hhalf hcond
  let E0 : Ext → Prop := fun R =>
    (claim82RelativeStateFamily F U k).excellent k (le_refl k) R.1 ∧
      f R ≠ b
  have houter := claim82_eventProb_and_subtype_eq_mul B
    (fun R : Ext => E0 R) hB
  have houter' : Probability.eventProb (fun R : Ext =>
      B R ∧ E0 R) = Probability.eventProb B *
        Probability.eventProb (fun R : BType => A R ∧ fB R ≠ b) := by
    calc
      Probability.eventProb (fun R : Ext => B R ∧ E0 R) =
          Probability.eventProb B * Probability.eventProb
            (fun R : BType => E0 R.1) := houter
      _ = Probability.eventProb B * Probability.eventProb
          (fun R : BType => A R ∧ fB R ≠ b) := by
        congr 1
  have hpairTarget : Probability.eventProb (fun p : BType × BType =>
      A p.1 ∧ A p.2 ∧ fB p.1 ≠ fB p.2) =
      Probability.eventProb (fun p : BType × BType =>
        (claim82RelativeStateFamily F U k).excellent k (le_refl k)
            p.1.1.1 ∧
          (claim82RelativeStateFamily F U k).excellent k (le_refl k)
            p.2.1.1 ∧
          ∃ h1 : C.1 ⊆ p.1.1.1, ∃ h2 : C.1 ⊆ p.2.1.1,
            F p.1.1.1 ⟨C.1, ⟨h1, C.2⟩⟩ ≠
              F p.2.1.1 ⟨C.1, ⟨h2, C.2⟩⟩) := by
    apply congrArg Probability.eventProb
    funext p
    apply propext
    constructor
    · rintro ⟨h1, h2, hneq⟩
      refine ⟨?_, ?_, hCsub p.1, hCsub p.2, ?_⟩
      · simpa [A] using h1
      · simpa [A] using h2
      · simpa [hfB p.1, hfB p.2] using hneq
    · rintro ⟨h1, h2, hC1, hC2, hneq⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [A] using h1
      · simpa [A] using h2
      · simpa [hfB p.1, hfB p.2] using hneq
  have hmono : Probability.eventProb (fun R : Ext =>
      claim82RelativeMismatchAt (j := k + 1) F U ⟨C, hOut⟩ R) ≤
      Probability.eventProb (fun R : Ext => B R ∧ E0 R) := by
    apply Probability.eventProb_mono
    intro R hR
    rcases hR.2 with ⟨hCS', hPrev, hneq⟩
    have hPrevK :
        (claim82RelativeStateFamily F U k).excellent k (le_refl k) R.1 := by
      rcases hPrev with hzero | hPrev
      · omega
      · simpa using hPrev
    have hneq' := hneq
    rw [hvalue] at hneq'
    refine ⟨?_, ⟨hPrevK, ?_⟩⟩
    · intro x hx
      exact hCS' (Finset.sdiff_subset hx)
    · simpa [f, hCS'] using hneq'
  calc
    Probability.eventProb (fun R : Ext =>
        claim82RelativeMismatchAt (j := k + 1) F U ⟨C, hOut⟩ R) ≤
        Probability.eventProb (fun R : Ext => B R ∧ E0 R) := hmono
    _ = Probability.eventProb B * Probability.eventProb
          (fun R : BType => A R ∧ fB R ≠ b) := houter'
    _ ≤ Probability.eventProb B *
        (2 * Probability.eventProb (fun p : BType × BType =>
          A p.1 ∧ A p.2 ∧ fB p.1 ≠ fB p.2)) := by
      exact mul_le_mul_of_nonneg_left hgeneric
        (Probability.eventProb_nonneg B)
    _ = 2 * Probability.eventProb B *
        Probability.eventProb (fun p : BType × BType =>
          A p.1 ∧ A p.2 ∧ fB p.1 ≠ fB p.2) := by ring
    _ = _ := by
      rw [hpairTarget]

/-- The pointwise exact-level decomposition lifts to the fixed-`U` union
bound over raw support indices. -/
lemma claim82_relativeGoodNotExcellent_extension_union
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r)) :
    Probability.eventProb
        (fun S : claim82RelativeExtension (ell := ell) U =>
          (claim82RelativeStateFamily F U j).good j (le_refl j) S.1 ∧
              ¬ (claim82RelativeStateFamily F U j).excellent
              j (le_refl j) S.1) ≤
      ∑ C : claim82RelativeExactWitness (j := j) U,
        Probability.eventProb (claim82RelativeMismatchAt (j := j) F U C) := by
  classical
  apply le_trans
    (Probability.eventProb_mono (fun S hS => by
      obtain ⟨C, hOut, hCS, hneq⟩ :=
        claim82_relativeGoodNotExcellent_witness F U S.1 hS
      refine ⟨⟨C, hOut⟩, hS.1, hCS, ?_, hneq⟩
      exact claim82_relativeGood_implies_previousExcellent
        (j := j) F U S.1 hS.1))
    (Probability.eventProb_exists_le_sum (claim82RelativeMismatchAt (j := j) F U))

/-- The numerical binomial/ζ fold used by the sharp Claim 4.4 aggregate. -/
lemma claim82_relative_choose_ratio_le_zeta
    {ell t r j : ℕ} (hrpos : 0 < r) (hj : j ≤ r)
    (hrt : r ≤ t) (htell : t < ell) :
    ((Nat.choose (ell - (t - r)) j : ℝ) /
        (Nat.choose (t - r + j) (t - r) : ℝ)) ≤
      ((4 * (r + 1) : ℕ) : ℝ) ^ r /
        (claim82Zeta ell t) ^ j := by
  have hchooseRatio : ∀ (n m k : ℕ), k ≤ m →
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) ≤
        ((n : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ k := by
    intro n m k hkm
    have hnum : (Nat.choose n k : ℝ) ≤
        (n : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      exact Nat.choose_le_pow_div (α := ℝ) k n
    have hden : (((m + 1 - k : ℕ) : ℝ) ^ k) /
        (Nat.factorial k : ℝ) ≤ (Nat.choose m k : ℝ) := by
      exact Nat.pow_le_choose (α := ℝ) k m
    have hchoose_pos : 0 < (Nat.choose m k : ℝ) := by
      exact_mod_cast Nat.choose_pos hkm
    have hd_nat : 0 < m + 1 - k := by omega
    have hden_lower_pos :
        0 < (((m + 1 - k : ℕ) : ℝ) ^ k) / (Nat.factorial k : ℝ) := by
      have hd_real : (0 : ℝ) < (m + 1 - k : ℕ) := by
        exact_mod_cast hd_nat
      positivity
    calc
      (Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)
          ≤ ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) /
              (Nat.choose m k : ℝ) := by
            exact div_le_div_of_nonneg_right hnum hchoose_pos.le
      _ ≤ ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) /
            ((((m + 1 - k : ℕ) : ℝ) ^ k) / (Nat.factorial k : ℝ)) := by
            exact div_le_div_of_nonneg_left (by positivity) hden_lower_pos hden
      _ = ((n : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ k := by
            rw [div_div_div_cancel_right₀]
            rw [div_pow]
            exact_mod_cast ne_of_gt (Nat.factorial_pos k)
  have hA : ell - (t - r) = ell - t + r := by omega
  have hden_nat : 0 < t - r + 1 := by omega
  have hdenR : (0 : ℝ) < (t - r + 1 : ℕ) := by
    exact_mod_cast hden_nat
  have htR : (0 : ℝ) < t := by
    exact_mod_cast (lt_of_lt_of_le hrpos hrt)
  have hdiff_real : ((ell - t : ℕ) : ℝ) = (ell : ℝ) - t := by
    rw [Nat.cast_sub (Nat.le_of_lt htell)]
  have htrdiff_real : ((t - r : ℕ) : ℝ) = (t : ℝ) - r := by
    rw [Nat.cast_sub hrt]
  have hplus_real : ((ell - t + 1 : ℕ) : ℝ) =
      (ell : ℝ) - t + 1 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.le_of_lt htell)]
  have hA_real : ((ell - (t - r) : ℕ) : ℝ) =
      (ell : ℝ) - t + r := by
    rw [hA, Nat.cast_add, hdiff_real]
  have hden_real : ((t - r + 1 : ℕ) : ℝ) =
      (t : ℝ) - r + 1 := by
    rw [Nat.cast_add, Nat.cast_one, htrdiff_real]
  have hbase : ((ell - (t - r) : ℕ) : ℝ) /
      ((t - r + 1 : ℕ) : ℝ) ≤
      ((4 * (r + 1) : ℕ) : ℝ) / claim82Zeta ell t := by
    by_cases hcase : ell - t + 1 ≤ t
    · have hzeta : claim82Zeta ell t = 1 := by
        dsimp [claim82Zeta]
        apply min_eq_left
        apply (le_div_iff₀ (by positivity)).2
        norm_num
        have h0 : ((ell - t + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast hcase
        norm_num only [Nat.cast_add, Nat.cast_one] at h0 ⊢
        exact h0
      rw [hzeta, hA_real, hden_real]
      norm_num only [div_one]
      apply (div_le_iff₀
        (by linarith : (0 : ℝ) < (t : ℝ) - r + 1)).2
      have hcaseR : ((ell : ℝ) - t) + 1 ≤ t := by
        have h0 : ((ell - t + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast hcase
        rw [hplus_real] at h0
        exact h0
      have hrR : (0 : ℝ) ≤ r := by positivity
      have hyR : (0 : ℝ) ≤ (t : ℝ) - r := by linarith
      have hleft : (ell : ℝ) - t + r ≤
          (t : ℝ) - r + 2 * r := by
        nlinarith [hcaseR]
      have hbound : (t : ℝ) - r + 2 * r ≤
          4 * (r + 1) * ((t : ℝ) - r + 1) := by
        nlinarith [mul_nonneg hrR hyR,
          mul_nonneg (show (0 : ℝ) ≤ r + 1 by positivity)
            (show (0 : ℝ) ≤ (t : ℝ) - r + 1 by linarith)]
      exact hleft.trans (by
        norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        exact hbound)
    · have hcase' : t < ell - t + 1 := by omega
      have hzeta : claim82Zeta ell t =
          (t : ℝ) / ((ell - t + 1 : ℕ) : ℝ) := by
        dsimp [claim82Zeta]
        apply min_eq_right
        apply (div_le_iff₀ (by positivity)).2
        norm_num
        have h0 : (t : ℝ) ≤ ((ell - t + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.le_of_lt hcase')
        norm_num only [Nat.cast_add, Nat.cast_one] at h0 ⊢
        exact h0
      rw [hzeta, hA_real, hden_real]
      apply (div_le_iff₀
        (by linarith : (0 : ℝ) < (t : ℝ) - r + 1)).2
      have hhR : (0 : ℝ) < ((ell - t + 1 : ℕ) : ℝ) := by
        have h : 0 < ell - t + 1 := by omega
        exact_mod_cast h
      have hratio :
          ((4 * (r + 1) : ℕ) : ℝ) /
              ((t : ℝ) / ((ell - t + 1 : ℕ) : ℝ)) =
            ((4 * (r + 1) : ℕ) : ℝ) *
              ((ell - t + 1 : ℕ) : ℝ) / (t : ℝ) := by
        field_simp [ne_of_gt htR, ne_of_gt hhR]
      rw [hratio]
      have hrearrange :
          ((4 * (r + 1) : ℕ) : ℝ) *
              ((ell - t + 1 : ℕ) : ℝ) / (t : ℝ) *
              ((t : ℝ) - r + 1) =
            (((4 * (r + 1) : ℕ) : ℝ) *
              ((ell - t + 1 : ℕ) : ℝ) *
              ((t : ℝ) - r + 1)) / (t : ℝ) := by ring
      rw [hrearrange]
      apply (le_div_iff₀ htR).2
      rw [hplus_real]
      have hxr_nat : r ≤ ell - t := by omega
      have hxr : (r : ℝ) ≤ (ell : ℝ) - t := by
        have hxr' : (r : ℝ) ≤ ((ell - t : ℕ) : ℝ) := by
          exact_mod_cast hxr_nat
        rw [hdiff_real] at hxr'
        exact hxr'
      have hy : (0 : ℝ) ≤ (t : ℝ) - r := by
        exact_mod_cast (Nat.zero_le (t - r))
      have htreal : (t : ℝ) = ((t - r : ℕ) : ℝ) + r := by
        have hn : t = (t - r) + r := by omega
        exact_mod_cast hn
      rw [htrdiff_real] at htreal
      have hx : (0 : ℝ) ≤ (ell : ℝ) - t := by
        have hle : t ≤ ell := Nat.le_of_lt htell
        have hleR : (t : ℝ) ≤ ell := by exact_mod_cast hle
        linarith
      have hty : (t : ℝ) ≤
          (r + 1) * ((t : ℝ) - r + 1) := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ r by positivity) hy]
      have hleft : (ell : ℝ) - t + r ≤
          2 * ((ell : ℝ) - t + 1) := by
        nlinarith [hxr]
      have hprod : ((ell : ℝ) - t + r) * (t : ℝ) ≤
          (2 * ((ell : ℝ) - t + 1)) *
            ((r + 1) * ((t : ℝ) - r + 1)) := by
        calc
          ((ell : ℝ) - t + r) * (t : ℝ) ≤
              (2 * ((ell : ℝ) - t + 1)) * (t : ℝ) := by
            exact mul_le_mul_of_nonneg_right hleft (le_of_lt htR)
          _ ≤ (2 * ((ell : ℝ) - t + 1)) *
              ((r + 1) * ((t : ℝ) - r + 1)) := by
            exact mul_le_mul_of_nonneg_left hty (by positivity)
      have hP : (0 : ℝ) ≤ (r + 1) *
          ((ell : ℝ) - t + 1) * ((t : ℝ) - r + 1) := by
        positivity
      have hprod_le :
          (2 * ((ell : ℝ) - t + 1)) *
              ((r + 1) * ((t : ℝ) - r + 1)) ≤
            4 * (r + 1) * ((ell : ℝ) - t + 1) *
              ((t : ℝ) - r + 1) := by
        calc
          (2 * ((ell : ℝ) - t + 1)) *
              ((r + 1) * ((t : ℝ) - r + 1)) =
              2 * ((r + 1) * ((ell : ℝ) - t + 1) *
                ((t : ℝ) - r + 1)) := by ring
          _ ≤ 4 * ((r + 1) * ((ell : ℝ) - t + 1) *
              ((t : ℝ) - r + 1)) := by
            exact mul_le_mul_of_nonneg_right (by norm_num) hP
          _ = 4 * (r + 1) * ((ell : ℝ) - t + 1) *
              ((t : ℝ) - r + 1) := by ring
      have htarget := hprod.trans hprod_le
      norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at htarget ⊢
      exact htarget
  have htr : j ≤ t - r + j := by omega
  have hchoose_symm : Nat.choose (t - r + j) (t - r) =
      Nat.choose (t - r + j) j := by
    have h := Nat.choose_symm (n := t - r + j) (k := j) htr
    simpa using h
  rw [hchoose_symm]
  have hratio := hchooseRatio (ell - (t - r)) (t - r + j) j htr
  have hden_eq : t - r + j + 1 - j = t - r + 1 := by omega
  rw [hden_eq] at hratio
  have hpow := pow_le_pow_left₀ (by positivity) hbase j
  have hzpos : 0 < claim82Zeta ell t := by
    have hzt : 0 < ell - t + 1 := by omega
    have hztR : (0 : ℝ) < (ell - t + 1 : ℕ) := by exact_mod_cast hzt
    have htR' : (0 : ℝ) < t := by
      exact_mod_cast (lt_of_lt_of_le hrpos hrt)
    dsimp [claim82Zeta]
    apply lt_min
    · norm_num
    · exact div_pos htR' hztR
  have hAone : (1 : ℝ) ≤ ((4 * (r + 1) : ℕ) : ℝ) := by
    norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hrR : (0 : ℝ) ≤ r := by positivity
    nlinarith
  have hpowexp := pow_le_pow_right₀ hAone hj
  calc
    (Nat.choose (ell - (t - r)) j : ℝ) /
          (Nat.choose (t - r + j) j : ℝ) ≤
        (((ell - (t - r) : ℕ) : ℝ) /
          ((t - r + 1 : ℕ) : ℝ)) ^ j := hratio
    _ ≤ (((4 * (r + 1) : ℕ) : ℝ) /
        claim82Zeta ell t) ^ j := hpow
    _ = (((4 * (r + 1) : ℕ) : ℝ) ^ j) /
        (claim82Zeta ell t) ^ j := by rw [div_pow]
    _ ≤ (((4 * (r + 1) : ℕ) : ℝ) ^ r) /
        (claim82Zeta ell t) ^ j := by
      exact div_le_div_of_nonneg_right hpowexp (by positivity)

/-- DFH25 Claim 4.4: the expected good-but-not-excellent mass at level `j` is
controlled by the original exact-level disagreement. -/
theorem claim82_relativeGoodNotExcellent_bound :
    ∃ C : ℕ → ℝ,
      (∀ d, 0 < C d) ∧
      ∀ (m ell t r j : ℕ) (gamma : ℝ) (Alpha : Type*)
        [Fintype Alpha] [Nonempty Alpha]
        (_hm : 0 < m) (_hell : 0 < ell) (_hrpos : 0 < r),
        j ≤ r → r ≤ t → t < ell → ell ≤ m →
        (_hgamma : 0 ≤ gamma) →
        (F : claim82ExactFamily m ell r Alpha) →
        Probability.eventProb (fun q : claim82AgreementSample m ell t =>
          claim82ExactDisagreement F q) ≤ gamma →
        Probability.eventProb (fun p : claim82RelativeSample m ell t r =>
          claim82RelativeGoodNotExcellent (j := j) F p) ≤
          C r * gamma / (claim82Zeta ell t) ^ j :=
  let C : ℕ → ℝ := fun d =>
    2 * (4 : ℝ) ^ d * ((4 * (d + 1) : ℕ) : ℝ) ^ d
  ⟨C,
  (fun d => by
    dsimp [C]
    positivity),
  fun m ell t r j gamma Alpha [Fintype Alpha] [Nonempty Alpha]
      _hm _hell _hrpos hj hrt htell hellm _hgamma F hOrig => by
    have hdown :
        Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
          claim82ExactDisagreement F q) ≤
          (2 : ℝ) ^ (r - j) * gamma := by
      by_cases hsmall : r ≤ t - (r - j)
      · have hiter := claim82_relativeDisagreement_iterated_le
          (m := m) (ell := ell) (t := t) (r := r) (j := r - j)
          _hrpos (by omega) htell hellm hsmall F
        have hs : t - (r - j) = t - r + j := by omega
        rw [hs] at hiter
        calc
          Probability.eventProb (fun q : claim82AgreementSample m ell (t - r + j) =>
              claim82ExactDisagreement F q) ≤
              (2 : ℝ) ^ (r - j) *
                Probability.eventProb (fun q : claim82AgreementSample m ell t =>
                  claim82ExactDisagreement F q) := hiter
          _ ≤ (2 : ℝ) ^ (r - j) * gamma := by
            exact mul_le_mul_of_nonneg_left hOrig (by positivity)
      · have hfalse : ∀ q : claim82AgreementSample m ell (t - r + j),
            ¬ claim82ExactDisagreement F q := by
          intro q hbad
          apply hbad
          intro W
          have hTcard : q.1.1.1.card = t - r + j :=
            (Finset.mem_powersetCard.mp q.1.1.2).2
          have hle : r ≤ t - r + j := by
            have hcards : W.1.card ≤ q.1.1.1.card :=
              Finset.card_le_card W.2.1
            simpa [W.2.2, hTcard] using hcards
          exact (hsmall (by omega)).elim
        have hevent :
            (fun q : claim82AgreementSample m ell (t - r + j) =>
              claim82ExactDisagreement F q) = (fun _ => False) := by
          funext q
          apply propext
          exact ⟨hfalse q, False.elim⟩
        rw [hevent, Probability.eventProb_false]
        positivity
    have hratio := claim82_relative_choose_ratio_le_zeta
      (ell := ell) (t := t) (r := r) (j := j) _hrpos hj hrt htell
    have hdenpos :
        0 < (Nat.choose (t - r + j) (t - r) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hcr : (Nat.choose r j : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast Nat.choose_le_two_pow r j
    have hp : (2 : ℝ) ^ (r - j) ≤ (2 : ℝ) ^ r := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hfactor :
        2 * (2 : ℝ) ^ (r - j) * (Nat.choose r j : ℝ) ≤
          2 * (4 : ℝ) ^ r := by
      calc
        2 * (2 : ℝ) ^ (r - j) * (Nat.choose r j : ℝ) ≤
            2 * (2 : ℝ) ^ (r - j) * (2 : ℝ) ^ r := by
          exact mul_le_mul_of_nonneg_left hcr (by positivity)
        _ = 2 * (2 : ℝ) ^ r * (2 : ℝ) ^ (r - j) := by ring
        _ ≤ 2 * (2 : ℝ) ^ r * (2 : ℝ) ^ r := by
          exact mul_le_mul_of_nonneg_left hp (by positivity)
        _ = 2 * ((2 : ℝ) ^ r * (2 : ℝ) ^ r) := by ring
        _ = 2 * ((2 * 2 : ℝ) ^ r) := by rw [mul_pow]
        _ = 2 * (4 : ℝ) ^ r := by norm_num
    have hrewrite :
        2 * (Nat.choose (ell - (t - r)) j : ℝ) *
            ((Nat.choose r j : ℝ) /
              (Nat.choose (t - r + j) (t - r) : ℝ)) *
            (2 : ℝ) ^ (r - j) =
          (2 * (2 : ℝ) ^ (r - j) * (Nat.choose r j : ℝ)) *
            ((Nat.choose (ell - (t - r)) j : ℝ) /
              (Nat.choose (t - r + j) (t - r) : ℝ)) := by
      field_simp [ne_of_gt hdenpos]
    have hcoef :
        2 * (Nat.choose (ell - (t - r)) j : ℝ) *
            ((Nat.choose r j : ℝ) /
              (Nat.choose (t - r + j) (t - r) : ℝ)) *
            (2 : ℝ) ^ (r - j) ≤
          C r / (claim82Zeta ell t) ^ j := by
      calc
        2 * (Nat.choose (ell - (t - r)) j : ℝ) *
              ((Nat.choose r j : ℝ) /
                (Nat.choose (t - r + j) (t - r) : ℝ)) *
              (2 : ℝ) ^ (r - j) =
            (2 * (2 : ℝ) ^ (r - j) * (Nat.choose r j : ℝ)) *
              ((Nat.choose (ell - (t - r)) j : ℝ) /
                (Nat.choose (t - r + j) (t - r) : ℝ)) := hrewrite
        _ ≤ (2 * (4 : ℝ) ^ r) *
              ((Nat.choose (ell - (t - r)) j : ℝ) /
                (Nat.choose (t - r + j) (t - r) : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hfactor (by positivity)
        _ ≤ (2 * (4 : ℝ) ^ r) *
              (((4 * (r + 1) : ℕ) : ℝ) ^ r /
                (claim82Zeta ell t) ^ j) := by
          exact mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = C r / (claim82Zeta ell t) ^ j := by
          dsimp [C]
          ring
    have hAgg := claim82_relativeGoodNotExcellent_aggregate
      (m := m) (ell := ell) (t := t) (r := r) (j := j)
      F hj hrt htell hellm
    calc
      Probability.eventProb (fun p : claim82RelativeSample m ell t r =>
          claim82RelativeGoodNotExcellent (j := j) F p) ≤
          2 * (Nat.choose (ell - (t - r)) j : ℝ) *
            ((Nat.choose r j : ℝ) /
              (Nat.choose (t - r + j) (t - r) : ℝ)) *
            Probability.eventProb (fun q : claim82AgreementSample m ell
                (t - r + j) => claim82ExactDisagreement F q) := hAgg
      _ ≤ 2 * (Nat.choose (ell - (t - r)) j : ℝ) *
            ((Nat.choose r j : ℝ) /
              (Nat.choose (t - r + j) (t - r) : ℝ)) *
            ((2 : ℝ) ^ (r - j) * gamma) := by
        exact mul_le_mul_of_nonneg_left hdown (by positivity)
      _ = (2 * (Nat.choose (ell - (t - r)) j : ℝ) *
            ((Nat.choose r j : ℝ) /
              (Nat.choose (t - r + j) (t - r) : ℝ)) *
            (2 : ℝ) ^ (r - j)) * gamma := by ring
      _ ≤ (C r / (claim82Zeta ell t) ^ j) * gamma := by
        exact mul_le_mul_of_nonneg_right hcoef _hgamma
      _ = C r * gamma / (claim82Zeta ell t) ^ j := by ring
  ⟩

/-- The level-`j` bad outside sets of the vector-valued recursion: `j`-subsets `L` of the
complement of `U` such that fewer than half of the extensions of `U` containing `L` are
`(j - 1)`-excellent. These are the bad supports of the reverse-union-bound argument (DFH25
Claim 4.5). -/
def claim82RelativeVectorBadOutside
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : Finset (Fin m)) : Prop :=
  L ⊆ (Finset.univ : Finset (Fin m)) \ U.1 ∧
    L.card = j ∧
    2 * ((Finset.univ : Finset (claim82RelativeExtension (ell := ell) U)).filter
      (fun R => L ⊆ R.1.1 ∧
        (claim82RelativeVectorStateFamily F U (j - 1)).excellent
          (j - 1) (le_refl (j - 1)) R)).card <
      ((Finset.univ : Finset (claim82RelativeExtension (ell := ell) U)).filter
        (fun R => L ⊆ R.1.1)).card

lemma claim82_relativeVectorNotGood_subset_badOutside_or_previousNotExcellent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (hj : 0 < j) :
    ∀ S : claim82RelativeExtension (ell := ell) U,
      ¬ (claim82RelativeVectorStateFamily F U j).good
          j (le_refl j) S →
        (¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
            (j - 1) (le_refl (j - 1)) S) ∨
          ∃ L : Finset (Fin m),
            claim82RelativeVectorBadOutside (j := j) F U L ∧
              L ⊆ S.1.1 := by
  intro S hS
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  subst j
  change ¬ (claim82RelativeVectorStateStep F U k
    (claim82RelativeVectorStateFamily F U k)).good
      (k + 1) (le_refl (k + 1)) S at hS
  dsimp [claim82RelativeVectorStateStep] at hS
  have hnot : ¬ k + 1 ≤ k := by omega
  simp only [dite_eq_right hnot] at hS
  by_cases hprev :
      (claim82RelativeVectorStateFamily F U k).excellent
        k (le_refl k) S
  · right
    have hex : ∃ L : claim82RelativeAddedOutside (j := k + 1) U,
        L.1 ⊆ S.1.1 \ U.1 ∧
          2 * ((Finset.univ : Finset (claim82RelativeExtension
            (ell := ell) U)).filter
            (fun R => L.1 ⊆ R.1.1 ∧
              (claim82RelativeVectorStateFamily F U k).excellent
                k (le_refl k) R)).card <
            ((Finset.univ : Finset (claim82RelativeExtension
              (ell := ell) U)).filter
              (fun R => L.1 ⊆ R.1.1)).card := by
      by_contra hno
      exact hS ⟨hprev, hno⟩
    obtain ⟨L, hLsub, hLbad⟩ := hex
    refine ⟨L.1, ?_, ?_⟩
    · exact ⟨L.2.1, L.2.2, by simpa using hLbad⟩
    · exact hLsub.trans Finset.sdiff_subset
  · exact Or.inl hprev

lemma claim82_relativeVectorNotGood_eventProb_le_badOutside_add_previousNotExcellent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (hj : 0 < j) :
    Probability.eventProb
        (fun S : claim82RelativeExtension (ell := ell) U =>
          ¬ (claim82RelativeVectorStateFamily F U j).good
            j (le_refl j) S) ≤
      Probability.eventProb
        (fun S : claim82RelativeExtension (ell := ell) U =>
          ∃ L : Finset (Fin m),
            claim82RelativeVectorBadOutside (j := j) F U L ∧
              L ⊆ S.1.1) +
      Probability.eventProb
        (fun S : claim82RelativeExtension (ell := ell) U =>
          ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
            (j - 1) (le_refl (j - 1)) S) := by
  calc
    Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ¬ (claim82RelativeVectorStateFamily F U j).good
              j (le_refl j) S) ≤
        Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            (∃ L : Finset (Fin m),
              claim82RelativeVectorBadOutside (j := j) F U L ∧
                L ⊆ S.1.1) ∨
            ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
              (j - 1) (le_refl (j - 1)) S) := by
      apply Probability.eventProb_mono
      intro S hS
      rcases claim82_relativeVectorNotGood_subset_badOutside_or_previousNotExcellent
          F U hj S hS with hprev | hbad
      · exact Or.inr hprev
      · exact Or.inl hbad
    _ ≤ Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ∃ L : Finset (Fin m),
              claim82RelativeVectorBadOutside (j := j) F U L ∧
                L ⊆ S.1.1) +
        Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
              (j - 1) (le_refl (j - 1)) S) := by
      exact Probability.eventProb_or_le _ _

/-- The scalar analogue of `claim82RelativeVectorBadOutside`, for the scalar recursion
`claim82RelativeStateFamily`. -/
def claim82RelativeBadOutside
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : Finset (Fin m)) : Prop :=
  L ⊆ (Finset.univ : Finset (Fin m)) \ U.1 ∧
    L.card = j ∧
    2 * ((Finset.univ : Finset (claim82Carrier m ell)).filter
      (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1 ∧
        (claim82RelativeStateFamily F U (j - 1)).excellent
          (j - 1) (le_refl (j - 1)) R)).card <
      ((Finset.univ : Finset (claim82Carrier m ell)).filter
        (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1)).card

lemma claim82_relativeNotGood_subset_badOutside_or_previousNotExcellent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (hj : 0 < j) :
    ∀ S : claim82RelativeExtension (ell := ell) U,
      ¬ (claim82RelativeStateFamily F U j).good j (le_refl j) S.1 →
        (¬ (claim82RelativeStateFamily F U (j - 1)).excellent
            (j - 1) (le_refl (j - 1)) S.1) ∨
          ∃ L : Finset (Fin m),
            claim82RelativeBadOutside (j := j) F U L ∧ L ⊆ S.1 := by
  intro S hS
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  subst j
  change ¬ (claim82RelativeStateStep F U k
    (claim82RelativeStateFamily F U k)).good
      (k + 1) (le_refl (k + 1)) S.1 at hS
  dsimp [claim82RelativeStateStep] at hS
  have hnot : ¬ k + 1 ≤ k := by omega
  simp only [dite_eq_right hnot] at hS
  by_cases hprev :
      (claim82RelativeStateFamily F U k).excellent k (le_refl k) S.1
  · right
    have hex : ∃ L : Finset (Fin m),
        L ⊆ S.1 \ U.1 ∧ L.card = k + 1 ∧
          2 * ((Finset.univ : Finset (claim82Carrier m ell)).filter
            (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1 ∧
              (claim82RelativeStateFamily F U k).excellent
                k (le_refl k) R)).card <
            ((Finset.univ : Finset (claim82Carrier m ell)).filter
              (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1)).card := by
      by_contra hno
      exact hS ⟨hprev, hno⟩
    obtain ⟨L, hLsub, hLcard, hLbad⟩ := hex
    refine ⟨L, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have hx' := hLsub hx
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx').2⟩
      · exact hLcard
      · simpa using hLbad
    · intro x hx
      exact (Finset.mem_sdiff.mp (hLsub hx)).1
  · exact Or.inl hprev

lemma claim82_relativeNotGood_eventProb_le_badOutside_add_previousNotExcellent
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (hj : 0 < j) :
    Probability.eventProb
        (fun S : claim82RelativeExtension (ell := ell) U =>
          ¬ (claim82RelativeStateFamily F U j).good j (le_refl j) S.1) ≤
      Probability.eventProb
        (fun S : claim82RelativeExtension (ell := ell) U =>
          ∃ L : Finset (Fin m),
            claim82RelativeBadOutside (j := j) F U L ∧ L ⊆ S.1) +
      Probability.eventProb
        (fun S : claim82RelativeExtension (ell := ell) U =>
          ¬ (claim82RelativeStateFamily F U (j - 1)).excellent
            (j - 1) (le_refl (j - 1)) S.1) := by
  calc
    Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ¬ (claim82RelativeStateFamily F U j).good j (le_refl j) S.1) ≤
        Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            (∃ L : Finset (Fin m),
              claim82RelativeBadOutside (j := j) F U L ∧ L ⊆ S.1) ∨
            ¬ (claim82RelativeStateFamily F U (j - 1)).excellent
              (j - 1) (le_refl (j - 1)) S.1) := by
      apply Probability.eventProb_mono
      intro S hS
      rcases claim82_relativeNotGood_subset_badOutside_or_previousNotExcellent
          F U hj S hS with hprev | hbad
      · exact Or.inr hprev
      · exact Or.inl hbad
    _ ≤ Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ∃ L : Finset (Fin m),
              claim82RelativeBadOutside (j := j) F U L ∧ L ⊆ S.1) +
        Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ¬ (claim82RelativeStateFamily F U (j - 1)).excellent
              (j - 1) (le_refl (j - 1)) S.1) := by
      exact Probability.eventProb_or_le _ _

lemma claim82_relativeVectorBadOutside_previousNotExcellent_half
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : Finset (Fin m))
    (hL : claim82RelativeVectorBadOutside (j := j) F U L) :
    (1 : ℝ) / 2 ≤
      Probability.eventProb
        (fun R : {R : claim82RelativeExtension (ell := ell) U // L ⊆ R.1.1} =>
          ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
            (j - 1) (le_refl (j - 1)) R.1) := by
  classical
  let Omega : Type :=
    {R : claim82RelativeExtension (ell := ell) U // L ⊆ R.1.1}
  let allCount :=
    ((Finset.univ : Finset (claim82RelativeExtension (ell := ell) U)).filter
      (fun R => L ⊆ R.1.1)).card
  let rawAll : Finset (claim82RelativeExtension (ell := ell) U) :=
    Finset.univ.filter (fun R => L ⊆ R.1.1)
  let : Fintype rawAll := Fintype.subtype rawAll (fun R => by simp)
  let eAll : Omega ≃ rawAll :=
    { toFun := fun R => ⟨R.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, R.2⟩⟩
      invFun := fun R => ⟨R.1, (Finset.mem_filter.mp R.2).2⟩
      left_inv := by intro R; rfl
      right_inv := by intro R; rfl }
  have hAllCard : Fintype.card Omega = allCount := by
    rw [Fintype.card_congr eAll, Fintype.card_coe]
  let goodCount :=
    ((Finset.univ : Finset (claim82RelativeExtension (ell := ell) U)).filter
      (fun R => L ⊆ R.1.1 ∧
        (claim82RelativeVectorStateFamily F U (j - 1)).excellent
          (j - 1) (le_refl (j - 1)) R)).card
  let rawGood : Finset (claim82RelativeExtension (ell := ell) U) :=
    Finset.univ.filter (fun R => L ⊆ R.1.1 ∧
      (claim82RelativeVectorStateFamily F U (j - 1)).excellent
        (j - 1) (le_refl (j - 1)) R)
  let : Fintype rawGood := Fintype.subtype rawGood (fun R => by simp)
  let eGood : {R : Omega //
      (claim82RelativeVectorStateFamily F U (j - 1)).excellent
        (j - 1) (le_refl (j - 1)) R.1} ≃ rawGood :=
    { toFun := fun R => ⟨R.1.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, R.1.2, R.2⟩⟩
      invFun := fun R =>
        ⟨⟨R.1, (Finset.mem_filter.mp R.2).2.1⟩,
          (Finset.mem_filter.mp R.2).2.2⟩
      left_inv := by intro R; rfl
      right_inv := by intro R; rfl }
  have hGoodCard : Fintype.card {R : Omega //
      (claim82RelativeVectorStateFamily F U (j - 1)).excellent
        (j - 1) (le_refl (j - 1)) R.1} = goodCount := by
    rw [Fintype.card_congr eGood, Fintype.card_coe]
  have hineq : 2 * goodCount < allCount := by
    simpa [claim82RelativeVectorBadOutside, goodCount, allCount] using hL.2.2
  have hAllPos : 0 < allCount := by omega
  have hOmegaNonempty : Nonempty Omega := by
    obtain ⟨R, hR⟩ := Finset.card_pos.mp (show 0 < allCount by exact hAllPos)
    have hR' := Finset.mem_filter.mp hR
    exact ⟨⟨R, hR'.2⟩⟩
  let : Nonempty Omega := hOmegaNonempty
  have hprob : Probability.eventProb
      (fun R : Omega =>
        (claim82RelativeVectorStateFamily F U (j - 1)).excellent
          (j - 1) (le_refl (j - 1)) R.1) =
      (goodCount : ℝ) / allCount := by
    rw [Probability.eventProb_eq_filter_card_div, ← Fintype.card_subtype,
      hGoodCard, hAllCard]
  have hAllPosR : (0 : ℝ) < allCount := by exact_mod_cast hAllPos
  have hineqR : 2 * (goodCount : ℝ) < allCount := by exact_mod_cast hineq
  have hratio : (goodCount : ℝ) / allCount < (1 : ℝ) / 2 := by
    rw [div_lt_iff₀ hAllPosR]
    nlinarith
  have hfinal : (1 : ℝ) / 2 ≤ Probability.eventProb
      (fun R : Omega =>
        ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
          (j - 1) (le_refl (j - 1)) R.1) := by
    rw [Probability.eventProb_not_eq_one_sub, hprob]
    nlinarith
  simpa [Omega] using hfinal

lemma claim82_relativeBadOutside_previousNotExcellent_half
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (L : Finset (Fin m))
    (hL : claim82RelativeBadOutside (j := j) F U L) :
    (1 : ℝ) / 2 ≤
      Probability.eventProb
        (fun R : {R : claim82RelativeExtension (ell := ell) U // L ⊆ R.1} =>
          ¬ (claim82RelativeStateFamily F U (j - 1)).excellent
            (j - 1) (le_refl (j - 1)) R.1.1) := by
  classical
  let Omega : Type :=
    {R : claim82RelativeExtension (ell := ell) U // L ⊆ R.1}
  let allCount :=
    ((Finset.univ : Finset (claim82Carrier m ell)).filter
      (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1)).card
  let rawAll : Finset (claim82Carrier m ell) :=
    Finset.univ.filter (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1)
  let : Fintype rawAll := Fintype.subtype rawAll (fun R => by simp)
  let eAll : Omega ≃ rawAll :=
    { toFun := fun R => ⟨R.1.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, R.1.2, R.2⟩⟩
      invFun := fun R => ⟨⟨R.1, (Finset.mem_filter.mp R.2).2.1⟩,
        (Finset.mem_filter.mp R.2).2.2⟩
      left_inv := by intro R; rfl
      right_inv := by intro R; rfl }
  have hAllCard : Fintype.card Omega = allCount := by
    rw [Fintype.card_congr eAll, Fintype.card_coe]
  let goodCount :=
    ((Finset.univ : Finset (claim82Carrier m ell)).filter
      (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1 ∧
        (claim82RelativeStateFamily F U (j - 1)).excellent
          (j - 1) (le_refl (j - 1)) R)).card
  let rawGood : Finset (claim82Carrier m ell) :=
    Finset.univ.filter (fun R => U.1 ⊆ R.1 ∧ L ⊆ R.1 ∧
      (claim82RelativeStateFamily F U (j - 1)).excellent
        (j - 1) (le_refl (j - 1)) R)
  let : Fintype rawGood := Fintype.subtype rawGood (fun R => by simp)
  let eGood : {R : Omega //
      (claim82RelativeStateFamily F U (j - 1)).excellent
        (j - 1) (le_refl (j - 1)) R.1.1} ≃ rawGood :=
    { toFun := fun R => ⟨R.1.1.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, R.1.1.2, R.1.2, R.2⟩⟩
      invFun := fun R =>
        ⟨⟨⟨R.1, (Finset.mem_filter.mp R.2).2.1⟩,
            (Finset.mem_filter.mp R.2).2.2.1⟩,
          (Finset.mem_filter.mp R.2).2.2.2⟩
      left_inv := by intro R; rfl
      right_inv := by intro R; rfl }
  have hGoodCard : Fintype.card {R : Omega //
      (claim82RelativeStateFamily F U (j - 1)).excellent
        (j - 1) (le_refl (j - 1)) R.1.1} = goodCount := by
    rw [Fintype.card_congr eGood, Fintype.card_coe]
  have hineq : 2 * goodCount < allCount := by
    simpa [claim82RelativeBadOutside, goodCount, allCount] using hL.2.2
  have hAllPos : 0 < allCount := by omega
  have hOmegaNonempty : Nonempty Omega := by
    obtain ⟨R, hR⟩ := Finset.card_pos.mp (show 0 < allCount by exact hAllPos)
    have hR' := Finset.mem_filter.mp hR
    exact ⟨⟨⟨R, hR'.2.1⟩, hR'.2.2⟩⟩
  let : Nonempty Omega := hOmegaNonempty
  have hprob : Probability.eventProb
      (fun R : Omega =>
        (claim82RelativeStateFamily F U (j - 1)).excellent
          (j - 1) (le_refl (j - 1)) R.1.1) =
      (goodCount : ℝ) / allCount := by
    rw [Probability.eventProb_eq_filter_card_div, ← Fintype.card_subtype,
      hGoodCard, hAllCard]
  have hAllPosR : (0 : ℝ) < allCount := by exact_mod_cast hAllPos
  have hineqR : 2 * (goodCount : ℝ) < allCount := by exact_mod_cast hineq
  have hratio : (goodCount : ℝ) / allCount < (1 : ℝ) / 2 := by
    rw [div_lt_iff₀ hAllPosR]
    nlinarith
  have hfinal : (1 : ℝ) / 2 ≤ Probability.eventProb
      (fun R : Omega =>
        ¬ (claim82RelativeStateFamily F U (j - 1)).excellent
          (j - 1) (le_refl (j - 1)) R.1.1) := by
    rw [Probability.eventProb_not_eq_one_sub, hprob]
    nlinarith
  simpa [Omega] using hfinal

lemma claim82_relativeVectorBadOutside_reverseUnion_level
    {j : ℕ} (hjpos : 0 < j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m ell t r : ℕ) (Alpha : Type*) [Fintype Alpha] [Nonempty Alpha]
        (_hm : 0 < m) (_hell : 0 < ell) (_hrpos : 0 < r),
        j ≤ r → r ≤ t → t < ell → ell ≤ m →
        (F : claim82ExactFamily m ell r Alpha) →
        (U : claim82Carrier m (t - r)) →
        Probability.eventProb
            (fun S : claim82RelativeExtension (ell := ell) U =>
              ∃ L : Finset (Fin m),
                claim82RelativeVectorBadOutside (j := j) F U L ∧ L ⊆ S.1.1) ≤
          C * Probability.eventProb
            (fun S : claim82RelativeExtension (ell := ell) U =>
              ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
                (j - 1) (le_refl (j - 1)) S) := by
  obtain ⟨C, hCpos, hC⟩ :=
    uniformSlice_reverseUnion (d := j) (c := (1 : ℝ) / 2)
      hjpos (by norm_num) (by norm_num)
  refine ⟨C, hCpos, ?_⟩
  intro m ell t r Alpha instF instN hm hell hrpos hjr hrt htell hellm F U
  classical
  let Cground : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)) \ U.1
  let e : Fin (m - (t - r)) ≃ Cground :=
    claim82_complement_equiv_fin U
  let f : Fin (m - (t - r)) → Fin m := fun x => (e x).1
  have hf : Function.Injective f := by
    intro x y hxy
    apply e.injective
    exact Subtype.ext hxy
  have hfrange : ∀ x : Fin m, x ∈ Cground ↔ x ∈ Set.range f := by
    intro x
    constructor
    · intro hx
      let y : Cground := ⟨x, hx⟩
      exact ⟨e.symm y, by simp [f, y]⟩
    · rintro ⟨y, rfl⟩
      exact (e y).2
  let eU := claim82_relativeExtension_equiv_uniformSlice
    hrt (Nat.le_of_lt htell) U
  have happly (S : claim82RelativeExtension (ell := ell) U) :
      (eU S).1 =
        (S.1.1 \ U.1).preimage f (hf.injOn) := by
    change ((S.1.1 \ U.1).preimage f (hf.injOn) :
      Finset (Fin (m - (t - r)))) = _
    rfl
  have hLfilter (L : Finset (Fin m))
      (hL : claim82RelativeVectorBadOutside (j := j) F U L) :
      L.filter (fun x => x ∈ Set.range f) = L := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      exact Finset.mem_filter.mpr ⟨hx,
        (hfrange x).1 (show x ∈ Cground from hL.1 hx)⟩
  let H : Finset (Finset (Fin (m - (t - r)))) :=
    ((Finset.univ : Finset (Finset (Fin m))).filter
      (fun L => claim82RelativeVectorBadOutside (j := j) F U L)).image
      (fun L => L.preimage f (hf.injOn))
  have hD : uniformSliceDUniform (d := j) H := by
    intro I hI
    rcases Finset.mem_image.mp hI with ⟨L, hLmem, hLI⟩
    have hL := (Finset.mem_filter.mp hLmem).2
    calc
      I.card = (L.preimage f (hf.injOn)).card := by rw [← hLI]
      _ = (L.filter (fun x => x ∈ Set.range f)).card :=
        Finset.card_preimage L f (hf.injOn)
      _ = L.card := by rw [hLfilter L hL]
      _ = j := hL.2.1
  let Eext : claim82RelativeExtension (ell := ell) U → Prop := fun S =>
    ∃ L : Finset (Fin m),
      claim82RelativeVectorBadOutside (j := j) F U L ∧ L ⊆ S.1.1
  let Eres : uniformSlice (m - (t - r)) (ell - (t - r)) → Prop :=
    fun R => uniformSliceHit H R
  have hsubset (L : Finset (Fin m))
      (hL : claim82RelativeVectorBadOutside (j := j) F U L)
      (S : claim82RelativeExtension (ell := ell) U) :
      L ⊆ S.1.1 ↔
        L.preimage f (hf.injOn) ⊆ (eU S).1 := by
    constructor
    · intro hLS x hx
      have hfxL : f x ∈ L := Finset.mem_preimage.mp hx
      change x ∈ (S.1.1 \ U.1).preimage f (hf.injOn)
      apply Finset.mem_preimage.mpr
      exact Finset.mem_sdiff.mpr
        ⟨hLS hfxL, (Finset.mem_sdiff.mp (hL.1 hfxL)).2⟩
    · intro hP y hy
      have hyC : y ∈ Cground := by
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hL.1 hy)).2⟩
      obtain ⟨x, hxf⟩ := (hfrange y).1 hyC
      have hxP : x ∈ L.preimage f (hf.injOn) := by
        apply Finset.mem_preimage.mpr
        simpa [hxf] using hy
      have hxS : x ∈ (eU S).1 := hP hxP
      have hxS' : x ∈ (S.1.1 \ U.1).preimage f (hf.injOn) := by
        rw [← happly]
        exact hxS
      have hxfS : f x ∈ S.1.1 \ U.1 := Finset.mem_preimage.mp hxS'
      simpa [hxf] using (Finset.mem_sdiff.mp hxfS).1
  have hEprob : Probability.eventProb Eext = Probability.eventProb Eres := by
    apply Probability.eventProb_equiv eU
    intro S
    constructor
    · rintro ⟨L, hL, hLS⟩
      refine ⟨L.preimage f (hf.injOn), ?_, ?_⟩
      · apply Finset.mem_image.mpr
        refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩, rfl⟩
      · exact (hsubset L hL S).1 hLS
    · rintro ⟨I, hIH, hIR⟩
      rcases Finset.mem_image.mp hIH with ⟨L, hLmem, hLI⟩
      have hL := (Finset.mem_filter.mp hLmem).2
      refine ⟨L, hL, (hsubset L hL S).2 ?_⟩
      simpa [hLI] using hIR
  let Yext : claim82RelativeExtension (ell := ell) U → Prop := fun S =>
    ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
      (j - 1) (le_refl (j - 1)) S
  let Yres : uniformSlice (m - (t - r)) (ell - (t - r)) → Prop :=
    fun R => Yext (eU.symm R)
  have hYprob : Probability.eventProb Yext = Probability.eventProb Yres := by
    apply Probability.eventProb_equiv eU
    intro S
    simp [Yres]
  have hYres : ∀ I ∈ H,
      (1 : ℝ) / 2 ≤ Probability.eventProb
        (fun R : {R : uniformSlice (m - (t - r)) (ell - (t - r)) //
          I ⊆ R.1} => Yres R.1) := by
    intro I hIH
    rcases Finset.mem_image.mp hIH with ⟨L, hLmem, hLI⟩
    have hL := (Finset.mem_filter.mp hLmem).2
    have hto : ∀ S : {S : claim82RelativeExtension (ell := ell) U //
        L ⊆ S.1.1}, I ⊆ (eU S.1).1 := by
      intro S
      simpa [hLI] using (hsubset L hL S.1).1 S.2
    have hinv : ∀ R : {R : uniformSlice (m - (t - r)) (ell - (t - r)) //
        I ⊆ R.1}, L ⊆ (eU.symm R.1).1.1 := by
      intro R
      apply (hsubset L hL (eU.symm R.1)).2
      simpa [hLI] using R.2
    let eFiber :
        {S : claim82RelativeExtension (ell := ell) U // L ⊆ S.1.1} ≃
          {R : uniformSlice (m - (t - r)) (ell - (t - r)) // I ⊆ R.1} :=
      { toFun := fun S => ⟨eU S.1, hto S⟩
        invFun := fun R => ⟨eU.symm R.1, hinv R⟩
        left_inv := by
          intro S
          apply Subtype.ext
          simp
        right_inv := by
          intro R
          apply Subtype.ext
          simp }
    have hhalf := claim82_relativeVectorBadOutside_previousNotExcellent_half
      F U L hL
    have htransport :
        Probability.eventProb
            (fun S : {S : claim82RelativeExtension (ell := ell) U //
              L ⊆ S.1.1} => Yext S.1) =
          Probability.eventProb
            (fun R : {R : uniformSlice (m - (t - r)) (ell - (t - r)) //
              I ⊆ R.1} => Yres R.1) := by
      apply Probability.eventProb_equiv eFiber
      intro S
      change Yext S.1 ↔ Yext (eU.symm (eU S.1))
      simp
    exact hhalf.trans_eq htransport
  have hKle : j ≤ ell - (t - r) := by omega
  have hKpos : 0 < ell - (t - r) := by omega
  have hKN : ell - (t - r) ≤ m - (t - r) := by omega
  have hrev := hC hKle hKpos hKN H hD Yres hYres
  rw [← hEprob, ← hYprob] at hrev
  exact hrev

/-- DFH25 Claim 4.5 for the vector-valued recursion: for a fixed `U` and `0 < j ≤ r`, the
probability that an extension of `U` is not `j`-good is at most `C r` times the probability that
it is not `(j - 1)`-excellent. -/
theorem claim82_relativeVectorNotGood_bound :
    ∃ C : ℕ → ℝ,
      (∀ d, 0 < C d) ∧
      ∀ (m ell t r j : ℕ) (Alpha : Type*) [Fintype Alpha] [Nonempty Alpha]
        (_hm : 0 < m) (_hell : 0 < ell) (_hrpos : 0 < r),
        0 < j → j ≤ r → r ≤ t → t < ell → ell ≤ m →
        (F : claim82ExactFamily m ell r Alpha) →
        (U : claim82Carrier m (t - r)) →
        Probability.eventProb
            (fun S : claim82RelativeExtension U =>
              ¬ (claim82RelativeVectorStateFamily F U j).good
                j (le_refl j) S) ≤
          C r * Probability.eventProb
            (fun S : claim82RelativeExtension U =>
              ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
                (j - 1) (le_refl (j - 1)) S) := by
  classical
  let Cbase : ℕ → ℝ := fun d =>
    if hd : 0 < d then
      Classical.choose
        (claim82_relativeVectorBadOutside_reverseUnion_level (j := d) hd)
    else 1
  have hCbase_pos : ∀ d, 0 < d → 0 < Cbase d := by
    intro d hd
    dsimp [Cbase]
    rw [dite_eq_left hd]
    exact (Classical.choose_spec
      (claim82_relativeVectorBadOutside_reverseUnion_level (j := d) hd)).1
  let C : ℕ → ℝ := fun r =>
    2 + ∑ d ∈ Finset.Icc 1 r, Cbase d
  have hCpos : ∀ d, 0 < C d := by
    intro d
    dsimp [C]
    have hsum : 0 ≤ ∑ i ∈ Finset.Icc 1 d, Cbase i := by
      apply Finset.sum_nonneg
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
      exact (hCbase_pos i (by omega)).le
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro m ell t r j Alpha instF instN hm hell hrpos hj hjr hrt htell hellm F U
  have hsplit := claim82_relativeVectorNotGood_eventProb_le_badOutside_add_previousNotExcellent
    F U hj
  have hlevel := Classical.choose_spec
    (claim82_relativeVectorBadOutside_reverseUnion_level (j := j) hj)
  let pbad : ℝ := (Probability.eventProb
    (fun S : claim82RelativeExtension (ell := ell) U =>
      ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
        (j - 1) (le_refl (j - 1)) S))
  have hbad0 := hlevel.2 m ell t r Alpha hm hell hrpos hjr hrt htell hellm F U
  have hbad :
      Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ∃ L : Finset (Fin m),
              claim82RelativeVectorBadOutside (j := j) F U L ∧ L ⊆ S.1.1) ≤
        Cbase j * pbad := by
    simpa [Cbase, hj, pbad] using hbad0
  have hsum_nonneg : ∀ i ∈ Finset.Icc 1 r, 0 ≤ Cbase i := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
    exact (hCbase_pos i (by omega)).le
  have hjmem : j ∈ Finset.Icc 1 r := by
    exact Finset.mem_Icc.mpr ⟨by omega, hjr⟩
  have hsingle : Cbase j ≤ ∑ i ∈ Finset.Icc 1 r, Cbase i := by
    exact Finset.single_le_sum hsum_nonneg hjmem
  have hcoef : Cbase j + 1 ≤ C r := by
    dsimp [C]
    linarith
  have hfinal : Cbase j * pbad + pbad ≤ C r * pbad := by
    calc
      Cbase j * pbad + pbad = (Cbase j + 1) * pbad := by ring
      _ ≤ C r * pbad :=
        mul_le_mul_of_nonneg_right hcoef (Probability.eventProb_nonneg _)
  calc
    Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ¬ (claim82RelativeVectorStateFamily F U j).good
              j (le_refl j) S) ≤
        Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ∃ L : Finset (Fin m),
              claim82RelativeVectorBadOutside (j := j) F U L ∧ L ⊆ S.1.1) + pbad := by
      simpa [pbad] using hsplit
    _ ≤ Cbase j * pbad + pbad := add_le_add_left hbad pbad
    _ ≤ C r * pbad := hfinal
    _ = C r * Probability.eventProb
        (fun S : claim82RelativeExtension (ell := ell) U =>
          ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
            (j - 1) (le_refl (j - 1)) S) := by rfl

lemma claim82_relativeBadOutside_reverseUnion_level
    {j : ℕ} (hjpos : 0 < j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m ell t r : ℕ) (Alpha : Type*) [Fintype Alpha] [Nonempty Alpha]
        (_hm : 0 < m) (_hell : 0 < ell) (_hrpos : 0 < r),
        j ≤ r → r ≤ t → t < ell → ell ≤ m →
        (F : claim82ExactFamily m ell r Alpha) →
        (U : claim82Carrier m (t - r)) →
        Probability.eventProb
            (fun S : claim82RelativeExtension (ell := ell) U =>
              ∃ L : Finset (Fin m),
                claim82RelativeBadOutside (j := j) F U L ∧ L ⊆ S.1) ≤
          C * Probability.eventProb
            (fun S : claim82RelativeExtension (ell := ell) U =>
              ¬ (claim82RelativeStateFamily F U (j - 1)).excellent
                (j - 1) (le_refl (j - 1)) S.1) := by
  obtain ⟨C, hCpos, hC⟩ :=
    uniformSlice_reverseUnion (d := j) (c := (1 : ℝ) / 2)
      hjpos (by norm_num) (by norm_num)
  refine ⟨C, hCpos, ?_⟩
  intro m ell t r Alpha instF instN hm hell hrpos hjr hrt htell hellm F U
  classical
  let Cground : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)) \ U.1
  let e : Fin (m - (t - r)) ≃ Cground :=
    claim82_complement_equiv_fin U
  let f : Fin (m - (t - r)) → Fin m := fun x => (e x).1
  have hf : Function.Injective f := by
    intro x y hxy
    apply e.injective
    exact Subtype.ext hxy
  have hfrange : ∀ x : Fin m, x ∈ Cground ↔ x ∈ Set.range f := by
    intro x
    constructor
    · intro hx
      let y : Cground := ⟨x, hx⟩
      exact ⟨e.symm y, by simp [f, y]⟩
    · rintro ⟨y, rfl⟩
      exact (e y).2
  let eU := claim82_relativeExtension_equiv_uniformSlice
    hrt (Nat.le_of_lt htell) U
  have happly (S : claim82RelativeExtension (ell := ell) U) :
      (eU S).1 =
        (S.1.1 \ U.1).preimage f (hf.injOn) := by
    change ((S.1.1 \ U.1).preimage f (hf.injOn) :
      Finset (Fin (m - (t - r)))) = _
    rfl
  have hLfilter (L : Finset (Fin m))
      (hL : claim82RelativeBadOutside (j := j) F U L) :
      L.filter (fun x => x ∈ Set.range f) = L := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      exact Finset.mem_filter.mpr ⟨hx,
        (hfrange x).1 (show x ∈ Cground from hL.1 hx)⟩
  let H : Finset (Finset (Fin (m - (t - r)))) :=
    ((Finset.univ : Finset (Finset (Fin m))).filter
      (fun L => claim82RelativeBadOutside (j := j) F U L)).image
      (fun L => L.preimage f (hf.injOn))
  have hD : uniformSliceDUniform (d := j) H := by
    intro I hI
    rcases Finset.mem_image.mp hI with ⟨L, hLmem, hLI⟩
    have hL := (Finset.mem_filter.mp hLmem).2
    calc
      I.card = (L.preimage f (hf.injOn)).card := by rw [← hLI]
      _ = (L.filter (fun x => x ∈ Set.range f)).card :=
        Finset.card_preimage L f (hf.injOn)
      _ = L.card := by rw [hLfilter L hL]
      _ = j := hL.2.1
  let Eext : claim82RelativeExtension (ell := ell) U → Prop := fun S =>
    ∃ L : Finset (Fin m),
      claim82RelativeBadOutside (j := j) F U L ∧ L ⊆ S.1
  let Eres : uniformSlice (m - (t - r)) (ell - (t - r)) → Prop :=
    fun R => uniformSliceHit H R
  have hsubset (L : Finset (Fin m))
      (hL : claim82RelativeBadOutside (j := j) F U L)
      (S : claim82RelativeExtension (ell := ell) U) :
      L ⊆ S.1 ↔
        L.preimage f (hf.injOn) ⊆ (eU S).1 := by
    constructor
    · intro hLS x hx
      have hfxL : f x ∈ L := Finset.mem_preimage.mp hx
      change x ∈ (S.1.1 \ U.1).preimage f (hf.injOn)
      apply Finset.mem_preimage.mpr
      exact Finset.mem_sdiff.mpr
        ⟨hLS hfxL, (Finset.mem_sdiff.mp (hL.1 hfxL)).2⟩
    · intro hP y hy
      have hyC : y ∈ Cground := by
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hL.1 hy)).2⟩
      obtain ⟨x, hxf⟩ := (hfrange y).1 hyC
      have hxP : x ∈ L.preimage f (hf.injOn) := by
        apply Finset.mem_preimage.mpr
        simpa [hxf] using hy
      have hxS : x ∈ (eU S).1 := hP hxP
      have hxS' : x ∈ (S.1.1 \ U.1).preimage f (hf.injOn) := by
        rw [← happly]
        exact hxS
      have hxfS : f x ∈ S.1.1 \ U.1 := Finset.mem_preimage.mp hxS'
      simpa [hxf] using (Finset.mem_sdiff.mp hxfS).1
  have hEprob : Probability.eventProb Eext = Probability.eventProb Eres := by
    apply Probability.eventProb_equiv eU
    intro S
    constructor
    · rintro ⟨L, hL, hLS⟩
      refine ⟨L.preimage f (hf.injOn), ?_, ?_⟩
      · apply Finset.mem_image.mpr
        refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩, rfl⟩
      · exact (hsubset L hL S).1 hLS
    · rintro ⟨I, hIH, hIR⟩
      rcases Finset.mem_image.mp hIH with ⟨L, hLmem, hLI⟩
      have hL := (Finset.mem_filter.mp hLmem).2
      refine ⟨L, hL, (hsubset L hL S).2 ?_⟩
      simpa [hLI] using hIR
  let Yext : claim82RelativeExtension (ell := ell) U → Prop := fun S =>
    ¬ (claim82RelativeStateFamily F U (j - 1)).excellent
      (j - 1) (le_refl (j - 1)) S.1
  let Yres : uniformSlice (m - (t - r)) (ell - (t - r)) → Prop :=
    fun R => Yext (eU.symm R)
  have hYprob : Probability.eventProb Yext = Probability.eventProb Yres := by
    apply Probability.eventProb_equiv eU
    intro S
    simp [Yres]
  have hYres : ∀ I ∈ H,
      (1 : ℝ) / 2 ≤ Probability.eventProb
        (fun R : {R : uniformSlice (m - (t - r)) (ell - (t - r)) //
          I ⊆ R.1} => Yres R.1) := by
    intro I hIH
    rcases Finset.mem_image.mp hIH with ⟨L, hLmem, hLI⟩
    have hL := (Finset.mem_filter.mp hLmem).2
    have hto : ∀ S : {S : claim82RelativeExtension (ell := ell) U // L ⊆ S.1},
        I ⊆ (eU S.1).1 := by
      intro S
      simpa [hLI] using (hsubset L hL S.1).1 S.2
    have hinv : ∀ R : {R : uniformSlice (m - (t - r)) (ell - (t - r)) //
        I ⊆ R.1},
        L ⊆ (eU.symm R.1).1 := by
      intro R
      apply (hsubset L hL (eU.symm R.1)).2
      simpa [hLI] using R.2
    let eFiber :
        {S : claim82RelativeExtension (ell := ell) U // L ⊆ S.1} ≃
          {R : uniformSlice (m - (t - r)) (ell - (t - r)) // I ⊆ R.1} :=
      { toFun := fun S => ⟨eU S.1, hto S⟩
        invFun := fun R => ⟨eU.symm R.1, hinv R⟩
        left_inv := by
          intro S
          apply Subtype.ext
          simp
        right_inv := by
          intro R
          apply Subtype.ext
          simp }
    have hhalf := claim82_relativeBadOutside_previousNotExcellent_half
      F U L hL
    have htransport :
        Probability.eventProb
            (fun S : {S : claim82RelativeExtension (ell := ell) U // L ⊆ S.1} =>
              Yext S.1) =
          Probability.eventProb
            (fun R : {R : uniformSlice (m - (t - r)) (ell - (t - r)) //
              I ⊆ R.1} => Yres R.1) := by
      apply Probability.eventProb_equiv eFiber
      intro S
      change Yext S.1 ↔ Yext (eU.symm (eU S.1))
      simp
    exact hhalf.trans_eq htransport
  have hKle : j ≤ ell - (t - r) := by omega
  have hKpos : 0 < ell - (t - r) := by omega
  have hKN : ell - (t - r) ≤ m - (t - r) := by omega
  have hrev := hC hKle hKpos hKN H hD Yres hYres
  rw [← hEprob, ← hYprob] at hrev
  exact hrev

/-- DFH25 Claim 4.5 for the scalar recursion `claim82RelativeStateFamily`: for a fixed `U`, the
probability that an extension is not `j`-good is at most `C r` times the probability that it is
not `(j - 1)`-excellent, by the reverse union bound. The proof of `claim82_relativeDecoding` uses
the vector-valued form `claim82_relativeVectorNotGood_bound`. -/
theorem claim82_relativeNotGood_bound :
    ∃ C : ℕ → ℝ,
      (∀ d, 0 < C d) ∧
      ∀ (m ell t r j : ℕ) (Alpha : Type*) [Fintype Alpha] [Nonempty Alpha]
        (_hm : 0 < m) (_hell : 0 < ell) (_hrpos : 0 < r),
        0 < j → j ≤ r → r ≤ t → t < ell → ell ≤ m →
        (F : claim82ExactFamily m ell r Alpha) →
        (U : claim82Carrier m (t - r)) →
        Probability.eventProb
            (fun S : claim82RelativeExtension U =>
              ¬ (claim82RelativeStateFamily F U j).good j (le_refl j) S.1) ≤
          C r * Probability.eventProb
            (fun S : claim82RelativeExtension U =>
              ¬ (claim82RelativeStateFamily F U (j - 1)).excellent
                (j - 1) (le_refl (j - 1)) S.1) := by
  classical
  let Cbase : ℕ → ℝ := fun d =>
    if hd : 0 < d then
      Classical.choose
        (claim82_relativeBadOutside_reverseUnion_level (j := d) hd)
    else 1
  have hCbase_pos : ∀ d, 0 < d → 0 < Cbase d := by
    intro d hd
    dsimp [Cbase]
    rw [dite_eq_left hd]
    exact (Classical.choose_spec
      (claim82_relativeBadOutside_reverseUnion_level (j := d) hd)).1
  let C : ℕ → ℝ := fun r =>
    2 + ∑ d ∈ Finset.Icc 1 r, Cbase d
  have hCpos : ∀ d, 0 < C d := by
    intro d
    dsimp [C]
    have hsum : 0 ≤ ∑ i ∈ Finset.Icc 1 d, Cbase i := by
      apply Finset.sum_nonneg
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
      exact (hCbase_pos i (by omega)).le
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro m ell t r j Alpha instF instN hm hell hrpos hj hjr hrt htell hellm F U
  have hsplit := claim82_relativeNotGood_eventProb_le_badOutside_add_previousNotExcellent
    F U hj
  have hlevel := Classical.choose_spec
    (claim82_relativeBadOutside_reverseUnion_level (j := j) hj)
  let pbad : ℝ := (Probability.eventProb
    (fun S : claim82RelativeExtension (ell := ell) U =>
      ¬ (claim82RelativeStateFamily F U (j - 1)).excellent
        (j - 1) (le_refl (j - 1)) S.1))
  have hbad0 := hlevel.2 m ell t r Alpha hm hell hrpos hjr hrt htell hellm F U
  have hbad :
      Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ∃ L : Finset (Fin m),
              claim82RelativeBadOutside (j := j) F U L ∧ L ⊆ S.1) ≤
        Cbase j * pbad := by
    simpa [Cbase, hj, pbad] using hbad0
  have hsum_nonneg : ∀ i ∈ Finset.Icc 1 r, 0 ≤ Cbase i := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
    exact (hCbase_pos i (by omega)).le
  have hjmem : j ∈ Finset.Icc 1 r := by
    exact Finset.mem_Icc.mpr ⟨by omega, hjr⟩
  have hsingle : Cbase j ≤ ∑ i ∈ Finset.Icc 1 r, Cbase i := by
    exact Finset.single_le_sum hsum_nonneg hjmem
  have hcoef : Cbase j + 1 ≤ C r := by
    dsimp [C]
    linarith
  have hfinal : Cbase j * pbad + pbad ≤ C r * pbad := by
    calc
      Cbase j * pbad + pbad = (Cbase j + 1) * pbad := by ring
      _ ≤ C r * pbad :=
        mul_le_mul_of_nonneg_right hcoef (Probability.eventProb_nonneg _)
  calc
    Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ¬ (claim82RelativeStateFamily F U j).good j (le_refl j) S.1) ≤
        Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ∃ L : Finset (Fin m),
              claim82RelativeBadOutside (j := j) F U L ∧ L ⊆ S.1) + pbad := by
      simpa [pbad] using hsplit
    _ ≤ Cbase j * pbad + pbad := add_le_add_left hbad pbad
    _ ≤ C r * pbad := hfinal
    _ = C r * Probability.eventProb
        (fun S : claim82RelativeExtension (ell := ell) U =>
          ¬ (claim82RelativeStateFamily F U (j - 1)).excellent
            (j - 1) (le_refl (j - 1)) S.1) := by rfl

lemma claim82_relativeVectorNotGood_sample_bound
    :
    ∃ C : ℕ → ℝ,
      (∀ d, 0 < C d) ∧
      ∀ (m ell t r : ℕ) (Alpha : Type*) [Fintype Alpha] [Nonempty Alpha]
        (_hm : 0 < m) (_hell : 0 < ell) (_hrpos : 0 < r),
        r ≤ t → t < ell → ell ≤ m →
        (F : claim82ExactFamily m ell r Alpha) →
        (j : ℕ) → 0 < j → j ≤ r →
        Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ (claim82RelativeVectorStateFamily F p.1.1 j).good
              j (le_refl j)
              ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) ≤
          C r * Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ (claim82RelativeVectorStateFamily F p.1.1 (j - 1)).excellent
              (j - 1) (le_refl (j - 1))
              ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) := by
  obtain ⟨C, hCpos, hC⟩ := claim82_relativeVectorNotGood_bound
  refine ⟨C, hCpos, ?_⟩
  intro m ell t r Alpha instF instN hm hell hrpos hrt htell hellm F j hj hjr
  have hgood := claim82_relativeSample_eventProb_eq_avg_extension
    (hrt := hrt) (htell := htell) (hellm := hellm)
    (E := fun p : claim82RelativeSample m ell t r =>
      ¬ (claim82RelativeVectorStateFamily F p.1.1 j).good
        j (le_refl j) ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩)
  have hex := claim82_relativeSample_eventProb_eq_avg_extension
    (hrt := hrt) (htell := htell) (hellm := hellm)
    (E := fun p : claim82RelativeSample m ell t r =>
      ¬ (claim82RelativeVectorStateFamily F p.1.1 (j - 1)).excellent
        (j - 1) (le_refl (j - 1))
        ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩)
  have hfixed : ∀ U : claim82Carrier m (t - r),
      Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ¬ (claim82RelativeVectorStateFamily F U j).good
              j (le_refl j) S) ≤
        C r * Probability.eventProb
          (fun S : claim82RelativeExtension (ell := ell) U =>
            ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
              (j - 1) (le_refl (j - 1)) S) := by
    intro U
    exact hC m ell t r j Alpha (by omega) (by omega) (by omega)
      hj hjr hrt htell hellm F U
  calc
    Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ (claim82RelativeVectorStateFamily F p.1.1 j).good
              j (le_refl j)
              ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) =
        Probability.avg (fun U : claim82Carrier m (t - r) =>
          Probability.eventProb (fun S : claim82RelativeExtension (ell := ell) U =>
            ¬ (claim82RelativeVectorStateFamily F U j).good
              j (le_refl j) S)) := by
      simpa using hgood
    _ ≤ Probability.avg (fun U : claim82Carrier m (t - r) =>
          C r * Probability.eventProb
            (fun S : claim82RelativeExtension (ell := ell) U =>
              ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
                (j - 1) (le_refl (j - 1)) S)) :=
      Probability.avg_le_avg hfixed
    _ = C r * Probability.avg (fun U : claim82Carrier m (t - r) =>
          Probability.eventProb
            (fun S : claim82RelativeExtension (ell := ell) U =>
              ¬ (claim82RelativeVectorStateFamily F U (j - 1)).excellent
                (j - 1) (le_refl (j - 1)) S)) := by
      rw [Probability.avg_mul_left]
    _ = C r * Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ (claim82RelativeVectorStateFamily F p.1.1 (j - 1)).excellent
              (j - 1) (le_refl (j - 1))
              ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) := by
      rw [← hex]

lemma claim82_relativeVectorNotExcellent_split
    {m ell t r j : ℕ} {Alpha : Type*}
    [Fintype Alpha] [Nonempty Alpha]
    (F : claim82ExactFamily m ell r Alpha) :
    Probability.eventProb
        (fun p : claim82RelativeSample m ell t r =>
          ¬ (claim82RelativeVectorStateFamily F p.1.1 j).excellent
            j (le_refl j)
            ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) ≤
      Probability.eventProb
        (fun p : claim82RelativeSample m ell t r =>
          ¬ (claim82RelativeVectorStateFamily F p.1.1 j).good
            j (le_refl j)
            ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) +
      Probability.eventProb
        (fun p : claim82RelativeSample m ell t r =>
          claim82RelativeGoodNotExcellent (j := j) F p) := by
  calc
    Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ (claim82RelativeVectorStateFamily F p.1.1 j).excellent
              j (le_refl j)
              ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) ≤
        Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            (¬ (claim82RelativeVectorStateFamily F p.1.1 j).good
                j (le_refl j)
                ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) ∨
              ((claim82RelativeVectorStateFamily F p.1.1 j).good
                j (le_refl j)
                ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩ ∧
                ¬ (claim82RelativeVectorStateFamily F p.1.1 j).excellent
                  j (le_refl j)
                  ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩)) := by
      apply Probability.eventProb_mono
      intro p hp
      by_cases hg :
          (claim82RelativeVectorStateFamily F p.1.1 j).good
            j (le_refl j)
            ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩
      · exact Or.inr ⟨hg, hp⟩
      · exact Or.inl hg
    _ ≤ Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ (claim82RelativeVectorStateFamily F p.1.1 j).good
              j (le_refl j)
              ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) +
        Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            (claim82RelativeVectorStateFamily F p.1.1 j).good
              j (le_refl j)
              ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩ ∧
              ¬ (claim82RelativeVectorStateFamily F p.1.1 j).excellent
                j (le_refl j)
                ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) :=
      Probability.eventProb_or_le _ _
    _ = Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ (claim82RelativeVectorStateFamily F p.1.1 j).good
              j (le_refl j)
              ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) +
        Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            claim82RelativeGoodNotExcellent (j := j) F p) := by
      congr 1

/-- The numerical endpoint used after the `j+1`-term coupling union bound. -/
lemma claim82_succ_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
      calc
        n + 1 + 1 ≤ 2 * (n + 1) := by omega
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- DFH25 Claim 4.3: lowering the common-set size by `j` costs at most a factor `2^j` in the
exact-level disagreement probability. The proof iterates the one-step coupling. -/
theorem claim82_relativeDisagreement_downgrade :
    ∀ (m ell t r j : ℕ) (gamma : ℝ) (Alpha : Type*) [Fintype Alpha]
      (_hm : 0 < m) (_hell : 0 < ell) (_hrpos : 0 < r),
      j ≤ r → r ≤ t → t < ell → ell ≤ m →
      (_hgamma : 0 ≤ gamma) →
      (F : claim82ExactFamily m ell r Alpha) →
      Probability.eventProb (fun q : claim82AgreementSample m ell t =>
        claim82ExactDisagreement F q) ≤ gamma →
      Probability.eventProb (fun q : claim82AgreementSample m ell (t - j) =>
        claim82ExactDisagreement F q) ≤ (2 : ℝ) ^ j * gamma := by
  intro m ell t r j gamma Alpha _inst _hm _hell _hrpos hj hrt htell hellm
    hgamma F hOrig
  by_cases hsmall : r ≤ t - j
  · have hiter := claim82_relativeDisagreement_iterated_le
      (m := m) (ell := ell) (t := t) (r := r) (j := j)
      _hrpos hj htell hellm hsmall F
    calc
      Probability.eventProb (fun q : claim82AgreementSample m ell (t - j) =>
          claim82ExactDisagreement F q) ≤
          (2 : ℝ) ^ j *
            Probability.eventProb (fun q : claim82AgreementSample m ell t =>
              claim82ExactDisagreement F q) := hiter
      _ ≤ (2 : ℝ) ^ j * gamma := by
        exact mul_le_mul_of_nonneg_left hOrig (by positivity)
  · have hfalse : ∀ q : claim82AgreementSample m ell (t - j),
        ¬ claim82ExactDisagreement F q := by
      intro q hbad
      apply hbad
      intro C
      have hTcard : q.1.1.1.card = t - j :=
        (Finset.mem_powersetCard.mp q.1.1.2).2
      have hle : r ≤ t - j := by
        have hcards : C.1.card ≤ q.1.1.1.card :=
          Finset.card_le_card C.2.1
        simpa [C.2.2, hTcard] using hcards
      exact (hsmall hle).elim
    have hevent :
        (fun q : claim82AgreementSample m ell (t - j) =>
          claim82ExactDisagreement F q) = (fun _ => False) := by
      funext q
      apply propext
      exact ⟨hfalse q, False.elim⟩
    rw [hevent, Probability.eventProb_false]
    positivity

/-- The vector-valued relative decoder `g_U[L]` is the final state value. -/
noncomputable def claim82RelativeVectorDecoderEnsemble
    {m ell t r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
    (F : claim82ExactFamily m ell r Alpha) :
    ∀ U : claim82Carrier m (t - r),
      ∀ L : claim82RelativeVectorLevel (j := r) U,
        claim82RelativeVectorLevelInside U L → Alpha := by
  letI : Nonempty Alpha :=
    claim82_exactFamily_nonempty
      (hrt.trans (Nat.le_of_lt htell)) hellm F
  exact fun U L D =>
    (claim82RelativeVectorStateFamily F U r).value L D

/-- The vector decoder as a global exact-support function `g_U`: an `r`-set `C` is evaluated at
the outside set `C \ U` and the inside support `C ∩ U`. -/
noncomputable def claim82RelativeVectorGlobalDecoder
    {m ell t r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (C : claim82GlobalExactSupport m r) : Alpha := by
  let j : ℕ := (C.1 \ U.1).card
  have hj : j ≤ r := by
    dsimp [j]
    calc
      (C.1 \ U.1).card ≤ C.1.card :=
        Finset.card_le_card Finset.sdiff_subset
      _ = r := C.2
  have hLsub :
      C.1 \ U.1 ⊆ (Finset.univ : Finset (Fin m)) \ U.1 := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  let Lraw : claim82RelativeAddedOutside (j := j) U :=
    ⟨C.1 \ U.1, hLsub, rfl⟩
  let q : {q : ℕ // q ≤ r ∧ q ≤ r} := ⟨j, hj, hj⟩
  let Lv : claim82RelativeVectorLevel (j := r) U := ⟨q, Lraw⟩
  let Draw : Finset (Fin m) := C.1 \ Lraw.1
  have hDsub : Draw ⊆ U.1 := by
    intro x hx
    have hxC : x ∈ C.1 := (Finset.mem_sdiff.mp hx).1
    by_contra hxU
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_sdiff.mpr ⟨hxC, hxU⟩)
  have hDcard : Draw.card = r - j := by
    change (C.1 \ (C.1 \ U.1)).card = r - j
    rw [Finset.card_sdiff_of_subset Finset.sdiff_subset, C.2]
  let D : claim82RelativeVectorLevelInside U Lv :=
    ⟨Draw, hDsub, hDcard⟩
  exact claim82RelativeVectorDecoderEnsemble hrt htell hellm F U Lv D

/-- Vector-valued agreement of the local family `F` with a decoder family `G` on a relative
sample `(U, S)`: for every outside set `L ⊆ S` of level at most `r`, the restriction function
`D ↦ F S (D ∪ L)` equals `G U L`. -/
def claim82RelativeVectorAgree
    {m ell t r : ℕ} {Alpha : Type*}
    (F : claim82ExactFamily m ell r Alpha)
    (G : ∀ U : claim82Carrier m (t - r),
      ∀ L : claim82RelativeVectorLevel (j := r) U,
        claim82RelativeVectorLevelInside U L → Alpha)
    (p : claim82RelativeSample m ell t r) : Prop :=
  let U : claim82Carrier m (t - r) := p.1.1
  let S : claim82RelativeExtension (ell := ell) U :=
    ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩
  ∀ L : claim82RelativeVectorLevel (j := r) U,
    ∀ hLS : L.2.1 ⊆ S.1.1,
      (fun D : claim82RelativeVectorLevelInside U L =>
        claim82RelativeVectorValueAt F U L D S hLS) =
      (fun D : claim82RelativeVectorLevelInside U L => G U L D)

lemma claim82_relativeVectorAgree_of_excellent
    {m ell t r : ℕ} {Alpha : Type*} [Fintype Alpha] [Nonempty Alpha]
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
    (F : claim82ExactFamily m ell r Alpha)
    (p : claim82RelativeSample m ell t r)
    (hExcellent :
      (claim82RelativeVectorStateFamily F p.1.1 r).excellent
        r (le_refl r)
        ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) :
    claim82RelativeVectorAgree F
      (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) p := by
  dsimp [claim82RelativeVectorAgree,
    claim82RelativeVectorDecoderEnsemble]
  intro L hLS
  exact claim82_relativeVectorStateFamily_excellent_agrees
    F p.1.1 ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩ hExcellent L hLS

/-- Agreement of the vector decoder on `(U,S)` evaluates to agreement with the
global exact-support decoder `g_U` on every support contained in `S`. -/
lemma claim82_relativeVectorGlobalDecoder_eq_of_agree
    {m ell t r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
    (F : claim82ExactFamily m ell r Alpha)
    (U : claim82Carrier m (t - r))
    (S : claim82Carrier m ell)
    (hUS : U.1 ⊆ S.1)
    (C : claim82GlobalExactSupport m r)
    (hCS : C.1 ⊆ S.1)
    (hp :
      claim82RelativeVectorAgree F
        (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) ⟨(U, S),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUS⟩⟩) :
    F S ⟨C.1, ⟨hCS, C.2⟩⟩ =
      claim82RelativeVectorGlobalDecoder hrt htell hellm F U C := by
  let j : ℕ := (C.1 \ U.1).card
  have hj : j ≤ r := by
    dsimp [j]
    calc
      (C.1 \ U.1).card ≤ C.1.card :=
        Finset.card_le_card Finset.sdiff_subset
      _ = r := C.2
  have hLsub :
      C.1 \ U.1 ⊆ (Finset.univ : Finset (Fin m)) \ U.1 := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  let Lraw : claim82RelativeAddedOutside (j := j) U :=
    ⟨C.1 \ U.1, hLsub, rfl⟩
  let q : {q : ℕ // q ≤ r ∧ q ≤ r} := ⟨j, hj, hj⟩
  let Lv : claim82RelativeVectorLevel (j := r) U := ⟨q, Lraw⟩
  let Draw : Finset (Fin m) := C.1 \ Lraw.1
  have hDsub : Draw ⊆ U.1 := by
    intro x hx
    have hxC : x ∈ C.1 := (Finset.mem_sdiff.mp hx).1
    by_contra hxU
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_sdiff.mpr ⟨hxC, hxU⟩)
  have hDcard : Draw.card = r - j := by
    change (C.1 \ (C.1 \ U.1)).card = r - j
    rw [Finset.card_sdiff_of_subset Finset.sdiff_subset, C.2]
  let D : claim82RelativeVectorLevelInside U Lv :=
    ⟨Draw, hDsub, hDcard⟩
  have hLS : Lraw.1 ⊆ S.1 := by
    exact Finset.sdiff_subset.trans hCS
  dsimp [claim82RelativeVectorAgree] at hp
  have hfun := hp Lv hLS
  have hDunion : D.1 ∪ Lraw.1 = C.1 := by
    exact claim82_relativeSdiff_sdiff_union C.1 U.1
  have hvalue := congrFun hfun D
  dsimp [claim82RelativeVectorValueAt] at hvalue
  have htransport : ∀ hDS : D.1 ∪ Lraw.1 ⊆ S.1,
      F S (claim82RelativeVectorLiftSupport U Lv D S hDS) =
        F S ⟨C.1, ⟨hCS, C.2⟩⟩ := by
    intro hDS
    congr 1
    apply Subtype.ext
    exact hDunion
  have hvalue' :
      F S ⟨C.1, ⟨hCS, C.2⟩⟩ =
        claim82RelativeVectorDecoderEnsemble hrt htell hellm F U Lv D := by
    exact (htransport _).symm.trans hvalue
  simpa [claim82RelativeVectorGlobalDecoder, j, Lraw, q, Lv, Draw, D]
    using hvalue'

/-- A mismatch of the two global relative decoders on a common carrier forces one of the two
vector-valued relative-agreement predicates to fail. -/
lemma claim82SmallOverlap_pairDisagreement_of_relativeAgree
    {m ell t r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
    (F : claim82ExactFamily m ell r Alpha)
    (U₁ U₂ : claim82Carrier m (t - r))
    (T : claim82Carrier m ell)
    (hU₁T : U₁.1 ⊆ T.1) (hU₂T : U₂.1 ⊆ T.1)
    (hpair : claim82GlobalExactPairDisagreement
      (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
      (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) T) :
    ¬ claim82RelativeVectorAgree F
        (claim82RelativeVectorDecoderEnsemble hrt htell hellm F)
        ⟨(U₁, T), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hU₁T⟩⟩ ∨
      ¬ claim82RelativeVectorAgree F
        (claim82RelativeVectorDecoderEnsemble hrt htell hellm F)
        ⟨(U₂, T), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hU₂T⟩⟩ := by
  classical
  rcases hpair with ⟨C, hCT, hneq⟩
  by_cases h₁ :
      claim82RelativeVectorAgree F
        (claim82RelativeVectorDecoderEnsemble hrt htell hellm F)
        ⟨(U₁, T), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hU₁T⟩⟩
  · right
    intro h₂
    have heq₁ := claim82_relativeVectorGlobalDecoder_eq_of_agree
      hrt htell hellm F U₁ T hU₁T C hCT h₁
    have heq₂ := claim82_relativeVectorGlobalDecoder_eq_of_agree
      hrt htell hellm F U₂ T hU₂T C hCT h₂
    apply hneq
    exact heq₁.symm.trans heq₂
  · exact Or.inl h₁

/-- The common-target pair event is bounded by the two relative-agreement failures, before any
marginal reindex. -/
lemma claim82SmallOverlap_commonTarget_pair_eventProb_le
    {m ell t r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
    (F : claim82ExactFamily m ell r Alpha)
    (U₁ U₂ : claim82Carrier m (t - r)) :
    Probability.eventProb
        (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
          claim82GlobalExactPairDisagreement
            (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
            (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) T.1) ≤
      Probability.eventProb
        (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
          ¬ claim82RelativeVectorAgree F
            (claim82RelativeVectorDecoderEnsemble hrt htell hellm F)
            ⟨(U₁, T.1), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.subset_union_left.trans T.2⟩⟩) +
      Probability.eventProb
        (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
          ¬ claim82RelativeVectorAgree F
            (claim82RelativeVectorDecoderEnsemble hrt htell hellm F)
            ⟨(U₂, T.1), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.subset_union_right.trans T.2⟩⟩) := by
  have hsplit : ∀ T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1},
      claim82GlobalExactPairDisagreement
          (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
          (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) T.1 →
        (¬ claim82RelativeVectorAgree F
            (claim82RelativeVectorDecoderEnsemble hrt htell hellm F)
            ⟨(U₁, T.1), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.subset_union_left.trans T.2⟩⟩) ∨
        (¬ claim82RelativeVectorAgree F
            (claim82RelativeVectorDecoderEnsemble hrt htell hellm F)
            ⟨(U₂, T.1), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.subset_union_right.trans T.2⟩⟩) := by
    intro T hT
    exact claim82SmallOverlap_pairDisagreement_of_relativeAgree
      hrt htell hellm F U₁ U₂ T.1
      (Finset.subset_union_left.trans T.2)
      (Finset.subset_union_right.trans T.2) hT
  calc
    Probability.eventProb
        (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
          claim82GlobalExactPairDisagreement
            (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
            (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) T.1) ≤
        Probability.eventProb
          (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
            (¬ claim82RelativeVectorAgree F
                (claim82RelativeVectorDecoderEnsemble hrt htell hellm F)
                ⟨(U₁, T.1), Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _,
                    Finset.subset_union_left.trans T.2⟩⟩) ∨
              (¬ claim82RelativeVectorAgree F
                (claim82RelativeVectorDecoderEnsemble hrt htell hellm F)
                ⟨(U₂, T.1), Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _,
                    Finset.subset_union_right.trans T.2⟩⟩)) :=
      Probability.eventProb_mono hsplit
    _ ≤
        Probability.eventProb
          (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
            ¬ claim82RelativeVectorAgree F
              (claim82RelativeVectorDecoderEnsemble hrt htell hellm F)
              ⟨(U₁, T.1), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.subset_union_left.trans T.2⟩⟩) +
        Probability.eventProb
          (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
            ¬ claim82RelativeVectorAgree F
              (claim82RelativeVectorDecoderEnsemble hrt htell hellm F)
              ⟨(U₂, T.1), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.subset_union_right.trans T.2⟩⟩) :=
      Probability.eventProb_or_le _ _

set_option maxHeartbeats 1000000 in
/-- The common-target pair mismatch aggregate reduces to the two relative-decoding failure
aggregates. -/
lemma claim82SmallOverlap_pairDisagreement_commonTarget_avg_le_relativeFailure
    {m ell t r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
    (hsmall : 4 * t ≤ ell)
    (F : claim82ExactFamily m ell r Alpha) :
    Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
      Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
        Probability.eventProb
          (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
            claim82GlobalExactPairDisagreement
              (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
              (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) T.1))) ≤
      2 * Probability.eventProb
        (fun p : claim82RelativeSample m ell t r =>
          ¬ claim82RelativeVectorAgree F
            (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) p) := by
  classical
  have hbase : Nonempty (claim82Carrier m (t - r)) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    simp [claim82Carrier]
    exact Nat.choose_pos (by omega)
  let : Nonempty (claim82Carrier m (t - r)) := hbase
  let E : claim82RelativeSample m ell t r → Prop := fun p =>
    ¬ claim82RelativeVectorAgree F
      (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) p
  let firstFailure : claim82Carrier m (t - r) → claim82Carrier m (t - r) → ℝ :=
    fun U₁ U₂ =>
      Probability.eventProb
        (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
          E ⟨(U₁, T.1), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.subset_union_left.trans T.2⟩⟩)
  let secondFailure : claim82Carrier m (t - r) → claim82Carrier m (t - r) → ℝ :=
    fun U₁ U₂ =>
      Probability.eventProb
        (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
          E ⟨(U₂, T.1), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.subset_union_right.trans T.2⟩⟩)
  have hpoint : ∀ U₁ U₂ : claim82Carrier m (t - r),
      Probability.eventProb
          (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
            claim82GlobalExactPairDisagreement
              (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
              (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) T.1) ≤
        firstFailure U₁ U₂ + secondFailure U₁ U₂ := by
    intro U₁ U₂
    simpa [E] using
      (claim82SmallOverlap_commonTarget_pair_eventProb_le
        hrt htell hellm F U₁ U₂)
  have hfirst :
      Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
        Probability.avg (fun U₂ : claim82Carrier m (t - r) => firstFailure U₁ U₂)) =
      Probability.eventProb E := by
    simpa [firstFailure] using
      (claim82_commonTarget_eventProb_eq_relativeSample
        hrt htell hellm hsmall E)
  have hsecond :
      Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
        Probability.avg (fun U₂ : claim82Carrier m (t - r) => secondFailure U₁ U₂)) =
      Probability.eventProb E := by
    let q := secondFailure
    let eSwap : ∀ p : claim82Carrier m (t - r) × claim82Carrier m (t - r),
        {T : claim82Carrier m ell // p.2.1 ∪ p.1.1 ⊆ T.1} ≃
          {T : claim82Carrier m ell // p.1.1 ∪ p.2.1 ⊆ T.1} := fun p =>
      { toFun := fun T => ⟨T.1, by
          simpa [Finset.union_comm] using T.2⟩
        invFun := fun T => ⟨T.1, by
          simpa [Finset.union_comm] using T.2⟩
        left_inv := by intro T; rfl
        right_inv := by intro T; rfl }
    calc
      Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
            Probability.eventProb
              (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
                E ⟨(U₂, T.1), Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Finset.subset_union_right.trans T.2⟩⟩))) =
          Probability.avg (fun p :
              claim82Carrier m (t - r) × claim82Carrier m (t - r) =>
            q p.1 p.2) := by
            symm
            simpa [q, secondFailure] using
              (Probability.avg_prod_eq_avg_avg q)
      _ = Probability.avg (fun p :
              claim82Carrier m (t - r) × claim82Carrier m (t - r) =>
            q p.2 p.1) := by
            exact (Probability.avg_equiv (Equiv.prodComm
              (claim82Carrier m (t - r)) (claim82Carrier m (t - r)))
              (fun p : claim82Carrier m (t - r) × claim82Carrier m (t - r) =>
                q p.1 p.2)).symm
      _ = Probability.avg (fun p :
              claim82Carrier m (t - r) × claim82Carrier m (t - r) =>
            Probability.eventProb
              (fun T : {T : claim82Carrier m ell //
                  p.1.1 ∪ p.2.1 ⊆ T.1} =>
                E ⟨(p.1, T.1), Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _,
                    Finset.subset_union_left.trans T.2⟩⟩)) := by
            apply congrArg Probability.avg
            funext p
            dsimp [q, secondFailure]
            apply Probability.eventProb_equiv (eSwap p)
            intro T
            rfl
      _ = Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          Probability.avg (fun U₂ : claim82Carrier m (t - r) => firstFailure U₁ U₂)) := by
            exact Probability.avg_prod_eq_avg_avg firstFailure
      _ = Probability.eventProb E := hfirst
  calc
    Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
        Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
          Probability.eventProb
            (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
              claim82GlobalExactPairDisagreement
                (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
                (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) T.1))) ≤
        Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
            firstFailure U₁ U₂ + secondFailure U₁ U₂)) := by
      apply Probability.avg_le_avg
      intro U₁
      apply Probability.avg_le_avg
      intro U₂
      exact hpoint U₁ U₂
    _ = Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          (Probability.avg (fun U₂ : claim82Carrier m (t - r) => firstFailure U₁ U₂)) +
            Probability.avg (fun U₂ : claim82Carrier m (t - r) => secondFailure U₁ U₂)) := by
      apply congrArg Probability.avg
      funext U₁
      rw [Probability.avg_add]
    _ = Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          Probability.avg (fun U₂ : claim82Carrier m (t - r) => firstFailure U₁ U₂)) +
          Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
            Probability.avg (fun U₂ : claim82Carrier m (t - r) => secondFailure U₁ U₂)) := by
      rw [Probability.avg_add]
    _ = Probability.eventProb E + Probability.eventProb E := by
      rw [hfirst, hsecond]
    _ = 2 * Probability.eventProb E := by ring

set_option maxHeartbeats 1000000 in
/-- The outer sewing source is bounded by the common-target relative-failure
aggregate, with the decoder family still averaged over both bases. -/
lemma claim82SmallOverlap_pairDisagreement_outer_relativeFailure
    {m ell t r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrpos : 0 < r) (hrt : r ≤ t) (htell : t < ell)
    (hellm : ell ≤ m) (hsmall : 4 * t ≤ ell)
    (F : claim82ExactFamily m ell r Alpha) :
    Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
      Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
        Probability.eventProb
          (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
            claim82GlobalExactPairDisagreement
              (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
              (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) S.1))) ≤
      (Nat.choose (3 * r) r : ℝ) *
        (2 * Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ claim82RelativeVectorAgree F
              (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) p)) := by
  classical
  let g : claim82Carrier m (t - r) →
      claim82GlobalExactSupport m r → Alpha :=
    fun U => claim82RelativeVectorGlobalDecoder hrt htell hellm F U
  have houter := claim82SmallOverlap_pairDisagreement_outer_coupling
    hrpos hrt htell hellm hsmall g
  have hcommon := claim82SmallOverlap_pairDisagreement_commonTarget_avg_le_relativeFailure
    hrt htell hellm hsmall F
  have hchoose : (0 : ℝ) ≤ Nat.choose (3 * r) r := by
    positivity
  calc
    Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
        Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
          Probability.eventProb
            (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
              claim82GlobalExactPairDisagreement
                (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
                (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) S.1))) ≤
        (Nat.choose (3 * r) r : ℝ) *
          Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
            Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
              Probability.eventProb
                (fun T : {T : claim82Carrier m ell // U₁.1 ∪ U₂.1 ⊆ T.1} =>
                  claim82GlobalExactPairDisagreement
                    (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
                    (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) T.1))) := by
      simpa [g] using houter
    _ ≤ (Nat.choose (3 * r) r : ℝ) *
        (2 * Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ claim82RelativeVectorAgree F
              (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) p)) := by
      exact mul_le_mul_of_nonneg_left hcommon hchoose

/-- Scalar agreement of the local family `F` with a decoder family `G` on a relative sample
`(U, S)`: `F S C = G U C` for every `r`-subset `C ⊆ S`. The relative-decoding theorem
`claim82_relativeDecoding` is stated with `claim82RelativeVectorAgree` instead. -/
def claim82RelativeAgree
    {m ell t r : ℕ} {Alpha : Type*}
    (F : claim82ExactFamily m ell r Alpha)
    (G : claim82Carrier m (t - r) →
      ({C : Finset (Fin m) // C.card = r} → Alpha))
    (p : claim82RelativeSample m ell t r) : Prop :=
  ∀ C : claim82ExactSupport m r p.1.2.1,
    F p.1.2 ⟨C.1, C.2.1, C.2.2⟩ = G p.1.1 ⟨C.1, C.2.2⟩

/-- DFH25 Lemma 4.2.  The vector-valued recursive decoder agrees with the
 local functions outside the terminal excellent event; the level aggregate carries
 the mathematical content of the lemma. -/
theorem claim82_relativeDecoding :
    ∃ κ : ℕ → ℝ,
      (∀ d, 0 < κ d) ∧
      ∀ (m ell t r : ℕ) (gamma : ℝ) (Alpha : Type*) [Fintype Alpha]
        (_hm : 0 < m) (_hell : 0 < ell) (_hrpos : 0 < r)
        (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m)
        (_hgamma : 0 ≤ gamma)
        (F : claim82ExactFamily m ell r Alpha),
        Probability.eventProb (fun q : claim82AgreementSample m ell t =>
          claim82ExactDisagreement F q) ≤ gamma →
        Probability.eventProb (fun p : claim82RelativeSample m ell t r =>
          ¬ claim82RelativeVectorAgree F
            (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) p) ≤
          κ r * gamma / (claim82Zeta ell t) ^ r := by
  obtain ⟨Cgood, hCgood_pos, hCgood⟩ :=
    claim82_relativeVectorNotGood_sample_bound
  obtain ⟨Cbad, hCbad_pos, hCbad⟩ :=
    claim82_relativeGoodNotExcellent_bound
  let κ : ℕ → ℝ := fun d =>
    Cbad d * (Cgood d + 1) ^ d
  refine ⟨κ, ?_, ?_⟩
  · intro d
    dsimp [κ]
    apply mul_pos
    · exact hCbad_pos d
    · exact pow_pos (by linarith [hCgood_pos d]) _
  · intro m ell t r gamma Alpha instAlpha hm hell hrpos hrt htell hellm
      hgamma F hOrig
    let : Nonempty Alpha :=
      claim82_exactFamily_nonempty
        (hrt.trans (Nat.le_of_lt htell)) hellm F
    let z : ℝ := claim82Zeta ell t
    let A : ℕ → ℝ := fun j =>
      Probability.eventProb
        (fun p : claim82RelativeSample m ell t r =>
          ¬ (claim82RelativeVectorStateFamily F p.1.1 j).excellent
            j (le_refl j)
            ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩)
    let B : ℕ → ℝ := fun j =>
      Probability.eventProb
        (fun p : claim82RelativeSample m ell t r =>
          claim82RelativeGoodNotExcellent (j := j) F p)
    let N : ℝ := Cbad r * gamma / z ^ r
    let S : ℕ → ℝ := fun j =>
      (Cgood r + 1) ^ j
    have hzpos : 0 < z := by
      have hdiff : 0 < ell - t + 1 := by omega
      have hdiff' : (0 : ℝ) < (ell - t + 1 : ℕ) := by
        exact_mod_cast hdiff
      have htpos : 0 < t := lt_of_lt_of_le hrpos hrt
      have htpos' : (0 : ℝ) < (t : ℕ) := by
        exact_mod_cast htpos
      dsimp [z, claim82Zeta]
      exact lt_min (by norm_num) (div_pos htpos' hdiff')
    have hzle : z ≤ 1 := by
      dsimp [z, claim82Zeta]
      exact min_le_left _ _
    have hpowle : ∀ n : ℕ, z ^ n ≤ 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ]
          calc
            z ^ n * z ≤ z ^ n * 1 :=
              mul_le_mul_of_nonneg_left hzle (pow_nonneg hzpos.le _)
            _ = z ^ n := by ring
            _ ≤ 1 := ih
    have hpow_down : ∀ j : ℕ, j ≤ r → z ^ r ≤ z ^ j := by
      intro j hj
      have hsplit : r = j + (r - j) := by omega
      rw [hsplit, pow_add]
      calc
        z ^ j * z ^ (r - j) ≤ z ^ j * 1 :=
          mul_le_mul_of_nonneg_left (hpowle (r - j)) (pow_nonneg hzpos.le _)
        _ = z ^ j := by ring
    have hnum_nonneg : 0 ≤ Cbad r * gamma :=
      mul_nonneg (hCbad_pos r).le hgamma
    have hsource : ∀ j : ℕ, j ≤ r →
        Cbad r * gamma / z ^ j ≤ N := by
      intro j hj
      dsimp [N]
      apply (div_le_div_iff₀ (pow_pos hzpos j) (pow_pos hzpos r)).2
      exact mul_le_mul_of_nonneg_left (hpow_down j hj) hnum_nonneg
    have hA0_le_B0 : A 0 ≤ B 0 := by
      dsimp [A, B]
      apply Probability.eventProb_mono
      intro p hp
      have hgood :
          (claim82RelativeVectorStateFamily F p.1.1 0).good
            0 (le_refl 0)
            ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩ := by
        change (claim82RelativeVectorStateBase F p.1.1).good
          0 (le_refl 0) _
        trivial
      simpa [claim82RelativeGoodNotExcellent] using And.intro hgood hp
    have hB0 : B 0 ≤ Cbad r * gamma / z ^ 0 := by
      have h := hCbad m ell t r 0 gamma Alpha hm hell hrpos
        (by omega) hrt htell hellm hgamma F hOrig
      simpa [B, z] using h
    have hA0 : A 0 ≤ N :=
      hA0_le_B0.trans (hB0.trans (hsource 0 (by omega)))
    have hrec : ∀ j : ℕ, 0 < j → j ≤ r →
        A j ≤ Cgood r * A (j - 1) + Cbad r * gamma / z ^ j := by
      intro j hj hjr
      have hsplit := claim82_relativeVectorNotExcellent_split
        (m := m) (ell := ell) (t := t) (r := r) (j := j) F
      have hgood := hCgood m ell t r Alpha hm hell hrpos hrt htell hellm
        F j hj hjr
      have hbad := hCbad m ell t r j gamma Alpha hm hell hrpos hjr
        hrt htell hellm hgamma F hOrig
      calc
        A j ≤
            Probability.eventProb
              (fun p : claim82RelativeSample m ell t r =>
                ¬ (claim82RelativeVectorStateFamily F p.1.1 j).good
                  j (le_refl j)
                  ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩) +
            B j := by
          simpa [A, B] using hsplit
        _ ≤ Cgood r * A (j - 1) + Cbad r * gamma / z ^ j := by
          exact add_le_add
            (by simpa [A] using hgood)
            (by simpa [B, z] using hbad)
    have hbound : ∀ j : ℕ, j ≤ r → A j ≤ N * S j := by
      intro j
      induction j with
      | zero =>
          intro hj
          simpa [S] using hA0
      | succ j ih =>
          intro hsj
          have hjr : j ≤ r := by omega
          have hstep := hrec (j + 1) (by omega) hsj
          have hsource' := hsource (j + 1) hsj
          have hSone : 1 ≤ S j := by
            dsimp [S]
            exact one_le_pow₀ (by linarith [hCgood_pos r])
          have hSsucc : Cgood r * S j + 1 ≤ S (j + 1) := by
            dsimp [S]
            rw [pow_succ]
            nlinarith
          have hNnonneg : 0 ≤ N := by
            dsimp [N]
            exact div_nonneg hnum_nonneg (pow_pos hzpos r).le
          calc
            A (Nat.succ j) ≤
                Cgood r * A j + Cbad r * gamma / z ^ (j + 1) := by
              simpa [Nat.succ_eq_add_one] using hstep
            _ ≤ Cgood r * (N * S j) + N := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left (ih hjr) (hCgood_pos r).le)
                hsource'
            _ = N * (Cgood r * S j + 1) := by
              ring
            _ ≤ N * S (j + 1) :=
              mul_le_mul_of_nonneg_left hSsucc hNnonneg
    have hfinal : A r ≤ N * S r := hbound r (le_refl r)
    have hAgree :
        Probability.eventProb
            (fun p : claim82RelativeSample m ell t r =>
              ¬ claim82RelativeVectorAgree F
                (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) p) ≤
          A r := by
      dsimp [A]
      apply Probability.eventProb_mono
      intro p hp
      by_cases hExcellent :
          (claim82RelativeVectorStateFamily F p.1.1 r).excellent
            r (le_refl r)
            ⟨p.1.2, (Finset.mem_filter.mp p.2).2⟩
      · exact (hp (claim82_relativeVectorAgree_of_excellent
          hrt htell hellm F p hExcellent)).elim
      · exact hExcellent
    calc
      Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ claim82RelativeVectorAgree F
              (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) p) ≤
          A r := hAgree
      _ ≤ N * S r := hfinal
      _ = κ r * gamma / (claim82Zeta ell t) ^ r := by
        dsimp [N, S, κ, z]
        ring

/-- The conditioned sample space is nonempty whenever its subset sizes are
ordered as in Theorem 8.2. -/
theorem claim82_agreementSample_nonempty
    {m ell t : ℕ} (htell : t ≤ ell) (hellm : ell ≤ m) :
    Nonempty (claim82AgreementSample m ell t) := by
  rw [← Fintype.card_pos_iff, claim82_agreementSample_card htell]
  apply Nat.mul_pos
  · exact Nat.choose_pos (by omega)
  · exact pow_pos (Nat.choose_pos (by omega)) 2

/-- The popular vote exists because every support of size at most `d` lies in
some `ell`-carrier, and a finite nonempty collection of values has a
maximizer.  This is the deterministic majority-selection step in DFH25
Theorem 5.1; the agreement estimate is the separate high-dimensional step
below. -/
theorem claim82_existsPopularMajority
    {m ell d : ℕ}
    (hd : d ≤ 3 * ell / 4) (htell : 3 * ell / 4 < ell)
    (hellm : ell ≤ m)
    {Alpha : Type*} [Fintype Alpha]
    (L : claim82LocalFamily m ell d Alpha) :
    ∃ M : claim82Majority m d Alpha, claim82IsPopular L M := by
  classical
  let V : {A : Finset (Fin m) // A.card ≤ d} → Finset Alpha :=
    fun A => Finset.univ.filter
      (fun v => @claim82ValueCount m ell d Alpha L A.1 A.2 v > 0)
  have hV : ∀ A, (V A).Nonempty := by
    intro A
    have hde : d < ell := lt_of_le_of_lt hd htell
    have hAell : A.1.card ≤ ell := A.2.trans (Nat.le_of_lt hde)
    obtain ⟨S, hAS, hScard⟩ :=
      Finset.exists_superset_card_eq (s := A.1) hAell (by simpa using hellm)
    have hS : S ∈ claim82Carrier m ell :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    let S' : claim82Carrier m ell := ⟨S, hS⟩
    let hA' : A.1 ∈ S'.1.powerset.filter (fun C => C.card ≤ d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAS, A.2⟩
    let v : Alpha := L S' ⟨A.1, hA'⟩
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hcount :
        0 < @claim82ValueCount m ell d Alpha L A.1 A.2 v := by
      unfold claim82ValueCount
      rw [Finset.card_pos]
      refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      refine ⟨hAS, ?_⟩
      exact rfl
    exact hcount
  have hmax : ∀ A, ∃ v ∈ V A, ∀ v' ∈ V A,
      @claim82ValueCount m ell d Alpha L A.1 A.2 v' ≤
        @claim82ValueCount m ell d Alpha L A.1 A.2 v :=
    fun A => Finset.exists_max_image (V A)
      (fun v => @claim82ValueCount m ell d Alpha L A.1 A.2 v) (hV A)
  let M : claim82Majority m d Alpha :=
    fun A => Classical.choose (hmax A)
  have hM : ∀ A, M A ∈ V A ∧ ∀ v ∈ V A,
      @claim82ValueCount m ell d Alpha L A.1 A.2 v ≤
        @claim82ValueCount m ell d Alpha L A.1 A.2 (M A) := by
    intro A
    exact Classical.choose_spec (hmax A)
  refine ⟨M, ?_⟩
  intro A v
  by_cases hv : @claim82ValueCount m ell d Alpha L A.1 A.2 v = 0
  · simp [hv]
  · have hvpos : 0 < @claim82ValueCount m ell d Alpha L A.1 A.2 v :=
      Nat.pos_of_ne_zero hv
    have hvV : v ∈ V A := by
      simp [V, hvpos]
    exact (hM A).2 v hvV

/-- A global exact-level decoder differing from the popular vote forces a
half-dense disagreement fiber.  This is the conditional-density step in
DFH25 Theorem 4.1, Part 3. -/
lemma claim82_majority_bad_support_conditional
    {m ell d r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrd : r ≤ d) (hellm : ell ≤ m)
    (L : claim82LocalFamily m ell d Alpha)
    (M : claim82Majority m d Alpha)
    (hM : claim82IsPopular L M)
    (g : claim82GlobalExactSupport m r → Alpha)
    (C : claim82GlobalExactSupport m r)
    (hbad : g C ≠ M ⟨C.1, by simpa [C.2] using hrd⟩)
    (hCell : C.1.card ≤ ell) :
    (1 : ℝ) / 2 ≤
      Probability.eventProb
        (fun S : {S : claim82Carrier m ell // C.1 ⊆ S.1} =>
          L S.1 ⟨C.1, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr S.2,
              by simpa [C.2] using hrd⟩⟩ ≠ g C) := by
  classical
  have hCd : C.1.card ≤ d := by simpa [C.2] using hrd
  let Ω : Type := {S : claim82Carrier m ell // C.1 ⊆ S.1}
  let f : Ω → Alpha := fun S =>
    L S.1 ⟨C.1, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr S.2, hCd⟩⟩
  have hΩ : Nonempty Ω := by
    obtain ⟨S, hCS, hScard⟩ :=
      Finset.exists_superset_card_eq (s := C.1) hCell (by simpa using hellm)
    have hS : S ∈ claim82Carrier m ell :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    exact ⟨⟨⟨S, hS⟩, hCS⟩⟩
  let : Nonempty Ω := hΩ
  have hGcard :
      Fintype.card {S : Ω // f S = g C} =
        claim82ValueCount L C.1 hCd (g C) := by
    simpa [Ω, f] using
      (claim82_valueCount_eq_conditioned_fiber_card
        L C.1 hCd (g C))
  have hMcard :
      Fintype.card {S : Ω // f S = M ⟨C.1, hCd⟩} =
        claim82ValueCount L C.1 hCd (M ⟨C.1, hCd⟩) := by
    simpa [Ω, f] using
      (claim82_valueCount_eq_conditioned_fiber_card
        L C.1 hCd (M ⟨C.1, hCd⟩))
  have hpop :
      claim82ValueCount L C.1 hCd (g C) ≤
        claim82ValueCount L C.1 hCd (M ⟨C.1, hCd⟩) := by
    simpa using hM ⟨C.1, hCd⟩ (g C)
  have hneq : g C ≠ M ⟨C.1, hCd⟩ := hbad
  let gSet : Finset Ω := Finset.univ.filter (fun S => f S = g C)
  let pSet : Finset Ω :=
    Finset.univ.filter (fun S => f S = M ⟨C.1, hCd⟩)
  have hgSetCard :
      gSet.card = Fintype.card {S : Ω // f S = g C} := by
    change (Finset.univ.filter (fun S : Ω => f S = g C)).card = _
    rw [Fintype.card_subtype]
  have hpSetCard :
      pSet.card = Fintype.card
        {S : Ω // f S = M ⟨C.1, hCd⟩} := by
    change (Finset.univ.filter
      (fun S : Ω => f S = M ⟨C.1, hCd⟩)).card = _
    rw [Fintype.card_subtype]
  have hdisj : Disjoint gSet pSet := by
    rw [Finset.disjoint_left]
    intro S hSG hSP
    have hG := (Finset.mem_filter.mp hSG).2
    have hP := (Finset.mem_filter.mp hSP).2
    exact hneq (hG.symm.trans hP)
  have hsum : gSet.card + pSet.card ≤ Fintype.card Ω := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hcardle :
      Fintype.card {S : Ω // f S = g C} ≤
        Fintype.card {S : Ω // f S = M ⟨C.1, hCd⟩} := by
    rw [hGcard, hMcard]
    exact hpop
  have hdouble : 2 * gSet.card ≤ Fintype.card Ω := by
    have hgP : gSet.card ≤ pSet.card := by
      rw [hgSetCard, hpSetCard]
      exact hcardle
    omega
  have hdoubleR :
      (2 : ℝ) * (gSet.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    exact_mod_cast hdouble
  have hΩpos : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hΩ)
  have hprob :
      Probability.eventProb (fun S : Ω => f S = g C) =
        (gSet.card : ℝ) / Fintype.card Ω := by
    rw [Probability.eventProb_eq_filter_card_div]
  rw [Probability.eventProb_not_eq_one_sub, hprob]
  have hhalf :
      (gSet.card : ℝ) / Fintype.card Ω ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ hΩpos]
    nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The relative-decoding estimate bounds the outer pair source in terms of the original exact-
disagreement hypothesis. -/
lemma claim82SmallOverlap_pairDisagreement_outer_relativeFailure_of_orig
    : ∃ κ : ℕ → ℝ,
      (∀ d, 0 < κ d) ∧
      ∀ (m ell t r : ℕ) (gamma : ℝ) (Alpha : Type*) [Fintype Alpha]
        (_hm : 0 < m) (_hell : 0 < ell) (_hrpos : 0 < r)
        (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m),
        4 * t ≤ ell →
        (_hgamma : 0 ≤ gamma) →
        (F : claim82ExactFamily m ell r Alpha) →
        Probability.eventProb (fun q : claim82AgreementSample m ell t =>
          claim82ExactDisagreement F q) ≤ gamma →
        Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
            Probability.eventProb
              (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
                claim82GlobalExactPairDisagreement
                  (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
                  (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) S.1))) ≤
          (Nat.choose (3 * r) r : ℝ) *
            (2 * (κ r * gamma / (claim82Zeta ell t) ^ r)) := by
  obtain ⟨κ, hκpos, hκbound⟩ := claim82_relativeDecoding
  refine ⟨κ, hκpos, ?_⟩
  intro m ell t r gamma Alpha instAlpha hm hell hrpos hrt htell hellm
    hsmall hgamma F hOrig
  have houter := claim82SmallOverlap_pairDisagreement_outer_relativeFailure
    hrpos hrt htell hellm hsmall F
  have hrel := hκbound m ell t r gamma Alpha hm hell hrpos hrt htell hellm
    hgamma F hOrig
  have hchoose : (0 : ℝ) ≤ Nat.choose (3 * r) r := by
    positivity
  refine houter.trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hrel (by norm_num)) hchoose

set_option maxHeartbeats 1000000 in
/-- The finite average fixes one relative decoder with no larger pair error. -/
lemma claim82SmallOverlap_exists_fixed_relativeDecoder_of_orig
    : ∃ κ : ℕ → ℝ,
      (∀ d, 0 < κ d) ∧
      ∀ (m ell t r : ℕ) (gamma : ℝ) (Alpha : Type*) [Fintype Alpha]
        (_hm : 0 < m) (_hell : 0 < ell) (_hrpos : 0 < r)
        (hrt : r ≤ t) (htell : t < ell) (hellm : ell ≤ m),
        4 * t ≤ ell →
        (_hgamma : 0 ≤ gamma) →
        (F : claim82ExactFamily m ell r Alpha) →
        Probability.eventProb (fun q : claim82AgreementSample m ell t =>
          claim82ExactDisagreement F q) ≤ gamma →
        ∃ U₂ : claim82Carrier m (t - r),
          Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
            Probability.eventProb
              (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
                claim82GlobalExactPairDisagreement
                  (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
                  (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) S.1)) ≤
          (Nat.choose (3 * r) r : ℝ) *
            (2 * (κ r * gamma / (claim82Zeta ell t) ^ r)) := by
  obtain ⟨κ, hκpos, hκbound⟩ :=
    claim82SmallOverlap_pairDisagreement_outer_relativeFailure_of_orig
  refine ⟨κ, hκpos, ?_⟩
  intro m ell t r gamma Alpha instAlpha hm hell hrpos hrt htell hellm
    hsmall hgamma F hOrig
  have hbase : Nonempty (claim82Carrier m (t - r)) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    simp [claim82Carrier]
    exact Nat.choose_pos (by omega)
  let : Nonempty (claim82Carrier m (t - r)) := hbase
  let g : claim82Carrier m (t - r) →
      claim82GlobalExactSupport m r → Alpha :=
    fun U => claim82RelativeVectorGlobalDecoder hrt htell hellm F U
  let pairValue : claim82Carrier m (t - r) →
      claim82Carrier m (t - r) → ℝ :=
    fun U₁ U₂ =>
      Probability.eventProb
        (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
          claim82GlobalExactPairDisagreement (g U₁) (g U₂) S.1)
  let fiberPairAvg : claim82Carrier m (t - r) → ℝ :=
    fun U₂ => Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
      pairValue U₁ U₂)
  have hAgg :
      Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
        Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
          pairValue U₁ U₂)) ≤
        (Nat.choose (3 * r) r : ℝ) *
          (2 * (κ r * gamma / (claim82Zeta ell t) ^ r)) := by
    simpa [g, pairValue] using
      (hκbound m ell t r gamma Alpha hm hell hrpos hrt htell hellm
        hsmall hgamma F hOrig)
  have hPavg :
      Probability.avg fiberPairAvg =
        Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
            pairValue U₁ U₂)) := by
    dsimp [fiberPairAvg]
    exact (Probability.avg_avg_comm pairValue).symm
  have hselect : ∃ U₂ : claim82Carrier m (t - r),
      fiberPairAvg U₂ ≤ Probability.avg fiberPairAvg := by
    classical
    have hcard :
        (Fintype.card (claim82Carrier m (t - r)) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero :
        Fintype.card (claim82Carrier m (t - r)) ≠ 0)
    have hsum :
        (∑ U₂ : claim82Carrier m (t - r), fiberPairAvg U₂) ≤
          ∑ U₂ : claim82Carrier m (t - r), Probability.avg fiberPairAvg := by
      unfold Probability.avg
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      exact le_rfl
    obtain ⟨U₂, _hU₂, hle⟩ :=
      Finset.exists_le_of_sum_le
        (s := (Finset.univ : Finset (claim82Carrier m (t - r))))
        Finset.univ_nonempty hsum
    exact ⟨U₂, hle⟩
  obtain ⟨U₂, hU₂⟩ := hselect
  refine ⟨U₂, ?_⟩
  have hfixed :
      fiberPairAvg U₂ ≤
        (Nat.choose (3 * r) r : ℝ) *
          (2 * (κ r * gamma / (claim82Zeta ell t) ^ r)) := by
    calc
      fiberPairAvg U₂ ≤ Probability.avg fiberPairAvg := hU₂
      _ = Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          Probability.avg (fun U₂ : claim82Carrier m (t - r) =>
            pairValue U₁ U₂)) := hPavg
      _ ≤ (Nat.choose (3 * r) r : ℝ) *
          (2 * (κ r * gamma / (claim82Zeta ell t) ^ r)) := hAgg
  simpa [g, pairValue, fiberPairAvg] using hfixed

set_option maxHeartbeats 1000000 in
/-- The local-vs-fixed-decoder event splits through the relative decoder on the
same `(U₁,S)` sample. -/
lemma claim82SmallOverlap_globalExactDisagreement_le_relativeFailure_add_pair
    {m ell t d r : ℕ} {Alpha : Type*} [Fintype Alpha]
    (hrd : r ≤ d) (hrt : r ≤ t) (htell : t < ell)
    (hellm : ell ≤ m)
    (L : claim82LocalFamily m ell d Alpha)
    (g : claim82GlobalExactSupport m r → Alpha) :
    Probability.eventProb
        (fun S : claim82Carrier m ell =>
          claim82GlobalExactDisagreement hrd L g S) ≤
      Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ claim82RelativeVectorAgree
              (fun S : claim82Carrier m ell =>
                fun C : claim82ExactSupport m r S.1 =>
                  L S ⟨C.1, Finset.mem_filter.mpr
                    ⟨Finset.mem_powerset.mpr C.2.1,
                      by simpa [C.2.2] using hrd⟩⟩)
              (claim82RelativeVectorDecoderEnsemble hrt htell hellm
                (fun S : claim82Carrier m ell =>
                  fun C : claim82ExactSupport m r S.1 =>
                    L S ⟨C.1, Finset.mem_filter.mpr
                      ⟨Finset.mem_powerset.mpr C.2.1,
                        by simpa [C.2.2] using hrd⟩⟩)) p) +
        Probability.avg (fun U : claim82Carrier m (t - r) =>
          Probability.eventProb
            (fun S : claim82RelativeExtension (ell := ell) U =>
              claim82GlobalExactPairDisagreement
                (claim82RelativeVectorGlobalDecoder hrt htell hellm
                  (fun S : claim82Carrier m ell =>
                    fun C : claim82ExactSupport m r S.1 =>
                      L S ⟨C.1, Finset.mem_filter.mpr
                        ⟨Finset.mem_powerset.mpr C.2.1,
                          by simpa [C.2.2] using hrd⟩⟩) U)
                g S.1)) := by
  let F : claim82ExactFamily m ell r Alpha :=
    fun S C => L S ⟨C.1, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr C.2.1,
        by simpa [C.2.2] using hrd⟩⟩
  let G := claim82RelativeVectorDecoderEnsemble hrt htell hellm F
  let relativeFailure : claim82RelativeSample m ell t r → Prop := fun p =>
    ¬ claim82RelativeVectorAgree F G p
  let pairFailure : claim82RelativeSample m ell t r → Prop := fun p =>
    claim82GlobalExactPairDisagreement
      (claim82RelativeVectorGlobalDecoder hrt htell hellm F p.1.1)
      g p.1.2
  let localFailure : claim82RelativeSample m ell t r → Prop := fun p =>
    claim82GlobalExactDisagreement hrd L g p.1.2
  have hsplit : ∀ p : claim82RelativeSample m ell t r,
      localFailure p → relativeFailure p ∨ pairFailure p := by
    intro p hp
    rcases hp with ⟨C, hCS, hneq⟩
    by_cases hAgree : claim82RelativeVectorAgree F G p
    · right
      have hUS : p.1.1.1 ⊆ p.1.2.1 :=
        (Finset.mem_filter.mp p.2).2
      have hvalue := claim82_relativeVectorGlobalDecoder_eq_of_agree
        hrt htell hellm F p.1.1 p.1.2 hUS C hCS hAgree
      refine ⟨C, hCS, ?_⟩
      intro hdecoder
      apply hneq
      calc
        L p.1.2 ⟨C.1, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hCS,
              by simpa [C.2] using hrd⟩⟩ = F p.1.2 ⟨C.1, ⟨hCS, C.2⟩⟩ := by
          rfl
        _ = claim82RelativeVectorGlobalDecoder hrt htell hellm F p.1.1 C :=
          hvalue
        _ = g C := hdecoder
    · exact Or.inl hAgree
  have hlocalMarginal :
      Probability.eventProb (fun p : claim82RelativeSample m ell t r =>
        localFailure p) =
        Probability.eventProb (fun S : claim82Carrier m ell =>
          claim82GlobalExactDisagreement hrd L g S) := by
    exact claim82_relativeSample_carrier_marginal hrt htell hellm
      (fun S : claim82Carrier m ell =>
        claim82GlobalExactDisagreement hrd L g S)
  have hpairMarginal :
      Probability.eventProb pairFailure =
        Probability.avg (fun U : claim82Carrier m (t - r) =>
          Probability.eventProb
            (fun S : claim82RelativeExtension (ell := ell) U =>
              claim82GlobalExactPairDisagreement
                (claim82RelativeVectorGlobalDecoder hrt htell hellm F U)
                g S.1)) := by
    exact claim82_relativeSample_eventProb_eq_avg_extension
      hrt htell hellm (E := fun p : claim82RelativeSample m ell t r =>
        claim82GlobalExactPairDisagreement
          (claim82RelativeVectorGlobalDecoder hrt htell hellm F p.1.1)
          g p.1.2)
  have hmono :
      Probability.eventProb (fun p : claim82RelativeSample m ell t r =>
        localFailure p) ≤
        Probability.eventProb (fun p : claim82RelativeSample m ell t r =>
          relativeFailure p ∨ pairFailure p) :=
    Probability.eventProb_mono hsplit
  have hor :
      Probability.eventProb (fun p : claim82RelativeSample m ell t r =>
          relativeFailure p ∨ pairFailure p) ≤
        Probability.eventProb relativeFailure + Probability.eventProb pairFailure :=
    Probability.eventProb_or_le _ _
  calc
    Probability.eventProb
        (fun S : claim82Carrier m ell =>
          claim82GlobalExactDisagreement hrd L g S) =
        Probability.eventProb (fun p : claim82RelativeSample m ell t r =>
          localFailure p) := hlocalMarginal.symm
    _ ≤ Probability.eventProb (fun p : claim82RelativeSample m ell t r =>
          relativeFailure p ∨ pairFailure p) := hmono
    _ ≤ Probability.eventProb relativeFailure + Probability.eventProb pairFailure := hor
    _ = Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ claim82RelativeVectorAgree F G p) +
        Probability.avg (fun U : claim82Carrier m (t - r) =>
          Probability.eventProb
            (fun S : claim82RelativeExtension (ell := ell) U =>
              claim82GlobalExactPairDisagreement
                (claim82RelativeVectorGlobalDecoder hrt htell hellm F U)
                g S.1)) := by
      dsimp [relativeFailure]
      rw [hpairMarginal]

/-- DFH25 Theorem 4.1, Part 3 at one positive exact support level. -/
lemma claim82_majority_sew_exact
    : ∃ C : ℕ → ℝ,
      (∀ r, 0 < r → 0 < C r) ∧
      ∀ (m ell d r : ℕ) (Alpha : Type*) [Fintype Alpha],
        (hrd : r ≤ d) → 0 < r → r ≤ ell → ell ≤ m →
        (L : claim82LocalFamily m ell d Alpha) →
        (M : claim82Majority m d Alpha) →
        claim82IsPopular L M →
        (g : claim82GlobalExactSupport m r → Alpha) →
        Probability.eventProb
            (fun S : claim82Carrier m ell =>
              claim82GlobalExactDisagreement hrd L
                (fun C => M ⟨C.1, by simpa [C.2] using hrd⟩) S) ≤
          C r * Probability.eventProb
            (fun S : claim82Carrier m ell =>
              claim82GlobalExactDisagreement hrd L g S) := by
  classical
  let C₀ : ℕ → ℝ := fun r =>
    if hr : 0 < r then
      Classical.choose
        (uniformSlice_reverseUnion (d := r) (c := (1 : ℝ) / 2)
          hr (by norm_num) (by norm_num))
    else
      1
  let C : ℕ → ℝ := fun r => C₀ r + 1
  have hC₀pos : ∀ r, 0 < r → 0 < C₀ r := by
    intro r hr
    dsimp [C₀]
    rw [dite_eq_left hr]
    exact (Classical.choose_spec
      (uniformSlice_reverseUnion (d := r) (c := (1 : ℝ) / 2)
        hr (by norm_num) (by norm_num))).1
  have hCpos : ∀ r, 0 < r → 0 < C r := by
    intro r hr
    dsimp [C]
    linarith [hC₀pos r hr]
  refine ⟨C, hCpos, ?_⟩
  intro m ell d r Alpha instAlpha hrd hrpos hrell hellm L M hM g
  have hC₀ : ∀ {n k : ℕ}, r ≤ k → 0 < k → k ≤ n →
      ∀ H : Finset (Finset (Fin n)),
        uniformSliceDUniform (d := r) H →
        ∀ Y : uniformSlice n k → Prop,
          (∀ I ∈ H,
            (1 : ℝ) / 2 ≤ Probability.eventProb
              (fun S : {S : uniformSlice n k // I ⊆ S.1} => Y S.1)) →
          Probability.eventProb
              (fun S : uniformSlice n k => uniformSliceHit H S) ≤
            C₀ r * Probability.eventProb Y := by
    intro n k h_rk hkpos hkn H hD Y hY
    dsimp [C₀]
    rw [dite_eq_left hrpos]
    exact (Classical.choose_spec
      (uniformSlice_reverseUnion (d := r) (c := (1 : ℝ) / 2)
        hrpos (by norm_num) (by norm_num))).2
      h_rk hkpos hkn H hD Y hY
  let H : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Finset (Fin m))).filter
      (fun I =>
        ∃ C : claim82GlobalExactSupport m r,
          C.1 = I ∧
            g C ≠ M ⟨C.1, by simpa [C.2] using hrd⟩)
  let Y : claim82Carrier m ell → Prop :=
    claim82GlobalExactDisagreement hrd L g
  let YM : claim82Carrier m ell → Prop :=
    claim82GlobalExactDisagreement hrd L
      (fun C => M ⟨C.1, by simpa [C.2] using hrd⟩)
  have hD : uniformSliceDUniform (d := r) H := by
    intro I hI
    rcases Finset.mem_filter.mp hI with ⟨_, C, hCI, _⟩
    simpa [hCI] using C.2
  have hellpos : 0 < ell := lt_of_lt_of_le hrpos hrell
  have hcond :
      ∀ I ∈ H,
        (1 : ℝ) / 2 ≤
          Probability.eventProb
            (fun S : {S : claim82Carrier m ell // I ⊆ S.1} =>
              Y S.1) := by
    intro I hI
    rcases Finset.mem_filter.mp hI with ⟨_, C, hCI, hbad⟩
    subst I
    have hCell : C.1.card ≤ ell := by
      simpa [C.2] using hrell
    have hhalf :=
      claim82_majority_bad_support_conditional
        hrd hellm L M hM g C hbad hCell
    calc
      (1 : ℝ) / 2 ≤
          Probability.eventProb
            (fun S : {S : claim82Carrier m ell // C.1 ⊆ S.1} =>
              L S.1 ⟨C.1, Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr S.2,
                  by simpa [C.2] using hrd⟩⟩ ≠ g C) := hhalf
      _ ≤ Probability.eventProb
          (fun S : {S : claim82Carrier m ell // C.1 ⊆ S.1} =>
            Y S.1) := by
        apply Probability.eventProb_mono
        intro S hS
        exact ⟨C, S.2, hS⟩
  have hhit :
      Probability.eventProb
          (fun S : claim82Carrier m ell => uniformSliceHit H S) ≤
            C₀ r * Probability.eventProb Y := by
    exact hC₀ hrell hellpos hellm H hD Y hcond
  have hsplit :
      ∀ S : claim82Carrier m ell,
        YM S → Y S ∨ uniformSliceHit H S := by
    intro S hS
    rcases hS with ⟨C, hCS, hneq⟩
    by_cases heq :
        L S ⟨C.1, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hCS,
            by simpa [C.2] using hrd⟩⟩ = g C
    · right
      have hneq' :
          L S ⟨C.1, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hCS,
              by simpa [C.2] using hrd⟩⟩ ≠
            M ⟨C.1, by simpa [C.2] using hrd⟩ := by
        simpa only using hneq
      have hbad : g C ≠ M ⟨C.1, by simpa [C.2] using hrd⟩ := by
        intro hCM
        apply hneq'
        exact heq.trans hCM
      refine ⟨C.1, ?_, hCS⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, C, rfl, hbad⟩
    · left
      exact ⟨C, hCS, heq⟩
  have hmono :
      Probability.eventProb YM ≤
        Probability.eventProb (fun S : claim82Carrier m ell =>
          Y S ∨ uniformSliceHit H S) :=
    Probability.eventProb_mono hsplit
  have hor :
      Probability.eventProb (fun S : claim82Carrier m ell =>
          Y S ∨ uniformSliceHit H S) ≤
        Probability.eventProb Y +
          Probability.eventProb (fun S : claim82Carrier m ell =>
            uniformSliceHit H S) :=
    Probability.eventProb_or_le _ _
  calc
    Probability.eventProb YM ≤
        Probability.eventProb (fun S : claim82Carrier m ell =>
          Y S ∨ uniformSliceHit H S) := hmono
    _ ≤ Probability.eventProb Y +
        Probability.eventProb (fun S : claim82Carrier m ell =>
          uniformSliceHit H S) := hor
    _ ≤ Probability.eventProb Y + C₀ r * Probability.eventProb Y := by
      nlinarith [hhit]
    _ = C r * Probability.eventProb Y := by
      dsimp [C]
      ring

set_option maxHeartbeats 1000000 in
/-- The fixed-decoder comparison and the majority step combine to the sewing estimate at one
exact support level. -/
lemma claim82SmallOverlap_exactSewing_of_exactError
    : ∃ C : ℕ → ℝ,
      (∀ r, 0 < r → 0 < C r) ∧
      ∀ (m ell d t r : ℕ) (Alpha : Type*) [Fintype Alpha],
        (hrd : r ≤ d) → 0 < r → r ≤ ell →
        0 < m → 0 < ell → r ≤ t → t < ell → ell ≤ m →
        (4 * t ≤ ell ∨ t = r) → (gamma : ℝ) → 0 ≤ gamma →
        (L : claim82LocalFamily m ell d Alpha) →
        (M : claim82Majority m d Alpha) →
        claim82IsPopular L M →
        (Probability.eventProb
              (fun q : claim82AgreementSample m ell t =>
                claim82ExactDisagreement
                  (fun S : claim82Carrier m ell =>
                    fun C : claim82ExactSupport m r S.1 =>
                      L S ⟨C.1, Finset.mem_filter.mpr
                        ⟨Finset.mem_powerset.mpr C.2.1,
                          by simpa [C.2.2] using hrd⟩⟩) q) ≤ gamma) →
        Probability.eventProb
            (fun S : claim82Carrier m ell =>
              claim82GlobalExactDisagreement hrd L
                (fun C => M ⟨C.1, by simpa [C.2] using hrd⟩) S) ≤
          C r * (gamma / (claim82Zeta ell t) ^ r) := by
  obtain ⟨κPair, hκPairPos, hPairBound⟩ :=
    claim82SmallOverlap_exists_fixed_relativeDecoder_of_orig
  obtain ⟨κRel, hκRelPos, hRelBound⟩ := claim82_relativeDecoding
  obtain ⟨Cmaj, hCmajPos, hCmajBound⟩ := claim82_majority_sew_exact
  let C : ℕ → ℝ := fun r =>
    Cmaj r * (κRel r + 2 * (Nat.choose (3 * r) r : ℝ) * κPair r)
  have hCpos : ∀ r, 0 < r → 0 < C r := by
    intro r hr
    dsimp [C]
    apply mul_pos
    · exact hCmajPos r hr
    · apply add_pos_of_pos_of_nonneg
      · exact hκRelPos r
      · have hκPair : 0 < κPair r := hκPairPos r
        positivity
  refine ⟨C, hCpos, ?_⟩
  intro m ell d t r Alpha instAlpha hrd hrpos hrell hm hell hrt htell
    hellm hsmall gamma hgamma L M hM hExact
  let F : claim82ExactFamily m ell r Alpha :=
    fun S C => L S ⟨C.1, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr C.2.1,
        by simpa [C.2.2] using hrd⟩⟩
  have hExact' :
      Probability.eventProb (fun q : claim82AgreementSample m ell t =>
        claim82ExactDisagreement F q) ≤ gamma := by
    simpa [F] using hExact
  have hzpos : 0 < claim82Zeta ell t := by
    dsimp [claim82Zeta]
    apply lt_min
    · norm_num
    · have htpos : 0 < t := lt_of_lt_of_le hrpos hrt
      have htpos' : (0 : ℝ) < t := by exact_mod_cast htpos
      have hden : 0 < ell - t + 1 := by omega
      have hden' : (0 : ℝ) < (ell - t + 1 : ℕ) := by exact_mod_cast hden
      exact div_pos htpos' hden'
  have hPairSelection :
      ∃ U₂ : claim82Carrier m (t - r),
        Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
            Probability.eventProb
              (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
                claim82GlobalExactPairDisagreement
                  (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
                  (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂) S.1)) ≤
          (Nat.choose (3 * r) r : ℝ) *
            (2 * (κPair r * gamma / (claim82Zeta ell t) ^ r)) := by
    rcases hsmall with hsmall | htr
    · exact hPairBound m ell t r gamma Alpha hm hell hrpos hrt htell hellm
        hsmall hgamma F hExact'
    · subst t
      let U₂ : claim82Carrier m (r - r) :=
        ⟨∅, by simp [claim82Carrier]⟩
      refine ⟨U₂, ?_⟩
      let : Nonempty (claim82Carrier m (r - r)) := ⟨U₂⟩
      have hUeq : ∀ U₁ : claim82Carrier m (r - r), U₁ = U₂ := by
        intro U₁
        apply Subtype.ext
        apply Finset.card_eq_zero.mp
        simpa [U₂] using (Finset.mem_powersetCard.mp U₁.2).2
      have hzero :
          Probability.avg (fun U₁ : claim82Carrier m (r - r) =>
            Probability.eventProb
              (fun S : {S : claim82Carrier m ell // U₁.1 ⊆ S.1} =>
                claim82GlobalExactPairDisagreement
                  (claim82RelativeVectorGlobalDecoder (le_refl r) htell hellm F U₁)
                  (claim82RelativeVectorGlobalDecoder (le_refl r) htell hellm F U₂) S.1)) =
            0 := by
        apply (Probability.avg_eq_zero_iff_of_nonneg _ (fun U₁ =>
          Probability.eventProb_nonneg _)).2
        intro U₁
        rw [hUeq U₁]
        have hfalse : (fun S : {S : claim82Carrier m ell // U₂.1 ⊆ S.1} =>
            claim82GlobalExactPairDisagreement
              (claim82RelativeVectorGlobalDecoder (le_refl r) htell hellm F U₂)
              (claim82RelativeVectorGlobalDecoder (le_refl r) htell hellm F U₂)
              S.1) = (fun _ => False) := by
          funext S
          apply propext
          constructor
          · rintro ⟨C, hCS, hneq⟩
            exact (hneq rfl).elim
          · intro hfalse
            exact hfalse.elim
        rw [hfalse, Probability.eventProb_false]
      rw [hzero]
      have hfrac : 0 ≤ κPair r * gamma / (claim82Zeta ell r) ^ r :=
        div_nonneg
          (mul_nonneg (hκPairPos r).le hgamma)
          (pow_nonneg hzpos.le _)
      exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) hfrac)
  obtain ⟨U₂, hPair⟩ := hPairSelection
  have hRel := hRelBound m ell t r gamma Alpha hm hell hrpos hrt htell hellm
    hgamma F hExact'
  let gFixed : claim82GlobalExactSupport m r → Alpha :=
    fun C => claim82RelativeVectorGlobalDecoder hrt htell hellm F U₂ C
  have hbridge :=
    claim82SmallOverlap_globalExactDisagreement_le_relativeFailure_add_pair
      hrd hrt htell hellm L gFixed
  have hbridge' :
      Probability.eventProb
          (fun S : claim82Carrier m ell =>
            claim82GlobalExactDisagreement hrd L gFixed S) ≤
        Probability.eventProb
            (fun p : claim82RelativeSample m ell t r =>
              ¬ claim82RelativeVectorAgree F
                (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) p) +
          Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
            Probability.eventProb
              (fun S : claim82RelativeExtension (ell := ell) U₁ =>
                claim82GlobalExactPairDisagreement
                  (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
                  gFixed S.1)) := by
    simpa [F, gFixed] using hbridge
  have hrel' :
      Probability.eventProb
          (fun p : claim82RelativeSample m ell t r =>
            ¬ claim82RelativeVectorAgree F
              (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) p) ≤
        κRel r * (gamma / (claim82Zeta ell t) ^ r) := by
    simpa [div_eq_mul_inv, mul_assoc] using hRel
  have hpair' :
      Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
          Probability.eventProb
            (fun S : claim82RelativeExtension (ell := ell) U₁ =>
              claim82GlobalExactPairDisagreement
                (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
                gFixed S.1)) ≤
        (Nat.choose (3 * r) r : ℝ) *
          (2 * (κPair r * gamma / (claim82Zeta ell t) ^ r)) := by
    simpa [gFixed] using hPair
  let B : ℝ := gamma / (claim82Zeta ell t) ^ r
  let D : ℝ := κRel r +
    2 * (Nat.choose (3 * r) r : ℝ) * κPair r
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    exact div_nonneg hgamma (pow_nonneg hzpos.le _)
  have hDpos : 0 < D := by
    dsimp [D]
    apply add_pos_of_pos_of_nonneg
    · exact hκRelPos r
    · have hκPair : 0 < κPair r := hκPairPos r
      positivity
  have hlocal :
      Probability.eventProb
          (fun S : claim82Carrier m ell =>
            claim82GlobalExactDisagreement hrd L gFixed S) ≤ D * B := by
    calc
      Probability.eventProb
          (fun S : claim82Carrier m ell =>
            claim82GlobalExactDisagreement hrd L gFixed S) ≤
          Probability.eventProb
              (fun p : claim82RelativeSample m ell t r =>
                ¬ claim82RelativeVectorAgree F
                  (claim82RelativeVectorDecoderEnsemble hrt htell hellm F) p) +
            Probability.avg (fun U₁ : claim82Carrier m (t - r) =>
              Probability.eventProb
                (fun S : claim82RelativeExtension (ell := ell) U₁ =>
                  claim82GlobalExactPairDisagreement
                    (claim82RelativeVectorGlobalDecoder hrt htell hellm F U₁)
                    gFixed S.1)) := hbridge'
      _ ≤ κRel r * B +
          (Nat.choose (3 * r) r : ℝ) *
            (2 * (κPair r * gamma / (claim82Zeta ell t) ^ r)) := by
        exact add_le_add
          (by simpa [B] using hrel')
          hpair'
      _ = D * B := by
        dsimp [D, B]
        ring
  have hmajority :=
    hCmajBound m ell d r Alpha hrd hrpos hrell hellm L M hM gFixed
  calc
    Probability.eventProb
        (fun S : claim82Carrier m ell =>
          claim82GlobalExactDisagreement hrd L
            (fun C => M ⟨C.1, by simpa [C.2] using hrd⟩) S) ≤
        Cmaj r * Probability.eventProb
          (fun S : claim82Carrier m ell =>
            claim82GlobalExactDisagreement hrd L gFixed S) := hmajority
    _ ≤ Cmaj r * (D * B) :=
      mul_le_mul_of_nonneg_left hlocal (hCmajPos r hrpos).le
    _ = C r * (gamma / (claim82Zeta ell t) ^ r) := by
      dsimp [B, C]
      ring

/-- A value with a maximal finite fiber has mismatch probability bounded by
the collision probability.  This is the zero-support analogue of the
plurality collision step, and allows an arbitrary popular tie-breaker. -/
lemma claim82_value_ne_le_collision_of_max
    {Omega Alpha : Type*} [Fintype Omega] [Fintype Alpha]
    [Nonempty Omega] [DecidableEq Alpha]
    (f : Omega → Alpha) (b : Alpha)
    (hmax : ∀ v : Alpha,
      Probability.eventProb (fun x : Omega => f x = v) ≤
        Probability.eventProb (fun x : Omega => f x = b)) :
    Probability.eventProb (fun x : Omega => f x ≠ b) ≤
      Probability.eventProb (fun p : Omega × Omega => f p.1 ≠ f p.2) := by
  let : DecidableEq Alpha := ‹DecidableEq Alpha›
  have hpoint : ∀ a : Omega,
      Probability.eventProb (fun x : Omega => f x ≠ b) ≤
        Probability.eventProb (fun x : Omega => f x ≠ f a) := by
    intro a
    have hmaxprob :
        Probability.eventProb (fun x : Omega => f x = f a) ≤
          Probability.eventProb (fun x : Omega => f x = b) := by
      exact hmax (f a)
    rw [Probability.eventProb_not_eq_one_sub,
      Probability.eventProb_not_eq_one_sub]
    linarith
  calc
    Probability.eventProb (fun x : Omega => f x ≠ b) ≤
        Probability.avg (fun a : Omega =>
          Probability.eventProb (fun x : Omega => f x ≠ f a)) := by
      calc
        Probability.eventProb (fun x : Omega => f x ≠ b) =
            Probability.avg (fun _a : Omega =>
              Probability.eventProb (fun x : Omega => f x ≠ b)) := by
          exact (Probability.avg_const _).symm
        _ ≤ Probability.avg (fun a : Omega =>
              Probability.eventProb (fun x : Omega => f x ≠ f a)) :=
          Probability.avg_le_avg hpoint
    _ = Probability.eventProb (fun p : Omega × Omega => f p.1 ≠ f p.2) := by
      rw [Probability.eventProb_prod_eq_avg_left]

/-- At level zero, the existential containment witness in `claim82ValueCount`
is unique.  This reindexes that count to the direct carrier-value fiber
used by the zero-level collision argument. -/
lemma claim82_emptySupport_valueCount_eq_filter_card
    {m ell d : ℕ} {Alpha : Type*} [Fintype Alpha]
    (L : claim82LocalFamily m ell d Alpha)
    (hzero : (∅ : Finset (Fin m)).card ≤ d) (v : Alpha) :
    claim82ValueCount L ∅ hzero v =
      (Finset.univ.filter (fun S : claim82Carrier m ell =>
        L S ⟨∅, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (by simp), hzero⟩⟩ = v)).card := by
  classical
  unfold claim82ValueCount
  congr 1

/-- Popularity at the empty support is the corresponding probability
inequality on the full carrier family. -/
lemma claim82_emptySupport_valueProb_le_popular
    {m ell d : ℕ} {Alpha : Type*} [Fintype Alpha]
    (L : claim82LocalFamily m ell d Alpha)
    (M : claim82Majority m d Alpha)
    (hM : claim82IsPopular L M) (hellm : ell ≤ m) :
    ∀ v : Alpha,
      Probability.eventProb (fun S : claim82Carrier m ell =>
        L S ⟨∅, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (by simp), Nat.zero_le _⟩⟩ = v) ≤
      Probability.eventProb (fun S : claim82Carrier m ell =>
        L S ⟨∅, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (by simp), Nat.zero_le _⟩⟩ =
            M ⟨∅, Nat.zero_le _⟩) := by
  classical
  intro v
  rw [Probability.eventProb_eq_filter_card_div,
    Probability.eventProb_eq_filter_card_div]
  have hcarcard : Fintype.card (claim82Carrier m ell) = Nat.choose m ell := by
    rw [Fintype.card_coe]
    simp [claim82Carrier]
  have hcarpos : 0 < Fintype.card (claim82Carrier m ell) := by
    rw [hcarcard]
    exact Nat.choose_pos (by omega)
  apply (div_le_div_iff_of_pos_right (by exact_mod_cast hcarpos :
    (Fintype.card (claim82Carrier m ell) : ℝ) > 0)).2
  have hzero : (∅ : Finset (Fin m)).card ≤ d := by simp
  have hvcount := claim82_emptySupport_valueCount_eq_filter_card L hzero v
  have hbcount := claim82_emptySupport_valueCount_eq_filter_card L hzero
    (M ⟨∅, hzero⟩)
  have hpop := hM ⟨∅, hzero⟩ v
  have hcard :
      (Finset.univ.filter (fun S : claim82Carrier m ell =>
        L S ⟨∅, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (by simp), hzero⟩⟩ = v)).card ≤
        (Finset.univ.filter (fun S : claim82Carrier m ell =>
          L S ⟨∅, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (by simp), hzero⟩⟩ =
              M ⟨∅, hzero⟩)).card := by
    rw [← hvcount, ← hbcount]
    exact hpop
  exact_mod_cast hcard

/-- The zero-level agreement sample dominates the collision event of the empty
support values.  This is the exact zero-carrier reindex used below. -/
lemma claim82_zeroLevel_collision_le_disagreement
    {m ell d : ℕ} {Alpha : Type*} [Fintype Alpha]
    (L : claim82LocalFamily m ell d Alpha) :
    let f : claim82Carrier m ell → Alpha := fun S =>
      L S ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (by simp), Nat.zero_le _⟩⟩
    Probability.eventProb (fun p : claim82Carrier m ell × claim82Carrier m ell =>
      f p.1 ≠ f p.2) ≤
      Probability.eventProb (fun q : claim82AgreementSample m ell 0 =>
        claim82Disagreement L q) := by
  classical
  dsimp
  let T0 : claim82Carrier m 0 :=
    ⟨∅, by simp [claim82Carrier]⟩
  let f : claim82Carrier m ell → Alpha := fun S =>
    L S ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (by simp), Nat.zero_le _⟩⟩
  let e : claim82AgreementSample m ell 0 ≃
      claim82Carrier m ell × claim82Carrier m ell :=
    { toFun := fun q => (q.1.2.1, q.1.2.2)
      invFun := fun p =>
        ⟨(T0, p.1, p.2), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [T0]⟩⟩
      left_inv := by
        intro q
        have hTzero : q.1.1.1 = ∅ := by
          apply Finset.card_eq_zero.mp
          exact (Finset.mem_powersetCard.mp q.1.1.2).2
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          simpa [T0] using hTzero.symm
        · apply Prod.ext <;> rfl
      right_inv := by
        intro p
        rfl }
  have hevent :
      Probability.eventProb (fun q : claim82AgreementSample m ell 0 =>
        f (e q).1 ≠ f (e q).2) =
      Probability.eventProb (fun p : claim82Carrier m ell × claim82Carrier m ell =>
        f p.1 ≠ f p.2) := by
    apply Probability.eventProb_equiv e
    intro q
    rfl
  have hmono :
      Probability.eventProb (fun q : claim82AgreementSample m ell 0 =>
        f (e q).1 ≠ f (e q).2) ≤
      Probability.eventProb (fun q : claim82AgreementSample m ell 0 =>
        claim82Disagreement L q) := by
    apply Probability.eventProb_mono
    intro q hq
    have hTzero : q.1.1.1 = ∅ := by
      apply Finset.card_eq_zero.mp
      exact (Finset.mem_powersetCard.mp q.1.1.2).2
    unfold claim82Disagreement
    intro hAgree
    have hempty : (∅ : Finset (Fin m)) ∈
        q.1.1.1.powerset.filter (fun C => C.card ≤ d) := by
      rw [hTzero]
      simp
    have heq := hAgree ∅ hempty
    apply hq
    simpa [f, e] using heq
  rw [← hevent]
  exact hmono

/--
Theorem 8.2 / DFH25 Theorem 5.1, in the exact finite-subset form used by
TR26-152.  The conditioned disagreement sample, the popular-vote condition,
and the exceptional local-carrier probability are all explicit.  The
function `K` gives an error factor depending only on the degree. The proof assembles
the exact-support sewing estimates over support sizes at most `d`.
-/
theorem claim82_highDimAgreement :
    ∃ K : ℕ → ℝ,
      ∀ (m ell d : ℕ) (gamma : ℝ) (Alpha : Type*) [Fintype Alpha]
        (_hm : 0 < m) (_hell : 0 < ell) (_hdpos : 0 < d),
        d ≤ 3 * ell / 4 → 3 * ell / 4 < ell → ell ≤ m →
        (_hgamma : 0 < gamma) →
        (L : claim82LocalFamily m ell d Alpha) →
        Probability.eventProb (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
          claim82Disagreement L q) ≤ gamma →
        ∃ M : claim82Majority m d Alpha,
          claim82IsPopular L M ∧
          Probability.eventProb (fun S : claim82Carrier m ell =>
            ¬ claim82RestrictionAgreeMajority L S M) ≤ K d * gamma := by
  classical
  obtain ⟨Csew, hCsewPos, hSew⟩ :=
    claim82SmallOverlap_exactSewing_of_exactError
  let K : ℕ → ℝ := fun n =>
    ∑ i : Fin (n + 1),
      if i.val = 0 then 4 else
        4 * Csew i.val * (7 : ℝ) ^ i.val
  refine ⟨K, ?_⟩
  intro m ell d gamma Alpha instAlpha hm hell hdpos hd htell hellm hgamma L hInput
  obtain ⟨M, hM⟩ := claim82_existsPopularMajority hd htell hellm L
  refine ⟨M, hM, ?_⟩
  let gM : (i : Fin (d + 1)) →
      claim82GlobalExactSupport m i.val → Alpha := fun i C =>
    M ⟨C.1, by simpa [C.2] using (Nat.le_of_lt_succ i.isLt)⟩
  let E : (i : Fin (d + 1)) → claim82Carrier m ell → Prop := fun i S =>
    claim82GlobalExactDisagreement (Nat.le_of_lt_succ i.isLt) L (gM i) S
  let hzero : (∅ : Finset (Fin m)).card ≤ d := by simp
  let f : claim82Carrier m ell → Alpha := fun S =>
    L S ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (by simp), hzero⟩⟩
  let b : Alpha := M ⟨∅, hzero⟩
  have hmax : ∀ v : Alpha,
      Probability.eventProb (fun S : claim82Carrier m ell => f S = v) ≤
        Probability.eventProb (fun S : claim82Carrier m ell => f S = b) := by
    intro v
    simpa [f, b, hzero] using
      (claim82_emptySupport_valueProb_le_popular L M hM hellm v)
  let : Nonempty (claim82Carrier m ell) := by
    have hcard : Fintype.card (claim82Carrier m ell) = Nat.choose m ell := by
      rw [Fintype.card_coe]
      simp [claim82Carrier]
    rw [← Fintype.card_pos_iff, hcard]
    exact Nat.choose_pos (by omega)
  have hcollision :
      Probability.eventProb (fun S : claim82Carrier m ell => f S ≠ b) ≤
      Probability.eventProb (fun p : claim82Carrier m ell × claim82Carrier m ell =>
        f p.1 ≠ f p.2) := by
    exact claim82_value_ne_le_collision_of_max f b hmax
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  have hzeroToF : ∀ S : claim82Carrier m ell,
      E i0 S → f S ≠ b := by
    intro S hS heq
    rcases hS with ⟨C, hCS, hneq⟩
    have hCzero : C.1 = ∅ := Finset.card_eq_zero.mp C.2
    apply hneq
    simpa [f, b, gM, E, i0, hCzero] using heq
  have hzeroEvent :
      Probability.eventProb (fun S : claim82Carrier m ell => E i0 S) ≤
        4 * gamma := by
    have hcollision' :
        Probability.eventProb
            (fun p : claim82Carrier m ell × claim82Carrier m ell =>
              f p.1 ≠ f p.2) ≤
          Probability.eventProb
            (fun q : claim82AgreementSample m ell 0 =>
              claim82Disagreement L q) := by
      simpa [f] using (claim82_zeroLevel_collision_le_disagreement L)
    have hgeom := claim82_highDim_geometric_disagreement_le_four
      (m := m) (ell := ell) (d := d) (r := 0) L (by omega) htell hellm
    calc
      Probability.eventProb (fun S : claim82Carrier m ell => E i0 S) ≤
          Probability.eventProb (fun S : claim82Carrier m ell => f S ≠ b) :=
        Probability.eventProb_mono hzeroToF
      _ ≤ Probability.eventProb
          (fun p : claim82Carrier m ell × claim82Carrier m ell =>
            f p.1 ≠ f p.2) := hcollision
      _ ≤ Probability.eventProb
          (fun q : claim82AgreementSample m ell 0 =>
            claim82Disagreement L q) := hcollision'
      _ ≤ 4 * Probability.eventProb
          (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
            claim82Disagreement L q) := hgeom
      _ ≤ 4 * gamma :=
        mul_le_mul_of_nonneg_left hInput (by norm_num)
  have hzeta_bound : ∀ s : ℕ, 0 < s → s ≤ ell →
      ell - s + 1 ≤ 7 * s →
      (1 : ℝ) / 7 ≤ claim82Zeta ell s := by
    intro s hs hsell hratio
    dsimp [claim82Zeta]
    apply le_min
    · norm_num
    · have hden : 0 < ell - s + 1 := by omega
      have hden' : (0 : ℝ) < (ell - s + 1 : ℕ) := by
        exact_mod_cast hden
      rw [le_div_iff₀ hden']
      have hratio' : ((ell - s + 1 : ℕ) : ℝ) ≤ 7 * (s : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hsell]
        exact_mod_cast hratio
      calc
        (1 : ℝ) / 7 * ((ell - s + 1 : ℕ) : ℝ) ≤
            (1 : ℝ) / 7 * (7 * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio' (by norm_num)
        _ = s := by ring
  have hpositive : ∀ i : Fin (d + 1), 0 < i.val →
      Probability.eventProb (fun S : claim82Carrier m ell => E i S) ≤
        (4 * Csew i.val * (7 : ℝ) ^ i.val) * gamma := by
    intro i hipos
    have hrd : i.val ≤ d := by omega
    have hrell : i.val ≤ ell := by omega
    let F : claim82ExactFamily m ell i.val Alpha := fun S C =>
      L S ⟨C.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr C.2.1,
          by simpa [C.2.2] using hrd⟩⟩
    have hExactBound : ∀ s : ℕ, s ≤ 3 * ell / 4 → s < ell →
        Probability.eventProb (fun q : claim82AgreementSample m ell s =>
          claim82ExactDisagreement F q) ≤ 4 * gamma := by
      intro s hs ht
      have hExact := claim82_inducedExactDisagreement_eventProb_le
        (m := m) (ell := ell) (d := d) (t := s) (r := i.val) hrd L
      have hgeom := claim82_highDim_geometric_disagreement_le_four
        (m := m) (ell := ell) (d := d) (r := s) L hs htell hellm
      calc
        Probability.eventProb (fun q : claim82AgreementSample m ell s =>
            claim82ExactDisagreement F q) ≤
            Probability.eventProb (fun q : claim82AgreementSample m ell s =>
              claim82Disagreement L q) := by
          simpa [F] using hExact
        _ ≤ 4 * Probability.eventProb
            (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
              claim82Disagreement L q) := hgeom
        _ ≤ 4 * gamma :=
          mul_le_mul_of_nonneg_left hInput (by norm_num)
    by_cases hlow : i.val ≤ ell / 4
    · have htpos : 0 < ell / 4 := by omega
      have hratio : ell - ell / 4 + 1 ≤ 7 * (ell / 4) := by omega
      have hz := hzeta_bound (ell / 4) htpos (by omega) hratio
      have hExact := hExactBound (ell / 4) (by omega) (by omega)
      have hsmall : 4 * (ell / 4) ≤ ell := by omega
      have hsew := hSew m ell d (ell / 4) i.val Alpha hrd hipos hrell
        hm hell (by omega) (by omega) hellm (Or.inl hsmall) (4 * gamma)
        (by positivity) L M hM hExact
      have hsew' : Probability.eventProb (fun S : claim82Carrier m ell => E i S) ≤
          Csew i.val * (4 * gamma / (claim82Zeta ell (ell / 4)) ^ i.val) := by
        simpa [E, gM] using hsew
      have hpow : ((1 : ℝ) / 7) ^ i.val ≤
          (claim82Zeta ell (ell / 4)) ^ i.val :=
        pow_le_pow_left₀ (by norm_num) hz _
      have hone : (1 : ℝ) ≤ (7 : ℝ) ^ i.val *
          (claim82Zeta ell (ell / 4)) ^ i.val := by
        calc
          (1 : ℝ) = (7 : ℝ) ^ i.val * ((1 : ℝ) / 7) ^ i.val := by
            rw [← mul_pow]
            norm_num
          _ ≤ (7 : ℝ) ^ i.val *
              (claim82Zeta ell (ell / 4)) ^ i.val :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      have hdiv : 4 * gamma / (claim82Zeta ell (ell / 4)) ^ i.val ≤
          4 * (7 : ℝ) ^ i.val * gamma := by
        apply (div_le_iff₀ (pow_pos (by positivity) _)).2
        have hmul := mul_le_mul_of_nonneg_right hone hgamma.le
        nlinarith
      calc
        Probability.eventProb (fun S : claim82Carrier m ell => E i S) ≤
            Csew i.val * (4 * gamma /
              (claim82Zeta ell (ell / 4)) ^ i.val) := hsew'
        _ ≤ Csew i.val * (4 * (7 : ℝ) ^ i.val * gamma) := by
          exact mul_le_mul_of_nonneg_left hdiv (hCsewPos i.val hipos).le
        _ = (4 * Csew i.val * (7 : ℝ) ^ i.val) * gamma := by ring
    · have hratio : ell - i.val + 1 ≤ 7 * i.val := by omega
      have hz := hzeta_bound i.val hipos hrell hratio
      have hExact := hExactBound i.val (by omega) (by omega)
      have hsew := hSew m ell d i.val i.val Alpha hrd hipos hrell
        hm hell (le_refl _) (by omega) hellm (Or.inr rfl) (4 * gamma)
        (by positivity) L M hM hExact
      have hsew' : Probability.eventProb (fun S : claim82Carrier m ell => E i S) ≤
          Csew i.val * (4 * gamma / (claim82Zeta ell i.val) ^ i.val) := by
        simpa [E, gM] using hsew
      have hpow : ((1 : ℝ) / 7) ^ i.val ≤
          (claim82Zeta ell i.val) ^ i.val :=
        pow_le_pow_left₀ (by norm_num) hz _
      have hone : (1 : ℝ) ≤ (7 : ℝ) ^ i.val *
          (claim82Zeta ell i.val) ^ i.val := by
        calc
          (1 : ℝ) = (7 : ℝ) ^ i.val * ((1 : ℝ) / 7) ^ i.val := by
            rw [← mul_pow]
            norm_num
          _ ≤ (7 : ℝ) ^ i.val * (claim82Zeta ell i.val) ^ i.val :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      have hdiv : 4 * gamma / (claim82Zeta ell i.val) ^ i.val ≤
          4 * (7 : ℝ) ^ i.val * gamma := by
        apply (div_le_iff₀ (pow_pos (by positivity) _)).2
        have hmul := mul_le_mul_of_nonneg_right hone hgamma.le
        nlinarith
      calc
        Probability.eventProb (fun S : claim82Carrier m ell => E i S) ≤
            Csew i.val * (4 * gamma / (claim82Zeta ell i.val) ^ i.val) := hsew'
        _ ≤ Csew i.val * (4 * (7 : ℝ) ^ i.val * gamma) := by
          exact mul_le_mul_of_nonneg_left hdiv (hCsewPos i.val hipos).le
        _ = (4 * Csew i.val * (7 : ℝ) ^ i.val) * gamma := by ring
  have hlevel : ∀ i : Fin (d + 1),
      Probability.eventProb (fun S : claim82Carrier m ell => E i S) ≤
        (if i.val = 0 then 4 else
          4 * Csew i.val * (7 : ℝ) ^ i.val) * gamma := by
    intro i
    by_cases hi : i.val = 0
    · have hi0 : i = i0 := Fin.ext hi
      subst i
      simpa [hi] using hzeroEvent
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi
      simpa [hi] using hpositive i hipos
  have hcover : ∀ S : claim82Carrier m ell,
      ¬ claim82RestrictionAgreeMajority L S M →
        ∃ i : Fin (d + 1), E i S := by
    intro S hS
    unfold claim82RestrictionAgreeMajority at hS
    push Not at hS
    rcases hS with ⟨C, hC, hneq⟩
    have hCd : C.card ≤ d := (Finset.mem_filter.mp hC).2
    let i : Fin (d + 1) := ⟨C.card, by omega⟩
    refine ⟨i, ?_⟩
    refine ⟨⟨C, rfl⟩, Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1, ?_⟩
    simpa [E, gM, i] using hneq
  calc
    Probability.eventProb (fun S : claim82Carrier m ell =>
        ¬ claim82RestrictionAgreeMajority L S M) ≤
        Probability.eventProb (fun S : claim82Carrier m ell => ∃ i, E i S) :=
      Probability.eventProb_mono hcover
    _ ≤ ∑ i : Fin (d + 1),
        Probability.eventProb (fun S : claim82Carrier m ell => E i S) :=
      Probability.eventProb_exists_le_sum E
    _ ≤ ∑ i : Fin (d + 1),
        (if i.val = 0 then 4 else
          4 * Csew i.val * (7 : ℝ) ^ i.val) * gamma := by
      exact Finset.sum_le_sum (fun i hi => hlevel i)
    _ = K d * gamma := by
      rw [Finset.sum_mul]

end
end Slice.LowDegreeTest
