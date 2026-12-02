import UniqueGames.AffinePatch.ProjectionCore
import UniqueGames.AffinePatch.SheafGluing

/-!
# Affine-core model: reflexivity bijection and spanning pushforward

Two ingredients for the model of affine cosets of dual functionals over `F₂` in
`UniqueGames.AffinePatch.ProjectionCore`, together with cardinality counts for such cosets
(`card_affineCoset`, `card_subspace_eq_pow_finrank`, `card_filter_dualEval_mem`):

* **Reflexivity** (`labelDualEquiv`): over a finite-dimensional `F₂`-space `V`, evaluation
  `dualEvalLinearF2 : V → V**` is a linear *equivalence* `V ≃ₗ V**`.  With
  `V = AffineLabelSpace 2 m` this is the bijection between ambient labels `lam` and global dual
  functionals `g = dualEvalLinearF2 lam ∈ X*`, which turns "the label realizes a functional" into
  "the functional lies in the global coset".

* **Spanning pushforward `1/4`** (`spanPushforward_fraction_ge_quarter`): for a surjective
  `F₂`-linear map `res : U →ₗ Q` with `finrank Q ≤ k`, the fraction of `k`-tuples `c : Fin k → U`
  whose images `res ∘ c` span `Q` is at least `1/4`.  In the sampling model, `k` uniform draws from
  the global direction `U`, projected to the local image `Q = res(U)`, span `Q` with probability
  `≥ 1/4` (`ProjectionCore.spanFraction_ge_quarter`).  The pushforward step (the uniform measure
  on `Uᵏ` pushed through the surjection `res` is uniform on `Qᵏ`, by equicardinal fibers) is
  `spanPushforward_eq_spanFraction`.
-/

namespace UniqueGames
section

namespace AffineCoreModel
open Boolean

open scoped BigOperators Classical

noncomputable section

local instance instFactNatPrimeTwo_affineCoreModel : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instNeZeroTwo_affineCoreModel : NeZero 2 := ⟨by decide⟩

/-! ## Reflexivity: the label ↔ double-dual bijection over `F₂`. -/

/-- Over a finite-dimensional `F₂`-space, evaluation `v ↦ (x ↦ x v)` is a linear equivalence
`V ≃ₗ V**`.  This is `Module.evalEquiv`, and it is definitionally `dualEvalLinearF2`. -/
def labelDualEquiv (V : Type*) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] :
    V ≃ₗ[F2] Module.Dual F2 (Module.Dual F2 V) :=
  Module.evalEquiv F2 V

@[simp] theorem labelDualEquiv_apply (V : Type*) [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] (v : V) :
    labelDualEquiv V v = GrassmannAgreement.dualEvalLinearF2 v := rfl

/-- The forward evaluation map is bijective in finite dimension (reflexivity). -/
theorem dualEvalLinearF2_bijective (V : Type*) [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] :
    Function.Bijective (GrassmannAgreement.dualEvalLinearF2 (V := V)) := by
  have h : (GrassmannAgreement.dualEvalLinearF2 (V := V)) = (labelDualEquiv V : V → _) := rfl
  rw [h]
  exact (labelDualEquiv V).bijective

/-! ## Cardinality of an affine coset of dual functionals over `F₂`. -/

/-- The cardinality of an affine coset of dual functionals equals the cardinality of its direction
subspace (translation by the offset is a bijection coset → direction). -/
theorem card_affineCoset {Z : Type*} [AddCommGroup Z] [Module F2 Z]
    [Fintype (Module.Dual F2 Z)] [DecidableEq (Module.Dual F2 Z)]
    (b : Module.Dual F2 Z) (d : Submodule F2 (Module.Dual F2 Z)) :
    Nat.card (AffineSheafGluing.affineCoset b d) = Nat.card d := by
  apply Nat.card_eq_of_bijective
    (fun g : (AffineSheafGluing.affineCoset b d) =>
      (⟨g.1 - b, (AffineSheafGluing.mem_affineCoset b d g.1).mp g.2⟩ : d))
  constructor
  · rintro ⟨g, hg⟩ ⟨g', hg'⟩ h
    simp only [Subtype.mk.injEq, sub_left_inj] at h
    exact Subtype.ext h
  · rintro ⟨v, hv⟩
    refine ⟨⟨b + v, ?_⟩, ?_⟩
    · rw [AffineSheafGluing.mem_affineCoset]; simpa using hv
    · apply Subtype.ext; simp

/-- Over `F₂`, a finite subspace of dual functionals has cardinality `2 ^ finrank`. -/
theorem card_subspace_eq_pow_finrank {Z : Type*} [AddCommGroup Z] [Module F2 Z]
    [Fintype (Module.Dual F2 Z)] [DecidableEq (Module.Dual F2 Z)]
    (d : Submodule F2 (Module.Dual F2 Z)) :
    Nat.card d = 2 ^ Module.finrank F2 d := by
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2),
    show Fintype.card F2 = 2 from by show Fintype.card (ZMod 2) = 2; simp]

/-- The number of ambient labels whose evaluation functional lands in a given affine coset of `X*`
equals the cardinality of that coset (the evaluation map `dualEvalLinearF2` is a bijection
`V ≃ V**`, so the filtered label set is in bijection with the coset). -/
theorem card_filter_dualEval_mem
    (V : Type*) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype V]
    [DecidableEq V] [Fintype (Module.Dual F2 (Module.Dual F2 V))]
    [DecidableEq (Module.Dual F2 (Module.Dual F2 V))]
    (b : Module.Dual F2 (Module.Dual F2 V))
    (d : Submodule F2 (Module.Dual F2 (Module.Dual F2 V))) :
    ((Finset.univ : Finset V).filter
      (fun v => GrassmannAgreement.dualEvalLinearF2 v ∈
        AffineSheafGluing.affineCoset b d)).card =
      Nat.card (AffineSheafGluing.affineCoset b d) := by
  classical
  set e := labelDualEquiv V with he
  have hbij : Function.Bijective (GrassmannAgreement.dualEvalLinearF2 (V := V)) :=
    dualEvalLinearF2_bijective V
  -- The filter is the preimage of the coset under the bijection; count by `Nat.card`.
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective
    (fun x : {v : V // v ∈ (Finset.univ : Finset V).filter
        (fun v => GrassmannAgreement.dualEvalLinearF2 v ∈
          AffineSheafGluing.affineCoset b d)} =>
      (⟨GrassmannAgreement.dualEvalLinearF2 x.1, (Finset.mem_filter.mp x.2).2⟩ :
        AffineSheafGluing.affineCoset b d)) ?_
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext (hbij.1 h)
  · rintro ⟨g, hg⟩
    obtain ⟨v, hv⟩ := hbij.2 g
    refine ⟨⟨v, ?_⟩, ?_⟩
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [hv]; exact hg⟩
    · apply Subtype.ext; simpa using hv

/-! ## The spanning pushforward `1/4`. -/

/-- The fraction of `k`-tuples in `U` whose images under `res : U →ₗ Q` span `Q`. -/
def spanPushforward {U Q : Type*} [AddCommGroup U] [Module F2 U] [Fintype U] [DecidableEq U]
    [AddCommGroup Q] [Module F2 Q]
    (res : U →ₗ[F2] Q) (k : ℕ) : ℝ :=
  ((Finset.univ.filter
      (fun c : Fin k → U => Submodule.span F2 (Set.range (res ∘ c)) = ⊤)).card : ℝ) /
    ((Fintype.card U : ℝ) ^ k)

/-- **Generic constant-fiber pushforward count.**  If `f : A → B` between fintypes has every
fiber of the same cardinality `N`, then for any decidable predicate `P` on `B`, the number of
`a` with `P (f a)` is `N` times the number of `b` with `P b`. -/
theorem card_filter_comp_eq_of_const_fiber
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (Pr : B → Prop) [DecidablePred Pr] (N : ℕ)
    (hfib : ∀ b : B, (Finset.univ.filter (fun a => f a = b)).card = N) :
    (Finset.univ.filter (fun a => Pr (f a))).card =
      N * (Finset.univ.filter (fun b => Pr b)).card := by
  classical
  have hmaps : Set.MapsTo f
      ↑(Finset.univ.filter (fun a => Pr (f a)))
      ↑(Finset.univ.filter (fun b => Pr b)) := by
    intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    exact ha
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ b ∈ Finset.univ.filter (fun b => Pr b),
      ((Finset.univ.filter (fun a => Pr (f a))).filter (fun a => f a = b)).card = N := by
    intro b hb
    have hPb : Pr b := (Finset.mem_filter.mp hb).2
    rw [← hfib b, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro a _
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨hPb, rfl⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- **Fibers of a surjective linear map between fintypes are equicardinal to its kernel.**
For `g : M →ₗ[F2] Q'` surjective, the fiber over any `v` has cardinality `Nat.card (ker g)`. -/
theorem card_fiber_linearMap
    {M Q' : Type*} [AddCommGroup M] [Module F2 M] [Fintype M] [DecidableEq M]
    [AddCommGroup Q'] [Module F2 Q'] [Fintype Q'] [DecidableEq Q']
    (g : M →ₗ[F2] Q') (hg : Function.Surjective g) (v : Q') :
    (Finset.univ.filter (fun x => g x = v)).card = Nat.card (LinearMap.ker g) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hg v
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective
    (fun x : {x : M // x ∈ Finset.univ.filter (fun x => g x = v)} =>
      (⟨x.1 - x₀, ?_⟩ : LinearMap.ker g)) ?_
  · -- `x.1 - x₀ ∈ ker g`
    have hx : g x.1 = v := (Finset.mem_filter.mp x.2).2
    simp only [LinearMap.mem_ker, map_sub, hx, hx₀, sub_self]
  · constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      simp only [Subtype.mk.injEq, sub_left_inj] at h
      exact Subtype.ext h
    · rintro ⟨w, hw⟩
      refine ⟨⟨w + x₀, ?_⟩, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_add, hx₀, (LinearMap.mem_ker.mp hw), zero_add]
      · apply Subtype.ext; simp

/--
**Uniform pushforward under a surjective linear map.**

For a surjective `F₂`-linear map `res : U →ₗ Q`, the fraction of `k`-tuples in `U` whose
`res`-images span `Q` equals the spanning fraction in `Q` itself.

The post-composition `Φ = res.compLeft (Fin k) : (Fin k → U) →ₗ (Fin k → Q)`, `c ↦ res ∘ c`, is
surjective with all fibers of size `N = |ker Φ|`, and the `U`-side spanning event is the preimage
of the `Q`-side event `span (range v) = ⊤`.  So both the spanning count and the total count
multiply by `N`, which cancels in the ratio. -/
theorem spanPushforward_eq_spanFraction
    {U Q : Type*} [AddCommGroup U] [Module F2 U] [Fintype U] [DecidableEq U]
    [AddCommGroup Q] [Module F2 Q] [Fintype Q] [DecidableEq Q]
    (res : U →ₗ[F2] Q) (hsurj : Function.Surjective res) (k : ℕ) :
    spanPushforward res k = ProjectionCore.spanFraction Q k := by
  classical
  -- The post-composition `Φ c = res ∘ c`, a surjective linear map `(Fin k → U) → (Fin k → Q)`.
  set Φ : (Fin k → U) →ₗ[F2] (Fin k → Q) := res.compLeft (Fin k) with hΦ
  have hΦsurj : Function.Surjective Φ := by
    rw [hΦ, ← LinearMap.range_eq_top, LinearMap.range_compLeft,
      LinearMap.range_eq_top.mpr hsurj, Submodule.pi_top]
  set N : ℕ := Nat.card (LinearMap.ker Φ) with hN
  have hfib : ∀ v : Fin k → Q, (Finset.univ.filter (fun c => Φ c = v)).card = N :=
    fun v => card_fiber_linearMap Φ hΦsurj v
  -- (1) spanning-filter count multiplies by `N`.
  have hspan : (Finset.univ.filter
        (fun c : Fin k → U => Submodule.span F2 (Set.range (res ∘ c)) = ⊤)).card =
      N * (Finset.univ.filter
        (fun v : Fin k → Q => Submodule.span F2 (Set.range v) = ⊤)).card := by
    have := card_filter_comp_eq_of_const_fiber Φ
      (fun v : Fin k → Q => Submodule.span F2 (Set.range v) = ⊤) N hfib
    have hΦ_apply : ∀ c : Fin k → U, Φ c = res ∘ c := by
      intro c
      funext i
      simp [hΦ, LinearMap.compLeft_apply]
    simpa [hΦ_apply] using this
  -- (2) total count multiplies by `N`.
  have htot : Fintype.card (Fin k → U) = N * Fintype.card (Fin k → Q) := by
    have := card_filter_comp_eq_of_const_fiber Φ (fun _ : Fin k → Q => True) N hfib
    simpa [Finset.filter_true_of_mem, Finset.card_univ] using this
  rw [spanPushforward, ProjectionCore.spanFraction, hspan]
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin] at htot
  have hNpos : 0 < N := Nat.card_pos
  have hcardU : (Fintype.card U : ℝ) ^ k = (N : ℝ) * (Fintype.card Q : ℝ) ^ k := by
    exact_mod_cast htot
  rw [hcardU]
  push_cast
  rw [mul_div_mul_left]
  positivity

/--
**Spanning pushforward `1/4`.**

For a surjective `F₂`-linear `res : U →ₗ Q` with `finrank Q ≤ k`, at least a `1/4` fraction of
`k`-tuples in `U` have `res`-images spanning `Q`.  Immediate from `spanPushforward_eq_spanFraction`
and `ProjectionCore.spanFraction_ge_quarter`. -/
theorem spanPushforward_fraction_ge_quarter
    {U Q : Type*} [AddCommGroup U] [Module F2 U] [Fintype U] [DecidableEq U]
    [AddCommGroup Q] [Module F2 Q] [Fintype Q] [DecidableEq Q]
    (res : U →ₗ[F2] Q) (hsurj : Function.Surjective res)
    {k : ℕ} (hk : Module.finrank F2 Q ≤ k) :
    (1 : ℝ) / 4 ≤ spanPushforward res k := by
  rw [spanPushforward_eq_spanFraction res hsurj k]
  exact ProjectionCore.spanFraction_ge_quarter Q hk

end

end AffineCoreModel

end
end UniqueGames
