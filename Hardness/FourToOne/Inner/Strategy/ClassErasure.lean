import Hardness.FourToOne.Inner.Strategy.ListPadding

set_option synthInstance.maxSize 4000

/-!
# Restriction-class erasure for the list-size bound

Part of the proof of the list-size bound (Lemma 3.6 of TR26-179, "On the Hardness of 4-to-1
Games with Perfect Completeness") on an Alice-packet space, as used in the first event of
Claim 6.58. Fix a zoom-in `Q` with a complement `U`, and split `LIST_Q^τ(F)` into classes by the
restriction `λ = f|_Q` of each pair. A pair of the class `λ` is erased by shifting it by an
extension `λ̂` of `λ` and taking its trace in `U` (`erasedPair`). The erased pairs live on `U`
and are read against a total table on `U` (`erasedAssignment`), built from a nil-padding `F₀`
of `F` and a filler table `D`.

## Main results

* `exists_intrinsic_complement_filler`: a filler `D` that agrees with every pair on only a
  `τ₀¹²/(2·10⁹)` fraction of each window of codimension at most `2q₀`.
* `class_erasure_of_uniform_errors`: erasure is injective on each class, preserves codimension
  and occurrence, and the two error terms only raise the maximality threshold, from `τ` to
  `τ + ε`.
* `exists_intrinsic_class_erasure`: the combination on an Alice-packet space under
  Condition 3.9.

The sunflower bound that uses this erasure is in
`Hardness.FourToOne.Inner.Strategy.ListBounds`.
-/

namespace Hardness.FourToOne.Inner

open Boolean Grassmann UniqueGames.DKKMS
open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The complement of a small pin has enough dimensions for the filler construction. -/
theorem intrinsic_filler_dimension {C : ℝ} (P : Condition39 C) {q u : ℕ}
    (hQ : q ≤ P.q₀) (hsum : q + u = 9 * P.k ^ 2 * P.t) :
    (2 * P.q₀ + 4) * (2 * P.q₀ + (P.ell₁ - q)) + 1 ≤ u := by
  have h40q := (shadow_sunflower_parameters P).1
  have hkℓ : P.ell₁ ≤ P.k := by exact_mod_cast cond39_ell₁_le_k P
  have hfirst : (2 * P.q₀ + 4) * (2 * P.q₀ + P.ell₁) + 1 + P.q₀ ≤ 9 * P.ell₁ ^ 2 := by
    nlinarith [P.q₀_pos]
  have hsecond : 9 * P.ell₁ ^ 2 ≤ 9 * P.k ^ 2 := by nlinarith
  have hthird : 9 * P.k ^ 2 ≤ 9 * P.k ^ 2 * P.t := by nlinarith [P.t_pos]
  have hmono : (2 * P.q₀ + 4) * (2 * P.q₀ + (P.ell₁ - q))
      ≤ (2 * P.q₀ + 4) * (2 * P.q₀ + P.ell₁) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.sub_le _ _) _)
  omega

theorem exists_complement_filler {C : ℝ} (P : Condition39 C) {q : ℕ}
    (U : Type*) [AddCommGroup U] [Module F2 U] [Finite U] [Module.Finite F2 U]
    (hQ : q ≤ P.q₀) (hsum : q + Module.finrank F2 U = 9 * P.k ^ 2 * P.t) :
    ∃ D : Assignment (P.ell₁ - q) U,
      ∀ p : Pair U, submoduleCodim p.W ≤ 2 * P.q₀ →
        (((zoom (P.ell₁ - q) (⊥ : Submodule F2 U) p.W).filter
          fun N => agreesWith D p N = 1).card : ℝ) ≤
          (P.τ 0 ^ 12 / 10 ^ 9 / 2) *
            (zoom (P.ell₁ - q) (⊥ : Submodule F2 U) p.W).card := by
  have h40q := (shadow_sunflower_parameters P).1
  have hqw : 0 + 2 * P.q₀ + 4 ≤ P.ell₁ - q := by
    have := P.q₀_pos
    omega
  have hcal : 12 ≤ (2 : ℝ) ^ (P.ell₁ - q) *
      (P.τ 0 ^ 12 / 10 ^ 9 / 2) := by
    apply (nilPadding_budget P).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdim := intrinsic_filler_dimension P hQ hsum
  obtain ⟨D,hD⟩ := exists_table_small_zoom_agreement_exp 0 (2 * P.q₀)
    (P.ell₁ - q) (P.τ 0 ^ 12 / 10 ^ 9 / 2) hqw hcal U
    (⊥ : Submodule F2 U) (by simp) hdim
  exact ⟨D,fun p hp => hD p hp bot_le⟩

/-- On an Alice-packet space with zoom-in `Q` (`dim Q ≤ q₀`) and complement `U`, there is a total
table `D` on the `(ℓ₁ - dim Q)`-dimensional subspaces of `U` that agrees with any pair `p` on `U`
with `codim p.W ≤ 2q₀` on at most a `τ₀¹²/(2·10⁹)` fraction of `Zoom[0, p.W]`. -/
theorem exists_intrinsic_complement_filler {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} (pa : AlicePacket3 H P.k P.t)
    (Q U : Submodule F2 (alicePacketSpace pa))
    (hQ : Module.finrank F2 Q ≤ P.q₀) (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥) :
    ∃ D : Assignment (P.ell₁ - Module.finrank F2 Q) U,
      ∀ p : Pair U, submoduleCodim p.W ≤ 2 * P.q₀ →
        (((zoom (P.ell₁ - Module.finrank F2 Q) (⊥ : Submodule F2 U) p.W).filter
          fun N => agreesWith D p N = 1).card : ℝ) ≤
          (P.τ 0 ^ 12 / 10 ^ 9 / 2) *
            (zoom (P.ell₁ - Module.finrank F2 Q) (⊥ : Submodule F2 U) p.W).card := by
  have hsum := finrank_complement hQU hQUbot
  rw [finrank_alicePacketSpace] at hsum
  exact exists_complement_filler P U hQ hsum

/-- The four conclusions of restriction-class erasure for the class `λ`. Let `S` be the pairs of
`LIST_Q^τ(F)` whose restriction to `Q` is `λ`, and `E` the image of `S` under
`erasedPair U λ̂`. Then `E` has the same cardinality as `S`, every pair in `E` has codimension at
most `w`, every pair in `E` `τ`-occurs in the erased table built from `F₀`, `λ̂`, `λ` and `D`,
and no strict extension of a pair in `E` occurs there at threshold `τ + ε`. -/
def classErasureProperties
    {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X] [Module.Finite F2 X]
    (ell w : ℕ) (τ : ℕ → ℝ) (ε : ℝ)
    (Q U : Submodule F2 X) (hq : Module.finrank F2 Q ≤ ell) (hQUbot : Q ⊓ U = ⊥)
    (F : PartialAssignment X ell) (F₀ : Assignment ell X)
    (D : Assignment (ell - Module.finrank F2 Q) U)
    (lam : LocalFun Q) (lamhat : X →ₗ[F2] F2) : Prop :=
  let S := (LIST ell w τ Q F).toFinset.filter (fun p => classOfPair Q p = lam)
  let E := S.image (erasedPair U lamhat)
  E.card = S.card ∧
    (∀ p ∈ E, submoduleCodim p.W ≤ w) ∧
    (∀ p ∈ E, Occurs (erasedAssignment hq hQUbot rfl F₀ lamhat lam D) τ p) ∧
    ∀ p ∈ E, ∀ p', StrictlyExtends p p' →
      ¬ Occurs (erasedAssignment hq hQUbot rfl F₀ lamhat lam D)
        (fun i => τ i + ε) p'


/-- Restriction-class erasure. Suppose `F₀` is a nil-padding of `F` whose agreement in each window
of codimension at most `w` exceeds that of `F` by at most `ε/2`, and the filler `D` agrees with any
pair of codimension at most `w` on at most an `ε/2` fraction of its window. Then for every class
`λ` and every extension `λ̂` of `λ`, `classErasureProperties` holds. -/
theorem class_erasure_of_uniform_errors
    {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X] [Module.Finite F2 X]
    (ell w : ℕ) (τ : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hτpos : ∀ i ≤ w, 0 < τ i)
    (Q U : Submodule F2 X) (hq : Module.finrank F2 Q ≤ ell)
    (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥)
    (F : PartialAssignment X ell) (F₀ : Assignment ell X) (hpad : IsNilPadding F₀ F)
    (hexcess : ∀ p : Pair X, submoduleCodim p.W ≤ w →
      zoomProb ell Q p.W (AgreesWithPair (PartialAssignment.ofTotal F₀) p)
        ≤ zoomProb ell Q p.W (AgreesWithPair F p) + ε / 2)
    (D : Assignment (ell - Module.finrank F2 Q) U)
    (hD : ∀ p : Pair U, submoduleCodim p.W ≤ w →
      (((zoom (ell - Module.finrank F2 Q) (⊥ : Submodule F2 U) p.W).filter
        fun N => agreesWith D p N = 1).card : ℝ) ≤
        (ε / 2) * (zoom (ell - Module.finrank F2 Q) (⊥ : Submodule F2 U) p.W).card)
    (lam : LocalFun Q) (lamhat : X →ₗ[F2] F2) (hlamhat : globalRes lamhat Q = lam) :
    classErasureProperties ell w τ ε Q U hq hQUbot F F₀ D lam lamhat := by
  classical
  let S := (LIST ell w τ Q F).toFinset.filter
    (fun p => classOfPair Q p = lam)
  let E := S.image (erasedPair U lamhat)
  have hS (p) (hp : p ∈ S) : p ∈ LIST ell w τ Q F :=
    Set.mem_toFinset.mp (Finset.mem_filter.mp hp).1
  have hQW : ∀ p ∈ S, Q ≤ p.W := by
    intro p hp
    have hocc := occursQ_of_occurring (occurring_ofTotal_of_isNilPadding hpad (hS p hp).1)
    by_contra hnot
    have hempty : zoom ell Q p.W = ∅ :=
      Finset.eq_empty_of_forall_notMem fun L hL =>
        hnot (le_trans (mem_zoom.1 hL).1 (mem_zoom.1 hL).2)
    have hzero : agrWith F₀ Q p = 0 := by
      rw [agrWith,hempty,Probability.avgOn,dite_eq_left (by simp)]
    rw [OccursQ,hzero] at hocc
    exact (not_lt_of_ge hocc) (hτpos _ (hS p hp).1.1)
  have hclassEq : ∀ p, ∀ hp : p ∈ S, resLE (hQW p hp) p.g = lam := by
    intro p hp
    have hc := (Finset.mem_filter.mp hp).2
    rw [classOfPair,dite_eq_left (hQW p hp)] at hc
    exact hc
  have hcardE : E.card = S.card := by
    apply Finset.card_image_iff.2
    intro p₁ hp₁ p₂ hp₂ heq
    exact erasedPair_injective_on_class hQU hQUbot lamhat lam
      (hQW p₁ hp₁) (hQW p₂ hp₂) (hclassEq p₁ hp₁) (hclassEq p₂ hp₂) heq
  have hEcod : ∀ p ∈ E, submoduleCodim p.W ≤ w := by
    intro p hp
    obtain ⟨p0,hp0,rfl⟩ := Finset.mem_image.mp hp
    rw [erasedPair,submoduleCodim_traceSub hQU hQUbot rfl (hQW p0 hp0)]
    exact (hS p0 hp0).1.1
  refine ⟨hcardE,hEcod,?_,?_⟩
  · intro p hp
    obtain ⟨p0,hp0,rfl⟩ := Finset.mem_image.mp hp
    exact occurs_erased_of_occursQ (hq) hQU hQUbot rfl (hQW p0 hp0)
      F₀ lamhat lam hlamhat D (hclassEq p0 hp0) τ
      (occursQ_of_occurring (occurring_ofTotal_of_isNilPadding hpad (hS p0 hp0).1))
  · intro p hp p' hext hocc
    obtain ⟨p0,hp0,hpEq⟩ := Finset.mem_image.mp hp
    subst hpEq
    have hp'cod : submoduleCodim p'.W ≤ w :=
      (submoduleCodim_le_of_le hext.2.1).trans
        (hEcod _ (Finset.mem_image.mpr ⟨p0,hp0,rfl⟩))
    obtain ⟨g,hg⟩ := p'.g.exists_extend
    have hDbad := hD p' hp'cod
    have hglobal : (((zoom (ell - Module.finrank F2 Q) (⊥ : Submodule F2 U) p'.W).filter
        fun N => D N = globalRes g (N : Submodule F2 U)).card : ℝ)
        ≤ (ε / 2) *
          (zoom (ell - Module.finrank F2 Q) (⊥ : Submodule F2 U) p'.W).card := by
      refine le_trans (le_of_eq ?_) hDbad
      apply congrArg (fun T : Finset (GrVertex (ell - Module.finrank F2 Q) U) => (T.card : ℝ))
      ext N
      simp only [Finset.mem_filter]
      refine and_congr_right fun hN => ?_
      have hNW : (N : Submodule F2 U) ≤ p'.W := (mem_zoom.mp hN).2
      have hres : globalRes g (N : Submodule F2 U) = resLE hNW p'.g := by
        rw [← hg]
        rfl
      rw [agreesWith,dite_eq_left hNW,hres]
      constructor
      · intro hDN
        rw [ite_eq_left hDN]
      · intro hDN
        by_cases heq : D N = resLE hNW p'.g
        · exact heq
        · rw [ite_eq_right heq] at hDN
          exact absurd hDN zero_ne_one
    have hτ : (fun j => τ j + ε / 2 + ε / 2)
        = (fun j => τ j + ε) := by
      funext j
      ring
    have hocc' := hocc
    rw [← hτ] at hocc'
    have hpullOcc := occursQ_pull_of_occurs_erased_add (hq) hQU hQUbot rfl
      F₀ lamhat lam hlamhat D g hg (fun i => τ i + ε / 2)
      (ε / 2) (by positivity) hglobal hocc'
    have hpullQ : Q ≤ (pullPair hQUbot p'.g lamhat lam).W := le_sup_left
    have htrace : traceSub U (pullPair hQUbot p'.g lamhat lam).W = p'.W :=
      traceSub_sup_liftSub hQUbot p'.W
    have hcodpull : submoduleCodim (pullPair hQUbot p'.g lamhat lam).W = submoduleCodim p'.W := by
      have h := submoduleCodim_traceSub hQU hQUbot rfl hpullQ
      exact (htrace ▸ h).symm
    have hpullExt := strictlyExtends_pullPair hQU hQUbot (hQW p0 hp0)
      (hclassEq p0 hp0) lamhat hext.1 hext.2.2
    exact not_occurring_ofTotal_of_small_excess
      (hexcess _ (by rw [hcodpull]; exact hp'cod))
      ((hS p0 hp0).2 _ (pairLT_iff_strictlyExtends.mpr hpullExt))
      (occurring_of_occursQ (by rw [hcodpull]; exact hp'cod) hpullOcc)


/-- Restriction-class erasure on an Alice-packet space under Condition 3.9: for a partial table `F`
and a zoom-in `Q` of dimension at most `q₀` with complement `U`, there are a nil-padding `F₀` of
`F` and a filler `D` on `U` such that every class `λ` has an extension `λ̂` for which
`classErasureProperties` holds with `w = 2q₀` and error `ε = τ₀¹²/10⁹`. -/
theorem exists_intrinsic_class_erasure {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} (pa : AlicePacket3 H P.k P.t)
    (Q U : Submodule F2 (alicePacketSpace pa)) (hQ : Module.finrank F2 Q ≤ P.q₀)
    (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥)
    (F : PartialAssignment (alicePacketSpace pa) P.ell₁) :
    ∃ F₀ : Assignment P.ell₁ (alicePacketSpace pa), IsNilPadding F₀ F ∧
      ∃ D : Assignment (P.ell₁ - Module.finrank F2 Q) U,
        ∀ lam : LocalFun Q, ∃ lamhat : alicePacketSpace pa →ₗ[F2] F2,
          globalRes lamhat Q = lam ∧
          classErasureProperties P.ell₁ (2 * P.q₀) P.τ (P.τ 0 ^ 12 / 10 ^ 9)
            Q U (hQ.trans (q₀_le_ell₁ P)) hQUbot F F₀ D lam lamhat := by
  classical
  obtain ⟨F₀,hpad,hexcess⟩ := exists_intrinsic_nilPadding_small_excess P pa Q hQ F
  obtain ⟨D,hD⟩ := exists_intrinsic_complement_filler P pa Q U hQ hQU hQUbot
  refine ⟨F₀,hpad,D,?_⟩
  intro lam
  obtain ⟨lamhat,hlamhat⟩ := lam.exists_extend
  refine ⟨lamhat,hlamhat,?_⟩
  exact class_erasure_of_uniform_errors P.ell₁ (2 * P.q₀) P.τ
    (P.τ 0 ^ 12 / 10 ^ 9) (by positivity) P.τ_pos Q U (hQ.trans (q₀_le_ell₁ P))
    hQU hQUbot F F₀ hpad hexcess D hD lam lamhat hlamhat



end
end Hardness.FourToOne.Inner
