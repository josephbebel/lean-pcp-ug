import Hardness.FourToOne.Prelim.FoldedExtension

/-!
# How coarse must the folded index be?

`Hardness.FourToOne.foldedAgreement_gt_implies_legalExtension` takes its label as a function of the
*folded domain* `N ⊔ L`, where `N` is the subspace on which legality (`K`) is imposed.  This file
asks whether that indexing can be relaxed.  A label indexed by `L` itself is not enough:
`Hardness.FourToOne.not_foldedExtension_of_unfolded_label` shows the resulting
`L`-indexed statement is false.  The natural intermediate option is a label indexed by a quotient
of the window under which the successful `L`'s within a fibre share a label.

This file settles the question with a sharp dichotomy.  Write `P` for the subspace by which the
window is folded, so that the label is a function of `P ⊔ L`:

* **`foldedAgreement_gt_implies_legalExtension_of_le`: if `N ≤ P`, the theorem still holds.**
  Folding by anything *containing* the legality domain is free: it is the original theorem with
  `N` replaced by `P` and `K` pulled back along `N ≤ P`.
* **`not_foldedExtension_of_proper_index`: if `N ≰ P`, it is false**, even when `P ≠ ⊥`, and
  even when the folding is strictly coarser than `L` (two distinct window members are exhibited
  sharing a fibre).

So the fold-by space must *contain* `N`; there is no useful middle ground, and in particular
coarsening the index by any `P ⊊ N` buys nothing.

## Why the dichotomy is exactly this

The proof of `foldedAgreement_card_le` bounds each fibre by `foldedFiber_card`, which needs the
difference `f - lab T` to be nonzero somewhere on `W ⊓ T`.  That is supplied by contradiction: if
`f` and `lab T` agree on all of `W ⊓ T` then `exists_glue` produces an ambient `F` with
`F|_W = f` and `F|_T = lab T`, and `F` is *legal* because `N ≤ T` makes `F|_N = (lab T)|_N ∈ K`.
Strip `N ≤ T` and the glued functional's restriction to `N` is unconstrained, so no contradiction
arises and the fibres on which `lab` happens to agree with `f` across `W ⊓ T` are unbounded.  The
counterexample below is exactly such a fibre.

## Consequence for Alice's question in Game3

`⊕𝒰 ≤ 𝒩(ℰ,𝒰)` (`Hardness.FourToOne.checkSpace_le_aliceSpace`), so `L + 𝒩 = (L + ⊕𝒰) + 𝒩`:
the pair `(L + 𝒩, L + ⊕𝒰)` carries exactly the information of `L + ⊕𝒰`, and folding by `⊕𝒰` is
folding by a `P` with `P ≤ 𝒩` and `𝒩 ≰ P` whenever `⊕𝒰 ≠ 𝒩`.  The dichotomy therefore rules out
indexing Alice's answers by such a pair, and forces Alice's question to determine
`L + 𝒩(ℰ,𝒰)` and nothing finer, i.e. Definition 6.29 as printed.
-/

namespace Hardness.FourToOne

open Boolean Boolean Boolean

noncomputable section

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-! ## Restricting twice is restricting once -/

theorem domRestrict_comp_inclusion {N P : Submodule F2 V} (hNP : N ≤ P) (g : V →ₗ[F2] F2) :
    ((g.domRestrict P).comp (Submodule.inclusion hNP)) = g.domRestrict N := by
  ext v
  rfl

/-! ## The positive half: folding by a space that contains `N` is free -/

/-- **Folding by any `P ⊇ N` is free.**  If the label is a function of `P ⊔ L` for some `P`
*containing* the legality domain `N`, the folded-extension theorem still applies: run the original
theorem at `N := P`, with legality pulled back along `N ≤ P`. -/
theorem foldedAgreement_gt_implies_legalExtension_of_le [Finite V] [Module.Finite F2 V]
    {N P W Q : Submodule F2 V} {ell q : ℕ} (hNP : N ≤ P)
    (hQW : Q ≤ W) (hQ : Module.finrank F2 ↥Q = q)
    (hqell : q ≤ ell) (hellW : ell ≤ Module.finrank F2 ↥W)
    (K : Set (↥N →ₗ[F2] F2))
    (lab : Submodule F2 V → (V →ₗ[F2] F2))
    (f : V →ₗ[F2] F2)
    (Ev : Submodule F2 V → Prop)
    (hlab : ∀ L : Submodule F2 V, Module.finrank F2 ↥L = ell → Q ≤ L → L ≤ W → Ev L →
      (lab (P ⊔ L)).domRestrict N ∈ K)
    (hEv : ∀ L : Submodule F2 V, Module.finrank F2 ↥L = ell → Q ≤ L → L ≤ W → Ev L →
      ∀ v ∈ L, lab (P ⊔ L) v = f v)
    (hgt : ((2 : ℝ) ^ (ell - q))⁻¹
      < zoomProb ell Q W (fun L => Ev (L : Submodule F2 V))) :
    ∃ ftilde : V →ₗ[F2] F2, (∀ v ∈ W, ftilde v = f v) ∧ ftilde.domRestrict N ∈ K := by
  classical
  obtain ⟨ftilde, hW, hP⟩ :=
    foldedAgreement_gt_implies_legalExtension (N := P) hQW hQ hqell hellW
      {φ : ↥P →ₗ[F2] F2 | φ.comp (Submodule.inclusion hNP) ∈ K} lab f Ev
      (fun L hL hQL hLW hEvL => by
        simp only [Set.mem_ofPred_eq, domRestrict_comp_inclusion]
        exact hlab L hL hQL hLW hEvL)
      hEv hgt
  refine ⟨ftilde, hW, ?_⟩
  simp only [Set.mem_ofPred_eq, domRestrict_comp_inclusion] at hP
  exact hP

/-! ## The negative half: any strictly smaller index is refuted

The witness lives in `𝔽₂³`.  Writing `e₀, e₁, e₂` for the coordinate vectors:

* `N = ker(proj 1)` (the `e₀,e₂`-plane) is the legality domain, `K = {0}`;
* `P = ker(proj 0) ⊓ ker(proj 1)` (the `e₂`-line) is the fold-by space, so `⊥ ≠ P ≤ N` and
  `N ≰ P`;
* `W = ⊤`, `f = proj 0`, and the window is the lines meeting `N` trivially — the four lines
  through a vector with `v 1 = 1`;
* the label is `lab S = if S ≤ ker(proj 0) then 0 else proj 1`, a function of `S = P ⊔ L` alone.

Both label values kill `N`, so legality is automatic; and on each window member the label agrees
with `f`, because `v 1 = 1` there and the test `L ≤ ker(proj 0)` decides whether `v 0` is `0` or
`1`.  Yet `f` itself disagrees with `0` on `N`, so no legal ambient extension exists. -/

/-- The coordinate projection `v ↦ v i` on `𝔽₂³`. -/
private abbrev pr (i : Fin 3) : (Fin 3 → F2) →ₗ[F2] F2 :=
  LinearMap.proj (R := F2) (φ := fun _ : Fin 3 => F2) i

/-- The coordinate vector `eᵢ` of `𝔽₂³`. -/
private abbrev ev (i : Fin 3) : Fin 3 → F2 := Pi.single i 1

private theorem pr_ev (i j : Fin 3) : pr i (ev j) = if i = j then 1 else 0 := by
  simp [Pi.single_apply]

/-- **A label indexed by `P ⊔ L` with `N ≰ P` does not force a legal extension**, even when the
folding is nontrivial (`P ≠ ⊥`) and strictly coarser than the window (the third clause exhibits
two distinct window members in one fibre).

Together with `foldedAgreement_gt_implies_legalExtension_of_le` this shows the fold-by space must
contain `N`. -/
theorem not_foldedExtension_of_proper_index :
    ∃ (N P W : Submodule F2 (Fin 3 → F2)) (ν : ↥N →ₗ[F2] F2)
      (f : (Fin 3 → F2) →ₗ[F2] F2) (lab : Submodule F2 (Fin 3 → F2) → ((Fin 3 → F2) →ₗ[F2] F2)),
      -- the fold-by space is nontrivial, sits inside `N`, and does not contain it
      (P ≠ ⊥ ∧ P ≤ N ∧ ¬ N ≤ P) ∧
      -- the window is nonempty
      (∃ L : Submodule F2 (Fin 3 → F2),
        Module.finrank F2 ↥L = 1 ∧ L ≤ W ∧ Disjoint L N) ∧
      -- the folding is strictly coarser than `L`: two distinct window members share a fibre
      (∃ L₁ L₂ : Submodule F2 (Fin 3 → F2), L₁ ≠ L₂ ∧
        (Module.finrank F2 ↥L₁ = 1 ∧ L₁ ≤ W ∧ Disjoint L₁ N) ∧
        (Module.finrank F2 ↥L₂ = 1 ∧ L₂ ≤ W ∧ Disjoint L₂ N) ∧ P ⊔ L₁ = P ⊔ L₂) ∧
      -- the label is legal and agrees with `f` on every window member
      (∀ L : Submodule F2 (Fin 3 → F2), Module.finrank F2 ↥L = 1 → L ≤ W → Disjoint L N →
        (∀ v : ↥N, lab (P ⊔ L) (v : Fin 3 → F2) = ν v) ∧
        (∀ v : ↥L, lab (P ⊔ L) (v : Fin 3 → F2) = f v)) ∧
      -- yet there is no legal ambient extension
      ¬ ∃ ftilde : (Fin 3 → F2) →ₗ[F2] F2,
        (∀ v ∈ W, ftilde v = f v) ∧ (∀ v : ↥N, ftilde (v : Fin 3 → F2) = ν v) := by
  classical
  -- `e₂` lies in the fold-by space and `e₀` lies in `N`
  have he2P : ev 2 ∈ LinearMap.ker (pr 0) ⊓ LinearMap.ker (pr 1) := by
    constructor <;> · refine LinearMap.mem_ker.2 ?_; rw [pr_ev]; decide
  have he0N : ev 0 ∈ LinearMap.ker (pr 1) := by
    refine LinearMap.mem_ker.2 ?_; rw [pr_ev]; decide
  -- window members are the lines through a vector with `v 1 = 1`
  have hwin : ∀ x : Fin 3 → F2, x 1 = 1 →
      Module.finrank F2 ↥(F2 ∙ x) = 1 ∧ (F2 ∙ x : Submodule F2 (Fin 3 → F2)) ≤ ⊤ ∧
        Disjoint (F2 ∙ x : Submodule F2 (Fin 3 → F2)) (LinearMap.ker (pr 1)) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h; rw [h] at hx; simp at hx
    refine ⟨finrank_span_singleton hx0, le_top, Submodule.disjoint_def.2 fun z hz hzN => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hc : c = 0 := by
      have hk := LinearMap.mem_ker.1 hzN
      simp only [LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, hx, mul_one] at hk
      exact hk
    simp [hc]
  refine ⟨LinearMap.ker (pr 1), LinearMap.ker (pr 0) ⊓ LinearMap.ker (pr 1), ⊤, 0, pr 0,
    fun S => if S ≤ LinearMap.ker (pr 0) then 0 else pr 1, ⟨?_, inf_le_right, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- `P ≠ ⊥`
    intro hbot
    rw [hbot, Submodule.mem_bot] at he2P
    have := congrFun he2P (2 : Fin 3)
    simp at this
  · -- `N ≰ P`
    intro hle
    have h2 : ev 0 ∈ LinearMap.ker (pr 0) := (Submodule.mem_inf.1 (hle he0N)).1
    have := LinearMap.mem_ker.1 h2
    rw [pr_ev] at this
    simp at this
  · -- the window is nonempty
    exact ⟨F2 ∙ ev 1, hwin (ev 1) (by rw [show (ev 1) 1 = pr 1 (ev 1) from rfl, pr_ev]; decide)⟩
  · -- the folding is strictly coarser
    have h1 : (ev 1) 1 = 1 := by rw [show (ev 1) 1 = pr 1 (ev 1) from rfl, pr_ev]; decide
    have h2 : (ev 1 + ev 2) 1 = 1 := by
      show pr 1 (ev 1 + ev 2) = 1
      rw [map_add, pr_ev, pr_ev]; decide
    refine ⟨F2 ∙ ev 1, F2 ∙ (ev 1 + ev 2), ?_, hwin _ h1, hwin _ h2, ?_⟩
    · -- distinct: `e₁ ∉ span{e₁+e₂}`
      intro hEq
      have hmem : ev 1 ∈ (F2 ∙ (ev 1 + ev 2) : Submodule F2 (Fin 3 → F2)) := by
        rw [← hEq]; exact Submodule.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
      have hA : c * ((ev 1 + ev 2) 1) = (ev 1) 1 := congrFun hc (1 : Fin 3)
      have hB : c * ((ev 1 + ev 2) 2) = (ev 1) 2 := congrFun hc (2 : Fin 3)
      rw [h2, h1, mul_one] at hA
      have h22 : (ev 1 + ev 2) 2 = 1 := by
        show pr 2 (ev 1 + ev 2) = 1
        rw [map_add, pr_ev, pr_ev]; decide
      have h12 : (ev 1) 2 = 0 := by
        show pr 2 (ev 1) = 0
        rw [pr_ev]; decide
      rw [h22, h12, mul_one, hA] at hB
      exact absurd hB (by decide)
    · -- the two fibres coincide
      have hrw : ev 1 = (ev 1 + ev 2) + ev 2 := by
        funext i
        have hcc : (ev 2) i + (ev 2) i = 0 := by
          generalize ((ev 2) i : F2) = c
          revert c
          decide
        simp only [Pi.add_apply]
        rw [add_assoc, hcc, add_zero]
      refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
      · refine (Submodule.span_le).2 ?_
        rintro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        rw [SetLike.mem_coe]
        have hmem : (ev 1 + ev 2) + ev 2
            ∈ (LinearMap.ker (pr 0) ⊓ LinearMap.ker (pr 1)) ⊔ (F2 ∙ (ev 1 + ev 2)) :=
          Submodule.add_mem _
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
            (Submodule.mem_sup_left he2P)
        rwa [← hrw] at hmem
      · refine (Submodule.span_le).2 ?_
        rintro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        rw [SetLike.mem_coe]
        exact Submodule.add_mem _
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
          (Submodule.mem_sup_left he2P)
  · -- the label is legal on `N` and agrees with `f` on every window member
    intro L hL _ hdis
    have hsup : ((LinearMap.ker (pr 0) ⊓ LinearMap.ker (pr 1)) ⊔ L ≤ LinearMap.ker (pr 0))
        ↔ L ≤ LinearMap.ker (pr 0) :=
      ⟨fun h => le_trans le_sup_right h, fun h => sup_le inf_le_left h⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · dsimp only
      by_cases hc : (LinearMap.ker (pr 0) ⊓ LinearMap.ker (pr 1)) ⊔ L ≤ LinearMap.ker (pr 0)
      · rw [ite_eq_left hc]; simp
      · rw [ite_eq_right hc]
        simp
    · dsimp only
      by_cases hc : (LinearMap.ker (pr 0) ⊓ LinearMap.ker (pr 1)) ⊔ L ≤ LinearMap.ker (pr 0)
      · rw [ite_eq_left hc]
        simpa using (LinearMap.mem_ker.1 (hsup.1 hc v.2)).symm
      · rw [ite_eq_right hc]
        obtain ⟨x, hx0, hxspan⟩ := finrank_eq_one_iff'.1 hL
        have hx1 : (x : Fin 3 → F2) 1 = 1 := by
          have hne : (x : Fin 3 → F2) 1 ≠ 0 := by
            intro h
            exact hx0 (Subtype.ext (Submodule.disjoint_def.1 hdis _ x.2
              (LinearMap.mem_ker.2 (by simpa using h))))
          revert hne
          generalize ((x : Fin 3 → F2) 1) = c
          revert c
          decide
        have hx00 : (x : Fin 3 → F2) 0 = 1 := by
          rw [hsup] at hc
          obtain ⟨y, hyL, hy0⟩ := SetLike.not_le_iff_exists.1 hc
          obtain ⟨c, hc'⟩ := hxspan ⟨y, hyL⟩
          have hyx : y = c • (x : Fin 3 → F2) := by
            have hval := congrArg (Subtype.val) hc'
            simpa using hval.symm
          have hne : (x : Fin 3 → F2) 0 ≠ 0 := by
            intro h
            refine hy0 (LinearMap.mem_ker.2 ?_)
            simp only [LinearMap.proj_apply, hyx, Pi.smul_apply, smul_eq_mul, h, mul_zero]
          revert hne
          generalize ((x : Fin 3 → F2) 0) = c
          revert c
          decide
        obtain ⟨c, hc'⟩ := hxspan v
        have hvx : (v : Fin 3 → F2) = c • (x : Fin 3 → F2) := by
          have hval := congrArg (Subtype.val) hc'
          simpa using hval.symm
        show (v : Fin 3 → F2) 1 = (v : Fin 3 → F2) 0
        rw [hvx]
        simp [hx1, hx00]
  · -- no legal ambient extension
    rintro ⟨ft, hW, hN⟩
    have h0 := hN ⟨_, he0N⟩
    have h1 := hW (ev 0) Submodule.mem_top
    rw [h1] at h0
    simp only [LinearMap.zero_apply] at h0
    rw [pr_ev] at h0
    simp at h0

end

end Hardness.FourToOne
