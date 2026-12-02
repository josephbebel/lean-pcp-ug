import UniqueGames.BKS.Chart.Homomorphism

/-!
# The affine decoder in a Grassmann chart

This is the algebraic decoder step in the comparison of the shortcode test with the Grassmann test
in Barak–Kothari–Steurer (BKS), *Small-set expansion in shortcode graph and the 2-to-2
conjecture*.  A graph chart identifies an `ell`-space with the row map of a matrix.  Consequently
an affine shortcode decoder `M ↦ M z + u` is exactly the restriction of the ambient functional
`(x, y) ↦ ⟪x, u⟫ + ⟪y, z⟫` to that graph (`chartLabeling_eq_affine_iff_globalRes`), and a
shortcode-test edge accepts exactly when the two local Grassmann functions agree on the
intersection of the graph subspaces (`acceptsPair_chartLabeling_iff_agreeOn_eq_one`).

The passage from the global Grassmann test to a good random chart is a separate finite incidence
statement, proved in the `UniqueGames.BKS.GrassmannTest` modules.
-/

noncomputable section

namespace UniqueGames.BKS

open DKKMS
open scoped Matrix
open Boolean Grassmann

/-- On a graph chart, agreement with an affine shortcode decoder is equivalent
to agreement with the corresponding ambient linear functional. -/
theorem chartLabeling_eq_affine_iff_globalRes {ell m : ℕ}
    (F : Assignment ell (ChartAmbient ell m))
    (z : Fin m → F2) (u : Fin ell → F2) (M : Mat ell m) :
    chartLabeling F M = affine z u M ↔
      F (graphVertex M) =
        Grassmann.globalRes (rightConstraintFunctional z u) (graphSubmodule M) := by
  let gm : (Fin ell → F2) →ₗ[F2] (graphSubmodule M) :=
    (graphMap M).codRestrict (graphSubmodule M)
      (fun x => LinearMap.mem_range.2 ⟨x, rfl⟩)
  have hAc (c : Fin ell → F2) :
      rightConstraintFunctional z u (graphMap M c) =
        leftDotMap (affine z u M) c := by
    change c ⬝ᵥ u + Matrix.vecMul c M ⬝ᵥ z =
      c ⬝ᵥ (M *ᵥ z + u)
    rw [dotProduct_add, Matrix.dotProduct_mulVec]
    abel
  have hcomp :
      (Grassmann.globalRes (rightConstraintFunctional z u) (graphSubmodule M)).comp gm =
        leftDotMap (affine z u M) := by
    apply Module.Basis.ext (Pi.basisFun F2 (Fin ell))
    intro i
    rw [Pi.basisFun_apply]
    change rightConstraintFunctional z u (graphMap M (Pi.single i 1)) =
      leftDotMap (affine z u M) (Pi.single i 1)
    exact hAc (Pi.single i 1)
  have hFbasis (i : Fin ell) :
      F (graphVertex M) (gm (Pi.single i 1)) = chartLabeling F M i := by
    change F (graphVertex M) (gm (Pi.single i 1)) =
      F (graphVertex M) ⟨graphMap M (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩
    congr 1
  have hfcomp :
      (F (graphVertex M)).comp gm =
        leftDotMap (chartLabeling F M) := by
    apply Module.Basis.ext (Pi.basisFun F2 (Fin ell))
    intro i
    rw [Pi.basisFun_apply]
    change F (graphVertex M) (gm (Pi.single i 1)) =
      leftDotMap (chartLabeling F M) (Pi.single i 1)
    rw [hFbasis]
    change chartLabeling F M i = (Pi.single i 1) ⬝ᵥ chartLabeling F M
    exact (single_one_dotProduct i (chartLabeling F M)).symm
  constructor
  · intro h
    have heqcomp :
        (F (graphVertex M)).comp gm =
          (Grassmann.globalRes (rightConstraintFunctional z u) (graphSubmodule M)).comp gm := by
      calc
        (F (graphVertex M)).comp gm = leftDotMap (chartLabeling F M) := hfcomp
        _ = leftDotMap (affine z u M) := congrArg leftDotMap h
        _ = (Grassmann.globalRes (rightConstraintFunctional z u) (graphSubmodule M)).comp gm :=
          hcomp.symm
    apply LinearMap.ext
    intro x
    rcases LinearMap.mem_range.1 x.property with ⟨c, hc⟩
    have hx : x = gm c := by
      apply Subtype.ext
      exact hc.symm
    rw [hx]
    exact congrArg (fun k => k c) heqcomp
  · intro h
    funext i
    have hcomp' := congrArg (fun k : (graphSubmodule M) →ₗ[F2] F2 => k.comp gm) h
    have hi := congrArg (fun k : (Fin ell → F2) →ₗ[F2] F2 =>
      k (Pi.single i 1)) hcomp'
    calc
      chartLabeling F M i =
          leftDotMap (chartLabeling F M) (Pi.single i 1) := by
            change chartLabeling F M i = (Pi.single i 1) ⬝ᵥ chartLabeling F M
            exact (single_one_dotProduct i (chartLabeling F M)).symm
      _ = ((F (graphVertex M)).comp gm) (Pi.single i 1) := by
        rw [hfcomp]
      _ = ((Grassmann.globalRes (rightConstraintFunctional z u)
          (graphSubmodule M)).comp gm) (Pi.single i 1) := by
        exact hi
      _ = leftDotMap (affine z u M) (Pi.single i 1) := by
        rw [hcomp]
      _ = affine z u M i := by
        change (Pi.single i 1) ⬝ᵥ affine z u M = affine z u M i
        exact single_one_dotProduct i (affine z u M)

/-- Evaluation of a chart assignment on an arbitrary graph vector is the
corresponding dot product of the canonical row labels. -/
theorem chartLabeling_eval {ell m : ℕ}
    (F : Assignment ell (ChartAmbient ell m)) (M : Mat ell m)
    (x : Fin ell → F2) :
    F (graphVertex M) ⟨graphMap M x, ⟨x, rfl⟩⟩ =
      leftDotMap (chartLabeling F M) x := by
  let gm : (Fin ell → F2) →ₗ[F2] (graphSubmodule M) :=
    (graphMap M).codRestrict (graphSubmodule M)
      (fun c => LinearMap.mem_range.2 ⟨c, rfl⟩)
  have hcomp :
      (F (graphVertex M)).comp gm =
        leftDotMap (chartLabeling F M) := by
    apply Module.Basis.ext (Pi.basisFun F2 (Fin ell))
    intro i
    rw [Pi.basisFun_apply]
    change F (graphVertex M)
        ⟨graphMap M (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩ =
      leftDotMap (chartLabeling F M) (Pi.single i 1)
    rw [← chartLabeling_apply]
    change chartLabeling F M i =
      (Pi.single i 1) ⬝ᵥ chartLabeling F M
    exact (single_one_dotProduct i (chartLabeling F M)).symm
  exact LinearMap.congr_fun hcomp x

/-- A nonzero binary dot-product functional has a one-dimensional annihilator on
the dual side: any vector whose dot product vanishes on `ker (x ↦ x ⬝ᵥ a)` is
either zero or `a`.  This is the finite-field step behind the two allowed
shortcode differences. -/
theorem dotProduct_kernel_dichotomy {ell : ℕ} {a d : Fin ell → F2}
    (ha : a ≠ 0)
    (hker : ∀ x : Fin ell → F2, x ⬝ᵥ a = 0 → x ⬝ᵥ d = 0) :
    d = 0 ∨ d = a := by
  by_cases hd : d = 0
  · exact Or.inl hd
  right
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact ha (funext h)
  have hak : a k = 1 := by
    rcases Grassmann.f2_eq_zero_or_one (a k) with h0 | h1
    · exact False.elim (hk h0)
    · exact h1
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hd (funext h)
  have hdk : d k = 1 := by
    have hxker : (Pi.single j 1 + (a j) • Pi.single k 1) ⬝ᵥ a = 0 := by
      rw [add_dotProduct, smul_dotProduct, single_one_dotProduct, single_one_dotProduct]
      rw [hak]
      simpa [smul_eq_mul] using (add_self_eq_zero_of_f2 (a j))
    have hx := hker (Pi.single j 1 + (a j) • Pi.single k 1) hxker
    have hcalc : d j + a j * d k = 0 := by
      simpa [add_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul] using hx
    rcases Grassmann.f2_eq_zero_or_one (d k) with h0 | h1
    · exfalso
      rw [h0, mul_zero, add_zero] at hcalc
      exact hj hcalc
    · exact h1
  ext i
  have hxker : (Pi.single i 1 + (a i) • Pi.single k 1) ⬝ᵥ a = 0 := by
    rw [add_dotProduct, smul_dotProduct, single_one_dotProduct, single_one_dotProduct]
    rw [hak]
    simpa [smul_eq_mul] using (add_self_eq_zero_of_f2 (a i))
  have hx := hker (Pi.single i 1 + (a i) • Pi.single k 1) hxker
  have hcalc : d i + a i * d k = 0 := by
    simpa [add_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul] using hx
  rw [hdk, mul_one] at hcalc
  exact (CharTwo.add_eq_zero.mp hcalc)

/-- **Shortcode-test acceptance as Grassmann agreement.**  For `b ≠ 0`, the chart labeling
accepts the shortcode edge `(M, step M a b)` (its two values differ by `0` or `a`) if and only if
the local Grassmann functions at the two graph subspaces agree on their intersection.

The statement also permits `a = 0`: then the matrix step is degenerate and both sides hold.
Comparisons of Grassmann edges additionally assume `a ≠ 0`, so that the intersection has
dimension `ell - 1`. -/
theorem acceptsPair_chartLabeling_iff_agreeOn_eq_one {ell m : ℕ}
    (F : Assignment ell (ChartAmbient ell m))
    (M : Mat ell m) (a : Fin ell → F2) (b : Fin m → F2)
    (hb : b ≠ 0) :
    AcceptsPair (chartLabeling F) M a b ↔
      agreeOn F (graphSubmodule M ⊓ graphSubmodule (step M a b))
        (graphVertex M) (graphVertex (step M a b)) = 1 := by
  classical
  unfold agreeOn
  rw [dite_eq_left ⟨inf_le_left, inf_le_right⟩]
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  have hDot (y z : Fin ell → F2) :
      (∀ x : Fin ell → F2, x ⬝ᵥ a = 0 → x ⬝ᵥ y = x ⬝ᵥ z) ↔
        y = z ∨ y = z + a := by
    by_cases ha : a = 0
    · subst a
      constructor
      · intro h
        left
        funext i
        have hi := h (Pi.single i 1) (by simp)
        simpa only [single_one_dotProduct] using hi
      · rintro (hyz | hyz) x _
        · rw [hyz]
        · simpa only [add_zero] using congrArg (fun w => x ⬝ᵥ w) hyz
    constructor
    · intro h
      have hker : ∀ x : Fin ell → F2, x ⬝ᵥ a = 0 → x ⬝ᵥ (y + z) = 0 := by
        intro x hxa
        rw [dotProduct_add, h x hxa]
        exact add_self_eq_zero_of_f2 _
      obtain hzero | hadd := dotProduct_kernel_dichotomy ha hker
      · left
        funext i
        exact CharTwo.add_eq_zero.mp (congrFun hzero i)
      · right
        calc
          y = z + (y + z) := by
            funext i
            calc
              y i = 0 + y i := by simp
              _ = (z i + z i) + y i := by rw [add_self_eq_zero_of_f2]
              _ = z i + (y i + z i) := by abel
          _ = z + a := by rw [hadd]
    · rintro (rfl | rfl) x hxa
      · rfl
      · rw [dotProduct_add, hxa, add_zero]
  have hGraph (x : Fin ell → F2) (hx : x ⬝ᵥ a = 0) :
      graphMap (step M a b) x = graphMap M x := by
    change (x, Matrix.vecMul x (step M a b)) =
      (x, Matrix.vecMul x M)
    rw [vecMul_step, hx, zero_smul, add_zero]
  constructor
  · intro hacc
    have hdot :
        ∀ x : Fin ell → F2, x ⬝ᵥ a = 0 →
          x ⬝ᵥ chartLabeling F (step M a b) =
            x ⬝ᵥ chartLabeling F M :=
      (hDot (chartLabeling F (step M a b)) (chartLabeling F M)).mpr hacc
    apply LinearMap.ext
    intro v
    rcases v.2.1 with ⟨x, hxM⟩
    rcases v.2.2 with ⟨y, hyN⟩
    have hxy : x = y := by
      apply congrArg Prod.fst at hxM
      apply congrArg Prod.fst at hyN
      simpa [graphMap] using hxM.trans hyN.symm
    subst y
    have hgraph : graphMap (step M a b) x = graphMap M x :=
      hyN.trans hxM.symm
    have htail := congrArg Prod.snd hgraph
    simp only [graphMap, vecMul_step] at htail
    have hzeroSmul : (x ⬝ᵥ a) • b = 0 := add_eq_left.mp htail
    have hzero : x ⬝ᵥ a = 0 := by
      rcases f2_eq_zero_or_one (x ⬝ᵥ a) with h0 | h1
      · exact h0
      · exfalso
        apply hb
        simpa [h1] using hzeroSmul
    have hleftSub :
        (⟨v.1, v.2.1⟩ : graphSubmodule M) =
          ⟨graphMap M x, ⟨x, rfl⟩⟩ := by
      exact Subtype.ext hxM.symm
    have hrightSub :
        (⟨v.1, v.2.2⟩ : graphSubmodule (step M a b)) =
          ⟨graphMap (step M a b) x, ⟨x, rfl⟩⟩ := by
      exact Subtype.ext hyN.symm
    change F (graphVertex M) ⟨v.1, v.2.1⟩ =
      F (graphVertex (step M a b)) ⟨v.1, v.2.2⟩
    calc
      F (graphVertex M) ⟨v.1, v.2.1⟩ =
          F (graphVertex M) ⟨graphMap M x, ⟨x, rfl⟩⟩ :=
        congrArg (F (graphVertex M)) hleftSub
      _ = leftDotMap (chartLabeling F M) x := chartLabeling_eval F M x
      _ = leftDotMap (chartLabeling F (step M a b)) x :=
        (hdot x hzero).symm
      _ = F (graphVertex (step M a b))
          ⟨graphMap (step M a b) x, ⟨x, rfl⟩⟩ :=
        (chartLabeling_eval F (step M a b) x).symm
      _ = F (graphVertex (step M a b)) ⟨v.1, v.2.2⟩ :=
        congrArg (F (graphVertex (step M a b))) hrightSub.symm
  · intro hres
    apply (hDot (chartLabeling F (step M a b)) (chartLabeling F M)).mp
    intro x hx
    have hgraph : graphMap (step M a b) x = graphMap M x :=
      hGraph x hx
    let v : ↥(graphSubmodule M ⊓ graphSubmodule (step M a b)) :=
      ⟨graphMap M x, ⟨⟨x, rfl⟩, ⟨x, hgraph⟩⟩⟩
    have hv := LinearMap.congr_fun hres v
    have hleftSub :
        (⟨v.1, v.2.1⟩ : graphSubmodule M) =
          ⟨graphMap M x, ⟨x, rfl⟩⟩ := by
      apply Subtype.ext
      rfl
    have hrightSub :
        (⟨v.1, v.2.2⟩ : graphSubmodule (step M a b)) =
          ⟨graphMap (step M a b) x, ⟨x, rfl⟩⟩ := by
      exact Subtype.ext hgraph.symm
    change F (graphVertex M) ⟨v.1, v.2.1⟩ =
      F (graphVertex (step M a b)) ⟨v.1, v.2.2⟩ at hv
    calc
      x ⬝ᵥ chartLabeling F (step M a b) =
          F (graphVertex (step M a b))
            ⟨graphMap (step M a b) x, ⟨x, rfl⟩⟩ :=
        (chartLabeling_eval F (step M a b) x).symm
      _ = F (graphVertex (step M a b)) ⟨v.1, v.2.2⟩ :=
        congrArg (F (graphVertex (step M a b))) hrightSub.symm
      _ = F (graphVertex M) ⟨v.1, v.2.1⟩ := hv.symm
      _ = F (graphVertex M) ⟨graphMap M x, ⟨x, rfl⟩⟩ :=
        congrArg (F (graphVertex M)) hleftSub
      _ = x ⬝ᵥ chartLabeling F M := chartLabeling_eval F M x

end UniqueGames.BKS
