import Grassmann.Pseudorandom.FinePartition.Blocks
import Grassmann.Pseudorandom.NormalForm.Pullback.Basis

/-!
# Lemma 5.3: pulling a Lemma A.3 basis back to the rowspace

The proof of Lemma 5.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), quotients away the variables `v, u, w`, applies
Lemma A.3 of Appendix A to the image in `P × Q` (the span of the matched `p` and `q` variables),
and lifts the resulting blocks (the families `A₈, …, A₁₁` of basis (19)) back to the part of
`rowspan(M₄)` left after Lemma 5.2. This file proves the linear algebra of that step: a family in
`W` whose image under `proj` is a basis of `range proj`, completed by a basis of `ker proj`, is a
basis of `W`, and `dim W` is the number of lifted vectors plus `dim ker proj`.

The statements come in three forms: for an arbitrary basis of the quotient image
(`quotientBasisPullbackCompletionBasis`); for the two Lemma A.3 block shapes spanning
`range proj`, the *left-noise/right-pure* family `(p_i, σ_i), (0, q_k)` and the
*left-pure/right-noise* family `(p_i, 0), (τ_k, q_k)` (`FinePartition.leftNoiseRightPureFamily`,
`FinePartition.leftPureRightNoiseFamily`); and for these shapes when `proj` is onto `P × Q` and
`p`, `q` are bases. Each form has a version that chooses the lifts.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y z uP uQ

variable {K : Type u} {E : Type v} {F : Type w}
variable [DivisionRing K]
variable [AddCommGroup E] [AddCommGroup F]
variable [Module K E] [Module K F]

/--
The span, in the ambient space, of a basis of a submodule `S` is `S`.
-/
theorem FourCorrelation.Lemma53.span_subtype_basis_eq
    (S : Submodule K F) {ι : Type x} (b : Basis ι K S) :
    Submodule.span K (Set.range fun i => (b i : F)) = S := by
  calc
    Submodule.span K (Set.range fun i => (b i : F)) =
        (Submodule.span K (Set.range b)).map S.subtype := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
    _ = (⊤ : Submodule K S).map S.subtype := by
          rw [b.span_eq]
    _ = S := by
          ext x
          constructor
          · rintro ⟨s, _hs, rfl⟩
            exact s.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

section Lemma53

variable {θ : Type x} {κ : Type y}

/--
Lemma 5.3, the basis of `W`: if `proj : W → F` is the quotient map forgetting the `v, u, w`
coordinates, `lift` lifts a basis `quotBasis` of `range proj` to `W`, and `kernel` is a basis of
`ker proj`, then `lift` together with `kernel` is a basis of `W`.
-/
noncomputable def FourCorrelation.Lemma53.quotientBasisPullbackCompletionBasis
    (W : Submodule K E)
    (proj : W →ₗ[K] F)
    (quotBasis : Basis θ K (LinearMap.range proj))
    (lift : θ → W)
    (kernel : κ → W)
    (hlift : ∀ i, proj (lift i) = quotBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj) :
    Basis (θ ⊕ κ) K W :=
  NormalForm.PullbackBasis.pullbackCompletionBasis proj lift kernel
    (by
      have hb_ind : LinearIndependent K (fun i => (quotBasis i : F)) := by
        simpa [Function.comp_def] using
          LinearIndependent.map' (R := K) (v := fun i => quotBasis i)
            quotBasis.linearIndependent
            (f := (LinearMap.range proj).subtype)
            (Submodule.ker_subtype (LinearMap.range proj))
      have hfun : proj ∘ lift = fun i => (quotBasis i : F) := by
        funext i
        exact hlift i
      rw [hfun]
      exact hb_ind)
    (by
      have hfun : proj ∘ lift = fun i => (quotBasis i : F) := by
        funext i
        exact hlift i
      have hspanBasis :
          Submodule.span K (Set.range fun i => (quotBasis i : F)) =
            LinearMap.range proj :=
        FourCorrelation.Lemma53.span_subtype_basis_eq (LinearMap.range proj) quotBasis
      rw [Submodule.map_span, ← Set.range_comp]
      change Submodule.span K (Set.range (proj ∘ lift)) = LinearMap.range proj
      rw [hfun, hspanBasis])
    hk_ind hk_span

/--
Lemma 5.3: the lifted quotient basis spans `range proj` after projection.
-/
theorem FourCorrelation.Lemma53.quotientBasisPullback_quotient_span_eq
    (W : Submodule K E)
    (proj : W →ₗ[K] F)
    (quotBasis : Basis θ K (LinearMap.range proj))
    (lift : θ → W)
    (hlift : ∀ i, proj (lift i) = quotBasis i) :
    (Submodule.span K (Set.range lift)).map proj = LinearMap.range proj := by
  have hfun : proj ∘ lift = fun i => (quotBasis i : F) := by
    funext i
    exact hlift i
  have hspanBasis :
      Submodule.span K (Set.range fun i => (quotBasis i : F)) =
        LinearMap.range proj :=
    FourCorrelation.Lemma53.span_subtype_basis_eq (LinearMap.range proj) quotBasis
  rw [Submodule.map_span, ← Set.range_comp]
  change Submodule.span K (Set.range (proj ∘ lift)) = LinearMap.range proj
  rw [hfun, hspanBasis]

/--
Lemma 5.3: the lifted quotient basis is linearly independent in the ambient space `E`.
-/
theorem FourCorrelation.Lemma53.quotientBasisPullback_ambient_partial_linearIndependent
    (W : Submodule K E)
    (proj : W →ₗ[K] F)
    (quotBasis : Basis θ K (LinearMap.range proj))
    (lift : θ → W)
    (hlift : ∀ i, proj (lift i) = quotBasis i) :
    LinearIndependent K (fun i : θ => ((lift i : W) : E)) := by
  have hb_ind : LinearIndependent K (fun i => (quotBasis i : F)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => quotBasis i)
        quotBasis.linearIndependent
        (f := (LinearMap.range proj).subtype)
        (Submodule.ker_subtype (LinearMap.range proj))
  have hq_ind : LinearIndependent K (proj ∘ lift) := by
    have hfun : proj ∘ lift = fun i => (quotBasis i : F) := by
      funext i
      exact hlift i
    rw [hfun]
    exact hb_ind
  have hliW : LinearIndependent K lift :=
    LinearIndependent.of_comp proj hq_ind
  simpa [Function.comp_def] using
    LinearIndependent.map' (R := K) (v := lift) hliW
      (f := W.subtype) (Submodule.ker_subtype W)

/--
Lemma 5.3, existence of the lift: for a basis of `range proj` there are lifts in `W` that map to
it, span `range proj` after projection, and are linearly independent in `E`.
-/
theorem FourCorrelation.Lemma53.exists_quotientBasisPullback_ambient_partial_linearIndependent
    (W : Submodule K E)
    (proj : W →ₗ[K] F)
    (quotBasis : Basis θ K (LinearMap.range proj)) :
    ∃ lift : θ → W,
      (∀ i, proj (lift i) = quotBasis i) ∧
        (Submodule.span K (Set.range lift)).map proj = LinearMap.range proj ∧
          LinearIndependent K (fun i : θ => ((lift i : W) : E)) := by
  classical
  have hmem : ∀ i, (quotBasis i : F) ∈ LinearMap.range proj := fun i =>
    (quotBasis i).2
  let lift : θ → W := fun i => Classical.choose (hmem i)
  have hlift : ∀ i, proj (lift i) = quotBasis i := fun i =>
    Classical.choose_spec (hmem i)
  refine ⟨lift, hlift, ?_, ?_⟩
  · exact FourCorrelation.Lemma53.quotientBasisPullback_quotient_span_eq W proj quotBasis
      lift hlift
  · exact FourCorrelation.Lemma53.quotientBasisPullback_ambient_partial_linearIndependent
      W proj quotBasis lift hlift

/--
Lemma 5.3, existence of the completed basis: for a basis of `range proj` there are lifts in `W`
such that the lifts together with the standard basis of `ker proj` are linearly independent in
`E` and span `W`, and `dim W` is the size of the quotient basis plus `dim ker proj`.
-/
theorem FourCorrelation.Lemma53.exists_quotientBasisPullbackCompletion_ambient_basis
    (W : Submodule K E)
    (proj : W →ₗ[K] F)
    (quotBasis : Basis θ K (LinearMap.range proj))
    [Fintype θ] [Module.Finite K (LinearMap.ker proj)] :
    ∃ lift : θ → W,
      (∀ i, proj (lift i) = quotBasis i) ∧
        LinearIndependent K
          (fun s : θ ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
            ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) ∧
          Submodule.span K
              (Set.range fun s : θ ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
                ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) =
            W ∧
            Module.finrank K W =
              Fintype.card θ + Module.finrank K (LinearMap.ker proj) := by
  rcases FourCorrelation.Lemma53.exists_quotientBasisPullback_ambient_partial_linearIndependent
      W proj quotBasis with
    ⟨lift, hlift, hquotSpan, _hpartial⟩
  let kernel := linearMapKernelBasisInclusion proj
  have hk_ind : LinearIndependent K kernel := by
    dsimp [kernel]
    exact linearMapKernelBasisInclusion_linearIndependent proj
  have hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj := by
    dsimp [kernel]
    exact linearMapKernelBasisInclusion_span proj
  have hb_ind : LinearIndependent K (fun i => (quotBasis i : F)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => quotBasis i)
        quotBasis.linearIndependent
        (f := (LinearMap.range proj).subtype)
        (Submodule.ker_subtype (LinearMap.range proj))
  have hq_ind : LinearIndependent K (proj ∘ lift) := by
    have hfun : proj ∘ lift = fun i => (quotBasis i : F) := by
      funext i
      exact hlift i
    rw [hfun]
    exact hb_ind
  refine ⟨lift, hlift, ?_, ?_, ?_⟩
  · exact NormalForm.PullbackBasis.pullback_ambient_linearIndependent W proj lift kernel hq_ind
      hk_ind (by rw [hk_span])
  · exact NormalForm.PullbackBasis.pullback_ambient_span_eq W proj lift kernel hquotSpan
      (by rw [hk_span])
  · let b := NormalForm.PullbackBasis.pullbackCompletionBasis proj lift kernel hq_ind
      hquotSpan hk_ind hk_span
    calc
      Module.finrank K W =
          Fintype.card (θ ⊕ Fin (Module.finrank K (LinearMap.ker proj))) := by
            exact Module.finrank_eq_card_basis b
      _ = Fintype.card θ + Module.finrank K (LinearMap.ker proj) := by
            simp

/--
Lemma 5.3: the lifted quotient basis together with any linearly independent family in `ker proj`
is linearly independent in the ambient space `E`.
-/
theorem FourCorrelation.Lemma53.quotientBasisPullback_ambient_linearIndependent
    (W : Submodule K E)
    (proj : W →ₗ[K] F)
    (quotBasis : Basis θ K (LinearMap.range proj))
    (lift : θ → W)
    (kernel : κ → W)
    (hlift : ∀ i, proj (lift i) = quotBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_kernel : Submodule.span K (Set.range kernel) ≤ LinearMap.ker proj) :
    LinearIndependent K (fun s : θ ⊕ κ => ((Sum.elim lift kernel s : W) : E)) := by
  have hb_ind : LinearIndependent K (fun i => (quotBasis i : F)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => quotBasis i)
        quotBasis.linearIndependent
        (f := (LinearMap.range proj).subtype)
        (Submodule.ker_subtype (LinearMap.range proj))
  have hq_ind : LinearIndependent K (proj ∘ lift) := by
    have hfun : proj ∘ lift = fun i => (quotBasis i : F) := by
      funext i
      exact hlift i
    rw [hfun]
    exact hb_ind
  have hliW : LinearIndependent K (Sum.elim lift kernel) :=
    NormalForm.PullbackBasis.linearIndependent_pullback_completion proj lift kernel hq_ind hk_ind
      hk_kernel
  simpa [Function.comp_def] using
    LinearIndependent.map' (R := K) (v := Sum.elim lift kernel) hliW
      (f := W.subtype) (Submodule.ker_subtype W)

/--
Lemma 5.3: the lifted quotient basis together with a family `kernel` whose span contains
`ker proj` spans `W`, as a subspace of the ambient space `E`.
-/
theorem FourCorrelation.Lemma53.quotientBasisPullback_ambient_span_eq
    (W : Submodule K E)
    (proj : W →ₗ[K] F)
    (quotBasis : Basis θ K (LinearMap.range proj))
    (lift : θ → W)
    (kernel : κ → W)
    (hlift : ∀ i, proj (lift i) = quotBasis i)
    (hk_span : LinearMap.ker proj ≤ Submodule.span K (Set.range kernel)) :
    Submodule.span K (Set.range fun s : θ ⊕ κ => ((Sum.elim lift kernel s : W) : E)) =
      W := by
  have hu_span :
      (Submodule.span K (Set.range lift)).map proj = LinearMap.range proj := by
    have hfun : proj ∘ lift = fun i => (quotBasis i : F) := by
      funext i
      exact hlift i
    have hspanBasis :
        Submodule.span K (Set.range fun i => (quotBasis i : F)) =
          LinearMap.range proj :=
      FourCorrelation.Lemma53.span_subtype_basis_eq (LinearMap.range proj) quotBasis
    rw [Submodule.map_span, ← Set.range_comp]
    change Submodule.span K (Set.range (proj ∘ lift)) = LinearMap.range proj
    rw [hfun, hspanBasis]
  exact NormalForm.PullbackBasis.pullback_ambient_span_eq W proj lift kernel hu_span hk_span

/--
Lemma 5.3, block count: `dim W` is the size of the quotient basis plus the size of the basis of
`ker proj`.
-/
theorem FourCorrelation.Lemma53.finrank_eq_quotientBasis_card_add_kernel
    (W : Submodule K E)
    (proj : W →ₗ[K] F)
    (quotBasis : Basis θ K (LinearMap.range proj))
    (lift : θ → W)
    (kernel : κ → W)
    [Fintype θ] [Fintype κ]
    (hlift : ∀ i, proj (lift i) = quotBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj) :
    Module.finrank K W = Fintype.card θ + Fintype.card κ := by
  let b :=
    FourCorrelation.Lemma53.quotientBasisPullbackCompletionBasis W proj quotBasis lift kernel
      hlift hk_ind hk_span
  simpa using (Module.finrank_eq_card_basis b)

end Lemma53

section Lemma53A3Product

variable {P : Type uP} {Q : Type uQ}
variable [AddCommGroup P] [AddCommGroup Q] [Module K P] [Module K Q]
variable {ι : Type x} {κ : Type y} {kerIdx : Type z}

/--
Lemma 5.3 for the left-noise/right-pure family: if `lift` lifts the family
`(p_i, qNoise_i), (0, q_k)` (with `p`, `q` linearly independent) through `proj`, the family spans
`range proj` (which need not be all of `P × Q`), and `kernel` is a basis of `ker proj`, then
`lift` together with `kernel` is a basis of `W`.
-/
noncomputable def FourCorrelation.Lemma53.leftNoiseRightPureSpanPullbackCompletionBasis
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (qNoise : ι → Q)
    (q : κ → Q)
    (hp : LinearIndependent K p)
    (hq : LinearIndependent K q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftNoiseRightPureFamily p qNoise q s)
    (hspan :
      Submodule.span K
          (Set.range (FinePartition.leftNoiseRightPureFamily p qNoise q)) =
        LinearMap.range proj)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj) :
    Basis ((ι ⊕ κ) ⊕ kerIdx) K W :=
  NormalForm.PullbackBasis.pullbackCompletionBasis proj lift kernel
    (by
      have hfun :
          proj ∘ lift = FinePartition.leftNoiseRightPureFamily p qNoise q := by
        funext s
        exact hlift s
      rw [hfun]
      exact FinePartition.leftNoiseRightPureFamily_linearIndependent
        p qNoise q hp hq)
    (by
      have hfun :
          proj ∘ lift = FinePartition.leftNoiseRightPureFamily p qNoise q := by
        funext s
        exact hlift s
      rw [Submodule.map_span, ← Set.range_comp]
      change Submodule.span K (Set.range (proj ∘ lift)) = LinearMap.range proj
      rw [hfun, hspan])
    hk_ind hk_span

/--
Lemma 5.3, left-noise/right-pure family: the lifts span `range proj` after projection.
-/
theorem FourCorrelation.Lemma53.leftNoiseRightPureSpanPullback_quotient_span_eq
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (qNoise : ι → Q)
    (q : κ → Q)
    (lift : ι ⊕ κ → W)
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftNoiseRightPureFamily p qNoise q s)
    (hspan :
      Submodule.span K
          (Set.range (FinePartition.leftNoiseRightPureFamily p qNoise q)) =
        LinearMap.range proj) :
    (Submodule.span K (Set.range lift)).map proj = LinearMap.range proj := by
  have hfun : proj ∘ lift = FinePartition.leftNoiseRightPureFamily p qNoise q := by
    funext s
    exact hlift s
  rw [Submodule.map_span, ← Set.range_comp]
  change Submodule.span K (Set.range (proj ∘ lift)) = LinearMap.range proj
  rw [hfun, hspan]

/--
Lemma 5.3, left-noise/right-pure family: the lifts are linearly independent in the ambient
space `E`.
-/
theorem FourCorrelation.Lemma53.leftNoiseRightPureSpanPullback_ambient_partial_linearIndependent
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (qNoise : ι → Q)
    (q : κ → Q)
    (hp : LinearIndependent K p)
    (hq : LinearIndependent K q)
    (lift : ι ⊕ κ → W)
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftNoiseRightPureFamily p qNoise q s) :
    LinearIndependent K (fun s : ι ⊕ κ => ((lift s : W) : E)) := by
  have hq_ind : LinearIndependent K (proj ∘ lift) := by
    have hfun :
        proj ∘ lift = FinePartition.leftNoiseRightPureFamily p qNoise q := by
      funext s
      exact hlift s
    rw [hfun]
    exact FinePartition.leftNoiseRightPureFamily_linearIndependent p qNoise q hp hq
  have hliW : LinearIndependent K lift :=
    LinearIndependent.of_comp proj hq_ind
  simpa [Function.comp_def] using
    LinearIndependent.map' (R := K) (v := lift) hliW
      (f := W.subtype) (Submodule.ker_subtype W)

/--
Lemma 5.3, left-noise/right-pure family: the lifts together with any linearly independent family in
`ker proj` are linearly independent in the ambient space `E`.
-/
theorem FourCorrelation.Lemma53.leftNoiseRightPureSpanPullback_ambient_linearIndependent
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (qNoise : ι → Q)
    (q : κ → Q)
    (hp : LinearIndependent K p)
    (hq : LinearIndependent K q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftNoiseRightPureFamily p qNoise q s)
    (hk_ind : LinearIndependent K kernel)
    (hk_kernel : Submodule.span K (Set.range kernel) ≤ LinearMap.ker proj) :
    LinearIndependent K
      (fun s : (ι ⊕ κ) ⊕ kerIdx => ((Sum.elim lift kernel s : W) : E)) := by
  have hq_ind : LinearIndependent K (proj ∘ lift) := by
    have hfun :
        proj ∘ lift = FinePartition.leftNoiseRightPureFamily p qNoise q := by
      funext s
      exact hlift s
    rw [hfun]
    exact FinePartition.leftNoiseRightPureFamily_linearIndependent p qNoise q hp hq
  exact NormalForm.PullbackBasis.pullback_ambient_linearIndependent W proj lift kernel hq_ind
    hk_ind hk_kernel

/--
Lemma 5.3, left-noise/right-pure family: the lifts together with a family `kernel` whose span
contains `ker proj` span `W` in the ambient space `E`.
-/
theorem FourCorrelation.Lemma53.leftNoiseRightPureSpanPullback_ambient_span_eq
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (qNoise : ι → Q)
    (q : κ → Q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftNoiseRightPureFamily p qNoise q s)
    (hspan :
      Submodule.span K
          (Set.range (FinePartition.leftNoiseRightPureFamily p qNoise q)) =
        LinearMap.range proj)
    (hk_span : LinearMap.ker proj ≤ Submodule.span K (Set.range kernel)) :
    Submodule.span K
        (Set.range fun s : (ι ⊕ κ) ⊕ kerIdx =>
          ((Sum.elim lift kernel s : W) : E)) =
      W := by
  have hu_span :
      (Submodule.span K (Set.range lift)).map proj = LinearMap.range proj := by
    have hfun :
        proj ∘ lift = FinePartition.leftNoiseRightPureFamily p qNoise q := by
      funext s
      exact hlift s
    rw [Submodule.map_span, ← Set.range_comp]
    change Submodule.span K (Set.range (proj ∘ lift)) = LinearMap.range proj
    rw [hfun, hspan]
  exact NormalForm.PullbackBasis.pullback_ambient_span_eq W proj lift kernel hu_span hk_span

/--
Lemma 5.3, left-noise/right-pure family: `dim W = |ι| + |κ| + |kerIdx|`.
-/
theorem FourCorrelation.Lemma53.finrank_eq_leftNoiseRightPureSpan_card_add_kernel
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (qNoise : ι → Q)
    (q : κ → Q)
    (hp : LinearIndependent K p)
    (hq : LinearIndependent K q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    [Fintype ι] [Fintype κ] [Fintype kerIdx]
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftNoiseRightPureFamily p qNoise q s)
    (hspan :
      Submodule.span K
          (Set.range (FinePartition.leftNoiseRightPureFamily p qNoise q)) =
        LinearMap.range proj)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj) :
    Module.finrank K W = Fintype.card ι + Fintype.card κ + Fintype.card kerIdx := by
  let b :=
    FourCorrelation.Lemma53.leftNoiseRightPureSpanPullbackCompletionBasis W proj p qNoise q
      hp hq lift kernel hlift hspan hk_ind hk_span
  calc
    Module.finrank K W = Fintype.card ((ι ⊕ κ) ⊕ kerIdx) := by
      exact Module.finrank_eq_card_basis b
    _ = Fintype.card ι + Fintype.card κ + Fintype.card kerIdx := by
      simp [Nat.add_assoc]

/--
Lemma 5.3, left-noise/right-pure family, existence form: if the family spans `range proj`, there
are lifts in `W` such that the lifts together with the standard basis of `ker proj` are linearly
independent in `E` and span `W`, and `dim W = |ι| + |κ| + dim ker proj`.
-/
theorem FourCorrelation.Lemma53.exists_leftNoiseRightPureSpanPullbackCompletion_ambient_basis
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (qNoise : ι → Q)
    (q : κ → Q)
    [Fintype ι] [Fintype κ] [Module.Finite K (LinearMap.ker proj)]
    (hp : LinearIndependent K p)
    (hq : LinearIndependent K q)
    (hspan :
      Submodule.span K
          (Set.range (FinePartition.leftNoiseRightPureFamily p qNoise q)) =
        LinearMap.range proj) :
    ∃ lift : ι ⊕ κ → W,
      (∀ s, proj (lift s) = FinePartition.leftNoiseRightPureFamily p qNoise q s) ∧
        LinearIndependent K
          (fun s : (ι ⊕ κ) ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
            ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) ∧
          Submodule.span K
              (Set.range fun s :
                  (ι ⊕ κ) ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
                ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) =
            W ∧
            Module.finrank K W =
              Fintype.card ι + Fintype.card κ + Module.finrank K (LinearMap.ker proj) := by
  classical
  let family := FinePartition.leftNoiseRightPureFamily p qNoise q
  have hmem : ∀ s, family s ∈ LinearMap.range proj := by
    intro s
    rw [← hspan]
    exact Submodule.subset_span ⟨s, rfl⟩
  let lift : ι ⊕ κ → W := fun s => Classical.choose (hmem s)
  have hlift : ∀ s, proj (lift s) = family s := fun s =>
    Classical.choose_spec (hmem s)
  have hquotSpan :
      (Submodule.span K (Set.range lift)).map proj = LinearMap.range proj :=
    FourCorrelation.Lemma53.leftNoiseRightPureSpanPullback_quotient_span_eq W proj p
      qNoise q lift hlift hspan
  let kernel := linearMapKernelBasisInclusion proj
  have hk_ind : LinearIndependent K kernel := by
    dsimp [kernel]
    exact linearMapKernelBasisInclusion_linearIndependent proj
  have hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj := by
    dsimp [kernel]
    exact linearMapKernelBasisInclusion_span proj
  have hq_ind : LinearIndependent K (proj ∘ lift) := by
    have hfun : proj ∘ lift = family := by
      funext s
      exact hlift s
    rw [hfun]
    exact FinePartition.leftNoiseRightPureFamily_linearIndependent p qNoise q hp hq
  refine ⟨lift, ?_, ?_, ?_, ?_⟩
  · exact hlift
  · exact NormalForm.PullbackBasis.pullback_ambient_linearIndependent W proj lift kernel hq_ind
      hk_ind (by rw [hk_span])
  · exact NormalForm.PullbackBasis.pullback_ambient_span_eq W proj lift kernel hquotSpan
      (by rw [hk_span])
  · let b := NormalForm.PullbackBasis.pullbackCompletionBasis proj lift kernel hq_ind
      hquotSpan hk_ind hk_span
    calc
      Module.finrank K W =
          Fintype.card ((ι ⊕ κ) ⊕ Fin (Module.finrank K (LinearMap.ker proj))) := by
            exact Module.finrank_eq_card_basis b
      _ = Fintype.card ι + Fintype.card κ + Module.finrank K (LinearMap.ker proj) := by
            simp [Nat.add_assoc]

/--
Lemma 5.3 for the left-pure/right-noise family: if `lift` lifts the family
`(p_i, 0), (pNoise_k, q_k)` (with `p`, `q` linearly independent) through `proj`, the family spans
`range proj`, and `kernel` is a basis of `ker proj`, then `lift` together with `kernel` is a
basis of `W`.
-/
noncomputable def FourCorrelation.Lemma53.leftPureRightNoiseSpanPullbackCompletionBasis
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (pNoise : κ → P)
    (q : κ → Q)
    (hp : LinearIndependent K p)
    (hq : LinearIndependent K q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftPureRightNoiseFamily p pNoise q s)
    (hspan :
      Submodule.span K
          (Set.range (FinePartition.leftPureRightNoiseFamily p pNoise q)) =
        LinearMap.range proj)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj) :
    Basis ((ι ⊕ κ) ⊕ kerIdx) K W :=
  NormalForm.PullbackBasis.pullbackCompletionBasis proj lift kernel
    (by
      have hfun :
          proj ∘ lift = FinePartition.leftPureRightNoiseFamily p pNoise q := by
        funext s
        exact hlift s
      rw [hfun]
      exact FinePartition.leftPureRightNoiseFamily_linearIndependent
        p pNoise q hp hq)
    (by
      have hfun :
          proj ∘ lift = FinePartition.leftPureRightNoiseFamily p pNoise q := by
        funext s
        exact hlift s
      rw [Submodule.map_span, ← Set.range_comp]
      change Submodule.span K (Set.range (proj ∘ lift)) = LinearMap.range proj
      rw [hfun, hspan])
    hk_ind hk_span

/--
Lemma 5.3, left-pure/right-noise family: the lifts span `range proj` after projection.
-/
theorem FourCorrelation.Lemma53.leftPureRightNoiseSpanPullback_quotient_span_eq
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (pNoise : κ → P)
    (q : κ → Q)
    (lift : ι ⊕ κ → W)
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftPureRightNoiseFamily p pNoise q s)
    (hspan :
      Submodule.span K
          (Set.range (FinePartition.leftPureRightNoiseFamily p pNoise q)) =
        LinearMap.range proj) :
    (Submodule.span K (Set.range lift)).map proj = LinearMap.range proj := by
  have hfun : proj ∘ lift = FinePartition.leftPureRightNoiseFamily p pNoise q := by
    funext s
    exact hlift s
  rw [Submodule.map_span, ← Set.range_comp]
  change Submodule.span K (Set.range (proj ∘ lift)) = LinearMap.range proj
  rw [hfun, hspan]

/--
Lemma 5.3, left-pure/right-noise family: the lifts are linearly independent in the ambient
space `E`.
-/
theorem FourCorrelation.Lemma53.leftPureRightNoiseSpanPullback_ambient_partial_linearIndependent
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (pNoise : κ → P)
    (q : κ → Q)
    (hp : LinearIndependent K p)
    (hq : LinearIndependent K q)
    (lift : ι ⊕ κ → W)
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftPureRightNoiseFamily p pNoise q s) :
    LinearIndependent K (fun s : ι ⊕ κ => ((lift s : W) : E)) := by
  have hq_ind : LinearIndependent K (proj ∘ lift) := by
    have hfun :
        proj ∘ lift = FinePartition.leftPureRightNoiseFamily p pNoise q := by
      funext s
      exact hlift s
    rw [hfun]
    exact FinePartition.leftPureRightNoiseFamily_linearIndependent p pNoise q hp hq
  have hliW : LinearIndependent K lift :=
    LinearIndependent.of_comp proj hq_ind
  simpa [Function.comp_def] using
    LinearIndependent.map' (R := K) (v := lift) hliW
      (f := W.subtype) (Submodule.ker_subtype W)

/--
Lemma 5.3, left-pure/right-noise family: the lifts together with any linearly independent family in
`ker proj` are linearly independent in the ambient space `E`.
-/
theorem FourCorrelation.Lemma53.leftPureRightNoiseSpanPullback_ambient_linearIndependent
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (pNoise : κ → P)
    (q : κ → Q)
    (hp : LinearIndependent K p)
    (hq : LinearIndependent K q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftPureRightNoiseFamily p pNoise q s)
    (hk_ind : LinearIndependent K kernel)
    (hk_kernel : Submodule.span K (Set.range kernel) ≤ LinearMap.ker proj) :
    LinearIndependent K
      (fun s : (ι ⊕ κ) ⊕ kerIdx => ((Sum.elim lift kernel s : W) : E)) := by
  have hq_ind : LinearIndependent K (proj ∘ lift) := by
    have hfun :
        proj ∘ lift = FinePartition.leftPureRightNoiseFamily p pNoise q := by
      funext s
      exact hlift s
    rw [hfun]
    exact FinePartition.leftPureRightNoiseFamily_linearIndependent p pNoise q hp hq
  exact NormalForm.PullbackBasis.pullback_ambient_linearIndependent W proj lift kernel hq_ind
    hk_ind hk_kernel

/--
Lemma 5.3, left-pure/right-noise family: the lifts together with a family `kernel` whose span
contains `ker proj` span `W` in the ambient space `E`.
-/
theorem FourCorrelation.Lemma53.leftPureRightNoiseSpanPullback_ambient_span_eq
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (pNoise : κ → P)
    (q : κ → Q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftPureRightNoiseFamily p pNoise q s)
    (hspan :
      Submodule.span K
          (Set.range (FinePartition.leftPureRightNoiseFamily p pNoise q)) =
        LinearMap.range proj)
    (hk_span : LinearMap.ker proj ≤ Submodule.span K (Set.range kernel)) :
    Submodule.span K
        (Set.range fun s : (ι ⊕ κ) ⊕ kerIdx =>
          ((Sum.elim lift kernel s : W) : E)) =
      W := by
  have hu_span :
      (Submodule.span K (Set.range lift)).map proj = LinearMap.range proj := by
    have hfun :
        proj ∘ lift = FinePartition.leftPureRightNoiseFamily p pNoise q := by
      funext s
      exact hlift s
    rw [Submodule.map_span, ← Set.range_comp]
    change Submodule.span K (Set.range (proj ∘ lift)) = LinearMap.range proj
    rw [hfun, hspan]
  exact NormalForm.PullbackBasis.pullback_ambient_span_eq W proj lift kernel hu_span hk_span

/--
Lemma 5.3, left-pure/right-noise family: `dim W = |ι| + |κ| + |kerIdx|`.
-/
theorem FourCorrelation.Lemma53.finrank_eq_leftPureRightNoiseSpan_card_add_kernel
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (pNoise : κ → P)
    (q : κ → Q)
    (hp : LinearIndependent K p)
    (hq : LinearIndependent K q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    [Fintype ι] [Fintype κ] [Fintype kerIdx]
    (hlift : ∀ s, proj (lift s) =
      FinePartition.leftPureRightNoiseFamily p pNoise q s)
    (hspan :
      Submodule.span K
          (Set.range (FinePartition.leftPureRightNoiseFamily p pNoise q)) =
        LinearMap.range proj)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj) :
    Module.finrank K W = Fintype.card ι + Fintype.card κ + Fintype.card kerIdx := by
  let b :=
    FourCorrelation.Lemma53.leftPureRightNoiseSpanPullbackCompletionBasis W proj p pNoise q
      hp hq lift kernel hlift hspan hk_ind hk_span
  calc
    Module.finrank K W = Fintype.card ((ι ⊕ κ) ⊕ kerIdx) := by
      exact Module.finrank_eq_card_basis b
    _ = Fintype.card ι + Fintype.card κ + Fintype.card kerIdx := by
      simp [Nat.add_assoc]

/--
Lemma 5.3, left-pure/right-noise family, existence form: if the family spans `range proj`, there
are lifts in `W` such that the lifts together with the standard basis of `ker proj` are linearly
independent in `E` and span `W`, and `dim W = |ι| + |κ| + dim ker proj`.
-/
theorem FourCorrelation.Lemma53.exists_leftPureRightNoiseSpanPullbackCompletion_ambient_basis
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : ι → P)
    (pNoise : κ → P)
    (q : κ → Q)
    [Fintype ι] [Fintype κ] [Module.Finite K (LinearMap.ker proj)]
    (hp : LinearIndependent K p)
    (hq : LinearIndependent K q)
    (hspan :
      Submodule.span K
          (Set.range (FinePartition.leftPureRightNoiseFamily p pNoise q)) =
        LinearMap.range proj) :
    ∃ lift : ι ⊕ κ → W,
      (∀ s, proj (lift s) = FinePartition.leftPureRightNoiseFamily p pNoise q s) ∧
        LinearIndependent K
          (fun s : (ι ⊕ κ) ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
            ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) ∧
          Submodule.span K
              (Set.range fun s :
                  (ι ⊕ κ) ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
                ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) =
            W ∧
            Module.finrank K W =
              Fintype.card ι + Fintype.card κ + Module.finrank K (LinearMap.ker proj) := by
  classical
  let family := FinePartition.leftPureRightNoiseFamily p pNoise q
  have hmem : ∀ s, family s ∈ LinearMap.range proj := by
    intro s
    rw [← hspan]
    exact Submodule.subset_span ⟨s, rfl⟩
  let lift : ι ⊕ κ → W := fun s => Classical.choose (hmem s)
  have hlift : ∀ s, proj (lift s) = family s := fun s =>
    Classical.choose_spec (hmem s)
  have hquotSpan :
      (Submodule.span K (Set.range lift)).map proj = LinearMap.range proj :=
    FourCorrelation.Lemma53.leftPureRightNoiseSpanPullback_quotient_span_eq W proj p
      pNoise q lift hlift hspan
  let kernel := linearMapKernelBasisInclusion proj
  have hk_ind : LinearIndependent K kernel := by
    dsimp [kernel]
    exact linearMapKernelBasisInclusion_linearIndependent proj
  have hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj := by
    dsimp [kernel]
    exact linearMapKernelBasisInclusion_span proj
  have hq_ind : LinearIndependent K (proj ∘ lift) := by
    have hfun : proj ∘ lift = family := by
      funext s
      exact hlift s
    rw [hfun]
    exact FinePartition.leftPureRightNoiseFamily_linearIndependent p pNoise q hp hq
  refine ⟨lift, ?_, ?_, ?_, ?_⟩
  · exact hlift
  · exact NormalForm.PullbackBasis.pullback_ambient_linearIndependent W proj lift kernel hq_ind
      hk_ind (by rw [hk_span])
  · exact NormalForm.PullbackBasis.pullback_ambient_span_eq W proj lift kernel hquotSpan
      (by rw [hk_span])
  · let b := NormalForm.PullbackBasis.pullbackCompletionBasis proj lift kernel hq_ind
      hquotSpan hk_ind hk_span
    calc
      Module.finrank K W =
          Fintype.card ((ι ⊕ κ) ⊕ Fin (Module.finrank K (LinearMap.ker proj))) := by
            exact Module.finrank_eq_card_basis b
      _ = Fintype.card ι + Fintype.card κ + Module.finrank K (LinearMap.ker proj) := by
            simp [Nat.add_assoc]

/--
Lemma 5.3 for the left-noise/right-pure family with `proj` onto `P × Q`: if `p` and `q` are bases
of `P` and `Q`, `lift` lifts the family `(p_i, qNoise_i), (0, q_k)` through `proj`, and `kernel`
is a basis of `ker proj`, then `lift` together with `kernel` is a basis of `W`.
-/
noncomputable def FourCorrelation.Lemma53.leftNoiseRightPurePullbackCompletionBasis
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : Basis ι K P)
    (qNoise : ι → Q)
    (q : Basis κ K Q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    (hlift : ∀ s,
      proj (lift s) =
        FinePartition.leftNoiseRightPureFamily (fun i => p i) qNoise (fun k => q k) s)
    (hrange : LinearMap.range proj = ⊤)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj) :
    Basis ((ι ⊕ κ) ⊕ kerIdx) K W :=
  NormalForm.PullbackBasis.pullbackCompletionBasis proj lift kernel
    (by
      have hfun :
          proj ∘ lift =
            FinePartition.leftNoiseRightPureFamily (fun i => p i) qNoise
              (fun k => q k) := by
        funext s
        exact hlift s
      rw [hfun]
      exact FinePartition.leftNoiseRightPureFamily_linearIndependent
        (fun i => p i) qNoise (fun k => q k)
        p.linearIndependent q.linearIndependent)
    (by
      have hfun :
          proj ∘ lift =
            FinePartition.leftNoiseRightPureFamily (fun i => p i) qNoise
              (fun k => q k) := by
        funext s
        exact hlift s
      rw [Submodule.map_span, ← Set.range_comp]
      change Submodule.span K (Set.range (proj ∘ lift)) = LinearMap.range proj
      rw [hfun,
        FinePartition.span_leftNoiseRightPureFamily_eq_top
          (fun i => p i) qNoise (fun k => q k) p.span_eq q.span_eq,
        hrange])
    hk_ind hk_span

/--
Lemma 5.3, left-noise/right-pure family with `proj` onto `P × Q`: the lifts together with a
family `kernel` whose span contains `ker proj` span `W` in the ambient space `E`.
-/
theorem FourCorrelation.Lemma53.leftNoiseRightPurePullback_ambient_span_eq
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : Basis ι K P)
    (qNoise : ι → Q)
    (q : Basis κ K Q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    (hlift : ∀ s,
      proj (lift s) =
        FinePartition.leftNoiseRightPureFamily (fun i => p i) qNoise (fun k => q k) s)
    (hrange : LinearMap.range proj = ⊤)
    (hk_span : LinearMap.ker proj ≤ Submodule.span K (Set.range kernel)) :
    Submodule.span K
        (Set.range fun s : (ι ⊕ κ) ⊕ kerIdx =>
          ((Sum.elim lift kernel s : W) : E)) =
      W := by
  have hspan :
      Submodule.span K
          (Set.range
            (FinePartition.leftNoiseRightPureFamily
              (fun i => p i) qNoise (fun k => q k))) =
        LinearMap.range proj := by
    rw [FinePartition.span_leftNoiseRightPureFamily_eq_top
      (fun i => p i) qNoise (fun k => q k) p.span_eq q.span_eq, hrange]
  exact FourCorrelation.Lemma53.leftNoiseRightPureSpanPullback_ambient_span_eq W proj
    (fun i => p i) qNoise (fun k => q k) lift kernel hlift hspan hk_span

/--
Lemma 5.3, left-noise/right-pure family with `proj` onto `P × Q`:
`dim W = |ι| + |κ| + |kerIdx|`.
-/
theorem FourCorrelation.Lemma53.finrank_eq_leftNoiseRightPure_card_add_kernel
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : Basis ι K P)
    (qNoise : ι → Q)
    (q : Basis κ K Q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    [Fintype ι] [Fintype κ] [Fintype kerIdx]
    (hlift : ∀ s,
      proj (lift s) =
        FinePartition.leftNoiseRightPureFamily (fun i => p i) qNoise (fun k => q k) s)
    (hrange : LinearMap.range proj = ⊤)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj) :
    Module.finrank K W = Fintype.card ι + Fintype.card κ + Fintype.card kerIdx := by
  let b :=
    FourCorrelation.Lemma53.leftNoiseRightPurePullbackCompletionBasis W proj p qNoise q lift kernel
      hlift hrange hk_ind hk_span
  calc
    Module.finrank K W = Fintype.card ((ι ⊕ κ) ⊕ kerIdx) := by
      exact Module.finrank_eq_card_basis b
    _ = Fintype.card ι + Fintype.card κ + Fintype.card kerIdx := by
      simp [Nat.add_assoc]

/--
Lemma 5.3, left-noise/right-pure family with `proj` onto `P × Q`, existence form: there are lifts
of the family in `W` that, together with the standard basis of `ker proj`, are linearly
independent in `E` and span `W`, with the corresponding dimension count.
-/
theorem FourCorrelation.Lemma53.exists_leftNoiseRightPurePullbackCompletion_ambient_basis
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : Basis ι K P)
    (qNoise : ι → Q)
    (q : Basis κ K Q)
    [Fintype ι] [Fintype κ] [Module.Finite K (LinearMap.ker proj)]
    (hrange : LinearMap.range proj = ⊤) :
    ∃ lift : ι ⊕ κ → W,
      (∀ s,
        proj (lift s) =
          FinePartition.leftNoiseRightPureFamily (fun i => p i) qNoise
            (fun k => q k) s) ∧
        LinearIndependent K
          (fun s : (ι ⊕ κ) ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
            ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) ∧
          Submodule.span K
              (Set.range fun s :
                  (ι ⊕ κ) ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
                ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) =
            W ∧
            Module.finrank K W =
              Fintype.card ι + Fintype.card κ + Module.finrank K (LinearMap.ker proj) := by
  have hspan :
      Submodule.span K
          (Set.range
            (FinePartition.leftNoiseRightPureFamily
              (fun i => p i) qNoise (fun k => q k))) =
        LinearMap.range proj := by
    rw [FinePartition.span_leftNoiseRightPureFamily_eq_top
      (fun i => p i) qNoise (fun k => q k) p.span_eq q.span_eq, hrange]
  exact FourCorrelation.Lemma53.exists_leftNoiseRightPureSpanPullbackCompletion_ambient_basis
    W proj (fun i => p i) qNoise (fun k => q k) p.linearIndependent
    q.linearIndependent hspan

/--
Lemma 5.3 for the left-pure/right-noise family with `proj` onto `P × Q`: if `p` and `q` are bases
of `P` and `Q`, `lift` lifts the family `(p_i, 0), (pNoise_k, q_k)` through `proj`, and `kernel`
is a basis of `ker proj`, then `lift` together with `kernel` is a basis of `W`.
-/
noncomputable def FourCorrelation.Lemma53.leftPureRightNoisePullbackCompletionBasis
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : Basis ι K P)
    (pNoise : κ → P)
    (q : Basis κ K Q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    (hlift : ∀ s,
      proj (lift s) =
        FinePartition.leftPureRightNoiseFamily (fun i => p i) pNoise (fun k => q k) s)
    (hrange : LinearMap.range proj = ⊤)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj) :
    Basis ((ι ⊕ κ) ⊕ kerIdx) K W :=
  NormalForm.PullbackBasis.pullbackCompletionBasis proj lift kernel
    (by
      have hfun :
          proj ∘ lift =
            FinePartition.leftPureRightNoiseFamily (fun i => p i) pNoise
              (fun k => q k) := by
        funext s
        exact hlift s
      rw [hfun]
      exact FinePartition.leftPureRightNoiseFamily_linearIndependent
        (fun i => p i) pNoise (fun k => q k)
        p.linearIndependent q.linearIndependent)
    (by
      have hfun :
          proj ∘ lift =
            FinePartition.leftPureRightNoiseFamily (fun i => p i) pNoise
              (fun k => q k) := by
        funext s
        exact hlift s
      rw [Submodule.map_span, ← Set.range_comp]
      change Submodule.span K (Set.range (proj ∘ lift)) = LinearMap.range proj
      rw [hfun,
        FinePartition.span_leftPureRightNoiseFamily_eq_top
          (fun i => p i) pNoise (fun k => q k) p.span_eq q.span_eq,
        hrange])
    hk_ind hk_span

/--
Lemma 5.3, left-pure/right-noise family with `proj` onto `P × Q`: the lifts together with a
family `kernel` whose span contains `ker proj` span `W` in the ambient space `E`.
-/
theorem FourCorrelation.Lemma53.leftPureRightNoisePullback_ambient_span_eq
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : Basis ι K P)
    (pNoise : κ → P)
    (q : Basis κ K Q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    (hlift : ∀ s,
      proj (lift s) =
        FinePartition.leftPureRightNoiseFamily (fun i => p i) pNoise (fun k => q k) s)
    (hrange : LinearMap.range proj = ⊤)
    (hk_span : LinearMap.ker proj ≤ Submodule.span K (Set.range kernel)) :
    Submodule.span K
        (Set.range fun s : (ι ⊕ κ) ⊕ kerIdx =>
          ((Sum.elim lift kernel s : W) : E)) =
      W := by
  have hspan :
      Submodule.span K
          (Set.range
            (FinePartition.leftPureRightNoiseFamily
              (fun i => p i) pNoise (fun k => q k))) =
        LinearMap.range proj := by
    rw [FinePartition.span_leftPureRightNoiseFamily_eq_top
      (fun i => p i) pNoise (fun k => q k) p.span_eq q.span_eq, hrange]
  exact FourCorrelation.Lemma53.leftPureRightNoiseSpanPullback_ambient_span_eq W proj
    (fun i => p i) pNoise (fun k => q k) lift kernel hlift hspan hk_span

/--
Lemma 5.3, left-pure/right-noise family with `proj` onto `P × Q`:
`dim W = |ι| + |κ| + |kerIdx|`.
-/
theorem FourCorrelation.Lemma53.finrank_eq_leftPureRightNoise_card_add_kernel
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : Basis ι K P)
    (pNoise : κ → P)
    (q : Basis κ K Q)
    (lift : ι ⊕ κ → W)
    (kernel : kerIdx → W)
    [Fintype ι] [Fintype κ] [Fintype kerIdx]
    (hlift : ∀ s,
      proj (lift s) =
        FinePartition.leftPureRightNoiseFamily (fun i => p i) pNoise (fun k => q k) s)
    (hrange : LinearMap.range proj = ⊤)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker proj) :
    Module.finrank K W = Fintype.card ι + Fintype.card κ + Fintype.card kerIdx := by
  let b :=
    FourCorrelation.Lemma53.leftPureRightNoisePullbackCompletionBasis W proj p pNoise q lift kernel
      hlift hrange hk_ind hk_span
  calc
    Module.finrank K W = Fintype.card ((ι ⊕ κ) ⊕ kerIdx) := by
      exact Module.finrank_eq_card_basis b
    _ = Fintype.card ι + Fintype.card κ + Fintype.card kerIdx := by
      simp [Nat.add_assoc]

/--
Lemma 5.3, left-pure/right-noise family with `proj` onto `P × Q`, existence form: there are lifts
of the family in `W` that, together with the standard basis of `ker proj`, are linearly
independent in `E` and span `W`, with the corresponding dimension count.
-/
theorem FourCorrelation.Lemma53.exists_leftPureRightNoisePullbackCompletion_ambient_basis
    (W : Submodule K E)
    (proj : W →ₗ[K] P × Q)
    (p : Basis ι K P)
    (pNoise : κ → P)
    (q : Basis κ K Q)
    [Fintype ι] [Fintype κ] [Module.Finite K (LinearMap.ker proj)]
    (hrange : LinearMap.range proj = ⊤) :
    ∃ lift : ι ⊕ κ → W,
      (∀ s,
        proj (lift s) =
          FinePartition.leftPureRightNoiseFamily (fun i => p i) pNoise
            (fun k => q k) s) ∧
        LinearIndependent K
          (fun s : (ι ⊕ κ) ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
            ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) ∧
          Submodule.span K
              (Set.range fun s :
                  (ι ⊕ κ) ⊕ Fin (Module.finrank K (LinearMap.ker proj)) =>
                ((Sum.elim lift (linearMapKernelBasisInclusion proj) s : W) : E)) =
            W ∧
            Module.finrank K W =
              Fintype.card ι + Fintype.card κ + Module.finrank K (LinearMap.ker proj) := by
  have hspan :
      Submodule.span K
          (Set.range
            (FinePartition.leftPureRightNoiseFamily
              (fun i => p i) pNoise (fun k => q k))) =
        LinearMap.range proj := by
    rw [FinePartition.span_leftPureRightNoiseFamily_eq_top
      (fun i => p i) pNoise (fun k => q k) p.span_eq q.span_eq, hrange]
  exact FourCorrelation.Lemma53.exists_leftPureRightNoiseSpanPullbackCompletion_ambient_basis
    W proj (fun i => p i) pNoise (fun k => q k) p.linearIndependent
    q.linearIndependent hspan

end Lemma53A3Product

end Grassmann.Pseudorandom
