import Grassmann.Pseudorandom.FourCorrelation.Lemma53
import Grassmann.Pseudorandom.FourCorrelation.QuotientRanks

/-!
# Lemma 5.4: completing the rowspace basis by a quotient

Lemma 5.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), completes the rowspace basis after Lemmas 5.2 and 5.3. The
remaining piece `W` lies in the span of the variables `v, u, w`. Quotienting by the subspace
`N = Span(v, w)` leaves the pivots `u_i`; their lifts form the block `A₁₂ = {u_i + σ(v,w)}`, and a
basis of the kernel `W ∩ N` is the block `A₁₃ = basis(rowspan(M₄) ∩ Span(v,w))`.

This file proves that a lift of a basis of `W.map N.mkQ` together with a basis of `W ∩ N` is a
basis of `W`, with `dim W = dim (W.map N.mkQ) + dim (W ∩ N)`, both for given bases and for the
canonical ones (`canonicalSubmoduleQuotientCompletion_package`). The last section records the
resulting split `Γ ⊕ Γ̄` of a pure-left block.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v x y

variable {K : Type u} {E : Type v}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

section Lemma54

variable {γ : Type x} {κ : Type y}

/--
Lemma 5.4, the completed basis: if `lift` lifts a basis `quotBasis` of `W.map N.mkQ` to `W` (the
block `A₁₂`) and `kernel` is a basis of `N.comap W.subtype = W ∩ N` (the block `A₁₃`), then
`lift` together with `kernel` is a basis of `W`. Here `W` is the rowspace piece remaining after
Lemmas 5.2 and 5.3 and `N` is the subspace `Span(v, w)`.
-/
noncomputable def FourCorrelation.Lemma54.submoduleQuotientCompletionBasis
    (W N : Submodule K E)
    (quotBasis : Basis γ K (W.map N.mkQ))
    (lift : γ → W)
    (kernel : κ → W)
    (hlift : ∀ i, (N.mkQ.comp W.subtype) (lift i) = quotBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = N.comap W.subtype) :
    Basis (γ ⊕ κ) K W :=
  NormalForm.PullbackBasis.submoduleQuotientPullbackCompletionBasis W N lift kernel
    (by
      have hb_ind : LinearIndependent K (fun i => (quotBasis i : E ⧸ N)) := by
        simpa [Function.comp_def] using
          LinearIndependent.map' (R := K) (v := fun i => quotBasis i)
            quotBasis.linearIndependent
            (f := (W.map N.mkQ).subtype)
            (Submodule.ker_subtype (W.map N.mkQ))
      have hfun :
          (N.mkQ.comp W.subtype) ∘ lift = fun i => (quotBasis i : E ⧸ N) := by
        funext i
        exact hlift i
      rw [hfun]
      exact hb_ind)
    (by
      have hfun :
          (N.mkQ.comp W.subtype) ∘ lift = fun i => (quotBasis i : E ⧸ N) := by
        funext i
        exact hlift i
      have hspanBasis :
          Submodule.span K (Set.range fun i => (quotBasis i : E ⧸ N)) =
            W.map N.mkQ :=
        FourCorrelation.Lemma53.span_subtype_basis_eq (W.map N.mkQ) quotBasis
      rw [Submodule.map_span, ← Set.range_comp]
      change
        Submodule.span K (Set.range ((N.mkQ.comp W.subtype) ∘ lift)) =
          W.map N.mkQ
      rw [hfun, hspanBasis])
    hk_ind hk_span

/--
Lemma 5.4: lifts of a basis of `W.map N.mkQ` span `W.map N.mkQ` after quotienting by `N`.
-/
theorem FourCorrelation.Lemma54.submoduleQuotientCompletion_quotient_span_eq
    (W N : Submodule K E)
    (quotBasis : Basis γ K (W.map N.mkQ))
    (lift : γ → W)
    (hlift : ∀ i, (N.mkQ.comp W.subtype) (lift i) = quotBasis i) :
    (Submodule.span K (Set.range lift)).map (N.mkQ.comp W.subtype) =
      W.map N.mkQ := by
  have hfun :
      (N.mkQ.comp W.subtype) ∘ lift = fun i => (quotBasis i : E ⧸ N) := by
    funext i
    exact hlift i
  have hspanBasis :
      Submodule.span K (Set.range fun i => (quotBasis i : E ⧸ N)) =
        W.map N.mkQ :=
    FourCorrelation.Lemma53.span_subtype_basis_eq (W.map N.mkQ) quotBasis
  rw [Submodule.map_span, ← Set.range_comp]
  change
    Submodule.span K (Set.range ((N.mkQ.comp W.subtype) ∘ lift)) =
      W.map N.mkQ
  rw [hfun, hspanBasis]

/--
Lemma 5.4: lifts of a basis of `W.map N.mkQ` (the block `A₁₂`) are linearly independent in the
ambient space `E`.
-/
theorem FourCorrelation.Lemma54.submoduleQuotientCompletion_ambient_partial_linearIndependent
    (W N : Submodule K E)
    (quotBasis : Basis γ K (W.map N.mkQ))
    (lift : γ → W)
    (hlift : ∀ i, (N.mkQ.comp W.subtype) (lift i) = quotBasis i) :
    LinearIndependent K (fun i : γ => ((lift i : W) : E)) := by
  have hb_ind : LinearIndependent K (fun i => (quotBasis i : E ⧸ N)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => quotBasis i)
        quotBasis.linearIndependent
        (f := (W.map N.mkQ).subtype)
        (Submodule.ker_subtype (W.map N.mkQ))
  have hq_ind : LinearIndependent K ((N.mkQ.comp W.subtype) ∘ lift) := by
    have hfun :
        (N.mkQ.comp W.subtype) ∘ lift = fun i => (quotBasis i : E ⧸ N) := by
      funext i
      exact hlift i
    rw [hfun]
    exact hb_ind
  have hliW : LinearIndependent K lift :=
    LinearIndependent.of_comp (N.mkQ.comp W.subtype) hq_ind
  simpa [Function.comp_def] using
    LinearIndependent.map' (R := K) (v := lift) hliW
      (f := W.subtype) (Submodule.ker_subtype W)

/--
Lemma 5.4, existence of the lift: for a basis of `W.map N.mkQ` there are lifts in `W` that map to
it, span `W.map N.mkQ` after quotienting, and are linearly independent in `E`.
-/
theorem
    FourCorrelation.Lemma54.exists_quotientCompletion_partial_linearIndependent
    (W N : Submodule K E)
    (quotBasis : Basis γ K (W.map N.mkQ)) :
    ∃ lift : γ → W,
      (∀ i, (N.mkQ.comp W.subtype) (lift i) = quotBasis i) ∧
        (Submodule.span K (Set.range lift)).map (N.mkQ.comp W.subtype) =
          W.map N.mkQ ∧
          LinearIndependent K (fun i : γ => ((lift i : W) : E)) := by
  classical
  have hmem :
      ∀ i, (quotBasis i : E ⧸ N) ∈ LinearMap.range (N.mkQ.comp W.subtype) := by
    intro i
    rw [NormalForm.PullbackBasis.submoduleQuotientRange_eq_map W N]
    exact (quotBasis i).2
  let lift : γ → W := fun i => Classical.choose (hmem i)
  have hlift : ∀ i, (N.mkQ.comp W.subtype) (lift i) = quotBasis i := fun i =>
    Classical.choose_spec (hmem i)
  refine ⟨lift, hlift, ?_, ?_⟩
  · exact FourCorrelation.Lemma54.submoduleQuotientCompletion_quotient_span_eq W N
      quotBasis lift hlift
  · exact FourCorrelation.Lemma54.submoduleQuotientCompletion_ambient_partial_linearIndependent
      W N quotBasis lift hlift

/--
Lemma 5.4, existence of the completed basis: for a basis of `W.map N.mkQ` there are lifts in `W`
such that the lifts together with the standard basis of `N.comap W.subtype` (the block `A₁₃`)
are linearly independent in `E` and span `W`, and `dim W` is the size of the quotient basis plus
`dim (W ∩ N)`.
-/
theorem FourCorrelation.Lemma54.exists_submoduleQuotientCompletion_ambient_basis
    (W N : Submodule K E)
    (quotBasis : Basis γ K (W.map N.mkQ))
    [Fintype γ] [Module.Finite K (N.comap W.subtype)] :
    ∃ lift : γ → W,
      (∀ i, (N.mkQ.comp W.subtype) (lift i) = quotBasis i) ∧
        LinearIndependent K
          (fun s : γ ⊕ Fin (Module.finrank K (N.comap W.subtype)) =>
            ((Sum.elim lift (quotientKernelBasisInclusion W N) s : W) : E)) ∧
          Submodule.span K
              (Set.range fun s : γ ⊕ Fin (Module.finrank K (N.comap W.subtype)) =>
                ((Sum.elim lift (quotientKernelBasisInclusion W N) s : W) : E)) =
            W ∧
            Module.finrank K W =
              Fintype.card γ + Module.finrank K (N.comap W.subtype) := by
  rcases FourCorrelation.Lemma54.exists_quotientCompletion_partial_linearIndependent
      W N quotBasis with
    ⟨lift, hlift, hquotSpan, _hpartial⟩
  let kernel := quotientKernelBasisInclusion W N
  have hk_ind : LinearIndependent K kernel := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_linearIndependent W N
  have hk_span : Submodule.span K (Set.range kernel) = N.comap W.subtype := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_span W N
  have hb_ind : LinearIndependent K (fun i => (quotBasis i : E ⧸ N)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => quotBasis i)
        quotBasis.linearIndependent
        (f := (W.map N.mkQ).subtype)
        (Submodule.ker_subtype (W.map N.mkQ))
  have hq_ind :
      LinearIndependent K ((N.mkQ.comp W.subtype) ∘ lift) := by
    have hfun :
        (N.mkQ.comp W.subtype) ∘ lift = fun i => (quotBasis i : E ⧸ N) := by
      funext i
      exact hlift i
    rw [hfun]
    exact hb_ind
  refine ⟨lift, hlift, ?_, ?_, ?_⟩
  · exact NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent W N lift
      kernel hq_ind hk_ind (by rw [hk_span])
  · exact NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq W N lift kernel
      hquotSpan (by rw [hk_span])
  · let b := NormalForm.PullbackBasis.submoduleQuotientPullbackCompletionBasis W N lift kernel
      hq_ind hquotSpan hk_ind hk_span
    calc
      Module.finrank K W =
          Fintype.card (γ ⊕ Fin (Module.finrank K (N.comap W.subtype))) := by
            exact Module.finrank_eq_card_basis b
      _ = Fintype.card γ + Module.finrank K (N.comap W.subtype) := by
            simp

/--
Lemma 5.4: the lifts of a basis of `W.map N.mkQ` together with any linearly independent family in
`W ∩ N` are linearly independent in the ambient space `E`.
-/
theorem FourCorrelation.Lemma54.submoduleQuotientCompletion_ambient_linearIndependent
    (W N : Submodule K E)
    (quotBasis : Basis γ K (W.map N.mkQ))
    (lift : γ → W)
    (kernel : κ → W)
    (hlift : ∀ i, (N.mkQ.comp W.subtype) (lift i) = quotBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_kernel : Submodule.span K (Set.range kernel) ≤ N.comap W.subtype) :
    LinearIndependent K (fun s : γ ⊕ κ => ((Sum.elim lift kernel s : W) : E)) := by
  have hb_ind : LinearIndependent K (fun i => (quotBasis i : E ⧸ N)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => quotBasis i)
        quotBasis.linearIndependent
        (f := (W.map N.mkQ).subtype)
        (Submodule.ker_subtype (W.map N.mkQ))
  have hq_ind : LinearIndependent K ((N.mkQ.comp W.subtype) ∘ lift) := by
    have hfun :
        (N.mkQ.comp W.subtype) ∘ lift = fun i => (quotBasis i : E ⧸ N) := by
      funext i
      exact hlift i
    rw [hfun]
    exact hb_ind
  exact NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent W N lift
    kernel hq_ind hk_ind hk_kernel

/--
Lemma 5.4: the lifts of a basis of `W.map N.mkQ` together with a family `kernel` whose span
contains `W ∩ N` span `W`, as a subspace of `E`.
-/
theorem FourCorrelation.Lemma54.submoduleQuotientCompletion_ambient_span_eq
    (W N : Submodule K E)
    (quotBasis : Basis γ K (W.map N.mkQ))
    (lift : γ → W)
    (kernel : κ → W)
    (hlift : ∀ i, (N.mkQ.comp W.subtype) (lift i) = quotBasis i)
    (hk_span : N.comap W.subtype ≤ Submodule.span K (Set.range kernel)) :
    Submodule.span K (Set.range fun s : γ ⊕ κ => ((Sum.elim lift kernel s : W) : E)) =
      W := by
  have hspanBasis :
      Submodule.span K (Set.range fun i => (quotBasis i : E ⧸ N)) =
        W.map N.mkQ :=
    FourCorrelation.Lemma53.span_subtype_basis_eq (W.map N.mkQ) quotBasis
  have hu_span :
      (Submodule.span K (Set.range lift)).map (N.mkQ.comp W.subtype) =
        W.map N.mkQ := by
    have hfun :
        (N.mkQ.comp W.subtype) ∘ lift = fun i => (quotBasis i : E ⧸ N) := by
      funext i
      exact hlift i
    rw [Submodule.map_span, ← Set.range_comp]
    change
      Submodule.span K (Set.range ((N.mkQ.comp W.subtype) ∘ lift)) =
        W.map N.mkQ
    rw [hfun, hspanBasis]
  exact NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq W N lift kernel
    hu_span hk_span

/--
Lemma 5.4, block count: `dim W` is the number of `A₁₂` pivots (the size of the basis of
`W.map N.mkQ`) plus the number of `A₁₃` vectors (the size of the basis of `W ∩ N`).
-/
theorem FourCorrelation.Lemma54.finrank_eq_quotientBasis_card_add_kernel
    (W N : Submodule K E)
    (quotBasis : Basis γ K (W.map N.mkQ))
    (lift : γ → W)
    (kernel : κ → W)
    [Fintype γ] [Fintype κ]
    (hlift : ∀ i, (N.mkQ.comp W.subtype) (lift i) = quotBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = N.comap W.subtype) :
    Module.finrank K W = Fintype.card γ + Fintype.card κ := by
  let b :=
    FourCorrelation.Lemma54.submoduleQuotientCompletionBasis W N quotBasis lift kernel hlift
      hk_ind hk_span
  simpa using (Module.finrank_eq_card_basis b)

/--
Lemma 5.4 with the canonical bases: the canonical lifts of the basis of `W.map N.mkQ` together
with the canonical basis of `W ∩ N` are linearly independent in the ambient space `E`.
-/
theorem FourCorrelation.Lemma54.canonicalSubmoduleQuotientCompletion_ambient_linearIndependent
    (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)] :
    LinearIndependent K
      (fun s :
          Fin (Module.finrank K (W.map N.mkQ)) ⊕
            Fin (Module.finrank K (N.comap W.subtype)) =>
        ((Sum.elim (quotientImageBasisLift W N) (quotientKernelBasisInclusion W N) s :
          W) : E)) := by
  apply FourCorrelation.Lemma54.submoduleQuotientCompletion_ambient_linearIndependent
    (W := W) (N := N) (quotBasis := quotientImageFinBasis W N)
    (lift := quotientImageBasisLift W N)
    (kernel := quotientKernelBasisInclusion W N)
  · intro i
    exact quotientImageBasisLift_mkQ W N i
  · exact quotientKernelBasisInclusion_linearIndependent W N
  · rw [quotientKernelBasisInclusion_span W N]

/--
Lemma 5.4 with the canonical bases: the canonical lifts of the basis of `W.map N.mkQ` together
with the canonical basis of `W ∩ N` span `W`, as a subspace of `E`.
-/
theorem FourCorrelation.Lemma54.canonicalSubmoduleQuotientCompletion_ambient_span_eq
    (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)] :
    Submodule.span K
        (Set.range fun s :
          Fin (Module.finrank K (W.map N.mkQ)) ⊕
            Fin (Module.finrank K (N.comap W.subtype)) =>
          ((Sum.elim (quotientImageBasisLift W N) (quotientKernelBasisInclusion W N) s :
            W) : E)) =
      W := by
  apply FourCorrelation.Lemma54.submoduleQuotientCompletion_ambient_span_eq
    (W := W) (N := N) (quotBasis := quotientImageFinBasis W N)
    (lift := quotientImageBasisLift W N)
    (kernel := quotientKernelBasisInclusion W N)
  · intro i
    exact quotientImageBasisLift_mkQ W N i
  · rw [quotientKernelBasisInclusion_span W N]

/--
Lemma 5.4 with the canonical bases, all conclusions together: the canonical lifts span
`W.map N.mkQ` after quotienting; the lifts together with the canonical basis of `W ∩ N` (the
blocks `A₁₂` and `A₁₃`) are linearly independent in `E` and span `W`; and
`dim W = dim (W.map N.mkQ) + dim (W ∩ N)`.
-/
theorem FourCorrelation.Lemma54.canonicalSubmoduleQuotientCompletion_package
    (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)] :
    let lift := quotientImageBasisLift W N
    let kernel := quotientKernelBasisInclusion W N
    (Submodule.span K (Set.range lift)).map (N.mkQ.comp W.subtype) =
        W.map N.mkQ ∧
      LinearIndependent K
        (fun s :
            Fin (Module.finrank K (W.map N.mkQ)) ⊕
              Fin (Module.finrank K (N.comap W.subtype)) =>
          ((Sum.elim lift kernel s : W) : E)) ∧
        Submodule.span K
            (Set.range fun s :
              Fin (Module.finrank K (W.map N.mkQ)) ⊕
                Fin (Module.finrank K (N.comap W.subtype)) =>
              ((Sum.elim lift kernel s : W) : E)) =
          W ∧
          Module.finrank K W =
            Module.finrank K (W.map N.mkQ) +
              Module.finrank K (N.comap W.subtype) := by
  classical
  let lift := quotientImageBasisLift W N
  let kernel := quotientKernelBasisInclusion W N
  have hquot :
      (Submodule.span K (Set.range lift)).map (N.mkQ.comp W.subtype) =
        W.map N.mkQ := by
    dsimp [lift]
    exact quotientImageBasisLift_image_span W N
  have hli :
      LinearIndependent K
        (fun s :
            Fin (Module.finrank K (W.map N.mkQ)) ⊕
              Fin (Module.finrank K (N.comap W.subtype)) =>
          ((Sum.elim lift kernel s : W) : E)) := by
    dsimp [lift, kernel]
    exact FourCorrelation.Lemma54.canonicalSubmoduleQuotientCompletion_ambient_linearIndependent W N
  have hspan :
      Submodule.span K
          (Set.range fun s :
            Fin (Module.finrank K (W.map N.mkQ)) ⊕
              Fin (Module.finrank K (N.comap W.subtype)) =>
            ((Sum.elim lift kernel s : W) : E)) =
        W := by
    dsimp [lift, kernel]
    exact FourCorrelation.Lemma54.canonicalSubmoduleQuotientCompletion_ambient_span_eq W N
  have hrank :
      Module.finrank K W =
        Module.finrank K (W.map N.mkQ) + Module.finrank K (N.comap W.subtype) := by
    let b := submoduleQuotientPullbackCanonicalBasis W N
    calc
      Module.finrank K W =
          Fintype.card
            (Fin (Module.finrank K (W.map N.mkQ)) ⊕
              Fin (Module.finrank K (N.comap W.subtype))) := by
            exact Module.finrank_eq_card_basis b
      _ = Module.finrank K (W.map N.mkQ) +
            Module.finrank K (N.comap W.subtype) := by
            simp
  exact ⟨hquot, hli, hspan, hrank⟩

/-!
## The split `u → Γ ⊕ Γ̄` of a pure-left block (block `A₁₂`)

The block `A₁₂` of Lemma 5.4 selects from the pure-left `u` block the pivots `u_Γ` whose
completion `u_i + σ(v,w)` is a new rowspace generator, while the remaining pure-left part
`u_{Γ̄}` lies in `Span(v,w)` (the block `A₁₃`). Here `W` is the pure-left block and `N` the
subspace playing the role of `Span(v,w)` inside it: the surviving pivots are counted by
`dim (W.map N.mkQ)` and the remaining pure-left vectors by `dim (W ∩ N)`.

The counts are determined by `N`: `|Γ̄| = 0` and `|Γ| = dim W` when `N = ⊥`, and `|Γ̄| > 0`
whenever `W ∩ N ≠ ⊥`. The index equivalence `pureLeftGammaSplitEquiv` itself is a relabeling
of basis indices with these counts.
-/

/-- The number `|Γ|` of `A₁₂` pivots: the dimension of the image of the pure-left block `W`
modulo `N`. -/
noncomputable def pureLeftGammaCount (W N : Submodule K E) : ℕ :=
  Module.finrank K (W.map N.mkQ)

/-- The number `|Γ̄|` of pure-left vectors in `Span(v,w)`: the dimension of `W ∩ N`. -/
noncomputable def pureLeftGammaBarCount (W N : Submodule K E) : ℕ :=
  Module.finrank K (N.comap W.subtype)

/--
The split of the block `A₁₂` as an index equivalence: the basis index
`Basis.ofVectorSpaceIndex K W` of the pure-left block is equivalent to `Fin |Γ| ⊕ Fin |Γ̄|`.

It is the index equivalence between `Basis.ofVectorSpace K W` and the canonical completion basis
of `W` indexed by `Fin (dim (W.map N.mkQ)) ⊕ Fin (dim (W ∩ N))`.
-/
noncomputable def pureLeftGammaSplitEquiv (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)] :
    Module.Basis.ofVectorSpaceIndex K W ≃
      (Fin (pureLeftGammaCount W N) ⊕ Fin (pureLeftGammaBarCount W N)) :=
  (Module.Basis.ofVectorSpace K W).indexEquiv
    (submoduleQuotientPullbackCanonicalBasis W N)

/--
If `N = ⊥`, then `|Γ̄| = 0`.
-/
theorem pureLeftGammaBarCount_bot (W : Submodule K E) :
    pureLeftGammaBarCount W (⊥ : Submodule K E) = 0 := by
  rw [pureLeftGammaBarCount, Submodule.comap_bot, Submodule.ker_subtype, finrank_bot]

/--
If `N = ⊥`, then `|Γ| = dim W`: every pure-left vector is an `A₁₂` pivot.
-/
theorem pureLeftGammaCount_bot (W : Submodule K E) :
    pureLeftGammaCount W (⊥ : Submodule K E) = Module.finrank K W := by
  rw [pureLeftGammaCount]
  exact (Submodule.equivMapOfInjective (⊥ : Submodule K E).mkQ
    (by rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]) W).symm.finrank_eq

/--
The split of the block `A₁₂`, existence form: there are `γ = dim (W.map N.mkQ)` and
`γ̄ = dim (W ∩ N)` such that the basis index `Basis.ofVectorSpaceIndex K W` is equivalent to
`Fin γ ⊕ Fin γ̄`.
-/
theorem FourCorrelation.Lemma54.exists_pureLeftGammaSplit (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)] :
    ∃ gamma gammaBar : ℕ,
      gamma = Module.finrank K (W.map N.mkQ) ∧
        gammaBar = Module.finrank K (N.comap W.subtype) ∧
          Nonempty (Module.Basis.ofVectorSpaceIndex K W ≃ (Fin gamma ⊕ Fin gammaBar)) :=
  ⟨pureLeftGammaCount W N, pureLeftGammaBarCount W N, rfl, rfl,
    ⟨pureLeftGammaSplitEquiv W N⟩⟩

end Lemma54

end Grassmann.Pseudorandom
