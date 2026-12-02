import Grassmann.Pseudorandom.Basis26.GraphBasis

/-!
# The fifth-factor family-preservation law (simultaneous q-side `Δ₀` refinement)

This file belongs to the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), the coordinates displayed at the
start of §7. The coordinate change `Φ` from form-(18) coordinates (§5.2) to basis-(26)
coordinates,
`FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv`,
factors as

```text
Φ = fullBasis26OriginalCoordinateEquiv ≫ fullA7SimultaneousOriginalRefinementEquiv
```

and the four inner factors of the first composite (the Lemma A.2 coordinate change, the
Lemma A.3 change of the matched `p`/`q` core bases, the shear splitting `A₇` in §5.5 Step 2, and
the ambient shear of the `A₁₁` split of Step 3, which is the identity) all carry family-support
laws.  This file supplies the law for
the fifth factor,
`FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv`.

That factor is

```text
extendFinsuppLinearEquivByTwoKernelBlocks
  (refineLeftFinsuppEquiv
    (isolateAndRefineRightFinsuppEquiv separateQDelta0Equiv qDelta0CoordinateEquiv))
```

so it is built from three purely structural coordinate operations. Here the *q-side* `Δ₀` block
is the copy `q_{Δ₀}` of the `Δ₀` coordinates, on which the Step 2 change of basis of `p_{Δ₀}` is
repeated (the change is *simultaneous*) so that each `pᵢ + qᵢ` stays a coordinate of `M₃`, and
`z₇` stands for `z_{Ψ₇}`:

* `extendFinsuppLinearEquivByTwoKernelBlocks` acts as the identity on the two
  kernel blocks (`g` and the `r` rows) and only reindexes the old block;
* `refineLeftFinsuppEquiv` acts as the identity on the four sheared
  `(z₇, p_{Δ₀})` branches (`Sum.inr`) and only touches the remainder;
* `isolateAndRefineRightFinsuppEquiv` renames every remainder coordinate along
  the *pure index bijection* `separateQDelta0Equiv` and applies
  `qDelta0CoordinateEquiv` only inside the isolated q-side `Δ₀` summand.

Consequently the fifth factor moves coefficient mass only within the q-side
`Δ₀` variable family, exactly like the A7 Step-2 shear does within
`z_{Ψ₇} ⊕ p_{Δ₀}`.  Since the equation-(26) blocks `M1Block = {v,p,u,y}`,
`M2Block = {v,q,w,z}` and `M3Block = {a,p,q,u,w}` are unions of whole variable
families and the q-side `Δ₀` block is a sub-family of `q` (so it lies in `M2Block` and
`M3Block` and is disjoint from `M1Block`),
this is the transport property those blocks need.

As with `FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_support_subset`,
the statements here are proved for an arbitrary block, with the transported
block computed by an explicit `Set`-level operation; no property of the block
is assumed.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-! ### The composable "block transport" predicate

Every family-support law in this development has the same shape, so it is named
`Basis26.SupportTransport`. -/

/-- `Basis26.SupportTransport Ψ T` says that `Ψ` moves a `b`-supported coefficient
vector to a `T b`-supported one, for every block `b`.  This composes under
`LinearEquiv.trans` by composing the transports, which is how the support laws of the five
factors of `fullBasis26SimultaneousOriginalCoordinateEquiv` are combined. -/
def Basis26.SupportTransport {α β : Type*}
    (Ψ : (α →₀ F2) ≃ₗ[F2] (β →₀ F2)) (T : Set α → Set β) : Prop :=
  ∀ (x : α →₀ F2) (b : Set α), ↑x.support ⊆ b → ↑(Ψ x).support ⊆ T b

/-- Composing coordinate changes composes their block transports. -/
theorem Basis26.SupportTransport.trans {α β γ : Type*}
    {Ψ₁ : (α →₀ F2) ≃ₗ[F2] (β →₀ F2)} {Ψ₂ : (β →₀ F2) ≃ₗ[F2] (γ →₀ F2)}
    {T₁ : Set α → Set β} {T₂ : Set β → Set γ}
    (h₁ : Basis26.SupportTransport Ψ₁ T₁)
    (h₂ : Basis26.SupportTransport Ψ₂ T₂) :
    Basis26.SupportTransport (Ψ₁.trans Ψ₂) (fun b => T₂ (T₁ b)) :=
  fun x b hx => h₂ _ _ (h₁ x b hx)

/-- A block transport may always be weakened. -/
theorem Basis26.SupportTransport.mono {α β : Type*}
    {Ψ : (α →₀ F2) ≃ₗ[F2] (β →₀ F2)} {T T' : Set α → Set β}
    (h : Basis26.SupportTransport Ψ T) (hT : ∀ b, T b ⊆ T' b) :
    Basis26.SupportTransport Ψ T' :=
  fun x b hx => (h x b hx).trans (hT b)

/-- Reading a `SupportTransport` at one concrete block. -/
theorem Basis26.SupportTransport.apply_subset {α β : Type*}
    {Ψ : (α →₀ F2) ≃ₗ[F2] (β →₀ F2)} {T : Set α → Set β}
    (h : Basis26.SupportTransport Ψ T) {x : α →₀ F2} {b : Set α}
    (hx : ↑x.support ⊆ b) {s : Set β} (hs : T b ⊆ s) :
    ↑(Ψ x).support ⊆ s :=
  (h x b hx).trans hs

/-- A pure index reindex transports a block by the index bijection. -/
theorem Basis26.supportTransport_domLCongr {α β : Type*} (σ : α ≃ β) :
    Basis26.SupportTransport (Finsupp.domLCongr (R := F2) (M := F2) σ)
      (fun b => σ '' b) := by
  classical
  intro x b hx c hc
  rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] at hc
  exact ⟨σ.symm c, hx (by simpa [Finsupp.mem_support_iff] using hc), by simp⟩

/-! ### Generic transport laws for the three structural refinement operations -/

/-- The transported block of a coordinate change with no known structure: an
arbitrary equivalence can spread the mass of a nonempty block over its whole
target index, and maps the empty block to the empty block. -/
def Basis26.fullFamilyBlockTransport {γ δ : Type*} (b : Set γ) : Set δ :=
  {_d | b.Nonempty}

/-- **Support law for an arbitrary factor.**  Any coordinate equivalence keeps a
block-supported vector inside the full-family transport of that block. -/
theorem Basis26.fullFamilyBlockTransport_support_subset
    {γ δ : Type*} (e : (γ →₀ F2) ≃ₗ[F2] (δ →₀ F2))
    (y : γ →₀ F2) (b : Set γ) (hy : ↑y.support ⊆ b) :
    ↑(e y).support ⊆ Basis26.fullFamilyBlockTransport (δ := δ) b := by
  classical
  by_cases hb : b.Nonempty
  · intro d _
    exact hb
  · have hy0 : y = 0 := by
      rw [Set.not_nonempty_iff_eq_empty] at hb
      ext j
      by_contra hj
      exact absurd (hy (by simpa [Finsupp.mem_support_iff] using hj)) (by simp [hb])
    simp [hy0]

/-- The transported block of `Basis26.refineLeftFinsuppEquiv`: the right
summand keeps its indices, the left summand is transported by the inner
law. -/
def Basis26.refineLeftBlockTransport {α β γ : Type*}
    (transport : Set α → Set γ) (block : Set (α ⊕ β)) : Set (γ ⊕ β) :=
  Set.ofPred <| Sum.elim (· ∈ transport {j | Sum.inl j ∈ block}) (fun k => Sum.inr k ∈ block)

/-- **Support law for `Basis26.refineLeftFinsuppEquiv`.**  Refining only the
left summand keeps every right coordinate where it was. -/
theorem Basis26.refineLeftFinsuppEquiv_support_subset
    {α β γ : Type*} (e : (α →₀ F2) ≃ₗ[F2] (γ →₀ F2))
    (transport : Set α → Set γ)
    (he : ∀ (y : α →₀ F2) (b : Set α), ↑y.support ⊆ b → ↑(e y).support ⊆ transport b)
    (x : (α ⊕ β) →₀ F2) (block : Set (α ⊕ β)) (hx : ↑x.support ⊆ block) :
    ↑(Basis26.refineLeftFinsuppEquiv (β := β) e x).support ⊆
      Basis26.refineLeftBlockTransport transport block := by
  classical
  set p := Finsupp.sumFinsuppLEquivProdFinsupp F2 x with hp
  have hval :
      Basis26.refineLeftFinsuppEquiv (β := β) e x =
        (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm (e p.1, p.2) := rfl
  have hp1 : ∀ j : α, p.1 j = x (Sum.inl j) := fun j => by
    rw [hp, Finsupp.fst_sumFinsuppLEquivProdFinsupp]
  have hp2 : ∀ k : β, p.2 k = x (Sum.inr k) := fun k => by
    rw [hp, Finsupp.snd_sumFinsuppLEquivProdFinsupp]
  have hp1block : ↑p.1.support ⊆ {j : α | Sum.inl j ∈ block} := by
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hp1 j] at hj
    exact hx (by simpa [Finsupp.mem_support_iff] using hj)
  intro c hc
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hval] at hc
  cases c with
  | inl j =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl] at hc
      exact he p.1 _ hp1block (by simpa [Finsupp.mem_support_iff] using hc)
  | inr k =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr, hp2 k] at hc
      exact hx (by simpa [Finsupp.mem_support_iff] using hc)

/-- Change the coordinates of the two summands independently.  Every
block-diagonal coordinate change in the basis-(26) chain is literally of this
shape (`Basis26.refineLeftFinsuppEquiv e` is `sumCongrFinsuppEquiv e
(LinearEquiv.refl _)`). -/
def Basis26.sumCongrFinsuppEquiv {α β γ δ : Type*}
    (L : (α →₀ F2) ≃ₗ[F2] (γ →₀ F2)) (R : (β →₀ F2) ≃ₗ[F2] (δ →₀ F2)) :
    ((α ⊕ β) →₀ F2) ≃ₗ[F2] ((γ ⊕ δ) →₀ F2) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans <|
    (L.prodCongr R).trans (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm

/-- The transported block of a block-diagonal coordinate change. -/
def Basis26.sumCongrBlockTransport {α β γ δ : Type*}
    (TL : Set α → Set γ) (TR : Set β → Set δ) (block : Set (α ⊕ β)) :
    Set (γ ⊕ δ) :=
  Set.ofPred <| Sum.elim (· ∈ TL {j | Sum.inl j ∈ block}) (· ∈ TR {k | Sum.inr k ∈ block})

/-- **Support law for a block-diagonal coordinate change.** -/
theorem Basis26.sumCongrFinsuppEquiv_support_subset
    {α β γ δ : Type*}
    (L : (α →₀ F2) ≃ₗ[F2] (γ →₀ F2)) (R : (β →₀ F2) ≃ₗ[F2] (δ →₀ F2))
    (TL : Set α → Set γ) (TR : Set β → Set δ)
    (hL : ∀ (y : α →₀ F2) (b : Set α), ↑y.support ⊆ b → ↑(L y).support ⊆ TL b)
    (hR : ∀ (y : β →₀ F2) (b : Set β), ↑y.support ⊆ b → ↑(R y).support ⊆ TR b)
    (x : (α ⊕ β) →₀ F2) (block : Set (α ⊕ β)) (hx : ↑x.support ⊆ block) :
    ↑(Basis26.sumCongrFinsuppEquiv L R x).support ⊆
      Basis26.sumCongrBlockTransport TL TR block := by
  classical
  set p := Finsupp.sumFinsuppLEquivProdFinsupp F2 x with hp
  have hval :
      Basis26.sumCongrFinsuppEquiv L R x =
        (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm (L p.1, R p.2) := rfl
  have hp1 : ∀ j : α, p.1 j = x (Sum.inl j) := fun j => by
    rw [hp, Finsupp.fst_sumFinsuppLEquivProdFinsupp]
  have hp2 : ∀ k : β, p.2 k = x (Sum.inr k) := fun k => by
    rw [hp, Finsupp.snd_sumFinsuppLEquivProdFinsupp]
  have hp1block : ↑p.1.support ⊆ {j : α | Sum.inl j ∈ block} := by
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hp1 j] at hj
    exact hx (by simpa [Finsupp.mem_support_iff] using hj)
  have hp2block : ↑p.2.support ⊆ {k : β | Sum.inr k ∈ block} := by
    intro k hk
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hp2 k] at hk
    exact hx (by simpa [Finsupp.mem_support_iff] using hk)
  intro c hc
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hval] at hc
  cases c with
  | inl j =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl] at hc
      exact hL p.1 _ hp1block (by simpa [Finsupp.mem_support_iff] using hc)
  | inr k =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr] at hc
      exact hR p.2 _ hp2block (by simpa [Finsupp.mem_support_iff] using hc)

/-- The transported block of `Basis26.isolateAndRefineRightFinsuppEquiv`:
every unchanged remainder coordinate is read back through the separating index
bijection, and the isolated summand is transported by the inner law. -/
def Basis26.isolateAndRefineRightBlockTransport {α β γ δ : Type*}
    (separate : α ≃ β ⊕ γ) (transport : Set γ → Set δ) (block : Set α) :
    Set (β ⊕ δ) :=
  Set.ofPred <| Sum.elim (fun b => separate.symm (Sum.inl b) ∈ block)
    (· ∈ transport {d | separate.symm (Sum.inr d) ∈ block})

/-- **Support law for `Basis26.isolateAndRefineRightFinsuppEquiv`.**  Isolating
a right block and refining only inside it moves no mass out of the isolated
block. -/
theorem Basis26.isolateAndRefineRightFinsuppEquiv_support_subset
    {α β γ δ : Type*} (separate : α ≃ β ⊕ γ)
    (e : (γ →₀ F2) ≃ₗ[F2] (δ →₀ F2))
    (transport : Set γ → Set δ)
    (he : ∀ (y : γ →₀ F2) (b : Set γ), ↑y.support ⊆ b → ↑(e y).support ⊆ transport b)
    (x : α →₀ F2) (block : Set α) (hx : ↑x.support ⊆ block) :
    ↑(Basis26.isolateAndRefineRightFinsuppEquiv separate e x).support ⊆
      Basis26.isolateAndRefineRightBlockTransport separate transport block := by
  classical
  set y : (β ⊕ γ) →₀ F2 :=
    Finsupp.domLCongr (R := F2) (M := F2) separate x with hy
  have hyval : ∀ c, y c = x (separate.symm c) := by
    intro c
    rw [hy, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  set p := Finsupp.sumFinsuppLEquivProdFinsupp F2 y with hp
  have hval :
      Basis26.isolateAndRefineRightFinsuppEquiv separate e x =
        (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm (p.1, e p.2) := rfl
  have hp1 : ∀ b : β, p.1 b = x (separate.symm (Sum.inl b)) := fun b => by
    rw [hp, Finsupp.fst_sumFinsuppLEquivProdFinsupp, hyval]
  have hp2 : ∀ d : γ, p.2 d = x (separate.symm (Sum.inr d)) := fun d => by
    rw [hp, Finsupp.snd_sumFinsuppLEquivProdFinsupp, hyval]
  have hp2block : ↑p.2.support ⊆ {d : γ | separate.symm (Sum.inr d) ∈ block} := by
    intro d hd
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hp2 d] at hd
    exact hx (by simpa [Finsupp.mem_support_iff] using hd)
  intro c hc
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hval] at hc
  cases c with
  | inl b =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl, hp1 b] at hc
      exact hx (by simpa [Finsupp.mem_support_iff] using hc)
  | inr d =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr] at hc
      exact he p.2 _ hp2block (by simpa [Finsupp.mem_support_iff] using hc)

/-- The transported block of `extendFinsuppLinearEquivByTwoKernelBlocks`: both
kernel blocks keep their indices, the old block is transported by the inner
law. -/
def twoKernelBlockTransport
    {oldIndex newIndex firstKernel fourwiseKernel : Type}
    (transport : Set oldIndex → Set newIndex)
    (block : Set ((oldIndex ⊕ firstKernel) ⊕ fourwiseKernel)) :
    Set ((newIndex ⊕ firstKernel) ⊕ fourwiseKernel) :=
  Set.ofPred <| Sum.elim
    (Sum.elim (· ∈ transport {j | Sum.inl (Sum.inl j) ∈ block})
      (fun k => Sum.inl (Sum.inr k) ∈ block))
    (fun k => Sum.inr k ∈ block)

/-- **Support law for `extendFinsuppLinearEquivByTwoKernelBlocks`.**  The two
kernel completions (`g` and the `r` rows) are untouched, so the extension is
family preserving as soon as the extended equivalence is. -/
theorem extendFinsuppLinearEquivByTwoKernelBlocks_support_subset
    {oldIndex newIndex firstKernel fourwiseKernel : Type}
    (e : (oldIndex →₀ F2) ≃ₗ[F2] (newIndex →₀ F2))
    (transport : Set oldIndex → Set newIndex)
    (he : ∀ (y : oldIndex →₀ F2) (b : Set oldIndex),
      ↑y.support ⊆ b → ↑(e y).support ⊆ transport b)
    (x : ((oldIndex ⊕ firstKernel) ⊕ fourwiseKernel) →₀ F2)
    (block : Set ((oldIndex ⊕ firstKernel) ⊕ fourwiseKernel))
    (hx : ↑x.support ⊆ block) :
    ↑(extendFinsuppLinearEquivByTwoKernelBlocks
        (firstKernel := firstKernel) (fourwiseKernel := fourwiseKernel) e x).support ⊆
      twoKernelBlockTransport transport block := by
  classical
  set p := Finsupp.sumFinsuppLEquivProdFinsupp F2 x with hp
  set q := Finsupp.sumFinsuppLEquivProdFinsupp F2 p.1 with hq
  have hval :
      extendFinsuppLinearEquivByTwoKernelBlocks
          (firstKernel := firstKernel) (fourwiseKernel := fourwiseKernel) e x =
        (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2).symm (e q.1, q.2), p.2) := rfl
  have hq1 : ∀ j : oldIndex, q.1 j = x (Sum.inl (Sum.inl j)) := fun j => by
    rw [hq, Finsupp.fst_sumFinsuppLEquivProdFinsupp, hp,
      Finsupp.fst_sumFinsuppLEquivProdFinsupp]
  have hq2 : ∀ k : firstKernel, q.2 k = x (Sum.inl (Sum.inr k)) := fun k => by
    rw [hq, Finsupp.snd_sumFinsuppLEquivProdFinsupp, hp,
      Finsupp.fst_sumFinsuppLEquivProdFinsupp]
  have hp2 : ∀ k : fourwiseKernel, p.2 k = x (Sum.inr k) := fun k => by
    rw [hp, Finsupp.snd_sumFinsuppLEquivProdFinsupp]
  have hq1block : ↑q.1.support ⊆ {j : oldIndex | Sum.inl (Sum.inl j) ∈ block} := by
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hq1 j] at hj
    exact hx (by simpa [Finsupp.mem_support_iff] using hj)
  intro c hc
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hval] at hc
  cases c with
  | inl c' =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl] at hc
      cases c' with
      | inl j =>
          rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl] at hc
          exact he q.1 _ hq1block (by simpa [Finsupp.mem_support_iff] using hc)
      | inr k =>
          rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr, hq2 k] at hc
          exact hx (by simpa [Finsupp.mem_support_iff] using hc)
  | inr k =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr, hp2 k] at hc
      exact hx (by simpa [Finsupp.mem_support_iff] using hc)

/-! ### The three structural laws in composable form -/

/-- `Basis26.refineLeftFinsuppEquiv` in `SupportTransport` form. -/
theorem Basis26.supportTransport_refineLeftFinsuppEquiv
    {α β γ : Type*} (e : (α →₀ F2) ≃ₗ[F2] (γ →₀ F2))
    {transport : Set α → Set γ} (he : Basis26.SupportTransport e transport) :
    Basis26.SupportTransport (Basis26.refineLeftFinsuppEquiv (β := β) e)
      (Basis26.refineLeftBlockTransport transport) :=
  fun x block hx =>
    Basis26.refineLeftFinsuppEquiv_support_subset e transport he x block hx

/-- `Basis26.isolateAndRefineRightFinsuppEquiv` in `SupportTransport` form. -/
theorem Basis26.supportTransport_isolateAndRefineRightFinsuppEquiv
    {α β γ δ : Type*} (separate : α ≃ β ⊕ γ)
    (e : (γ →₀ F2) ≃ₗ[F2] (δ →₀ F2))
    {transport : Set γ → Set δ} (he : Basis26.SupportTransport e transport) :
    Basis26.SupportTransport
      (Basis26.isolateAndRefineRightFinsuppEquiv separate e)
      (Basis26.isolateAndRefineRightBlockTransport separate transport) :=
  fun x block hx =>
    Basis26.isolateAndRefineRightFinsuppEquiv_support_subset separate e transport
      he x block hx

/-- `extendFinsuppLinearEquivByTwoKernelBlocks` in `SupportTransport` form. -/
theorem supportTransport_extendFinsuppLinearEquivByTwoKernelBlocks
    {oldIndex newIndex firstKernel fourwiseKernel : Type}
    (e : (oldIndex →₀ F2) ≃ₗ[F2] (newIndex →₀ F2))
    {transport : Set oldIndex → Set newIndex}
    (he : Basis26.SupportTransport e transport) :
    Basis26.SupportTransport
      (extendFinsuppLinearEquivByTwoKernelBlocks
        (firstKernel := firstKernel) (fourwiseKernel := fourwiseKernel) e)
      (twoKernelBlockTransport transport) :=
  fun x block hx =>
    extendFinsuppLinearEquivByTwoKernelBlocks_support_subset e transport he x block hx

/-- `Basis26.sumCongrFinsuppEquiv` in `SupportTransport` form. -/
theorem Basis26.supportTransport_sumCongrFinsuppEquiv
    {α β γ δ : Type*}
    (L : (α →₀ F2) ≃ₗ[F2] (γ →₀ F2)) (R : (β →₀ F2) ≃ₗ[F2] (δ →₀ F2))
    {TL : Set α → Set γ} {TR : Set β → Set δ}
    (hL : Basis26.SupportTransport L TL) (hR : Basis26.SupportTransport R TR) :
    Basis26.SupportTransport (Basis26.sumCongrFinsuppEquiv L R)
      (Basis26.sumCongrBlockTransport TL TR) :=
  fun x block hx =>
    Basis26.sumCongrFinsuppEquiv_support_subset L R TL TR hL hR x block hx

/-- The identity coordinate change keeps every block. -/
theorem Basis26.supportTransport_refl {α : Type*} :
    Basis26.SupportTransport (LinearEquiv.refl F2 (α →₀ F2)) id :=
  fun _ _ hx => hx

/-- An arbitrary coordinate change in `SupportTransport` form. -/
theorem Basis26.supportTransport_fullFamily {γ δ : Type*}
    (e : (γ →₀ F2) ≃ₗ[F2] (δ →₀ F2)) :
    Basis26.SupportTransport e (Basis26.fullFamilyBlockTransport (δ := δ)) :=
  fun y b hy => Basis26.fullFamilyBlockTransport_support_subset e y b hy

/-! ### The concrete fifth factor -/

section Concrete

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

/-- The block transported through the simultaneous q-side `Δ₀` refinement.

Reading the three branches of `S.fullA7SimultaneousCoefficientIndex H`:

* an unchanged remainder coordinate belongs iff its `separateQDelta0Equiv`
  preimage did — a pure renaming, no mass moves;
* a new q-side `Δ₀'`/`Δ₀''` coordinate belongs iff the old q-side `Δ₀` family
  met the block — mass moves only inside that one family;
* the four sheared `(z₇, p_{Δ₀})` branches keep their indices exactly. -/
def FinePartition.SevenBlockData.qDelta0BlockTransport
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (block : Set (S.fullA7CoefficientIndex H)) :
    Set (S.fullA7SimultaneousCoefficientIndex H) :=
  Basis26.refineLeftBlockTransport
    (Basis26.isolateAndRefineRightBlockTransport (S.separateQDelta0Equiv H)
      (Basis26.fullFamilyBlockTransport (δ := S.qDelta0SplitIndex H)))
    block

/-- **Support law for the q-side `Δ₀` coordinate refinement.**  The refinement
is an arbitrary basis change inside a single variable family, so a block-supported
vector stays inside the full-family transport of the block. -/
theorem FinePartition.SevenBlockData.qDelta0CoordinateEquiv_support_subset
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (y : H.delta0 →₀ F2) (b : Set H.delta0) (hy : ↑y.support ⊆ b) :
    ↑(S.qDelta0CoordinateEquiv H y).support ⊆
      Basis26.fullFamilyBlockTransport (δ := S.qDelta0SplitIndex H) b :=
  Basis26.fullFamilyBlockTransport_support_subset _ y b hy

/-- **Support law for the isolated remainder refinement.** -/
theorem FinePartition.SevenBlockData.a7SimultaneousRestCoordinateEquiv_support_subset
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : S.a7CoefficientRestIndex H →₀ F2)
    (block : Set (S.a7CoefficientRestIndex H))
    (hx : ↑x.support ⊆ block) :
    ↑(S.a7SimultaneousRestCoordinateEquiv H x).support ⊆
      Basis26.isolateAndRefineRightBlockTransport (S.separateQDelta0Equiv H)
        (Basis26.fullFamilyBlockTransport (δ := S.qDelta0SplitIndex H)) block :=
  Basis26.isolateAndRefineRightFinsuppEquiv_support_subset _ _ _
    (fun y b hy => S.qDelta0CoordinateEquiv_support_subset H y b hy) x block hx

/-- **The fifth-factor family-preservation law, before the kernel extension.** -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_support_subset
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : S.fullA7CoefficientIndex H →₀ F2)
    (block : Set (S.fullA7CoefficientIndex H))
    (hx : ↑x.support ⊆ block) :
    ↑(S.fullA7SimultaneousCoordinateEquiv H x).support ⊆
      S.qDelta0BlockTransport H block :=
  Basis26.refineLeftFinsuppEquiv_support_subset _ _
    (fun y b hy => S.a7SimultaneousRestCoordinateEquiv_support_subset H y b hy)
    x block hx

/--
**The fifth-factor family-preservation law (Section 5.5 of the paper, simultaneous
q-side `Δ₀` reading).**

`FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv` maps a
block-supported coefficient vector to a vector supported on the transported
block, for an arbitrary block.  This is the fifth and last factor of
`fullBasis26SimultaneousOriginalCoordinateEquiv`; the other four are covered by
`FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_support_subset`,
the `changeCoreBases` block-diagonality,
`FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_support_subset` and
`FinePartition.A11.AmbientShear.fineA11AmbientShear_support_subset`.

The transported block moves coefficient mass only within the q-side `Δ₀`
family; every other coordinate is a pure renaming (or literally unchanged, on
the two kernel blocks and on the four sheared branches).  So the factor is
family preserving.
-/
theorem FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv_support_subset
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x :
      (((S.fullA7CoefficientIndex H ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2))
    (block :
      Set (((S.fullA7CoefficientIndex H ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))))
    (hx : ↑x.support ⊆ block) :
    ↑(S.fullA7SimultaneousOriginalRefinementEquiv A H x).support ⊆
      twoKernelBlockTransport (S.qDelta0BlockTransport H) block := by
  rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
  exact extendFinsuppLinearEquivByTwoKernelBlocks_support_subset _ _
    (fun y b hy => S.fullA7SimultaneousCoordinateEquiv_support_subset H y b hy)
    x block hx

/-- The fifth factor in composable `SupportTransport` form. -/
theorem
    FinePartition.SevenBlockData.supportTransport_fullA7SimultaneousOriginalRefinementEquiv
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.SupportTransport (S.fullA7SimultaneousOriginalRefinementEquiv A H)
      (twoKernelBlockTransport (S.qDelta0BlockTransport H)) :=
  fun x block hx =>
    S.fullA7SimultaneousOriginalRefinementEquiv_support_subset H x block hx

end Concrete

end Grassmann.Pseudorandom
