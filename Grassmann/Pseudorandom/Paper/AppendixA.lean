import Grassmann.Pseudorandom.FinePartition.Matched.Basis
import Grassmann.Pseudorandom.AppendixA.A1
import Grassmann.Pseudorandom.AppendixA.A2.SevenBlockFamilyA1Only
import Grassmann.Pseudorandom.FinePartition.NormalForm
import Grassmann.Pseudorandom.FinePartition.Descent.TailShear
import Grassmann.Pseudorandom.AppendixA.Inequalities
import Grassmann.Pseudorandom.AppendixA.A4

/-!
# Appendix A of TR18-006: auxiliary lemmas

This file collects theorem-numbered restatements of the Appendix A auxiliary lemmas of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006): A.1 (matched/product-subspace bases), A.2 (the seven-block three-way basis), A.3 (the
iterated `P ⊕ Q` fine partition, together with a consequence for the family `A₉ = B₂ ∪ … ∪ B_m`
of basis (19), `B_s = {q_j + σ(p_{Δ[s+1:m]})}`, used by the Section 5 assembly), A.4 (repeated
Cauchy-Schwarz), and A.5 (the conditional-product/maximum bound).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module
open scoped BigOperators

universe u v w x y u₁ v₁ w₁

/--
TR18-006 Appendix Lemma A.1, product-subspace split.

Every product submodule `C ≤ A₁ × B₁` admits an internal mixed complement `M`
to its pure coordinate part: `M` is disjoint from both coordinate axes, and
either projection of `M` gives the paper's displayed pure-left/pure-right/
mixed-graph basis of `C` (the `a₁,…,a_p,a₁',…,a_r'` and
`b₁,…,b_q,b₁',…,b_r'` families and the basis
`(a₁,…,a_p,b₁,…,b_q,a₁'+b₁',…,a_r'+b_r')` for `C`).
-/
theorem Paper.AppendixA.lemmaA1_exists_mixedComplement
    {K : Type u₁} {A₁ : Type v₁} {B₁ : Type w₁}
    [DivisionRing K] [AddCommGroup A₁] [AddCommGroup B₁]
    [Module K A₁] [Module K B₁]
    (C : Submodule K (A₁ × B₁)) :
    ∃ M : Submodule K (A₁ × B₁),
      M ≤ C ∧
        Disjoint (productPurePart C) M ∧
        productPurePart C ⊔ M = C ∧
        Disjoint M (LinearMap.range (LinearMap.inl K A₁ B₁)) ∧
        Disjoint M (LinearMap.range (LinearMap.inr K A₁ B₁)) ∧
        (∀ {ι κ τ : Type*}
          (_ : Basis ι K (productPureLeftCoord C))
          (_ : Basis κ K (productPureRightCoord C))
          (_ : Basis τ K (productFstRange M)),
          Nonempty (Basis ((ι ⊕ κ) ⊕ τ) K C)) ∧
        (∀ {ι κ τ : Type*}
          (_ : Basis ι K (productPureLeftCoord C))
          (_ : Basis κ K (productPureRightCoord C))
          (_ : Basis τ K (productSndRange M)),
          Nonempty (Basis ((ι ⊕ κ) ⊕ τ) K C)) :=
  AppendixA1.exists_mixedComplement C

/--
TR18-006 Appendix Lemma A.1, "moreover" part: if `C` projects onto both
coordinates, the pure-left plus mixed-first-coordinate vectors form a basis
of `A₁` and the pure-right plus the same mixed block form a basis of `B₁`
(the case `A ⊆ B ⊕ C`, `B ⊆ A ⊕ C` of the paper statement).
-/
theorem Paper.AppendixA.lemmaA1_mixedComplement_topProjections
    {K : Type u₁} {A₁ : Type v₁} {B₁ : Type w₁}
    [DivisionRing K] [AddCommGroup A₁] [AddCommGroup B₁]
    [Module K A₁] [Module K B₁]
    (C : Submodule K (A₁ × B₁))
    (hfst : productFstRange C = ⊤)
    (hsnd : productSndRange C = ⊤) :
    ∃ M : Submodule K (A₁ × B₁),
      M ≤ C ∧
        Disjoint (productPurePart C) M ∧
        productPurePart C ⊔ M = C ∧
        Disjoint M (LinearMap.range (LinearMap.inl K A₁ B₁)) ∧
        Disjoint M (LinearMap.range (LinearMap.inr K A₁ B₁)) ∧
        (∀ {ι κ τ : Type*}
          (_ : Basis ι K (productPureLeftCoord C))
          (_ : Basis κ K (productPureRightCoord C))
          (_ : Basis τ K (productFstRange M)),
          Nonempty (Basis (ι ⊕ τ) K A₁) ∧ Nonempty (Basis (κ ⊕ τ) K B₁)) :=
  AppendixA1.mixedComplement_topProjections C hfst hsnd

/--
TR18-006 Appendix Lemma A.2: if `A₀, Y₀, Z₀` are independent spaces and
`W ⊆ A₀ ⊕ Y₀ ⊕ Z₀`, there is a basis for `W` of the displayed seven-block
form `∪ₛ₌₁⁷ Aₛ`, with the `a`-, `y`-, and `z`-variables of the basis each
linearly independent in `A₀`, `Y₀`, `Z₀` respectively, and the `σ₄` forms
landing in the span of `{yⱼ ∣ j ∈ Φ₁ ∪ Φ₅}`.
-/
theorem Paper.AppendixA.lemmaA2_exists_fin_sevenBlockFamily
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K]
    [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct A₀ Y₀ Z₀)) [Module.Finite K ↥W] :
    ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ,
      ∃ (a₁ : Fin n₁ → A₀) (y₁ : Fin n₁ → Y₀) (z₁ : Fin n₁ → Z₀),
      ∃ (a₂ : Fin n₂ → A₀) (y₂ : Fin n₂ → Y₀),
      ∃ (a₃ : Fin n₃ → A₀) (z₃ : Fin n₃ → Z₀),
      ∃ (a₄ : Fin n₄ → A₀) (σ₄ : Fin n₄ → Y₀),
      ∃ (y₅ : Fin n₅ → Y₀) (z₅ : Fin n₅ → Z₀),
      ∃ (y₆ : Fin n₆ → Y₀) (z₇ : Fin n₇ → Z₀),
        LinearIndependent K (AppendixA2.aFamily a₁ a₂ a₃ a₄) ∧
          LinearIndependent K (AppendixA2.yFamily y₁ y₂ y₅ y₆) ∧
            LinearIndependent K (AppendixA2.zFamily z₁ z₃ z₅ z₇) ∧
              (∀ i,
                σ₄ i ∈ Submodule.span K (Set.range (Sum.elim y₁ y₅))) ∧
                Submodule.span K
                    (Set.range
                      (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃
                        a₄ σ₄ y₅ z₅ y₆ z₇)) =
                  W :=
  AppendixA2.exists_fin_sevenBlockFamily W

/--
TR18-006 Appendix Lemma A.3, the full iterated `P ⊕ Q` normal form.

For independent spaces `P, Q` of equal dimension and `W ⊆ P ⊕ Q`, there is a
linearly-ordered basis index `ι` for `W` together with a boolean role tag
(`P`-fresh vs. `Q`-fresh) such that: each `P`-fresh vector has the displayed
graph shape `pᵢ + σ(q)` with the correction landing in `W_Q`, and each
`Q`-fresh vector has the paper's *triangular* shape `qⱼ + σ(p_{Δ_{[k+1:m]}})`
— its `P`-correction is supported on the fresh `P`-coordinates of
strictly-`≺`-later basis vectors. The linear order realizes the paper's
finite `Δ₀ ∪ Δ₁ ∪ … ∪ Δ_m ∪ Ω₁ ∪ Ω₂` block enumeration; the `P`-fresh block is
placed strictly before the pure-`Q` residual (`C₂`, whose vectors have
`σ = 0` and satisfy the triangular constraint vacuously).
-/
theorem Paper.AppendixA.lemmaA3_exists_triangularNormalForm
    {K : Type u} {P : Type v} {Q : Type w}
    [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
    [Module K P] [Module K Q]
    [FiniteDimensional K (P × Q)] (W : Submodule K (P × Q)) :
    ∃ (ι : Type (max v w)) (_ : LinearOrder ι) (B : Module.Basis ι K W)
      (role : ι → Bool)
      (pfresh : ι → P) (qfresh : ι → Q),
      (∀ i, role i = true → (B i : P × Q).1 = pfresh i) ∧
      (∀ i, role i = false → (B i : P × Q).2 = qfresh i) ∧
      (∀ i, role i = true →
        (B i : P × Q).2 ∈ W.map (LinearMap.snd K P Q)) ∧
      (∀ i, role i = false →
        (B i : P × Q).1 ∈
          Submodule.span K {p | ∃ j, i < j ∧ role j = true ∧ p = pfresh j}) :=
  FinePartition.exists_triangularNormalForm W

/--
TR18-006 Appendix Lemma A.3, the tail-shear consequence of the `A₉` blocks.

Once the `A₈` coefficients of a `Δ`/`Ω`-triangular basis vanish, the
`P`-tail coordinates are exactly a fixed linear image (`deltaTailShear`) of
the `Q`-tail coordinates — the `B₂,…,B_m` blocks (`A₉`) determine the whole
tail, not merely force it to zero.
-/
theorem Paper.AppendixA.lemmaA3_pDeltaTail_eq_shear_qDeltaTail_of_a8Coeff_eq_zero
    {K : Type u} {P : Type v} {Q : Type w}
    [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
    [Module K P] [Module K Q]
    [FiniteDimensional K (P × Q)]
    {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : FinePartition.TriangularPartition (K := K) hPQ W)
    (hsupport : FinePartition.a10QSupported H) (x : W)
    (hA8 : ∀ i : H.delta1,
      H.wBasis.repr x (Sum.inl (Sum.inl (Sum.inl i))) = 0) :
    (fun j : H.deltaTail =>
      H.pBasis.repr x.1.1 (FinePartition.tailOmegaPIndex H (Sum.inl j))) =
      FinePartition.deltaTailShear H (fun j : H.deltaTail =>
        H.qBasis.repr x.1.2 (FinePartition.deltaTailQIndex H j)) :=
  FinePartition.pDeltaTail_eq_shear_qDeltaTail_of_a8Coeff_eq_zero H hsupport x hA8

/--
TR18-006 Appendix Lemma A.4, general repeated Cauchy-Schwarz.

Let `X₁,…,Xₙ` be uniform independent variables, `Xᵣ` ranging over `X r`, and
let `λ₁,…,λ_m` be real-valued functions, `λ i` being a function of the tuple
`(Y i 1, …, Y i (s i))` of variables it reads.  Assume, as in the paper, that
in the collection `{Y i j}` every variable `Xᵣ` appears exactly twice, as
`Y i' j'` and `Y i'' j''` with `i' ≠ i''`; that is the content of `hcover`.
Then

`E[∏ᵢ |λᵢ(Yᵢ₁,…,Y_{i sᵢ})|] ≤ ∏ᵢ √(E[λᵢ²(Yᵢ₁,…,Y_{i sᵢ})])`.

The paper proves this by induction on `n`, peeling off one variable at a time
with a Cauchy-Schwarz over that variable; that induction is
`AppendixA4.avg_prod_abs_le_prod_sqrt_avg_sq`, carried there over the finite
set of variables that are still shared.  The identification of the paper's
right-hand factor `E_{Yᵢ₁,…,Y_{i sᵢ}}[λᵢ²]` -- an expectation over the tuple
of variables `λ i` reads -- with the second moment of `λ i` over all of
`X₁,…,Xₙ` is `AppendixA4.avg_comp_restrict`; it uses that the
exactly-two-occurrences hypothesis forces `j ↦ Y i j` to be injective.
-/
theorem Paper.AppendixA.lemmaA4_avg_prod_abs_le_prod_sqrt_avg_sq
    {n m : ℕ} {X : Fin n → Type*} [∀ r, Fintype (X r)] [∀ r, Nonempty (X r)]
    {s : Fin m → ℕ} (Y : ∀ i, Fin (s i) → Fin n)
    (hcover : ∀ r : Fin n, ∃ p q : Σ i : Fin m, Fin (s i),
      p.1 ≠ q.1 ∧ Y p.1 p.2 = r ∧ Y q.1 q.2 = r ∧
        ∀ z : Σ i : Fin m, Fin (s i), Y z.1 z.2 = r → z = p ∨ z = q)
    (lam : ∀ i, (∀ j : Fin (s i), X (Y i j)) → ℝ) :
    Probability.avg (fun x : ∀ r, X r =>
        ∏ i : Fin m, |lam i (fun j => x (Y i j))|) ≤
      ∏ i : Fin m,
        √(Probability.avg (fun y : ∀ j : Fin (s i), X (Y i j) => (lam i y) ^ 2)) := by
  classical
  choose P Q hPQ hYP hYQ hall using hcover
  have hinj : ∀ i : Fin m, Function.Injective (Y i) := by
    intro i j j' hjj'
    have h1 := hall (Y i j) ⟨i, j⟩ rfl
    have h2 := hall (Y i j) ⟨i, j'⟩ hjj'.symm
    have hne := hPQ (Y i j)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hsig : (⟨i, j⟩ : Σ i : Fin m, Fin (s i)) = ⟨i, j'⟩ := h1.trans h2.symm
      simpa using hsig
    · have hp : i = (P (Y i j)).1 := congrArg Sigma.fst h1
      have hq : i = (Q (Y i j)).1 := congrArg Sigma.fst h2
      exact absurd (hp.symm.trans hq) hne
    · have hq : i = (Q (Y i j)).1 := congrArg Sigma.fst h1
      have hp : i = (P (Y i j)).1 := congrArg Sigma.fst h2
      exact absurd (hp.symm.trans hq) hne
    · have hsig : (⟨i, j⟩ : Σ i : Fin m, Fin (s i)) = ⟨i, j'⟩ := h1.trans h2.symm
      simpa using hsig
  set e : Fin n → Fin m × Fin m := fun r => ((P r).1, (Q r).1) with he
  set Lam : Fin m → (∀ r : Fin n, X r) → ℝ :=
    fun i x => lam i (fun j => x (Y i j)) with hLam
  have hnee : ∀ r : Fin n, (e r).1 ≠ (e r).2 := fun r => hPQ r
  have hdep : ∀ (i : Fin m) (x y : ∀ r : Fin n, X r),
      (∀ r : Fin n, ((e r).1 = i ∨ (e r).2 = i) → x r = y r) →
      Lam i x = Lam i y := by
    intro i x y h
    have hres : (fun j => x (Y i j)) = fun j => y (Y i j) := by
      funext j
      refine h (Y i j) ?_
      rcases hall (Y i j) ⟨i, j⟩ rfl with h1 | h1
      · exact Or.inl (congrArg Sigma.fst h1).symm
      · exact Or.inr (congrArg Sigma.fst h1).symm
    simp only [hLam, hres]
  have key := AppendixA4.avg_prod_abs_le_prod_sqrt_avg_sq (X := X) e Lam hnee hdep
  refine key.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
  exact congrArg Real.sqrt
    (AppendixA4.avg_comp_restrict (Y i) (hinj i) (fun y => (lam i y) ^ 2))

/--
TR18-006 Lemma A.4, three-factor instance (`m = 3`, the triangular pairing
`W–P`, `W–Q`, `P–Q` used by the three-wise correlation bound).

Proved here by specializing the general Lemma A.4 induction (see
`AppendixA4.triangle_abs_avg_mul_le_sqrt_avgs`), which doubles as the check
that the general statement covers the triangular pairing as well as the
four-cycle one.
-/
theorem Paper.AppendixA.lemmaA4_triple_abs_avg_mul_le_sqrt_avgs
    {W P Q : Type*}
    [Fintype W] [Fintype P] [Fintype Q] [Nonempty W] [Nonempty P] [Nonempty Q]
    (a : W → P → ℝ) (b : W → Q → ℝ) (c : P → Q → ℝ) :
    |Probability.avg (fun x : W × P × Q => a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2)| ≤
      √(Probability.avg (fun x : W × P => (a x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : W × Q => (b x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : P × Q => (c x.1 x.2) ^ 2)) :=
  AppendixA4.triangle_abs_avg_mul_le_sqrt_avgs a b c

/--
TR18-006 Lemma A.4, four-factor cyclic instance (`m = 4`, the `A–B–C–D–A`
pairing used by the four-wise correlation bound of Sections 6 and 7).

This is proved here by specializing the general Lemma A.4 induction (see
`AppendixA4.fourCycle_abs_avg_mul_le_sqrt_avgs`), which doubles as the check
that the general statement covers the concrete four-cycle estimate
`four_cycle_abs_avg_mul_le_sqrt_avgs` used in Sections 6 and 7.
-/
theorem Paper.AppendixA.lemmaA4_four_cycle_abs_avg_mul_le_sqrt_avgs
    {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (fAB : A → B → ℝ) (fBC : B → C → ℝ) (fCD : C → D → ℝ) (fDA : D → A → ℝ) :
    |Probability.avg (fun x : A × B × C × D =>
      fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
        fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1)| ≤
      √(Probability.avg (fun x : A × B => (fAB x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : B × C => (fBC x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : C × D => (fCD x.1 x.2) ^ 2)) *
            √(Probability.avg (fun x : D × A => (fDA x.1 x.2) ^ 2)) :=
  AppendixA4.fourCycle_abs_avg_mul_le_sqrt_avgs fAB fBC fCD fDA

/--
TR18-006 Appendix Lemma A.5: if `x ∈ {0,1}ᵏ` is uniform and `A ∪ B` covers
all coordinates, and `ψ ≥ 0` is a function of `x_B` while `λ` is any function
of `x_A`, then `E[λ(x_A) ψ(x_B)] ≤ (max_{x_{A∩B}} E_{x_{A∖B}}[λ(x_A)]) · E[ψ(x_B)]`.

The finite-product-coordinate specialization splits the ambient input as
`Shared × Left × Right` (so `A = Left ⊔ Shared`, `B = Shared ⊔ Right`,
`A ∩ B = Shared`, `A ∖ B = Left`) and bounds the shared product average by the
largest left-fiber average times the right average. (This Lean version needs
only the right factor `ψ` to be nonnegative, which is enough to derive the
paper's statement.)
-/
theorem Paper.AppendixA.lemmaA5_sharedProduct_avg_le_maxFiberAvg_mul_avg
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r) :
    Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2) ≤
      ((Finset.univ : Finset Shared).image
          (fun s => Probability.avg (fun l : Left => lam l s))).max'
        (by
          obtain ⟨s⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l : Left => lam l s), by simp⟩) *
        Probability.avg (fun x : Shared × Right => psi x.1 x.2) :=
  Appendix.sharedProduct_avg_le_maxFiberAvg_mul_avg lam psi hpsi_nonneg

end Grassmann.Pseudorandom
