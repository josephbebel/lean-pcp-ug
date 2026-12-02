import Hardness.BhangaleKhot.Main
import Hardness.BhangaleKhot.AKS.IndependentSet
import Hardness.BhangaleKhot.GMR.MaxAcyclic
import Hardness.BhangaleKhot.GMR.Theorem14
import Hardness.BhangaleKhot.AM.PairwiseIndependent
import Hardness.BhangaleKhot.AM.Soundness
import Hardness.BhangaleKhot.AKS.Soundness

/-!
# Bhangale–Khot: end-to-end applications

Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half* (ToC v018a005), Theorems 4.1, 1.4
and 1.5 composed with Theorem 1.2 (`mainTheorem_ug`).  Each corollary starts from a regular
`3`-Lin instance, runs the explicit split Unique Game `splitUG` and then the application's
reduction (the Austrin–Khot–Safra (AKS) graph, the Guruswami–Manokaran–Raghavendra (GMR)
digraph, the Austrin–Mossel (AM) CSP), and transfers the `3`-Lin gap:

* `independentSet_hardness` — with the AKS soundness lemma proved as
  `IndependentSet.aksSoundness_holds`: YES ⇒ an independent set of weight `≥ (1/2 - δ) p`;
  NO ⇒ `(β, Γ_ρ(β) - ε)`-density for every `β ∈ [0,1]`.
* `mas_hardness` — with GMR gadget existence and soundness proved as `GMR.gmrGadgetExists`
  and `GMR.gmrSoundness`: YES ⇒ `Val ≥ 3/4 - ε'`; NO ⇒ `Val ≤ 1/2 + ε'`.
* `pairwise_hardness` — with AM soundness proved as `AMSoundness.amSoundness_holds`:
  YES ⇒ a folded assignment of value `≥ 1/2 - δ - ε`; NO ⇒ every folded assignment has value
  `≤ |P⁻¹(1)|/q^k + η`.

As in `mainTheorem_ug`, the `3`-Lin instances are restricted to `NonDegenerate k`.
-/

noncomputable section

namespace Hardness.BhangaleKhot

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin UniqueGames.ConstantRegime Module

open scoped BigOperators

section Finiteness

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Finite E]
variable {inst : ThreeLin ι E} {ell k : ℕ} [Finite (Space ι)]

instance instFiniteSplitVertex {hthin : inst.PairwiseThin} :
    Finite (SplitVertex hthin k ell) := by
  unfold SplitVertex
  infer_instance

/-- The split vertex set is finite; the AKS and Austrin–Mossel reductions sum over it. -/
instance instFintypeSplitVertex {hthin : inst.PairwiseThin} :
    Fintype (SplitVertex hthin k ell) :=
  Fintype.ofFinite _

end Finiteness

/-- **Theorem 4.1 composed with Theorem 1.2** (Independent Set, AKS reduction).  For
`p ∈ [0, 1/2]` and `ε > 0` (AKS soundness, Lemma 4.4, proved as
`IndependentSet.aksSoundness_holds`), there are parameters such that for every non-degenerate
regular `3`-Lin instance `I`, the AKS graph `H` of the split Unique Game
* (YES) has an independent set of weight `≥ (1/2 - δ) p`;
* (NO) is `(β, Γ_ρ(β) - ε)`-dense for every `β ∈ [0, 1]`, `ρ = -p/(1-p)` (`Γ = aksGamma`). -/
theorem independentSet_hardness {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {ε : ℝ}
    (hε : 0 < ε) (s : ℝ) (hs1 : s < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 - s ∧
      ∃ (ell k : ℕ) (β : ℝ) (hβ : 0 < β ∧ β ≤ 1) (hell : ell ≤ k) (hlk : ell + 2 < k)
        (hell1 : 1 ≤ ell),
        ∀ (I : BundledThreeLin) (hnd : NonDegenerate k I),
          (Gap3LinYes ε₀ I →
            ∃ S : Finset (SplitVertex I.regular.thin k ell × (Fin (2 ^ (ell - 1)) → Bool)),
              (IndependentSet.aksGraph
                (splitUG I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1) h0 h1).IsIndependent S ∧
              (1 / 2 - δ) * p ≤ (IndependentSet.aksGraph
                (splitUG I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1) h0 h1).vertexWeight S) ∧
          (Gap3LinNo s I → ∀ β' : ℝ, 0 ≤ β' → β' ≤ 1 →
            (IndependentSet.aksGraph
              (splitUG I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1) h0 h1).IsDense β'
              (IndependentSet.aksGamma p β' - ε)) := by
  obtain ⟨δ, hδ, happ⟩ :=
    IndependentSet.theorem_4_1 h0 h1 (IndependentSet.aksSoundness_holds h0 h1 hε)
  obtain ⟨ε₀, hε₀, hgap, ell, k, β, hβ, hell, hlk, hell1, -, h⟩ := mainTheorem_ug s hs1 δ hδ
  refine ⟨δ, hδ, ε₀, hε₀, hgap, ell, k, β, hβ, hell, hlk, hell1, fun I hnd => ⟨?_, ?_⟩⟩
  · intro hy
    obtain ⟨c, hc⟩ := (h I hnd).1 hy
    exact (happ _ _ _ _ _).1 c _ hc
  · intro hno
    exact (happ _ _ _ _ _).2 ((h I hnd).2 hno)

/-- **Theorem 1.4 composed with Theorem 1.2** (Maximum Acyclic Subgraph, GMR reduction).
Using GMR gadget existence (Lemma 5.2, `GMR.gmrGadgetExists`) and soundness
(`GMR.gmrSoundness`), for every `ε' > 0` there are parameters such that for every
non-degenerate regular `3`-Lin instance `I`, the GMR digraph `𝒢` of the split Unique Game has
`Val(𝒢) ≥ 3/4 - ε'` on YES instances and `Val(𝒢) ≤ 1/2 + ε'` on NO instances. -/
theorem mas_hardness (s : ℝ) (hs1 : s < 1) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ (ε : Set.Icc (0 : ℝ) 1) (η : ℝ) (t m : ℕ) (g : MaxAcyclic.GMRGadget m η t) (ε₀ : ℝ),
      0 < ε₀ ∧ ε₀ < 1 - s ∧
      ∃ (ell k : ℕ) (β : ℝ) (hβ : 0 < β ∧ β ≤ 1) (hell : ell ≤ k) (hlk : ell + 2 < k)
        (hell1 : 1 ≤ ell),
        ∀ (I : BundledThreeLin) (hnd : NonDegenerate k I),
          (Gap3LinYes ε₀ I → 3 / 4 - ε' ≤ (MaxAcyclic.masGraph
            (splitUG I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1) g ε).masValue) ∧
          (Gap3LinNo s I → (MaxAcyclic.masGraph
            (splitUG I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1) g ε).masValue
              ≤ 1 / 2 + ε') := by
  obtain ⟨ε, η, t, m, g, δ, hδ, happ⟩ := MaxAcyclic.theorem_1_4_proved ε' hε'
  obtain ⟨ε₀, hε₀, hgap, ell, k, β, hβ, hell, hlk, hell1, -, h⟩ := mainTheorem_ug s hs1 δ hδ
  refine ⟨ε, η, t, m, g, ε₀, hε₀, hgap, ell, k, β, hβ, hell, hlk, hell1, fun I hnd => ⟨?_, ?_⟩⟩
  · intro hy
    exact (happ _ _ _ _ _).1 ((h I hnd).1 hy)
  · intro hno
    exact (happ _ _ _ _ _).2 ((h I hnd).2 hno)

/-- **Theorem 1.5 composed with Theorem 1.2** (predicates supporting a balanced pairwise
independent distribution, Austrin–Mossel reduction).  Using Austrin–Mossel soundness
(Lemma 6.2), for noise `0 < ε ≤ 1` and every `η > 0` there are parameters such that for every
non-degenerate regular `3`-Lin instance `I`, the Austrin–Mossel `P`-CSP of the split Unique Game
* (YES) has a folded assignment of value `≥ 1/2 - δ - ε`;
* (NO) has every folded assignment of value `≤ |P⁻¹(1)|/q^k + η`. -/
theorem pairwise_hardness {k q : ℕ} [NeZero q] {P : (Fin k → Fin q) → Bool}
    (D : PairwiseIndependent.PairwiseDist k q P) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (s : ℝ) (hs1 : s < 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 - s ∧
      ∃ (ell kk : ℕ) (β : ℝ) (hβ : 0 < β ∧ β ≤ 1) (hell : ell ≤ kk) (hlk : ell + 2 < kk)
        (hell1 : 1 ≤ ell),
        ∀ (I : BundledThreeLin) (hnd : NonDegenerate kk I),
          (Gap3LinYes ε₀ I →
            ∃ f : BVertex (Fin I.n) ell → (Fin (2 ^ (ell - 1)) → Fin q) → Fin q,
              PairwiseIndependent.IsFolded f ∧ 1 / 2 - δ - ε ≤ PairwiseIndependent.value
                (splitUG I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1) D ε f) ∧
          (Gap3LinNo s I →
            ∀ f : BVertex (Fin I.n) ell → (Fin (2 ^ (ell - 1)) → Fin q) → Fin q,
              PairwiseIndependent.IsFolded f →
                PairwiseIndependent.value
                  (splitUG I.regular.thin β hβ.1.le hβ.2 hnd.1 hell hlk hell1) D ε f
                ≤ ((Finset.univ.filter fun t => P t = true).card : ℝ) / (q : ℝ) ^ k + η) := by
  obtain ⟨δ, hδ, happ⟩ := PairwiseIndependent.theorem_1_5 D h0 h1 η hη
  obtain ⟨ε₀, hε₀, hgap, ell, kk, β, hβ, hell, hlk, hell1, -, h⟩ := mainTheorem_ug s hs1 δ hδ
  refine ⟨δ, hδ, ε₀, hε₀, hgap, ell, kk, β, hβ, hell, hlk, hell1, fun I hnd => ⟨?_, ?_⟩⟩
  · intro hy
    obtain ⟨c, hc⟩ := (h I hnd).1 hy
    obtain ⟨f, hf, -, hv⟩ := (happ _ _ _ _ _).1 c _ hc
    exact ⟨f, hf, hv (by linarith)⟩
  · intro hno
    exact (happ _ _ _ _ _).2 ((h I hnd).2 hno)

end Hardness.BhangaleKhot
