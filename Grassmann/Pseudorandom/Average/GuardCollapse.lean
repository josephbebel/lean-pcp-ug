import Grassmann.Pseudorandom.Average.Bookkeeping

/-!
# Indicator-guard collapse lemmas for finite sums

Salvaged from the retired `TR18-006` Lemma 7.2 identity-(J) chain
(`Lemma72/{TermOnePointMaps, JointShearedPartialFourierSquares,
FoliationFrontier, SemanticPairShift, Step3StaticKernelBridge,
FrequencyDisintegration}.lean`, deleted as broken/orphaned archaeology — see
`COMPLETION.md`'s "Retired / refuted" section).  That chain's own bespoke
`data : Basis26.NormalForm A`-parametrized machinery is NOT salvaged (it is
transport-only plumbing specific to the abandoned two-row refoliation route),
but these particular declarations are fully generic exact reindexing facts —
collapsing a `Finset.sum` weighted by an equality-guard `ite` indicator onto
the guard's matching term(s) — with no dependence on any Lemma 7.2 carrier.
They compiled cleanly in their original home and have independent reuse
value, so they are moved here verbatim (via `sed`) rather than deleted along
with the broken chain.
-/

namespace Grassmann.Pseudorandom

/-- Two independent raw-static/raw-live equality guards combine into one
equal-target-frequency guard (function extensionality over `Sum`). Pure
bookkeeping, reused twice (once per M1/M3 pair) by Lemma 4's collapse of the
`p12`/`p34` sums. -/
theorem ite_comp_inl_and_ite_comp_inr_eq_ite_eq_sumElim
    {S L V : Type*} [Fintype S] [Fintype L] [DecidableEq V]
    [DecidableEq (S → V)] [DecidableEq (L → V)] [DecidableEq (S ⊕ L → V)]
    (freq : S ⊕ L → V) (X : S → V) (Y : L → V) :
    (if X = freq ∘ Sum.inl then (1 : ℝ) else 0) *
        (if Y = freq ∘ Sum.inr then (1 : ℝ) else 0) =
      (if Sum.elim X Y = freq then (1 : ℝ) else 0) := by
  by_cases h1 : X = freq ∘ Sum.inl
  · by_cases h2 : Y = freq ∘ Sum.inr
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left, one_mul]
      funext z
      cases z with
      | inl a => exact congrFun h1 a
      | inr b => exact congrFun h2 b
    · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right]
      intro heq
      apply h2
      funext b
      have := congrFun heq (Sum.inr b)
      simpa using this
  · rw [ite_eq_right h1, zero_mul, ite_eq_right]
    intro heq
    apply h1
    funext a
    have := congrFun heq (Sum.inl a)
    simpa using this

/-- Collapse a product-type sum against two independent equality guards to
the single matching term. Pure bookkeeping, reused twice by Lemma 4 (once for
the M1 pair `p12`, once for the M3 pair `p34`). -/
theorem sum_prod_ite_eq_ite_eq_mul
    {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (a : S) (b : T) (f : S → T → ℝ) :
    (∑ p : S × T,
      (if a = p.1 then (1 : ℝ) else 0) * (if b = p.2 then (1 : ℝ) else 0) *
        f p.1 p.2) =
      f a b := by
  classical
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a
    (fun x _ hx => by
      apply Finset.sum_eq_zero
      intro y _
      rw [ite_eq_right (Ne.symm hx)]; ring)
    (fun h => absurd (Finset.mem_univ a) h)]
  rw [Finset.sum_eq_single b
    (fun y _ hy => by rw [ite_eq_left rfl, ite_eq_right (Ne.symm hy)]; ring)
    (fun h => absurd (Finset.mem_univ b) h)]
  rw [ite_eq_left rfl, ite_eq_left rfl]
  ring

/-- One half of Lemma 4's Fubini collapse. A product-type frequency sum whose
weight is a double source sum carrying one equality guard per component
collapses onto the two source variables, evaluating the remaining factor at
the transported pair `(g x, g y)`. Proof: distribute the trailing factor,
move the `p`-sum innermost (`Finset.sum_comm`), and apply
`sum_prod_ite_eq_ite_eq_mul`. -/
theorem sum_pairGuards_mul_collapse
    {S P : Type*} [Fintype S] [Fintype P] [DecidableEq P]
    (c : S → ℝ) (g : S → P) (φ : (P × P) → ℝ) :
    (∑ p : P × P,
      (∑ x : S, ∑ y : S,
        c x * c y *
          ((if g x = p.1 then (1 : ℝ) else 0) *
            (if g y = p.2 then (1 : ℝ) else 0))) * φ p)
      = ∑ y : S, ∑ x : S, c x * c y * φ (g x, g y) := by
  classical
  have h1 : ∀ p : P × P,
      (∑ x : S, ∑ y : S,
        c x * c y *
          ((if g x = p.1 then (1 : ℝ) else 0) *
            (if g y = p.2 then (1 : ℝ) else 0))) * φ p
      = ∑ x : S, ∑ y : S,
          (if g x = p.1 then (1 : ℝ) else 0) * (if g y = p.2 then (1 : ℝ) else 0) *
            (c x * c y * φ p) := by
    intro p
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  have h2 : ∀ x : S,
      (∑ p : P × P, ∑ y : S,
        (if g x = p.1 then (1 : ℝ) else 0) * (if g y = p.2 then (1 : ℝ) else 0) *
          (c x * c y * φ p))
      = ∑ y : S, c x * c y * φ (g x, g y) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    exact sum_prod_ite_eq_ite_eq_mul (g x) (g y) (fun a b => c x * c y * φ (a, b))
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [h2]
  exact Finset.sum_comm

/-- **Lemma 4's two-fold Fubini collapse.** Both product-type frequency sums
`p12`, `p34` collapse simultaneously onto the four original source variables.
Proof: swap the two outer sums so that `p12` is innermost, collapse it by
`sum_pairGuards_mul_collapse` (leaving the `p34` weight as an inert factor),
then collapse `p34` by the same lemma. No reordering of the four resulting
source sums is needed: this order of collapse produces exactly the outer-to-
inner nesting `ω4, ω3, ω2, ω1`. -/
theorem sum_pairPairGuards_mul_collapse
    {S P : Type*} [Fintype S] [Fintype P] [DecidableEq P]
    (c : S → ℝ) (g h : S → P) (ind : (P × P) → (P × P) → ℝ) :
    (∑ p12 : P × P, ∑ p34 : P × P,
      (∑ x : S, ∑ y : S,
          c x * c y *
            ((if g x = p12.1 then (1 : ℝ) else 0) *
              (if g y = p12.2 then (1 : ℝ) else 0))) *
        (∑ z : S, ∑ w : S,
          c z * c w *
            ((if h z = p34.1 then (1 : ℝ) else 0) *
              (if h w = p34.2 then (1 : ℝ) else 0))) *
        ind p12 p34)
      =
    ∑ w : S, ∑ z : S, ∑ y : S, ∑ x : S,
      c x * c y * c z * c w * ind (g x, g y) (h z, h w) := by
  classical
  rw [Finset.sum_comm]
  have step1 : ∀ p34 : P × P,
      (∑ p12 : P × P,
        (∑ x : S, ∑ y : S,
            c x * c y *
              ((if g x = p12.1 then (1 : ℝ) else 0) *
                (if g y = p12.2 then (1 : ℝ) else 0))) *
          (∑ z : S, ∑ w : S,
            c z * c w *
              ((if h z = p34.1 then (1 : ℝ) else 0) *
                (if h w = p34.2 then (1 : ℝ) else 0))) *
          ind p12 p34)
      =
        (∑ z : S, ∑ w : S,
          c z * c w *
            ((if h z = p34.1 then (1 : ℝ) else 0) *
              (if h w = p34.2 then (1 : ℝ) else 0))) *
          (∑ y : S, ∑ x : S, c x * c y * ind (g x, g y) p34) := by
    intro p34
    rw [Finset.sum_congr rfl (fun p12 _ => mul_assoc
      (∑ x : S, ∑ y : S,
        c x * c y *
          ((if g x = p12.1 then (1 : ℝ) else 0) *
            (if g y = p12.2 then (1 : ℝ) else 0)))
      (∑ z : S, ∑ w : S,
        c z * c w *
          ((if h z = p34.1 then (1 : ℝ) else 0) *
            (if h w = p34.2 then (1 : ℝ) else 0)))
      (ind p12 p34))]
    rw [sum_pairGuards_mul_collapse c g
      (fun p12 : P × P =>
        (∑ z : S, ∑ w : S,
          c z * c w *
            ((if h z = p34.1 then (1 : ℝ) else 0) *
              (if h w = p34.2 then (1 : ℝ) else 0))) * ind p12 p34)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  simp_rw [step1]
  rw [sum_pairGuards_mul_collapse c h
    (fun p34 : P × P => ∑ y : S, ∑ x : S, c x * c y * ind (g x, g y) p34)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

end Grassmann.Pseudorandom
