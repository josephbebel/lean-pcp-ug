import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Average.Bookkeeping

/-!
# Finite-sum / finite-average Fubini reindexing lemmas

Salvaged from the retired `TR18-006` Lemma 7.2 identity-(J) chain
(`Lemma72/{TermOnePointMaps, JointShearedPartialFourierSquares,
FoliationFrontier, SemanticPairShift, Step3StaticKernelBridge,
FrequencyDisintegration}.lean`, deleted as broken/orphaned archaeology — see
`COMPLETION.md`'s "Retired / refuted" section).  That chain's own bespoke
`data : Basis26.NormalForm A`-parametrized machinery is NOT salvaged (it is
transport-only plumbing specific to the abandoned two-row refoliation route),
but these particular declarations are fully generic exact Fubini/reindexing
facts for nested `Finset.sum`/`Probability.avg`, factoring separable products and
commuting sums past averages, with no dependence on any Lemma 7.2 carrier.
They compiled cleanly in their original home and have independent reuse
value, so they are moved here verbatim (via `sed`) rather than deleted along
with the broken chain. The companion indicator-guard collapse lemmas live in
`IndicatorGuardCollapse.lean`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

/-- Pulling a right scalar through a four-fold nested finite average. Pure
bookkeeping, reused twice by boundary B (once for each `∑ prefixFrequency`
character factor). -/
theorem avg4_mul_right
    {ι : Type*} [Fintype ι] (P : ι → ι → ι → ι → ℝ) (c : ℝ) :
    Probability.avg (fun l1 : ι => Probability.avg (fun l2 : ι => Probability.avg (fun l3 : ι =>
      Probability.avg (fun l4 : ι => P l1 l2 l3 l4)))) * c =
      Probability.avg (fun l1 : ι => Probability.avg (fun l2 : ι => Probability.avg (fun l3 : ι =>
        Probability.avg (fun l4 : ι => P l1 l2 l3 l4 * c)))) := by
  rw [← avg_mul_right]
  refine congrArg Probability.avg ?_
  funext l1
  rw [← avg_mul_right]
  refine congrArg Probability.avg ?_
  funext l2
  rw [← avg_mul_right]
  refine congrArg Probability.avg ?_
  funext l3
  rw [← avg_mul_right]

/-- Pull a trailing dual sum out of four nested finite sums.  Pure
bookkeeping (`Finset.mul_sum` once, then `Finset.sum_comm` four times). -/
theorem sum4_sum_swap_right {S Q : Type*} [Fintype S] [Fintype Q]
    (W : S → S → S → S → ℝ) (K : Q → S → S → S → S → ℝ) :
    (∑ fourth : S, ∑ third : S, ∑ second : S, ∑ first : S,
        W first second third fourth *
          ∑ q : Q, K q first second third fourth) =
      ∑ q : Q, ∑ fourth : S, ∑ third : S, ∑ second : S, ∑ first : S,
        W first second third fourth * K q first second third fourth := by
  classical
  calc
    (∑ fourth : S, ∑ third : S, ∑ second : S, ∑ first : S,
        W first second third fourth *
          ∑ q : Q, K q first second third fourth)
        = ∑ fourth : S, ∑ third : S, ∑ second : S, ∑ q : Q, ∑ first : S,
            W first second third fourth * K q first second third fourth := by
          refine Finset.sum_congr rfl (fun fourth _ => ?_)
          refine Finset.sum_congr rfl (fun third _ => ?_)
          refine Finset.sum_congr rfl (fun second _ => ?_)
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ fourth : S, ∑ third : S, ∑ q : Q, ∑ second : S, ∑ first : S,
          W first second third fourth * K q first second third fourth := by
          refine Finset.sum_congr rfl (fun fourth _ => ?_)
          refine Finset.sum_congr rfl (fun third _ => ?_)
          exact Finset.sum_comm
    _ = ∑ fourth : S, ∑ q : Q, ∑ third : S, ∑ second : S, ∑ first : S,
          W first second third fourth * K q first second third fourth := by
          refine Finset.sum_congr rfl (fun fourth _ => ?_)
          exact Finset.sum_comm
    _ = ∑ q : Q, ∑ fourth : S, ∑ third : S, ∑ second : S, ∑ first : S,
          W first second third fourth * K q first second third fourth :=
      Finset.sum_comm

/-- Factor four nested finite sums whose summand splits into an M1-pair part
and an M3-pair part into the product of the two corresponding product-type
pair sums.  Pure bookkeeping. -/
theorem sum4_pair_factor {S : Type*} [Fintype S]
    (a b : S → ℝ) (g h : S → S → ℝ) :
    (∑ fourth : S, ∑ third : S, ∑ second : S, ∑ first : S,
        a first * a second * b third * b fourth *
          (g first second * h third fourth)) =
      (∑ p : S × S, a p.1 * a p.2 * g p.1 p.2) *
        (∑ p : S × S, b p.1 * b p.2 * h p.1 p.2) := by
  classical
  have hinner : ∀ third fourth : S,
      (∑ second : S, ∑ first : S,
          a first * a second * b third * b fourth *
            (g first second * h third fourth)) =
        (∑ p : S × S, a p.1 * a p.2 * g p.1 p.2) *
          (b third * b fourth * h third fourth) := by
    intro third fourth
    calc
      (∑ second : S, ∑ first : S,
          a first * a second * b third * b fourth *
            (g first second * h third fourth))
          = ∑ second : S, ∑ first : S,
              a first * a second * g first second *
                (b third * b fourth * h third fourth) := by
            refine Finset.sum_congr rfl (fun second _ => ?_)
            exact Finset.sum_congr rfl (fun first _ => by ring)
      _ = ∑ first : S, ∑ second : S,
            a first * a second * g first second *
              (b third * b fourth * h third fourth) := Finset.sum_comm
      _ = (∑ first : S, ∑ second : S, a first * a second * g first second) *
            (b third * b fourth * h third fourth) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun first _ => ?_)
            rw [Finset.sum_mul]
      _ = (∑ p : S × S, a p.1 * a p.2 * g p.1 p.2) *
            (b third * b fourth * h third fourth) := by
            rw [Fintype.sum_prod_type]
  calc
    (∑ fourth : S, ∑ third : S, ∑ second : S, ∑ first : S,
        a first * a second * b third * b fourth *
          (g first second * h third fourth))
        = ∑ fourth : S, ∑ third : S,
            (∑ p : S × S, a p.1 * a p.2 * g p.1 p.2) *
              (b third * b fourth * h third fourth) := by
          refine Finset.sum_congr rfl (fun fourth _ => ?_)
          exact Finset.sum_congr rfl (fun third _ => hinner third fourth)
    _ = (∑ p : S × S, a p.1 * a p.2 * g p.1 p.2) *
          ∑ fourth : S, ∑ third : S, b third * b fourth * h third fourth := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun fourth _ => ?_)
          rw [Finset.mul_sum]
    _ = (∑ p : S × S, a p.1 * a p.2 * g p.1 p.2) *
          ∑ p : S × S, b p.1 * b p.2 * h p.1 p.2 := by
          congr 1
          rw [Fintype.sum_prod_type]
          exact Finset.sum_comm

/-- **`20260807.md` Task 2, a reusable finite-sum flattening lemma.** Turns a
five-level nested `Fintype.sum` into a single sum over the flat right-nested
product type, matching `TermOneSupportedDualFiber`'s own underlying product
shape. -/
theorem MainTheorem.Eq30.sum5_eq_sum_prod
    {α β γ δ ε M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] [AddCommMonoid M] (w : α → β → γ → δ → ε → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, w a b c d e) =
      ∑ q : α × β × γ × δ × ε, w q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  exact (Fintype.sum_prod_type (fun p : δ × ε => w a b c p.1 p.2)).symm

/-- **`20260807.md` Task 2, a reusable finite-sum transport lemma.** Collapses
an unnormalized sum weighted by an equality-guard indicator into a sum over
any type mapped BIJECTIVELY onto the guard's solution subtype -- the generic
shape `Equiv.sum_comp`/`Finset.sum_bij` needs to turn an affine-dual-fiber sum
into a sum over its `∃!` parametrizing coordinates. Stated for a plain
bijective FUNCTION into the subtype (`Function.Bijective.sum_comp`) rather
than a packaged `Equiv`, so call sites avoid unfolding `Equiv.ofBijective`. -/
theorem MainTheorem.Eq30.sum_ite_eq_sum_of_bijective
    {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β] [AddCommMonoid M]
    {p : β → Prop} [DecidablePred p] (g : α → {x // p x})
    (hg : Function.Bijective g) (f : β → M) :
    (∑ x : β, if p x then f x else 0) = ∑ a : α, f (g a) := by
  have h1 : (∑ x : β, if p x then f x else 0) = ∑ x ∈ Finset.univ.filter p, f x := by
    rw [Finset.sum_filter]
  have h2 : (∑ x ∈ Finset.univ.filter p, f x) = ∑ x : {x // p x}, f x := by
    apply Finset.sum_subtype
    intro x
    simp
  rw [h1, h2]
  exact (Function.Bijective.sum_comp hg (fun x => f x.1)).symm

/-- Two nested finite sums commute with a finite average.  Used to push the
`∑ left, ∑ residual` role sums of
`roleCharacterNormalForm_eq_sum_sharedLeftResidual`'s RHS inside the eleven
nested averages, where the orthogonality fold applies pointwise. -/
lemma Probability.avg_sum2_comm {alpha L R : Type*} [Fintype alpha] [Fintype L]
    [Fintype R] (f : L → R → alpha → ℝ) :
    (∑ l : L, ∑ r : R, Probability.avg (fun a : alpha => f l r a)) =
      Probability.avg (fun a : alpha => ∑ l : L, ∑ r : R, f l r a) := by
  rw [Probability.avg_sum_comm (fun a l => ∑ r : R, f l r a)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Probability.avg_sum_comm (fun a r => f l r a)]

end Grassmann.Pseudorandom
