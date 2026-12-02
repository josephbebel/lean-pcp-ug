import Games.FeigeKilian.McKayWormald.Lemma35.FixedResidualCorrection
import Games.FeigeKilian.McKayWormald.Lemma35.TargetFiberPositivity
import Games.FeigeKilian.McKayWormald.Lemma35.ZeroSafeSummand

/-!
# McKay--Wormald: the signed `X(R)` aggregate, with zero-capacity terms

In the proof of Lemma 3.5 of McKay--Wormald (*Asymptotic enumeration by degree sequence of graphs
with degrees `o(n^(1/2))`*), the fixed-residual correction is a ratio of fibres only for the
edges `xx' ∈ X(R)` whose endpoints both have two residual ports. For the other edges the fibre
and the main term both vanish. This file combines the two cases into the signed identity
`∑_{X(R)} N(xx') / N₀ = ∑ p(x)p(x') / (p(v)p(w)) + ∑ p(x)p(x') / (p(v)p(w)) · (C(xx') - 1)` with
`|C - 1| = O(Γ/M)`, and derives an absolute and a relative error bound. It proves the analogous
statements for the `W(R)` side, where vertices with fewer than two residual ports are discarded
before the reciprocal aggregate is formed. Theorems with suffix `_ne` allow the denominator edge
`vw` in either orientation.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The signed `X(R)` aggregate for a denominator edge `vw` with `v < w` and a nonempty fibre: there
are correction factors `C(xx')` with `|C(xx') - 1| ≤ 80 Γ(xx') / M` such that
`∑ N(xx') / N₀ = ∑ p(x)p(x') / (p(v)p(w)) + ∑ p(x)p(x') / (p(v)p(w)) · (C(xx') - 1)`. Edges with
fewer than two residual ports at an endpoint contribute zero on both sides, so no division by a
zero fibre occurs. -/
theorem mckayWormaldLemma35_X_zeroSafe_signedAggregate
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvwlt : v < w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hscale : 2 * R.1.edgeFinset.card + 2 ≤ M)
    (hmass : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M) :
    let N : (Fin n × Fin n) → ℝ := fun xx =>
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
    let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    ∃ C : (Fin n × Fin n) → ℝ,
      (∀ xx ∈ mckayWormaldLemma35X R,
        |C xx - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M) ∧
      (∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀) =
        (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) +
          ∑ xx ∈ mckayWormaldLemma35X R,
            ((p xx.1 * p xx.2) / (p v * p w)) *
              (C xx - 1) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let N : (Fin n × Fin n) → ℝ := fun xx =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w))
  let A : (Fin n × Fin n) → ℝ := fun xx =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R.1)
      (mckayWormaldDoubleEdgeMultigraph xx.1 xx.2)
      (fun _ : Fin n => d)
  let A₀ : ℝ :=
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R.1)
      (mckayWormaldDoubleEdgeMultigraph v w)
      (fun _ : Fin n => d)
  have hidoubleDen' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidoubleDen
  have hdenPorts := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (ne_of_lt hvwlt) hRvw hiell hidoubleDen' hit hfiberDen
  have hqx : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.1
  have hqx' : 2 ≤ d - 2 * R.1.degree w := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.2
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw : 0 < p w := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hp₀ : 0 < p v * p w := mul_pos hpv hpw
  have hA₀pos := mckayWormaldLemma35_doubleProfile_mainTerm_pos_of_capacity
    R.1 v w hvwlt hRvw hqx hqx' hport hscale
  have hA₀ : 0 < A₀ := by
    simpa [A₀] using hA₀pos
  have hN₀ : 0 < N₀ := by
    dsimp [N₀]
    exact_mod_cast hfiberDen
  have hmain : ∀ xx ∈ mckayWormaldLemma35X R,
      A xx * (p v * p w) = A₀ * (p xx.1 * p xx.2) := by
    simpa only [A, A₀, p] using
      (mckayWormaldLemma35_X_endpoint_mainTerm_relation R w hvwlt hRvw)
  obtain ⟨C, hCbound, hCratio⟩ :=
    mckayWormaldLemma35_X_zeroSafe_correctionFunction
      R w hvwlt hRvw hiell hidoubleDen hit hfiberDen hM hport hg hscale
      hmass hsmall
  have hsum := mckayWormaldLemma35_signedRatio_sum_eq_portMain_plus_signedError
    (mckayWormaldLemma35X R) N N₀ A A₀
    (fun xx : Fin n × Fin n => p xx.1 * p xx.2) (p v * p w) C 1
    (ne_of_gt hp₀) (ne_of_gt hA₀) (by norm_num) hmain hCratio
  refine ⟨C, hCbound, ?_⟩
  simpa only [N, N₀, A, A₀, p, div_one] using hsum

/-- The absolute error of the `X(R)` aggregate is at most the `p`-weighted sum of the pointwise
bounds `80 Γ(xx') / M`. -/
theorem mckayWormaldLemma35_X_zeroSafe_signedError_bound
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvwlt : v < w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hscale : 2 * R.1.edgeFinset.card + 2 ≤ M)
    (hmass : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M) :
    let N : (Fin n × Fin n) → ℝ := fun xx =>
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
    let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    ∃ C : (Fin n × Fin n) → ℝ,
      (∀ xx ∈ mckayWormaldLemma35X R,
        |C xx - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M) ∧
      |(∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w)| ≤
        ∑ xx ∈ mckayWormaldLemma35X R,
          ((p xx.1 * p xx.2) / (p v * p w)) *
            (80 * (mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
              (fun _ : Fin n => d) : ℝ) / M) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let N : (Fin n × Fin n) → ℝ := fun xx =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w))
  have hidoubleDen' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidoubleDen
  have hdenPorts := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (ne_of_lt hvwlt) hRvw hiell hidoubleDen' hit hfiberDen
  have hqx : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.1
  have hqx' : 2 ≤ d - 2 * R.1.degree w := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.2
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw : 0 < p w := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hp₀ : 0 < p v * p w := mul_pos hpv hpw
  have hp : ∀ u : Fin n, 0 ≤ p u := by
    intro u
    dsimp [p]
    apply mul_nonneg
    · exact_mod_cast (Nat.zero_le (d - 2 * R.1.degree u))
    · exact_mod_cast (Nat.zero_le ((d - 2 * R.1.degree u) - 1))
  obtain ⟨C, hCbound, hsum⟩ :=
    mckayWormaldLemma35_X_zeroSafe_signedAggregate
      R w hvwlt hRvw hiell hidoubleDen hit hfiberDen hM hport hg hscale
      hmass hsmall
  refine ⟨C, hCbound, ?_⟩
  have hweight : ∀ xx ∈ mckayWormaldLemma35X R,
      0 ≤ (p xx.1 * p xx.2) / (p v * p w) := by
    intro xx hxx
    exact div_nonneg (mul_nonneg (hp xx.1) (hp xx.2)) hp₀.le
  have hdiff :
      (∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) =
        ∑ xx ∈ mckayWormaldLemma35X R,
          ((p xx.1 * p xx.2) / (p v * p w)) * (C xx - 1) := by
    rw [hsum]
    ring
  rw [hdiff]
  calc
    |∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) * (C xx - 1)| ≤
        ∑ xx ∈ mckayWormaldLemma35X R,
          |((p xx.1 * p xx.2) / (p v * p w)) * (C xx - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) * |C xx - 1| := by
      apply Finset.sum_congr rfl
      intro xx hxx
      rw [abs_mul, abs_of_nonneg (hweight xx hxx)]
    _ ≤ ∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) *
          (80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M) := by
      apply Finset.sum_le_sum
      intro xx hxx
      exact mul_le_mul_of_nonneg_left (hCbound xx hxx) (hweight xx hxx)

/-- The collision scale for two added edges `xx'` and `vw` is at most `4 g (g + ell)`, where `g` is
the maximum degree and `ell` the maximum degree of the looped support of `R`. -/
theorem mckayWormaldLemma35_X_collisionScale_le_four_degreeScale
    {n d : ℕ} (R : SimpleGraph (Fin n)) (v w x x' : Fin n)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w))
        (fun _ : Fin n => d) ≤
      4 * (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
        (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
          mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport R))) := by
  let k : Fin n → ℕ := fun _ => d
  let g : ℕ := mckayWormaldDegreeMaximum k
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R)
  let q : ℕ := g * (g + ell)
  have hgraph :
      (R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w =
        (R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x' := by
    ext a b
    simp [SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
  have hxx :=
    mckayWormaldLoopUpperCollisionScale_loopedSupEdge_le_add_degreeMaximum
      (R ⊔ SimpleGraph.edge v w) x x' k
  have hvw :=
    mckayWormaldLoopUpperCollisionScale_loopedSupEdge_le_add_degreeMaximum
      R v w k
  have hbase :=
    mckayWormaldLoopUpperCollisionScale_le_two_mul_degreeScale_draft
      (mckayWormaldLoopedSimpleGraphSupport R) k hg
  have hqg : g ≤ q := by
    dsimp [q]
    nlinarith
  have hscale :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w)) k ≤
        4 * q := by
    calc
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w)) k ≤
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (R ⊔ SimpleGraph.edge v w)) k + g := by
            rw [hgraph]
            simpa [g, k] using hxx
      _ ≤ mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport R) k + 2 * g := by
            have hvw' := hvw
            calc
              _ ≤ mckayWormaldLoopUpperCollisionScale
                    (mckayWormaldLoopedSimpleGraphSupport R) k + g + g :=
                Nat.add_le_add_right hvw' g
              _ = mckayWormaldLoopUpperCollisionScale
                    (mckayWormaldLoopedSimpleGraphSupport R) k + 2 * g := by omega
      _ ≤ 2 * q + 2 * g := by
            exact Nat.add_le_add_right hbase (2 * g)
      _ ≤ 4 * q := by
            nlinarith
  simpa [q, g, ell, k] using hscale

/-- The `p`-weighted sum of the collision scales over `X(R)` is at most `4 g (g + ell)` times the
sum of the weights. -/
theorem mckayWormaldLemma35_X_collisionScale_weighted_sum_le
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvwlt : v < w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    (∑ xx ∈ mckayWormaldLemma35X R,
      ((p xx.1 * p xx.2) / (p v * p w)) *
        (mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) : ℝ)) ≤
      ((4 * (g * (g + ell)) : ℕ) : ℝ) *
        ∑ xx ∈ mckayWormaldLemma35X R,
          (p xx.1 * p xx.2) / (p v * p w) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  have hidoubleDen' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidoubleDen
  have hdenPorts := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (ne_of_lt hvwlt) hRvw hiell hidoubleDen' hit hfiberDen
  have hqx : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.1
  have hqx' : 2 ≤ d - 2 * R.1.degree w := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.2
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw : 0 < p w := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hp₀ : 0 < p v * p w := mul_pos hpv hpw
  have hp : ∀ u : Fin n, 0 ≤ p u := by
    intro u
    dsimp [p]
    apply mul_nonneg
    · exact_mod_cast (Nat.zero_le (d - 2 * R.1.degree u))
    · exact_mod_cast (Nat.zero_le ((d - 2 * R.1.degree u) - 1))
  have hweight : ∀ xx ∈ mckayWormaldLemma35X R,
      0 ≤ (p xx.1 * p xx.2) / (p v * p w) := by
    intro xx hxx
    exact div_nonneg (mul_nonneg (hp xx.1) (hp xx.2)) hp₀.le
  have hpointwise : ∀ xx ∈ mckayWormaldLemma35X R,
      (mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
        (fun _ : Fin n => d) : ℝ) ≤
        ((4 * (g * (g + ell)) : ℕ) : ℝ) := by
    intro xx hxx
    have hscale :=
      mckayWormaldLemma35_X_collisionScale_le_four_degreeScale
        R.1 v w xx.1 xx.2 hg
    have hscale' :
        mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) ≤
          4 * (g * (g + ell)) := by
      simpa [g, ell] using hscale
    exact_mod_cast hscale'
  calc
    (∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) *
          (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ)) ≤
        ∑ xx ∈ mckayWormaldLemma35X R,
          ((p xx.1 * p xx.2) / (p v * p w)) *
            ((4 * (g * (g + ell)) : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro xx hxx
      exact mul_le_mul_of_nonneg_left (hpointwise xx hxx) (hweight xx hxx)
    _ = ((4 * (g * (g + ell)) : ℕ) : ℝ) *
          ∑ xx ∈ mckayWormaldLemma35X R,
            (p xx.1 * p xx.2) / (p v * p w) := by
      rw [← Finset.sum_mul]
      ring

/-- The `X(R)` exclusion remainder of `mckayWormaldLemma35_X_residualPortFactor_exclusion_bound`,
divided by `2 p(v) p(w) > 0`. -/
theorem mckayWormaldLemma35_X_normalized_exclusion_bound
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvwlt : v < w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w))) :
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let T : ℝ := ∑ u : Fin n, p u
    0 ≤ T ^ 2 / (2 * (p v * p w)) -
        (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
          (p v * p w) ∧
      T ^ 2 / (2 * (p v * p w)) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) ≤
        (3 * (d : ℝ) ^ 2 * T +
          2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2) /
          (2 * (p v * p w)) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let T : ℝ := ∑ u : Fin n, p u
  have hidoubleDen' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidoubleDen
  have hdenPorts := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (ne_of_lt hvwlt) hRvw hiell hidoubleDen' hit hfiberDen
  have hqx : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.1
  have hqx' : 2 ≤ d - 2 * R.1.degree w := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.2
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw : 0 < p w := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hp₀ : 0 < p v * p w := mul_pos hpv hpw
  have hden : 0 < 2 * (p v * p w) := mul_pos (by norm_num) hp₀
  have hEx :
      0 ≤ T ^ 2 - 2 * ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2 ∧
      T ^ 2 - 2 * ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2 ≤
        3 * (d : ℝ) ^ 2 * T +
          2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2 := by
    simpa [T, p, mckayWormaldLemma35ResidualPortFactor,
      Nat.cast_descFactorial_two, mul_comm, mul_left_comm, mul_assoc] using
      (mckayWormaldLemma35_X_residualPortFactor_exclusion_bound R)
  let S : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
  have hEx' :
      0 ≤ T ^ 2 - 2 * S ∧
      T ^ 2 - 2 * S ≤
        3 * (d : ℝ) ^ 2 * T +
          2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2 := by
    simpa only [S] using hEx
  have hnormalize :
      T ^ 2 / (2 * (p v * p w)) - S / (p v * p w) =
        (T ^ 2 - 2 * S) / (2 * (p v * p w)) := by
    field_simp [ne_of_gt hp₀]
  constructor
  · rw [show
      T ^ 2 / (2 * (p v * p w)) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) =
        T ^ 2 / (2 * (p v * p w)) - S / (p v * p w) by rfl]
    rw [hnormalize]
    exact div_nonneg hEx'.1 hden.le
  · rw [show
      T ^ 2 / (2 * (p v * p w)) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) =
        T ^ 2 / (2 * (p v * p w)) - S / (p v * p w) by rfl]
    rw [hnormalize]
    exact div_le_div_of_nonneg_right hEx'.2 hden.le

/-- The absolute error of the `X(R)` aggregate is at most
`(80 · 4 g (g + ell) / M) · T² / (2 p(v) p(w))`, where `T = ∑_u p(u)`. -/
theorem mckayWormaldLemma35_X_zeroSafe_scaledError_bound
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvwlt : v < w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hscale : 2 * R.1.edgeFinset.card + 2 ≤ M)
    (hmass : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M) :
    let N : (Fin n × Fin n) → ℝ := fun xx =>
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
    let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let T : ℝ := ∑ u : Fin n, p u
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    ∃ C : (Fin n × Fin n) → ℝ,
      (∀ xx ∈ mckayWormaldLemma35X R,
        |C xx - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M) ∧
      |(∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w)| ≤
        (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
          (T ^ 2 / (2 * (p v * p w))) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let T : ℝ := ∑ u : Fin n, p u
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let N : (Fin n × Fin n) → ℝ := fun xx =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w))
  obtain ⟨C, hCbound, herr⟩ :=
    mckayWormaldLemma35_X_zeroSafe_signedError_bound
      R w hvwlt hRvw hiell hidoubleDen hit hfiberDen hM hport hg hscale
      hmass hsmall
  have hweighted :
      (∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) *
          (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ)) ≤
        ((4 * (g * (g + ell)) : ℕ) : ℝ) *
          ∑ xx ∈ mckayWormaldLemma35X R,
            (p xx.1 * p xx.2) / (p v * p w) := by
    simpa [p, g, ell] using
      (mckayWormaldLemma35_X_collisionScale_weighted_sum_le
        R w hvwlt hRvw hiell hidoubleDen hit hfiberDen hg)
  have hnormalized :
      0 ≤ T ^ 2 / (2 * (p v * p w)) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) ∧
      T ^ 2 / (2 * (p v * p w)) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) ≤
        (3 * (d : ℝ) ^ 2 * T +
          2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2) /
          (2 * (p v * p w)) := by
    simpa [p, T] using
      (mckayWormaldLemma35_X_normalized_exclusion_bound
        R w hvwlt hRvw hiell hidoubleDen hit hfiberDen)
  have hSle :
      (∑ xx ∈ mckayWormaldLemma35X R,
        (p xx.1 * p xx.2) / (p v * p w)) ≤
        T ^ 2 / (2 * (p v * p w)) := by
    have h := sub_nonneg.mp hnormalized.1
    rw [← Finset.sum_div]
    exact h
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have h80 : (0 : ℝ) ≤ 80 := by norm_num
  have hcoef : 0 ≤ (80 : ℝ) / M := div_nonneg h80 hMreal.le
  have hK : 0 ≤ ((4 * (g * (g + ell)) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.zero_le (4 * (g * (g + ell))))
  have herrorScale :
      (∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) *
          (80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M)) ≤
        ((80 : ℝ) / M) *
          (((4 * (g * (g + ell)) : ℕ) : ℝ) *
            ∑ xx ∈ mckayWormaldLemma35X R,
              (p xx.1 * p xx.2) / (p v * p w)) := by
    calc
      (∑ xx ∈ mckayWormaldLemma35X R,
          ((p xx.1 * p xx.2) / (p v * p w)) *
            (80 * (mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
              (fun _ : Fin n => d) : ℝ) / M)) =
          ((80 : ℝ) / M) *
            ∑ xx ∈ mckayWormaldLemma35X R,
              ((p xx.1 * p xx.2) / (p v * p w)) *
                (mckayWormaldLoopUpperCollisionScale
                  (mckayWormaldLoopedSimpleGraphSupport
                    ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
                  (fun _ : Fin n => d) : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro xx hxx
            ring
      _ ≤ ((80 : ℝ) / M) *
          (((4 * (g * (g + ell)) : ℕ) : ℝ) *
            ∑ xx ∈ mckayWormaldLemma35X R,
              (p xx.1 * p xx.2) / (p v * p w)) := by
            exact mul_le_mul_of_nonneg_left hweighted hcoef
  refine ⟨C, hCbound, ?_⟩
  calc
    |(∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀) -
        (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
          (p v * p w)| ≤
        ∑ xx ∈ mckayWormaldLemma35X R,
          ((p xx.1 * p xx.2) / (p v * p w)) *
            (80 * (mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
              (fun _ : Fin n => d) : ℝ) / M) := by
          simpa only [N, N₀, p] using herr
    _ ≤ ((80 : ℝ) / M) *
          (((4 * (g * (g + ell)) : ℕ) : ℝ) *
            ∑ xx ∈ mckayWormaldLemma35X R,
              (p xx.1 * p xx.2) / (p v * p w)) := herrorScale
    _ ≤ ((80 : ℝ) / M) *
          (((4 * (g * (g + ell)) : ℕ) : ℝ) *
            (T ^ 2 / (2 * (p v * p w)))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSle hK) hcoef
    _ = (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
          (T ^ 2 / (2 * (p v * p w))) := by ring

/-- Relative form of the `X(R)` aggregate: if `P = ∑_{X(R)} p(x)p(x') > 0`, then
`∑ N(xx') / N₀ = P / (p(v)p(w)) · (1 + δ)` with `|δ| ≤ ε · T² / (2P)`. The positivity of `P` is a
hypothesis here; `mckayWormaldLemma35_X_weight_sum_pos_of_capacitySet_card` gives a criterion. -/
theorem mckayWormaldLemma35_X_zeroSafe_relativeError_of_positiveNumerator
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvwlt : v < w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hscale : 2 * R.1.edgeFinset.card + 2 ≤ M)
    (hmass : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M)
    (hP : 0 < ∑ xx ∈ mckayWormaldLemma35X R,
      (((d - 2 * R.1.degree xx.1 : ℕ) : ℝ) *
        (((d - 2 * R.1.degree xx.1 : ℕ) - 1 : ℕ) : ℝ)) *
      (((d - 2 * R.1.degree xx.2 : ℕ) : ℝ) *
        (((d - 2 * R.1.degree xx.2 : ℕ) - 1 : ℕ) : ℝ))) :
    let N : (Fin n × Fin n) → ℝ := fun xx =>
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
    let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let T : ℝ := ∑ u : Fin n, p u
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    let S : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀
    let P : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
    let ε : ℝ := 80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M
    ∃ δ : ℝ,
      S = (P / (p v * p w)) * (1 + δ) ∧
        |δ| ≤ ε * (T ^ 2 / (2 * P)) := by
  dsimp only
  let N : (Fin n × Fin n) → ℝ := fun xx =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w))
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let T : ℝ := ∑ u : Fin n, p u
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let S : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀
  let P : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
  let ε : ℝ := 80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M
  have hP' : 0 < P := by
    simpa [P, p] using hP
  have hidoubleDen' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidoubleDen
  have hdenPorts := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (ne_of_lt hvwlt) hRvw hiell hidoubleDen' hit hfiberDen
  have hqx : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.1
  have hqx' : 2 ≤ d - 2 * R.1.degree w := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.2
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw : 0 < p w := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hpvw : 0 < p v * p w := mul_pos hpv hpw
  let B : ℝ := P / (p v * p w)
  let H : ℝ := T ^ 2 / (2 * (p v * p w))
  have hB : 0 < B := by
    dsimp [B]
    exact div_pos hP' hpvw
  obtain ⟨_, _, herr⟩ :=
    mckayWormaldLemma35_X_zeroSafe_scaledError_bound
      R w hvwlt hRvw hiell hidoubleDen hit hfiberDen hM hport hg hscale
      hmass hsmall
  have herr' : |S - B| ≤ ε * H := by
    change |S - B| ≤ ε * H at herr
    exact herr
  refine ⟨(S - B) / B, ?_, ?_⟩
  · change S = B * (1 + (S - B) / B)
    field_simp [ne_of_gt hB]
    ring
  · have hquot : |(S - B) / B| = |S - B| / B := by
      rw [abs_div, abs_of_pos hB]
    rw [hquot]
    have hbound : |S - B| / B ≤ (ε * H) / B :=
      div_le_div_of_nonneg_right herr' hB.le
    calc
      |S - B| / B ≤ (ε * H) / B := hbound
      _ = ε * (T ^ 2 / (2 * P)) := by
        dsimp [B, H]
        field_simp [ne_of_gt hP', ne_of_gt hpvw]

/-- If a set `U` of vertices other than `v`, each with two residual ports, has more than `|E(R)|`
pairs, then `∑_{X(R)} p(x)p(x') > 0`. The cardinality condition is verified for sparse residual
graphs in `mckayWormaldLemma35_X_weight_sum_pos_of_sparseResidual`. -/
theorem mckayWormaldLemma35_X_weight_sum_pos_of_capacitySet_card
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (U : Finset (Fin n))
    (hU : ∀ u ∈ U, u ≠ v ∧ 2 ≤ d - 2 * R.1.degree u)
    (hcard : R.1.edgeFinset.card < U.card.choose 2) :
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    0 < ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2 := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let G : SimpleGraph U := R.1.induce (↑U : Set (Fin n))
  have hcardG : G.edgeFinset.card ≤ R.1.edgeFinset.card := by
    calc
      G.edgeFinset.card =
          (R.1.edgeFinset.filter (fun e => e.toFinset ⊆ U)).card := by
        symm
        exact SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := R.1) U
      _ ≤ R.1.edgeFinset.card := Finset.card_filter_le _ _
  have hGne : G ≠ ⊤ := by
    intro htop
    have htopCard : G.edgeFinset.card = U.card.choose 2 := by
      calc
        G.edgeFinset.card = Nat.card G.edgeSet := by
          rw [SimpleGraph.edgeFinset_card]
          exact Fintype.card_eq_nat_card
        _ = Nat.card (⊤ : SimpleGraph U).edgeSet := by rw [htop]
        _ = Fintype.card (⊤ : SimpleGraph U).edgeSet :=
          Fintype.card_eq_nat_card.symm
        _ = (⊤ : SimpleGraph U).edgeFinset.card :=
          SimpleGraph.edgeFinset_card.symm
        _ = U.card.choose 2 := by
          rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
          simp
    rw [htopCard] at hcardG
    omega
  obtain ⟨a, b, hab, hnot⟩ := SimpleGraph.ne_top_iff_exists_not_adj.mp hGne
  have hab' : a.1 ≠ b.1 := by
    intro hab'
    apply hab
    exact Subtype.ext hab'
  have hRnot : ¬ R.1.Adj a.1 b.1 := hnot
  have hpa : 0 < p a.1 := by
    have ha := hU a.1 a.2
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree a.1)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree a.1)))
  have hpb : 0 < p b.1 := by
    have hb := hU b.1 b.2
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree b.1)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree b.1)))
  have hnonneg : ∀ xx ∈ mckayWormaldLemma35X R,
      0 ≤ p xx.1 * p xx.2 := by
    intro xx hxx
    dsimp [p]
    positivity
  have hterm : 0 < p a.1 * p b.1 := mul_pos hpa hpb
  rcases lt_or_gt_of_ne hab' with hablt | hblt
  · let xx : Fin n × Fin n := (a.1, b.1)
    have hxx : xx ∈ mckayWormaldLemma35X R := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hablt, (hU a.1 a.2).1, (hU b.1 b.2).1, hRnot⟩
    exact Finset.sum_pos' hnonneg ⟨xx, hxx, by simpa [xx] using hterm⟩
  · let xx : Fin n × Fin n := (b.1, a.1)
    have hxx : xx ∈ mckayWormaldLemma35X R := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hblt, (hU b.1 b.2).1, (hU a.1 a.2).1, ?_⟩
      exact fun h => hRnot ((R.1.adj_comm b.1 a.1).mp h)
    exact Finset.sum_pos' hnonneg ⟨xx, hxx, by simpa [xx, mul_comm] using hterm⟩

/-- The fibre over `R + vw` relative to the doubled-profile graph class of `R`:
`N / C₀ = A (1 + e)` with `|e| ≤ 8 Γ / M`, where `A` is the doubled-edge main term. -/
theorem mckayWormaldLemma35_W_fixedResidual_doubleProfileRatio
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvwlt : v < w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hglobal :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph R.1) + 2 +
        mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport
            (R.1 ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) < M)
    (hmassProfile :
      2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph R.1) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (R.1 ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph v w)) ≤ M)
    (hproductProfile :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (R.1 ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) *
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph v w) ≤ M) :
    let G : SimpleGraph (Fin n) := R.1 ⊔ SimpleGraph.edge v w
    let L := mckayWormaldLoopedSimpleGraphSupport G
    let k : Fin n → ℕ := fun _ => d
    let Gamma := mckayWormaldLoopUpperCollisionScale L k
    let C₀ : ℝ := Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph R.1) k)
    let A : ℝ := mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R.1)
      (mckayWormaldDoubleEdgeMultigraph v w) k
    let N : ℝ := Fintype.card
      (mckayWormaldDoubleLinkFiber i G)
    ∃ e : ℝ,
      N / C₀ = A * (1 + e) ∧
        |e| ≤ 4 * (Gamma : ℝ) * 2 / M := by
  dsimp only
  let G : SimpleGraph (Fin n) := R.1 ⊔ SimpleGraph.edge v w
  let L := mckayWormaldLoopedSimpleGraphSupport G
  let k : Fin n → ℕ := fun _ => d
  let Gamma := mckayWormaldLoopUpperCollisionScale L k
  let C₀ : ℝ := Fintype.card
    (mckayWormaldGraphClass L
      (mckayWormaldDoubleProfileMultigraph R.1) k)
  let A : ℝ := mckayWormaldGraphClassRatioMainTerm
    (mckayWormaldDoubleProfileMultigraph R.1)
    (mckayWormaldDoubleEdgeMultigraph v w) k
  let N : ℝ := Fintype.card
    (mckayWormaldDoubleLinkFiber i G)
  have hGvw : G.Adj v w := by
    dsimp [G]
    rw [SimpleGraph.sup_adj]
    exact Or.inr ((SimpleGraph.edge_adj v w v w).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, ne_of_lt hvwlt⟩)
  have hRsub : ∀ ⦃u z : Fin n⦄, R.1.Adj u z → G.Adj u z := by
    intro u z huz
    dsimp [G]
    rw [SimpleGraph.sup_adj]
    exact Or.inl huz
  have hRsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldDoubleProfileMultigraph R.1) L := by
    simpa [L] using
      (mckayWormaldDoubleProfileMultigraph_supportedBy_loopedSimpleGraphSupport
        R.1 G hRsub)
  have hLedge : L.Adj v w := by
    change v = w ∨ G.Adj v w
    exact Or.inr hGvw
  have htarget' : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport
          (R.1 ⊔ SimpleGraph.edge v w))
        (mckayWormaldDoubleProfileMultigraph
          (R.1 ⊔ SimpleGraph.edge v w))
        (fun _ : Fin n => d)) := by
    rw [mckayWormaldGraphClass_doubleProfile_card_eq_doubleLinkFiber_card
      i (R.1 ⊔ SimpleGraph.edge v w) hiell (by simpa using hidoubleDen) hit]
    exact hfiberDen
  have htarget : 0 < Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph G) k) := by
    simpa [L, G, k] using htarget'
  have hsource : 0 < Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph R.1) k) :=
    mckayWormaldLemma35_commonBase_card_pos_of_doubleProfile_target
      L R.1 v w k hvwlt (ne_of_lt hvwlt) hRvw hRsupport hLedge hport hg
      (by simpa [L, G] using
        (mckayWormaldLoopedSupEdge_supportDegreeMaximum_ge_three
          R.1 v w (ne_of_lt hvwlt)))
      (by simpa [L, G, k] using hglobal) htarget
  obtain ⟨e, heq, herr⟩ :=
    mckayWormaldLemma35_doubleProfileRatio_exists_relativeError
      R.1 G v w (ne_of_lt hvwlt) hRvw hRsub hGvw hsource hM
      (by simpa [L, G, k] using hmassProfile)
      (by simpa [L, G, k] using hproductProfile) hport hg
  have hcard' : Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport
          (R.1 ⊔ SimpleGraph.edge v w))
        (mckayWormaldDoubleProfileMultigraph
          (R.1 ⊔ SimpleGraph.edge v w))
        (fun _ : Fin n => d)) =
      Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w)) := by
    exact mckayWormaldGraphClass_doubleProfile_card_eq_doubleLinkFiber_card
      i (R.1 ⊔ SimpleGraph.edge v w) hiell (by simpa using hidoubleDen) hit
  have hcard : Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph G) k) =
      Fintype.card (mckayWormaldDoubleLinkFiber i G) := by
    simpa [L, G, k] using hcard'
  refine ⟨e, ?_, ?_⟩
  · change (Fintype.card (mckayWormaldDoubleLinkFiber i G) : ℝ) /
        (Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldDoubleProfileMultigraph R.1) k) : ℝ) =
      A * (1 + e)
    rw [← hcard]
    simpa [A, L, G, k] using heq
  · calc
      |e| ≤ 4 * ((Gamma : ℝ) * 2) / M := by
        simpa [Gamma, L, G, k] using herr
      _ = 4 * (Gamma : ℝ) * 2 / M := by ring

/-- If `w` has fewer than two residual ports, the fibre over `R + vw` and the doubled-edge main
term both vanish. -/
theorem mckayWormaldLemma35_W_targetFiber_card_eq_zero_of_capacity
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvw : w ≠ v) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hbad : d - 2 * R.1.degree w < 2) :
    Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w)) = 0 ∧
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph R.1)
        (mckayWormaldDoubleEdgeMultigraph v w)
        (fun _ : Fin n => d) = 0 := by
  exact mckayWormaldLemma35_targetFiber_card_eq_zero_of_capacity
    i R.1 v w w (Ne.symm hvw) hRvw (Or.inr rfl) hiell hidoubleDen hit hbad

/-- If the fibre over `R + vw₀` is nonempty, then so is the fibre over `R + vw` for every other
`w ∈ W(R)` with two residual ports. -/
theorem mckayWormaldLemma35_W_targetFiber_card_pos_of_anchor
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w₀ w : Fin n)
    (hw₀ : w₀ ≠ v) (hw : w ≠ v)
    (hRvw₀ : ¬ R.1.Adj v w₀) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble₀ : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber₀ : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w₀)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hmass :
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall :
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) ≤ M)
    (hqw : 2 ≤ d - 2 * R.1.degree w) :
    0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)) := by
  by_cases hww₀ : w = w₀
  · subst w
    exact hfiber₀
  have hcard₀ : (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card =
      R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hRvw₀ (Ne.symm hw₀)
  have hcard : (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card =
      R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hRvw (Ne.symm hw)
  have hidouble : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := hidouble₀
      _ = R.1.edgeFinset.card + 1 := hcard₀
      _ = (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := hcard.symm
  have hidouble₀' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w₀).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidouble₀
  have hports := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (Ne.symm hw₀) hRvw₀ hiell hidouble₀' hit hfiber₀
  have hqv : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hports.1
  have hD1 : ¬ (R.1 ⊔ SimpleGraph.edge v w₀).Adj v w := by
    intro h
    rw [SimpleGraph.sup_adj] at h
    rcases h with hR | hE
    · exact hRvw hR
    · rcases (SimpleGraph.edge_adj v w₀ v w).mp hE |>.1 with hE | hE
      · exact hww₀ hE.2
      · exact hw hE.2
  have hRwv : ¬ R.1.Adj w v := by
    intro h
    exact hRvw ((R.1.adj_comm w v).mp h)
  have hD1wv : ¬ (R.1 ⊔ SimpleGraph.edge v w₀).Adj w v := by
    intro h
    exact hD1 ((R.1 ⊔ SimpleGraph.edge v w₀).adj_comm w v |>.mp h)
  have htargetGraph :
      R.1 ⊔ SimpleGraph.edge w v = R.1 ⊔ SimpleGraph.edge v w := by
    rw [SimpleGraph.edge_comm w v]
  have htargetCard :
      (R.1 ⊔ SimpleGraph.edge w v).edgeFinset.card =
        (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using
      congrArg (fun G : SimpleGraph (Fin n) => Nat.card G.edgeSet) htargetGraph
  have hanchorGraph :
      R.1 ⊔ SimpleGraph.edge w₀ v = R.1 ⊔ SimpleGraph.edge v w₀ := by
    rw [SimpleGraph.edge_comm w₀ v]
  have hanchorCard :
      (R.1 ⊔ SimpleGraph.edge w₀ v).edgeFinset.card =
        (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using
      congrArg (fun G : SimpleGraph (Fin n) => Nat.card G.edgeSet) hanchorGraph
  have hidoubleTargetSwap : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge w v).edgeFinset.card := by
    exact hidouble.trans htargetCard.symm
  have hidoubleAnchorSwap : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge w₀ v).edgeFinset.card := by
    exact hidouble₀.trans hanchorCard.symm
  have hD1Anchor : ¬ (R.1 ⊔ SimpleGraph.edge w₀ v).Adj v w := by
    rw [hanchorGraph]
    exact hD1
  have hD1AnchorSwapped : ¬ (R.1 ⊔ SimpleGraph.edge w₀ v).Adj w v := by
    rw [hanchorGraph]
    exact hD1wv
  have hfiberAnchorSwap : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge w₀ v)) := by
    simpa only [hanchorGraph] using hfiber₀
  have hmassTargetSwap :
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge w v) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) + 3) ≤ M := by
    convert hmass using 1
    rw [SimpleGraph.edge_comm w v]
  have hsmallTargetSwap :
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge w v) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) ≤ M := by
    convert hsmall using 1
    rw [SimpleGraph.edge_comm w v]
  have hmassAnchorSwap :
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge w₀ v))
          (fun _ : Fin n => d) + 3) ≤ M := by
    convert hmass using 1
    rw [SimpleGraph.edge_comm w₀ v]
  have hsmallAnchorSwap :
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge w₀ v))
          (fun _ : Fin n => d) ≤ M := by
    convert hsmall using 1
    rw [SimpleGraph.edge_comm w₀ v]
  have hmassBothSwap :
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge w v) ⊔ SimpleGraph.edge w₀ v))
          (fun _ : Fin n => d) + 3) ≤ M := by
    convert hmass using 1
    rw [SimpleGraph.edge_comm w₀ v, SimpleGraph.edge_comm w v]
  have hsmallBothSwap :
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge w v) ⊔ SimpleGraph.edge w₀ v))
          (fun _ : Fin n => d) ≤ M := by
    convert hsmall using 1
    rw [SimpleGraph.edge_comm w₀ v, SimpleGraph.edge_comm w v]
  have hvw₀_or : v < w₀ ∨ w₀ < v := lt_or_gt_of_ne (Ne.symm hw₀)
  have hvw_or : v < w ∨ w < v := lt_or_gt_of_ne (Ne.symm hw)
  rcases hvw₀_or with hvw₀lt | hw₀vlt
  · rcases hvw_or with hvwlt | hwvlt
    · exact mckayWormaldLemma35_targetFiber_card_pos_of_capacity
        (n := n) (d := d) (M := M) (i := i) (R := R.1) (v := v) (w := w₀)
        (x := v) (x' := w) (hvwlt := hvw₀lt) (hxxlt := hvwlt)
        (hRvw := hRvw₀) (hRxx := hRvw) (hD1xx := hD1) (hiell := hiell)
        (hidouble1 := hidouble) (hidouble2 := hidouble₀) (hit := hit)
        (hfiber2 := hfiber₀) (hM := hM) (hport := hport) (hg := hg)
        (hmass := hmass) (hsmall := hsmall) (hqx := hqv) (hqx' := hqw)
    · simpa only [htargetGraph] using
        (mckayWormaldLemma35_targetFiber_card_pos_of_capacity
          (n := n) (d := d) (M := M) (i := i) (R := R.1) (v := v) (w := w₀)
          (x := w) (x' := v) (hvwlt := hvw₀lt) (hxxlt := hwvlt)
          (hRvw := hRvw₀) (hRxx := hRwv) (hD1xx := hD1wv) (hiell := hiell)
          (hidouble1 := hidoubleTargetSwap) (hidouble2 := hidouble₀) (hit := hit)
          (hfiber2 := hfiber₀) (hM := hM) (hport := hport) (hg := hg)
          (hmass := hmassTargetSwap) (hsmall := hsmallTargetSwap)
          (hqx := hqw) (hqx' := hqv))
  · have hw₀vlt : w₀ < v := hw₀vlt
    have hRvw₀' : ¬ R.1.Adj w₀ v := by
      intro h
      exact hRvw₀ ((R.1.adj_comm w₀ v).mp h)
    rcases hvw_or with hvwlt | hwvlt
    · exact
        show 0 < Fintype.card
          (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w))
        from mckayWormaldLemma35_targetFiber_card_pos_of_capacity
          (n := n) (d := d) (M := M) (i := i) (R := R.1) (v := w₀) (w := v)
          (x := v) (x' := w) (hvwlt := hw₀vlt) (hxxlt := hvwlt)
          (hRvw := hRvw₀') (hRxx := hRvw) (hD1xx := hD1Anchor) (hiell := hiell)
          (hidouble1 := hidouble) (hidouble2 := hidoubleAnchorSwap) (hit := hit)
          (hfiber2 := hfiberAnchorSwap) (hM := hM) (hport := hport) (hg := hg)
          (hmass := hmassAnchorSwap) (hsmall := hsmallAnchorSwap)
          (hqx := hqv) (hqx' := hqw)
    · have hposOrdered : 0 < Fintype.card
          (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge w v)) :=
        mckayWormaldLemma35_targetFiber_card_pos_of_capacity
          (n := n) (d := d) (M := M) (i := i) (R := R.1) (v := w₀) (w := v)
          (x := w) (x' := v) (hvwlt := hw₀vlt) (hxxlt := hwvlt)
          (hRvw := hRvw₀') (hRxx := hRwv) (hD1xx := hD1AnchorSwapped) (hiell := hiell)
          (hidouble1 := hidoubleTargetSwap) (hidouble2 := hidoubleAnchorSwap)
          (hit := hit) (hfiber2 := hfiberAnchorSwap) (hM := hM) (hport := hport) (hg := hg)
          (hmass := hmassBothSwap) (hsmall := hsmallBothSwap)
          (hqx := hqw) (hqx' := hqv)
      simpa only [htargetGraph] using hposOrdered

/-- Given a nonempty fibre over `R + vw₀`, every `w ∈ W(R)` either has two residual ports and a
nonempty fibre, or fewer than two residual ports and a zero fibre and zero main term. -/
theorem mckayWormaldLemma35_W_capacity_split_of_anchor
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w₀ : Fin n)
    (hw₀ : w₀ ∈ mckayWormaldLemma35W R)
    (hfiber₀ : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w₀)))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hmass : ∀ w ∈ mckayWormaldLemma35W R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ w ∈ mckayWormaldLemma35W R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) ≤ M) :
    ∀ w ∈ mckayWormaldLemma35W R,
      (2 ≤ d - 2 * R.1.degree w ∧
          0 < Fintype.card
            (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w))) ∨
        (d - 2 * R.1.degree w < 2 ∧
          Fintype.card
            (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)) = 0 ∧
          mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph R.1)
              (mckayWormaldDoubleEdgeMultigraph v w)
              (fun _ : Fin n => d) = 0) := by
  have hw₀' : w₀ ≠ v ∧ ¬ R.1.Adj v w₀ :=
    (Finset.mem_filter.mp hw₀).2
  have hidouble_of_mem : ∀ {w : Fin n}, w ∈ mckayWormaldLemma35W R →
      (i.2.1.1 : ℕ) =
        (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := by
    intro w hw
    have hw' : w ≠ v ∧ ¬ R.1.Adj v w :=
      (Finset.mem_filter.mp hw).2
    have hcard := SimpleGraph.card_edgeFinset_sup_edge R.1 hw'.2 (Ne.symm hw'.1)
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := hcard.symm
  have hidouble₀ := hidouble_of_mem hw₀
  have hidouble₀' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w₀).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidouble₀
  have hports₀ := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (Ne.symm hw₀'.1) hw₀'.2 hiell hidouble₀' hit hfiber₀
  have hq₀ : 2 ≤ d - 2 * R.1.degree w₀ := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hports₀.2
  intro w hw
  have hw' : w ≠ v ∧ ¬ R.1.Adj v w :=
    (Finset.mem_filter.mp hw).2
  have hidouble := hidouble_of_mem hw
  by_cases hcap : 2 ≤ d - 2 * R.1.degree w
  · left
    constructor
    · exact hcap
    · by_cases hww₀ : w = w₀
      · subst w
        exact hfiber₀
      · exact mckayWormaldLemma35_W_targetFiber_card_pos_of_anchor
          R w₀ w hw₀'.1 hw'.1 hw₀'.2 hw'.2 hiell hidouble₀ hit hfiber₀ hM hport hg
          (hmass w hw) (hsmall w hw) hcap
  · right
    have hbad : d - 2 * R.1.degree w < 2 := by omega
    obtain ⟨hzero, hmain⟩ :=
      mckayWormaldLemma35_W_targetFiber_card_eq_zero_of_capacity
        R w hw'.1 hw'.2 hiell hidouble hit hbad
    exact ⟨hbad, hzero, hmain⟩

/-- Under the dichotomy of `mckayWormaldLemma35_W_capacity_split_of_anchor`, the sums over `W(R)`
of the fibre sizes, weights and main terms equal the sums over the vertices with two residual
ports. -/
theorem mckayWormaldLemma35_W_capacity_split_sum_support
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (hsplit :
      ∀ w ∈ mckayWormaldLemma35W R,
        (2 ≤ d - 2 * R.1.degree w ∧
            0 < Fintype.card
              (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w))) ∨
          (d - 2 * R.1.degree w < 2 ∧
            Fintype.card
              (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)) = 0 ∧
            mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph R.1)
                (mckayWormaldDoubleEdgeMultigraph v w)
                (fun _ : Fin n => d) = 0)) :
    let Wpos := (mckayWormaldLemma35W R).filter
      (fun w => 2 ≤ d - 2 * R.1.degree w)
    let N : Fin n → ℝ := fun w =>
      Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun w =>
      ((d - 2 * R.1.degree w : ℕ) : ℝ) *
        (((d - 2 * R.1.degree w : ℕ) - 1 : ℕ) : ℝ)
    let A : Fin n → ℝ := fun w =>
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph R.1)
        (mckayWormaldDoubleEdgeMultigraph v w)
        (fun _ : Fin n => d)
    (∑ w ∈ mckayWormaldLemma35W R, N w = ∑ w ∈ Wpos, N w) ∧
      (∑ w ∈ mckayWormaldLemma35W R, p w = ∑ w ∈ Wpos, p w) ∧
      (∑ w ∈ mckayWormaldLemma35W R, A w = ∑ w ∈ Wpos, A w) := by
  dsimp only
  let Wpos := (mckayWormaldLemma35W R).filter
    (fun w => 2 ≤ d - 2 * R.1.degree w)
  let N : Fin n → ℝ := fun w =>
    Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
  let p : Fin n → ℝ := fun w =>
    ((d - 2 * R.1.degree w : ℕ) : ℝ) *
      (((d - 2 * R.1.degree w : ℕ) - 1 : ℕ) : ℝ)
  let A : Fin n → ℝ := fun w =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R.1)
      (mckayWormaldDoubleEdgeMultigraph v w)
      (fun _ : Fin n => d)
  change
    (∑ w ∈ mckayWormaldLemma35W R, N w = ∑ w ∈ Wpos, N w) ∧
      (∑ w ∈ mckayWormaldLemma35W R, p w = ∑ w ∈ Wpos, p w) ∧
      (∑ w ∈ mckayWormaldLemma35W R, A w = ∑ w ∈ Wpos, A w)
  have hsubset : Wpos ⊆ mckayWormaldLemma35W R := by
    intro w hw
    exact (Finset.mem_filter.mp hw).1
  have hnotcap : ∀ w ∈ mckayWormaldLemma35W R, w ∉ Wpos →
      d - 2 * R.1.degree w < 2 := by
    intro w hw hwp
    have hnot : ¬ 2 ≤ d - 2 * R.1.degree w := by
      intro hcap
      exact hwp (Finset.mem_filter.mpr ⟨hw, hcap⟩)
    omega
  have hNzero : ∀ w ∈ mckayWormaldLemma35W R, w ∉ Wpos → N w = 0 := by
    intro w hw hwp
    rcases hsplit w hw with hpos | hzero
    · exact (hwp (Finset.mem_filter.mpr ⟨hw, hpos.1⟩)).elim
    · dsimp [N]
      exact_mod_cast hzero.2.1
  have hpzero : ∀ w ∈ mckayWormaldLemma35W R, w ∉ Wpos → p w = 0 := by
    intro w hw hwp
    have hsmall := hnotcap w hw hwp
    have hq : d - 2 * R.1.degree w = 0 ∨ d - 2 * R.1.degree w = 1 := by
      omega
    dsimp [p]
    rcases hq with hq | hq <;> simp [hq]
  have hAzero : ∀ w ∈ mckayWormaldLemma35W R, w ∉ Wpos → A w = 0 := by
    intro w hw hwp
    rcases hsplit w hw with hpos | hzero
    · exact (hwp (Finset.mem_filter.mpr ⟨hw, hpos.1⟩)).elim
    · exact hzero.2.2
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.sum_subset hsubset (fun w hw hwp => hNzero w hw hwp)).symm
  · exact (Finset.sum_subset hsubset (fun w hw hwp => hpzero w hw hwp)).symm
  · exact (Finset.sum_subset hsubset (fun w hw hwp => hAzero w hw hwp)).symm

/-- Reciprocal aggregation: if `S₀ / N(x) = P / p(x) · (1 + δ_x)` with `|δ_x| ≤ ε` for positive
`N`, `p`, then `S₀ / ∑ N(x) = P / ∑ p(x) · (1 + η)` with `|η| ≤ ε / (1 - 2ε)`. -/
theorem mckayWormaldLemma35_reciprocal_sum_relativeError
    {α : Type*} (S : Finset α) (N p : α → ℝ) (S₀ P ε : ℝ)
    (hN : ∀ x ∈ S, 0 < N x)
    (hp : ∀ x ∈ S, 0 < p x)
    (hS₀ : 0 < S₀)
    (hP : 0 < P)
    (hPsum : 0 < ∑ x ∈ S, p x)
    (hε0 : 0 ≤ ε)
    (hεsmall : 2 * ε < 1)
    (hpoint : ∀ x ∈ S, ∃ δ : ℝ,
      S₀ / N x = P / p x * (1 + δ) ∧ |δ| ≤ ε) :
    ∃ η : ℝ,
      S₀ / (∑ x ∈ S, N x) =
        P / (∑ x ∈ S, p x) * (1 + η) ∧
      |η| ≤ ε / (1 - 2 * ε) := by
  have hpoint' : ∀ x, ∃ δ : ℝ,
      x ∈ S → (S₀ / N x = P / p x * (1 + δ) ∧ |δ| ≤ ε) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨δ, hδeq, hδbound⟩ := hpoint x hx
      exact ⟨δ, fun _ => ⟨hδeq, hδbound⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose δ hδeq hδbound using hpoint'
  have h1ε : 0 < 1 - ε := by linarith
  have hδden : ∀ x ∈ S, 0 < 1 + δ x := by
    intro x hx
    have hlow := (abs_le.mp (hδbound x hx)).1
    linarith
  let rho : α → ℝ := fun x => -δ x / (1 + δ x)
  have hrhobound : ∀ x ∈ S, |rho x| ≤ ε / (1 - ε) := by
    intro x hx
    have hden := hδden x hx
    change |(-δ x / (1 + δ x))| ≤ ε / (1 - ε)
    rw [abs_div, abs_neg, abs_of_pos hden]
    apply le_trans (div_le_div_of_nonneg_right (hδbound x hx) hden.le)
    apply div_le_div_of_nonneg_left hε0 h1ε
    linarith [((abs_le.mp (hδbound x hx)).1)]
  have hNx : ∀ x ∈ S, N x = (S₀ / P) * p x * (1 + rho x) := by
    intro x hx
    have hEq := hδeq x hx
    have hden : 1 + δ x ≠ 0 := ne_of_gt (hδden x hx)
    have hNx' : N x * (1 + δ x) * P = S₀ * p x := by
      field_simp [(hN x hx).ne', (hp x hx).ne', hP.ne'] at hEq ⊢
      nlinarith [hEq]
    change N x = (S₀ / P) * p x * (1 + (-δ x / (1 + δ x)))
    field_simp [hP.ne', hden]
    nlinarith [hNx']
  let rhobar : ℝ := (∑ x ∈ S, p x * rho x) / (∑ x ∈ S, p x)
  have hrhobar : |rhobar| ≤ ε / (1 - ε) := by
    have hsumAbs :
        |∑ x ∈ S, p x * rho x| ≤
          ∑ x ∈ S, p x * |rho x| := by
      calc
        |∑ x ∈ S, p x * rho x| ≤
            ∑ x ∈ S, |p x * rho x| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x ∈ S, p x * |rho x| := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [abs_mul, abs_of_pos (hp x hx)]
    have hweighted :
        (∑ x ∈ S, p x * |rho x|) ≤
          (ε / (1 - ε)) * (∑ x ∈ S, p x) := by
      calc
        (∑ x ∈ S, p x * |rho x|) ≤
            ∑ x ∈ S, p x * (ε / (1 - ε)) := by
          apply Finset.sum_le_sum
          intro x hx
          exact mul_le_mul_of_nonneg_left (hrhobound x hx) (le_of_lt (hp x hx))
        _ = (ε / (1 - ε)) * (∑ x ∈ S, p x) := by
          rw [← Finset.sum_mul]
          ring
    dsimp [rhobar]
    rw [abs_div, abs_of_pos hPsum]
    apply (div_le_iff₀ hPsum).2
    calc
      |∑ x ∈ S, p x * rho x| ≤ ∑ x ∈ S, p x * |rho x| := hsumAbs
      _ ≤ (ε / (1 - ε)) * (∑ x ∈ S, p x) := hweighted
  have hsumN_eq :
      (∑ x ∈ S, N x) =
        (S₀ / P) * (∑ x ∈ S, p x) * (1 + rhobar) := by
    calc
      (∑ x ∈ S, N x) =
          ∑ x ∈ S, ((S₀ / P) * p x * (1 + rho x)) := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hNx x hx
      _ = (S₀ / P) * (∑ x ∈ S, p x * (1 + rho x)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ = (S₀ / P) * ((∑ x ∈ S, p x) + ∑ x ∈ S, p x * rho x) := by
            congr 1
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ = (S₀ / P) * (∑ x ∈ S, p x) * (1 + rhobar) := by
            dsimp [rhobar]
            field_simp [hPsum.ne']
  let eta : ℝ := -rhobar / (1 + rhobar)
  have hsmall : 0 < 1 - ε / (1 - ε) := by
    apply sub_pos.mpr
    rw [div_lt_one h1ε]
    linarith
  have hdenLower : 1 - ε / (1 - ε) ≤ 1 + rhobar := by
    have hlow := (abs_le.mp hrhobar).1
    linarith
  have hetaDen : 0 < 1 + rhobar := lt_of_lt_of_le hsmall hdenLower
  refine ⟨eta, ?_, ?_⟩
  · have hratio :
        S₀ / (∑ x ∈ S, N x) =
          P / (∑ x ∈ S, p x) * (1 / (1 + rhobar)) := by
      rw [hsumN_eq]
      field_simp [hS₀.ne', hP.ne', hPsum.ne', hetaDen.ne']
    calc
      S₀ / (∑ x ∈ S, N x) =
          P / (∑ x ∈ S, p x) * (1 / (1 + rhobar)) := hratio
      _ = P / (∑ x ∈ S, p x) * (1 + eta) := by
        dsimp [eta]
        field_simp [hetaDen.ne']
        ring
  · have hdenLowerPos : 0 < 1 - ε / (1 - ε) := hsmall
    dsimp [eta]
    rw [abs_div, abs_neg, abs_of_pos hetaDen]
    apply (div_le_iff₀ hetaDen).2
    calc
      |rhobar| ≤ ε / (1 - ε) := hrhobar
      _ = (ε / (1 - 2 * ε)) * (1 - ε / (1 - ε)) := by
        have hden2 : 0 < 1 - 2 * ε := by linarith
        have hden2' : 0 < 1 - ε * 2 := by linarith
        field_simp [h1ε.ne', hden2.ne', hden2'.ne']
        ring_nf
      _ ≤ (ε / (1 - 2 * ε)) * (1 + rhobar) := by
        apply mul_le_mul_of_nonneg_left hdenLower
        exact div_nonneg hε0 (by linarith)

/-- The version of `mckayWormaldLemma35_X_zeroSafe_signedAggregate` for a denominator edge `vw`
with `v ≠ w` in either order. -/
theorem mckayWormaldLemma35_X_zeroSafe_signedAggregate_ne
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvw : v ≠ w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hscale : 2 * R.1.edgeFinset.card + 2 ≤ M)
    (hmass : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M) :
    let N : (Fin n × Fin n) → ℝ := fun xx =>
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
    let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    ∃ C : (Fin n × Fin n) → ℝ,
      (∀ xx ∈ mckayWormaldLemma35X R,
        |C xx - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M) ∧
      (∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀) =
        (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) +
          ∑ xx ∈ mckayWormaldLemma35X R,
            ((p xx.1 * p xx.2) / (p v * p w)) *
              (C xx - 1) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let N : (Fin n × Fin n) → ℝ := fun xx =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w))
  let A : (Fin n × Fin n) → ℝ := fun xx =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R.1)
      (mckayWormaldDoubleEdgeMultigraph xx.1 xx.2)
      (fun _ : Fin n => d)
  let A₀ : ℝ :=
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R.1)
      (mckayWormaldDoubleEdgeMultigraph v w)
      (fun _ : Fin n => d)
  have hidoubleDen' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidoubleDen
  have hdenPorts := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R hvw hRvw hiell hidoubleDen' hit hfiberDen
  have hqx : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.1
  have hqx' : 2 ≤ d - 2 * R.1.degree w := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.2
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw : 0 < p w := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hp₀ : 0 < p v * p w := mul_pos hpv hpw
  have hA₀pos := mckayWormaldLemma35_doubleProfile_mainTerm_pos_of_capacity_ne
    R.1 v w hvw hRvw hqx hqx' hport hscale
  have hA₀ : 0 < A₀ := by
    simpa [A₀] using hA₀pos
  have hN₀ : 0 < N₀ := by
    dsimp [N₀]
    exact_mod_cast hfiberDen
  have hmain : ∀ xx ∈ mckayWormaldLemma35X R,
      A xx * (p v * p w) = A₀ * (p xx.1 * p xx.2) := by
    simpa only [A, A₀, p] using
      (mckayWormaldLemma35_X_endpoint_mainTerm_relation_ne R w hvw hRvw)
  obtain ⟨C, hCbound, hCratio⟩ :=
    mckayWormaldLemma35_X_zeroSafe_correctionFunction_ne
      R w hvw hRvw hiell hidoubleDen hit hfiberDen hM hport hg hscale
      hmass hsmall
  have hsum := mckayWormaldLemma35_signedRatio_sum_eq_portMain_plus_signedError
    (mckayWormaldLemma35X R) N N₀ A A₀
    (fun xx : Fin n × Fin n => p xx.1 * p xx.2) (p v * p w) C 1
    (ne_of_gt hp₀) (ne_of_gt hA₀) (by norm_num) hmain hCratio
  refine ⟨C, hCbound, ?_⟩
  simpa only [N, N₀, A, A₀, p, div_one] using hsum

/-- The version of `mckayWormaldLemma35_X_zeroSafe_signedError_bound` for `v ≠ w` in either
order. -/
theorem mckayWormaldLemma35_X_zeroSafe_signedError_bound_ne
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvw : v ≠ w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hscale : 2 * R.1.edgeFinset.card + 2 ≤ M)
    (hmass : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M) :
    let N : (Fin n × Fin n) → ℝ := fun xx =>
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
    let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    ∃ C : (Fin n × Fin n) → ℝ,
      (∀ xx ∈ mckayWormaldLemma35X R,
        |C xx - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M) ∧
      |(∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w)| ≤
        ∑ xx ∈ mckayWormaldLemma35X R,
          ((p xx.1 * p xx.2) / (p v * p w)) *
            (80 * (mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
              (fun _ : Fin n => d) : ℝ) / M) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let N : (Fin n × Fin n) → ℝ := fun xx =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w))
  have hidoubleDen' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidoubleDen
  have hdenPorts := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R hvw hRvw hiell hidoubleDen' hit hfiberDen
  have hqx : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.1
  have hqx' : 2 ≤ d - 2 * R.1.degree w := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.2
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw : 0 < p w := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hp₀ : 0 < p v * p w := mul_pos hpv hpw
  have hp : ∀ u : Fin n, 0 ≤ p u := by
    intro u
    dsimp [p]
    apply mul_nonneg
    · exact_mod_cast (Nat.zero_le (d - 2 * R.1.degree u))
    · exact_mod_cast (Nat.zero_le ((d - 2 * R.1.degree u) - 1))
  obtain ⟨C, hCbound, hsum⟩ :=
    mckayWormaldLemma35_X_zeroSafe_signedAggregate_ne
      R w hvw hRvw hiell hidoubleDen hit hfiberDen hM hport hg hscale
      hmass hsmall
  refine ⟨C, hCbound, ?_⟩
  have hweight : ∀ xx ∈ mckayWormaldLemma35X R,
      0 ≤ (p xx.1 * p xx.2) / (p v * p w) := by
    intro xx hxx
    exact div_nonneg (mul_nonneg (hp xx.1) (hp xx.2)) hp₀.le
  have hdiff :
      (∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) =
        ∑ xx ∈ mckayWormaldLemma35X R,
          ((p xx.1 * p xx.2) / (p v * p w)) * (C xx - 1) := by
    rw [hsum]
    ring
  rw [hdiff]
  calc
    |∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) * (C xx - 1)| ≤
        ∑ xx ∈ mckayWormaldLemma35X R,
          |((p xx.1 * p xx.2) / (p v * p w)) * (C xx - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) * |C xx - 1| := by
      apply Finset.sum_congr rfl
      intro xx hxx
      rw [abs_mul, abs_of_nonneg (hweight xx hxx)]
    _ ≤ ∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) *
          (80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M) := by
      apply Finset.sum_le_sum
      intro xx hxx
      exact mul_le_mul_of_nonneg_left (hCbound xx hxx) (hweight xx hxx)

/-- The version of `mckayWormaldLemma35_X_collisionScale_weighted_sum_le` for `v ≠ w` in either
order. -/
theorem mckayWormaldLemma35_X_collisionScale_weighted_sum_le_ne
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvw : v ≠ w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    (∑ xx ∈ mckayWormaldLemma35X R,
      ((p xx.1 * p xx.2) / (p v * p w)) *
        (mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) : ℝ)) ≤
      ((4 * (g * (g + ell)) : ℕ) : ℝ) *
        ∑ xx ∈ mckayWormaldLemma35X R,
          (p xx.1 * p xx.2) / (p v * p w) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  have hidoubleDen' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidoubleDen
  have hdenPorts := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R hvw hRvw hiell hidoubleDen' hit hfiberDen
  have hqx : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.1
  have hqx' : 2 ≤ d - 2 * R.1.degree w := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.2
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw : 0 < p w := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hp₀ : 0 < p v * p w := mul_pos hpv hpw
  have hp : ∀ u : Fin n, 0 ≤ p u := by
    intro u
    dsimp [p]
    apply mul_nonneg
    · exact_mod_cast (Nat.zero_le (d - 2 * R.1.degree u))
    · exact_mod_cast (Nat.zero_le ((d - 2 * R.1.degree u) - 1))
  have hweight : ∀ xx ∈ mckayWormaldLemma35X R,
      0 ≤ (p xx.1 * p xx.2) / (p v * p w) := by
    intro xx hxx
    exact div_nonneg (mul_nonneg (hp xx.1) (hp xx.2)) hp₀.le
  have hpointwise : ∀ xx ∈ mckayWormaldLemma35X R,
      (mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
        (fun _ : Fin n => d) : ℝ) ≤
        ((4 * (g * (g + ell)) : ℕ) : ℝ) := by
    intro xx hxx
    have hscale :=
      mckayWormaldLemma35_X_collisionScale_le_four_degreeScale
        R.1 v w xx.1 xx.2 hg
    have hscale' :
        mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) ≤
          4 * (g * (g + ell)) := by
      simpa [g, ell] using hscale
    exact_mod_cast hscale'
  calc
    (∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) *
          (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ)) ≤
        ∑ xx ∈ mckayWormaldLemma35X R,
          ((p xx.1 * p xx.2) / (p v * p w)) *
            ((4 * (g * (g + ell)) : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro xx hxx
      exact mul_le_mul_of_nonneg_left (hpointwise xx hxx) (hweight xx hxx)
    _ = ((4 * (g * (g + ell)) : ℕ) : ℝ) *
          ∑ xx ∈ mckayWormaldLemma35X R,
            (p xx.1 * p xx.2) / (p v * p w) := by
      rw [← Finset.sum_mul]
      ring

/-- The version of `mckayWormaldLemma35_X_normalized_exclusion_bound` for `v ≠ w` in either
order. -/
theorem mckayWormaldLemma35_X_normalized_exclusion_bound_ne
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvw : v ≠ w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w))) :
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let T : ℝ := ∑ u : Fin n, p u
    0 ≤ T ^ 2 / (2 * (p v * p w)) -
        (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
          (p v * p w) ∧
      T ^ 2 / (2 * (p v * p w)) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) ≤
        (3 * (d : ℝ) ^ 2 * T +
          2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2) /
          (2 * (p v * p w)) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let T : ℝ := ∑ u : Fin n, p u
  have hidoubleDen' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidoubleDen
  have hdenPorts := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R hvw hRvw hiell hidoubleDen' hit hfiberDen
  have hqx : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.1
  have hqx' : 2 ≤ d - 2 * R.1.degree w := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.2
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw : 0 < p w := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hp₀ : 0 < p v * p w := mul_pos hpv hpw
  have hden : 0 < 2 * (p v * p w) := mul_pos (by norm_num) hp₀
  have hEx :
      0 ≤ T ^ 2 - 2 * ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2 ∧
      T ^ 2 - 2 * ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2 ≤
        3 * (d : ℝ) ^ 2 * T +
          2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2 := by
    simpa [T, p, mckayWormaldLemma35ResidualPortFactor,
      Nat.cast_descFactorial_two, mul_comm, mul_left_comm, mul_assoc] using
      (mckayWormaldLemma35_X_residualPortFactor_exclusion_bound R)
  let S : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
  have hEx' :
      0 ≤ T ^ 2 - 2 * S ∧
      T ^ 2 - 2 * S ≤
        3 * (d : ℝ) ^ 2 * T +
          2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2 := by
    simpa only [S] using hEx
  have hnormalize :
      T ^ 2 / (2 * (p v * p w)) - S / (p v * p w) =
        (T ^ 2 - 2 * S) / (2 * (p v * p w)) := by
    field_simp [ne_of_gt hp₀]
  constructor
  · rw [show
      T ^ 2 / (2 * (p v * p w)) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) =
        T ^ 2 / (2 * (p v * p w)) - S / (p v * p w) by rfl]
    rw [hnormalize]
    exact div_nonneg hEx'.1 hden.le
  · rw [show
      T ^ 2 / (2 * (p v * p w)) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) =
        T ^ 2 / (2 * (p v * p w)) - S / (p v * p w) by rfl]
    rw [hnormalize]
    exact div_le_div_of_nonneg_right hEx'.2 hden.le

/-- The version of `mckayWormaldLemma35_X_zeroSafe_scaledError_bound` for `v ≠ w` in either
order. -/
theorem mckayWormaldLemma35_X_zeroSafe_scaledError_bound_ne
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvw : v ≠ w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hscale : 2 * R.1.edgeFinset.card + 2 ≤ M)
    (hmass : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M) :
    let N : (Fin n × Fin n) → ℝ := fun xx =>
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
    let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let T : ℝ := ∑ u : Fin n, p u
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    ∃ C : (Fin n × Fin n) → ℝ,
      (∀ xx ∈ mckayWormaldLemma35X R,
        |C xx - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M) ∧
      |(∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w)| ≤
        (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
          (T ^ 2 / (2 * (p v * p w))) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let T : ℝ := ∑ u : Fin n, p u
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let N : (Fin n × Fin n) → ℝ := fun xx =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w))
  obtain ⟨C, hCbound, herr⟩ :=
    mckayWormaldLemma35_X_zeroSafe_signedError_bound_ne
      R w hvw hRvw hiell hidoubleDen hit hfiberDen hM hport hg hscale
      hmass hsmall
  have hweighted :
      (∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) *
          (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ)) ≤
        ((4 * (g * (g + ell)) : ℕ) : ℝ) *
          ∑ xx ∈ mckayWormaldLemma35X R,
            (p xx.1 * p xx.2) / (p v * p w) := by
    simpa [p, g, ell] using
      (mckayWormaldLemma35_X_collisionScale_weighted_sum_le_ne
        R w hvw hRvw hiell hidoubleDen hit hfiberDen hg)
  have hnormalized :
      0 ≤ T ^ 2 / (2 * (p v * p w)) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) ∧
      T ^ 2 / (2 * (p v * p w)) -
          (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
            (p v * p w) ≤
        (3 * (d : ℝ) ^ 2 * T +
          2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2) /
          (2 * (p v * p w)) := by
    simpa [p, T] using
      (mckayWormaldLemma35_X_normalized_exclusion_bound_ne
        R w hvw hRvw hiell hidoubleDen hit hfiberDen)
  have hSle :
      (∑ xx ∈ mckayWormaldLemma35X R,
        (p xx.1 * p xx.2) / (p v * p w)) ≤
        T ^ 2 / (2 * (p v * p w)) := by
    have h := sub_nonneg.mp hnormalized.1
    rw [← Finset.sum_div]
    exact h
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have h80 : (0 : ℝ) ≤ 80 := by norm_num
  have hcoef : 0 ≤ (80 : ℝ) / M := div_nonneg h80 hMreal.le
  have hK : 0 ≤ ((4 * (g * (g + ell)) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.zero_le (4 * (g * (g + ell))))
  have herrorScale :
      (∑ xx ∈ mckayWormaldLemma35X R,
        ((p xx.1 * p xx.2) / (p v * p w)) *
          (80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M)) ≤
        ((80 : ℝ) / M) *
          (((4 * (g * (g + ell)) : ℕ) : ℝ) *
            ∑ xx ∈ mckayWormaldLemma35X R,
              (p xx.1 * p xx.2) / (p v * p w)) := by
    calc
      (∑ xx ∈ mckayWormaldLemma35X R,
          ((p xx.1 * p xx.2) / (p v * p w)) *
            (80 * (mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
              (fun _ : Fin n => d) : ℝ) / M)) =
          ((80 : ℝ) / M) *
            ∑ xx ∈ mckayWormaldLemma35X R,
              ((p xx.1 * p xx.2) / (p v * p w)) *
                (mckayWormaldLoopUpperCollisionScale
                  (mckayWormaldLoopedSimpleGraphSupport
                    ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
                  (fun _ : Fin n => d) : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro xx hxx
            ring
      _ ≤ ((80 : ℝ) / M) *
          (((4 * (g * (g + ell)) : ℕ) : ℝ) *
            ∑ xx ∈ mckayWormaldLemma35X R,
              (p xx.1 * p xx.2) / (p v * p w)) := by
            exact mul_le_mul_of_nonneg_left hweighted hcoef
  refine ⟨C, hCbound, ?_⟩
  calc
    |(∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀) -
        (∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2) /
          (p v * p w)| ≤
        ∑ xx ∈ mckayWormaldLemma35X R,
          ((p xx.1 * p xx.2) / (p v * p w)) *
            (80 * (mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
              (fun _ : Fin n => d) : ℝ) / M) := by
          simpa only [N, N₀, p] using herr
    _ ≤ ((80 : ℝ) / M) *
          (((4 * (g * (g + ell)) : ℕ) : ℝ) *
            ∑ xx ∈ mckayWormaldLemma35X R,
              (p xx.1 * p xx.2) / (p v * p w)) := herrorScale
    _ ≤ ((80 : ℝ) / M) *
          (((4 * (g * (g + ell)) : ℕ) : ℝ) *
            (T ^ 2 / (2 * (p v * p w)))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSle hK) hcoef
    _ = (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
          (T ^ 2 / (2 * (p v * p w))) := by ring

/-- The version of `mckayWormaldLemma35_X_zeroSafe_relativeError_of_positiveNumerator` for
`v ≠ w` in either order. -/
theorem mckayWormaldLemma35_X_zeroSafe_relativeError_of_positiveNumerator_ne
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvw : v ≠ w) (hRvw : ¬ R.1.Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidoubleDen : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiberDen : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hscale : 2 * R.1.edgeFinset.card + 2 ≤ M)
    (hmass : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M)
    (hP : 0 < ∑ xx ∈ mckayWormaldLemma35X R,
      (((d - 2 * R.1.degree xx.1 : ℕ) : ℝ) *
        (((d - 2 * R.1.degree xx.1 : ℕ) - 1 : ℕ) : ℝ)) *
      (((d - 2 * R.1.degree xx.2 : ℕ) : ℝ) *
        (((d - 2 * R.1.degree xx.2 : ℕ) - 1 : ℕ) : ℝ))) :
    let N : (Fin n × Fin n) → ℝ := fun xx =>
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
    let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let T : ℝ := ∑ u : Fin n, p u
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    let S : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀
    let P : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
    let ε : ℝ := 80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M
    ∃ δ : ℝ,
      S = (P / (p v * p w)) * (1 + δ) ∧
        |δ| ≤ ε * (T ^ 2 / (2 * P)) := by
  dsimp only
  let N : (Fin n × Fin n) → ℝ := fun xx =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w))
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let T : ℝ := ∑ u : Fin n, p u
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let S : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, N xx / N₀
  let P : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
  let ε : ℝ := 80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M
  have hP' : 0 < P := by
    simpa [P, p] using hP
  have hidoubleDen' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidoubleDen
  have hdenPorts := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R hvw hRvw hiell hidoubleDen' hit hfiberDen
  have hqx : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.1
  have hqx' : 2 ≤ d - 2 * R.1.degree w := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hdenPorts.2
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw : 0 < p w := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hpvw : 0 < p v * p w := mul_pos hpv hpw
  let B : ℝ := P / (p v * p w)
  let H : ℝ := T ^ 2 / (2 * (p v * p w))
  have hB : 0 < B := by
    dsimp [B]
    exact div_pos hP' hpvw
  obtain ⟨_, _, herr⟩ :=
    mckayWormaldLemma35_X_zeroSafe_scaledError_bound_ne
      R w hvw hRvw hiell hidoubleDen hit hfiberDen hM hport hg hscale
      hmass hsmall
  have herr' : |S - B| ≤ ε * H := by
    change |S - B| ≤ ε * H at herr
    exact herr
  refine ⟨(S - B) / B, ?_, ?_⟩
  · change S = B * (1 + (S - B) / B)
    field_simp [ne_of_gt hB]
    ring
  · have hquot : |(S - B) / B| = |S - B| / B := by
      rw [abs_div, abs_of_pos hB]
    rw [hquot]
    have hbound : |S - B| / B ≤ (ε * H) / B :=
      div_le_div_of_nonneg_right herr' hB.le
    calc
      |S - B| / B ≤ (ε * H) / B := hbound
      _ = ε * (T ^ 2 / (2 * P)) := by
        dsimp [B, H]
        field_simp [ne_of_gt hP', ne_of_gt hpvw]
end
end
end Games.FeigeKilian
