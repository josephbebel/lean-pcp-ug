import Games.FeigeKilian.McKayWormald.Lemma35.FixedResidualCorrection
import Games.FeigeKilian.McKayWormald.Lemma35.TargetFiberPositivity

/-!
# McKay--Wormald: the signed `X(R)` summand, with zero-capacity terms

In the proof of Lemma 3.5 of McKay--Wormald (*Asymptotic enumeration by degree sequence of graphs
with degrees `o(n^(1/2))`*), each summand `N(xx') / N₀` of the `X(R)` aggregate is written as
`A(xx') c / A(vw)` with a correction factor `|c - 1| ≤ 80 Γ / M`. This file proves it in the two
cases: when both endpoints of `xx'` have two residual ports (the signed four-factor correction
is used), and when one endpoint has fewer (then both sides vanish and `c = 1`). Theorems with
suffix `_ne` allow the denominator edge `vw` in either orientation.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- For `v < w` with `vw ∉ R`, the doubled-edge main terms satisfy
`A(xx') · p(v)p(w) = A(vw) · p(x)p(x')` for every `xx' ∈ X(R)`. -/
theorem mckayWormaldLemma35_X_endpoint_mainTerm_relation
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvwlt : v < w) (hRvw : ¬ R.1.Adj v w) :
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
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
    ∀ xx ∈ mckayWormaldLemma35X R,
      A xx * (p v * p w) = A₀ * (p xx.1 * p xx.2) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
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
  intro xx hxx
  rcases Finset.mem_filter.mp hxx with ⟨_, hxxlt, _, _, hRxx⟩
  have h := mckayWormaldLemma35_doubleProfile_mainTerm_endpoint_product_ne
    (d := d) R.1 v w xx.1 xx.2 (ne_of_lt hvwlt) (ne_of_lt hxxlt) hRvw hRxx
  simpa only [A, A₀, p] using h.symm

/-- The version of `mckayWormaldLemma35_X_endpoint_mainTerm_relation` for `v ≠ w` in either
order. -/
theorem mckayWormaldLemma35_X_endpoint_mainTerm_relation_ne
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w : Fin n)
    (hvw : v ≠ w) (hRvw : ¬ R.1.Adj v w) :
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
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
    ∀ xx ∈ mckayWormaldLemma35X R,
      A xx * (p v * p w) = A₀ * (p xx.1 * p xx.2) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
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
  intro xx hxx
  rcases Finset.mem_filter.mp hxx with ⟨_, hxxlt, _, _, hRxx⟩
  have h := mckayWormaldLemma35_doubleProfile_mainTerm_endpoint_product_ne
    (d := d) R.1 v w xx.1 xx.2 hvw (ne_of_lt hxxlt) hRvw hRxx
  simpa only [A, A₀, p] using h.symm

/-- One summand of the `X(R)` aggregate, for `v < w` and a nonempty fibre over `R + vw`: for each
`xx' ∈ X(R)` there is `c` with `N(xx') / N₀ = A(xx') c / A(vw)` and `|c - 1| ≤ 80 Γ(xx') / M`. -/
theorem mckayWormaldLemma35_X_zeroSafe_signedSummand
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
    (hmass : ∀ yy ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge yy.1 yy.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ yy ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge yy.1 yy.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M)
    (xx : Fin n × Fin n) (hxx : xx ∈ mckayWormaldLemma35X R) :
    ∃ c : ℝ,
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ) /
          (Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w)) : ℝ) =
        (mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph R.1)
          (mckayWormaldDoubleEdgeMultigraph xx.1 xx.2)
          (fun _ : Fin n => d) * c) /
          (mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph R.1)
            (mckayWormaldDoubleEdgeMultigraph v w)
            (fun _ : Fin n => d) * 1) ∧
      |c - 1| ≤
        80 * (mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) : ℝ) / M := by
  let N : (Fin n × Fin n) → ℝ := fun yy =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge yy.1 yy.2)) : ℝ)
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w))
  let A : (Fin n × Fin n) → ℝ := fun yy =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R.1)
      (mckayWormaldDoubleEdgeMultigraph yy.1 yy.2)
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
  have hA₀pos := mckayWormaldLemma35_doubleProfile_mainTerm_pos_of_capacity
    R.1 v w hvwlt hRvw hqx hqx' hport hscale
  have hA₀ : 0 < A₀ := by
    simpa [A₀] using hA₀pos
  have hN₀ : 0 < N₀ := by
    dsimp [N₀]
    exact_mod_cast hfiberDen
  have hlocal : ∀ xx ∈ mckayWormaldLemma35X R, ∃ c : ℝ,
      N xx / N₀ = (A xx * c) / (A₀ * 1) ∧
        |c - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M := by
    intro xx hxx
    rcases Finset.mem_filter.mp hxx with ⟨_, hxxlt, hxv, hx'v, hRxx⟩
    have hxxne : xx.1 ≠ xx.2 := ne_of_lt hxxlt
    have hD1xx : ¬ (R.1 ⊔ SimpleGraph.edge v w).Adj xx.1 xx.2 := by
      intro h
      rw [SimpleGraph.sup_adj] at h
      rcases h with h | h
      · exact hRxx h
      · rcases (SimpleGraph.edge_adj v w xx.1 xx.2).mp h |>.1 with h | h
        · exact hxv h.1
        · exact hx'v h.2
    have hD2vw : ¬ (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).Adj v w := by
      intro h
      rw [SimpleGraph.sup_adj] at h
      rcases h with h | h
      · exact hRvw h
      · rcases (SimpleGraph.edge_adj xx.1 xx.2 v w).mp h |>.1 with h | h
        · exact hxv h.1.symm
        · exact hx'v h.1.symm
    have hcardTarget :
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card =
          (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := by
      rw [SimpleGraph.card_edgeFinset_sup_edge R.1 hRxx hxxne,
        SimpleGraph.card_edgeFinset_sup_edge R.1 hRvw (ne_of_lt hvwlt)]
    have hidoubleTarget : (i.2.1.1 : ℕ) =
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card :=
      hidoubleDen.trans hcardTarget.symm
    by_cases hqx : 2 ≤ d - 2 * R.1.degree xx.1
    · by_cases hqx' : 2 ≤ d - 2 * R.1.degree xx.2
      · have hfiberNum := mckayWormaldLemma35_targetFiber_card_pos_of_capacity
          i R.1 v w xx.1 xx.2 hvwlt hxxlt hRvw hRxx hD1xx hiell
          hidoubleTarget hidoubleDen hit hfiberDen hM hport hg
          (hmass xx hxx) (hsmall xx hxx) hqx hqx'
        obtain ⟨e₁, e₂, f₁, f₂, hfactor, he₁, he₂, hf₁, hf₂, hbound⟩ :=
          mckayWormaldLemma35_fixedResidual_signedCorrection_bound_of_mass
            i R.1 v w xx.1 xx.2 hvwlt hxxlt hRvw hRxx hD1xx hD2vw hiell
            hidoubleDen hidoubleTarget hit hfiberDen hfiberNum hM hport hg
            (hmass xx hxx) (hsmall xx hxx)
        let B₁ : ℝ := mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph
            (R.1 ⊔ SimpleGraph.edge xx.1 xx.2))
          (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w))
          (fun _ : Fin n => d)
        let B₂ : ℝ := mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph
            (R.1 ⊔ SimpleGraph.edge v w))
          (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge xx.1 xx.2))
          (fun _ : Fin n => d)
        let U₁ : ℝ := (1 + e₁) * (1 + B₁ * (1 + f₁))
        let U₂ : ℝ := (1 + e₂) * (1 + B₂ * (1 + f₂))
        have hdenU₂ : U₂ ≠ 0 := by
          intro hzero
          have hratioPos : 0 < N xx / N₀ := by
            dsimp [N, N₀]
            exact div_pos (by exact_mod_cast hfiberNum) (by exact_mod_cast hfiberDen)
          have hzero' :
              (1 + e₂) *
                (1 +
                  (mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph
                      (R.1 ⊔ SimpleGraph.edge v w))
                    (mckayWormaldSimpleGraphMultigraph
                    (SimpleGraph.edge xx.1 xx.2))
                    (fun _ : Fin n => d)) * (1 + f₂)) = 0 := by
            simpa only [U₂, B₂] using hzero
          have hratioZero : N xx / N₀ = 0 := by
            rcases mul_eq_zero.mp hzero' with hzero₁ | hzero₂
            · have hfactor' := hfactor
              rw [hzero₁] at hfactor'
              simp only [mul_zero, zero_mul, div_zero] at hfactor'
              exact hfactor'
            · have hfactor' := hfactor
              rw [hzero₂] at hfactor'
              simp only [mul_zero, div_zero] at hfactor'
              exact hfactor'
          linarith
        let c : ℝ := U₁ / U₂
        refine ⟨c, ?_, ?_⟩
        · have hfactor' : N xx / N₀ =
              (A xx * U₁) / (A₀ * U₂) := by
            calc
              N xx / N₀ =
                  (A xx * (1 + e₁) * (1 + B₁ * (1 + f₁))) /
                    (A₀ * (1 + e₂) * (1 + B₂ * (1 + f₂))) := by
                simpa only [N, N₀, A, A₀, B₁, B₂] using hfactor
              _ = (A xx * U₁) / (A₀ * U₂) := by
                dsimp [U₁, U₂]
                ring
          dsimp [c]
          calc
            N xx / N₀ = (A xx * U₁) / (A₀ * U₂) := hfactor'
            _ = (A xx * (U₁ / U₂)) / (A₀ * 1) := by
              field_simp [hdenU₂, ne_of_gt hA₀]
        · have hbound' : |U₁ / U₂ - 1| ≤
              80 * (mckayWormaldLoopUpperCollisionScale
                (mckayWormaldLoopedSimpleGraphSupport
                  ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
                (fun _ : Fin n => d) : ℝ) / M := by
            simpa only [U₁, U₂, B₁, B₂] using hbound
          simpa only [c] using hbound'
      · have hzero := mckayWormaldLemma35_targetFiber_card_eq_zero_of_capacity
          i R.1 xx.1 xx.2 xx.2 hxxne hRxx (Or.inr rfl) hiell hidoubleTarget hit
          (Nat.lt_of_not_ge hqx')
        refine ⟨1, ?_, ?_⟩
        rcases hzero with ⟨hzeroFiber, hzeroMain⟩
        have hNzero : N xx = 0 := by
          simpa only [N, Nat.cast_zero] using congrArg (fun z : ℕ => (z : ℝ)) hzeroFiber
        have hAzero : A xx = 0 := by
          simpa only [A] using hzeroMain
        rw [hNzero, hAzero]
        simp
        · rw [sub_self, abs_zero]
          exact div_nonneg
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            (by exact_mod_cast (Nat.zero_le M))
    · have hzero := mckayWormaldLemma35_targetFiber_card_eq_zero_of_capacity
        i R.1 xx.1 xx.2 xx.1 hxxne hRxx (Or.inl rfl) hiell hidoubleTarget hit
        (Nat.lt_of_not_ge hqx)
      refine ⟨1, ?_, ?_⟩
      rcases hzero with ⟨hzeroFiber, hzeroMain⟩
      have hNzero : N xx = 0 := by
        simpa only [N, Nat.cast_zero] using congrArg (fun z : ℕ => (z : ℝ)) hzeroFiber
      have hAzero : A xx = 0 := by
        simpa only [A] using hzeroMain
      rw [hNzero, hAzero]
      simp
      · rw [sub_self, abs_zero]
        exact div_nonneg
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (by exact_mod_cast (Nat.zero_le M))
  simpa only [N, N₀, A, A₀] using hlocal xx hxx

/-- A correction function `C` on `X(R)` with `|C(xx') - 1| ≤ 80 Γ(xx') / M` and
`N(xx') / N₀ = A(xx') C(xx') / A(vw)` for every `xx' ∈ X(R)` (for `v < w`), obtained by choosing
the factor of `mckayWormaldLemma35_X_zeroSafe_signedSummand` at each edge. -/
theorem mckayWormaldLemma35_X_zeroSafe_correctionFunction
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
    (hmass : ∀ yy ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge yy.1 yy.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ yy ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge yy.1 yy.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M) :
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
    ∃ C : (Fin n × Fin n) → ℝ,
      (∀ xx ∈ mckayWormaldLemma35X R,
        |C xx - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M) ∧
      (∀ xx ∈ mckayWormaldLemma35X R,
        N xx / N₀ = (A xx * C xx) / (A₀ * 1)) := by
  dsimp only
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
  have hlocal : ∀ xx ∈ mckayWormaldLemma35X R, ∃ c : ℝ,
      N xx / N₀ = (A xx * c) / (A₀ * 1) ∧
        |c - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M := by
    intro xx hxx
    simpa only [N, N₀, A, A₀] using
      (mckayWormaldLemma35_X_zeroSafe_signedSummand
        R w hvwlt hRvw hiell hidoubleDen hit hfiberDen hM hport hg hscale
        hmass hsmall xx hxx)
  let C : (Fin n × Fin n) → ℝ := fun xx =>
    if hxx : xx ∈ mckayWormaldLemma35X R then
      Classical.choose (hlocal xx hxx)
    else 1
  have hCbound : ∀ xx ∈ mckayWormaldLemma35X R,
      |C xx - 1| ≤
        80 * (mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) : ℝ) / M := by
    intro xx hxx
    dsimp [C]
    rw [dite_eq_left hxx]
    exact (Classical.choose_spec (hlocal xx hxx)).2
  have hCratio : ∀ xx ∈ mckayWormaldLemma35X R,
      N xx / N₀ = (A xx * C xx) / (A₀ * 1) := by
    intro xx hxx
    dsimp [C]
    rw [dite_eq_left hxx]
    exact (Classical.choose_spec (hlocal xx hxx)).1
  exact ⟨C, hCbound, hCratio⟩

/-- The version of `mckayWormaldLemma35_X_zeroSafe_signedSummand` for `v ≠ w` in either order. -/
theorem mckayWormaldLemma35_X_zeroSafe_signedSummand_ne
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
    (hmass : ∀ yy ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge yy.1 yy.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ yy ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge yy.1 yy.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M)
    (xx : Fin n × Fin n) (hxx : xx ∈ mckayWormaldLemma35X R) :
    ∃ c : ℝ,
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ) /
          (Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w)) : ℝ) =
        (mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph R.1)
          (mckayWormaldDoubleEdgeMultigraph xx.1 xx.2)
          (fun _ : Fin n => d) * c) /
          (mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph R.1)
            (mckayWormaldDoubleEdgeMultigraph v w)
            (fun _ : Fin n => d) * 1) ∧
      |c - 1| ≤
        80 * (mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) : ℝ) / M := by
  let N : (Fin n × Fin n) → ℝ := fun yy =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge yy.1 yy.2)) : ℝ)
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w))
  let A : (Fin n × Fin n) → ℝ := fun yy =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R.1)
      (mckayWormaldDoubleEdgeMultigraph yy.1 yy.2)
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
  have hA₀pos := mckayWormaldLemma35_doubleProfile_mainTerm_pos_of_capacity_ne
    R.1 v w hvw hRvw hqx hqx' hport hscale
  have hA₀ : 0 < A₀ := by
    simpa [A₀] using hA₀pos
  have hN₀ : 0 < N₀ := by
    dsimp [N₀]
    exact_mod_cast hfiberDen
  have hlocal : ∀ xx ∈ mckayWormaldLemma35X R, ∃ c : ℝ,
      N xx / N₀ = (A xx * c) / (A₀ * 1) ∧
        |c - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M := by
    intro xx hxx
    rcases Finset.mem_filter.mp hxx with ⟨_, hxxlt, hxv, hx'v, hRxx⟩
    have hxxne : xx.1 ≠ xx.2 := ne_of_lt hxxlt
    have hD1xx : ¬ (R.1 ⊔ SimpleGraph.edge v w).Adj xx.1 xx.2 := by
      intro h
      rw [SimpleGraph.sup_adj] at h
      rcases h with h | h
      · exact hRxx h
      · rcases (SimpleGraph.edge_adj v w xx.1 xx.2).mp h |>.1 with h | h
        · exact hxv h.1
        · exact hx'v h.2
    have hD2vw : ¬ (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).Adj v w := by
      intro h
      rw [SimpleGraph.sup_adj] at h
      rcases h with h | h
      · exact hRvw h
      · rcases (SimpleGraph.edge_adj xx.1 xx.2 v w).mp h |>.1 with h | h
        · exact hxv h.1.symm
        · exact hx'v h.1.symm
    have hcardTarget :
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card =
          (R.1 ⊔ SimpleGraph.edge v w).edgeFinset.card := by
      rw [SimpleGraph.card_edgeFinset_sup_edge R.1 hRxx hxxne,
        SimpleGraph.card_edgeFinset_sup_edge R.1 hRvw hvw]
    have hidoubleTarget : (i.2.1.1 : ℕ) =
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card :=
      hidoubleDen.trans hcardTarget.symm
    by_cases hqx : 2 ≤ d - 2 * R.1.degree xx.1
    · by_cases hqx' : 2 ≤ d - 2 * R.1.degree xx.2
      · have hfiberNum := mckayWormaldLemma35_targetFiber_card_pos_of_capacity_ne
          i R.1 v w xx.1 xx.2 hvw hxxlt hRvw hRxx hD1xx hiell
          hidoubleTarget hidoubleDen hit hfiberDen hM hport hg
          (hmass xx hxx) (hsmall xx hxx) hqx hqx'
        obtain ⟨e₁, e₂, f₁, f₂, hfactor, he₁, he₂, hf₁, hf₂, hbound⟩ :=
          mckayWormaldLemma35_fixedResidual_signedCorrection_bound_of_mass_ne
            i R.1 v w xx.1 xx.2 hvw hxxlt hRvw hRxx hD1xx hD2vw hiell
            hidoubleDen hidoubleTarget hit hfiberDen hfiberNum hM hport hg
            (hmass xx hxx) (hsmall xx hxx)
        let B₁ : ℝ := mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph
            (R.1 ⊔ SimpleGraph.edge xx.1 xx.2))
          (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w))
          (fun _ : Fin n => d)
        let B₂ : ℝ := mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph
            (R.1 ⊔ SimpleGraph.edge v w))
          (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge xx.1 xx.2))
          (fun _ : Fin n => d)
        let U₁ : ℝ := (1 + e₁) * (1 + B₁ * (1 + f₁))
        let U₂ : ℝ := (1 + e₂) * (1 + B₂ * (1 + f₂))
        have hdenU₂ : U₂ ≠ 0 := by
          intro hzero
          have hratioPos : 0 < N xx / N₀ := by
            dsimp [N, N₀]
            exact div_pos (by exact_mod_cast hfiberNum) (by exact_mod_cast hfiberDen)
          have hzero' :
              (1 + e₂) *
                (1 +
                  (mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph
                      (R.1 ⊔ SimpleGraph.edge v w))
                    (mckayWormaldSimpleGraphMultigraph
                    (SimpleGraph.edge xx.1 xx.2))
                    (fun _ : Fin n => d)) * (1 + f₂)) = 0 := by
            simpa only [U₂, B₂] using hzero
          have hratioZero : N xx / N₀ = 0 := by
            rcases mul_eq_zero.mp hzero' with hzero₁ | hzero₂
            · have hfactor' := hfactor
              rw [hzero₁] at hfactor'
              simp only [mul_zero, zero_mul, div_zero] at hfactor'
              exact hfactor'
            · have hfactor' := hfactor
              rw [hzero₂] at hfactor'
              simp only [mul_zero, div_zero] at hfactor'
              exact hfactor'
          linarith
        let c : ℝ := U₁ / U₂
        refine ⟨c, ?_, ?_⟩
        · have hfactor' : N xx / N₀ =
              (A xx * U₁) / (A₀ * U₂) := by
            calc
              N xx / N₀ =
                  (A xx * (1 + e₁) * (1 + B₁ * (1 + f₁))) /
                    (A₀ * (1 + e₂) * (1 + B₂ * (1 + f₂))) := by
                simpa only [N, N₀, A, A₀, B₁, B₂] using hfactor
              _ = (A xx * U₁) / (A₀ * U₂) := by
                dsimp [U₁, U₂]
                ring
          dsimp [c]
          calc
            N xx / N₀ = (A xx * U₁) / (A₀ * U₂) := hfactor'
            _ = (A xx * (U₁ / U₂)) / (A₀ * 1) := by
              field_simp [hdenU₂, ne_of_gt hA₀]
        · have hbound' : |U₁ / U₂ - 1| ≤
              80 * (mckayWormaldLoopUpperCollisionScale
                (mckayWormaldLoopedSimpleGraphSupport
                  ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
                (fun _ : Fin n => d) : ℝ) / M := by
            simpa only [U₁, U₂, B₁, B₂] using hbound
          simpa only [c] using hbound'
      · have hzero := mckayWormaldLemma35_targetFiber_card_eq_zero_of_capacity
          i R.1 xx.1 xx.2 xx.2 hxxne hRxx (Or.inr rfl) hiell hidoubleTarget hit
          (Nat.lt_of_not_ge hqx')
        refine ⟨1, ?_, ?_⟩
        rcases hzero with ⟨hzeroFiber, hzeroMain⟩
        have hNzero : N xx = 0 := by
          simpa only [N, Nat.cast_zero] using congrArg (fun z : ℕ => (z : ℝ)) hzeroFiber
        have hAzero : A xx = 0 := by
          simpa only [A] using hzeroMain
        rw [hNzero, hAzero]
        simp
        · rw [sub_self, abs_zero]
          exact div_nonneg
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            (by exact_mod_cast (Nat.zero_le M))
    · have hzero := mckayWormaldLemma35_targetFiber_card_eq_zero_of_capacity
        i R.1 xx.1 xx.2 xx.1 hxxne hRxx (Or.inl rfl) hiell hidoubleTarget hit
        (Nat.lt_of_not_ge hqx)
      refine ⟨1, ?_, ?_⟩
      rcases hzero with ⟨hzeroFiber, hzeroMain⟩
      have hNzero : N xx = 0 := by
        simpa only [N, Nat.cast_zero] using congrArg (fun z : ℕ => (z : ℝ)) hzeroFiber
      have hAzero : A xx = 0 := by
        simpa only [A] using hzeroMain
      rw [hNzero, hAzero]
      simp
      · rw [sub_self, abs_zero]
        exact div_nonneg
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (by exact_mod_cast (Nat.zero_le M))
  simpa only [N, N₀, A, A₀] using hlocal xx hxx

/-- The version of `mckayWormaldLemma35_X_zeroSafe_correctionFunction` for `v ≠ w` in either
order. -/
theorem mckayWormaldLemma35_X_zeroSafe_correctionFunction_ne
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
    (hmass : ∀ yy ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge yy.1 yy.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall : ∀ yy ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge yy.1 yy.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M) :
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
    ∃ C : (Fin n × Fin n) → ℝ,
      (∀ xx ∈ mckayWormaldLemma35X R,
        |C xx - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M) ∧
      (∀ xx ∈ mckayWormaldLemma35X R,
        N xx / N₀ = (A xx * C xx) / (A₀ * 1)) := by
  dsimp only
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
  have hlocal : ∀ xx ∈ mckayWormaldLemma35X R, ∃ c : ℝ,
      N xx / N₀ = (A xx * c) / (A₀ * 1) ∧
        |c - 1| ≤
          80 * (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d) : ℝ) / M := by
    intro xx hxx
    simpa only [N, N₀, A, A₀] using
      (mckayWormaldLemma35_X_zeroSafe_signedSummand_ne
        R w hvw hRvw hiell hidoubleDen hit hfiberDen hM hport hg hscale
        hmass hsmall xx hxx)
  let C : (Fin n × Fin n) → ℝ := fun xx =>
    if hxx : xx ∈ mckayWormaldLemma35X R then
      Classical.choose (hlocal xx hxx)
    else 1
  have hCbound : ∀ xx ∈ mckayWormaldLemma35X R,
      |C xx - 1| ≤
        80 * (mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) : ℝ) / M := by
    intro xx hxx
    dsimp [C]
    rw [dite_eq_left hxx]
    exact (Classical.choose_spec (hlocal xx hxx)).2
  have hCratio : ∀ xx ∈ mckayWormaldLemma35X R,
      N xx / N₀ = (A xx * C xx) / (A₀ * 1) := by
    intro xx hxx
    dsimp [C]
    rw [dite_eq_left hxx]
    exact (Classical.choose_spec (hlocal xx hxx)).1
  exact ⟨C, hCbound, hCratio⟩

end
end
end Games.FeigeKilian
