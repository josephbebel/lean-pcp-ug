import UniqueGames.DKKMS.AgreementTest.Hypothesis

/-!
# The DKKMS test-side lemma is false without a genericity clause on the zoom-in

The test-side lemma of §3.5 of Dinur, Khot, Kindler, Minzer and Safra (DKKMS), *Towards a Proof
of the 2-to-1 Games Conjecture?* (formalized as `UniqueGames.DKKMS.maximal_respects_sideCondition`),
says: if `F` is `(H,h)`-invariant then for any `Q` and any `(g,W)` in the `Q`-list, `W ⊇ H` and
`g|_H = h`.  This file shows that "for any `Q`" is false, and that the failure is not removed by
any of the other hypotheses the Lean statement has (`dim H + 2ℓ ≤ n`, the `τ`-recursion, and
`codim W ≤ r`).

## The obstruction

`IsInvariant` (the paper's invariant assignments, §3.5) constrains `F[L']` only for those `L'`
that lie in a class `L + H` with `L ⊓ H = ⊥`.  If `L' ⊓ H ≠ ⊥` then

```
dim (L' + H) = ℓ + dim H - dim (L' ⊓ H) < ℓ + dim H = dim (L + H),
```

so `L'` is in no such class: invariance says nothing about the `ℓ`-spaces that meet `H`
nontrivially (`inf_eq_bot_of_sup_eq`).

Now take `Q ≤ H` with `Q ≠ ⊥`.  Every `L` in the zoom window `Zoom[Q, W]` contains `Q`, hence
meets `H`, hence is one of the spaces invariance does not see.  So on the entire window `F` may
be an arbitrary table, in particular the table of a global linear function `g₁` with
`g₁|_H ≠ h`.  That table makes `(g₁, ⊤)` agree with `F` on all of the window, so it occurs, and
it is maximal because `⊤` has no strict extension.

`not_testSideNoGenericity` below is that argument, with `H = Q` one-dimensional, `h = 0`,
`r = 0`, `τ ≡ 1/2` and `V = Fin n → F₂`.

## The corrected statement

`UniqueGames.DKKMS.maximal_respects_sideCondition` assumes `Q ⊓ sc.H = ⊥`, which is the
hypothesis that makes the paper's opening step ("almost all `L` in the window meet `H'`
trivially", where `H' = W ∩ H`) true.  Its uses must supply it; in the reduction `Q` is a
uniformly random `q`-space, so all but a `2^{q + dim H - n}` fraction of the zoom-ins qualify.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

/-! ## The assignment that ignores everything invariance can see -/

section BadAssignment

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

open Boolean Grassmann
open Classical in
/-- The table that is `0` on the `ℓ`-spaces meeting `H` trivially and is the table of `g₁`
everywhere else.  Invariance for `(H, 0)` only constrains the first kind of space, so this is
`(H,0)`-invariant no matter what `g₁` is. -/
def badAssignment (ell : ℕ) (H : Submodule F2 V) (g₁ : V →ₗ[F2] F2) : Assignment ell V :=
  fun L => if (L : Submodule F2 V) ⊓ H = ⊥ then 0 else globalRes g₁ (L : Submodule F2 V)

theorem badAssignment_of_inf_eq_bot {H : Submodule F2 V} {g₁ : V →ₗ[F2] F2}
    {L : GrVertex ell V} (hL : (L : Submodule F2 V) ⊓ H = ⊥) :
    badAssignment ell H g₁ L = 0 := by
  classical
  simp [badAssignment, hL]

theorem badAssignment_of_inf_ne_bot {H : Submodule F2 V} {g₁ : V →ₗ[F2] F2}
    {L : GrVertex ell V} (hL : (L : Submodule F2 V) ⊓ H ≠ ⊥) :
    badAssignment ell H g₁ L = globalRes g₁ (L : Submodule F2 V) := by
  classical
  simp [badAssignment, hL]

variable [Module.Finite F2 V]

/-- Two `ℓ`-spaces with the same `H`-class have the same dimension, so if one of them meets `H`
trivially then so does the other.  Consequently the `L'` appearing in `IsInvariant` always
misses `H`, and the table is unconstrained on the spaces that do meet it. -/
theorem inf_eq_bot_of_sup_eq {H : Submodule F2 V} {L L' : GrVertex ell V}
    (hL : (L : Submodule F2 V) ⊓ H = ⊥)
    (hsup : (L' : Submodule F2 V) ⊔ H = (L : Submodule F2 V) ⊔ H) :
    (L' : Submodule F2 V) ⊓ H = ⊥ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (L : Submodule F2 V) H
  have h' := Submodule.finrank_sup_add_finrank_inf_eq (L' : Submodule F2 V) H
  rw [hL, finrank_bot] at h
  rw [hsup] at h'
  have hz : Module.finrank F2 ↥((L' : Submodule F2 V) ⊓ H) = 0 := by
    rw [L.2] at h
    rw [L'.2] at h'
    omega
  exact Submodule.finrank_eq_zero.1 hz

/-- `badAssignment` is `(H, 0)`-invariant, whatever `g₁` is. -/
theorem isInvariant_badAssignment (H : Submodule F2 V) (g₁ : V →ₗ[F2] F2) :
    IsInvariant (badAssignment ell H g₁) ⟨H, 0⟩ := by
  intro L hL
  refine ⟨0, by simp, fun L' hL' => ?_⟩
  rw [badAssignment_of_inf_eq_bot (inf_eq_bot_of_sup_eq hL hL'), resLE_zero]

end BadAssignment

/-! ## The statement without the genericity clause, and its refutation -/

/-- `UniqueGames.DKKMS.maximal_respects_sideCondition` with the clause `Q ⊓ sc.H = ⊥` deleted,
i.e. the paper's test-side lemma as literally stated, with the other three added hypotheses.
This proposition is false (`not_testSideNoGenericity`). -/
def TestSideNoGenericity : Prop :=
  ∀ (q r : ℕ) (τr : ℝ), 0 < τr → ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
      Module.finrank F2 V = n →
      ∀ τ : ℕ → ℝ, τ r = τr → (∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
        ∀ (F : Assignment ell V) (sc : SideCondition V), IsInvariant F sc →
          Module.finrank F2 sc.H + 2 * ell ≤ n →
          ∀ Q : Submodule F2 V, Module.finrank F2 Q = q →
            ∀ p : Pair V, p ∈ QList F τ Q → submoduleCodim p.W ≤ r →
              ∃ hle : sc.H ≤ p.W, sc.Respects hle p.g

section Refutation

variable {V : Type} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

omit [Module.Finite F2 V] in
/-- Inside the window `Zoom[Q, ⊤]` with `Q = H ≠ ⊥`, every space meets `H`, so `badAssignment`
is the table of `g₁` there and agrees with the pair `(g₁, ⊤)` everywhere. -/
theorem agreesWith_badAssignment_eq_one {H : Submodule F2 V} (hH : H ≠ ⊥) (g₁ : V →ₗ[F2] F2)
    {L : GrVertex ell V} (hL : L ∈ zoom ell H (⊤ : Submodule F2 V)) :
    agreesWith (badAssignment ell H g₁) ⟨⊤, globalRes g₁ ⊤⟩ L = 1 := by
  classical
  have hHL : H ≤ (L : Submodule F2 V) := mem_zoom_top.1 hL
  have hne : (L : Submodule F2 V) ⊓ H ≠ ⊥ := by
    rwa [inf_eq_right.2 hHL]
  have hF : badAssignment ell H g₁ L = globalRes g₁ (L : Submodule F2 V) :=
    badAssignment_of_inf_ne_bot hne
  show (if h : (L : Submodule F2 V) ≤ ⊤ then
      (if badAssignment ell H g₁ L = resLE h (globalRes g₁ ⊤) then (1 : ℝ) else 0) else 0) = 1
  rw [dite_eq_left le_top, resLE_globalRes, hF, ite_eq_left rfl]

/-- The pair `(g₁, ⊤)` occurs relative to `Q = H` with rate `1`. -/
theorem agrWith_badAssignment {H : Submodule F2 V} (hH : H ≠ ⊥) (g₁ : V →ₗ[F2] F2)
    (hQ : Module.finrank F2 H ≤ ell) (hell : ell ≤ Module.finrank F2 V) :
    agrWith (badAssignment ell H g₁) H ⟨⊤, globalRes g₁ ⊤⟩ = 1 := by
  classical
  refine avgOn_eq_one_of_forall (zoom_nonempty le_top hQ ?_) fun L hL =>
    agreesWith_badAssignment_eq_one hH g₁ hL
  simpa using hell

/-- `(g₁, ⊤)` is a maximal pair of the `H`-list, for any threshold vector with `τ 0 ≤ 1`. -/
theorem maximalQ_badAssignment {H : Submodule F2 V} (hH : H ≠ ⊥) (g₁ : V →ₗ[F2] F2)
    {τ : ℕ → ℝ} (hτ : τ 0 ≤ 1) (hQ : Module.finrank F2 H ≤ ell)
    (hell : ell ≤ Module.finrank F2 V) :
    MaximalQ (badAssignment ell H g₁) τ H ⟨⊤, globalRes g₁ ⊤⟩ := by
  constructor
  · show τ (submoduleCodim (⊤ : Submodule F2 V)) ≤ _
    rw [submoduleCodim_top, agrWith_badAssignment hH g₁ hQ hell]
    exact hτ
  · rintro p' ⟨hlt, -⟩
    exact absurd hlt (not_top_lt (a := p'.W))

end Refutation

/-- **The test-side lemma of DKKMS §3.5 is false without `Q ⊓ H = ⊥`.**

The witness: `V = Fin n → F₂`, `H = Q = span {e₀}` (one-dimensional, so `dim H + 2ℓ ≤ n` holds),
`h = 0`, `g₁ = ` the `0`-th coordinate functional, `r = 0`, `τ ≡ 1/2` (so the recursion clause is
vacuous and `codim ⊤ = 0 ≤ r`), and `F = badAssignment`.  Every hypothesis of the lemma holds;
the conclusion would force `g₁|_H = 0`, i.e. `g₁ e₀ = 0`, which is false. -/
theorem not_testSideNoGenericity : ¬ TestSideNoGenericity := by
  intro hstmt
  obtain ⟨ℓ₀, hℓ⟩ := hstmt 1 0 (1 / 2) (by norm_num)
  obtain ⟨n₀, hn⟩ := hℓ (max ℓ₀ 1) (le_max_left _ _)
  set ell := max ℓ₀ 1 with hell
  set n := max n₀ (2 * ell + 1) with hn'
  have hell1 : 1 ≤ ell := le_max_right _ _
  have hne : 2 * ell + 1 ≤ n := le_max_right _ _
  -- the ambient space
  have hrank : Module.finrank F2 (Fin n → F2) = n := by simp
  -- the distinguished vector and functional
  have hpos : 0 < n := by omega
  set i₀ : Fin n := ⟨0, hpos⟩ with hi₀
  set v : Fin n → F2 := Pi.single i₀ 1 with hv
  set g₁ : (Fin n → F2) →ₗ[F2] F2 := LinearMap.proj i₀ with hg₁
  have hgv : g₁ v = 1 := by simp [hg₁, hv]
  have hv0 : v ≠ 0 := fun hc => by simp [hc] at hgv
  set H : Submodule F2 (Fin n → F2) := Submodule.span F2 {v} with hH
  have hHrank : Module.finrank F2 H = 1 := finrank_span_singleton hv0
  have hHne : H ≠ ⊥ := fun hc => by
    rw [hc, finrank_bot] at hHrank
    exact absurd hHrank (by norm_num)
  have hvH : v ∈ H := Submodule.mem_span_singleton_self v
  -- every hypothesis of the lemma holds for this witness
  have hdim : Module.finrank F2 (SideCondition.H (⟨H, 0⟩ : SideCondition (Fin n → F2)))
      + 2 * ell ≤ n := by
    show Module.finrank F2 H + 2 * ell ≤ n
    rw [hHrank]
    omega
  have hHell : Module.finrank F2 H ≤ ell := by rw [hHrank]; omega
  have hellV : ell ≤ Module.finrank F2 (Fin n → F2) := by rw [hrank]; omega
  have hmem : (⟨⊤, globalRes g₁ ⊤⟩ : Pair (Fin n → F2)) ∈
      QList (badAssignment ell H g₁) (fun _ => (1 : ℝ) / 2) H :=
    maximalQ_badAssignment hHne g₁ (by norm_num) hHell hellV
  have hcod : submoduleCodim (⟨⊤, globalRes g₁ ⊤⟩ : Pair (Fin n → F2)).W ≤ 0 := by simp
  -- instantiate the statement
  obtain ⟨hle, hresp⟩ := hn n (le_max_left _ _) (Fin n → F2) hrank (fun _ => (1 : ℝ) / 2) rfl
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (badAssignment ell H g₁) ⟨H, 0⟩
    (isInvariant_badAssignment H g₁) hdim H hHrank ⟨⊤, globalRes g₁ ⊤⟩ hmem hcod
  -- the conclusion evaluated at `v` says `g₁ v = 0`, but `g₁ v = 1`
  have hzero : g₁ v = 0 := congrArg (fun f : LocalFun H => f ⟨v, hvH⟩) hresp
  rw [hgv] at hzero
  exact absurd hzero (by decide)

end UniqueGames.DKKMS
