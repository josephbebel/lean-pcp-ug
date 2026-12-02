import Grassmann.Pseudorandom.NormalForm.FourthRow.YZProjection

/-!
# The fourth-row `p, q` presentation

The §5.4 presentation of the fourth row's `p, q` part in Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006), obtained from Appendix
Lemma A.3: a basis with a linear order, a `P`-fresh/`Q`-fresh role for each vector, and
triangular support of the `Q`-fresh vectors' `P`-parts.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/-! ## §5.4 fourth-row `p, q` A.3 presentation

Paper §5.4 (Lemmas 5.3–5.4) extends the §5.2/§5.3
partial basis of `rowspan(M₄)` by analysing the `p, q` core.  Pretending
`v = u = w = 0`, set `P = Span(p)` and `Q = Span(q)` (matched length
`n = dim P = dim Q`); then `W = rowspan(M₄) ∩ Span(p, q) ⊆ P ⊕ Q`, and Appendix
Lemma A.3 (`FinePartition.exists_triangularNormalForm`)
partitions the matched index `{1, …, n} = Δ₀ ∪ Δ₁ ∪ ⋯ ∪ Δ_m ∪ Ω₁ ∪ Ω₂` and
yields the displayed `σ`-graph blocks

* `A₈ = {p_i + σ(q) | i ∈ Δ₁}`        (`P`-fresh, arbitrary `Q`-correction),
* `A₉ = B₂ ∪ ⋯ ∪ B_m`                 (`Q`-fresh, *triangular* `P`-correction
  `q_j + σ(p_{Δ[s+1:m]})`),
* `A₁₀ = {p_i + σ(q_{Ω₁}) | i ∈ Ω₁ ∪ Ω₂}` (`P`-fresh),
* `A₁₁ = {q_j | j ∈ Ω₂}`              (pure `Q`-fresh).

This subsection records the triangular presentation: role tags,
fresh `p`/`q` coordinates, graph forms, and triangular support of the
`Q`-fresh corrections.  The coarse role split
`NormalForm.BlockBridge.exists_deltaOmegaPartition` is a separate result
derived from `FinePartition.exists_fineBlockNormalForm`.
-/

/--
**§5.4 `p, q` triangular presentation (paper Lemmas 5.3–5.4, via Appendix A.3).**

For any submodule `W' ⊆ P × Q` (in the application, the §5.4 quotiented fourth row-space
`rowspan(M₄) ∩ Span(p, q)`), the Appendix A.3 triangular normal form
(`FinePartition.exists_triangularNormalForm`) gives a `Module.Basis` `B` of `W'` with:

* a linear order `<` on the index (in paper §5.4 this comes from the
  `Δ₀ | Δ₁ | Δ_{[2:m]} | Ω₁ | Ω₂` stratification);
* a `role` tag (`true` = `P`-fresh, the paper's `Δ`/`A₈`/`A₁₀`; `false` = `Q`-fresh,
  `B`/`A₉`/`A₁₁`), with `pfresh i` the `P`-part of a `P`-fresh vector and `qfresh i` the
  `Q`-part of a `Q`-fresh vector;
* the `Q`-part of a `P`-fresh vector lies in the projection `W'_Q`, and the `P`-part of a
  `Q`-fresh vector `B i` lies in the span of the `pfresh j` with `i < j` and `role j = true`
  (the triangular `P`-correction `q_j + σ(p_{Δ[s+1:m]})`).

The triangular support condition is finer than the `Δ ⊕ Ω` role split of
`NormalForm.BlockBridge.exists_deltaOmegaPartition`.
-/
theorem NormalForm.Assembly.generatedFactor_fourthPQ_exists_triangularPresentation
    {P : Type v} {Q : Type w} [AddCommGroup P] [AddCommGroup Q] [Module F2 P] [Module F2 Q]
    [FiniteDimensional F2 (P × Q)] (W' : Submodule F2 (P × Q)) :
    ∃ (ι : Type (max v w)) (_ : LinearOrder ι) (B : Module.Basis ι F2 W')
      (role : ι → Bool) (pfresh : ι → P) (qfresh : ι → Q),
      (∀ i, role i = true → (B i : P × Q).1 = pfresh i) ∧
      (∀ i, role i = false → (B i : P × Q).2 = qfresh i) ∧
      (∀ i, role i = true → (B i : P × Q).2 ∈ W'.map (LinearMap.snd F2 P Q)) ∧
      (∀ i, role i = false →
        (B i : P × Q).1 ∈
          Submodule.span F2 {p | ∃ j, i < j ∧ role j = true ∧ p = pfresh j}) :=
  FinePartition.exists_triangularNormalForm (K := F2) W'


end

end Grassmann.Pseudorandom
