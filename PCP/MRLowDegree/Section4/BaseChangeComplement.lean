import PCP.MRLowDegree.Section4.SuperFlatCount

/-!
# `K`-rational complements for base change (Moshkovitz–Raz, Section 7.3)

The construction of Section 7.3 of Moshkovitz–Raz (*Sub-constant error low degree test of
almost-linear size*) needs `K`-rational complements: an `F`-submodule complement of
`baseChangeSpan V₁` inside `baseChangeSpan V₂` that is itself the base change of a
`K`-submodule. We take the complement over the subfield `K` and base-change it to `F`.

Here
`baseChangeSpan V := Submodule.span F (embeddedSubfieldVector '' (V : Set (Fin m → K)))`
for `V : Submodule K (Fin m → K)`, with the facts

* `baseChangeSpan_mono`, `baseChangeSpan_sup` (in `PCP.MRLowDegree.Section4.SuperFlatCount`);
* `baseChangeSpan_inf_eq` (base change commutes with `⊓`) and `finrank_baseChangeSpan`
  (dimension is preserved) (in `PCP.MRLowDegree.Section4.DirectionMeet`).

This file adds:

1. `baseChangeSpan_bot`, `baseChangeSpan_top`: base change preserves `⊥` and `⊤`.
2. `baseChangeSpan_inf`: `baseChangeSpan (V₁ ⊓ V₂) = baseChangeSpan V₁ ⊓ baseChangeSpan V₂`.
3. `exists_baseChangeSpan_complement`: for `V₁ ≤ V₂` there is a `K`-submodule `W` that is a
   relative complement of `V₁` inside `V₂` (`V₁ ⊓ W = ⊥`, `V₁ ⊔ W = V₂`) whose base change is
   an `F`-complement of `baseChangeSpan V₁` inside `baseChangeSpan V₂`; and the case `V₂ = ⊤`
   as an `IsCompl` statement, `exists_baseChangeSpan_isCompl`.
-/

namespace PCP.MRLowDegree
section

open scoped BigOperators

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Base change preserves `⊥`: the embedded image of the zero submodule is zero. -/
@[simp]
theorem baseChangeSpan_bot {m : ℕ} :
    baseChangeSpan (K := K) (F := F) (m := m) ⊥ = ⊥ := by
  rw [baseChangeSpan]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot] at hu
    subst hu
    rw [SetLike.mem_coe, embeddedSubfieldVector_zero]
    exact Submodule.zero_mem _
  · exact bot_le

/-- Base change preserves `⊤`: the base change of the full `K`-space `K^m` is the
full `F`-space `F^m`.  Proved by a dimension count: `baseChangeSpan` preserves
`finrank` (`finrank_baseChangeSpan`), so the base change of `⊤ = K^m` has full
`F`-dimension `m`, hence is everything. -/
@[simp]
theorem baseChangeSpan_top {m : ℕ} :
    baseChangeSpan (K := K) (F := F) (m := m) ⊤ = ⊤ := by
  have hfr : Module.finrank F (baseChangeSpan (K := K) (F := F) (m := m) ⊤) =
      Module.finrank F (⊤ : Submodule F (Fin m → F)) := by
    rw [finrank_baseChangeSpan]
    rw [finrank_top, finrank_top]
    simp
  exact Submodule.eq_top_of_finrank_eq (by
    rw [hfr, finrank_top])

/-- Base change distributes over `⊓`: `baseChangeSpan_inf_eq` (Proposition 4.5) with the
sides exchanged. -/
theorem baseChangeSpan_inf {m : ℕ} (V₁ V₂ : Submodule K (Fin m → K)) :
    baseChangeSpan (F := F) (V₁ ⊓ V₂) =
      baseChangeSpan (F := F) V₁ ⊓ baseChangeSpan (F := F) V₂ :=
  (baseChangeSpan_inf_eq V₁ V₂).symm

/-! ## Relative complements over `K` and their base change -/

/-- A relative `K`-complement of `V₁` inside `V₂` (for `V₁ ≤ V₂`) is obtained by
intersecting an ambient complement of `V₁` with `V₂`.  The modular law (subspaces
form a modular lattice) gives the `⊔ = V₂` identity. -/
theorem exists_relative_complement {m : ℕ} {V₁ V₂ : Submodule K (Fin m → K)}
    (hle : V₁ ≤ V₂) :
    ∃ W : Submodule K (Fin m → K), V₁ ⊓ W = ⊥ ∧ V₁ ⊔ W = V₂ := by
  obtain ⟨W₀, hW₀⟩ := V₁.exists_isCompl
  refine ⟨W₀ ⊓ V₂, ?_, ?_⟩
  · -- `V₁ ⊓ (W₀ ⊓ V₂) ≤ V₁ ⊓ W₀ = ⊥`.
    apply le_antisymm _ bot_le
    calc V₁ ⊓ (W₀ ⊓ V₂) ≤ V₁ ⊓ W₀ := by
          apply inf_le_inf_left
          exact inf_le_left
      _ = ⊥ := hW₀.inf_eq_bot
  · -- `V₁ ⊔ (W₀ ⊓ V₂) = (V₁ ⊔ W₀) ⊓ V₂ = ⊤ ⊓ V₂ = V₂`  (modular law).
    rw [← sup_inf_assoc_of_le _ hle, hW₀.sup_eq_top, top_inf_eq]

/-- **K-rational F-complement existence.**

For `K`-submodules `V₁ ≤ V₂` of `Fin m → K`, there is a `K`-submodule `W` that is
a relative complement of `V₁` inside `V₂` over `K`
(`V₁ ⊓ W = ⊥`, `V₁ ⊔ W = V₂`), and whose **base change** is a complement of
`baseChangeSpan V₁` inside `baseChangeSpan V₂` over `F`
(`baseChangeSpan V₁ ⊓ baseChangeSpan W = ⊥`,
 `baseChangeSpan V₁ ⊔ baseChangeSpan W = baseChangeSpan V₂`).

The `F`-side disjointness follows from `baseChangeSpan_inf` together with
`baseChangeSpan_bot`; the `F`-side spanning follows from `baseChangeSpan_sup`. -/
theorem exists_baseChangeSpan_complement {m : ℕ} {V₁ V₂ : Submodule K (Fin m → K)}
    (hle : V₁ ≤ V₂) :
    ∃ W : Submodule K (Fin m → K),
      V₁ ⊓ W = ⊥ ∧ V₁ ⊔ W = V₂ ∧
      baseChangeSpan (F := F) V₁ ⊓ baseChangeSpan (F := F) W = ⊥ ∧
      baseChangeSpan (F := F) V₁ ⊔ baseChangeSpan (F := F) W = baseChangeSpan (F := F) V₂ := by
  obtain ⟨W, hinf, hsup⟩ := exists_relative_complement hle
  refine ⟨W, hinf, hsup, ?_, ?_⟩
  · -- `bcs V₁ ⊓ bcs W = bcs (V₁ ⊓ W) = bcs ⊥ = ⊥`
    rw [← baseChangeSpan_inf, hinf, baseChangeSpan_bot]
  · -- `bcs V₁ ⊔ bcs W = bcs (V₁ ⊔ W) = bcs V₂`
    rw [← baseChangeSpan_sup, hsup]

/-- The `F`-complement of `exists_baseChangeSpan_complement`, stated as `IsCompl`
when `V₂ = ⊤`, the case used in Section 7.3: `baseChangeSpan W` is an `IsCompl`
of `baseChangeSpan V₁` in all of `F^m`. -/
theorem exists_baseChangeSpan_isCompl {m : ℕ} (V₁ : Submodule K (Fin m → K)) :
    ∃ W : Submodule K (Fin m → K),
      V₁ ⊓ W = ⊥ ∧ V₁ ⊔ W = ⊤ ∧
      IsCompl (baseChangeSpan (F := F) V₁) (baseChangeSpan (F := F) W) := by
  obtain ⟨W, hinf, hsup, hFinf, hFsup⟩ :=
    exists_baseChangeSpan_complement (F := F) (V₁ := V₁) (V₂ := ⊤) le_top
  refine ⟨W, hinf, hsup, ?_⟩
  rw [baseChangeSpan_top] at hFsup
  exact IsCompl.of_eq hFinf hFsup

end

end
end PCP.MRLowDegree
