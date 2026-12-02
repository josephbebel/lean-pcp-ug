import Mathlib.LinearAlgebra.Projection
import Grassmann.Pseudorandom.FinePartition.Descent.GraphAssembly

/-!
# Lemma A.3 of TR18-006: terminal graph normalization

The proof of Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006, Appendix A) ends at a balanced terminal block
(`dim W_P = dim W_Q`), whose basis consists of `C₁ = {p_i + σ(q_{Ω₁}) : i ∈ Ω₁ ∪ Ω₂}` (the
family A₁₀ of basis (19)) and `C₂ = {q_j : j ∈ Ω₂}` (the family A₁₁).  The A₁₀ graph corrections
must use only the `Ω₁` part of the matched `Q` basis, while the pure A₁₁ pivots occupy the `Ω₂`
part.  This file defines the linear normalization `normalizeGraph` that removes the pure-`Ω₂`
component from every graph lift, and the subspaces it is taken against.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

universe u v w

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- Passing the pure-`Q` part `pureQ W` through the second-coordinate projection and then
the inclusion `q ↦ (0, q)` recovers `pureQ W` exactly. -/
theorem pureQ_snd
    (W : Submodule K (P × Q)) :
    ((pureQ W).map (LinearMap.snd K P Q)).map
        (LinearMap.inr K P Q) =
      pureQ W := by
  ext x
  constructor
  · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
    have hwfst : w.1 = 0 := by
      simpa using hw.2.1
    have heq : LinearMap.inr K P Q w.2 = w := by
      apply Prod.ext
      · simp [hwfst]
      · rfl
    change LinearMap.inr K P Q w.2 ∈ pureQ W
    rw [heq]
    exact hw
  · intro hx
    refine ⟨x.2, ⟨x, hx, rfl⟩, ?_⟩
    apply Prod.ext
    · have hxfst : x.1 = 0 := by
        simpa using hx.2.1
      simp [hxfst]
    · rfl

/-- The image of the pure-`Q` part `pureQ W` in `Q`, i.e. `{q : (0, q) ∈ W}`; at the terminal
step it is spanned by the A₁₁ vectors `q_j`, `j ∈ Ω₂`. -/
abbrev terminalPureQImage
    (W : Submodule K (P × Q)) : Submodule K Q :=
  (pureQ W).map (LinearMap.snd K P Q)

/-- A chosen ambient complement to the terminal pure-`Q` image. -/
noncomputable def terminalPureQComplement
    (W : Submodule K (P × Q)) : Submodule K Q :=
  Classical.choose (Submodule.exists_isCompl (terminalPureQImage W))

/-- The chosen terminal pure-`Q` complement is complementary to the pure-`Q` image. -/
theorem terminalPureQComplement_isCompl
    (W : Submodule K (P × Q)) :
    IsCompl (terminalPureQImage W)
      (terminalPureQComplement W) :=
  Classical.choose_spec
    (Submodule.exists_isCompl (terminalPureQImage W))

/-- The supported terminal correction space: the part of `W_Q` lying in the
chosen complement to the pure `Ω₂` image. -/
abbrev terminalSupportedQ
    (W : Submodule K (P × Q)) : Submodule K Q :=
  W.map (LinearMap.snd K P Q) ⊓ terminalPureQComplement W

/-- The pure-`Q` image is contained in the full second-coordinate projection. -/
theorem terminalPureQImage_le_snd
    (W : Submodule K (P × Q)) :
    terminalPureQImage W ≤ W.map (LinearMap.snd K P Q) := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.1, rfl⟩

/-- The pure `Ω₂` image and the supported correction space split the full
terminal second-coordinate projection. -/
theorem terminalPureQImage_sup_supportedQ
    (W : Submodule K (P × Q)) :
    terminalPureQImage W ⊔ terminalSupportedQ W =
      W.map (LinearMap.snd K P Q) := by
  let pureQ := terminalPureQImage W
  let complementQ := terminalPureQComplement W
  let WQ := W.map (LinearMap.snd K P Q)
  have hCompl : IsCompl pureQ complementQ :=
    terminalPureQComplement_isCompl W
  apply le_antisymm
  · exact sup_le (terminalPureQImage_le_snd W) inf_le_left
  · intro q hq
    have hpure : pureQ.projection complementQ hCompl q ∈ pureQ :=
      Submodule.projection_apply_mem hCompl q
    have hpureW : pureQ.projection complementQ hCompl q ∈ WQ :=
      terminalPureQImage_le_snd W hpure
    have hsupportedW : complementQ.projection pureQ hCompl.symm q ∈ WQ := by
      rw [Submodule.projection_eq_self_sub_projection hCompl]
      exact WQ.sub_mem hq hpureW
    have hsupported : complementQ.projection pureQ hCompl.symm q ∈
        WQ ⊓ complementQ :=
      ⟨hsupportedW, Submodule.projection_apply_mem hCompl.symm q⟩
    rw [← Submodule.projection_add_projection_eq_self hCompl q]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hpure)
      (Submodule.mem_sup_right hsupported)

/-- The dimensions of the terminal pure image and of the supported correction space add up to
`dim W_Q`. -/
theorem terminalPureQImage_finrank_add_supportedQ
    [FiniteDimensional K Q] (W : Submodule K (P × Q)) :
    Module.finrank K (terminalPureQImage W) +
        Module.finrank K (terminalSupportedQ W) =
      Module.finrank K (W.map (LinearMap.snd K P Q)) := by
  let pureQ := terminalPureQImage W
  let supportedQ := terminalSupportedQ W
  have hdis : Disjoint pureQ supportedQ :=
    (terminalPureQComplement_isCompl W).disjoint.mono_right inf_le_right
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq pureQ supportedQ
  rw [terminalPureQImage_sup_supportedQ W, hdis.eq_bot,
    finrank_bot, add_zero] at hdim
  simpa [pureQ, supportedQ] using hdim.symm

/-- In a balanced terminal block, if `pOmega` (indexed by `Ω₁ ⊕ Ω₂`) is a basis of `W_P` and
`qOmega` (indexed by `Ω₂`) is a basis of the pure-`Q` image, then `|Ω₁|` is the dimension of
the supported correction space `terminalSupportedQ W`. -/
theorem terminalSupportedQ_card_eq
    [FiniteDimensional K (P × Q)]
    (W : Submodule K (P × Q))
    (hbal : Module.finrank K ↥(W.map (LinearMap.fst K P Q)) =
      Module.finrank K ↥(W.map (LinearMap.snd K P Q)))
    {omega1 omega2 : Type (max v w)} [Fintype omega1] [Fintype omega2]
    (pOmega : (omega1 ⊕ omega2) → P) (qOmega : omega2 → Q)
    (hpIndependent : LinearIndependent K pOmega)
    (hpSpan : Submodule.span K (Set.range pOmega) =
      W.map (LinearMap.fst K P Q))
    (hqIndependent : LinearIndependent K qOmega)
    (hqSpan : Submodule.span K (Set.range qOmega) =
      terminalPureQImage W) :
    Fintype.card omega1 =
      Module.finrank K (terminalSupportedQ W) := by
  let : FiniteDimensional K P :=
    Module.Finite.of_surjective (LinearMap.fst K P Q) Prod.fst_surjective
  let : FiniteDimensional K Q :=
    Module.Finite.of_surjective (LinearMap.snd K P Q) Prod.snd_surjective
  have hpRank := finrank_span_eq_card hpIndependent
  rw [hpSpan, Fintype.card_sum] at hpRank
  have hqRank := finrank_span_eq_card hqIndependent
  rw [hqSpan] at hqRank
  have hsplit := terminalPureQImage_finrank_add_supportedQ W
  omega

/-- An index type of cardinality `dim terminalSupportedQ W` (the size of `Ω₁`) indexes a basis
of the supported correction space `terminalSupportedQ W`. -/
theorem exists_terminalSupportedQBasis
    [FiniteDimensional K Q] (W : Submodule K (P × Q))
    {omega1 : Type (max v w)} [Fintype omega1]
    (hcard : Fintype.card omega1 =
      Module.finrank K (terminalSupportedQ W)) :
    ∃ qOmega1 : omega1 → Q,
      LinearIndependent K qOmega1 ∧
        Submodule.span K (Set.range qOmega1) =
          terminalSupportedQ W := by
  let supportedBasis :=
    Module.Basis.ofVectorSpace K (terminalSupportedQ W)
  have : Fintype
      (Module.Basis.ofVectorSpaceIndex K (terminalSupportedQ W)) :=
    FiniteDimensional.fintypeBasisIndex supportedBasis
  have hindex : Fintype.card omega1 =
      Fintype.card
        (Module.Basis.ofVectorSpaceIndex K (terminalSupportedQ W)) :=
    hcard.trans (Module.finrank_eq_card_basis supportedBasis)
  let e : omega1 ≃
      Module.Basis.ofVectorSpaceIndex K (terminalSupportedQ W) :=
    Fintype.equivOfCardEq hindex
  let qBasis : Module.Basis omega1 K (terminalSupportedQ W) :=
    supportedBasis.reindex e.symm
  let qOmega1 : omega1 → Q := fun o =>
    ((qBasis o : terminalSupportedQ W) : Q)
  refine ⟨qOmega1, ?_, ?_⟩
  · exact qBasis.linearIndependent.map'
      (terminalSupportedQ W).subtype
      (Submodule.ker_subtype _)
  · have hrange : Set.range qOmega1 =
        (terminalSupportedQ W).subtype '' Set.range qBasis := by
      rw [show qOmega1 =
        (terminalSupportedQ W).subtype ∘ qBasis from rfl,
        Set.range_comp]
    rw [hrange, ← Submodule.map_span, qBasis.span_eq, Submodule.map_top,
      Submodule.range_subtype]

/-- Remove the component of a graph vector's second coordinate in `pureQ`,
using the chosen complementary subspace `supportedQ`.  The first coordinate is
left unchanged. -/
noncomputable def normalizeGraph
    (pureQ supportedQ : Submodule K Q) (hCompl : IsCompl pureQ supportedQ) :
    (P × Q) →ₗ[K] (P × Q) :=
  (LinearMap.fst K P Q).prod
    ((supportedQ.projection pureQ hCompl.symm).comp (LinearMap.snd K P Q))

/-- `normalizeGraph` leaves the first coordinate (the `P` pivot) unchanged. -/
@[simp] theorem normalizedGraph_fst
    (pureQ supportedQ : Submodule K Q) (hCompl : IsCompl pureQ supportedQ)
    (x : P × Q) :
    (normalizeGraph pureQ supportedQ hCompl x).1 = x.1 := by
  rfl

/-- The normalized correction is supported in the chosen `Q` complement. -/
theorem normalizedGraph_snd_mem
    (pureQ supportedQ : Submodule K Q) (hCompl : IsCompl pureQ supportedQ)
    (x : P × Q) :
    (normalizeGraph pureQ supportedQ hCompl x).2 ∈
      supportedQ := by
  exact Submodule.projection_apply_mem hCompl.symm x.2

/-- A graph vector is the sum of its normalized part and its removed pure-`Q`
component.  This is the shear identity used when combining the terminal
A₁₀ and A₁₁ blocks. -/
theorem normalizedGraph_add_pure
    (pureQ supportedQ : Submodule K Q) (hCompl : IsCompl pureQ supportedQ)
    (x : P × Q) :
    normalizeGraph pureQ supportedQ hCompl x +
        LinearMap.inr K P Q (pureQ.projection supportedQ hCompl x.2) =
      x := by
  apply Prod.ext
  · simp [normalizeGraph]
  · change
      supportedQ.projection pureQ hCompl.symm x.2 +
          pureQ.projection supportedQ hCompl x.2 =
        x.2
    rw [add_comm]
    exact Submodule.projection_add_projection_eq_self hCompl x.2

/-- If a subspace contains the original graph vector and the complete pure-`Q`
axis, then it also contains the normalized graph vector. -/
theorem normalizedGraph_mem
    (pureQ supportedQ : Submodule K Q) (hCompl : IsCompl pureQ supportedQ)
    (W : Submodule K (P × Q))
    (hPure : pureQ.map (LinearMap.inr K P Q) ≤ W)
    {x : P × Q} (hx : x ∈ W) :
    normalizeGraph pureQ supportedQ hCompl x ∈ W := by
  have hpure : LinearMap.inr K P Q (pureQ.projection supportedQ hCompl x.2) ∈ W := by
    apply hPure
    exact ⟨pureQ.projection supportedQ hCompl x.2,
      Submodule.projection_apply_mem hCompl x.2, rfl⟩
  have hsum := W.sub_mem hx hpure
  have hdecomp := normalizedGraph_add_pure
    pureQ supportedQ hCompl x
  have hnorm :
      normalizeGraph pureQ supportedQ hCompl x =
        x - LinearMap.inr K P Q (pureQ.projection supportedQ hCompl x.2) :=
    eq_sub_of_add_eq hdecomp
  rw [hnorm]
  exact hsum

end FinePartition
end Grassmann.Pseudorandom
