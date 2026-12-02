import PCP.DFKRS.Foundations

/-!
# Domain extensions (Definition 4.17) and soundness preservation (Prop 4.18)

DFKRS Definition 4.17 (extension). An *extension* of a domain `F` is a domain `G`
together with a *gluing* `φ : F^{d(F)} → F^{d(G)}` such that each variable `F[x]` is
renamed `G[φ(x)]`. The two defining properties are:

* **Extension property** — every good assignment for `F` extends to a good assignment
  for `G` (the *encoding*).
* **Restriction property** — the restriction of any feasible assignment for `G` is a
  feasible assignment for `F`.

This file contains two related formal interfaces.

* `Domain.PaperExtension` is Definition 4.17 as stated in the paper:
  lower-degree encodings go forward and upper-degree feasible assignments
  restrict backward.
* `Domain.Extension` carries an upper-degree encoding and requires the output parameter
  set to be exactly the gluing image. It is stronger in a different direction and is used
  only for the one-domain pullback reader `Domain.Extension.readerPullback` and its
  soundness transfer `Domain.Extension.preserves_soundness`; it is not the paper's
  definition.

The two extension procedures of Section 4.4 — power-substitution (Proposition 4.19)
and linearization (Proposition 4.20) — produce extensions; their restriction
properties are realized in `PCP.DFKRS.Extensions.PowerSubstitution` and
`PCP.DFKRS.Extensions.Linearization` (`powerSubstRestrict`, `linearizationRestrict`), and
their encodings come from the monomial identity `pow_eq_prod_pow_pow` /
`MvPolynomial.exists_linearization`.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [CommSemiring F] [DecidableEq F]

/-- A domain extension with a feasible (upper-degree) encoding, used by the one-domain
pullback reader `Domain.Extension.readerPullback`.

This is not the paper's Definition 4.17: it carries an upper-degree encoding from
`dom_in` to `dom_out`, while the paper's extension carries a lower-degree encoding
and an upper-degree restriction. Definition 4.17 as printed is
`Domain.PaperExtension` below. -/
structure Domain.Extension (F : Type*) [CommSemiring F] [DecidableEq F] where
  /-- The input domain `F`. -/
  dom_in : Domain F
  /-- The output domain `G` (the extension). -/
  dom_out : Domain F
  /-- The gluing map `φ : F^{d(F)} → F^{d(G)}`. -/
  gluing : (Fin dom_in.dim → F) → (Fin dom_out.dim → F)
  /-- The output parameter set is the gluing-image of the input parameter set. -/
  param_image : dom_out.param = dom_in.param.image gluing
  /-- The gluing is injective on the input parameter set. -/
  gluing_injOn : Set.InjOn gluing ↑dom_in.param
  /-- The feasible-level encoding: a feasible (upper-degree) LDF on `dom_in` lifts to a
  feasible LDF on `dom_out` agreeing through the gluing on the parameter set. -/
  encode : LDF F dom_in.dim dom_in.upperDeg → LDF F dom_out.dim dom_out.upperDeg
  /-- The encoding agrees with `f` through the gluing, on the parameter set. -/
  encode_spec : ∀ (f : LDF F dom_in.dim dom_in.upperDeg) {x : Fin dom_in.dim → F},
    x ∈ dom_in.param → (encode f).eval (gluing x) = f.eval x

/-- The identity extension of a domain (the trivial extension: gluing is the
identity, encoding is the identity). A sanity witness that `Domain.Extension` is
inhabited and that `preserves_soundness` instantiates. -/
def Domain.Extension.id (D : Domain F) : Domain.Extension F where
  dom_in := D
  dom_out := D
  gluing := _root_.id
  param_image := by rw [Finset.image_id]
  gluing_injOn := Function.injective_id.injOn
  encode := _root_.id
  encode_spec := fun _ _ _ => rfl

/-- **DFKRS Definition 4.17.** The paper's extension
condition is asymmetric:

* good lower-degree assignments on `dom_in` extend to good lower-degree
  assignments on `dom_out`;
* feasible upper-degree assignments on `dom_out` restrict to feasible
  upper-degree assignments on `dom_in`.

Unlike `Domain.Extension`, this structure
does not require the output domain's parameter set to be exactly the gluing
image. In §4.4 the extension domain `G` is a new domain; the old
variables are identified with the points `G[φ(x)]`, while the rest of `G` is
available for the subsequent SP composition step. -/
structure Domain.PaperExtension (F : Type*) [CommSemiring F] [DecidableEq F] where
  /-- The input domain `F`. -/
  dom_in : Domain F
  /-- The output domain `G`. -/
  dom_out : Domain F
  /-- The gluing map `φ : F^{d(F)} → F^{d(G)}`. -/
  gluing : (Fin dom_in.dim → F) → (Fin dom_out.dim → F)
  /-- The glued copy of every input parameter variable is an output parameter
  variable. The output domain may contain additional variables. -/
  gluing_mem : ∀ {x : Fin dom_in.dim → F}, x ∈ dom_in.param → gluing x ∈ dom_out.param
  /-- The gluing is injective on the input parameter set. -/
  gluing_injOn : Set.InjOn gluing ↑dom_in.param
  /-- Good lower-degree assignments on the input extend to good lower-degree
  assignments on the output. -/
  encodeGood : LDF F dom_in.dim dom_in.lowerDeg → LDF F dom_out.dim dom_out.lowerDeg
  /-- The good encoding agrees with the input through the gluing. -/
  encodeGood_spec : ∀ (f : LDF F dom_in.dim dom_in.lowerDeg) {x : Fin dom_in.dim → F},
    x ∈ dom_in.param → (encodeGood f).eval (gluing x) = f.eval x
  /-- Feasible upper-degree assignments on the output restrict to feasible
  upper-degree assignments on the input. -/
  restrictFeasible : LDF F dom_out.dim dom_out.upperDeg → LDF F dom_in.dim dom_in.upperDeg
  /-- The feasible restriction is composition with the gluing. -/
  restrictFeasible_spec :
    ∀ (g : LDF F dom_out.dim dom_out.upperDeg) {x : Fin dom_in.dim → F},
      x ∈ dom_in.param → (restrictFeasible g).eval x = g.eval (gluing x)

namespace Domain.PaperExtension

variable (E : Domain.PaperExtension F)

/-- The gluing embeds the input parameter variables into the output parameter
set. This is the set-level form of the paper's variable-identification
condition `F[x] = G[φ(x)]`. -/
theorem image_subset_param :
    E.dom_in.param.image E.gluing ⊆ E.dom_out.param := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  exact E.gluing_mem hx

/-- The glued input variables are counted injectively inside the output
parameter set. The output set may be larger. -/
theorem param_card_le : E.dom_in.param.card ≤ E.dom_out.param.card := by
  have hcard :
      (E.dom_in.param.image E.gluing).card = E.dom_in.param.card := by
    exact Finset.card_image_of_injOn E.gluing_injOn
  rw [← hcard]
  exact Finset.card_le_card E.image_subset_param

/-- The encoded output assignment attached to a good input polynomial is good. -/
theorem encoded_isGood (f : LDF F E.dom_in.dim E.dom_in.lowerDeg) :
    E.dom_out.IsGoodAssignment (fun y => (E.encodeGood f).eval y) :=
  Domain.IsGoodAssignment.of_ldf E.dom_out (E.encodeGood f)

/-- **Definition 4.17, extension property.** Every good assignment on the
input domain extends to a good assignment on the output domain, agreeing on
the glued copy of the input variables. -/
theorem exists_goodExtension (a_in : E.dom_in.Assignment)
    (ha : E.dom_in.IsGoodAssignment a_in) :
    ∃ a_out : E.dom_out.Assignment,
      E.dom_out.IsGoodAssignment a_out ∧
        ∀ x ∈ E.dom_in.param, a_out (E.gluing x) = a_in x := by
  obtain ⟨f, hf⟩ := ha
  refine ⟨fun y => (E.encodeGood f).eval y, E.encoded_isGood f, ?_⟩
  intro x hx
  change (E.encodeGood f).eval (E.gluing x) = a_in x
  rw [E.encodeGood_spec f hx, hf x hx]

/-- Restrict an output assignment along the gluing. -/
def restrictAssignment (a_out : E.dom_out.Assignment) : E.dom_in.Assignment :=
  fun x => a_out (E.gluing x)

/-- A feasible output polynomial restricts to a feasible input assignment. -/
theorem restricted_isFeasible (g : LDF F E.dom_out.dim E.dom_out.upperDeg) :
    E.dom_in.IsFeasibleAssignment (fun x => g.eval (E.gluing x)) := by
  refine ⟨E.restrictFeasible g, ?_⟩
  intro x hx
  exact E.restrictFeasible_spec g hx

/-- **Definition 4.17, restriction property.** Restricting any feasible output
assignment along the gluing gives a feasible input assignment. -/
theorem restrictAssignment_isFeasible (a_out : E.dom_out.Assignment)
    (ha : E.dom_out.IsFeasibleAssignment a_out) :
    E.dom_in.IsFeasibleAssignment (E.restrictAssignment a_out) := by
  obtain ⟨g, hg⟩ := ha
  refine ⟨E.restrictFeasible g, ?_⟩
  intro x hx
  rw [E.restrictFeasible_spec g hx]
  exact hg (E.gluing x) (E.gluing_mem hx)

/-- The feasible restriction agrees pointwise with the output LDF on every
glued input variable. This pointwise fact is what Proposition 4.18 uses; the
agreement fractions on `dom_in` and `dom_out` need not be equal when `dom_out` has
variables outside the glued image. -/
theorem restrictFeasible_agrees_on_glued_param
    (g : LDF F E.dom_out.dim E.dom_out.upperDeg)
    {x : Fin E.dom_in.dim → F} (hx : x ∈ E.dom_in.param) :
    (E.restrictFeasible g).eval x = g.eval (E.gluing x) := by
  exact E.restrictFeasible_spec g hx

end Domain.PaperExtension

namespace Domain.Extension

variable (E : Domain.Extension F)

/-- The restriction of an output assignment to the input domain, via the gluing:
`a_in x = a_out (φ x)`. -/
def restrictAssignment (a_out : E.dom_out.Assignment) : E.dom_in.Assignment :=
  fun x => a_out (E.gluing x)

/-- The pullback reader on `dom_out`: at a glued point it returns the input reader's
value at the (unique, by injectivity) preimage; off the parameter image it returns `0`
(the value there is irrelevant to consistency, which only inspects parameter points). -/
def readerPullback {Rand : Type*} (reader_in : E.dom_in.LDFReader Rand) :
    E.dom_out.LDFReader Rand where
  read R y := by
    classical
    exact if h : ∃ x, x ∈ E.dom_in.param ∧ E.gluing x = y
          then reader_in.read R h.choose
          else 0

/-- The pullback reader at a glued parameter point returns the input reader's value
there. -/
theorem readerPullback_glue {Rand : Type*} (reader_in : E.dom_in.LDFReader Rand)
    (R : Rand) {x : Fin E.dom_in.dim → F} (hx : x ∈ E.dom_in.param) :
    (E.readerPullback reader_in).read R (E.gluing x) = reader_in.read R x := by
  classical
  unfold readerPullback
  have h : ∃ x', x' ∈ E.dom_in.param ∧ E.gluing x' = E.gluing x := ⟨x, hx, rfl⟩
  simp only [h, dite_eq_left]
  congr 1
  exact E.gluing_injOn h.choose_spec.1 hx h.choose_spec.2

/-- The matching fraction of an encoded LDF equals that of the original, since the
gluing is a bijection of parameter sets preserving the consistency predicate. -/
theorem matchingFraction_encode (a_out : E.dom_out.Assignment)
    (f : LDF F E.dom_in.dim E.dom_in.upperDeg) :
    E.dom_out.matchingFraction a_out (E.encode f) =
    E.dom_in.matchingFraction (E.restrictAssignment a_out) f := by
  classical
  unfold Domain.matchingFraction
  rw [E.param_image, Finset.filter_image]
  have h_num :
      (E.dom_in.param.filter
          (fun x => (E.encode f).eval (E.gluing x) = a_out (E.gluing x))) =
      E.dom_in.param.filter (fun x => f.eval x = E.restrictAssignment a_out x) := by
    apply Finset.filter_congr
    intro x hx
    rw [E.encode_spec f hx]
    rfl
  rw [Finset.card_image_of_injOn
        (E.gluing_injOn.mono (by rw [Finset.coe_subset]; exact Finset.filter_subset _ _)),
      Finset.card_image_of_injOn E.gluing_injOn, h_num]

/-- **DFKRS Proposition 4.18, erroneous-set transfer.** Every `ρ`-erroneous random
string of the pullback reader on `dom_out` is `ρ`-erroneous for the input reader on
`dom_in` (under the restricted assignment). -/
theorem erroneous_transfer {Rand : Type*} [Fintype Rand]
    (reader_in : E.dom_in.LDFReader Rand) (R : Rand) (ρ : ℝ)
    (a_out : E.dom_out.Assignment)
    (h_out : E.dom_out.Reader_isErroneous (E.readerPullback reader_in) R ρ a_out) :
    E.dom_in.Reader_isErroneous reader_in R ρ (E.restrictAssignment a_out) := by
  intro f hf_perm hf_cons
  refine h_out (E.encode f) ?_ ?_
  · -- the encoding is `ρ`-permissible w.r.t. `a_out`
    show ρ ≤ E.dom_out.matchingFraction a_out (E.encode f)
    rw [E.matchingFraction_encode]
    exact hf_perm
  · -- the pullback reader is consistent with the encoding at `R`
    intro y hy
    rw [E.param_image] at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [E.readerPullback_glue reader_in R hx, E.encode_spec f hx]
    exact hf_cons x hx

/-- **DFKRS Proposition 4.18 (extension preserves soundness).** If `reader_in` is
`(ρ, ε)`-sound on `dom_in`, then its pullback to the extension `dom_out` is
`(ρ, ε)`-sound. -/
theorem preserves_soundness {Rand : Type*} [Fintype Rand]
    (reader_in : E.dom_in.LDFReader Rand) (ρ ε : ℝ)
    (h_in : E.dom_in.Reader_isSound reader_in ρ ε) :
    E.dom_out.Reader_isSound (E.readerPullback reader_in) ρ ε :=
  Domain.reader_pullback_isSound h_in E.restrictAssignment
    (fun a_out R h => E.erroneous_transfer reader_in R ρ a_out h)

end Domain.Extension

end

end
end PCP.DFKRS
