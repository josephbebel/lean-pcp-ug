import PCP.BGHSV05.AdditiveFFT.InverseFFT
import PCP.BGHSV05.AdditiveFFT.SubspacePolynomial
import PCP.BGHSV05.CSP.Universality
import PCP.BGHSV05.Arithmetization
import PCP.BenSassonSudan.Coloring.Arithmetization

/-!
# Small circuits for subspace-polynomial nodal terms

This file belongs to the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Short PCPs Verifiable in Polylogarithmic Time*. The constraint polynomial of §6.2 of that paper,
bundled by `UniColorConstraint.bundledConstraintOfAllowed` (`PCP.BGHSV05.CSP.ColorConstraint`),
sums, over every vertex `v` of a de Bruijn graph on `|V| = Θ(2^t)` vertices, a term built from
`nodalPolynomial Hset (embed v) = Lagrange.basis Hset id (embed v)`
(`PCP.BenSassonSudan.Coloring.Arithmetization`). `Hset` has size `2 ^ carrierDim`, so each nodal
term is a dense univariate polynomial of degree `Hset.card - 1`, and the direct
`PolynomialCircuit.polynomialCircuit` compiler expands one gate chain per monomial: `Θ(Hset.card)`
gates for one vertex's nodal term alone, before summing over `v`. This file builds circuits of size
polynomial in `carrierDim` for these terms, for their sums over cosets, and for the whole bundled
constraint once the vertex set is partitioned into coset classes.

## The subspace polynomial

`Hset` in `ProperWitness.exists_at` is `Finset.univ.image (Subtype.val : H → AdjoinRoot q)` for
`H := lowPowerSubmodule q carrierDim`, a `Submodule (ZMod 2) (AdjoinRoot q)`
(`PCP.BGHSV05.CSP.LowPowerCarrier`). So the vanishing polynomial
`Z_Hset (X) := ∏_{a ∈ Hset} (X - a)` is a subspace polynomial of the additive FFT
(`PCP.BGHSV05.AdditiveFFT.SubspacePolynomial`):
`additiveSubspacePolynomial_eq_prod` proves, for any field of characteristic two, that
`additiveSubspacePolynomial v i` equals the vanishing polynomial of any Finset that is exactly the
size-`2 ^ i` binary span of `v 0, …, v (i - 1)` (as characterized by `binarySpanMember`, the root
set of `additiveSubspacePolynomial` by `additiveSubspacePolynomial_eval_eq_zero_iff`).

`subspaceCircuit` compiles `additiveSubspacePolynomial v i` into an `AlgCircuit F 1` of size `O(i)`
by following its depth-`i` recursion with `letIn` sharing, so that the repeated sub-polynomial is
not duplicated (a naive unfolding would cost `2 ^ i` gates instead of `i`). At `i = carrierDim`,
this is an `O(carrierDim) = O(log Hset.card)` circuit for `Z_Hset`.

## The nodal polynomial (`nodalPolynomial_circuit_exists`, quadratic size)

The summand uses `nodalPolynomial Hset h = Lagrange.basis Hset id h`, not `Z_Hset` itself. These
are related by mathlib's barycentric identity `Lagrange.basis_eq_prod_sub_inv_mul_nodal_div`
(`L_h = C(nodalWeight) * (Z_Hset / (X - h))`) composed with the exact-division identity
`Lagrange.nodal_erase_eq_nodal_div`, so no polynomial division needs to be compiled into a circuit:
`nodalPolynomial S h = C(nodalWeight S id h) * nodal (S.erase h) id`, and the scalar
`nodalWeight` costs one constant gate.

`nodalPolynomial_circuit_aux` splits on the top bit of `h`'s `binarySpanPoint` index (following
`binarySpanPoint`'s own recursion into the low half `S_j` and the shifted half `S_j + v_j`), and
combines the two half-span quotients by cancellation in the polynomial ring
(`Lagrange.nodal_eq_mul_nodal_erase`, cancelling the shared factor `X - C h`) and one
`Finset.prod_image` reindexing for the shifted half, with no basis exchange and no polynomial
division or composition. When the bit is `1` the recursive sub-circuit is shifted (`shiftCircuit`,
via `AlgCircuit.mapVar`, exact and size-preserving), which prevents sharing the copy of
`subspaceCircuit v j` used at that level with neighbouring levels. The resulting bound is
`C.size ≤ 4 * carrierDim ^ 2 + 4 * carrierDim + 1`: quadratic, against the `Θ(2^carrierDim)` dense
expansion. Reordering the basis so that `v 0 = h` would give a linear bound, but needs a
Steinitz-exchange argument that is not formalized here.

## The coset-indicator closed form (`coset_nodalPolynomial_sum_eq` and `..._circuit_exists`)

The sum over `v : V` is regrouped by class, where each class is a coset `c + W` of a sub-span `W`
of `Hset`: the summand depends on `v` only through
`(P.vType t v, extraInputVertex v, selectorZero v, selectorOne v, embed v)`, and
`vTypeOf`/`neighborIndex` depend on the bit-word of the vertex only through `O(1)` explicit
`bitAt`/`bitField` extractions and threshold comparisons of those fields with fixed constants, so
the classes are unions of `O(t)` cosets of a sub-span.

Write `Z_W` for the vanishing (subspace) polynomial of `W`, `Ĥ := Z_W '' Hset` for its image
(itself a binary span, of dimension `dim Hset - dim W`, by the tower identity
`nodal_tower_eq : Z_{Hset} = Z_Ĥ ∘ Z_W`, proved from the uniqueness lemma
`eq_nodal_of_isMonicOfDegree_of_roots_subset` for monic polynomials with a given root set), and
`b := Z_W(c)`. Then, for `c ∈ Hset`:

`Σ_{a ∈ c+W} nodalPolynomial Hset a = (nodalPolynomial Ĥ b) ∘ Z_W`

(`coset_nodalPolynomial_sum_eq`), proved by cancellation in the polynomial ring
(`nodal_complement_eq`, the barycentric identity applied twice, and `Lagrange.sum_basis`), and
turned into a circuit of size `O(dim W) + O(dim Ĥ²)`, independent of the (possibly exponential)
size of the coset, by `coset_nodalPolynomial_sum_circuit_exists`.
`sum_over_coset_classes_circuit_exists` combines a list of such coset classes, each with its own
small local-factor circuit, into one circuit via `sumAlgCircuit`.

## The bundled constraint

`bundledConstraint_term1_eq_weighted_class_sum` and `bundledConstraint_term2_eq_class_sum` regroup
the two `Σ_v` summands of `UniColorConstraint.bundledConstraint` over a coset-class partition of
`V`, and `bundledConstraint_circuit_exists` builds a circuit for the whole bundled constraint from
that partition. The last section builds the per-class local factors (`vertexFactor`) from
`exists_algCircuit_coloringAllowed`.

The class decomposition is a hypothesis of these theorems.
`PCP.BGHSV05.ConstraintCircuit.VertexClassCosets` supplies it for the de Bruijn vertex set (a
partition into six families, with `vTypeOf`, `extraInputVertex`, `selectorZero` and `selectorOne`
constant on each class, each family aggregated with
`sum_over_coset_classes_circuit_exists_weighted'`), and
`PCP.BGHSV05.ConstraintCircuit.ClassPartition` combines the families into one index.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Polynomial
open PCP.BenSassonSudan

/-! ## Part (a): the product form of a subspace polynomial -/

section ProductForm

variable {F : Type} [Field F] [CharP F 2]

/-- **The product form of a subspace polynomial.** If `S` is exactly the size-`2 ^ i` binary span
of `v 0, …, v (i - 1)` (the set `additiveSubspacePolynomial_eval_eq_zero_iff` identifies as the
polynomial's root set), the polynomial is the vanishing polynomial `∏_{a ∈ S} (X - a)` of `S`.
The proof uses the root set and degree of `additiveSubspacePolynomial`, and the fact that a monic
polynomial with as many distinct roots as its degree is the product of the corresponding linear
factors (`Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq`). -/
theorem additiveSubspacePolynomial_eq_prod
    (v : ℕ → F) (i : ℕ) (S : Finset F) (hcard : S.card = 2 ^ i)
    (hmem : ∀ x, x ∈ S ↔ binarySpanMember v i x) :
    additiveSubspacePolynomial v i = ∏ a ∈ S, (X - C a) := by
  classical
  set p := additiveSubspacePolynomial v i with hp_def
  have hmonicDeg : p.IsMonicOfDegree (2 ^ i) := additiveSubspacePolynomial_isMonicOfDegree v i
  have hmonic : p.Monic := hmonicDeg.monic
  have hdeg : p.natDegree = 2 ^ i := hmonicDeg.natDegree_eq
  have hp_ne : p ≠ 0 := hmonic.ne_zero
  have hroot : ∀ a ∈ S, p.IsRoot a := by
    intro a ha
    have hspan : binarySpanMember v i a := (hmem a).mp ha
    exact (additiveSubspacePolynomial_eval_eq_zero_iff v (by
      have h2 : (2 : F) = 0 := by
        have := CharP.cast_eq_zero F 2
        simpa using this
      exact h2) i a).mpr hspan
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ S
    · have hcount1 : S.val.count a = 1 := by
        rw [Multiset.count_eq_one_of_mem S.nodup ha]
      rw [hcount1, Polynomial.count_roots]
      have hisroot : p.IsRoot a := hroot a ha
      exact Polynomial.rootMultiplicity_pos hp_ne |>.mpr hisroot
    · have hcount0 : S.val.count a = 0 := by
        rw [Multiset.count_eq_zero]
        exact fun h => ha h
      rw [hcount0]
      exact Nat.zero_le _
  have hcardle : S.card ≤ p.roots.card := by
    have := Multiset.card_le_card hle
    simpa using this
  have hrootsle : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have hrootscard : p.roots.card = p.natDegree := by omega
  have hprodroots : (p.roots.map (fun a => X - C a)).prod = p :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hrootscard
  have hcardeq : S.val.card = p.roots.card := by
    rw [hrootscard, hdeg, ← hcard]
    rfl
  have hseq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle (le_of_eq hcardeq.symm)
  rw [← hprodroots, ← hseq]
  rfl

end ProductForm

/-! ## Part (a), continued: an `O(i)`-size circuit for the subspace polynomial

`subspaceCircuit` follows `additiveSubspacePolynomial`'s depth-`i` recursion gate for gate, using
`AlgCircuit.letIn` to bind the previous level's value to a fresh wire instead of copying its
syntax tree. This sharing keeps the circuit linear in `i`: unfolding the recursion
`p ^ 2 - C a * p` naively (substituting the definition of `p` at each level) would duplicate `p`
at every step and cost `Θ(2 ^ i)` gates. -/

section Circuit

variable {F : Type} [Field F]

/-- An `AlgCircuit F 1` computing `additiveSubspacePolynomial v i` in its single free variable,
by the same depth-`i` recursion, with the repeated sub-polynomial shared via one `letIn` per
level (`eval_subspaceCircuit`, `size_subspaceCircuit_le`). -/
def subspaceCircuit (v : ℕ → F) : ℕ → AlgCircuit F 1
  | 0 => .var 0
  | i + 1 =>
      let a : F := (additiveSubspacePolynomial v i).eval (v i)
      .letIn (subspaceCircuit v i)
        (.add (.mul (.var (Fin.last 1)) (.var (Fin.last 1)))
          (.mul (.const (-a)) (.var (Fin.last 1))))

/-- **Correctness**: `subspaceCircuit` computes exactly `additiveSubspacePolynomial`. -/
theorem eval_subspaceCircuit (v : ℕ → F) (i : ℕ) (x : F) :
    (subspaceCircuit v i).eval (fun _ => x) = (additiveSubspacePolynomial v i).eval x := by
  induction i with
  | zero => simp [subspaceCircuit, AlgCircuit.eval, additiveSubspacePolynomial]
  | succ i ih =>
      simp only [subspaceCircuit, AlgCircuit.eval, Fin.snoc_last, ih]
      simp only [additiveSubspacePolynomial, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_C]
      ring

/-- One `letIn` level of `subspaceCircuit` costs exactly `7` gates on top of the previous level:
one shared wire for the previous value, squared and linearly corrected. -/
theorem size_subspaceCircuit_succ (v : ℕ → F) (i : ℕ) :
    (subspaceCircuit v (i + 1)).size = (subspaceCircuit v i).size + 7 := by
  simp only [subspaceCircuit, AlgCircuit.size]

/-- **The size bound**: `subspaceCircuit v i` has at most `7 * i + 1` gates. At the basis of the
vertex carrier this is `O(carrierDim) = O(log Hset.card)`, against the `Θ(Hset.card)` cost of
expanding the polynomial's monomials. -/
theorem size_subspaceCircuit_le (v : ℕ → F) (i : ℕ) :
    (subspaceCircuit v i).size ≤ 7 * i + 1 := by
  induction i with
  | zero => simp [subspaceCircuit, AlgCircuit.size]
  | succ i ih => rw [size_subspaceCircuit_succ]; omega

end Circuit

/-! ## Part (a), continued: from `Z_Hset` to `nodalPolynomial`

The results above give a small circuit for the vanishing polynomial of a subspace, but the summand
of `bundledConstraint` (`PCP.BGHSV05.CSP.ColorConstraint`) is the Lagrange basis polynomial
`nodalPolynomial Hset h = Lagrange.basis Hset id h`, which is `Z_Hset(X) / ((X - h) · Z_Hset'(h))`:
the same vanishing polynomial, divided by the linear factor at `h` and normalized by a scalar. The
scalar `Z_Hset'(h)` is a single constant in a `mul` gate; the quotient by `X - h` needs its own
circuit, built in Part (b). -/

/-! ## Part (b): the quotient circuit, by case-split recursion on the target point

Choosing the enumeration so that `v 0 = h` would make `X - h` divide every level of the subspace
recursion and give an `O(i)`-size circuit, but it needs a Steinitz-exchange argument (`h` extends to
a basis of the span, with the same binary-span Finset at every level), which is not formalized here.

This section uses an argument with no basis exchange: split on the top bit of `h`'s index in the
`binarySpanPoint` enumeration (following `binarySpanPoint`'s own recursion) and combine the two
half-span quotients by cancellation identities in the polynomial ring
(`Lagrange.nodal_eq_mul_nodal_erase`, `Finset.prod_image`), without dividing. This costs a fresh
`O(j)`-size copy of `subspaceCircuit v j` at every level `j` of the recursion (the shift needed when
the bit is `1` prevents sharing that copy with neighbouring levels), so the resulting bound is
quadratic in `i`: `O(i²)` gates, not `O(i)`. -/

section QuotientCircuit

variable {F : Type} [Field F]

/-- The Finset of the binary span of `v 0, …, v (j - 1)`, as the image of the enumeration
`binarySpanPoint v j` on indices below `2 ^ j`; it has at most `2 ^ j` elements. -/
noncomputable def binarySpanFinset [DecidableEq F] (v : ℕ → F) (j : ℕ) : Finset F :=
  (Finset.range (2 ^ j)).image (binarySpanPoint v j)

/-- **Surjectivity of `binarySpanPoint` onto the binary span.** Every member of the binary span (in
the `binarySpanMember` sense) is `binarySpanPoint v j k` for some `k < 2 ^ j`. With
`binarySpanPoint_mem` (the converse), this identifies the image of `binarySpanPoint` with the span,
with no injectivity or nonvanishing hypothesis. -/
theorem binarySpanMember_iff_exists_binarySpanPoint (v : ℕ → F) :
    ∀ (j : ℕ) (x : F), binarySpanMember v j x ↔ ∃ k, k < 2 ^ j ∧ binarySpanPoint v j k = x := by
  intro j
  induction j with
  | zero =>
      intro x
      simp only [binarySpanMember]
      constructor
      · rintro rfl; exact ⟨0, by norm_num, rfl⟩
      · rintro ⟨k, hk, hkx⟩
        have hk0 : k = 0 := by omega
        subst hk0
        simpa [binarySpanPoint] using hkx.symm
  | succ j ih =>
      intro x
      rw [binarySpanMember]
      constructor
      · rintro (h1 | h2)
        · obtain ⟨k, hk, hkx⟩ := (ih x).mp h1
          exact ⟨k, by omega, by simp only [binarySpanPoint, ite_eq_left hk]; exact hkx⟩
        · obtain ⟨k, hk, hkx⟩ := (ih (x - v j)).mp h2
          refine ⟨k + 2 ^ j, by omega, ?_⟩
          have hnotlt : ¬ (k + 2 ^ j < 2 ^ j) := by omega
          have hsub : k + 2 ^ j - 2 ^ j = k := by omega
          simp only [binarySpanPoint, ite_eq_right hnotlt, hsub, hkx]
          ring
      · rintro ⟨k, hk, hkx⟩
        by_cases hklt : k < 2 ^ j
        · exact Or.inl ((ih x).mpr ⟨k, hklt, by simpa only [binarySpanPoint, ite_eq_left hklt] using hkx⟩)
        · refine Or.inr ((ih (x - v j)).mpr ⟨k - 2 ^ j, by rw [pow_succ] at hk; omega, ?_⟩)
          have hthis := hkx
          simp only [binarySpanPoint, ite_eq_right hklt] at hthis
          rw [← hthis]; ring

theorem binarySpanFinset_mem_iff [DecidableEq F] (v : ℕ → F) (j : ℕ) (x : F) :
    x ∈ binarySpanFinset v j ↔ binarySpanMember v j x := by
  simp only [binarySpanFinset, Finset.mem_image, Finset.mem_range,
    binarySpanMember_iff_exists_binarySpanPoint]

theorem binarySpanFinset_card_le [DecidableEq F] (v : ℕ → F) (j : ℕ) :
    (binarySpanFinset v j).card ≤ 2 ^ j := by
  calc (binarySpanFinset v j).card ≤ (Finset.range (2 ^ j)).card := Finset.card_image_le
    _ = 2 ^ j := Finset.card_range _

theorem binarySpanFinset_succ_eq [DecidableEq F] (v : ℕ → F) (j : ℕ) :
    binarySpanFinset v (j + 1) =
      binarySpanFinset v j ∪ (binarySpanFinset v j).image (fun a => v j + a) := by
  ext x
  simp only [binarySpanFinset_mem_iff, Finset.mem_union, Finset.mem_image, binarySpanMember]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl h1
    · exact Or.inr ⟨x - v j, h2, by ring⟩
  · rintro (h1 | ⟨a, ha, rfl⟩)
    · exact Or.inl h1
    · exact Or.inr (by simpa using ha)

theorem binarySpanFinset_card_pred [DecidableEq F] (v : ℕ → F) (j : ℕ)
    (h : (binarySpanFinset v (j + 1)).card = 2 ^ (j + 1)) :
    (binarySpanFinset v j).card = 2 ^ j := by
  have hTcard : ((binarySpanFinset v j).image (fun a => v j + a)).card =
      (binarySpanFinset v j).card :=
    Finset.card_image_of_injective _ (add_right_injective (v j))
  have hle : (binarySpanFinset v (j + 1)).card ≤
      (binarySpanFinset v j).card + (binarySpanFinset v j).card := by
    rw [binarySpanFinset_succ_eq]
    calc (binarySpanFinset v j ∪ (binarySpanFinset v j).image (fun a => v j + a)).card ≤
        (binarySpanFinset v j).card + ((binarySpanFinset v j).image (fun a => v j + a)).card :=
          Finset.card_union_le _ _
      _ = (binarySpanFinset v j).card + (binarySpanFinset v j).card := by rw [hTcard]
  have hle2 : (binarySpanFinset v j).card ≤ 2 ^ j := binarySpanFinset_card_le v j
  rw [h] at hle
  have h2 : (2:ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
  omega

theorem binarySpanFinset_disjoint [DecidableEq F] (v : ℕ → F) (j : ℕ)
    (h : (binarySpanFinset v (j + 1)).card = 2 ^ (j + 1)) :
    Disjoint (binarySpanFinset v j) ((binarySpanFinset v j).image (fun a => v j + a)) := by
  have hcardj := binarySpanFinset_card_pred v j h
  have hTcard : ((binarySpanFinset v j).image (fun a => v j + a)).card = 2 ^ j := by
    rw [Finset.card_image_of_injective _ (add_right_injective (v j)), hcardj]
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  have hunion := binarySpanFinset_succ_eq v j
  have hcu := Finset.card_union_add_card_inter (binarySpanFinset v j)
    ((binarySpanFinset v j).image (fun a => v j + a))
  rw [← hunion, h, hcardj, hTcard] at hcu
  omega

/-- Shift the free variable of a circuit by a constant:
`(shiftCircuit c C).eval x = C.eval (x - c)`. Built via one `letIn` binding the shifted input,
with `C` re-scoped into the extended context by `mapVar` (which `size_mapVar` shows is exactly
size-preserving) rather than duplicated. -/
noncomputable def shiftCircuit (c : F) (C : AlgCircuit F 1) : AlgCircuit F 1 :=
  .letIn (.add (.var 0) (.const (-c))) (AlgCircuit.mapVar (fun _ => Fin.last 1) C)

theorem eval_shiftCircuit (c : F) (C : AlgCircuit F 1) (x : F) :
    (shiftCircuit c C).eval (fun _ => x) = C.eval (fun _ => x - c) := by
  simp only [shiftCircuit, AlgCircuit.eval, AlgCircuit.eval_mapVar]
  congr 1
  funext i
  simp only [Function.comp_apply, Fin.snoc_last]
  ring

theorem size_shiftCircuit (c : F) (C : AlgCircuit F 1) :
    (shiftCircuit c C).size = C.size + 3 := by
  simp only [shiftCircuit, AlgCircuit.size, AlgCircuit.size_mapVar]
  omega

variable [DecidableEq F]

/-- **Generic erase-cancellation.** If `B`'s nodal polynomial factors as `A`'s times `D`, and `h`
belongs to both `A` and `B`, the same factorization holds after erasing `h` from each side. Proved
by cancelling the shared linear factor `X - C h` from `Lagrange.nodal_eq_mul_nodal_erase` applied
at `A` and at `B`. -/
theorem nodal_erase_cancel {A B : Finset F} {D : Polynomial F} {h : F}
    (hA : h ∈ A) (hB : h ∈ B)
    (hBeq : Lagrange.nodal B (id : F → F) = Lagrange.nodal A (id : F → F) * D) :
    Lagrange.nodal (B.erase h) (id : F → F) = Lagrange.nodal (A.erase h) (id : F → F) * D := by
  have hxA := Lagrange.nodal_eq_mul_nodal_erase (v := (id : F → F)) hA
  have hxB := Lagrange.nodal_eq_mul_nodal_erase (v := (id : F → F)) hB
  simp only [id_eq] at hxA hxB
  have hne : (Polynomial.X - Polynomial.C h) ≠ 0 := Polynomial.X_sub_C_ne_zero h
  apply mul_left_cancel₀ hne
  calc (Polynomial.X - Polynomial.C h) * Lagrange.nodal (B.erase h) (id : F → F)
      = Lagrange.nodal B (id : F → F) := hxB.symm
    _ = Lagrange.nodal A (id : F → F) * D := hBeq
    _ = (Polynomial.X - Polynomial.C h) * Lagrange.nodal (A.erase h) (id : F → F) * D := by
        rw [hxA]
    _ = (Polynomial.X - Polynomial.C h) *
          (Lagrange.nodal (A.erase h) (id : F → F) * D) := by ring

/-- Unwinding `nodalPolynomial` (`= Lagrange.basis`) via mathlib's barycentric identity
(`basis_eq_prod_sub_inv_mul_nodal_div`) and the exact-division identity
(`nodal_erase_eq_nodal_div`): the nodal polynomial is the nodal weight times the nodal polynomial of
everything *but* `h`. -/
theorem nodalPolynomial_eq_mul_nodal_erase (S : Finset F) (h : F) (hh : h ∈ S) :
    nodalPolynomial S h =
      Polynomial.C (Lagrange.nodalWeight S (id : F → F) h) * Lagrange.nodal (S.erase h) (id : F → F) := by
  rw [nodalPolynomial, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hh,
    Lagrange.nodal_erase_eq_nodal_div hh]

/-- The evaluation-level reindexing identity for the shifted half (Case B of
`nodalPolynomial_circuit_aux`): erasing the shifted point `c + a` from the shifted image of `U` and
evaluating at `x` is the same as erasing `a` from `U` and evaluating at `x - c`. Proved by
`Finset.image_erase` and `Finset.prod_image`, without `Polynomial.comp`. -/
theorem eval_nodal_image_erase_shift (c : F) (U : Finset F) (a : F) (x : F) :
    (Lagrange.nodal ((U.image (fun b => c + b)).erase (c + a)) (id : F → F)).eval x =
      (Lagrange.nodal (U.erase a) (id : F → F)).eval (x - c) := by
  have hinj : Function.Injective (fun b : F => c + b) := add_right_injective c
  rw [← Finset.image_erase hinj]
  rw [Lagrange.eval_nodal, Lagrange.eval_nodal, Finset.prod_image hinj.injOn]
  apply Finset.prod_congr rfl
  intro y _
  simp only [id_eq]
  ring

variable [CharP F 2]

omit [DecidableEq F] in
theorem char_two_eq_zero : (2 : F) = 0 := by
  have h := CharP.cast_eq_zero F 2
  simpa using h

/-- **The quotient circuit, by case-split recursion on the target index.** For an enumerator `v`
and level `j` such that `binarySpanFinset v j` has `2 ^ j` elements, every point
`binarySpanPoint v j k` with `k < 2 ^ j` has a circuit of size at most `4 * j ^ 2 + 4 * j + 1`
computing its `nodalPolynomial`. The bound is quadratic: peeling the top bit of `k` (following
`binarySpanPoint`'s own recursion) needs a shift of the recursive circuit whenever that bit is `1`,
and that shift prevents sharing `subspaceCircuit v j` across levels (see the section docstring). -/
theorem nodalPolynomial_circuit_aux (v : ℕ → F) :
    ∀ j : ℕ, (binarySpanFinset v j).card = 2 ^ j → ∀ k : ℕ, k < 2 ^ j →
      ∃ C : AlgCircuit F 1, C.size ≤ 4 * j ^ 2 + 4 * j + 1 ∧
        ∀ x : F, C.eval (fun _ => x) =
          (nodalPolynomial (binarySpanFinset v j) (binarySpanPoint v j k)).eval x := by
  intro j
  induction j with
  | zero =>
    intro _ k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hS0 : binarySpanFinset v 0 = ({0} : Finset F) := by
      ext y
      simp [binarySpanFinset_mem_iff, binarySpanMember]
    refine ⟨.const 1, by simp [AlgCircuit.size], fun x => ?_⟩
    have hpt : binarySpanPoint v 0 0 = (0 : F) := rfl
    simp only [AlgCircuit.eval]
    rw [hpt, hS0, nodalPolynomial, Lagrange.basis_singleton]
    simp
  | succ j ih =>
    intro hcard1 k hk
    have hcardj : (binarySpanFinset v j).card = 2 ^ j := binarySpanFinset_card_pred v j hcard1
    have hmemj : ∀ x, x ∈ binarySpanFinset v j ↔ binarySpanMember v j x :=
      binarySpanFinset_mem_iff v j
    have hmemj1 : ∀ x, x ∈ binarySpanFinset v (j + 1) ↔ binarySpanMember v (j + 1) x :=
      binarySpanFinset_mem_iff v (j + 1)
    have hZj_nodal : Lagrange.nodal (binarySpanFinset v j) (id : F → F) =
        additiveSubspacePolynomial v j :=
      (additiveSubspacePolynomial_eq_prod v j (binarySpanFinset v j) hcardj hmemj).symm
    by_cases hklow : k < 2 ^ j
    · -- Case A: the top bit of `k` is `0`, so `h` is already a point of the level-`j` span.
      obtain ⟨Q, hQsize, hQeval⟩ := ih hcardj k hklow
      have hpt_eq : binarySpanPoint v (j + 1) k = binarySpanPoint v j k := by
        simp only [binarySpanPoint, ite_eq_left hklow]
      have hh_j : binarySpanPoint v j k ∈ binarySpanFinset v j :=
        (hmemj _).mpr (binarySpanPoint_mem v hklow)
      have hh_j1 : binarySpanPoint v j k ∈ binarySpanFinset v (j + 1) := by
        rw [hmemj1]
        exact Or.inl ((hmemj _).mp hh_j)
      set c : F := (additiveSubspacePolynomial v j).eval (v j) with hc_def
      have hZj1_eq : Lagrange.nodal (binarySpanFinset v (j + 1)) (id : F → F) =
          Lagrange.nodal (binarySpanFinset v j) (id : F → F) *
            (additiveSubspacePolynomial v j - Polynomial.C c) := by
        have hstep : additiveSubspacePolynomial v (j + 1) =
            additiveSubspacePolynomial v j *
              (additiveSubspacePolynomial v j - Polynomial.C c) := by
          rw [additiveSubspacePolynomial]; ring
        have hZj1_nodal : Lagrange.nodal (binarySpanFinset v (j + 1)) (id : F → F) =
            additiveSubspacePolynomial v (j + 1) :=
          (additiveSubspacePolynomial_eq_prod v (j + 1) (binarySpanFinset v (j + 1))
            hcard1 hmemj1).symm
        rw [hZj1_nodal, hstep, hZj_nodal]
      have hcancel := nodal_erase_cancel hh_j hh_j1 hZj1_eq
      have hw_j_ne : Lagrange.nodalWeight (binarySpanFinset v j) (id : F → F)
          (binarySpanPoint v j k) ≠ 0 :=
        Lagrange.nodalWeight_ne_zero Function.injective_id.injOn hh_j
      set scalarA : F :=
        Lagrange.nodalWeight (binarySpanFinset v (j + 1)) (id : F → F) (binarySpanPoint v j k) *
          (Lagrange.nodalWeight (binarySpanFinset v j) (id : F → F)
            (binarySpanPoint v j k))⁻¹ with hscalarA_def
      have hCcombine : Polynomial.C (Lagrange.nodalWeight (binarySpanFinset v (j + 1))
          (id : F → F) (binarySpanPoint v j k)) =
          Polynomial.C scalarA *
            Polynomial.C (Lagrange.nodalWeight (binarySpanFinset v j) (id : F → F)
              (binarySpanPoint v j k)) := by
        rw [← Polynomial.C_mul]
        congr 1
        rw [hscalarA_def, mul_assoc, inv_mul_cancel₀ hw_j_ne, mul_one]
      have heval1 : nodalPolynomial (binarySpanFinset v (j + 1)) (binarySpanPoint v j k) =
          Polynomial.C scalarA *
            (nodalPolynomial (binarySpanFinset v j) (binarySpanPoint v j k) *
              (additiveSubspacePolynomial v j - Polynomial.C c)) := by
        rw [nodalPolynomial_eq_mul_nodal_erase _ _ hh_j1, hcancel, hCcombine,
          nodalPolynomial_eq_mul_nodal_erase _ _ hh_j]
        ring
      refine ⟨.mul (.const scalarA) (.mul Q (.add (subspaceCircuit v j) (.const (-c)))),
        ?_, fun x => ?_⟩
      · have h1 := hQsize
        have h2 := size_subspaceCircuit_le v j
        simp only [AlgCircuit.size]
        nlinarith
      · rw [hpt_eq]
        simp only [AlgCircuit.eval]
        rw [hQeval, eval_subspaceCircuit]
        have heval1x := congrArg (Polynomial.eval x) heval1
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C] at heval1x
        rw [heval1x]
        ring
    · -- Case B: the top bit of `k` is `1`, so `h = v j + h'` for a level-`j` point `h'`.
      have hk' : k - 2 ^ j < 2 ^ j := by
        have hpow : (2:ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
        omega
      obtain ⟨Q', hQ'size, hQ'eval⟩ := ih hcardj (k - 2 ^ j) hk'
      have hpt_eq : binarySpanPoint v (j + 1) k = v j + binarySpanPoint v j (k - 2 ^ j) := by
        simp only [binarySpanPoint, ite_eq_right hklow]
      have hh'_j : binarySpanPoint v j (k - 2 ^ j) ∈ binarySpanFinset v j :=
        (hmemj _).mpr (binarySpanPoint_mem v hk')
      have hh_j1 : v j + binarySpanPoint v j (k - 2 ^ j) ∈ binarySpanFinset v (j + 1) := by
        rw [hmemj1]
        right
        have heq : v j + binarySpanPoint v j (k - 2 ^ j) - v j = binarySpanPoint v j (k - 2 ^ j) := by
          ring
        rw [heq]
        exact (hmemj _).mp hh'_j
      have hh_T : v j + binarySpanPoint v j (k - 2 ^ j) ∈
          (binarySpanFinset v j).image (fun a => v j + a) :=
        Finset.mem_image.mpr ⟨_, hh'_j, rfl⟩
      have hunion : binarySpanFinset v (j + 1) =
          binarySpanFinset v j ∪ (binarySpanFinset v j).image (fun a => v j + a) :=
        binarySpanFinset_succ_eq v j
      have hdisj : Disjoint (binarySpanFinset v j)
          ((binarySpanFinset v j).image (fun a => v j + a)) :=
        binarySpanFinset_disjoint v j hcard1
      have hZj1_eq : Lagrange.nodal (binarySpanFinset v (j + 1)) (id : F → F) =
          Lagrange.nodal ((binarySpanFinset v j).image (fun a => v j + a)) (id : F → F) *
            Lagrange.nodal (binarySpanFinset v j) (id : F → F) := by
        rw [hunion, Lagrange.nodal_eq, Lagrange.nodal_eq, Lagrange.nodal_eq,
          Finset.prod_union hdisj]
        ring
      have hcancel := nodal_erase_cancel hh_T hh_j1 hZj1_eq
      have heval_shift : ∀ y : F,
          (Lagrange.nodal
              (((binarySpanFinset v j).image (fun a => v j + a)).erase
                (v j + binarySpanPoint v j (k - 2 ^ j))) (id : F → F)).eval y =
            (Lagrange.nodal ((binarySpanFinset v j).erase (binarySpanPoint v j (k - 2 ^ j)))
              (id : F → F)).eval (y - v j) :=
        fun y => eval_nodal_image_erase_shift (v j) (binarySpanFinset v j)
          (binarySpanPoint v j (k - 2 ^ j)) y
      have hw'_ne : Lagrange.nodalWeight (binarySpanFinset v j) (id : F → F)
          (binarySpanPoint v j (k - 2 ^ j)) ≠ 0 :=
        Lagrange.nodalWeight_ne_zero Function.injective_id.injOn hh'_j
      set scalarB : F :=
        Lagrange.nodalWeight (binarySpanFinset v (j + 1)) (id : F → F)
            (v j + binarySpanPoint v j (k - 2 ^ j)) *
          (Lagrange.nodalWeight (binarySpanFinset v j) (id : F → F)
            (binarySpanPoint v j (k - 2 ^ j)))⁻¹ with hscalarB_def
      refine ⟨.mul (.const scalarB) (.mul (subspaceCircuit v j) (shiftCircuit (v j) Q')),
        ?_, fun x => ?_⟩
      · have h1 := hQ'size
        have h2 := size_subspaceCircuit_le v j
        have h3 := size_shiftCircuit (v j) Q'
        simp only [AlgCircuit.size]
        nlinarith
      · rw [hpt_eq]
        simp only [AlgCircuit.eval]
        rw [eval_subspaceCircuit, eval_shiftCircuit, hQ'eval]
        have e1 : (nodalPolynomial (binarySpanFinset v (j + 1))
            (v j + binarySpanPoint v j (k - 2 ^ j))).eval x =
            Lagrange.nodalWeight (binarySpanFinset v (j + 1)) (id : F → F)
                (v j + binarySpanPoint v j (k - 2 ^ j)) *
              (Lagrange.nodal
                  (((binarySpanFinset v j).image (fun a => v j + a)).erase
                    (v j + binarySpanPoint v j (k - 2 ^ j))) (id : F → F)).eval x *
              (additiveSubspacePolynomial v j).eval x := by
          have hthis := congrArg (Polynomial.eval x)
            (nodalPolynomial_eq_mul_nodal_erase (binarySpanFinset v (j + 1))
              (v j + binarySpanPoint v j (k - 2 ^ j)) hh_j1)
          rw [Polynomial.eval_mul, Polynomial.eval_C] at hthis
          have hcancel_eval := congrArg (Polynomial.eval x) hcancel
          rw [Polynomial.eval_mul, hZj_nodal] at hcancel_eval
          rw [hthis, hcancel_eval]
          ring
        have e2 : (Lagrange.nodal ((binarySpanFinset v j).erase (binarySpanPoint v j (k - 2 ^ j)))
            (id : F → F)).eval (x - v j) =
            (Lagrange.nodalWeight (binarySpanFinset v j) (id : F → F)
              (binarySpanPoint v j (k - 2 ^ j)))⁻¹ *
              (nodalPolynomial (binarySpanFinset v j) (binarySpanPoint v j (k - 2 ^ j))).eval
                (x - v j) := by
          have hthis := congrArg (Polynomial.eval (x - v j))
            (nodalPolynomial_eq_mul_nodal_erase (binarySpanFinset v j)
              (binarySpanPoint v j (k - 2 ^ j)) hh'_j)
          rw [Polynomial.eval_mul, Polynomial.eval_C] at hthis
          rw [hthis, ← mul_assoc, inv_mul_cancel₀ hw'_ne, one_mul]
        rw [e1, heval_shift x, e2, hscalarB_def]
        ring

end QuotientCircuit

/-- **The `nodalPolynomial` circuit, with a quadratic size bound.** For `S` the full binary span of
`v 0, …, v (i - 1)` (with `2 ^ i` elements) and `h ∈ S`, there is a circuit of size at most
`4 * i ^ 2 + 4 * i + 1` computing `nodalPolynomial S h`, obtained from
`nodalPolynomial_circuit_aux`. -/
theorem nodalPolynomial_circuit_exists
    {F : Type} [Field F] [DecidableEq F] [CharP F 2] (v : ℕ → F) (i : ℕ) (S : Finset F) (h : F)
    (hcard : S.card = 2 ^ i) (hmem : ∀ x, x ∈ S ↔ binarySpanMember v i x) (hh : h ∈ S) :
    ∃ C : AlgCircuit F 1, C.size ≤ 4 * i ^ 2 + 4 * i + 1 ∧
      ∀ x : F, C.eval (fun _ => x) = (nodalPolynomial S h).eval x := by
  have hSeq : S = binarySpanFinset v i := by
    ext y; rw [hmem, binarySpanFinset_mem_iff]
  rw [hSeq] at hcard hh ⊢
  simp only [binarySpanFinset, Finset.mem_image, Finset.mem_range] at hh
  obtain ⟨k0, hk0, hk0eq⟩ := hh
  obtain ⟨C, hCsize, hCeval⟩ := nodalPolynomial_circuit_aux v i hcard k0 hk0
  refine ⟨C, hCsize, fun x => ?_⟩
  rw [← hk0eq]
  exact hCeval x

/-! ## Part (c): the coset-indicator interpolant

The regrouping of the sum over `v : V` uses classes that are cosets `c + W` of a sub-span `W` of
`Hset`; `PCP.BGHSV05.ConstraintCircuit.VertexClassCosets` constructs the partition. This section
works with arbitrary coset data and proves the closed form of `Σ_{a ∈ c+W} nodalPolynomial H a`
(the sum, over one coset, of the Lagrange basis polynomials of the full node set `H`), then builds
a small circuit for it.

**The closed form.** Write `Z_W` for the vanishing (subspace) polynomial of `W`, and `Ĥ := Z_W '' H`
for the image of `H` under `Z_W` (itself a binary span, of dimension `dim H - dim W`, by the tower
identity `Z_H = Z_Ĥ ∘ Z_W`, `nodal_tower_eq` below). Then, for `c ∈ H`:

`Σ_{a ∈ c+W} nodalPolynomial H a = (nodalPolynomial Ĥ (Z_W c)) ∘ Z_W`

so the coset sum is the quotient-level Lagrange basis polynomial at the image point, composed with
`Z_W`. Since `Z_W` is additive in characteristic two, it is constant, equal to `Z_W(c)`, on the
coset, and the vanishing polynomial of the coset is `Z_W(X) - Z_W(c)` (`nodal_coset_eq`). The
proof (`coset_nodalPolynomial_sum_eq`) factors `Z_H` as the vanishing polynomial of the coset times
that of its complement, identifies the complement's factor through the quotient
(`nodal_complement_eq`), and sums the coset's own Lagrange basis polynomials to `1`
(`Lagrange.sum_basis`).

**The circuit.** `Z_W` has an `O(dim W)` circuit (`subspaceCircuit`) and the quotient nodal
polynomial `nodalPolynomial Ĥ (Z_W c)` has an `O((dim H - dim W)²)` circuit
(`nodalPolynomial_circuit_exists`). Composing them (`compCircuit`) costs the sum of the two sizes,
so the whole coset sum costs `O(dim W) + O((dim H - dim W)²)`, polynomial in `dim H` and
independent of the size of the coset (which can be exponential in `dim W`). So the regrouped sum
needs one such circuit per class, not per vertex. -/

section CosetSum

variable {F : Type} [Field F]

/-- `0` is always a member of the binary span, at every level. -/
theorem binarySpanMember_zero (v : ℕ → F) : ∀ n : ℕ, binarySpanMember v n 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact Or.inl ih

/-- The binary span is monotone in its level. -/
theorem binarySpanMember_mono (v : ℕ → F) {m : ℕ} {x : F} (hx : binarySpanMember v m x) :
    ∀ n, m ≤ n → binarySpanMember v n x := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact hx
  | succ n _ ih => exact Or.inl ih

variable [DecidableEq F]

theorem binarySpanFinset_mono (v : ℕ → F) {m n : ℕ} (hmn : m ≤ n) :
    binarySpanFinset v m ⊆ binarySpanFinset v n := by
  intro x hx
  rw [binarySpanFinset_mem_iff] at hx ⊢
  exact binarySpanMember_mono v hx n hmn

theorem binarySpanFinset_zero (v : ℕ → F) : binarySpanFinset v 0 = ({0} : Finset F) := by
  ext y
  simp [binarySpanFinset_mem_iff, binarySpanMember]

variable [CharP F 2]

omit [DecidableEq F] in
/-- `additiveSubspacePolynomial_eval_eq_zero_iff` for binary-span membership, with the
characteristic-two hypothesis discharged by `char_two_eq_zero`: the subspace polynomial vanishes on
its binary span. -/
theorem additiveSubspacePolynomial_eval_eq_zero_of_binarySpanMember
    (v : ℕ → F) (m : ℕ) {x : F} (hx : binarySpanMember v m x) :
    (additiveSubspacePolynomial v m).eval x = 0 :=
  (additiveSubspacePolynomial_eval_eq_zero_iff v char_two_eq_zero m x).mpr hx

omit [DecidableEq F] in
/-- The binary span is closed under addition: its polynomial characterization identifies it with
the kernel of an additive map (`additiveSubspacePolynomial_eval_add`), and kernels of additive maps
are closed under addition. -/
theorem binarySpanMember_add (v : ℕ → F) (n : ℕ) {x y : F}
    (hx : binarySpanMember v n x) (hy : binarySpanMember v n y) :
    binarySpanMember v n (x + y) := by
  refine (additiveSubspacePolynomial_eval_eq_zero_iff v char_two_eq_zero n (x + y)).mp ?_
  rw [additiveSubspacePolynomial_eval_add v char_two_eq_zero n x y,
    additiveSubspacePolynomial_eval_eq_zero_of_binarySpanMember v n hx,
    additiveSubspacePolynomial_eval_eq_zero_of_binarySpanMember v n hy, add_zero]

/-- The shifted enumerator: the images, under the level-`m` subspace polynomial, of the vectors
`v m, v (m + 1), …`. Its level-`d` binary span is the image of the level-`(m + d)` binary span under
the level-`m` subspace polynomial (`image_binarySpanFinset_eq`), which is the quotient `Ĥ` of the
tower identity `Z_H = Z_Ĥ ∘ Z_W`. -/
noncomputable def quotientEnum (v : ℕ → F) (m : ℕ) : ℕ → F :=
  fun k => (additiveSubspacePolynomial v m).eval (v (m + k))

/-- **The quotient identity.** The image of the level-`(m+d)` binary-span Finset under the level-`m`
subspace polynomial is exactly the level-`d` binary-span Finset of the shifted enumerator
`quotientEnum v m`. Proved by induction on `d`, reusing `binarySpanFinset_succ_eq` on both sides and
the additivity of subspace-polynomial evaluation. -/
theorem image_binarySpanFinset_eq (v : ℕ → F) (m : ℕ) : ∀ d : ℕ,
    (binarySpanFinset v (m + d)).image (fun x => (additiveSubspacePolynomial v m).eval x) =
      binarySpanFinset (quotientEnum v m) d := by
  intro d
  induction d with
  | zero =>
      rw [Nat.add_zero, binarySpanFinset_zero]
      have hsub : (binarySpanFinset v m).image
          (fun x => (additiveSubspacePolynomial v m).eval x) ⊆ ({0} : Finset F) := by
        intro y hy
        simp only [Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        simp only [Finset.mem_singleton]
        exact additiveSubspacePolynomial_eval_eq_zero_of_binarySpanMember v m
          ((binarySpanFinset_mem_iff v m x).mp hx)
      have h0mem : (0 : F) ∈ binarySpanFinset v m :=
        (binarySpanFinset_mem_iff v m 0).mpr (binarySpanMember_zero v m)
      have h0image : (0 : F) ∈ (binarySpanFinset v m).image
          (fun x => (additiveSubspacePolynomial v m).eval x) :=
        Finset.mem_image.mpr ⟨0, h0mem, additiveSubspacePolynomial_eval_eq_zero_of_binarySpanMember
          v m ((binarySpanFinset_mem_iff v m 0).mp h0mem)⟩
      exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h0image)
  | succ d ih =>
      have hstep : m + (d + 1) = (m + d) + 1 := by omega
      rw [hstep, binarySpanFinset_succ_eq, Finset.image_union, ih]
      have hsecond : ((binarySpanFinset v (m + d)).image (fun a => v (m + d) + a)).image
          (fun x => (additiveSubspacePolynomial v m).eval x) =
          (binarySpanFinset (quotientEnum v m) d).image (fun b => quotientEnum v m d + b) := by
        rw [Finset.image_image]
        rw [show ((fun x => (additiveSubspacePolynomial v m).eval x) ∘ (fun a => v (m + d) + a))
            = (fun b => quotientEnum v m d + b) ∘ (fun x => (additiveSubspacePolynomial v m).eval x)
            from by
          funext a
          simp only [Function.comp_apply, quotientEnum]
          rw [additiveSubspacePolynomial_eval_add v char_two_eq_zero]]
        rw [← Finset.image_image, ih]
      rw [hsecond, ← binarySpanFinset_succ_eq]

/-- **The quotient cardinality.** If the level-`(m+d)` and level-`m` binary-span Finsets have full
size, the quotient enumerator's level-`d` binary span has full size `2 ^ d` too: the dimension count
`dim(H/W) = dim H - dim W`. Proved by counting fibers: every fiber of the level-`m` subspace
polynomial over `binarySpanFinset v (m + d)` is a translate of `binarySpanFinset v m`, hence has
size `2 ^ m`, so `Finset.card_eq_sum_card_image` gives `2 ^ (m+d) = (image).card * 2 ^ m`. -/
theorem card_image_binarySpanFinset (v : ℕ → F) (m d : ℕ)
    (hcardH : (binarySpanFinset v (m + d)).card = 2 ^ (m + d))
    (hcardW : (binarySpanFinset v m).card = 2 ^ m) :
    (binarySpanFinset (quotientEnum v m) d).card = 2 ^ d := by
  rw [← image_binarySpanFinset_eq]
  set H := binarySpanFinset v (m + d) with hH_def
  set W := binarySpanFinset v m with hW_def
  set φ : F → F := fun x => (additiveSubspacePolynomial v m).eval x with hφ_def
  have hfiber : ∀ a ∈ H, (H.filter (fun a' => φ a' = φ a)).card = W.card := by
    intro a ha
    have himg_eq : H.filter (fun a' => φ a' = φ a) = W.image (fun w => a + w) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hxH, hxeq⟩
        have hxeq' : (additiveSubspacePolynomial v m).eval x =
            (additiveSubspacePolynomial v m).eval a := hxeq
        have hz : (additiveSubspacePolynomial v m).eval (x - a) = 0 := by
          rw [additiveSubspacePolynomial_eval_sub v char_two_eq_zero]
          rw [hxeq']; ring
        have hmemW : x - a ∈ W :=
          (binarySpanFinset_mem_iff v m _).mpr
            ((additiveSubspacePolynomial_eval_eq_zero_iff v char_two_eq_zero m _).mp hz)
        exact ⟨x - a, hmemW, by ring⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hH_def, binarySpanFinset_mem_iff]
          exact binarySpanMember_add v (m + d)
            ((binarySpanFinset_mem_iff v (m + d) a).mp ha)
            (binarySpanMember_mono v ((binarySpanFinset_mem_iff v m w).mp hw) (m + d)
              (Nat.le_add_right m d))
        · show φ (a + w) = φ a
          rw [hφ_def]
          show (additiveSubspacePolynomial v m).eval (a + w) =
            (additiveSubspacePolynomial v m).eval a
          rw [additiveSubspacePolynomial_eval_add v char_two_eq_zero,
            additiveSubspacePolynomial_eval_eq_zero_of_binarySpanMember v m
              ((binarySpanFinset_mem_iff v m w).mp hw), add_zero]
    rw [himg_eq]
    exact Finset.card_image_of_injective _ (add_right_injective a)
  have hsum : H.card = ∑ b ∈ H.image φ, (H.filter (fun a' => φ a' = b)).card :=
    Finset.card_eq_sum_card_image φ H
  have hconst : ∀ b ∈ H.image φ, (H.filter (fun a' => φ a' = b)).card = W.card := by
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact hfiber a ha
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hsum
  rw [hcardH, hcardW] at hsum
  have hpow : (2 : ℕ) ^ (m + d) = 2 ^ d * 2 ^ m := by rw [pow_add, Nat.mul_comm]
  rw [hpow] at hsum
  have hpos : 0 < (2 : ℕ) ^ m := by positivity
  exact (Nat.eq_of_mul_eq_mul_right hpos hsum).symm

omit [CharP F 2] in
/-- A monic polynomial of degree `S.card` whose root set contains `S` is the vanishing polynomial
of `S`. This is the argument of `additiveSubspacePolynomial_eq_prod`, stated separately for use in
the tower identity `nodal_tower_eq`, where the polynomial is a composition. -/
theorem eq_nodal_of_isMonicOfDegree_of_roots_subset (p : Polynomial F) (S : Finset F)
    (hmonicDeg : p.IsMonicOfDegree S.card) (hroot : ∀ a ∈ S, p.IsRoot a) :
    p = Lagrange.nodal S (id : F → F) := by
  have hmonic : p.Monic := hmonicDeg.monic
  have hdeg : p.natDegree = S.card := hmonicDeg.natDegree_eq
  have hp_ne : p ≠ 0 := hmonic.ne_zero
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ S
    · have hcount1 : S.val.count a = 1 := Multiset.count_eq_one_of_mem S.nodup ha
      rw [hcount1, Polynomial.count_roots]
      exact Polynomial.rootMultiplicity_pos hp_ne |>.mpr (hroot a ha)
    · have hnotmem : a ∉ S.val := by simpa using ha
      rw [Multiset.count_eq_zero.mpr hnotmem]
      exact Nat.zero_le _
  have hcardle : S.card ≤ p.roots.card := by
    have := Multiset.card_le_card hle
    simpa using this
  have hrootsle : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have hrootscard : p.roots.card = p.natDegree := by omega
  have hprodroots : (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod = p :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hrootscard
  have hcardeq : S.val.card = p.roots.card := by
    rw [hrootscard, hdeg]; rfl
  have hseq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle (le_of_eq hcardeq.symm)
  rw [Lagrange.nodal_eq, ← hprodroots, ← hseq]
  rfl

/-- **The tower identity.** `Lagrange.nodal H id`, the vanishing polynomial of the level-`(m+d)`
binary span `H`, equals the vanishing polynomial of the quotient span `Ĥ` (the image of `H` under
the level-`m` subspace polynomial `Z_W`) composed with `Z_W`: `Z_H = Z_Ĥ ∘ Z_W`. This is the
recursive composition structure of the additive FFT. Proved with
`eq_nodal_of_isMonicOfDegree_of_roots_subset`: `Z_Ĥ ∘ Z_W` is monic of the right degree
(`IsMonicOfDegree.comp`) and vanishes at every point of `H` (`Z_W` maps `H` into `Ĥ`, on which `Z_Ĥ`
vanishes), so it equals `Z_H`; only the root set and the degree are needed, not root
multiplicities. -/
theorem nodal_tower_eq (v : ℕ → F) (m d : ℕ)
    (hcardH : (binarySpanFinset v (m + d)).card = 2 ^ (m + d))
    (hcardW : (binarySpanFinset v m).card = 2 ^ m) :
    Lagrange.nodal (binarySpanFinset v (m + d)) (id : F → F) =
      (Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F)).comp
        (additiveSubspacePolynomial v m) := by
  have hcardĤ : (binarySpanFinset (quotientEnum v m) d).card = 2 ^ d :=
    card_image_binarySpanFinset v m d hcardH hcardW
  have hZwMonicDeg : (additiveSubspacePolynomial v m).IsMonicOfDegree (2 ^ m) :=
    additiveSubspacePolynomial_isMonicOfDegree v m
  have hQmonic : (Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F)).Monic := by
    rw [Lagrange.nodal_eq]
    exact Polynomial.monic_prod_X_sub_C id (binarySpanFinset (quotientEnum v m) d)
  have hQdeg : (Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F)).natDegree =
      (binarySpanFinset (quotientEnum v m) d).card := Lagrange.natDegree_nodal
  have hQMonicDeg :
      (Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F)).IsMonicOfDegree
        (binarySpanFinset (quotientEnum v m) d).card := ⟨hQdeg, hQmonic⟩
  have hQroot : ∀ b ∈ binarySpanFinset (quotientEnum v m) d,
      (Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F)).IsRoot b := by
    intro b hb
    show (Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F)).eval b = 0
    rw [Lagrange.eval_nodal]
    exact Finset.prod_eq_zero hb (by simp)
  have hdeg_eq : (binarySpanFinset (quotientEnum v m) d).card * 2 ^ m = 2 ^ (m + d) := by
    rw [hcardĤ, ← pow_add]
    congr 1
    omega
  have hcompMonicDeg :
      ((Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F)).comp
        (additiveSubspacePolynomial v m)).IsMonicOfDegree (2 ^ (m + d)) := by
    have h := hQMonicDeg.comp (show (2 : ℕ) ^ m ≠ 0 by positivity) hZwMonicDeg
    rwa [hdeg_eq] at h
  have hroot : ∀ a ∈ binarySpanFinset v (m + d),
      ((Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F)).comp
        (additiveSubspacePolynomial v m)).IsRoot a := by
    intro a ha
    show ((Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F)).comp
        (additiveSubspacePolynomial v m)).eval a = 0
    rw [Polynomial.eval_comp]
    apply hQroot
    have hmem : (additiveSubspacePolynomial v m).eval a ∈
        (binarySpanFinset v (m + d)).image (fun x => (additiveSubspacePolynomial v m).eval x) :=
      Finset.mem_image_of_mem _ ha
    rwa [image_binarySpanFinset_eq] at hmem
  have hcompMonicDeg' :
      ((Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F)).comp
        (additiveSubspacePolynomial v m)).IsMonicOfDegree (binarySpanFinset v (m + d)).card := by
    rwa [hcardH]
  exact (eq_nodal_of_isMonicOfDegree_of_roots_subset _ _ hcompMonicDeg' hroot).symm

/-- **The vanishing polynomial of one coset.** The vanishing polynomial of a `W`-coset `c + W` is
`Z_W` minus the constant `Z_W(c)`, by the additivity of `Z_W` and the monic/root-set uniqueness
argument of the tower identity. -/
theorem nodal_coset_eq (v : ℕ → F) (m : ℕ) (c : F)
    (hcardW : (binarySpanFinset v m).card = 2 ^ m) :
    Lagrange.nodal ((binarySpanFinset v m).image (fun w => c + w)) (id : F → F) =
      additiveSubspacePolynomial v m -
        Polynomial.C ((additiveSubspacePolynomial v m).eval c) := by
  have hcardτ : ((binarySpanFinset v m).image (fun w => c + w)).card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ (add_right_injective c), hcardW]
  have hqdeg : (-(Polynomial.C ((additiveSubspacePolynomial v m).eval c))).natDegree < 2 ^ m := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C]
    positivity
  have hmonicDeg :
      (additiveSubspacePolynomial v m -
        Polynomial.C ((additiveSubspacePolynomial v m).eval c)).IsMonicOfDegree (2 ^ m) := by
    have h := (additiveSubspacePolynomial_isMonicOfDegree v m).add_right hqdeg
    rwa [sub_eq_add_neg]
  have hmonicDeg2 :
      (additiveSubspacePolynomial v m -
        Polynomial.C ((additiveSubspacePolynomial v m).eval c)).IsMonicOfDegree
        ((binarySpanFinset v m).image (fun w => c + w)).card := by
    rwa [hcardτ]
  have hroot : ∀ a ∈ (binarySpanFinset v m).image (fun w => c + w),
      (additiveSubspacePolynomial v m -
        Polynomial.C ((additiveSubspacePolynomial v m).eval c)).IsRoot a := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨w, hw, rfl⟩ := ha
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C]
    rw [additiveSubspacePolynomial_eval_add v char_two_eq_zero,
      additiveSubspacePolynomial_eval_eq_zero_of_binarySpanMember v m
        ((binarySpanFinset_mem_iff v m w).mp hw)]
    ring
  exact (eq_nodal_of_isMonicOfDegree_of_roots_subset _ _ hmonicDeg2 hroot).symm

/-- **The vanishing polynomial of the complement of a coset.** `H \ (c+W)`, the points of `H`
outside one coset, has vanishing polynomial `(nodal (Ĥ.erase b) id) ∘ Z_W`, where `b := Z_W(c)`.
Proved from the tower identity (`Z_H = Z_Ĥ ∘ Z_W`), the one-coset identity (`nodal_coset_eq`), the
disjoint-union factorization `Z_H = Z_{c+W} · Z_{H∖(c+W)}`, and cancellation of the shared factor
`Z_{c+W} = Z_W - C b` (nonzero, being monic). -/
theorem nodal_complement_eq (v : ℕ → F) (m d : ℕ) (c : F)
    (hcardH : (binarySpanFinset v (m + d)).card = 2 ^ (m + d))
    (hcardW : (binarySpanFinset v m).card = 2 ^ m)
    (hc : c ∈ binarySpanFinset v (m + d)) :
    Lagrange.nodal (binarySpanFinset v (m + d) \
        (binarySpanFinset v m).image (fun w => c + w)) (id : F → F) =
      (Lagrange.nodal
          ((binarySpanFinset (quotientEnum v m) d).erase
            ((additiveSubspacePolynomial v m).eval c)) (id : F → F)).comp
        (additiveSubspacePolynomial v m) := by
  have hb_mem : (additiveSubspacePolynomial v m).eval c ∈
      binarySpanFinset (quotientEnum v m) d := by
    have hmem : (additiveSubspacePolynomial v m).eval c ∈
        (binarySpanFinset v (m + d)).image (fun x => (additiveSubspacePolynomial v m).eval x) :=
      Finset.mem_image_of_mem _ hc
    rwa [image_binarySpanFinset_eq] at hmem
  have hτ_sub : (binarySpanFinset v m).image (fun w => c + w) ⊆ binarySpanFinset v (m + d) := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨w, hw, rfl⟩ := ha
    rw [binarySpanFinset_mem_iff]
    exact binarySpanMember_add v (m + d) ((binarySpanFinset_mem_iff v (m + d) c).mp hc)
      (binarySpanMember_mono v ((binarySpanFinset_mem_iff v m w).mp hw) (m + d)
        (Nat.le_add_right m d))
  have hunion : binarySpanFinset v (m + d) =
      (binarySpanFinset v m).image (fun w => c + w) ∪
        (binarySpanFinset v (m + d) \ (binarySpanFinset v m).image (fun w => c + w)) :=
    (Finset.union_sdiff_of_subset hτ_sub).symm
  have hdisj : Disjoint ((binarySpanFinset v m).image (fun w => c + w))
      (binarySpanFinset v (m + d) \ (binarySpanFinset v m).image (fun w => c + w)) :=
    Finset.disjoint_sdiff
  have hHfactor : Lagrange.nodal (binarySpanFinset v (m + d)) (id : F → F) =
      Lagrange.nodal ((binarySpanFinset v m).image (fun w => c + w)) (id : F → F) *
        Lagrange.nodal (binarySpanFinset v (m + d) \
          (binarySpanFinset v m).image (fun w => c + w)) (id : F → F) := by
    conv_lhs => rw [hunion]
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_union hdisj]
  have htower := nodal_tower_eq v m d hcardH hcardW
  have hQfactor : Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F) =
      (Polynomial.X - Polynomial.C ((additiveSubspacePolynomial v m).eval c)) *
        Lagrange.nodal ((binarySpanFinset (quotientEnum v m) d).erase
          ((additiveSubspacePolynomial v m).eval c)) (id : F → F) :=
    Lagrange.nodal_eq_mul_nodal_erase hb_mem
  have hQcomp : (Lagrange.nodal (binarySpanFinset (quotientEnum v m) d) (id : F → F)).comp
      (additiveSubspacePolynomial v m) =
      (additiveSubspacePolynomial v m -
          Polynomial.C ((additiveSubspacePolynomial v m).eval c)) *
        (Lagrange.nodal ((binarySpanFinset (quotientEnum v m) d).erase
            ((additiveSubspacePolynomial v m).eval c)) (id : F → F)).comp
          (additiveSubspacePolynomial v m) := by
    conv_lhs => rw [hQfactor]
    rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  have hcoset := nodal_coset_eq v m c hcardW
  have hkey : (additiveSubspacePolynomial v m -
      Polynomial.C ((additiveSubspacePolynomial v m).eval c)) *
        Lagrange.nodal (binarySpanFinset v (m + d) \
          (binarySpanFinset v m).image (fun w => c + w)) (id : F → F) =
      (additiveSubspacePolynomial v m -
          Polynomial.C ((additiveSubspacePolynomial v m).eval c)) *
        (Lagrange.nodal ((binarySpanFinset (quotientEnum v m) d).erase
            ((additiveSubspacePolynomial v m).eval c)) (id : F → F)).comp
          (additiveSubspacePolynomial v m) := by
    rw [← hcoset, ← hHfactor, htower, hQcomp, hcoset]
  have hqdeg : (-(Polynomial.C ((additiveSubspacePolynomial v m).eval c))).natDegree < 2 ^ m := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C]
    positivity
  have hmonicDeg : (additiveSubspacePolynomial v m -
      Polynomial.C ((additiveSubspacePolynomial v m).eval c)).IsMonicOfDegree (2 ^ m) := by
    have h := (additiveSubspacePolynomial_isMonicOfDegree v m).add_right hqdeg
    rwa [sub_eq_add_neg]
  exact mul_left_cancel₀ hmonicDeg.monic.ne_zero hkey

/-- **The closed form.** The sum, over one `W`-coset `c + W`, of the Lagrange basis polynomials of
the full node set `H` equals the quotient-level Lagrange basis polynomial at the image point
`b := Z_W(c)`, composed with `Z_W`:

`Σ_{a ∈ c+W} nodalPolynomial H a = (nodalPolynomial Ĥ b) ∘ Z_W`.

Proved from `nodal_complement_eq` (the factor `nodal(H∖coset)` passes through the quotient), the
barycentric identity (`nodalPolynomial_eq_mul_nodal_erase`) applied to `H` and to the coset, and
`Lagrange.sum_basis` (the Lagrange basis polynomials of the coset sum to `1`). -/
theorem coset_nodalPolynomial_sum_eq (v : ℕ → F) (m d : ℕ) (c : F)
    (hcardH : (binarySpanFinset v (m + d)).card = 2 ^ (m + d))
    (hcardW : (binarySpanFinset v m).card = 2 ^ m)
    (hc : c ∈ binarySpanFinset v (m + d)) :
    ∑ a ∈ (binarySpanFinset v m).image (fun w => c + w),
        nodalPolynomial (binarySpanFinset v (m + d)) a =
      (nodalPolynomial (binarySpanFinset (quotientEnum v m) d)
        ((additiveSubspacePolynomial v m).eval c)).comp (additiveSubspacePolynomial v m) := by
  have hb_mem : (additiveSubspacePolynomial v m).eval c ∈
      binarySpanFinset (quotientEnum v m) d := by
    have hmem : (additiveSubspacePolynomial v m).eval c ∈
        (binarySpanFinset v (m + d)).image (fun x => (additiveSubspacePolynomial v m).eval x) :=
      Finset.mem_image_of_mem _ hc
    rwa [image_binarySpanFinset_eq] at hmem
  have hτ_sub : (binarySpanFinset v m).image (fun w => c + w) ⊆ binarySpanFinset v (m + d) := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨w, hw, rfl⟩ := ha
    rw [binarySpanFinset_mem_iff]
    exact binarySpanMember_add v (m + d) ((binarySpanFinset_mem_iff v (m + d) c).mp hc)
      (binarySpanMember_mono v ((binarySpanFinset_mem_iff v m w).mp hw) (m + d)
        (Nat.le_add_right m d))
  have hunion : binarySpanFinset v (m + d) =
      (binarySpanFinset v m).image (fun w => c + w) ∪
        (binarySpanFinset v (m + d) \ (binarySpanFinset v m).image (fun w => c + w)) :=
    (Finset.union_sdiff_of_subset hτ_sub).symm
  have hdisj : Disjoint ((binarySpanFinset v m).image (fun w => c + w))
      (binarySpanFinset v (m + d) \ (binarySpanFinset v m).image (fun w => c + w)) :=
    Finset.disjoint_sdiff
  have hHfactor : Lagrange.nodal (binarySpanFinset v (m + d)) (id : F → F) =
      Lagrange.nodal ((binarySpanFinset v m).image (fun w => c + w)) (id : F → F) *
        Lagrange.nodal (binarySpanFinset v (m + d) \
          (binarySpanFinset v m).image (fun w => c + w)) (id : F → F) := by
    conv_lhs => rw [hunion]
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_union hdisj]
  have hcomplement := nodal_complement_eq v m d c hcardH hcardW hc
  have hfactor_a : ∀ a ∈ (binarySpanFinset v m).image (fun w => c + w),
      Lagrange.nodal ((binarySpanFinset v (m + d)).erase a) (id : F → F) =
        Lagrange.nodal (((binarySpanFinset v m).image (fun w => c + w)).erase a) (id : F → F) *
          Lagrange.nodal (binarySpanFinset v (m + d) \
            (binarySpanFinset v m).image (fun w => c + w)) (id : F → F) := by
    intro a ha
    exact nodal_erase_cancel ha (hτ_sub ha) hHfactor
  have heval_const : ∀ a ∈ (binarySpanFinset v m).image (fun w => c + w),
      (Lagrange.nodal (binarySpanFinset v (m + d) \
        (binarySpanFinset v m).image (fun w => c + w)) (id : F → F)).eval a =
      (Lagrange.nodal ((binarySpanFinset (quotientEnum v m) d).erase
        ((additiveSubspacePolynomial v m).eval c)) (id : F → F)).eval
        ((additiveSubspacePolynomial v m).eval c) := by
    intro a ha
    rw [hcomplement, Polynomial.eval_comp]
    congr 1
    rw [Finset.mem_image] at ha
    obtain ⟨w, hw, rfl⟩ := ha
    rw [additiveSubspacePolynomial_eval_add v char_two_eq_zero,
      additiveSubspacePolynomial_eval_eq_zero_of_binarySpanMember v m
        ((binarySpanFinset_mem_iff v m w).mp hw), add_zero]
  have hweight_a : ∀ a ∈ (binarySpanFinset v m).image (fun w => c + w),
      Lagrange.nodalWeight (binarySpanFinset v (m + d)) (id : F → F) a =
        Lagrange.nodalWeight ((binarySpanFinset v m).image (fun w => c + w)) (id : F → F) a *
          ((Lagrange.nodal ((binarySpanFinset (quotientEnum v m) d).erase
              ((additiveSubspacePolynomial v m).eval c)) (id : F → F)).eval
              ((additiveSubspacePolynomial v m).eval c))⁻¹ := by
    intro a ha
    rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
      hfactor_a a ha, Polynomial.eval_mul]
    simp only [id_eq]
    rw [heval_const a ha, mul_inv]
  have hterm_eq : ∀ a ∈ (binarySpanFinset v m).image (fun w => c + w),
      nodalPolynomial (binarySpanFinset v (m + d)) a =
        nodalPolynomial ((binarySpanFinset v m).image (fun w => c + w)) a *
          Polynomial.C ((Lagrange.nodal ((binarySpanFinset (quotientEnum v m) d).erase
              ((additiveSubspacePolynomial v m).eval c)) (id : F → F)).eval
              ((additiveSubspacePolynomial v m).eval c))⁻¹ *
          (Lagrange.nodal ((binarySpanFinset (quotientEnum v m) d).erase
              ((additiveSubspacePolynomial v m).eval c)) (id : F → F)).comp
            (additiveSubspacePolynomial v m) := by
    intro a ha
    rw [nodalPolynomial_eq_mul_nodal_erase _ _ (hτ_sub ha), hfactor_a a ha, hweight_a a ha,
      hcomplement, nodalPolynomial_eq_mul_nodal_erase _ _ ha, Polynomial.C_mul]
    ring
  have hWne : (binarySpanFinset v m).Nonempty :=
    ⟨0, (binarySpanFinset_mem_iff v m 0).mpr (binarySpanMember_zero v m)⟩
  have hτne : ((binarySpanFinset v m).image (fun w => c + w)).Nonempty := hWne.image _
  have hsum_one : ∑ a ∈ (binarySpanFinset v m).image (fun w => c + w),
      nodalPolynomial ((binarySpanFinset v m).image (fun w => c + w)) a = 1 := by
    simp only [nodalPolynomial]
    exact Lagrange.sum_basis Function.injective_id.injOn hτne
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, ← Finset.sum_mul, hsum_one, one_mul,
    nodalPolynomial_eq_mul_nodal_erase _ _ hb_mem, Polynomial.mul_comp, Polynomial.C_comp,
    Lagrange.nodalWeight_eq_eval_nodal_erase_inv, id_eq]

end CosetSum

/-! ## Part (d): the circuit for the coset sum

`compCircuit` composes two single-variable circuits, generalizing `shiftCircuit` (a `letIn` binding
the inner circuit's output, `mapVar` re-scoping the outer circuit into the extended context) from a
fixed shift to an arbitrary inner circuit. With `coset_nodalPolynomial_sum_eq`, this turns the
closed form into a small circuit: `subspaceCircuit` (`O(m)` gates) composed with the
`nodalPolynomial_circuit_exists` circuit for the quotient set (`O(d²)` gates) computes the whole
coset sum, at a size independent of the size of the coset (which can be exponential in `m`). -/

section CosetCircuit

variable {F : Type} [Field F]

/-- The composition of two single-variable circuits: `compCircuit C1 C2` computes
`C2.eval (fun _ => C1.eval x)` at `x` (`eval_compCircuit`). It binds `C1`'s output to a fresh wire
with one `letIn` and re-scopes `C2` into the extended context with `mapVar`, as `shiftCircuit`
does for a fixed shift. -/
noncomputable def compCircuit (C1 C2 : AlgCircuit F 1) : AlgCircuit F 1 :=
  .letIn C1 (AlgCircuit.mapVar (fun _ => Fin.last 1) C2)

theorem eval_compCircuit (C1 C2 : AlgCircuit F 1) (x : F) :
    (compCircuit C1 C2).eval (fun _ => x) = C2.eval (fun _ => C1.eval (fun _ => x)) := by
  simp only [compCircuit, AlgCircuit.eval, AlgCircuit.eval_mapVar]
  congr 1

omit [Field F] in
theorem size_compCircuit (C1 C2 : AlgCircuit F 1) :
    (compCircuit C1 C2).size = C1.size + C2.size := by
  simp only [compCircuit, AlgCircuit.size, AlgCircuit.size_mapVar]

end CosetCircuit

/-- **The circuit for the coset sum.** Under the full-size hypotheses on the binary spans, there is
a circuit computing `Σ_{a ∈ c+W} nodalPolynomial H a` of size `O(m) + O(d²)`, polynomial in
`dim H = m + d` and independent of the size of the coset. It composes `subspaceCircuit v m`, which
computes `Z_W` in `O(m)` gates, with the circuit of `nodalPolynomial_circuit_exists` for the
quotient set `binarySpanFinset (quotientEnum v m) d` at `Z_W(c)`, of `O(d²)` gates, following the
closed form `coset_nodalPolynomial_sum_eq`. -/
theorem coset_nodalPolynomial_sum_circuit_exists
    {F : Type} [Field F] [DecidableEq F] [CharP F 2] (v : ℕ → F) (m d : ℕ) (c : F)
    (hcardH : (binarySpanFinset v (m + d)).card = 2 ^ (m + d))
    (hcardW : (binarySpanFinset v m).card = 2 ^ m)
    (hc : c ∈ binarySpanFinset v (m + d)) :
    ∃ C : AlgCircuit F 1, C.size ≤ 7 * m + 4 * d ^ 2 + 4 * d + 2 ∧
      ∀ x : F, C.eval (fun _ => x) =
        (∑ a ∈ (binarySpanFinset v m).image (fun w => c + w),
          nodalPolynomial (binarySpanFinset v (m + d)) a).eval x := by
  have hcardĤ : (binarySpanFinset (quotientEnum v m) d).card = 2 ^ d :=
    card_image_binarySpanFinset v m d hcardH hcardW
  have hb_mem : (additiveSubspacePolynomial v m).eval c ∈
      binarySpanFinset (quotientEnum v m) d := by
    have hmem : (additiveSubspacePolynomial v m).eval c ∈
        (binarySpanFinset v (m + d)).image (fun x => (additiveSubspacePolynomial v m).eval x) :=
      Finset.mem_image_of_mem _ hc
    rwa [image_binarySpanFinset_eq] at hmem
  obtain ⟨Q, hQsize, hQeval⟩ := nodalPolynomial_circuit_exists (quotientEnum v m) d
    (binarySpanFinset (quotientEnum v m) d) ((additiveSubspacePolynomial v m).eval c)
    hcardĤ (binarySpanFinset_mem_iff (quotientEnum v m) d) hb_mem
  refine ⟨compCircuit (subspaceCircuit v m) Q, ?_, fun x => ?_⟩
  · have h1 := size_subspaceCircuit_le v m
    rw [size_compCircuit]
    omega
  · rw [eval_compCircuit, eval_subspaceCircuit, hQeval,
      coset_nodalPolynomial_sum_eq v m d c hcardH hcardW hc, Polynomial.eval_comp]

/-! ## Part (d'): a generic sum of circuits over a `Finset`

If a family of `AlgCircuit`s, each of size at most `B`, is given pointwise over a `Finset`, there is
a single circuit computing their sum, of size linear in the cardinality of the `Finset`. Each of the
six vertex-class families of `PCP.BGHSV05.ConstraintCircuit.ClassPartition` uses this to combine its
per-class circuits into one circuit for its contribution to the sum over `v`; the per-class circuits
need not come from a single coset (`family3RootClassOf_three_eq_union` writes one class as a union
of two cosets). -/

section CircuitSum

variable {F : Type} [CommRing F]

/-- **Sum of circuits over a `Finset`.** Given, for every `i` in a `Finset` `s`, a circuit of size
`≤ B` computing `f i`, there is one circuit of size `≤ s.card * (B + 1) + 1` computing
`∑ i ∈ s, f i`, built by folding `AlgCircuit.add` over `s`. -/
theorem sum_circuit_exists_of_finset {ι : Type*} (f : ι → F → F) (B : ℕ) (s : Finset ι)
    (h : ∀ i ∈ s, ∃ C : AlgCircuit F 1, C.size ≤ B ∧ ∀ x : F, C.eval (fun _ => x) = f i x) :
    ∃ C : AlgCircuit F 1, C.size ≤ s.card * (B + 1) + 1 ∧
      ∀ x : F, C.eval (fun _ => x) = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.const 0, by simp [AlgCircuit.size], by simp [AlgCircuit.eval]⟩
  | insert a s ha ih =>
    obtain ⟨Ca, hCasize, hCaeval⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨Cs, hCssize, hCseval⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨AlgCircuit.add Ca Cs, ?_, ?_⟩
    · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      simp only [AlgCircuit.size]
      rw [hcard]
      nlinarith [hCasize, hCssize]
    · intro x
      rw [Finset.sum_insert ha]
      simp only [AlgCircuit.eval]
      rw [hCaeval, hCseval]

/-- **Sum of circuits over a `Fintype`**: `sum_circuit_exists_of_finset` indexed by an arbitrary
`Fintype` rather than an explicit `Finset`. -/
theorem sum_circuit_exists_of_fintype {ι : Type*} [Fintype ι] (f : ι → F → F) (B : ℕ)
    (h : ∀ i : ι, ∃ C : AlgCircuit F 1, C.size ≤ B ∧ ∀ x : F, C.eval (fun _ => x) = f i x) :
    ∃ C : AlgCircuit F 1, C.size ≤ (Fintype.card ι) * (B + 1) + 1 ∧
      ∀ x : F, C.eval (fun _ => x) = ∑ i, f i x :=
  sum_circuit_exists_of_finset f B Finset.univ (fun i _ => h i)

/-- **Adding two circuit-existence facts.** If `f` and `g` have circuits of sizes at most `B1` and
`B2`, then `f + g` has one, built with `AlgCircuit.add`. Stated over an arbitrary commutative ring,
so that it applies without fixing an `Algebra (ZMod 2) (AdjoinRoot q)` instance (see the section
`GenericClassCircuit` of `PCP.BGHSV05.ConstraintCircuit.VertexClassCosets`). -/
theorem add_circuit_exists {f g : F → F} {B1 B2 : ℕ}
    (h1 : ∃ C : AlgCircuit F 1, C.size ≤ B1 ∧ ∀ x : F, C.eval (fun _ => x) = f x)
    (h2 : ∃ C : AlgCircuit F 1, C.size ≤ B2 ∧ ∀ x : F, C.eval (fun _ => x) = g x) :
    ∃ C : AlgCircuit F 1, C.size ≤ B1 + B2 + 1 ∧
      ∀ x : F, C.eval (fun _ => x) = f x + g x := by
  obtain ⟨C1, hC1size, hC1eval⟩ := h1
  obtain ⟨C2, hC2size, hC2eval⟩ := h2
  refine ⟨AlgCircuit.add C1 C2, ?_, fun x => ?_⟩
  · simp only [AlgCircuit.size]; omega
  · simp only [AlgCircuit.eval]; rw [hC1eval, hC2eval]


/-- **Sum of arity-`N` circuits over a `Finset`.** Given, for every `i` in a `Finset` `s`, a circuit
in `N` variables of size `≤ B` computing `f i`, there is one circuit of size
`≤ s.card * (B + 1) + 1` computing `∑ i ∈ s, f i`, built by folding `AlgCircuit.add` over `s`. -/
theorem sum_circuit_exists_of_finset_weighted {ι : Type*} {N : ℕ} (f : ι → (Fin N → F) → F) (B : ℕ)
    (s : Finset ι)
    (h : ∀ i ∈ s, ∃ C : AlgCircuit F N, C.size ≤ B ∧ ∀ z : Fin N → F, C.eval z = f i z) :
    ∃ C : AlgCircuit F N, C.size ≤ s.card * (B + 1) + 1 ∧
      ∀ z : Fin N → F, C.eval z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.const 0, by simp [AlgCircuit.size], by simp [AlgCircuit.eval]⟩
  | insert a s ha ih =>
    obtain ⟨Ca, hCasize, hCaeval⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨Cs, hCssize, hCseval⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨AlgCircuit.add Ca Cs, ?_, ?_⟩
    · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      simp only [AlgCircuit.size]
      rw [hcard]
      nlinarith [hCasize, hCssize]
    · intro z
      rw [Finset.sum_insert ha]
      simp only [AlgCircuit.eval]
      rw [hCaeval, hCseval]

/-- **Sum of arity-`N` circuits over a `Fintype`**: `sum_circuit_exists_of_finset_weighted`, indexed
by an arbitrary `Fintype` rather than an explicit `Finset`. -/
theorem sum_circuit_exists_of_fintype_weighted {ι : Type*} [Fintype ι] {N : ℕ}
    (f : ι → (Fin N → F) → F) (B : ℕ)
    (h : ∀ i : ι, ∃ C : AlgCircuit F N, C.size ≤ B ∧ ∀ z : Fin N → F, C.eval z = f i z) :
    ∃ C : AlgCircuit F N, C.size ≤ (Fintype.card ι) * (B + 1) + 1 ∧
      ∀ z : Fin N → F, C.eval z = ∑ i, f i z :=
  sum_circuit_exists_of_finset_weighted f B Finset.univ (fun i _ => h i)

/-- **Adding two arity-`N` circuit-existence facts**: the arity-`N` version of
`add_circuit_exists`, via `AlgCircuit.add`. Used in the section `SigmaVCombination` of
`PCP.BGHSV05.ConstraintCircuit.VertexClassCosets` to add up the six per-family circuits. -/
theorem add_circuit_exists_weighted {N : ℕ} {f g : (Fin N → F) → F} {B1 B2 : ℕ}
    (h1 : ∃ C : AlgCircuit F N, C.size ≤ B1 ∧ ∀ z : Fin N → F, C.eval z = f z)
    (h2 : ∃ C : AlgCircuit F N, C.size ≤ B2 ∧ ∀ z : Fin N → F, C.eval z = g z) :
    ∃ C : AlgCircuit F N, C.size ≤ B1 + B2 + 1 ∧
      ∀ z : Fin N → F, C.eval z = f z + g z := by
  obtain ⟨C1, hC1size, hC1eval⟩ := h1
  obtain ⟨C2, hC2size, hC2eval⟩ := h2
  refine ⟨AlgCircuit.add C1 C2, ?_, fun z => ?_⟩
  · simp only [AlgCircuit.size]; omega
  · simp only [AlgCircuit.eval]; rw [hC1eval, hC2eval]


end CircuitSum

/-! ## Part (e): regrouping a sum over classes

The summand of the bundled constraint depends on `v` only through
`(P.vType t v, extraInputVertex v, selectorZero v, selectorOne v)`. So if `V` splits into finitely
many classes, each a `W`-coset, on which these data are constant, the sum regroups as
`Σ_{classes} (local factor of the class) · (Σ_{v ∈ class} nodalPolynomial H (embed v))`: one term
per class, each a product of a small local-factor circuit and one
`coset_nodalPolynomial_sum_circuit_exists` circuit. `sum_over_coset_classes_circuit_exists` builds
the combined circuit, for any list of coset descriptors and matching factor circuits, via
`sumAlgCircuit`.

The class decomposition is a hypothesis. For the de Bruijn vertex set it is the six-family partition
of `PCP.BGHSV05.ConstraintCircuit.VertexClassCosets` (`layerFamily_covers`,
`layerFamily_pairwise_disjoint`, `existsUnique_layerFamilyIdx`, and per-family class maps with
their constancy lemmas). Each family has its own aggregation theorem
(`…Layers_nodalPolynomial_circuit_exists_weighted` /
`…ClassOf_nodalPolynomial_circuit_exists_weighted`) built on
`sum_over_coset_classes_circuit_exists_weighted'` below. -/

section CosetClasses

variable {F : Type} [Field F] [DecidableEq F] [CharP F 2]

/-- **Regrouping over coset classes.** Given `k` coset descriptors (an enumerator `v i`, levels
`m i` and `d i` with full-size binary spans, and a representative `c i ∈ H i`) and `k` local-factor
circuits `factor i : AlgCircuit F 1` in the same variable, there is a circuit computing
`Σ_i (factor i)(x) · Σ_{a ∈ c i + W_i} nodalPolynomial (H i) a` at `x`, of size polynomial in `k`
and the per-class dimensions. -/
theorem sum_over_coset_classes_circuit_exists {k : ℕ}
    (v : Fin k → ℕ → F) (m d : Fin k → ℕ) (c : Fin k → F)
    (hcardH : ∀ i, (binarySpanFinset (v i) (m i + d i)).card = 2 ^ (m i + d i))
    (hcardW : ∀ i, (binarySpanFinset (v i) (m i)).card = 2 ^ (m i))
    (hc : ∀ i, c i ∈ binarySpanFinset (v i) (m i + d i))
    (factor : Fin k → AlgCircuit F 1) :
    ∃ C : AlgCircuit F 1,
      C.size ≤ k * (Finset.univ.sup
          (fun i : Fin k => (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1))
        + k + 1 ∧
      ∀ x : F, C.eval (fun _ => x) =
        ∑ i, (factor i).eval (fun _ => x) *
          (∑ a ∈ (binarySpanFinset (v i) (m i)).image (fun w => c i + w),
            nodalPolynomial (binarySpanFinset (v i) (m i + d i)) a).eval x := by
  choose Ci hCisize hCieval using
    fun i => coset_nodalPolynomial_sum_circuit_exists (v i) (m i) (d i) (c i)
      (hcardH i) (hcardW i) (hc i)
  set B : ℕ := Finset.univ.sup
      (fun i : Fin k => (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1)
    with hB_def
  refine ⟨sumAlgCircuit (fun i => AlgCircuit.mul (factor i) (Ci i)), ?_, fun x => ?_⟩
  · refine size_sumAlgCircuit_le _ (fun i => ?_)
    show (factor i).size + (Ci i).size + 1 ≤ B
    have := hCisize i
    have hle : (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1 ≤ B := by
      rw [hB_def]
      exact Finset.le_sup (f := fun i : Fin k =>
        (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1) (Finset.mem_univ i)
    omega
  · rw [eval_sumAlgCircuit]
    apply Finset.sum_congr rfl
    intro i _
    show (factor i).eval (fun _ => x) * (Ci i).eval (fun _ => x) = _
    rw [hCieval i]

/-- **The class combinator in arbitrary arity.** In `sum_over_coset_classes_circuit_exists` every
local factor is a function of the same point `x` at which the nodal polynomial is evaluated
(`factor i : AlgCircuit F 1`). That does not fit the first summand of
`UniColorConstraint.bundledConstraint` (`PCP.BGHSV05.CSP.ColorConstraint`): there the per-vertex
weight `MvPolynomial.rename (localQueryMap selectorZero selectorOne v) (localConstraintPolynomial
colorSet allowed v)` is an `MvPolynomial (Fin 19) F` supported on the three coordinates
`{centralQuery, graphQueryIndex (selectorZero v), graphQueryIndex (selectorOne v)}`, disjoint from
coordinate `0`, which `liftPolynomial 0 (nodalPolynomial Hset (embed v))` occupies.

This lemma works in an arbitrary ambient arity `N`, with a coordinate `emb0 : Fin N` for the nodal
evaluation point, and takes `factor i : AlgCircuit F N` (for `bundledConstraint`,
`AlgCircuit.mapVar (localQueryMap selectorZero selectorOne v)` applied to an arity-`3` circuit for
`localConstraintPolynomial colorSet allowed v`). Each class's nodal-sum circuit, an
`AlgCircuit F 1` from `coset_nodalPolynomial_sum_circuit_exists`, is lifted into arity `N` by
`AlgCircuit.mapVar (fun _ => emb0)`, which preserves size (`AlgCircuit.size_mapVar`), so the size
bound is that of `sum_over_coset_classes_circuit_exists`, with the size of `factor i` measured at
arity `N`. -/
theorem sum_over_coset_classes_circuit_exists_weighted {k N : ℕ}
    (v : Fin k → ℕ → F) (m d : Fin k → ℕ) (c : Fin k → F)
    (hcardH : ∀ i, (binarySpanFinset (v i) (m i + d i)).card = 2 ^ (m i + d i))
    (hcardW : ∀ i, (binarySpanFinset (v i) (m i)).card = 2 ^ (m i))
    (hc : ∀ i, c i ∈ binarySpanFinset (v i) (m i + d i))
    (emb0 : Fin N) (factor : Fin k → AlgCircuit F N) :
    ∃ C : AlgCircuit F N,
      C.size ≤ k * (Finset.univ.sup
          (fun i : Fin k => (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1))
        + k + 1 ∧
      ∀ z : Fin N → F, C.eval z =
        ∑ i, (factor i).eval z *
          (∑ a ∈ (binarySpanFinset (v i) (m i)).image (fun w => c i + w),
            nodalPolynomial (binarySpanFinset (v i) (m i + d i)) a).eval (z emb0) := by
  choose Ci hCisize hCieval using
    fun i => coset_nodalPolynomial_sum_circuit_exists (v i) (m i) (d i) (c i)
      (hcardH i) (hcardW i) (hc i)
  set B : ℕ := Finset.univ.sup
      (fun i : Fin k => (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1)
    with hB_def
  refine ⟨sumAlgCircuit
      (fun i => AlgCircuit.mul (factor i) (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) (Ci i))),
    ?_, fun z => ?_⟩
  · refine size_sumAlgCircuit_le _ (fun i => ?_)
    show (factor i).size + (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) (Ci i)).size + 1 ≤ B
    rw [AlgCircuit.size_mapVar]
    have hle : (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1 ≤ B := by
      rw [hB_def]
      exact Finset.le_sup (f := fun i : Fin k =>
        (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1) (Finset.mem_univ i)
    have := hCisize i
    omega
  · rw [eval_sumAlgCircuit]
    apply Finset.sum_congr rfl
    intro i _
    show (factor i).eval z * (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) (Ci i)).eval z = _
    rw [AlgCircuit.eval_mapVar]
    exact congrArg (fun t => (factor i).eval z * t) (hCieval i (z emb0))

/-- `sum_over_coset_classes_circuit_exists_weighted`, with the classes indexed by an arbitrary
`Fintype` (via `Fintype.equivFin`). -/
theorem sum_over_coset_classes_circuit_exists_weighted' {ι : Type*} [Fintype ι] {N : ℕ}
    (v : ι → ℕ → F) (m d : ι → ℕ) (c : ι → F)
    (hcardH : ∀ i, (binarySpanFinset (v i) (m i + d i)).card = 2 ^ (m i + d i))
    (hcardW : ∀ i, (binarySpanFinset (v i) (m i)).card = 2 ^ (m i))
    (hc : ∀ i, c i ∈ binarySpanFinset (v i) (m i + d i))
    (emb0 : Fin N) (factor : ι → AlgCircuit F N) :
    ∃ C : AlgCircuit F N,
      C.size ≤ (Fintype.card ι) * ((Finset.univ : Finset ι).sup
          (fun i : ι => (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1))
        + (Fintype.card ι) + 1 ∧
      ∀ z : Fin N → F, C.eval z =
        ∑ i, (factor i).eval z *
          (∑ a ∈ (binarySpanFinset (v i) (m i)).image (fun w => c i + w),
            nodalPolynomial (binarySpanFinset (v i) (m i + d i)) a).eval (z emb0) := by
  classical
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he_def
  obtain ⟨C, hCsize, hCeval⟩ := sum_over_coset_classes_circuit_exists_weighted
    (fun j => v (e.symm j)) (fun j => m (e.symm j)) (fun j => d (e.symm j)) (fun j => c (e.symm j))
    (fun j => hcardH (e.symm j)) (fun j => hcardW (e.symm j)) (fun j => hc (e.symm j))
    emb0 (fun j => factor (e.symm j))
  refine ⟨C, ?_, ?_⟩
  · refine hCsize.trans ?_
    have hsup : (Finset.univ : Finset (Fin (Fintype.card ι))).sup
        (fun j => (factor (e.symm j)).size +
          (7 * m (e.symm j) + 4 * (d (e.symm j)) ^ 2 + 4 * (d (e.symm j)) + 2) + 1) ≤
        (Finset.univ : Finset ι).sup
          (fun i => (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1) :=
      Finset.sup_le (fun j _ => Finset.le_sup (f := fun i : ι =>
        (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1) (Finset.mem_univ (e.symm j)))
    have hmul := Nat.mul_le_mul_left (Fintype.card ι) hsup
    omega
  · intro z
    rw [hCeval z]
    exact Fintype.sum_equiv e.symm _ _ (fun j => rfl)

/-- `sum_over_coset_classes_circuit_exists`, with the classes indexed by an arbitrary `Fintype`
(e.g. a product of a `Finset` subtype with `Bool`) instead of `Fin k`, via `Fintype.equivFin`. -/
theorem sum_over_coset_classes_circuit_exists' {ι : Type*} [Fintype ι]
    (v : ι → ℕ → F) (m d : ι → ℕ) (c : ι → F)
    (hcardH : ∀ i, (binarySpanFinset (v i) (m i + d i)).card = 2 ^ (m i + d i))
    (hcardW : ∀ i, (binarySpanFinset (v i) (m i)).card = 2 ^ (m i))
    (hc : ∀ i, c i ∈ binarySpanFinset (v i) (m i + d i))
    (factor : ι → AlgCircuit F 1) :
    ∃ C : AlgCircuit F 1,
      C.size ≤ (Fintype.card ι) * ((Finset.univ : Finset ι).sup
          (fun i : ι => (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1))
        + (Fintype.card ι) + 1 ∧
      ∀ x : F, C.eval (fun _ => x) =
        ∑ i, (factor i).eval (fun _ => x) *
          (∑ a ∈ (binarySpanFinset (v i) (m i)).image (fun w => c i + w),
            nodalPolynomial (binarySpanFinset (v i) (m i + d i)) a).eval x := by
  classical
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he_def
  obtain ⟨C, hCsize, hCeval⟩ := sum_over_coset_classes_circuit_exists
    (fun j => v (e.symm j)) (fun j => m (e.symm j)) (fun j => d (e.symm j)) (fun j => c (e.symm j))
    (fun j => hcardH (e.symm j)) (fun j => hcardW (e.symm j)) (fun j => hc (e.symm j))
    (fun j => factor (e.symm j))
  refine ⟨C, ?_, ?_⟩
  · refine hCsize.trans ?_
    have hsup : (Finset.univ : Finset (Fin (Fintype.card ι))).sup
        (fun j => (factor (e.symm j)).size +
          (7 * m (e.symm j) + 4 * (d (e.symm j)) ^ 2 + 4 * (d (e.symm j)) + 2) + 1) ≤
        (Finset.univ : Finset ι).sup
          (fun i => (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1) :=
      Finset.sup_le (fun j _ => Finset.le_sup (f := fun i : ι =>
        (factor i).size + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1) (Finset.mem_univ (e.symm j)))
    have hmul := Nat.mul_le_mul_left (Fintype.card ι) hsup
    omega
  · intro x
    rw [hCeval x]
    exact Fintype.sum_equiv e.symm _ _ (fun j => rfl)

/-! ## Part (f): the first summand of `bundledConstraint`

This part connects `sum_over_coset_classes_circuit_exists_weighted` to the first `Σ_v` summand of
`UniColorConstraint.bundledConstraint` (`PCP.BGHSV05.CSP.ColorConstraint`), at the level of
`MvPolynomial.eval`, where a circuit is compared with the polynomial it computes. The partition of
`V` into coset classes on which the local rule is constant is given as data (`classOf`, `rep`) with
hypotheses about it (an image identity and an equality of two `rename`d `MvPolynomial`s), as in
`sum_over_coset_classes_circuit_exists` for the nodal part alone. -/

omit [CharP F 2] in
/-- **The first summand, regrouped by class.** Write `W i := binarySpanFinset (v i) (m i)` and
`H i := binarySpanFinset (v i) (m i + d i)`, assumed equal to `Hset` for every `i`. If the classes
`classOf` have coset images `c i + W i` under `embed` and the renamed local rule of each vertex
equals that of its class representative `rep (classOf v0)`, then at every point `z` the first
summand `Σ_v liftPolynomial 0 (nodalPolynomial Hset (embed v)) * rename (localQueryMap …)
(localRule v)` evaluates to
`Σ_i (renamed local rule of rep i)(z) · (Σ_{a ∈ c i + W i} nodalPolynomial (H i) a)(z 0)`. -/
theorem bundledConstraint_term1_eq_weighted_class_sum
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (Hset : Finset F) (embed : V → F) (hEmbed : Function.Injective embed)
    (selectorZero selectorOne : V → Fin 16)
    (localRule : V → MvPolynomial (Fin 3) F)
    (v : Fin k → ℕ → F) (m d : Fin k → ℕ) (c : Fin k → F)
    (hHset : ∀ i, Hset = binarySpanFinset (v i) (m i + d i))
    (classOf : V → Fin k)
    (hClassImg : ∀ i, (Finset.univ.filter (fun v0 => classOf v0 = i)).image embed =
        (binarySpanFinset (v i) (m i)).image (fun w => c i + w))
    (rep : Fin k → V)
    (hLocalWeight : ∀ v0 : V, MvPolynomial.rename (UniColorConstraint.localQueryMap
        selectorZero selectorOne v0) (localRule v0) =
        MvPolynomial.rename (UniColorConstraint.localQueryMap
          selectorZero selectorOne (rep (classOf v0))) (localRule (rep (classOf v0))))
    (z : Fin 19 → F) :
    MvPolynomial.eval z (∑ v0 : V, liftPolynomial 0 (nodalPolynomial Hset (embed v0)) *
        MvPolynomial.rename (UniColorConstraint.localQueryMap selectorZero selectorOne v0)
          (localRule v0)) =
      ∑ i : Fin k, MvPolynomial.eval z (MvPolynomial.rename
          (UniColorConstraint.localQueryMap selectorZero selectorOne (rep i)) (localRule (rep i))) *
        (∑ a ∈ (binarySpanFinset (v i) (m i)).image (fun w => c i + w),
          nodalPolynomial (binarySpanFinset (v i) (m i + d i)) a).eval (z 0) := by
  classical
  rw [MvPolynomial.eval_sum, ← Finset.sum_fiberwise (Finset.univ : Finset V) classOf
    (fun v0 => MvPolynomial.eval z (liftPolynomial 0 (nodalPolynomial Hset (embed v0)) *
      MvPolynomial.rename (UniColorConstraint.localQueryMap selectorZero selectorOne v0)
        (localRule v0)))]
  apply Finset.sum_congr rfl
  intro i _
  have hpt : ∀ v0 ∈ Finset.univ.filter (fun v0 => classOf v0 = i),
      MvPolynomial.eval z (liftPolynomial 0 (nodalPolynomial Hset (embed v0)) *
          MvPolynomial.rename (UniColorConstraint.localQueryMap selectorZero selectorOne v0)
            (localRule v0)) =
        MvPolynomial.eval z (MvPolynomial.rename
            (UniColorConstraint.localQueryMap selectorZero selectorOne (rep i)) (localRule (rep i))) *
          (nodalPolynomial Hset (embed v0)).eval (z 0) := by
    intro v0 hv0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv0
    rw [MvPolynomial.eval_mul, liftPolynomial_eval, hLocalWeight v0, hv0]
    ring
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  congr 1
  have hinj : Set.InjOn embed
      (↑(Finset.univ.filter (fun v0 => classOf v0 = i)) : Set V) :=
    fun x _ y _ hxy => hEmbed hxy
  rw [hHset i, Polynomial.eval_finsetSum, ← hClassImg i, Finset.sum_image hinj]

/-! ## Part (g): the second summand of `bundledConstraint` (the reflected-query term)

The second `Σ_v` summand of `bundledConstraint` is
`liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v)) * liftPolynomial reflectedQuery
(vanishingPolynomial colorSet)`. Unlike the first summand, its second factor does not depend on `v`:
`colorSet` and `reflectedQuery` are fixed parameters of `bundledConstraint`. So this term needs no
per-class local-weight hypothesis: the constant factor comes out of the sum, leaving the coset-class
regrouping of the first summand's nodal part, applied to the shifted argument `ζ + embed v0`. -/

omit [CharP F 2] in
/-- **The second summand, regrouped by class.** If the classes `classOf` have coset images
`c i + W i` under `embed`, then at every point `z` the second summand evaluates to
`(vanishingPolynomial colorSet)(z reflectedQuery) · Σ_i (Σ_{a ∈ (ζ + c i) + W i} nodalPolynomial
Hset a)(z 0)`. The shift by `ζ` translates each coset image `c i + W i` to `(ζ + c i) + W i`, so the
class data of the first summand, built for the unshifted `embed`, suffices. -/
theorem bundledConstraint_term2_eq_class_sum
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (Hset : Finset F) (embed : V → F) (hEmbed : Function.Injective embed) (ζ : F)
    (colorSet : Finset F)
    (v : Fin k → ℕ → F) (m : Fin k → ℕ) (c : Fin k → F)
    (classOf : V → Fin k)
    (hClassImg : ∀ i, (Finset.univ.filter (fun v0 => classOf v0 = i)).image embed =
        (binarySpanFinset (v i) (m i)).image (fun w => c i + w))
    (z : Fin 19 → F) :
    MvPolynomial.eval z (∑ v0 : V, liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v0)) *
        liftPolynomial UniColorConstraint.reflectedQuery (vanishingPolynomial colorSet)) =
      (vanishingPolynomial colorSet).eval (z UniColorConstraint.reflectedQuery) *
        ∑ i : Fin k, (∑ a ∈ (binarySpanFinset (v i) (m i)).image (fun w => (ζ + c i) + w),
            nodalPolynomial Hset a).eval (z 0) := by
  classical
  rw [MvPolynomial.eval_sum]
  have hterm : ∀ v0 : V,
      MvPolynomial.eval z (liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v0)) *
          liftPolynomial UniColorConstraint.reflectedQuery (vanishingPolynomial colorSet)) =
        (vanishingPolynomial colorSet).eval (z UniColorConstraint.reflectedQuery) *
          (nodalPolynomial Hset (ζ + embed v0)).eval (z 0) := by
    intro v0
    rw [MvPolynomial.eval_mul, liftPolynomial_eval, liftPolynomial_eval, mul_comm]
  rw [Finset.sum_congr rfl (fun v0 _ => hterm v0), ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise (Finset.univ : Finset V) classOf
    (fun v0 => (nodalPolynomial Hset (ζ + embed v0)).eval (z 0))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_finsetSum]
  have hinj : Set.InjOn (fun v0 : V => ζ + embed v0)
      (↑(Finset.univ.filter (fun v0 => classOf v0 = i)) : Set V) :=
    fun x _ y _ hxy => hEmbed (add_left_cancel hxy)
  rw [← Finset.sum_image (f := fun a => (nodalPolynomial Hset a).eval (z 0)) hinj]
  have himg : (Finset.univ.filter (fun v0 => classOf v0 = i)).image (fun v0 => ζ + embed v0) =
      (binarySpanFinset (v i) (m i)).image (fun w => (ζ + c i) + w) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v0, hv0, rfl⟩
      have hmem : embed v0 ∈ (binarySpanFinset (v i) (m i)).image (fun w => c i + w) := by
        rw [← hClassImg i]
        exact Finset.mem_image.mpr ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hv0⟩, rfl⟩
      obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hmem
      exact ⟨w, hw, by linear_combination hweq⟩
    · rintro ⟨w, hw, rfl⟩
      have hmem : c i + w ∈ (Finset.univ.filter (fun v0 => classOf v0 = i)).image embed := by
        rw [hClassImg i]; exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
      obtain ⟨v0, hv0, hveq⟩ := Finset.mem_image.mp hmem
      exact ⟨v0, (Finset.mem_filter.mp hv0).2, by linear_combination hveq⟩
  rw [himg]

omit [CharP F 2] in
/-- **A small circuit for `vanishingPolynomial`.** There is a circuit of size at most
`4 * H.card + 1` computing `vanishingPolynomial H` at coordinate `i`. Unlike the monomial expansion
of `PolynomialCircuit.polynomialCircuit` (`vanishingPolynomial H` is dense once expanded), this
compiles the product of linear factors directly: one `add`/`const` pair per root, folded by
`AlgCircuit.mul`, as `sum_circuit_exists_of_finset` folds `add`. -/
theorem vanishingPoly_circuit_exists {N : ℕ} (H : Finset F) (i : Fin N) :
    ∃ C : AlgCircuit F N, C.size ≤ 4 * H.card + 1 ∧
      ∀ z : Fin N → F, C.eval z = (vanishingPolynomial H).eval (z i) := by
  classical
  induction H using Finset.induction_on with
  | empty =>
      exact ⟨AlgCircuit.const 1, by simp [AlgCircuit.size],
        fun z => by simp [vanishingPolynomial, AlgCircuit.eval]⟩
  | insert a s ha ih =>
      obtain ⟨Cs, hCssize, hCseval⟩ := ih
      refine ⟨AlgCircuit.mul (AlgCircuit.add (AlgCircuit.var i) (AlgCircuit.const (-a))) Cs,
        ?_, fun z => ?_⟩
      · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
        simp only [AlgCircuit.size]
        omega
      · rw [vanishingPolynomial, Finset.prod_insert ha, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, ← vanishingPolynomial, ← hCseval z]
        simp only [AlgCircuit.eval]
        ring

/-- **A circuit for the second summand of `bundledConstraint`.** Under the full-size hypotheses on
the binary spans, `ζ + c i ∈ Hset` for every class, and the coset-image hypothesis on `classOf`,
there is an arity-19 circuit computing the second summand, of size polynomial in `k`, the class
dimensions and `colorSet.card`. It combines `bundledConstraint_term2_eq_class_sum` with
`sum_over_coset_classes_circuit_exists_weighted` (with constant factor `1` and representatives
`ζ + c i`) and `vanishingPoly_circuit_exists` at coordinate `reflectedQuery`. -/
theorem bundledConstraint_term2_circuit_exists
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (Hset : Finset F) (embed : V → F) (hEmbed : Function.Injective embed) (ζ : F)
    (colorSet : Finset F)
    (v : Fin k → ℕ → F) (m d : Fin k → ℕ) (c : Fin k → F)
    (hHset : ∀ i, Hset = binarySpanFinset (v i) (m i + d i))
    (hcardH : ∀ i, (binarySpanFinset (v i) (m i + d i)).card = 2 ^ (m i + d i))
    (hcardW : ∀ i, (binarySpanFinset (v i) (m i)).card = 2 ^ (m i))
    (hζmem : ∀ i, ζ + c i ∈ binarySpanFinset (v i) (m i + d i))
    (classOf : V → Fin k)
    (hClassImg : ∀ i, (Finset.univ.filter (fun v0 => classOf v0 = i)).image embed =
        (binarySpanFinset (v i) (m i)).image (fun w => c i + w)) :
    ∃ C : AlgCircuit F 19,
      C.size ≤
        (k * (Finset.univ.sup (fun i : Fin k => 1 + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1))
          + k + 1) + (4 * colorSet.card + 1) + 1 ∧
      ∀ z : Fin 19 → F, C.eval z =
        MvPolynomial.eval z (∑ v0 : V, liftPolynomial 0 (nodalPolynomial Hset (ζ + embed v0)) *
          liftPolynomial UniColorConstraint.reflectedQuery (vanishingPolynomial colorSet)) := by
  obtain ⟨Csum, hCsumsize, hCsumeval⟩ := sum_over_coset_classes_circuit_exists_weighted
    v m d (fun i => ζ + c i) hcardH hcardW hζmem (0 : Fin 19)
    (fun _ : Fin k => (AlgCircuit.const 1 : AlgCircuit F 19))
  obtain ⟨Cvan, hCvansize, hCvaneval⟩ :=
    vanishingPoly_circuit_exists (N := 19) colorSet UniColorConstraint.reflectedQuery
  refine ⟨AlgCircuit.mul Cvan Csum, ?_, fun z => ?_⟩
  · have hsup : (Finset.univ : Finset (Fin k)).sup
        (fun i : Fin k => (AlgCircuit.const (1 : F) : AlgCircuit F 19).size +
          (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1) ≤
        (Finset.univ : Finset (Fin k)).sup
          (fun i : Fin k => 1 + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1) := by
      apply Finset.sup_le
      intro i _
      simp only [AlgCircuit.size]
      exact Finset.le_sup (f := fun i : Fin k => 1 + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1)
        (Finset.mem_univ i)
    have hmul := Nat.mul_le_mul_left k hsup
    simp only [AlgCircuit.size]
    omega
  · rw [bundledConstraint_term2_eq_class_sum Hset embed hEmbed ζ colorSet v m c classOf hClassImg z]
    have hmuleval : (AlgCircuit.mul Cvan Csum).eval z = Cvan.eval z * Csum.eval z := rfl
    rw [hmuleval, hCvaneval z, hCsumeval z]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hHset i]
    simp [AlgCircuit.eval]

/-- **A circuit for the first summand of `bundledConstraint`.** Given a coset-class partition of
`V` on which the renamed local rule is constant, and for each class a circuit `factor i` computing
the renamed local rule of its representative, there is an arity-19 circuit computing the first
summand. It combines `bundledConstraint_term1_eq_weighted_class_sum` with
`sum_over_coset_classes_circuit_exists_weighted`. -/
theorem bundledConstraint_term1_circuit_exists
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (Hset : Finset F) (embed : V → F) (hEmbed : Function.Injective embed)
    (selectorZero selectorOne : V → Fin 16)
    (localRule : V → MvPolynomial (Fin 3) F)
    (v : Fin k → ℕ → F) (m d : Fin k → ℕ) (c : Fin k → F)
    (hHset : ∀ i, Hset = binarySpanFinset (v i) (m i + d i))
    (hcardH : ∀ i, (binarySpanFinset (v i) (m i + d i)).card = 2 ^ (m i + d i))
    (hcardW : ∀ i, (binarySpanFinset (v i) (m i)).card = 2 ^ (m i))
    (hc : ∀ i, c i ∈ binarySpanFinset (v i) (m i + d i))
    (classOf : V → Fin k)
    (hClassImg : ∀ i, (Finset.univ.filter (fun v0 => classOf v0 = i)).image embed =
        (binarySpanFinset (v i) (m i)).image (fun w => c i + w))
    (rep : Fin k → V)
    (hLocalWeight : ∀ v0 : V, MvPolynomial.rename (UniColorConstraint.localQueryMap
        selectorZero selectorOne v0) (localRule v0) =
        MvPolynomial.rename (UniColorConstraint.localQueryMap
          selectorZero selectorOne (rep (classOf v0))) (localRule (rep (classOf v0))))
    (factor : Fin k → AlgCircuit F 19)
    (hFactorEval : ∀ i (z : Fin 19 → F), (factor i).eval z = MvPolynomial.eval z
        (MvPolynomial.rename (UniColorConstraint.localQueryMap selectorZero selectorOne (rep i))
          (localRule (rep i)))) :
    ∃ C : AlgCircuit F 19,
      C.size ≤
        k * (Finset.univ.sup (fun i : Fin k => (factor i).size +
          (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1)) + k + 1 ∧
      ∀ z : Fin 19 → F, C.eval z = MvPolynomial.eval z
        (∑ v0 : V, liftPolynomial 0 (nodalPolynomial Hset (embed v0)) *
          MvPolynomial.rename (UniColorConstraint.localQueryMap selectorZero selectorOne v0)
            (localRule v0)) := by
  obtain ⟨C, hCsize, hCeval⟩ := sum_over_coset_classes_circuit_exists_weighted
    v m d c hcardH hcardW hc (0 : Fin 19) factor
  refine ⟨C, hCsize, fun z => ?_⟩
  rw [bundledConstraint_term1_eq_weighted_class_sum Hset embed hEmbed selectorZero selectorOne
    localRule v m d c hHset classOf hClassImg rep hLocalWeight z, hCeval z]
  apply Finset.sum_congr rfl
  intro i _
  rw [hFactorEval i z]

/-- **A circuit for `bundledConstraint`.** Under the hypotheses of
`bundledConstraint_term1_circuit_exists` and `bundledConstraint_term2_circuit_exists`, there is an
arity-19 circuit computing the whole bundled constraint, the sum of the two summand circuits
(`add_circuit_exists_weighted`). Both summands use the same coset-class data
(`v, m, d, c, classOf, hClassImg`), the partition for the unshifted `embed`; the shift by `ζ` in the
second summand only needs the extra hypothesis `hζmem`. -/
theorem bundledConstraint_circuit_exists
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (Hset : Finset F) (embed : V → F) (hEmbed : Function.Injective embed) (ζ : F)
    (selectorZero selectorOne : V → Fin 16)
    (localRule : V → MvPolynomial (Fin 3) F) (colorSet : Finset F)
    (v : Fin k → ℕ → F) (m d : Fin k → ℕ) (c : Fin k → F)
    (hHset : ∀ i, Hset = binarySpanFinset (v i) (m i + d i))
    (hcardH : ∀ i, (binarySpanFinset (v i) (m i + d i)).card = 2 ^ (m i + d i))
    (hcardW : ∀ i, (binarySpanFinset (v i) (m i)).card = 2 ^ (m i))
    (hc : ∀ i, c i ∈ binarySpanFinset (v i) (m i + d i))
    (hζmem : ∀ i, ζ + c i ∈ binarySpanFinset (v i) (m i + d i))
    (classOf : V → Fin k)
    (hClassImg : ∀ i, (Finset.univ.filter (fun v0 => classOf v0 = i)).image embed =
        (binarySpanFinset (v i) (m i)).image (fun w => c i + w))
    (rep : Fin k → V)
    (hLocalWeight : ∀ v0 : V, MvPolynomial.rename (UniColorConstraint.localQueryMap
        selectorZero selectorOne v0) (localRule v0) =
        MvPolynomial.rename (UniColorConstraint.localQueryMap
          selectorZero selectorOne (rep (classOf v0))) (localRule (rep (classOf v0))))
    (factor : Fin k → AlgCircuit F 19)
    (hFactorEval : ∀ i (z : Fin 19 → F), (factor i).eval z = MvPolynomial.eval z
        (MvPolynomial.rename (UniColorConstraint.localQueryMap selectorZero selectorOne (rep i))
          (localRule (rep i)))) :
    ∃ C : AlgCircuit F 19,
      C.size ≤
        (k * (Finset.univ.sup (fun i : Fin k => (factor i).size +
            (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1)) + k + 1) +
        ((k * (Finset.univ.sup (fun i : Fin k => 1 + (7 * m i + 4 * (d i) ^ 2 + 4 * (d i) + 2) + 1))
            + k + 1) + (4 * colorSet.card + 1) + 1) + 1 ∧
      ∀ z : Fin 19 → F, C.eval z =
        MvPolynomial.eval z
          (UniColorConstraint.bundledConstraint Hset embed ζ selectorZero selectorOne localRule
            colorSet) := by
  have h1 := bundledConstraint_term1_circuit_exists Hset embed hEmbed selectorZero selectorOne
    localRule v m d c hHset hcardH hcardW hc classOf hClassImg rep hLocalWeight factor hFactorEval
  have h2 := bundledConstraint_term2_circuit_exists Hset embed hEmbed ζ colorSet v m d c hHset
    hcardH hcardW hζmem classOf hClassImg
  obtain ⟨C, hCsize, hCeval⟩ := add_circuit_exists_weighted h1 h2
  refine ⟨C, hCsize, fun z => ?_⟩
  rw [hCeval z, UniColorConstraint.bundledConstraint, MvPolynomial.eval_add]

/-! ## The local factors: from arity 3 to arity 19

`bundledConstraint_term1_circuit_exists` and `bundledConstraint_circuit_exists` take `localRule`,
`factor` and `hFactorEval` as hypotheses. This section builds all three from the field-level
circuit of `exists_algCircuit_coloringAllowed` (`PCP.BGHSV05.CSP.Universality`) via
`AlgCircuit.mapVar`, for any per-vertex codeword tables `code0, code1, code2 : V → Color → F` and
lookup tables `ok, guard : V → …`. `hFactorEval` then holds by `AlgCircuit.eval_mapVar`,
`AlgCircuit.eval_poly` and `UniColorConstraint.eval_rename_local`, and
`vertexLocalRule_eq_of_data_eq` reduces the class-constancy hypothesis of
`bundledConstraint_circuit_exists_of_localRule_classOf`
(`PCP.BGHSV05.ConstraintCircuit.ClassPartition`) to constancy of the codeword data
(`code0 v = code0 v'`, etc.), rather than an equality of circuits obtained by `Classical.choose`.

`PCP.BGHSV05.ConstraintCircuit.BundledConstraint` instantiates the section at the codewords of the
construction (`codeFor`, `headVertex`, `deBruijnSucc`). -/

section VertexAllowedCircuit

variable {F : Type} [Field F] [DecidableEq F] [Fintype F] [Algebra (ZMod 2) F]
variable {V : Type*} {Color : Type*} [Fintype Color]

/-- **The per-vertex field-level `allowed` circuit**, for a codeword triple
`code0, code1, code2 : Color → F` (valued in `H`) and lookup tables `ok, guard`: a circuit chosen
from `exists_algCircuit_coloringAllowed`. Naming it as a term lets `allowedCircuitOf_congr` compare
two instances. -/
noncomputable def allowedCircuitOf (H : Submodule (ZMod 2) F) {h : ℕ} (hh : 0 < h)
    (bs : Module.Basis (Fin h) (ZMod 2) H) (code0 code1 code2 : Color → F)
    (mem0 : ∀ c, code0 c ∈ H) (mem1 : ∀ c, code1 c ∈ H) (mem2 : ∀ c, code2 c ∈ H)
    (ok : Color → Color → Color → Bool) (guard : Color → Bool) : AlgCircuit F 3 :=
  Classical.choose
    (exists_algCircuit_coloringAllowed H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard)

omit [DecidableEq F] in
/-- **`allowedCircuitOf`'s defining specification**, unpacked from the `Classical.choose`. -/
theorem allowedCircuitOf_spec (H : Submodule (ZMod 2) F) {h : ℕ} (hh : 0 < h)
    (bs : Module.Basis (Fin h) (ZMod 2) H) (code0 code1 code2 : Color → F)
    (mem0 : ∀ c, code0 c ∈ H) (mem1 : ∀ c, code1 c ∈ H) (mem2 : ∀ c, code2 c ∈ H)
    (ok : Color → Color → Color → Bool) (guard : Color → Bool) :
    (allowedCircuitOf H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard).size ≤
        4 * ((Fintype.card Color) ^ 3 * (9 * h + 11) + 1) + 3 * h * (9 * h + 2) ∧
      ∀ (a0 a1 a2 : F), a0 ∈ H → a1 ∈ H → a2 ∈ H →
        ((allowedCircuitOf H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard).eval
              ![a0, a1, a2] = 1 ↔
          ∃ c0 c1 c2 : Color, a0 = code0 c0 ∧ a1 = code1 c1 ∧ a2 = code2 c2 ∧
            ok c0 c1 c2 = true ∧ guard c0 = true) :=
  Classical.choose_spec
    (exists_algCircuit_coloringAllowed H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard)

omit [DecidableEq F] in
/-- **`allowedCircuitOf` depends only on the codeword and lookup data**, not on the membership
proofs supplied (which are equal by proof irrelevance). `vertexLocalRule_eq_of_data_eq` reduces to
this lemma. -/
theorem allowedCircuitOf_congr (H : Submodule (ZMod 2) F) {h : ℕ} (hh : 0 < h)
    (bs : Module.Basis (Fin h) (ZMod 2) H)
    {code0 code0' code1 code1' code2 code2' : Color → F}
    (h0 : code0 = code0') (h1 : code1 = code1') (h2 : code2 = code2')
    {mem0 : ∀ c, code0 c ∈ H} {mem0' : ∀ c, code0' c ∈ H}
    {mem1 : ∀ c, code1 c ∈ H} {mem1' : ∀ c, code1' c ∈ H}
    {mem2 : ∀ c, code2 c ∈ H} {mem2' : ∀ c, code2' c ∈ H}
    {ok ok' : Color → Color → Color → Bool} (hok : ok = ok')
    {guard guard' : Color → Bool} (hguard : guard = guard') :
    allowedCircuitOf H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard =
      allowedCircuitOf H hh bs code0' code1' code2' mem0' mem1' mem2' ok' guard' := by
  subst h0; subst h1; subst h2; subst hok; subst hguard; rfl

variable {k : ℕ}

/-- The local rule of vertex `v`: the polynomial computed by the per-vertex `allowedCircuitOf`
circuit, in its three input variables. -/
noncomputable def vertexLocalRule (H : Submodule (ZMod 2) F) {h : ℕ} (hh : 0 < h)
    (bs : Module.Basis (Fin h) (ZMod 2) H) (code0 code1 code2 : V → Color → F)
    (mem0 : ∀ v c, code0 v c ∈ H) (mem1 : ∀ v c, code1 v c ∈ H) (mem2 : ∀ v c, code2 v c ∈ H)
    (ok : V → Color → Color → Color → Bool) (guard : V → Color → Bool) (v : V) :
    MvPolynomial (Fin 3) F :=
  (allowedCircuitOf H hh bs (code0 v) (code1 v) (code2 v) (mem0 v) (mem1 v) (mem2 v) (ok v)
    (guard v)).poly

omit [DecidableEq F] in
/-- **`vertexLocalRule` is constant wherever the codeword and lookup data are constant.** This is
the form of the class-constancy hypothesis of
`bundledConstraint_circuit_exists_of_localRule_classOf`
(`PCP.BGHSV05.ConstraintCircuit.ClassPartition`) that can be checked on the data. -/
theorem vertexLocalRule_eq_of_data_eq (H : Submodule (ZMod 2) F) {h : ℕ} (hh : 0 < h)
    (bs : Module.Basis (Fin h) (ZMod 2) H) (code0 code1 code2 : V → Color → F)
    (mem0 : ∀ v c, code0 v c ∈ H) (mem1 : ∀ v c, code1 v c ∈ H) (mem2 : ∀ v c, code2 v c ∈ H)
    (ok : V → Color → Color → Color → Bool) (guard : V → Color → Bool) (v v' : V)
    (h0 : code0 v = code0 v') (h1 : code1 v = code1 v') (h2 : code2 v = code2 v')
    (hok : ok v = ok v') (hguard : guard v = guard v') :
    vertexLocalRule H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard v =
      vertexLocalRule H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard v' := by
  unfold vertexLocalRule
  rw [allowedCircuitOf_congr H hh bs h0 h1 h2 hok hguard]

/-- The local factor at vertex `v`: the arity-3 circuit `allowedCircuitOf` of `v`, with its wires
renamed into the arity-19 wire space by `UniColorConstraint.localQueryMap` (`AlgCircuit.mapVar`). -/
noncomputable def vertexFactor (H : Submodule (ZMod 2) F) {h : ℕ} (hh : 0 < h)
    (bs : Module.Basis (Fin h) (ZMod 2) H) (code0 code1 code2 : V → Color → F)
    (mem0 : ∀ v c, code0 v c ∈ H) (mem1 : ∀ v c, code1 v c ∈ H) (mem2 : ∀ v c, code2 v c ∈ H)
    (ok : V → Color → Color → Color → Bool) (guard : V → Color → Bool)
    (selectorZero selectorOne : V → Fin 16) (rep : Fin k → V) (i : Fin k) : AlgCircuit F 19 :=
  AlgCircuit.mapVar (UniColorConstraint.localQueryMap selectorZero selectorOne (rep i))
    (allowedCircuitOf H hh bs (code0 (rep i)) (code1 (rep i)) (code2 (rep i)) (mem0 (rep i))
      (mem1 (rep i)) (mem2 (rep i)) (ok (rep i)) (guard (rep i)))

omit [DecidableEq F] in
/-- **The size of `vertexFactor`**, from `allowedCircuitOf_spec` and `AlgCircuit.size_mapVar`
(renaming wires does not change size). -/
theorem vertexFactor_size_le (H : Submodule (ZMod 2) F) {h : ℕ} (hh : 0 < h)
    (bs : Module.Basis (Fin h) (ZMod 2) H) (code0 code1 code2 : V → Color → F)
    (mem0 : ∀ v c, code0 v c ∈ H) (mem1 : ∀ v c, code1 v c ∈ H) (mem2 : ∀ v c, code2 v c ∈ H)
    (ok : V → Color → Color → Color → Bool) (guard : V → Color → Bool)
    (selectorZero selectorOne : V → Fin 16) (rep : Fin k → V) (i : Fin k) :
    (vertexFactor H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard selectorZero selectorOne
        rep i).size ≤
      4 * ((Fintype.card Color) ^ 3 * (9 * h + 11) + 1) + 3 * h * (9 * h + 2) := by
  unfold vertexFactor
  rw [AlgCircuit.size_mapVar]
  exact (allowedCircuitOf_spec H hh bs (code0 (rep i)) (code1 (rep i)) (code2 (rep i))
    (mem0 (rep i)) (mem1 (rep i)) (mem2 (rep i)) (ok (rep i)) (guard (rep i))).1

omit [DecidableEq F] in
/-- **`hFactorEval` for `vertexFactor` and `vertexLocalRule`**: `vertexFactor` evaluates to the
renamed `vertexLocalRule`. Renaming commutes with evaluation for circuits (`AlgCircuit.eval_mapVar`)
as `MvPolynomial.rename` does for polynomials (`UniColorConstraint.eval_rename_local`). -/
theorem hFactorEval_vertexFactor (H : Submodule (ZMod 2) F) {h : ℕ} (hh : 0 < h)
    (bs : Module.Basis (Fin h) (ZMod 2) H) (code0 code1 code2 : V → Color → F)
    (mem0 : ∀ v c, code0 v c ∈ H) (mem1 : ∀ v c, code1 v c ∈ H) (mem2 : ∀ v c, code2 v c ∈ H)
    (ok : V → Color → Color → Color → Bool) (guard : V → Color → Bool)
    (selectorZero selectorOne : V → Fin 16) (rep : Fin k → V) (i : Fin k) (z : Fin 19 → F) :
    (vertexFactor H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard selectorZero selectorOne
        rep i).eval z =
      MvPolynomial.eval z
        (MvPolynomial.rename (UniColorConstraint.localQueryMap selectorZero selectorOne (rep i))
          (vertexLocalRule H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard (rep i))) := by
  unfold vertexFactor vertexLocalRule
  rw [UniColorConstraint.eval_rename_local, AlgCircuit.eval_poly, AlgCircuit.eval_mapVar]
  rfl

end VertexAllowedCircuit

end CosetClasses

end

end
end PCP.BGHSV05
