import UniqueGames.DKKMS.ListDecoding.CodimSplit
import UniqueGames.DKKMS.ListDecoding.Thresholds
import UniqueGames.DKKMS.ListDecoding.OffListWindow

/-!
# The maximality contradiction

The last step of the proof of the list-decoding lemma (Lemma "List size bound", §3.4) of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*: a
function `f` on a zoom-out `W` and a petal `W_i ⊊ W` whose maximal-list pair satisfies
`g_i = f|_{W_i}`, with `(f, W)` occurring, contradict the maximality of `(g_i, W_i)`.

The file gives two versions.  `false_of_petal_data` follows the paper: `f` is the global function
with agreement `δ³/300` from the small-intersection agreement lemma, and the threshold
comparison `tau_decay` shows that `(f, W)` occurs.  `false_of_petal_data_via_list` takes `f` from
`W`'s `β`-agreement list instead, where occurrence follows from `τ_{i-s} ≤ β`.

The steps are: strictness of the containment (from the codimension gap), the passage from an
agreement bound to occurrence, and the contradiction itself.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

omit [Finite V] [Module.Finite F2 V] in
/-- A positive codimension gap makes the containment strict. -/
theorem lt_of_finrank_add {U W : Submodule F2 V} {s : ℕ} (hUW : U ≤ W) (hs : 0 < s)
    (h : Module.finrank F2 U + s = Module.finrank F2 W) : U < W := by
  refine lt_of_le_of_ne hUW fun hEq => ?_
  rw [hEq] at h
  omega

omit [Module.Finite F2 V] in
/-- **An agreement bound above the threshold is occurrence.**  `agrWith_bot_eq_globalAgreement`
turns the window table's global agreement into the ambient occurrence rate. -/
theorem occurs_of_le_globalAgreement {F : Assignment ell V} {τ : ℕ → ℝ} {W : Submodule F2 V}
    {f : LocalFun W} {x : ℝ} (h : x ≤ globalAgreement (windowRestrict F W) f)
    (hτ : τ (submoduleCodim W) ≤ x) : Occurs F τ ⟨W, f⟩ := by
  rw [Occurs, OccursQ, agrWith_bot_eq_globalAgreement]
  exact le_trans hτ h

omit [Module.Finite F2 V] in
/-- **The contradiction.**  A maximal pair admits no occurring strict extension. -/
theorem not_occurs_of_mem_mList {F : Assignment ell V} {τ : ℕ → ℝ} {p : Pair V}
    (hp : p ∈ MList F τ) {W : Submodule F2 V} (f : LocalFun W)
    (hlt : p.W < W) (h : p.W ≤ W) (heq : resLE h f = p.g) : ¬ Occurs F τ ⟨W, f⟩ :=
  hp.2 ⟨W, f⟩ ⟨hlt, h, heq⟩

omit [Module.Finite F2 V] in
/-- **The contradiction, with the codimension gap.**  If a pair of the maximal list sits at
positive codimension inside a zoom-out whose function restricts to it, and that function occurs,
the pair is not maximal: the hypotheses are contradictory. -/
theorem false_of_maximal_of_occurs {F : Assignment ell V} {τ : ℕ → ℝ} {p : Pair V}
    (hp : p ∈ MList F τ) {W : Submodule F2 V} {s : ℕ} (f : LocalFun W)
    (hle : p.W ≤ W) (hs : 0 < s)
    (hcodim : Module.finrank F2 p.W + s = Module.finrank F2 W)
    (heq : p.g = resLE hle f) (hocc : Occurs F τ ⟨W, f⟩) : False :=
  not_occurs_of_mem_mList hp f (lt_of_finrank_add hle hs hcodim) hle heq.symm hocc

/-! ## The occurrence step

The small-intersection agreement lemma produces agreement `δ³/300` with `δ = τ_i⁴/(8·2^{4s})`;
`tau_decay` bounds the threshold at the zoom-out's codimension `i - s` by
`τ_i¹²/(153600·2^{12s})`; and `globlin_bound_eq` says these are the same number.  So the
produced pair occurs.
-/

omit [Finite V] in
/-- The zoom-out's codimension, read off the witness petal: the petal has codimension `i` in `V`
and `W` sits `s` above it. -/
theorem codim_eq_of_witness {W : Submodule F2 V} {p : Pair V} {i s : ℕ}
    (hpcod : submoduleCodim p.W = i) (hpW : Module.finrank F2 p.W + s = Module.finrank F2 W) :
    submoduleCodim W = i - s := by
  have hV : Module.finrank F2 V = Module.finrank F2 p.W + i :=
    finrank_eq_of_submoduleCodim hpcod
  rw [submoduleCodim]
  omega

omit [Module.Finite F2 V] in
/-- **The produced pair occurs.**  The three constants meet exactly: `8³·300 = 153600`. -/
theorem occurs_of_globalAgreement {τv : ℕ → ℝ} {r i s : ℕ} {W : Submodule F2 V}
    (F : Assignment ell V) (f : LocalFun W)
    (hrec : ∀ j < r, τv j = 10 ^ (-9 : ℤ) * τv (j + 1) ^ 12)
    (hpos : ∀ j, j ≤ r → 0 < τv j) (hle1 : ∀ j, j ≤ r → τv j ≤ 1)
    (hs : 1 ≤ s) (hsi : s ≤ i) (hir : i ≤ r)
    (hcodW : submoduleCodim W = i - s)
    (hagr : (τv i ^ 4 / (8 * 2 ^ (4 * s))) ^ 3 / 300
      ≤ globalAgreement (windowRestrict F W) f) :
    Occurs F τv ⟨W, f⟩ := by
  refine occurs_of_le_globalAgreement hagr ?_
  have hτ : τv (submoduleCodim (⟨W, f⟩ : Pair V).W) = τv (i - s) := by
    show τv (submoduleCodim W) = τv (i - s)
    rw [hcodW]
  rw [hτ, globlin_bound_eq s (τv i)]
  exact tau_decay hrec hpos hle1 s hs i hsi hir

/-! ## The final step of the list size bound

Given the zoom-out `W` with its witness petal, the global function `f` on it, and the petal `U`
with `g_U = f|_U`, the contradiction is immediate.  This is the last step of the paper's proof,
isolated from the analysis that leads to it.
-/

open Boolean Grassmann
open Classical in
/-- **The contradiction, from the global function.**  Under the threshold recursion
`τ_j = 10⁻⁹ τ_{j+1}¹²` with `0 < τ_j ≤ 1`, let `W` contain a petal of codimension `i` in `V` and
`s ≥ 1` in `W`, let `f` on `W` have global agreement at least `(τ_i⁴/(8·2^{4s}))³/300` with the
window table, and let some member `(W_U, g_U)` of a set `S` of maximal pairs satisfy
`g_U = f|_{W_U}` with `W_U` of codimension `s` in `W`.  Then `False`. -/
theorem false_of_petal_data {r i s : ℕ} {τv : ℕ → ℝ} {W : Submodule F2 V}
    (F : Assignment ell V) (S : Finset (Pair V))
    (hpos : ∀ j, j ≤ r → 0 < τv j) (hle1 : ∀ j, j ≤ r → τv j ≤ 1)
    (hrec : ∀ j < r, τv j = 10 ^ (-9 : ℤ) * τv (j + 1) ^ 12)
    (hs : 1 ≤ s) (hsi : s ≤ i) (hir : i ≤ r)
    (hSmem : ∀ q ∈ S, q ∈ MList F τv)
    {p : Pair V} (_hpW : p.W ≤ W)
    (hpc : Module.finrank F2 p.W + s = Module.finrank F2 W)
    (hpcod : submoduleCodim p.W = i)
    (f : LocalFun W)
    (hagr : (τv i ^ 4 / (8 * 2 ^ (4 * s))) ^ 3 / 300
      ≤ globalAgreement (windowRestrict F W) f)
    {I : Finset (Submodule F2 V)} {Wi : Submodule F2 V → Submodule F2 V}
    {g : ∀ U, LocalFun (Wi U)}
    (hImem : ∀ U ∈ I, (⟨Wi U, g U⟩ : Pair V) ∈ S)
    (hIcodim : ∀ U ∈ I, Module.finrank F2 (Wi U) + s = Module.finrank F2 W)
    {U : Submodule F2 V} (hU : U ∈ I) (hWiW : Wi U ≤ W)
    (heq : g U = resLE hWiW f) :
    False := by
  classical
  -- the produced pair occurs on `W`
  have hocc : Occurs F τv ⟨W, f⟩ :=
    occurs_of_globalAgreement F f hrec hpos hle1 hs hsi hir
      (codim_eq_of_witness hpcod hpc) hagr
  -- and it strictly extends the petal pair `(W_U, g_U)`, which is in the list
  exact false_of_maximal_of_occurs (s := s) (hSmem _ (hImem U hU)) f hWiW hs
    (hIcodim U hU) heq hocc

/-! ## The contradiction from a list member

The paper produces the extending pair from the global-function bound: the small-intersection
agreement lemma gives a global `f` on `W` with agreement `δ³/300`, which exceeds `τ_{i-s}`, so
`(f, W)` occurs.

The proof of `∃ i, f|_{W_i} = g_i` already returns a member `f` of `W`'s `β`-agreement list, and
membership is occurrence as soon as `τ_{i-s} ≤ β`, which is one of the two constraints `β` is
chosen to satisfy (`exists_beta_vec`).  So the extending pair can be taken to be the list member
itself.

The list is non-empty by the second key inequality: if it were empty the whole good event would
be off-list, contradicting `offListAgreement_le`.  So the list size bound for global functions
suffices here, and this version does not use the small-intersection agreement lemma.
-/

open Boolean Grassmann
open Classical in
/-- **The contradiction, taking the extending pair from the list.**  If no pair of `S` has an
occurring strict extension, `W` contains a subspace of codimension `i` in `V` and `s` in `W`,
`τ_{i-s} ≤ β`, and some petal pair `(W_U, g_U) ∈ S` of codimension `s > 0` in `W` satisfies `g_U = f|_{W_U}` for a member `f` of `W`'s `β`-agreement list, then
`False`. -/
theorem false_of_petal_data_via_list {i s : ℕ} {τmax : ℕ → ℝ} {β : ℝ}
    {W : Submodule F2 V}
    (F : Assignment ell V) (S : Finset (Pair V))
    (hSmax : ∀ q ∈ S, ∀ q', StrictlyExtends q q' → ¬ Occurs F τmax q')
    {p : Pair V} (hpc : Module.finrank F2 p.W + s = Module.finrank F2 W)
    (hpcod : submoduleCodim p.W = i)
    (hβ : τmax (i - s) ≤ β)
    {I : Finset (Submodule F2 V)} {Wi : Submodule F2 V → Submodule F2 V}
    {g : ∀ U, LocalFun (Wi U)}
    (hImem : ∀ U ∈ I, (⟨Wi U, g U⟩ : Pair V) ∈ S)
    (hIcodim : ∀ U ∈ I, Module.finrank F2 (Wi U) + s = Module.finrank F2 W)
    {U : Submodule F2 V} (hU : U ∈ I) (hWiW : Wi U ≤ W)
    {fl : LocalFun W} (hfl : fl ∈ listFinset F W β)
    (heq : g U = resLE hWiW fl) (hs : 0 < s) :
    False := by
  classical
  -- membership in the list is occurrence, given `τ_{i-s} ≤ β`
  have hocc : Occurs F τmax ⟨W, fl⟩ := by
    show τmax (submoduleCodim (⟨W, fl⟩ : Pair V).W) ≤ agrWith F (⊥ : Submodule F2 V) ⟨W, fl⟩
    show τmax (submoduleCodim W) ≤ agrWith F (⊥ : Submodule F2 V) ⟨W, fl⟩
    rw [codim_eq_of_witness hpcod hpc]
    exact le_trans hβ (mem_listFinset.1 hfl)
  exact hSmax _ (hImem U hU) ⟨W, fl⟩
    ⟨lt_of_finrank_add hWiW hs (hIcodim U hU), hWiW, heq.symm⟩ hocc

end UniqueGames.DKKMS
