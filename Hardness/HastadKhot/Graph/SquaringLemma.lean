import Hardness.HastadKhot.Graph.Fourier

/-!
# The Samorodnitsky–Trevisan squaring lemma (Håstad–Khot §3.2.2)

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2.2, the lemma attributed there to Samorodnitsky–Trevisan:

> For any nonempty `S` there is an integer `d` such that `|T_S| ≤ |T_{2d}|^{1/2}`.

The paper quotes this from A. Samorodnitsky and L. Trevisan, *A PCP characterization of NP with
optimal amortized query complexity*, STOC 2000, and gives the (short) argument in a sentence.  This
file proves the two halves of that argument; `graph_TS_sq_le_abs_bipartite` (in
`Hardness.HastadKhot.Graph.Test`) combines them into the lemma.

## The argument

Fix a nonempty `S ⊆ Z_graph`, pick an edge of it, and call its left vertex `i₀`; let `D` be the set
of columns `l` with `(i₀, i₀, l) ∈ S`, and `d = |D| ≥ 1`.  Split the uniform choice of the `4k`
query functions into `X = (f_{i₀}, f'_{i₀})` and `Y =` everything else.  Then

`Π_S = F(X, Y) · G(Y)`,  `F = ∏_{l ∈ D} Acc(i₀, i₀, l)`,  `G = ∏_{(i,l) ∈ S, i ≠ i₀} Acc(i, l)`,

both `±1`-valued, so `|E_X,Y[Π_S]| ≤ E_Y |E_X F|` and, by Cauchy–Schwarz,
`T_S² ≤ E_Y[(E_X F)²]`.  The second-moment identity `E_Y[(E_X F)²] = E_{X₁,X₂,Y}[F(X₁,Y) F(X₂,Y)]`
identifies the right-hand side with the complete bipartite pattern `[2] × [d]`, the second left
index being a second independent copy of `(f_{i₀}, f'_{i₀})`.

## Organisation

* `queryPairs` regroups the `4k` query functions as a `k`-tuple of *row pairs* `(f_i, f'_i)` and a
  `k`-tuple of *column pairs* `(g_l, g'_l)`; this is the regrouping under which every step below is
  a one-coordinate statement.  `acPair` is `Acc` in that notation.
* `embSplit` and the two marginalisation lemmas `uavg_pi_emb`, `sum_pi_prodw_emb` say that unused
  coordinates — of the uniform query tuple and of the `iterQ`-distributed question tuple — average
  away.  This is the formal content of "the `W_l` are exchangeable".
* `sqTerm` / `redBip` are `E_Y[(E_X F)²]` at a fixed question and averaged; `sq_TS_le_redBip` is
  the Cauchy–Schwarz half and `redBip_eq_TS_of_pattern` the identification with `T_{2d}`.
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators

noncomputable section

/-! ## Marginalising the coordinates outside the range of an embedding

Both averages of the iterated test — the uniform one over the query functions and the `iterQ`
weighted one over `(W_1, …, W_k)` — are product measures on a tuple space.  If the integrand only
sees the coordinates in the range of an embedding `e : κ ↪ ι`, the others integrate away.  The
splitting `κ ⊕ (range e)ᶜ ≃ ι` below is the only thing needed for that. -/

section Emb

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The domain of an embedding is equivalent to (the coercion of) the image `Finset`. -/
def embRangeEquiv (e : κ ↪ ι) : κ ≃ ↥(Finset.univ.map e) :=
  Equiv.ofBijective (fun j : κ => (⟨e j, Finset.mem_map_of_mem e (Finset.mem_univ j)⟩ :
      ↥(Finset.univ.map e)))
    ⟨fun _ _ h => e.injective (congrArg Subtype.val h), by
      rintro ⟨a, ha⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp ha
      exact ⟨j, rfl⟩⟩

/-- **The splitting of the index type along an embedding**: the range of `e` and its complement. -/
def embSplit (e : κ ↪ ι) : (κ ⊕ ↥(Finset.univ.map e)ᶜ) ≃ ι :=
  (Equiv.sumCongr (embRangeEquiv e)
      (Equiv.subtypeEquivRight (fun _a => Finset.mem_compl))).trans
    (Equiv.sumCompl (fun a : ι => a ∈ Finset.univ.map e))

omit [DecidableEq κ] in
@[simp]
theorem embSplit_inl (e : κ ↪ ι) (j : κ) : embSplit e (Sum.inl j) = e j := rfl

omit [DecidableEq κ] in
theorem embSplit_symm_apply (e : κ ↪ ι) (j : κ) : (embSplit e).symm (e j) = Sum.inl j := by
  rw [Equiv.symm_apply_eq, embSplit_inl]

/-- **Marginalising a uniform average.**  Coordinates outside the range of `e` are averaged away. -/
theorem uavg_pi_emb {Z : Type*} [Fintype Z] [Nonempty Z] (e : κ ↪ ι) (H : (κ → Z) → ℝ) :
    uavg (fun zv : ι → Z => H (fun j => zv (e j))) = uavg H := by
  classical
  set ν := ↥(Finset.univ.map e)ᶜ with hν
  set E := embSplit e with hE
  have hA : uavg (fun u : (κ ⊕ ν) → Z =>
        H (fun j => (Equiv.arrowCongr E (Equiv.refl Z) u) (e j)))
      = uavg (fun zv : ι → Z => H (fun j => zv (e j))) :=
    uavg_equiv (Equiv.arrowCongr E (Equiv.refl Z)) (fun zv : ι → Z => H (fun j => zv (e j)))
  have hB : ∀ u : (κ ⊕ ν) → Z,
      H (fun j => u (Sum.inl j))
        = H (fun j => (Equiv.arrowCongr E (Equiv.refl Z) u) (e j)) := by
    intro u
    refine congrArg H (funext fun j => ?_)
    show u (Sum.inl j) = u (E.symm (e j))
    rw [hE, embSplit_symm_apply]
  have h1 : uavg (fun u : (κ ⊕ ν) → Z => H (fun j => u (Sum.inl j)))
      = uavg (fun zv : ι → Z => H (fun j => zv (e j))) :=
    (uavg_congr hB).trans hA
  rw [← h1]
  have hC : uavg (fun p : (κ → Z) × (ν → Z) =>
        H (fun j => ((Equiv.sumArrowEquivProdArrow κ ν Z).symm p) (Sum.inl j)))
      = uavg (fun u : (κ ⊕ ν) → Z => H (fun j => u (Sum.inl j))) :=
    uavg_equiv (Equiv.sumArrowEquivProdArrow κ ν Z).symm
      (fun u : (κ ⊕ ν) → Z => H (fun j => u (Sum.inl j)))
  have h2 : uavg (fun p : (κ → Z) × (ν → Z) => H p.1)
      = uavg (fun u : (κ ⊕ ν) → Z => H (fun j => u (Sum.inl j))) := by
    rw [← hC]
    exact uavg_congr fun p => rfl
  rw [← h2, uavg_prod (fun (v : κ → Z) (w : ν → Z) => H v)]
  exact uavg_congr fun v => uavg_const (H v)

/-- **Marginalising a product weight.**  If each coordinate carries the same probability weight `c`
and the integrand only sees the coordinates in the range of `e`, the others sum away. -/
theorem sum_pi_prodw_emb {Z : Type*} [Fintype Z] (e : κ ↪ ι) (c : Z → ℝ)
    (hc : (∑ z : Z, c z) = 1) (H : (κ → Z) → ℝ) :
    (∑ zv : ι → Z, (∏ l : ι, c (zv l)) * H (fun j => zv (e j)))
      = ∑ v : κ → Z, (∏ j : κ, c (v j)) * H v := by
  classical
  set ν := ↥(Finset.univ.map e)ᶜ with hν
  set E := embSplit e with hE
  have h1 : (∑ u : (κ ⊕ ν) → Z,
        (∏ s : κ ⊕ ν, c (u s)) * H (fun j => u (Sum.inl j)))
      = ∑ zv : ι → Z, (∏ l : ι, c (zv l)) * H (fun j => zv (e j)) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr E (Equiv.refl Z)) _ _ fun u => ?_
    have hval : ∀ i : ι, (Equiv.arrowCongr E (Equiv.refl Z) u) i = u (E.symm i) := fun _ => rfl
    have hprod : (∏ s : κ ⊕ ν, c (u s))
        = ∏ l : ι, c ((Equiv.arrowCongr E (Equiv.refl Z) u) l) :=
      Fintype.prod_equiv E (fun s => c (u s))
        (fun l => c ((Equiv.arrowCongr E (Equiv.refl Z) u) l)) fun s => by
          rw [hval, Equiv.symm_apply_apply]
    have hres : (fun j => u (Sum.inl j))
        = fun j => (Equiv.arrowCongr E (Equiv.refl Z) u) (e j) := by
      funext j
      rw [hval, hE, embSplit_symm_apply]
    rw [hprod, hres]
  rw [← h1, sum_sumArrow]
  have hone : (∑ w : ν → Z, ∏ i : ν, c (w i)) = 1 := by
    rw [sum_pi_prod_gen (fun _ : ν => c), Finset.prod_congr rfl fun _ _ => hc,
      Finset.prod_const_one]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hstep : ∀ w : ν → Z,
      (∏ s : κ ⊕ ν, c (Sum.elim v w s)) * H (fun j => Sum.elim v w (Sum.inl j))
        = ((∏ j : κ, c (v j)) * H v) * ∏ i : ν, c (w i) := by
    intro w
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  rw [Finset.sum_congr rfl fun w _ => hstep w, ← Finset.mul_sum, hone, mul_one]

end Emb

/-! ## Jensen for a uniform average -/

/-- `(E X)² ≤ E X²` for a uniform average. -/
theorem sq_uavg_le {γ : Type*} [Fintype γ] [Nonempty γ] (F : γ → ℝ) :
    uavg F ^ 2 ≤ uavg (fun z : γ => F z ^ 2) := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card γ : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hw : ∀ _i : γ, (0 : ℝ) ≤ (Fintype.card γ : ℝ)⁻¹ := fun _ => by positivity
  have hsum : (∑ _i : γ, (Fintype.card γ : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hkey := sq_weighted_sum_le (fun _ : γ => (Fintype.card γ : ℝ)⁻¹) F hw hsum
  have hL : (∑ i : γ, (Fintype.card γ : ℝ)⁻¹ * F i) = uavg F := by
    unfold uavg
    rw [← Finset.mul_sum]
    ring
  have hR : (∑ i : γ, (Fintype.card γ : ℝ)⁻¹ * F i ^ 2) = uavg (fun z : γ => F z ^ 2) := by
    unfold uavg
    rw [← Finset.mul_sum]
    ring
  rwa [hL, hR] at hkey

/-! ## Regrouping the query functions into row pairs and column pairs -/

section Pairs

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **The `4m` query functions, regrouped**: an `m`-tuple of *column pairs* `(g_l, g'_l)` and an
`m`-tuple of *row pairs* `(f_i, f'_i)`.  Every step of the Samorodnitsky–Trevisan argument is a
statement about one coordinate of one of these two tuples. -/
def queryPairs (m : ℕ) (A B : Type*) :
    ((Fin m → BoolCube B × BoolCube B) × (Fin m → BoolCube A × BoolCube A))
      ≃ IterQueries m A B where
  toFun p := (fun i => (p.2 i).1, fun i => (p.2 i).2, fun l => (p.1 l).1, fun l => (p.1 l).2)
  invFun w := (fun l => (w.2.2.1 l, w.2.2.2 l), fun i => (w.1 i, w.2.1 i))
  left_inv p := by obtain ⟨a, b⟩ := p; simp
  right_inv w := rfl

/-- **Peeling the average over the `4m` query functions**, in the regrouped order: first the
column pairs, then the row pairs. -/
theorem uavg_queries_pair {m : ℕ} (Θ : IterQueries m A B → ℝ) :
    uavg Θ = uavg (fun gg : Fin m → BoolCube B × BoolCube B =>
      uavg (fun V : Fin m → BoolCube A × BoolCube A => Θ (queryPairs m A B (gg, V)))) := by
  have h1 : uavg (fun z : (Fin m → BoolCube B × BoolCube B) × (Fin m → BoolCube A × BoolCube A) =>
      Θ (queryPairs m A B z)) = uavg Θ := uavg_equiv (queryPairs m A B) Θ
  rw [← h1]
  exact uavg_prod (fun (gg : Fin m → BoolCube B × BoolCube B)
    (V : Fin m → BoolCube A × BoolCube A) => Θ (queryPairs m A B (gg, V)))

end Pairs

section Game

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- `Acc` in the regrouped notation: the `±1` value of the basic test run with the row pair
`v = (f, f')` and the column pair `q = (g, g')` at the question pair `(x, y)`. -/
def acPair (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) (x : X) (y : Y)
    (v : BoolCube A × BoolCube A) (q : BoolCube B × BoolCube B) : ℝ :=
  testProduct (G.proj x y) (P.left x) (P.right y) v.1 v.2 q.1 q.2

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem abs_acPair (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) (x : X) (y : Y)
    (v : BoolCube A × BoolCube A) (q : BoolCube B × BoolCube B) : |acPair G P x y v q| = 1 := by
  rcases testProduct_eq_one_or_neg_one (G.proj x y) (P.left x) (P.right y) v.1 v.2 q.1 q.2 with
    h | h <;> rw [acPair, h] <;> norm_num

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- `accSign` at a triple of the *graph* test — one whose two `U`-side indices agree — is
`acPair` at the row pair `V t.1` and the column pair `gg t.2.2`. -/
theorem accSign_queryPairs (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {m : ℕ}
    (x : X) (yv : Fin m → Y) (gg : Fin m → BoolCube B × BoolCube B)
    (V : Fin m → BoolCube A × BoolCube A) {t : Fin m × Fin m × Fin m} (ht : t.1 = t.2.1) :
    accSign G P x yv (queryPairs m A B (gg, V)) t
      = acPair G P x (yv t.2.2) (V t.1) (gg t.2.2) := by
  simp [accSign, acPair, queryPairs, ← ht]

/-- **`E_{(g,g')}[(E_{(f,f')} ∏_j Acc)²]` at a fixed question** — the right-hand side of the
Cauchy–Schwarz step, at a fixed `U` and a fixed `d`-tuple of sets `W_1, …, W_d`. -/
def sqTerm (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {d : ℕ}
    (x : X) (y : Fin d → Y) : ℝ :=
  uavg (fun gg : Fin d → BoolCube B × BoolCube B =>
    uavg (fun v : BoolCube A × BoolCube A => ∏ j : Fin d, acPair G P x (y j) v (gg j)) ^ 2)

/-- **The complete bipartite term `T_{2d}`, in the reduced form the argument produces it**: the
outer average of `sqTerm` against the `d`-fold iterated question distribution. -/
def redBip (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) (d : ℕ) : ℝ :=
  ∑ x : X, ∑ y : Fin d → Y, iterQ G x y * sqTerm G P x y

end Game

/-! ## `redBip` is the complete bipartite term `T_{2d}`

This is the "second-moment identity" half of the argument: `E_Y[(E_X F)²]` — the square that the
Cauchy–Schwarz step produces — *is* the expectation of `Π_{[2] × [d]}`, the second left index of
the pattern being a second independent copy of the row pair `(f_{i₀}, f'_{i₀})`. -/

/-- **The product of two distinct coordinates of a uniform tuple** is the square of the average:
the two coordinates are independent and identically distributed. -/
theorem uavg_pair_coords {Z : Type*} [Fintype Z] [Nonempty Z] {m : ℕ} {i₀ i₁ : Fin m}
    (hne : i₀ ≠ i₁) (p : Z → ℝ) :
    uavg (fun V : Fin m → Z => p (V i₀) * p (V i₁)) = uavg p ^ 2 := by
  classical
  have hsplit : ∀ V : Fin m → Z,
      p (V i₀) * p (V i₁) = ∏ l ∈ ({i₀, i₁} : Finset (Fin m)), p (V l) := fun V =>
    (Finset.prod_pair (f := fun l : Fin m => p (V l)) hne).symm
  rw [uavg_congr hsplit, uavg_pi_prod_subset (γ := Z) ({i₀, i₁} : Finset (Fin m))
    (fun _ : Fin m => p), Finset.prod_pair hne, sq]

section BipIdent

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- **The complete bipartite pattern is the product of its two rows over its columns**, stated for
an arbitrary `ℝ`-valued function of the triples.  Used in `redBip_eq_TS_of_pattern`. -/
theorem prod_bip_pattern {m D : ℕ} {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁) (hi₀ : i₀.val = 0)
    (hi₁ : i₁.val = 1) (S : Finset (Fin m × Fin m × Fin m))
    (hS : ∀ t : Fin m × Fin m × Fin m, t ∈ S ↔ (t.1 = t.2.1 ∧ t.1.val < 2 ∧ t.2.2.val < D))
    (a : Fin m × Fin m × Fin m → ℝ) :
    (∏ t ∈ S, a t) = ∏ l ∈ bipCols m D, (a (i₀, i₀, l) * a (i₁, i₁, l)) := by
  classical
  have himg : S = Finset.image (fun p : Fin m × Fin m => (p.1, p.1, p.2))
      (({i₀, i₁} : Finset (Fin m)) ×ˢ bipCols m D) := by
    ext ⟨p, q, r⟩
    simp only [hS, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, mem_bipCols, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      subst h1
      refine ⟨p, r, ⟨?_, h3⟩, rfl, rfl, rfl⟩
      have hz : p.val = 0 ∨ p.val = 1 := by omega
      rcases hz with h | h
      · exact Or.inl (Fin.ext (by rw [h, hi₀]))
      · exact Or.inr (Fin.ext (by rw [h, hi₁]))
    · rintro ⟨i, l, ⟨hi, hl⟩, h1, h2, h3⟩
      subst h1; subst h2; subst h3
      refine ⟨rfl, ?_, hl⟩
      rcases hi with h | h <;> subst h <;> omega
  have hinj : ∀ p ∈ (({i₀, i₁} : Finset (Fin m)) ×ˢ bipCols m D),
      ∀ p' ∈ (({i₀, i₁} : Finset (Fin m)) ×ˢ bipCols m D),
      (fun p : Fin m × Fin m => (p.1, p.1, p.2)) p
        = (fun p : Fin m × Fin m => (p.1, p.1, p.2)) p' → p = p' := by
    intro p _ p' _ h
    exact Prod.ext (congrArg (fun t : Fin m × Fin m × Fin m => t.1) h)
      (congrArg (fun t : Fin m × Fin m × Fin m => t.2.2) h)
  rw [himg, Finset.prod_image hinj, Finset.prod_product_right]
  exact Finset.prod_congr rfl fun l _ =>
    Finset.prod_pair (M := ℝ) (f := fun i : Fin m => a (i, i, l)) hne

omit [DecidableEq X] [DecidableEq Y] in
/-- **The `4m`-fold query average of the complete bipartite pattern, at a fixed question.**  The
two rows are independent copies of one another (`uavg_pair_coords`), and the columns outside the
pattern average away (`uavg_pi_emb`); what is left is `sqTerm`. -/
theorem uavg_prod_bipCols_eq (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    {m d : ℕ} {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁) (hdm : d ≤ m) (x : X) (yv : Fin m → Y) :
    uavg (fun w : IterQueries m A B => ∏ l ∈ bipCols m d,
        (accSign G P x yv w (i₀, i₀, l) * accSign G P x yv w (i₁, i₁, l)))
      = sqTerm G P x (fun j : Fin d => yv (Fin.castLE hdm j)) := by
  classical
  rw [uavg_queries_pair]
  have hstep : ∀ gg : Fin m → BoolCube B × BoolCube B,
      uavg (fun V : Fin m → BoolCube A × BoolCube A =>
          ∏ l ∈ bipCols m d, (accSign G P x yv (queryPairs m A B (gg, V)) (i₀, i₀, l)
            * accSign G P x yv (queryPairs m A B (gg, V)) (i₁, i₁, l)))
        = uavg (fun v : BoolCube A × BoolCube A =>
            ∏ l ∈ bipCols m d, acPair G P x (yv l) v (gg l)) ^ 2 := by
    intro gg
    have hrw : ∀ V : Fin m → BoolCube A × BoolCube A,
        (∏ l ∈ bipCols m d, (accSign G P x yv (queryPairs m A B (gg, V)) (i₀, i₀, l)
            * accSign G P x yv (queryPairs m A B (gg, V)) (i₁, i₁, l)))
          = (∏ l ∈ bipCols m d, acPair G P x (yv l) (V i₀) (gg l))
              * ∏ l ∈ bipCols m d, acPair G P x (yv l) (V i₁) (gg l) := by
      intro V
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [accSign_queryPairs G P x yv gg V (t := (i₀, i₀, l)) rfl,
        accSign_queryPairs G P x yv gg V (t := (i₁, i₁, l)) rfl]
    rw [uavg_congr hrw]
    exact uavg_pair_coords hne (fun v => ∏ l ∈ bipCols m d, acPair G P x (yv l) v (gg l))
  rw [uavg_congr hstep]
  have hcol : ∀ (gg : Fin m → BoolCube B × BoolCube B) (v : BoolCube A × BoolCube A),
      (∏ l ∈ bipCols m d, acPair G P x (yv l) v (gg l))
        = ∏ j : Fin d, acPair G P x (yv (Fin.castLE hdm j)) v (gg (Fin.castLE hdm j)) := by
    intro gg v
    rw [bipCols_eq_map hdm, Finset.prod_map]
    rfl
  rw [uavg_congr (fun gg => congrArg (fun r : ℝ => r ^ 2) (uavg_congr (fun v => hcol gg v)))]
  exact uavg_pi_emb (Fin.castLEEmb hdm)
    (fun u : Fin d → BoolCube B × BoolCube B =>
      uavg (fun v : BoolCube A × BoolCube A =>
        ∏ j : Fin d, acPair G P x (yv (Fin.castLE hdm j)) v (u j)) ^ 2)

omit [DecidableEq X] in
omit [DecidableEq X] in
/-- **The question average of `sqTerm` along a set of `d` columns.**  The `m − d` sets `W_l`
outside those columns are marginalised away by `sum_condY`: the `W_l` are conditionally i.i.d.
given `U`, so only the *number* of columns kept matters, not which they are.  This is the formal
content of the paper's "the `W_l` are exchangeable". -/
theorem sum_iterQ_sqTerm_emb (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) {m d : ℕ} (e : Fin d ↪ Fin m) (x : X) :
    (∑ yv : Fin m → Y, iterQ G x yv * sqTerm G P x (fun j : Fin d => yv (e j)))
      = ∑ y : Fin d → Y, iterQ G x y * sqTerm G P x y := by
  classical
  have hL : ∀ yv : Fin m → Y,
      iterQ G x yv * sqTerm G P x (fun j : Fin d => yv (e j))
        = qMargin G x * ((∏ l : Fin m, condY G x (yv l))
            * sqTerm G P x (fun j : Fin d => yv (e j))) := by
    intro yv
    rw [iterQ_eq_prod_condY G x yv]
    ring
  have hR : ∀ y : Fin d → Y, iterQ G x y * sqTerm G P x y
      = qMargin G x * ((∏ j : Fin d, condY G x (y j)) * sqTerm G P x y) := by
    intro y
    rw [iterQ_eq_prod_condY G x y]
    ring
  rw [Finset.sum_congr rfl fun yv _ => hL yv, Finset.sum_congr rfl fun y _ => hR y,
    ← Finset.mul_sum, ← Finset.mul_sum]
  exact congrArg _ (sum_pi_prodw_emb e (condY G x) (sum_condY G x)
    (fun v : Fin d → Y => sqTerm G P x v))

omit [DecidableEq X] in
/-- **The second-moment identity.**  `redBip G P d` — the average of `(E_X F)²` — is exactly the
term `T_{2d}` of the complete bipartite pattern `[2] × [d]` inside the `m`-iterated test.  Stated
for any triple set that *is* that pattern; `Zbip m d` is one, by `mem_Zbip`. -/
theorem redBip_eq_TS_of_pattern (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) {m d : ℕ} (hm : 2 ≤ m) (hdm : d ≤ m)
    (S : Finset (Fin m × Fin m × Fin m))
    (hS : ∀ t : Fin m × Fin m × Fin m, t ∈ S ↔ (t.1 = t.2.1 ∧ t.1.val < 2 ∧ t.2.2.val < d)) :
    redBip G P d = TS G P S := by
  classical
  have hne : (⟨0, by omega⟩ : Fin m) ≠ (⟨1, by omega⟩ : Fin m) := by
    simp [Fin.ext_iff]
  have hterm : ∀ (x : X) (yv : Fin m → Y),
      uavg (fun w : IterQueries m A B => ∏ t ∈ S, accSign G P x yv w t)
        = sqTerm G P x (fun j : Fin d => yv (Fin.castLE hdm j)) := by
    intro x yv
    have hprod : ∀ w : IterQueries m A B,
        (∏ t ∈ S, accSign G P x yv w t)
          = ∏ l ∈ bipCols m d,
              (accSign G P x yv w ((⟨0, by omega⟩ : Fin m), (⟨0, by omega⟩ : Fin m), l)
                * accSign G P x yv w ((⟨1, by omega⟩ : Fin m), (⟨1, by omega⟩ : Fin m), l)) :=
      fun w => prod_bip_pattern hne rfl rfl S hS _
    rw [uavg_congr hprod]
    exact uavg_prod_bipCols_eq G P hne hdm x yv
  unfold TS redBip
  rw [Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun yv _ => congrArg (fun r : ℝ => iterQ G x yv * r) (hterm x yv)]
  exact (Finset.sum_congr rfl fun x _ => sum_iterQ_sqTerm_emb G P (Fin.castLEEmb hdm) x).symm

end BipIdent

/-! ## The Cauchy–Schwarz step

`Π_S = F(X, Y) G(Y)` with `X = (f_{i₀}, f'_{i₀})`, `F` the product over the edges of `S` at the
left vertex `i₀` and `G` the product over the rest; both are `±1`-valued, so `|G| = 1` and
`T_S² ≤ E_Y[(E_X F)²] = sqTerm`. -/

/-- **Splitting off one coordinate of a uniform tuple average**, when the integrand is the product
of a factor depending only on that coordinate and a factor depending only on the others. -/
theorem uavg_split_off_coord {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] [Nonempty Z]
    (i₀ : ι) (α : Z → ℝ) (β : ({j : ι // j ≠ i₀} → Z) → ℝ) :
    uavg (fun V : ι → Z => α (V i₀) * β (fun j => V j.val)) = uavg α * uavg β := by
  rw [uavg_fun_split i₀ (fun V : ι → Z => α (V i₀) * β (fun j => V j.val))]
  have hpt : ∀ (r : {j : ι // j ≠ i₀} → Z) (z : Z),
      α ((Equiv.funSplitAt i₀ Z).symm (z, r) i₀)
          * β (fun j : {j : ι // j ≠ i₀} => (Equiv.funSplitAt i₀ Z).symm (z, r) j.val)
        = α z * β r := by
    intro r z
    rw [funSplitAt_symm_self]
    exact congrArg (fun w => α z * w) (congrArg β (funext fun j => funSplitAt_symm_of_ne z r j.2))
  rw [uavg_congr (fun r => uavg_congr (fun z => hpt r z)),
    uavg_congr (fun r => uavg_mul_const α (β r)), uavg_const_mul (uavg α) β]

theorem abs_uavg_le_one {γ : Type*} [Fintype γ] [Nonempty γ] {F : γ → ℝ} (h : ∀ z, |F z| ≤ 1) :
    |uavg F| ≤ 1 :=
  (abs_uavg_le_uavg_abs F).trans (uavg_le_of_le h)

section CS

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- **The factor of `Π_S` carried by the edges of `S` at the left vertex `i₀`** — the paper's `F`.
It depends on the query functions only through the row pair `v = (f_{i₀}, f'_{i₀})` and the column
pairs. -/
def rowFactor (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (D : Finset (Fin k)) (x : X) (yv : Fin k → Y) (v : BoolCube A × BoolCube A)
    (gg : Fin k → BoolCube B × BoolCube B) : ℝ :=
  ∏ l ∈ D, acPair G P x (yv l) v (gg l)

/-- **The factor of `Π_S` carried by the other left vertices** — the paper's `G`.  It does not see
the row pair at `i₀` at all, which is why it is a function of the *restricted* row tuple. -/
def restFactor (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (S : Finset (Fin k × Fin k × Fin k)) (i₀ : Fin k) (x : X) (yv : Fin k → Y)
    (Vr : {j : Fin k // j ≠ i₀} → BoolCube A × BoolCube A)
    (gg : Fin k → BoolCube B × BoolCube B) : ℝ :=
  ∏ t ∈ S.filter (fun t => ¬ t.1 = i₀),
    acPair G P x (yv t.2.2)
      ((Equiv.funSplitAt i₀ (BoolCube A × BoolCube A)).symm
        (Classical.arbitrary (BoolCube A × BoolCube A), Vr) t.1) (gg t.2.2)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem abs_restFactor (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (S : Finset (Fin k × Fin k × Fin k)) (i₀ : Fin k) (x : X) (yv : Fin k → Y)
    (Vr : {j : Fin k // j ≠ i₀} → BoolCube A × BoolCube A)
    (gg : Fin k → BoolCube B × BoolCube B) :
    |restFactor G P S i₀ x yv Vr gg| = 1 := by
  classical
  unfold restFactor
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun t _ => abs_acPair G P x (yv t.2.2) _ (gg t.2.2)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- **`Π_S = F · G`**: the product over `S` splits into the edges at `i₀` and the rest, and the
first factor is a product over the *columns* `D` of `i₀` alone. -/
theorem prod_S_split (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (S : Finset (Fin k × Fin k × Fin k)) (hS : ∀ t ∈ S, t.1 = t.2.1) (i₀ : Fin k) (x : X)
    (yv : Fin k → Y) (V : Fin k → BoolCube A × BoolCube A)
    (gg : Fin k → BoolCube B × BoolCube B) :
    (∏ t ∈ S, acPair G P x (yv t.2.2) (V t.1) (gg t.2.2))
      = rowFactor G P ((S.filter (fun t => t.1 = i₀)).image (fun t => t.2.2)) x yv (V i₀) gg
        * restFactor G P S i₀ x yv (fun j => V j.val) gg := by
  classical
  have hinj : ∀ t ∈ S.filter (fun t => t.1 = i₀), ∀ t' ∈ S.filter (fun t => t.1 = i₀),
      t.2.2 = t'.2.2 → t = t' := by
    intro t ht t' ht' h
    obtain ⟨htS, ht1⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht'S, ht'1⟩ := Finset.mem_filter.mp ht'
    have h1 : t.1 = t'.1 := by rw [ht1, ht'1]
    exact Prod.ext h1 (Prod.ext (by rw [← hS t htS, ← hS t' ht'S, h1]) h)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun t => t.1 = i₀)
    (fun t => acPair G P x (yv t.2.2) (V t.1) (gg t.2.2))]
  congr 1
  · unfold rowFactor
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  · unfold restFactor
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [funSplitAt_symm_of_ne _ _ (Finset.mem_filter.mp ht).2]

omit [DecidableEq X] [DecidableEq Y] in
omit [DecidableEq X] [DecidableEq Y] in
/-- **The Samorodnitsky–Trevisan Cauchy–Schwarz step, at a fixed question.**  `T_S`'s integrand
squared is at most `sqTerm` at the columns of `i₀`. -/
theorem sq_uavg_prod_le_sqTerm (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    {k d : ℕ} (S : Finset (Fin k × Fin k × Fin k)) (hS : ∀ t ∈ S, t.1 = t.2.1) (i₀ : Fin k)
    (enum : Fin d ↪ Fin k)
    (henum : (S.filter (fun t => t.1 = i₀)).image (fun t => t.2.2) = Finset.univ.map enum)
    (x : X) (yv : Fin k → Y) :
    uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t) ^ 2
      ≤ sqTerm G P x (fun j : Fin d => yv (enum j)) := by
  classical
  -- `Φ` is `E_X F`, `Ψ` is `E of the other rows of G`.
  set Φ : (Fin k → BoolCube B × BoolCube B) → ℝ := fun gg =>
    uavg (fun v : BoolCube A × BoolCube A =>
      rowFactor G P (Finset.univ.map enum) x yv v gg) with hΦ
  set Ψ : (Fin k → BoolCube B × BoolCube B) → ℝ := fun gg =>
    uavg (fun Vr : {j : Fin k // j ≠ i₀} → BoolCube A × BoolCube A =>
      restFactor G P S i₀ x yv Vr gg) with hΨ
  have h1 : uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t)
      = uavg (fun gg => Φ gg * Ψ gg) := by
    rw [uavg_queries_pair]
    refine uavg_congr fun gg => ?_
    have hpt : ∀ V : Fin k → BoolCube A × BoolCube A,
        (∏ t ∈ S, accSign G P x yv (queryPairs k A B (gg, V)) t)
          = rowFactor G P (Finset.univ.map enum) x yv (V i₀) gg
            * restFactor G P S i₀ x yv (fun j => V j.val) gg := by
      intro V
      rw [Finset.prod_congr rfl fun t ht => accSign_queryPairs G P x yv gg V (hS t ht),
        prod_S_split G P S hS i₀ x yv V gg, henum]
    rw [uavg_congr hpt]
    exact uavg_split_off_coord i₀
      (fun v => rowFactor G P (Finset.univ.map enum) x yv v gg)
      (fun Vr => restFactor G P S i₀ x yv Vr gg)
  have h2 : ∀ gg, |Ψ gg| ≤ 1 := fun gg =>
    abs_uavg_le_one fun Vr => le_of_eq (abs_restFactor G P S i₀ x yv Vr gg)
  have h3 : |uavg (fun gg => Φ gg * Ψ gg)| ≤ uavg (fun gg => |Φ gg|) := by
    refine (abs_uavg_le_uavg_abs _).trans (uavg_le_uavg fun gg => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h2 gg)
  have h4 : uavg (fun gg => Φ gg * Ψ gg) ^ 2 ≤ uavg (fun gg => |Φ gg|) ^ 2 := by
    rw [← sq_abs (uavg (fun gg => Φ gg * Ψ gg))]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h5 : uavg (fun gg => |Φ gg|) ^ 2 ≤ uavg (fun gg => Φ gg ^ 2) :=
    (sq_uavg_le _).trans_eq (uavg_congr fun gg => sq_abs (Φ gg))
  have h6 : uavg (fun gg : Fin k → BoolCube B × BoolCube B => Φ gg ^ 2)
      = sqTerm G P x (fun j : Fin d => yv (enum j)) := by
    have hcol : ∀ (gg : Fin k → BoolCube B × BoolCube B) (v : BoolCube A × BoolCube A),
        rowFactor G P (Finset.univ.map enum) x yv v gg
          = ∏ j : Fin d, acPair G P x (yv (enum j)) v (gg (enum j)) := by
      intro gg v
      unfold rowFactor
      rw [Finset.prod_map]
    rw [hΦ]
    rw [uavg_congr (fun gg => congrArg (fun r : ℝ => r ^ 2) (uavg_congr (fun v => hcol gg v)))]
    exact uavg_pi_emb enum (fun u : Fin d → BoolCube B × BoolCube B =>
      uavg (fun v : BoolCube A × BoolCube A =>
        ∏ j : Fin d, acPair G P x (yv (enum j)) v (u j)) ^ 2)
  rw [h1]
  exact (h4.trans h5).trans_eq h6

omit [DecidableEq X] in
/-- **The Samorodnitsky–Trevisan Cauchy–Schwarz step**, averaged over the questions: if every
triple of `S` has equal `U`-side indices and `enum` enumerates the `d` columns `l` with
`(i₀, i₀, l) ∈ S`, then `T_S² ≤ redBip G P d`.  The outer average is against the probability
weight `iterQ`, so Jensen (`sq_weighted_sum_le`) applies. -/
theorem sq_TS_le_redBip (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) {k d : ℕ} (S : Finset (Fin k × Fin k × Fin k))
    (hS : ∀ t ∈ S, t.1 = t.2.1) (i₀ : Fin k) (enum : Fin d ↪ Fin k)
    (henum : (S.filter (fun t => t.1 = i₀)).image (fun t => t.2.2) = Finset.univ.map enum) :
    TS G P S ^ 2 ≤ redBip G P d := by
  classical
  have hw : ∀ p : X × (Fin k → Y), 0 ≤ iterQ G p.1 p.2 := fun p => iterQ_nonneg G p.1 p.2
  have hsum : (∑ p : X × (Fin k → Y), iterQ G p.1 p.2) = 1 := by
    rw [Fintype.sum_prod_type]
    exact sum_iterQ_eq_one G k
  have hjen := sq_weighted_sum_le (fun p : X × (Fin k → Y) => iterQ G p.1 p.2)
    (fun p : X × (Fin k → Y) =>
      uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P p.1 p.2 w t)) hw hsum
  simp only [Fintype.sum_prod_type] at hjen
  have hstep : (∑ x : X, ∑ yv : Fin k → Y, iterQ G x yv *
        uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t) ^ 2)
      ≤ ∑ x : X, ∑ yv : Fin k → Y,
          iterQ G x yv * sqTerm G P x (fun j : Fin d => yv (enum j)) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun yv _ =>
      mul_le_mul_of_nonneg_left
        (sq_uavg_prod_le_sqTerm G P S hS i₀ enum henum x yv) (iterQ_nonneg G x yv)
  have hfin : (∑ x : X, ∑ yv : Fin k → Y,
        iterQ G x yv * sqTerm G P x (fun j : Fin d => yv (enum j)))
      = redBip G P d :=
    Finset.sum_congr rfl fun x _ => sum_iterQ_sqTerm_emb G P enum x
  exact (hjen.trans hstep).trans_eq hfin

end CS

end

end Hardness.HastadKhot
