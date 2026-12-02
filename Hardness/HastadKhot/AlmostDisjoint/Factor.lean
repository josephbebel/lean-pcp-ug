import Hardness.HastadKhot.Iterated.Fixing
import Hardness.HastadKhot.AlmostDisjoint.Fourier

/-!
# The fixing and the factorisation `(ts prod)` of Håstad–Khot §3.2

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2.1, the two sentences

> "let us fix the values of `f_i`, `i ≠ k`, `f'_j`, `j ≠ k` and `(W_l, g_l, g'_l)` for `l ≠ k` in
> such a way that the conditional expectation of `Π_S` remains at least `T_S`"

and, *because the triples of `Z₀` pairwise share at most one coordinate*,

> "we can, up to a factor `±1`, write `Π_S` as `Acc(k,k,k) A⁽¹⁾(f_k) A⁽²⁾(f'_k) B⁽¹⁾(g_k, g'_k)`"
> (display `(ts prod)`).

Both steps are carried out here in a form that does not mention `Z₀`: the only combinatorial input
is the hypothesis `hc1`/`hc2`, "a triple of `S` other than `t₀` that shares `t₀`'s first coordinate
shares no other, and one that shares `t₀`'s second coordinate does not share its third".  That is
the condition supplied by `Hardness.HastadKhot.Z0_class_of_ne`. The complete bipartite pattern of
§3.2.2 can share both first and second coordinates, so its analysis (module
`Hardness.HastadKhot.Graph.Fourier`) does not use this factorization.

## Outline

Write `t₀ = (i₀, j₀, l₀) ∈ S`.  The `4k` query functions are split at `i₀` (in the `f`s), `j₀` (in
the `f'`s) and `l₀` (in the `g`s and `g'`s) by `iterAssemble`, and the `k` sets `W_l` are split at
`l₀` by `Equiv.funSplitAt`.  `uavg_iterQueries_split` turns the uniform average over the `4k`-tuple
into "average over the fixed part, then over `(f, f', g, g')`", the latter being exactly `avg4`;
`sum_iterQ_split` (module `Hardness.HastadKhot.Iterated.Fixing`) does the same for the `W_l`.  Then
`exists_fix_weighted` (for the non-uniform `W_l`) and `exists_fix_uavg` (for the uniform query
functions) fix everything but `(W_{l₀}, f_{i₀}, f'_{j₀}, g_{l₀}, g'_{l₀})` without decreasing the
absolute value, and `prod_accSign_factor` is the factorisation `(ts prod)`.

The fixing is `U`-dependent (the `W_l`, `l ≠ l₀`, are drawn from the conditional distribution
given `U`), so the three derived functions are indexed by `U`, and `B⁽¹⁾` is additionally
indexed by `W_{l₀}`; this is the form of the conclusion of `exists_iter_factors`.

`A⁽¹⁾` is even: each of its factors is `Acc(i₀, j, l)` with `j ≠ j₀`, `l ≠ l₀`, and negating
`f` negates both `A(f)` and `h_{i₀jl}`, hence leaves the factor unchanged
(`testProduct_neg_left`); the class of triples sharing *no* coordinate with `t₀` contributes a
constant, which does not involve `f` at all.  Evenness is what makes the derived left table
`A' = A · A⁽¹⁾` folded (`Hardness.HastadKhot.folded_derivedTable`).
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators

noncomputable section

/-! ## Scaling and fixing for uniform averages -/

theorem uavg_const_mul {γ : Type*} [Fintype γ] (c : ℝ) (F : γ → ℝ) :
    uavg (fun z => c * F z) = c * uavg F := by
  unfold uavg
  rw [← Finset.mul_sum]
  ring

/-- A weighted sum of uniform averages is the uniform average of the weighted sum: the step that
moves the average over the *fixed* query functions outside the average over `W_{l₀}`. -/
theorem sum_mul_uavg {γ ι : Type*} [Fintype γ] (s : Finset ι) (c : ι → ℝ) (Φ : ι → γ → ℝ) :
    (∑ i ∈ s, c i * uavg (fun z => Φ i z)) = uavg (fun z => ∑ i ∈ s, c i * Φ i z) := by
  rw [uavg_finset_sum]
  exact Finset.sum_congr rfl fun i _ => (uavg_const_mul (c i) (Φ i)).symm

/-- **"Fix so as not to decrease"**, in the plain one-variable form: some point of a nonempty
finite type carries a value at least as large in absolute value as the uniform average. -/
theorem exists_fix_uavg {γ : Type*} [Fintype γ] [Nonempty γ] (F : γ → ℝ) :
    ∃ a : γ, |uavg F| ≤ |F a| := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image (Finset.univ : Finset γ)
    (fun a => |F a|) Finset.univ_nonempty
  exact ⟨a, (abs_uavg_le_uavg_abs F).trans (uavg_le_of_le fun z => ha z (Finset.mem_univ z))⟩

/-! ## The uniform average over the four surviving query functions is `avg4` -/

section Quad

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The uniform average over a quadruple `(f, f', g, g')` is the nested average `avg4`. -/
theorem uavg_quad (F : BoolCube L → BoolCube L → BoolCube R → BoolCube R → ℝ) :
    uavg (fun q : BoolCube L × BoolCube L × BoolCube R × BoolCube R =>
        F q.1 q.2.1 q.2.2.1 q.2.2.2) = avg4 F := by
  have h1 : uavg (fun q : BoolCube L × BoolCube L × BoolCube R × BoolCube R =>
        F q.1 q.2.1 q.2.2.1 q.2.2.2)
      = uavg (fun f : BoolCube L =>
          uavg (fun q : BoolCube L × BoolCube R × BoolCube R => F f q.1 q.2.1 q.2.2)) :=
    uavg_prod (fun (f : BoolCube L) (q : BoolCube L × BoolCube R × BoolCube R) =>
      F f q.1 q.2.1 q.2.2)
  have h2 : ∀ f : BoolCube L,
      uavg (fun q : BoolCube L × BoolCube R × BoolCube R => F f q.1 q.2.1 q.2.2)
        = uavg (fun f' : BoolCube L =>
            uavg (fun s : BoolCube R × BoolCube R => F f f' s.1 s.2)) := fun f =>
    uavg_prod (fun (f' : BoolCube L) (s : BoolCube R × BoolCube R) => F f f' s.1 s.2)
  have h3 : ∀ (f f' : BoolCube L),
      uavg (fun s : BoolCube R × BoolCube R => F f f' s.1 s.2)
        = uavg (fun g : BoolCube R => uavg (fun g' : BoolCube R => F f f' g g')) := fun f f' =>
    uavg_prod (fun (g g' : BoolCube R) => F f f' g g')
  have h4 : uavg (fun q : BoolCube L × BoolCube L × BoolCube R × BoolCube R =>
        F q.1 q.2.1 q.2.2.1 q.2.2.2)
      = uavg (fun f : BoolCube L => uavg (fun f' : BoolCube L =>
          uavg (fun g : BoolCube R => uavg (fun g' : BoolCube R => F f f' g g')))) := by
    rw [h1]
    exact uavg_congr fun f => by rw [h2 f]; exact uavg_congr fun f' => h3 f f'
  have h5 : uavg (fun f : BoolCube L => uavg (fun f' : BoolCube L =>
        uavg (fun g : BoolCube R => uavg (fun g' : BoolCube R => F f f' g g'))))
      = uavg (fun f' : BoolCube L => uavg (fun f : BoolCube L =>
          uavg (fun g : BoolCube R => uavg (fun g' : BoolCube R => F f f' g g')))) :=
    uavg_comm (fun (f f' : BoolCube L) =>
      uavg (fun g : BoolCube R => uavg (fun g' : BoolCube R => F f f' g g')))
  have h6 : ∀ f f' : BoolCube L,
      uavg (fun g : BoolCube R => uavg (fun g' : BoolCube R => F f f' g g'))
        = uavg (fun g' : BoolCube R => uavg (fun g : BoolCube R => F f f' g g')) := fun f f' =>
    uavg_comm (fun (g g' : BoolCube R) => F f f' g g')
  have h7 : uavg (fun f' : BoolCube L => uavg (fun f : BoolCube L =>
        uavg (fun g : BoolCube R => uavg (fun g' : BoolCube R => F f f' g g'))))
      = uavg (fun f' : BoolCube L => uavg (fun f : BoolCube L =>
          uavg (fun g' : BoolCube R => uavg (fun g : BoolCube R => F f f' g g')))) :=
    uavg_congr fun f' => uavg_congr fun f => h6 f f'
  rw [h4, h5, h7]
  unfold avg4
  simp only [uavg_eq_cube_avg]

end Quad

/-! ## Splitting the `4k` query functions at `(i₀, j₀, l₀, l₀)` -/

section Split

variable {A B : Type*}

/-- The `4k − 4` query functions the fixing step of §3.2 holds fixed: all `f_i` with `i ≠ i₀`, all
`f'_j` with `j ≠ j₀`, and all `(g_l, g'_l)` with `l ≠ l₀`. -/
abbrev IterRest (k : ℕ) (i₀ j₀ l₀ : Fin k) (A B : Type*) : Type _ :=
  ({i : Fin k // i ≠ i₀} → BoolCube A) × ({j : Fin k // j ≠ j₀} → BoolCube A) ×
    ({l : Fin k // l ≠ l₀} → BoolCube B) × ({l : Fin k // l ≠ l₀} → BoolCube B)

/-- Reassemble the `4k` query functions out of the four that stay random and the `4k − 4` that are
fixed. -/
def iterAssemble {k : ℕ} (i₀ j₀ l₀ : Fin k) (f f' : BoolCube A) (g g' : BoolCube B)
    (rest : IterRest k i₀ j₀ l₀ A B) : IterQueries k A B :=
  ((Equiv.funSplitAt i₀ (BoolCube A)).symm (f, rest.1),
    (Equiv.funSplitAt j₀ (BoolCube A)).symm (f', rest.2.1),
    (Equiv.funSplitAt l₀ (BoolCube B)).symm (g, rest.2.2.1),
    (Equiv.funSplitAt l₀ (BoolCube B)).symm (g', rest.2.2.2))

section AssembleSimp

variable {k : ℕ} {i₀ j₀ l₀ : Fin k} {f f' : BoolCube A} {g g' : BoolCube B}
  {rest : IterRest k i₀ j₀ l₀ A B}

theorem iterAssemble_f_self : (iterAssemble i₀ j₀ l₀ f f' g g' rest).1 i₀ = f :=
  funSplitAt_symm_self _ _ _

theorem iterAssemble_f_of_ne {i : Fin k} (h : i ≠ i₀) :
    (iterAssemble i₀ j₀ l₀ f f' g g' rest).1 i = rest.1 ⟨i, h⟩ :=
  funSplitAt_symm_of_ne _ _ h

theorem iterAssemble_f'_self : (iterAssemble i₀ j₀ l₀ f f' g g' rest).2.1 j₀ = f' :=
  funSplitAt_symm_self _ _ _

theorem iterAssemble_f'_of_ne {j : Fin k} (h : j ≠ j₀) :
    (iterAssemble i₀ j₀ l₀ f f' g g' rest).2.1 j = rest.2.1 ⟨j, h⟩ :=
  funSplitAt_symm_of_ne _ _ h

theorem iterAssemble_g_self : (iterAssemble i₀ j₀ l₀ f f' g g' rest).2.2.1 l₀ = g :=
  funSplitAt_symm_self _ _ _

theorem iterAssemble_g_of_ne {l : Fin k} (h : l ≠ l₀) :
    (iterAssemble i₀ j₀ l₀ f f' g g' rest).2.2.1 l = rest.2.2.1 ⟨l, h⟩ :=
  funSplitAt_symm_of_ne _ _ h

theorem iterAssemble_g'_self : (iterAssemble i₀ j₀ l₀ f f' g g' rest).2.2.2 l₀ = g' :=
  funSplitAt_symm_self _ _ _

theorem iterAssemble_g'_of_ne {l : Fin k} (h : l ≠ l₀) :
    (iterAssemble i₀ j₀ l₀ f f' g g' rest).2.2.2 l = rest.2.2.2 ⟨l, h⟩ :=
  funSplitAt_symm_of_ne _ _ h

end AssembleSimp

/-- Regrouping four split pairs: `(α₁×ρ₁)×(α₂×ρ₂)×(α₃×ρ₃)×(α₄×ρ₄) ≃ (α₁×α₂×α₃×α₄)×(ρ₁×ρ₂×ρ₃×ρ₄)`. -/
def prodShuffle4 {α₁ α₂ α₃ α₄ ρ₁ ρ₂ ρ₃ ρ₄ : Type*} :
    (α₁ × ρ₁) × (α₂ × ρ₂) × (α₃ × ρ₃) × (α₄ × ρ₄)
      ≃ (α₁ × α₂ × α₃ × α₄) × (ρ₁ × ρ₂ × ρ₃ × ρ₄) where
  toFun p := ((p.1.1, p.2.1.1, p.2.2.1.1, p.2.2.2.1), (p.1.2, p.2.1.2, p.2.2.1.2, p.2.2.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2.1, q.2.2.1), (q.1.2.2.1, q.2.2.2.1), (q.1.2.2.2, q.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- `iterAssemble` is a bijection: the `4k` query functions are exactly the four random ones
together with the `4k − 4` fixed ones. -/
def iterAssembleEquiv {k : ℕ} (i₀ j₀ l₀ : Fin k) :
    (BoolCube A × BoolCube A × BoolCube B × BoolCube B) × IterRest k i₀ j₀ l₀ A B
      ≃ IterQueries k A B :=
  (((Equiv.funSplitAt i₀ (BoolCube A)).prodCongr
      ((Equiv.funSplitAt j₀ (BoolCube A)).prodCongr
        ((Equiv.funSplitAt l₀ (BoolCube B)).prodCongr
          (Equiv.funSplitAt l₀ (BoolCube B))))).trans prodShuffle4).symm

theorem iterAssembleEquiv_apply {k : ℕ} (i₀ j₀ l₀ : Fin k)
    (p : (BoolCube A × BoolCube A × BoolCube B × BoolCube B) × IterRest k i₀ j₀ l₀ A B) :
    iterAssembleEquiv i₀ j₀ l₀ p
      = iterAssemble i₀ j₀ l₀ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := rfl

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Splitting the uniform average over the `4k` query functions** at `(i₀, j₀, l₀, l₀)`: average
over the `4k − 4` fixed ones on the outside, and over the surviving quadruple `(f, f', g, g')` —
that is, `avg4` — on the inside. -/
theorem uavg_iterQueries_split {k : ℕ} (i₀ j₀ l₀ : Fin k) (Ψ : IterQueries k A B → ℝ) :
    uavg Ψ = uavg (fun rest : IterRest k i₀ j₀ l₀ A B =>
      avg4 (fun f f' g g' => Ψ (iterAssemble i₀ j₀ l₀ f f' g g' rest))) := by
  have h0 : uavg (fun p : (BoolCube A × BoolCube A × BoolCube B × BoolCube B) ×
        IterRest k i₀ j₀ l₀ A B => Ψ (iterAssembleEquiv i₀ j₀ l₀ p)) = uavg Ψ :=
    uavg_equiv (iterAssembleEquiv i₀ j₀ l₀) Ψ
  have h1 : uavg (fun p : (BoolCube A × BoolCube A × BoolCube B × BoolCube B) ×
        IterRest k i₀ j₀ l₀ A B => Ψ (iterAssembleEquiv i₀ j₀ l₀ p))
      = uavg (fun q : BoolCube A × BoolCube A × BoolCube B × BoolCube B =>
          uavg (fun rest : IterRest k i₀ j₀ l₀ A B =>
            Ψ (iterAssemble i₀ j₀ l₀ q.1 q.2.1 q.2.2.1 q.2.2.2 rest))) :=
    uavg_prod (fun (q : BoolCube A × BoolCube A × BoolCube B × BoolCube B)
      (rest : IterRest k i₀ j₀ l₀ A B) =>
        Ψ (iterAssemble i₀ j₀ l₀ q.1 q.2.1 q.2.2.1 q.2.2.2 rest))
  have h2 : uavg (fun q : BoolCube A × BoolCube A × BoolCube B × BoolCube B =>
        uavg (fun rest : IterRest k i₀ j₀ l₀ A B =>
          Ψ (iterAssemble i₀ j₀ l₀ q.1 q.2.1 q.2.2.1 q.2.2.2 rest)))
      = uavg (fun rest : IterRest k i₀ j₀ l₀ A B =>
          uavg (fun q : BoolCube A × BoolCube A × BoolCube B × BoolCube B =>
            Ψ (iterAssemble i₀ j₀ l₀ q.1 q.2.1 q.2.2.1 q.2.2.2 rest))) :=
    uavg_comm (fun (q : BoolCube A × BoolCube A × BoolCube B × BoolCube B)
      (rest : IterRest k i₀ j₀ l₀ A B) =>
        Ψ (iterAssemble i₀ j₀ l₀ q.1 q.2.1 q.2.2.1 q.2.2.2 rest))
  rw [← h0, h1, h2]
  exact uavg_congr fun rest =>
    uavg_quad (fun f f' g g' => Ψ (iterAssemble i₀ j₀ l₀ f f' g g' rest))

end Split

/-! ## Negating `f` leaves `Acc` unchanged, for folded tables -/

section Even

variable {L R : Type*}

/-- Negating `f` negates the third query `h = g · f∘π · (g' ∧ f'∘π)` pointwise. -/
theorem thirdQuery_neg_left (π : R → L) (f f' : BoolCube L) (g g' : BoolCube R) :
    thirdQuery π (BoolCube.neg f) f' g g' = BoolCube.neg (thirdQuery π f f' g g') := by
  funext z
  show Bool.xor (g z) (Bool.xor (BoolCube.neg f (π z)) (g' z && f' (π z)))
      = !(Bool.xor (g z) (Bool.xor (f (π z)) (g' z && f' (π z))))
  rw [BoolCube.neg_apply]
  cases g z <;> cases f (π z) <;> cases (g' z && f' (π z)) <;> rfl

/-- **`Acc` is an even function of `f`**, for folded tables: negating `f` negates both `A(f)` and
the third query `h`, so the `±1` value `B(h)B(g)A(f)(B(g') ∧ A(f'))` is unchanged.

This is why the derived left factor `A⁽¹⁾` of `(ts prod)` — a product of values `Acc(i₀, j, l)` —
is even, and hence why `A' = A · A⁽¹⁾` is folded. -/
theorem testProduct_neg_left (π : R → L) {A : BoolCube L → Bool} {B : BoolCube R → Bool}
    (hA : BoolCube.Folded A) (hB : BoolCube.Folded B) (f f' : BoolCube L) (g g' : BoolCube R) :
    testProduct π A B (BoolCube.neg f) f' g g' = testProduct π A B f f' g g' := by
  unfold testProduct
  rw [thirdQuery_neg_left, BoolCube.folded_signEval_neg hB, BoolCube.folded_signEval_neg hA]
  ring

end Even

/-! ## The four classes of `(ts prod)` -/

section Classes

variable {k : ℕ}

/-- The triples of `S ∖ {t₀}` whose `Acc` depends on `f_{i₀}` and on nothing else that stays
random: those sharing `t₀`'s first coordinate, together with those sharing none of them (whose
`Acc` is a constant, the paper's "up to a factor `±1`"). -/
def cls1 (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k)) :
    Finset (Fin k × Fin k × Fin k) :=
  (S.erase (i₀, j₀, l₀)).filter (fun t => t.1 = i₀ ∨ (t.2.1 ≠ j₀ ∧ t.2.2 ≠ l₀))

/-- The triples of `S ∖ {t₀}` sharing `t₀`'s second coordinate: their `Acc` depends only on
`f'_{j₀}`. -/
def cls2 (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k)) :
    Finset (Fin k × Fin k × Fin k) :=
  ((S.erase (i₀, j₀, l₀)).filter
    (fun t => ¬ (t.1 = i₀ ∨ (t.2.1 ≠ j₀ ∧ t.2.2 ≠ l₀)))).filter (fun t => t.2.1 = j₀)

/-- The triples of `S ∖ {t₀}` sharing `t₀`'s third coordinate: their `Acc` depends only on
`(W_{l₀}, g_{l₀}, g'_{l₀})`. -/
def cls3 (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k)) :
    Finset (Fin k × Fin k × Fin k) :=
  ((S.erase (i₀, j₀, l₀)).filter
    (fun t => ¬ (t.1 = i₀ ∨ (t.2.1 ≠ j₀ ∧ t.2.2 ≠ l₀)))).filter (fun t => ¬ (t.2.1 = j₀))

variable {i₀ j₀ l₀ : Fin k} {S : Finset (Fin k × Fin k × Fin k)}
  {t : Fin k × Fin k × Fin k}

theorem mem_cls1 (h : t ∈ cls1 i₀ j₀ l₀ S) :
    t ∈ S ∧ t ≠ (i₀, j₀, l₀) ∧ (t.1 = i₀ ∨ (t.2.1 ≠ j₀ ∧ t.2.2 ≠ l₀)) := by
  rw [cls1, Finset.mem_filter, Finset.mem_erase] at h
  exact ⟨h.1.2, h.1.1, h.2⟩

theorem mem_cls2 (h : t ∈ cls2 i₀ j₀ l₀ S) :
    t ∈ S ∧ t ≠ (i₀, j₀, l₀) ∧ t.1 ≠ i₀ ∧ t.2.1 = j₀ := by
  rw [cls2, Finset.mem_filter, Finset.mem_filter, Finset.mem_erase] at h
  refine ⟨h.1.1.2, h.1.1.1, ?_, h.2⟩
  intro hi
  exact h.1.2 (Or.inl hi)

theorem mem_cls3 (h : t ∈ cls3 i₀ j₀ l₀ S) :
    t ∈ S ∧ t ≠ (i₀, j₀, l₀) ∧ t.1 ≠ i₀ ∧ t.2.1 ≠ j₀ ∧ t.2.2 = l₀ := by
  rw [cls3, Finset.mem_filter, Finset.mem_filter, Finset.mem_erase] at h
  refine ⟨h.1.1.2, h.1.1.1, ?_, h.2, ?_⟩
  · intro hi
    exact h.1.2 (Or.inl hi)
  · by_contra hl
    exact h.1.2 (Or.inr ⟨h.2, hl⟩)

/-- **The four classes exhaust `S ∖ {t₀}`.**  A product over `S` splits as the `t₀` factor times
the three class products. -/
theorem prod_split_cls {M : Type*} [CommMonoid M] (F : Fin k × Fin k × Fin k → M)
    (ht₀ : (i₀, j₀, l₀) ∈ S) :
    (∏ t ∈ S, F t)
      = F (i₀, j₀, l₀) * ((∏ t ∈ cls1 i₀ j₀ l₀ S, F t) *
          ((∏ t ∈ cls2 i₀ j₀ l₀ S, F t) * ∏ t ∈ cls3 i₀ j₀ l₀ S, F t)) := by
  unfold cls1 cls2 cls3
  rw [← Finset.mul_prod_erase S F ht₀]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not (S.erase (i₀, j₀, l₀))
    (fun t => t.1 = i₀ ∨ (t.2.1 ≠ j₀ ∧ t.2.2 ≠ l₀)) F]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not
    ((S.erase (i₀, j₀, l₀)).filter (fun t => ¬ (t.1 = i₀ ∨ (t.2.1 ≠ j₀ ∧ t.2.2 ≠ l₀))))
    (fun t => t.2.1 = j₀) F]

end Classes

/-! ## The factorisation `(ts prod)` -/

section Factor

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- `accSign` reads the `4k`-tuple only at the three coordinates of the triple, and the `k` sets
only at the third. -/
theorem accSign_congr (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (x : X) {yv yv' : Fin k → Y} {w w' : IterQueries k A B} {t : Fin k × Fin k × Fin k}
    (hy : yv t.2.2 = yv' t.2.2) (h1 : w.1 t.1 = w'.1 t.1) (h2 : w.2.1 t.2.1 = w'.2.1 t.2.1)
    (h3 : w.2.2.1 t.2.2 = w'.2.2.1 t.2.2) (h4 : w.2.2.2 t.2.2 = w'.2.2.2 t.2.2) :
    accSign G P x yv w t = accSign G P x yv' w' t := by
  unfold accSign
  rw [hy, h1, h2, h3, h4]

variable (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)

/-- The derived left factor `A⁽¹⁾` of `(ts prod)`: the product of the `Acc` values at the triples
that share `t₀`'s first coordinate, and at those that share none of `t₀`'s coordinates. -/
def factorA1 {k : ℕ} (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k)) (x : X) (y₀ : Y)
    (r : {l : Fin k // l ≠ l₀} → Y) (rest : IterRest k i₀ j₀ l₀ A B) (f : BoolCube A) : ℝ :=
  ∏ t ∈ cls1 i₀ j₀ l₀ S, accSign G P x ((Equiv.funSplitAt l₀ Y).symm (y₀, r))
    (iterAssemble i₀ j₀ l₀ f default default default rest) t

/-- The derived factor `A⁽²⁾` of `(ts prod)`: the triples sharing `t₀`'s second coordinate. -/
def factorA2 {k : ℕ} (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k)) (x : X) (y₀ : Y)
    (r : {l : Fin k // l ≠ l₀} → Y) (rest : IterRest k i₀ j₀ l₀ A B) (f' : BoolCube A) : ℝ :=
  ∏ t ∈ cls2 i₀ j₀ l₀ S, accSign G P x ((Equiv.funSplitAt l₀ Y).symm (y₀, r))
    (iterAssemble i₀ j₀ l₀ default f' default default rest) t

/-- The derived factor `B⁽¹⁾` of `(ts prod)`: the triples sharing `t₀`'s third coordinate.  It
depends on `W_{l₀}` as well as on `(g_{l₀}, g'_{l₀})`. -/
def factorB1 {k : ℕ} (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k)) (x : X)
    (r : {l : Fin k // l ≠ l₀} → Y) (rest : IterRest k i₀ j₀ l₀ A B) (y : Y)
    (g g' : BoolCube B) : ℝ :=
  ∏ t ∈ cls3 i₀ j₀ l₀ S, accSign G P x ((Equiv.funSplitAt l₀ Y).symm (y, r))
    (iterAssemble i₀ j₀ l₀ default default g g' rest) t

variable {G P}

/-- Each of the three derived factors is a product of `±1` values, so has absolute value `1`. -/
theorem abs_factorA1 {k : ℕ} (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k)) (x : X)
    (y₀ : Y) (r : {l : Fin k // l ≠ l₀} → Y) (rest : IterRest k i₀ j₀ l₀ A B)
    (f : BoolCube A) : |factorA1 G P i₀ j₀ l₀ S x y₀ r rest f| = 1 := by
  unfold factorA1
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun t _ => abs_accSign G P x _ _ t

theorem abs_factorA2 {k : ℕ} (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k)) (x : X)
    (y₀ : Y) (r : {l : Fin k // l ≠ l₀} → Y) (rest : IterRest k i₀ j₀ l₀ A B)
    (f' : BoolCube A) : |factorA2 G P i₀ j₀ l₀ S x y₀ r rest f'| = 1 := by
  unfold factorA2
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun t _ => abs_accSign G P x _ _ t

theorem abs_factorB1 {k : ℕ} (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k)) (x : X)
    (r : {l : Fin k // l ≠ l₀} → Y) (rest : IterRest k i₀ j₀ l₀ A B) (y : Y)
    (g g' : BoolCube B) : |factorB1 G P i₀ j₀ l₀ S x r rest y g g'| = 1 := by
  unfold factorB1
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun t _ => abs_accSign G P x _ _ t

/-- **`A⁽¹⁾` is even.**  Each factor is `Acc(i₀, j, l)` with `j ≠ j₀` and `l ≠ l₀`, and negating
`f` leaves it unchanged (`testProduct_neg_left`); the factors coming from triples that share none
of `t₀`'s coordinates do not involve `f` at all. -/
theorem factorA1_neg {k : ℕ} (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k))
    (hleft : ∀ x, BoolCube.Folded (P.left x)) (hright : ∀ y, BoolCube.Folded (P.right y))
    (x : X) (y₀ : Y) (r : {l : Fin k // l ≠ l₀} → Y) (rest : IterRest k i₀ j₀ l₀ A B)
    (f : BoolCube A) :
    factorA1 G P i₀ j₀ l₀ S x y₀ r rest (BoolCube.neg f)
      = factorA1 G P i₀ j₀ l₀ S x y₀ r rest f := by
  unfold factorA1
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases hi : t.1 = i₀
  · -- the factor involves `f`, at the first coordinate; all its other arguments are
    -- fixed, and `Acc` is even in `f` for folded tables
    have e1 : (iterAssemble i₀ j₀ l₀ (BoolCube.neg f) (default : BoolCube A)
        (default : BoolCube B) (default : BoolCube B) rest).1 t.1 = BoolCube.neg f := by
      rw [hi]; exact iterAssemble_f_self
    have e2 : (iterAssemble i₀ j₀ l₀ f (default : BoolCube A)
        (default : BoolCube B) (default : BoolCube B) rest).1 t.1 = f := by
      rw [hi]; exact iterAssemble_f_self
    unfold accSign
    rw [e1, e2]
    exact testProduct_neg_left _ (hleft x) (hright _) _ _ _ _
  · -- the factor does not involve `f` at all
    refine accSign_congr G P x rfl ?_ rfl rfl rfl
    rw [iterAssemble_f_of_ne hi, iterAssemble_f_of_ne hi]

/-- **Display `(ts prod)`.**  With `t₀ = (i₀, j₀, l₀) ∈ S` and everything but
`(W_{l₀}, f_{i₀}, f'_{j₀}, g_{l₀}, g'_{l₀})` fixed, the product `Π_S` factors as
`Acc(t₀) · A⁽¹⁾(f) · A⁽²⁾(f') · B⁽¹⁾(W_{l₀}, g, g')`.

The two hypotheses are the almost-disjointness of `S`: a triple other than `t₀` sharing `t₀`'s
first coordinate shares no other (`hc1`), and one sharing `t₀`'s second coordinate does not share
its third (`hc2`).  For `S ⊆ Z₀` both are `Hardness.HastadKhot.Z0_class_of_ne`. -/
theorem prod_accSign_factor {k : ℕ} (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k))
    (ht₀ : (i₀, j₀, l₀) ∈ S)
    (hc1 : ∀ t ∈ S, t ≠ (i₀, j₀, l₀) → t.1 = i₀ → t.2.1 ≠ j₀ ∧ t.2.2 ≠ l₀)
    (hc2 : ∀ t ∈ S, t ≠ (i₀, j₀, l₀) → t.2.1 = j₀ → t.2.2 ≠ l₀)
    (x : X) (y₀ y : Y) (r : {l : Fin k // l ≠ l₀} → Y) (rest : IterRest k i₀ j₀ l₀ A B)
    (f f' : BoolCube A) (g g' : BoolCube B) :
    (∏ t ∈ S, accSign G P x ((Equiv.funSplitAt l₀ Y).symm (y, r))
        (iterAssemble i₀ j₀ l₀ f f' g g' rest) t)
      = testProduct (G.proj x y) (P.left x) (P.right y) f f' g g'
        * factorA1 G P i₀ j₀ l₀ S x y₀ r rest f
        * factorA2 G P i₀ j₀ l₀ S x y₀ r rest f'
        * factorB1 G P i₀ j₀ l₀ S x r rest y g g' := by
  classical
  rw [prod_split_cls _ ht₀]
  have hzero : accSign G P x ((Equiv.funSplitAt l₀ Y).symm (y, r))
      (iterAssemble i₀ j₀ l₀ f f' g g' rest) (i₀, j₀, l₀)
      = testProduct (G.proj x y) (P.left x) (P.right y) f f' g g' := by
    unfold accSign
    rw [show ((i₀, j₀, l₀) : Fin k × Fin k × Fin k).2.2 = l₀ from rfl,
      funSplitAt_symm_self, iterAssemble_f_self, iterAssemble_f'_self,
      iterAssemble_g_self, iterAssemble_g'_self]
  have h1 : (∏ t ∈ cls1 i₀ j₀ l₀ S, accSign G P x ((Equiv.funSplitAt l₀ Y).symm (y, r))
        (iterAssemble i₀ j₀ l₀ f f' g g' rest) t)
      = factorA1 G P i₀ j₀ l₀ S x y₀ r rest f := by
    unfold factorA1
    refine Finset.prod_congr rfl fun t ht => ?_
    obtain ⟨htS, htne, hcase⟩ := mem_cls1 ht
    have hjl : t.2.1 ≠ j₀ ∧ t.2.2 ≠ l₀ := by
      rcases hcase with hi | h
      · exact hc1 t htS htne hi
      · exact h
    refine accSign_congr G P x ?_ ?_ ?_ ?_ ?_
    · rw [funSplitAt_symm_of_ne (i₀ := l₀) y r hjl.2,
        funSplitAt_symm_of_ne (i₀ := l₀) y₀ r hjl.2]
    · by_cases hi : t.1 = i₀
      · rw [hi, iterAssemble_f_self, iterAssemble_f_self]
      · rw [iterAssemble_f_of_ne hi, iterAssemble_f_of_ne hi]
    · rw [iterAssemble_f'_of_ne hjl.1, iterAssemble_f'_of_ne hjl.1]
    · rw [iterAssemble_g_of_ne hjl.2, iterAssemble_g_of_ne hjl.2]
    · rw [iterAssemble_g'_of_ne hjl.2, iterAssemble_g'_of_ne hjl.2]
  have h2 : (∏ t ∈ cls2 i₀ j₀ l₀ S, accSign G P x ((Equiv.funSplitAt l₀ Y).symm (y, r))
        (iterAssemble i₀ j₀ l₀ f f' g g' rest) t)
      = factorA2 G P i₀ j₀ l₀ S x y₀ r rest f' := by
    unfold factorA2
    refine Finset.prod_congr rfl fun t ht => ?_
    obtain ⟨htS, htne, hi, hj⟩ := mem_cls2 ht
    have hl : t.2.2 ≠ l₀ := hc2 t htS htne hj
    refine accSign_congr G P x ?_ ?_ ?_ ?_ ?_
    · rw [funSplitAt_symm_of_ne (i₀ := l₀) y r hl, funSplitAt_symm_of_ne (i₀ := l₀) y₀ r hl]
    · rw [iterAssemble_f_of_ne hi, iterAssemble_f_of_ne hi]
    · rw [hj, iterAssemble_f'_self, iterAssemble_f'_self]
    · rw [iterAssemble_g_of_ne hl, iterAssemble_g_of_ne hl]
    · rw [iterAssemble_g'_of_ne hl, iterAssemble_g'_of_ne hl]
  have h3 : (∏ t ∈ cls3 i₀ j₀ l₀ S, accSign G P x ((Equiv.funSplitAt l₀ Y).symm (y, r))
        (iterAssemble i₀ j₀ l₀ f f' g g' rest) t)
      = factorB1 G P i₀ j₀ l₀ S x r rest y g g' := by
    unfold factorB1
    refine Finset.prod_congr rfl fun t ht => ?_
    obtain ⟨-, -, hi, hj, hl⟩ := mem_cls3 ht
    refine accSign_congr G P x rfl ?_ ?_ ?_ ?_
    · rw [iterAssemble_f_of_ne hi, iterAssemble_f_of_ne hi]
    · rw [iterAssemble_f'_of_ne hj, iterAssemble_f'_of_ne hj]
    · rw [hl, iterAssemble_g_self, iterAssemble_g_self]
    · rw [hl, iterAssemble_g'_self, iterAssemble_g'_self]
  rw [hzero, h1, h2, h3]
  ring

end Factor

/-! ## The fixing, and the statement `(ts prod)` in the form the Fourier chain uses -/

section Assembly

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- The conditional expectation of `Π_S` given `U = x` and `W_{l₀} = y`, once the fixed data
`(r, rest)` — the sets `W_l` and the query functions with `l ≠ l₀`, `i ≠ i₀`, `j ≠ j₀` — have been
chosen: the paper's `E_{f,f',g,g'}[Acc(t₀) A⁽¹⁾(f) A⁽²⁾(f') B⁽¹⁾(g,g')]`. -/
def fixedBias (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (i₀ j₀ l₀ : Fin k) (S : Finset (Fin k × Fin k × Fin k)) (x : X) (y₀ : Y)
    (r : {l : Fin k // l ≠ l₀} → Y) (rest : IterRest k i₀ j₀ l₀ A B) (y : Y) : ℝ :=
  avg4 (fun f f' g g' => testProduct (G.proj x y) (P.left x) (P.right y) f f' g g'
    * factorA1 G P i₀ j₀ l₀ S x y₀ r rest f
    * factorA2 G P i₀ j₀ l₀ S x y₀ r rest f'
    * factorB1 G P i₀ j₀ l₀ S x r rest y g g')

variable [Nonempty Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- **The fixing step of Håstad–Khot §3.2.1, at one question `U = x` of `P₂`.**

"Let us fix the values of `f_i`, `i ≠ k`, `f'_j`, `j ≠ k` and `(W_l, g_l, g'_l)` for `l ≠ k` in such
a way that the conditional expectation of `Π_S` remains at least `T_S`", followed by the
factorisation `(ts prod)`.  Both the `W_l` (drawn from the conditional distribution given `U`, so
`exists_fix_weighted` is what applies) and the query functions (uniform, `exists_fix_uavg`) are
fixed here; the resulting three factors are functions of `x`, which is why the conclusion of
`exists_iter_factors` is a `U`-indexed family. -/
theorem exists_iter_factors_at (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (hleft : ∀ x, BoolCube.Folded (P.left x)) (hright : ∀ y, BoolCube.Folded (P.right y))
    {k : ℕ} (S : Finset (Fin k × Fin k × Fin k)) (i₀ j₀ l₀ : Fin k)
    (ht₀ : (i₀, j₀, l₀) ∈ S)
    (hc1 : ∀ t ∈ S, t ≠ (i₀, j₀, l₀) → t.1 = i₀ → t.2.1 ≠ j₀ ∧ t.2.2 ≠ l₀)
    (hc2 : ∀ t ∈ S, t ≠ (i₀, j₀, l₀) → t.2.1 = j₀ → t.2.2 ≠ l₀)
    (x : X) :
    ∃ (a1 a2 : BoolCube A → ℝ) (b1 : Y → BoolCube B → BoolCube B → ℝ),
      (∀ f, |a1 f| = 1) ∧ (∀ f, a1 (BoolCube.neg f) = a1 f) ∧ (∀ f', |a2 f'| = 1) ∧
      (∀ y g g', |b1 y g g'| = 1) ∧
      |∑ yv : Fin k → Y, iterQ G x yv *
          uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t)|
        ≤ ∑ y : Y, (G.q.p (x, y) : ℝ) *
            |avg4 (fun f f' g g' =>
              testProduct (G.proj x y) (P.left x) (P.right y) f f' g g'
                * a1 f * a2 f' * b1 y g g')| := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  by_cases hx : qMargin G x = 0
  · -- `U = x` has probability `0`: both sides vanish
    refine ⟨fun _ => 1, fun _ => 1, fun _ _ _ => 1, fun _ => abs_one, fun _ => rfl,
      fun _ => abs_one, fun _ _ _ => abs_one, ?_⟩
    have hzero : ∀ yv : Fin k → Y, iterQ G x yv *
        uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t) = 0 := by
      intro yv
      unfold iterQ
      rw [hx]
      ring
    rw [Finset.sum_congr rfl fun yv _ => hzero yv, Finset.sum_const_zero, abs_zero]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (G.q.p (x, y)).coe_nonneg (abs_nonneg _)
  · -- the factorisation `(ts prod)`, at every value of the data that stays random
    have key : ∀ (y : Y) (r : {l : Fin k // l ≠ l₀} → Y),
        uavg (fun w : IterQueries k A B =>
            ∏ t ∈ S, accSign G P x ((Equiv.funSplitAt l₀ Y).symm (y, r)) w t)
          = uavg (fun rest : IterRest k i₀ j₀ l₀ A B =>
              fixedBias G P i₀ j₀ l₀ S x y₀ r rest y) := by
      intro y r
      rw [uavg_iterQueries_split i₀ j₀ l₀]
      exact uavg_congr fun rest => avg4_congr fun f f' g g' =>
        prod_accSign_factor i₀ j₀ l₀ S ht₀ hc1 hc2 x y₀ y r rest f f' g g'
    -- the tower property for `iterQ`, with the fixed query functions moved outside
    have hsplit : (∑ yv : Fin k → Y, iterQ G x yv *
          uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t))
        = qMargin G x * ∑ r : {l : Fin k // l ≠ l₀} → Y, restW G l₀ x r *
            uavg (fun rest : IterRest k i₀ j₀ l₀ A B =>
              ∑ y : Y, condW G x y * fixedBias G P i₀ j₀ l₀ S x y₀ r rest y) := by
      rw [sum_iterQ_split G l₀ x
        (fun yv => uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t))]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      rw [← sum_mul_uavg]
      exact Finset.sum_congr rfl fun y _ => by rw [key y r]
    -- fix the `W_l`, `l ≠ l₀` (weighted), then the query functions (uniform)
    obtain ⟨r₀, hr₀⟩ := exists_fix_weighted (restW G l₀ x) (fun r => restW_nonneg G l₀ x r)
      (sum_restW G l₀ hx)
      (fun r => uavg (fun rest : IterRest k i₀ j₀ l₀ A B =>
        ∑ y : Y, condW G x y * fixedBias G P i₀ j₀ l₀ S x y₀ r rest y))
    obtain ⟨rest₀, hrest₀⟩ := exists_fix_uavg (fun rest : IterRest k i₀ j₀ l₀ A B =>
      ∑ y : Y, condW G x y * fixedBias G P i₀ j₀ l₀ S x y₀ r₀ rest y)
    refine ⟨factorA1 G P i₀ j₀ l₀ S x y₀ r₀ rest₀, factorA2 G P i₀ j₀ l₀ S x y₀ r₀ rest₀,
      factorB1 G P i₀ j₀ l₀ S x r₀ rest₀,
      fun f => abs_factorA1 i₀ j₀ l₀ S x y₀ r₀ rest₀ f,
      fun f => factorA1_neg i₀ j₀ l₀ S hleft hright x y₀ r₀ rest₀ f,
      fun f' => abs_factorA2 i₀ j₀ l₀ S x y₀ r₀ rest₀ f',
      fun y g g' => abs_factorB1 i₀ j₀ l₀ S x r₀ rest₀ y g g', ?_⟩
    have hfix : |∑ r : {l : Fin k // l ≠ l₀} → Y, restW G l₀ x r *
          uavg (fun rest : IterRest k i₀ j₀ l₀ A B =>
            ∑ y : Y, condW G x y * fixedBias G P i₀ j₀ l₀ S x y₀ r rest y)|
        ≤ |∑ y : Y, condW G x y * fixedBias G P i₀ j₀ l₀ S x y₀ r₀ rest₀ y| :=
      hr₀.trans hrest₀
    have htri : |∑ y : Y, condW G x y * fixedBias G P i₀ j₀ l₀ S x y₀ r₀ rest₀ y|
        ≤ ∑ y : Y, condW G x y * |fixedBias G P i₀ j₀ l₀ S x y₀ r₀ rest₀ y| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun y _ => by
        rw [abs_mul, abs_of_nonneg (condW_nonneg G x y)]
    have hq : ∀ y : Y, qMargin G x * condW G x y = (G.q.p (x, y) : ℝ) := by
      intro y
      unfold condW
      field_simp
    rw [hsplit, abs_mul, abs_of_nonneg (qMargin_nonneg G x)]
    calc qMargin G x * |∑ r : {l : Fin k // l ≠ l₀} → Y, restW G l₀ x r *
            uavg (fun rest : IterRest k i₀ j₀ l₀ A B =>
              ∑ y : Y, condW G x y * fixedBias G P i₀ j₀ l₀ S x y₀ r rest y)|
        ≤ qMargin G x * (∑ y : Y, condW G x y *
            |fixedBias G P i₀ j₀ l₀ S x y₀ r₀ rest₀ y|) :=
          mul_le_mul_of_nonneg_left (hfix.trans htri) (qMargin_nonneg G x)
      _ = ∑ y : Y, (G.q.p (x, y) : ℝ) * |fixedBias G P i₀ j₀ l₀ S x y₀ r₀ rest₀ y| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, hq y]

omit [DecidableEq X] [DecidableEq Y] in
/-- **The fixing and the factorisation `(ts prod)` of Håstad–Khot §3.2.1.**

For a triple `t₀ = (i₀, j₀, l₀) ∈ S` such that the other triples of `S` share at most one
coordinate with it (`hc1`, `hc2`; for `S ⊆ Z₀` this is `Hardness.HastadKhot.Z0_class_of_ne`),
there are `±1`-valued derived functions `A⁽¹⁾_U`, `A⁽²⁾_U` on the left cube and `B⁽¹⁾_{U,W}` on the
pair of right cubes, with `A⁽¹⁾` even, such that

`|T_S| ≤ E_{U,W} |E_{f,f',g,g'}[Acc(t₀) · A⁽¹⁾(f) · A⁽²⁾(f') · B⁽¹⁾(g,g')]|`.

The families are indexed by `U` because the fixing is: the `W_l`, `l ≠ l₀`, are drawn from the
conditional distribution given `U`.  `B⁽¹⁾` is additionally indexed by `W_{l₀}`, which is the
question the surviving basic test is run at. -/
theorem exists_iter_factors (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (hleft : ∀ x, BoolCube.Folded (P.left x)) (hright : ∀ y, BoolCube.Folded (P.right y))
    {k : ℕ} (S : Finset (Fin k × Fin k × Fin k)) (i₀ j₀ l₀ : Fin k)
    (ht₀ : (i₀, j₀, l₀) ∈ S)
    (hc1 : ∀ t ∈ S, t ≠ (i₀, j₀, l₀) → t.1 = i₀ → t.2.1 ≠ j₀ ∧ t.2.2 ≠ l₀)
    (hc2 : ∀ t ∈ S, t ≠ (i₀, j₀, l₀) → t.2.1 = j₀ → t.2.2 ≠ l₀) :
    ∃ (A1 A2 : X → BoolCube A → ℝ) (B1 : X → Y → BoolCube B → BoolCube B → ℝ),
      (∀ x f, A1 x f = 1 ∨ A1 x f = -1) ∧
      (∀ x f, A1 x (BoolCube.neg f) = A1 x f) ∧
      (∀ x f', |A2 x f'| ≤ 1) ∧
      (∀ x y g g', |B1 x y g g'| ≤ 1) ∧
      |TS G P S| ≤ ∑ xy : X × Y, (G.q.p xy : ℝ) *
        |avg4 (fun f f' g g' =>
          testProduct (G.proj xy.1 xy.2) (P.left xy.1) (P.right xy.2) f f' g g'
            * A1 xy.1 f * A2 xy.1 f' * B1 xy.1 xy.2 g g')| := by
  classical
  choose A1 A2 B1 hA1 hA1even hA2 hB1 hbound using
    fun x => exists_iter_factors_at G P hleft hright S i₀ j₀ l₀ ht₀ hc1 hc2 x
  refine ⟨A1, A2, B1, fun x f => (abs_eq zero_le_one).mp (hA1 x f), hA1even,
    fun x f' => le_of_eq (hA2 x f'), fun x y g g' => le_of_eq (hB1 x y g g'), ?_⟩
  calc |TS G P S|
      ≤ ∑ x : X, |∑ yv : Fin k → Y, iterQ G x yv *
          uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, ∑ y : Y, (G.q.p (x, y) : ℝ) *
          |avg4 (fun f f' g g' =>
            testProduct (G.proj x y) (P.left x) (P.right y) f f' g g'
              * A1 x f * A2 x f' * B1 x y g g')| :=
        Finset.sum_le_sum fun x _ => hbound x
    _ = ∑ xy : X × Y, (G.q.p xy : ℝ) *
          |avg4 (fun f f' g g' =>
            testProduct (G.proj xy.1 xy.2) (P.left xy.1) (P.right xy.2) f f' g g'
              * A1 xy.1 f * A2 xy.1 f' * B1 xy.1 xy.2 g g')| :=
        (Fintype.sum_prod_type (fun xy : X × Y => (G.q.p xy : ℝ) *
          |avg4 (fun f f' g g' =>
            testProduct (G.proj xy.1 xy.2) (P.left xy.1) (P.right xy.2) f f' g g'
              * A1 xy.1 f * A2 xy.1 f' * B1 xy.1 xy.2 g g')|)).symm

end Assembly

end

end Hardness.HastadKhot
