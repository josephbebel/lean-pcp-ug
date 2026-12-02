import UniqueGames.KhotODonnell.CutInstance

/-!
# Pushing a pair distribution forward onto a vertex set

The Khot–O'Donnell reduction describes its Max-Cut instance by a *sampling procedure* — pick an
outer vertex, two of its edges, and a correlated pair of cube points — not by a matrix.  Turning
that into a `NegProbOp` means pushing the sample weight forward along the map that sends a sample
to the pair of graph vertices it touches.

Writing the resulting matrix out explicitly would be unreadable, and every later proof would have
to reason about which samples collide on the same vertex pair.  Instead we record here the only
two facts any of those proofs needs — total mass and the quadratic form both pull back to plain
sums over the sample space — plus a criterion for the matrix to come out symmetric.  No later
proof of the reduction works with the matrix itself.
-/

namespace UniqueGames.KhotODonnell

noncomputable section

variable {S V : Type*} [Fintype S] [Fintype V] [DecidableEq V]

/-- Collapsing a sum over vertex pairs against a point indicator. -/
lemma sum_sum_ite_pair (p : V × V) (h : V → V → ℝ) :
    ∑ a : V, ∑ b : V, (if p = (a, b) then h a b else 0) = h p.1 p.2 := by
  classical
  obtain ⟨u, v⟩ := p
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb
      simp [Prod.ext_iff, Ne.symm hb]
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Prod.ext_iff, Ne.symm ha]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- The pair weight induced on `V × V` by a weight `μ` on samples and a map `e` sending each
sample to the ordered pair of vertices it touches. -/
def pushforward (μ : S → ℝ) (e : S → V × V) : V → V → ℝ :=
  fun a b => ∑ s : S, if e s = (a, b) then μ s else 0

variable {μ : S → ℝ} {e : S → V × V}

omit [Fintype V] in
lemma pushforward_nonneg (hμ : ∀ s, 0 ≤ μ s) (a b : V) : 0 ≤ pushforward μ e a b :=
  Finset.sum_nonneg fun s _ => by
    split_ifs with h
    · exact hμ s
    · exact le_refl 0

/-- **Total mass is preserved.** -/
lemma sum_sum_pushforward : ∑ a : V, ∑ b : V, pushforward μ e a b = ∑ s : S, μ s := by
  classical
  calc ∑ a : V, ∑ b : V, pushforward μ e a b
      = ∑ a : V, ∑ b : V, ∑ s : S, (if e s = (a, b) then μ s else 0) := rfl
    _ = ∑ a : V, ∑ s : S, ∑ b : V, (if e s = (a, b) then μ s else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s : S, ∑ a : V, ∑ b : V, (if e s = (a, b) then μ s else 0) := Finset.sum_comm
    _ = ∑ s : S, μ s :=
        Finset.sum_congr rfl fun s _ => sum_sum_ite_pair (e s) (fun _ _ => μ s)

/-- **The quadratic form pulls back to a sum over samples.**  This is the identity every later
proof uses in place of the matrix. -/
lemma sum_sum_pushforward_mul (F : V → ℝ) :
    ∑ a : V, ∑ b : V, pushforward μ e a b * F a * F b
      = ∑ s : S, μ s * F (e s).1 * F (e s).2 := by
  classical
  have hpt : ∀ a b : V, pushforward μ e a b * F a * F b
      = ∑ s : S, (if e s = (a, b) then μ s * F a * F b else 0) := by
    intro a b
    rw [pushforward, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  calc ∑ a : V, ∑ b : V, pushforward μ e a b * F a * F b
      = ∑ a : V, ∑ b : V, ∑ s : S, (if e s = (a, b) then μ s * F a * F b else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b
    _ = ∑ a : V, ∑ s : S, ∑ b : V, (if e s = (a, b) then μ s * F a * F b else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s : S, ∑ a : V, ∑ b : V, (if e s = (a, b) then μ s * F a * F b else 0) :=
        Finset.sum_comm
    _ = ∑ s : S, μ s * F (e s).1 * F (e s).2 :=
        Finset.sum_congr rfl fun s _ =>
          sum_sum_ite_pair (e s) (fun a b => μ s * F a * F b)

omit [Fintype V] in
/-- **Symmetry criterion**: a measure-preserving involution of the sample space that swaps the two
endpoints makes the pushforward symmetric. -/
lemma pushforward_comm (σ : S ≃ S) (hμ : ∀ s, μ (σ s) = μ s)
    (he : ∀ s, e (σ s) = ((e s).2, (e s).1)) (a b : V) :
    pushforward μ e a b = pushforward μ e b a := by
  classical
  rw [pushforward, pushforward, ← Equiv.sum_comp σ (fun s => if e s = (b, a) then μ s else 0)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [he s, hμ s]
  have hiff : (e s = (a, b)) ↔ (((e s).2, (e s).1) = (b, a)) := by
    rw [Prod.ext_iff, Prod.ext_iff]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  exact if_congr hiff rfl rfl

end

end UniqueGames.KhotODonnell
