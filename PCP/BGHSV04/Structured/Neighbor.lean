import PCP.BGHSV04.Structured.Embedding

/-!
# Affine neighbor maps on the binary block embedding (§6.2)

The map `Γ̃_{i,1}` of §6.2 of *Robust PCPs of Proximity* adds a basis vector to one coordinate of
`z ∈ F^m`. Under the binary block embedding `structuredBinaryBlockEmbedding` of
`𝔽₂^{m·h}` into `F^m`, this is a single-bit toggle of the binary string
(`structuredNeighborOne_structuredBinaryBlockEmbedding`). The file states only this local
identity; it does not involve circuits, routing, or assignments.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- Flip bit `u` of block `t` of a binary string of length `m * h`. -/
def structuredBitToggle
    {m h : ℕ} (t : Fin m) (u : Fin h) (v : Fin (m * h) → ZMod 2) :
    Fin (m * h) → ZMod 2 :=
  Function.update v (finProdFinEquiv (t, u))
    (v (finProdFinEquiv (t, u)) + 1)

/-- The neighbor map `Γ̃`: add the `u`-th basis vector `b u` to the `t`-th coordinate of
`z ∈ F^m`. -/
def structuredNeighborOne
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (t : Fin m) (u : Fin h) (z : Fin m → F) : Fin m → F :=
  Function.update z t (z t + b ⟨u.1, Nat.lt_of_lt_of_le u.2 hh⟩)

/-- `structuredBitToggle` indexed by a natural number `i`, read as block `(i / h) % m` and bit
`i % h`. -/
def structuredBitToggleAt
    {m h : ℕ} (hm : 0 < m) (hh : 0 < h) (i : ℕ)
    (v : Fin (m * h) → ZMod 2) : Fin (m * h) → ZMod 2 :=
  structuredBitToggle
    ⟨(i / h) % m, Nat.mod_lt _ hm⟩ ⟨i % h, Nat.mod_lt _ hh⟩ v

/-- `structuredNeighborOne` indexed by a natural number `i`, read as coordinate `(i / h) % m` and
basis vector `i % h`. -/
def structuredNeighborOneAt
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (hm : 0 < m) (hhh : 0 < h) (i : ℕ) (z : Fin m → F) : Fin m → F :=
  structuredNeighborOne b hhf
    ⟨(i / h) % m, Nat.mod_lt _ hm⟩ ⟨i % h, Nat.mod_lt _ hhh⟩ z

theorem repr_structuredBinaryBlockEmbedding_apply_of_not_basis
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (v : Fin (m * h) → ZMod 2) (i : Fin m) (j : Fin f)
    (hj : ∀ k : Fin h,
      (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f) ≠ j) :
    b.repr (structuredBinaryBlockEmbedding b hh v i) j = 0 := by
  classical
  simp only [structuredBinaryBlockEmbedding, map_sum, map_smul,
    Module.Basis.repr_self, Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro k hk
  simp [hj k]

theorem repr_structuredBinaryBlockEmbedding_apply_toggle_of_ne
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (t i : Fin m) (u k : Fin h) (v : Fin (m * h) → ZMod 2)
    (hidx : finProdFinEquiv (i, k) ≠ finProdFinEquiv (t, u)) :
    b.repr (structuredBinaryBlockEmbedding b hh (structuredBitToggle t u v) i)
        ⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ = v (finProdFinEquiv (i, k)) := by
  rw [repr_structuredBinaryBlockEmbedding_apply]
  simp [structuredBitToggle, hidx]

theorem repr_structuredBinaryBlockEmbedding_apply_toggle_at
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (t : Fin m) (u : Fin h) (v : Fin (m * h) → ZMod 2) :
    b.repr (structuredBinaryBlockEmbedding b hh (structuredBitToggle t u v) t)
        ⟨u.1, Nat.lt_of_lt_of_le u.2 hh⟩ =
      v (finProdFinEquiv (t, u)) + 1 := by
  rw [repr_structuredBinaryBlockEmbedding_apply]
  simp [structuredBitToggle]

/-- Adding `b u` to coordinate `t` of an embedded binary string is the same as embedding the
string with bit `u` of block `t` flipped. -/
theorem structuredNeighborOne_structuredBinaryBlockEmbedding
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (t : Fin m) (u : Fin h) (v : Fin (m * h) → ZMod 2) :
    structuredNeighborOne b hh t u (structuredBinaryBlockEmbedding b hh v) =
      structuredBinaryBlockEmbedding b hh (structuredBitToggle t u v) := by
  classical
  funext q
  by_cases hq : q = t
  · subst q
    apply b.repr.injective
    ext j
    simp only [structuredNeighborOne, Function.update_self, map_add,
      Module.Basis.repr_self, Finsupp.add_apply]
    let eu : Fin f := ⟨u.1, Nat.lt_of_lt_of_le u.2 hh⟩
    by_cases hj : j = eu
    · subst j
      change ((b.repr (structuredBinaryBlockEmbedding b hh v t) +
        ((Finsupp.single eu (1 : ZMod 2)) : Fin f →₀ ZMod 2)) eu) =
        b.repr (structuredBinaryBlockEmbedding b hh (structuredBitToggle t u v) t) eu
      calc
        ((b.repr (structuredBinaryBlockEmbedding b hh v t) +
          ((Finsupp.single eu (1 : ZMod 2)) : Fin f →₀ ZMod 2)) eu) =
            v (finProdFinEquiv (t, u)) + 1 := by
          rw [Finsupp.add_apply,
            repr_structuredBinaryBlockEmbedding_apply b hh v t u]
          simp [eu]
        _ = b.repr (structuredBinaryBlockEmbedding b hh
            (structuredBitToggle t u v) t) eu := by
          symm
          exact repr_structuredBinaryBlockEmbedding_apply_toggle_at b hh t u v
    · by_cases hlt : j.1 < h
      · let k : Fin h := ⟨j.1, hlt⟩
        have hje : (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f) = j := by
          rfl
        rw [← hje]
        have hku : k ≠ u := by
          intro hku
          apply hj
          have hval : j.1 = u.1 := by
            simpa [k] using congrArg Fin.val hku
          exact Fin.ext (by simpa [eu] using hval)
        have hflat : finProdFinEquiv (t, k) ≠ finProdFinEquiv (t, u) := by
          intro heq
          apply hku
          exact Fin.ext (by
            simpa using congrArg (fun p : Fin m × Fin h => p.2.1)
              (Equiv.injective finProdFinEquiv heq))
        have hke :
            (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f) ≠ eu := by
          intro heq
          apply hj
          exact hje.symm.trans heq
        change ((b.repr (structuredBinaryBlockEmbedding b hh v t) +
          ((Finsupp.single eu (1 : ZMod 2)) : Fin f →₀ ZMod 2))
            (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f)) =
          b.repr (structuredBinaryBlockEmbedding b hh
            (structuredBitToggle t u v) t)
            (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f)
        calc
          ((b.repr (structuredBinaryBlockEmbedding b hh v t) +
              ((Finsupp.single eu (1 : ZMod 2)) : Fin f →₀ ZMod 2))
              (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f)) =
              v (finProdFinEquiv (t, k)) := by
            rw [Finsupp.add_apply,
              repr_structuredBinaryBlockEmbedding_apply b hh v t k]
            simp [hke]
          _ = b.repr (structuredBinaryBlockEmbedding b hh
              (structuredBitToggle t u v) t)
              (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f) := by
            symm
            exact repr_structuredBinaryBlockEmbedding_apply_toggle_of_ne
              b hh t t u k v hflat
      · have hjbasis : ∀ k : Fin h,
            (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f) ≠ j := by
          intro k hkj
          have hval : k.1 = j.1 := congrArg Fin.val hkj
          exact hlt (by simpa [hval] using k.2)
        change ((b.repr (structuredBinaryBlockEmbedding b hh v t) +
          ((Finsupp.single eu (1 : ZMod 2)) : Fin f →₀ ZMod 2)) j) =
          b.repr (structuredBinaryBlockEmbedding b hh
            (structuredBitToggle t u v) t) j
        calc
          ((b.repr (structuredBinaryBlockEmbedding b hh v t) +
              ((Finsupp.single eu (1 : ZMod 2)) : Fin f →₀ ZMod 2)) j) = 0 := by
            rw [Finsupp.add_apply,
              repr_structuredBinaryBlockEmbedding_apply_of_not_basis b hh v t j hjbasis]
            simp [hj]
          _ = b.repr (structuredBinaryBlockEmbedding b hh
              (structuredBitToggle t u v) t) j := by
            rw [repr_structuredBinaryBlockEmbedding_apply_of_not_basis b hh
              (structuredBitToggle t u v) t j hjbasis]
  · apply b.repr.injective
    ext j
    by_cases hlt : j.1 < h
    · let k : Fin h := ⟨j.1, hlt⟩
      have hje : (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f) = j := by
        rfl
      rw [← hje]
      have hflat : finProdFinEquiv (q, k) ≠ finProdFinEquiv (t, u) := by
        intro heq
        exact hq (congrArg (fun p : Fin m × Fin h => p.1)
          (Equiv.injective finProdFinEquiv heq))
      simp only [structuredNeighborOne, Function.update_of_ne hq]
      change b.repr (structuredBinaryBlockEmbedding b hh v q)
          (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f) =
        b.repr (structuredBinaryBlockEmbedding b hh
          (structuredBitToggle t u v) q)
          (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f)
      calc
        b.repr (structuredBinaryBlockEmbedding b hh v q)
              (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f) =
            v (finProdFinEquiv (q, k)) :=
          repr_structuredBinaryBlockEmbedding_apply b hh v q k
        _ = b.repr (structuredBinaryBlockEmbedding b hh
            (structuredBitToggle t u v) q)
              (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f) := by
          symm
          exact repr_structuredBinaryBlockEmbedding_apply_toggle_of_ne
            b hh t q u k v hflat
    · have hjbasis : ∀ k : Fin h,
          (⟨k.1, Nat.lt_of_lt_of_le k.2 hh⟩ : Fin f) ≠ j := by
        intro k hkj
        have hval : k.1 = j.1 := congrArg Fin.val hkj
        exact hlt (by simpa [hval] using k.2)
      simp only [structuredNeighborOne, Function.update_of_ne hq]
      change b.repr (structuredBinaryBlockEmbedding b hh v q) j =
        b.repr (structuredBinaryBlockEmbedding b hh
          (structuredBitToggle t u v) q) j
      rw [repr_structuredBinaryBlockEmbedding_apply_of_not_basis b hh v q j hjbasis,
        repr_structuredBinaryBlockEmbedding_apply_of_not_basis b hh
          (structuredBitToggle t u v) q j hjbasis]

/-- The natural-number-indexed form of
`structuredNeighborOne_structuredBinaryBlockEmbedding`. -/
theorem structuredNeighborOneAt_structuredBinaryBlockEmbedding
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (hm : 0 < m) (hhh : 0 < h) (i : ℕ) (v : Fin (m * h) → ZMod 2) :
    structuredNeighborOneAt b hhf hm hhh i (structuredBinaryBlockEmbedding b hhf v) =
      structuredBinaryBlockEmbedding b hhf (structuredBitToggleAt hm hhh i v) := by
  simpa [structuredNeighborOneAt, structuredBitToggleAt] using
    (structuredNeighborOne_structuredBinaryBlockEmbedding b hhf
      (⟨(i / h) % m, Nat.mod_lt _ hm⟩ : Fin m)
      (⟨i % h, Nat.mod_lt _ hhh⟩ : Fin h) v)

end

end
end PCP.BGHSV04
