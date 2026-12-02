import Grassmann.HGraph.TupleAction
import Grassmann.HGraph.CharacterOrthogonality

/-!
# Zoom-in densities

Prefix/tail operations on tuples behind Definition 3.5 of Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006): splitting a coefficient
or frequency tuple of length `r + n` into its first `r` and last `n` coordinates, and the
zoom-in density `zoomInDensity F x`, the average of `F` over all tuples with fixed prefix `x`.

## Main results

* `zoomInDensity_hCharacter`: zooming into a tuple character leaves the prefix character if all
  tail frequencies vanish, and `0` otherwise (the character-level calculation of Lemma 3.12).
* `avg_zoomInDensity`: averaging zoom-in densities over all prefixes gives the global mean.
* `zoomInDensity_basisInvariant_prefix`: for a basis-invariant function, the zoom-in density is
  unchanged by an invertible change of the fixed prefix (used in Lemma 3.6).
-/

noncomputable section

open scoped BigOperators

namespace Grassmann

open Boolean

universe u

/-- The first `r` coordinates of an `(r+n)`-coordinate coefficient tuple. -/
def prefixPart (r n : ℕ) (c : Fin (r + n) → F2) : Fin r → F2 :=
  fun i => c (Fin.castAdd n i)

/-- The last `n` coordinates of an `(r+n)`-coordinate coefficient tuple. -/
def tailPart (r n : ℕ) (c : Fin (r + n) → F2) : Fin n → F2 :=
  fun i => c (Fin.natAdd r i)

@[simp] theorem prefixPart_append (r n : ℕ) (a : Fin r → F2) (b : Fin n → F2) :
    prefixPart r n (Fin.append a b) = a := by
  ext i
  simp [prefixPart]

@[simp] theorem tailPart_append (r n : ℕ) (a : Fin r → F2) (b : Fin n → F2) :
    tailPart r n (Fin.append a b) = b := by
  ext i
  simp [tailPart]

@[simp] theorem append_prefixPart_tailPart (r n : ℕ) (c : Fin (r + n) → F2) :
    Fin.append (prefixPart r n c) (tailPart r n c) = c := by
  exact Fin.append_castAdd_natAdd

@[simp] theorem prefixPart_zero (r n : ℕ) :
    prefixPart r n (0 : Fin (r + n) → F2) = 0 := by
  ext i
  rfl

@[simp] theorem tailPart_zero (r n : ℕ) :
    tailPart r n (0 : Fin (r + n) → F2) = 0 := by
  ext i
  rfl

@[simp] theorem prefixPart_add (r n : ℕ) (c d : Fin (r + n) → F2) :
    prefixPart r n (c + d) = prefixPart r n c + prefixPart r n d := by
  ext i
  rfl

@[simp] theorem tailPart_add (r n : ℕ) (c d : Fin (r + n) → F2) :
    tailPart r n (c + d) = tailPart r n c + tailPart r n d := by
  ext i
  rfl

@[simp] theorem prefixPart_smul (r n : ℕ) (a : F2) (c : Fin (r + n) → F2) :
    prefixPart r n (a • c) = a • prefixPart r n c := by
  ext i
  rfl

@[simp] theorem tailPart_smul (r n : ℕ) (a : F2) (c : Fin (r + n) → F2) :
    tailPart r n (a • c) = a • tailPart r n c := by
  ext i
  rfl

@[simp] theorem prefixPart_single_left (r n : ℕ) (i : Fin r) :
    prefixPart r n (Pi.single (Fin.castAdd n i) (1 : F2)) =
      Pi.single i (1 : F2) := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [prefixPart]
  · have hcast : Fin.castAdd n j ≠ Fin.castAdd n i := by
      intro h
      exact hji (Fin.castAdd_injective _ _ h)
    simp [prefixPart, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hcast]

@[simp] theorem tailPart_single_left (r n : ℕ) (i : Fin r) :
    tailPart r n (Pi.single (Fin.castAdd n i) (1 : F2)) = 0 := by
  ext j
  have hne : Fin.natAdd r j ≠ Fin.castAdd n i := by
    intro h
    have hlt : (Fin.natAdd r j : ℕ) < r := by
      rw [h]
      exact i.isLt
    simp at hlt
  simp [tailPart, Pi.single_eq_of_ne hne]

@[simp] theorem prefixPart_single_right (r n : ℕ) (i : Fin n) :
    prefixPart r n (Pi.single (Fin.natAdd r i) (1 : F2)) = 0 := by
  ext j
  have hne : Fin.castAdd n j ≠ Fin.natAdd r i := by
    intro h
    have hlt : (Fin.natAdd r i : ℕ) < r := by
      rw [← h]
      exact j.isLt
    simp at hlt
  simp [prefixPart, Pi.single_eq_of_ne hne]

@[simp] theorem tailPart_single_right (r n : ℕ) (i : Fin n) :
    tailPart r n (Pi.single (Fin.natAdd r i) (1 : F2)) =
      Pi.single i (1 : F2) := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [tailPart]
  · have hnat : Fin.natAdd r j ≠ Fin.natAdd r i := by
      intro h
      apply hji
      ext
      have hval : r + (j : ℕ) = r + (i : ℕ) := by
        simpa using congrArg Fin.val h
      exact Nat.add_left_cancel hval
    simp [tailPart, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hnat]

@[simp] theorem frequencyCombination_zero_coeff {ι : Type*} {V : Type u}
    [Fintype ι] [AddCommMonoid V] [Module F2 V] (x : HVertex ι V) :
    frequencyCombination x (0 : ι → F2) = 0 := by
  simp [frequencyCombination, Fintype.linearCombination_apply]

@[simp] theorem frequencyCombination_single {ι : Type*} {V : Type u}
    [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [Module F2 V]
    (x : HVertex ι V) (i : ι) :
    frequencyCombination x (Pi.single i (1 : F2)) = x i := by
  classical
  simp [frequencyCombination, Fintype.linearCombination_apply]

/-- Splitting a coefficient tuple splits its finite linear combination on appended tuples. -/
theorem frequencyCombination_append {r n : ℕ} {V : Type u}
    [AddCommMonoid V] [Module F2 V] (x : HVertex (Fin r) V) (z : HVertex (Fin n) V)
    (c : Fin (r + n) → F2) :
    frequencyCombination (Fin.append x z) c =
      frequencyCombination x (prefixPart r n c) + frequencyCombination z (tailPart r n c) := by
  classical
  unfold frequencyCombination
  simp only [Fintype.linearCombination_apply]
  calc
    (∑ i : Fin (r + n), c i • Fin.append x z i)
        = ∑ s : Fin r ⊕ Fin n, c (finSumFinEquiv s) • Fin.append x z (finSumFinEquiv s) := by
          exact (Equiv.sum_comp finSumFinEquiv
            (fun i : Fin (r + n) => c i • Fin.append x z i)).symm
    _ = (∑ i : Fin r, c (Fin.castAdd n i) • x i) +
        ∑ i : Fin n, c (Fin.natAdd r i) • z i := by
          rw [Fintype.sum_sum_type]
          simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    _ = (∑ i : Fin r, prefixPart r n c i • x i) +
        ∑ i : Fin n, tailPart r n c i • z i := by
          rfl

/-- The first `r` coordinates of an `(r+n)`-coordinate frequency tuple. -/
def prefixFrequency {V : Type u} (r n : ℕ) (T : Fin (r + n) → V) : Fin r → V :=
  fun i => T (Fin.castAdd n i)

/-- The last `n` coordinates of an `(r+n)`-coordinate frequency tuple. -/
def tailFrequency {V : Type u} (r n : ℕ) (T : Fin (r + n) → V) : Fin n → V :=
  fun i => T (Fin.natAdd r i)

@[simp] theorem prefixFrequency_append {r n : ℕ} {V : Type u}
    (S : Fin r → V) (T : Fin n → V) :
    prefixFrequency r n (Fin.append S T) = S := by
  ext i
  simp [prefixFrequency]

@[simp] theorem tailFrequency_append {r n : ℕ} {V : Type u}
    (S : Fin r → V) (T : Fin n → V) :
    tailFrequency r n (Fin.append S T) = T := by
  ext i
  simp [tailFrequency]

@[simp] theorem append_prefixFrequency_tailFrequency {r n : ℕ} {V : Type u}
    (T : Fin (r + n) → V) :
    Fin.append (prefixFrequency r n T) (tailFrequency r n T) = T := by
  exact Fin.append_castAdd_natAdd

/--
Tuple characters split over an appended prefix-tail tuple: the character of `x ++ z` with
frequency `T` is the product of the prefix character at `x` and the tail character at `z`.
-/
theorem hCharacter_append {r n : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : Fin (r + n) → V)
    (x : HVertex (Fin r) V) (z : HVertex (Fin n) V) :
    hCharacter B T (Fin.append x z) =
      hCharacter B (prefixFrequency r n T) x *
        hCharacter B (tailFrequency r n T) z := by
  classical
  unfold hCharacter prefixFrequency tailFrequency
  calc
    (∏ i : Fin (r + n), walsh B (T i) (Fin.append x z i))
        = ∏ s : Fin r ⊕ Fin n, walsh B (T (finSumFinEquiv s))
            (Fin.append x z (finSumFinEquiv s)) := by
          exact (Equiv.prod_comp finSumFinEquiv
            (fun i : Fin (r + n) => walsh B (T i) (Fin.append x z i))).symm
    _ = (∏ i : Fin r, walsh B (T (Fin.castAdd n i)) (x i)) *
        ∏ i : Fin n, walsh B (T (Fin.natAdd r i)) (z i) := by
          rw [Fintype.prod_sum_type]
          simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/--
Block-diagonal coefficient equivalence: apply `E` to the first `r` coefficient
coordinates and leave the last `n` coordinates fixed.
-/
def prefixBlockLinearEquiv (r n : ℕ)
    (E : (Fin r → F2) ≃ₗ[F2] (Fin r → F2)) :
    (Fin (r + n) → F2) ≃ₗ[F2] (Fin (r + n) → F2) where
  toFun c := Fin.append (E (prefixPart r n c)) (tailPart r n c)
  invFun c := Fin.append (E.symm (prefixPart r n c)) (tailPart r n c)
  left_inv c := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [prefixPart]
    · simp [tailPart]
  right_inv c := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [prefixPart]
    · simp [tailPart]
  map_add' c d := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [map_add]
    · simp [tailPart]
  map_smul' a c := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [map_smul]
    · simp [tailPart]

@[simp] theorem prefixPart_prefixBlockLinearEquiv (r n : ℕ)
    (E : (Fin r → F2) ≃ₗ[F2] (Fin r → F2)) (c : Fin (r + n) → F2) :
    prefixPart r n (prefixBlockLinearEquiv r n E c) = E (prefixPart r n c) := by
  ext i
  simp [prefixBlockLinearEquiv, prefixPart]

@[simp] theorem tailPart_prefixBlockLinearEquiv (r n : ℕ)
    (E : (Fin r → F2) ≃ₗ[F2] (Fin r → F2)) (c : Fin (r + n) → F2) :
    tailPart r n (prefixBlockLinearEquiv r n E c) = tailPart r n c := by
  ext i
  simp [prefixBlockLinearEquiv, tailPart]

/-- The block equivalence acts on appended tuples by changing only the fixed prefix. -/
theorem tupleLinearEquivAction_prefixBlock_append {r n : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V]
    (E : (Fin r → F2) ≃ₗ[F2] (Fin r → F2))
    (x : HVertex (Fin r) V) (z : HVertex (Fin n) V) :
    tupleLinearEquivAction (prefixBlockLinearEquiv r n E) (Fin.append x z) =
      Fin.append (tupleLinearEquivAction E x) z := by
  classical
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · unfold tupleLinearEquivAction tupleLinearMapAction
    rw [frequencyCombination_append]
    simp [prefixBlockLinearEquiv]
  · unfold tupleLinearEquivAction tupleLinearMapAction
    rw [frequencyCombination_append]
    simp [prefixBlockLinearEquiv]

/--
Zoom-in density after fixing the first `r` coordinates and averaging over the
remaining `n` coordinates.
-/
def zoomInDensity {r n : ℕ} {V : Type u} [Fintype V]
    (F : HVertex (Fin (r + n)) V → ℝ) (x : HVertex (Fin r) V) : ℝ :=
  Probability.avg (fun z : HVertex (Fin n) V => F (Fin.append x z))

/--
Zooming into a tuple character kills it unless all tail frequencies vanish; in
that case the prefix character remains.  This is the character-level form of the
Fourier calculation in Lemma 3.12 of Khot–Minzer–Safra.
-/
theorem zoomInDensity_hCharacter {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (T : Fin (r + n) → V)
    (x : HVertex (Fin r) V) :
    zoomInDensity (r := r) (n := n) (V := V) (fun y => hCharacter B T y) x =
      if ∀ i : Fin n, tailFrequency r n T i = 0 then
        hCharacter B (prefixFrequency r n T) x
      else
        0 := by
  classical
  unfold zoomInDensity
  calc
    Probability.avg (fun z : HVertex (Fin n) V => hCharacter B T (Fin.append x z))
        = Probability.avg (fun z : HVertex (Fin n) V =>
            hCharacter B (prefixFrequency r n T) x *
              hCharacter B (tailFrequency r n T) z) := by
          apply Probability.avg_eq_of_const
          intro z
          rw [hCharacter_append]
    _ = hCharacter B (prefixFrequency r n T) x *
        Probability.avg (fun z : HVertex (Fin n) V =>
          hCharacter B (tailFrequency r n T) z) := by
          rw [Probability.avg_mul_left]
    _ = hCharacter B (prefixFrequency r n T) x *
        (if ∀ i : Fin n, tailFrequency r n T i = 0 then 1 else 0) := by
          rw [avg_hCharacter_eq_if_forall_eq_zero B hB]
          by_cases htail : ∀ i : Fin n, tailFrequency r n T i = 0
          · simp [htail]
          · simp [htail]
    _ = if ∀ i : Fin n, tailFrequency r n T i = 0 then
        hCharacter B (prefixFrequency r n T) x
      else
        0 := by
          by_cases htail : ∀ i : Fin n, tailFrequency r n T i = 0
          · simp [htail]
          · simp [htail]

/-- Tail-zero specialization of `zoomInDensity_hCharacter`. -/
theorem zoomInDensity_hCharacter_of_tail_eq_zero {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (T : Fin (r + n) → V)
    (x : HVertex (Fin r) V) (hT : ∀ i : Fin n, tailFrequency r n T i = 0) :
    zoomInDensity (r := r) (n := n) (V := V) (fun y => hCharacter B T y) x =
      hCharacter B (prefixFrequency r n T) x := by
  rw [zoomInDensity_hCharacter B hB T x]
  simp [hT]

/-- Nonzero-tail specialization of `zoomInDensity_hCharacter`. -/
theorem zoomInDensity_hCharacter_of_tail_ne_zero {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (T : Fin (r + n) → V)
    (x : HVertex (Fin r) V) (hT : ∃ i : Fin n, tailFrequency r n T i ≠ 0) :
    zoomInDensity (r := r) (n := n) (V := V) (fun y => hCharacter B T y) x = 0 := by
  rw [zoomInDensity_hCharacter B hB T x]
  rw [ite_eq_right]
  intro hzero
  rcases hT with ⟨i, hi⟩
  exact hi (hzero i)

/--
Zoom-in density of a finite character combination, with each term filtered by
whether its tail frequency is zero.
-/
theorem zoomInDensity_hCharacterCombination {σ : Type*} {r n : ℕ} {V : Type u}
    [Fintype σ] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (coeff : σ → ℝ)
    (T : σ → Fin (r + n) → V) (x : HVertex (Fin r) V) :
    zoomInDensity (r := r) (n := n) (V := V) (hCharacterCombination B coeff T) x =
      ∑ s : σ,
        coeff s *
          if ∀ i : Fin n, tailFrequency r n (T s) i = 0 then
            hCharacter B (prefixFrequency r n (T s)) x
          else
            0 := by
  classical
  unfold zoomInDensity hCharacterCombination
  calc
    Probability.avg (fun z : HVertex (Fin n) V =>
        ∑ s : σ, coeff s * hCharacter B (T s) (Fin.append x z))
        = ∑ s : σ, Probability.avg (fun z : HVertex (Fin n) V =>
            coeff s * hCharacter B (T s) (Fin.append x z)) := by
          rw [Probability.avg_sum_comm]
    _ = ∑ s : σ, coeff s *
        zoomInDensity (r := r) (n := n) (V := V) (fun y => hCharacter B (T s) y) x := by
          apply Finset.sum_congr rfl
          intro s _
          unfold zoomInDensity
          rw [Probability.avg_mul_left]
    _ = ∑ s : σ,
        coeff s *
          if ∀ i : Fin n, tailFrequency r n (T s) i = 0 then
            hCharacter B (prefixFrequency r n (T s)) x
          else
            0 := by
          apply Finset.sum_congr rfl
          intro s _
          rw [zoomInDensity_hCharacter B hB]

/--
Averaging the zoom-in density over the fixed prefix is the same as averaging over
the product of prefix and tail coordinates.
-/
theorem avg_zoomInDensity_eq_avg_append {r n : ℕ} {V : Type u}
    [Fintype V] [Nonempty V] (F : HVertex (Fin (r + n)) V → ℝ) :
    Probability.avg (fun x : HVertex (Fin r) V => zoomInDensity F x) =
      Probability.avg (fun xz : HVertex (Fin r) V × HVertex (Fin n) V =>
        F (Fin.append xz.1 xz.2)) := by
  classical
  rw [Probability.avg_product_right_eq_avg_sum_div
    (f := fun x : HVertex (Fin r) V => fun z : HVertex (Fin n) V =>
      F (Fin.append x z))]
  unfold zoomInDensity Probability.avg
  have hprefix : (Fintype.card (HVertex (Fin r) V) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (HVertex (Fin r) V) ≠ 0)
  have htail : (Fintype.card (HVertex (Fin n) V) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (HVertex (Fin n) V) ≠ 0)
  rw [Finset.sum_div]
  field_simp [hprefix, htail]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  field_simp [hprefix, htail]

/-- Averaging zoom-in densities over all fixed prefixes recovers the global mean. -/
theorem avg_zoomInDensity {r n : ℕ} {V : Type u} [Fintype V] [Nonempty V]
    (F : HVertex (Fin (r + n)) V → ℝ) :
    Probability.avg (fun x : HVertex (Fin r) V => zoomInDensity F x) = Probability.avg F := by
  rw [avg_zoomInDensity_eq_avg_append]
  exact avg_comp_equiv (Fin.appendEquiv r n) F

/-- Zooming into zero fixed coordinates is the global average. -/
theorem zoomInDensity_zero {n : ℕ} {V : Type u} [Fintype V] [Nonempty V]
    (F : HVertex (Fin (0 + n)) V → ℝ) (x : HVertex (Fin 0) V) :
    zoomInDensity F x = Probability.avg F := by
  have hconst :
      (fun y : HVertex (Fin 0) V => zoomInDensity F y) =
        fun _ : HVertex (Fin 0) V => zoomInDensity F x := by
    funext y
    rw [Subsingleton.elim y x]
  have havg := avg_zoomInDensity (r := 0) (n := n) F
  rw [hconst] at havg
  rw [Probability.avg_const] at havg
  exact havg

/-- Zoom-in density of a constant function is constant. -/
@[simp] theorem zoomInDensity_const {r n : ℕ} {V : Type u} [Fintype V]
    [Nonempty V] (c : ℝ) (x : HVertex (Fin r) V) :
    zoomInDensity (r := r) (n := n) (V := V) (fun _ => c) x = c := by
  simp [zoomInDensity, Probability.avg_const]

/--
The zoom-in density of a basis-invariant function is invariant under invertible
changes of the fixed prefix.  This is the zoom-in term in Lemma 3.6 of Khot–Minzer–Safra.
-/
theorem zoomInDensity_basisInvariant_prefix {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (M : FullRowRankMap (Fin r) (Fin r)) (x : HVertex (Fin r) V) :
    zoomInDensity F (tupleLinearMapAction (M : (Fin r → F2) →ₗ[F2] (Fin r → F2)) x) =
      zoomInDensity F x := by
  unfold zoomInDensity
  congr 1
  funext z
  have h :=
    hF (prefixBlockLinearEquiv r n M.toLinearEquiv) (Fin.append x z)
  rw [tupleLinearEquivAction_prefixBlock_append] at h
  rw [FullRowRankMap.tupleLinearEquivAction_toLinearEquiv] at h
  exact h

end Grassmann
