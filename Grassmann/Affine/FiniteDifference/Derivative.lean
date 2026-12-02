import Grassmann.Affine.FiniteDifference.Degree
import PCP.Sumcheck.Basic

/-!
# Additive derivatives and alternating cube sums

The additive derivative `D_h f x = f (x + h) - f x`, its cocycle identity
`D_{h+k} f x = D_h f (x + k) + D_k f x`, and its interaction with alternating cube sums: the
`(r + 1)`-cube sum with last direction `h` is the `r`-cube sum of `D_h f`
(`alternatingCubeSum_snoc_eq_additiveDerivative`). Consequently `D_h` lowers finite-difference
degree by one (`degreeLE_additiveDerivative_of_degreeLE_succ`). These are the exact algebraic
facts behind the induction on `d` in the robust Reed–Muller theorem.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteDifference

variable {V K : Type*} {r d : ℕ}

/-- Additive derivative in direction `h`: `D_h f x = f (x + h) - f x`. -/
def additiveDerivative [Add V] [Sub K] (f : V → K) (h : V) (x : V) : K :=
  f (x + h) - f x

@[simp]
theorem additiveDerivative_apply [Add V] [Sub K] (f : V → K) (h x : V) :
    additiveDerivative f h x = f (x + h) - f x := rfl

/-- The cocycle identity `D_{h+k} f x = D_h f (x + k) + D_k f x`. -/
theorem additiveDerivative_cocycle [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (h k x : V) :
    additiveDerivative f (h + k) x =
      additiveDerivative f h (x + k) +
        additiveDerivative f k x := by
  unfold additiveDerivative
  abel_nf

/-- Derivative in the zero direction is identically zero. -/
theorem additiveDerivative_zero_direction [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (x : V) :
    additiveDerivative f 0 x = 0 := by
  simp [additiveDerivative]

/-- Constant functions have zero additive derivative. -/
theorem additiveDerivative_const [Add V] [AddGroup K]
    (c : K) (h x : V) :
    additiveDerivative (fun _ : V => c) h x = 0 := by
  simp [additiveDerivative]

/-- Translating the cube base translates every cube vertex by the same vector. -/
theorem cubePoint_add_base [AddCommGroup V]
    (x h : V) (dirs : Fin r → V) (bits : Fin r → Bool) :
    cubePoint (x + h) dirs bits = cubePoint x dirs bits + h := by
  unfold cubePoint
  abel

/-- Appending a `true` bit appends the last direction to the cube vertex. -/
theorem cubePoint_snoc_true [AddCommMonoid V]
    (x h : V) (dirs : Fin r → V) (bits : Fin r → Bool) :
    cubePoint x (Fin.snoc (α := fun _ => V) dirs h)
        (Fin.snoc (α := fun _ => Bool) bits true) =
      cubePoint x dirs bits + h := by
  unfold cubePoint
  rw [Fin.sum_univ_castSucc]
  simp
  ac_rfl

/-- Appending a `false` bit leaves the cube vertex unchanged. -/
theorem cubePoint_snoc_false [AddCommMonoid V]
    (x h : V) (dirs : Fin r → V) (bits : Fin r → Bool) :
    cubePoint x (Fin.snoc (α := fun _ => V) dirs h)
        (Fin.snoc (α := fun _ => Bool) bits false) =
      cubePoint x dirs bits := by
  unfold cubePoint
  rw [Fin.sum_univ_castSucc]
  simp

/-- Appending a `true` bit does not change the number of false bits. -/
theorem falseCount_snoc_true (bits : Fin r → Bool) :
    falseCount (Fin.snoc (α := fun _ => Bool) bits true) = falseCount bits := by
  unfold falseCount
  symm
  apply Finset.card_bij (fun i _hi => Fin.castSucc i)
  · intro i hi
    simp at hi ⊢
    exact hi
  · intro i j _hi _hj hij
    exact Fin.castSucc_injective r hij
  · intro j hj
    have hnotLast : j ≠ Fin.last r := by
      intro hlast
      simp [hlast] at hj
    rcases Fin.exists_castSucc_eq.mpr hnotLast with ⟨i, rfl⟩
    refine ⟨i, ?_, rfl⟩
    simp at hj
    simpa using hj

/-- Appending a `false` bit increments the number of false bits by one. -/
theorem falseCount_snoc_false (bits : Fin r → Bool) :
    falseCount (Fin.snoc (α := fun _ => Bool) bits false) = falseCount bits + 1 := by
  unfold falseCount
  have hsplit :
      (Finset.univ.filter
          (fun i : Fin (r + 1) =>
            Fin.snoc (α := fun _ => Bool) bits false i = false)) =
        insert (Fin.last r)
          (Finset.map
            ⟨Fin.castSucc, Fin.castSucc_injective r⟩
            (Finset.univ.filter (fun i : Fin r => bits i = false))) := by
    ext j
    constructor
    · intro hj
      simp at hj ⊢
      by_cases hlast : j = Fin.last r
      · exact Or.inl hlast
      · rcases Fin.exists_castSucc_eq.mpr hlast with ⟨i, rfl⟩
        right
        exact ⟨i, by simpa using hj, rfl⟩
    · intro hj
      simp at hj ⊢
      rcases hj with hlast | ⟨i, hi, rfl⟩
      · simp [hlast]
      · simpa using hi
  rw [hsplit, Finset.card_insert_of_notMem]
  · rw [Finset.card_map]
  · simp

/--
Splitting the last Boolean-cube coordinate: the `(r + 1)`-cube sum with an
appended direction is the `r`-cube sum of the additive derivative in that
direction.
-/
theorem alternatingCubeSum_snoc_eq_additiveDerivative
    [AddCommMonoid V] [Ring K]
    (f : V → K) (h x : V) (dirs : Fin r → V) :
    alternatingCubeSum f x (Fin.snoc dirs h) =
      alternatingCubeSum (additiveDerivative f h) x dirs := by
  classical
  unfold alternatingCubeSum additiveDerivative
  rw [PCP.sum_snoc]
  apply Finset.sum_congr rfl
  intro bits _hbits
  rw [Fintype.sum_bool]
  rw [falseCount_snoc_false, falseCount_snoc_true]
  rw [cubePoint_snoc_false, cubePoint_snoc_true]
  rw [pow_succ]
  noncomm_ring

/--
The alternating cube sum of an additive derivative is the difference of the
alternating cube sums of the shifted and original functions.
-/
theorem alternatingCubeSum_additiveDerivative_eq_shift_sub
    [AddCommGroup V] [Ring K]
    (f : V → K) (h x : V) (dirs : Fin r → V) :
    alternatingCubeSum (additiveDerivative f h) x dirs =
      alternatingCubeSum f (x + h) dirs - alternatingCubeSum f x dirs := by
  classical
  unfold alternatingCubeSum additiveDerivative
  calc
    (∑ bits : Fin r → Bool,
        (-1 : K) ^ falseCount bits *
          (f (cubePoint x dirs bits + h) - f (cubePoint x dirs bits))) =
        ∑ bits : Fin r → Bool,
          ((-1 : K) ^ falseCount bits * f (cubePoint x dirs bits + h) -
            (-1 : K) ^ falseCount bits * f (cubePoint x dirs bits)) := by
          apply Finset.sum_congr rfl
          intro bits _hbits
          rw [mul_sub]
    _ =
        (∑ bits : Fin r → Bool,
          (-1 : K) ^ falseCount bits * f (cubePoint x dirs bits + h)) -
          ∑ bits : Fin r → Bool,
            (-1 : K) ^ falseCount bits * f (cubePoint x dirs bits) := by
          rw [Finset.sum_sub_distrib]
    _ =
        (∑ bits : Fin r → Bool,
          (-1 : K) ^ falseCount bits * f (cubePoint (x + h) dirs bits)) -
          ∑ bits : Fin r → Bool,
            (-1 : K) ^ falseCount bits * f (cubePoint x dirs bits) := by
          congr 1
          apply Finset.sum_congr rfl
          intro bits _hbits
          rw [cubePoint_add_base]

/--
If `f` has finite-difference degree `≤ d`, so does every additive derivative `D_h f`.
-/
theorem degreeLE_additiveDerivative_of_degreeLE
    [AddCommGroup V] [Ring K]
    {f : V → K} (h : V) (hdeg : DegreeLE d f) :
    DegreeLE d (additiveDerivative f h) := by
  intro x dirs
  rw [alternatingCubeSum_additiveDerivative_eq_shift_sub]
  rw [hdeg (x + h) dirs, hdeg x dirs]
  simp

/--
If `f` has finite-difference degree `≤ d + 1`, then every additive derivative `D_h f` has degree
`≤ d`.
-/
theorem degreeLE_additiveDerivative_of_degreeLE_succ
    [AddCommMonoid V] [Ring K]
    {f : V → K} (h : V) (hdeg : DegreeLE (d + 1) f) :
    DegreeLE d (additiveDerivative f h) := by
  intro x dirs
  rw [← alternatingCubeSum_snoc_eq_additiveDerivative (f := f) (h := h)]
  exact hdeg x (Fin.snoc dirs h)

end FiniteDifference

end

end Grassmann.Affine
