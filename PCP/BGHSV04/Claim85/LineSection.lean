import PCP.BGHSV04.Claim85.CanonicalLine
import Probability.Average.Fubini

/-!
# §8.1 Claim 8.5: the canonical-line carrier

For a direction sampler with nonzero directions, `nonzeroDirectionPivot` picks a nonzero pivot
coordinate of each direction, and `canonicalLineCarrier` pairs each direction with the pivot-zero
section, which holds one basepoint per parallel line.  The main result
`avg_prod_lineInvariant_eq_avg_canonicalCarrier` shows that the average over
(direction, basepoint) pairs of a line-invariant quantity equals its average over the canonical
carrier.
-/

namespace PCP.BGHSV04
section
open scoped BigOperators
noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {Y : Type*} [Fintype Y] [Nonempty Y]

omit [Fintype F] in
theorem exists_fin_index_ne_zero {m : ℕ} (v : Fin m → F) (hv : v ≠ 0) :
    ∃ i : Fin m, v i ≠ 0 := by
  by_contra h
  apply hv
  funext i
  by_contra hi
  apply h
  exact ⟨i, hi⟩

/-- A chosen nonzero coordinate of each direction (all directions are assumed nonzero). -/
noncomputable def nonzeroDirectionPivot {m : ℕ}
    (direction : Y → (Fin m → F)) (hdir : ∀ y : Y, direction y ≠ 0) : Y → Fin m :=
  fun y => Classical.choose (exists_fin_index_ne_zero (direction y) (hdir y))

omit [Fintype F] [Fintype Y] [Nonempty Y] in
theorem nonzeroDirectionPivot_spec {m : ℕ}
    (direction : Y → (Fin m → F)) (hdir : ∀ y : Y, direction y ≠ 0) (y : Y) :
    direction y (nonzeroDirectionPivot (F := F) direction hdir y) ≠ 0 := by
  exact Classical.choose_spec (exists_fin_index_ne_zero (direction y) (hdir y))

theorem canonicalLineSection_card_eq {m : ℕ} (i j : Fin m) :
    Fintype.card (canonicalLineSection (F := F) i) =
      Fintype.card (canonicalLineSection (F := F) j) := by
  let yi : Fin m → F := Function.update 0 i 1
  let yj : Fin m → F := Function.update 0 j 1
  have hyi : yi i ≠ 0 := by simp [yi]
  have hyj : yj j ≠ 0 := by simp [yj]
  have hi := Fintype.card_congr (canonicalLinePivotEquiv (F := F) i yi hyi)
  have hj := Fintype.card_congr (canonicalLinePivotEquiv (F := F) j yj hyj)
  have hi' : Fintype.card F * Fintype.card (canonicalLineSection (F := F) i) =
      Fintype.card (Fin m → F) := by
    simpa only [Fintype.card_prod] using hi
  have hj' : Fintype.card F * Fintype.card (canonicalLineSection (F := F) j) =
      Fintype.card (Fin m → F) := by
    simpa only [Fintype.card_prod] using hj
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos (hi'.trans hj'.symm)

/-- A pivot-zero section has one fewer free field coordinate than the ambient space. -/
theorem canonicalLineSection_card_eq_pow_sub_one {m : ℕ} (hm : 0 < m) (i : Fin m) :
    Fintype.card (canonicalLineSection (F := F) i) =
      Fintype.card F ^ (m - 1) := by
  let y : Fin m → F := Function.update 0 i 1
  have hy : y i ≠ 0 := by simp [y]
  have he := Fintype.card_congr (canonicalLinePivotEquiv (F := F) i y hy)
  have he' : Fintype.card F *
      Fintype.card (canonicalLineSection (F := F) i) =
        Fintype.card F ^ m := by
    simpa [Fintype.card_fun, Fintype.card_fin] using he
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  subst m
  rw [Nat.pow_succ] at he'
  apply Nat.mul_left_cancel (Fintype.card_pos (α := F))
  simpa [Nat.mul_comm] using he'

theorem avg_sigma_eq_avg_avg_of_constant_section_card {m : ℕ}
    (pivot : Y → Fin m) (c : ℕ)
    (hcard : ∀ y : Y, Fintype.card (canonicalLineSection (F := F) (pivot y)) = c)
    (g : ∀ y : Y, canonicalLineSection (F := F) (pivot y) → ℝ) :
    Probability.avg (fun s : Σ y : Y, canonicalLineSection (F := F) (pivot y) => g s.1 s.2) =
      Probability.avg (fun y : Y => Probability.avg (g y)) := by
  have hnonempty : ∀ y : Y,
      Nonempty (canonicalLineSection (F := F) (pivot y)) := by
    intro y
    exact ⟨⟨0, by simp⟩⟩
  let : ∀ y : Y, Nonempty (canonicalLineSection (F := F) (pivot y)) := hnonempty
  unfold Probability.avg
  have hsigma :
      Fintype.card (Σ y : Y, canonicalLineSection (F := F) (pivot y)) =
        Fintype.card Y * c := by
    rw [Fintype.card_sigma]
    simp_rw [hcard]
    simp [Finset.sum_const]
  rw [hsigma, Fintype.sum_sigma]
  simp_rw [hcard]
  rw [Nat.cast_mul]
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  have hcpos : 0 < c := by
    rw [← hcard y₀]
    exact Fintype.card_pos
  have hc : (c : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcpos)
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Y))
  rw [Finset.sum_div]
  rw [Finset.sum_div]
  field_simp [hc, hY]

/-- The canonical-line carrier: pairs of a direction `y` and a point of the pivot-zero section for
the pivot of `y`, one basepoint for each line of direction `y`. -/
abbrev canonicalLineCarrier (pivot : Y → Fin m) :=
  Σ y : Y, canonicalLineSection (F := F) (pivot y)

omit [Nonempty Y] in
/-- The canonical-line carrier has one section for each direction and one representative for
each parallel line of that direction. -/
theorem card_canonicalLineCarrier {m : ℕ} (hm : 0 < m)
    (pivot : Y → Fin m) :
    Fintype.card (canonicalLineCarrier (F := F) pivot) =
      Fintype.card Y * Fintype.card F ^ (m - 1) := by
  rw [Fintype.card_sigma]
  simp_rw [canonicalLineSection_card_eq_pow_sub_one (F := F) hm]
  simp [Finset.sum_const]

/-- For directions nonzero at their pivots, the average of a function that is invariant along each
line `x + t • direction y` equals its average over the canonical-line carrier. -/
theorem avg_prod_lineInvariant_eq_avg_canonicalCarrier {m : ℕ}
    (direction : Y → (Fin m → F)) (pivot : Y → Fin m)
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (f : Y × (Fin m → F) → ℝ)
    (hinv : ∀ (y : Y) (x : Fin m → F) (t : F),
      f (y, x + t • direction y) = f (y, x)) :
    Probability.avg f =
      Probability.avg (fun s : canonicalLineCarrier (F := F) pivot =>
        f (s.1, s.2.1)) := by
  have hsource :
      Probability.avg f =
        Probability.avg (fun y : Y => Probability.avg (fun x : Fin m → F => f (y, x))) := by
    simpa using (Probability.avg_prod_eq_avg_avg
      (fun y : Y => fun x : Fin m → F => f (y, x)))
  have htransport (y : Y) :
      Probability.avg (fun x : Fin m → F => f (y, x)) =
        Probability.avg (fun b : canonicalLineSection (F := F) (pivot y) =>
          f (y, b.1)) := by
    apply avg_lineInvariant_eq_avg_canonicalSection (i := pivot y)
      (y := direction y) (f := fun x : Fin m → F => f (y, x))
        (hdir y)
    intro x t
    exact hinv y x t
  have houter :
      Probability.avg (fun y : Y => Probability.avg (fun x : Fin m → F => f (y, x))) =
        Probability.avg (fun y : Y => Probability.avg
          (fun b : canonicalLineSection (F := F) (pivot y) => f (y, b.1))) := by
    apply Probability.avg_eq_of_const
    intro y
    exact htransport y
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  let c := Fintype.card (canonicalLineSection (F := F) (pivot y₀))
  have hcard (y : Y) :
      Fintype.card (canonicalLineSection (F := F) (pivot y)) = c := by
    dsimp [c]
    exact canonicalLineSection_card_eq (F := F) (pivot y) (pivot y₀)
  calc
    Probability.avg f = Probability.avg (fun y : Y => Probability.avg (fun x : Fin m → F => f (y, x))) := hsource
    _ = Probability.avg (fun y : Y => Probability.avg
        (fun b : canonicalLineSection (F := F) (pivot y) => f (y, b.1))) := houter
    _ = Probability.avg (fun s : canonicalLineCarrier (F := F) pivot =>
        f (s.1, s.2.1)) := by
      symm
      exact avg_sigma_eq_avg_avg_of_constant_section_card
        (F := F) pivot c hcard (fun y b => f (y, b.1))

end
end
end PCP.BGHSV04
