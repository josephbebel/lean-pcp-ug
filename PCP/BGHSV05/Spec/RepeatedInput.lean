import PCP.BGHSV05.Spec.ECC

/-! Pointwise and list forms of the padded repetition. -/

namespace PCP.BGHSV05

open Codes.Spielman Codes.Spielman.VariableLength

/-- The padded repetition, pointwise: the first `repeatCount t K * K` cells cycle through `y`,
the rest are `false`. -/
theorem bghsv2RepeatedInput_apply {t K : ℕ} (hK : 0 < K) (hKt : K ≤ t)
    (y : Fin K → Bool) (i : Fin (2 * t)) :
    bghsv2RepeatedInput t K hK hKt y i =
      if i.val < repeatCount t K * K then y ⟨i.val % K, Nat.mod_lt _ hK⟩ else false := by
  have hq : repeatCount t K * K ≤ 2 * t := repeatCount_mul_le hK hKt
  show (Fin.append (periodicWord (k := repeatCount t K) hK y)
      (fun _ : Fin (2 * t - repeatCount t K * K) => false))
      (Fin.cast (Nat.add_sub_of_le hq).symm i) = _
  by_cases h : i.val < repeatCount t K * K
  · have hidx : Fin.cast (Nat.add_sub_of_le hq).symm i =
        Fin.castAdd (2 * t - repeatCount t K * K) ⟨i.val, h⟩ := Fin.ext rfl
    rw [hidx, Fin.append_left, ite_eq_left h]
    rfl
  · have hlt : i.val - repeatCount t K * K < 2 * t - repeatCount t K * K := by
      have := i.isLt
      omega
    have hidx : Fin.cast (Nat.add_sub_of_le hq).symm i =
        Fin.natAdd (repeatCount t K * K) ⟨i.val - repeatCount t K * K, hlt⟩ := by
      refine Fin.ext ?_
      show i.val = repeatCount t K * K + (i.val - repeatCount t K * K)
      omega
    rw [hidx, Fin.append_right, ite_eq_right h]

/-- **The list form of the padded repetition.**  `bghsv2RepeatedList t y` is the `2 * t`-cell word
that cycles through `y` for `repeatCount t |y| * |y|` cells and is `false` afterwards. -/
def bghsv2RepeatedList (t : ℕ) (y : List Bool) : List Bool :=
  (List.range (2 * t)).map fun i =>
    if i < repeatCount t y.length * y.length then y.getD (i % y.length) false else false

@[simp] theorem bghsv2RepeatedList_length (t : ℕ) (y : List Bool) :
    (bghsv2RepeatedList t y).length = 2 * t := by
  simp [bghsv2RepeatedList]

/-- The list form agrees with the `Fin`-indexed one. -/
theorem bghsv2RepeatedList_ofFn {t K : ℕ} (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool) :
    bghsv2RepeatedList t (List.ofFn y) = List.ofFn (bghsv2RepeatedInput t K hK hKt y) := by
  refine List.ext_getElem (by simp) ?_
  intro n h₁ h₂
  have hn : n < 2 * t := by simpa [bghsv2RepeatedList] using h₁
  have hlen : (List.ofFn y).length = K := by simp
  rw [List.getElem_ofFn]
  rw [bghsv2RepeatedInput_apply hK hKt y ⟨n, hn⟩]
  by_cases h : n < repeatCount t K * K
  · have hmod : n % K < K := Nat.mod_lt _ hK
    simp [bghsv2RepeatedList, hlen, h, hmod, List.getD_eq_getElem?_getD]
  · simp [bghsv2RepeatedList, hlen, h]

end PCP.BGHSV05
