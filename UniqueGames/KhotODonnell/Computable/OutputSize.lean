import ForMathlib.Complexity.ExponentialOutput
import Hardness.IndependentSetEncoding
import UniqueGames.DKKMS.Weighted.EncodingLength
import UniqueGames.KhotODonnell.Computable.Graph

/-!
# Output size of the unrestricted Khot–O'Donnell graph map

A satisfiable one-edge game with alphabet size `t + 1` has a quadratic
input encoding. The graph map includes the Boolean cube of that alphabet,
so the explicit adjacency encoding grows faster than any polynomial in the
input length. The lower bound applies even to writers that agree with the
graph map only on YES instances of unbounded alphabet size.
-/

namespace UniqueGames.KhotODonnell

open DKKMS ComputableLeaves Turing.MultiTapeTM

/-- The one-edge identity game on an alphabet of size `t + 1`. -/
def longCodeGame (t : ℕ) : DKKMS.MultWeightedGame where
  nA := 1
  nB := 1
  sA := t + 1
  sB := t + 1
  nE := 1
  leftIdx := fun _ => 0
  rightIdx := fun _ => 0
  mult := fun _ => 1
  acc := fun _ σ σ' => decide ((σ : ℕ) = (σ' : ℕ))
  leftIdx_lt := fun _ => Nat.zero_lt_one
  rightIdx_lt := fun _ => Nat.zero_lt_one
  total_pos := by simp

@[simp] theorem longCodeGame_sA (t : ℕ) : (longCodeGame t).sA = t + 1 := rfl

@[simp] theorem longCodeGame_nB (t : ℕ) : (longCodeGame t).nB = 1 := rfl

/-- The encoded length is quadratic in the alphabet size. -/
theorem length_encode_longCodeGame (t : ℕ) :
    (DKKMS.multWeightedGameEncoding.encode (longCodeGame t)).length
      = (t + 1) * (t + 1) + 4 * t + 42 := by
  have h : DKKMS.multWeightedGameEncoding.encode (longCodeGame t)
      = DKKMS.MultWeightedGame.encode (longCodeGame t) := rfl
  have h1 : ∑ e, (longCodeGame t).leftIdx e = 0 := rfl
  have h2 : ∑ e, (longCodeGame t).rightIdx e = 0 := rfl
  have h3 : ∑ e, (longCodeGame t).mult e = 1 := rfl
  rw [h, DKKMS.MultWeightedGame.encode_length, h1, h2, h3]
  simp only [longCodeGame]
  ring

/-- The single constraint uses the identity permutation. -/
theorem isUniqueGameB_longCodeGame (t : ℕ) : isUniqueGameB (longCodeGame t) = true := by
  rw [ComputableLeaves.isUniqueGameB, decide_eq_true_iff]
  intro e
  refine ⟨fun σ => σ, ?_, ?_⟩
  · intro σ σ'
    simp only [longCodeGame, decide_eq_true_iff]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  · intro σ'
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩, ⟨⟨σ', rfl⟩⟩⟩

/-- The constant zero labeling satisfies the identity game. -/
theorem longCodeGame_yes (t : ℕ) : (longCodeGame t).toWeighted.Yes 1 := by
  refine ⟨⟨fun _ => ⟨0, Nat.zero_lt_succ t⟩, fun _ => ⟨0, Nat.zero_lt_succ t⟩⟩, ?_⟩
  refine le_of_eq ?_
  refine (DKKMS.WeightedGame.value_eq_one_of_forall _ (fun e _ => ?_)).symm
  show (longCodeGame t).acc e ⟨0, Nat.zero_lt_succ t⟩ ⟨0, Nat.zero_lt_succ t⟩ = true
  rfl

theorem exists_bounded_unique_yes (K : ℕ) (hK : 1 ≤ K) :
    ∃ Q : MultWeightedGame,
      Q.sA ≤ K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.Yes (1 / 2) := by
  refine ⟨longCodeGame 0, hK, (isUniqueGameB_iff _).mp (isUniqueGameB_longCodeGame 0), ?_⟩
  obtain ⟨assignment, hval⟩ := longCodeGame_yes 0
  exact ⟨assignment, by linarith⟩

theorem polyBounded_length_encode_longCodeGame :
    PolyBounded id (fun t => (longCodeGame t).encode.length) := by
  have h : PolyBounded id (fun t : ℕ => (t + 1) * (t + 1) + 4 * t + 42) :=
    (((PolyBounded.self.add (.const 1)).mul (PolyBounded.self.add (.const 1))).add
      ((PolyBounded.const 4).mul .self)).add (.const 42)
  change PolyBounded id (fun t => (multWeightedGameEncoding.encode (longCodeGame t)).length)
  simpa only [length_encode_longCodeGame] using h

variable (q δ eta : ℚ) (c : ℕ)
  (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) (heta : (0 : ℝ) < (eta : ℝ))

theorem two_pow_le_koGraphComputable_longCodeGame (t : ℕ) :
    2 ^ (t + 1) ≤ (koGraphComputable (longCodeGame t) q δ eta c hq0 hq1 heta).n := by
  have huniq := isUniqueGameB_longCodeGame t
  have hnonzero : (longCodeGame t).sA ≠ 0 := by simp
  rw [koGraphComputable_eq_main _ _ _ _ _ _ _ _ hnonzero huniq, koGraphMainC, koGraphAt_n]
  change _ ≤ Fintype.card (Fin (nMainC (longCodeGame t) c ⌈1 / δ⌉₊ huniq) ×
    (koKernelC (nMainC (longCodeGame t) c ⌈1 / δ⌉₊ huniq) eta).Carrier)
  rw [Fintype.card_prod, Fintype.card_fin, card_koKernelC]
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
  rw [nMainC_card, longCodeGame_nB, longCodeGame_sA, Nat.one_mul]
  exact Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) (two_le_dupAt _))

/-- The adjacency table alone has at least `4 ^ (t + 1)` bits. -/
theorem four_pow_le_length_encode_koGraphComputable_longCodeGame (t : ℕ) :
    4 ^ (t + 1) ≤
      (Hardness.BundledGraph.encode (koGraphComputable (longCodeGame t) q δ eta c hq0 hq1 heta)).length := by
  let G := koGraphComputable (longCodeGame t) q δ eta c hq0 hq1 heta
  have h := two_pow_le_koGraphComputable_longCodeGame q δ eta c hq0 hq1 heta t
  calc
    4 ^ (t + 1) = (2 : ℕ) ^ (t + 1) * 2 ^ (t + 1) := by rw [← Nat.mul_pow]
    _ ≤ G.n * G.n := Nat.mul_le_mul h h
    _ ≤ (Hardness.BundledGraph.encode G).length := by
      simp [Hardness.BundledGraph.encode, Hardness.BundledGraph.edgeBits, length_unary]

/-- The unrestricted map has no polynomial bound for its explicit graph encoding. -/
theorem koGraphComputable_encodedLength_not_polyBounded :
    ¬ PolyBounded (fun Q : MultWeightedGame => Q.encode.length)
      (fun Q => (Hardness.BundledGraph.encode (koGraphComputable Q q δ eta c hq0 hq1 heta)).length) :=
  ForMathlib.not_polyBounded_of_exponential_family longCodeGame (by decide : 1 < 4)
    polyBounded_length_encode_longCodeGame fun t =>
      (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ t)).trans
        (four_pow_le_length_encode_koGraphComputable_longCodeGame q δ eta c hq0 hq1 heta t)

theorem not_computableInPolyTime_koGraphComputable :
    ¬ ComputableInPolyTime (fun Q => koGraphComputable Q q δ eta c hq0 hq1 heta)
      multWeightedGameEncoding.embedding Hardness.bundledGraphEncoding.embedding := by
  intro h
  exact koGraphComputable_encodedLength_not_polyBounded q δ eta c hq0 hq1 heta h.polyBounded_length

/-- Even agreement only on YES unique games forces superpolynomial output length. -/
theorem not_computableInPolyTime_write_koGraphComputable_on_yes {write : List Bool → List Bool}
    (hwrite : ∀ Q : MultWeightedGame, Q.toWeighted.IsUniqueGame → Q.toWeighted.Yes (1 / 2) →
      write Q.encode = Hardness.BundledGraph.encode (koGraphComputable Q q δ eta c hq0 hq1 heta)) :
    ¬ ComputableInPolyTime write encBits encBits := by
  intro hpoly
  refine ForMathlib.not_polyBounded_of_exponential_family
    (size := List.length) (cost := fun w => (write w).length)
    (fun t => (longCodeGame t).encode) (by decide : 1 < 4)
    polyBounded_length_encode_longCodeGame ?_ hpoly.polyBounded_length
  intro t
  obtain ⟨assignment, hval⟩ := longCodeGame_yes t
  rw [hwrite _ ((isUniqueGameB_iff _).mp (isUniqueGameB_longCodeGame t))
    ⟨assignment, by linarith⟩]
  exact (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ t)).trans
    (four_pow_le_length_encode_koGraphComputable_longCodeGame q δ eta c hq0 hq1 heta t)

end UniqueGames.KhotODonnell
