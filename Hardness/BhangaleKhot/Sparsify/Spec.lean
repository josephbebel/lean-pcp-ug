import Hardness.BhangaleKhot.Sparsify.Enc

/-!
# The post-processing in plain arithmetic

Natural-number characterizations of everything `sparsifyFn` computes, the specification against
which the polynomial-time functions of `Hardness.BhangaleKhot.Sparsify.FP` are checked:

* `coinsOf_val`: number `s` of sample `t` is `Σ_{i<k} ρ[i + k (s + 3t)] 2^i`, `k = bitsPer`;
* `mod_sum_pow`: its residue mod `n` is `(Σ_i ρ[…] (2^i mod n)) mod n`;
* `selC_val`: the selected constraint is `#{c' < nC | Σ_{c'' ≤ c'} cmult c'' ≤ x mod Σ cmult}`;
* `vOf_val`: copy `⟨v, i⟩` is vertex `Σ_{w < v} copies w + i`;
* `encode_outGraph`: the output encoding is `pair (unary (N+2))` of the bit table
  `i ↦ specBit (i / (N+2)) (i % (N+2))`, where `specBit` speaks only of the sample endpoints
  `sIdx t j` as numbers.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.Sparsify

open Finset UniqueGames.DKKMS BhangaleKhot.Poly.Apps

variable (P : Params) (T : WeightedTupleInstance)

/-! ## Coins -/

theorem coinsOf_val (ρ : List Bool) (t : Fin (nSamples P T)) (s : Fin 3) :
    ((coinsOf P T ρ t s : Fin _) : ℕ)
      = ∑ i ∈ range (bitsPer P T),
          (UniqueGames.DKKMS.bitAt ρ (i + bitsPer P T * (s + 3 * t))).toNat * 2 ^ i := by
  show ((finFunctionFinEquiv (fun i : Fin (bitsPer P T) =>
      finTwoEquiv.symm (UniqueGames.DKKMS.bitAt ρ (finProdFinEquiv (finProdFinEquiv (t, s), i))))) : ℕ) = _
  rw [finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (UniqueGames.DKKMS.bitAt ρ (i + bitsPer P T * (s + 3 * t))).toNat * 2 ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  cases UniqueGames.DKKMS.bitAt ρ (i + bitsPer P T * (s + 3 * t)) <;> rfl

theorem mod_sum_pow (k n : ℕ) (b : ℕ → Bool) :
    (∑ i ∈ range k, (b i).toNat * 2 ^ i) % n = (∑ i ∈ range k, (b i).toNat * (2 ^ i % n)) % n := by
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (range k) n (fun i => (b i).toNat * (2 ^ i % n))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Nat.mul_mod_mod _ _ _).symm

/-! ## The selected constraint -/

/-- `cmult` on `ℕ` indices (`0` out of range). -/
def cmN (c : ℕ) : ℕ := if h : c < T.nC then T.cmult ⟨c, h⟩ else 0

theorem getElem_flatMap_replicate (f : ℕ → ℕ) :
    ∀ (n y : ℕ) (hy : y < ((List.range n).flatMap fun c => List.replicate (f c) c).length),
      ((List.range n).flatMap fun c => List.replicate (f c) c)[y]
        = ((range n).filter fun c => ∑ c' ∈ range (c + 1), f c' ≤ y).card := by
  intro n
  induction n with
  | zero => intro y hy; simp at hy
  | succ n ih =>
    intro y hy
    have hsplit : ((List.range (n + 1)).flatMap fun c => List.replicate (f c) c)
        = ((List.range n).flatMap fun c => List.replicate (f c) c) ++ List.replicate (f n) n := by
      rw [List.range_succ, List.flatMap_append]; simp
    have hlen : ∀ m, ((List.range m).flatMap fun c => List.replicate (f c) c).length
        = ∑ c ∈ range m, f c := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_range_succ]
        simp
    simp only [hsplit]
    rw [range_add_one, filter_insert]
    by_cases hy' : y < ((List.range n).flatMap fun c => List.replicate (f c) c).length
    · rw [List.getElem_append_left hy', ih y hy']
      rw [hlen] at hy'
      have : ¬ (∑ c' ∈ range (n + 1), f c' ≤ y) := by
        rw [sum_range_succ]; omega
      rw [if_neg this]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      rw [hlen] at hy'
      have hlt : y < ∑ c ∈ range (n + 1), f c := by
        have := hy; rw [hsplit, List.length_append, hlen, List.length_replicate,
          ← sum_range_succ] at this; exact this
      have hn : ¬ (∑ c' ∈ range (n + 1), f c' ≤ y) := by omega
      have hall : ∀ c ∈ range n, ∑ c' ∈ range (c + 1), f c' ≤ y := by
        intro c hc
        have hc' := mem_range.1 hc
        have : ∑ c' ∈ range (c + 1), f c' ≤ ∑ c' ∈ range n, f c' :=
          sum_le_sum_of_subset (range_subset_range.2 (by omega))
        omega
      rw [if_neg hn, filter_true_of_mem hall, card_range]

theorem units_map_val :
    (units T).map Fin.val = (List.range T.nC).flatMap fun c => List.replicate (cmN T c) c := by
  unfold units
  rw [List.map_flatMap]
  conv_rhs => rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext c
  rw [List.map_replicate]
  simp [cmN, c.2]

theorem sum_cmN : ∑ c ∈ range T.nC, cmN T c = ctot T := by
  rw [ctot, ← Fin.sum_univ_eq_sum_range]
  simp [cmN]

/-- **The selected constraint, as a count**: `selC T x` is the number of `c < nC` with
`Σ_{c' ≤ c} cmult c' ≤ x mod Σ cmult`. -/
theorem selC_val (x : ℕ) :
    (selC T x : ℕ) = ((range T.nC).filter fun c =>
        ∑ c' ∈ range (c + 1), cmN T c' ≤ x % ctot T).card := by
  have hlt : x % ctot T < (units T).length := by
    rw [length_units]; exact Nat.mod_lt _ (ctot_pos T)
  have h1 : (selC T x : ℕ) = ((units T).map Fin.val)[x % ctot T]'(by simpa using hlt) := by
    simp [selC]
  rw [h1]
  have := getElem_flatMap_replicate (cmN T) T.nC (x % ctot T) (by
    rw [← units_map_val]; simpa using hlt)
  rw [← this]
  congr 1
  exact units_map_val T

/-! ## Vertex numbering -/

/-- `copies` on `ℕ` indices. -/
def copiesN (v : ℕ) : ℕ := if h : v < T.nV then copies P T ⟨v, h⟩ else 0

/-- The first vertex number of the copies of `v`. -/
def offset (v : ℕ) : ℕ := ∑ w ∈ range v, copiesN P T w

theorem vOf_val (u : Copy P T) : (vOf P u : ℕ) = offset P T u.1 + u.2 := by
  have h := finSigmaFinEquiv_apply (m := T.nV) (n := copies P T) u
  show (finSigmaFinEquiv (n := copies P T) u : ℕ) = _
  rw [h, offset]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (copiesN P T)]
  refine Fintype.sum_congr _ _ fun w => ?_
  have hw : (w : ℕ) < T.nV := by have := w.2; have := u.1.2; omega
  simp [copiesN, hw, Fin.castLE]

theorem nCopies_eq : nCopies P T = offset P T T.nV := by
  simp only [nCopies, offset]
  rw [← Fin.sum_univ_eq_sum_range (copiesN P T)]
  simp [copiesN]

/-! ## The output -/

variable {T}

/-- Endpoint `j` of sample `t`, as a vertex number. -/
def sIdx (hk : T.k = 2) (ω : Coins P T) (t : Fin (nSamples P T)) (j : Bool) : ℕ :=
  if j then (vOf P (sample P hk (ω t)).2 : ℕ) else (vOf P (sample P hk (ω t)).1 : ℕ)

open Classical in
/-- The sample degree of a vertex number. -/
def degN (hk : T.k = 2) (ω : Coins P T) (u : ℕ) : ℕ :=
  (univ.filter fun t => sIdx P hk ω t false ≠ sIdx P hk ω t true ∧
    (sIdx P hk ω t false = u ∨ sIdx P hk ω t true = u)).card

/-- The output bit at `(x, y)`. -/
def specBit (hk : T.k = 2) (ω : Coins P T) (x y : ℕ) : Prop :=
  (x = nCopies P T ∧ y = nCopies P T + 1) ∨
    ∃ t, sIdx P hk ω t false ≠ sIdx P hk ω t true ∧
      degN P hk ω (sIdx P hk ω t false) ≤ P.Dmax ∧ degN P hk ω (sIdx P hk ω t true) ≤ P.Dmax ∧
      sIdx P hk ω t false = x ∧ sIdx P hk ω t true = y

theorem deg2_eq_degN (hk : T.k = 2) (ω : Coins P T) (u : Copy P T) :
    deg2 P hk ω u = degN P hk ω (vOf P u) := by
  classical
  unfold deg2 degN
  congr 1
  refine filter_congr fun t _ => ?_
  simp only [Hits, sIdx, Bool.false_eq_true, if_false, if_true]
  have hi := (vOf_injective P (T := T))
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (hi (Fin.ext h)), ?_⟩
    rcases h2 with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h]), ?_⟩
    rcases h2 with h | h
    · exact Or.inl (hi (Fin.ext h))
    · exact Or.inr (hi (Fin.ext h))

theorem mem_outEdges_iff (hk : T.k = 2) (ω : Coins P T)
    (e : Fin (nCopies P T + 2) × Fin (nCopies P T + 2)) :
    e ∈ outEdges P hk ω ↔ specBit P hk ω e.1 e.2 := by
  classical
  rw [mem_outEdges]
  have hi := (vOf_injective P (T := T))
  constructor
  · rintro (h | ⟨q, hq, h⟩)
    · left; rw [h]; simp [gadget]
    · right
      obtain ⟨hq2, hb1, hb2⟩ := mem_filter.1 hq
      obtain ⟨hqi, hne⟩ := mem_filter.1 hq2
      obtain ⟨t, -, rfl⟩ := mem_image.1 hqi
      refine ⟨t, fun h' => hne (hi (Fin.ext h')), ?_, ?_, ?_, ?_⟩
      · simp only [sIdx, Bool.false_eq_true, if_false]
        rw [← deg2_eq_degN]; exact not_lt.1 hb1
      · simp only [sIdx, if_true]
        rw [← deg2_eq_degN]; exact not_lt.1 hb2
      · simp [sIdx, ← h]
      · simp [sIdx, ← h]
  · rintro (⟨h1, h2⟩ | ⟨t, hne, hd1, hd2, h1, h2⟩)
    · left
      apply Prod.ext <;> apply Fin.ext <;> simp [gadget, h1, h2]
    · right
      refine ⟨sample P hk (ω t), mem_filter.2 ⟨mem_filter.2 ⟨mem_image.2 ⟨t, mem_univ _, rfl⟩,
        fun h => hne (by simp [sIdx, h])⟩, ?_, ?_⟩, ?_⟩
      · rw [Bad, deg2_eq_degN]; simp only [sIdx, Bool.false_eq_true, if_false] at hd1; omega
      · rw [Bad, deg2_eq_degN]; simp only [sIdx, if_true] at hd2; omega
      · apply Prod.ext <;> apply Fin.ext
        · simpa [sIdx] using h1
        · simpa [sIdx] using h2

open Classical in
/-- **The output encoding as a bit table.** -/
theorem encode_outGraph (hk : T.k = 2) (ω : Coins P T) :
    bundledGraphEncoding.encode (outGraph P hk ω)
      = wirePair (unary (nCopies P T + 2))
          (List.ofFn fun i : Fin ((nCopies P T + 2) * (nCopies P T + 2)) =>
            decide (specBit P hk ω (i / (nCopies P T + 2)) (i % (nCopies P T + 2)))) := by
  show wirePair (unary (nCopies P T + 2)) (BundledGraph.edgeBits (outGraph P hk ω)) = _
  congr 1
  unfold BundledGraph.edgeBits
  refine List.ofFn_inj.2 (funext fun i => ?_)
  rw [decide_eq_decide]
  exact mem_outEdges_iff P hk ω (finProdFinEquiv.symm i)

end Hardness.BhangaleKhot.Sparsify
