import PCP.HarshaSudan.Encoded.FrontierCNFParser

namespace PCP.HarshaSudan

/-- A three-literal source formula uses at most fourteen times its squared source size
in bits. Each token occupies two bits. -/
theorem frontierClauseListTokens_bitLength_le (clauses : List FrontierCNFClause)
    (h3 : ∀ c ∈ clauses, c.length = 3) :
    2 * (frontierClauseListTokens clauses).length ≤
      14 * frontierSourceSize (clauses.map (List.map Prod.snd)) ^ 2 := by
  let vars := (clauses.map (List.map Prod.snd)).flatten
  let M := vars.foldl max 0
  have hmax (xs : List ℕ) (seed x : ℕ) (hx : x ∈ xs) :
      x ≤ xs.foldl max seed := by
    induction xs generalizing seed with
    | nil => simp at hx
    | cons a xs ih =>
      simp only [List.mem_cons, List.foldl_cons] at hx ⊢
      rcases hx with rfl | hx
      · have hseed (ys : List ℕ) (s : ℕ) : s ≤ ys.foldl max s := by
          induction ys generalizing s with
          | nil => exact le_rfl
          | cons b ys ih =>
            exact (le_max_left s b).trans (ih (max s b))
        exact (le_max_right seed x).trans (hseed xs _)
      · exact ih _ hx
  have hclause (c : FrontierCNFClause) (hv : ∀ lit ∈ c, lit.2 ≤ M) :
      (c.flatMap frontierSignedLiteralTokens).length ≤ c.length * (M + 2) := by
    induction c with
    | nil => simp
    | cons lit c ih =>
      have hl := hv lit (by simp)
      have hc := ih fun a ha => hv a (List.mem_cons_of_mem _ ha)
      have hlen : (frontierSignedLiteralTokens lit).length = lit.2 + 2 := by
        simp [frontierSignedLiteralTokens]
      rw [List.flatMap_cons, List.length_append, hlen, List.length_cons, Nat.succ_mul]
      omega
  have hrows (rows : List FrontierCNFClause) (hsub : ∀ c ∈ rows, c ∈ clauses) :
      (frontierClauseListTokens rows).length ≤ rows.length * (3 * M + 7) := by
    induction rows with
    | nil => simp [frontierClauseListTokens]
    | cons c rows ih =>
      have hc := hsub c (by simp)
      have htail := ih fun d hd => hsub d (List.mem_cons_of_mem _ hd)
      have hb := hclause c fun lit hl =>
        hmax vars 0 lit.2 (List.mem_flatten.mpr
          ⟨c.map Prod.snd, List.mem_map.mpr ⟨c, hc, rfl⟩, List.mem_map.mpr ⟨lit, hl, rfl⟩⟩)
      rw [h3 c hc] at hb
      change ((c.flatMap frontierSignedLiteralTokens ++ [(true, false)]) ++
        frontierClauseListTokens rows).length ≤ (rows.length + 1) * (3 * M + 7)
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul, Nat.one_mul]
      omega
  rw [frontierSourceSize, List.length_map]
  change 2 * (frontierClauseListTokens clauses).length ≤ 14 * (M + clauses.length + 2) ^ 2
  calc
    2 * (frontierClauseListTokens clauses).length ≤ clauses.length * (6 * M + 14) := by
      have hb := Nat.mul_le_mul_left 2 (hrows clauses fun _ h => h)
      convert hb using 1 <;> ring
    _ ≤ (M + clauses.length + 2) * (14 * (M + clauses.length + 2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = 14 * (M + clauses.length + 2) ^ 2 := by ring

end PCP.HarshaSudan
