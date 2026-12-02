import Games.FeigeKilian.McKayWormald.Iteration.CanonicalOccurrences

/-!
# McKay--Wormald: residual-edge product regrouping

This file treats the edge-count part of the product in McKay's Theorems 3.3 and 3.6. Along the
canonical occurrence list of `J` (`mckayWormaldCanonicalEdgeList`), the residual edge-count
factors `M - e(H_l) - 1` multiply to the falling factorial `(M - e(H) - 1)^[e(J)]`
(`mckayWormaldResidualEdgeCountProduct_canonical_eq_descFactorial`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- Reindexes the pairs `(u, v)` with `u < v` by the smaller endpoint `u` and an element `v` of
`Finset.Ioi u`. -/
noncomputable def mckayWormaldRawNonloopCellPairSigmaEquiv (n : ℕ) :
    {uv : Fin n × Fin n // uv.1 < uv.2} ≃
      Σ u : Fin n, {v : Fin n // v ∈ Finset.Ioi u} where
  toFun uv := ⟨uv.1.1, ⟨uv.1.2, (Finset.mem_Ioi).2 uv.2⟩⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, (Finset.mem_Ioi).1 z.2.2⟩
  left_inv uv := by
    rcases uv with ⟨⟨u, v⟩, huv⟩
    rfl
  right_inv z := by
    rcases z with ⟨u, ⟨v, hv⟩⟩
    rfl

theorem mckayWormaldRawNonloopCellPair_sum_eq_nested {n : ℕ}
    (f : Fin n → Fin n → ℕ) :
    (∑ e : {uv : Fin n × Fin n // uv.1 < uv.2}, f e.1.1 e.1.2) =
      ∑ u : Fin n, ∑ v ∈ Finset.Ioi u, f u v := by
  rw [Fintype.sum_equiv (mckayWormaldRawNonloopCellPairSigmaEquiv n)
    (fun e : {uv : Fin n × Fin n // uv.1 < uv.2} => f e.1.1 e.1.2)
    (fun z : Σ u : Fin n, {v : Fin n // v ∈ Finset.Ioi u} => f z.1 z.2.1)]
  · rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro u hu
    change (∑ v : {v : Fin n // v ∈ Finset.Ioi u}, f u v.1) =
      ∑ v ∈ Finset.Ioi u, f u v
    symm
    exact Finset.sum_subtype (p := fun v : Fin n => v ∈ Finset.Ioi u)
      (Finset.Ioi u) (fun v => Iff.rfl) (fun v => f u v)
  · intro ⟨⟨u, v⟩, huv⟩
    rfl

theorem mckayWormaldCanonicalRawEdgeList_length {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) :
    (mckayWormaldCanonicalRawEdgeList J).length =
      mckayWormaldMultigraphEdgeCount J := by
  unfold mckayWormaldCanonicalRawEdgeList mckayWormaldMultigraphEdgeCount
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  simp only [List.length_replicate]
  rw [Finset.sum_map_toList, Finset.sum_map_toList]
  rw [mckayWormaldRawNonloopCellPair_sum_eq_nested]

theorem mckayWormaldLoopSingleEdge_edgeCount_eq_one {n : ℕ} (i : Fin n) :
    mckayWormaldMultigraphEdgeCount (closeSwitchingSingleEdge i i) = 1 := by
  unfold mckayWormaldMultigraphEdgeCount closeSwitchingSingleEdge
  simp
  omega

theorem mckayWormaldPrescribedEdgeMultigraph_edgeCount_eq_one {n : ℕ}
    (e : mckayWormaldPrescribedEdge n) :
    mckayWormaldMultigraphEdgeCount
        (mckayWormaldPrescribedEdgeMultigraph e) = 1 := by
  cases e with
  | inl i => exact mckayWormaldLoopSingleEdge_edgeCount_eq_one i
  | inr e =>
      exact mckayWormaldMultigraphEdgeCount_closeSwitchingSingleEdge_of_lt e.2

theorem mckayWormaldCanonicalEdgeList_length {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) :
    (mckayWormaldCanonicalEdgeList J).length =
      mckayWormaldMultigraphEdgeCount J := by
  simp [mckayWormaldCanonicalEdgeList, mckayWormaldCanonicalRawEdgeList_length]

theorem mckayWormaldEdgeFold_edgeCount {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n))
    (l : List (mckayWormaldPrescribedEdge n)) :
    mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H l) =
      mckayWormaldMultigraphEdgeCount H + l.length := by
  induction l generalizing H with
  | nil => simp [mckayWormaldEdgeFold]
  | cons e es ih =>
      change mckayWormaldMultigraphEdgeCount
        (mckayWormaldEdgeFold
          (mckayWormaldMultigraphAdd H
            (mckayWormaldPrescribedEdgeMultigraph e)) es) = _
      rw [ih, mckayWormaldMultigraphEdgeCount_add,
        mckayWormaldPrescribedEdgeMultigraph_edgeCount_eq_one]
      simp only [List.length_cons]
      omega

/-- The product of the residual edge-count factors `M - e(H_l) - 1` over the suffix `es`, where
`H_l` is `H` with the occurrences of `pre` and of the part of `es` already passed added. -/
def mckayWormaldResidualEdgeCountProduct {n : ℕ} (M : ℕ)
    (H : MckayWormaldMultigraph (Fin n))
    (pre : List (mckayWormaldPrescribedEdge n)) :
    List (mckayWormaldPrescribedEdge n) → ℕ
  | [] => 1
  | e :: es =>
      (M - mckayWormaldMultigraphEdgeCount
        (mckayWormaldEdgeFold H pre) - 1) *
        mckayWormaldResidualEdgeCountProduct M H (pre ++ [e]) es

theorem mckayWormald_mul_descFactorial_sub_one (a k : ℕ) :
    a * (a - 1).descFactorial k = a.descFactorial (k + 1) := by
  cases a with
  | zero => simp
  | succ a =>
      simpa using (Nat.succ_descFactorial_succ a k).symm

/-- The residual edge-count product over `es` is `(M - e(H') - 1)^[length es]`, where
`H' = mckayWormaldEdgeFold H pre`. -/
theorem mckayWormaldResidualEdgeCountProduct_eq_descFactorial {n : ℕ}
    (M : ℕ) (H : MckayWormaldMultigraph (Fin n))
    (pre es : List (mckayWormaldPrescribedEdge n)) :
    mckayWormaldResidualEdgeCountProduct M H pre es =
      (M - mckayWormaldMultigraphEdgeCount
        (mckayWormaldEdgeFold H pre) - 1).descFactorial es.length := by
  induction es generalizing pre with
  | nil => simp [mckayWormaldResidualEdgeCountProduct]
  | cons e es ih =>
      rw [mckayWormaldResidualEdgeCountProduct, ih]
      have hnext := mckayWormaldEdgeFold_append_singleton H pre e
      have hcount := congrArg mckayWormaldMultigraphEdgeCount hnext
      rw [hcount, mckayWormaldMultigraphEdgeCount_add,
        mckayWormaldPrescribedEdgeMultigraph_edgeCount_eq_one]
      have hsub :
          M - (mckayWormaldMultigraphEdgeCount
            (mckayWormaldEdgeFold H pre) + 1) - 1 =
            M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H pre) - 1 - 1 := by
        omega
      rw [hsub, mckayWormald_mul_descFactorial_sub_one]
      simp

/-- Along the canonical list of `J`, the residual edge-count product is the falling factorial
`(M - e(H) - 1)^[e(J)]`. -/
theorem mckayWormaldResidualEdgeCountProduct_canonical_eq_descFactorial
    {n : ℕ} (M : ℕ) (H J : MckayWormaldMultigraph (Fin n)) :
    mckayWormaldResidualEdgeCountProduct M H []
        (mckayWormaldCanonicalEdgeList J) =
      (M - mckayWormaldMultigraphEdgeCount H - 1).descFactorial
        (mckayWormaldMultigraphEdgeCount J) := by
  rw [mckayWormaldResidualEdgeCountProduct_eq_descFactorial]
  simp [mckayWormaldEdgeFold, mckayWormaldCanonicalEdgeList_length]

end
end
end Games.FeigeKilian
