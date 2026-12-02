import Games.FeigeKilian.McKayWormald.Iteration.MultiplicityRegrouping

/-!
# McKay--Wormald: residual-degree regrouping

This file treats the numerator product of the mixed switching chain. A loop at `i` contributes
`choose (k i - h i) 2`, and clearing the factor `2` exposes two successive residual ports at `i`;
a non-loop cell `uv` contributes one residual port at each endpoint. The ordered list is kept
throughout, and only the final product is regrouped by vertex: after multiplying by `2` per loop,
the numerator equals `∏ v, (k v - h v)^[d_J(v)]`, where `d_J` is the degree sequence of `J`
(`mckayWormaldResidualFactorProduct_canonical_eq_degree`). This is the numerator of McKay's
Theorems 3.3 and 3.6.
-/

namespace Games.FeigeKilian
section

open scoped BigOperators

/-- The degree contribution of one prescribed occurrence at `v`: `2` for a loop at `v`, and `1`
for each endpoint of a non-loop cell. -/
def mckayWormaldPrescribedEdgeIncidence {n : ℕ}
    (e : mckayWormaldPrescribedEdge n) (v : Fin n) : ℕ :=
  match e with
  | Sum.inl i => if v = i then 2 else 0
  | Sum.inr q =>
      if v = q.1.1 then 1 else if v = q.1.2 then 1 else 0

/-- The total degree contribution at `v` of a list of prescribed occurrences. -/
def mckayWormaldEdgeListIncidence {n : ℕ}
    (v : Fin n) : List (mckayWormaldPrescribedEdge n) → ℕ
  | [] => 0
  | e :: es =>
      mckayWormaldPrescribedEdgeIncidence e v + mckayWormaldEdgeListIncidence v es

/-- The number of loop occurrences in a list of prescribed occurrences. -/
def mckayWormaldPrescribedEdgeLoopCount {n : ℕ} :
    List (mckayWormaldPrescribedEdge n) → ℕ
  | [] => 0
  | Sum.inl _ :: es => mckayWormaldPrescribedEdgeLoopCount es + 1
  | Sum.inr _ :: es => mckayWormaldPrescribedEdgeLoopCount es

/-- The numerator product over the suffix list, with the prefix `pre` explicit: a loop at `i`
contributes `choose (k i - h i) 2` and a non-loop cell `uv` contributes `(k u - h u) (k v - h v)`,
where `h` is the degree sequence of `H` with the occurrences passed so far added. -/
def mckayWormaldResidualFactorProduct {n : ℕ}
    (k : Fin n → ℕ) (H : MckayWormaldMultigraph (Fin n))
    (pre : List (mckayWormaldPrescribedEdge n)) :
    List (mckayWormaldPrescribedEdge n) → ℕ
  | [] => 1
  | Sum.inl i :: es =>
      Nat.choose
          (k i - mckayWormaldMultigraphDegree
            (mckayWormaldEdgeFold H pre) i) 2 *
        mckayWormaldResidualFactorProduct k H
          (pre ++ ([Sum.inl i] : List (mckayWormaldPrescribedEdge n))) es
  | Sum.inr q :: es =>
      (k q.1.1 - mckayWormaldMultigraphDegree
          (mckayWormaldEdgeFold H pre) q.1.1) *
      (k q.1.2 - mckayWormaldMultigraphDegree
          (mckayWormaldEdgeFold H pre) q.1.2) *
        mckayWormaldResidualFactorProduct k H
          (pre ++ ([Sum.inr q] : List (mckayWormaldPrescribedEdge n))) es

/-- The regrouped form of the numerator: `∏ v, (k v - h v)^[d_l(v)]`, where `h` is the degree
sequence of `mckayWormaldEdgeFold H pre` and `d_l(v)` is the degree contribution of `l` at `v`. -/
def mckayWormaldResidualEndpoint {n : ℕ}
    (k : Fin n → ℕ) (H : MckayWormaldMultigraph (Fin n))
    (pre : List (mckayWormaldPrescribedEdge n))
    (l : List (mckayWormaldPrescribedEdge n)) : ℕ :=
  ∏ v, (k v - mckayWormaldMultigraphDegree
      (mckayWormaldEdgeFold H pre) v).descFactorial
        (mckayWormaldEdgeListIncidence v l)

theorem mckayWormaldUnitDegree_loop {n : ℕ} (i v : Fin n) :
    mckayWormaldMultigraphDegree
        (mckayWormaldPrescribedEdgeMultigraph (Sum.inl i)) v =
      mckayWormaldPrescribedEdgeIncidence (Sum.inl i) v := by
  unfold mckayWormaldMultigraphDegree
    mckayWormaldPrescribedEdgeMultigraph closeSwitchingSingleEdge
    mckayWormaldPrescribedEdgeIncidence
  by_cases hvi : v = i
  · subst v
    simp
  · simp [hvi]

theorem mckayWormaldUnitDegree_nonloop {n : ℕ}
    (q : mckayWormaldNonloopCellPair n) (v : Fin n) :
    mckayWormaldMultigraphDegree
        (mckayWormaldPrescribedEdgeMultigraph (Sum.inr q)) v =
      mckayWormaldPrescribedEdgeIncidence (Sum.inr q) v := by
  unfold mckayWormaldMultigraphDegree
    mckayWormaldPrescribedEdgeMultigraph closeSwitchingSingleEdge
    mckayWormaldPrescribedEdgeIncidence
  have hne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
  by_cases h1 : v = q.1.1
  · subst v
    simp [hne, Ne.symm hne]
  · by_cases h2 : v = q.1.2
    · subst v
      simp [h1, Ne.symm h1]
    · simp [h1, h2]

theorem mckayWormaldEdgeFold_degree {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n))
    (l : List (mckayWormaldPrescribedEdge n)) (v : Fin n) :
    mckayWormaldMultigraphDegree (mckayWormaldEdgeFold H l) v =
      mckayWormaldMultigraphDegree H v + mckayWormaldEdgeListIncidence v l := by
  induction l generalizing H with
  | nil =>
      simp [mckayWormaldEdgeFold, mckayWormaldEdgeListIncidence]
  | cons e es ih =>
      change mckayWormaldMultigraphDegree
        (mckayWormaldEdgeFold
          (mckayWormaldMultigraphAdd H
            (mckayWormaldPrescribedEdgeMultigraph e)) es) v = _
      rw [ih, mckayWormaldMultigraphDegree_add]
      cases e with
      | inl i =>
          rw [mckayWormaldUnitDegree_loop]
          simp only [mckayWormaldEdgeListIncidence]
          omega
      | inr q =>
          rw [mckayWormaldUnitDegree_nonloop]
          simp only [mckayWormaldEdgeListIncidence]
          omega

theorem mckayWormaldResidualBase_loop {n : ℕ}
    (k : Fin n → ℕ) (H : MckayWormaldMultigraph (Fin n))
    (pre : List (mckayWormaldPrescribedEdge n)) (i v : Fin n) :
    k v - mckayWormaldMultigraphDegree
        (mckayWormaldEdgeFold H
          (pre ++ ([Sum.inl i] : List (mckayWormaldPrescribedEdge n)))) v =
      if v = i then
        (k v - mckayWormaldMultigraphDegree
          (mckayWormaldEdgeFold H pre) v) - 2
      else
        k v - mckayWormaldMultigraphDegree
          (mckayWormaldEdgeFold H pre) v := by
  have hfold :=
    mckayWormaldEdgeFold_append_singleton H pre
      (Sum.inl i : mckayWormaldPrescribedEdge n)
  rw [hfold, mckayWormaldMultigraphDegree_add, mckayWormaldUnitDegree_loop]
  by_cases hvi : v = i
  · simp [mckayWormaldPrescribedEdgeIncidence, hvi]
    omega
  · simp [mckayWormaldPrescribedEdgeIncidence, hvi]

theorem mckayWormaldResidualBase_nonloop {n : ℕ}
    (k : Fin n → ℕ) (H : MckayWormaldMultigraph (Fin n))
    (pre : List (mckayWormaldPrescribedEdge n))
    (q : mckayWormaldNonloopCellPair n) (v : Fin n) :
    k v - mckayWormaldMultigraphDegree
        (mckayWormaldEdgeFold H
          (pre ++ ([Sum.inr q] : List (mckayWormaldPrescribedEdge n)))) v =
      if v = q.1.1 then
        (k v - mckayWormaldMultigraphDegree
          (mckayWormaldEdgeFold H pre) v) - 1
      else if v = q.1.2 then
        (k v - mckayWormaldMultigraphDegree
          (mckayWormaldEdgeFold H pre) v) - 1
      else
        k v - mckayWormaldMultigraphDegree
          (mckayWormaldEdgeFold H pre) v := by
  have hfold :=
    mckayWormaldEdgeFold_append_singleton H pre
      (Sum.inr q : mckayWormaldPrescribedEdge n)
  rw [hfold, mckayWormaldMultigraphDegree_add, mckayWormaldUnitDegree_nonloop]
  have hne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
  by_cases h1 : v = q.1.1
  · simp [mckayWormaldPrescribedEdgeIncidence, h1]
    omega
  · by_cases h2 : v = q.1.2
    · simp [mckayWormaldPrescribedEdgeIncidence, h2]
      omega
    · simp [mckayWormaldPrescribedEdgeIncidence, h1, h2]

/-- `2 · choose r 2 = r (r - 1)`. -/
theorem mckayWormaldChooseTwo_mul_two (r : ℕ) :
    2 * Nat.choose r 2 = r * (r - 1) := by
  rw [Nat.choose_two_right, mul_comm]
  exact Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self r)

theorem mckayWormaldLoopResidualFactor (r c : ℕ) :
    2 * Nat.choose r 2 * (r - 2).descFactorial c =
      r.descFactorial (c + 2) := by
  rw [mckayWormaldChooseTwo_mul_two]
  have h :=
    Nat.descFactorial_mul_descFactorial (k := 2) (m := c + 2) (n := r) (by omega)
  have htwo : r.descFactorial 2 = r * (r - 1) := by
    rw [show 2 = 1 + 1 by omega, Nat.descFactorial_succ,
      Nat.descFactorial_succ]
    simp [Nat.descFactorial_zero]
    ac_rfl
  rw [show c + 2 - 2 = c by omega, htwo] at h
  calc
    r * (r - 1) * (r - 2).descFactorial c =
        (r - 2).descFactorial c * (r * (r - 1)) := by ac_rfl
    _ = r.descFactorial (c + 2) := h

theorem mckayWormaldBaseUpdateOne {n : ℕ} (r c : Fin n → ℕ) (i : Fin n) :
    r i * ∏ v, (if v = i then r v - 1 else r v).descFactorial (c v) =
      ∏ v, (r v).descFactorial (if v = i then c v + 1 else c v) := by
  rw [Finset.prod_eq_mul_prod_sdiff_singleton i _ (by simp)]
  conv_rhs =>
    rw [Finset.prod_eq_mul_prod_sdiff_singleton i _ (by simp)]
  have hcurrent :
      r i * (r i - 1).descFactorial (c i) =
        (r i).descFactorial (c i + 1) := by
    have h :=
      Nat.descFactorial_mul_descFactorial (k := 1) (m := c i + 1) (n := r i) (by omega)
    have hone : (r i).descFactorial 1 = r i := Nat.descFactorial_one _
    rw [show c i + 1 - 1 = c i by omega, hone] at h
    simpa [Nat.mul_comm] using h
  simp only [ite_true]
  have hprod :
      (∏ x ∈ (Finset.univ \ {i}),
        (if x = i then r x - 1 else r x).descFactorial (c x)) =
      ∏ x ∈ (Finset.univ \ {i}),
        (r x).descFactorial (if x = i then c x + 1 else c x) := by
    apply Finset.prod_congr rfl
    intro x hx
    have hxi : x ≠ i := by
      have hx' := (Finset.mem_sdiff.mp hx).2
      intro h
      exact hx' (by simp [h])
    simp [hxi]
  calc
    r i * ((r i - 1).descFactorial (c i) *
        ∏ x ∈ (Finset.univ \ {i}),
          (if x = i then r x - 1 else r x).descFactorial (c x)) =
        (r i * (r i - 1).descFactorial (c i)) *
          ∏ x ∈ (Finset.univ \ {i}),
            (if x = i then r x - 1 else r x).descFactorial (c x) := by
      ac_rfl
    _ = (r i).descFactorial (c i + 1) *
          ∏ x ∈ (Finset.univ \ {i}),
            (if x = i then r x - 1 else r x).descFactorial (c x) := by
      rw [hcurrent]
    _ = (r i).descFactorial (c i + 1) *
          ∏ x ∈ (Finset.univ \ {i}),
            (r x).descFactorial (if x = i then c x + 1 else c x) := by
      rw [hprod]

theorem mckayWormaldBaseUpdateTwo {n : ℕ} (r c : Fin n → ℕ) (u v : Fin n)
    (huv : u ≠ v) :
    r u * r v *
        ∏ x, (if x = u then r x - 1
          else if x = v then r x - 1 else r x).descFactorial (c x) =
      ∏ x, (r x).descFactorial
        (if x = u then c x + 1 else if x = v then c x + 1 else c x) := by
  let r' : Fin n → ℕ := fun x => if x = u then r x - 1 else r x
  have hv := mckayWormaldBaseUpdateOne r' c v
  have hrv : r' v = r v := by
    simp [r', Ne.symm huv]
  have hbase :
      (∏ x, (if x = v then r' x - 1 else r' x).descFactorial (c x)) =
        ∏ x, (if x = u then r x - 1
          else if x = v then r x - 1 else r x).descFactorial (c x) := by
    apply Finset.prod_congr rfl
    intro x hx
    by_cases hxv : x = v
    · subst x
      simp [r', Ne.symm huv]
    · by_cases hxu : x = u
      · subst x
        simp [r', huv]
      · simp [r', hxv, hxu]
  have hcount :
      (∏ x, (r' x).descFactorial (if x = v then c x + 1 else c x)) =
        ∏ x, (if x = u then r x - 1 else r x).descFactorial
          (if x = v then c x + 1 else c x) := by
    rfl
  have hu := mckayWormaldBaseUpdateOne r
      (fun x => if x = v then c x + 1 else c x) u
  calc
    r u * r v *
        ∏ x, (if x = u then r x - 1
          else if x = v then r x - 1 else r x).descFactorial (c x) =
        r u * (r' v *
          ∏ x, (if x = v then r' x - 1 else r' x).descFactorial (c x)) := by
            rw [hrv, hbase]
            ac_rfl
    _ = r u * ∏ x, (r' x).descFactorial
        (if x = v then c x + 1 else c x) := by
          rw [hv]
    _ = r u * ∏ x, (if x = u then r x - 1 else r x).descFactorial
        (if x = v then c x + 1 else c x) := by
          rw [hcount]
    _ = ∏ x, (r x).descFactorial
          (if x = u then (if x = v then c x + 1 else c x) + 1
            else if x = v then c x + 1 else c x) := by
          rw [hu]
    _ = ∏ x, (r x).descFactorial
          (if x = u then c x + 1
            else if x = v then c x + 1 else c x) := by
          apply Finset.prod_congr rfl
          intro x hx
          by_cases hxu : x = u
          · subst x
            simp [huv]
          · simp [hxu]

theorem mckayWormaldLoopResidualStep {n : ℕ} (r c : Fin n → ℕ) (i : Fin n) :
    2 * Nat.choose (r i) 2 *
        ∏ x, (if x = i then r x - 2 else r x).descFactorial (c x) =
      ∏ x, (r x).descFactorial (if x = i then c x + 2 else c x) := by
  rw [Finset.prod_eq_mul_prod_sdiff_singleton i _ (by simp)]
  conv_rhs =>
    rw [Finset.prod_eq_mul_prod_sdiff_singleton i _ (by simp)]
  have hprod :
      (∏ x ∈ (Finset.univ \ {i}),
        (if x = i then r x - 2 else r x).descFactorial (c x)) =
      ∏ x ∈ (Finset.univ \ {i}),
        (r x).descFactorial (if x = i then c x + 2 else c x) := by
    apply Finset.prod_congr rfl
    intro x hx
    have hxi : x ≠ i := by
      have hx' := (Finset.mem_sdiff.mp hx).2
      intro h
      exact hx' (by simp [h])
    simp [hxi]
  simp only [ite_true]
  calc
    2 * Nat.choose (r i) 2 *
        ((r i - 2).descFactorial (c i) *
          ∏ x ∈ (Finset.univ \ {i}),
            (if x = i then r x - 2 else r x).descFactorial (c x)) =
        (2 * Nat.choose (r i) 2 * (r i - 2).descFactorial (c i)) *
          ∏ x ∈ (Finset.univ \ {i}),
            (if x = i then r x - 2 else r x).descFactorial (c x) := by
      ac_rfl
    _ = (r i).descFactorial (c i + 2) *
          ∏ x ∈ (Finset.univ \ {i}),
            (if x = i then r x - 2 else r x).descFactorial (c x) := by
      rw [mckayWormaldLoopResidualFactor]
    _ = (r i).descFactorial (c i + 2) *
          ∏ x ∈ (Finset.univ \ {i}),
            (r x).descFactorial (if x = i then c x + 2 else c x) := by
      rw [hprod]

theorem mckayWormaldNonloopResidualStep {n : ℕ} (r c : Fin n → ℕ)
    (q : mckayWormaldNonloopCellPair n) :
    r q.1.1 * r q.1.2 *
        ∏ x, (if x = q.1.1 then r x - 1
          else if x = q.1.2 then r x - 1 else r x).descFactorial (c x) =
      ∏ x, (r x).descFactorial
        (if x = q.1.1 then c x + 1
          else if x = q.1.2 then c x + 1 else c x) :=
  mckayWormaldBaseUpdateTwo r c q.1.1 q.1.2 (ne_of_lt q.2)

/-- For any ordered list `l`, `2 ^ (number of loops in l)` times the numerator product equals
the regrouped product `mckayWormaldResidualEndpoint k H pre l`. -/
theorem mckayWormaldResidualFactorProduct_eq_endpoint {n : ℕ}
    (k : Fin n → ℕ) (H : MckayWormaldMultigraph (Fin n))
    (pre : List (mckayWormaldPrescribedEdge n))
    (l : List (mckayWormaldPrescribedEdge n)) :
    2 ^ mckayWormaldPrescribedEdgeLoopCount l *
        mckayWormaldResidualFactorProduct k H pre l =
      mckayWormaldResidualEndpoint k H pre l := by
  induction l generalizing pre with
  | nil =>
      simp [mckayWormaldPrescribedEdgeLoopCount,
        mckayWormaldResidualFactorProduct, mckayWormaldResidualEndpoint,
        mckayWormaldEdgeListIncidence]
  | cons e es ih =>
      cases e with
      | inl i =>
          have hih := ih
            (pre ++ ([Sum.inl i] : List (mckayWormaldPrescribedEdge n)))
          have hih' :
              2 ^ mckayWormaldPrescribedEdgeLoopCount es *
                mckayWormaldResidualFactorProduct k H
                  (pre ++ ([Sum.inl i] : List (mckayWormaldPrescribedEdge n))) es =
              ∏ v, (k v - mckayWormaldMultigraphDegree
                (mckayWormaldEdgeFold H
                  (pre ++ ([Sum.inl i] : List (mckayWormaldPrescribedEdge n)))) v).descFactorial
                    (mckayWormaldEdgeListIncidence v es) := by
            simpa [mckayWormaldResidualEndpoint] using hih
          rw [mckayWormaldPrescribedEdgeLoopCount,
            mckayWormaldResidualFactorProduct, pow_succ]
          unfold mckayWormaldResidualEndpoint mckayWormaldEdgeListIncidence
          have hbase :
              (∏ v, (k v - mckayWormaldMultigraphDegree
                (mckayWormaldEdgeFold H
                  (pre ++ ([Sum.inl i] : List (mckayWormaldPrescribedEdge n)))) v).descFactorial
                    (mckayWormaldEdgeListIncidence v es)) =
              ∏ v, (if v = i then
                  k v - mckayWormaldMultigraphDegree
                    (mckayWormaldEdgeFold H pre) v - 2
                else k v - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) v).descFactorial
                    (mckayWormaldEdgeListIncidence v es) := by
            apply Finset.prod_congr rfl
            intro v hv
            rw [mckayWormaldResidualBase_loop]
          have hcount :
              (∏ v, (k v - mckayWormaldMultigraphDegree
                (mckayWormaldEdgeFold H pre) v).descFactorial
                  (mckayWormaldPrescribedEdgeIncidence (Sum.inl i) v +
                    mckayWormaldEdgeListIncidence v es)) =
              ∏ v, (k v - mckayWormaldMultigraphDegree
                (mckayWormaldEdgeFold H pre) v).descFactorial
                  (if v = i then mckayWormaldEdgeListIncidence v es + 2
                    else mckayWormaldEdgeListIncidence v es) := by
            apply Finset.prod_congr rfl
            intro v hv
            by_cases hvi : v = i
            · subst v
              simp only [mckayWormaldPrescribedEdgeIncidence, ite_true]
              rw [Nat.add_comm]
            · simp only [mckayWormaldPrescribedEdgeIncidence,
                ite_eq_right hvi, Nat.zero_add]
          have hstep := mckayWormaldLoopResidualStep
            (fun v => k v - mckayWormaldMultigraphDegree
              (mckayWormaldEdgeFold H pre) v)
            (fun v => mckayWormaldEdgeListIncidence v es) i
          calc
            2 ^ mckayWormaldPrescribedEdgeLoopCount es * 2 *
                (Nat.choose
                  (k i - mckayWormaldMultigraphDegree
                    (mckayWormaldEdgeFold H pre) i) 2 *
                mckayWormaldResidualFactorProduct k H
                  (pre ++ ([Sum.inl i] : List (mckayWormaldPrescribedEdge n))) es) =
              2 * Nat.choose
                (k i - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) i) 2 *
                (2 ^ mckayWormaldPrescribedEdgeLoopCount es *
                mckayWormaldResidualFactorProduct k H
                  (pre ++ ([Sum.inl i] : List (mckayWormaldPrescribedEdge n))) es) := by
                ac_rfl
            _ = 2 * Nat.choose
                (k i - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) i) 2 *
                ∏ v, (k v - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H
                    (pre ++ ([Sum.inl i] : List (mckayWormaldPrescribedEdge n)))) v).descFactorial
                  (mckayWormaldEdgeListIncidence v es) := by
                rw [hih']
            _ = 2 * Nat.choose
                (k i - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) i) 2 *
                ∏ v, (if v = i then
                  k v - mckayWormaldMultigraphDegree
                    (mckayWormaldEdgeFold H pre) v - 2
                  else k v - mckayWormaldMultigraphDegree
                    (mckayWormaldEdgeFold H pre) v).descFactorial
                  (mckayWormaldEdgeListIncidence v es) := by
                rw [hbase]
            _ = ∏ v, (k v - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) v).descFactorial
                (if v = i then mckayWormaldEdgeListIncidence v es + 2
                  else mckayWormaldEdgeListIncidence v es) := by
                exact hstep
            _ = ∏ v, (k v - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) v).descFactorial
                (mckayWormaldPrescribedEdgeIncidence (Sum.inl i) v +
                  mckayWormaldEdgeListIncidence v es) := by
                rw [hcount]
      | inr q =>
          have hih := ih
            (pre ++ ([Sum.inr q] : List (mckayWormaldPrescribedEdge n)))
          have hih' :
              2 ^ mckayWormaldPrescribedEdgeLoopCount es *
                mckayWormaldResidualFactorProduct k H
                  (pre ++ ([Sum.inr q] : List (mckayWormaldPrescribedEdge n))) es =
              ∏ v, (k v - mckayWormaldMultigraphDegree
                (mckayWormaldEdgeFold H
                  (pre ++ ([Sum.inr q] : List (mckayWormaldPrescribedEdge n)))) v).descFactorial
                    (mckayWormaldEdgeListIncidence v es) := by
            simpa [mckayWormaldResidualEndpoint] using hih
          rw [mckayWormaldPrescribedEdgeLoopCount,
            mckayWormaldResidualFactorProduct]
          unfold mckayWormaldResidualEndpoint mckayWormaldEdgeListIncidence
          have hbase :
              (∏ v, (k v - mckayWormaldMultigraphDegree
                (mckayWormaldEdgeFold H
                  (pre ++ ([Sum.inr q] : List (mckayWormaldPrescribedEdge n)))) v).descFactorial
                    (mckayWormaldEdgeListIncidence v es)) =
              ∏ v, (if v = q.1.1 then
                  k v - mckayWormaldMultigraphDegree
                    (mckayWormaldEdgeFold H pre) v - 1
                else if v = q.1.2 then
                  k v - mckayWormaldMultigraphDegree
                    (mckayWormaldEdgeFold H pre) v - 1
                else k v - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) v).descFactorial
                    (mckayWormaldEdgeListIncidence v es) := by
            apply Finset.prod_congr rfl
            intro v hv
            rw [mckayWormaldResidualBase_nonloop]
          have hcount :
              (∏ v, (k v - mckayWormaldMultigraphDegree
                (mckayWormaldEdgeFold H pre) v).descFactorial
                  (mckayWormaldPrescribedEdgeIncidence (Sum.inr q) v +
                    mckayWormaldEdgeListIncidence v es)) =
              ∏ v, (k v - mckayWormaldMultigraphDegree
                (mckayWormaldEdgeFold H pre) v).descFactorial
                  (if v = q.1.1 then mckayWormaldEdgeListIncidence v es + 1
                    else if v = q.1.2 then mckayWormaldEdgeListIncidence v es + 1
                    else mckayWormaldEdgeListIncidence v es) := by
            apply Finset.prod_congr rfl
            intro v hv
            have hne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
            by_cases h1 : v = q.1.1
            · subst v
              simp only [mckayWormaldPrescribedEdgeIncidence,
                ite_eq_right hne, ite_true]
              rw [Nat.add_comm]
            · by_cases h2 : v = q.1.2
              · subst v
                simp only [mckayWormaldPrescribedEdgeIncidence,
                  ite_eq_right (Ne.symm hne), ite_true]
                rw [Nat.add_comm]
              · simp only [mckayWormaldPrescribedEdgeIncidence,
                  ite_eq_right h1, ite_eq_right h2, Nat.zero_add]
          have hstep := mckayWormaldNonloopResidualStep
            (fun v => k v - mckayWormaldMultigraphDegree
              (mckayWormaldEdgeFold H pre) v)
            (fun v => mckayWormaldEdgeListIncidence v es) q
          calc
            2 ^ mckayWormaldPrescribedEdgeLoopCount es *
                ((k q.1.1 - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) q.1.1) *
                (k q.1.2 - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) q.1.2) *
                mckayWormaldResidualFactorProduct k H
                  (pre ++ ([Sum.inr q] : List (mckayWormaldPrescribedEdge n))) es) =
              (k q.1.1 - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) q.1.1) *
                (k q.1.2 - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) q.1.2) *
                (2 ^ mckayWormaldPrescribedEdgeLoopCount es *
                  mckayWormaldResidualFactorProduct k H
                    (pre ++ ([Sum.inr q] : List (mckayWormaldPrescribedEdge n))) es) := by
                ac_rfl
            _ = (k q.1.1 - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) q.1.1) *
                (k q.1.2 - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) q.1.2) *
                ∏ v, (k v - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H
                    (pre ++ ([Sum.inr q] : List (mckayWormaldPrescribedEdge n)))) v).descFactorial
                  (mckayWormaldEdgeListIncidence v es) := by
                rw [hih']
            _ = (k q.1.1 - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) q.1.1) *
                (k q.1.2 - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) q.1.2) *
                ∏ v, (if v = q.1.1 then
                  k v - mckayWormaldMultigraphDegree
                    (mckayWormaldEdgeFold H pre) v - 1
                else if v = q.1.2 then
                  k v - mckayWormaldMultigraphDegree
                    (mckayWormaldEdgeFold H pre) v - 1
                else k v - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) v).descFactorial
                    (mckayWormaldEdgeListIncidence v es) := by
                rw [hbase]
            _ = ∏ v, (k v - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) v).descFactorial
                (if v = q.1.1 then mckayWormaldEdgeListIncidence v es + 1
                  else if v = q.1.2 then mckayWormaldEdgeListIncidence v es + 1
                  else mckayWormaldEdgeListIncidence v es) := by
                exact hstep
            _ = ∏ v, (k v - mckayWormaldMultigraphDegree
                  (mckayWormaldEdgeFold H pre) v).descFactorial
                (mckayWormaldPrescribedEdgeIncidence (Sum.inr q) v +
                  mckayWormaldEdgeListIncidence v es) := by
                rw [hcount]

/-- The canonical list of `J` has the degree sequence of `J`. -/
theorem mckayWormaldCanonicalEdgeList_incidence_degree {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) (v : Fin n) :
    mckayWormaldEdgeListIncidence v
        (mckayWormaldCanonicalEdgeList J) =
      mckayWormaldMultigraphDegree J v := by
  have hdegree :=
    mckayWormaldEdgeFold_degree
      (mckayWormaldZeroMultigraph (Fin n))
      (mckayWormaldCanonicalEdgeList J) v
  rw [mckayWormaldEdgeFold_canonical_eq_add,
    mckayWormaldMultigraphDegree_add] at hdegree
  have hzero :
      mckayWormaldMultigraphDegree
        (mckayWormaldZeroMultigraph (Fin n)) v = 0 := by
    simp [mckayWormaldMultigraphDegree, mckayWormaldZeroMultigraph]
  rw [hzero] at hdegree
  simpa using hdegree.symm

/-- Along the canonical list of `J`, `2 ^ λ(J)` times the numerator product is
`∏ v, (k v - h v)^[d_J(v)]`, where `λ(J)` is the number of loop occurrences, `h` the degree
sequence of `H` and `d_J` that of `J`. -/
theorem mckayWormaldResidualFactorProduct_canonical_eq_degree {n : ℕ}
    (k : Fin n → ℕ) (H J : MckayWormaldMultigraph (Fin n)) :
    2 ^ mckayWormaldPrescribedEdgeLoopCount
        (mckayWormaldCanonicalEdgeList J) *
        mckayWormaldResidualFactorProduct k H []
          (mckayWormaldCanonicalEdgeList J) =
      ∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
        (mckayWormaldMultigraphDegree J v) := by
  have h := mckayWormaldResidualFactorProduct_eq_endpoint
    k H [] (mckayWormaldCanonicalEdgeList J)
  simp [mckayWormaldResidualEndpoint, mckayWormaldEdgeFold] at h
  convert h using 1
  apply Finset.prod_congr rfl
  intro v hv
  rw [mckayWormaldCanonicalEdgeList_incidence_degree]

end
end Games.FeigeKilian
