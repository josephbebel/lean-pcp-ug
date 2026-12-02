import PCP.BGHSV04.Robustness.SchwartzZippel
import PCP.BGHSV04.Verifier.CommonView

/-!
# Ambient marginals of the algebraic random string

The robustness analysis of §8.1 has the same two steps for each of its tests:

1. a bound independent of the dimension controls the expected local distance by an average over
   the ambient space `F^m` (Claims 8.2, 8.3 and 8.4 all end at `E_x[…]`); and
2. a reindexing turns that ambient average into an average over the verifier's random string
   `AlgebraicTestRandom`, whose Edge and Identity components are last-coordinate fibers.

At ambient dimension one, step 2 is trivial: a fiber is a single point, and the proofs at `m = 1`
perform it with a local equivalence (`eOne : F ≃ (Fin 1 → F)` and `eLast` in
`PCP.BGHSV04.Robustness.TailDistance`).  At
`m ≥ 2` it is a partition argument, the same for every test, and this file proves it once:

* `lastCoordinateFiberAmbientEquiv`: the fibers partition the ambient space,
  `partitionRandom F n × F ≃ (Fin (n+1) → F)`;
* `avg_lastCoordinateFiber_prod_eq` and `avg_avg_lastCoordinateFiber_eq`: the resulting averaging
  identities;
* `avg_algebraicTestRandom_edgeFiber` and `avg_algebraicTestRandom_identityFiber`: the Edge and
  Identity marginals of the random string, from `algebraicTestRandomEquivProduct`; and
* `avg_algebraicTestRandom_edgeFiber_point` and `avg_algebraicTestRandom_identityFiber_point`:
  averaging over the random string and then over a point of the fiber is averaging over `F^{n+1}`.
-/

namespace PCP.BGHSV04
section



noncomputable section

/-! ### The last-coordinate fibers partition the ambient space -/

/-- The last-coordinate fibers of `F^{n+1}`, indexed by their `Fin n → F` prefix, partition the
ambient space.  At `m = 1` this is the equivalence `eLast` built locally in the proofs. -/
def lastCoordinateFiberAmbientEquiv (F : Type*) [Field F] {n : ℕ} :
    partitionRandom F n × F ≃ (Fin (n + 1) → F) where
  toFun := fun p => lastCoordinateFiberPoint p.1 p.2
  invFun := fun x => (lastCoordinatePrefix x, x (Fin.last n))
  left_inv := by
    rintro ⟨edge, t⟩
    refine Prod.ext ?_ ?_
    · funext j
      simp [lastCoordinatePrefix, lastCoordinateFiberPoint]
    · simp [lastCoordinateFiberPoint]
  right_inv := by
    intro x
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [lastCoordinateFiberPoint]
    · simp [lastCoordinatePrefix, lastCoordinateFiberPoint]

/-- Sampling a random last-coordinate fiber and then a random point on it is the same as sampling
a random ambient point. -/
theorem avg_lastCoordinateFiber_prod_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (g : (Fin (n + 1) → F) → ℝ) :
    Probability.avg (fun p : partitionRandom F n × F =>
        g (lastCoordinateFiberPoint p.1 p.2)) = Probability.avg g :=
  Probability.avg_equiv (lastCoordinateFiberAmbientEquiv F) g

/-- The iterated form of `avg_lastCoordinateFiber_prod_eq`. -/
theorem avg_avg_lastCoordinateFiber_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (g : (Fin (n + 1) → F) → ℝ) :
    Probability.avg (fun edge : partitionRandom F n =>
        Probability.avg (fun t : F => g (lastCoordinateFiberPoint edge t))) = Probability.avg g := by
  classical
  have hF : Nonempty F := ⟨0⟩
  have hedge : Nonempty (partitionRandom F n) := ⟨fun _ => 0⟩
  rw [← Probability.avg_prod_eq_avg_avg (fun (edge : partitionRandom F n) (t : F) =>
    g (lastCoordinateFiberPoint edge t))]
  exact avg_lastCoordinateFiber_prod_eq g

/-! ### The Edge and Identity marginals of the algebraic random string -/

section Marginals

variable {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
  {l n h : ℕ} {pivot : Y → Fin (n + 1)}

omit [Fintype F] [DecidableEq F] [Fintype Y] in
/-- Canonical lines exist as soon as the direction index type is nonempty. -/
theorem nonempty_canonicalLineCarrier (pivot : Y → Fin (n + 1)) :
    Nonempty (canonicalLineCarrier (F := F) pivot) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩

omit [Fintype F] [DecidableEq F] in
/-- Zero-Propagation samples exist as soon as there is at least one layer. -/
theorem nonempty_zeroPropagationRandom (hl : 0 < l) :
    Nonempty (zeroPropagationRandom F l (n + 1)) :=
  ⟨⟨0, ⟨⟨0, hl⟩, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩⟩

/-- **The Edge marginal of the random string.**  The random string is a product and the Edge fiber
is one of its factors, so averaging a function of the Edge fiber over the whole random string is
the same as averaging it over the fibers. -/
theorem avg_algebraicTestRandom_edgeFiber (hl : 0 < l)
    (g : partitionRandom F n → ℝ) :
    Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot => g r.edgeFiber) = Probability.avg g := by
  classical
  have hline : Nonempty (canonicalLineCarrier (F := F) pivot) :=
    nonempty_canonicalLineCarrier pivot
  have hzero : Nonempty (zeroPropagationRandom F l (n + 1)) :=
    nonempty_zeroPropagationRandom (F := F) (n := n) hl
  have hpart : Nonempty (partitionRandom F n) := ⟨fun _ => 0⟩
  have hequiv := Probability.avg_equiv
    (algebraicTestRandomEquivProduct (F := F) (Y := Y) (l := l) (n := n) (h := h)
      (pivot := pivot))
    (fun r : AlgebraicTestRandom F Y l n h pivot => g r.edgeFiber)
  rw [← hequiv]
  show Probability.avg (fun p : canonicalLineCarrier (F := F) pivot × partitionRandom F n ×
      zeroPropagationRandom F l (n + 1) × partitionRandom F n => g p.2.1) = Probability.avg g
  rw [Probability.avg_prod_eq_avg_avg (fun (line : canonicalLineCarrier (F := F) pivot)
    (q : partitionRandom F n × zeroPropagationRandom F l (n + 1) × partitionRandom F n) =>
      g q.1)]
  have hinner : ∀ line : canonicalLineCarrier (F := F) pivot,
      Probability.avg (fun q : partitionRandom F n × zeroPropagationRandom F l (n + 1) ×
          partitionRandom F n => g q.1) = Probability.avg g := by
    intro _
    rw [Probability.avg_prod_eq_avg_avg (fun (edge : partitionRandom F n)
      (q : zeroPropagationRandom F l (n + 1) × partitionRandom F n) => g edge)]
    exact congrArg Probability.avg (funext fun edge => Probability.avg_const (g edge))
  rw [show (fun line : canonicalLineCarrier (F := F) pivot =>
      Probability.avg (fun q : partitionRandom F n × zeroPropagationRandom F l (n + 1) ×
        partitionRandom F n => g q.1)) = fun _ => Probability.avg g from funext hinner]
  exact Probability.avg_const _

/-- **The Identity marginal of the random string.**  Averaging a function of the Identity fiber
over the whole random string is the same as averaging it over the fibers. -/
theorem avg_algebraicTestRandom_identityFiber (hl : 0 < l)
    (g : partitionRandom F n → ℝ) :
    Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot => g r.identityFiber) = Probability.avg g := by
  classical
  have hline : Nonempty (canonicalLineCarrier (F := F) pivot) :=
    nonempty_canonicalLineCarrier pivot
  have hzero : Nonempty (zeroPropagationRandom F l (n + 1)) :=
    nonempty_zeroPropagationRandom (F := F) (n := n) hl
  have hpart : Nonempty (partitionRandom F n) := ⟨fun _ => 0⟩
  have hequiv := Probability.avg_equiv
    (algebraicTestRandomEquivProduct (F := F) (Y := Y) (l := l) (n := n) (h := h)
      (pivot := pivot))
    (fun r : AlgebraicTestRandom F Y l n h pivot => g r.identityFiber)
  rw [← hequiv]
  show Probability.avg (fun p : canonicalLineCarrier (F := F) pivot × partitionRandom F n ×
      zeroPropagationRandom F l (n + 1) × partitionRandom F n => g p.2.2.2) = Probability.avg g
  rw [Probability.avg_prod_eq_avg_avg (fun (line : canonicalLineCarrier (F := F) pivot)
    (q : partitionRandom F n × zeroPropagationRandom F l (n + 1) × partitionRandom F n) =>
      g q.2.2)]
  have hinner : ∀ line : canonicalLineCarrier (F := F) pivot,
      Probability.avg (fun q : partitionRandom F n × zeroPropagationRandom F l (n + 1) ×
          partitionRandom F n => g q.2.2) = Probability.avg g := by
    intro _
    rw [Probability.avg_prod_eq_avg_avg (fun (edge : partitionRandom F n)
      (q : zeroPropagationRandom F l (n + 1) × partitionRandom F n) => g q.2)]
    have hinner2 : ∀ edge : partitionRandom F n,
        Probability.avg (fun q : zeroPropagationRandom F l (n + 1) × partitionRandom F n => g q.2) =
          Probability.avg g := by
      intro _
      rw [Probability.avg_prod_eq_avg_avg (fun (_ : zeroPropagationRandom F l (n + 1))
        (idf : partitionRandom F n) => g idf)]
      exact Probability.avg_const _
    rw [show (fun edge : partitionRandom F n =>
        Probability.avg (fun q : zeroPropagationRandom F l (n + 1) × partitionRandom F n => g q.2)) =
      fun _ => Probability.avg g from funext hinner2]
    exact Probability.avg_const _
  rw [show (fun line : canonicalLineCarrier (F := F) pivot =>
      Probability.avg (fun q : partitionRandom F n × zeroPropagationRandom F l (n + 1) ×
        partitionRandom F n => g q.2.2)) = fun _ => Probability.avg g from funext hinner]
  exact Probability.avg_const _

/-- **Ambient reindexing for the Edge test.**  Averaging over the random string a quantity that
depends only on the Edge fiber, and then over a point of that fiber, is the same as averaging over
a uniformly random point of `F^{n+1}`.  At `m = 1` the proofs do this step with `eOne` and
`Probability.avg_const`. -/
theorem avg_algebraicTestRandom_edgeFiber_point (hl : 0 < l)
    (g : (Fin (n + 1) → F) → ℝ) :
    Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        Probability.avg (fun t : F => g (lastCoordinateFiberPoint r.edgeFiber t))) = Probability.avg g := by
  rw [avg_algebraicTestRandom_edgeFiber (F := F) (Y := Y) (h := h) (pivot := pivot) hl
    (fun edge : partitionRandom F n =>
      Probability.avg (fun t : F => g (lastCoordinateFiberPoint edge t)))]
  exact avg_avg_lastCoordinateFiber_eq g

/-- Ambient reindexing for the Identity test: the analogue of
`avg_algebraicTestRandom_edgeFiber_point` for the Identity fiber. -/
theorem avg_algebraicTestRandom_identityFiber_point (hl : 0 < l)
    (g : (Fin (n + 1) → F) → ℝ) :
    Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        Probability.avg (fun t : F => g (lastCoordinateFiberPoint r.identityFiber t))) = Probability.avg g := by
  rw [avg_algebraicTestRandom_identityFiber (F := F) (Y := Y) (h := h) (pivot := pivot) hl
    (fun edge : partitionRandom F n =>
      Probability.avg (fun t : F => g (lastCoordinateFiberPoint edge t)))]
  exact avg_avg_lastCoordinateFiber_eq g

end Marginals

end

end
end PCP.BGHSV04
