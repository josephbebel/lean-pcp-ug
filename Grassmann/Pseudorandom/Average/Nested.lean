import Probability.Average.Lemmas

/-!
# Pulling scalars and sums through nested finite averages

A real scalar factor can be pulled out of three, five, seven or eleven nested uniform averages
`Probability.avg`, and a finite sum commutes with five nested averages. These identities are used
in the three-wise and four-wise Fourier expansions of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators

/-- Pull a scalar through three nested finite uniform averages. -/
theorem avg_three_mul_left {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (c : ℝ) (F : A → B → C → ℝ) :
    Probability.avg (fun a : A =>
      Probability.avg (fun b : B =>
        Probability.avg (fun d : C => c * F a b d))) =
      c * Probability.avg (fun a : A =>
        Probability.avg (fun b : B =>
          Probability.avg (fun d : C => F a b d))) := by
  simp_rw [Probability.avg_mul_left]

/-- Pull a scalar through five nested finite uniform averages. -/
theorem avg_five_mul_left {A B C D E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (c : ℝ) (F : A → B → C → D → E → ℝ) :
    Probability.avg (fun a : A =>
      Probability.avg (fun b : B =>
        Probability.avg (fun d : C =>
          Probability.avg (fun e : D =>
            Probability.avg (fun f : E => c * F a b d e f))))) =
      c * Probability.avg (fun a : A =>
        Probability.avg (fun b : B =>
          Probability.avg (fun d : C =>
            Probability.avg (fun e : D =>
              Probability.avg (fun f : E => F a b d e f))))) := by
  simp_rw [Probability.avg_mul_left]

/-- Pull a scalar through seven nested finite uniform averages. -/
theorem avg_seven_mul_left {A B C D E F G : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [Fintype F] [Fintype G] (r : ℝ) (H : A → B → C → D → E → F → G → ℝ) :
    Probability.avg (fun a : A =>
      Probability.avg (fun b : B =>
        Probability.avg (fun c : C =>
          Probability.avg (fun d : D =>
            Probability.avg (fun e : E =>
              Probability.avg (fun f : F =>
                Probability.avg (fun g : G => r * H a b c d e f g))))))) =
      r * Probability.avg (fun a : A =>
        Probability.avg (fun b : B =>
          Probability.avg (fun c : C =>
            Probability.avg (fun d : D =>
              Probability.avg (fun e : E =>
                Probability.avg (fun f : F =>
                  Probability.avg (fun g : G => H a b c d e f g))))))) := by
  simp_rw [Probability.avg_mul_left]

/-- Pull a scalar through eleven nested finite uniform averages. -/
theorem avg_eleven_mul_left {A B C D E F G H I J K : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [Fintype F] [Fintype G] [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    (r : ℝ) (L : A → B → C → D → E → F → G → H → I → J → K → ℝ) :
    Probability.avg (fun a : A =>
      Probability.avg (fun b : B =>
        Probability.avg (fun c : C =>
          Probability.avg (fun d : D =>
            Probability.avg (fun e : E =>
              Probability.avg (fun f : F =>
                Probability.avg (fun g : G =>
                  Probability.avg (fun h : H =>
                    Probability.avg (fun i : I =>
                      Probability.avg (fun j : J =>
                        Probability.avg (fun k : K => r * L a b c d e f g h i j k))))))))))) =
      r * Probability.avg (fun a : A =>
        Probability.avg (fun b : B =>
          Probability.avg (fun c : C =>
            Probability.avg (fun d : D =>
              Probability.avg (fun e : E =>
                Probability.avg (fun f : F =>
                  Probability.avg (fun g : G =>
                    Probability.avg (fun h : H =>
                      Probability.avg (fun i : I =>
                        Probability.avg (fun j : J =>
                          Probability.avg (fun k : K => L a b c d e f g h i j k))))))))))) := by
  simp_rw [Probability.avg_mul_left]

/-- A finite sum commutes out of five nested finite uniform averages. -/
theorem avg_five_sum_comm
    {ι A B C D E : Type*}
    [Fintype ι] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (F : ι → A → B → C → D → E → ℝ) :
    Probability.avg (fun a : A =>
      Probability.avg (fun b : B =>
        Probability.avg (fun c : C =>
          Probability.avg (fun d : D =>
            Probability.avg (fun e : E => ∑ i : ι, F i a b c d e))))) =
      ∑ i : ι,
        Probability.avg (fun a : A =>
          Probability.avg (fun b : B =>
            Probability.avg (fun c : C =>
              Probability.avg (fun d : D =>
                Probability.avg (fun e : E => F i a b c d e))))) := by
  simp_rw [Probability.avg_sum_comm]

end Grassmann.Pseudorandom
