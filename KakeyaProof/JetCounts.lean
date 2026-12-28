module

public import KakeyaProof.Radix
public import KakeyaProof.Spread

@[expose] public section

/-
Comparing scaled point and direction counts.
-/

noncomputable section
namespace FiniteKakeya.Jet
open Finset Family
open scoped Classical

variable {I K : Type} [Fintype I] [Field K] [Fintype K]

lemma scaled_upper (I : Type) [Fintype I] (v h : ℕ) :
    (Fintype.card I).factorial * Fintype.card (Simplex I (h*v)) ≤
       ((h + Fintype.card I) * v) ^ (Fintype.card I) := by
  by_cases hv : v = 0
  · rw [hv,mul_zero,simplex_zero,mul_zero]
    exact Nat.zero_le _
  apply (simplex_upper _ _).trans
  apply Nat.pow_le_pow_left
  rw [add_mul]
  have h' := Nat.le_mul_of_pos_right (Fintype.card I) (Nat.pos_of_ne_zero hv)
  omega

theorem compare_rows (M : ℕ) (g : Point I K → ℕ) (b : (I → K) → I → K) :
    let D := Fintype.card (Option I)
    radix K * M^D * (∑ y, mass g b y ^ D) ≤
       (loadSize K I M + D)^D * ∑ p, g p ^ D := by
  let D := Fintype.card (Option I)
  let N u := Fintype.card (Simplex (Option I) u)
  let L := loadSize K I M
  have hh := (prism _).number (prism_fit M g b)
  rw [label_count] at hh

  calc
    _ = radix K * ∑ y, (M*mass g b y)^D := by simp only [mul_pow, ← mul_sum,mul_assoc,D]
    _ ≤ radix K * ∑ y, D.factorial * N (M*mass g b y) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => simplex_lower _ _)
    _ = D.factorial * (radix K * ∑ y, N (M*mass g b y)) := by rw [← mul_sum,mul_left_comm]
    _ ≤ D.factorial * (∑ p, N (L*g p)) := Nat.mul_le_mul_left _ hh
    _ ≤ ∑ p, ((L + D)*g p)^D := by
      rw [mul_sum]
      exact sum_le_sum fun _ _ => scaled_upper _ _ _
    _ = _ := by simp only [mul_pow, ← mul_sum,L,D]

theorem scaled_integers (M : ℕ) (g : Point I K → ℕ) (b : (I → K) → I → K) :
    let D := Fintype.card (Option I)
    (radix K : ℝ) * (∑ y, (mass g b y : ℝ) ^ D) ≤
       ((radix K:ℝ) + (((Fintype.card K - 1)*Fintype.card I + D:ℕ) : ℝ) *
        (1 / ((M:ℝ)+1))) ^ D * ∑ p, (g p:ℝ) ^ D := by
  let D := Fintype.card (Option I)
  let u := (M:ℝ)+1
  let a := (radix K : ℝ)
  let c := (((Fintype.card K - 1)*Fintype.card I + D:ℕ) : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have hc : (a+c*(1/u))*u = ((loadSize K I (M+1) + D:ℕ):ℝ) := by
    rw [add_mul,mul_assoc,one_div,inv_mul_cancel₀ hu.ne',mul_one]
    dsimp only [loadSize,c,u,a]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_assoc]

  change a * _ ≤ (a+c*(1/u)) ^ D * _
  apply (mul_le_mul_iff_left₀ (pow_pos hu D)).mp
  calc
    _ = a * u ^ D * (∑ y, (mass g b y : ℝ) ^ D) := by ring
    _ ≤ ((loadSize K I (M+1) + D:ℕ):ℝ) ^ D * ∑ p, (g p:ℝ) ^ D := by
      unfold a u D
      exact_mod_cast compare_rows (M+1) g b
    _ = _ := by rw [← hc,mul_pow]; ring

end FiniteKakeya.Jet
