module

public import KakeyaProof.Maximal
public import Mathlib.Tactic.NormNum

@[expose] public section



noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

lemma linear_cost (k : ℕ) : (k:ℝ) ≤ 2 * ((5:ℝ)/4)^k := by
  by_cases hk : k < 4
  · have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  have h : 4 ≤ k := by omega
  clear hk
  induction k, h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h4 : (4:ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ, Nat.cast_succ]
    linarith

lemma universal_cost {m d n : ℕ} (hn : n = m+1+d) :
    chartConstant m d n ≤ (5 * Real.exp 1)^n := by
  have hk : ((m+1:ℕ):ℝ) ≤ 2 * ((5:ℝ)/4)^n :=
    (linear_cost (m+1)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
  have he : sliceCost m ≤ 2 * Real.exp 1 := min_le_right _ _
  have hs := sliceCost_pos m
  unfold chartConstant
  calc
    _ ≤ (2 * Real.exp 1)^n * (2 * ((5:ℝ)/4)^n) * 2^m * 2^d := by gcongr
    _ = (2 * Real.exp 1)^n * ((5:ℝ)/4)^n * 2^n := by
      have e : (2:ℝ)^n = 2^m * 2 * 2^d := by rw [hn,pow_add,pow_succ]
      rw [e]
      ring
    _ = _ := by rw [← mul_pow, ← mul_pow]; ring
end FiniteKakeya
