module

public import KakeyaProof.FactorialStop
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-
Explicit constants for the graduated slice argument.
-/

noncomputable section
namespace FiniteKakeya
open Finset

/-- The factor gained when the available mass is j times the reference mass. -/
def gain (n k : ℕ) : ℕ →* ℝ where
  toFun j := ((j:ℝ)^n)^((k:ℝ)⁻¹)
  map_one' := by simp
  map_mul' x y := by
    rw [Nat.cast_mul,mul_pow,Real.mul_rpow (by positivity) (by positivity)]

lemma gain_apply (n k j : ℕ) : gain n k j = ((j:ℝ)^n)^((k:ℝ)⁻¹) := rfl

lemma gain_nonneg (n k j : ℕ) : 0 ≤ gain n k j := by
  rw [gain_apply]
  positivity

lemma gain_pow (n j : ℕ) {k : ℕ} (hk : 0 < k) :
    (gain n k j)^k = (j:ℝ)^n := by
  rw [gain_apply,Real.rpow_inv_natCast_pow (by positivity) hk.ne']

lemma gain_mono (n k : ℕ) {x y : ℕ} (h : x ≤ y) :
    gain n k x ≤ gain n k y := by
  rw [gain_apply,gain_apply]
  exact Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by positivity)
     (by exact_mod_cast h) _) (by positivity)

lemma reverse_factorial (r : ℕ) : (∏ i ∈ range r, (r-i)) = r.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, ih, Nat.sub_zero]
    rw [Nat.factorial_succ, Nat.mul_comm]

lemma factorial_estimate (k : ℕ) :
    ((k:ℝ)/Real.exp 1)^k ≤ k.factorial := by
  rw [div_pow,Real.exp_one_pow,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
     (Real.pow_div_factorial_le_exp k (by positivity) k)

lemma gain_large (n : ℕ) {k r : ℕ} (hk : 0 < k) (hr : r ≤ k) :
    ((k:ℝ)/Real.exp 1)^n ≤ gain n k r.factorial * gain n k k ^ (k-r) := by
  have hf : r.factorial * k.descFactorial (k-r) = k.factorial := by
    simpa only [Nat.sub_sub_self hr] using Nat.factorial_mul_descFactorial (Nat.sub_le k r)
  have hb : k.factorial ≤ r.factorial * k ^ (k-r) :=
    hf ▸ Nat.mul_le_mul_left r.factorial (Nat.descFactorial_le_pow k (k-r))
  rw [← map_pow,← map_mul]
  refine le_trans ?_ (gain_mono n k hb)
  apply (pow_le_pow_iff_left₀ (by positivity) (gain_nonneg _ _ _) hk.ne').mp
  rw [gain_pow n _ hk,← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (factorial_estimate k) _


lemma prod_gain (n k r : ℕ) (a : ℝ) :
    (∏ i ∈ range r, gain n k (r-i)*a) =
         gain n k r.factorial * a^r := by
  rw [prod_mul_distrib, ← map_prod, reverse_factorial, prod_const, card_range]

lemma factorial_cancel {r m n d : ℕ} {q a L T μ : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (_hL : 0 ≤ L)
    (he : a^(m+1) = L^n / (q^r)^d) (hr : r ≤ m)
    (ht : gain n (m+1) (m+1) * a * (gain n (m+1) r.factorial * a^r) ≤ T)
    (hμ : gain n (m+1) (m+1) * a ≤ μ) :
    (L * ((m+1:ℕ):ℝ) / Real.exp 1)^n ≤
        (q^(d+1))^r * T * (μ + q⁻¹)^m := by
  let k := m+1
  let W := gain n k k * a
  have hw : 0 ≤ W := mul_nonneg (gain_nonneg _ _ _) ha
  have hh : 0 ≤ gain n k r.factorial := gain_nonneg _ _ _
  have hT : 0 ≤ T := (mul_nonneg hw (mul_nonneg hh (pow_nonneg ha _))).trans ht
  have hm : 0 ≤ μ := hw.trans hμ
  have e : (q^(d+1))^r * (q⁻¹)^r = (q^r)^d := by
    rw [← mul_pow, pow_succ, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one,
         ← pow_mul, ← pow_mul, Nat.mul_comm]
  have e1 : a^k = a * a^r * a^(m-r) := by
    rw [← pow_succ', ← pow_add, show r+1+(m-r)=k by unfold k; omega]
  have e2 : k-r=(m-r)+1 := by unfold k; omega
  have e3 : L^n = a^k * (q^r)^d :=
     (div_eq_iff (by positivity)).mp he.symm
  calc
    _ = ((k:ℝ)/Real.exp 1)^n * a^k * (q^r)^d := by
      rw [mul_div_assoc, mul_pow, e3]
      ring
    _ ≤ gain n k r.factorial * gain n k k^(k-r) * a^k * (q^r)^d := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (gain_large n (Nat.succ_pos m) (by omega))
          (by positivity)) (by positivity)
    _ = (q^(d+1))^r * (W * (gain n k r.factorial * a^r)) *
               (W^(m-r) * (q⁻¹)^r) := by
      rw [e1,e2,pow_succ,← e]
      unfold W
      rw [mul_pow]
      ring
    _ ≤ (q^(d+1))^r * T * ((μ+q⁻¹)^(m-r) * (μ+q⁻¹)^r) := by
      have h1 : W ≤ μ + q⁻¹ := hμ.trans (le_add_of_nonneg_right (by positivity))
      have h2 : q⁻¹ ≤ μ + q⁻¹ := le_add_of_nonneg_left hm
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity))
        (mul_le_mul (pow_le_pow_left₀ hw h1 _) (pow_le_pow_left₀ (by positivity) h2 _)
        (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hr]

end FiniteKakeya
