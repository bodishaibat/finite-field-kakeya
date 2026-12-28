module

public import KakeyaProof.Absolute

@[expose] public section

/-
Comparison with an expanded statement.
-/

noncomputable section
open scoped Classical
open Finset
attribute [local instance] FiniteKakeya.dirCount

theorem expanded_estimate (K : Type) [Field K] [Fintype K]
    {V : Type} [AddCommGroup V] [Module K V] [Fintype V]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hV : Module.finrank K V = n) (f : V → ℝ) :
    (∑ U : {S : Submodule K V // Module.finrank K S = k},
        (univ.sup' univ_nonempty (fun a : V => ∑ z : U.val, |f (a + (z : V))|)) ^ n) ≤
    (Fintype.card {S : Submodule K V // Module.finrank K S = k} : ℝ) *
      ((5 * Real.exp 1)^n * (∑ v, |f v| ^ ((n:ℝ) / k)) ^ k) := by
  have H := FiniteKakeya.finite_eot K hk hkn hV f
  have HH : FiniteKakeya.chartConstant (k-1) (n-k) n ≤ (5 * Real.exp 1)^n := FiniteKakeya.universal_cost (by omega)
  refine H.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right HH ?_) (by positivity))
  exact pow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _

#check @expanded_estimate
#print axioms expanded_estimate
