module

public import KakeyaProof.Interpolate

@[expose] public section

/-
Finite exponents in the Ellenberg-Oberlin-Tao range.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical
attribute [local instance] dirCount

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
variable {k n : ℕ}

theorem total_norm {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (a : Grass K V k → V)
    (W : ℝ) (h : ∀ g : V → ℝ, (∀ v, 0 ≤ g v) → (∑ v, g v ^ p = 1) →
        (∑ U : Grass K V k, massOn g U (a U) ^ s) ≤ W) :
    (∑ U : Grass K V k, massOn f U (a U) ^ s) ≤ W * (∑ v, f v ^ p) ^ (s/p) := by
  let Z := ∑ v, f v ^ p
  have hZ : 0 ≤ Z := sum_nonneg fun v _ => Real.rpow_nonneg (hf _) _
  by_cases hz : Z = 0
  · have hf0 v : f v = 0 := by
      have hu : f v ^ p ≤ Z :=
        single_le_sum (f := fun i => f i ^ p) (fun i _ => Real.rpow_nonneg (hf i) _)
          (mem_univ v)
      exact (Real.rpow_eq_zero (hf v) hp.ne').mp
        (le_antisymm (hu.trans hz.le) (Real.rpow_nonneg (hf _) _))
    rw [show ∑ v, f v ^ p = 0 from hz]
    simp only [massOn, hf0,sum_const_zero, Real.zero_rpow hs.ne',
               Real.zero_rpow (div_pos hs hp).ne',mul_zero,le_refl]
  let c := Z ^ p⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos (lt_of_le_of_ne hZ (Ne.symm hz)) _
  let g v := f v / c
  have hg v : 0 ≤ g v := div_nonneg (hf v) hc.le

  have hgu : ∑ v, g v ^ p = 1 := by
    simp only [g,fun i => Real.div_rpow (hf i) hc.le p,← sum_div]
    rw [show c ^ p = Z from Real.rpow_inv_rpow hZ hp.ne']
    exact div_self hz
  have H := h g hg hgu
  have hU (U : Grass K V k) : massOn g U (a U) ^ s = massOn f U (a U) ^ s / c ^ s := by
    have h0 : 0 ≤ massOn f U (a U) := sum_nonneg fun _ _ => hf _
    unfold massOn g
    rw [← sum_div]
    exact Real.div_rpow h0 hc.le s
  simp only [hU,← sum_div] at H
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hc s)] at H
  rwa [show c ^ s = Z ^ (s/p) by rw [show s/p = p⁻¹*s by ring,Real.rpow_mul hZ]] at H

variable (K) [Fintype K]

theorem finite_eot_range (hk : 0 < k) (hkn : k < n) (hV : Module.finrank K V = n)
    {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) (hp' : p ≤ (n:ℝ)/k)
    (hs' : s*(p-1) ≤ ((n:ℝ)-k)*p) (f : V → ℝ) :
    (∑ U : Grass K V k, score K (fun v => |f v|) U ^ s) ≤
      (Fintype.card (Grass K V k) : ℝ) * (5 * Real.exp 1)^s *
      (∑ v, |f v| ^ p) ^ (s/p) := by
  obtain ⟨a,ha⟩ := scores_attained K (k := k) (fun v => |f v|)
  simp_rw [ha]
  exact total_norm hs (zero_lt_one.trans_le hp) _ (fun x => abs_nonneg (f x)) a _
    (fun g hg hu => interpolated_unit hk hkn hV hs.le hp hp' hs' g hg hu a)


omit [Fintype K] in
theorem finite_eot_infty (f : V → ℝ) (U : Grass K V k) :
    score K (fun v => |f v|) U ≤ ∑ v, |f v| := by
  obtain ⟨a,ha⟩ := scores_attained K (k := k) (fun v => |f v|)
  rw [ha]
  exact subset_mass _ (fun v => abs_nonneg (f v)) U (a U)

end FiniteKakeya
