module

public import KakeyaProof.Chart

@[expose] public section

/-
The finite-field maximal estimate on a graph chart.
The line assumption has the identical probability and counting conventions.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

variable (K : Type) [Field K] (Y : Type) [AddCommGroup Y] [Module K Y]
variable {X : Type} [AddCommGroup X] [Module K X]
variable [Fintype K] [Fintype X] [Fintype Y] [Fintype (X →ₗ[K] Y)]
variable [Fintype (X →ₗ[K] K × Y)]

theorem homogenize {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {X Z : Type}
    [Fintype X] [Fintype Z] (f : X → Z → ℝ) (hf : ∀ x z, 0 ≤ f x z)
    (hu : (∑ x, ∑ z, f x z ^ ((n:ℝ)/k)) ≠ 0) :
    ∃ (g : X → Z → ℝ) (c : ℝ), (∀ x z, 0 ≤ g x z) ∧ (∑ x, ∑ z, g x z ^ n = 1) ∧
      (∀ x z, f x z = c * g x z ^ k) ∧
      c ^ n = (∑ x, ∑ z, f x z ^ ((n:ℝ)/k)) ^ k := by
  let W := ∑ x, ∑ z, f x z ^ ((n:ℝ)/k)
  have hw : 0 ≤ W := sum_nonneg fun x _ => sum_nonneg fun z _ => Real.rpow_nonneg (hf x z) _
  let l := W ^ (n:ℝ)⁻¹
  have hl : l ^ n = W := Real.rpow_inv_natCast_pow hw hn.ne'
  have hl' : l ≠ 0 := fun h => hu (show W = 0 by rw [← hl,h,zero_pow hn.ne'])
  have hl0 : 0 ≤ l := Real.rpow_nonneg hw _
  let u (x : X) (z : Z) := f x z ^ ((k:ℝ)⁻¹)
  have hu0 (x : X) z : 0 ≤ u x z := Real.rpow_nonneg (hf x z) _
  have hu1 (x : X) z : u x z ^ n = f x z ^ ((n:ℝ)/k) := by
    dsimp only [u]
    rw [← Real.rpow_mul_natCast (hf x z),inv_mul_eq_div]

  refine ⟨fun x z => u x z / l, l ^ k, fun x z => div_nonneg (hu0 x z) hl0,?_,?_,?_⟩
  · simp only [div_pow,hu1,← sum_div,hl]
    exact div_self hu
  · intro x z
    rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hl')]
    exact (Real.rpow_inv_natCast_pow (hf x z) hk.ne').symm
  · rw [← pow_mul, Nat.mul_comm, pow_mul,hl]

theorem eot_graph {m d n : ℕ} (hd : 0 < d) (hn : n = m+1+d)
    (hx : Fintype.card X ≤ Fintype.card K ^ m)
    (hy : Fintype.card Y = Fintype.card K ^ d)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : LineBound K (K × Y) (line K Y) (d+1) C)
    (f : X → K × Y → ℝ) (hf : ∀ x z, 0 ≤ f x z)
    (a : (X →ₗ[K] Y) → Y → Y) :
    (∑ E : X →ₗ[K] Y, ∑ y,
        (∑ x, ∑ t : K, f x (t, E x + a E y + t • y)) ^ n) ≤
     sliceCost m ^ n * ((m+1:ℕ):ℝ) * 2^m * C *
       ((Fintype.card Y : ℝ) * Fintype.card (X →ₗ[K] Y)) *
       (∑ x, ∑ z, f x z ^ ((n:ℝ)/((m+1:ℕ):ℝ))) ^ (m+1) := by
  have hn' : 0 < n := by omega
  let p := ((n:ℝ)/((m+1:ℕ):ℝ))
  have hp : 0 < p := by unfold p; positivity
  have hp0 x z : 0 ≤ f x z ^ p := Real.rpow_nonneg (hf _ _) _

  by_cases hz : ∑ x, ∑ z, f x z ^ p = 0
  · have hf0 (x : X) z : f x z = 0 := by
      have hu : f x z ^ p ≤ 0 := by
        rw [← hz]
        exact (single_le_sum (f := fun w => f x w ^ p) (fun _ _ => hp0 _ _)
          (mem_univ z)).trans (single_le_sum (fun i _ => sum_nonneg (fun j _ => hp0 i j))
            (mem_univ x))
      exact le_antisymm (le_of_not_gt (fun h => hu.not_gt (Real.rpow_pos_of_pos h _))) (hf x z)
    rw [show (∑ x, ∑ z, f x z ^ ((n:ℝ)/((m+1:ℕ):ℝ))) = 0 from hz]
    simp only [hf0, sum_const_zero, zero_pow hn'.ne', zero_pow (Nat.succ_ne_zero m), mul_zero,
      le_refl]
  obtain ⟨g,c,hg,hgu,he,hc⟩ := homogenize hn' (Nat.succ_pos m) f hf hz
  have H := graph_unit K Y hd hn hx hy hC hL g hg hgu a
  have hc' : 0 ≤ c ^ n := by
    rw [hc]
    exact pow_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp0 _ _) _
  rw [← hc]
  simp only [he,← mul_sum,mul_pow]
  apply (mul_le_mul_of_nonneg_left H hc').trans
  exact le_of_eq (by ring)

end FiniteKakeya
