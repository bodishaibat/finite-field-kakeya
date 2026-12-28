module

public import KakeyaProof.FactorialScale

@[expose] public section

/-
Uniform slice inequality.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical
variable (K : Type) [Field K] (Z : Type) [AddCommGroup Z] [Module K Z]
variable {X : Type} [AddCommGroup X] [Module K X] [Fintype X]
variable [Fintype K] [Fintype Z]

theorem uniform_slice {m d n : ℕ} (hd : 0 < d) (hn : n = m+1+d)
    (hx : Fintype.card X ≤ Fintype.card K ^ m)
    (hz : Fintype.card Z = Fintype.card K ^ (d+1))
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ((∑ x, g x ^ (m+1)) / (2 * Real.exp 1))^n ≤
     budget K Z m (fun x => g x ^ n) *
          ((∑ x, g x ^ n) + (Fintype.card K:ℝ)⁻¹)^m := by
  classical
  let k := m+1
  let q := (Fintype.card K:ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hk : 0 < k := Nat.succ_pos m
  let f (x : X) := g x ^ n
  have hf x : 0 ≤ f x := pow_nonneg (hg x) _
  let L := (∑ x, g x ^ k) / (2 * (k:ℝ))
  have hl : 0 ≤ L := div_nonneg (sum_nonneg fun x _ => pow_nonneg (hg x) _) (by positivity)
  obtain ⟨r,hr,V,hV,h0,hL⟩ :=
    mass_threshold (fun x => g x ^ k) (fun x => pow_nonneg (hg x) _) hx
  let a := (L^n / (q^r)^d)^((k:ℝ)⁻¹)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hae : a^k = L^n / (q^r)^d :=
    Real.rpow_inv_natCast_pow (by positivity) hk.ne'
  have lower (W : Finset X) (j : ℕ) (hw : W ⊆ V) (hsw : (j:ℝ)* L ≤ ∑ x ∈ W, g x ^ k) :
      gain n k j * a ≤ ∑ x ∈ W, f x := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (gain_nonneg _ _ _) ha)
           (sum_nonneg fun x _ => hf x) hk.ne').mp
    rw [mul_pow, gain_pow n j hk, hae,← mul_div_assoc, ← mul_pow]
    apply (div_le_iff₀ (by positivity : 0 < (q^r)^d)).mpr
    have hc : (W.card:ℝ) ≤ q^r := by
      dsimp [q]
      exact_mod_cast (card_le_card hw).trans hV
    refine (pow_le_pow_left₀ (by positivity) hsw n).trans ((holder_card W hk hd hn hg).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc d)
      (pow_nonneg (sum_nonneg fun x _ => hf x) k)
  have hau : gain n k k * a ≤ ∑ x, f x := (lower V k (Subset.refl _) h0).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x))
  have ht : gain n k k * a * (gain n k r.factorial * a^r) ≤ tuples K Z r f := by
    rw [← prod_gain]
    apply (mul_le_mul_of_nonneg_right hau
      (prod_nonneg (fun i _ => mul_nonneg (gain_nonneg n k (r-i)) ha))).trans
    rw [sum_mul]
    refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (samples_product K Z hf (a := fun i => gain n k (r-i)*a)
        (fun _ => mul_nonneg (gain_nonneg _ _ _) ha) ?_ z) (hf z)
    intro s i hi hc
    exact (lower (V \ s) (r-i) sdiff_subset (hL s i hi hc)).trans
      (sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
        fun x _ _ => hf x)

  have hbound : (q^(d+1))^r * tuples K Z r f ≤ budget K Z m f := by
    have qz : q^(d+1) = (Fintype.card Z : ℝ) := by
      simp [q,hz]
    rw [qz]
    exact single_le_sum
      (f := fun i => (Fintype.card Z:ℝ)^i * tuples K Z i f)
      (fun i _ => mul_nonneg (by positivity) (tuples_nonneg K Z hf i))
      (mem_range.mpr (Nat.lt_succ_of_le hr))
  have hμ : 0 ≤ (∑ x, f x) + q⁻¹ := add_nonneg (sum_nonneg fun i _ => hf i) (by positivity)
  have e : (∑ x, g x ^ (m+1)) / (2 * Real.exp 1) = L * (k:ℝ) / Real.exp 1 := by
    change (∑ x, g x ^ k) / (2 * Real.exp 1) = _
    unfold L
    field_simp
  rw [e]
  exact (factorial_cancel hq ha hl hae hr ht hau).trans
       (mul_le_mul_of_nonneg_right hbound (pow_nonneg hμ _))

def sliceCost (m : ℕ) : ℝ := min ((m+1:ℕ):ℝ) (2 * Real.exp 1)

theorem sliceCost_pos (m : ℕ) : 0 < sliceCost m := by
  unfold sliceCost
  positivity

theorem cost_slice {m d n : ℕ} (hd : 0 < d) (hn : n = m+1+d)
    (hx : Fintype.card X ≤ Fintype.card K ^ m)
    (hz : Fintype.card Z = Fintype.card K ^ (d+1))
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ((∑ x, g x ^ (m+1)) / sliceCost m)^n ≤
     budget K Z m (fun x => g x ^ n) *
          ((∑ x, g x ^ n) + (Fintype.card K:ℝ)⁻¹)^m := by
  unfold sliceCost
  rcases le_total ((m+1:ℕ):ℝ) (2 * Real.exp 1) with h|h
  · rw [min_eq_left h]
    exact local_slice K Z hd hn hx hz g hg
  · rw [min_eq_right h]
    exact uniform_slice K Z hd hn hx hz g hg

end FiniteKakeya
