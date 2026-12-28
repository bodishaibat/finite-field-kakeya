module

public import KakeyaProof.Powers
public import KakeyaProof.Tuples

@[expose] public section

/-
Simultaneous domination of every parallel slice partition.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

lemma cancel_scales {q a μ T : ℝ} {m r d : ℕ} (hq : 0 < q)
    (ha : 0 ≤ a) (hua : a ≤ μ) (hr : r ≤ m) (ht : a^(r+1) ≤ T) :
    a^(m+1) * (q^r)^d ≤ (q^(d+1))^r * T * (μ + q⁻¹)^m := by
  have hq' : 0 ≤ q⁻¹ := by positivity
  have hT : 0 ≤ T := (pow_nonneg ha _).trans ht
  have hm : 0 ≤ μ := ha.trans hua
  have u : 0 ≤ μ + q⁻¹ := by positivity
  have e : (q^(d+1))^r * (q⁻¹)^r = (q^r)^d := by
    rw [← mul_pow, pow_succ, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one,
         ← pow_mul, ← pow_mul, Nat.mul_comm]
  have ae : a^(m+1) = a^(r+1) * a^(m-r) := by
    rw [← pow_add, show r+1+(m-r)=m+1 by omega]
  calc
    _ = (q^(d+1))^r * a^(r+1) * (a^(m-r) * (q⁻¹)^r) := by rw [ae, ← e]; ring
    _ ≤ (q^(d+1))^r * T * ((μ + q⁻¹)^(m-r) * (μ + q⁻¹)^r) := by
        gcongr <;> linarith
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hr]

variable (K : Type) [Field K] (Z : Type) [AddCommGroup Z] [Module K Z]
variable {X : Type} [AddCommGroup X] [Module K X] [Fintype X]

variable [Fintype K] [Fintype Z]

def budget (m : ℕ) (f : X → ℝ) : ℝ :=
  ∑ r ∈ range (m+1), (Fintype.card Z : ℝ)^r * tuples K Z r f

omit [Fintype K] in
theorem budget_nonneg {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (m : ℕ) :
    0 ≤ budget K Z m f :=
  sum_nonneg (fun r _ => mul_nonneg (by positivity) (tuples_nonneg K Z hf r))

theorem local_slice {m d n : ℕ} (hd : 0 < d) (hn : n = m+1+d)
    (hx : Fintype.card X ≤ Fintype.card K ^ m)
    (hz : Fintype.card Z = Fintype.card K ^ (d+1))
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ((∑ x, g x ^ (m+1)) / ((m+1:ℕ):ℝ))^n ≤
     budget K Z m (fun x => g x ^ n) *
          ((∑ x, g x ^ n) + (Fintype.card K:ℝ)⁻¹)^m := by
  classical
  let k := m+1
  let q := (Fintype.card K:ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hk : 0 < k := Nat.succ_pos m
  let f (x : X) := g x ^ n
  have hf x : 0 ≤ f x := pow_nonneg (hg x) _
  let S := (∑ x, g x ^ k) / (k:ℝ)
  have hs : 0 ≤ S := div_nonneg (sum_nonneg fun i _ => pow_nonneg (hg i) _) (by positivity)
  obtain ⟨r,hr,V,hV,h0,hL⟩ :=
    mass_stop (fun x => g x ^ k) (fun x => pow_nonneg (hg x) _) hx
  let a := (S^n / (q^r)^d)^((k:ℝ)⁻¹)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hae : a^k = S^n / (q^r)^d :=
    Real.rpow_inv_natCast_pow (by positivity) hk.ne'
  have lower (W : Finset X) (hw : W ⊆ V) (hsw : S ≤ ∑ x ∈ W, g x ^ k) :
      a ≤ ∑ x ∈ W, f x := by
    apply (pow_le_pow_iff_left₀ ha (sum_nonneg fun x _ => hf x) hk.ne').mp
    rw [hae]
    apply (div_le_iff₀ (by positivity : 0 < (q^r)^d)).mpr
    have hc : (W.card:ℝ) ≤ q^r := by
      dsimp [q]
      exact_mod_cast (card_le_card hw).trans hV
    refine (pow_le_pow_left₀ hs hsw n).trans ((holder_card W hk hd hn hg).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc d)
      (pow_nonneg (sum_nonneg fun x _ => hf x) k)
  have hau : a ≤ ∑ x, f x := (lower V (Subset.refl _) h0).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x))
  have ht : a^(r+1) ≤ tuples K Z r f := by
    refine tuples_lower K Z hf ha hau ?_
    intro s i hi hc
    exact (lower (V \ s) sdiff_subset (hL s i hi hc)).trans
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
  have hμ : 0 ≤ (∑ x, f x) + q⁻¹ := add_nonneg (ha.trans hau) (by positivity)
  calc
    S^n = a^k * (q^r)^d := by rw [hae,div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := (cancel_scales (d := d) hq ha hau hr ht).trans
      (mul_le_mul_of_nonneg_right hbound (pow_nonneg hμ _))

end FiniteKakeya
