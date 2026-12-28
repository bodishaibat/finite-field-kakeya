module

public import KakeyaProof.UniformSlice

@[expose] public section

/-
The input budget and the simultaneous line reduction.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

variable (K : Type) [Field K] (Z : Type) [AddCommGroup Z] [Module K Z]
variable {X : Type} [AddCommGroup X] [Module K X] [Fintype X]
variable [Fintype Z] [Fintype (X →ₗ[K] Z)]

theorem budget_upper (m : ℕ) (f : X → Z → ℝ) (hf : ∀ x w, 0 ≤ f x w)
    (hn : ∑ x, ∑ w, f x w = 1) :
    (∑ B : X →ₗ[K] Z, ∑ w, budget K Z m (graph K Z f B w)) ≤
      ((m+1:ℕ):ℝ) * Fintype.card (X →ₗ[K] Z) := by
  have h (r : ℕ) : ∑ B : X →ₗ[K] Z, ∑ w,
      (Fintype.card Z:ℝ)^r * tuples K Z r (graph K Z f B w) ≤
      (Fintype.card (X →ₗ[K] Z):ℝ) := by
    have hh := tuples_upper K Z r f hf
    rw [hn,one_pow,mul_one] at hh
    simpa only [mul_sum] using hh
  calc
    _ = ∑ r ∈ range (m+1), ∑ B : X →ₗ[K] Z, ∑ w,
          (Fintype.card Z:ℝ)^r * tuples K Z r (graph K Z f B w) := by
        unfold budget
        rw [sum_comm (s := range (m+1))]
        apply sum_congr rfl
        intros
        rw [sum_comm]
    _ ≤ ∑ _r ∈ range (m+1), (Fintype.card (X →ₗ[K] Z):ℝ) :=
        sum_le_sum fun i _ => h i
    _ = _ := by simp

def cost (m D : ℕ) (f : X → Z → ℝ) (B : X →ₗ[K] Z) (w : Z) : ℝ :=
  (budget K Z m (graph K Z f B w)) ^ ((D:ℝ)⁻¹)

omit [Fintype (X →ₗ[K] Z)] in
theorem cost_nonneg (m D : ℕ) (f : X → Z → ℝ) (hf : ∀ x w, 0 ≤ f x w)
    (B : X →ₗ[K] Z) (w : Z) : 0 ≤ cost K Z m D f B w :=
  Real.rpow_nonneg (budget_nonneg K Z (fun x => hf x (B x + w)) m) _

omit [Fintype (X →ₗ[K] Z)] in
theorem cost_pow (m D : ℕ) (hD : D ≠ 0) (f : X → Z → ℝ) (hf : ∀ x w, 0 ≤ f x w)
    (B : X →ₗ[K] Z) (w : Z) :
    cost K Z m D f B w ^ D = budget K Z m (graph K Z f B w) :=
  Real.rpow_inv_natCast_pow (budget_nonneg K Z (fun x => hf x (B x + w)) m) hD

variable [Fintype K]

omit [Fintype (X →ₗ[K] Z)] in
theorem inject_sum_bound (B : X →ₗ[K] Z) (w : K → Z) (hw : Function.Injective w)
    (f : X → Z → ℝ) (hf : ∀ x y, 0 ≤ f x y) (hn : ∑ x, ∑ y, f x y = 1) :
    ∑ t, ∑ x, graph K Z f B (w t) x ≤ 1 := by
  rw [← hn]
  rw [sum_comm (s := (univ : Finset K))]
  refine sum_le_sum fun x _ => ?_
  let ι (t : K) := B x + w t
  have hi : Function.Injective ι := fun _ _ h => hw (add_left_cancel h)
  have hsub := sum_le_sum_of_subset_of_nonneg (f := f x)
    (subset_univ (univ.image ι)) (fun y _ _ => hf x y)
  rw [sum_image hi.injOn] at hsub
  exact hsub

omit [Fintype (X →ₗ[K] Z)] in
theorem simultaneous {m d n : ℕ} (hd : 0 < d) (hn : n = m+1+d)
    (hx : Fintype.card X ≤ Fintype.card K ^ m)
    (hz : Fintype.card Z = Fintype.card K ^ (d+1))
    (g : X → Z → ℝ) (hg : ∀ x z, 0 ≤ g x z) (hu : ∑ x, ∑ z, g x z ^ n = 1)
    (B : X →ₗ[K] Z) (w : K → Z) (hw : Function.Injective w) :
    (∑ t, ∑ x, graph K Z g B (w t) x ^ (m+1)) ^ n ≤
     sliceCost m ^ n * 2^m *
      (∑ t, cost K Z m (d+1) (fun x z => g x z ^ n) B (w t)) ^ (d+1) := by
  let f (x : X) (z : Z) := g x z ^ n
  have hf x z : 0 ≤ f x z := pow_nonneg (hg _ _) _
  have hcost := sliceCost_pos m
  let u (t : K) := (∑ x, graph K Z g B (w t) x ^ (m+1)) / sliceCost m
  let b (t : K) := cost K Z m (d+1) f B (w t)
  let c (t : K) := (∑ x, graph K Z f B (w t) x) + (Fintype.card K:ℝ)⁻¹
  have h1 (t : K) : 0 ≤ u t := div_nonneg
     (sum_nonneg fun x _ => pow_nonneg (hg _ _) _) (by positivity)
  have h2 (t : K) : 0 ≤ b t := cost_nonneg K Z m (d+1) f hf B _
  have h3 (t : K) : 0 ≤ c t := add_nonneg
     (sum_nonneg (fun x _ => hf _ _)) (by positivity)
  have hs (t : K) (_ : t ∈ univ) : u t ^ n ≤ b t ^ (d+1) * c t ^ m := by
    dsimp only [b]
    rw [cost_pow K Z _ _ (by omega) _ hf]
    exact cost_slice K Z hd hn hx hz (graph K Z g B (w t)) (fun x => hg x _)
  have hC : (∑ t, c t) ≤ 2 := by
    dsimp only [c]
    rw [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
    linarith [inject_sum_bound K Z B w hw f hf hu]
  have H := sum_powers univ (Nat.succ_pos d) (show n = d+1+m by omega) h1 h2 h3 hs
  dsimp only [u] at H
  rw [← sum_div,div_pow,div_le_iff₀ (by positivity)] at H
  have hB : 0 ≤ ∑ t, b t := sum_nonneg (fun t _ => h2 _)
  have hcc : 0 ≤ ∑ t, c t := sum_nonneg (fun t _ => h3 _)
  apply H.trans
  change _ ≤ _ * (∑ t, b t) ^ (d+1)
  rw [mul_comm _ ((∑ t, b t) ^ (d+1)), mul_comm (sliceCost m ^ n) (2^m), ← mul_assoc]
  gcongr

end FiniteKakeya
