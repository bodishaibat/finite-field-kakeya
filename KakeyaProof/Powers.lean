module

public import KakeyaProof.Spread

@[expose] public section

/-
Two natural powers in the slice inequality.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

lemma root_part {x : ℝ} (hx : 0 ≤ x) {a n : ℕ} (hn : 0 < n) (ha : 0 < a) :
    (x ^ (1 / ((n:ℝ)/a))) ^ n = x ^ a := by
  rw [← Real.rpow_mul_natCast hx,show 1 / ((n:ℝ)/a) * n = (a:ℝ) by field_simp,Real.rpow_natCast]

lemma undo_part {x : ℝ} (hx : 0 ≤ x) {a n : ℕ} (hn : 0 < n) (ha : 0 < a) :
    (x ^ (1 / ((n:ℝ)/a))) ^ ((n:ℝ)/a) = x := by
  rw [← Real.rpow_mul hx,show 1 / ((n:ℝ)/a) * ((n:ℝ)/a) = 1 by field_simp,Real.rpow_one]

theorem sum_powers {I : Type} (s : Finset I) {b c f : I → ℝ} {k d n : ℕ}
    (hk : 0 < k) (e : n = k+d)
    (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i ∈ s, f i ^ n ≤ b i ^ k * c i ^ d) :
    (∑ i ∈ s, f i) ^ n ≤ (∑ i ∈ s, b i) ^ k * (∑ i ∈ s, c i) ^ d := by
  by_cases hd : d = 0
  · subst d
    rw [Nat.add_zero] at e
    subst n
    simp only [pow_zero,mul_one] at h ⊢
    exact pow_le_pow_left₀ (sum_nonneg fun i _ => hf i) (sum_le_sum fun i hi =>
      (pow_le_pow_iff_left₀ (hf i) (hb i) hk.ne').mp (h i hi)) k
  have hd : 0 < d := Nat.pos_of_ne_zero hd
  have hn : 0 < n := by omega
  have hp : Real.HolderConjugate ((n:ℝ)/k) ((n:ℝ)/d) := by
    refine ⟨?_,by positivity,by positivity⟩
    rw [inv_one, inv_div, inv_div, ← add_div, ← Nat.cast_add, ← e, div_self (by positivity)]
  let g i := (b i) ^ (1 / ((n:ℝ)/k))
  let j i := (c i) ^ (1 / ((n:ℝ)/d))
  have hg i : 0 ≤ g i := Real.rpow_nonneg (hb _) _
  have hj i : 0 ≤ j i := Real.rpow_nonneg (hc _) _
  have hb' : 0 ≤ ∑ i ∈ s, b i := sum_nonneg (fun i _ => hb i)
  have hc' : 0 ≤ ∑ i ∈ s, c i := sum_nonneg (fun i _ => hc i)
  have h1 : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i * j i := by
    refine sum_le_sum fun i hi => ?_
    apply (pow_le_pow_iff_left₀ (hf i) (mul_nonneg (hg i) (hj i)) hn.ne').mp
    dsimp only [g,j]
    rw [mul_pow,root_part (hb i) hn hk, root_part (hc i) hn hd]
    exact h i hi
  have h2 := h1.trans (Real.inner_le_Lp_mul_Lq_of_nonneg s hp
      (fun i _ => hg i) (fun i _ => hj i))
  have h3 := pow_le_pow_left₀ (sum_nonneg fun i _ => hf i) h2 n
  simp only [g,j, fun i => undo_part (hb i) hn hk, fun i => undo_part (hc i) hn hd] at h3
  rwa [mul_pow, root_part hb' hn hk,root_part hc' hn hd] at h3


lemma holder_card {I : Type} (s : Finset I) {g : I → ℝ} {k d n : ℕ}
    (hk : 0 < k) (_hd : 0 < d) (e : n = k+d) (hg : ∀ x, 0 ≤ g x) :
    (∑ x ∈ s, g x ^ k)^n ≤ (∑ x ∈ s, g x ^ n)^k * (s.card : ℝ)^d := by
  have hh := sum_powers s hk e (f := fun x => g x ^ k)
    (b := fun x => g x ^ n) (c := fun _ => 1)
    (fun x => pow_nonneg (hg x) _) (fun x => pow_nonneg (hg x) _)
    (fun _ => zero_le_one) (fun x _ => by rw [← pow_mul,← pow_mul,Nat.mul_comm k,one_pow,mul_one])
  simpa using hh

/-- A stopping argument without any assumption on the shape of the chosen subset. -/
lemma mass_stop {X : Type} [Fintype X] [DecidableEq X] (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) {q m : ℕ} (hx : Fintype.card X ≤ q ^ m) :
    ∃ r ≤ m, ∃ V : Finset X, V.card ≤ q^r ∧
      (∑ x, f x) / ((m+1:ℕ):ℝ) ≤ (∑ x ∈ V, f x) ∧
      ∀ s : Finset X, ∀ i : ℕ, i < r → s.card ≤ q^i →
        (∑ x, f x) / ((m+1:ℕ):ℝ) ≤ ∑ x ∈ V \ s, f x := by
  classical
  let S := (∑ x, f x) / ((m+1:ℕ):ℝ)
  have hs : 0 ≤ S := div_nonneg (sum_nonneg (fun x _ => hf x)) (by positivity)
  let P (i : ℕ) := ∃ V : Finset X, V.card ≤ q^i ∧
                    ((i+1:ℕ):ℝ) * S ≤ ∑ x ∈ V, f x
  have hpm : P m := by
    refine ⟨univ,by simpa using hx,?_⟩
    dsimp [S]
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  have ex : ∃ r, P r := ⟨m,hpm⟩
  let r := Nat.find ex
  obtain ⟨V,hV,hV'⟩ := Nat.find_spec ex
  change V.card ≤ q^r at hV
  change ((r+1:ℕ):ℝ) * S ≤ _ at hV'
  push_cast at hV'
  refine ⟨r,Nat.find_min' ex hpm,V,hV,?_,?_⟩
  · have h0 : 0 ≤ (r:ℝ) * S := by positivity
    change S ≤ _
    linarith
  intro s i hi hsi
  have hm := Nat.find_min ex hi
  have hl : ∑ x ∈ V ∩ s, f x < ((i+1:ℕ):ℝ) * S := by
    exact lt_of_not_ge (fun hg => hm ⟨V ∩ s,(card_le_card inter_subset_right).trans hsi,hg⟩)
  have hir : ((i+1:ℕ):ℝ) ≤ r := by exact_mod_cast hi
  have hsum : (∑ x ∈ V \ s, f x) + ∑ x ∈ V ∩ s, f x = ∑ x ∈ V, f x := by
    simpa using sum_sdiff (f := f) (show V ∩ s ⊆ V from inter_subset_left)
  change S ≤ _
  linarith [mul_le_mul_of_nonneg_right hir hs]

end FiniteKakeya
