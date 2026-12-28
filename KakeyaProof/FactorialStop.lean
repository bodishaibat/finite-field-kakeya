module

public import KakeyaProof.Slice

@[expose] public section

/-
The product argument at a graduated mass threshold.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

variable (K : Type) [Field K] (Z : Type) [AddCommGroup Z] [Module K Z]
variable {X : Type} [AddCommGroup X] [Module K X] [Fintype X]

section Lower
variable [Fintype K] [DecidableEq X]

theorem samples_product {r : ℕ} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : ∀ s : Finset X, ∀ i : ℕ, i < r → s.card ≤ Fintype.card K ^ i →
      a i ≤ ∑ x ∈ univ \ s, f x) (z : X) :
    (∏ i ∈ range r, a i) ≤ ∑ v : Fin r → X, sample K Z f z v := by
  induction r with
  | zero => simp [sample, free_empty K Z]
  | succ r ih =>
    have ih' := ih (fun s i hi hc => h s i (by omega) hc)
    rw [prod_range_succ]
    calc
      _ ≤ (∑ v : Fin r → X, sample K Z f z v) * a r :=
        mul_le_mul_of_nonneg_right ih' (ha r)
      _ ≤ ∑ v : Fin r → X, ∑ x : X, sample K Z f z (Fin.cons x v) := by
        rw [sum_mul]
        refine sum_le_sum fun v _ => ?_
        by_cases hv : Free K Z z v
        · have lb := h (bad K z v) r (Nat.lt_succ_self _) (card_bad K z v)
          refine (mul_le_mul_of_nonneg_left lb (sample_nonneg K Z hf z v)).trans ?_
          rw [mul_sum]
          refine (sum_le_sum (g := fun x => sample K Z f z (Fin.cons x v)) ?_).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sample_nonneg K Z hf z _)
          intro x hx
          have hx' := free_cons K Z z x v hv (mem_sdiff.mp hx).2
          simp [sample, hv, hx', Fin.prod_univ_succ, mul_comm]
        · rw [show sample K Z f z v = 0 by simp [sample, hv], zero_mul]
          exact sum_nonneg fun _ _ => sample_nonneg K Z hf z _
      _ = _ := by
        rw [sum_comm]
        let e := Fin.consEquiv (n := r) (fun _ => X)
        rw [← Fintype.sum_equiv e (fun p => sample K Z f z (Fin.cons p.1 p.2))
          (fun v => sample K Z f z v) (fun _ => rfl), Fintype.sum_prod_type]

end Lower

lemma mass_threshold {X : Type} [Fintype X] [DecidableEq X] (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) {q m : ℕ} (hx : Fintype.card X ≤ q ^ m) :
    let k := m+1
    let L := (∑ x, f x) / (2 * (k:ℝ))
    ∃ r ≤ m, ∃ V : Finset X, V.card ≤ q^r ∧
      (k:ℝ) * L ≤ (∑ x ∈ V, f x) ∧
      ∀ s : Finset X, ∀ i : ℕ, i < r → s.card ≤ q^i →
        ((r-i:ℕ):ℝ) * L ≤ ∑ x ∈ V \ s, f x := by
  classical
  intro k L
  have hs : 0 ≤ L := div_nonneg (sum_nonneg (fun x _ => hf x)) (by dsimp [k]; positivity)
  let P (i : ℕ) := ∃ V : Finset X, V.card ≤ q^i ∧
                    ((k:ℝ)+i) * L ≤ ∑ x ∈ V, f x
  have hpm : P m := by
    refine ⟨univ,by simpa using hx,?_⟩
    have h : 2*(k:ℝ)*L = ∑ x, f x := mul_div_cancel₀ _ (by dsimp [k]; positivity)
    refine le_trans ?_ h.le
    exact mul_le_mul_of_nonneg_right (by dsimp [k]; push_cast; linarith) hs
  have ex : ∃ r, P r := ⟨m,hpm⟩
  let r := Nat.find ex
  obtain ⟨V,hV,hV'⟩ := Nat.find_spec ex
  change V.card ≤ q^r at hV
  change ((k:ℝ)+r) * L ≤ _ at hV'
  refine ⟨r,Nat.find_min' ex hpm,V,hV,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg r)) hs).trans hV'
  intro s i hi hsi
  have hm := Nat.find_min ex hi
  have hl : ∑ x ∈ V ∩ s, f x < ((k:ℝ)+i) * L := by
    exact lt_of_not_ge (fun hg => hm ⟨V ∩ s,(card_le_card inter_subset_right).trans hsi,hg⟩)
  have hsum : (∑ x ∈ V \ s, f x) + ∑ x ∈ V ∩ s, f x = ∑ x ∈ V, f x := by
    simpa using sum_sdiff (f := f) (show V ∩ s ⊆ V from inter_subset_left)
  rw [Nat.cast_sub hi.le]
  linarith

end FiniteKakeya
