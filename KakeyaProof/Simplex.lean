module

public import KakeyaProof.Jets
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-
Exact simplex counts for jets.
-/

noncomputable section
namespace FiniteKakeya.Jet
open Finset
open scoped Classical

def region (I : Type) [Fintype I] (m : ℕ) : Finset (Multi (Option I)) :=
  if m = 0 then ∅ else univ.finsuppAntidiag (m - 1)

abbrev Simplex (I : Type) [Fintype I] (m : ℕ) := ↥(region I m)

variable {I : Type} [Fintype I] {m : ℕ}

lemma degree_split (e : Multi (Option I)) :
    e.degree = e none + e.some.degree := by
  have h := append_degree e.some (e none)
  rwa [Finsupp.optionElim_some] at h

lemma in_simplex (z : Simplex I m) :
    z.val none + z.val.some.degree < m := by
  have h := z.property
  unfold region at h
  split at h
  · simp at h
  · rename_i hm
    have he := (mem_finsuppAntidiag.mp h).1
    rw [← Finsupp.degree_eq_sum,degree_split] at he
    omega

def extendDegree (e : Multi I) (he : e.degree < m) : Simplex I m := by
  refine ⟨e.optionElim (m-1-e.degree), ?_⟩
  rw [region,ite_eq_right (show m ≠ 0 by omega),mem_finsuppAntidiag]
  refine ⟨?_,subset_univ _⟩
  rw [← Finsupp.degree_eq_sum,append_degree]
  omega

@[simp] lemma extend_key (e : Multi I) (he : e.degree < m) :
    (extendDegree e he).val.some = e := Finsupp.some_optionElim _ _


lemma same_slot (x y : Simplex I m) (h : x.val.some = y.val.some) : x = y := by
  have H (z : Simplex I m) : z.val none + z.val.some.degree = m-1 := by
    have hm := in_simplex z
    rcases z with ⟨z,hz⟩
    unfold region at hz
    rw [ite_eq_right (show m ≠ 0 by omega)] at hz
    have he := (mem_finsuppAntidiag.mp hz).1
    rwa [← Finsupp.degree_eq_sum,degree_split] at he
  have hx := H x
  rw [h] at hx
  have h0 := Nat.add_right_cancel (hx.trans (H y).symm)
  apply Subtype.ext
  calc
    _ = x.val.some.optionElim (x.val none) := (Finsupp.optionElim_some _).symm
    _ = _ := by rw [h,h0,Finsupp.optionElim_some]

lemma simplex_zero : Fintype.card (Simplex I 0) = 0 := by
  rw [show Fintype.card (Simplex I 0) = (region I 0).card from Fintype.card_coe _]
  simp [region]

lemma simplex_card (h : m ≠ 0) :
    Fintype.card (Simplex I m) = ((Fintype.card I)+(m-1)).choose (Fintype.card I) := by
  rw [show Fintype.card (Simplex I m) = (region I m).card from Fintype.card_coe _,
      region,ite_eq_right h,card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_option,
      show Fintype.card I + 1 + (m-1) - 1 = Fintype.card I + (m-1) by omega]
  simpa only [Nat.add_sub_cancel_left] using (Nat.choose_symm (Nat.le_add_right
    (Fintype.card I) (m-1)))


lemma simplex_lower (I : Type) [Fintype I] [Nonempty I] (m : ℕ) :
    m ^ (Fintype.card I) ≤
     (Fintype.card I).factorial * Fintype.card (Simplex I m) := by
  by_cases hm : m = 0
  · rw [hm,zero_pow Fintype.card_pos.ne']
    exact Nat.zero_le _
  rw [simplex_card hm,← Nat.descFactorial_eq_factorial_mul_choose]
  convert Nat.pow_sub_le_descFactorial (Fintype.card I+(m-1)) (Fintype.card I) using 2
  omega

lemma simplex_upper (I : Type) [Fintype I] (m : ℕ) :
    (Fintype.card I).factorial * Fintype.card (Simplex I m) ≤
       (Fintype.card I + (m-1)) ^ (Fintype.card I) := by
  by_cases hm : m = 0
  · rw [hm,simplex_zero,mul_zero]
    exact Nat.zero_le _
  rw [simplex_card hm,← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow _ _

end FiniteKakeya.Jet
