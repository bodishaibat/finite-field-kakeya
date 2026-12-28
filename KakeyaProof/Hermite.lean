module

public import KakeyaProof.Leading

@[expose] public section

/-
A triangular grid for homogeneous Hermite interpolation.
-/

noncomputable section
namespace FiniteKakeya.Jet
open Finset MvPolynomial
open scoped Classical

variable {K I : Type} [Field K] [Fintype K] [Fintype I]

def difference (i : I) (a : K) : Forms I K := X (some i) - C a * X none

def row (i : I) (a : K) (r : ℕ) : Forms I K :=
  difference i a ^ r * ∏ c ∈ univ.erase a, difference i c ^ (r+1)

def shape (K : Type) [Fintype K] (e : Multi I) : ℕ :=
  ∑ i, (e i + (Fintype.card K - 1) * (e i+1))

def brick (l : ℕ) (y : I → K) (e : Multi I) : Forms I K :=
  X none ^ (l-shape K e) * ∏ i, row i (y i) (e i)

omit [Fintype I] [Fintype K] in
theorem difference_hom (i : I) (a : K) :
    IsHomogeneous (difference i a) 1 :=
  (isHomogeneous_X K (some i)).sub ((isHomogeneous_X K none).C_mul a)

omit [Fintype I] in
theorem row_hom (i : I) (a : K) (r : ℕ) :
    IsHomogeneous (row i a r) (r + (Fintype.card K - 1) * (r+1)) := by
  apply IsHomogeneous.mul
  · simpa using (difference_hom i a).pow r
  · have hp := IsHomogeneous.prod (univ.erase a) (fun c => difference i c ^ (r+1))
      (fun _ => 1*(r+1)) (fun c _ => (difference_hom i c).pow (r+1))
    simpa using hp

theorem brick_hom {l : ℕ} (y : I → K) (e : Multi I) (h : shape K e ≤ l) :
    IsHomogeneous (brick l y e) l := by
  have hp : IsHomogeneous (∏ i, row i (y i) (e i)) (shape K e) :=
    IsHomogeneous.prod univ _ _ (fun i _ => row_hom i (y i) (e i))
  unfold brick
  simpa only [Nat.sub_add_cancel h] using (isHomogeneous_X_pow
    (R := K) (none : Option I) (l - shape K e)).mul hp


def atGrid (y : I → K) : Forms I K →ₐ[K] MvPolynomial I K :=
  (shift y).comp (forget I K)

omit [Fintype I] [Fintype K] in
theorem at_difference (y : I → K) (i : I) (c : K) :
    atGrid y (difference i c) = X i + C (y i) - C c := by
  simp [atGrid,shift,forget,difference]

omit [Fintype I] [Fintype K] in
theorem at_same (y : I → K) (i : I) :
    atGrid y (difference i (y i)) = X i := by
  rw [at_difference,add_sub_cancel_right]

omit [Fintype I] [Fintype K] in
theorem at_x (y : I → K) : atGrid y (X none) = 1 := by
  simp [atGrid,forget]

theorem brick_diagonal (l : ℕ) (y : I → K) (e : Multi I) :
    (atGrid y (brick l y e)).coeff e ≠ 0 := by
  unfold brick row
  simp only [map_mul,map_pow, map_prod, at_x, one_pow, one_mul,at_same,prod_mul_distrib]
  have h : (∏ i, X i ^ e i : MvPolynomial I K) = monomial e 1 := by
    rw [monic_monomial_eq,Finsupp.prod_pow]
  rw [h,coeff_monomial_mul',ite_eq_left le_rfl,tsub_self,one_mul,← constantCoeff_eq]
  simp only [map_prod,map_pow,at_difference,map_sub,map_add,constantCoeff_X,
    constantCoeff_C,zero_add]
  refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun c hc =>
    pow_ne_zero _ (sub_ne_zero.mpr (mem_erase.mp hc).1.symm)


omit [Fintype K] [Fintype I] in
theorem coeff_limit {p : MvPolynomial I K} {u : Multi I} (i : I) (r : ℕ)
    (hd : X i ^ r ∣ p) (hn : p.coeff u ≠ 0) : r ≤ u i := by
  obtain ⟨Q,rfl⟩ := hd
  rw [X_pow_eq_monomial,coeff_monomial_mul'] at hn
  by_contra h
  exact hn (ite_eq_right (mt Finsupp.single_le_iff.mp h))

omit [Fintype I] in
theorem row_divisibility (i : I) (a : K) (y : I → K) (r : ℕ) :
    (X i : MvPolynomial I K) ^ (if y i = a then r else r+1) ∣
       atGrid y (row i a r) := by
  rw [row,map_mul,map_pow,map_prod]
  split
  · rename_i h
    rw [← h, at_same]
    exact dvd_mul_right _ _
  · rename_i h
    apply dvd_mul_of_dvd_right
    have hd := dvd_prod_of_mem (fun c => atGrid y (difference i c ^ (r+1)))
      (mem_erase.mpr ⟨h,mem_univ (y i)⟩ : y i ∈ univ.erase a)
    rw [map_pow,at_same] at hd
    exact hd


theorem brick_triangular {l : ℕ} {y z : I → K} {e u : Multi I}
    (hne : (atGrid z (brick l y e)).coeff u ≠ 0)
    (hd : u.degree ≤ e.degree) : z = y ∧ u = e := by
  have hb (i : I) : (if z i = y i then e i else e i+1) ≤ u i := by
    refine coeff_limit i _ ?_ hne
    rw [brick,map_mul,map_prod]
    exact dvd_mul_of_dvd_right
      ((row_divisibility i (y i) z (e i)).trans
        (dvd_prod_of_mem (fun j => atGrid z (row j (y j) (e j))) (mem_univ i))) _
  have hl (i : I) : e i ≤ u i := by
    have hi := hb i
    split at hi <;> omega
  have he : u = e := by
    ext i
    apply le_antisymm _ (hl i)
    by_contra! h
    rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum] at hd
    exact hd.not_gt (sum_lt_sum (fun j _ => hl j) ⟨i,mem_univ _,h⟩)
  refine ⟨?_,he⟩
  subst u
  funext i
  have hi := hb i
  by_contra h
  rw [ite_eq_right h] at hi
  omega

end FiniteKakeya.Jet
