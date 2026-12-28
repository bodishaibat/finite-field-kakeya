module

public import KakeyaProof.Affine

@[expose] public section

/-
The leading term about any chosen line.
-/

noncomputable section
namespace FiniteKakeya.Jet
open Finset MvPolynomial
open scoped Classical

variable {K I : Type} [Field K] [Fintype I]

theorem forget_top {P : Forms I K} {l : ℕ} (hp : P.IsHomogeneous l)
    (e : Multi I) (m : ℕ) (h : l = m + e.degree) :
    P.coeff (e.optionElim m) = (forget I K P).coeff e := by
  have he : sectionAt P e = Polynomial.monomial m (P.coeff (e.optionElim m)) := by
    ext n
    rw [section_coeff, Polynomial.coeff_monomial]
    by_cases hn : m = n
    · subst n
      simp
    · have hne : (e.optionElim n).degree ≠ l := by rw [append_degree]; omega
      simp [hp.coeff_eq_zero hne,hn]
  rw [forget_coeff, he]
  simp

theorem along_top {P : Forms I K} {l : ℕ} (hp : P.IsHomogeneous l)
    (y b : I → K) (e : Multi I) (m : ℕ) (h : l = m + e.degree) :
    (along y b P).coeff (e.optionElim m) =
      (shift y (forget I K P)).coeff e := by
  rw [along_high hp y b _ (by rw [append_degree]; omega),
      forget_top (along_hom hp y) e m h, forget_slope]


theorem along_above {P : Forms I K} {l : ℕ} (hp : P.IsHomogeneous l)
    (y b : I → K) (e : Multi I) (m : ℕ) (h : l < m + e.degree) :
    (along y b P).coeff (e.optionElim m) = 0 := by
  have he : l < (e.optionElim m).degree := by rwa [append_degree]
  rw [along_high hp y b _ he.le]
  exact (along_hom hp y).coeff_eq_zero (ne_of_gt he)

variable [Fintype K]

theorem slope_bound {P : Forms I K} {l : ℕ} (y b : I → K)
    (f : K → ℕ) (hf : ∀ t, Low (f t) (shift (pair t (b+t • y)) P))
    (e : Multi I) (hn : sectionAt (along y b P) e ≠ 0)
    (h : (sectionAt (along y b P) e).natDegree ≤ l) :
    ∑ t, f t ≤ l + Fintype.card K * e.degree := by
  let v t := f t - e.degree
  have hv (t : K) (i : ℕ) (hi : i < v t) :
      (Polynomial.taylor t (sectionAt (along y b P) e)).coeff i = 0 := by
    rw [← section_shift, section_coeff, along_shift]
    refine low_linear (hf t) _ (slope_hom y) _ ?_
    rw [append_degree]
    dsimp [v] at hi
    omega
  calc
    _ ≤ ∑ t, (v t + e.degree) := sum_le_sum fun t _ => by dsimp [v]; omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ,smul_eq_mul]
      exact Nat.add_le_add_right ((root_count hn v hv).trans h) _

end FiniteKakeya.Jet
