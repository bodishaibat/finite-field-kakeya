module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-
Polynomial coefficients in transverse and line variables.
-/

noncomputable section
namespace FiniteKakeya.Jet
open Finset MvPolynomial
open scoped Classical
variable {K I : Type} [Field K]

abbrev Forms (I K : Type) [Field K] := MvPolynomial (Option I) K
abbrev Multi (I : Type) := I →₀ ℕ

lemma append_degree [Fintype I] (e : Multi I) (m : ℕ) :
    (e.optionElim m).degree = m + e.degree := by
  simp [Finsupp.degree_eq_sum, Fintype.sum_option]

def sectionAt (P : Forms I K) (e : Multi I) :=
  (optionEquivRight K I P).coeff e

lemma section_coeff (P : Forms I K) (e : Multi I) (m : ℕ) :
    (sectionAt P e).coeff m = P.coeff (e.optionElim m) := by
  unfold sectionAt
  induction P using induction_on generalizing m e with
  | C x =>
    have h : e.optionElim m = 0 ↔ e = 0 ∧ m = 0 := by
      constructor
      · intro H
        constructor
        · ext i
          simpa using DFunLike.congr_fun H (some i)
        · simpa using DFunLike.congr_fun H none
      · rintro ⟨rfl,rfl⟩
        ext i
        cases i <;> simp
    rw [optionEquivRight_C,coeff_C,coeff_C]
    simp only [h]
    by_cases he : e = 0 <;> simp only [he, true_and, false_and, ite_true,ite_false,
      Polynomial.coeff_C,Polynomial.coeff_zero]
  | add P Q hP hQ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul]
    cases i with
    | none =>
      rw [optionEquivRight_X_none,mul_comm,coeff_C_mul,mul_comm]
      cases m with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero,coeff_mul_X']
        simp
      | succ m =>
        have h : e.optionElim (m+1) = e.optionElim m + Finsupp.single none 1 := by
          ext i
          cases i <;> simp
        rw [h, coeff_mul_X,Polynomial.coeff_mul_X,hP]

    | some i =>
      have h : e.optionElim m - Finsupp.single (some i) 1 =
          (e - Finsupp.single i 1).optionElim m := by
        ext j
        cases j <;> simp [Finsupp.tsub_apply,Finsupp.single_apply]
      rw [optionEquivRight_X_some,coeff_mul_X', coeff_mul_X',h]
      simp only [Finsupp.mem_support_iff,Finsupp.optionElim_apply_some]
      split
      · exact hP _ _
      · rfl

def shift {J : Type} (x : J → K) : MvPolynomial J K →ₐ[K] MvPolynomial J K :=
  aeval (fun i => X i + C (x i))

def tPoint (I : Type) (t : K) : Option I → K := fun o => o.elim t (fun _ => 0)

lemma section_shift (P : Forms I K) (e : Multi I) (t : K) :
    sectionAt (shift (tPoint I t) P) e = Polynomial.taylor t (sectionAt P e) := by
  have h : (optionEquivRight K I).toAlgHom.comp (shift (tPoint I t)) =
      (MvPolynomial.mapAlgHom (Polynomial.taylorAlgHom t)).comp
        (optionEquivRight K I).toAlgHom := by
    ext i : 1
    cases i <;> simp [shift,tPoint]
  have hh := DFunLike.congr_fun h P
  simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom] at hh
  unfold sectionAt
  rw [hh]
  exact coeff_map _ _ _


lemma root_count [Fintype K] {P : Polynomial K} (hp : P ≠ 0) (m : K → ℕ)
    (h : ∀ t i, i < m t → (Polynomial.taylor t P).coeff i = 0) :
    ∑ t, m t ≤ P.natDegree := by
  classical
  have hc (t : K) : m t ≤ P.roots.count t := by
    rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hp]
    have hdiv := Polynomial.X_pow_dvd_iff.mpr (h t)
    obtain ⟨Q,hQ⟩ := hdiv
    refine ⟨Polynomial.taylor (-t) Q,?_⟩
    have hq := congrArg (Polynomial.taylor (-t)) hQ
    rwa [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero,Polynomial.taylor_mul,
      Polynomial.taylor_pow,Polynomial.taylor_X,map_neg,← sub_eq_add_neg] at hq
  apply (sum_le_sum (s := univ) (fun t _ => hc t)).trans
  have hr : (∑ t, P.roots.count t) = P.roots.card := by
    rw [← P.roots.toFinset_sum_count_eq]
    symm
    apply sum_subset (subset_univ _)
    intro t _ ht
    exact Multiset.count_eq_zero.mpr (by simpa using ht)
  rw [hr]
  exact Polynomial.card_roots' P

end FiniteKakeya.Jet
