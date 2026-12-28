module

public import KakeyaProof.Distinguish

@[expose] public section

/-
Counting all point conditions in a box.
-/

noncomputable section
namespace FiniteKakeya.Jet
open Finset MvPolynomial
open scoped Classical

variable {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]

def multiOf {m : ℕ} (v : I → Fin m) : Multi I :=
  Finsupp.equivFunOnFinite.symm (fun i => (v i).val)

@[simp]
lemma multi_apply {m : ℕ} (v : I → Fin m) (i : I) : multiOf v i = (v i).val := rfl

lemma recover {m : ℕ} (e : Multi I) (he : e.degree < m) :
    ∃ v : I → Fin m, multiOf v = e := by
  refine ⟨fun i => ⟨e i, (Finsupp.le_degree i e).trans_lt he⟩,?_⟩
  ext i
  rfl

namespace Family

abbrev Rows (f : Point I K → ℕ) := (p : Point I K) × (Option I → Fin (f p))

variable (F : Family K I J)

def dataAt (f : Point I K → ℕ) (c : J → K) (r : Rows f) : K :=
  (shift (pair r.1.1 r.1.2) (F.combine c)).coeff (multiOf r.2)


theorem rows_injective {f : Point I K → ℕ} {b : (I → K) → I → K} (h : F.FitsWeights f b) :
    Function.Injective (F.dataAt f) := by
  intro c d hcd
  apply sub_eq_zero.mp
  apply F.vanishing h
  intro p e he
  obtain ⟨v,rfl⟩ := recover e he
  have H := congrFun hcd ⟨p,v⟩
  have ht : F.combine (c-d) = F.combine c - F.combine d := by
    simp only [combine,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]
  rw [ht,map_sub,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  exact sub_eq_zero.mpr H

theorem size {f : Point I K → ℕ} {b : (I → K) → I → K} (h : F.FitsWeights f b) :
    Fintype.card J ≤ ∑ p, f p ^ (Fintype.card I + 1) := by
  have hu := Fintype.card_le_of_injective (F.dataAt f) (F.rows_injective h)
  rw [Fintype.card_fun,Fintype.card_fun,Nat.pow_le_pow_iff_right Fintype.one_lt_card] at hu
  simpa only [Rows,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,Fintype.card_option] using hu

end Family
end FiniteKakeya.Jet
