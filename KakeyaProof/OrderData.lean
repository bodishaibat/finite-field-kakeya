module

public import KakeyaProof.Simplex
public import KakeyaProof.Columns

@[expose] public section

/-
Linear conditions to total order below the prescribed multiplicities.
-/

noncomputable section
namespace FiniteKakeya.Jet.Family
open Finset MvPolynomial
open scoped Classical

variable {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]

abbrev Orders (f : Point I K → ℕ) := (p : Point I K) × Simplex (Option I) (f p)

variable (F : Family K I J)

def jetValue (f : Point I K → ℕ) (c : J → K) (r : Orders f) : K :=
  (shift (pair r.1.1 r.1.2) (F.combine c)).coeff r.2.val.some

theorem jet_injective {f : Point I K → ℕ} {b : (I → K) → I → K} (h : F.FitsWeights f b) :
    Function.Injective (F.jetValue f) := by
  intro c d hcd
  apply sub_eq_zero.mp
  apply F.vanishing h
  intro p e he
  have H := congrFun hcd ⟨p,extendDegree e he⟩
  simp only [jetValue,extend_key] at H
  have ht : F.combine (c-d) = F.combine c - F.combine d := by
    simp only [combine,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]
  rw [ht,map_sub,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  exact sub_eq_zero.mpr H

theorem number {f : Point I K → ℕ} {b : (I → K) → I → K} (h : F.FitsWeights f b) :
    Fintype.card J ≤ ∑ p, Fintype.card (Simplex (Option I) (f p)) := by
  have hu := Fintype.card_le_of_injective (F.jetValue f) (F.jet_injective h)
  rw [Fintype.card_fun,Fintype.card_fun,Nat.pow_le_pow_iff_right Fintype.one_lt_card] at hu
  simpa only [Orders,Fintype.card_sigma] using hu

end FiniteKakeya.Jet.Family
