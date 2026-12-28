module

public import KakeyaProof.OrderData

@[expose] public section

/-
Simplex interpolation with radix 2q-1.
-/

noncomputable section
namespace FiniteKakeya.Jet
open Finset Family
open scoped Classical

variable {K I : Type} [Field K] [Fintype K] [Fintype I]

def radix (K : Type) [Fintype K] := Fintype.card K + (Fintype.card K - 1)

theorem shape_eq (K : Type) [Field K] [Fintype K] (e : Multi I) :
    shape K e = (Fintype.card K - 1) * Fintype.card I + Fintype.card K * e.degree := by
  have h (i : I) : e i + (Fintype.card K - 1)*(e i + 1) =
      (Fintype.card K - 1) + Fintype.card K * e i := by
    have he : (Fintype.card K - 1)*e i + e i = Fintype.card K*e i := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel Fintype.card_pos]
    rw [mul_add,mul_one]
    omega
  simp only [shape,h,sum_add_distrib,sum_const, card_univ,smul_eq_mul,
    ← mul_sum,Finsupp.degree_eq_sum]
  rw [mul_comm (Fintype.card I)]

lemma same_digits {A H x y : ℕ} (i j : Fin A)
    (he : H + A*x + (i:ℕ) = H + A*y + (j:ℕ)) : x = y ∧ i = j := by
  have hl (a b : ℕ) (hab : a < b) : A*a + A ≤ A*b := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left A hab
  have h : x = y := by
    rcases lt_trichotomy x y with h|h|h
    · have := hl x y h; omega
    · exact h
    · have := hl y x h; omega
  subst y
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel he)⟩


abbrev Labels (s : (I → K) → ℕ) :=
  (y : I → K) × Simplex (Option I) (s y) × Fin (radix K)

omit [Field K] in
lemma label_count (s : (I → K) → ℕ) :
    Fintype.card (Labels s) = radix K * ∑ y, Fintype.card (Simplex (Option I) (s y)) := by
  simp only [Labels,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,← sum_mul]
  rw [mul_comm]

def prism (s : (I → K) → ℕ) : Family K I (Labels s) where
  height j := shape K j.2.1.val.some.some + radix K * j.2.1.val.some none + j.2.2.val
  direction j := j.1
  key j := j.2.1.val.some.some
  fits j := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  unique := by
    rintro ⟨y,x,i⟩ ⟨z,w,j⟩
    dsimp only
    rintro H rfl he
    rw [he] at H
    obtain ⟨hn,hi⟩ := same_digits i j H
    have hxw : x = w := by
      apply same_slot
      calc
        _ = x.val.some.some.optionElim (x.val.some none) := (Finsupp.optionElim_some _).symm
        _ = _ := by rw [he,hn,Finsupp.optionElim_some]
    rw [hi,hxw]

def loadSize (K I : Type) [Fintype K] [Fintype I] (M : ℕ) :=
  radix K * M + (Fintype.card K - 1)*Fintype.card I


theorem fit_degree (M s : ℕ) (x : Simplex (Option I) (M*s)) (i : Fin (radix K)) :
    shape K x.val.some.some + radix K * x.val.some none + i.val +
      (Fintype.card K-1) * x.val.some.some.degree < loadSize K I M * s := by
  let a := radix K
  let c := (Fintype.card K - 1)*Fintype.card I
  let t := x.val.some none + x.val.some.some.degree
  have ht : t < M*s := by
    have h := in_simplex x
    rw [degree_split x.val.some] at h
    unfold t
    omega
  have hs : 1 ≤ s := by
    by_contra! H
    rw [show s=0 by omega,mul_zero] at ht
    omega
  have hM : a*t + a ≤ a*(M*s) := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left a ht
  have hc : c ≤ c*s := Nat.le_mul_of_pos_right _ hs
  have hi : i.val < a := i.isLt
  calc
    _ = c + a*t + i.val := by
        rw [shape_eq]
        dsimp only [c,a,t,radix]
        ring
    _ < c + (a*t + a) := by omega
    _ ≤ c*s + a*(M*s) := Nat.add_le_add hc hM
    _ = _ := by unfold loadSize c a; ring


theorem prism_fit (M : ℕ) (g : Point I K → ℕ) (b : (I → K) → I → K) :
    (prism (fun y => M * mass g b y)).FitsWeights (fun p => loadSize K I M * g p) b := by
  rintro ⟨y,x,i⟩
  rw [← mul_sum]
  exact fit_degree M (mass g b y) x i

end FiniteKakeya.Jet
