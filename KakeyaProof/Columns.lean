module

public import KakeyaProof.Rows

@[expose] public section

/-
The finite array of independent line conditions.
-/

noncomputable section
namespace FiniteKakeya.Jet
open Finset
open scoped Classical
open Family

variable {K I : Type} [Field K] [Fintype K] [Fintype I]

abbrev Columns (s : (I → K) → ℕ) :=
  (y : I → K) × Fin (Fintype.card K * s y) × (I → Fin (s y))

omit [Field K] in
lemma columns_size (s : (I → K) → ℕ) :
    Fintype.card (Columns s) = Fintype.card K * ∑ y, (s y) ^ (Fintype.card I + 1) := by
  simp only [Columns,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,mul_sum,pow_succ',mul_assoc]

lemma shape_bound (K : Type) [Field K] [Fintype K] {m : ℕ} (v : I → Fin m) :
    shape K (multiOf v) ≤ Fintype.card I * Fintype.card K * m := by
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  calc
    _ ≤ ∑ _i : I, Fintype.card K * m := by
      refine sum_le_sum fun i _ => ?_
      rw [multi_apply]
      have h := Nat.mul_le_mul_left (Fintype.card K - 1) (show (v i).val + 1 ≤ m from (v i).isLt)
      have h' : m + (Fintype.card K - 1) * m = Fintype.card K * m := by
        rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
      omega
    _ = _ := by simp [mul_assoc]

lemma multi_degree {m : ℕ} (v : I → Fin m) :
    (multiOf v).degree ≤ Fintype.card I * m := by
  rw [Finsupp.degree_eq_sum]
  simpa using (sum_le_sum (s := univ) (f := fun i => multiOf v i)
    (g := fun _ => m) (fun i _ => (v i).isLt.le))


def grid (s : (I → K) → ℕ) : Family K I (Columns s) where
  height j := Fintype.card I * Fintype.card K * s j.1 + (j.2.1).val
  direction j := j.1
  key j := multiOf j.2.2
  fits j := (shape_bound K j.2.2).trans (Nat.le_add_right _ _)
  unique := by
    rintro ⟨y,j,v⟩ ⟨z,i,w⟩
    dsimp only
    rintro H rfl he
    have hji : j = i := Fin.ext (Nat.add_left_cancel H)
    have hvw : v = w := by
      funext t
      exact Fin.ext (DFunLike.congr_fun he t)
    rw [hji,hvw]

def width (I K : Type) [Fintype I] [Fintype K] := (2 * Fintype.card I + 1) * Fintype.card K

def mass (g : Point I K → ℕ) (b : (I → K) → I → K) (y : I → K) :=
    ∑ t : K, g (t,b y+t • y)

theorem grid_fits (g : Point I K → ℕ) (b : (I → K) → I → K) :
    (grid (mass g b)).FitsWeights (fun p => width I K * g p) b := by
  rintro ⟨y,j,v⟩
  simp only [grid,← mul_sum]
  let q := Fintype.card K
  let d := Fintype.card I
  let s := mass g b y
  change d*q*s + (j:ℕ) + (q-1) * (multiOf v).degree < (2*d+1)*q*s
  have hj : (j:ℕ) < q*s := j.isLt
  have hv : (multiOf v).degree ≤ d*s := multi_degree v
  calc
    _ < d*q*s + q*s + q*(d*s) := Nat.add_lt_add_of_lt_of_le
        (Nat.add_lt_add_left hj _) (Nat.mul_le_mul (Nat.sub_le _ _) hv)
    _ = _ := by ring


theorem line_nat (g : Point I K → ℕ) (b : (I → K) → I → K) :
    (∑ y, (∑ t, g (t,b y + t • y)) ^ (Fintype.card I+1)) ≤
      (2*Fintype.card I+1)^(Fintype.card I+1) * Fintype.card (I → K) *
        ∑ z, g z ^ (Fintype.card I+1) := by
  have h := (grid (mass g b)).size (grid_fits g b)
  rw [columns_size] at h
  simp only [mul_pow,← mul_sum] at h
  apply (Nat.mul_le_mul_left_iff (Fintype.card_pos (α := K))).mp
  apply h.trans
  rw [Fintype.card_fun,width,mul_pow,pow_succ (Fintype.card K)]
  exact le_of_eq (by ring)

end FiniteKakeya.Jet
