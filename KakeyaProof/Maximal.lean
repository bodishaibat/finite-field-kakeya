module

public import KakeyaProof.GrassEstimate

@[expose] public section

/-
Finite-field k-plane maximal estimates, every dimension.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical
attribute [local instance] linCount isoCount dirCount

variable (K : Type) [Field K] [Fintype K]
variable {V : Type} [AddCommGroup V] [Module K V] [Fintype V]

variable {m d n : ℕ}

theorem eot_selection (hd : 0 < d) (hn : n = m+1+d)
    (hV : Module.finrank K V = n) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    (a : Grass K V (m+1) → V) :
    (∑ U : Grass K V (m+1), massOn f U (a U) ^ n) ≤
    (Fintype.card (Grass K V (m+1)) : ℝ) *
      (chartConstant m d n * (∑ v, f v ^ ((n:ℝ) / ((m+1:ℕ):ℝ))) ^ (m+1)) := by
  have hx : Fintype.card (Fin m → K) ≤ Fintype.card K ^ m := by
    rw [Fintype.card_fun,Fintype.card_fin]
  have hr : Module.finrank K (Fin m → K) = m := by
    rw [Module.finrank_pi,Fintype.card_fin]
  have H := ensemble_bound K (Fin d) (Fin m → K) (by simpa using hd)
    (show n = m+1+Fintype.card (Fin d) by simpa using hn) hx hr hV f hf a
  rwa [Fintype.card_fin] at H

def score {k : ℕ} (f : V → ℝ) (U : Grass K V k) : ℝ :=
  univ.sup' univ_nonempty (fun w => massOn f U w)

omit [Fintype K] in
theorem scores_attained {k : ℕ} (f : V → ℝ) :
    ∃ a : Grass K V k → V, ∀ U, score K f U = massOn f U (a U) := by
  have h (U : Grass K V k) : ∃ w, score K f U = massOn f U w := by
    obtain ⟨w,_,hw⟩ := exists_mem_eq_sup' univ_nonempty (fun w => massOn f U w)
    exact ⟨w,hw⟩
  exact Classical.axiomOfChoice h


/-- Probability on rank k subspaces, counting measure on V and each translate.
The input is the pointwise absolute value of any real function. -/
theorem finite_eot {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hV : Module.finrank K V = n)
    (f : V → ℝ) :
    (∑ U : Grass K V k, score K (fun x => |f x|) U ^ n) ≤
    (Fintype.card (Grass K V k) : ℝ) *
      (chartConstant (k-1) (n-k) n * (∑ v, |f v| ^ ((n:ℝ) / k)) ^ k) := by
  obtain ⟨a,ha⟩ := scores_attained K (k := k) (fun v => |f v|)
  simp_rw [ha]
  cases k with
  | zero => omega
  | succ m =>
    exact eot_selection K (m := m) (d := n-(m+1)) (n := n) (by omega) (by omega)
      hV _ (fun v => abs_nonneg (f v)) a

end FiniteKakeya
