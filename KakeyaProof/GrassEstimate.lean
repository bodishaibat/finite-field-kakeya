module

public import KakeyaProof.Ensemble

@[expose] public section

/-
From graph charts to every direction in an arbitrary ambient space.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical
attribute [local instance] linCount isoCount dirCount

variable (K I X : Type) [Field K] [Fintype K] [Fintype I] [AddCommGroup X] [Module K X]
    [Fintype X] {V : Type} [AddCommGroup V] [Module K V] [Fintype V]
variable {m n : ℕ}

theorem chart_transport (hd : 0 < Fintype.card I) (hn : n = m+1+Fintype.card I)
    (hx : Fintype.card X ≤ Fintype.card K ^ m) (hr : Module.finrank K X = m)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    (a : Grass K V (m+1) → V) (e : (X × K × (I → K)) ≃ₗ[K] V) :
    (∑ j : (X →ₗ[K] (I → K)) × (I → K),
      massOn f (turn e (plane hr j.1 j.2)) (a (turn e (plane hr j.1 j.2))) ^ n) ≤
    (Fintype.card ((X →ₗ[K] (I → K)) × (I → K)) : ℝ) *
      (chartConstant m (Fintype.card I) n * (∑ v, f v ^ ((n:ℝ) / ((m+1:ℕ):ℝ))) ^ (m+1)) := by
  let g (x : X) (z : K × (I → K)) := f (e (x,z))
  let b (E : X →ₗ[K] (I → K)) (y : I → K) :=
    location (e.symm (a (turn e (plane hr E y)))) E y
  have hh := field_graph K I hd hn hx g (fun x z => hf _) b

  have he : (∑ x, ∑ z, g x z ^ ((n:ℝ)/((m+1:ℕ):ℝ))) =
      ∑ v, f v ^ ((n:ℝ)/((m+1:ℕ):ℝ)) := by
    have h := Fintype.sum_equiv e.toEquiv
     (fun u : X × K × (I → K) => g u.1 u.2 ^ ((n:ℝ)/((m+1:ℕ):ℝ)))
     (fun v => f v ^ ((n:ℝ)/((m+1:ℕ):ℝ))) (fun _ => rfl)
    rwa [Fintype.sum_prod_type] at h
  rw [he] at hh
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq (by ring)))
  refine sum_congr rfl fun E _ => sum_congr rfl fun y _ => ?_
  rw [plane_sum]

theorem ensemble_bound (hd : 0 < Fintype.card I) (hn : n = m+1+Fintype.card I)
    (hx : Fintype.card X ≤ Fintype.card K ^ m) (hr : Module.finrank K X = m)
    (hV : Module.finrank K V = n)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    (a : Grass K V (m+1) → V) :
    (∑ U : Grass K V (m+1), massOn f U (a U) ^ n) ≤
    (Fintype.card (Grass K V (m+1)) : ℝ) *
      (chartConstant m (Fintype.card I) n * (∑ v, f v ^ ((n:ℝ) / ((m+1:ℕ):ℝ))) ^ (m+1)) := by
  have he : Module.finrank K (X × K × (I → K)) = Module.finrank K V := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,hr,hV]
    omega
  let e₀ := LinearEquiv.ofFinrankEq _ _ he
  exact transported_bound e₀ (fun j : (X →ₗ[K] (I → K)) × (I → K) => plane hr j.1 j.2)
    (fun U => massOn f U (a U) ^ n) _ (chart_transport K I X hd hn hx hr f hf a)

end FiniteKakeya
