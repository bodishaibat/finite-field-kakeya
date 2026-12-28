module

public import KakeyaProof.SharpLine

@[expose] public section

/-
The full real-weight chart theorem without a line premise.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

variable (K I : Type) [Field K] [Fintype K] [Fintype I]
variable {X : Type} [AddCommGroup X] [Module K X] [Fintype X]
variable [Fintype (X →ₗ[K] (I → K))] [Fintype (X →ₗ[K] K × (I → K))]

def chartConstant (m d n : ℕ) := sliceCost m ^ n * ((m+1:ℕ):ℝ) * 2^m * 2^d

theorem simple_lines :
    LineBound K (K × (I → K)) (line K (I → K)) (Fintype.card I+1)
      (2^Fintype.card I) := by
  have h : sharpFactor K (Fintype.card I) ≤ 2 ^ Fintype.card I := by
    unfold sharpFactor
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    unfold Jet.radix
    exact_mod_cast (show Fintype.card K + (Fintype.card K - 1) ≤ 2 * Fintype.card K by omega)
  intro b g hg
  exact (sharp_lines K I b g hg).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (sum_nonneg fun i _ => pow_nonneg (hg i) _))

theorem field_graph {m n : ℕ} (hd : 0 < Fintype.card I)
    (hn : n = m+1+Fintype.card I)
    (hx : Fintype.card X ≤ Fintype.card K ^ m)
    (f : X → K × (I → K) → ℝ) (hf : ∀ x z, 0 ≤ f x z)
    (a : (X →ₗ[K] (I → K)) → (I → K) → (I → K)) :
    (∑ E : X →ₗ[K] (I → K), ∑ y,
        (∑ x, ∑ t : K, f x (t, E x + a E y + t • y)) ^ n) ≤
      chartConstant m (Fintype.card I) n *
       ((Fintype.card (I → K) : ℝ) * Fintype.card (X →ₗ[K] (I → K))) *
       (∑ x, ∑ z, f x z ^ ((n:ℝ)/((m+1:ℕ):ℝ))) ^ (m+1) :=
  eot_graph K (I → K) hd hn hx Fintype.card_fun (by positivity)
     (simple_lines K I) f hf a

end FiniteKakeya
