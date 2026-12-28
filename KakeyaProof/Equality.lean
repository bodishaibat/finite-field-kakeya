module

public import KakeyaProof.SharpLine

@[expose] public section

/-
The chart line constant cannot be decreased.
-/

noncomputable section
namespace FiniteKakeya
open Finset Jet
open scoped Classical

variable (K I : Type) [Field K] [Fintype K] [Fintype I]

def witness (p : K × (I → K)) : ℝ :=
  if p.1 = 0 then if p.2 = 0 then Fintype.card K else 0 else 1

lemma witness_nonneg (z : K × (I → K)) : 0 ≤ witness K I z := by
  unfold witness
  split_ifs <;> positivity

lemma witness_line (y : I → K) :
    ∑ t, witness K I (line K (I → K) y 0 t) = (radix K:ℝ) := by
  rw [← add_sum_erase _ _ (mem_univ (0:K))]
  have h : ∑ t ∈ univ.erase (0:K), witness K I (line K (I → K) y 0 t) =
       ∑ _t ∈ univ.erase (0:K), (1:ℝ) := by
    apply sum_congr rfl
    intro t ht
    simp [witness,line,(mem_erase.mp ht).1]
  rw [h,sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
      mul_one,radix,Nat.cast_add]
  simp [witness,line]


lemma witness_pts :
    ∑ p, witness K I p ^ (Fintype.card I+1) =
      (Fintype.card K:ℝ)^Fintype.card I * radix K := by
  rw [Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ (0:K))]
  have h : (∑ t ∈ univ.erase (0:K), ∑ z, witness K I (t,z) ^ (Fintype.card I+1)) =
       ∑ _t ∈ univ.erase (0:K), (Fintype.card K:ℝ)^Fintype.card I := by
    apply sum_congr rfl
    intro t ht
    simp [witness,(mem_erase.mp ht).1]
  have h0 : (∑ z, witness K I (0,z) ^ (Fintype.card I+1)) =
      (Fintype.card K:ℝ)^(Fintype.card I+1) := by
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [witness]
    · intro z _ hz
      simp [witness,hz]
  rw [h,h0,sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
     radix,Nat.cast_add,pow_succ]
  ring


/-- Necessary constant by saturating each selected line simultaneously. -/
theorem lower_lines {C : ℝ}
    (h : LineBound K (K × (I → K)) (line K (I → K)) (Fintype.card I+1) C) :
    sharpFactor K (Fintype.card I) ≤ C := by
  have hh := h (fun _ => 0) (witness K I) (witness_nonneg K I)
  simp only [witness_line,witness_pts,sum_const,card_univ,nsmul_eq_mul] at hh
  have ha : 0 < (radix K : ℝ) := by unfold radix; positivity
  rw [sharpFactor,div_pow,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ ha).mp
  apply (mul_le_mul_iff_right₀
      (show (0:ℝ) < Fintype.card (I → K) by positivity)).mp
  rw [pow_succ] at hh
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

theorem line_constant_iff {C : ℝ} :
    LineBound K (K × (I → K)) (line K (I → K)) (Fintype.card I+1) C ↔
    sharpFactor K (Fintype.card I) ≤ C := by
  refine ⟨lower_lines K I,fun h b g hg => le_trans (sharp_lines K I b g hg) ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (sum_nonneg fun i _ => pow_nonneg (hg i) _)

end FiniteKakeya
