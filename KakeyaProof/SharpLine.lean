module

public import KakeyaProof.JetCounts
public import KakeyaProof.LineEstimate

@[expose] public section

/-
Sharp upper estimate on the complete graph chart.
-/

noncomputable section
namespace FiniteKakeya
open Finset Filter Jet Family
open scoped Classical Topology

variable {K I : Type} [Fintype I] [Field K] [Fintype K]

theorem precise_integers (g : Point I K → ℕ) (b : (I → K) → I → K) :
    (∑ y, (mass g b y : ℝ) ^ (Fintype.card I+1)) ≤
       (radix K : ℝ) ^ Fintype.card I * ∑ p, (g p:ℝ) ^ (Fintype.card I+1) := by
  let D := Fintype.card (Option I)
  let a := (radix K : ℝ)
  let c := (((Fintype.card K - 1)*Fintype.card I + D:ℕ) : ℝ)
  let B := ∑ p, (g p:ℝ) ^ D
  have ha : 0 < a := by unfold a radix; positivity
  have ht : Tendsto (fun M : ℕ => (a + c*(1 / ((M:ℝ)+1))) ^ D * B)
             atTop (𝓝 (a^D*B)) := by
    have h := ((tendsto_const_nhds (x := a) |>.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c)).pow D).mul_const B
    simpa using h
  have h1 := le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall (fun M => scaled_integers M g b))
  apply (mul_le_mul_iff_right₀ ha).mp
  simpa only [B,D,a,Fintype.card_option, pow_succ' (radix K:ℝ), mul_assoc] using h1


def sharpFactor (K : Type) [Fintype K] (d : ℕ) :=
  ((radix K:ℝ)/(Fintype.card K:ℝ)) ^ d

theorem sharpFactor_nonneg (K : Type) [Fintype K] (d : ℕ) : 0 ≤ sharpFactor K d := by
  unfold sharpFactor
  positivity

theorem sharp_card (g : Point I K → ℕ) (b : (I → K) → I → K) :
    (∑ y, (∑ t, (g (line K (I → K) y (b y) t) : ℝ)) ^ (Fintype.card I+1)) ≤
       sharpFactor K (Fintype.card I) * Fintype.card (I → K) *
       ∑ p, (g p:ℝ) ^ (Fintype.card I+1) := by
  have h := precise_integers g b
  simp only [mass,Nat.cast_sum] at h
  rw [sharpFactor,div_pow,Fintype.card_fun,Nat.cast_pow,div_mul_cancel₀ _ (by positivity)]
  exact h


variable (K I)

lemma sharp_scaled (g : K × (I → K) → ℕ) (b : (I → K) → (I → K)) {u : ℝ} (hu : 0 < u) :
    ∑ y, (∑ t, (g (line K (I → K) y (b y) t) : ℝ) / u) ^ (Fintype.card I+1) ≤
     sharpFactor K (Fintype.card I) * Fintype.card (I → K) *
       (∑ z, ((g z : ℝ) / u) ^ (Fintype.card I+1)) := by
  simp only [← sum_div,div_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sharp_card g b

theorem sharp_lines :
    LineBound K (K × (I → K)) (line K (I → K)) (Fintype.card I+1)
      (sharpFactor K (Fintype.card I)) := by
  intro b h hh
  let N := Fintype.card I + 1
  let C : ℝ := sharpFactor K (Fintype.card I) * Fintype.card (I → K)
  have hC : 0 ≤ C := by unfold C sharpFactor; positivity
  have ht (z : K × (I → K)) :
      Tendsto (fun i : ℕ => (h z + 1/((i:ℝ)+1)) ^ N) atTop (𝓝 (h z ^ N)) := by
    have h0 : Tendsto (fun i : ℕ => h z + 1/((i:ℝ)+1)) atTop (𝓝 (h z + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h0
    exact h0.pow _
  have hl := (tendsto_finsetSum univ (fun i _ => ht i)).const_mul C
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hl (Eventually.of_forall ?_)
  intro i
  let u := (i:ℝ)+1
  have hu : 0 < u := by unfold u; positivity
  let g (z : K × (I → K)) := ⌈h z * u⌉₊
  refine le_trans ?_ ((sharp_scaled K I g b hu).trans ?_)
  · refine sum_le_sum fun y _ =>
      pow_le_pow_left₀ (sum_nonneg fun _ _ => hh _) (sum_le_sum fun t _ => ?_) _
    exact (ceil_value (hh _) hu).1
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) hC
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg (g z)) hu.le) (ceil_value (hh z) hu).2 _

end FiniteKakeya
