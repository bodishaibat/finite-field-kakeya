module

public import KakeyaProof.Targets
public import KakeyaProof.Columns

@[expose] public section

/-
Weighted finite-field line estimate.
-/

noncomputable section
namespace FiniteKakeya
open Finset Filter
open scoped Classical Topology

variable (K I : Type) [Field K] [Fintype K] [Fintype I]

/-- A nonoptimal line constant. -/
def linePower (d : ℕ) : ℝ := (2 * (d : ℝ) + 1) ^ (d+1)

lemma line_scaled (g : K × (I → K) → ℕ) (b : (I → K) → (I → K)) {u : ℝ} (hu : 0 < u) :
    ∑ y, (∑ t, (g (line K (I → K) y (b y) t) : ℝ) / u) ^ (Fintype.card I+1) ≤
     linePower (Fintype.card I) * Fintype.card (I → K) *
       (∑ z, ((g z : ℝ) / u) ^ (Fintype.card I+1)) := by
  simp only [← sum_div,div_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold linePower line
  exact_mod_cast Jet.line_nat g b

lemma ceil_value {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    x ≤ (⌈x*u⌉₊ : ℝ) / u ∧ (⌈x*u⌉₊ : ℝ) / u ≤ x + 1/u := by
  rw [le_div_iff₀ hu, div_le_iff₀ hu, add_mul,div_mul_cancel₀ _ hu.ne']
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (mul_nonneg hx hu.le)).le⟩


theorem weighted_lines :
    LineBound K (K × (I → K)) (line K (I → K)) (Fintype.card I+1)
      (linePower (Fintype.card I)) := by
  intro b h hh
  let N := Fintype.card I + 1
  let C : ℝ := linePower (Fintype.card I) * Fintype.card (I → K)
  have hC : 0 ≤ C := by unfold C linePower; positivity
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
  refine le_trans ?_ ((line_scaled K I g b hu).trans ?_)
  · refine sum_le_sum fun y _ =>
      pow_le_pow_left₀ (sum_nonneg fun _ _ => hh _) (sum_le_sum fun t _ => ?_) _
    exact (ceil_value (hh _) hu).1
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) hC
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg (g z)) hu.le) (ceil_value (hh z) hu).2 _

end FiniteKakeya
