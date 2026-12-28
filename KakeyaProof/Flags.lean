module

public import KakeyaProof.Quotient

@[expose] public section

/-
Reduction to lines for all choices of intercepts.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

variable (K : Type) [Field K] (Z : Type) [AddCommGroup Z] [Module K Z]
variable {X : Type} [AddCommGroup X] [Module K X] [Fintype X]
variable [Fintype K] [Fintype Z] [Fintype (X →ₗ[K] Z)]
variable {Y J : Type} [Fintype Y]

def LineBound (ℓ : Y → J → K → Z) (D : ℕ) (C : ℝ) : Prop :=
  ∀ (a : Y → J) (h : Z → ℝ), (∀ z, 0 ≤ h z) →
    (∑ y, (∑ t, h (ℓ y (a y) t)) ^ D) ≤
     C * (Fintype.card Y : ℝ) * ∑ z, h z ^ D

theorem flags {m d n : ℕ} (hd : 0 < d) (hn : n = m+1+d)
    (hx : Fintype.card X ≤ Fintype.card K ^ m)
    (hz : Fintype.card Z = Fintype.card K ^ (d+1))
    {C : ℝ} (hC : 0 ≤ C)
    (ℓ : Y → J → K → Z) (hi : ∀ y j, Function.Injective (ℓ y j))
    (hL : LineBound K Z ℓ (d+1) C)
    (g : X → Z → ℝ) (hg : ∀ x z, 0 ≤ g x z) (hu : ∑ x, ∑ z, g x z ^ n = 1)
    (a : (X →ₗ[K] Z) → Y → J) :
    (∑ B : X →ₗ[K] Z, ∑ y,
        (∑ t, ∑ x, g x (B x + ℓ y (a B y) t) ^ (m+1)) ^ n) ≤
     sliceCost m ^ n * 2^m * (C * (Fintype.card Y : ℝ)) *
       (((m+1:ℕ):ℝ) * Fintype.card (X →ₗ[K] Z)) := by

  let f x z := g x z ^ n
  have hf (x : X) z : 0 ≤ f x z := pow_nonneg (hg _ _) _
  let h := cost K Z m (d+1) f
  have hh B z : 0 ≤ h B z := cost_nonneg K Z m (d+1) f hf B z
  have hh' (B : X →ₗ[K] Z) z :
      h B z ^ (d+1) = budget K Z m (graph K Z f B z) :=
    cost_pow K Z _ _ (by omega) _ hf B z
  have hcost := sliceCost_pos m
  let R := sliceCost m ^ n * 2^m
  have hR : 0 ≤ R := by unfold R; positivity
  let M := C * (Fintype.card Y : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  calc
    _ ≤ ∑ B : X →ₗ[K] Z, R * ∑ y, (∑ t, h B (ℓ y (a B y) t)) ^ (d+1) := by
        refine sum_le_sum fun B _ => ?_
        rw [mul_sum]
        exact sum_le_sum fun y _ => simultaneous K Z hd hn hx hz g hg hu B _ (hi _ _)
    _ ≤ ∑ B : X →ₗ[K] Z, R * (M * ∑ w, h B w ^ (d+1)) :=
        sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hL (a B) (h B) (hh B)) hR
    _ = (R * M) * ∑ B : X →ₗ[K] Z, ∑ w, budget K Z m (graph K Z f B w) := by
        simp only [hh', ← mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (budget_upper K Z m f hf hu) (mul_nonneg hR hM)

end FiniteKakeya
