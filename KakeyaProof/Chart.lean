module

public import KakeyaProof.Flags

@[expose] public section

/-
Back from flags to the graph of every slope.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

variable (K : Type) [Field K] (Y : Type) [AddCommGroup Y] [Module K Y]
variable {X : Type} [AddCommGroup X] [Module K X]

def line (a b : Y) (t : K) : K × Y := (t,b+t • a)

theorem line_inj (a b : Y) : Function.Injective (line K Y a b) :=
  fun _ _ h => congrArg Prod.fst h

def shear (a : Y) (B : X →ₗ[K] K × Y) : X →ₗ[K] Y :=
   ((LinearMap.snd K K Y).comp B) - (((LinearMap.fst K K Y).comp B).smulRight a)

@[simp]
lemma shear_apply (a : Y) (B : X →ₗ[K] K × Y) (x : X) :
    shear K Y a B x = (B x).2 - (B x).1 • a := rfl

theorem shear_surj (a : Y) :
    Function.Surjective (shear K Y a (X := X)) := by
  intro E
  refine ⟨LinearMap.prod 0 E,?_⟩
  ext x
  simp

theorem shear_add (a : Y) (B L : X →ₗ[K] K × Y) :
    shear K Y a (B+L) = shear K Y a B + shear K Y a L := by
  ext x
  simp only [shear_apply, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, add_smul]
  abel

variable [Fintype K] [Fintype X] [Fintype Y]
variable [Fintype (X →ₗ[K] Y)] [Fintype (X →ₗ[K] K × Y)]

omit [Fintype Y] [Fintype (X →ₗ[K] Y)] [Fintype (X →ₗ[K] K × Y)] in
theorem sums_equal (G : X → K × Y → ℝ) (a b : Y) (B : X →ₗ[K] K × Y) :
    ∑ t, ∑ x, G x (B x + line K Y a b t) =
    ∑ x, ∑ t : K, G x (t, shear K Y a B x + b + t • a) := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addLeft (B x).1) _ _ ?_
  intro t
  congr 1
  ext
  · rfl
  · simp only [shear_apply, line, Prod.snd_add, Equiv.coe_addLeft, add_smul]
    abel


theorem graph_unit {m d n : ℕ} (hd : 0 < d) (hn : n = m+1+d)
    (hx : Fintype.card X ≤ Fintype.card K ^ m)
    (hy : Fintype.card Y = Fintype.card K ^ d)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : LineBound K (K × Y) (line K Y) (d+1) C)
    (g : X → K × Y → ℝ) (hg : ∀ x z, 0 ≤ g x z) (hu : ∑ x, ∑ z, g x z ^ n = 1)
    (a : (X →ₗ[K] Y) → Y → Y) :
    (∑ E : X →ₗ[K] Y, ∑ y,
        (∑ x, ∑ t : K, g x (t, E x + a E y + t • y) ^ (m+1)) ^ n) ≤
     sliceCost m ^ n * 2^m * (C * (Fintype.card Y : ℝ)) *
       (((m+1:ℕ):ℝ) * Fintype.card (X →ₗ[K] Y)) := by
  let b (B : X →ₗ[K] K × Y) y := a (shear K Y y B) y
  have hz : Fintype.card (K × Y) = Fintype.card K ^ (d+1) := by
    rw [Fintype.card_prod, hy,pow_succ']
  have h := flags K (K × Y) hd hn hx hz hC (line K Y) (line_inj K Y) hL g hg hu b
  let R (y : Y) (E : X →ₗ[K] Y) :=
    (∑ x, ∑ t : K, g x (t, E x + a E y + t • y) ^ (m+1)) ^ n
  have he (B : X →ₗ[K] K × Y) (y : Y) :
      (∑ t, ∑ x, g x (B x + line K Y y (b B y) t) ^ (m+1)) ^ n =
        R y (shear K Y y B) := by
    exact congrArg (fun x : ℝ => x ^ n)
      (sums_equal K Y (fun x z => g x z ^ (m+1)) y (b B y) B)

  simp only [he] at h
  have hpos : 0 < (Fintype.card (X →ₗ[K] K × Y) : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ = ∑ y, (Fintype.card (X →ₗ[K] K × Y) : ℝ) * ∑ E, R y E := by
      rw [← mul_sum,sum_comm]
    _ = (Fintype.card (X →ₗ[K] Y) : ℝ) * ∑ B, ∑ y, R y (shear K Y y B) := by
      rw [sum_comm (s := (univ : Finset (X →ₗ[K] K × Y))), mul_sum]
      exact sum_congr rfl fun y _ => (push_uniform _ (shear_add K Y y)
        (shear_surj K Y y) (R y)).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

end FiniteKakeya
