module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

/-
The linear interpolation property for tuples.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

variable (K : Type) [Field K] (Z : Type) [AddCommGroup Z] [Module K Z]
variable {X : Type} [AddCommGroup X] [Module K X]

def Free {r : ℕ} (z : X) (u : Fin r → X) : Prop :=
  ∀ b : Fin r → Z, ∃ A : X →ₗ[K] Z, ∀ i, A (u i - z) = b i

theorem free_empty (z : X) (u : Fin 0 → X) : Free K Z z u := by
  exact fun _ => ⟨0, fun i => Fin.elim0 i⟩

def bad [Fintype K] {r : ℕ} (z : X) (u : Fin r → X) : Finset X :=
  univ.image (fun c : Fin r → K => z + ∑ i, c i • (u i - z))

theorem card_bad [Fintype K] {r : ℕ} (z : X) (u : Fin r → X) :
    (bad K z u).card ≤ Fintype.card K ^ r := by
  unfold bad
  refine card_image_le.trans ?_
  simp

theorem free_cons [Fintype K] {r : ℕ} (z x : X) (u : Fin r → X)
    (hu : Free K Z z u) (hx : x ∉ bad K z u) :
    Free K Z z (Fin.cons x u) := by
  have hspan : x - z ∉ Submodule.span K (Set.range (fun i => u i - z)) := by
    intro h
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
    apply hx
    exact mem_image.mpr ⟨c,mem_univ _,by rw [hc, add_sub_cancel]⟩
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hspan inferInstance
  have hvanish (i : Fin r) : φ (u i - z) = 0 := by
    have hi : u i - z ∈ Submodule.span K (Set.range (fun j => u j - z)) :=
      Submodule.subset_span ⟨i,rfl⟩
    have he := Submodule.mem_map_of_mem (f := φ) hi
    rwa [hker,Submodule.mem_bot] at he
  intro b
  obtain ⟨A,hA⟩ := hu (fun i => b i.succ)
  refine ⟨A + φ.smulRight ((φ (x-z))⁻¹ • (b 0 - A (x-z))), ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero,LinearMap.add_apply,LinearMap.smulRight_apply]
    rw [smul_inv_smul₀ hφ, add_sub_cancel]
  | succ i =>
    simp only [Fin.cons_succ,LinearMap.add_apply,LinearMap.smulRight_apply,hvanish,
      zero_smul, add_zero,hA]

end FiniteKakeya
