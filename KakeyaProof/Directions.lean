module

public import KakeyaProof.Spread
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-
Uniform probability on all subspaces of fixed rank.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

@[instance_reducible] def linCount (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype V] [Fintype W] :
    Fintype (V →ₗ[K] W) := Fintype.ofInjective (fun f : V →ₗ[K] W => (f : V → W))
      (fun _ _ h => DFunLike.coe_injective h)
@[instance_reducible] def isoCount (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype V] [Fintype W] :
    Fintype (V ≃ₗ[K] W) := Fintype.ofInjective (fun f : V ≃ₗ[K] W => (f : V → W))
      (fun _ _ h => DFunLike.coe_injective h)

abbrev Grass (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  { U : Submodule K V // Module.finrank K U = k }

@[instance_reducible] def dirCount (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) [Fintype V] :
    Fintype (Grass K V k) :=
  Fintype.ofInjective (fun U : Grass K V k => (U.val : Set V))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

attribute [local instance] linCount isoCount dirCount
variable {k : ℕ}

def turn (g : V ≃ₗ[K] W) (U : Grass K V k) : Grass K W k :=
  ⟨U.val.map g.toLinearMap,
   (U.val.equivMapOfInjective _ g.injective).finrank_eq.symm.trans U.property⟩


theorem mem_turn (g : V ≃ₗ[K] W) (U : Grass K V k) (x : W) :
    x ∈ (turn g U).val ↔ g.symm x ∈ U.val := Submodule.mem_map_equiv U.val

theorem turn_twice (g : V ≃ₗ[K] V) (e : V ≃ₗ[K] W) (U : Grass K V k) :
    turn (g.trans e) U = turn e (turn g U) := by
  apply Subtype.ext
  apply Submodule.ext
  intro x
  rw [mem_turn,mem_turn,mem_turn]
  rfl

theorem unturn (g : V ≃ₗ[K] W) (U : Grass K V k) : turn g.symm (turn g U) = U := by
  apply Subtype.ext
  apply Submodule.ext
  intro x
  rw [mem_turn,mem_turn,LinearEquiv.symm_symm,g.symm_apply_apply]

def turnEquiv (g : V ≃ₗ[K] W) (k : ℕ) : Grass K V k ≃ Grass K W k where
  toFun := turn g
  invFun := turn g.symm
  left_inv := unturn g
  right_inv := unturn g.symm

variable [Fintype V]

theorem rotate (A B : Grass K V k) : ∃ g : V ≃ₗ[K] V, turn g A = B := by
  obtain ⟨C,hC⟩ := A.val.exists_isCompl
  obtain ⟨D,hD⟩ := B.val.exists_isCompl
  have he := A.property.trans B.property.symm
  have he' : Module.finrank K C = Module.finrank K D := by
    have h := Submodule.finrank_add_eq_of_isCompl hC
    rw [he] at h
    exact Nat.add_left_cancel (h.trans (Submodule.finrank_add_eq_of_isCompl hD).symm)
  let r := LinearEquiv.ofFinrankEq _ _ he
  let s := LinearEquiv.ofFinrankEq _ _ he'

  let g := (A.val.prodEquivOfIsCompl C hC).symm.trans
     ((r.prodCongr s).trans (B.val.prodEquivOfIsCompl D hD))
  have hg (x : A.val) : g x = (r x : V) := by
    unfold g
    rw [LinearEquiv.trans_apply, Submodule.prodEquivOfIsCompl_symm_apply_left,
      LinearEquiv.trans_apply]
    change B.val.prodEquivOfIsCompl D hD (r x,s 0) = _
    rw [map_zero]
    exact (B.val.prodEquivOfIsCompl D hD).symm_apply_eq.mp
        (B.val.prodEquivOfIsCompl_symm_apply_left D hD (r x)) |>.symm
  refine ⟨g,Subtype.ext (Submodule.ext fun x => ?_)⟩
  rw [mem_turn]
  constructor
  · intro hx
    have ht := hg ⟨g.symm x,hx⟩
    rw [g.apply_symm_apply] at ht
    exact ht.symm ▸ (r ⟨g.symm x,hx⟩).property
  · intro hx
    have ht := hg (r.symm ⟨x,hx⟩)
    rw [r.apply_symm_apply] at ht
    have e : g.symm x = (r.symm ⟨x,hx⟩ : V) := g.symm_apply_eq.mpr ht.symm
    rw [e]
    exact (r.symm _).property


variable [Fintype W]

def preturn (W : Type) [AddCommGroup W] [Module K W] (g : V ≃ₗ[K] V) :
    (V ≃ₗ[K] W) ≃ (V ≃ₗ[K] W) where
  toFun e := g.trans e
  invFun e := g.symm.trans e
  left_inv e := by ext; simp
  right_inv e := by ext; simp

theorem uniform_turn (e₀ : V ≃ₗ[K] W) (A : Grass K V k) (H : Grass K W k → ℝ) :
    (Fintype.card (Grass K W k):ℝ) * (∑ e : V ≃ₗ[K] W, H (turn e A)) =
      (Fintype.card (V ≃ₗ[K] W):ℝ) * (∑ U, H U) := by
  have h (B : Grass K V k) :
      (∑ e : V ≃ₗ[K] W, H (turn e A)) = ∑ e : V ≃ₗ[K] W, H (turn e B) := by
    obtain ⟨g,hg⟩ := rotate A B
    symm
    apply Fintype.sum_equiv (preturn W g)
    intro e
    change _ = H (turn (g.trans e) A)
    rw [turn_twice,hg]
  calc
    _ = ∑ _B : Grass K V k, ∑ e : V ≃ₗ[K] W, H (turn e A) := by
      rw [← Fintype.card_congr (turnEquiv e₀ k)]
      simp
    _ = ∑ B : Grass K V k, ∑ e : V ≃ₗ[K] W, H (turn e B) := Fintype.sum_congr _ _ h
    _ = ∑ _e : V ≃ₗ[K] W, ∑ U, H U := by
      rw [sum_comm]
      exact sum_congr rfl fun e _ => Fintype.sum_equiv (turnEquiv e k) _ _ (fun _ => rfl)
    _ = _ := by simp

end FiniteKakeya
