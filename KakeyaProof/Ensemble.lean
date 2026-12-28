module

public import KakeyaProof.Directions
public import KakeyaProof.FieldGraph

@[expose] public section

/-
Transporting an averaged bound to the Grassmannian.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical
attribute [local instance] linCount isoCount dirCount

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

lemma transported_bound [Fintype V] [Fintype W] {k : ℕ} (e₀ : V ≃ₗ[K] W)
    {J : Type} [Fintype J] [Nonempty J] (A : J → Grass K V k) (H : Grass K W k → ℝ)
    (R : ℝ) (h : ∀ e : V ≃ₗ[K] W, ∑ j, H (turn e (A j)) ≤ Fintype.card J * R) :
    ∑ U, H U ≤ (Fintype.card (Grass K W k) : ℝ) * R := by
  have : Nonempty (V ≃ₗ[K] W) := ⟨e₀⟩
  have hp : 0 < (Fintype.card J : ℝ) * Fintype.card (V ≃ₗ[K] W) := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = ∑ _j : J, ((Fintype.card (V ≃ₗ[K] W):ℝ) * ∑ U, H U) := by simp [mul_assoc]
    _ = ∑ j : J, (Fintype.card (Grass K W k) : ℝ) * ∑ e : V ≃ₗ[K] W, H (turn e (A j)) :=
      sum_congr rfl fun j _ => (uniform_turn e₀ (A j) H).symm
    _ = (Fintype.card (Grass K W k) : ℝ) * ∑ e : V ≃ₗ[K] W, ∑ j : J, H (turn e (A j)) :=
      by rw [← mul_sum,sum_comm]
    _ ≤ (Fintype.card (Grass K W k) : ℝ) * ∑ _e : V ≃ₗ[K] W, Fintype.card J * R :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun e _ => h e)) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring


variable {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

def embedChart (E : X →ₗ[K] Y) (y : Y) : (X × K) →ₗ[K] X × K × Y where
  toFun v := (v.1,v.2,E v.1 + v.2 • y)
  map_add' u v := by
    simp [add_smul]
    abel
  map_smul' a v := by simp [smul_add,mul_smul]

lemma embed_inj (E : X →ₗ[K] Y) (y : Y) : Function.Injective (embedChart E y) := by
  intro u v h
  exact Prod.ext (congrArg (fun w : X × K × Y => w.1) h) (congrArg (fun w : X × K × Y => w.2.1) h)

def plane [Fintype X] {m : ℕ} (hx : Module.finrank K X = m) (E : X →ₗ[K] Y)
    (y : Y) : Grass K (X × K × Y) (m+1) := by
  refine ⟨LinearMap.range (embedChart E y),?_⟩
  rw [← (LinearEquiv.ofInjective _ (embed_inj E y)).finrank_eq,
    Module.finrank_prod, hx, Module.finrank_self]

def massOn [Fintype W] {k : ℕ} (f : W → ℝ) (U : Grass K W k) (w : W) : ℝ :=
  ∑ z : U.val, f (w + (z : W))

lemma plane_equiv [Fintype X] {m : ℕ} (hx : Module.finrank K X = m) (E : X →ₗ[K] Y)
    (y : Y) (e : (X × K × Y) ≃ₗ[K] W) :
    ∃ L : (X × K) ≃ₗ[K] (turn e (plane hx E y)).val,
      ∀ p, (L p : W) = e (embedChart E y p) := by
  exact ⟨(LinearEquiv.ofInjective _ (embed_inj E y)).trans
      ((plane hx E y).val.equivMapOfInjective e.toLinearMap e.injective),fun _ => rfl⟩


def location (v : X × K × Y) (E : X →ₗ[K] Y) (y : Y) :=
  v.2.2 - E v.1 - v.2.1 • y

theorem plane_sum [Fintype K] [Fintype X] [Fintype W] {m : ℕ}
    (hx : Module.finrank K X = m) (E : X →ₗ[K] Y) (y : Y)
    (e : (X × K × Y) ≃ₗ[K] W) (w : W) (f : W → ℝ) :
    massOn f (turn e (plane hx E y)) w =
     ∑ x, ∑ t : K, f (e (x,t,E x + location (e.symm w) E y + t • y)) := by
  obtain ⟨L,hL⟩ := plane_equiv hx E y e
  let v := e.symm w
  let a : X × K := (v.1,v.2.1)
  let T (p : X × K) := f (e (p.1,p.2,E p.1 + location v E y + p.2 • y))
  calc
    _ = ∑ p : X × K, f (w + e (embedChart E y p)) := by
      symm
      apply Fintype.sum_equiv L.toEquiv
      intro p
      change _ = f (w + (L p : W))
      rw [hL]

    _ = ∑ p, T p := by
      apply Fintype.sum_equiv (Equiv.addLeft a)
      intro p
      have he : w + e (embedChart E y p) = e (v + embedChart E y p) := by
        simp [v]
      rw [he]
      unfold T
      congr 2
      change v + embedChart E y p =
        ((a+p).1,(a+p).2,E (a+p).1 + location v E y + (a+p).2 • y)
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp [a,embedChart,location,add_smul]
      abel
    _ = _ := Fintype.sum_prod_type T

end FiniteKakeya
