module

public import KakeyaProof.Spread

@[expose] public section

/-
Counting free tuples on a finite affine graph.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical

variable (K : Type) [Field K] (Z : Type) [AddCommGroup Z] [Module K Z]
variable {X : Type} [AddCommGroup X] [Module K X] [Fintype X]

def sample {r : ℕ} (f : X → ℝ) (z : X) (v : Fin r → X) : ℝ :=
  if Free K Z z v then ∏ i, f (v i) else 0

def tuples (r : ℕ) (f : X → ℝ) : ℝ :=
  ∑ z, f z * ∑ v : Fin r → X, sample K Z f z v

omit [Fintype X] in
theorem sample_nonneg {r : ℕ} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (z : X) (v : Fin r → X) : 0 ≤ sample K Z f z v := by
  unfold sample
  split
  · exact prod_nonneg fun _ _ => hf _
  · exact le_rfl

theorem tuples_nonneg {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (r : ℕ) :
    0 ≤ tuples K Z r f :=
  sum_nonneg (fun z _ => mul_nonneg (hf z) (sum_nonneg fun v _ => sample_nonneg K Z hf z v))

section Lower
variable [Fintype K] [DecidableEq X]

theorem samples_lower {r : ℕ} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ s : Finset X, ∀ i : ℕ, i < r → s.card ≤ Fintype.card K ^ i →
      a ≤ ∑ x ∈ univ \ s, f x) (z : X) :
    a ^ r ≤ ∑ v : Fin r → X, sample K Z f z v := by
  induction r with
  | zero => simp [sample, free_empty K Z]
  | succ r ih =>
    have ih' := ih (fun s i hi hc => h s i (by omega) hc)
    rw [pow_succ]
    calc
      _ ≤ (∑ v : Fin r → X, sample K Z f z v) * a :=
        mul_le_mul_of_nonneg_right ih' ha
      _ ≤ ∑ v : Fin r → X, ∑ x : X, sample K Z f z (Fin.cons x v) := by
        rw [sum_mul]
        refine sum_le_sum fun v _ => ?_
        by_cases hv : Free K Z z v
        · have lb := h (bad K z v) r (Nat.lt_succ_self _) (card_bad K z v)
          refine (mul_le_mul_of_nonneg_left lb (sample_nonneg K Z hf z v)).trans ?_
          rw [mul_sum]
          refine (sum_le_sum (g := fun x => sample K Z f z (Fin.cons x v)) ?_).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sample_nonneg K Z hf z _)
          intro x hx
          have hx' := free_cons K Z z x v hv (mem_sdiff.mp hx).2
          simp [sample, hv, hx', Fin.prod_univ_succ, mul_comm]
        · rw [show sample K Z f z v = 0 by simp [sample, hv], zero_mul]
          exact sum_nonneg fun _ _ => sample_nonneg K Z hf z _
      _ = _ := by
        rw [sum_comm]
        let e := Fin.consEquiv (n := r) (fun _ => X)
        rw [← Fintype.sum_equiv e (fun p => sample K Z f z (Fin.cons p.1 p.2))
          (fun v => sample K Z f z v) (fun _ => rfl), Fintype.sum_prod_type]

theorem tuples_lower {r : ℕ} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha : 0 ≤ a) (ht : a ≤ ∑ x, f x)
    (h : ∀ s : Finset X, ∀ i : ℕ, i < r → s.card ≤ Fintype.card K ^ i →
      a ≤ ∑ x ∈ univ \ s, f x) :
    a ^ (r+1) ≤ tuples K Z r f := by
  rw [pow_succ']
  apply (mul_le_mul_of_nonneg_right ht (pow_nonneg ha r)).trans
  rw [sum_mul]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (samples_lower K Z hf ha h z) (hf z)

end Lower

section Count

theorem push_uniform {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (φ : G → H)
    (hadd : ∀ x y, φ (x+y) = φ x + φ y)
    (hφ : Function.Surjective φ) (f : H → ℝ) :
    (Fintype.card H : ℝ) * (∑ x, f (φ x)) =
        (Fintype.card G : ℝ) * ∑ y, f y := by
  have aux (y : H) : ∑ x, f (φ x) = ∑ x, f (φ x + y) := by
    obtain ⟨z,rfl⟩ := hφ y
    symm
    exact Fintype.sum_equiv (Equiv.addRight z) _ _ (fun x => by simp [hadd])
  have aux' (x : G) : ∑ y, f (φ x + y) = ∑ y, f y :=
    Fintype.sum_equiv (Equiv.addLeft (φ x)) _ _ (fun _ => rfl)
  calc
    _ = ∑ _y : H, ∑ x, f (φ x) := by simp
    _ = ∑ y : H, ∑ x, f (φ x + y) := Fintype.sum_congr _ _ aux
    _ = ∑ x : G, ∑ y, f y := by
      rw [sum_comm]
      exact Fintype.sum_congr _ _ aux'
    _ = _ := by simp

variable [Fintype Z] [Fintype (X →ₗ[K] Z)]

def graph (f : X → Z → ℝ) (B : X →ₗ[K] Z) (w : Z) (x : X) := f x (B x + w)

omit [Fintype X] in
theorem tuple_image {r : ℕ} (z : X) (v : Fin r → X)
    (hv : Free K Z z v) (f : X → Z → ℝ) :
    (Fintype.card Z : ℝ) ^ r * (∑ B : X →ₗ[K] Z, ∑ w : Z,
          graph K Z f B w z * ∏ i, graph K Z f B w (v i)) =
        (Fintype.card (X →ₗ[K] Z) : ℝ) *
                ((∑ w, f z w) * ∏ i, ∑ w, f (v i) w) := by
  let φ (p : (X →ₗ[K] Z) × Z) : Z × (Fin r → Z) :=
    (p.1 z + p.2, fun i => p.1 (v i) + p.2)
  have hs : Function.Surjective φ := by
    rintro ⟨w,b⟩
    obtain ⟨A,hA⟩ := hv (fun i => b i - w)
    refine ⟨(A, w - A z), Prod.ext (by simp [φ]) ?_⟩
    funext i
    have H := hA i
    rw [map_sub] at H
    change A (v i) + (w - A z) = b i
    calc
      _ = A (v i) - A z + w := by abel
      _ = _ := by rw [H, sub_add_cancel]
  have hp := push_uniform φ (by
      intro x y
      ext i <;> simp only [φ,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,Pi.add_apply] <;> abel)
    hs (fun p => f z p.1 * ∏ i, f (v i) (p.2 i))
  have hc : (0:ℝ) < Fintype.card Z := by positivity
  apply mul_left_cancel₀ hc.ne'
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, φ] at hp
  simp only [graph]
  rw [← mul_assoc,hp]
  have hfun (w : Z) :
      (∑ b : Fin r → Z, f z w * ∏ i, f (v i) (b i)) =
          f z w * ∏ i, ∑ w', f (v i) w' := by
    rw [← mul_sum, Fintype.prod_sum (κ := fun _ : Fin r => Z) (fun i w' => f (v i) w')]
  simp_rw [hfun]
  rw [← sum_mul]
  ring

theorem swap_pairs {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) =
      (∑ c, ∑ d, ∑ a, ∑ b, f a b c d) := by
  let g (p : A × B) (q : C × D) := f p.1 p.2 q.1 q.2
  have h := sum_comm (s := univ) (t := univ) (f := g)
  simp only [Fintype.sum_prod_type,g] at h
  exact h

theorem tuples_upper (r : ℕ) (f : X → Z → ℝ) (hf : ∀ x w, 0 ≤ f x w) :
    (Fintype.card Z : ℝ) ^ r * (∑ B : X →ₗ[K] Z, ∑ w : Z,
        tuples K Z r (graph K Z f B w)) ≤
      (Fintype.card (X →ₗ[K] Z) : ℝ) * (∑ x, ∑ w, f x w) ^ (r + 1) := by
  let m (x : X) := ∑ w, f x w
  have hm (x : X) : 0 ≤ m x := sum_nonneg (fun w _ => hf x w)
  have hp : (∑ x, m x)^r = ∑ v : Fin r → X, ∏ i, m (v i) := by
    have e := Fintype.prod_sum (κ := fun _ : Fin r => X) (fun _ x => m x)
    simpa using e
  have e (z : X) (v : Fin r → X) :
      (Fintype.card Z : ℝ)^r * (∑ B : X →ₗ[K] Z, ∑ w,
        graph K Z f B w z * sample K Z (graph K Z f B w) z v) ≤
      Fintype.card (X →ₗ[K] Z) * (m z * ∏ i, m (v i)) := by
    by_cases hv : Free K Z z v
    · simpa only [sample, hv, ite_true, m] using (tuple_image K Z z v hv f).le
    · simp only [sample, hv, ite_false, mul_zero, sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hm z) (prod_nonneg (fun _ _ => hm _)))
  change _ ≤ (Fintype.card (X →ₗ[K] Z) : ℝ) * (∑ x, m x) ^ (r+1)
  rw [pow_succ', hp, sum_mul]
  unfold tuples
  simp_rw [mul_sum]
  rw [swap_pairs]
  refine sum_le_sum fun z _ => sum_le_sum fun v _ => ?_
  simpa only [mul_sum] using e z v

end Count
end FiniteKakeya
