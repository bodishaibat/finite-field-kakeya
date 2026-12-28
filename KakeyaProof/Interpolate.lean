module

public import KakeyaProof.Absolute

@[expose] public section

/-
Elementary interpolation including both boundary cases.
-/

noncomputable section
namespace FiniteKakeya
open Finset
open scoped Classical
attribute [local instance] dirCount

lemma mixed_sum {I : Type} [Fintype I] {u v : I → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∑ i, u i ^ t * v i ^ (1-t) ≤ (∑ i, u i) ^ t * (∑ i, v i) ^ (1-t) := by
  rcases ht.eq_or_lt with ht|ht
  · subst t; simp
  rcases ht'.eq_or_lt with ht'|ht'
  · subst t; simp
  have ht1 : 0 < 1-t := by linarith
  have hp : Real.HolderConjugate t⁻¹ (1-t)⁻¹ := by
    refine ⟨?_, by positivity,by positivity⟩
    simp
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ (f := fun i => u i ^ t)
    (g := fun i => v i ^ (1-t)) hp (fun _ _ => Real.rpow_nonneg (hu _) _)
                            (fun _ _ => Real.rpow_nonneg (hv _) _)
  simpa only [fun i => Real.rpow_rpow_inv (hu i) ht.ne',
     fun i => Real.rpow_rpow_inv (hv i) ht1.ne', one_div, inv_inv] using h

lemma interpolation_scalar {x p r t : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : r*t+p*(1-t)=1) :
    x = (x^r)^t * (x^p)^(1-t) := by
  rw [← Real.rpow_mul hx,← Real.rpow_mul hx,← Real.rpow_add_of_nonneg hx
    (mul_nonneg hr ht) (mul_nonneg hp (by linarith)),he,Real.rpow_one]


lemma parameters {n k p s : ℝ} (hk : 0 < k) (hkn : k < n) (hp : 1 ≤ p)
    (hp' : p ≤ n/k) (hs' : s*(p-1) ≤ (n-k)*p) :
    ∃ t r : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ r ∧
      r*t+p*(1-t)=1 ∧ t*s ≤ n ∧ r*(n/k) = p := by
  have hp0 : 0 < p := by linarith
  have hn : 0 < n := hk.trans hkn
  have hd : 0 < n-k := by linarith
  have den : 0 < (n-k)*p := by positivity
  refine ⟨n*(p-1)/((n-k)*p),p*k/n, div_nonneg
      (mul_nonneg hn.le (sub_nonneg.mpr hp)) den.le, ?_, by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ den]
    linarith [(le_div_iff₀ hk).mp hp']
  · field_simp
    ring
  · rw [div_mul_eq_mul_div,div_le_iff₀ den]
    linarith [mul_le_mul_of_nonneg_left hs' hn.le]
  · field_simp

lemma mixed_average {I : Type} [Fintype I] {u : I → ℝ} (hu : ∀ i, 0 ≤ u i)
    {n : ℕ} (hn : 0 < n) {t s B : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (h₁ : t*s ≤ n) (hB : 1 ≤ B)
    (h : (∑ i, u i ^ n) ≤ Fintype.card I * B ^ n) :
    (∑ i, u i ^ (t*s)) ≤ (Fintype.card I : ℝ) * B ^ s := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hB' := zero_le_one.trans hB
  let y := t*s/n
  have hy : 0 ≤ y := div_nonneg (mul_nonneg ht hs) hn'.le
  have hy' : y ≤ 1 := (div_le_one hn').mpr h₁
  have hny : (n:ℝ)*y = t*s := by unfold y; field_simp
  have hpow (a : ℝ) (ha : 0 ≤ a) : (a ^ n) ^ y = a ^ (t*s) := by
    rw [← Real.rpow_natCast_mul ha,hny]
  let M : ℝ := Fintype.card I
  have hM : 0 ≤ M := by unfold M; positivity
  calc
    _ = ∑ i, (u i ^ n) ^ y * (1:ℝ)^(1-y) := by simp only [fun i => hpow (u i) (hu i), Real.one_rpow,mul_one]
    _ ≤ (∑ i, u i ^ n)^y * (∑ _i : I, (1:ℝ))^(1-y) :=
      mixed_sum (fun i => pow_nonneg (hu i) _) (fun _ => zero_le_one) hy hy'
    _ ≤ (M * B^n)^y * M^(1-y) := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
        (sum_nonneg fun i _ => pow_nonneg (hu i) _) h hy) (Real.rpow_nonneg hM _)
    _ = M * B^(t*s) := by
      rw [Real.mul_rpow hM (pow_nonneg hB' _),hpow B hB',mul_right_comm,
          ← Real.rpow_add_of_nonneg hM hy (sub_nonneg.mpr hy'),show y + (1-y) = 1 by ring,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
      (mul_le_of_le_one_left hs ht')) hM


variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
variable {k n : ℕ}

theorem subset_mass (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (U : Grass K V k) (w : V) :
    massOn f U w ≤ ∑ v, f v := by
  let h (v : U.val) := w + (v : V)
  have hi : Function.Injective h := fun _ _ hxy => Subtype.ext (add_left_cancel hxy)
  have ht := sum_le_sum_of_subset_of_nonneg (f := f)
    (subset_univ (univ.image h)) (fun i _ _ => hf i)
  rw [sum_image hi.injOn] at ht
  exact ht

lemma transfer_one {s p r t : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r) (he : r*t+p*(1-t)=1)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hu : ∑ x, f x ^ p = 1) (U : Grass K V k) (w : V) :
    massOn f U w ^ s ≤ massOn (fun v => f v ^ r) U w ^ (t*s) := by
  let u (z : U.val) := f (w + (z : V)) ^ r
  let v (z : U.val) := f (w + (z : V)) ^ p
  have hu' z : 0 ≤ u z := Real.rpow_nonneg (hf _) _
  have hv z : 0 ≤ v z := Real.rpow_nonneg (hf _) _
  have hH : 0 ≤ massOn f U w := sum_nonneg (fun z _ => hf _)
  have hX : 0 ≤ ∑ z, u z := sum_nonneg (fun z _ => hu' z)

  have hY : ∑ z, v z ≤ 1 := (subset_mass _ (fun x => Real.rpow_nonneg (hf x) p) U w).trans hu.le
  have hk : massOn f U w ≤ (∑ z, u z)^t := by
    calc
      _ = ∑ z, u z ^ t * v z ^ (1-t) := sum_congr rfl
          (fun z _ => interpolation_scalar (hf _) hp hr ht ht' he)
      _ ≤ _ := (mixed_sum hu' hv ht ht').trans
          (mul_le_of_le_one_right (Real.rpow_nonneg hX _)
             (Real.rpow_le_one (sum_nonneg fun z _ => hv z) hY (by linarith)))
  change _ ≤ (∑ z, u z) ^ (t*s)
  rw [Real.rpow_mul hX]
  exact Real.rpow_le_rpow hH hk hs


theorem interpolated_unit [Fintype K] (hk : 0 < k) (hkn : k < n)
    (hV : Module.finrank K V = n) {s p : ℝ} (hs : 0 ≤ s) (hp : 1 ≤ p)
    (hp' : p ≤ (n:ℝ)/k) (hs' : s*(p-1) ≤ ((n:ℝ)-k)*p)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hu : ∑ x, f x ^ p = 1)
    (a : Grass K V k → V) :
    (∑ U : Grass K V k, massOn f U (a U) ^ s) ≤
      (Fintype.card (Grass K V k) : ℝ) * (5 * Real.exp 1)^s := by
  obtain ⟨t,r,ht,ht',hr,he,h₁,h₂⟩ :=
    parameters (show 0 < (k:ℝ) by positivity) (by exact_mod_cast hkn) hp hp' hs'
  let g x := f x ^ r
  have hg x : 0 ≤ g x := Real.rpow_nonneg (hf _) _
  have hgu : ∑ x, g x ^ ((n:ℝ)/k) = 1 := by
    simp only [g,fun i => (Real.rpow_mul (hf i) r ((n:ℝ)/k)).symm,h₂]
    exact hu
  have hG : (∑ U : Grass K V k, massOn g U (a U) ^ n) ≤
      (Fintype.card (Grass K V k) : ℝ) * chartConstant (k-1) (n-k) n := by
    cases k with
    | zero => omega
    | succ m =>
      have H := eot_selection K (m := m) (d := n-(m+1)) (n := n) (by omega) (by omega)
        hV g hg a
      rw [hgu,one_pow,mul_one] at H
      exact H

  have hB : 1 ≤ 5 * Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hG' := hG.trans (mul_le_mul_of_nonneg_left (universal_cost (by omega)) (by positivity))
  calc
    _ ≤ ∑ U : Grass K V k, massOn g U (a U) ^ (t*s) :=
      sum_le_sum fun U _ => transfer_one (zero_le_one.trans hp) hs ht ht' hr he f hf hu U _
    _ ≤ _ := mixed_average (u := fun U : Grass K V k => massOn g U (a U))
      (fun U => sum_nonneg fun _ _ => hg _) (by omega) ht ht' hs h₁ hB hG'

end FiniteKakeya
