module

public import KakeyaProof.Jets

@[expose] public section

/-
Polynomial orders under translation and shear.
-/

noncomputable section
namespace FiniteKakeya.Jet
open Finset MvPolynomial
open scoped Classical
variable {K I J : Type} [Field K]

theorem smaller_degree (u : Multi I) (i : I) (hi : i ∈ u.support) :
    (u - Finsupp.single i 1).degree + 1 = u.degree := by
  have h : Finsupp.single i 1 ≤ u := Finsupp.single_le_iff.mpr
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  simpa only [map_add, Finsupp.degree_single] using
    congrArg Finsupp.degree (tsub_add_cancel_of_le h)

theorem high_monomial (x : I → K) (f e : Multi I) (a : K) (h : f.degree ≤ e.degree) :
    (shift x (monomial f a)).coeff e = (monomial f a).coeff e := by
  induction f using Finsupp.induction₂ generalizing e with
  | zero =>
    change (shift x (C a)).coeff e = (C a).coeff e
    simp [shift]
  | add_single i b f _ _ H =>
    clear * - x a i b f H e h
    induction b generalizing e with
    | zero =>
      simp only [Finsupp.single_zero,add_zero] at h ⊢
      exact H e h
    | succ b ih =>
      let u := f + Finsupp.single i b
      have eq : f + Finsupp.single i (b+1) = u + Finsupp.single i 1 := by
        rw [Finsupp.single_add,← add_assoc]
      rw [eq,map_add,Finsupp.degree_single] at h
      rw [eq,monomial_add_single,pow_one,map_mul]
      have hx : shift x (X i) = X i + C (x i) := by simp [shift]
      rw [hx,mul_add,mul_comm _ (C (x i)),AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
          coeff_C_mul,coeff_mul_X',coeff_mul_X']

      have ht : (shift x (monomial u a)).coeff e = 0 := by
        rw [ih e (Nat.le_of_succ_le h)]
        exact (isHomogeneous_monomial a (rfl : u.degree = u.degree)).coeff_eq_zero
          (Nat.ne_of_gt h)
      rw [ht,mul_zero,add_zero]
      split
      · rename_i hi
        exact ih _ (by rw [← smaller_degree e i hi] at h; exact Nat.le_of_succ_le_succ h)
      · rfl

theorem high_shift (x : I → K) {P : MvPolynomial I K} {n : ℕ} (h : P.IsHomogeneous n)
    (e : Multi I) (he : n ≤ e.degree) :
    (shift x P).coeff e = P.coeff e := by
  rw [P.as_sum,map_sum,coeff_sum,coeff_sum]
  apply sum_congr rfl
  intro f hf
  have hf' : f.degree = n := by
    by_contra hne
    exact mem_support_iff.mp hf (h.coeff_eq_zero hne)
  exact high_monomial x f e _ (hf'.le.trans he)

def Low (M : ℕ) (P : MvPolynomial I K) : Prop :=
  ∀ e : Multi I, e.degree < M → P.coeff e = 0

theorem low_linear {P : MvPolynomial I K} {M : ℕ} (h : Low M P)
    (f : I → MvPolynomial J K) (hf : ∀ i, IsHomogeneous (f i) 1) :
    Low M (aeval f P) := by
  intro e he
  rw [P.as_sum,map_sum,coeff_sum]
  apply sum_eq_zero
  intro u hu
  have hmu : M ≤ u.degree := le_of_not_gt (fun H => mem_support_iff.mp hu (h u H))
  have hp := (isHomogeneous_monomial (P.coeff u) (rfl : u.degree = u.degree)).aeval f hf
  rw [one_mul] at hp
  exact hp.coeff_eq_zero (ne_of_lt (he.trans_le hmu))


def slope (y : I → K) (v : Option I) : Forms I K :=
   v.elim (X none) (fun i => X (some i) + C (y i) * X none)

def pair (t : K) (z : I → K) (o : Option I) : K := o.elim t z

def along (y b : I → K) : Forms I K →ₐ[K] Forms I K :=
  (shift (pair 0 b)).comp (aeval (slope y))

theorem slope_hom (y : I → K) (v : Option I) :
    IsHomogeneous (slope y v) 1 := by
  cases v with
  | none => exact isHomogeneous_X K none
  | some i => exact (isHomogeneous_X K (some i)).add ((isHomogeneous_X K none).C_mul (y i))

lemma along_shift (y b : I → K) (t : K) (P : Forms I K) :
    shift (tPoint I t) (along y b P) =
      aeval (slope y) (shift (pair t (b + t • y)) P) := by
  have he : (shift (tPoint I t)).comp (along y b) =
      (aeval (slope y)).comp (shift (pair t (b + t • y))) := by
    ext i : 1
    cases i <;> simp [shift,pair,tPoint,slope,along]
    ring
  exact DFunLike.congr_fun he P

lemma along_hom {P : Forms I K} {n : ℕ} (h : P.IsHomogeneous n) (y : I → K) :
    (aeval (slope y) P).IsHomogeneous n := by
  simpa using (h.aeval _ (slope_hom y))

lemma along_high {P : Forms I K} {n : ℕ} (h : P.IsHomogeneous n) (y b : I → K)
    (e : Multi (Option I)) (he : n ≤ e.degree) :
    (along y b P).coeff e = (aeval (slope y) P).coeff e := by
  rw [along, AlgHom.comp_apply]
  exact high_shift (pair 0 b) (along_hom h y) e he


def forget (I K : Type) [Field K] : Forms I K →ₐ[K] MvPolynomial I K :=
  aeval (fun i => Option.elim i 1 X)

theorem forget_coeff (P : Forms I K) (e : Multi I) :
    (forget I K P).coeff e = (sectionAt P e).eval 1 := by
  have he : forget I K =
      (MvPolynomial.mapAlgHom (Polynomial.aeval (1:K))).comp
       (optionEquivRight K I).toAlgHom := by
    ext i : 1
    cases i <;> simp [forget]
  rw [he,AlgHom.comp_apply, mapAlgHom_apply,coeff_map]
  simp [sectionAt]

theorem forget_slope (P : Forms I K) (y : I → K) :
    forget I K (aeval (slope y) P) = shift y (forget I K P) := by
  have h : (forget I K).comp (aeval (slope y)) =
      (shift y).comp (forget I K) := by
    ext i : 1
    cases i <;> simp [forget,slope,shift]
  exact DFunLike.congr_fun h P

end FiniteKakeya.Jet
