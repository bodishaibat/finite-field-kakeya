module

public import KakeyaProof.Hermite

@[expose] public section

/-
The distinguished leading coefficient in a linear combination.
-/

noncomputable section
namespace FiniteKakeya.Jet
open Finset MvPolynomial
open scoped Classical

variable {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]

structure Family (K I J : Type) [Field K] [Fintype K] [Fintype I] where
  height : J → ℕ
  direction : J → I → K
  key : J → Multi I
  fits : ∀ j, shape K (key j) ≤ height j
  unique : ∀ i j, height i = height j → direction i = direction j → key i = key j → i = j

namespace Family

variable (F : Family K I J)

def piece (j : J) : Forms I K :=
  brick (F.height j) (F.direction j) (F.key j)

omit [Fintype J] in
lemma piece_hom (j : J) : (F.piece j).IsHomogeneous (F.height j) :=
  brick_hom _ _ (F.fits _)

omit [Fintype J] in
lemma key_bound (j : J) : (F.key j).degree ≤ F.height j := by
  apply le_trans _ (F.fits j)
  rw [Finsupp.degree_eq_sum]
  exact sum_le_sum (fun _ _ => Nat.le_add_right _ _)

def combine (c : J → K) : Forms I K := ∑ j, C (c j) * F.piece j

lemma select (c : J → K) (hc : ∃ j, c j ≠ 0) :
    ∃ j, c j ≠ 0 ∧ (∀ i, c i ≠ 0 → F.height i ≤ F.height j) ∧
       (∀ i, c i ≠ 0 → F.height i = F.height j → (F.key j).degree ≤ (F.key i).degree) := by
  let s := univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using hc
  obtain ⟨i,hi,hmax⟩ := exists_max_image s F.height hs
  let r := s.filter fun j => F.height j = F.height i
  have hr : r.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image r (fun j => (F.key j).degree) hr
  obtain ⟨hjs,hji⟩ := mem_filter.mp hj
  refine ⟨j,(mem_filter.mp hjs).2,?_,?_⟩
  · intro k hk
    rw [hji]
    exact hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  · intro k hk hkj
    exact hmin k (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hk⟩,hkj.trans hji⟩)


lemma leading (c : J → K) (j : J) (b : I → K) (hc : c j ≠ 0)
    (ht : ∀ i, c i ≠ 0 → F.height i ≤ F.height j)
    (hu : ∀ i, c i ≠ 0 → F.height i = F.height j → (F.key j).degree ≤ (F.key i).degree) :
    sectionAt (along (F.direction j) b (F.combine c)) (F.key j) ≠ 0 := by
  let m := F.height j - (F.key j).degree
  have he : F.height j = m + (F.key j).degree := (Nat.sub_add_cancel (F.key_bound j)).symm
  intro hz
  have hi := congrArg (fun p : Polynomial K => p.coeff m) hz
  rw [section_coeff,Polynomial.coeff_zero, combine,map_sum,coeff_sum] at hi
  have H (i : J) : along (F.direction j) b (C (c i)) = C (c i) := by
    simp [along,shift]
  simp only [map_mul,H,coeff_C_mul] at hi
  rw [sum_eq_single_of_mem j (mem_univ _)] at hi
  · rw [along_top (F.piece_hom j) _ _ _ _ he] at hi
    have hd := brick_diagonal (F.height j) (F.direction j) (F.key j)
    rw [atGrid,AlgHom.comp_apply] at hd
    rw [piece] at hi
    exact mul_ne_zero hc hd hi
  · intro i _ hij
    by_cases hci : c i = 0
    · rw [hci,zero_mul]
    apply mul_eq_zero_of_right
    rcases (ht i hci).lt_or_eq with h|h
    · exact along_above (F.piece_hom i) _ _ _ _ (h.trans_eq he)
    rw [along_top (F.piece_hom i) _ _ _ _ (h.trans he)]
    by_contra hne
    have hh : shift (F.direction j) (forget I K (F.piece i)) =
        atGrid (F.direction j) (brick (F.height i) (F.direction i) (F.key i)) := by
      rw [atGrid,AlgHom.comp_apply,piece]
    rw [hh] at hne
    have H' := brick_triangular (y := F.direction i) (z := F.direction j)
      (l := F.height i) (e := F.key i) (u := F.key j) hne (hu i hci h)
    exact hij (F.unique i j h H'.1.symm H'.2.symm)


lemma bound (c : J → K) (j : J) (b : I → K) (ht : ∀ i, c i ≠ 0 → F.height i ≤ F.height j) :
    (sectionAt (along (F.direction j) b (F.combine c)) (F.key j)).natDegree ≤
       F.height j - (F.key j).degree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [section_coeff, combine,map_sum,coeff_sum]
  apply sum_eq_zero
  intro i _
  have H : along (F.direction j) b (C (c i)) = C (c i) := by simp [along,shift]
  rw [map_mul,H,coeff_C_mul]
  by_cases hi : c i = 0
  · rw [hi,zero_mul]
  rw [along_above (F.piece_hom i) _ _ _ _ ((ht i hi).trans_lt
    (show F.height j < m+(F.key j).degree by omega)),mul_zero]


abbrev Point (I K : Type) := K × (I → K)

def FitsWeights (f : Point I K → ℕ) (b : (I → K) → I → K) : Prop :=
  ∀ j, F.height j + (Fintype.card K - 1) * (F.key j).degree <
    ∑ t, f (t, b (F.direction j) + t • F.direction j)

theorem vanishing {f : Point I K → ℕ} {b : (I → K) → I → K} (h : F.FitsWeights f b)
    (c : J → K) (hc : ∀ p : Point I K, Low (f p) (shift (pair p.1 p.2) (F.combine c))) :
    c = 0 := by
  ext j
  change c j = 0
  by_contra hj
  obtain ⟨i,hi,ht,hu⟩ := F.select c ⟨j,hj⟩
  let y := F.direction i
  have h' := slope_bound y (b y) (fun t => f (t,b y + t • y))
    (fun t => hc (t, b y + t • y)) (F.key i)
    (F.leading c i (b y) hi ht hu) (F.bound c i (b y) ht)
  apply (h i).not_ge
  apply h'.trans
  have eq : Fintype.card K * (F.key i).degree =
      (Fintype.card K - 1) * (F.key i).degree + (F.key i).degree := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel Fintype.card_pos]
  rw [eq]
  have := F.key_bound i
  omega

end Family
end FiniteKakeya.Jet
