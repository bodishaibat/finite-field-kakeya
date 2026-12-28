module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

noncomputable section
namespace FiniteKakeya
open scoped Classical
open Finset

abbrev Grass (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  { U : Submodule K V // Module.finrank K U = k }

@[instance_reducible] def dirCount (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) [Fintype V] :
    Fintype (Grass K V k) :=
  Fintype.ofInjective (fun U : Grass K V k => (U.val : Set V))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

attribute [local instance] dirCount

/-- The endpoint, with the sum over directions left unnormalized. -/
theorem planeEndpoint (K : Type) [Field K] [Fintype K]
    {V : Type} [AddCommGroup V] [Module K V] [Fintype V]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hV : Module.finrank K V = n) (f : V → ℝ) :
    (∑ U : {S : Submodule K V // Module.finrank K S = k},
        (univ.sup' univ_nonempty (fun a : V => ∑ z : U.val, |f (a + (z : V))|)) ^ n) ≤
    (Fintype.card {S : Submodule K V // Module.finrank K S = k} : ℝ) *
      ((5 * Real.exp 1)^n * (∑ v, |f v| ^ ((n:ℝ) / k)) ^ k) := by
  sorry

/-- The finite output exponents. The factor counting directions converts the left sum to a power mean. -/
theorem planeRange (K : Type) [Field K] [Fintype K]
    {V : Type} [AddCommGroup V] [Module K V] [Fintype V]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hV : Module.finrank K V = n)
    {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) (hp' : p ≤ (n : ℝ) / k)
    (hs' : s * (p - 1) ≤ ((n : ℝ) - k) * p) (f : V → ℝ) :
    (∑ U : Grass K V k,
      (univ.sup' univ_nonempty (fun a : V => ∑ z : U.val, |f (a + (z : V))|)) ^ s) ≤
    (Fintype.card (Grass K V k) : ℝ) * (5 * Real.exp 1) ^ s *
      (∑ v, |f v| ^ p) ^ (s / p) := by
  sorry

/-- The input exponent one gives a pointwise bound for every direction. -/
theorem planeSup (K : Type) [Field K]
    {V : Type} [AddCommGroup V] [Module K V] [Fintype V]
    {k : ℕ} (f : V → ℝ) (U : Grass K V k) :
    univ.sup' univ_nonempty (fun a : V => ∑ z : U.val, |f (a + (z : V))|) ≤
      ∑ v, |f v| := by
  sorry

/-- For graph directions the smallest moment multiplier is ((q + (q - 1)) / q)^d. The subtraction is in the natural numbers and q is a field size. -/
theorem lineMoment (K I : Type) [Field K] [Fintype K] [Fintype I]
    {C : ℝ} :
    (∀ (b : (I → K) → (I → K)) (h : K × (I → K) → ℝ), (∀ z, 0 ≤ h z) →
      (∑ y, (∑ t : K, h (t, b y + t • y)) ^ (Fintype.card I + 1)) ≤
        C * (Fintype.card (I → K) : ℝ) * ∑ z, h z ^ (Fintype.card I + 1)) ↔
      (((Fintype.card K + (Fintype.card K - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ)) ^
        Fintype.card I ≤ C := by
  sorry

end FiniteKakeya
