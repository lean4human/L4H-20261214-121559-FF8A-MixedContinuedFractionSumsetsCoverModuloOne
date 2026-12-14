import Mathlib

open Filter
open scoped Topology

/-- Evaluate a finite regular continued fraction with integer part zero. -/
private noncomputable def regularCF (digits : List ℕ) : ℝ :=
  digits.foldr (fun digit tail => ((digit : ℝ) + tail)⁻¹) 0

/-- Infinite regular continued fractions are limits of their finite prefixes. -/
private def infiniteRegularCF (allowed : ℕ → Prop) : Set ℝ :=
  {x | ∃ digits : ℕ → ℕ, (∀ i, allowed (digits i)) ∧
    Tendsto (fun n => regularCF ((List.range n).map digits)) atTop (𝓝 x)}

private def upperBoundedCF (bound : ℕ) : Set ℝ :=
  infiniteRegularCF (fun digit => 1 ≤ digit ∧ digit ≤ bound)

/-- The finite branch includes zero through the empty list. -/
private def lowerBoundedCF (bound : ℕ) : Set ℝ :=
  infiniteRegularCF (fun digit => 1 ≤ digit ∧ bound ≤ digit) ∪
    {y | ∃ digits : List ℕ, (∀ digit ∈ digits, 1 ≤ digit ∧ bound ≤ digit) ∧
      y = regularCF digits}

/-- Gravgaard and Lee, Conjecture 2.7, arXiv:2506.12513v2, p. 8. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ r : ℝ,
    ∃ x ∈ upperBoundedCF (2 * k), ∃ y ∈ lowerBoundedCF k,
      ∃ m : ℤ, x + y = r + (m : ℝ)
