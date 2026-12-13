module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin

/-!
# Erdős problem 364, the strong gap variant

The definitions of fullness and the last statement below are adapted from
Formal Conjectures (Copyright 2025 The Formal Conjectures Authors, Apache-2.0).
We omit the project-specific attributes and add a quantitative theorem.
The cutoff definitions follow GranvilleRidout. All logs are natural.
-/

@[expose] public section
noncomputable section
namespace Nat

/-- Every prime factor of n divides n to at least the kth power. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/-- Powerful numbers are 2-full. This includes zero and one. -/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

namespace EffectiveGranville
open Real

namespace Bounds

/-- 10⁴ times m, where the theorems take m = ⌈1/ε⌉₊. -/
def E (m : ℕ) : ℕ := 10^4 * m
/-- Power of two with exponent 10¹⁰ times the degree times E. -/
def s (d m : ℕ) : ℕ := 2^(10^10 * d * E m)
/-- Apply the base-two exponential twice to the square of s. -/
def L (d m : ℕ) : ℕ := 2^(2^(s d m ^ 2))
/-- The 200th power of L. -/
def S (d m : ℕ) : ℕ := L d m ^ 200
/-- Power of two with exponent the ceiling of twice the triple exponential of S. -/
def k (d m : ℕ) : ℕ := 2^⌈2 * exp (exp (exp (S d m)))⌉₊
/-- The square of k. -/
def Q (d m : ℕ) : ℕ := k d m ^ 2
/-- The square of Q times the ceiling of the natural exponential of k. -/
def n (d m : ℕ) : ℕ := Q d m ^ 2 * ⌈exp (k d m)⌉₊

end Bounds

/-- The height multiplier, given by the double natural exponential of Bounds.n. -/
def granvilleCutoff (d m : ℕ) : ℝ := exp (exp (Bounds.n d m))

end EffectiveGranville

namespace Erdos364
open Nat (Powerful)
open Real EffectiveGranville

/-- Logarithmic upper bound on the first term of a closely spaced powerful triple. -/
def logBound : ℝ :=
  let two : ℝ := (2 : ℕ)
  8 * (3 / two * log two + 4 * granvilleCutoff 4 4 * (1 + two * log two))

/-- If the outer gap of a powerful triple is at most n^c with 0 < c ≤ 1/(64G),
where G is the degree-four Granville multiplier, then n lies below exp(logBound). -/
public theorem powerful_triple_cutoff (n u v : ℕ) (hn : 0 < n) (hu : 0 < u) (huv : u < v)
    (h₀ : Powerful n) (h₁ : Powerful (n + u)) (h₂ : Powerful (n + v))
    (c : ℝ) (hc : 0 < c) (hsmall : c ≤ 1 / (64 * granvilleCutoff 4 4))
    (hgap : (v : ℝ) ≤ (n : ℝ) ^ c) :
    (n : ℝ) < exp logBound := by sorry

/-- One positive exponent works for the strict gap across two successive steps
in the enumeration of powerful numbers, starting at index zero. -/
public theorem erdos_364.variants.strong :
    ∃ (c : ℝ) (h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c := by sorry

end Erdos364
