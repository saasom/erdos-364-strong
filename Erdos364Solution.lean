module

public import Solution
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform power gap for powerful numbers

Adapted definitions and statement from Formal Conjectures
(Copyright 2025 The Formal Conjectures Authors, Apache-2.0).
For a triple with offsets u,v we use a moving cubic, counting the simple
point at infinity. Its coefficient norm is exactly (1+u)(1+v).
-/

@[expose] public section
noncomputable section
namespace Nat

/-- Every prime factor of n divides n to at least the kth power. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/-- Powerful numbers are 2-full. This includes zero and one. -/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

namespace Erdos364
open Nat (Powerful)
open Real EffectiveGranville

/-- Logarithmic upper bound on the first term of a closely spaced powerful triple. -/
def logBound : ℝ :=
  let two : ℝ := (2 : ℕ)
  8 * (3 / two * log two + 4 * granvilleCutoff 4 4 * (1 + two * log two))

/-- The product stays powerful even when its factors have common primes. -/
private theorem powerful_mul {a b : ℕ} (ha : Powerful a) (hb : Powerful b) :
    Powerful (a * b) := by
  intro p hp
  obtain ⟨hp', hdiv, hne⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨ha', hb'⟩ := mul_ne_zero_iff.mp hne
  rcases hp'.dvd_mul.mp hdiv with h | h
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨hp', h, ha'⟩)) _
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨hp', h, hb'⟩)) _

/-- The square of the radical divides any positive powerful number. -/
private theorem rad_sq_dvd {m : ℕ} (hm : 0 < m) (h : Powerful m) : rad m ^ 2 ∣ m := by
  rw [rad, ← Finset.prod_pow]
  refine dvd_trans ?_ (Nat.prod_primeFactors_pow_factorization hm.ne').symm.dvd
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p ?_
  exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hm.ne').mp (h p hp)

/-- The radical of a positive powerful number bounded by x³ is at most x^(3/2). -/
private theorem log_rad_le {m : ℕ} {x : ℝ} (hm : 0 < m) (h : Powerful m)
    (hsize : (m : ℝ) ≤ x ^ 3) :
    log (rad m) ≤ 3 / 2 * log x := by
  have hr : 0 < rad m := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hs : (rad m : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm (rad_sq_dvd hm h)
  have hl := log_le_log (by positivity) (hs.trans hsize)
  rw [log_pow, log_pow] at hl
  norm_num at hl
  linarith

open Polynomial

/-- A linear factor with root the negative of the offset. -/
private def linear (t : ℕ) : ℤ[X] := X + C (t : ℤ)

/-- The three linear factors associated with a triple of integers. -/
private def cubic (u v : ℕ) : ℤ[X] := linear 0 * linear u * linear v

/-- The offset factor is monic. -/
private theorem linear_monic (t : ℕ) : (linear t).Monic := monic_X_add_C _

/-- The three factors contribute one degree each. -/
private theorem cubic_degree (u v : ℕ) : (cubic u v).natDegree = 3 := by
  rw [cubic, natDegree_mul ((linear_monic 0).mul (linear_monic u)).ne_zero
    (linear_monic v).ne_zero, natDegree_mul (linear_monic 0).ne_zero (linear_monic u).ne_zero]
  simp only [linear, natDegree_X_add_C]

/-- Over the rationals each factor is X minus its root. -/
private theorem linear_map (t : ℕ) :
    (linear t).map (Int.castRingHom ℚ) = X - C (-(t : ℚ)) := by
  simp [linear]

/-- Strictly ordered offsets give distinct roots over the rationals. -/
private theorem cubic_separable {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    ((cubic u v).map (Int.castRingHom ℚ)).Separable := by
  have cop {a b : ℕ} (h : a < b) : IsCoprime (X - C (-(a : ℚ))) (X - C (-(b : ℚ))) := by
    apply isCoprime_X_sub_C_of_isUnit_sub
    exact (sub_ne_zero.mpr (neg_injective.ne (by exact_mod_cast h.ne))).isUnit
  simp only [cubic, Polynomial.map_mul, linear_map]
  exact (separable_X_sub_C.mul separable_X_sub_C (cop hu)).mul separable_X_sub_C
    ((cop (hu.trans huv)).mul_left (cop huv))

/-- All coefficients are nonnegative, so evaluation at one gives their norm. -/
private theorem cubic_coeffNorm (u v : ℕ) :
    coeffNorm (cubic u v) = (1 + (u : ℝ)) * (1 + (v : ℝ)) := by
  have lin (t i : ℕ) : 0 ≤ (linear t).coeff i := by
    rw [linear, coeff_add, coeff_X, coeff_C]
    split_ifs <;> positivity
  have mul {p q : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) (i : ℕ) :
      0 ≤ (p * q).coeff i := by
    rw [coeff_mul]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hp _) (hq _)
  calc
    coeffNorm (cubic u v) = (((cubic u v).eval 1 : ℤ) : ℝ) := by
      rw [coeffNorm, eval_eq_sum, Polynomial.sum_def, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : 0 ≤ (cubic u v).coeff i := mul (mul (lin 0) (lin u)) (lin v) i
      rw [one_pow, mul_one, abs_of_nonneg (by exact_mod_cast h)]
    _ = _ := by simp [cubic, linear]

/-- At denominator one the homogenization equals the product of the triple. -/
private theorem cubic_eval (n u v : ℕ) :
    homEval (cubic u v) 4 n 1 = ((n * (n + u) * (n + v) : ℕ) : ℤ) := by
  calc
    _ = (cubic u v).eval (n : ℤ) := by simp [homEval, eval_eq_sum, Polynomial.sum_def]
    _ = _ := by simp [cubic, linear]

/-- Uniformity in u,v enters here. The fourth linear factor is Y. -/
private theorem moving_granville (n u v : ℕ) (hn : 0 < n) (hu : 0 < u) (huv : u < v) :
    7 / 4 * log n < log (rad (n * (n + u) * (n + v))) +
      4 * height (cubic u v) * granvilleCutoff 4 4 := by
  have prim : (cubic u v).IsPrimitive :=
    (((linear_monic 0).mul (linear_monic u)).mul (linear_monic v)).isPrimitive
  have deg := cubic_degree u v
  have hval : homEval (cubic u v) 4 n 1 ≠ 0 := by rw [cubic_eval]; positivity
  have hg := effective_granville_additive (cubic u v) 4 prim (cubic_separable hu huv)
    (by omega) (by omega) (by decide) (1 / 4) (by norm_num) (by norm_num)
    n 1 isCoprime_one_right hval
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hh : H n 1 = log n := by simp [H, max_eq_left hn']
  rw [hh, cubic_eval, Int.natAbs_natCast] at hg
  norm_num at hg
  exact hg

/-- Control the full coefficient cost by twice the logarithm of the outer offset bound. -/
private theorem height_bound {n u v : ℕ} (hn : 0 < n) (huv : u < v)
    {c : ℝ} (hc : 0 < c) (hgap : (v : ℝ) ≤ (n : ℝ) ^ c) :
    height (cubic u v) ≤ 1 + 2 * log 2 + 2 * c * log n := by
  have hv : 1 ≤ (n : ℝ) ^ c := one_le_rpow (by exact_mod_cast hn) hc.le
  have hu' : (u : ℝ) < v := by exact_mod_cast huv
  have h : 1 + (v : ℝ) ≤ 2 * (n : ℝ) ^ c := by linarith
  have h' : 1 + (u : ℝ) ≤ 2 * (n : ℝ) ^ c := by linarith
  have hlog := log_le_log (by positivity) (mul_le_mul h' h (by positivity) (by positivity))
  rw [← sq, log_pow, log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), log_rpow (by positivity)] at hlog
  rw [height, cubic_coeffNorm]
  push_cast at hlog
  linarith

/-- The multiplier is a double exponential, hence greater than one. -/
private theorem cutoff_gt_one : 1 < granvilleCutoff 4 4 :=
  Real.one_lt_exp_iff.mpr (Real.exp_pos _)

/-- Absorb the term proportional to c log n, retaining one eighth of log n. -/
private theorem absorb {G c x r h : ℝ} (hG : 1 < G) (hc : c ≤ 1 / (64 * G))
    (hx : 0 ≤ x) (hgr : 7 / 4 * x < r + 4 * h * G)
    (hr : r ≤ 3 / 2 * (log 2 + x)) (hh : h ≤ 1 + 2 * log 2 + 2 * c * x) :
    x < 8 * (3 / 2 * log 2 + 4 * G * (1 + 2 * log 2)) := by
  have hpos : 0 < G := by linarith
  have hs := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hc) hx
  have hh' := mul_le_mul_of_nonneg_right hh hpos.le
  linarith only [hgr, hr, hs, hh']

/-- If the outer gap of a powerful triple is at most n^c with 0 < c ≤ 1/(64G),
where G is the degree-four Granville multiplier, then n lies below exp(logBound). -/
public theorem powerful_triple_cutoff (n u v : ℕ) (hn : 0 < n) (hu : 0 < u) (huv : u < v)
    (h₀ : Powerful n) (h₁ : Powerful (n + u)) (h₂ : Powerful (n + v))
    (c : ℝ) (hc : 0 < c) (hsmall : c ≤ 1 / (64 * granvilleCutoff 4 4))
    (hgap : (v : ℝ) ≤ (n : ℝ) ^ c) :
    (n : ℝ) < exp logBound := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hG := cutoff_gt_one
  have hle : c ≤ 1 := hsmall.trans (div_le_self (by norm_num) (by linarith))
  have hv : (v : ℝ) ≤ n := hgap.trans (by
    simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hle)
  have hu' : (u : ℝ) < v := by exact_mod_cast huv
  have size : ((n * (n + u) * (n + v) : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by
    push_cast
    rw [pow_succ, sq]
    gcongr <;> linarith
  have hr := log_rad_le (by positivity) (powerful_mul (powerful_mul h₀ h₁) h₂) size
  rw [log_mul (by norm_num) (by positivity)] at hr
  exact Real.lt_exp_of_log_lt (absorb hG hsmall (log_nonneg hn')
    (moving_granville n u v hn hu huv) hr (height_bound hn huv hc hgap))

/-- The set enumerated by Nat.nth contains the range of the squaring map. -/
private theorem infinite_powerful : (Set.ofPred Powerful).Infinite := by
  refine (Set.infinite_range_of_injective (Nat.pow_left_injective (by decide : 2 ≠ 0))).mono ?_
  rintro _ ⟨m, rfl⟩ p hp
  exact pow_dvd_pow_of_dvd ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow
    (Nat.dvd_of_mem_primeFactors hp)) 2

/-- For each positive initial value, the bound on log n would force the
outer gap to be strictly smaller than two. -/
private theorem positive_gap {c : ℝ} (hc : 0 < c)
    (hsmall : c ≤ 1 / (64 * granvilleCutoff 4 4)) (hlog : c * logBound ≤ log 2)
    {n a b : ℕ} (hn : 0 < n) (ha : n < a) (hb : a < b)
    (h₀ : Powerful n) (h₁ : Powerful a) (h₂ : Powerful b) :
    (b : ℝ) - n > (n : ℝ) ^ c := by
  by_contra! h
  have hv : ((b - n : ℕ) : ℝ) ≤ (n : ℝ) ^ c := by rwa [Nat.cast_sub (ha.trans hb).le]
  have hcut := powerful_triple_cutoff n (a - n) (b - n) hn (by omega) (by omega) h₀
    (by rwa [Nat.add_sub_of_le ha.le]) (by rwa [Nat.add_sub_of_le (ha.trans hb).le]) c hc hsmall hv
  have hlt := (log_lt_iff_lt_exp (by positivity)).mpr hcut
  have hpow : (n : ℝ) ^ c < 2 := by
    rw [← log_lt_log_iff (by positivity) (by norm_num), log_rpow (by positivity)]
    exact (mul_lt_mul_of_pos_left hlt hc).trans_le hlog
  have htwo : (2 : ℝ) ≤ ((b - n : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ b - n by omega)
  exact hpow.not_ge (htwo.trans hv)

/-- A common positive power bounds every two-step gap from below, strictly. -/
public theorem erdos_364_strong :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c := by
  have hG : 0 < granvilleCutoff 4 4 := zero_lt_one.trans cutoff_gt_one
  have htwo : 0 < log 2 := log_pos (by norm_num)
  have hL : 0 < logBound := by unfold logBound; positivity
  let c := min (1 / (64 * granvilleCutoff 4 4)) (log 2 / logBound)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, fun k => ?_⟩
  have hm := Nat.nth_strictMono infinite_powerful
  have hmem := Nat.nth_mem_of_infinite infinite_powerful
  have ha := hm (show k < k + 1 by omega)
  have hb := hm (show k + 1 < k + 2 by omega)
  have hzero : Nat.nth Powerful 0 = 0 := Nat.nth_zero_of_zero (by simp [Powerful, Nat.Full])
  have hone : Nat.nth Powerful 1 = 1 := by
    obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Powerful) (a := 1) (by simp [Powerful, Nat.Full])
    have hi' : 1 ≤ i := by
      by_contra! he
      have : i = 0 := by omega
      subst i
      omega
    have hle := hm.monotone hi'
    have hlt := hm (show 0 < 1 by decide)
    omega
  have hgap : (2 : ℝ) ≤ (Nat.nth Powerful (k + 2) : ℝ) - Nat.nth Powerful k := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 2 + Nat.nth Powerful k ≤ Nat.nth Powerful (k + 2) by omega)
  rcases k with _ | _ | k
  · rw [hzero, Nat.cast_zero, zero_rpow hc.ne']
    rw [hzero, Nat.cast_zero] at hgap
    exact lt_of_lt_of_le (by norm_num) hgap
  · rw [hone, Nat.cast_one, one_rpow]
    rw [hone, Nat.cast_one] at hgap
    exact lt_of_lt_of_le (by norm_num) hgap
  · exact positive_gap hc (min_le_left _ _) ((le_div_iff₀ hL).mp (min_le_right _ _))
      (hzero ▸ hm (show 0 < k + 2 by omega)) ha hb (hmem _) (hmem _) (hmem _)

/-- One positive exponent works for the strict gap across two successive steps
in the enumeration of powerful numbers, starting at index zero. -/
public theorem erdos_364.variants.strong :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c := by
  exact erdos_364_strong

end Erdos364
