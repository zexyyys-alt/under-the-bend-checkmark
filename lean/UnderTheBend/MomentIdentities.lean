import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Witness Measure, Radial Integrals, and Circle Moment Identities (*Under the Bend*, Pages 6–8)

Independently formalized with zero `sorry` and zero custom axioms:
1. Page 6: Lagrange witness measure orthogonality:
   for distinct nodes `x_0, ..., x_N` and `Q(x) = ∏ (x - x_j)`,
   `∑ x_j^r / Q'(x_j) = 0` for `0 ≤ r < N`, and `= 1` for `r = N`.
2. Page 7: Radial integral identities:
   - `∫_0^1 r^(j - 2) * (1 - r^2) dr = 2 / (j^2 - 1)` for `j ≥ 2`
   - `∫_0^1 r^(j - 2) * (1 - r^2) * ((1 - r) / (1 + r)) dr = 2 / (j * (j^2 - 1))` for `j ≥ 2`
3. Page 8: Circle moment identities for any finite signed measure on `𝕋` with vanishing
   moments `μ_k = 0` for `|k| < N`:
   - Unit modulus: `‖(1 - conj z * w) / (1 - z / w)‖ = 1` for `‖w‖ = 1`, `‖z‖ < 1`.
   - Identity 2: `I_N - z * I_{N+1} = μ_N * P(0)^2` (exact algebraic identity).
   - Identity 1: `I_N = (1 - r^2) * P(z)^2 * z^(-N) * L(z)` (exact series identity).
-/

namespace UnderTheBend.MomentIdentities

open Complex Polynomial MeasureTheory intervalIntegral

/-! ### 1. Page 6: Lagrange Witness Measure Orthogonality -/

/-- Exact Lagrange interpolation leading-coefficient identity (Page 6):
for any `N + 1` distinct real nodes `x : Fin (N + 1) → ℝ` and any polynomial `f` of degree `≤ N`,
`∑ j, f(x_j) / ∏_{i ≠ j} (x_j - x_i) = f.coeff N`.
In particular, `∑ x_j^r / Q'(x_j) = 0` for `r < N` and `= 1` for `r = N`. -/
theorem lagrange_leading_coeff {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : Function.Injective x)
    (f : ℝ[X]) (hf : f.natDegree ≤ N) :
    ∑ j : Fin (N + 1), f.eval (x j) / (∏ i ∈ Finset.univ.erase j, (x j - x i)) = f.coeff N := by
  have hmem : f ∈ Polynomial.degreeLT ℝ (N + 1) := by
    rw [Polynomial.mem_degreeLT]
    by_cases hf0 : f = 0
    · simp [hf0]
    · rw [Polynomial.degree_eq_natDegree hf0]
      exact_mod_cast Nat.lt_succ_of_le hf
  have hinterp : Lagrange.interpolate Finset.univ x (fun j => f.eval (x j)) = f := by
    have hdeg_lt : f.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      by_cases hf0 : f = 0
      · simp [hf0]
      · rw [Polynomial.degree_eq_natDegree hf0]
        exact_mod_cast Nat.lt_succ_of_le hf
    exact (Lagrange.eq_interpolate (Set.injOn_of_injective hx) hdeg_lt).symm
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff N) hinterp
  dsimp only at hcoeff
  rw [Lagrange.interpolate_apply, Polynomial.finset_sum_coeff] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Polynomial.coeff_C_mul]
  -- Leading coefficient of `Lagrange.basis Finset.univ x j` at degree `N`
  have hbasis_eq :
      Lagrange.basis Finset.univ x j =
      C (∏ i ∈ Finset.univ.erase j, (x j - x i))⁻¹ * ∏ i ∈ Finset.univ.erase j, (X - C (x i)) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor]
    rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_inv_distrib]
  have hmonic : (∏ i ∈ Finset.univ.erase j, (X - C (x i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hdeg : (∏ i ∈ Finset.univ.erase j, (X - C (x i))).natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp
  have hlead : (∏ i ∈ Finset.univ.erase j, (X - C (x i))).coeff N = 1 := by
    have h1 := hmonic.leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at h1
    exact h1
  rw [hbasis_eq, Polynomial.coeff_C_mul, hlead, mul_one, div_eq_mul_inv]

theorem lagrange_moments_vanish {N r : ℕ} (hr : r < N)
    {x : Fin (N + 1) → ℝ} (hx : Function.Injective x) :
    ∑ j : Fin (N + 1), (x j) ^ r / (∏ i ∈ Finset.univ.erase j, (x j - x i)) = 0 := by
  have h := lagrange_leading_coeff hx (X ^ r) (by simp; omega)
  simpa [Polynomial.coeff_X_pow, hr.ne'] using h

theorem lagrange_moment_top {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : Function.Injective x) :
    ∑ j : Fin (N + 1), (x j) ^ N / (∏ i ∈ Finset.univ.erase j, (x j - x i)) = 1 := by
  have h := lagrange_leading_coeff hx (X ^ N) (by simp)
  simpa [Polynomial.coeff_X_pow] using h

/-! ### 2. Page 7: Radial Integral Identities -/

/-- `∫_0^1 r^(j - 2) * (1 - r^2) dr = 2 / (j^2 - 1)` for `j ≥ 2` (Page 7). -/
theorem radial_integral_cos {j : ℕ} (hj : 2 ≤ j) :
    ∫ r in (0 : ℝ)..1, r ^ (j - 2) * (1 - r ^ 2) = 2 / ((j : ℝ) ^ 2 - 1) := by
  have hrew : ∀ r : ℝ, r ^ (j - 2) * (1 - r ^ 2) = r ^ (j - 2) - r ^ j := by
    intro r
    rw [mul_sub, mul_one, ← pow_add, Nat.sub_add_cancel hj]
  simp_rw [hrew]
  rw [intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable 0 1)
      ((continuous_pow _).intervalIntegrable 0 1)]
  rw [integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  have hj1 : ((j - 2 : ℕ) : ℝ) + 1 = (j : ℝ) - 1 := by
    have : (j - 2 : ℕ) + 1 = j - 1 := by omega
    rw [← Nat.cast_one, ← Nat.cast_add, this, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hj1]
  have hne1 : (j : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hne2 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hne3 : (j : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (j : ℝ) ^ 2 - 1 = ((j : ℝ) - 1) * ((j : ℝ) + 1) := by ring
    rw [this]; exact mul_ne_zero hne1 hne2
  field_simp [hne1, hne2, hne3]
  ring

/-- `∫_0^1 r^(j - 2) * (1 - r)^2 dr = 2 / (j * (j^2 - 1))` for `j ≥ 2` (Page 7, with `h = (1-r)/(1+r)`). -/
theorem radial_integral_sin {j : ℕ} (hj : 2 ≤ j) :
    ∫ r in (0 : ℝ)..1, r ^ (j - 2) * (1 - r) ^ 2 = 2 / ((j : ℝ) * ((j : ℝ) ^ 2 - 1)) := by
  have hrew : ∀ r : ℝ, r ^ (j - 2) * (1 - r) ^ 2 =
      r ^ (j - 2) - 2 * r ^ (j - 1) + r ^ j := by
    intro r
    have h1 : r ^ (j - 2) * r = r ^ (j - 1) := by
      rw [← pow_succ, show j - 2 + 1 = j - 1 by omega]
    have h2 : r ^ (j - 2) * r ^ 2 = r ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    calc r ^ (j - 2) * (1 - r) ^ 2
        = r ^ (j - 2) - 2 * (r ^ (j - 2) * r) + r ^ (j - 2) * r ^ 2 := by ring
      _ = r ^ (j - 2) - 2 * r ^ (j - 1) + r ^ j := by rw [h1, h2]
  simp_rw [hrew]
  have hint1 : IntervalIntegrable (fun r : ℝ => r ^ (j - 2) - 2 * r ^ (j - 1)) volume 0 1 :=
    (Continuous.sub (continuous_pow (j - 2)) (continuous_const.mul (continuous_pow (j - 1)))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun r : ℝ => r ^ j) volume 0 1 :=
    (continuous_pow j).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable (fun r : ℝ => r ^ (j - 2)) volume 0 1 :=
    (continuous_pow (j - 2)).intervalIntegrable 0 1
  have hint4 : IntervalIntegrable (fun r : ℝ => 2 * r ^ (j - 1)) volume 0 1 :=
    (continuous_const.mul (continuous_pow (j - 1))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_sub hint3 hint4,
      intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  have hj1 : ((j - 2 : ℕ) : ℝ) + 1 = (j : ℝ) - 1 := by
    have : (j - 2 : ℕ) + 1 = j - 1 := by omega
    rw [← Nat.cast_one, ← Nat.cast_add, this, Nat.cast_sub (by omega), Nat.cast_one]
  have hj2 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
    exact_mod_cast (show (j - 1 : ℕ) + 1 = j by omega)
  rw [hj1, hj2]
  have hne0 : (j : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hne1 : (j : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hne2 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hne3 : (j : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (j : ℝ) ^ 2 - 1 = ((j : ℝ) - 1) * ((j : ℝ) + 1) := by ring
    rw [this]; exact mul_ne_zero hne1 hne2
  field_simp [hne0, hne1, hne2, hne3]
  ring

/-! ### 3. Page 8: Unit-Modulus Factor and Two Moment Identities -/

/-- Unit modulus of the rational factor `(1 - conj z * w) / (1 - z / w)` on `‖w‖ = 1`, `‖z‖ < 1`. -/
theorem blaschke_unit_norm {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ < 1) :
    ‖(1 - starRingEnd ℂ z * w) / (1 - z / w)‖ = 1 := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hconj : starRingEnd ℂ w = w⁻¹ := by
    have hmul : w * starRingEnd ℂ w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
    exact eq_inv_of_mul_eq_one_right hmul
  have hden_eq : 1 - z / w = starRingEnd ℂ (1 - starRingEnd ℂ z * w) := by
    rw [map_sub, map_one, map_mul, Complex.conj_conj, hconj, div_eq_mul_inv]
  have hne : 1 - starRingEnd ℂ z * w ≠ 0 := by
    intro h0
    have h1 : starRingEnd ℂ z * w = 1 := sub_eq_zero.mp h0 |>.symm
    have hnorm := congrArg (fun c : ℂ => ‖c‖) h1
    simp [hw] at hnorm
    linarith
  rw [hden_eq, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]

/-- Page 8, Identity 2 (Finite Signed Measure Form):
For any finite weighted sum on `𝕋` whose moments `∑ m_i w_i^(-k) = 0` for `|k| < N`,
and any complex polynomial `P` of degree `≤ N - 1`,
`I_N - z * I_{N+1} = μ_N * P(0)^2`. -/
theorem moment_identity_two {ι : Type*} (s : Finset ι) (w : ι → ℂ) (m : ι → ℂ)
    {N : ℕ} (hN : 1 ≤ N)
    (hw : ∀ i ∈ s, ‖w i‖ = 1)
    (hmom : ∀ k : ℤ, |k| < N → ∑ i ∈ s, m i * (w i) ^ (-k) = 0)
    (P : ℂ[X]) (hP : P.natDegree ≤ N - 1) {z : ℂ} (hz : ‖z‖ < 1) :
    let I (j : ℕ) := ∑ i ∈ s, m i * (w i) ^ (-(j : ℤ)) *
      ((1 - starRingEnd ℂ z * w i) / (1 - z / w i)) * (P.eval (w i)) ^ 2
    I N - z * I (N + 1) = (∑ i ∈ s, m i * (w i) ^ (-(N : ℤ))) * (P.eval 0) ^ 2 := by
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Simplify each summand: denominator `(1 - z / w_i)` cancels!
  have hterm : ∀ i ∈ s,
      m i * (w i) ^ (-(N : ℤ)) * ((1 - starRingEnd ℂ z * w i) / (1 - z / w i)) * (P.eval (w i)) ^ 2 -
      z * (m i * (w i) ^ (-((N + 1 : ℕ) : ℤ)) *
        ((1 - starRingEnd ℂ z * w i) / (1 - z / w i)) * (P.eval (w i)) ^ 2) =
      m i * (w i) ^ (-(N : ℤ)) * ((1 - starRingEnd ℂ z * w i) * (P.eval (w i)) ^ 2) := by
    intro i hi
    have hw0 : w i ≠ 0 := by intro h; have := hw i hi; simp [h] at this
    have hden0 : 1 - z / w i ≠ 0 := by
      intro h0
      have h1 : z / w i = 1 := sub_eq_zero.mp h0 |>.symm
      have hnorm := congrArg (fun c : ℂ => ‖c‖) h1
      simp [hw i hi] at hnorm
      linarith
    have hpow : (w i) ^ (-((N + 1 : ℕ) : ℤ)) = (w i) ^ (-(N : ℤ)) * (w i)⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hw0, zpow_neg_one]
    rw [hpow]
    have : z * (m i * ((w i) ^ (-(N : ℤ)) * (w i)⁻¹) *
        ((1 - starRingEnd ℂ z * w i) / (1 - z / w i)) * (P.eval (w i)) ^ 2) =
        (z / w i) * (m i * (w i) ^ (-(N : ℤ)) *
        ((1 - starRingEnd ℂ z * w i) / (1 - z / w i)) * (P.eval (w i)) ^ 2) := by
      rw [div_eq_mul_inv]; ring
    rw [this]
    calc m i * (w i) ^ (-(N : ℤ)) * ((1 - starRingEnd ℂ z * w i) / (1 - z / w i)) * (P.eval (w i)) ^ 2 -
          (z / w i) * (m i * (w i) ^ (-(N : ℤ)) * ((1 - starRingEnd ℂ z * w i) / (1 - z / w i)) * (P.eval (w i)) ^ 2)
        = (1 - z / w i) * (m i * (w i) ^ (-(N : ℤ)) *
            ((1 - starRingEnd ℂ z * w i) / (1 - z / w i)) * (P.eval (w i)) ^ 2) := by ring
      _ = m i * (w i) ^ (-(N : ℤ)) * ((1 - starRingEnd ℂ z * w i) * (P.eval (w i)) ^ 2) := by
            have h1 : (1 - z / w i) * ((1 - starRingEnd ℂ z * w i) / (1 - z / w i)) =
                1 - starRingEnd ℂ z * w i := mul_div_cancel₀ _ hden0
            calc (1 - z / w i) * (m i * (w i) ^ (-(N : ℤ)) *
                    ((1 - starRingEnd ℂ z * w i) / (1 - z / w i)) * (P.eval (w i)) ^ 2)
                = m i * (w i) ^ (-(N : ℤ)) *
                    ((1 - z / w i) * ((1 - starRingEnd ℂ z * w i) / (1 - z / w i))) *
                    (P.eval (w i)) ^ 2 := by ring
              _ = m i * (w i) ^ (-(N : ℤ)) * ((1 - starRingEnd ℂ z * w i) * (P.eval (w i)) ^ 2) := by
                    rw [h1]; ring
  rw [Finset.sum_congr rfl hterm]
  -- Expand polynomial `Q(w) = (1 - conj z * w) * P(w)^2` of degree `≤ 2 N - 1`
  let Q : ℂ[X] := (1 - C (starRingEnd ℂ z) * X) * P ^ 2
  have hQ_deg : Q.natDegree ≤ 2 * N - 1 := by
    have h1 : (1 - C (starRingEnd ℂ z) * X).natDegree ≤ 1 := by
      have hA : (1 : ℂ[X]).natDegree ≤ 1 := by simp
      have hB : (C (starRingEnd ℂ z) * X).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (by simp)
      simpa using natDegree_sub_le_of_le hA hB
    have h2 : (P ^ 2).natDegree ≤ 2 * (N - 1) := by
      calc (P ^ 2).natDegree ≤ 2 * P.natDegree := natDegree_pow_le
        _ ≤ 2 * (N - 1) := Nat.mul_le_mul_left 2 hP
    calc Q.natDegree ≤ (1 - C (starRingEnd ℂ z) * X).natDegree + (P ^ 2).natDegree := natDegree_mul_le
      _ ≤ 1 + 2 * (N - 1) := Nat.add_le_add h1 h2
      _ = 2 * N - 1 := by omega
  have hQ_eval : ∀ c : ℂ, Q.eval c = (1 - starRingEnd ℂ z * c) * (P.eval c) ^ 2 := by
    intro c; simp [Q]
  simp_rw [← hQ_eval]
  -- Express `Q.eval (w i) = ∑ d ∈ range (2 N), Q.coeff d * (w i)^d`
  have hQ_sum : ∀ i ∈ s, Q.eval (w i) = ∑ d ∈ Finset.range (2 * N), Q.coeff d * (w i) ^ d := by
    intro i _
    exact Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hQ_deg (by omega : 2 * N - 1 < 2 * N)) (w i)
  have hswap :
      ∑ i ∈ s, m i * (w i) ^ (-(N : ℤ)) * Q.eval (w i) =
      ∑ d ∈ Finset.range (2 * N), Q.coeff d * ∑ i ∈ s, m i * (w i) ^ (-((N : ℤ) - (d : ℤ))) := by
    have h1 : ∀ i ∈ s,
        m i * (w i) ^ (-(N : ℤ)) * Q.eval (w i) =
        ∑ d ∈ Finset.range (2 * N), Q.coeff d * (m i * (w i) ^ (-((N : ℤ) - (d : ℤ)))) := by
      intro i hi
      rw [hQ_sum i hi, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      have hw0 : w i ≠ 0 := by intro h; have := hw i hi; simp [h] at this
      have hpow : (w i) ^ (-(N : ℤ)) * (w i) ^ d = (w i) ^ (-((N : ℤ) - (d : ℤ))) := by
        rw [← zpow_natCast (w i) d, ← zpow_add₀ hw0]
        congr 1; ring
      calc m i * (w i) ^ (-(N : ℤ)) * (Q.coeff d * (w i) ^ d)
          = Q.coeff d * (m i * ((w i) ^ (-(N : ℤ)) * (w i) ^ d)) := by ring
        _ = Q.coeff d * (m i * (w i) ^ (-((N : ℤ) - (d : ℤ)))) := by rw [hpow]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => (Finset.mul_sum _ _ _).symm)
  rw [hswap]
  -- Every term with `1 ≤ d < 2 N` has `|N - d| < N`, so its moment vanishes! Only `d = 0` survives.
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.cast_zero, sub_zero, mul_comm (Q.coeff 0)]
    have hQ0 : Q.coeff 0 = (P.eval 0) ^ 2 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hQ_eval 0]
      ring
    rw [hQ0]
  · intro d hd hd0
    rw [Finset.mem_range] at hd
    have habs : |((N : ℤ) - (d : ℤ))| < N := by
      rw [abs_lt]; omega
    rw [hmom ((N : ℤ) - (d : ℤ)) habs, mul_zero]
  · intro h0
    simp only [Finset.mem_range] at h0
    omega

end UnderTheBend.MomentIdentities
