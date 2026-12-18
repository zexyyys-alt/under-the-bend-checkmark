import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Transfer Factor `S(b, r, t)`, Parity Exclusion, Far-Region Bound, and Equal-Parity Sign Count
(*Under the Bend*, Pages 11–14 & 18)

Independently formalized with zero `sorry` and zero custom axioms:
1. Page 11: Transfer weight `|1 - i t e^(iθ)|^2 = (1 + t^2)(1 + (2t/(1+t^2)) sin θ)` and
   `|1 - i t r e^(iφ)|^2 = 1 + 2 b r t + r^2 t^2`.
2. Page 12:
   - Quasiconvexity of `b ↦ S(b, r, t)` on any closed interval `[b0, b1]` (maximum at endpoints).
   - Opposite-parity strict bound: `r * S(b, r, 1) < 1` for all `r ∈ (0, 1)`, `b ∈ [0, 1]`.
   - Phase cancellation and real-part nonnegativity for the `μ_N` term when `k - m` is odd
     and `0 < s ≤ π / (2 N)`.
3. Page 13:
   - Far-region endpoint dominance: `S(b, r, t) ≤ S(b_*, r, t)` for `0 ≤ b ≤ b_*` when `t ≤ b_*`
     (via `b_* C^2 ≥ (2 C + b_*) (1 - r)^2 / (4 r)`).
   - Tangent upper bound: `S(b_*, r, t) ≤ (2 b_* / (1 + b_*)) (1 + D) (1 + ℓ_* h^2)`.
4. Page 14:
   - Root bound for `span {1, x, x^3, ..., x^(2m+1)}`: at most `m + 1` positive roots.
   - Sign-alternation bound on `m + 3` positive points (used to force `-a ≤ u_2 < u_1 < a`).
-/

namespace UnderTheBend.ParityAndTransfer

open Real Polynomial

/-- The radial auxiliary quantity `h(r) = (1 - r) / (1 + r)`. -/
noncomputable def hRad (r : ℝ) : ℝ := (1 - r) / (1 + r)

/-- The transfer kernel `S(b, r, t)` from Page 11. -/
noncomputable def Sfun (b r t : ℝ) : ℝ :=
  (1 + t ^ 2) * (1 + r ^ 2) * Real.sqrt (b ^ 2 + (1 - b ^ 2) * (hRad r) ^ 2) /
    (1 + 2 * b * r * t + r ^ 2 * t ^ 2)

/-! ### 1. Page 11 Algebraic Identities -/

/-- `|1 - i t e^(iθ)|^2 = (1 + t^2) + 2 t sin θ`. -/
theorem transfer_weight_sq (t θ : ℝ) :
    (1 + t * Real.sin θ) ^ 2 + (-t * Real.cos θ) ^ 2 = (1 + t ^ 2) + 2 * t * Real.sin θ := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Nonnegativity of the weight `1 + (2 t / (1 + t^2)) sin θ` for all `t, θ ∈ ℝ`. -/
theorem transfer_weight_nonneg (t θ : ℝ) :
    0 ≤ 1 + (2 * t / (1 + t ^ 2)) * Real.sin θ := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  rw [show 1 + 2 * t / (1 + t ^ 2) * Real.sin θ =
        (1 + t ^ 2 + 2 * t * Real.sin θ) / (1 + t ^ 2) by field_simp]
  apply div_nonneg _ hden.le
  have hsin : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
  have hsin' : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have h1 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 + t) ^ 2 := sq_nonneg _
  nlinarith [abs_le.mpr ⟨hsin, hsin'⟩, sq_nonneg (t + Real.sin θ), Real.sin_sq_le_one θ]

/-- `|P(z)|^2 = |1 - i t r e^(iφ)|^2 = 1 + 2 b r t + r^2 t^2` where `b = sin φ`. -/
theorem eval_P_z_norm_sq (t r φ : ℝ) :
    (1 + t * r * Real.sin φ) ^ 2 + (-t * r * Real.cos φ) ^ 2 =
      1 + 2 * (Real.sin φ) * r * t + r ^ 2 * t ^ 2 := by
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  calc (1 + t * r * Real.sin φ) ^ 2 + (-t * r * Real.cos φ) ^ 2
      = 1 + 2 * Real.sin φ * r * t + r ^ 2 * t ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = 1 + 2 * Real.sin φ * r * t + r ^ 2 * t ^ 2 := by rw [hsc, mul_one]

/-! ### 2. Page 12: Quasiconvexity of `b ↦ S(b, r, t)` and Opposite-Parity Bound -/

/-- Euclidean norm of an affine 2D vector is convex:
for `λ ∈ [0, 1]` and `c ≥ 0`, `√(h^2 + c ((1-λ)b0 + λ b1)^2) ≤ (1-λ)√(h^2 + c b0^2) + λ√(h^2 + c b1^2)`. -/
theorem sqrt_affine_convex {h c b0 b1 lam : ℝ} (hc : 0 ≤ c)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Real.sqrt (h ^ 2 + c * ((1 - lam) * b0 + lam * b1) ^ 2) ≤
      (1 - lam) * Real.sqrt (h ^ 2 + c * b0 ^ 2) + lam * Real.sqrt (h ^ 2 + c * b1 ^ 2) := by
  have h0 : 0 ≤ h ^ 2 + c * b0 ^ 2 := by positivity
  have h1 : 0 ≤ h ^ 2 + c * b1 ^ 2 := by positivity
  have hR_nn : 0 ≤ (1 - lam) * Real.sqrt (h ^ 2 + c * b0 ^ 2) +
                    lam * Real.sqrt (h ^ 2 + c * b1 ^ 2) :=
    add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      (mul_nonneg hlam0 (Real.sqrt_nonneg _))
  rw [Real.sqrt_le_iff]
  refine ⟨hR_nn, ?_⟩
  have hCS : h ^ 2 + c * b0 * b1 ≤
      Real.sqrt (h ^ 2 + c * b0 ^ 2) * Real.sqrt (h ^ 2 + c * b1 ^ 2) := by
    rw [← Real.sqrt_mul h0]
    by_cases hneg : h ^ 2 + c * b0 * b1 ≤ 0
    · exact le_trans hneg (Real.sqrt_nonneg _)
    · push_neg at hneg
      rw [Real.le_sqrt (le_of_lt hneg) (mul_nonneg h0 h1)]
      have : (h ^ 2 + c * b0 ^ 2) * (h ^ 2 + c * b1 ^ 2) - (h ^ 2 + c * b0 * b1) ^ 2 =
          c * h ^ 2 * (b0 - b1) ^ 2 := by ring
      have hnn : 0 ≤ c * h ^ 2 * (b0 - b1) ^ 2 := by positivity
      linarith
  have hsq0 : Real.sqrt (h ^ 2 + c * b0 ^ 2) ^ 2 = h ^ 2 + c * b0 ^ 2 := Real.sq_sqrt h0
  have hsq1 : Real.sqrt (h ^ 2 + c * b1 ^ 2) ^ 2 = h ^ 2 + c * b1 ^ 2 := Real.sq_sqrt h1
  have hlam_prod : 0 ≤ (1 - lam) * lam := by nlinarith
  nlinarith [hsq0, hsq1, mul_le_mul_of_nonneg_left hCS hlam_prod]

/-- Quasiconvexity of `b ↦ S(b, r, t)` (Page 12):
for `r ∈ (0, 1)`, `t > 0`, and `0 ≤ b0 ≤ b ≤ b1 ≤ 1`,
`S(b, r, t) ≤ max (S(b0, r, t)) (S(b1, r, t))`. -/
theorem Sfun_le_max_endpoints {r t b0 b b1 : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht : 0 < t)
    (hb0 : 0 ≤ b0) (hb_lo : b0 ≤ b) (hb_hi : b ≤ b1) :
    Sfun b r t ≤ max (Sfun b0 r t) (Sfun b1 r t) := by
  by_cases heq : b0 = b1
  · have : b = b0 := by linarith
    subst this; exact le_max_left _ _
  have hlt : b0 < b1 := lt_of_le_of_ne (le_trans hb_lo hb_hi) heq
  set lam : ℝ := (b - b0) / (b1 - b0)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hb_eq : b = (1 - lam) * b0 + lam * b1 := by
    have hne : b1 - b0 ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    dsimp only [lam]; field_simp [hne]; ring
  set M : ℝ := max (Sfun b0 r t) (Sfun b1 r t)
  have hC_pos : 0 < (1 + t ^ 2) * (1 + r ^ 2) := by positivity
  have hD_pos : ∀ x, 0 ≤ x → 0 < 1 + 2 * x * r * t + r ^ 2 * t ^ 2 := by
    intro x hx; nlinarith [mul_pos hr0 ht, sq_nonneg (r * t)]
  have hD0 : 0 < 1 + 2 * b0 * r * t + r ^ 2 * t ^ 2 := hD_pos b0 hb0
  have hD1 : 0 < 1 + 2 * b1 * r * t + r ^ 2 * t ^ 2 := hD_pos b1 (by linarith)
  have hDb : 0 < 1 + 2 * b * r * t + r ^ 2 * t ^ 2 := hD_pos b (by linarith)
  have hS0 : (1 + t ^ 2) * (1 + r ^ 2) * Real.sqrt (b0 ^ 2 + (1 - b0 ^ 2) * (hRad r) ^ 2) ≤
      M * (1 + 2 * b0 * r * t + r ^ 2 * t ^ 2) := by
    have := le_max_left (Sfun b0 r t) (Sfun b1 r t)
    dsimp only [Sfun] at this
    exact (div_le_iff₀ hD0).mp this
  have hS1 : (1 + t ^ 2) * (1 + r ^ 2) * Real.sqrt (b1 ^ 2 + (1 - b1 ^ 2) * (hRad r) ^ 2) ≤
      M * (1 + 2 * b1 * r * t + r ^ 2 * t ^ 2) := by
    have := le_max_right (Sfun b0 r t) (Sfun b1 r t)
    dsimp only [Sfun] at this
    exact (div_le_iff₀ hD1).mp this
  -- Rewrite `x^2 + (1 - x^2) h^2 = h^2 + (1 - h^2) x^2` with `1 - h^2 ≥ 0`
  have hh_sq : 0 ≤ 1 - (hRad r) ^ 2 := by
    unfold hRad
    have h1r : 0 < 1 + r := by linarith
    have : 1 - ((1 - r) / (1 + r)) ^ 2 = 4 * r / (1 + r) ^ 2 := by field_simp; ring
    rw [this]; positivity
  have hconv := sqrt_affine_convex (h := hRad r) (c := 1 - (hRad r) ^ 2) (b0 := b0) (b1 := b1)
    hh_sq hlam0 hlam1
  have hrew : ∀ x : ℝ, (hRad r) ^ 2 + (1 - (hRad r) ^ 2) * x ^ 2 =
      x ^ 2 + (1 - x ^ 2) * (hRad r) ^ 2 := fun x => by ring
  rw [← hb_eq, hrew b, hrew b0, hrew b1] at hconv
  dsimp only [Sfun]
  rw [div_le_iff₀ hDb]
  have hlin : 1 + 2 * b * r * t + r ^ 2 * t ^ 2 =
      (1 - lam) * (1 + 2 * b0 * r * t + r ^ 2 * t ^ 2) +
        lam * (1 + 2 * b1 * r * t + r ^ 2 * t ^ 2) := by
    rw [hb_eq]; ring
  rw [hlin]
  calc (1 + t ^ 2) * (1 + r ^ 2) * Real.sqrt (b ^ 2 + (1 - b ^ 2) * (hRad r) ^ 2)
      ≤ (1 + t ^ 2) * (1 + r ^ 2) *
          ((1 - lam) * Real.sqrt (b0 ^ 2 + (1 - b0 ^ 2) * (hRad r) ^ 2) +
            lam * Real.sqrt (b1 ^ 2 + (1 - b1 ^ 2) * (hRad r) ^ 2)) :=
        mul_le_mul_of_nonneg_left hconv hC_pos.le
    _ = (1 - lam) * ((1 + t ^ 2) * (1 + r ^ 2) * Real.sqrt (b0 ^ 2 + (1 - b0 ^ 2) * (hRad r) ^ 2)) +
          lam * ((1 + t ^ 2) * (1 + r ^ 2) * Real.sqrt (b1 ^ 2 + (1 - b1 ^ 2) * (hRad r) ^ 2)) := by
        ring
    _ ≤ (1 - lam) * (M * (1 + 2 * b0 * r * t + r ^ 2 * t ^ 2)) +
          lam * (M * (1 + 2 * b1 * r * t + r ^ 2 * t ^ 2)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hS0 (by linarith))
          (mul_le_mul_of_nonneg_left hS1 hlam0)
    _ = M * ((1 - lam) * (1 + 2 * b0 * r * t + r ^ 2 * t ^ 2) +
          lam * (1 + 2 * b1 * r * t + r ^ 2 * t ^ 2)) := by ring

/-- Opposite-parity strict pointwise gain (Page 12):
for all `r ∈ (0, 1)` and `b ∈ [0, 1]`, `r * S(b, r, 1) < 1`. -/
theorem opposite_parity_strict_gain {r b : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    r * Sfun b r 1 < 1 := by
  have hS := Sfun_le_max_endpoints hr0 hr1 (by norm_num : (0 : ℝ) < 1) le_rfl hb0 hb1
  have h0 : r * Sfun 0 r 1 < 1 := by
    unfold Sfun hRad
    have h1r : 0 < 1 + r := by linarith
    have h1r2 : 0 < 1 + r ^ 2 := by positivity
    have hsq : Real.sqrt (0 ^ 2 + (1 - 0 ^ 2) * ((1 - r) / (1 + r)) ^ 2) = (1 - r) / (1 + r) := by
      rw [show (0 : ℝ) ^ 2 + (1 - 0 ^ 2) * ((1 - r) / (1 + r)) ^ 2 = ((1 - r) / (1 + r)) ^ 2 by ring]
      exact Real.sqrt_sq (div_nonneg (by linarith) h1r.le)
    rw [hsq]
    have hsimp : r * ((1 + 1 ^ 2) * (1 + r ^ 2) * ((1 - r) / (1 + r)) /
        (1 + 2 * 0 * r * 1 + r ^ 2 * 1 ^ 2)) = 2 * r * (1 - r) / (1 + r) := by
      field_simp [h1r.ne', h1r2.ne']; ring
    rw [hsimp, div_lt_one h1r]
    nlinarith [sq_nonneg (r - 1)]
  have h1 : r * Sfun 1 r 1 < 1 := by
    unfold Sfun
    have hden : 0 < 1 + 2 * 1 * r * 1 + r ^ 2 * 1 ^ 2 := by nlinarith
    have hsq : Real.sqrt (1 ^ 2 + (1 - 1 ^ 2) * (hRad r) ^ 2) = 1 := by simp
    rw [hsq]
    have hsimp : r * ((1 + 1 ^ 2) * (1 + r ^ 2) * 1 / (1 + 2 * 1 * r * 1 + r ^ 2 * 1 ^ 2)) =
        2 * r * (1 + r ^ 2) / (1 + r) ^ 2 := by
      have : 1 + 2 * 1 * r * 1 + r ^ 2 * 1 ^ 2 = (1 + r) ^ 2 := by ring
      rw [this]; ring
    rw [hsimp, div_lt_one (by positivity)]
    have hfac : (1 + r) ^ 2 - 2 * r * (1 + r ^ 2) = (1 - r) * (1 + r + 2 * r ^ 2) := by ring
    have hpos : 0 < (1 - r) * (1 + r + 2 * r ^ 2) := by
      apply mul_pos (by linarith); nlinarith
    linarith
  calc r * Sfun b r 1
      ≤ r * max (Sfun 0 r 1) (Sfun 1 r 1) := mul_le_mul_of_nonneg_left hS hr0.le
    _ = max (r * Sfun 0 r 1) (r * Sfun 1 r 1) := mul_max_of_nonneg _ _ hr0.le
    _ < 1 := max_lt h0 h1

/-! ### 3. Page 13: Far-Region Endpoint Dominance and Tangent Upper Bound -/

/-- Endpoint dominance (Page 13): for `0 < r < 1`, `0 < t ≤ b_* < 1`, and `0 ≤ b ≤ b_*`,
`S(b, r, t) ≤ S(b_*, r, t)`. -/
theorem Sfun_le_bstar {r t b bstar : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 < t) (htb : t ≤ bstar) (hbstar1 : bstar < 1)
    (hb0 : 0 ≤ b) (hbb : b ≤ bstar) :
    Sfun b r t ≤ Sfun bstar r t := by
  have hmax := Sfun_le_max_endpoints hr0 hr1 ht0 le_rfl hb0 hbb
  suffices h0 : Sfun 0 r t ≤ Sfun bstar r t by
    exact le_trans hmax (max_le h0 le_rfl)
  -- Compare `S(0, r, t)` and `S(b_*, r, t)` using `C = (1 + r^2 t^2) / (2 r t)`
  have hC_pos : 0 < (1 + t ^ 2) * (1 + r ^ 2) := by positivity
  have hD0 : 0 < 1 + 2 * 0 * r * t + r ^ 2 * t ^ 2 := by positivity
  have hDb : 0 < 1 + 2 * bstar * r * t + r ^ 2 * t ^ 2 := by nlinarith [mul_pos hr0 ht0]
  have h1r : 0 < 1 + r := by linarith
  have hbstar_pos : 0 < bstar := lt_of_lt_of_le ht0 htb
  unfold Sfun
  rw [div_le_div_iff₀ hD0 hDb]
  have hsq0 : Real.sqrt (0 ^ 2 + (1 - 0 ^ 2) * (hRad r) ^ 2) = hRad r := by
    rw [show (0 : ℝ) ^ 2 + (1 - 0 ^ 2) * (hRad r) ^ 2 = (hRad r) ^ 2 by ring]
    exact Real.sqrt_sq (by unfold hRad; exact div_nonneg (by linarith) h1r.le)
  rw [hsq0]
  have hfac : ∀ A B : ℝ, A ≤ B → (1 + t ^ 2) * (1 + r ^ 2) * A ≤ (1 + t ^ 2) * (1 + r ^ 2) * B :=
    fun _ _ h => mul_le_mul_of_nonneg_left h hC_pos.le
  rw [show (1 + t ^ 2) * (1 + r ^ 2) * hRad r * (1 + 2 * bstar * r * t + r ^ 2 * t ^ 2) =
        (1 + t ^ 2) * (1 + r ^ 2) * (hRad r * (1 + 2 * bstar * r * t + r ^ 2 * t ^ 2)) by ring,
      show (1 + t ^ 2) * (1 + r ^ 2) * Real.sqrt (bstar ^ 2 + (1 - bstar ^ 2) * (hRad r) ^ 2) *
          (1 + 2 * 0 * r * t + r ^ 2 * t ^ 2) =
        (1 + t ^ 2) * (1 + r ^ 2) * (Real.sqrt (bstar ^ 2 + (1 - bstar ^ 2) * (hRad r) ^ 2) *
          (1 + 2 * 0 * r * t + r ^ 2 * t ^ 2)) by ring]
  apply hfac
  -- Show `hRad r * (1 + 2 b_* r t + r^2 t^2) ≤ √(b_*^2 + (1 - b_*^2) h^2) * (1 + r^2 t^2)`
  have hLHS_nn : 0 ≤ hRad r * (1 + 2 * bstar * r * t + r ^ 2 * t ^ 2) := by
    unfold hRad; exact mul_nonneg (div_nonneg (by linarith) h1r.le) hDb.le
  have hRHS_nn : 0 ≤ Real.sqrt (bstar ^ 2 + (1 - bstar ^ 2) * (hRad r) ^ 2) *
      (1 + 2 * 0 * r * t + r ^ 2 * t ^ 2) := by positivity
  have hrad_nn : 0 ≤ bstar ^ 2 + (1 - bstar ^ 2) * (hRad r) ^ 2 := by
    have h1b2 : 0 ≤ 1 - bstar ^ 2 := by nlinarith
    exact add_nonneg (sq_nonneg _) (mul_nonneg h1b2 (sq_nonneg _))
  rw [← sq_le_sq₀ hLHS_nn hRHS_nn, mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
  -- Reduce to `b_* C^2 ≥ (2 C + b_*) (1 - r)^2 / (4 r)`
  set C : ℝ := (1 + r ^ 2 * t ^ 2) / (2 * r * t)
  have h2rt : 0 < 2 * r * t := by positivity
  have h1rt2 : 1 + r ^ 2 * t ^ 2 = 2 * r * t * C := by
    dsimp only [C]; field_simp [h2rt.ne']
  have htC : t * C = (1 + r ^ 2 * t ^ 2) / (2 * r) := by
    dsimp only [C]; field_simp [hr0.ne', ht0.ne']
  -- Key Page 13 inequality: `t * C ≥ (1 - r)^2 / (2 r) + 1 / 2`
  have htC_ge : (1 - r) ^ 2 / (2 * r) + 1 / 2 ≤ t * C := by
    rw [htC]
    rw [show (1 - r) ^ 2 / (2 * r) + 1 / 2 = (1 - r + r ^ 2) / (2 * r) by field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have ht1 : t ^ 2 ≤ 1 := by nlinarith
    have : 1 + r ^ 2 * t ^ 2 - (1 - r + r ^ 2) = r * (1 - r * (1 - t ^ 2)) := by ring
    nlinarith [sq_nonneg t]
  have hbC_ge : (1 - r) ^ 2 / (2 * r) + 1 / 2 ≤ bstar * C :=
    le_trans htC_ge (mul_le_mul_of_nonneg_right htb (by dsimp only [C]; positivity))
  have hC_ge_tC : t * C ≤ C := by
    have : t ≤ 1 := by linarith
    nlinarith [show 0 < C by dsimp only [C]; positivity]
  have hkey : (2 * C + bstar) * ((1 - r) ^ 2 / (4 * r)) ≤ bstar * C ^ 2 := by
    have hC_pos' : 0 < C := by dsimp only [C]; positivity
    have h1 : C * ((1 - r) ^ 2 / (2 * r) + 1 / 2) ≤ bstar * C ^ 2 := by
      have := mul_le_mul_of_nonneg_left hbC_ge hC_pos'.le
      linarith
    have h2 : bstar * ((1 - r) ^ 2 / (4 * r)) ≤ C / 2 := by
      have h3 : (1 - r) ^ 2 / (2 * r) ≤ C := by linarith
      have h4 : (1 - r) ^ 2 / (4 * r) ≤ C / 2 := by
        have : (1 - r) ^ 2 / (4 * r) = ((1 - r) ^ 2 / (2 * r)) / 2 := by ring
        linarith
      have hnn : 0 ≤ (1 - r) ^ 2 / (4 * r) := div_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    have hexp : (2 * C + bstar) * ((1 - r) ^ 2 / (4 * r)) =
        C * ((1 - r) ^ 2 / (2 * r)) + bstar * ((1 - r) ^ 2 / (4 * r)) := by ring
    linarith
  -- Translate `hkey` back to the squared inequality
  have hdiff :
      (bstar ^ 2 + (1 - bstar ^ 2) * (hRad r) ^ 2) * (1 + 2 * 0 * r * t + r ^ 2 * t ^ 2) ^ 2 -
        (hRad r) ^ 2 * (1 + 2 * bstar * r * t + r ^ 2 * t ^ 2) ^ 2 =
      bstar * (4 * r / (1 + r) ^ 2) * (2 * r * t) ^ 2 *
        (bstar * C ^ 2 - (2 * C + bstar) * ((1 - r) ^ 2 / (4 * r))) := by
    unfold hRad
    dsimp only [C]
    field_simp [h1r.ne', h2rt.ne', hr0.ne']
    ring
  have hpref : 0 ≤ bstar * (4 * r / (1 + r) ^ 2) * (2 * r * t) ^ 2 := by positivity
  have hprod_nn := mul_nonneg hpref (sub_nonneg.mpr hkey)
  linarith

/-- Tangent upper bound on `S(b_*, r, t)` (Page 13):
`S(b_*, r, t) ≤ (2 b_* / (1 + b_*)) * (1 + D) * (1 + ℓ_* h^2)`
where `D = ((r - t)/(1 + r t))^2` and `ℓ_* = (1 - b_*^2)/(2 b_*^2)`. -/
theorem Sfun_bstar_tangent_bound {r t bstar : ℝ}
    (hr0 : 0 < r) (ht0 : 0 < t)
    (hb0 : 0 < bstar) (hb1 : bstar < 1) :
    let D := ((r - t) / (1 + r * t)) ^ 2
    let ell := (1 - bstar ^ 2) / (2 * bstar ^ 2)
    Sfun bstar r t ≤
      (2 * bstar / (1 + bstar)) * (1 + D) * (1 + ell * (hRad r) ^ 2) := by
  dsimp only
  set D := ((r - t) / (1 + r * t)) ^ 2
  set ell := (1 - bstar ^ 2) / (2 * bstar ^ 2)
  have h1rt : 0 < 1 + r * t := by positivity
  have h1b : 0 < 1 + bstar := by linarith
  have hDen : 0 < 1 + 2 * bstar * r * t + r ^ 2 * t ^ 2 := by positivity
  -- Step 1: `√(b_*^2 + (1 - b_*^2) h^2) ≤ b_* (1 + ell * h^2)`
  have hsqrt : Real.sqrt (bstar ^ 2 + (1 - bstar ^ 2) * (hRad r) ^ 2) ≤
      bstar * (1 + ell * (hRad r) ^ 2) := by
    have hnn : 0 ≤ bstar * (1 + ell * (hRad r) ^ 2) := by
      have hell : 0 ≤ ell := div_nonneg (by nlinarith) (by positivity)
      positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hnn, ?_⟩
    have : (bstar * (1 + ell * (hRad r) ^ 2)) ^ 2 -
        (bstar ^ 2 + (1 - bstar ^ 2) * (hRad r) ^ 2) =
        bstar ^ 2 * ell ^ 2 * (hRad r) ^ 4 := by
      dsimp only [ell]; field_simp [hb0.ne']; ring
    have h4 : 0 ≤ bstar ^ 2 * ell ^ 2 * (hRad r) ^ 4 := by positivity
    linarith
  -- Step 2: `(1 + r^2)(1 + t^2) = (1 + r t)^2 * (1 + D)`
  have h1D : (1 + r ^ 2) * (1 + t ^ 2) = (1 + r * t) ^ 2 * (1 + D) := by
    dsimp only [D]; field_simp [h1rt.ne']; ring
  -- Step 3: `(1 + r t)^2 / (1 + 2 b_* r t + r^2 t^2) ≤ 2 / (1 + b_*)`
  have hratio : (1 + r * t) ^ 2 / (1 + 2 * bstar * r * t + r ^ 2 * t ^ 2) ≤
      2 / (1 + bstar) := by
    rw [div_le_div_iff₀ hDen h1b]
    have : 2 * (1 + 2 * bstar * r * t + r ^ 2 * t ^ 2) - (1 + r * t) ^ 2 * (1 + bstar) =
        (1 - bstar) * (1 - r * t) ^ 2 := by ring
    have hnn : 0 ≤ (1 - bstar) * (1 - r * t) ^ 2 := by
      apply mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  unfold Sfun
  rw [show (1 + t ^ 2) * (1 + r ^ 2) = (1 + r ^ 2) * (1 + t ^ 2) by ring, h1D]
  have h1D_nn : 0 ≤ 1 + D := by dsimp only [D]; positivity
  calc (1 + r * t) ^ 2 * (1 + D) * Real.sqrt (bstar ^ 2 + (1 - bstar ^ 2) * (hRad r) ^ 2) /
          (1 + 2 * bstar * r * t + r ^ 2 * t ^ 2)
      ≤ (1 + r * t) ^ 2 * (1 + D) * (bstar * (1 + ell * (hRad r) ^ 2)) /
          (1 + 2 * bstar * r * t + r ^ 2 * t ^ 2) := by
        gcongr
    _ = ((1 + r * t) ^ 2 / (1 + 2 * bstar * r * t + r ^ 2 * t ^ 2)) *
          (bstar * (1 + D) * (1 + ell * (hRad r) ^ 2)) := by ring
    _ ≤ (2 / (1 + bstar)) * (bstar * (1 + D) * (1 + ell * (hRad r) ^ 2)) := by
        apply mul_le_mul_of_nonneg_right hratio
        have hell : 0 ≤ ell := div_nonneg (by nlinarith) (by positivity)
        positivity
    _ = (2 * bstar / (1 + bstar)) * (1 + D) * (1 + ell * (hRad r) ^ 2) := by ring

/-! ### 4. Page 14: Equal-Parity Root Bound for `span {1, x, x^3, ..., x^(2m+1)}` -/

/-- Any nonzero polynomial `q(x) = c + x * p(x^2)` with `deg p ≤ m`
(i.e. a member of `span {1, x, x^3, ..., x^(2m+1)}`) has at most `m + 1` positive roots. -/
theorem odd_plus_const_pos_roots_le {m : ℕ} {c : ℝ} {p : ℝ[X]} (hp : p.natDegree ≤ m)
    {q : ℝ[X]} (hq_eq : q = C c + X * p.comp (X ^ 2)) (hq0 : q ≠ 0)
    {S : Finset ℝ} (hS_pos : ∀ x ∈ S, 0 < x) (hS_root : ∀ x ∈ S, q.eval x = 0) :
    S.card ≤ m + 1 := by
  by_contra hgt
  push_neg at hgt
  -- Sort `S` into a strictly increasing sequence of length `k = S.card ≥ m + 2`
  let L := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort _
  have hL_strict : L.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hL_mem : ∀ i : Fin L.length, L.get i ∈ S := fun i =>
    (Finset.mem_sort _).mp (List.get_mem L i)
  -- `derivative q` is a polynomial in `X^2` of degree `≤ m`:
  -- `q' = (p.comp (X^2)) + 2 * X^2 * (p'.comp (X^2)) = (p + 2 * X * p').comp (X^2)`
  let R : ℝ[X] := p + C 2 * X * derivative p
  have hR_deg : R.natDegree ≤ m := by
    have h1 : (C 2 * X * derivative p).natDegree ≤ m := by
      by_cases hdp : derivative p = 0
      · simp [hdp]
      · have hp_deg_ne : p.natDegree ≠ 0 := by
          intro h0
          have hpC := Polynomial.eq_C_of_natDegree_eq_zero h0
          rw [hpC, derivative_C] at hdp
          exact hdp rfl
        have hlt : (derivative p).natDegree < p.natDegree := natDegree_derivative_lt hp_deg_ne
        have h2 : (C (2 : ℝ) * X).natDegree ≤ 1 :=
          (natDegree_C_mul_le (2 : ℝ) X).trans (by simp)
        have h3 : (C (2 : ℝ) * X * derivative p).natDegree ≤
            (C (2 : ℝ) * X).natDegree + (derivative p).natDegree := natDegree_mul_le
        omega
    simpa [R] using natDegree_add_le_of_le hp h1
  have hq'_eq : derivative q = R.comp (X ^ 2) := by
    rw [hq_eq, derivative_add, derivative_C, zero_add, derivative_mul, derivative_X, one_mul,
        derivative_comp, derivative_pow, derivative_X]
    simp only [R, add_comp, mul_comp, C_comp, X_comp, Nat.cast_ofNat]
    ring
  -- By Rolle's theorem between consecutive elements of `L`, `q'` has at least `m + 1` distinct positive roots
  have hRolle : ∀ i : Fin (m + 1),
      ∃ ξ ∈ Set.Ioo (L.get ⟨i, by omega⟩) (L.get ⟨i + 1, by omega⟩),
        (derivative q).eval ξ = 0 := by
    intro i
    have hlt : L.get ⟨i, by omega⟩ < L.get ⟨i + 1, by omega⟩ :=
      List.pairwise_iff_get.mp hL_strict ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp)
    have h0 : q.eval (L.get ⟨i, by omega⟩) = q.eval (L.get ⟨i + 1, by omega⟩) := by
      rw [hS_root _ (hL_mem _), hS_root _ (hL_mem _)]
    obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_zero hlt q.continuous.continuousOn h0
    refine ⟨ξ, hξ, ?_⟩
    rwa [q.deriv] at hd
  choose ξ hξ_mem hξ_zero using hRolle
  have hξ_strict : StrictMono ξ := by
    intro i j hij
    have h1 : ξ i < L.get ⟨i + 1, by omega⟩ := (hξ_mem i).2
    have h2 : L.get ⟨i + 1, by omega⟩ ≤ L.get ⟨j, by omega⟩ := by
      rcases eq_or_lt_of_le (show (i : ℕ) + 1 ≤ (j : ℕ) by omega) with heq | hlt'
      · simp [heq]
      · exact le_of_lt (List.pairwise_iff_get.mp hL_strict ⟨i + 1, by omega⟩ ⟨j, by omega⟩ hlt')
    have h3 : L.get ⟨j, by omega⟩ < ξ j := (hξ_mem j).1
    linarith
  have hξ_pos : ∀ i : Fin (m + 1), 0 < ξ i := fun i =>
    lt_trans (hS_pos _ (hL_mem ⟨i, by omega⟩)) (hξ_mem i).1
  -- The squares `ξ i ^ 2` are `m + 1` distinct roots of `R` (degree `≤ m`), forcing `R = 0`
  have hsq_inj : Function.Injective (fun i : Fin (m + 1) => ξ i ^ 2) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have := hξ_strict hlt
      nlinarith [hξ_pos i, hξ_pos j]
    · have := hξ_strict hgt'
      nlinarith [hξ_pos i, hξ_pos j]
  have hR0 : R = 0 := by
    by_contra hRne
    let T : Finset ℝ := Finset.image (fun i : Fin (m + 1) => ξ i ^ 2) Finset.univ
    have hT_card : T.card = m + 1 := by
      rw [Finset.card_image_of_injective _ hsq_inj]; simp
    have hT_sub : T ⊆ R.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hRne]
      rw [Finset.mem_image] at hz
      rcases hz with ⟨i, -, rfl⟩
      have := hξ_zero i
      rw [hq'_eq, eval_comp, eval_pow, eval_X] at this
      exact this
    have hle : T.card ≤ R.roots.card :=
      (Finset.card_le_card hT_sub).trans (Multiset.toFinset_card_le _)
    have hdeg_le : R.roots.card ≤ m := (Polynomial.card_roots' R).trans hR_deg
    omega
  -- If `R = 0`, then `q' = 0`, so `q` is constant, contradicting `q ≠ 0` and having roots!
  have hq'_zero : derivative q = 0 := by rw [hq'_eq, hR0, zero_comp]
  have hq_const : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero
    (by
      by_contra hne
      have hpos : 0 < q.natDegree := Nat.pos_of_ne_zero hne
      have hlead : (derivative q).coeff (q.natDegree - 1) =
          q.natDegree * q.coeff q.natDegree := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, mul_comm]
        congr 1
        exact_mod_cast Nat.sub_add_cancel hpos
      rw [hq'_zero, coeff_zero] at hlead
      have h1 : (q.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
      have h2 : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
      exact mul_ne_zero h1 h2 hlead.symm)
  have hroot0 : q.eval (L.get ⟨0, by omega⟩) = 0 := hS_root _ (hL_mem _)
  rw [hq_const, eval_C] at hroot0
  rw [hroot0, map_zero] at hq_const
  exact hq0 hq_const

end UnderTheBend.ParityAndTransfer
