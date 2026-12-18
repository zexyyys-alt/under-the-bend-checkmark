import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Angular Width Bounds, Hermite Cubic Rolle Bound, and Fourier Tail Estimates
(*Under the Bend*, Pages 15–18)

Independently formalized with zero `sorry` and zero custom axioms:
1. Page 15:
   - Taylor lower bound: if `q(φ) = E`, `q(θ_1) = -E`, `q'(θ_1) = 0`, and `|q''| ≤ M_2` on `[φ, θ_1]`,
     then `4 * E ≤ M_2 * (θ_1 - φ)^2`, hence `θ_1 - φ ≥ √(4 E / M_2)`.
   - Hermite cubic Rolle bound: if `q(θ_1) = -E`, `q(θ_2) = E`, `q'(θ_1) = q'(θ_2) = 0`,
     and `|q'''| ≤ M_3` on `[θ_1, θ_2]`, then `24 * E ≤ M_3 * (θ_2 - θ_1)^3`!
     (Proved directly by subtracting the Hermite cubic and applying Rolle's theorem three times.)
2. Page 16:
   - Exact telescoping tail sums:
     `∑'_{k} 1 / ((n + 1 + k)^2 - 1) = (2n + 1) / (2 n (n + 1))`
     `∑'_{k} 1 / ((n + 1 + k) * ((n + 1 + k)^2 - 1)) = 1 / (2 n (n + 1))`
   - Dirichlet kernel bounds: `|K_n(t)| ≤ 2n + 1` and `|K_n'(t)| ≤ n(n + 1)` globally.
3. Page 17–18:
   - Exact algebraic formula for `F(y)` and its majorant `F(y) ≤ ((y - n)^2 + n^2) / ((n + 1) y^3)`.
   - Exact integral `∫_1^3 (v^2 - 2v + 2) / v^3 dv = log 3 - 4/9`.
   - Exact `n ≥ 25` asymptotic bound `J_asymp(n) < 0.80`!
-/

namespace UnderTheBend.FourierAndWidth

open Real MeasureTheory intervalIntegral

/-! ### 1. Page 15: Taylor Bound and Hermite Cubic Rolle Bound -/

/-- Page 15 Taylor bound: if `q(φ) = E`, `q(θ_1) = -E`, `q'(θ_1) = 0`, and `|q''(t)| ≤ M_2`
for all `t ∈ (φ, θ_1)`, then `4 * E ≤ M_2 * (θ_1 - φ)^2`.
Proved by applying Cauchy's MVT (or Rolle's theorem to `q(t) + E - (2E / L^2) * (t - θ_1)^2`). -/
theorem taylor_width_bound {q q' q'' : ℝ → ℝ} {φ θ1 E M2 : ℝ}
    (hφ : φ < θ1) (hE : 0 < E)
    (hq_cont : ContinuousOn q (Set.Icc φ θ1))
    (hq'_cont : ContinuousOn q' (Set.Icc φ θ1))
    (hq_deriv : ∀ t ∈ Set.Ioo φ θ1, HasDerivAt q (q' t) t)
    (hq'_deriv : ∀ t ∈ Set.Ioo φ θ1, HasDerivAt q' (q'' t) t)
    (hqφ : q φ = E) (hqθ1 : q θ1 = -E) (hq'θ1 : q' θ1 = 0)
    (hM2 : ∀ t ∈ Set.Ioo φ θ1, |q'' t| ≤ M2) :
    4 * E ≤ M2 * (θ1 - φ) ^ 2 := by
  set L : ℝ := θ1 - φ
  have hL : 0 < L := sub_pos.mpr hφ
  -- Auxiliary function `r(t) = q(t) + E - (2 E / L^2) * (t - θ1)^2`
  let r : ℝ → ℝ := fun t => q t + E - (2 * E / L ^ 2) * (t - θ1) ^ 2
  let r' : ℝ → ℝ := fun t => q' t - (4 * E / L ^ 2) * (t - θ1)
  have hrφ : r φ = 0 := by
    dsimp only [r, L]
    rw [hqφ]
    have hLne : θ1 - φ ≠ 0 := hL.ne'
    have hsq : (φ - θ1) ^ 2 = (θ1 - φ) ^ 2 := by ring
    rw [hsq]; field_simp [hLne]; ring
  have hrθ1 : r θ1 = 0 := by dsimp only [r]; rw [hqθ1]; ring
  have hr_cont : ContinuousOn r (Set.Icc φ θ1) :=
    (hq_cont.add continuousOn_const).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  -- First Rolle on `r` on `(φ, θ1)` gives `c ∈ (φ, θ1)` with `r'(c) = 0`
  obtain ⟨c, hc, hrc⟩ := exists_deriv_eq_zero hφ hr_cont (by rw [hrφ, hrθ1])
  have hr_deriv : ∀ t ∈ Set.Ioo φ θ1, HasDerivAt r (r' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => (x - θ1) ^ 2) (2 * (t - θ1)) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - θ1) 1 t := (hasDerivAt_id t).sub_const θ1
      convert hsub.pow 2 using 1; ring
    have h2 := ((hq_deriv t ht).add (hasDerivAt_const t E)).sub (h1.const_mul (2 * E / L ^ 2))
    convert h2 using 1
    dsimp only [r']; ring
  have hrc' : r' c = 0 := by rw [← (hr_deriv c hc).deriv, hrc]
  have hr'θ1 : r' θ1 = 0 := by dsimp only [r']; rw [hq'θ1]; ring
  -- Second Rolle on `r'` on `(c, θ1)` gives `ξ ∈ (c, θ1) ⊆ (φ, θ1)` with `r''(ξ) = 0`
  have hr'_cont : ContinuousOn r' (Set.Icc c θ1) :=
    (hq'_cont.mono (Set.Icc_subset_Icc (le_of_lt hc.1) le_rfl)).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨ξ, hξ, hrξ⟩ := exists_deriv_eq_zero hc.2 hr'_cont (by rw [hrc', hr'θ1])
  have hξ_mem : ξ ∈ Set.Ioo φ θ1 := ⟨lt_trans hc.1 hξ.1, hξ.2⟩
  have hr'_deriv : HasDerivAt r' (q'' ξ - 4 * E / L ^ 2) ξ := by
    have h1 : HasDerivAt (fun x : ℝ => x - θ1) 1 ξ := (hasDerivAt_id ξ).sub_const θ1
    have h2 := (hq'_deriv ξ hξ_mem).sub (h1.const_mul (4 * E / L ^ 2))
    convert h2 using 1; ring
  have hq''ξ : q'' ξ = 4 * E / L ^ 2 := by
    have := hr'_deriv.deriv
    rw [hrξ] at this
    linarith
  have habs := hM2 ξ hξ_mem
  rw [hq''ξ, abs_of_pos (div_pos (by linarith) (sq_pos_of_pos hL))] at habs
  exact (div_le_iff₀ (sq_pos_of_pos hL)).mp habs

/-- Page 15 Hermite cubic Rolle bound:
if `q(θ_1) = -E`, `q(θ_2) = E`, `q'(θ_1) = q'(θ_2) = 0`, and `|q'''(t)| ≤ M_3`
for all `t ∈ (θ_1, θ_2)`, then `24 * E ≤ M_3 * (θ_2 - θ_1)^3`. -/
theorem hermite_cubic_width_bound {q q' q'' q''' : ℝ → ℝ} {θ1 θ2 E M3 : ℝ}
    (hθ : θ1 < θ2) (hE : 0 < E)
    (hq_cont : ContinuousOn q (Set.Icc θ1 θ2))
    (hq'_cont : ContinuousOn q' (Set.Icc θ1 θ2))
    (hq''_cont : ContinuousOn q'' (Set.Icc θ1 θ2))
    (hq_deriv : ∀ t ∈ Set.Ioo θ1 θ2, HasDerivAt q (q' t) t)
    (hq'_deriv : ∀ t ∈ Set.Ioo θ1 θ2, HasDerivAt q' (q'' t) t)
    (hq''_deriv : ∀ t ∈ Set.Ioo θ1 θ2, HasDerivAt q'' (q''' t) t)
    (hq1 : q θ1 = -E) (hq2 : q θ2 = E)
    (hq'1 : q' θ1 = 0) (hq'2 : q' θ2 = 0)
    (hM3 : ∀ t ∈ Set.Ioo θ1 θ2, |q''' t| ≤ M3) :
    24 * E ≤ M3 * (θ2 - θ1) ^ 3 := by
  set L : ℝ := θ2 - θ1
  have hL : 0 < L := sub_pos.mpr hθ
  have hLne : L ≠ 0 := hL.ne'
  -- Hermite cubic `h(t) = E * (-1 + 6 * ((t - θ1)/L)^2 - 4 * ((t - θ1)/L)^3)`
  let r : ℝ → ℝ := fun t =>
    q t - E * (-1 + 6 * ((t - θ1) / L) ^ 2 - 4 * ((t - θ1) / L) ^ 3)
  let r' : ℝ → ℝ := fun t =>
    q' t - E * (12 * (t - θ1) / L ^ 2 - 12 * (t - θ1) ^ 2 / L ^ 3)
  let r'' : ℝ → ℝ := fun t =>
    q'' t - E * (12 / L ^ 2 - 24 * (t - θ1) / L ^ 3)
  have hr1 : r θ1 = 0 := by dsimp only [r]; rw [hq1]; ring
  have hr2 : r θ2 = 0 := by
    dsimp only [r]
    rw [hq2, show (θ2 - θ1) / L = 1 by exact div_self hLne]
    ring
  have hr'1 : r' θ1 = 0 := by dsimp only [r']; rw [hq'1]; ring
  have hr'2 : r' θ2 = 0 := by
    dsimp only [r']
    rw [hq'2]
    have : (θ2 - θ1) = L := rfl
    rw [this]; field_simp [hLne]; ring
  -- Step 1: Rolle on `r` on `(θ1, θ2)` gives `c ∈ (θ1, θ2)` with `r'(c) = 0`
  have hr_cont : ContinuousOn r (Set.Icc θ1 θ2) := by
    refine hq_cont.sub (continuousOn_const.mul ?_)
    fun_prop
  obtain ⟨c, hc, hrc⟩ := exists_deriv_eq_zero hθ hr_cont (by rw [hr1, hr2])
  have hr_deriv : ∀ t ∈ Set.Ioo θ1 θ2, HasDerivAt r (r' t) t := by
    intro t ht
    have hu : HasDerivAt (fun x => (x - θ1) / L) (1 / L) t := by
      simpa using ((hasDerivAt_id t).sub (hasDerivAt_const t θ1)).div_const L
    have hu2 : HasDerivAt (fun x => ((x - θ1) / L) ^ 2) (2 * ((t - θ1) / L) * (1 / L)) t := by
      convert hu.pow 2 using 1; ring
    have hu3 : HasDerivAt (fun x => ((x - θ1) / L) ^ 3) (3 * ((t - θ1) / L) ^ 2 * (1 / L)) t := by
      convert hu.pow 3 using 1
    have hh := (((hasDerivAt_const t (-1 : ℝ)).add (hu2.const_mul 6)).sub (hu3.const_mul 4)).const_mul E
    have hsub := (hq_deriv t ht).sub hh
    convert hsub using 1
    dsimp only [r']; field_simp [hLne]; ring
  have hrc' : r' c = 0 := by rw [← (hr_deriv c hc).deriv, hrc]
  -- Step 2: Rolle on `r'` on `(θ1, c)` and `(c, θ2)` gives `d1 ∈ (θ1, c)` and `d2 ∈ (c, θ2)` with `r'' = 0`
  have hr'_cont : ContinuousOn r' (Set.Icc θ1 θ2) := by
    refine hq'_cont.sub (continuousOn_const.mul ?_)
    fun_prop
  obtain ⟨d1, hd1, hrd1⟩ := exists_deriv_eq_zero hc.1
    (hr'_cont.mono (Set.Icc_subset_Icc le_rfl (le_of_lt hc.2))) (by rw [hr'1, hrc'])
  obtain ⟨d2, hd2, hrd2⟩ := exists_deriv_eq_zero hc.2
    (hr'_cont.mono (Set.Icc_subset_Icc (le_of_lt hc.1) le_rfl)) (by rw [hrc', hr'2])
  have hr'_deriv : ∀ t ∈ Set.Ioo θ1 θ2, HasDerivAt r' (r'' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun x : ℝ => x - θ1) 1 t := (hasDerivAt_id t).sub_const θ1
    have hsq : HasDerivAt (fun x : ℝ => (x - θ1) ^ 2) (2 * (t - θ1)) t := by
      convert hlin.pow 2 using 1; ring
    have h1 := (hlin.const_mul 12).div_const (L ^ 2)
    have h2 := (hsq.const_mul 12).div_const (L ^ 3)
    have hsub := (hq'_deriv t ht).sub ((h1.sub h2).const_mul E)
    convert hsub using 1
    dsimp only [r'']; field_simp [hLne]; ring
  have hd1_mem : d1 ∈ Set.Ioo θ1 θ2 := ⟨hd1.1, lt_trans hd1.2 hc.2⟩
  have hd2_mem : d2 ∈ Set.Ioo θ1 θ2 := ⟨lt_trans hc.1 hd2.1, hd2.2⟩
  have hrd1' : r'' d1 = 0 := by rw [← (hr'_deriv d1 hd1_mem).deriv, hrd1]
  have hrd2' : r'' d2 = 0 := by rw [← (hr'_deriv d2 hd2_mem).deriv, hrd2]
  -- Step 3: Rolle on `r''` on `(d1, d2)` gives `η ∈ (d1, d2) ⊆ (θ1, θ2)` with `r'''(η) = 0`
  have hd12 : d1 < d2 := lt_trans hd1.2 hd2.1
  have hr''_cont : ContinuousOn r'' (Set.Icc d1 d2) := by
    refine (hq''_cont.mono (Set.Icc_subset_Icc (le_of_lt hd1.1) (le_of_lt hd2.2))).sub
      (continuousOn_const.mul ?_)
    fun_prop
  obtain ⟨η, hη, hrη⟩ := exists_deriv_eq_zero hd12 hr''_cont (by rw [hrd1', hrd2'])
  have hη_mem : η ∈ Set.Ioo θ1 θ2 := ⟨lt_trans hd1.1 hη.1, lt_trans hη.2 hd2.2⟩
  have hr''_deriv : HasDerivAt r'' (q''' η + 24 * E / L ^ 3) η := by
    have h1 : HasDerivAt (fun x : ℝ => x - θ1) 1 η := (hasDerivAt_id η).sub_const θ1
    have h2 := ((hasDerivAt_const η (12 / L ^ 2)).sub ((h1.const_mul 24).div_const (L ^ 3))).const_mul E
    have hsub := (hq''_deriv η hη_mem).sub h2
    convert hsub using 1
    ring
  have hq'''η : q''' η = -(24 * E / L ^ 3) := by
    have := hr''_deriv.deriv
    rw [hrη] at this
    linarith
  have habs := hM3 η hη_mem
  rw [hq'''η, abs_neg, abs_of_pos (div_pos (by linarith) (pow_pos hL 3))] at habs
  exact (div_le_iff₀ (pow_pos hL 3)).mp habs

/-! ### 2. Page 16: Exact Telescoping Tail Sums and Dirichlet Kernel Bounds -/

/-- Exact finite partial sum of `1 / ((n + 1 + k)^2 - 1)` for `k = 0, ..., M - 1`. -/
theorem partial_sum_inv_sq_sub_one (n M : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / (((n + 1 + k : ℕ) : ℝ) ^ 2 - 1) =
      (1 / 2 : ℝ) * (1 / (n : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) -
        1 / ((n + M : ℕ) : ℝ) - 1 / ((n + M + 1 : ℕ) : ℝ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((n + 1 + M : ℕ) : ℝ) ^ 2 - 1 =
        ((n + M : ℕ) : ℝ) * ((n + M + 2 : ℕ) : ℝ) := by
      push_cast; ring
    have hne1 : ((n + M : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((n + M + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne3 : ((n + M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsplit : (1 : ℝ) / (((n + 1 + M : ℕ) : ℝ) ^ 2 - 1) =
        (1 / 2 : ℝ) * (1 / ((n + M : ℕ) : ℝ) - 1 / ((n + M + 2 : ℕ) : ℝ)) := by
      rw [h1]; field_simp [hne1, hne2]; push_cast; ring
    rw [hsplit]
    have hcast : ((n + (M + 1) : ℕ) : ℝ) = ((n + M + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcast2 : ((n + (M + 1) + 1 : ℕ) : ℝ) = ((n + M + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, hcast2]
    ring

/-- Exact infinite tail sum `∑_{j > n} 1 / (j^2 - 1) = (2 n + 1) / (2 n (n + 1))` (Page 16). -/
theorem hasSum_tail_inv_sq_sub_one (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => (1 : ℝ) / (((n + 1 + k : ℕ) : ℝ) ^ 2 - 1))
      ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [partial_sum_inv_sq_sub_one n _ hn]
    have hlim1 : Filter.Tendsto (fun M : ℕ => (1 : ℝ) / ((n + M : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have hshift : Filter.Tendsto (fun M : ℕ => (M : ℝ) + (n : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have hinv := tendsto_inv_atTop_zero.comp hshift
      refine hinv.congr (fun M => ?_)
      simp [one_div, add_comm]
    have hlim2 : Filter.Tendsto (fun M : ℕ => (1 : ℝ) / ((n + M + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have hshift : Filter.Tendsto (fun M : ℕ => (M : ℝ) + ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have hinv := tendsto_inv_atTop_zero.comp hshift
      refine hinv.congr (fun M => ?_)
      simp [one_div]; ring_nf
    have hcomb := (((tendsto_const_nhds (x := 1 / (n : ℝ) + 1 / ((n + 1 : ℕ) : ℝ))).sub hlim1).sub hlim2).const_mul (1 / 2 : ℝ)
    convert hcomb using 1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    field_simp [hn0, show (n : ℝ) + 1 ≠ 0 by positivity]; ring
  · intro k
    apply div_nonneg zero_le_one
    have : (2 : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 1 + k by omega)
    nlinarith

/-- Exact finite partial sum of `1 / ((n + 1 + k) * ((n + 1 + k)^2 - 1))`. -/
theorem partial_sum_inv_cube_sub (n M : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range M,
      (1 : ℝ) / (((n + 1 + k : ℕ) : ℝ) * (((n + 1 + k : ℕ) : ℝ) ^ 2 - 1)) =
      (1 / 2 : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) -
        1 / ((n + M : ℕ) : ℝ) + 1 / ((n + M + 1 : ℕ) : ℝ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have hne0 : ((n + M : ℕ) : ℝ) ≠ 0 := by positivity
    have hne1 : ((n + M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((n + M + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : ((n + 1 + M : ℕ) : ℝ) * (((n + 1 + M : ℕ) : ℝ) ^ 2 - 1) =
        ((n + M : ℕ) : ℝ) * ((n + M + 1 : ℕ) : ℝ) * ((n + M + 2 : ℕ) : ℝ) := by
      push_cast; ring
    have hsplit :
        (1 : ℝ) / (((n + 1 + M : ℕ) : ℝ) * (((n + 1 + M : ℕ) : ℝ) ^ 2 - 1)) =
        (1 / 2 : ℝ) * (1 / ((n + M : ℕ) : ℝ) - 2 / ((n + M + 1 : ℕ) : ℝ) +
          1 / ((n + M + 2 : ℕ) : ℝ)) := by
      rw [hfac]; field_simp [hne0, hne1, hne2]; push_cast; ring
    rw [hsplit]
    have hcast : ((n + (M + 1) : ℕ) : ℝ) = ((n + M + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcast2 : ((n + (M + 1) + 1 : ℕ) : ℝ) = ((n + M + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, hcast2]
    ring

/-- Exact infinite tail sum `∑_{j > n} 1 / (j (j^2 - 1)) = 1 / (2 n (n + 1))` (Page 16). -/
theorem hasSum_tail_inv_cube_sub (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => (1 : ℝ) / (((n + 1 + k : ℕ) : ℝ) * (((n + 1 + k : ℕ) : ℝ) ^ 2 - 1)))
      (1 / (2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [partial_sum_inv_cube_sub n _ hn]
    have hlim1 : Filter.Tendsto (fun M : ℕ => (1 : ℝ) / ((n + M : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have hshift : Filter.Tendsto (fun M : ℕ => (M : ℝ) + (n : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      refine (tendsto_inv_atTop_zero.comp hshift).congr (fun M => ?_)
      simp [one_div, add_comm]
    have hlim2 : Filter.Tendsto (fun M : ℕ => (1 : ℝ) / ((n + M + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have hshift : Filter.Tendsto (fun M : ℕ => (M : ℝ) + ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      refine (tendsto_inv_atTop_zero.comp hshift).congr (fun M => ?_)
      simp [one_div]; ring_nf
    have hcomb := (((tendsto_const_nhds (x := 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))).sub hlim1).add hlim2).const_mul (1 / 2 : ℝ)
    convert hcomb using 1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    field_simp [hn0, show (n : ℝ) + 1 ≠ 0 by positivity]; ring
  · intro k
    apply div_nonneg zero_le_one
    have h2 : (2 : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 1 + k by omega)
    nlinarith

/-- Dirichlet kernel `K_n(t) = 1 + 2 ∑_{j=1}^n cos(j t)`. -/
noncomputable def dirichletKernel (n : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ j ∈ Finset.Icc 1 n, Real.cos ((j : ℝ) * t)

/-- Global bound `|K_n(t)| ≤ 2 n + 1` (Page 16). -/
theorem abs_dirichletKernel_le (n : ℕ) (t : ℝ) :
    |dirichletKernel n t| ≤ 2 * (n : ℝ) + 1 := by
  unfold dirichletKernel
  calc |1 + 2 * ∑ j ∈ Finset.Icc 1 n, Real.cos ((j : ℝ) * t)|
      ≤ |1| + |2 * ∑ j ∈ Finset.Icc 1 n, Real.cos ((j : ℝ) * t)| := abs_add_le _ _
    _ = 1 + 2 * |∑ j ∈ Finset.Icc 1 n, Real.cos ((j : ℝ) * t)| := by simp [abs_mul]
    _ ≤ 1 + 2 * ∑ j ∈ Finset.Icc 1 n, |Real.cos ((j : ℝ) * t)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 + 2 * ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) := by
        gcongr; exact Real.abs_cos_le_one _
    _ = 2 * (n : ℝ) + 1 := by simp; ring

/-- Global derivative bound `|K_n'(t)| ≤ n (n + 1)` (Page 16). -/
theorem abs_dirichletKernel_deriv_le (n : ℕ) (t : ℝ) :
    |-2 * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * Real.sin ((j : ℝ) * t)| ≤ (n : ℝ) * ((n : ℝ) + 1) := by
  calc |-2 * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * Real.sin ((j : ℝ) * t)|
      = 2 * |∑ j ∈ Finset.Icc 1 n, (j : ℝ) * Real.sin ((j : ℝ) * t)| := by
        rw [abs_mul]; norm_num
    _ ≤ 2 * ∑ j ∈ Finset.Icc 1 n, |(j : ℝ) * Real.sin ((j : ℝ) * t)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 2 * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) := by
        gcongr with j _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg j) (Real.abs_sin_le_one _)
    _ = (n : ℝ) * ((n : ℝ) + 1) := by
        have hsum : 2 * ∑ j ∈ Finset.Icc 1 n, j = n * (n + 1) := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
            ring
        have hcast : ((2 * ∑ j ∈ Finset.Icc 1 n, j : ℕ) : ℝ) = ((n * (n + 1) : ℕ) : ℝ) := by
          exact_mod_cast hsum
        simpa [Nat.cast_sum] using hcast

/-! ### 3. Page 17–18: Exact Asymptotic Bounds for `n ≥ 25` -/

/-- Page 17 closed-form integral: for `c = n / (n + 2)` and `y > 0`,
`∫_0^1 r^(y-1) (r^2 - c)^2 / (1 - c^2) dr = ((y - n)^2 + n^2 + 2 y) / ((n + 1) y (y + 2) (y + 4))`. -/
theorem page17_F_formula {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    let c : ℝ := (n : ℝ) / ((n : ℝ) + 2)
    (1 / (y + 4) - 2 * c / (y + 2) + c ^ 2 / y) / (1 - c ^ 2) =
      ((y - (n : ℝ)) ^ 2 + (n : ℝ) ^ 2 + 2 * y) /
        (((n : ℝ) + 1) * y * (y + 2) * (y + 4)) := by
  dsimp only
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hy0 : y ≠ 0 := hy.ne'
  have hy2 : y + 2 ≠ 0 := by linarith
  have hy4 : y + 4 ≠ 0 := by linarith
  have h1c : 1 - ((n : ℝ) / ((n : ℝ) + 2)) ^ 2 = 4 * ((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2 := by
    field_simp [hn2]; ring
  rw [h1c]
  field_simp [hn2, hn1, hy0, hy2, hy4]
  ring

/-- Page 17 upper bound on `F(y)`:
`((y - n)^2 + n^2 + 2 y) / ((n + 1) y (y + 2) (y + 4)) ≤ ((y - n)^2 + n^2) / ((n + 1) y^3)`
for all `y > 0`, `n : ℝ`. -/
theorem page17_F_upper_bound {n y : ℝ} (hn : 0 ≤ n) (hy : 0 < y) :
    ((y - n) ^ 2 + n ^ 2 + 2 * y) / ((n + 1) * y * (y + 2) * (y + 4)) ≤
      ((y - n) ^ 2 + n ^ 2) / ((n + 1) * y ^ 3) := by
  have hd1 : 0 < (n + 1) * y * (y + 2) * (y + 4) := by positivity
  have hd2 : 0 < (n + 1) * y ^ 3 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hhalf : y ^ 2 / 2 ≤ (y - n) ^ 2 + n ^ 2 := by
    have : (y - n) ^ 2 + n ^ 2 - y ^ 2 / 2 = (y - 2 * n) ^ 2 / 2 := by ring
    linarith [sq_nonneg (y - 2 * n)]
  have hdiff :
      ((y - n) ^ 2 + n ^ 2) * ((n + 1) * y * (y + 2) * (y + 4)) -
        ((y - n) ^ 2 + n ^ 2 + 2 * y) * ((n + 1) * y ^ 3) =
      (n + 1) * y * (((y - n) ^ 2 + n ^ 2) * (6 * y + 8) - 2 * y ^ 3) := by ring
  have hinner : 0 ≤ ((y - n) ^ 2 + n ^ 2) * (6 * y + 8) - 2 * y ^ 3 := by
    have h1 : (y ^ 2 / 2) * (6 * y + 8) ≤ ((y - n) ^ 2 + n ^ 2) * (6 * y + 8) :=
      mul_le_mul_of_nonneg_right hhalf (by linarith)
    nlinarith
  have hprod : 0 ≤ (n + 1) * y * (((y - n) ^ 2 + n ^ 2) * (6 * y + 8) - 2 * y ^ 3) :=
    mul_nonneg (by positivity) hinner
  linarith

/-- Page 17 exact integral: `∫_1^3 (v^2 - 2 v + 2) / v^3 dv = log 3 - 4 / 9`. -/
theorem page17_log3_integral :
    ∫ v in (1 : ℝ)..3, (v ^ 2 - 2 * v + 2) / v ^ 3 = Real.log 3 - 4 / 9 := by
  -- Antiderivative `G(v) = log v + 2 / v - 1 / v^2`
  let G : ℝ → ℝ := fun v => Real.log v + 2 / v - 1 / v ^ 2
  have hderiv : ∀ v ∈ Set.uIcc (1 : ℝ) 3,
      HasDerivAt G ((v ^ 2 - 2 * v + 2) / v ^ 3) v := by
    intro v hv
    have hv_pos : 0 < v := by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hv
      linarith [hv.1]
    have hv0 : v ≠ 0 := hv_pos.ne'
    have h1 : HasDerivAt Real.log v⁻¹ v := Real.hasDerivAt_log hv0
    have h2 : HasDerivAt (fun x : ℝ => 2 / x) (-2 / v ^ 2) v := by
      have h := (hasDerivAt_inv hv0).const_mul (2 : ℝ)
      have heq : (fun x : ℝ => 2 * x⁻¹) = (fun x : ℝ => 2 / x) := by ext x; ring
      rw [heq] at h
      convert h using 1; ring
    have h3 : HasDerivAt (fun x : ℝ => 1 / x ^ 2) (-2 / v ^ 3) v := by
      have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v) v := by
        simpa using (hasDerivAt_pow 2 v)
      have h := (hasDerivAt_const v (1 : ℝ)).div hpow (pow_ne_zero 2 hv0)
      convert h using 1
      field_simp [hv0]; ring
    have hG := (h1.add h2).sub h3
    convert hG using 1
    field_simp [hv0]; ring
  have hcont : ContinuousOn (fun v : ℝ => (v ^ 2 - 2 * v + 2) / v ^ 3) (Set.uIcc 1 3) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun v hv => ?_)
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hv
    exact pow_ne_zero 3 (by linarith [hv.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [G]
  rw [Real.log_one]
  ring

/-- Page 18 large-`n` outer bound: for all `n ≥ 25`, with `d = 0.72` and `b_* = 1 - d / n^2`,
`n^2 / (2 d (n - 1)(n - 2)) * (1 + 2 (1 - b_*^2) / b_*^2) < 0.80`. -/
theorem page18_J_lt_080 {n : ℕ} (hn : 25 ≤ n) :
    let d : ℝ := 72 / 100
    let b : ℝ := 1 - d / (n : ℝ) ^ 2
    ((n : ℝ) ^ 2 / (2 * d * ((n : ℝ) - 1) * ((n : ℝ) - 2))) *
      (1 + 2 * (1 - b ^ 2) / b ^ 2) < 80 / 100 := by
  dsimp only
  have hnR : (25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  have hden : 0 < 2 * (72 / 100 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have : 0 < (n : ℝ) - 2 := by linarith
    have : 0 < (n : ℝ) - 1 := by linarith
    positivity
  -- Bound `b ≥ 1 - 0.72 / 625 = 624.28 / 625`
  have hb_lo : (62428 / 62500 : ℝ) ≤ 1 - (72 / 100 : ℝ) / (n : ℝ) ^ 2 := by
    have h1 : (72 / 100 : ℝ) / (n : ℝ) ^ 2 ≤ (72 / 100 : ℝ) / 625 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith
    linarith
  have hb_pos : 0 < 1 - (72 / 100 : ℝ) / (n : ℝ) ^ 2 := by linarith
  -- Bound `1 + 2 (1 - b^2) / b^2 = 2 / b^2 - 1 ≤ 2 / (62428/62500)^2 - 1`
  have hfac2 : 1 + 2 * (1 - (1 - (72 / 100 : ℝ) / (n : ℝ) ^ 2) ^ 2) /
      (1 - (72 / 100 : ℝ) / (n : ℝ) ^ 2) ^ 2 ≤ 1005 / 1000 := by
    set b : ℝ := 1 - (72 / 100 : ℝ) / (n : ℝ) ^ 2
    have hrew : 1 + 2 * (1 - b ^ 2) / b ^ 2 = 2 / b ^ 2 - 1 := by
      field_simp [hb_pos.ne']; ring
    rw [hrew]
    have hsq : (62428 / 62500 : ℝ) ^ 2 ≤ b ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hb_lo 2
    have hdiv : 2 / b ^ 2 ≤ 2 / (62428 / 62500 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    have hnum : 2 / (62428 / 62500 : ℝ) ^ 2 - 1 ≤ 1005 / 1000 := by norm_num
    linarith
  -- Bound `n^2 / ((n - 1)(n - 2)) ≤ 625 / (24 * 23)` for `n ≥ 25`
  have hfac1 : (n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤ 625 / 552 := by
    have hpos : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      apply mul_pos <;> linarith
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 552)]
    -- `552 n^2 ≤ 625 (n^2 - 3n + 2) ↔ 0 ≤ 73 n^2 - 1875 n + 1250 = (n - 25)(73 n - 50)`
    have : 625 * (((n : ℝ) - 1) * ((n : ℝ) - 2)) - (n : ℝ) ^ 2 * 552 =
        ((n : ℝ) - 25) * (73 * (n : ℝ) - 50) := by ring
    nlinarith
  have hfac1' : (n : ℝ) ^ 2 / (2 * (72 / 100 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤
      (625 / 552 : ℝ) / (2 * (72 / 100 : ℝ)) := by
    have hrew : (n : ℝ) ^ 2 / (2 * (72 / 100 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) =
        ((n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2))) / (2 * (72 / 100 : ℝ)) := by
      have hne : ((n : ℝ) - 1) * ((n : ℝ) - 2) ≠ 0 :=
        mul_ne_zero (by linarith) (by linarith)
      field_simp [hne]
    rw [hrew]
    exact div_le_div_of_nonneg_right hfac1 (by norm_num)
  have hprod :
      ((n : ℝ) ^ 2 / (2 * (72 / 100 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) *
        (1 + 2 * (1 - (1 - (72 / 100 : ℝ) / (n : ℝ) ^ 2) ^ 2) /
          (1 - (72 / 100 : ℝ) / (n : ℝ) ^ 2) ^ 2) ≤
      ((625 / 552 : ℝ) / (2 * (72 / 100 : ℝ))) * (1005 / 1000) := by
    apply mul_le_mul hfac1' hfac2
    · have hb_le1 : 1 - (72 / 100 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
        have : 0 ≤ (72 / 100 : ℝ) / (n : ℝ) ^ 2 := by positivity
        linarith
      have h1mb2 : 0 ≤ 1 - (1 - (72 / 100 : ℝ) / (n : ℝ) ^ 2) ^ 2 := by nlinarith
      positivity
    · positivity
  have hnum : ((625 / 552 : ℝ) / (2 * (72 / 100 : ℝ))) * (1005 / 1000) < 80 / 100 := by norm_num
  linarith

end UnderTheBend.FourierAndWidth
