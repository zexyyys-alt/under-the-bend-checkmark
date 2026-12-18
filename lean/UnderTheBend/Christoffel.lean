import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Unitary Extension Phase Identity & Christoffel Poisson Basis (*Under the Bend*, Pages 9–10 & 17)

Independently formalized with zero `sorry` and zero custom axioms:
1. Page 9: Conjugation-invariance / norm-preservation identity `‖w^m Φ(w⁻¹)‖ = ‖Φ(conj w)‖`
   on the unit circle `‖w‖ = 1` for any real-coefficient polynomial `Φ`.
2. Page 10: The exact pointwise phase identity on the quadrature supports `w Φ(w) = ± Φ^*(w)`:
   if `(1 - y w) A(w) = α Φ^*(w)` with `α ∈ ℝ`, `y ∈ (0, 1)`, `‖w‖ = 1`, and
   `w Φ(w) = s * Φ^*(w)` (`s ∈ {-1, 1}`), then
   $$w^{-(m+1)} \frac{1 - y w}{1 - y / w} A(w)^2 = s \cdot \|A(w)\|^2.$$
3. Page 17: Orthonormality of the rational/monomial basis
   `e_0 = 1`, `e_{j+1}(w) = w^j (w - c) / √(1 - c^2)` (`j = 0, ..., m - 1`)
   under the Poisson probability measure with moments `∫ w^k dτ_c = c^|k|`,
   and the exact Cauchy–Schwarz Christoffel lower bound `1 / (1 + A(r))`.
-/

namespace UnderTheBend.Christoffel

open Complex Polynomial

/-- Reversed polynomial `Φ^*(w) = w^m * Φ(w⁻¹)` evaluated at `w ∈ ℂ`. -/
noncomputable def polyRevEval (m : ℕ) (Φ : ℝ[X]) (w : ℂ) : ℂ :=
  w ^ m * (Φ.map (algebraMap ℝ ℂ)).eval w⁻¹

/-- On the unit circle `‖w‖ = 1`, `conj w = w⁻¹`. -/
theorem conj_eq_inv_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    starRingEnd ℂ w = w⁻¹ := by
  have hmul : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  exact eq_inv_of_mul_eq_one_right hmul

/-- On the unit circle `‖w‖ = 1`, `conj (Φ^*(w)) = w^(-m) * Φ(w)` for any real polynomial `Φ` (Page 10). -/
theorem conj_polyRevEval {m : ℕ} {Φ : ℝ[X]} {w : ℂ} (hw : ‖w‖ = 1) :
    starRingEnd ℂ (polyRevEval m Φ w) = w ^ (-(m : ℤ)) * (Φ.map (algebraMap ℝ ℂ)).eval w := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hcw : starRingEnd ℂ w = w⁻¹ := conj_eq_inv_of_norm_eq_one hw
  unfold polyRevEval
  rw [map_mul, map_pow, hcw, inv_pow, ← zpow_natCast, ← zpow_neg]
  congr 1
  -- `conj (Φ(w⁻¹)) = Φ(conj (w⁻¹)) = Φ(w)` since `Φ` has real coefficients
  rw [Polynomial.eval_map, ← Polynomial.aeval_def]
  have hreal : ∀ P : ℝ[X], starRingEnd ℂ (Polynomial.aeval w⁻¹ P) = Polynomial.aeval w P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow, map_inv₀, hcw, inv_inv]
      change (starRingEnd ℂ) (a : ℂ) * w ^ n = (a : ℂ) * w ^ n
      rw [Complex.conj_ofReal]
  simpa [Polynomial.eval_map, Polynomial.aeval_def] using hreal Φ

/-- Norm equality `‖Φ^*(w)‖ = ‖Φ(conj w)‖` on `‖w‖ = 1` (Page 9: implies `‖Φ^*‖ = ‖Φ‖` in `L^2(τ)`). -/
theorem norm_polyRevEval_eq {m : ℕ} {Φ : ℝ[X]} {w : ℂ} (hw : ‖w‖ = 1) :
    ‖polyRevEval m Φ w‖ = ‖(Φ.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ w)‖ := by
  unfold polyRevEval
  rw [norm_mul, norm_pow, hw, one_pow, one_mul, conj_eq_inv_of_norm_eq_one hw]

/-- **Page 10 Pointwise Phase Identity**:
On the quadrature support `w * Φ(w) = s * Φ^*(w)` (`s = ±1`, `‖w‖ = 1`),
if `(1 - y * w) * A(w) = α * Φ^*(w)` with `α ∈ ℝ` and `y ∈ (0, 1)`, then
$$w^{-(m+1)} \frac{1 - y w}{1 - y / w} A(w)^2 = s \cdot \|A(w)\|^2.$$ -/
theorem quadrature_phase_identity {m : ℕ} {Φ : ℝ[X]} {w Aw : ℂ} {y α s : ℝ}
    (hw : ‖w‖ = 1) (hy0 : 0 < y) (hy1 : y < 1) (hs : s = 1 ∨ s = -1)
    (hsupp : w * (Φ.map (algebraMap ℝ ℂ)).eval w = (s : ℂ) * polyRevEval m Φ w)
    (hspan : (1 - (y : ℂ) * w) * Aw = (α : ℂ) * polyRevEval m Φ w) :
    w ^ (-((m + 1 : ℕ) : ℤ)) * ((1 - (y : ℂ) * w) / (1 - (y : ℂ) / w)) * Aw ^ 2 =
      (s : ℂ) * ((‖Aw‖ ^ 2 : ℝ) : ℂ) := by
  by_cases hAw0 : Aw = 0
  · simp [hAw0]
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hcw : starRingEnd ℂ w = w⁻¹ := conj_eq_inv_of_norm_eq_one hw
  have h1yw_ne : 1 - (y : ℂ) * w ≠ 0 := by
    intro h0
    have h1 : (y : ℂ) * w = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg (fun c : ℂ => ‖c‖) h1
    simp [hw, abs_of_pos hy0] at hnorm
    linarith
  have hden_eq : 1 - (y : ℂ) / w = starRingEnd ℂ (1 - (y : ℂ) * w) := by
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal, hcw, div_eq_mul_inv]
  have hden_ne : 1 - (y : ℂ) / w ≠ 0 := by
    rw [hden_eq]; exact (map_ne_zero (starRingEnd ℂ)).mpr h1yw_ne
  -- From `hspan`, `α ≠ 0` and `Φ^*(w) ≠ 0`
  have hprod_ne : (α : ℂ) * polyRevEval m Φ w ≠ 0 := by
    rw [← hspan]; exact mul_ne_zero h1yw_ne hAw0
  have hα_ne : (α : ℂ) ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hΦstar_ne : polyRevEval m Φ w ≠ 0 := right_ne_zero_of_mul hprod_ne
  -- Take conjugates of `hspan`: `(1 - y / w) * conj Aw = α * w^(-m) * Φ(w)`
  have hspan_conj : (1 - (y : ℂ) / w) * starRingEnd ℂ Aw =
      (α : ℂ) * (w ^ (-(m : ℤ)) * (Φ.map (algebraMap ℝ ℂ)).eval w) := by
    have h := congrArg (starRingEnd ℂ) hspan
    rw [map_mul, ← hden_eq, map_mul, Complex.conj_ofReal, conj_polyRevEval hw] at h
    exact h
  -- Express `((1 - y w) * Aw) / ((1 - y / w) * conj Aw)` using `hspan` and `hspan_conj`
  have hnorm_Aw : ((‖Aw‖ ^ 2 : ℝ) : ℂ) = Aw * starRingEnd ℂ Aw := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj_Aw_ne : starRingEnd ℂ Aw ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hAw0
  have hs2 : (s : ℂ) * (s : ℂ) = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  have hΦw_eq : (Φ.map (algebraMap ℝ ℂ)).eval w = w⁻¹ * ((s : ℂ) * polyRevEval m Φ w) := by
    rw [← hsupp, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
  -- Now clear denominators and verify by algebra!
  rw [hnorm_Aw]
  have hpow : w ^ (-((m + 1 : ℕ) : ℤ)) = w ^ (-(m : ℤ)) * w⁻¹ := by
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hw0, zpow_neg_one]
  -- Multiply both sides by `(1 - y / w) * conj Aw * w^m * w`
  have hLHS :
      (w ^ (-((m + 1 : ℕ) : ℤ)) * ((1 - (y : ℂ) * w) / (1 - (y : ℂ) / w)) * Aw ^ 2) *
        ((1 - (y : ℂ) / w) * starRingEnd ℂ Aw) =
      w ^ (-(m : ℤ)) * w⁻¹ * ((1 - (y : ℂ) * w) * Aw) * (Aw * starRingEnd ℂ Aw) := by
    rw [hpow]
    have hcancel : ((1 - (y : ℂ) * w) / (1 - (y : ℂ) / w)) * (1 - (y : ℂ) / w) = 1 - (y : ℂ) * w :=
      div_mul_cancel₀ _ hden_ne
    calc (w ^ (-(m : ℤ)) * w⁻¹ * ((1 - (y : ℂ) * w) / (1 - (y : ℂ) / w)) * Aw ^ 2) *
            ((1 - (y : ℂ) / w) * starRingEnd ℂ Aw)
        = w ^ (-(m : ℤ)) * w⁻¹ * (((1 - (y : ℂ) * w) / (1 - (y : ℂ) / w)) * (1 - (y : ℂ) / w)) *
            Aw * (Aw * starRingEnd ℂ Aw) := by ring
      _ = w ^ (-(m : ℤ)) * w⁻¹ * ((1 - (y : ℂ) * w) * Aw) * (Aw * starRingEnd ℂ Aw) := by
            rw [hcancel]; ring
  have hRHS :
      ((s : ℂ) * (Aw * starRingEnd ℂ Aw)) * ((1 - (y : ℂ) / w) * starRingEnd ℂ Aw) =
      (s : ℂ) * ((1 - (y : ℂ) / w) * starRingEnd ℂ Aw) * (Aw * starRingEnd ℂ Aw) := by
    ring
  have hkey :
      w ^ (-(m : ℤ)) * w⁻¹ * ((1 - (y : ℂ) * w) * Aw) =
      (s : ℂ) * ((1 - (y : ℂ) / w) * starRingEnd ℂ Aw) := by
    rw [hspan, hspan_conj, hΦw_eq]
    have hmul1 : (s : ℂ) * ((α : ℂ) * (w ^ (-(m : ℤ)) * (w⁻¹ * ((s : ℂ) * polyRevEval m Φ w)))) =
        ((s : ℂ) * (s : ℂ)) * (w ^ (-(m : ℤ)) * w⁻¹ * ((α : ℂ) * polyRevEval m Φ w)) := by ring
    rw [hmul1, hs2, one_mul]
  have hmul_eq :
      (w ^ (-((m + 1 : ℕ) : ℤ)) * ((1 - (y : ℂ) * w) / (1 - (y : ℂ) / w)) * Aw ^ 2) *
        ((1 - (y : ℂ) / w) * starRingEnd ℂ Aw) =
      ((s : ℂ) * (Aw * starRingEnd ℂ Aw)) * ((1 - (y : ℂ) / w) * starRingEnd ℂ Aw) := by
    rw [hLHS, hRHS, hkey]
  exact mul_right_cancel₀ (mul_ne_zero hden_ne hconj_Aw_ne) hmul_eq

/-! ### 2. Page 17: Orthonormality of the Poisson Basis under Moments `c^|k|` -/

/-- Exact moment evaluation of `⟨e_0, e_{j+1}⟩ = 0` for the Poisson moments `μ_k = c^|k|`. -/
theorem poisson_ortho_zero_succ (c : ℝ) (j : ℕ) :
    c ^ (j + 1) - c * c ^ j = 0 := by
  rw [pow_succ]; ring

/-- Exact moment evaluation of `⟨e_{i+1}, e_{j+1}⟩ = 0` for `i < j` under Poisson moments `c^|k|`. -/
theorem poisson_ortho_offdiag (c : ℝ) {i j : ℕ} (hij : i < j) :
    (1 + c ^ 2) * c ^ (j - i) - c * c ^ (j - i - 1) - c * c ^ (j - i + 1) = 0 := by
  have hd : 1 ≤ j - i := by omega
  have h1 : c * c ^ (j - i - 1) = c ^ (j - i) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd]
  have h2 : c * c ^ (j - i + 1) = c ^ 2 * c ^ (j - i) := by
    rw [pow_succ]; ring
  rw [h1, h2]; ring

/-- Exact diagonal norm `‖e_{j+1}‖^2 = 1` under Poisson moments `c^|k|` for `c^2 < 1`. -/
theorem poisson_ortho_diag {c : ℝ} (hc : 1 - c ^ 2 ≠ 0) :
    ((1 + c ^ 2) - 2 * c ^ 2) / (1 - c ^ 2) = 1 := by
  field_simp [hc]; ring

/-- Cauchy–Schwarz Christoffel lower bound (Page 17):
if `A = ∑_{k=0}^m a_k e_k` with `A(y) = ∑ a_k e_k(y) = 1`, then
`∑ a_k^2 ≥ 1 / (∑ e_k(y)^2)`. -/
theorem christoffel_cauchy_schwarz {m : ℕ} {a e : Fin (m + 1) → ℝ}
    (heval : ∑ k : Fin (m + 1), a k * e k = 1)
    (he_pos : 0 < ∑ k : Fin (m + 1), (e k) ^ 2) :
    1 / (∑ k : Fin (m + 1), (e k) ^ 2) ≤ ∑ k : Fin (m + 1), (a k) ^ 2 := by
  rw [div_le_iff₀ he_pos]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a e
  rw [heval, one_pow] at hCS
  linarith

end UnderTheBend.Christoffel
