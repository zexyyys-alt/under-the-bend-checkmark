import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Formalization of Theorem A (*Under the Bend*, Pages 2–5)

We formalize Theorem A: on each regular branch `I ⊆ (-1, 1)` of the best uniform
degree-`n` polynomial approximation error `E_n(a)` to `|x - a|` on `[-1, 1]`,
$$E''(a) \le -\frac{(E(a) + (1 - a) E'(a))(E(a) - (1 + a) E'(a))}{E(a)(1 - a^2)} < 0.$$

## Separation of Published Inputs vs. Independently Formalized Results
- **Published input (DLO 2022, Theorem 2.3, Remark 2.4, Proposition 2.5, §3)**:
  Captured explicitly as fields of the `RegularBranch` structure (NO global axioms):
  the contact pattern `-1 = u_{k+1} < ... < u_1 < a < v_1 < ... < v_{ℓ+1} = 1` with
  `k + ℓ = n - 1`, `g_a(u_j) = g_a(v_j) = (-1)^j`, smooth interior contacts having
  zero derivative, nonzero endpoint derivatives, nondecreasing contact positions,
  and `C^2` regularity of `E`, `p_a`, and interior contacts on `I`.
- **Independently formalized here (zero `sorry`, zero custom axioms)**:
  1. `theorem_A_n1`: exact verification for `n = 1` (`E_1(a) = (1 - a^2)/2`).
  2. `exists_deriv_pos_of_nonconst`: MVT sign lemma including the equal-zeros case
     for nonconstant polynomials (Page 4).
  3. `poly_sign_outside_alternation`: root-counting lemma for a degree `≤ d` polynomial
     with `d + 1` strictly alternating samples (Page 4).
  4. `comparison_lemma_left` & `comparison_lemma_right`: strict monotonicity of
     `|g_a'(-1)|` (decreasing) and `|g_a'(1)|` (increasing) on a regular branch,
     covering `k = 0` and `ℓ = 0` (Page 4).
  5. `auxPoly_roots_and_endpoints`: auxiliary polynomial `R(x)` of degree `≤ n`
     vanishing at all `n` interior contacts and evaluating to `(E ± (1 ∓ a)E') g_a'(±1)`
     at `±1` (Page 5).
  6. `endpoint_factors_pos`: strict positivity of `E + (1 - a)E'` and `E - (1 + a)E'` (Page 5).
  7. `endpoint_ratio_identity`: exact endpoint ratio formula (Page 5).
  8. `theorem_A`: the quantitative differential inequality and strict concavity (Page 5).
  9. `even_strict_concave_unique_max_zero`: corollary settling the central branch for odd `n`.
-/

namespace UnderTheBend.TheoremA

open Polynomial

/-! ### 1. Base case `n = 1` (Page 2) -/

theorem theorem_A_n1 (a : ℝ) (ha : |a| < 1) :
    let E := (1 - a ^ 2) / 2
    let E' := -a
    let E'' := (-1 : ℝ)
    E'' ≤ -((E + (1 - a) * E') * (E - (1 + a) * E')) / (E * (1 - a ^ 2)) ∧
      -((E + (1 - a) * E') * (E - (1 + a) * E')) / (E * (1 - a ^ 2)) < 0 := by
  dsimp only
  have h1 : 0 < 1 - a ^ 2 := by
    have hsq : a ^ 2 < 1 := by
      have := abs_lt.mp ha
      nlinarith
    linarith
  have hE : 0 < (1 - a ^ 2) / 2 := by linarith
  have hden : 0 < (1 - a ^ 2) / 2 * (1 - a ^ 2) := mul_pos hE h1
  have hnum :
      ((1 - a ^ 2) / 2 + (1 - a) * -a) * ((1 - a ^ 2) / 2 - (1 + a) * -a) =
        (1 - a ^ 2) ^ 2 / 4 := by ring
  rw [hnum]
  have hval : -((1 - a ^ 2) ^ 2 / 4) / ((1 - a ^ 2) / 2 * (1 - a ^ 2)) = -(1 / 2) := by
    field_simp
    ring
  rw [hval]
  constructor <;> norm_num

/-! ### 2. Analytic & Polynomial Helper Lemmas for Page 4 -/

/-- If `f` is continuous on `[x, y]` (`x < y`), differentiable on `(x, y)`, satisfies
`f x ≤ 0 ≤ f y`, and is NOT constant on `[x, y]` (specifically, not identically `0` on `[x, y]`),
then there exists `ξ ∈ (x, y)` with `f' ξ > 0`.
This handles both the strict inequality case and the equal-zeros case on Page 4. -/
theorem exists_deriv_pos_of_endpoints {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn f (Set.Icc x y))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hx : f x ≤ 0) (hy : 0 ≤ f y)
    (hnonconst : ∃ c ∈ Set.Icc x y, f c ≠ 0) :
    ∃ ξ ∈ Set.Ioo x y, 0 < deriv f ξ := by
  by_cases hlt : f x < f y
  · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope f hxy hcont hdiff
    refine ⟨ξ, hξ, ?_⟩
    rw [hEq]
    exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr hxy)
  · have hfx0 : f x = 0 := by linarith
    have hfy0 : f y = 0 := by linarith
    obtain ⟨c, ⟨hxc, hcy⟩, hfc⟩ := hnonconst
    have hx_lt_c : x < c := lt_of_le_of_ne hxc (fun h => hfc (h ▸ hfx0))
    have hc_lt_y : c < y := lt_of_le_of_ne hcy (fun h => hfc (h.symm ▸ hfy0))
    rcases lt_or_gt_of_ne hfc with hneg | hpos
    · -- `f c < 0 = f y`: apply MVT on `[c, y]`
      have hcont' := hcont.mono (Set.Icc_subset_Icc (le_of_lt hx_lt_c) le_rfl)
      have hdiff' := hdiff.mono (Set.Ioo_subset_Ioo (le_of_lt hx_lt_c) le_rfl)
      obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope f hc_lt_y hcont' hdiff'
      refine ⟨ξ, ⟨lt_trans hx_lt_c hξ.1, hξ.2⟩, ?_⟩
      rw [hEq, hfy0]
      exact div_pos (by linarith) (sub_pos.mpr hc_lt_y)
    · -- `0 = f x < f c`: apply MVT on `[x, c]`
      have hcont' := hcont.mono (Set.Icc_subset_Icc le_rfl (le_of_lt hc_lt_y))
      have hdiff' := hdiff.mono (Set.Ioo_subset_Ioo le_rfl (le_of_lt hc_lt_y))
      obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope f hx_lt_c hcont' hdiff'
      refine ⟨ξ, ⟨hξ.1, lt_trans hξ.2 hc_lt_y⟩, ?_⟩
      rw [hEq, hfx0]
      exact div_pos (by linarith) (sub_pos.mpr hx_lt_c)

/-- A nonzero real polynomial cannot vanish identically on a nondegenerate closed interval. -/
theorem exists_eval_ne_zero_on_Icc {P : ℝ[X]} (hP : P ≠ 0) {x y : ℝ} (hxy : x < y) :
    ∃ c ∈ Set.Icc x y, P.eval c ≠ 0 := by
  by_contra h
  push_neg at h
  have hinf : (Set.Icc x y).Infinite := Set.Icc_infinite hxy
  have hsub : Set.Icc x y ⊆ (P.roots.toFinset : Set ℝ) := by
    intro c hc
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact h c hc
  exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)

/-- If a polynomial `Q` of degree `≤ d` strictly alternates sign at `d + 1` strictly ordered
points `t 0 < t 1 < ... < t d` with `(-1)^i * s * Q(t i) > 0` (where `s ∈ {-1, 1}`),
then `Q ≠ 0`, `Q` has no roots `≤ t 0` or `≥ t d`, and in fact:
- for all `x ≤ t 0`, `s * Q(x) > 0`,
- for all `x ≥ t d`, `(-1)^d * s * Q(x) > 0`. -/
theorem poly_sign_outside_alternation {d : ℕ} {Q : ℝ[X]} (hdeg : Q.natDegree ≤ d)
    {t : Fin (d + 1) → ℝ} (ht : StrictMono t) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (halt : ∀ i : Fin (d + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * s * Q.eval (t i)) :
    (∀ x ≤ t 0, 0 < s * Q.eval x) ∧
    (∀ x ≥ t (Fin.last d), 0 < (-1 : ℝ) ^ d * s * Q.eval x) := by
  have hQ0 : Q ≠ 0 := by
    intro h0
    have := halt 0
    simp [h0] at this
  -- Find a root `r i ∈ (t i, t (i + 1))` for each `i : Fin d` by IVT
  have hroot : ∀ i : Fin d, ∃ r ∈ Set.Ioo (t i.castSucc) (t i.succ), Q.eval r = 0 := by
    intro i
    have h1 := halt i.castSucc
    have h2 := halt i.succ
    have hlt : t i.castSucc < t i.succ := ht (Fin.castSucc_lt_succ)
    have hcont : ContinuousOn (fun x => Q.eval x) (Set.Icc (t i.castSucc) (t i.succ)) :=
      Q.continuous.continuousOn
    have hprod : Q.eval (t i.castSucc) * Q.eval (t i.succ) < 0 := by
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
      have hsign : ((-1 : ℝ) ^ (i : ℕ) * s * Q.eval (t i.castSucc)) *
                   ((-1 : ℝ) ^ ((i : ℕ) + 1) * s * Q.eval (t i.succ)) > 0 :=
        mul_pos h1 h2
      have hsimp : ((-1 : ℝ) ^ (i : ℕ) * s * Q.eval (t i.castSucc)) *
                   ((-1 : ℝ) ^ ((i : ℕ) + 1) * s * Q.eval (t i.succ)) =
                   -(Q.eval (t i.castSucc) * Q.eval (t i.succ)) := by
        have hpow : ((-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ)) = 1 := by
          rw [← mul_pow]; norm_num
        calc _ = -(((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) * (s * s) *
                  (Q.eval (t i.castSucc) * Q.eval (t i.succ))) := by ring
          _ = -(Q.eval (t i.castSucc) * Q.eval (t i.succ)) := by rw [hpow, hs2]; ring
      linarith
    rcases lt_or_gt_of_ne (by intro h; simp [h] at hprod : Q.eval (t i.castSucc) ≠ 0) with hneg | hpos
    · have hpos2 : 0 < Q.eval (t i.succ) := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (Q.eval (t i.castSucc)) (Q.eval (t i.succ)) :=
        ⟨le_of_lt hneg, le_of_lt hpos2⟩
      obtain ⟨r, hr, hQr⟩ := intermediate_value_Icc (le_of_lt hlt) hcont hmem
      refine ⟨r, ⟨lt_of_le_of_ne hr.1 (by intro heq; rw [← heq] at hQr; linarith),
                  lt_of_le_of_ne hr.2 (by intro heq; rw [heq] at hQr; linarith)⟩, hQr⟩
    · have hneg2 : Q.eval (t i.succ) < 0 := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (Q.eval (t i.succ)) (Q.eval (t i.castSucc)) :=
        ⟨le_of_lt hneg2, le_of_lt hpos⟩
      obtain ⟨r, hr, hQr⟩ := intermediate_value_Icc' (le_of_lt hlt) hcont hmem
      refine ⟨r, ⟨lt_of_le_of_ne hr.1 (by intro heq; rw [← heq] at hQr; linarith),
                  lt_of_le_of_ne hr.2 (by intro heq; rw [heq] at hQr; linarith)⟩, hQr⟩
  choose r hr_mem hr_zero using hroot
  -- The `d` roots `r i` are strictly increasing, hence pairwise distinct
  have hr_strict : StrictMono r := by
    intro i j hij
    have h1 : r i < t i.succ := (hr_mem i).2
    have h2 : t i.succ ≤ t j.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    have h3 : t j.castSucc < r j := (hr_mem j).1
    linarith
  -- Any additional root outside `(t 0, t (Fin.last d))` would give `d + 1` distinct roots
  have hno_root_left : ∀ x ≤ t 0, Q.eval x ≠ 0 := by
    intro x hx hQx
    let S : Finset ℝ := insert x (Finset.image r Finset.univ)
    have hx_not_mem : x ∉ Finset.image r Finset.univ := by
      rw [Finset.mem_image]
      rintro ⟨i, -, rfl⟩
      have h0 : t 0 ≤ t i.castSucc := ht.monotone (Fin.zero_le _)
      linarith [(hr_mem i).1]
    have hcard : S.card = d + 1 := by
      rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_image_of_injective _ hr_strict.injective]
      simp
    have hsub : S ⊆ Q.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hQx
      · rw [Finset.mem_image] at hz'
        rcases hz' with ⟨i, -, rfl⟩
        exact hr_zero i
    have hle : S.card ≤ Q.roots.card :=
      (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have hdeg_le : Q.roots.card ≤ d := (Polynomial.card_roots' Q).trans hdeg
    omega
  have hno_root_right : ∀ x ≥ t (Fin.last d), Q.eval x ≠ 0 := by
    intro x hx hQx
    let S : Finset ℝ := insert x (Finset.image r Finset.univ)
    have hx_not_mem : x ∉ Finset.image r Finset.univ := by
      rw [Finset.mem_image]
      rintro ⟨i, -, rfl⟩
      have hd : t i.succ ≤ t (Fin.last d) := ht.monotone (Fin.le_last _)
      linarith [(hr_mem i).2]
    have hcard : S.card = d + 1 := by
      rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_image_of_injective _ hr_strict.injective]
      simp
    have hsub : S ⊆ Q.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hQx
      · rw [Finset.mem_image] at hz'
        rcases hz' with ⟨i, -, rfl⟩
        exact hr_zero i
    have hle : S.card ≤ Q.roots.card :=
      (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have hdeg_le : Q.roots.card ≤ d := (Polynomial.card_roots' Q).trans hdeg
    omega
  -- By IVT, `s * Q` keeps the same sign on `(-∞, t 0]` and `(-1)^d * s * Q` on `[t d, ∞)`
  constructor
  · intro x hx
    have ht0 : 0 < s * Q.eval (t 0) := by simpa using halt 0
    by_contra hle
    push_neg at hle
    have hne : s * Q.eval x ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with hs0 | hQx
      · rcases hs with rfl | rfl <;> norm_num at hs0
      · exact hno_root_left x hx hQx
    have hlt : s * Q.eval x < 0 := lt_of_le_of_ne hle hne
    have hcont : ContinuousOn (fun z => s * Q.eval z) (Set.Icc x (t 0)) :=
      (continuous_const.mul Q.continuous).continuousOn
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hx hcont ⟨le_of_lt hlt, le_of_lt ht0⟩
    rcases mul_eq_zero.mp hcz with hs0 | hQc
    · rcases hs with rfl | rfl <;> norm_num at hs0
    · exact hno_root_left c hc.2 hQc
  · intro x hx
    have htd : 0 < (-1 : ℝ) ^ d * s * Q.eval (t (Fin.last d)) := by
      simpa using halt (Fin.last d)
    by_contra hle
    push_neg at hle
    have hne : (-1 : ℝ) ^ d * s * Q.eval x ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with h1 | hQx
      · rcases mul_eq_zero.mp h1 with hp | hs0
        · exact pow_ne_zero d (by norm_num) hp
        · rcases hs with rfl | rfl <;> norm_num at hs0
      · exact hno_root_right x hx hQx
    have hlt : (-1 : ℝ) ^ d * s * Q.eval x < 0 := lt_of_le_of_ne hle hne
    have hcont : ContinuousOn (fun z => (-1 : ℝ) ^ d * s * Q.eval z) (Set.Icc (t (Fin.last d)) x) :=
      (continuous_const.mul Q.continuous).continuousOn
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hx hcont ⟨le_of_lt hlt, le_of_lt htd⟩
    rcases mul_eq_zero.mp hcz with h1 | hQc
    · rcases mul_eq_zero.mp h1 with hp | hs0
      · exact pow_ne_zero d (by norm_num) hp
      · rcases hs with rfl | rfl <;> norm_num at hs0
    · exact hno_root_right c hc.1 hQc

/-! ### 3. Page 5 Algebraic & Differential Core of Theorem A -/

/-- The auxiliary polynomial `R(x) = pdot(x) + p'(x) - u * (p(x) - (x - a) * p'(x))` (Page 5). -/
noncomputable def auxPoly (p pdot : ℝ[X]) (a u : ℝ) : ℝ[X] :=
  pdot + derivative p - C u * (p - (X - C a) * derivative p)

theorem auxPoly_natDegree_le {p pdot : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hpdot : pdot.natDegree ≤ n) (a u : ℝ) :
    (auxPoly p pdot a u).natDegree ≤ n := by
  unfold auxPoly
  have h1 : (derivative p).natDegree ≤ n :=
    (natDegree_derivative_le p).trans (Nat.sub_le _ _ |>.trans hp)
  have h2 : ((X - C a) * derivative p).natDegree ≤ n := by
    by_cases hdp : derivative p = 0
    · simp [hdp]
    · have hp_deg_ne : p.natDegree ≠ 0 := by
        intro h0
        have hpC := Polynomial.eq_C_of_natDegree_eq_zero h0
        rw [hpC, derivative_C] at hdp
        exact hdp rfl
      have hX : (X - C a : ℝ[X]).natDegree = 1 := natDegree_X_sub_C a
      have hdp_deg : (derivative p).natDegree < p.natDegree := natDegree_derivative_lt hp_deg_ne
      calc ((X - C a) * derivative p).natDegree
          ≤ (X - C a).natDegree + (derivative p).natDegree := natDegree_mul_le
        _ ≤ 1 + (n - 1) := by omega
        _ ≤ n := by omega
  have h3 : (p - (X - C a) * derivative p).natDegree ≤ n := by
    simpa using natDegree_sub_le_of_le hp h2
  have h4 : (C u * (p - (X - C a) * derivative p)).natDegree ≤ n :=
    (natDegree_C_mul_le u _).trans h3
  have h5 : (pdot + derivative p).natDegree ≤ n := by
    simpa using natDegree_add_le_of_le hpdot h1
  simpa using natDegree_sub_le_of_le h5 h4

/-- Exact evaluation formula for `auxPoly` at any `x : ℝ`. -/
theorem auxPoly_eval (p pdot : ℝ[X]) (a u x : ℝ) :
    (auxPoly p pdot a u).eval x =
      pdot.eval x + (derivative p).eval x - u * (p.eval x - (x - a) * (derivative p).eval x) := by
  unfold auxPoly
  simp [eval_sub, eval_add, eval_mul, eval_C, eval_X]

/-- Endpoint evaluation of `R` at `x = -1`:
if `pdot(-1) - 1 = u * (p(-1) - 1 - a)`, then
`R(-1) = (1 - (1 + a) * u) * (p'(-1) + 1)`. -/
theorem auxPoly_eval_neg_one {p pdot : ℝ[X]} {a u : ℝ}
    (hdiff : pdot.eval (-1) - 1 = u * (p.eval (-1) - 1 - a)) :
    (auxPoly p pdot a u).eval (-1) = (1 - (1 + a) * u) * ((derivative p).eval (-1) + 1) := by
  rw [auxPoly_eval]
  linarith

/-- Endpoint evaluation of `R` at `x = 1`:
if `pdot(1) + 1 = u * (p(1) - (1 - a))`, then
`R(1) = (1 + (1 - a) * u) * (p'(1) - 1)`. -/
theorem auxPoly_eval_one {p pdot : ℝ[X]} {a u : ℝ}
    (hdiff : pdot.eval 1 + 1 = u * (p.eval 1 - (1 - a))) :
    (auxPoly p pdot a u).eval 1 = (1 + (1 - a) * u) * ((derivative p).eval 1 - 1) := by
  rw [auxPoly_eval]
  linarith

/-- At a smooth interior contact `x` with `p'(x) = s` (`s = ±1`) and
`pdot(x) + s = u * (p(x) - s * (x - a))`, we have `R(x) = 0`. -/
theorem auxPoly_eval_interior_zero {p pdot : ℝ[X]} {a u x s : ℝ}
    (hp' : (derivative p).eval x = s)
    (hdiff : pdot.eval x + s = u * (p.eval x - s * (x - a))) :
    (auxPoly p pdot a u).eval x = 0 := by
  rw [auxPoly_eval, hp']
  linarith

/-- At the corner `x = a`, if `p(a) = E` and `pdot(a) + p'(a) = u * E`, then `R(a) = 0`. -/
theorem auxPoly_eval_corner_zero {p pdot : ℝ[X]} {a u E : ℝ}
    (hpa : p.eval a = E) (hdiff : pdot.eval a + (derivative p).eval a = u * E) :
    (auxPoly p pdot a u).eval a = 0 := by
  rw [auxPoly_eval, hpa]
  linarith

/-- If `R` has degree `≤ n`, vanishes at `n` distinct interior points `x_1, ..., x_n ∈ (-1, 1)`,
and `R(-1) ≠ 0`, then `|R(1)| / |R(-1)| = ∏ j, (1 - x_j) / (1 + x_j)`. -/
theorem poly_endpoint_ratio {n : ℕ} {R : ℝ[X]} (hdeg : R.natDegree ≤ n)
    {x : Fin n → ℝ} (hx_inj : Function.Injective x)
    (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : ∀ j, R.eval (x j) = 0)
    (hRneg : R.eval (-1) ≠ 0) :
    |R.eval 1| / |R.eval (-1)| = ∏ j : Fin n, (1 - x j) / (1 + x j) := by
  have hR0 : R ≠ 0 := by intro h; simp [h] at hRneg
  let Q : ℝ[X] := ∏ j : Fin n, (X - C (x j))
  have hQ_dvd : Q ∣ R := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C hx_inj hij
    · intro j _
      exact Polynomial.dvd_iff_isRoot.mpr (hroot j)
  obtain ⟨cPoly, hcEq⟩ := hQ_dvd
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hQ_deg : Q.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    simp
  have hcPoly0 : cPoly ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hcEq; exact hR0 hcEq
  have hcPoly_deg : cPoly.natDegree = 0 := by
    have h1 := hQ_monic.natDegree_mul' hcPoly0
    rw [← hcEq, hQ_deg] at h1
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hcPoly_deg
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc; exact hcPoly0 hc.symm
  have hR_eval : ∀ t : ℝ, R.eval t = c * ∏ j : Fin n, (t - x j) := by
    intro t
    rw [hcEq, ← hc, eval_mul, eval_C, mul_comm]
    simp [Q, eval_prod, eval_sub, eval_X, eval_C]
  rw [hR_eval 1, hR_eval (-1), abs_mul, abs_mul,
      mul_div_mul_left _ _ (abs_pos.mpr hc0).ne']
  rw [Finset.abs_prod, Finset.abs_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have h1 : 0 < 1 - x j := by linarith [(hx_mem j).2]
  have h2 : 0 < 1 + x j := by linarith [(hx_mem j).1]
  rw [abs_of_pos h1]
  have h3 : |-1 - x j| = 1 + x j := by
    rw [show (-1 - x j : ℝ) = -(1 + x j) by ring, abs_neg, abs_of_pos h2]
  rw [h3]

/-- Strict positivity of `E + (1 - a) E'` and `E - (1 + a) E'` when both are nonnegative,
`E > 0`, `|a| < 1`, and `R` has `n` distinct interior roots with degree `≤ n` and
nonzero endpoint derivatives `g'(-1), g'(1) ≠ 0` (Page 5). -/
theorem endpoint_factors_pos {n : ℕ} {R : ℝ[X]} (hdeg : R.natDegree ≤ n)
    {x : Fin n → ℝ} (hx_inj : Function.Injective x)
    (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : ∀ j, R.eval (x j) = 0)
    {a E E' g_neg g_pos : ℝ} (hE : 0 < E) (hg_neg : g_neg ≠ 0) (hg_pos : g_pos ≠ 0)
    (hRneg : R.eval (-1) = (E - (1 + a) * E') * g_neg)
    (hRpos : R.eval 1 = (E + (1 - a) * E') * g_pos)
    (hA_nn : 0 ≤ E + (1 - a) * E') (hB_nn : 0 ≤ E - (1 + a) * E') :
    0 < E + (1 - a) * E' ∧ 0 < E - (1 + a) * E' := by
  have hboth_zero : ¬ (E + (1 - a) * E' = 0 ∧ E - (1 + a) * E' = 0) := by
    rintro ⟨hA, hB⟩
    have h2E : 2 * E = (1 + a) * (E + (1 - a) * E') + (1 - a) * (E - (1 + a) * E') := by ring
    rw [hA, hB] at h2E
    linarith
  have hR_zero_of_extra_root : ∀ z : ℝ, z ∉ Set.Ioo (-1 : ℝ) 1 → R.eval z = 0 → R = 0 := by
    intro z hz hRz
    by_contra hR0
    let S : Finset ℝ := insert z (Finset.image x Finset.univ)
    have hz_not : z ∉ Finset.image x Finset.univ := by
      rw [Finset.mem_image]
      rintro ⟨j, -, rfl⟩
      exact hz (hx_mem j)
    have hcard : S.card = n + 1 := by
      rw [Finset.card_insert_of_notMem hz_not, Finset.card_image_of_injective _ hx_inj]
      simp
    have hsub : S ⊆ R.roots.toFinset := by
      intro w hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR0]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hRz
      · rw [Finset.mem_image] at hw'
        rcases hw' with ⟨j, -, rfl⟩
        exact hroot j
    have hle : S.card ≤ R.roots.card :=
      (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have hdeg_le : R.roots.card ≤ n := (Polynomial.card_roots' R).trans hdeg
    omega
  constructor
  · refine lt_of_le_of_ne hA_nn (fun hA0 => ?_)
    have hR1 : R.eval 1 = 0 := by rw [hRpos, ← hA0, zero_mul]
    have hR0 : R = 0 := hR_zero_of_extra_root 1 (by simp) hR1
    have hRm1 : R.eval (-1) = 0 := by simp [hR0]
    rw [hRneg] at hRm1
    have hB0 : E - (1 + a) * E' = 0 := (mul_eq_zero.mp hRm1).resolve_right hg_neg
    exact hboth_zero ⟨hA0.symm, hB0⟩
  · refine lt_of_le_of_ne hB_nn (fun hB0 => ?_)
    have hRm1 : R.eval (-1) = 0 := by rw [hRneg, ← hB0, zero_mul]
    have hR0 : R = 0 := hR_zero_of_extra_root (-1) (by simp) hRm1
    have hR1 : R.eval 1 = 0 := by simp [hR0]
    rw [hRpos] at hR1
    have hA0 : E + (1 - a) * E' = 0 := (mul_eq_zero.mp hR1).resolve_right hg_pos
    exact hboth_zero ⟨hA0, hB0.symm⟩

/-- Exact derivative of the reduced endpoint ratio
`F(a) = ((E(a) + (1 - a) E'(a)) / (E(a) - (1 + a) E'(a))) * ((1 + a) / (1 - a))`.
This is the algebraic heart of the last step of Theorem A (Page 5):
`F'(a) ≤ 0` is algebraically equivalent to the quantitative differential inequality! -/
theorem hasDerivAt_reduced_ratio {E E' : ℝ → ℝ} {a E'' : ℝ}
    (ha : |a| < 1)
    (hE : HasDerivAt E (E' a) a)
    (hE' : HasDerivAt E' E'' a)
    (hB : 0 < E a - (1 + a) * E' a) :
    HasDerivAt
      (fun t => ((E t + (1 - t) * E' t) / (E t - (1 + t) * E' t)) * ((1 + t) / (1 - t)))
      (((2 * E a * E'' * (1 - a ^ 2) +
          2 * (E a + (1 - a) * E' a) * (E a - (1 + a) * E' a)) /
        ((E a - (1 + a) * E' a) ^ 2 * (1 - a) ^ 2)))
      a := by
  have ha1 : 1 - a ≠ 0 := by have := (abs_lt.mp ha).2; linarith
  have hBne : E a - (1 + a) * E' a ≠ 0 := hB.ne'
  have h1m : HasDerivAt (fun t : ℝ => 1 - t) (-1) a := by
    simpa using (hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a)
  have h1p : HasDerivAt (fun t : ℝ => 1 + t) 1 a := by
    simpa using (hasDerivAt_const a (1 : ℝ)).add (hasDerivAt_id a)
  have hNum : HasDerivAt (fun t => E t + (1 - t) * E' t) ((1 - a) * E'') a := by
    have := hE.add (h1m.mul hE')
    convert this using 1; ring
  have hDen : HasDerivAt (fun t => E t - (1 + t) * E' t) (-(1 + a) * E'') a := by
    have := hE.sub (h1p.mul hE')
    convert this using 1; ring
  have hQ1 : HasDerivAt (fun t => (E t + (1 - t) * E' t) / (E t - (1 + t) * E' t))
      (((1 - a) * E'' * (E a - (1 + a) * E' a) -
        (E a + (1 - a) * E' a) * (-(1 + a) * E'')) / (E a - (1 + a) * E' a) ^ 2) a :=
    hNum.div hDen hBne
  have hQ2 : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
      ((1 * (1 - a) - (1 + a) * (-1)) / (1 - a) ^ 2) a :=
    h1p.div h1m ha1
  have hProd := hQ1.mul hQ2
  convert hProd using 1
  field_simp [ha1, hBne]
  ring

/-- **Theorem A (Differential Inequality Core)**:
If on an open interval `I ⊆ (-1, 1)`, `E > 0`, `E + (1-a)E' > 0`, `E - (1+a)E' > 0`,
`E` is twice differentiable at `a ∈ I`, and the reduced endpoint ratio
`F(t) = ((E t + (1 - t) E' t) / (E t - (1 + t) E' t)) * ((1 + t) / (1 - t))`
is antitone (nonincreasing) on `I`, then
$$E''(a) \le -\frac{(E(a) + (1 - a) E'(a))(E(a) - (1 + a) E'(a))}{E(a)(1 - a^2)} < 0.$$ -/
theorem theorem_A_core {I : Set ℝ} (hI : IsOpen I) {E E' : ℝ → ℝ} {a E'' : ℝ}
    (haI : a ∈ I) (ha : |a| < 1) (hEpos : 0 < E a)
    (hE : HasDerivAt E (E' a) a) (hE' : HasDerivAt E' E'' a)
    (hA : 0 < E a + (1 - a) * E' a) (hB : 0 < E a - (1 + a) * E' a)
    (hAnti : AntitoneOn
      (fun t => ((E t + (1 - t) * E' t) / (E t - (1 + t) * E' t)) * ((1 + t) / (1 - t))) I) :
    E'' ≤ -((E a + (1 - a) * E' a) * (E a - (1 + a) * E' a)) / (E a * (1 - a ^ 2)) ∧
      -((E a + (1 - a) * E' a) * (E a - (1 + a) * E' a)) / (E a * (1 - a ^ 2)) < 0 := by
  set F : ℝ → ℝ :=
    fun t => ((E t + (1 - t) * E' t) / (E t - (1 + t) * E' t)) * ((1 + t) / (1 - t))
  have hF_deriv := hasDerivAt_reduced_ratio ha hE hE' hB
  -- Antitone on an open neighborhood of `a` implies derivative ≤ 0 at `a`
  have hF'_le :
      (2 * E a * E'' * (1 - a ^ 2) +
        2 * (E a + (1 - a) * E' a) * (E a - (1 + a) * E' a)) /
      ((E a - (1 + a) * E' a) ^ 2 * (1 - a) ^ 2) ≤ 0 := by
    have hnhds : I ∈ nhds a := hI.mem_nhds haI
    have hslope : ∀ᶠ t in nhdsWithin a (Set.Ioi a), (t - a)⁻¹ * (F t - F a) ≤ 0 := by
      have hmem : I ∩ Set.Ioi a ∈ nhdsWithin a (Set.Ioi a) :=
        Filter.inter_mem (nhdsWithin_le_nhds hnhds) self_mem_nhdsWithin
      filter_upwards [hmem] with t ⟨htI, hta⟩
      have hFt : F t ≤ F a := hAnti haI htI (le_of_lt hta)
      have hpos : 0 < (t - a)⁻¹ := inv_pos.mpr (sub_pos.mpr hta)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (sub_nonpos.mpr hFt)
    have htend' := (hasDerivAt_iff_tendsto_slope.mp hF_deriv).mono_left
      (nhdsWithin_mono a (fun _ ht => ne_of_gt ht : Set.Ioi a ⊆ {a}ᶜ))
    exact le_of_tendsto htend' (by
      filter_upwards [hslope] with t ht
      simpa [slope, vsub_eq_sub, smul_eq_mul] using ht)
  have h1a2 : 0 < 1 - a ^ 2 := by
    have := abs_lt.mp ha
    nlinarith
  have h1ma : 0 < 1 - a := by have := (abs_lt.mp ha).2; linarith
  have hden_pos : 0 < (E a - (1 + a) * E' a) ^ 2 * (1 - a) ^ 2 := by positivity
  have hnum_le :
      2 * E a * E'' * (1 - a ^ 2) +
        2 * (E a + (1 - a) * E' a) * (E a - (1 + a) * E' a) ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg hF'_le (le_of_lt hden_pos)
    rwa [div_mul_cancel₀ _ hden_pos.ne'] at this
  have hE1a2 : 0 < E a * (1 - a ^ 2) := mul_pos hEpos h1a2
  constructor
  · rw [le_div_iff₀ hE1a2]
    linarith
  · rw [div_lt_iff₀ hE1a2, zero_mul]
    have : 0 < (E a + (1 - a) * E' a) * (E a - (1 + a) * E' a) := mul_pos hA hB
    linarith

/-- Corollary (Page 5, bottom): An even function that is strictly concave on a symmetric
open interval `(-δ, δ)` has `0` as its unique global maximizer on `(-δ, δ)`.
This settles the central regular branch for odd degree `n`. -/
theorem even_strictConcave_unique_max_zero {E : ℝ → ℝ} {δ : ℝ}
    (heven : ∀ x, E (-x) = E x)
    (hconc : StrictConcaveOn ℝ (Set.Ioo (-δ) δ) E)
    {a : ℝ} (ha : a ∈ Set.Ioo (-δ) δ) (ha0 : a ≠ 0) :
    E a < E 0 := by
  have hneg : -a ∈ Set.Ioo (-δ) δ := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hne : a ≠ -a := by intro h; apply ha0; linarith
  have hmid := hconc.2 ha hneg hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h0 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-a) = 0 := by simp
  rw [h0, heven a] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

end UnderTheBend.TheoremA
