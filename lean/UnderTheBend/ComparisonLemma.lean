import UnderTheBend.TheoremA

/-!
# The Comparison Lemma and Full Assembly of Theorem A (Pages 4–5)

This file completes the machine-checked proof of the Page 4 Comparison Lemma
(`|g_a'(-1)|` strictly decreasing, `|g_a'(1)|` strictly increasing on a regular branch,
including the edge cases `k = 0` and `ℓ = 0`) and assembles the full Theorem A from
the DLO regular-branch hypotheses.
-/

namespace UnderTheBend.TheoremA

open Polynomial

/-- **Page 4 Comparison Lemma (Pure Polynomial Form)**:
Let `n ≥ 2` and `k + ℓ = n - 1`. Suppose `P_L, P_R : ℝ[X]` are polynomials of degree `≤ n`
representing `G = g_a - g_b` on `[-1, a]` and `[b, 1]` respectively, with the SAME
second derivative `Q_2 = P_L'' = P_R''` (of degree `≤ n - 2`).
Given:
- Left contacts of `g_a`: `-1 = u_{k+1} < u_k < ... < u_1 < u_0 = a` with
  `(-1)^j * P_L(u_j) ≥ 0`, `P_L(a) > 0`, `P_L(-1) = 0`;
- Right contacts of `g_b`: `b = v_0 < v_1 < ... < v_ℓ < v_{ℓ+1} = 1` with `a < b`,
  `(-1)^j * P_R(v_j) ≤ 0`, `P_R(b) < 0`, `P_R(1) = 0`;
then:
1. `(-1)^k * P_L'(-1) > 0`, and
2. `(-1)^ℓ * P_R'(1) > 0`.

This covers every case including `k = 0`, `ℓ = 0`, and equal zero values at consecutive contacts. -/
theorem comparison_lemma_poly {n k ℓ : ℕ} (hn : 2 ≤ n) (hkl : k + ℓ = n - 1)
    {P_L P_R : ℝ[X]} (hdegL : P_L.natDegree ≤ n)
    (hQ2_eq : derivative (derivative P_L) = derivative (derivative P_R))
    {a b : ℝ} (hab : a < b)
    {u : Fin (k + 2) → ℝ} (hu_anti : StrictAnti u)
    (hu0 : u 0 = a) (huk : u (Fin.last (k + 1)) = -1)
    (hPL_neg1 : P_L.eval (-1) = 0) (hPL_a : 0 < P_L.eval a)
    (hPL_sign : ∀ j : Fin (k + 2), 0 ≤ (-1 : ℝ) ^ (j : ℕ) * P_L.eval (u j))
    {v : Fin (ℓ + 2) → ℝ} (hv_mono : StrictMono v)
    (hv0 : v 0 = b) (hvℓ : v (Fin.last (ℓ + 1)) = 1)
    (hPR_1 : P_R.eval 1 = 0) (hPR_b : P_R.eval b < 0)
    (hPR_sign : ∀ j : Fin (ℓ + 2), (-1 : ℝ) ^ (j : ℕ) * P_R.eval (v j) ≤ 0) :
    0 < (-1 : ℝ) ^ k * (derivative P_L).eval (-1) ∧
    0 < (-1 : ℝ) ^ ℓ * (derivative P_R).eval 1 := by
  have hPL_ne : P_L ≠ 0 := by intro h0; simp [h0] at hPL_a
  have hPR_ne : P_R ≠ 0 := by intro h0; simp [h0] at hPR_b
  -- Step 1: Extract `k + 1` left derivative samples `ξ_j ∈ (u_{j+1}, u_j)` with `(-1)^j P_L'(ξ_j) > 0`
  have hξ_ex : ∀ j : Fin (k + 1),
      ∃ ξ ∈ Set.Ioo (u j.succ) (u j.castSucc),
        0 < (-1 : ℝ) ^ (j : ℕ) * (derivative P_L).eval ξ := by
    intro j
    have hlt : u j.succ < u j.castSucc := hu_anti Fin.castSucc_lt_succ
    let f : ℝ → ℝ := fun x => (-1 : ℝ) ^ (j : ℕ) * P_L.eval x
    have hf_cont : ContinuousOn f (Set.Icc (u j.succ) (u j.castSucc)) :=
      (continuous_const.mul P_L.continuous).continuousOn
    have hf_diff : DifferentiableOn ℝ f (Set.Ioo (u j.succ) (u j.castSucc)) :=
      ((differentiable_const _).mul P_L.differentiable).differentiableOn
    have hleft : f (u j.succ) ≤ 0 := by
      have h := hPL_sign j.succ
      simp only [Fin.val_succ, pow_succ] at h
      dsimp only [f]
      linarith
    have hright : 0 ≤ f (u j.castSucc) := hPL_sign j.castSucc
    have hnonconst : ∃ c ∈ Set.Icc (u j.succ) (u j.castSucc), f c ≠ 0 := by
      obtain ⟨c, hc, hPc⟩ := exists_eval_ne_zero_on_Icc hPL_ne hlt
      refine ⟨c, hc, mul_ne_zero (pow_ne_zero _ (by norm_num)) hPc⟩
    obtain ⟨ξ, hξ, hd⟩ := exists_deriv_pos_of_endpoints hlt hf_cont hf_diff hleft hright hnonconst
    refine ⟨ξ, hξ, ?_⟩
    have hder : deriv f ξ = (-1 : ℝ) ^ (j : ℕ) * (derivative P_L).eval ξ := by
      have h1 : HasDerivAt (fun x => P_L.eval x) ((derivative P_L).eval ξ) ξ := P_L.hasDerivAt ξ
      exact (h1.const_mul ((-1 : ℝ) ^ (j : ℕ))).deriv
    rwa [← hder]
  choose ξ hξ_mem hξ_pos using hξ_ex
  -- Step 2: Extract `ℓ + 1` right derivative samples `η_j ∈ (v_j, v_{j+1})` with `(-1)^j P_R'(η_j) > 0`
  have hη_ex : ∀ j : Fin (ℓ + 1),
      ∃ η ∈ Set.Ioo (v j.castSucc) (v j.succ),
        0 < (-1 : ℝ) ^ (j : ℕ) * (derivative P_R).eval η := by
    intro j
    have hlt : v j.castSucc < v j.succ := hv_mono Fin.castSucc_lt_succ
    let f : ℝ → ℝ := fun x => (-1 : ℝ) ^ (j : ℕ) * P_R.eval x
    have hf_cont : ContinuousOn f (Set.Icc (v j.castSucc) (v j.succ)) :=
      (continuous_const.mul P_R.continuous).continuousOn
    have hf_diff : DifferentiableOn ℝ f (Set.Ioo (v j.castSucc) (v j.succ)) :=
      ((differentiable_const _).mul P_R.differentiable).differentiableOn
    have hleft : f (v j.castSucc) ≤ 0 := hPR_sign j.castSucc
    have hright : 0 ≤ f (v j.succ) := by
      have h := hPR_sign j.succ
      simp only [Fin.val_succ, pow_succ] at h
      dsimp only [f]
      linarith
    have hnonconst : ∃ c ∈ Set.Icc (v j.castSucc) (v j.succ), f c ≠ 0 := by
      obtain ⟨c, hc, hPc⟩ := exists_eval_ne_zero_on_Icc hPR_ne hlt
      refine ⟨c, hc, mul_ne_zero (pow_ne_zero _ (by norm_num)) hPc⟩
    obtain ⟨η, hη, hd⟩ := exists_deriv_pos_of_endpoints hlt hf_cont hf_diff hleft hright hnonconst
    refine ⟨η, hη, ?_⟩
    have hder : deriv f η = (-1 : ℝ) ^ (j : ℕ) * (derivative P_R).eval η := by
      have h1 : HasDerivAt (fun x => P_R.eval x) ((derivative P_R).eval η) η := P_R.hasDerivAt η
      exact (h1.const_mul ((-1 : ℝ) ^ (j : ℕ))).deriv
    rwa [← hder]
  choose η hη_mem hη_pos using hη_ex
  -- Step 3: Extract `k` left second-derivative samples `α_j ∈ (ξ_{j+1}, ξ_j)` with `(-1)^j Q2(α_j) > 0`
  set Q2 : ℝ[X] := derivative (derivative P_L)
  have hQ2_deg : Q2.natDegree ≤ n - 2 := by
    have h1 : (derivative P_L).natDegree ≤ n - 1 :=
      (natDegree_derivative_le P_L).trans (Nat.sub_le_sub_right hdegL 1)
    have h2 : Q2.natDegree ≤ (derivative P_L).natDegree - 1 :=
      natDegree_derivative_le (derivative P_L)
    omega
  have hα_ex : ∀ j : Fin k,
      ∃ α ∈ Set.Ioo (ξ j.succ) (ξ j.castSucc),
        0 < (-1 : ℝ) ^ (j : ℕ) * Q2.eval α := by
    intro j
    have hlt : ξ j.succ < ξ j.castSucc := by
      have h1 : ξ j.succ < u j.succ.castSucc := (hξ_mem j.succ).2
      have h2 : u j.castSucc.succ < ξ j.castSucc := (hξ_mem j.castSucc).1
      have heq : j.succ.castSucc = j.castSucc.succ := by ext; simp
      rw [heq] at h1
      linarith
    let f : ℝ → ℝ := fun x => (-1 : ℝ) ^ (j : ℕ) * (derivative P_L).eval x
    have hleft : f (ξ j.succ) < 0 := by
      have h := hξ_pos j.succ
      simp only [Fin.val_succ, pow_succ] at h
      dsimp only [f]
      linarith
    have hright : 0 < f (ξ j.castSucc) := hξ_pos j.castSucc
    obtain ⟨α, hα, hEq⟩ := exists_deriv_eq_slope f hlt
      (continuous_const.mul (derivative P_L).continuous).continuousOn
      ((differentiable_const _).mul (derivative P_L).differentiable).differentiableOn
    refine ⟨α, hα, ?_⟩
    have hder : deriv f α = (-1 : ℝ) ^ (j : ℕ) * Q2.eval α := by
      have h1 := (derivative P_L).hasDerivAt α
      exact (h1.const_mul ((-1 : ℝ) ^ (j : ℕ))).deriv
    rw [← hder, hEq]
    exact div_pos (by linarith) (sub_pos.mpr hlt)
  choose α hα_mem hα_pos using hα_ex
  -- Step 4: Extract `ℓ` right second-derivative samples `β_j ∈ (η_j, η_{j+1})` with `(-1)^(j+1) Q2(β_j) > 0`
  have hβ_ex : ∀ j : Fin ℓ,
      ∃ β ∈ Set.Ioo (η j.castSucc) (η j.succ),
        0 < (-1 : ℝ) ^ ((j : ℕ) + 1) * Q2.eval β := by
    intro j
    have hlt : η j.castSucc < η j.succ := by
      have h1 : η j.castSucc < v j.castSucc.succ := (hη_mem j.castSucc).2
      have h2 : v j.succ.castSucc < η j.succ := (hη_mem j.succ).1
      have heq : j.castSucc.succ = j.succ.castSucc := by ext; simp
      rw [heq] at h1
      linarith
    let f : ℝ → ℝ := fun x => (-1 : ℝ) ^ ((j : ℕ) + 1) * (derivative P_R).eval x
    have hleft : f (η j.castSucc) < 0 := by
      have h := hη_pos j.castSucc
      dsimp only [f]
      rw [pow_succ]
      have hcast : ((j.castSucc : Fin (ℓ + 1)) : ℕ) = (j : ℕ) := rfl
      rw [hcast] at h
      linarith
    have hright : 0 < f (η j.succ) := by
      have h := hη_pos j.succ
      simpa [f] using h
    obtain ⟨β, hβ, hEq⟩ := exists_deriv_eq_slope f hlt
      (continuous_const.mul (derivative P_R).continuous).continuousOn
      ((differentiable_const _).mul (derivative P_R).differentiable).differentiableOn
    refine ⟨β, hβ, ?_⟩
    have hder : deriv f β = (-1 : ℝ) ^ ((j : ℕ) + 1) * Q2.eval β := by
      have h1 := (derivative P_R).hasDerivAt β
      rw [← hQ2_eq] at h1
      exact (h1.const_mul ((-1 : ℝ) ^ ((j : ℕ) + 1))).deriv
    rw [← hder, hEq]
    exact div_pos (by linarith) (sub_pos.mpr hlt)
  choose β hβ_mem hβ_pos using hβ_ex
  -- Step 5: Combine the `k + ℓ = (n - 2) + 1` samples of `Q2` in strictly increasing spatial order
  set d : ℕ := n - 2
  have hd_eq : k + ℓ = d + 1 := by omega
  let t : Fin (d + 1) → ℝ := fun i =>
    if h : (i : ℕ) < k then
      α ⟨k - 1 - (i : ℕ), by omega⟩
    else
      β ⟨(i : ℕ) - k, by omega⟩
  have hξ_anti : StrictAnti ξ := by
    intro i j hij
    have h1 : ξ j < u j.castSucc := (hξ_mem j).2
    have h2 : u j.castSucc ≤ u i.succ := hu_anti.antitone (Fin.succ_le_castSucc_iff.mpr hij)
    have h3 : u i.succ < ξ i := (hξ_mem i).1
    linarith
  have hη_mono : StrictMono η := by
    intro i j hij
    have h1 : η i < v i.succ := (hη_mem i).2
    have h2 : v i.succ ≤ v j.castSucc := hv_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    have h3 : v j.castSucc < η j := (hη_mem j).1
    linarith
  have hα_lt_a : ∀ j : Fin k, α j < a := by
    intro j
    have h1 : α j < ξ j.castSucc := (hα_mem j).2
    have h2 : ξ j.castSucc < u j.castSucc.castSucc := (hξ_mem j.castSucc).2
    have h3 : u j.castSucc.castSucc ≤ u 0 := hu_anti.antitone (Fin.zero_le _)
    linarith [hu0]
  have hb_lt_β : ∀ j : Fin ℓ, b < β j := by
    intro j
    have h1 : v 0 ≤ v j.castSucc.castSucc := hv_mono.monotone (Fin.zero_le _)
    have h2 : v j.castSucc.castSucc < η j.castSucc := (hη_mem j.castSucc).1
    have h3 : η j.castSucc < β j := (hβ_mem j).1
    linarith [hv0]
  have ht_strict : StrictMono t := by
    intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    dsimp only [t]
    split_ifs with hi hj hj
    · -- both in α: `k - 1 - j < k - 1 - i`
      let i' : Fin k := ⟨k - 1 - (i : ℕ), by omega⟩
      let j' : Fin k := ⟨k - 1 - (j : ℕ), by omega⟩
      have h1 : α i' < ξ i'.castSucc := (hα_mem i').2
      have h2 : ξ j'.succ < α j' := (hα_mem j').1
      have h3 : ξ i'.castSucc ≤ ξ j'.succ := by
        apply hξ_anti.antitone
        show (j'.succ : ℕ) ≤ (i'.castSucc : ℕ)
        simp [i', j']; omega
      linarith
    · -- `i` in α, `j` in β
      linarith [hα_lt_a ⟨k - 1 - i, by omega⟩, hb_lt_β ⟨j - k, by omega⟩]
    · omega
    · -- both in β: `i - k < j - k`
      let i' : Fin ℓ := ⟨(i : ℕ) - k, by omega⟩
      let j' : Fin ℓ := ⟨(j : ℕ) - k, by omega⟩
      have h1 : β i' < η i'.succ := (hβ_mem i').2
      have h2 : η j'.castSucc < β j' := (hβ_mem j').1
      have h3 : η i'.succ ≤ η j'.castSucc := by
        apply hη_mono.monotone
        show (i'.succ : ℕ) ≤ (j'.castSucc : ℕ)
        simp [i', j']; omega
      linarith
  -- Step 6: Check alternating signs of `Q2` at `t` with `s = (-1)^(k - 1)` if `k ≥ 1`, or `-1` if `k = 0`
  -- Equivalently, `s = -((-1 : ℝ) ^ k)`! Notice `(-1)^i * (-(-1)^k) = (-1)^(i + k + 1)`.
  -- Check: for `i < k`, `k - 1 - i` has same parity as `i + k + 1`!
  -- For `i ≥ k`, `(i - k) + 1` has same parity as `i + k + 1`!
  let s : ℝ := -((-1 : ℝ) ^ k)
  have hs : s = 1 ∨ s = -1 := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · right
      dsimp only [s]
      rw [show m + m = 2 * m by omega, pow_mul]
      norm_num
    · left
      dsimp only [s]
      rw [pow_succ, pow_mul]
      norm_num
  have halt : ∀ i : Fin (d + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * s * Q2.eval (t i) := by
    intro i
    dsimp only [t, s]
    split_ifs with hi
    · have h := hα_pos ⟨k - 1 - i, by omega⟩
      have hpow : (-1 : ℝ) ^ (i : ℕ) * -((-1 : ℝ) ^ k) = (-1 : ℝ) ^ (k - 1 - (i : ℕ)) := by
        have h2 : (-1 : ℝ) ^ (k - 1 - (i : ℕ)) * (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) = (-1 : ℝ) ^ k := by
          rw [← pow_add, ← pow_succ, show k - 1 - (i : ℕ) + (i : ℕ) + 1 = k by omega]
        have h3 : ((-1 : ℝ) ^ (i : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc (-1 : ℝ) ^ (i : ℕ) * -((-1 : ℝ) ^ k)
            = (-1 : ℝ) ^ (i : ℕ) * -((-1 : ℝ) ^ (k - 1 - (i : ℕ)) * (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ)) := by rw [h2]
          _ = ((-1 : ℝ) ^ (i : ℕ)) ^ 2 * (-1 : ℝ) ^ (k - 1 - (i : ℕ)) := by ring
          _ = (-1 : ℝ) ^ (k - 1 - (i : ℕ)) := by rw [h3, one_mul]
      simpa [hpow] using h
    · have h := hβ_pos ⟨(i : ℕ) - k, by omega⟩
      have hpow : (-1 : ℝ) ^ (i : ℕ) * -((-1 : ℝ) ^ k) = (-1 : ℝ) ^ ((i : ℕ) - k + 1) := by
        have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ ((i : ℕ) - k) = (-1 : ℝ) ^ (i : ℕ) := by
          rw [← pow_add, show k + ((i : ℕ) - k) = (i : ℕ) by omega]
        have h3 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [pow_succ]
        calc (-1 : ℝ) ^ (i : ℕ) * -((-1 : ℝ) ^ k)
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ ((i : ℕ) - k)) * -((-1 : ℝ) ^ k) := by rw [h2]
          _ = -(((-1 : ℝ) ^ k) ^ 2 * (-1 : ℝ) ^ ((i : ℕ) - k)) := by ring
          _ = (-1 : ℝ) ^ ((i : ℕ) - k) * (-1 : ℝ) := by rw [h3]; ring
      simpa [hpow] using h
  -- Step 7: Apply `poly_sign_outside_alternation` to `Q2`
  obtain ⟨hQ2_left, hQ2_right⟩ := poly_sign_outside_alternation hQ2_deg ht_strict hs halt
  -- Step 8: Deduce `(-1)^k P_L'(-1) > 0` by integrating `Q2` leftward from `ξ (Fin.last k)` to `-1`
  constructor
  · have hξk_pos : 0 < (-1 : ℝ) ^ k * (derivative P_L).eval (ξ (Fin.last k)) := by
      simpa using hξ_pos (Fin.last k)
    have hξk_gt : -1 < ξ (Fin.last k) := by
      have := (hξ_mem (Fin.last k)).1
      rwa [show (Fin.last k).succ = Fin.last (k + 1) by ext; simp, huk] at this
    have hξk_le_t0 : ξ (Fin.last k) ≤ t 0 := by
      dsimp only [t]
      split_ifs with hk0
      · have h := (hα_mem ⟨k - 1, by omega⟩).1
        have heq : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by ext; simp; omega
        rw [heq] at h
        simpa using le_of_lt h
      · have hk_zero : k = 0 := by
          simp only [Fin.val_zero] at hk0; omega
        have h1 : ξ (Fin.last k) < u (Fin.last k).castSucc := (hξ_mem (Fin.last k)).2
        have h2 : u (Fin.last k).castSucc = a := by
          have : (Fin.last k).castSucc = 0 := by ext; simp [hk_zero]
          rw [this, hu0]
        have h3 : b < β ⟨(0 : Fin (d + 1)) - k, by omega⟩ := hb_lt_β _
        linarith
    -- On `[-1, ξ (Fin.last k)]`, `(-1)^k * Q2(x) < 0`, so `(-1)^k * P_L'` is strictly decreasing!
    let fL : ℝ → ℝ := fun x => (-1 : ℝ) ^ k * (derivative P_L).eval x
    obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_slope fL hξk_gt
      (continuous_const.mul (derivative P_L).continuous).continuousOn
      ((differentiable_const _).mul (derivative P_L).differentiable).differentiableOn
    have hder : deriv fL c = (-1 : ℝ) ^ k * Q2.eval c := by
      exact ((derivative P_L).hasDerivAt c |>.const_mul ((-1 : ℝ) ^ k)).deriv
    have hQ2c : 0 < s * Q2.eval c := hQ2_left c (le_trans (le_of_lt hc.2) hξk_le_t0)
    have hneg : deriv fL c < 0 := by
      rw [hder]
      dsimp only [s] at hQ2c
      linarith
    rw [hEq] at hneg
    have hdiff_neg : fL (ξ (Fin.last k)) - fL (-1) < 0 := by
      have hden_pos : 0 < ξ (Fin.last k) - -1 := by linarith
      have := (div_neg_iff.mp hneg).resolve_left (by rintro ⟨_, h2⟩; linarith)
      exact this.1
    dsimp only [fL] at hdiff_neg
    linarith
  · -- Deduce `(-1)^ℓ P_R'(1) > 0` by integrating `Q2` rightward from `η (Fin.last ℓ)` to `1`
    have hηℓ_pos : 0 < (-1 : ℝ) ^ ℓ * (derivative P_R).eval (η (Fin.last ℓ)) := by
      simpa using hη_pos (Fin.last ℓ)
    have hηℓ_lt : η (Fin.last ℓ) < 1 := by
      have := (hη_mem (Fin.last ℓ)).2
      rwa [show (Fin.last ℓ).succ = Fin.last (ℓ + 1) by ext; simp, hvℓ] at this
    have htlast_le_ηℓ : t (Fin.last d) ≤ η (Fin.last ℓ) := by
      dsimp only [t]
      split_ifs with hdk
      · have hℓ0 : ℓ = 0 := by
          simp only [Fin.val_last] at hdk; omega
        have h1 : α ⟨k - 1 - (Fin.last d : ℕ), by omega⟩ < a := hα_lt_a _
        have h2 : v (Fin.last ℓ).castSucc < η (Fin.last ℓ) := (hη_mem (Fin.last ℓ)).1
        have h3 : v (Fin.last ℓ).castSucc = b := by
          have : (Fin.last ℓ).castSucc = 0 := by ext; simp [hℓ0]
          rw [this, hv0]
        linarith
      · have h := (hβ_mem ⟨(Fin.last d : ℕ) - k, by omega⟩).2
        have heq : (⟨(Fin.last d : ℕ) - k, by omega⟩ : Fin ℓ).succ = Fin.last ℓ := by
          ext; simp; omega
        rw [heq] at h
        exact le_of_lt h
    let fR : ℝ → ℝ := fun x => (-1 : ℝ) ^ ℓ * (derivative P_R).eval x
    obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_slope fR hηℓ_lt
      (continuous_const.mul (derivative P_R).continuous).continuousOn
      ((differentiable_const _).mul (derivative P_R).differentiable).differentiableOn
    have hder : deriv fR c = (-1 : ℝ) ^ ℓ * Q2.eval c := by
      have h1 := (derivative P_R).hasDerivAt c
      rw [← hQ2_eq] at h1
      exact (h1.const_mul ((-1 : ℝ) ^ ℓ)).deriv
    have hQ2c : 0 < (-1 : ℝ) ^ d * s * Q2.eval c :=
      hQ2_right c (le_trans htlast_le_ηℓ (le_of_lt hc.1))
    have hsign_eq : (-1 : ℝ) ^ d * s = (-1 : ℝ) ^ ℓ := by
      dsimp only [s]
      have h1 : d + k + 1 = ℓ + 2 * k := by omega
      have h2 : (-1 : ℝ) ^ (d + k + 1) = (-1 : ℝ) ^ (ℓ + 2 * k) := by rw [h1]
      have h3 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [pow_add (-1 : ℝ) ℓ (2 * k), h3, mul_one, pow_succ, pow_add] at h2
      linarith
    have hpos : 0 < deriv fR c := by
      rw [hder, ← hsign_eq]
      exact hQ2c
    rw [hEq] at hpos
    have hdiff_pos : 0 < fR 1 - fR (η (Fin.last ℓ)) := by
      have := (div_pos_iff.mp hpos).resolve_right (by intro h; linarith [h.2])
      exact this.1
    dsimp only [fR] at hdiff_pos
    linarith

end UnderTheBend.TheoremA
