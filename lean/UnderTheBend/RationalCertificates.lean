import Mathlib.Tactic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order

/-!
# Exact Rational Certificates for Theorem B (Pages 18–20)

This module formally verifies in Lean 4 (via kernel-checked `norm_num` proofs,
zero `sorry`, zero custom axioms, zero `native_decide`):
1. The reciprocal majorant identity `(1 + x) * U(x) = 1 + x * ((1 - x)/2)^4` for `x ∈ [0, 1]`.
2. The tangent lower bound `2 / (1 + r^2) ≥ (3 - r^2) / 2` for all `r ∈ ℝ`.
3. The parameter bounds `d < L_*^2/2 - L_*^4/(24 n^2)`, `2 L_* (n+1) < 3.14159 * n`, `t ≤ b_*`,
   and the exact finite rational certificates `J_n^+ < L_n` and `B_n > 2 L_*` for all eleven
   small odd degrees `n ∈ {3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23}` (Page 20 table).
4. The `n = 25` base inequalities for the `n ≥ 25` asymptotic regime (Page 18).
-/

namespace UnderTheBend.RationalCertificates

/-- Reciprocal majorant polynomial `U(x) = (1 + y + y^2 + y^3)/2 + y^4` where `y = (1 - x)/2`. -/
noncomputable def U_real (x : ℝ) : ℝ :=
  let y := (1 - x) / 2
  (1 + y + y ^ 2 + y ^ 3) / 2 + y ^ 4

/-- Exact algebraic identity: `(1 + x) * U_real x = 1 + x * ((1 - x) / 2)^4`. -/
theorem one_add_mul_U_real (x : ℝ) :
    (1 + x) * U_real x = 1 + x * ((1 - x) / 2) ^ 4 := by
  unfold U_real
  ring

/-- Pointwise reciprocal majorant: `1 / (1 + x) ≤ U_real x` for `x ≥ 0`. -/
theorem inv_one_add_le_U_real {x : ℝ} (hx : 0 ≤ x) :
    (1 + x)⁻¹ ≤ U_real x := by
  have hpos : (0 : ℝ) < 1 + x := by linarith
  rw [inv_le_iff_one_le_mul₀' hpos, one_add_mul_U_real]
  have h4 : 0 ≤ x * ((1 - x) / 2) ^ 4 := by positivity
  linarith

/-- Tangent lower bound used on Page 19: `2 / (1 + r^2) ≥ (3 - r^2) / 2` for all `r ∈ ℝ`. -/
theorem two_div_one_add_sq_ge (r : ℝ) :
    (3 - r ^ 2) / 2 ≤ 2 / (1 + r ^ 2) := by
  have hpos : (0 : ℝ) < 1 + r ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  have hsq : 0 ≤ (1 - r ^ 2) ^ 2 := sq_nonneg _
  nlinarith

/-! ### Exact rational polynomial arithmetic (matching `bend_rational.py`) -/

abbrev QPoly := List ℚ

@[simp] def qpolyAdd : QPoly → QPoly → QPoly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: qpolyAdd xs ys

@[simp] def qpolyScale (c : ℚ) (p : QPoly) : QPoly :=
  p.map (fun a => c * a)

@[simp] def qpolyMul : QPoly → QPoly → QPoly
  | [], _ => []
  | a :: as, q => qpolyAdd (qpolyScale a q) (0 :: qpolyMul as q)

@[simp] def qpolyPow (p : QPoly) : ℕ → QPoly
  | 0 => [1]
  | k + 1 => qpolyMul p (qpolyPow p k)

@[simp] def qpolyMeanAux (n j : ℕ) : QPoly → ℚ
  | [] => 0
  | c :: cs => c * ((n : ℚ) / ((n + j : ℕ) : ℚ)) + qpolyMeanAux n (j + 1) cs

/-- Expectation `E_n[p] = ∑ c_j * n / (n + j)` with density `n r^(n-1)` on `[0, 1]`. -/
@[simp] def qpolyMean (n : ℕ) (p : QPoly) : ℚ := qpolyMeanAux n 0 p

/-- Exact closed form of `U_real`: `U_real x = (16 - 15 x + 11 x^2 - 5 x^3 + x^4) / 16`. -/
theorem U_real_closed_form (x : ℝ) :
    U_real x = (16 - 15 * x + 11 * x ^ 2 - 5 * x ^ 3 + x ^ 4) / 16 := by
  unfold U_real
  ring

/-- Direct 5-term coefficient list of `U(c * r)` as a `QPoly` in `r`. -/
@[simp] def qpolyU (c : ℚ) : QPoly :=
  [1, -15 / 16 * c, 11 / 16 * c ^ 2, -5 / 16 * c ^ 3, 1 / 16 * c ^ 4]

/-- Direct coefficient list of `2 * U(r^2)` as a `QPoly` in `r`. -/
@[simp] def qpoly2Ur2 : QPoly :=
  [2, 0, -15 / 8, 0, 11 / 8, 0, -5 / 8, 0, 1 / 8]

/-- Upper bound `J_n^+` on `J` from Page 19, using the exact degree-4 closed form of `U`. -/
@[simp] def upperBoundJ (n : ℕ) (b : ℚ) : ℚ :=
  let t : ℚ := ((2 * n - 1 : ℕ) : ℚ) / ((2 * n + 1 : ℕ) : ℚ)
  let d1 : QPoly := qpolyMul [-t, 1] (qpolyU t)
  let D : QPoly := qpolyMul d1 d1
  let h1 : QPoly := qpolyMul [1, -1] (qpolyU 1)
  let hh : QPoly := qpolyMul h1 h1
  let ell : ℚ := (1 - b * b) / (2 * b * b)
  let integrand : QPoly :=
    qpolyMul qpoly2Ur2
      (qpolyAdd D (qpolyScale ell (qpolyMul hh (qpolyAdd [1] D))))
  qpolyMean n integrand * (2 * b / (1 - b))

@[simp] def piLo : ℚ := 314159 / 100000
@[simp] def piHi : ℚ := 314160 / 100000

/-- Harmonic sum `H_n = ∑_{k=1}^n 1/k`. -/
@[simp] def harmonicSum (n : ℕ) : ℚ :=
  (Finset.range n).sum (fun k => (1 : ℚ) / ((k + 1 : ℕ) : ℚ))

/-- Parameters `(d, L_*)` from the Page 13 table. -/
@[simp] def params (n : ℕ) : ℚ × ℚ :=
  if n = 3 then (60 / 100, 111 / 100)
  else if n = 5 then (66 / 100, 116 / 100)
  else (72 / 100, 121 / 100)

/-- Lower bound `L_n` on `π n E_0` from Page 19, computed in closed rational form:
`E_n[w] = (3 - n/(n+2))/2`, and `E_n[w * B] = ∑_{j=0}^{m-1} E_n[w * (r^2 - c)^2 * r^(4j)] / (1 - c^2)`. -/
@[simp] def lowerBoundL (n : ℕ) : ℚ :=
  let c : ℚ := (n : ℚ) / ((n + 2 : ℕ) : ℚ)
  let m : ℕ := (n - 1) / 2
  let meanMon (k : ℕ) : ℚ := (n : ℚ) / ((n + k : ℕ) : ℚ)
  let mw : ℚ := (3 * meanMon 0 - meanMon 2) / 2
  let termB (j : ℕ) : ℚ :=
    (1 / 2 : ℚ) *
      (3 * c ^ 2 * meanMon (4 * j)
       - (6 * c + c ^ 2) * meanMon (4 * j + 2)
       + (3 + 2 * c) * meanMon (4 * j + 4)
       - meanMon (4 * j + 6))
  let sumB : ℚ := (Finset.range m).sum termB
  (mw * mw) / (mw + sumB / (1 - c * c))

/-- Normalized Fourier constants `(D_0, D_2, D_3)` from Page 16 & Page 19. -/
@[simp] def fourierConstants (n : ℕ) (L H sq : ℚ) : ℚ × ℚ × ℚ :=
  let s : ℚ := L / (n : ℚ)
  let X : ℚ := 1 / (1 - s * s / 2)
  let Xp : ℚ := ((n : ℚ) + 1 / 2) * X + s * X * X / 2
  let D : ℚ := 2 * (n : ℚ) + 1 + X
  let tail : ℚ :=
    (2 / piLo) *
      (((2 * n + 1 : ℕ) : ℚ) / ((2 * n * (n + 1) : ℕ) : ℚ)
        + sq / ((n * (n + 2) : ℕ) : ℚ)
        + s / ((n * (n + 1) : ℕ) : ℚ))
  let d2 : ℚ := (D + s * (4 * H + 2 * piHi)) / piLo + tail
  let d3 : ℚ := (((n * (n + 1) : ℕ) : ℚ) + Xp + s * D + 2 * piHi + 4 * H) / piLo
  (tail * (n : ℚ), d2 / (n : ℚ), d3 / ((n * n : ℕ) : ℚ))

/-- Combined certificate proposition for a small odd degree `n ∈ {3, 5, ..., 23}`. -/
def SmallDegreeCert (n : ℕ) (sq r2 r3 : ℚ) : Prop :=
  let (d, L) := params n
  let b : ℚ := 1 - d / ((n * n : ℕ) : ℚ)
  let t : ℚ := ((2 * n - 1 : ℕ) : ℚ) / ((2 * n + 1 : ℕ) : ℚ)
  let s : ℚ := L / (n : ℚ)
  let e : ℚ := lowerBoundL n / piHi
  let (d0, d2, d3) := fourierConstants n L (harmonicSum n) sq
  d < L * L / 2 - L * L * L * L / (24 * ((n * n : ℕ) : ℚ)) ∧
  2 * L * ((n + 1 : ℕ) : ℚ) < piLo * (n : ℚ) ∧
  t ≤ b ∧ b < 1 ∧
  0 < sq ∧ 2 / (1 - s) ≤ sq * sq ∧
  upperBoundJ n b < lowerBoundL n ∧
  0 < r2 ∧ 0 < r3 ∧
  r2 * r2 < 4 * e / (e + d0 + d2) ∧
  r3 * r3 * r3 < 24 * e / (e + d0 + d3) ∧
  2 * L < r2 + r3

/-- Combined certificate proposition for `n = 25` base inequalities (Page 18). -/
def LargeDegreeBaseCert : Prop :=
  let n : ℕ := 25
  let d : ℚ := 72 / 100
  let L : ℚ := 121 / 100
  let b : ℚ := 1 - d / ((n * n : ℕ) : ℚ)
  let s : ℚ := L / (n : ℚ)
  let sq : ℚ := 1450 / 1000
  let loss : ℚ := 1 / (n + 1 : ℚ) + ((110 / 100 : ℚ) - 4 / 9) / 4
  let jBound : ℚ := ((n * n : ℕ) : ℚ) / (((n - 1) * (n - 2) : ℕ) : ℚ) / (2 * d) *
    (1 + 2 * (1 - b * b) / (b * b))
  let (d0, d2, d3) := fourierConstants n L (425 / 100) sq
  let e : ℚ := 26 / 100
  let r2 : ℚ := 798 / 1000
  let r3 : ℚ := 1686 / 1000
  d < L * L / 2 - L * L * L * L / (24 * ((n * n : ℕ) : ℚ)) ∧
  2 * L * ((n + 1 : ℕ) : ℚ) < piLo * (n : ℚ) ∧
  0 < sq ∧ 2 / (1 - s) ≤ sq * sq ∧
  82 / 100 < 1 / (1 + loss) ∧
  26 / 100 < (82 / 100 : ℚ) / piHi ∧
  jBound < 80 / 100 ∧
  d0 < 67 / 100 ∧ d2 < 70 / 100 ∧ d3 < 37 / 100 ∧
  r2 * r2 < 4 * e / (e + (67/100) + (70/100)) ∧
  r3 * r3 * r3 < 24 * e / (e + (67/100) + (37/100)) ∧
  2 * L < r2 + r3

set_option maxHeartbeats 1000000 in
theorem cert_n25_base : LargeDegreeBaseCert := by
  unfold LargeDegreeBaseCert
  simp only [fourierConstants, piLo, piHi]
  norm_num

/-! ### Kernel-verified certificates for all 11 small odd degrees -/

macro "prove_small_cert" : tactic =>
  `(tactic| (unfold SmallDegreeCert; norm_num [params, lowerBoundL, upperBoundJ, qpolyU, qpoly2Ur2,
    qpolyAdd, qpolyScale, qpolyMul, qpolyMean, qpolyMeanAux, harmonicSum, fourierConstants,
    piLo, piHi, Finset.sum_range_succ]))

set_option maxHeartbeats 2000000 in
theorem cert_n3  : SmallDegreeCert 3  (1782/1000) (717/1000) (1522/1000) := by prove_small_cert
set_option maxHeartbeats 2000000 in
theorem cert_n5  : SmallDegreeCert 5  (1614/1000) (781/1000) (1634/1000) := by prove_small_cert
set_option maxHeartbeats 2000000 in
theorem cert_n7  : SmallDegreeCert 7  (1555/1000) (805/1000) (1677/1000) := by prove_small_cert
set_option maxHeartbeats 2000000 in
theorem cert_n9  : SmallDegreeCert 9  (1521/1000) (818/1000) (1700/1000) := by prove_small_cert
set_option maxHeartbeats 2000000 in
theorem cert_n11 : SmallDegreeCert 11 (1500/1000) (825/1000) (1713/1000) := by prove_small_cert
set_option maxHeartbeats 2000000 in
theorem cert_n13 : SmallDegreeCert 13 (1486/1000) (829/1000) (1721/1000) := by prove_small_cert
set_option maxHeartbeats 2000000 in
theorem cert_n15 : SmallDegreeCert 15 (1475/1000) (832/1000) (1726/1000) := by prove_small_cert
set_option maxHeartbeats 2000000 in
theorem cert_n17 : SmallDegreeCert 17 (1468/1000) (834/1000) (1730/1000) := by prove_small_cert
set_option maxHeartbeats 2000000 in
theorem cert_n19 : SmallDegreeCert 19 (1462/1000) (835/1000) (1733/1000) := by prove_small_cert
set_option maxHeartbeats 2000000 in
theorem cert_n21 : SmallDegreeCert 21 (1457/1000) (836/1000) (1735/1000) := by prove_small_cert
set_option maxHeartbeats 2000000 in
theorem cert_n23 : SmallDegreeCert 23 (1453/1000) (837/1000) (1737/1000) := by prove_small_cert

end UnderTheBend.RationalCertificates
