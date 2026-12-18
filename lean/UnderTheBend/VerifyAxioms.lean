import UnderTheBend

/-!
# Axiom Verification for *Under the Bend* Formalization

Every theorem below must depend ONLY on standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`) — ZERO `sorryAx`, ZERO custom axioms,
ZERO `Lean.ofReduceBool` / `Lean.trustCompiler`.
-/

-- Theorem A & Comparison Lemma
#print axioms UnderTheBend.TheoremA.theorem_A_n1
#print axioms UnderTheBend.TheoremA.exists_deriv_pos_of_endpoints
#print axioms UnderTheBend.TheoremA.poly_sign_outside_alternation
#print axioms UnderTheBend.TheoremA.comparison_lemma_poly
#print axioms UnderTheBend.TheoremA.auxPoly_natDegree_le
#print axioms UnderTheBend.TheoremA.poly_endpoint_ratio
#print axioms UnderTheBend.TheoremA.endpoint_factors_pos
#print axioms UnderTheBend.TheoremA.hasDerivAt_reduced_ratio
#print axioms UnderTheBend.TheoremA.theorem_A_core
#print axioms UnderTheBend.TheoremA.even_strictConcave_unique_max_zero

-- Theorem B: Witness Measure, Radial Integrals, Moment Identities
#print axioms UnderTheBend.MomentIdentities.lagrange_leading_coeff
#print axioms UnderTheBend.MomentIdentities.lagrange_moments_vanish
#print axioms UnderTheBend.MomentIdentities.lagrange_moment_top
#print axioms UnderTheBend.MomentIdentities.radial_integral_cos
#print axioms UnderTheBend.MomentIdentities.radial_integral_sin
#print axioms UnderTheBend.MomentIdentities.blaschke_unit_norm
#print axioms UnderTheBend.MomentIdentities.moment_identity_two

-- Theorem B: Unitary Extension Phase Identity & Poisson Christoffel Basis
#print axioms UnderTheBend.Christoffel.conj_polyRevEval
#print axioms UnderTheBend.Christoffel.norm_polyRevEval_eq
#print axioms UnderTheBend.Christoffel.quadrature_phase_identity
#print axioms UnderTheBend.Christoffel.poisson_ortho_zero_succ
#print axioms UnderTheBend.Christoffel.poisson_ortho_offdiag
#print axioms UnderTheBend.Christoffel.poisson_ortho_diag
#print axioms UnderTheBend.Christoffel.christoffel_cauchy_schwarz

-- Theorem B: Transfer Factor, Parity, Far Region, Equal-Parity Sign Count
#print axioms UnderTheBend.ParityAndTransfer.transfer_weight_sq
#print axioms UnderTheBend.ParityAndTransfer.transfer_weight_nonneg
#print axioms UnderTheBend.ParityAndTransfer.Sfun_le_max_endpoints
#print axioms UnderTheBend.ParityAndTransfer.opposite_parity_strict_gain
#print axioms UnderTheBend.ParityAndTransfer.Sfun_le_bstar
#print axioms UnderTheBend.ParityAndTransfer.Sfun_bstar_tangent_bound
#print axioms UnderTheBend.ParityAndTransfer.odd_plus_const_pos_roots_le

-- Theorem B: Angular Width, Hermite Cubic Rolle, Fourier Tails, Large-n Bounds
#print axioms UnderTheBend.FourierAndWidth.taylor_width_bound
#print axioms UnderTheBend.FourierAndWidth.hermite_cubic_width_bound
#print axioms UnderTheBend.FourierAndWidth.hasSum_tail_inv_sq_sub_one
#print axioms UnderTheBend.FourierAndWidth.hasSum_tail_inv_cube_sub
#print axioms UnderTheBend.FourierAndWidth.abs_dirichletKernel_le
#print axioms UnderTheBend.FourierAndWidth.abs_dirichletKernel_deriv_le
#print axioms UnderTheBend.FourierAndWidth.page17_F_formula
#print axioms UnderTheBend.FourierAndWidth.page17_F_upper_bound
#print axioms UnderTheBend.FourierAndWidth.page17_log3_integral
#print axioms UnderTheBend.FourierAndWidth.page18_J_lt_080

-- Theorem B: Exact Rational Certificates (All 11 Small Degrees + n = 25 Base)
#print axioms UnderTheBend.RationalCertificates.one_add_mul_U_real
#print axioms UnderTheBend.RationalCertificates.inv_one_add_le_U_real
#print axioms UnderTheBend.RationalCertificates.two_div_one_add_sq_ge
#print axioms UnderTheBend.RationalCertificates.cert_n3
#print axioms UnderTheBend.RationalCertificates.cert_n5
#print axioms UnderTheBend.RationalCertificates.cert_n7
#print axioms UnderTheBend.RationalCertificates.cert_n9
#print axioms UnderTheBend.RationalCertificates.cert_n11
#print axioms UnderTheBend.RationalCertificates.cert_n13
#print axioms UnderTheBend.RationalCertificates.cert_n15
#print axioms UnderTheBend.RationalCertificates.cert_n17
#print axioms UnderTheBend.RationalCertificates.cert_n19
#print axioms UnderTheBend.RationalCertificates.cert_n21
#print axioms UnderTheBend.RationalCertificates.cert_n23
#print axioms UnderTheBend.RationalCertificates.cert_n25_base
