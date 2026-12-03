import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "scripts"))

import verify_ancilla_collapse as vac


def test_zero_float_ast_audit():
    vac.audit_zero_float_ast(pathlib.Path(vac.__file__).resolve())


def test_boundary_linear_means():
    res = vac.verify_boundary_linear_means()
    assert res["log_mean"] == "boundary_linear_exact"


def test_m2_and_m4_noncommutative_collapse():
    res = vac.verify_m2_and_m4_noncommutative_collapse()
    assert res["m4_lift_tr_G"] == "225"
    assert res["m4_lift_tr_G2"] == "5975/4"


def test_classical_bakry_emery_and_anisotropic_pauli():
    res = vac.verify_classical_graph_bakry_emery_and_anisotropic_pauli()
    assert res["p3_w4_kappa_be"] == "-1/2"
    assert res["pauli_iso_kappa_be"] == "3"


def test_p3_w4_positive_em_certificate():
    res = vac.verify_p3_w4_positive_em_certificate()
    assert res["kappa_em_lower_bound"] == "1/32"
    assert res["sos_determinant"] == "exact_zero_residual"
    assert all(v > 0 for v in res["min_coeffs"].values())
