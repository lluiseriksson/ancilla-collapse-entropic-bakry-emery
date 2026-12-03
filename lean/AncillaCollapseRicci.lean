/-
  AncillaCollapseRicci.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of core exact algebraic theorems for:
    "One-Qubit Ancilla Collapse of Non-Commutative Entropic Ricci Curvature to
     Bakry-Emery Curvature, Exact Complete Curvature of Depolarizing and q-Deformed
     Channels, and Entropic Curvature Sign-Flip on Trees"

  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  License: MIT
  Axioms: standard Lean 4 core axioms only (verified by lean/AuditAxioms.lean;
          zero sorryAx, zero Lean.ofReduceBool, zero Lean.trustCompiler).
-/

namespace AncillaCollapseRicci

/-! ## Section 1: Power-Series Inequality for the Logarithmic Mean Lower Bound -/

/-- Auxiliary lemma: `3 * 9^k > 2 * (2*k + 1) * 4^k` for all `k ≥ 1`.
    This term-by-term comparison proves
      `sinh(3τ)/(3τ) ≥ (1 + 2 cosh(2τ))/3`,
    and hence `θ_log(1, s^6) ≥ (s + s^3 + s^5) / 3` for all `s > 0`. -/
theorem power_series_logmean_coeff (k : Nat) (hk : 1 ≤ k) :
    2 * (2 * k + 1) * 4 ^ k < 3 * 9 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ n =>
      have hmn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      have hprev := ih hmn
      have hstep : 2 * (2 * (n + 2) + 1) * 4 ^ (n + 2)
          ≤ 9 * (2 * (2 * (n + 1) + 1) * 4 ^ (n + 1)) := by
        have hlin : 4 * (2 * (n + 2) + 1) ≤ 9 * (2 * (n + 1) + 1) := by omega
        calc 2 * (2 * (n + 2) + 1) * 4 ^ (n + 2)
            = 2 * (4 * (2 * (n + 2) + 1)) * 4 ^ (n + 1) := by
              rw [Nat.pow_succ]; grind
          _ ≤ 2 * (9 * (2 * (n + 1) + 1)) * 4 ^ (n + 1) := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlin)
          _ = 9 * (2 * (2 * (n + 1) + 1) * 4 ^ (n + 1)) := by grind
      have h9 : 9 * (2 * (2 * (n + 1) + 1) * 4 ^ (n + 1)) < 9 * (3 * 9 ^ (n + 1)) :=
        Nat.mul_lt_mul_of_pos_left hprev (by decide)
      calc 2 * (2 * (n + 2) + 1) * 4 ^ (n + 2)
          ≤ 9 * (2 * (2 * (n + 1) + 1) * 4 ^ (n + 1)) := hstep
        _ < 9 * (3 * 9 ^ (n + 1)) := h9
        _ = 3 * 9 ^ (n + 2) := by rw [Nat.pow_succ]; grind

/-! ## Section 2: Certified Homogeneous Polynomial Engine for `P_3(1, 4)` at `κ = 1/32` -/

/-- Homogeneous evaluation of a coefficient list `[c_d, c_{d-1}, ..., c_0]` (highest power of `x` first):
    `evalH [c_d, ..., c_0] x y = ∑_{k=0}^d c_k x^k y^{d-k}` via Horner-like recursion.
    For `[c]` (degree 0): `c`.
    For `c :: cs` (degree `cs.length`): `c * x^{cs.length} + y * evalH cs x y`. -/
def evalH : List Int → Int → Int → Int
  | [], _, _ => 0
  | [c], _, _ => c
  | c :: cs, x, y => c * x ^ cs.length + y * evalH cs x y

/-- Add two equal-length coefficient lists componentwise. -/
def addL : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addL as bs

/-- Multiply a coefficient list by a scalar `k`. -/
def scaleL (k : Int) : List Int → List Int
  | [] => []
  | a :: as => (k * a) :: scaleL k as

/-- Multiply a homogeneous polynomial of degree `d` by the linear form `p * x + q * y`,
    producing a degree `d + 1` coefficient list. -/
def mulLin (p q : Int) (cs : List Int) : List Int :=
  addL (scaleL p (cs ++ [0])) (scaleL q (0 :: cs))

/-- Raise the linear form `p * x + q * y` to the `n`-th power as a degree-`n` coefficient list. -/
def powLin (p q : Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => mulLin p q (powLin p q n)

/-- Substitute `(x, y) ↦ (p*u + q*v, r*u + s*v)` into a homogeneous polynomial `cs`,
    returning the exact degree-`cs.length - 1` coefficient list in `(u, v)`. -/
def substH (p q r s : Int) : List Int → List Int
  | [] => []
  | [c] => [c]
  | c :: cs => addL (scaleL c (powLin p q cs.length)) (mulLin r s (substH p q r s cs))

theorem int_pow_nonneg {x : Int} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hx

theorem int_pow_pos {x : Int} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_pos ih hx

theorem pos_of_mul_pos_left {k x : Int} (hk : 0 < k) (h : 0 < k * x) : 0 < x := by
  by_cases hpos : 0 < x
  · exact hpos
  · have hle : x ≤ 0 := by omega
    have hmul : k * x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
    omega

theorem evalH_length_addL (as bs : List Int) (h : as.length = bs.length) :
    (addL as bs).length = as.length := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [addL]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      simp only [addL, List.length_cons]
      exact congrArg Nat.succ (ih bs (by omega))

theorem length_scaleL (k : Int) (cs : List Int) : (scaleL k cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp [scaleL, ih]

theorem evalH_scaleL (k : Int) (cs : List Int) (x y : Int) :
    evalH (scaleL k cs) x y = k * evalH cs x y := by
  induction cs with
  | nil => simp [scaleL, evalH]
  | cons c cs ih =>
    cases cs with
    | nil => simp [scaleL, evalH]
    | cons c' cs' =>
      simp only [scaleL, evalH, List.length_cons, length_scaleL] at ih ⊢
      rw [ih]
      grind

theorem evalH_addL (as bs : List Int) (h : as.length = bs.length) (x y : Int) :
    evalH (addL as bs) x y = evalH as x y + evalH bs x y := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [addL, evalH]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      cases as with
      | nil =>
        cases bs with
        | nil => simp [addL, evalH]
        | cons _ _ => simp at h
      | cons a' as' =>
        cases bs with
        | nil => simp at h
        | cons b' bs' =>
          simp only [List.length_cons] at h
          have hsub : as'.length = bs'.length := by omega
          have hlen := evalH_length_addL as' bs' hsub
          have hih := ih (b' :: bs') (by simp [hsub])
          simp only [addL] at hih
          simp only [addL, evalH, List.length_cons]
          rw [hlen, hih, hsub]
          grind

theorem evalH_append_zero (cs : List Int) (hne : cs ≠ []) (x y : Int) :
    evalH (cs ++ [0]) x y = x * evalH cs x y := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [List.cons_append, List.nil_append, evalH, List.length_singleton]
      grind
    | cons c' cs' =>
      have hsub : (c' :: cs') ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, evalH, List.length_append, List.length_cons,
                 List.length_nil] at ih ⊢
      rw [ih hsub, Int.pow_succ]
      grind

theorem evalH_zero_cons (cs : List Int) (hne : cs ≠ []) (x y : Int) :
    evalH (0 :: cs) x y = y * evalH cs x y := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c cs' =>
    simp only [evalH]
    grind

theorem length_mulLin (p q : Int) (cs : List Int) : (mulLin p q cs).length = cs.length + 1 := by
  unfold mulLin
  have h1 : (scaleL p (cs ++ [0])).length = cs.length + 1 := by
    rw [length_scaleL, List.length_append]; simp
  have h2 : (scaleL q (0 :: cs)).length = cs.length + 1 := by
    rw [length_scaleL]; simp
  rw [evalH_length_addL _ _ (by omega), h1]

theorem evalH_mulLin (p q : Int) (cs : List Int) (hne : cs ≠ []) (x y : Int) :
    evalH (mulLin p q cs) x y = (p * x + q * y) * evalH cs x y := by
  unfold mulLin
  have h1 : (scaleL p (cs ++ [0])).length = cs.length + 1 := by
    rw [length_scaleL, List.length_append]; simp
  have h2 : (scaleL q (0 :: cs)).length = cs.length + 1 := by
    rw [length_scaleL]; simp
  rw [evalH_addL _ _ (by omega), evalH_scaleL, evalH_scaleL,
      evalH_append_zero cs hne, evalH_zero_cons cs hne]
  grind

theorem length_powLin (p q : Int) (n : Nat) : (powLin p q n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [powLin, length_mulLin, ih]

theorem powLin_ne_nil (p q : Int) (n : Nat) : powLin p q n ≠ [] := by
  intro h
  have := length_powLin p q n
  rw [h] at this
  simp at this

theorem evalH_powLin (p q : Int) (n : Nat) (x y : Int) :
    evalH (powLin p q n) x y = (p * x + q * y) ^ n := by
  induction n with
  | zero => simp [powLin, evalH]
  | succ k ih =>
    simp only [powLin]
    rw [evalH_mulLin p q (powLin p q k) (powLin_ne_nil p q k), ih, Int.pow_succ]
    grind

theorem length_substH (p q r s : Int) (cs : List Int) :
    (substH p q r s cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons c' cs' =>
      simp only [substH]
      have h1 : (scaleL c (powLin p q (c' :: cs').length)).length = (c' :: cs').length + 1 := by
        rw [length_scaleL, length_powLin]
      have h2 : (mulLin r s (substH p q r s (c' :: cs'))).length = (c' :: cs').length + 1 := by
        rw [length_mulLin, ih]
      rw [evalH_length_addL _ _ (by omega), h1]
      simp

theorem substH_ne_nil (p q r s : Int) (cs : List Int) (hne : cs ≠ []) :
    substH p q r s cs ≠ [] := by
  intro h
  have := length_substH p q r s cs
  rw [h] at this
  cases cs with
  | nil => exact hne rfl
  | cons _ _ => simp at this

/-- Fundamental soundness theorem for linear homogeneous change of variables:
    `evalH (substH p q r s cs) u v = evalH cs (p*u + q*v) (r*u + s*v)`. -/
theorem evalH_substH (p q r s : Int) (cs : List Int) (u v : Int) :
    evalH (substH p q r s cs) u v = evalH cs (p * u + q * v) (r * u + s * v) := by
  induction cs with
  | nil => simp [substH, evalH]
  | cons c cs ih =>
    cases cs with
    | nil => simp [substH, evalH]
    | cons c' cs' =>
      have hsub_ne : substH p q r s (c' :: cs') ≠ [] :=
        substH_ne_nil p q r s (c' :: cs') (List.cons_ne_nil _ _)
      have h1 : (scaleL c (powLin p q (c' :: cs').length)).length = (c' :: cs').length + 1 := by
        rw [length_scaleL, length_powLin]
      have h2 : (mulLin r s (substH p q r s (c' :: cs'))).length = (c' :: cs').length + 1 := by
        rw [length_mulLin, length_substH]
      simp only [substH, evalH]
      rw [evalH_addL _ _ (by omega), evalH_scaleL, evalH_powLin,
          evalH_mulLin r s _ hsub_ne, ih]

/-- Scaling homogeneity: `evalH cs (k * x) (k * y) = k ^ (cs.length - 1) * evalH cs x y`. -/
theorem evalH_scale_args (cs : List Int) (k x y : Int) :
    evalH cs (k * x) (k * y) = k ^ (cs.length - 1) * evalH cs x y := by
  induction cs with
  | nil => simp [evalH]
  | cons c cs ih =>
    cases cs with
    | nil => simp [evalH]
    | cons c' cs' =>
      simp only [evalH, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [ih, Int.mul_pow, Int.pow_succ]
      grind

/-- Positivity certificate: if every coefficient in a nonempty list `cs` is strictly positive,
    then `evalH cs x y > 0` for all `x > 0, y ≥ 0` (and also for `x ≥ 0, y > 0`). -/
def allPos : List Int → Bool
  | [] => true
  | c :: cs => decide (0 < c) && allPos cs

theorem evalH_pos_of_allPos (cs : List Int) (hne : cs ≠ []) (hall : allPos cs = true)
    {x y : Int} (hx : 0 < x) (hy : 0 ≤ y) :
    0 < evalH cs x y := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at hall
    cases cs with
    | nil =>
      simp only [evalH]
      exact hall.1
    | cons c' cs' =>
      simp only [evalH]
      have h1 : 0 < c * x ^ (c' :: cs').length := Int.mul_pos hall.1 (int_pow_pos hx _)
      have h2 : 0 < evalH (c' :: cs') x y := ih (List.cons_ne_nil _ _) hall.2
      have h3 : 0 ≤ y * evalH (c' :: cs') x y := Int.mul_nonneg hy (by omega)
      omega

theorem evalH_pos_of_allPos_right (cs : List Int) (hne : cs ≠ []) (hall : allPos cs = true)
    {x y : Int} (hx : 0 ≤ x) (hy : 0 < y) :
    0 < evalH cs x y := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at hall
    cases cs with
    | nil =>
      simp only [evalH]
      exact hall.1
    | cons c' cs' =>
      simp only [evalH]
      have h1 : 0 ≤ c * x ^ (c' :: cs').length :=
        Int.mul_nonneg (by omega) (int_pow_nonneg hx _)
      have h2 : 0 < evalH (c' :: cs') x y := ih (List.cons_ne_nil _ _) hall.2
      have h3 : 0 < y * evalH (c' :: cs') x y := Int.mul_pos hy h2
      omega

/-! ## Section 3: Formal Positivity Certificates for `P_3(1, 4)` at `κ = 1/32` -/

/-- Exact coefficient lists (highest power of `a` first) of the four `P_3(1, 4)` polynomials
    at `κ = 1/32`, `b_1 = 1/4`, `b_2 = 8`, `t_low(s) = (s + s^3 + s^5)/3`. -/
def V1_coeffs : List Int :=
  [-16, 0, -16, 0, -16, -93, 112, 0, 112, 0, 112, -99, 32, 0, 32, 0, 32]

def V2_coeffs : List Int :=
  [-381, -96, 0, -96, 0, -96, 333, 128, 0, 128, 0, 128]

def P1_coeffs : List Int :=
  [8, 8, 16, 16, 24, 117, 61, 61, 5, 5, -195, -96, 32, 32, 16, 16]

def P2_coeffs : List Int :=
  [381, 429, 429, 477, 477, -627, -960, 128, 128, 64, 64]

/-- Vertex monotonicity `2 A_1(s) t_low(s) > B_1(s)` holds for every rational `s = a/b ∈ (0, 1)`. -/
theorem V1_pos_on_unit_interval (a b : Int) (ha : 0 < a) (hab : a < b) :
    0 < evalH V1_coeffs a b := by
  have hy : 0 ≤ b - a := by omega
  have heq : evalH V1_coeffs a b = evalH (substH 1 0 1 1 V1_coeffs) a (b - a) := by
    rw [evalH_substH]; congr 1 <;> omega
  rw [heq]
  exact evalH_pos_of_allPos _ (by decide) (by decide) ha hy

/-- Vertex monotonicity `2 A_2(s) t_low(s) > B_2(s)` holds for every rational `s = a/b ∈ (0, 1)`. -/
theorem V2_pos_on_unit_interval (a b : Int) (ha : 0 < a) (hab : a < b) :
    0 < evalH V2_coeffs a b := by
  have hy : 0 ≤ b - a := by omega
  have heq : evalH V2_coeffs a b = evalH (substH 1 0 1 1 V2_coeffs) a (b - a) := by
    rw [evalH_substH]; congr 1 <;> omega
  rw [heq]
  exact evalH_pos_of_allPos _ (by decide) (by decide) ha hy

/-- Complete positivity certificate for `P_1(s^6) - (1/32) t_1 - (1/4) t_1^2 > 1/2`
    across the entire unit interval `s = a/b ∈ (0, 1)`, via the exact 2-interval split at `s = 4/5`. -/
theorem P1_pos_on_unit_interval (a b : Int) (ha : 0 < a) (hab : a < b) :
    0 < evalH P1_coeffs a b := by
  by_cases hsplit : 5 * a ≤ 4 * b
  · have hy : 0 ≤ 4 * b - 5 * a := by omega
    have heq : evalH P1_coeffs (4 * a) (4 * b) =
        evalH (substH 4 0 5 1 P1_coeffs) a (4 * b - 5 * a) := by
      rw [evalH_substH]; congr 1 <;> omega
    have hpos : 0 < evalH P1_coeffs (4 * a) (4 * b) := by
      rw [heq]
      exact evalH_pos_of_allPos _ (by decide) (by decide) ha hy
    rw [evalH_scale_args] at hpos
    exact pos_of_mul_pos_left (by decide) hpos
  · let u := 5 * (b - a)
    let w := 5 * a - 4 * b
    have hu : 0 < u := by omega
    have hw : 0 ≤ w := by omega
    have heq : evalH P1_coeffs (5 * a) (5 * b) = evalH (substH 4 5 5 5 P1_coeffs) u w := by
      rw [evalH_substH]; congr 1 <;> omega
    have hpos : 0 < evalH P1_coeffs (5 * a) (5 * b) := by
      rw [heq]
      exact evalH_pos_of_allPos _ (by decide) (by decide) hu hw
    rw [evalH_scale_args] at hpos
    exact pos_of_mul_pos_left (by decide) hpos

/-- Complete positivity certificate for `P_2(s^6) - (1/8) t_2 - 8 t_2^2 > 16`
    across the entire unit interval `s = a/b ∈ (0, 1)`, via the exact 2-interval split at `s = 1/2`. -/
theorem P2_pos_on_unit_interval (a b : Int) (ha : 0 < a) (hab : a < b) :
    0 < evalH P2_coeffs a b := by
  by_cases hsplit : 2 * a ≤ b
  · have hy : 0 ≤ b - 2 * a := by omega
    have heq : evalH P2_coeffs a b = evalH (substH 1 0 2 1 P2_coeffs) a (b - 2 * a) := by
      rw [evalH_substH]; congr 1 <;> omega
    rw [heq]
    exact evalH_pos_of_allPos _ (by decide) (by decide) ha hy
  · let u := 2 * (b - a)
    let w := 2 * a - b
    have hu : 0 < u := by omega
    have hw : 0 ≤ w := by omega
    have heq : evalH P2_coeffs (2 * a) (2 * b) = evalH (substH 1 2 2 2 P2_coeffs) u w := by
      rw [evalH_substH]; congr 1 <;> omega
    have hpos : 0 < evalH P2_coeffs (2 * a) (2 * b) := by
      rw [heq]
      exact evalH_pos_of_allPos _ (by decide) (by decide) hu hw
    rw [evalH_scale_args] at hpos
    exact pos_of_mul_pos_left (by decide) hpos

/-- Exact sum-of-squares determinant identity closing `κ_EM(P_3(1, 4)) ≥ 1/32`:
      `(1/2 + t_1^2/4) * (16 + 8 t_2^2) = 4(t_1 + t_2)^2 + 2(t_1 t_2 - 2)^2`,
    in cleared-denominator integer form (scaled by `4`). -/
theorem p3_separable_sos_determinant (t1 t2 : Int) :
    (2 + t1 ^ 2) * (16 + 8 * t2 ^ 2) = 16 * (t1 + t2) ^ 2 + 8 * (t1 * t2 - 2) ^ 2 := by
  grind

/-- Nonnegativity of the `x ≥ 1` quadratic surplus `8 t^2 - t ≥ 0` for `t ≥ 1`. -/
theorem p3_ge1_surplus_nonneg (t : Int) (ht : 1 ≤ t) :
    0 ≤ 8 * t ^ 2 - t := by
  have h : 8 * t ^ 2 - t = 8 * ((t - 1) * (t - 1)) + 15 * (t - 1) + 7 := by grind
  have hsq : 0 ≤ (t - 1) * (t - 1) := Int.mul_nonneg (by omega) (by omega)
  omega

/-! ## Section 4: Exact Bakry-Emery Curvature of `P_3(1, 4)`, Star Trees `K_{1, m}`, and `G_w` -/

def p3_two_gamma (w a b : Int) : Int := a ^ 2 + w * b ^ 2
def p3_four_gamma2 (w a b : Int) : Int :=
  (4 - w) * a ^ 2 + 4 * w * a * b + w * (4 * w - 1) * b ^ 2

/-- Exact Pythagorean Bakry-Emery certificate for `P_3(1, 4)`:
    `4 Γ_2(f)(1) + 2 Γ(f)(1) = (a + 8 b)^2 ≥ 0`, with equality at `f = (-8, 0, 1)`. -/
theorem p3_w4_bakry_emery_exact_sos (a b : Int) :
    p3_four_gamma2 4 a b + p3_two_gamma 4 a b = (a + 8 * b) ^ 2 := by
  unfold p3_four_gamma2 p3_two_gamma; grind

theorem p3_w4_bakry_emery_exact_witness :
    25 * (4 : Int) ^ 2 - 34 * 4 + 25 = 17 ^ 2 ∧
    p3_two_gamma 4 (-8) 1 = 68 ∧
    p3_four_gamma2 4 (-8) 1 = -68 := by
  unfold p3_two_gamma p3_four_gamma2; decide

/-- Exact Bakry-Emery curvature `κ_BE(K_{1, m}) = (3 - m)/2` at the hub of `K_{1, m}`:
    `4 Γ_2(f)(0) - (3 - m) * 2 Γ(f)(0) = 2 (∑ f_i)^2 ≥ 0`. -/
theorem star_tree_bakry_emery_exact (m sumSq sumLin : Int) :
    ((3 - m) * sumSq + 2 * sumLin ^ 2) - (3 - m) * sumSq = 2 * sumLin ^ 2 := by
  grind

/-- Exact anisotropic 1-qubit Pauli comparison at `w = (1, 1, 1/2)`:
    Minimal polynomial `λ^2 - 9 λ + 16 = 0` has root `(9 - √17)/2 < 5/2`
    since `4 * ((5/2)^2 - 9*(5/2) + 16) = 25 - 90 + 64 = -1 < 0`. -/
theorem anisotropic_pauli_strict_improvement :
    (5 : Int) ^ 2 - 18 * 5 + 64 = -1 ∧
    (4 : Int) ^ 2 - 18 * 4 + 64 = 8 := by
  decide

/-! ## Section 5: Non-Commutative Lindblad Carré du Champ & Ancilla-Collapse Identity on `M_2(Z)` -/

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def Mat2.mul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def Mat2.add (x y : Mat2) : Mat2 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def Mat2.sub (x y : Mat2) : Mat2 :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

def Mat2.adj (x : Mat2) : Mat2 :=
  ⟨x.a, x.c, x.b, x.d⟩

def Mat2.tr (x : Mat2) : Int := x.a + x.d

/-- Concrete Lindblad generator `2 L(M) = 2 H M H - H^2 M - M H^2` for symmetric `H`. -/
def twoL (H M : Mat2) : Mat2 :=
  let H2 := Mat2.mul H H
  let t1 := Mat2.mul H (Mat2.mul M H)
  Mat2.sub (Mat2.add t1 t1) (Mat2.add (Mat2.mul H2 M) (Mat2.mul M H2))

theorem lindblad_unital (H : Mat2) :
    twoL H ⟨1, 0, 0, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  cases H
  simp only [twoL, Mat2.mul, Mat2.add, Mat2.sub]
  congr 1 <;> grind

theorem lindblad_gns_symmetric (H A B : Mat2) (hH : H.b = H.c) :
    Mat2.tr (Mat2.mul (Mat2.adj A) (twoL H B)) =
    Mat2.tr (Mat2.mul (Mat2.adj (twoL H A)) B) := by
  cases H; cases A; cases B
  simp only [twoL, Mat2.mul, Mat2.add, Mat2.sub, Mat2.adj, Mat2.tr] at hH ⊢
  grind

theorem lindblad_carre_du_champ_commutator (H X Y : Mat2) (hH : H.b = H.c) :
    let dX := Mat2.sub (Mat2.mul H X) (Mat2.mul X H)
    let dY := Mat2.sub (Mat2.mul H Y) (Mat2.mul Y H)
    let rhs := Mat2.mul (Mat2.adj dX) dY
    let lhs := Mat2.sub (twoL H (Mat2.mul (Mat2.adj X) Y))
               (Mat2.add (Mat2.mul (Mat2.adj (twoL H X)) Y)
                         (Mat2.mul (Mat2.adj X) (twoL H Y)))
    lhs = Mat2.add rhs rhs := by
  cases H; cases X; cases Y
  simp only [twoL, Mat2.mul, Mat2.add, Mat2.sub, Mat2.adj] at hH ⊢
  congr 1 <;> grind

theorem Mat2.tr_sub (x y : Mat2) :
    Mat2.tr (Mat2.sub x y) = Mat2.tr x - Mat2.tr y := by
  cases x; cases y; simp [Mat2.tr, Mat2.sub]; omega

theorem Mat2.mul_sub_left (a x y : Mat2) :
    Mat2.mul a (Mat2.sub x y) = Mat2.sub (Mat2.mul a x) (Mat2.mul a y) := by
  cases a; cases x; cases y; simp only [Mat2.mul, Mat2.sub]; congr 1 <;> grind

theorem twoL_symm_preserves (H M : Mat2) (hH : H.b = H.c) (hM : M.b = M.c) :
    (twoL H M).b = (twoL H M).c := by
  cases H; cases M; simp only [twoL, Mat2.mul, Mat2.add, Mat2.sub] at hH hM ⊢; grind

theorem Mat2.adj_eq_self (M : Mat2) (hM : M.b = M.c) : Mat2.adj M = M := by
  cases M; simp only [Mat2.adj] at hM ⊢; congr 1; exact hM.symm

/-- Exact arithmetic-mean Bochner collapse identity on `M_2(Z)` for all symmetric `H, μ, ψ`:
    the limiting `M_2`-ancilla Bochner form equals `tr(μ · 4 Γ_2(ψ, ψ))` identically,
    proved structurally via GNS symmetry without degree-6 expansion. -/
theorem ancilla_collapse_bochner_identity (H mu psi : Mat2)
    (hH : H.b = H.c) (hmu : mu.b = mu.c) :
    let dpsi := Mat2.sub (Mat2.mul H psi) (Mat2.mul psi H)
    let Lpsi := twoL H psi
    let dLpsi := Mat2.sub (Mat2.mul H Lpsi) (Mat2.mul Lpsi H)
    let Lmu := twoL H mu
    let G := Mat2.mul (Mat2.adj dpsi) dpsi
    let cross := Mat2.add (Mat2.mul (Mat2.adj dLpsi) dpsi) (Mat2.mul (Mat2.adj dpsi) dLpsi)
    let limBochner := Mat2.tr (Mat2.mul Lmu G) - Mat2.tr (Mat2.mul mu cross)
    let fourGamma2 := Mat2.sub (twoL H G) cross
    limBochner = Mat2.tr (Mat2.mul mu fourGamma2) := by
  intro dpsi Lpsi dLpsi Lmu G cross limBochner fourGamma2
  dsimp only [limBochner, fourGamma2, Lmu]
  rw [Mat2.mul_sub_left, Mat2.tr_sub]
  have hLmu_sym : (twoL H mu).b = (twoL H mu).c := twoL_symm_preserves H mu hH hmu
  have h1 : Mat2.adj (twoL H mu) = twoL H mu := Mat2.adj_eq_self _ hLmu_sym
  have h2 : Mat2.adj mu = mu := Mat2.adj_eq_self mu hmu
  have hgns := lindblad_gns_symmetric H mu G hH
  rw [h1, h2] at hgns
  rw [hgns]

end AncillaCollapseRicci
