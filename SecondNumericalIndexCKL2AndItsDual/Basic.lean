/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexCKL2AndItsDual.Defs
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Basic Properties of `numericalRadius`, `quotientNorm`, `secondNumericalIndex`, and `dualOp`

Establishes:
- Seminorm properties of `numericalRadius` and nonnegativity, bounds and absolute homogeneity of `quotientNorm`;
- Isometric invariance `secondNumericalIndex_congr`;
- Small-`s` criterion (paper, §2) for bounding `numericalRadius`;
- Adjoint norm preservation `norm_dualOp` and elementary adjoint numerical-radius invariance
  `numericalRadius_dualOp : numericalRadius (dualOp T) = numericalRadius T`;
- KLMM Lemma 5.3 (`secondNumericalIndex_ge_dual_of_skew_surj`).
-/

@[expose] public section

namespace SecondNumericalIndexCKL2AndItsDual

section Basic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem normingPair_apply_le (T : X →L[ℝ] X) {x : X} {f : StrongDual ℝ X}
    (h : IsNormingPair x f) : |f (T x)| ≤ ‖T‖ := by
  have hf := f.le_opNorm (T x)
  have hx := T.le_opNorm x
  rw [Real.norm_eq_abs, h.2.1, one_mul] at hf
  rw [h.1, mul_one] at hx
  exact hf.trans hx

theorem numericalRadius_nonneg (T : X →L[ℝ] X) : 0 ≤ numericalRadius T :=
  Real.sSup_nonneg fun _ ⟨_, _, _, ha⟩ => ha ▸ abs_nonneg _

theorem le_numericalRadius (T : X →L[ℝ] X) {x : X} {f : StrongDual ℝ X}
    (h : IsNormingPair x f) : |f (T x)| ≤ numericalRadius T := by
  apply le_csSup
  · exact ⟨‖T‖, fun _ ⟨_, _, hy, ha⟩ => ha ▸ normingPair_apply_le T hy⟩
  · exact ⟨x, f, h, rfl⟩

theorem numericalRadius_le_of {T : X →L[ℝ] X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x f, IsNormingPair x f → |f (T x)| ≤ C) : numericalRadius T ≤ C := by
  unfold numericalRadius
  by_cases hne : {a : ℝ | ∃ (x : X) (f : StrongDual ℝ X), IsNormingPair x f ∧ a = |f (T x)|}.Nonempty
  · exact csSup_le hne fun _ ⟨x, f, hx, ha⟩ => ha ▸ h x f hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hC

theorem numericalRadius_le_norm (T : X →L[ℝ] X) : numericalRadius T ≤ ‖T‖ :=
  numericalRadius_le_of (norm_nonneg T) fun _ _ h => normingPair_apply_le T h

theorem numericalRadius_zero : numericalRadius (0 : X →L[ℝ] X) = 0 :=
  le_antisymm (numericalRadius_le_of le_rfl fun _ _ _ => by simp) (numericalRadius_nonneg _)

theorem numericalRadius_add_le (S T : X →L[ℝ] X) :
    numericalRadius (S + T) ≤ numericalRadius S + numericalRadius T := by
  refine numericalRadius_le_of
    (add_nonneg (numericalRadius_nonneg S) (numericalRadius_nonneg T)) fun x f h => ?_
  rw [add_apply, map_add]
  exact (abs_add_le _ _).trans (add_le_add (le_numericalRadius S h) (le_numericalRadius T h))

theorem numericalRadius_smul_le (c : ℝ) (T : X →L[ℝ] X) :
    numericalRadius (c • T) ≤ |c| * numericalRadius T := by
  refine numericalRadius_le_of
    (mul_nonneg (abs_nonneg c) (numericalRadius_nonneg T)) fun x f h => ?_
  rw [smul_apply, map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (le_numericalRadius T h) (abs_nonneg c)

theorem numericalRadius_smul (c : ℝ) (T : X →L[ℝ] X) :
    numericalRadius (c • T) = |c| * numericalRadius T := by
  refine le_antisymm (numericalRadius_smul_le c T) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, zero_mul]
    exact numericalRadius_nonneg _
  · have h := numericalRadius_smul_le c⁻¹ (c • T)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
    have hc' : 0 < |c| := abs_pos.mpr hc
    calc |c| * numericalRadius T ≤ |c| * (|c|⁻¹ * numericalRadius (c • T)) :=
          mul_le_mul_of_nonneg_left h hc'.le
      _ = numericalRadius (c • T) := mul_inv_cancel_left₀ hc'.ne' _

theorem numericalRadius_neg (T : X →L[ℝ] X) : numericalRadius (-T) = numericalRadius T := by
  rw [← neg_one_smul ℝ T, numericalRadius_smul, abs_neg, abs_one, one_mul]

theorem quotientNorm_nonneg (T : X →L[ℝ] X) : 0 ≤ quotientNorm T :=
  Real.sInf_nonneg fun _ ⟨K, _, ha⟩ => ha ▸ norm_nonneg (T - K)

theorem quotientNorm_le {T K : X →L[ℝ] X} (hK : numericalRadius K = 0) :
    quotientNorm T ≤ ‖T - K‖ :=
  csInf_le ⟨0, fun _ ⟨S, _, ha⟩ => ha ▸ norm_nonneg (T - S)⟩ ⟨K, hK, rfl⟩

theorem quotientNorm_le_norm (T : X →L[ℝ] X) : quotientNorm T ≤ ‖T‖ := by
  simpa using quotientNorm_le (T := T) (K := 0) numericalRadius_zero

theorem le_quotientNorm {T : X →L[ℝ] X} {C : ℝ}
    (h : ∀ K : X →L[ℝ] X, numericalRadius K = 0 → C ≤ ‖T - K‖) : C ≤ quotientNorm T :=
  le_csInf ⟨‖T‖, 0, numericalRadius_zero, by simp⟩ fun _ ⟨K, hK, ha⟩ => ha ▸ h K hK

theorem numericalRadius_le_quotientNorm (T : X →L[ℝ] X) :
    numericalRadius T ≤ quotientNorm T := by
  refine le_quotientNorm fun K hK => ?_
  have h1 : numericalRadius T = numericalRadius ((T - K) + K) := by rw [sub_add_cancel]
  have h2 := numericalRadius_add_le (T - K) K
  have h3 := numericalRadius_le_norm (T - K)
  linarith

theorem quotientNorm_smul (c : ℝ) (T : X →L[ℝ] X) :
    quotientNorm (c • T) = |c| * quotientNorm T := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, abs_zero, zero_mul]
    refine le_antisymm ?_ (quotientNorm_nonneg _)
    simpa using quotientNorm_le (T := (0 : X →L[ℝ] X)) (K := 0) numericalRadius_zero
  · have hc' : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hc']
      refine le_quotientNorm fun K hK => ?_
      have hK' : numericalRadius (c • K) = 0 := by
        rw [numericalRadius_smul, hK, mul_zero]
      have hq := quotientNorm_le (T := c • T) hK'
      rw [← smul_sub, norm_smul, Real.norm_eq_abs] at hq
      exact (div_le_iff₀' hc').mpr hq
    · refine le_quotientNorm fun K hK => ?_
      have hK' : numericalRadius (c⁻¹ • K) = 0 := by
        rw [numericalRadius_smul, hK, mul_zero]
      have hq := quotientNorm_le (T := T) hK'
      have hmul : |c| * ‖T - c⁻¹ • K‖ = ‖c • T - K‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
      linarith [mul_le_mul_of_nonneg_left hq hc'.le]

theorem exists_normingPair [Nontrivial X] :
    ∃ (x : X) (f : StrongDual ℝ X), IsNormingPair x f := by
  obtain ⟨x, hx⟩ := exists_norm_eq X (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector' ℝ x
  exact ⟨x, f, hx, hf, hfx.trans hx⟩

theorem quotientNorm_id [Nontrivial X] :
    quotientNorm (ContinuousLinearMap.id ℝ X) = 1 := by
  refine le_antisymm ?_ ?_
  · calc quotientNorm (ContinuousLinearMap.id ℝ X) ≤ ‖ContinuousLinearMap.id ℝ X‖ :=
          quotientNorm_le_norm _
      _ = 1 := ContinuousLinearMap.norm_id
  · obtain ⟨x, f, h⟩ := exists_normingPair (X := X)
    refine le_quotientNorm fun K hK => ?_
    have hKf : f (K x) = 0 := abs_nonpos_iff.mp ((le_numericalRadius K h).trans_eq hK)
    have hle := normingPair_apply_le (ContinuousLinearMap.id ℝ X - K) h
    simpa [h.2.2, hKf] using hle

theorem secondNumericalIndex_nonneg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    0 ≤ secondNumericalIndex X :=
  Real.sInf_nonneg fun _ ⟨T, _, ha⟩ => ha ▸ numericalRadius_nonneg T

theorem secondNumericalIndex_le {T : X →L[ℝ] X} (hT : quotientNorm T = 1) :
    secondNumericalIndex X ≤ numericalRadius T :=
  csInf_le ⟨0, fun _ ⟨S, _, ha⟩ => ha ▸ numericalRadius_nonneg S⟩ ⟨T, hT, rfl⟩

theorem secondNumericalIndex_le_div {T : X →L[ℝ] X} (hpos : 0 < quotientNorm T) :
    secondNumericalIndex X ≤ numericalRadius T / quotientNorm T := by
  set q := quotientNorm T
  have h1 : quotientNorm (q⁻¹ • T) = 1 := by
    rw [quotientNorm_smul, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have h := secondNumericalIndex_le h1
  rw [numericalRadius_smul, abs_inv, abs_of_pos hpos, inv_mul_eq_div] at h
  exact h

theorem le_secondNumericalIndex [Nontrivial X] {c : ℝ}
    (h : ∀ T : X →L[ℝ] X, c * quotientNorm T ≤ numericalRadius T) :
    c ≤ secondNumericalIndex X := by
  refine le_csInf ⟨numericalRadius (ContinuousLinearMap.id ℝ X),
      ContinuousLinearMap.id ℝ X, quotientNorm_id, rfl⟩ ?_
  rintro a ⟨T, hT, rfl⟩
  have h' := h T
  rw [hT, mul_one] at h'
  exact h'

theorem secondNumericalIndex_mul_quotientNorm_le (T : X →L[ℝ] X) :
    secondNumericalIndex X * quotientNorm T ≤ numericalRadius T := by
  rcases (quotientNorm_nonneg T).eq_or_lt with hq | hq
  · rw [← hq, mul_zero]
    exact numericalRadius_nonneg T
  · exact (le_div_iff₀ hq).mp (secondNumericalIndex_le_div hq)

/-- Small-`s` quadratic criterion for `numericalRadius T ≤ a`. -/
theorem numericalRadius_le_of_norm_id_add_smul_le {T : X →L[ℝ] X} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hplus : ∀ s : ℝ, 0 < s →
      ‖ContinuousLinearMap.id ℝ X + s • T‖ ≤ Real.sqrt (1 + 2 * a * s + b * s ^ 2))
    (hminus : ∀ s : ℝ, 0 < s →
      ‖ContinuousLinearMap.id ℝ X - s • T‖ ≤ Real.sqrt (1 + 2 * a * s + b * s ^ 2)) :
    numericalRadius T ≤ a := by
  refine numericalRadius_le_of ha fun x f hpair => ?_
  by_contra hgt
  push Not at hgt
  set c := f (T x)
  set δ := |c| - a
  have hδ : 0 < δ := sub_pos.mpr hgt
  set s := δ / (b + 1)
  have hs : 0 < s := div_pos hδ (by linarith)
  have hrad : 0 ≤ 1 + 2 * a * s + b * s ^ 2 := by positivity
  have hstep : 1 + s * |c| ≤ Real.sqrt (1 + 2 * a * s + b * s ^ 2) := by
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc]
      have h1 := normingPair_apply_le (ContinuousLinearMap.id ℝ X + s • T) hpair
      have h2 : f ((ContinuousLinearMap.id ℝ X + s • T) x) = 1 + s * c := by
        simp [hpair.2.2, c]
      rw [h2] at h1
      exact (le_abs_self _).trans (h1.trans (hplus s hs))
    · push Not at hc
      rw [abs_of_neg hc]
      have h1 := normingPair_apply_le (ContinuousLinearMap.id ℝ X - s • T) hpair
      have h2 : f ((ContinuousLinearMap.id ℝ X - s • T) x) = 1 + s * (-c) := by
        simp [hpair.2.2, c, sub_eq_add_neg]
      rw [h2] at h1
      exact (le_abs_self _).trans (h1.trans (hminus s hs))
  have hsq : (1 + s * |c|) ^ 2 ≤ 1 + 2 * a * s + b * s ^ 2 := by
    calc (1 + s * |c|) ^ 2 ≤ (Real.sqrt (1 + 2 * a * s + b * s ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hstep 2
      _ = 1 + 2 * a * s + b * s ^ 2 := Real.sq_sqrt hrad
  have hlin : 2 * δ * s ≤ b * s ^ 2 := by
    have : 0 ≤ s ^ 2 * |c| ^ 2 := by positivity
    nlinarith
  have hdiv : 2 * δ ≤ b * s := by
    have : (2 * δ) * s ≤ (b * s) * s := by nlinarith
    exact le_of_mul_le_mul_right this hs
  have hbs : b * s < δ := by
    dsimp only [s]
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < b + 1)]
    nlinarith
  linarith

end Basic

section Isometry

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Conjugation by a linear isometric equivalence, as a linear isometric equivalence of
operator spaces. -/
noncomputable def conjOperator (e : X ≃ₗᵢ[ℝ] Y) : (X →L[ℝ] X) ≃ₗᵢ[ℝ] (Y →L[ℝ] Y) where
  toFun T := ((e : X →L[ℝ] Y).comp T).comp (e.symm : Y →L[ℝ] X)
  invFun S := ((e.symm : Y →L[ℝ] X).comp S).comp (e : X →L[ℝ] Y)
  map_add' T S := by ext y; simp
  map_smul' c T := by ext y; simp
  left_inv T := by ext x; simp
  right_inv S := by ext y; simp
  norm_map' T := by
    change ‖((e : X →L[ℝ] Y).comp T).comp (e.symm : Y →L[ℝ] X)‖ = ‖T‖
    rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
      ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]

theorem conjOperator_apply (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X) (y : Y) :
    conjOperator e T y = e (T (e.symm y)) := rfl

theorem numericalRadius_conjOperator (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X) :
    numericalRadius (conjOperator e T) = numericalRadius T := by
  unfold numericalRadius
  congr 1
  ext a
  constructor
  · rintro ⟨y, g, ⟨hy, hg, hgy⟩, rfl⟩
    refine ⟨e.symm y, g.comp (e : X →L[ℝ] Y), ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [e.symm.norm_map, hy]
    · rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, hg]
    · change g (e (e.symm y)) = 1
      rw [e.apply_symm_apply, hgy]
  · rintro ⟨x, f, ⟨hx, hf, hfx⟩, rfl⟩
    refine ⟨e x, f.comp (e.symm : Y →L[ℝ] X), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [e.norm_map, hx]
    · rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, hf]
    · change f (e.symm (e x)) = 1
      rw [e.symm_apply_apply, hfx]
    · change |f (T x)| = |f (e.symm (e (T (e.symm (e x)))))|
      rw [e.symm_apply_apply, e.symm_apply_apply]

theorem quotientNorm_conjOperator (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X) :
    quotientNorm (conjOperator e T) = quotientNorm T := by
  unfold quotientNorm
  congr 1
  ext a
  constructor
  · rintro ⟨K, hK, rfl⟩
    refine ⟨(conjOperator e).symm K, ?_, ?_⟩
    · rw [← numericalRadius_conjOperator e, LinearIsometryEquiv.apply_symm_apply]
      exact hK
    · rw [← LinearIsometryEquiv.norm_map (conjOperator e) (T - (conjOperator e).symm K),
        map_sub, LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨K, hK, rfl⟩
    refine ⟨conjOperator e K, ?_, ?_⟩
    · rw [numericalRadius_conjOperator]
      exact hK
    · rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem secondNumericalIndex_congr (e : X ≃ₗᵢ[ℝ] Y) :
    secondNumericalIndex X = secondNumericalIndex Y := by
  unfold secondNumericalIndex
  congr 1
  ext a
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨conjOperator e T, by rw [quotientNorm_conjOperator, hT],
      (numericalRadius_conjOperator e T).symm⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨(conjOperator e).symm S, ?_, ?_⟩
    · rw [← quotientNorm_conjOperator e, LinearIsometryEquiv.apply_symm_apply, hS]
    · rw [← numericalRadius_conjOperator e, LinearIsometryEquiv.apply_symm_apply]

end Isometry

section Dual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem dualOp_apply (T : X →L[ℝ] X) (f : StrongDual ℝ X) (x : X) :
    dualOp T f x = f (T x) := rfl

theorem dualOp_id :
    dualOp (ContinuousLinearMap.id ℝ X) = ContinuousLinearMap.id ℝ (StrongDual ℝ X) := by
  ext f x; rfl

theorem dualOp_add (S T : X →L[ℝ] X) : dualOp (S + T) = dualOp S + dualOp T := by
  ext f x; simp [dualOp_apply]

theorem dualOp_sub (S T : X →L[ℝ] X) : dualOp (S - T) = dualOp S - dualOp T := by
  ext f x; simp [dualOp_apply]

theorem dualOp_smul (c : ℝ) (T : X →L[ℝ] X) : dualOp (c • T) = c • dualOp T := by
  ext f x; simp [dualOp_apply]

theorem norm_dualOp (T : X →L[ℝ] X) : ‖dualOp T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun f => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg T) (norm_nonneg f))
      fun x => ?_
    calc ‖dualOp T f x‖ = ‖f (T x)‖ := rfl
      _ ≤ ‖f‖ * ‖T x‖ := f.le_opNorm (T x)
      _ ≤ ‖f‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg f)
      _ = ‖T‖ * ‖f‖ * ‖x‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (dualOp T)) fun x => ?_
    by_cases hTx : T x = 0
    · rw [hTx, norm_zero]
      exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg (dualOp T)) (norm_nonneg x)
    · obtain ⟨f, hf, hfx⟩ := exists_dual_vector ℝ (T x) (norm_ne_zero_iff.mpr hTx)
      have h1 : ‖T x‖ = ‖dualOp T f x‖ := by
        simp [dualOp_apply, hfx]
      calc ‖T x‖ = ‖dualOp T f x‖ := h1
        _ ≤ ‖dualOp T f‖ * ‖x‖ := (dualOp T f).le_opNorm x
        _ ≤ (‖dualOp T‖ * ‖f‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right ((dualOp T).le_opNorm f) (norm_nonneg x)
        _ = ‖dualOp T‖ * ‖x‖ := by rw [hf, mul_one]

/-- Canonical evaluation map `X → StrongDual ℝ (StrongDual ℝ X)` for proving `v(T) ≤ v(T*)`. -/
noncomputable def evalBidual (x : X) : StrongDual ℝ (StrongDual ℝ X) :=
  ContinuousLinearMap.apply ℝ ℝ x

theorem le_numericalRadius_dualOp (T : X →L[ℝ] X) :
    numericalRadius T ≤ numericalRadius (dualOp T) := by
  refine numericalRadius_le_of (numericalRadius_nonneg _) fun x f hpair => ?_
  have hΦnorm : ‖evalBidual x‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
      calc ‖evalBidual x g‖ = ‖g x‖ := rfl
        _ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
        _ = 1 * ‖g‖ := by rw [hpair.1, mul_one, one_mul]
    · have h1 := (evalBidual x).le_opNorm f
      change ‖f x‖ ≤ ‖evalBidual x‖ * ‖f‖ at h1
      rw [hpair.2.2, hpair.2.1, norm_one, mul_one] at h1
      exact h1
  have hdualPair : IsNormingPair f (evalBidual x) := ⟨hpair.2.1, hΦnorm, hpair.2.2⟩
  simpa [evalBidual, dualOp_apply] using le_numericalRadius (dualOp T) hdualPair

/-- Elementary norm-resolvent lower bound `(1 - s v(T)) ‖y‖ ≤ ‖(I ± s T) y‖`. -/
private theorem one_sub_smul_numericalRadius_le_norm (T : X →L[ℝ] X) (s : ℝ) (hs : 0 ≤ s) (y : X) :
    (1 - s * numericalRadius T) * ‖y‖ ≤ ‖(ContinuousLinearMap.id ℝ X + s • T) y‖ ∧
    (1 - s * numericalRadius T) * ‖y‖ ≤ ‖(ContinuousLinearMap.id ℝ X - s • T) y‖ := by
  by_cases hy : y = 0
  · simp [hy]
  · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    set u := ‖y‖⁻¹ • y
    have hnu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny.ne']
    have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hnu; norm_num at hnu
    obtain ⟨f, hf, hfu⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.mpr hu0)
    have hpair : IsNormingPair u f := ⟨hnu, hf, hfu.trans hnu⟩
    have hv : |f (T u)| ≤ numericalRadius T := le_numericalRadius T hpair
    have hstep1 : 1 - s * numericalRadius T ≤ ‖(ContinuousLinearMap.id ℝ X + s • T) u‖ := by
      have h1 := normingPair_apply_le (ContinuousLinearMap.id ℝ X + s • T) hpair
      have hle : f ((ContinuousLinearMap.id ℝ X + s • T) u) ≤
          ‖(ContinuousLinearMap.id ℝ X + s • T) u‖ := by
        calc f ((ContinuousLinearMap.id ℝ X + s • T) u)
            ≤ |f ((ContinuousLinearMap.id ℝ X + s • T) u)| := le_abs_self _
          _ = ‖f ((ContinuousLinearMap.id ℝ X + s • T) u)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f‖ * ‖(ContinuousLinearMap.id ℝ X + s • T) u‖ := f.le_opNorm _
          _ = ‖(ContinuousLinearMap.id ℝ X + s • T) u‖ := by rw [hf, one_mul]
      have heq : f ((ContinuousLinearMap.id ℝ X + s • T) u) = 1 + s * f (T u) := by
        simp [hpair.2.2]
      rw [heq] at hle
      have hneg : -numericalRadius T ≤ f (T u) := (abs_le.mp hv).1
      nlinarith
    have hstep2 : 1 - s * numericalRadius T ≤ ‖(ContinuousLinearMap.id ℝ X - s • T) u‖ := by
      have hle : f ((ContinuousLinearMap.id ℝ X - s • T) u) ≤
          ‖(ContinuousLinearMap.id ℝ X - s • T) u‖ := by
        calc f ((ContinuousLinearMap.id ℝ X - s • T) u)
            ≤ |f ((ContinuousLinearMap.id ℝ X - s • T) u)| := le_abs_self _
          _ = ‖f ((ContinuousLinearMap.id ℝ X - s • T) u)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f‖ * ‖(ContinuousLinearMap.id ℝ X - s • T) u‖ := f.le_opNorm _
          _ = ‖(ContinuousLinearMap.id ℝ X - s • T) u‖ := by rw [hf, one_mul]
      have heq : f ((ContinuousLinearMap.id ℝ X - s • T) u) = 1 - s * f (T u) := by
        simp [hpair.2.2]
      rw [heq] at hle
      have hpos : f (T u) ≤ numericalRadius T := (abs_le.mp hv).2
      nlinarith
    have hmul1 : ‖(ContinuousLinearMap.id ℝ X + s • T) u‖ * ‖y‖ =
        ‖(ContinuousLinearMap.id ℝ X + s • T) y‖ := by
      dsimp only [u]
      rw [map_smul, norm_smul, norm_inv, norm_norm, mul_comm, mul_inv_cancel_left₀ hny.ne']
    have hmul2 : ‖(ContinuousLinearMap.id ℝ X - s • T) u‖ * ‖y‖ =
        ‖(ContinuousLinearMap.id ℝ X - s • T) y‖ := by
      dsimp only [u]
      rw [map_smul, norm_smul, norm_inv, norm_norm, mul_comm, mul_inv_cancel_left₀ hny.ne']
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hstep1 hny.le],
           by nlinarith [mul_le_mul_of_nonneg_right hstep2 hny.le]⟩

end Dual

/-- Adjoint invariance of the numerical radius `v(T*) = v(T)` on every real normed space. -/
theorem numericalRadius_dualOp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] X) :
    numericalRadius (dualOp T) = numericalRadius T := by
  refine le_antisymm ?_ (le_numericalRadius_dualOp T)
  refine numericalRadius_le_of (numericalRadius_nonneg T) fun f Φ hpair => ?_
  by_contra hgt
  push Not at hgt
  set v := numericalRadius T
  set c := Φ (dualOp T f)
  set δ := |c| - v
  have hv0 : 0 ≤ v := numericalRadius_nonneg T
  have hδ : 0 < δ := sub_pos.mpr hgt
  set M := ‖T‖ ^ 2 + |c| * v + 1
  have hM : 0 < M := by positivity
  set s := min (1 / (2 * (v + 1))) (δ / (2 * M))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs1 : s * v < 1 := by
    have h1 : s ≤ 1 / (2 * (v + 1)) := min_le_left _ _
    have h2 : 1 / (2 * (v + 1)) * v < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hv0) h2
  have hden : 0 < 1 - s * v := sub_pos.mpr hs1
  have hnorm_bound :
      ‖ContinuousLinearMap.id ℝ X + s • T‖ ≤ (1 + s ^ 2 * ‖T‖ ^ 2) / (1 - s * v) ∧
      ‖ContinuousLinearMap.id ℝ X - s • T‖ ≤ (1 + s ^ 2 * ‖T‖ ^ 2) / (1 - s * v) := by
    constructor
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have hlow := (one_sub_smul_numericalRadius_le_norm T s hs.le
        ((ContinuousLinearMap.id ℝ X + s • T) x)).2
      have hprod : (ContinuousLinearMap.id ℝ X - s • T)
          ((ContinuousLinearMap.id ℝ X + s • T) x) = x - (s ^ 2) • (T (T x)) := by
        simp [map_add, map_smul, smul_add, sub_eq_add_neg, pow_two, mul_smul]
      rw [hprod] at hlow
      have hupp : ‖x - (s ^ 2) • (T (T x))‖ ≤ (1 + s ^ 2 * ‖T‖ ^ 2) * ‖x‖ := by
        calc ‖x - (s ^ 2) • (T (T x))‖ ≤ ‖x‖ + ‖(s ^ 2) • (T (T x))‖ := norm_sub_le _ _
          _ = ‖x‖ + s ^ 2 * ‖T (T x)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
          _ ≤ ‖x‖ + s ^ 2 * (‖T‖ * (‖T‖ * ‖x‖)) := by
              gcongr
              exact (T.le_opNorm (T x)).trans
                (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg T))
          _ = (1 + s ^ 2 * ‖T‖ ^ 2) * ‖x‖ := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀' hden]
      exact hlow.trans hupp
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have hlow := (one_sub_smul_numericalRadius_le_norm T s hs.le
        ((ContinuousLinearMap.id ℝ X - s • T) x)).1
      have hprod : (ContinuousLinearMap.id ℝ X + s • T)
          ((ContinuousLinearMap.id ℝ X - s • T) x) = x - (s ^ 2) • (T (T x)) := by
        simp [map_smul, sub_eq_add_neg, pow_two, mul_smul]
      rw [hprod] at hlow
      have hupp : ‖x - (s ^ 2) • (T (T x))‖ ≤ (1 + s ^ 2 * ‖T‖ ^ 2) * ‖x‖ := by
        calc ‖x - (s ^ 2) • (T (T x))‖ ≤ ‖x‖ + ‖(s ^ 2) • (T (T x))‖ := norm_sub_le _ _
          _ = ‖x‖ + s ^ 2 * ‖T (T x)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
          _ ≤ ‖x‖ + s ^ 2 * (‖T‖ * (‖T‖ * ‖x‖)) := by
              gcongr
              exact (T.le_opNorm (T x)).trans
                (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg T))
          _ = (1 + s ^ 2 * ‖T‖ ^ 2) * ‖x‖ := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀' hden]
      exact hlow.trans hupp
  have hstep : 1 + s * |c| ≤ (1 + s ^ 2 * ‖T‖ ^ 2) / (1 - s * v) := by
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc]
      have h1 := normingPair_apply_le (ContinuousLinearMap.id ℝ (StrongDual ℝ X) + s • dualOp T) hpair
      have h2 : Φ ((ContinuousLinearMap.id ℝ (StrongDual ℝ X) + s • dualOp T) f) = 1 + s * c := by
        simp [hpair.2.2, c]
      rw [h2] at h1
      have h3 : ‖ContinuousLinearMap.id ℝ (StrongDual ℝ X) + s • dualOp T‖ =
          ‖ContinuousLinearMap.id ℝ X + s • T‖ := by
        rw [← dualOp_id, ← dualOp_smul, ← dualOp_add, norm_dualOp]
      rw [h3] at h1
      exact (le_abs_self _).trans (h1.trans hnorm_bound.1)
    · push Not at hc
      rw [abs_of_neg hc]
      have h1 := normingPair_apply_le (ContinuousLinearMap.id ℝ (StrongDual ℝ X) - s • dualOp T) hpair
      have h2 : Φ ((ContinuousLinearMap.id ℝ (StrongDual ℝ X) - s • dualOp T) f) = 1 + s * (-c) := by
        simp [hpair.2.2, c, sub_eq_add_neg]
      rw [h2] at h1
      have h3 : ‖ContinuousLinearMap.id ℝ (StrongDual ℝ X) - s • dualOp T‖ =
          ‖ContinuousLinearMap.id ℝ X - s • T‖ := by
        rw [← dualOp_id, ← dualOp_smul, ← dualOp_sub, norm_dualOp]
      rw [h3] at h1
      exact (le_abs_self _).trans (h1.trans hnorm_bound.2)
  have hmul : (1 + s * |c|) * (1 - s * v) ≤ 1 + s ^ 2 * ‖T‖ ^ 2 :=
    (le_div_iff₀ hden).mp hstep
  have hlin : δ * s ≤ (M * s) * s := by
    have : δ * s ≤ (‖T‖ ^ 2 + |c| * v) * s ^ 2 := by nlinarith
    have : (‖T‖ ^ 2 + |c| * v) * s ^ 2 ≤ M * s ^ 2 := by
      dsimp only [M]; nlinarith
    nlinarith
  have hdiv : δ ≤ M * s := le_of_mul_le_mul_right hlin hs
  have hMs : M * s ≤ δ / 2 := by
    have hs2 : s ≤ δ / (2 * M) := min_le_right _ _
    calc M * s ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left hs2 hM.le
      _ = δ / 2 := by field_simp
  linarith

section DualSurj

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- KLMM Lemma 5.3: if every zero-numerical-radius operator on `X*` is the adjoint of a
zero-numerical-radius operator on `X`, then `n'(X*) ≤ n'(X)`. -/
theorem secondNumericalIndex_ge_dual_of_skew_surj [Nontrivial X]
    (hsurj : ∀ W : StrongDual ℝ X →L[ℝ] StrongDual ℝ X,
      numericalRadius W = 0 → ∃ S : X →L[ℝ] X, numericalRadius S = 0 ∧ dualOp S = W) :
    secondNumericalIndex (StrongDual ℝ X) ≤ secondNumericalIndex X := by
  refine le_secondNumericalIndex fun T => ?_
  have hqeq : quotientNorm (dualOp T) = quotientNorm T := by
    refine le_antisymm ?_ ?_
    · refine le_quotientNorm fun S hS => ?_
      have hS' : numericalRadius (dualOp S) = 0 := by rw [numericalRadius_dualOp, hS]
      calc quotientNorm (dualOp T) ≤ ‖dualOp T - dualOp S‖ := quotientNorm_le hS'
        _ = ‖dualOp (T - S)‖ := by rw [dualOp_sub]
        _ = ‖T - S‖ := norm_dualOp _
    · refine le_quotientNorm fun W hW => ?_
      obtain ⟨S, hS, rfl⟩ := hsurj W hW
      calc quotientNorm T ≤ ‖T - S‖ := quotientNorm_le hS
        _ = ‖dualOp (T - S)‖ := (norm_dualOp _).symm
        _ = ‖dualOp T - dualOp S‖ := by rw [dualOp_sub]
  calc secondNumericalIndex (StrongDual ℝ X) * quotientNorm T
      = secondNumericalIndex (StrongDual ℝ X) * quotientNorm (dualOp T) := by rw [hqeq]
    _ ≤ numericalRadius (dualOp T) := secondNumericalIndex_mul_quotientNorm_le (dualOp T)
    _ = numericalRadius T := numericalRadius_dualOp T

end DualSurj

end SecondNumericalIndexCKL2AndItsDual
