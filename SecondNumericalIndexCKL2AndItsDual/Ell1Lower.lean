/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexCKL2AndItsDual.ContinuousMapLower
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Headline Theorem 2(1): Universal Lower Bound `n'(ℓ₁(Γ, ℓ₂ᵈ)) ≥ 1 / √2` and Skew Characterization

Proves:
- Column upper bound for the operator norm on `Y = ℓ₁(Γ, ℓ₂ᵈ)` via `lp.hasSum_single`;
- Column state inequality for `‖u‖ = 1`, `|⟪u, symPart U_{jj} u⟫| + ∑'_{i ≠ j} ‖U_{ij} u‖ ≤ v(U)`;
- Skew-diagonal operator `W = diag(skewPart U_{jj})` lies in `Z(Y)`;
- Spectral-free elementary 2D diagonalization giving `‖U - W‖ ≤ √2 * v(U)`;
- `n'(ℓ₁(Γ, ℓ₂ᵈ)) ≥ 1 / √2` and `Z(ℓ₁(Γ, ℓ₂ᵈ)) = {diag(L_j) : L_j skew, sup ‖L_j‖ < ∞}`.
-/

@[expose] public section

namespace SecondNumericalIndexCKL2AndItsDual

section Ell1Helpers

variable {Γ : Type*} {d : ℕ}


theorem ell1_norm_eq_tsum (y : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) : ‖y‖ = ∑' i : Γ, ‖y i‖ := by
  have hp : (0 : ℝ) < (1 : ENNReal).toReal := by simp
  have h := lp.norm_eq_tsum_rpow hp y
  simpa using h

theorem ell1_summable_norm (y : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) : Summable (fun i : Γ => ‖y i‖) := by
  have hp : (0 : ℝ) < (1 : ENNReal).toReal := by simp
  simpa using (lp.memℓp y).summable hp

theorem ell1_hasSum_norm (y : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) : HasSum (fun i : Γ => ‖y i‖) ‖y‖ := by
  rw [ell1_norm_eq_tsum]
  exact (ell1_summable_norm y).hasSum

/-- Bounded diagonal operator `(diagOp L y) j = L j (y j)` on `ℓ₁(Γ, ℓ₂ᵈ)`. -/
noncomputable def ell1DiagOp (L : Γ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) {C : ℝ} (_hC : 0 ≤ C)
    (hL : ∀ j, ‖L j‖ ≤ C) : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 :=
  LinearMap.mkContinuous
    { toFun := fun y =>
        ⟨fun j => L j (y j),
          memℓp_gen (by
            simp only [ENNReal.toReal_one, Real.rpow_one]
            refine ((ell1_summable_norm y).mul_left C).of_nonneg_of_le
              (fun j => norm_nonneg _) fun j => ?_
            exact ((L j).le_opNorm (y j)).trans
              (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _)))⟩
      map_add' := fun x y => by apply lp.ext; funext j; exact map_add (L j) (x j) (y j)
      map_smul' := fun c x => by apply lp.ext; funext j; exact map_smul (L j) c (x j) }
    C
    (fun y => by
      change ‖(⟨fun j => L j (y j), _⟩ : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1)‖ ≤ C * ‖y‖
      rw [ell1_norm_eq_tsum, ell1_norm_eq_tsum, ← tsum_mul_left]
      have hs1 : Summable (fun j => ‖L j (y j)‖) := by
        refine ((ell1_summable_norm y).mul_left C).of_nonneg_of_le
          (fun j => norm_nonneg _) fun j =>
          ((L j).le_opNorm (y j)).trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))
      exact hs1.tsum_le_tsum
        (fun j => ((L j).le_opNorm (y j)).trans
          (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _)))
        ((ell1_summable_norm y).mul_left C))

theorem ell1DiagOp_apply (L : Γ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ j, ‖L j‖ ≤ C) (y : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) (j : Γ) :
    ell1DiagOp L hC hL y j = L j (y j) := rfl

/-- Any bounded skew-diagonal operator on `ℓ₁(Γ, ℓ₂ᵈ)` has zero numerical radius. -/
theorem numericalRadius_ell1DiagOp_eq_zero (L : Γ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ j, ‖L j‖ ≤ C) (hskew : ∀ j, IsSkewAdjoint (L j)) :
    numericalRadius (ell1DiagOp L hC hL) = 0 := by
  let W := ell1DiagOp L hC hL
  refine le_antisymm ?_ (numericalRadius_nonneg _)
  refine numericalRadius_le_of_norm_id_add_smul_le le_rfl (sq_nonneg C)
    (fun s hs => ?_) (fun s hs => ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
    rw [ell1_norm_eq_tsum, ell1_norm_eq_tsum, ← tsum_mul_left]
    have hrad : 0 ≤ 1 + 2 * 0 * s + C ^ 2 * s ^ 2 := by positivity
    refine (ell1_summable_norm _).tsum_le_tsum (fun j => ?_)
      ((ell1_summable_norm y).mul_left _)
    have hsq : ‖y j + s • L j (y j)‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖y j‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad, norm_add_sq_real, real_inner_smul_right,
        inner_self_eq_zero_of_isSkewAdjoint (hskew j), mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have hLj : ‖L j (y j)‖ ^ 2 ≤ (C * ‖y j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (((L j).le_opNorm (y j)).trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))) 2
      nlinarith [sq_nonneg s]
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖y j‖ := by positivity
    rw [add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.id_apply, ell1DiagOp_apply]
    nlinarith [norm_nonneg (y j + s • L j (y j))]
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
    rw [ell1_norm_eq_tsum, ell1_norm_eq_tsum, ← tsum_mul_left]
    have hrad : 0 ≤ 1 + 2 * 0 * s + C ^ 2 * s ^ 2 := by positivity
    refine (ell1_summable_norm _).tsum_le_tsum (fun j => ?_)
      ((ell1_summable_norm y).mul_left _)
    have hsq : ‖y j - s • L j (y j)‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖y j‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad, norm_sub_sq_real, real_inner_smul_right,
        inner_self_eq_zero_of_isSkewAdjoint (hskew j), mul_zero, mul_zero, sub_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have hLj : ‖L j (y j)‖ ^ 2 ≤ (C * ‖y j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (((L j).le_opNorm (y j)).trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))) 2
      nlinarith [sq_nonneg s]
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖y j‖ := by positivity
    rw [sub_apply, smul_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      ContinuousLinearMap.id_apply, ell1DiagOp_apply]
    nlinarith [norm_nonneg (y j - s • L j (y j))]

/-- Bounded linear functional `Λ_F(y) = ∑' i, ⟪F i, y i⟫` on `ℓ₁(Γ, ℓ₂ᵈ)` for bounded `F`. -/
noncomputable def ell1InnerDual (F : Γ → EuclideanSpace ℝ (Fin d)) {C : ℝ} (_hC : 0 ≤ C)
    (hF : ∀ i, ‖F i‖ ≤ C) : StrongDual ℝ (lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' i : Γ, inner ℝ (F i) (y i)
      map_add' := fun x y => by
        have hsx : Summable (fun i => inner ℝ (F i) (x i)) := by
          refine Summable.of_norm ?_
          refine ((ell1_summable_norm x).mul_left C).of_nonneg_of_le
            (fun i => norm_nonneg _) fun i => ?_
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _))
        have hsy : Summable (fun i => inner ℝ (F i) (y i)) := by
          refine Summable.of_norm ?_
          refine ((ell1_summable_norm y).mul_left C).of_nonneg_of_le
            (fun i => norm_nonneg _) fun i => ?_
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _))
        simp_rw [lp.coeFn_add, Pi.add_apply, inner_add_right]
        exact hsx.tsum_add hsy
      map_smul' := fun c x => by
        simp_rw [lp.coeFn_smul, Pi.smul_apply, real_inner_smul_right, RingHom.id_apply,
          smul_eq_mul]
        exact tsum_mul_left }
    C
    (fun y => by
      change ‖∑' i : Γ, inner ℝ (F i) (y i)‖ ≤ C * ‖y‖
      have hsn : Summable (fun i => ‖inner ℝ (F i) (y i)‖) := by
        refine ((ell1_summable_norm y).mul_left C).of_nonneg_of_le
          (fun i => norm_nonneg _) fun i => ?_
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _))
      calc ‖∑' i : Γ, inner ℝ (F i) (y i)‖
          ≤ ∑' i : Γ, ‖inner ℝ (F i) (y i)‖ := norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' i : Γ, C * ‖y i‖ :=
            hsn.tsum_le_tsum (fun i => by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _)))
              ((ell1_summable_norm y).mul_left C)
        _ = C * ‖y‖ := by rw [tsum_mul_left, ← ell1_norm_eq_tsum])

end Ell1Helpers

section Ell1Columns

variable {Γ : Type*} [DecidableEq Γ] {d : ℕ}

/-- Column operator norm bound on `ℓ₁(Γ, ℓ₂ᵈ)`: if `0 ≤ M` and `‖U (single j u)‖ ≤ M * ‖u‖` for all `j, u`,
then `‖U‖ ≤ M`. -/
theorem ell1_opNorm_le_of_single (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) {M : ℝ} (hM : 0 ≤ M)
    (hcol : ∀ (j : Γ) (u : EuclideanSpace ℝ (Fin d)), ‖U (lp.single 1 j u)‖ ≤ M * ‖u‖) :
    ‖U‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun y => ?_
  have hsum : HasSum (fun j : Γ => lp.single 1 j (y j)) y :=
    lp.hasSum_single ENNReal.one_ne_top y
  have hUsum : HasSum (fun j : Γ => U (lp.single 1 j (y j))) (U y) :=
    hsum.map U U.continuous
  have hnorm_sum : Summable (fun j : Γ => ‖U (lp.single 1 j (y j))‖) :=
    ((ell1_summable_norm y).mul_left M).of_nonneg_of_le
      (fun j => norm_nonneg _) (fun j => hcol j (y j))
  have hle1 : ‖U y‖ ≤ ∑' j : Γ, ‖U (lp.single 1 j (y j))‖ := by
    rw [← hUsum.tsum_eq]
    exact norm_tsum_le_tsum_norm hnorm_sum
  have hle2 : ∑' j : Γ, ‖U (lp.single 1 j (y j))‖ ≤ ∑' j : Γ, M * ‖y j‖ :=
    hnorm_sum.tsum_le_tsum (fun j => hcol j (y j)) ((ell1_summable_norm y).mul_left M)
  rw [tsum_mul_left, ← ell1_norm_eq_tsum] at hle2
  exact hle1.trans hle2

/-- Block matrix entry `U_{ij} u = (U (single 1 j u)) i`. -/
noncomputable def blockEntry (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) (i j : Γ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun u => U (lp.single 1 j u) i
      map_add' := fun u v => by
        have h : lp.single (E := fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 j (u + v) =
            lp.single 1 j u + lp.single 1 j v := by
          apply lp.ext; funext k; by_cases hk : k = j <;> simp [lp.single_apply, hk]
        rw [h, map_add]; rfl
      map_smul' := fun c u => by
        have h : lp.single (E := fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 j (c • u) = c • lp.single 1 j u := by
          apply lp.ext; funext k; by_cases hk : k = j <;> simp [lp.single_apply, hk]
        rw [h, map_smul]; rfl }
    ‖U‖
    (fun u => by
      let su : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 := lp.single 1 j u
      calc ‖U su i‖
          ≤ ‖U su‖ := lp.norm_apply_le_norm one_ne_zero (U su) i
        _ ≤ ‖U‖ * ‖su‖ := U.le_opNorm su
        _ = ‖U‖ * ‖u‖ := by rw [lp.norm_single (by simp)])

theorem norm_blockEntry_le (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) (i j : Γ) :
    ‖blockEntry U i j‖ ≤ ‖U‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg U) _

/-- Off-diagonal column seminorm `h_j(u) = ∑'_{i : Γ} (if i = j then 0 else ‖U_{ij} u‖)`. -/
private noncomputable def offDiagNorm (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) (j : Γ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' i : Γ, by classical exact if i = j then (0 : ℝ) else ‖U (lp.single 1 j u) i‖

private theorem offDiagNorm_summable (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) (j : Γ) (u : EuclideanSpace ℝ (Fin d)) :
    Summable (fun i : Γ => by classical exact if i = j then (0 : ℝ) else ‖U (lp.single 1 j u) i‖) := by
  classical
  refine (ell1_summable_norm (U (lp.single 1 j u))).of_nonneg_of_le
    (fun i => by split_ifs <;> positivity)
    (fun i => by split_ifs; exact norm_nonneg _; exact le_rfl)

private theorem offDiagNorm_add_le (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) (j : Γ) (u v : EuclideanSpace ℝ (Fin d)) :
    offDiagNorm U j (u + v) ≤ offDiagNorm U j u + offDiagNorm U j v := by
  classical
  dsimp only [offDiagNorm]
  rw [← (offDiagNorm_summable U j u).tsum_add (offDiagNorm_summable U j v)]
  refine (offDiagNorm_summable U j (u + v)).tsum_le_tsum (fun i => ?_)
    ((offDiagNorm_summable U j u).add (offDiagNorm_summable U j v))
  split_ifs
  · simp
  · have h : U (lp.single 1 j (u + v)) i = U (lp.single 1 j u) i + U (lp.single 1 j v) i :=
      map_add (blockEntry U i j) u v
    rw [h]
    exact norm_add_le _ _

private theorem offDiagNorm_smul (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) (j : Γ) (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    offDiagNorm U j (c • u) = |c| * offDiagNorm U j u := by
  classical
  dsimp only [offDiagNorm]
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  split_ifs
  · simp
  · have h : U (lp.single 1 j (c • u)) i = c • U (lp.single 1 j u) i :=
      map_smul (blockEntry U i j) c u
    rw [h, norm_smul, Real.norm_eq_abs]

/-- For `‖u‖ = 1`, the column state inequality gives `|⟪u, symPart U_{jj} u⟫| + offDiagNorm U j u ≤ v(U)`. -/
private theorem ell1_column_state_ineq (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) (j : Γ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    |inner ℝ u (symPart (blockEntry U j j) u)| + offDiagNorm U j u ≤ numericalRadius U := by
  classical
  set a := inner ℝ u (symPart (blockEntry U j j) u)
  set ε : ℝ := if 0 ≤ a then 1 else -1
  have hεabs : |ε| = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  have hεa : ε * a = |a| := by
    dsimp only [ε]
    split_ifs with ha
    · rw [one_mul, abs_of_nonneg ha]
    · push Not at ha; rw [neg_one_mul, abs_of_neg ha]
  let F : Γ → EuclideanSpace ℝ (Fin d) := fun i =>
    if i = j then u
    else
      let w := U (lp.single 1 j u) i
      if w = 0 then 0 else (ε * ‖w‖⁻¹) • w
  have hFnorm : ∀ i, ‖F i‖ ≤ 1 := by
    intro i
    dsimp only [F]
    split_ifs with hij hw
    · exact hu.le
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, hεabs, one_mul, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let Λ : StrongDual ℝ (lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) := ell1InnerDual F zero_le_one hFnorm
  have hx_norm : ‖lp.single (E := fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 j u‖ = 1 := by
    rw [lp.norm_single (by simp), hu]
  have hΛx : Λ (lp.single 1 j u) = 1 := by
    change ∑' i : Γ, inner ℝ (F i) ((lp.single (E := fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 j u) i) = 1
    rw [tsum_eq_single j]
    · simp only [F, ↓reduceIte, lp.single_apply, Pi.single_eq_same,
        real_inner_self_eq_norm_sq, hu, one_pow]
    · intro i hij
      simp [lp.single_apply, hij]
  have hΛnorm : ‖Λ‖ = 1 := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
    have h := Λ.le_opNorm (lp.single 1 j u)
    rw [hΛx, hx_norm, norm_one, mul_one] at h
    exact h
  have hpair : IsNormingPair (lp.single 1 j u) Λ := ⟨hx_norm, hΛnorm, hΛx⟩
  have hbound := le_numericalRadius U hpair
  have hval : Λ (U (lp.single 1 j u)) = ε * (|a| + offDiagNorm U j u) := by
    change ∑' i : Γ, inner ℝ (F i) (U (lp.single 1 j u) i) = ε * (|a| + offDiagNorm U j u)
    have hterm : ∀ i : Γ, inner ℝ (F i) (U (lp.single 1 j u) i) =
        (if i = j then a else 0) +
        ε * (if i = j then (0 : ℝ) else ‖U (lp.single 1 j u) i‖) := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [F, ↓reduceIte, mul_zero, add_zero]
        dsimp only [a]
        exact (inner_symPart_self (blockEntry U i i) u).symm
      · simp only [F, hij, ↓reduceIte, zero_add]
        set w := U (lp.single 1 j u) i
        by_cases hw : w = 0
        · simp [hw]
        · simp only [hw, ↓reduceIte, real_inner_smul_left, real_inner_self_eq_norm_sq]
          have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
          field_simp [hnw]
    simp_rw [hterm]
    have hs1 : Summable (fun i : Γ => if i = j then a else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := {j}) fun i hi => by
        simp [show i ≠ j from fun h => hi (Finset.mem_singleton.mpr h)]
    have hs2 : Summable (fun i : Γ => ε * (if i = j then (0 : ℝ) else ‖U (lp.single 1 j u) i‖)) :=
      (offDiagNorm_summable U j u).mul_left ε
    rw [hs1.tsum_add hs2, tsum_eq_single j (fun i hij => by simp [hij]), tsum_mul_left]
    simp only [↓reduceIte]
    have hεsq : ε * |a| = a := by
      dsimp only [ε]
      split_ifs with ha
      · rw [one_mul, abs_of_nonneg ha]
      · push Not at ha; rw [neg_one_mul, abs_of_neg ha, neg_neg]
    dsimp only [offDiagNorm]
    linarith [hεsq]
  have hoff_nn : 0 ≤ offDiagNorm U j u :=
    tsum_nonneg fun i => by dsimp only; split_ifs <;> positivity
  rw [hval, abs_mul, hεabs, one_mul, abs_of_nonneg (add_nonneg (abs_nonneg a) hoff_nn)] at hbound
  exact hbound

/-- Spectral-free elementary 2D diagonalization bound: if `S` is symmetric on `ℓ₂ᵈ` and
`|⟪v, S v⟫| + h v ≤ V` for all unit `v` (where `h` is a seminorm), then
`‖S u‖ + h u ≤ √2 * V` for all unit `u`. -/
private theorem sym_add_seminorm_le_sqrt_two {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {V : ℝ} (hV : 0 ≤ V)
    (hadd : ∀ x y, h (x + y) ≤ h x + h y)
    (hsmul : ∀ c x, h (c • x) = |c| * h x)
    (hstate : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → |inner ℝ v (symPart A v)| + h v ≤ V)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ‖symPart A u‖ + h u ≤ Real.sqrt 2 * V := by
  set S := symPart A
  set a := inner ℝ u (S u)
  set vperp := S u - a • u
  have horth : inner ℝ u vperp = 0 := by
    dsimp only [vperp]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one, sub_self]
  by_cases hv0 : vperp = 0
  · have hSu : S u = a • u := sub_eq_zero.mp hv0
    have hnorm : ‖S u‖ = |a| := by
      rw [hSu, norm_smul, Real.norm_eq_abs, hu, mul_one]
    have h1 : |a| + h u ≤ V := hstate u hu
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [hnorm]
    nlinarith
  · have hb_pos : 0 < ‖vperp‖ := norm_pos_iff.mpr hv0
    set b := ‖vperp‖
    set w := b⁻¹ • vperp
    have hnw : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb_pos.ne']
    have huw : inner ℝ u w = 0 := by
      dsimp only [w]; rw [real_inner_smul_right, horth, mul_zero]
    have hwu : inner ℝ w u = 0 := by rw [real_inner_comm, huw]
    have hSu_eq : S u = a • u + b • w := by
      dsimp only [w, vperp]
      rw [smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul]
      abel
    have hSu_norm_sq : ‖S u‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [hSu_eq, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, huw,
        mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, hu, hnw, mul_one, mul_one, sq_abs, sq_abs]
    have hwSu : inner ℝ w (S u) = b := by
      rw [hSu_eq, inner_add_right, real_inner_smul_right, hwu, mul_zero, zero_add,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hnw, one_pow, mul_one]
    have huSw : inner ℝ u (S w) = b := by
      rw [symPart_inner_comm, real_inner_comm, hwSu]
    set c := inner ℝ w (S w)
    set Δ := a - c
    set r := Real.sqrt (Δ ^ 2 + 4 * b ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = Δ ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
    have hΔ_le_r : |Δ| ≤ r := by
      have : Δ ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg b]
      have : |Δ| ^ 2 ≤ r ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg Δ]
    have hΔ_bounds := abs_le.mp hΔ_le_r
    set c₁ := Real.sqrt ((r + Δ) / (2 * r))
    set c₂ := Real.sqrt ((r - Δ) / (2 * r))
    have hc₁_nn : 0 ≤ c₁ := Real.sqrt_nonneg _
    have hc₂_nn : 0 ≤ c₂ := Real.sqrt_nonneg _
    have hc₁_sq : c₁ ^ 2 = (r + Δ) / (2 * r) :=
      Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
    have hc₂_sq : c₂ ^ 2 = (r - Δ) / (2 * r) :=
      Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
    have hsum_sq : c₁ ^ 2 + c₂ ^ 2 = 1 := by
      rw [hc₁_sq, hc₂_sq]
      field_simp [hr_pos.ne']
      ring
    have hdiff_sq : c₁ ^ 2 - c₂ ^ 2 = Δ / r := by
      rw [hc₁_sq, hc₂_sq]
      field_simp [hr_pos.ne']
      ring
    have hprod_eq : c₁ * c₂ = b / r := by
      have hsq : (c₁ * c₂) ^ 2 = (b / r) ^ 2 := by
        rw [mul_pow, hc₁_sq, hc₂_sq, div_pow]
        field_simp [hr_pos.ne']
        nlinarith [hr_sq]
      have hbr_nn : 0 ≤ b / r := div_nonneg hb_pos.le hr_pos.le
      nlinarith [mul_nonneg hc₁_nn hc₂_nn]
    set e₁ := c₁ • u + c₂ • w
    set e₂ := (-c₂) • u + c₁ • w
    have hne₁ : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by
        dsimp only [e₁]
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, huw,
          mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, hu, hnw, mul_one, mul_one, sq_abs, sq_abs]
        exact hsum_sq
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact h
      · linarith [norm_nonneg e₁]
    have hne₂ : ‖e₂‖ = 1 := by
      have hsq : ‖e₂‖ ^ 2 = 1 := by
        dsimp only [e₂]
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, huw,
          mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, hu, hnw, mul_one, mul_one, sq_abs, sq_abs, neg_sq]
        linarith [hsum_sq]
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact h
      · linarith [norm_nonneg e₂]
    have hu_decomp : u = c₁ • e₁ + (-c₂) • e₂ := by
      calc u = (1 : ℝ) • u + (0 : ℝ) • w := by simp
        _ = (c₁ ^ 2 + c₂ ^ 2) • u + (c₁ * c₂ + (-c₂) * c₁) • w := by
              rw [hsum_sq, show c₁ * c₂ + (-c₂) * c₁ = 0 by ring]
        _ = ((c₁ * c₁) • u + ((-c₂) * (-c₂)) • u) + ((c₁ * c₂) • w + ((-c₂) * c₁) • w) := by
              rw [show c₁ ^ 2 + c₂ ^ 2 = c₁ * c₁ + (-c₂) * (-c₂) by ring, add_smul, add_smul]
        _ = ((c₁ * c₁) • u + (c₁ * c₂) • w) + (((-c₂) * (-c₂)) • u + ((-c₂) * c₁) • w) := by abel
        _ = c₁ • (c₁ • u + c₂ • w) + (-c₂) • ((-c₂) • u + c₁ • w) := by
              simp only [smul_add, smul_smul]
        _ = c₁ • e₁ + (-c₂) • e₂ := rfl
    set lam₁ := inner ℝ e₁ (S e₁)
    set lam₂ := inner ℝ e₂ (S e₂)
    have hlam₁_eq : lam₁ = c₁ ^ 2 * a + 2 * c₁ * c₂ * b + c₂ ^ 2 * c := by
      dsimp only [lam₁, e₁]
      simp only [map_add, map_smul, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [huSw, hwSu]
      dsimp only [a, c]
      ring
    have hlam₂_eq : lam₂ = c₂ ^ 2 * a - 2 * c₁ * c₂ * b + c₁ ^ 2 * c := by
      dsimp only [lam₂, e₂]
      simp only [map_add, map_smul, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [huSw, hwSu]
      dsimp only [a, c]
      ring
    have hrel1 : c₁ * lam₁ = c₁ * a + c₂ * b := by
      rw [hlam₁_eq]
      have haux : c₁ * (c₁ ^ 2 * a + 2 * c₁ * c₂ * b + c₂ ^ 2 * c) - (c₁ * a + c₂ * b) =
          c₂ * (b * (c₁ ^ 2 - c₂ ^ 2) - (c₁ * c₂) * Δ) := by
        dsimp only [Δ]
        have h0 : c₁ ^ 2 + c₂ ^ 2 - 1 = 0 := by linarith [hsum_sq]
        have hd : c₁ * (c₁ ^ 2 * a + 2 * c₁ * c₂ * b + c₂ ^ 2 * c) - (c₁ * a + c₂ * b) -
            c₂ * (b * (c₁ ^ 2 - c₂ ^ 2) - (c₁ * c₂) * (a - c)) =
            (c₁ * a + c₂ * b) * (c₁ ^ 2 + c₂ ^ 2 - 1) := by ring
        rw [h0, mul_zero] at hd
        linarith
      rw [hdiff_sq, hprod_eq] at haux
      have hzero : b * (Δ / r) - b / r * Δ = 0 := by ring
      rw [hzero, mul_zero] at haux
      linarith
    have hrel2 : c₂ * lam₂ = c₂ * a - c₁ * b := by
      rw [hlam₂_eq]
      have haux : c₂ * (c₂ ^ 2 * a - 2 * c₁ * c₂ * b + c₁ ^ 2 * c) - (c₂ * a - c₁ * b) =
          c₁ * (b * (c₁ ^ 2 - c₂ ^ 2) - (c₁ * c₂) * Δ) := by
        dsimp only [Δ]
        have h0 : c₁ ^ 2 + c₂ ^ 2 - 1 = 0 := by linarith [hsum_sq]
        have hd : c₂ * (c₂ ^ 2 * a - 2 * c₁ * c₂ * b + c₁ ^ 2 * c) - (c₂ * a - c₁ * b) -
            c₁ * (b * (c₁ ^ 2 - c₂ ^ 2) - (c₁ * c₂) * (a - c)) =
            (c₂ * a - c₁ * b) * (c₁ ^ 2 + c₂ ^ 2 - 1) := by ring
        rw [h0, mul_zero] at hd
        linarith
      rw [hdiff_sq, hprod_eq] at haux
      have hzero : b * (Δ / r) - b / r * Δ = 0 := by ring
      rw [hzero, mul_zero] at haux
      linarith
    have hSu_bound : ‖S u‖ ≤ c₁ * |lam₁| + c₂ * |lam₂| := by
      have hsq : ‖S u‖ ^ 2 ≤ (c₁ * |lam₁| + c₂ * |lam₂|) ^ 2 := by
        have hpyth : (c₁ * lam₁) ^ 2 + (c₂ * lam₂) ^ 2 = a ^ 2 + b ^ 2 := by
          rw [hrel1, hrel2]
          calc (c₁ * a + c₂ * b) ^ 2 + (c₂ * a - c₁ * b) ^ 2
              = (c₁ ^ 2 + c₂ ^ 2) * (a ^ 2 + b ^ 2) := by ring
            _ = 1 * (a ^ 2 + b ^ 2) := by rw [hsum_sq]
            _ = a ^ 2 + b ^ 2 := one_mul _
        have h1 : (c₁ * |lam₁|) ^ 2 = (c₁ * lam₁) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
        have h2 : (c₂ * |lam₂|) ^ 2 = (c₂ * lam₂) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
        have hcross : 0 ≤ 2 * (c₁ * |lam₁|) * (c₂ * |lam₂|) := by positivity
        rw [hSu_norm_sq, ← hpyth, add_sq, h1, h2]
        linarith only [hcross]
      have hnn : 0 ≤ c₁ * |lam₁| + c₂ * |lam₂| := by positivity
      exact le_of_sq_le_sq hsq hnn
    have hhu_bound : h u ≤ c₁ * h e₁ + c₂ * h e₂ := by
      calc h u = h (c₁ • e₁ + (-c₂) • e₂) := by rw [← hu_decomp]
        _ ≤ h (c₁ • e₁) + h ((-c₂) • e₂) := hadd _ _
        _ = |c₁| * h e₁ + |-c₂| * h e₂ := by rw [hsmul, hsmul]
        _ = c₁ * h e₁ + c₂ * h e₂ := by rw [abs_neg, abs_of_nonneg hc₁_nn, abs_of_nonneg hc₂_nn]
    have hs1 := hstate e₁ hne₁
    have hs2 := hstate e₂ hne₂
    have hcs : c₁ + c₂ ≤ Real.sqrt 2 := by
      have hsq : (c₁ + c₂) ^ 2 ≤ 2 := by nlinarith only [hsum_sq, sq_nonneg (c₁ - c₂)]
      have hsq' : (c₁ + c₂) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hsq
      exact le_of_sq_le_sq hsq' (Real.sqrt_nonneg 2)
    have hcomb : ‖S u‖ + h u ≤ (c₁ + c₂) * V := by
      calc ‖S u‖ + h u ≤ c₁ * (|lam₁| + h e₁) + c₂ * (|lam₂| + h e₂) := by linarith
        _ ≤ c₁ * V + c₂ * V :=
            add_le_add (mul_le_mul_of_nonneg_left hs1 hc₁_nn) (mul_le_mul_of_nonneg_left hs2 hc₂_nn)
        _ = (c₁ + c₂) * V := by ring
    exact hcomb.trans (mul_le_mul_of_nonneg_right hcs hV)

/-- Skew-diagonal approximation `W = diag(skewPart U_{jj})` for `U : ℓ₁(Γ, ℓ₂ᵈ) →L ℓ₁(Γ, ℓ₂ᵈ)`. -/
noncomputable def ell1SkewDiag (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 :=
  ell1DiagOp (fun j => skewPart (blockEntry U j j)) (norm_nonneg U)
    (fun j => (norm_skewPart_le _).trans (norm_blockEntry_le U j j))

theorem ell1SkewDiag_apply (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1)
    (y : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) (i : Γ) :
    (ell1SkewDiag U y) i = skewPart (blockEntry U i i) (y i) := rfl

theorem numericalRadius_ell1SkewDiag_eq_zero (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) :
    numericalRadius (ell1SkewDiag U) = 0 :=
  numericalRadius_ell1DiagOp_eq_zero _ (norm_nonneg U) _ (fun _ => isSkewAdjoint_skewPart _)

/-- Key residual bound for Theorem 2(1): `‖U - ell1SkewDiag U‖ ≤ √2 * v(U)`. -/
theorem norm_sub_ell1SkewDiag_le (U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) :
    ‖U - ell1SkewDiag U‖ ≤ Real.sqrt 2 * numericalRadius U := by
  set V := numericalRadius U
  have hV : 0 ≤ V := numericalRadius_nonneg U
  refine ell1_opNorm_le_of_single (U - ell1SkewDiag U) (by positivity) fun j u => ?_
  by_cases hu0 : u = 0
  · subst hu0; simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  suffices hunit : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      ‖(U - ell1SkewDiag U) (lp.single 1 j v)‖ ≤ Real.sqrt 2 * V by
    set v := ‖u‖⁻¹ • u
    have hnv : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
    have h1 := hunit v hnv
    have hsingle : lp.single (E := fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 j v = ‖u‖⁻¹ • lp.single 1 j u := by
      apply lp.ext; funext k; by_cases hk : k = j <;> simp [lp.single_apply, hk, v]
    rw [hsingle, map_smul, norm_smul, norm_inv, norm_norm] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hnu.le
    rw [mul_comm ‖u‖⁻¹, mul_assoc, inv_mul_cancel₀ hnu.ne', mul_one] at h2
    exact h2
  intro v hv
  -- Split `‖(U - W)(single j v)‖ = ‖symPart U_{jj} v‖ + offDiagNorm U j v`.
  have hsplit : ‖(U - ell1SkewDiag U) (lp.single 1 j v)‖ =
      ‖symPart (blockEntry U j j) v‖ + offDiagNorm U j v := by
    rw [ell1_norm_eq_tsum]
    have hterm : ∀ i : Γ, ‖((U - ell1SkewDiag U) (lp.single 1 j v)) i‖ =
        (if i = j then ‖symPart (blockEntry U j j) v‖ else 0) +
        (if i = j then (0 : ℝ) else ‖U (lp.single 1 j v) i‖) := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, add_zero]
        have hdiag : ((U - ell1SkewDiag U) (lp.single 1 i v)) i =
            symPart (blockEntry U i i) v := by
          rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, ell1SkewDiag_apply,
            lp.single_apply, Pi.single_eq_same]
          change blockEntry U i i v - skewPart (blockEntry U i i) v = symPart (blockEntry U i i) v
          simp only [symPart, skewPart, sub_apply, smul_apply, add_apply]
          module
        rw [hdiag]
      · simp only [hij, ↓reduceIte, zero_add]
        have hoff : ((U - ell1SkewDiag U) (lp.single 1 j v)) i = U (lp.single 1 j v) i := by
          rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, ell1SkewDiag_apply,
            lp.single_apply, Pi.single_eq_of_ne hij, map_zero, sub_zero]
        rw [hoff]
    simp_rw [hterm]
    have hs1 : Summable (fun i : Γ => if i = j then ‖symPart (blockEntry U j j) v‖ else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := {j}) fun i hi => by
        simp [show i ≠ j from fun h => hi (Finset.mem_singleton.mpr h)]
    rw [hs1.tsum_add (offDiagNorm_summable U j v),
      tsum_eq_single j (fun i hij => by simp [hij])]
    simp only [↓reduceIte]
    rfl
  rw [hsplit]
  exact sym_add_seminorm_le_sqrt_two hV (offDiagNorm_add_le U j) (offDiagNorm_smul U j)
    (fun w hw => ell1_column_state_ineq U j hw) hv

end Ell1Columns

section Ell1Main

/-- Headline Theorem 2(1b): `√2` residual bound and skew-diagonal characterization of
`Z(ℓ₁(Γ, ℓ₂ᵈ))`. -/
theorem ell1_skew_characterization
    {Γ : Type*} [Nonempty Γ] {d : ℕ} (_hd : 2 ≤ d) :
    (∀ U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ]
        lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1,
      ∃ W : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ]
          lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1,
        numericalRadius W = 0 ∧ ‖U - W‖ ≤ Real.sqrt 2 * numericalRadius U) ∧
    (∀ U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ]
        lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1,
      numericalRadius U = 0 ↔
        ∃ L : Γ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
          (∃ C : ℝ, ∀ j, ‖L j‖ ≤ C) ∧
          (∀ j, IsSkewAdjoint (L j)) ∧
          ∀ y j, (U y) j = L j (y j)) := by
  classical
  refine ⟨fun U => ⟨ell1SkewDiag U, numericalRadius_ell1SkewDiag_eq_zero U,
      norm_sub_ell1SkewDiag_le U⟩, fun U => ⟨fun hU => ?_, ?_⟩⟩
  · have hnorm : ‖U - ell1SkewDiag U‖ ≤ 0 := by
      simpa [hU] using norm_sub_ell1SkewDiag_le U
    have hEq : U = ell1SkewDiag U := sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
    refine ⟨fun j => skewPart (blockEntry U j j),
      ⟨‖U‖, fun j => (norm_skewPart_le _).trans (norm_blockEntry_le U j j)⟩,
      fun j => isSkewAdjoint_skewPart _, fun y j => ?_⟩
    conv_lhs => rw [hEq]
    exact ell1DiagOp_apply _ _ _ y j
  · rintro ⟨L, ⟨C, hC⟩, hskew, hUeq⟩
    have hC' : 0 ≤ max C 0 := le_max_right _ _
    have hL' : ∀ j, ‖L j‖ ≤ max C 0 := fun j => (hC j).trans (le_max_left _ _)
    have hEq : U = ell1DiagOp L hC' hL' := by
      apply ContinuousLinearMap.ext; intro y; apply lp.ext; funext j
      exact hUeq y j
    rw [hEq]
    exact numericalRadius_ell1DiagOp_eq_zero L hC' hL' hskew

/-- Headline Theorem 2(1a): `n'(l1(Gamma, l2^d)) >= 1/sqrt(2)` for nonempty `Gamma`. -/
theorem secondNumericalIndex_ell1_ge_inv_sqrt_two
    {Γ : Type*} [Nonempty Γ] {d : ℕ} (hd : 2 ≤ d) :
    1 / Real.sqrt 2 ≤
      secondNumericalIndex (lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  have : Nontrivial (lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) := by
    obtain ⟨j₀⟩ := ‹Nonempty Γ›
    let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    refine ⟨⟨0, lp.single 1 j₀ v, fun h => ?_⟩⟩
    have h0 := congrArg (fun y : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 => (y j₀).ofLp ⟨0, by omega⟩) h
    simp [lp.single_apply, v] at h0
  refine le_secondNumericalIndex fun U => ?_
  have hq : quotientNorm U ≤ ‖U - ell1SkewDiag U‖ :=
    quotientNorm_le (numericalRadius_ell1SkewDiag_eq_zero U)
  have h2 := norm_sub_ell1SkewDiag_le U
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [one_div_mul_eq_div, div_le_iff₀ hsqrt]
  linarith

end Ell1Main

end SecondNumericalIndexCKL2AndItsDual
