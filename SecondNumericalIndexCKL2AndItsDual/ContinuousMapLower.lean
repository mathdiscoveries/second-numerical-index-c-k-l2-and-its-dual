/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexCKL2AndItsDual.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Headline Theorem 1(1): Constant-Field Skew Projection and `n'(C(K, ℓ₂ᵈ)) ≥ 1/2`

Proves:
- Construction of the constant-field operator `C(t) y = (T (const y)) t` and its skew part
  `D(t) = (1/2) (C(t) - C(t)†)`, norm continuity of `t ↦ D(t)`, and contractivity `‖M_D‖ ≤ ‖T‖`;
- `M_L ∈ Z(C(K, H))` for every continuous skew multiplier `L : C(K, H →L[ℝ] H)`;
- Spectral-free orthogonal bisector inequality: for symmetric `S = symPart A` and unit `u ⊥ w`, setting
  `e = (u + w) / √2`, `g = (u - w) / √2`,
  `2 ⟪w, (S + skew B) u⟫ = ⟪e, S e⟫ - ⟪g, S g⟫ + ⟪B† e, g⟫ - ⟪B† g, e⟫`;
- Localized Urysohn bump decomposition yielding `‖T - M_D‖ ≤ 2 v(T)`;
- Consequences: `n'(C(K, ℓ₂ᵈ)) ≥ 1/2`, `Z(C(K, ℓ₂ᵈ)) = {M_L : L continuous skew}`, and
  contractive linear projection `P(T) = M_D` onto `Z(C(K, ℓ₂ᵈ))`.
-/

@[expose] public section

namespace SecondNumericalIndexCKL2AndItsDual

section SkewHelpers

variable {d : ℕ}


theorem isSkewAdjoint_iff_adjoint_eq_neg (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsSkewAdjoint L ↔ ContinuousLinearMap.adjoint L = -L := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    exact h u v
  · intro h u v
    calc inner ℝ u (L v) = inner ℝ ((ContinuousLinearMap.adjoint L) u) v :=
          (ContinuousLinearMap.adjoint_inner_left L v u).symm
      _ = inner ℝ ((-L) u) v := by rw [h]
      _ = -inner ℝ (L u) v := by rw [neg_apply, inner_neg_left]

theorem inner_self_eq_zero_of_isSkewAdjoint {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : IsSkewAdjoint L) (u : EuclideanSpace ℝ (Fin d)) : inner ℝ u (L u) = 0 := by
  linarith [hL u u, real_inner_comm u (L u)]

/-- Symmetric part `(1/2) (A + A†)`. -/
noncomputable def symPart (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A)

/-- Skew-symmetric part `(1/2) (A - A†)`. -/
noncomputable def skewPart (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • (A - ContinuousLinearMap.adjoint A)

theorem isSkewAdjoint_skewPart (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : IsSkewAdjoint (skewPart A) := by
  intro u v
  simp only [skewPart, smul_apply, sub_apply,
    inner_smul_right, inner_smul_left, inner_sub_right, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
    RCLike.conj_to_real]
  ring

theorem skewPart_eq_self_of_isSkewAdjoint {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hL : IsSkewAdjoint L) :
    skewPart L = L := by
  have hadj := (isSkewAdjoint_iff_adjoint_eq_neg L).mp hL
  ext u
  simp only [skewPart, hadj, sub_neg_eq_add, smul_apply, add_apply]
  rw [← two_smul ℝ (L u), smul_smul]
  norm_num

theorem norm_skewPart_le (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : ‖skewPart A‖ ≤ ‖A‖ := by
  dsimp only [skewPart]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 : ‖A - ContinuousLinearMap.adjoint A‖ ≤ ‖A‖ + ‖ContinuousLinearMap.adjoint A‖ :=
    norm_sub_le _ _
  have h2 : ‖ContinuousLinearMap.adjoint A‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ A
  linarith

theorem symPart_inner_comm (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (symPart A v) = inner ℝ (symPart A u) v := by
  simp only [symPart, smul_apply, add_apply,
    inner_smul_right, inner_smul_left, inner_add_right, inner_add_left,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
    RCLike.conj_to_real]
  ring

theorem inner_symPart_self (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (symPart A u) = inner ℝ u (A u) := by
  simp only [symPart, smul_apply, add_apply,
    inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm (A u) u]
  ring

theorem adjoint_sub_skewPart_eq (A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ContinuousLinearMap.adjoint (A - skewPart (A + B)) = symPart A + skewPart B := by
  have h1 : A - skewPart (A + B) = symPart A - skewPart B := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [symPart, skewPart, sub_apply, smul_apply,
      add_apply, map_add, smul_add, smul_sub]
    module
  rw [h1, map_sub]
  have hsym : ContinuousLinearMap.adjoint (symPart A) = symPart A := by
    apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact symPart_inner_comm A u v
  have hskew : ContinuousLinearMap.adjoint (skewPart B) = -skewPart B :=
    (isSkewAdjoint_iff_adjoint_eq_neg _).mp (isSkewAdjoint_skewPart B)
  rw [hsym, hskew, sub_neg_eq_add]

/-- Spectral-free orthogonal bisector bound: for `S = symPart A` and `0 ≤ V`, if `|⟪v, S v⟫| + ‖B† v‖ ≤ V` for all unit `v`,
then `‖(S + skew B) u‖ ≤ |⟪u, S u⟫| + V` for every unit `u`. -/
theorem norm_sym_add_skew_le {A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {V : ℝ} (hV : 0 ≤ V)
    (hstate : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      |inner ℝ v (symPart A v)| + ‖(ContinuousLinearMap.adjoint B) v‖ ≤ V)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ‖(symPart A + skewPart B) u‖ ≤ |inner ℝ u (symPart A u)| + V := by
  set S := symPart A
  set R := skewPart B
  set y := (S + R) u
  set α := inner ℝ u (S u)
  set vperp := y - α • u
  have hα : inner ℝ u y = α := by
    dsimp only [y, α, S, R]
    rw [add_apply, inner_add_right,
      inner_self_eq_zero_of_isSkewAdjoint (isSkewAdjoint_skewPart B) u, add_zero]
  have horth : inner ℝ u vperp = 0 := by
    dsimp only [vperp]
    rw [inner_sub_right, hα, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one, sub_self]
  have hpyth : ‖y‖ ^ 2 = α ^ 2 + ‖vperp‖ ^ 2 := by
    have hsum : y = α • u + vperp := by dsimp only [vperp]; abel
    have hinner : inner ℝ (α • u) vperp = 0 := by
      rw [real_inner_smul_left, horth, mul_zero]
    rw [hsum, norm_add_sq_real, hinner, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hu,
      mul_one, sq_abs]
  have hvperp_le : ‖vperp‖ ≤ V := by
    by_cases hv0 : vperp = 0
    · rw [hv0, norm_zero]; exact hV
    · have hnv : 0 < ‖vperp‖ := norm_pos_iff.mpr hv0
      set w := ‖vperp‖⁻¹ • vperp
      have hnw : ‖w‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
      have huw : inner ℝ u w = 0 := by
        dsimp only [w]; rw [real_inner_smul_right, horth, mul_zero]
      have hwu : inner ℝ w u = 0 := by rw [real_inner_comm, huw]
      have hwy : inner ℝ w y = ‖vperp‖ := by
        have hsum : y = α • u + vperp := by dsimp only [vperp]; abel
        rw [hsum, inner_add_right, real_inner_smul_right, hwu, mul_zero, zero_add]
        dsimp only [w]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hnv.ne']
      -- Orthogonal bisectors `e = (u + w) / √2` and `g = (u - w) / √2`
      set c := (1 / Real.sqrt 2 : ℝ)
      have hc2 : c ^ 2 = 1 / 2 := by
        dsimp only [c]
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      set e := c • (u + w)
      set g := c • (u - w)
      have hne : ‖e‖ = 1 := by
        have hsq : ‖e‖ ^ 2 = 1 := by
          dsimp only [e]
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc2, norm_add_sq_real, hu, hnw, huw]
          ring
        nlinarith [norm_nonneg e]
      have hng : ‖g‖ = 1 := by
        have hsq : ‖g‖ ^ 2 = 1 := by
          dsimp only [g]
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc2, norm_sub_sq_real, hu, hnw, huw]
          ring
        nlinarith [norm_nonneg g]
      -- Exact bisector identity:
      -- `2 ⟪w, S u⟫ = ⟪e, S e⟫ - ⟪g, S g⟫`
      have hS_id : 2 * inner ℝ w (S u) = inner ℝ e (S e) - inner ℝ g (S g) := by
        have hScomm : inner ℝ u (S w) = inner ℝ w (S u) := by
          rw [symPart_inner_comm, real_inner_comm]
        dsimp only [e, g]
        simp only [map_smul, map_add, map_sub, inner_smul_left, inner_smul_right,
          inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          RCLike.conj_to_real]
        rw [hScomm]
        calc 2 * inner ℝ w (S u)
            = 4 * c ^ 2 * inner ℝ w (S u) := by rw [hc2]; ring
          _ = _ := by ring
      -- Exact bisector identity for `R = skewPart B`:
      -- `2 ⟪w, R u⟫ = ⟪B† e, g⟫ - ⟪B† g, e⟫`
      have hR_id : 2 * inner ℝ w (R u) =
          inner ℝ ((ContinuousLinearMap.adjoint B) e) g -
          inner ℝ ((ContinuousLinearMap.adjoint B) g) e := by
        have h1 : inner ℝ ((ContinuousLinearMap.adjoint B) e) g = inner ℝ e (B g) := by
          rw [ContinuousLinearMap.adjoint_inner_left]
        have h2 : inner ℝ ((ContinuousLinearMap.adjoint B) g) e = inner ℝ g (B e) := by
          rw [ContinuousLinearMap.adjoint_inner_left]
        rw [h1, h2]
        have hRdef : 2 * inner ℝ w (R u) = inner ℝ w (B u) - inner ℝ u (B w) := by
          dsimp only [R, skewPart]
          simp only [smul_apply, sub_apply,
            inner_smul_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
          rw [real_inner_comm (B w) u]
          ring
        rw [hRdef]
        dsimp only [e, g]
        simp only [map_smul, map_add, map_sub, inner_smul_left, inner_smul_right,
          inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          RCLike.conj_to_real]
        calc inner ℝ w (B u) - inner ℝ u (B w)
            = 2 * c ^ 2 * (inner ℝ w (B u) - inner ℝ u (B w)) := by rw [hc2]; ring
          _ = _ := by ring
      have h2v : 2 * ‖vperp‖ =
          (inner ℝ e (S e) - inner ℝ g (S g)) +
          (inner ℝ ((ContinuousLinearMap.adjoint B) e) g -
            inner ℝ ((ContinuousLinearMap.adjoint B) g) e) := by
        rw [← hwy]
        dsimp only [y]
        rw [add_apply, inner_add_right, mul_add, hS_id, hR_id]
      have hcs1 : |inner ℝ ((ContinuousLinearMap.adjoint B) e) g| ≤
          ‖(ContinuousLinearMap.adjoint B) e‖ := by
        simpa [hng] using abs_real_inner_le_norm ((ContinuousLinearMap.adjoint B) e) g
      have hcs2 : |inner ℝ ((ContinuousLinearMap.adjoint B) g) e| ≤
          ‖(ContinuousLinearMap.adjoint B) g‖ := by
        simpa [hne] using abs_real_inner_le_norm ((ContinuousLinearMap.adjoint B) g) e
      have hse := hstate e hne
      have hsg := hstate g hng
      have habs1 := abs_le.mp hcs1
      have habs2 := abs_le.mp hcs2
      have habs3 := le_abs_self (inner ℝ e (S e))
      have habs4 := neg_le_abs (inner ℝ g (S g))
      linarith
  have hsq : ‖y‖ ^ 2 ≤ (|α| + V) ^ 2 := by
    have h1 : ‖vperp‖ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvperp_le 2
    have h2 : 0 ≤ 2 * |α| * V := by positivity
    nlinarith [sq_abs α]
  have hle : ‖y‖ ≤ |α| + V := by
    nlinarith [norm_nonneg y, abs_nonneg α]
  exact hle

end SkewHelpers

section ContinuousMapTheorem1_1

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {d : ℕ}

/-- Multiplication operator `(M_L x) t = L t (x t)` on `C(K, ℓ₂ᵈ)` for continuous `L`. -/
noncomputable def mulOp (L : C(K, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d)) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun t => L t (x t),
          (isBoundedBilinearMap_apply.continuous).comp (L.continuous.prodMk x.continuous)⟩
      map_add' := fun x y => by ext t; simp
      map_smul' := fun c x => by ext t; simp }
    ‖L‖
    (fun x => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg x))).mpr fun t => ?_
      change ‖L t (x t)‖ ≤ ‖L‖ * ‖x‖
      calc ‖L t (x t)‖ ≤ ‖L t‖ * ‖x t‖ := (L t).le_opNorm (x t)
        _ ≤ ‖L‖ * ‖x‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm L t)
            (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg (x t)) (norm_nonneg L))

theorem mulOp_apply (L : C(K, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) (x : C(K, EuclideanSpace ℝ (Fin d))) (t : K) :
    mulOp L x t = L t (x t) := rfl

theorem norm_mulOp_le (L : C(K, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) : ‖mulOp L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

/-- Every continuous skew-symmetric multiplier lies in `Z(C(K, ℓ₂ᵈ))`. -/
theorem numericalRadius_mulOp_eq_zero {L : C(K, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hL : ∀ t, IsSkewAdjoint (L t)) : numericalRadius (mulOp L) = 0 := by
  refine le_antisymm ?_ (numericalRadius_nonneg _)
  refine numericalRadius_le_of_norm_id_add_smul_le le_rfl (sq_nonneg ‖mulOp L‖)
    (fun s hs => ?_) (fun s hs => ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun t => ?_
    have hsq : ‖x t + s • L t (x t)‖ ^ 2 ≤ (1 + ‖mulOp L‖ ^ 2 * s ^ 2) * ‖x‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, inner_self_eq_zero_of_isSkewAdjoint (hL t),
        mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have h1 : ‖x t‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x t) 2
      have h2 : ‖L t (x t)‖ ^ 2 ≤ (‖mulOp L‖ * ‖x‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc ‖L t (x t)‖ = ‖mulOp L x t‖ := rfl
          _ ≤ ‖mulOp L x‖ := ContinuousMap.norm_coe_le_norm _ t
          _ ≤ ‖mulOp L‖ * ‖x‖ := (mulOp L).le_opNorm x
      nlinarith [sq_nonneg s]
    have hrad : 0 ≤ 1 + 2 * 0 * s + ‖mulOp L‖ ^ 2 * s ^ 2 := by positivity
    have hsq' : ‖x t + s • L t (x t)‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 0 * s + ‖mulOp L‖ ^ 2 * s ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad]
      simpa using hsq
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + ‖mulOp L‖ ^ 2 * s ^ 2) * ‖x‖ := by positivity
    change ‖x t + s • L t (x t)‖ ≤ _
    nlinarith [norm_nonneg (x t + s • L t (x t))]
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun t => ?_
    have hsq : ‖x t - s • L t (x t)‖ ^ 2 ≤ (1 + ‖mulOp L‖ ^ 2 * s ^ 2) * ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, inner_self_eq_zero_of_isSkewAdjoint (hL t),
        mul_zero, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have h1 : ‖x t‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x t) 2
      have h2 : ‖L t (x t)‖ ^ 2 ≤ (‖mulOp L‖ * ‖x‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc ‖L t (x t)‖ = ‖mulOp L x t‖ := rfl
          _ ≤ ‖mulOp L x‖ := ContinuousMap.norm_coe_le_norm _ t
          _ ≤ ‖mulOp L‖ * ‖x‖ := (mulOp L).le_opNorm x
      nlinarith [sq_nonneg s]
    have hrad : 0 ≤ 1 + 2 * 0 * s + ‖mulOp L‖ ^ 2 * s ^ 2 := by positivity
    have hsq' : ‖x t - s • L t (x t)‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 0 * s + ‖mulOp L‖ ^ 2 * s ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad]
      simpa using hsq
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + ‖mulOp L‖ ^ 2 * s ^ 2) * ‖x‖ := by positivity
    change ‖x t - s • L t (x t)‖ ≤ _
    nlinarith [norm_nonneg (x t - s • L t (x t))]

/-- Constant-field map `y ↦ const_K y` as a bounded linear map `EuclideanSpace ℝ (Fin d) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))`. -/
noncomputable def constCLM (K : Type*) [TopologicalSpace K] [CompactSpace K] (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d)) :=
  LinearMap.mkContinuous
    { toFun := fun y => ContinuousMap.const K y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun y => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg y)).mpr fun _ => le_rfl)

/-- Point evaluation `x ↦ x t` as a bounded linear map `C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
noncomputable def evalPointCLM (t : K) : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun x => x t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      rw [one_mul]
      exact ContinuousMap.norm_coe_le_norm x t)

/-- Scalar-field multiplication `(ρ • x) s = ρ s • x s` as a continuous map `C(K, EuclideanSpace ℝ (Fin d))`. -/
noncomputable def smulField (ρ : C(K, ℝ)) (x : C(K, EuclideanSpace ℝ (Fin d))) : C(K, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun s => ρ s • x s, ρ.continuous.smul x.continuous⟩

/-- Localized evaluation operator `y ↦ (T (ρ • const y)) t` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def localizedOp (T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) (ρ : C(K, ℝ)) (t : K) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun y => T (smulField ρ (ContinuousMap.const K y)) t
      map_add' := fun y₁ y₂ => by
        have h : smulField ρ (ContinuousMap.const K (y₁ + y₂)) =
            smulField ρ (ContinuousMap.const K y₁) + smulField ρ (ContinuousMap.const K y₂) := by
          apply ContinuousMap.ext; intro s; exact smul_add (ρ s) y₁ y₂
        rw [h, map_add]; rfl
      map_smul' := fun c y => by
        have h : smulField ρ (ContinuousMap.const K (c • y)) =
            c • smulField ρ (ContinuousMap.const K y) := by
          apply ContinuousMap.ext; intro s; exact smul_comm (ρ s) c y
        rw [h, map_smul]; rfl }
    (‖T‖ * ‖ρ‖)
    (fun y => by
      have hsm : ‖smulField ρ (ContinuousMap.const K y)‖ ≤ ‖ρ‖ * ‖y‖ := by
        refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg ρ) (norm_nonneg y))).mpr fun s => ?_
        change ‖ρ s • y‖ ≤ ‖ρ‖ * ‖y‖
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm ρ s) (norm_nonneg y)
      calc ‖T (smulField ρ (ContinuousMap.const K y)) t‖
          ≤ ‖T (smulField ρ (ContinuousMap.const K y))‖ := ContinuousMap.norm_coe_le_norm _ t
        _ ≤ ‖T‖ * ‖smulField ρ (ContinuousMap.const K y)‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (‖ρ‖ * ‖y‖) := mul_le_mul_of_nonneg_left hsm (norm_nonneg T)
        _ = ‖T‖ * ‖ρ‖ * ‖y‖ := by ring)

/-- Constant-field operator `C(t) y = (T (const y)) t`. -/
noncomputable def constFieldOp (T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) (t : K) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (evalPointCLM t).comp (T.comp (constCLM K d))

theorem norm_constFieldOp_le (T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) (t : K) :
    ‖constFieldOp T t‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y => ?_
  calc ‖(T (ContinuousMap.const K y)) t‖ ≤ ‖T (ContinuousMap.const K y)‖ :=
        ContinuousMap.norm_coe_le_norm _ t
    _ ≤ ‖T‖ * ‖ContinuousMap.const K y‖ := T.le_opNorm _
    _ ≤ ‖T‖ * ‖y‖ := by
        gcongr
        exact (ContinuousMap.norm_le _ (norm_nonneg y)).mpr fun _ => le_rfl

/-- Norm continuity of `t ↦ constFieldOp T t` via explicit basis expansion on `Fin d`. -/
theorem continuous_constFieldOp (T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) :
    Continuous (constFieldOp T) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let col : Fin d → C(K, EuclideanSpace ℝ (Fin d)) :=
    fun i => T (ContinuousMap.const K (EuclideanSpace.single i (1 : ℝ)))
  have hsum_cont : Continuous (fun t : K => ∑ i : Fin d, ‖col i t - col i t₀‖) :=
    continuous_finsetSum Finset.univ fun i _ => ((col i).continuous.sub continuous_const).norm
  have hzero : (∑ i : Fin d, ‖col i t₀ - col i t₀‖) = 0 := by simp
  have hnhds : ∀ᶠ t in nhds t₀, (∑ i : Fin d, ‖col i t - col i t₀‖) < ε := by
    have ht := hsum_cont.tendsto t₀
    rw [hzero] at ht
    exact ht.eventually (gt_mem_nhds hε)
  refine hnhds.mono fun t ht => ?_
  rw [dist_eq_norm]
  have hle : ‖constFieldOp T t - constFieldOp T t₀‖ ≤ ∑ i : Fin d, ‖col i t - col i t₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ => norm_nonneg _) fun y => ?_
    have hy : y = ∑ i : Fin d, y.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    have hdiff : (constFieldOp T t - constFieldOp T t₀) y =
        ∑ i : Fin d, y.ofLp i • (col i t - col i t₀) := by
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, sub_apply]
      rfl
    rw [hdiff]
    calc ‖∑ i : Fin d, y.ofLp i • (col i t - col i t₀)‖
        ≤ ∑ i : Fin d, ‖y.ofLp i • (col i t - col i t₀)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖y.ofLp i‖ * ‖col i t - col i t₀‖ := by
          refine Finset.sum_congr rfl fun i _ => norm_smul _ _
      _ ≤ ∑ i : Fin d, ‖y‖ * ‖col i t - col i t₀‖ := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le y i) (norm_nonneg _)
      _ = (∑ i : Fin d, ‖col i t - col i t₀‖) * ‖y‖ := by
          rw [← Finset.mul_sum, mul_comm]
  exact hle.trans_lt ht

/-- Continuous skew-part field `D(t) = skewPart (constFieldOp T t)`. -/
noncomputable def skewField (T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) :
    C(K, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t => skewPart (constFieldOp T t), by
    have hc := continuous_constFieldOp T
    have hadj : Continuous (fun t => ContinuousLinearMap.adjoint (constFieldOp T t)) :=
      ContinuousLinearMap.adjoint.continuous.comp hc
    exact (continuous_const (y := (1 / 2 : ℝ))).smul (hc.sub hadj)⟩

theorem norm_skewField_le (T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) :
    ‖skewField T‖ ≤ ‖T‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg T)).mpr fun t => ?_
  exact (norm_skewPart_le _).trans (norm_constFieldOp_le T t)

/-- The contractive linear skew projection `P(T) = mulOp (skewField T)` on `L(C(K, ℓ₂ᵈ))`. -/
noncomputable def skewProjection (K : Type*) [TopologicalSpace K] [CompactSpace K] (d : ℕ) :
    (C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) →L[ℝ] (C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) :=
  letI : NormedAddCommGroup (C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) :=
    inferInstance
  letI : NormedSpace ℝ (C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) :=
    inferInstance
  LinearMap.mkContinuous
    ({ toFun := fun T => mulOp (skewField T)
       map_add' := fun T₁ T₂ => by
         apply ContinuousLinearMap.ext; intro x; apply ContinuousMap.ext; intro t
         change skewPart (constFieldOp (T₁ + T₂) t) (x t) =
           skewPart (constFieldOp T₁ t) (x t) + skewPart (constFieldOp T₂ t) (x t)
         have hC : constFieldOp (T₁ + T₂) t = constFieldOp T₁ t + constFieldOp T₂ t := by
           apply ContinuousLinearMap.ext; intro y; rfl
         rw [hC]
         simp only [skewPart, map_add, smul_apply,
           sub_apply, add_apply]
         module
       map_smul' := fun c T => by
         apply ContinuousLinearMap.ext; intro x; apply ContinuousMap.ext; intro t
         change skewPart (constFieldOp (c • T) t) (x t) = c • skewPart (constFieldOp T t) (x t)
         have hC : constFieldOp (c • T) t = c • constFieldOp T t := by
           apply ContinuousLinearMap.ext; intro y; rfl
         rw [hC]
         simp only [skewPart, map_smul, smul_apply, sub_apply]
         module } :
      (C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) →ₗ[ℝ]
      (C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))))
    1
    (fun T => by
      rw [one_mul]
      exact (norm_mulOp_le _).trans (norm_skewField_le T))

theorem norm_skewProjection_apply_le
    (T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) :
    ‖skewProjection K d T‖ ≤ ‖T‖ :=
  (norm_mulOp_le _).trans (norm_skewField_le T)

theorem numericalRadius_skewProjection_eq_zero (T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) :
    numericalRadius (skewProjection K d T) = 0 := by
  change numericalRadius (mulOp (skewField T)) = 0
  exact numericalRadius_mulOp_eq_zero fun t => isSkewAdjoint_skewPart (constFieldOp T t)

/-- Evaluation functional `φ_{t, v}(y) = ⟪v, y t⟫` on `C(K, EuclideanSpace ℝ (Fin d))`. -/
noncomputable def evalInnerDual (t : K) (v : EuclideanSpace ℝ (Fin d)) : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin d)) :=
  (innerSL ℝ v).comp (evalPointCLM t)

theorem norm_evalInnerDual_eq {t : K} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ‖evalInnerDual t v‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    change ‖inner ℝ v (y t)‖ ≤ ‖y‖
    rw [Real.norm_eq_abs]
    calc |inner ℝ v (y t)| ≤ ‖v‖ * ‖y t‖ := abs_real_inner_le_norm _ _
      _ = ‖y t‖ := by rw [hv, one_mul]
      _ ≤ ‖y‖ := ContinuousMap.norm_coe_le_norm y t
  · have h := (evalInnerDual t v).le_opNorm (ContinuousMap.const K v)
    have hconst : ‖ContinuousMap.const K v‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => hv.le
    have hval : evalInnerDual t v (ContinuousMap.const K v) = 1 := by
      change inner ℝ v v = 1
      rw [real_inner_self_eq_norm_sq, hv, one_pow]
    rw [hval, norm_one] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hconst)

/-- Core state inequality (paper, equation (3)): with `A = localizedOp T ρ t`, for a bump `ρ : C(K, ℝ)` with `0 ≤ ρ ≤ 1` and `ρ t = 1`,
`|⟪v, symPart A v⟫| + |⟪v, T((1-ρ) z) t⟫| ≤ v(T)` for all unit `v` and `‖z‖ ≤ 1`. -/
private theorem bump_state_ineq (T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d)))
    {t : K} {ρ : C(K, ℝ)} (hρ01 : ∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1) (hρt : ρ t = 1)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {z : C(K, EuclideanSpace ℝ (Fin d))} (hz : ‖z‖ ≤ 1) :
    |inner ℝ v (symPart (localizedOp T ρ t) v)| +
      |inner ℝ v (T (smulField (1 - ρ) z) t)| ≤ numericalRadius T := by
  let xPlus : C(K, EuclideanSpace ℝ (Fin d)) := smulField ρ (ContinuousMap.const K v) + smulField (1 - ρ) z
  let xMinus : C(K, EuclideanSpace ℝ (Fin d)) := smulField ρ (ContinuousMap.const K v) - smulField (1 - ρ) z
  have hxPlus_norm : ‖xPlus‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun s => ?_
      change ‖ρ s • v + (1 - ρ s) • z s‖ ≤ 1
      have h0 : 0 ≤ ρ s := (hρ01 s).1
      have h1 : 0 ≤ 1 - ρ s := sub_nonneg.mpr (hρ01 s).2
      have hzs : ‖z s‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm z s).trans hz
      calc ‖ρ s • v + (1 - ρ s) • z s‖
          ≤ ‖ρ s • v‖ + ‖(1 - ρ s) • z s‖ := norm_add_le _ _
        _ = ρ s * ‖v‖ + (1 - ρ s) * ‖z s‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg h0, abs_of_nonneg h1]
        _ ≤ ρ s * 1 + (1 - ρ s) * 1 := by rw [hv]; nlinarith
        _ = 1 := by ring
    · have ht := ContinuousMap.norm_coe_le_norm xPlus t
      have hxt : xPlus t = v := by
        change ρ t • v + (1 - ρ t) • z t = v
        rw [hρt]; simp
      rw [hxt, hv] at ht
      exact ht
  have hxMinus_norm : ‖xMinus‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun s => ?_
      change ‖ρ s • v - (1 - ρ s) • z s‖ ≤ 1
      have h0 : 0 ≤ ρ s := (hρ01 s).1
      have h1 : 0 ≤ 1 - ρ s := sub_nonneg.mpr (hρ01 s).2
      have hzs : ‖z s‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm z s).trans hz
      calc ‖ρ s • v - (1 - ρ s) • z s‖
          ≤ ‖ρ s • v‖ + ‖(1 - ρ s) • z s‖ := norm_sub_le _ _
        _ = ρ s * ‖v‖ + (1 - ρ s) * ‖z s‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg h0, abs_of_nonneg h1]
        _ ≤ ρ s * 1 + (1 - ρ s) * 1 := by rw [hv]; nlinarith
        _ = 1 := by ring
    · have ht := ContinuousMap.norm_coe_le_norm xMinus t
      have hxt : xMinus t = v := by
        change ρ t • v - (1 - ρ t) • z t = v
        rw [hρt]; simp
      rw [hxt, hv] at ht
      exact ht
  have hpairPlus : IsNormingPair xPlus (evalInnerDual t v) := by
    refine ⟨hxPlus_norm, norm_evalInnerDual_eq hv, ?_⟩
    change inner ℝ v (ρ t • v + (1 - ρ t) • z t) = 1
    rw [hρt]; simp [hv]
  have hpairMinus : IsNormingPair xMinus (evalInnerDual t v) := by
    refine ⟨hxMinus_norm, norm_evalInnerDual_eq hv, ?_⟩
    change inner ℝ v (ρ t • v - (1 - ρ t) • z t) = 1
    rw [hρt]; simp [hv]
  have hp := le_numericalRadius T hpairPlus
  have hm := le_numericalRadius T hpairMinus
  have hvalP : evalInnerDual t v (T xPlus) =
      inner ℝ v (symPart (localizedOp T ρ t) v) + inner ℝ v (T (smulField (1 - ρ) z) t) := by
    change inner ℝ v (T (smulField ρ (ContinuousMap.const K v) + smulField (1 - ρ) z) t) = _
    rw [map_add, ContinuousMap.add_apply, inner_add_right, inner_symPart_self]
    rfl
  have hvalM : evalInnerDual t v (T xMinus) =
      inner ℝ v (symPart (localizedOp T ρ t) v) - inner ℝ v (T (smulField (1 - ρ) z) t) := by
    change inner ℝ v (T (smulField ρ (ContinuousMap.const K v) - smulField (1 - ρ) z) t) = _
    rw [map_sub, ContinuousMap.sub_apply, inner_sub_right, inner_symPart_self]
    rfl
  rw [hvalP] at hp
  rw [hvalM] at hm
  have h1 := abs_le.mp hp
  have h2 := abs_le.mp hm
  rcases abs_cases (inner ℝ v (symPart (localizedOp T ρ t) v)) with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
    rcases abs_cases (inner ℝ v (T (smulField (1 - ρ) z) t)) with ⟨hB, _⟩ | ⟨hB, _⟩ <;>
    linarith

/-- Key residual bound (paper, §3, Step 4): `‖T - skewProjection K d T‖ ≤ 2 * numericalRadius T`. -/
theorem norm_sub_skewProjection_le [T2Space K]
    (T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) :
    ‖T - skewProjection K d T‖ ≤ 2 * numericalRadius T := by
  set V := numericalRadius T
  have hV : 0 ≤ V := numericalRadius_nonneg T
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
  by_cases hx0 : x = 0
  · simp [hx0]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  suffices hunit : ∀ y : C(K, EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ 1 → ‖(T - skewProjection K d T) y‖ ≤ 2 * V by
    have hy : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have h1 := hunit (‖x‖⁻¹ • x) hy
    rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hnx.le
    rw [mul_comm ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ hnx.ne', mul_one] at h2
    exact h2
  intro y hy
  refine (ContinuousMap.norm_le _ (by linarith)).mpr fun t => ?_
  set zt := ((T - skewProjection K d T) y) t
  by_cases hzt : zt = 0
  · rw [hzt, norm_zero]; linarith
  have hnzt : 0 < ‖zt‖ := norm_pos_iff.mpr hzt
  set u := ‖zt‖⁻¹ • zt
  have hnu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnzt.ne']
  have hinner_eq : inner ℝ u zt = ‖zt‖ := by
    dsimp only [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hnzt.ne']
  suffices hε : ∀ ε : ℝ, 0 < ε → ‖zt‖ ≤ 2 * V + ε * ‖T‖ by
    by_contra hgt
    push Not at hgt
    have hgap : 0 < ‖zt‖ - 2 * V := sub_pos.mpr hgt
    have h1 := hε ((‖zt‖ - 2 * V) / (2 * (‖T‖ + 1))) (by positivity)
    have h2 : (‖zt‖ - 2 * V) / (2 * (‖T‖ + 1)) * ‖T‖ < ‖zt‖ - 2 * V := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg T] : (0 : ℝ) < 2 * (‖T‖ + 1))]
      nlinarith [norm_nonneg T]
    linarith
  intro ε hε
  -- Construct Urysohn bump `ρ : C(K, ℝ)` with `ρ t = 1` and `ρ = 0` outside `{s | ‖y s - y t‖ < ε}`.
  let U : Set K := {s : K | ‖y s - y t‖ < ε}
  have hUopen : IsOpen U :=
    isOpen_lt (y.continuous.sub continuous_const).norm continuous_const
  have htU : t ∈ U := by simpa [U] using hε
  have hdisj : Disjoint Uᶜ ({t} : Set K) := by
    rw [Set.disjoint_singleton_right]
    exact fun h => h htU
  obtain ⟨ρ, hρ0, hρ1, hρIcc⟩ :=
    exists_continuous_zero_one_of_isClosed hUopen.isClosed_compl isClosed_singleton hdisj
  have hρt : ρ t = 1 := hρ1 (Set.mem_singleton t)
  have hρ01 : ∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1 := fun s => ⟨(hρIcc s).1, (hρIcc s).2⟩
  let A := localizedOp T ρ t
  let B := localizedOp T (1 - ρ) t
  have hAB : A + B = constFieldOp T t := by
    apply ContinuousLinearMap.ext; intro v
    have hsum : smulField ρ (ContinuousMap.const K v) +
        smulField (1 - ρ) (ContinuousMap.const K v) = ContinuousMap.const K v := by
      apply ContinuousMap.ext; intro s
      change ρ s • v + (1 - ρ s) • v = v
      rw [← add_smul, add_sub_cancel, one_smul]
    change T (smulField ρ (ContinuousMap.const K v)) t +
        T (smulField (1 - ρ) (ContinuousMap.const K v)) t = T (ContinuousMap.const K v) t
    rw [← ContinuousMap.add_apply, ← map_add, hsum]
  -- Establish the consequence of (3) for constant fields: `|⟪v, symPart A v⟫| + ‖B† v‖ ≤ V` for all unit `v`.
  have hstate : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      |inner ℝ v (symPart A v)| + ‖(ContinuousLinearMap.adjoint B) v‖ ≤ V := by
    intro v hv
    set w0 := (ContinuousLinearMap.adjoint B) v
    by_cases hw0 : w0 = 0
    · rw [hw0, norm_zero, add_zero]
      have h := bump_state_ineq T hρ01 hρt hv (z := 0) (by simp)
      linarith [abs_nonneg (inner ℝ v (T (smulField (1 - ρ) 0) t))]
    · have hnw0 : 0 < ‖w0‖ := norm_pos_iff.mpr hw0
      set w := ‖w0‖⁻¹ • w0
      have hnw : ‖w‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw0.ne']
      have hconstw : ‖ContinuousMap.const K w‖ ≤ 1 :=
        (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => hnw.le
      have h := bump_state_ineq T hρ01 hρt hv hconstw
      have hBw : inner ℝ v (T (smulField (1 - ρ) (ContinuousMap.const K w)) t) = ‖w0‖ := by
        change inner ℝ v (B w) = ‖w0‖
        rw [← ContinuousLinearMap.adjoint_inner_left]
        change inner ℝ w0 w = ‖w0‖
        dsimp only [w]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hnw0.ne']
      rw [hBw, abs_of_nonneg (norm_nonneg w0)] at h
      exact h
  -- Apply spectral-free bisector bound `norm_sym_add_skew_le` at `u`.
  have hbisect := norm_sym_add_skew_le hV hstate hnu
  -- Decomposition: `y = ρ • const(y t) + (1 - ρ) • y + ρ • (y - const(y t))`.
  let rem : C(K, EuclideanSpace ℝ (Fin d)) := smulField ρ (y - ContinuousMap.const K (y t))
  have hdecomp : y = smulField ρ (ContinuousMap.const K (y t)) +
      smulField (1 - ρ) y + rem := by
    apply ContinuousMap.ext; intro s
    change y s = ρ s • y t + (1 - ρ s) • y s + ρ s • (y s - y t)
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hrem_norm : ‖rem‖ ≤ ε := by
    refine (ContinuousMap.norm_le _ hε.le).mpr fun s => ?_
    change ‖ρ s • (y s - y t)‖ ≤ ε
    by_cases hsU : s ∈ U
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ01 s).1]
      have hlt : ‖y s - y t‖ ≤ ε := le_of_lt hsU
      calc ρ s * ‖y s - y t‖ ≤ 1 * ε := mul_le_mul (hρ01 s).2 hlt (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    · have h0 : ρ s = 0 := hρ0 hsU
      rw [h0, zero_smul, norm_zero]
      exact hε.le
  have hzt_eq : zt = (A - skewPart (constFieldOp T t)) (y t) +
      T (smulField (1 - ρ) y) t + T rem t := by
    dsimp only [zt]
    change (T y) t - (skewPart (constFieldOp T t)) (y t) = _
    have hTy : T y = T (smulField ρ (ContinuousMap.const K (y t))) +
        T (smulField (1 - ρ) y) + T rem := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_add]
    rw [hTy, ContinuousMap.add_apply, ContinuousMap.add_apply]
    change A (y t) + T (smulField (1 - ρ) y) t + T rem t -
        skewPart (constFieldOp T t) (y t) =
      (A (y t) - skewPart (constFieldOp T t) (y t)) +
        T (smulField (1 - ρ) y) t + T rem t
    abel
  have hterm1 : |inner ℝ u ((A - skewPart (constFieldOp T t)) (y t))| ≤
      |inner ℝ u (symPart A u)| + V := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← hAB, adjoint_sub_skewPart_eq]
    have hyt : ‖y t‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm y t).trans hy
    calc |inner ℝ ((symPart A + skewPart B) u) (y t)|
        ≤ ‖(symPart A + skewPart B) u‖ * ‖y t‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(symPart A + skewPart B) u‖ * 1 :=
          mul_le_mul_of_nonneg_left hyt (norm_nonneg _)
      _ = ‖(symPart A + skewPart B) u‖ := mul_one _
      _ ≤ |inner ℝ u (symPart A u)| + V := hbisect
  have hterm3 : |inner ℝ u (T rem t)| ≤ ε * ‖T‖ := by
    calc |inner ℝ u (T rem t)| ≤ ‖u‖ * ‖T rem t‖ := abs_real_inner_le_norm _ _
      _ = ‖T rem t‖ := by rw [hnu, one_mul]
      _ ≤ ‖T rem‖ := ContinuousMap.norm_coe_le_norm _ t
      _ ≤ ‖T‖ * ‖rem‖ := T.le_opNorm rem
      _ ≤ ‖T‖ * ε := mul_le_mul_of_nonneg_left hrem_norm (norm_nonneg T)
      _ = ε * ‖T‖ := mul_comm _ _
  have hstate_uy := bump_state_ineq T hρ01 hρt hnu hy
  rw [← hinner_eq, hzt_eq, inner_add_right, inner_add_right]
  have htri : inner ℝ u ((A - skewPart (constFieldOp T t)) (y t)) +
      inner ℝ u (T (smulField (1 - ρ) y) t) + inner ℝ u (T rem t) ≤
      |inner ℝ u ((A - skewPart (constFieldOp T t)) (y t))| +
      |inner ℝ u (T (smulField (1 - ρ) y) t)| + |inner ℝ u (T rem t)| := by
    linarith [le_abs_self (inner ℝ u ((A - skewPart (constFieldOp T t)) (y t))),
      le_abs_self (inner ℝ u (T (smulField (1 - ρ) y) t)),
      le_abs_self (inner ℝ u (T rem t))]
  linarith

end ContinuousMapTheorem1_1

/-- Headline Theorem 1(1b): contractive linear projection onto `Z(C(K, l2^d))`,
residual bound `‖T - P T‖ ≤ 2 v(T)`, and skew multiplier characterization. -/
theorem continuousMap_skew_projection
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    {d : ℕ} (_hd : 2 ≤ d) :
    (∃ P : (C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) →L[ℝ]
        (C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))),
      (∀ T, ‖P T‖ ≤ ‖T‖) ∧
      (∀ T, numericalRadius (P T) = 0) ∧
      (∀ T, numericalRadius T = 0 → P T = T) ∧
      (∀ T, ‖T - P T‖ ≤ 2 * numericalRadius T)) ∧
    (∀ T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d)),
      numericalRadius T = 0 ↔
        ∃ L : C(K, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
          (∀ t, IsSkewAdjoint (L t)) ∧ ∀ x t, T x t = L t (x t)) := by
  have hproj_fix : ∀ T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d)),
      numericalRadius T = 0 → skewProjection K d T = T := by
    intro T hT
    have hnorm : ‖T - skewProjection K d T‖ ≤ 0 := by
      simpa [hT] using norm_sub_skewProjection_le T
    have hzero : T - skewProjection K d T = 0 := by
      apply ContinuousLinearMap.ext; intro x
      have hx : ‖(T - skewProjection K d T) x‖ ≤ 0 := by
        calc ‖(T - skewProjection K d T) x‖
            ≤ ‖T - skewProjection K d T‖ * ‖x‖ := (T - skewProjection K d T).le_opNorm x
          _ ≤ 0 * ‖x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)
          _ = 0 := zero_mul _
      exact norm_le_zero_iff.mp hx
    exact (sub_eq_zero.mp hzero).symm
  refine ⟨⟨skewProjection K d, norm_skewProjection_apply_le, numericalRadius_skewProjection_eq_zero,
      hproj_fix, norm_sub_skewProjection_le⟩, fun T => ⟨fun hT => ?_, fun ⟨L, hL, hTeq⟩ => ?_⟩⟩
  · refine ⟨skewField T, fun t => isSkewAdjoint_skewPart (constFieldOp T t), fun x t => ?_⟩
    have hfix := hproj_fix T hT
    have hx := congrArg (fun S : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d)) => S x t) hfix.symm
    exact hx
  · have hTeq' : T = mulOp L := by
      apply ContinuousLinearMap.ext; intro x; apply ContinuousMap.ext; intro t
      exact hTeq x t
    rw [hTeq']
    exact numericalRadius_mulOp_eq_zero hL

/-- Headline Theorem 1(1a): `n'(C(K, l2^d)) >= 1/2` for nonempty compact Hausdorff `K`. -/
theorem secondNumericalIndex_continuousMap_ge_half
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    {d : ℕ} (hd : 2 ≤ d) :
    (1 / 2 : ℝ) ≤ secondNumericalIndex C(K, EuclideanSpace ℝ (Fin d)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), ?_⟩⟩
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp ⟨0, by omega⟩) h
    simp at h0
  have : Nontrivial C(K, EuclideanSpace ℝ (Fin d)) := by
    obtain ⟨v₁, v₂, hne⟩ := exists_pair_ne (EuclideanSpace ℝ (Fin d))
    refine ⟨⟨ContinuousMap.const K v₁, ContinuousMap.const K v₂, fun h => hne ?_⟩⟩
    obtain ⟨t₀⟩ := ‹Nonempty K›
    exact congrArg (fun f : C(K, EuclideanSpace ℝ (Fin d)) => f t₀) h
  refine le_secondNumericalIndex fun T => ?_
  have hq : quotientNorm T ≤ ‖T - skewProjection K d T‖ :=
    quotientNorm_le (numericalRadius_skewProjection_eq_zero T)
  have h2 := norm_sub_skewProjection_le T
  linarith

end SecondNumericalIndexCKL2AndItsDual

