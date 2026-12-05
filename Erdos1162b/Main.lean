import Erdos1162b.Lower
import Erdos1162b.Upper

/-! Assembly of Theorem 1. -/

namespace Erdos1162b

open Filter Topology

/-- `n ≤ log₂ c` when `2^n ≤ c`. -/
lemma natCast_le_logb_of_two_pow_le {n c : ℕ} (h : 2 ^ n ≤ c) : (n : ℝ) ≤ Real.logb 2 c := by
  have h' : ((2 : ℝ) ^ n) ≤ (c : ℝ) := by exact_mod_cast h
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  calc (n : ℝ) = Real.logb 2 ((2 : ℝ) ^ n) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ ≤ Real.logb 2 c := Real.logb_le_logb_of_le (by norm_num) h2 h'

lemma one_le_f (n : ℕ) : 1 ≤ f n := by
  unfold f
  exact Nat.card_pos

lemma one_le_F {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 1 ≤ F x n := by
  unfold F
  have : Nonempty {H : Subgroup (Equiv.Perm (Fin n)) // (Nat.card H : ℝ) ≤ (2 : ℝ) ^ (x * n)} :=
    ⟨⟨⊥, by
      rw [Subgroup.card_bot, Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (by positivity)⟩⟩
  exact Nat.card_pos

lemma F_le_f (x : ℝ) (n : ℕ) : F x n ≤ f n := Finite.card_subtype_le _

lemma logb_F_div_f {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.logb 2 ((F x n : ℝ) / (f n : ℝ)) = Real.logb 2 (F x n) - Real.logb 2 (f n) := by
  have h1 : (F x n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := one_le_F hx n; omega)
  have h2 : (f n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := one_le_f n; omega)
  rw [Real.logb_div h1 h2]

/-- Lower bound on `log₂ f n` from the subgroups of order `2^(n/4)`. -/
lemma logb_f_lower (n : ℕ) (hn : 3 ≤ n) : (n : ℝ) ^ 2 / 16 - n / 2 ≤ Real.logb 2 (f n) := by
  have hsub : Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Nat.card H = 2 ^ (n / 4)} ≤ f n :=
    Finite.card_subtype_le _
  have h1 := two_pow_le_card_subgroups_order n (n / 4) (n / 2 - n / 4) (by omega)
  have h2 := natCast_le_logb_of_two_pow_le (h1.trans hsub)
  rw [Nat.cast_mul] at h2
  have hk : ((n : ℝ) - 3) / 4 ≤ ((n / 4 : ℕ) : ℝ) := by
    have h3 : n ≤ 4 * (n / 4) + 3 := by omega
    have h4 : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h3
    linarith
  have hm : ((n / 4 : ℕ) : ℝ) ≤ ((n / 2 - n / 4 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n / 4 ≤ n / 2 - n / 4)
  have hk0 : 0 ≤ ((n : ℝ) - 3) / 4 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e1 : ((n / 4 : ℕ) : ℝ) * ((n / 4 : ℕ) : ℝ) ≤
      ((n / 4 : ℕ) : ℝ) * ((n / 2 - n / 4 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  have e2 : (((n : ℝ) - 3) / 4) * (((n : ℝ) - 3) / 4) ≤
      ((n / 4 : ℕ) : ℝ) * ((n / 4 : ℕ) : ℝ) :=
    mul_le_mul hk hk hk0 (hk0.trans hk)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Lower bound on `log₂ F x n` from the subgroups of order `2^⌊y n⌋`, `y = min x (1/4)`. -/
lemma logb_F_lower {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 2 ≤ n) :
    (min x (1 / 4) / 2 - (min x (1 / 4)) ^ 2) * (n : ℝ) ^ 2 - n / 2 ≤ Real.logb 2 (F x n) := by
  set y := min x (1 / 4) with hy
  have hy0 : 0 ≤ y := le_min hx (by norm_num)
  have hyx : y ≤ x := min_le_left _ _
  have hy4 : y ≤ 1 / 4 := min_le_right _ _
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hyn0 : 0 ≤ y * n := mul_nonneg hy0 hn0
  have hyn4 : y * n ≤ 1 / 4 * n := mul_le_mul_of_nonneg_right hy4 hn0
  have hynx : y * n ≤ x * n := mul_le_mul_of_nonneg_right hyx hn0
  set k := ⌊y * n⌋₊ with hk
  have hkle : (k : ℝ) ≤ y * n := Nat.floor_le hyn0
  have hklt : y * n < k + 1 := Nat.lt_floor_add_one _
  have hk4 : 4 * k ≤ n := by
    have : ((4 * k : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  set m := n / 2 - k with hm
  have hkm : 2 * (k + m) ≤ n := by omega
  have h1 := two_pow_le_card_subgroups_order n k m hkm
  have hinj : Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Nat.card H = 2 ^ k} ≤ F x n := by
    unfold F
    refine Nat.card_le_card_of_injective (fun H => ⟨H.1, ?_⟩) ?_
    · rw [H.2, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hkle.trans hynx)
    · intro a b hab
      simp only [Subtype.mk.injEq] at hab
      exact Subtype.ext hab
  have h2 := natCast_le_logb_of_two_pow_le (h1.trans hinj)
  rw [Nat.cast_mul] at h2
  have hm' : ((n : ℝ) - 1) / 2 - y * n ≤ (m : ℝ) := by
    have h3 : n ≤ 2 * (n / 2) + 1 := by omega
    have h4 : k ≤ n / 2 := by omega
    have h5 : (m : ℝ) = ((n / 2 : ℕ) : ℝ) - k := by rw [hm, Nat.cast_sub h4]
    have h6 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h3
    linarith
  have hc : 0 ≤ ((n : ℝ) - 1) / 2 - y * n := by linarith
  have e1 : (k : ℝ) * (((n : ℝ) - 1) / 2 - y * n) ≤ k * m :=
    mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _)
  have e2 : (y * n - 1) * (((n : ℝ) - 1) / 2 - y * n) ≤ k * (((n : ℝ) - 1) / 2 - y * n) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  nlinarith

lemma limit_eq (x : ℝ) :
    -((max (1 / 4 - x) 0) ^ 2) = min x (1 / 4) / 2 - (min x (1 / 4)) ^ 2 - 1 / 16 := by
  rcases le_total x (1 / 4) with h | h
  · rw [max_eq_left (by linarith), min_eq_left h]; ring
  · rw [max_eq_right (by linarith), min_eq_right h]; norm_num

lemma tendsto_err (β : ℝ) :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) / n + β * ((n : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn']
    congr 1
    norm_num
  have := h1.add (h2.const_mul β)
  rwa [mul_zero, add_zero] at this

theorem theorem1_noKP : Theorem1_noKP := by
  intro hThm1 hProp87 x hx
  obtain ⟨β, hβ⟩ := id hThm1
  rw [limit_eq x]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower side
    have herr := (tendsto_err β).eventually (gt_mem_nhds (sub_pos.2 ha))
    filter_upwards [herr, eventually_ge_atTop 2] with n herrn hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hA := logb_F_lower hx n hn
    have hB : Real.logb 2 (f n) ≤ (n : ℝ) ^ 2 / 16 + β * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have hf := hβ n (by omega)
      have hfpos : (0 : ℝ) < f n := by exact_mod_cast one_le_f n
      calc Real.logb 2 (f n)
          ≤ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + β * (n : ℝ) ^ ((3 : ℝ) / 2))) :=
            Real.logb_le_logb_of_le (by norm_num) hfpos hf
        _ = _ := Real.logb_rpow (by norm_num) (by norm_num)
    rw [logb_F_div_f hx n, one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
    have e : (1 / 2 : ℝ) / n * (n : ℝ) ^ 2 = n / 2 := by field_simp
    have e' : (n : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ ((3 : ℝ) / 2) :=
      div_mul_cancel₀ _ (by positivity)
    have hlt : ((1 / 2 : ℝ) / n + β * ((n : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ 2)) * (n : ℝ) ^ 2 <
        (min x (1 / 4) / 2 - (min x (1 / 4)) ^ 2 - 1 / 16 - a) * (n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right herrn (by positivity)
    have hexp : ((1 / 2 : ℝ) / n + β * ((n : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ 2)) * (n : ℝ) ^ 2 =
        n / 2 + β * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [add_mul, e, mul_assoc, e']
    rw [hexp] at hlt
    nlinarith
  · -- upper side
    rcases le_or_gt x (1 / 4) with hx4 | hx4
    · rw [min_eq_left hx4] at hb
      have hε : 0 < (b - (x / 2 - x ^ 2 - 1 / 16)) / 3 := by linarith
      have hF := logb_F_upper hThm1 hProp87 x hx hx4 _ hε
      have herr : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) / n < (b - (x / 2 - x ^ 2 - 1 / 16)) / 3 :=
        (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).eventually (gt_mem_nhds hε)
      filter_upwards [hF, herr, eventually_ge_atTop 3] with n hFn herrn hn
      have hB := logb_f_lower n hn
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      rw [logb_F_div_f hx n, one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      have e : (1 / 2 : ℝ) / n * (n : ℝ) ^ 2 = n / 2 := by field_simp
      have h5 : (1 / 2 : ℝ) / n * (n : ℝ) ^ 2 < (b - (x / 2 - x ^ 2 - 1 / 16)) / 3 * (n : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right herrn (by positivity)
      rw [e] at h5
      have h6 : 0 < (b - (x / 2 - x ^ 2 - 1 / 16)) / 3 * (n : ℝ) ^ 2 := by positivity
      nlinarith
    · rw [min_eq_right hx4.le] at hb
      have hb0 : 0 < b := by linarith
      refine Eventually.of_forall fun n => ?_
      have hfpos : (0 : ℝ) < f n := by exact_mod_cast one_le_f n
      have hle : (F x n : ℝ) / (f n : ℝ) ≤ 1 :=
        (div_le_one hfpos).2 (by exact_mod_cast F_le_f x n)
      have hlog : Real.logb 2 ((F x n : ℝ) / (f n : ℝ)) ≤ 0 :=
        Real.logb_nonpos (by norm_num) (by positivity) hle
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog) hb0

theorem theorem1 : Theorem1 := fun hThm1 hProp87 _ => theorem1_noKP hThm1 hProp87

end Erdos1162b
