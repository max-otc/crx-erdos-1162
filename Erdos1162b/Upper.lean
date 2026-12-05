import Erdos1162b.BlockCount

/-! Upper bound from [RoTr25, Proposition 8.7] with `Q_N = {G : |G| ≤ 2^(x N)}`. -/

namespace Erdos1162b

open Filter

namespace Upper

/-- `Q_N`: groups of order at most `2^(x N)`. -/
def SmallOrder (x : ℝ) (N : ℕ) (G : Type) [Group G] : Prop :=
  (Nat.card G : ℝ) ≤ (2 : ℝ) ^ (x * N)

lemma smallOrder_subQuotClosed (x : ℝ) (N : ℕ) : SubQuotClosed (SmallOrder x N) where
  iso := by
    intro G H _ _ _ e hG
    unfold SmallOrder at *
    rwa [← Nat.card_congr e.toEquiv]
  sub := by
    intro G _ hfin hG K
    unfold SmallOrder at *
    exact le_trans (by exact_mod_cast K.card_le_card_group) hG
  quot := by
    intro G _ hfin hG M _
    unfold SmallOrder at *
    have h : Nat.card (G ⧸ M) ≤ Nat.card G :=
      Nat.card_le_card_of_surjective (QuotientGroup.mk : G → G ⧸ M) QuotientGroup.mk_surjective
    exact le_trans (by exact_mod_cast h) hG

/-- The non-decreasing function `g_N` fed to [RoTr25, Proposition 8.7]. -/
noncomputable def gU (N : ℕ) (U : ℝ) : ℕ → ℝ :=
  fun j => if j ≤ N then U else U + (j.factorial : ℝ)

lemma gU_mono (N : ℕ) (U : ℝ) : Monotone (gU N U) := by
  intro a b hab
  simp only [gU]
  split_ifs with h1 h2 h2
  · exact le_refl U
  · have : (0 : ℝ) ≤ b.factorial := Nat.cast_nonneg _
    linarith
  · omega
  · have : (a.factorial : ℝ) ≤ b.factorial := by exact_mod_cast Nat.factorial_le hab
    linarith

/-- For `N ≥ 16`: `F x N ≤ 2^(ε/2 N² + U_N + κ N^(3/2))`. -/
lemma F_le_pointwise (x : ℝ)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) (ε : ℝ) (hε : 0 < ε) (C : ℕ) (κ : ℝ)
    (hP : ∀ Q : (∀ (G : Type) [Group G], Prop), SubQuotClosed Q →
      ∀ g : ℕ → ℝ, Monotone g →
        (∀ (t : ℕ) (d : Fin t → ℕ), (∀ i, 0 < d i ∧ d i < C) →
          ∀ G : (i : Fin t) → Subgroup (Equiv.Perm (Fin (d i))),
            (∀ i, MulAction.IsPretransitive (G i) (Fin (d i))) →
            (Nat.card {K : Subgroup ((i : Fin t) → G i) // Group.IsNilpotent K ∧ Q K} : ℝ) ≤
              (2 : ℝ) ^ (ε / 2 * ((∑ i, d i : ℕ) : ℝ) ^ 2 + g (∑ i, d i))) →
        ∀ n : ℕ, 16 ≤ n →
          (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Q H} : ℝ) ≤
            (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2 + g n + κ * (n : ℝ) ^ ((3 : ℝ) / 2)))
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ N : ℕ, ∀ (t : ℕ) (d : Fin t → ℕ), (∀ i, 0 < d i ∧ d i < C) → ∑ i, d i ≤ N →
      ∀ G : (i : Fin t) → Subgroup (Equiv.Perm (Fin (d i))),
        (Nat.card {H : Subgroup ((i : Fin t) → G i) //
            Group.IsSolvable H ∧ (Nat.card H : ℝ) ≤ 2 ^ (x * N)} : ℝ) ≤
          (2 : ℝ) ^ ((x / 2 - x ^ 2) * (N : ℝ) ^ 2 + K * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2)))
    (N : ℕ) (hN : 16 ≤ N) :
    (F x N : ℝ) ≤ (2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2 +
      ((x / 2 - x ^ 2) * (N : ℝ) ^ 2 + K * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2)) +
      κ * (N : ℝ) ^ ((3 : ℝ) / 2)) := by
  set U := (x / 2 - x ^ 2) * (N : ℝ) ^ 2 + K * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2) with hU
  have hU0 : 0 ≤ U := by
    have h1 : 0 ≤ x / 2 - x ^ 2 := by nlinarith
    have h2 : 0 ≤ K * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2) := mul_nonneg hK0 (by positivity)
    have h3 : 0 ≤ (x / 2 - x ^ 2) * (N : ℝ) ^ 2 := mul_nonneg h1 (by positivity)
    linarith
  have key := hP (SmallOrder x N) (smallOrder_subQuotClosed x N) (gU N U) (gU_mono N U) ?_ N hN
  · have hg : gU N U N = U := by simp [gU]
    rw [hg] at key
    exact key
  intro t d hd G _
  have hfin : Finite (Subgroup ((i : Fin t) → G i)) := inferInstance
  by_cases hj : ∑ i, d i ≤ N
  · have hg : gU N U (∑ i, d i) = U := by simp [gU, hj]
    rw [hg]
    have hinj : Nat.card {K : Subgroup ((i : Fin t) → G i) //
        Group.IsNilpotent K ∧ SmallOrder x N K} ≤
        Nat.card {H : Subgroup ((i : Fin t) → G i) //
          Group.IsSolvable H ∧ (Nat.card H : ℝ) ≤ 2 ^ (x * N)} := by
      refine Nat.card_le_card_of_injective
        (fun K => ⟨K.1, by have := K.2.1; exact ⟨inferInstance, K.2.2⟩⟩) ?_
      intro a b hab
      have h := congrArg Subtype.val hab
      exact Subtype.ext h
    calc _ ≤ (Nat.card {H : Subgroup ((i : Fin t) → G i) //
          Group.IsSolvable H ∧ (Nat.card H : ℝ) ≤ 2 ^ (x * N)} : ℝ) := by exact_mod_cast hinj
      _ ≤ (2 : ℝ) ^ U := hK N t d hd hj G
      _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : 0 ≤ ε / 2 * ((∑ i, d i : ℕ) : ℝ) ^ 2 := by positivity
          linarith
  · have hg : gU N U (∑ i, d i) = U + ((∑ i, d i).factorial : ℝ) := by simp [gU, hj]
    rw [hg]
    have h1 : Nat.card {K : Subgroup ((i : Fin t) → G i) //
        Group.IsNilpotent K ∧ SmallOrder x N K} ≤ Nat.card (Subgroup ((i : Fin t) → G i)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have h2 := card_subgroup_pi_le_f d G
    have h3 := BlockCount.f_le_two_pow_factorial (∑ i, d i)
    have h4 : Nat.card {K : Subgroup ((i : Fin t) → G i) //
        Group.IsNilpotent K ∧ SmallOrder x N K} ≤ 2 ^ (∑ i, d i).factorial := by omega
    calc _ ≤ ((2 ^ (∑ i, d i).factorial : ℕ) : ℝ) := by exact_mod_cast h4
      _ = (2 : ℝ) ^ (((∑ i, d i).factorial : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; push_cast; ring
      _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : 0 ≤ ε / 2 * ((∑ i, d i : ℕ) : ℝ) ^ 2 := by positivity
          linarith

/-- `c (N+1)^(3/2) ≤ (ε/2) N²` once `N ≥ 32 c² / ε²` and `N ≥ 1`. -/
lemma error_le (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) (N : ℕ) (hN1 : 1 ≤ N)
    (hNc : 32 * c ^ 2 / ε ^ 2 ≤ N) :
    c * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ ε / 2 * (N : ℝ) ^ 2 := by
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set r := Real.sqrt ((N : ℝ) + 1) with hr
  have hP : ((N : ℝ) + 1) ^ ((3 : ℝ) / 2) = ((N : ℝ) + 1) * r :=
    (BlockCount.rpow_three_halves_facts N).1
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hε2 : 0 < ε ^ 2 := by positivity
  have h32 : 32 * c ^ 2 ≤ (N : ℝ) * ε ^ 2 := (div_le_iff₀ hε2).mp hNc
  have h4 : 4 * c * r ≤ ε * N := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)]
    have : (4 * c * r) ^ 2 = 16 * c ^ 2 * ((N : ℝ) + 1) := by rw [mul_pow, hr2]; ring
    rw [this]
    nlinarith
  have hcr : 0 ≤ c * r := mul_nonneg hc hr0
  have e1 : ((N : ℝ) + 1) * (c * r) ≤ (2 * N) * (c * r) :=
    mul_le_mul_of_nonneg_right (by linarith) hcr
  have e2 : (2 * (N : ℝ)) * (c * r) ≤ (2 * N) * (ε * N / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [hP]
  nlinarith

end Upper

theorem logb_F_upper (hThm1 : RDT_Thm1_upper) (hProp87 : RDT_Prop87)
    (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.logb 2 (F x N : ℝ) ≤ (x / 2 - x ^ 2 + ε) * (N : ℝ) ^ 2 := by
  obtain ⟨C, κ, hP⟩ := hProp87 (ε / 2) (half_pos hε)
  obtain ⟨K0, hK0⟩ := card_solvable_subgroups_block_le hThm1 C x hx0 hx
  set K := max K0 0 with hKdef
  have hKnn : 0 ≤ K := le_max_right _ _
  have hK : ∀ N : ℕ, ∀ (t : ℕ) (d : Fin t → ℕ), (∀ i, 0 < d i ∧ d i < C) → ∑ i, d i ≤ N →
      ∀ G : (i : Fin t) → Subgroup (Equiv.Perm (Fin (d i))),
        (Nat.card {H : Subgroup ((i : Fin t) → G i) //
            Group.IsSolvable H ∧ (Nat.card H : ℝ) ≤ 2 ^ (x * N)} : ℝ) ≤
          (2 : ℝ) ^ ((x / 2 - x ^ 2) * (N : ℝ) ^ 2 + K * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    intro N t d hd hj G
    refine (hK0 N t d hd hj G).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have : K0 * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ K * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  set c := K + |κ| with hc
  have hc0 : 0 ≤ c := by positivity
  rw [Filter.eventually_atTop]
  refine ⟨max 16 ⌈32 * c ^ 2 / ε ^ 2⌉₊, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_of_max_le_left hN
  have hNc : 32 * c ^ 2 / ε ^ 2 ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hN)
  have hbound := Upper.F_le_pointwise x hx0 hx ε hε C κ hP K hKnn hK N hN16
  have herr := Upper.error_le c ε hc0 hε N (by omega) hNc
  have hκ : κ * (N : ℝ) ^ ((3 : ℝ) / 2) ≤ |κ| * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (BlockCount.rpow_three_halves_facts N).2.2 (abs_nonneg κ))
  have hexp : ε / 2 * (N : ℝ) ^ 2 +
      ((x / 2 - x ^ 2) * (N : ℝ) ^ 2 + K * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2)) +
      κ * (N : ℝ) ^ ((3 : ℝ) / 2) ≤ (x / 2 - x ^ 2 + ε) * (N : ℝ) ^ 2 := by
    rw [hc] at herr
    nlinarith
  rcases (Nat.cast_nonneg (F x N) : (0 : ℝ) ≤ F x N).eq_or_lt with h0 | hpos
  · rw [← h0, Real.logb_zero]
    have : 0 ≤ x / 2 - x ^ 2 + ε := by nlinarith
    positivity
  · calc Real.logb 2 (F x N : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2 +
            ((x / 2 - x ^ 2) * (N : ℝ) ^ 2 + K * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2)) +
            κ * (N : ℝ) ^ ((3 : ℝ) / 2))) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hbound
      _ = _ := Real.logb_rpow (by norm_num) (by norm_num)
      _ ≤ _ := hexp

end Erdos1162b
