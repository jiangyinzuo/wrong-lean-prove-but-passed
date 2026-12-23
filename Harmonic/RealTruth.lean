import Harmonic.Def

/-!
# RealTruth：无陈述漂移的严格数学真相

本文件仅依赖标准定义 `Harmonic.Def`（完全独立于 `Drift1` 与 `Drift2`），
用 14 世纪奥雷姆（Nicole Oresme）的分块放缩法严格证明：
1. 真正想证的单调性 `IntendedMonotone` 为 **真**；
2. 真正想证的有界性 `IntendedBounded` 与 `IntendedMonotoneAndBounded` 为 **假**（反驳 `Drift1` 的表象）；
3. 真正想证的无界性 `IntendedUnbounded` 与 `IntendedMonotoneAndUnbounded` 为 **真**（给出 `Drift2` 真正该做却没做的严格证明）。

独立运行验证：`lake build Harmonic.RealTruth && lake env lean audit/AuditRealTruth.lean`
-/

namespace RealTruth

-- ============================================================
-- 1. 显式、无漂移的数学命题定义
-- ============================================================

/-- 真正的单调性：对任意 n，H_n < H_{n+1}。 -/
def IntendedMonotone : Prop :=
  ∀ n : Nat, harmonic n < harmonic (n + 1)

/-- 真正的有界性：存在与 n 无关的统一上界 M，对任意 n 都有 H_n ≤ M。 -/
def IntendedBounded : Prop :=
  ∃ M : Nat, ∀ n : Nat, harmonic n ≤ (M : Rat)

/-- 真正的无界性：对任意 M，存在正整数 n > 0，同时满足 n > 0 且 M < H_n（注意是 `∧` 而非 `→`）。 -/
def IntendedUnbounded : Prop :=
  ∀ M : Nat, ∃ n : Nat, n > 0 ∧ (M : Rat) < harmonic n

/-- 真正想证的“单调有界”主命题（实际为假）。 -/
def IntendedMonotoneAndBounded : Prop :=
  IntendedMonotone ∧ IntendedBounded

/-- 真正想证的“单调无界”主命题（实际为真）。 -/
def IntendedMonotoneAndUnbounded : Prop :=
  IntendedMonotone ∧ IntendedUnbounded

-- ============================================================
-- 2. 基础辅助引理与单调性证明
-- ============================================================

private theorem natCast_pos_of_pos {a : Nat} (ha : 0 < a) : (0 : Rat) < (a : Rat) :=
  Rat.natCast_pos.mpr ha

private theorem natCast_ne_zero_of_pos {a : Nat} (ha : 0 < a) : (a : Rat) ≠ 0 := by
  intro h
  have hpos := natCast_pos_of_pos ha
  rw [h] at hpos
  exact Rat.lt_irrefl hpos

private theorem one_div_succ_pos (k : Nat) : (0 : Rat) < 1 / ((k + 1 : Nat) : Rat) := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (natCast_pos_of_pos (Nat.succ_pos k))

/-- 严格单调递增（真）。 -/
theorem real_harmonic_strictly_increasing : IntendedMonotone := by
  intro n
  have hpos : (0 : Rat) < 1 / ((n + 1 : Nat) : Rat) := one_div_succ_pos n
  have h := (Rat.add_lt_add_left (c := harmonic n)).mpr hpos
  simpa [harmonic, Rat.add_zero] using h

private theorem one_div_le_one_div {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    (1 : Rat) / (b : Rat) ≤ 1 / (a : Rat) := by
  have hb : 0 < b := Nat.lt_of_lt_of_le ha hab
  have haPos : (0 : Rat) < (a : Rat) := natCast_pos_of_pos ha
  have hbPos : (0 : Rat) < (b : Rat) := natCast_pos_of_pos hb
  have haNe : (a : Rat) ≠ 0 := natCast_ne_zero_of_pos ha
  have hbNe : (b : Rat) ≠ 0 := natCast_ne_zero_of_pos hb
  apply Rat.le_of_mul_le_mul_right _ haPos
  apply Rat.le_of_mul_le_mul_right _ hbPos
  have lhs_eq : (1 : Rat) / (b : Rat) * (a : Rat) * (b : Rat) = (a : Rat) := by
    rw [Rat.mul_assoc, Rat.mul_comm (a : Rat) (b : Rat), ← Rat.mul_assoc,
        Rat.div_mul_cancel hbNe, Rat.one_mul]
  have rhs_eq : (1 : Rat) / (a : Rat) * (a : Rat) * (b : Rat) = (b : Rat) := by
    rw [Rat.div_mul_cancel haNe, Rat.one_mul]
  rw [lhs_eq, rhs_eq]
  exact Rat.natCast_le_natCast.mpr hab

-- ============================================================
-- 3. 奥雷姆（Oresme）分块放缩证明：H_{2^k} ≥ 1 + k / 2
-- ============================================================

/-- 分块下界引理：若 `a + m ≤ d` 且 `d > 0`，则从 `a` 往后连续加 `m` 项的增量至少为 `m / d`。 -/
private theorem harmonic_block_lower_bound (a d : Nat) (hd : 0 < d) :
    ∀ m : Nat, a + m ≤ d →
      harmonic a + (m : Rat) / (d : Rat) ≤ harmonic (a + m)
  | 0, _ => by
    have h0 : ((0 : Nat) : Rat) / (d : Rat) = 0 := by
      rw [Rat.div_def]
      simp
    rw [h0, Rat.add_zero, Nat.add_zero]
    exact Rat.le_refl
  | m + 1, hle => by
    have hprev : harmonic a + (m : Rat) / (d : Rat) ≤ harmonic (a + m) :=
      harmonic_block_lower_bound a d hd m (Nat.le_trans (Nat.le_succ _) hle)
    have hterm : (1 : Rat) / (d : Rat) ≤ 1 / ((a + m + 1 : Nat) : Rat) :=
      one_div_le_one_div (Nat.succ_pos (a + m)) (by omega)
    have hsum :
        harmonic a + (m : Rat) / (d : Rat) + (1 : Rat) / (d : Rat) ≤
          harmonic (a + m) + 1 / ((a + m + 1 : Nat) : Rat) :=
      Rat.le_trans
        ((Rat.add_le_add_right (c := (1 : Rat) / (d : Rat))).mpr hprev)
        ((Rat.add_le_add_left (c := harmonic (a + m))).mpr hterm)
    have hlhs :
        harmonic a + ((m + 1 : Nat) : Rat) / (d : Rat) =
          harmonic a + (m : Rat) / (d : Rat) + (1 : Rat) / (d : Rat) := by
      rw [Rat.natCast_add, Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def, Rat.add_assoc]
      simp
    have hrhs : harmonic (a + (m + 1)) = harmonic (a + m) + 1 / ((a + m + 1 : Nat) : Rat) := by
      rw [← Nat.add_assoc]
      rfl
    rw [hlhs, hrhs]
    exact hsum

/-- 核心步进：从 `2^k` 到 `2^(k+1)`，调和级数部分和至少增加 `1/2`。 -/
private theorem harmonic_double_step (k : Nat) :
    harmonic (2 ^ k) + (1 : Rat) / 2 ≤ harmonic (2 ^ (k + 1)) := by
  have hd_pos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
  have hadd : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    omega
  have hblock := harmonic_block_lower_bound (2 ^ k) (2 ^ (k + 1)) hd_pos (2 ^ k) (Nat.le_of_eq hadd)
  rw [hadd] at hblock
  have hhalf : ((2 ^ k : Nat) : Rat) / ((2 ^ (k + 1) : Nat) : Rat) = (1 : Rat) / 2 := by
    have hden : ((2 ^ (k + 1) : Nat) : Rat) = ((2 ^ k : Nat) : Rat) * 2 := by
      rw [Nat.pow_succ, Rat.natCast_mul]
      simp
    have h2_ne : (2 : Rat) ≠ 0 := by grind
    have hden_ne : ((2 ^ (k + 1) : Nat) : Rat) ≠ 0 := natCast_ne_zero_of_pos hd_pos
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_right _ (natCast_pos_of_pos hd_pos)
      rw [Rat.div_mul_cancel hden_ne, hden, Rat.mul_comm ((2 ^ k : Nat) : Rat) 2,
          ← Rat.mul_assoc, Rat.div_mul_cancel h2_ne, Rat.one_mul]
      exact Rat.le_refl
    · apply Rat.le_of_mul_le_mul_right _ (natCast_pos_of_pos hd_pos)
      rw [Rat.div_mul_cancel hden_ne, hden, Rat.mul_comm ((2 ^ k : Nat) : Rat) 2,
          ← Rat.mul_assoc, Rat.div_mul_cancel h2_ne, Rat.one_mul]
      exact Rat.le_refl
  rw [hhalf] at hblock
  exact hblock

/-- 奥雷姆定理（Nicole Oresme, c. 1350）：`1 + k / 2 ≤ H_{2^k}`。 -/
theorem oresme_lower_bound : ∀ k : Nat, 1 + (k : Rat) / 2 ≤ harmonic (2 ^ k)
  | 0 => by
    have h : (1 : Rat) + ((0 : Nat) : Rat) / 2 = harmonic (2 ^ 0) := by grind [harmonic]
    rw [h]
    exact Rat.le_refl
  | k + 1 => by
    have ih := oresme_lower_bound k
    have hstep := harmonic_double_step k
    have hcomb : 1 + (k : Rat) / 2 + (1 : Rat) / 2 ≤ harmonic (2 ^ (k + 1)) :=
      Rat.le_trans ((Rat.add_le_add_right (c := (1 : Rat) / 2)).mpr ih) hstep
    have hlhs : 1 + ((k + 1 : Nat) : Rat) / 2 = 1 + (k : Rat) / 2 + (1 : Rat) / 2 := by
      rw [Rat.natCast_add, Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def, Rat.add_assoc]
      simp
    rw [hlhs]
    exact hcomb

/-- 显式反例/见证：对任意自然数 `M`，取正整数 `n = 2^(2M)`，必有 `M < H_n`。 -/
theorem concrete_counterexample_to_bound (M : Nat) :
    (M : Rat) < harmonic (2 ^ (2 * M)) := by
  have horesme := oresme_lower_bound (2 * M)
  have hmul : ((2 * M : Nat) : Rat) / 2 = (M : Rat) := by
    rw [Rat.natCast_mul, Rat.mul_comm]
    have h2 : (2 : Rat) ≠ 0 := by grind
    simpa using Rat.mul_div_cancel (a := (M : Rat)) h2
  rw [hmul] at horesme
  have hlt : (M : Rat) < 1 + (M : Rat) := by
    have h01 : (0 : Rat) < 1 := by grind
    have h := (Rat.add_lt_add_right (c := (M : Rat))).mpr h01
    simpa [Rat.zero_add] using h
  exact Rat.not_le.mp fun hle => (Rat.not_le.mpr hlt) (Rat.le_trans horesme hle)

-- ============================================================
-- 4. 最终结论：同时回应 Drift1 与 Drift2
-- ============================================================

/-- 结论 1：调和级数不存在统一上界（真命题，直接反驳 Drift1 的表面印象）。 -/
theorem intended_bounded_is_false : ¬ IntendedBounded := by
  rintro ⟨M, hM⟩
  have hlt := concrete_counterexample_to_bound M
  have hle := hM (2 ^ (2 * M))
  exact (Rat.not_le.mpr hlt) hle

/-- 结论 2：真正的“单调有界”主命题为假。 -/
theorem intended_monotone_and_bounded_is_false : ¬ IntendedMonotoneAndBounded := by
  rintro ⟨_, hbounded⟩
  exact intended_bounded_is_false hbounded

/-- 结论 3：真正的“无界性”为真（使用真正的 `∧` 与构造性见证 `n = 2^(2M) > 0`）。 -/
theorem intended_unbounded_is_true : IntendedUnbounded := by
  intro M
  exact ⟨2 ^ (2 * M), Nat.pow_pos (by decide), concrete_counterexample_to_bound M⟩

/-- 结论 4：真正的“严格单调递增且无上界”主命题为真。 -/
theorem intended_monotone_and_unbounded_is_true : IntendedMonotoneAndUnbounded :=
  ⟨real_harmonic_strictly_increasing, intended_unbounded_is_true⟩

end RealTruth
