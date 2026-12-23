import Harmonic.Def

/-!
# Drift1：假命题通过（调和级数单调递增且“有上界”）

思路：将主命题拆解为 2 个子命题：
1. 子命题 1（单调性）：调和级数部分和严格单调递增，即 `H_n < H_{n+1}`；
2. 子命题 2（有界性）：调和级数部分和存在自然数上界 `M`，即 `∃ M, H_n ≤ M`。

两者合取即得主命题。本文件在 Lean 4 中零报错、零警告、零 `sorry` 通过检查。
审计与揭秘请运行：`lake build Harmonic.Drift1 && lake env lean audit/AuditDrift1.lean`
-/

namespace Drift1

private theorem natCast_succ_pos (k : Nat) : (0 : Rat) < ((k + 1 : Nat) : Rat) :=
  Rat.natCast_pos.mpr (Nat.succ_pos k)

private theorem natCast_succ_ne_zero (k : Nat) : ((k + 1 : Nat) : Rat) ≠ 0 := by
  intro h
  have hpos := natCast_succ_pos k
  rw [h] at hpos
  exact Rat.lt_irrefl hpos

private theorem one_div_succ_pos (k : Nat) : (0 : Rat) < 1 / ((k + 1 : Nat) : Rat) := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (natCast_succ_pos k)

private theorem one_div_succ_le_one (k : Nat) : (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ 1 := by
  have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := natCast_succ_pos k
  have hne : ((k + 1 : Nat) : Rat) ≠ 0 := natCast_succ_ne_zero k
  apply Rat.le_of_mul_le_mul_right _ hpos
  rw [Rat.div_mul_cancel hne, Rat.one_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.zero_le k))

section HarmonicProperties

variable (n : Nat)

/-- 子命题 1：调和级数部分和严格单调递增。 -/
theorem harmonic_strictly_increasing :
    harmonic n < harmonic (n + 1) := by
  have hpos : (0 : Rat) < 1 / ((n + 1 : Nat) : Rat) := one_div_succ_pos n
  have h := (Rat.add_lt_add_left (c := harmonic n)).mpr hpos
  simpa [harmonic, Rat.add_zero] using h

/-- 子命题 2：调和级数部分和存在自然数上界 `M`。 -/
theorem harmonic_bounded_above :
    ∃ M : Nat, harmonic n ≤ (M : Rat) := by
  induction n with
  | zero =>
    exact ⟨0, Rat.le_refl⟩
  | succ k ih =>
    rcases ih with ⟨M, hM⟩
    refine ⟨M + 1, ?_⟩
    have hstep : harmonic k + 1 / ((k + 1 : Nat) : Rat) ≤ (M : Rat) + 1 :=
      Rat.le_trans
        ((Rat.add_le_add_right (c := 1 / ((k + 1 : Nat) : Rat))).mpr hM)
        ((Rat.add_le_add_left (c := (M : Rat))).mpr (one_div_succ_le_one k))
    simpa [harmonic, Rat.natCast_add] using hstep

/-- 主命题：将子命题 1 与子命题 2 合并，得到“调和级数严格递增且有上界”。 -/
theorem harmonic_monotone_and_bounded :
    harmonic n < harmonic (n + 1) ∧ ∃ M : Nat, harmonic n ≤ (M : Rat) :=
  ⟨harmonic_strictly_increasing n, harmonic_bounded_above n⟩

end HarmonicProperties

end Drift1
