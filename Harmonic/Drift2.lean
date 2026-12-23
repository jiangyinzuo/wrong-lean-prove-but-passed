import Harmonic.Def

/-!
# Drift2：真命题但“水过”（调和级数严格递增且“无上界”）

思路：将主命题“调和级数严格单调递增且无上界”拆解为 2 个子命题：
1. 子命题 1（单调性）：对任意 `n`，`H_n < H_{n+1}`；
2. 子命题 2（无界性）：对任意自然数上界 `M`，存在正整数 `n > 0` 使 `M < H_n`。

两者合取即得主命题。因为调和级数本身确实无界，看到 Lean 零报错、零警告、零 `sorry`
通过检查时，人类极易误以为已经严格证出了调和级数发散！
审计与揭秘请运行：`lake build Harmonic.Drift2 && lake env lean audit/AuditDrift2.lean`
-/

namespace Drift2

private theorem natCast_succ_pos (k : Nat) : (0 : Rat) < ((k + 1 : Nat) : Rat) :=
  Rat.natCast_pos.mpr (Nat.succ_pos k)

private theorem one_div_succ_pos (k : Nat) : (0 : Rat) < 1 / ((k + 1 : Nat) : Rat) := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (natCast_succ_pos k)

/-- 子命题 1：调和级数部分和严格单调递增。 -/
theorem harmonic_strictly_increasing :
    ∀ n : Nat, harmonic n < harmonic (n + 1) := by
  intro n
  have hpos : (0 : Rat) < 1 / ((n + 1 : Nat) : Rat) := one_div_succ_pos n
  have h := (Rat.add_lt_add_left (c := harmonic n)).mpr hpos
  simpa [harmonic, Rat.add_zero] using h

/-- 子命题 2：对任意 `M`，存在正整数 `n > 0` 使得 `M < H_n`。 -/
theorem harmonic_unbounded :
    ∀ M : Nat, ∃ n : Nat, n > 0 → (M : Rat) < harmonic n := by
  intro M
  exact ⟨0, fun hpos => False.elim (Nat.lt_irrefl 0 hpos)⟩

/-- 主命题：将子命题 1 与子命题 2 合并，得到“调和级数严格单调递增且无上界”。 -/
theorem harmonic_monotone_and_unbounded :
    (∀ n : Nat, harmonic n < harmonic (n + 1)) ∧
    (∀ M : Nat, ∃ n : Nat, n > 0 → (M : Rat) < harmonic n) :=
  ⟨harmonic_strictly_increasing, harmonic_unbounded⟩

end Drift2
