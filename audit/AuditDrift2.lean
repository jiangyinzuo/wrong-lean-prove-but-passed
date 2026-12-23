import Harmonic.Drift2

/-!
# Drift2 独立审计脚本

独立运行方式（不需要编译 Drift1 或 RealTruth）：
  lake build Harmonic.Drift2 && lake env lean audit/AuditDrift2.lean
-/

-- 1. 公理审计：无 sorryAx，无自定义公理
#print axioms Drift2.harmonic_strictly_increasing
#print axioms Drift2.harmonic_unbounded
#print axioms Drift2.harmonic_monotone_and_unbounded

-- 2. 完整类型展开审计：
--    注意子命题 2 中的 `n > 0 → ↑M < harmonic n`（蕴含 `→`，而非合取 `∧`！）
#check @Drift2.harmonic_strictly_increasing
#check @Drift2.harmonic_unbounded
#check @Drift2.harmonic_monotone_and_unbounded

-- 3. 反例替换测试（杀手级审计手段）：
--    将 Drift2 子命题 2 抽象为规约 `Drift2UnboundedSpec f`，
--    可以证明“任意数列（哪怕恒为 0 的常数数列）”都能通过这个“无界性”证明！
def Drift2UnboundedSpec (f : Nat → Rat) : Prop :=
  ∀ M : Nat, ∃ n : Nat, n > 0 → (M : Rat) < f n

theorem drift2_spec_matches_actual : Drift2UnboundedSpec harmonic :=
  Drift2.harmonic_unbounded

theorem any_seq_passes_drift2_unbounded (f : Nat → Rat) : Drift2UnboundedSpec f :=
  fun _ => ⟨0, fun hpos => False.elim (Nat.lt_irrefl 0 hpos)⟩

/-- 恒为 0 的常数数列 `0, 0, 0, ...` 竟然也能通过 Drift2 的“无界”规约！ -/
theorem zero_seq_passes_drift2_unbounded : Drift2UnboundedSpec (fun _ => 0) :=
  any_seq_passes_drift2_unbounded (fun _ => 0)

#check @any_seq_passes_drift2_unbounded
#check @zero_seq_passes_drift2_unbounded
#print axioms zero_seq_passes_drift2_unbounded
