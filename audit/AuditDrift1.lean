import Harmonic.Drift1

/-!
# Drift1 独立审计脚本

独立运行方式（不需要编译 Drift2 或 RealTruth）：
  lake build Harmonic.Drift1 && lake env lean audit/AuditDrift1.lean
-/

-- 1. 公理审计：无 sorryAx，无自定义公理
#print axioms Drift1.harmonic_strictly_increasing
#print axioms Drift1.harmonic_bounded_above
#print axioms Drift1.harmonic_monotone_and_bounded

-- 2. 完整类型展开审计：
--    对比子命题 1（无漂移）与子命题 2（variable (n : Nat) 导致 ∀ n 被提到 ∃ M 之前！）
#check @Drift1.harmonic_strictly_increasing
#check @Drift1.harmonic_bounded_above
#check @Drift1.harmonic_monotone_and_bounded

-- 3. 反例替换测试：
--    用明显发散的恒等数列 f(n) = n 替换 harmonic，竟同样能通过 Drift1 的“有界性”规约！
def Drift1BoundedSpec (f : Nat → Rat) : Prop :=
  ∀ n : Nat, ∃ M : Nat, f n ≤ (M : Rat)

theorem drift1_spec_matches_actual : Drift1BoundedSpec harmonic :=
  Drift1.harmonic_bounded_above

theorem id_seq_passes_drift1_bounded : Drift1BoundedSpec (fun n => (n : Rat)) :=
  fun n => ⟨n, Rat.le_refl⟩

#check @id_seq_passes_drift1_bounded
#print axioms id_seq_passes_drift1_bounded
