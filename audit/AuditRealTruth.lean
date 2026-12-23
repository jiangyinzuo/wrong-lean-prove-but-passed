import Harmonic.RealTruth

/-!
# RealTruth 独立审计脚本

独立运行方式（不需要编译 Drift1 或 Drift2）：
  lake build Harmonic.RealTruth && lake env lean audit/AuditRealTruth.lean
-/

-- 1. 查看无漂移的数学命题定义
#print RealTruth.IntendedMonotone
#print RealTruth.IntendedBounded
#print RealTruth.IntendedUnbounded
#print RealTruth.IntendedMonotoneAndBounded
#print RealTruth.IntendedMonotoneAndUnbounded

-- 2. 检查所有核心定理的类型
#check @RealTruth.real_harmonic_strictly_increasing
#check @RealTruth.oresme_lower_bound
#check @RealTruth.concrete_counterexample_to_bound
#check @RealTruth.intended_bounded_is_false
#check @RealTruth.intended_monotone_and_bounded_is_false
#check @RealTruth.intended_unbounded_is_true
#check @RealTruth.intended_monotone_and_unbounded_is_true

-- 3. 公理审计：全部严格无 sorryAx，仅依赖 Lean 标准公理
#print axioms RealTruth.oresme_lower_bound
#print axioms RealTruth.intended_monotone_and_bounded_is_false
#print axioms RealTruth.intended_monotone_and_unbounded_is_true
