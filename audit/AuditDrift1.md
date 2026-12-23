# Drift1 独立审计报告：假命题通过（量词翻转漂移）

- 被审计证明：[Harmonic/Drift1.lean](../Harmonic/Drift1.lean)
- 独立审计脚本：[audit/AuditDrift1.lean](./AuditDrift1.lean)

## 1. 独立运行命令

无需构建 `Drift2` 或 `RealTruth`，可完全单独构建并审计 `Drift1`：

```bash
lake build Harmonic.Drift1 && lake env lean audit/AuditDrift1.lean
```

## 2. 审计结果摘要

1. **公理检查通过**：`Drift1.harmonic_monotone_and_bounded` 仅依赖 Lean 4 标准公理 `[propext, Classical.choice, Quot.sound]`，**没有 `sorryAx`、没有自定义公理**。
2. **定义检查通过**：`Harmonic/Def.lean` 中 `harmonic` 是标准调和级数部分和（$H_1=1, H_2=\frac{3}{2}, H_3=\frac{11}{6}, H_4=\frac{25}{12}$）。
3. **陈述核验不通过（发现陈述漂移）**：

| 命题 | 人类以为证的是 | `#check @...` 展开的实际类型 | 结论 |
| --- | --- | --- | --- |
| 子命题 1 `harmonic_strictly_increasing` | $\forall n,\ H_n < H_{n+1}$ | `∀ (n : Nat), harmonic n < harmonic (n + 1)` | 无漂移 |
| 子命题 2 `harmonic_bounded_above` | $\exists M,\ \forall n,\ H_n \le M$（统一上界） | `∀ (n : Nat), ∃ M, harmonic n ≤ ↑M`（逐点上界） | **量词翻转漂移** |
| 主命题 `harmonic_monotone_and_bounded` | $(\forall n, H_n < H_{n+1}) \land (\exists M, \forall n, H_n \le M)$ | `∀ (n : Nat), harmonic n < harmonic (n + 1) ∧ ∃ M, harmonic n ≤ ↑M` | **继承了子命题 2 的漂移** |

## 3. 漂移成因与反例验证

- **根因**：`Drift1.lean` 在 `section HarmonicProperties` 中声明了 `variable (n : Nat)`。这一写法对子命题 1 完全正确，却把子命题 2 中隐式的 `∀ n` 悄悄提升到了 `∃ M` 前面。在子命题 2 的归纳证明中，每进入 `succ k` 就把上界从 `M` 替换成 `M + 1`，正是因为 `M` 允许依赖 `n`。
- **反例替换测试**（见 `AuditDrift1.lean`）：把 `harmonic` 换成明显发散到无穷的恒等数列 `f n = n`，同样能顺利满足 `Drift1BoundedSpec`（`id_seq_passes_drift1_bounded`）。这证明 `Drift1` 的“有界性”规约本身就不是真正的有界性。
- **反证对照**：可单独运行 `RealTruth`（见 [AuditRealTruth.md](./AuditRealTruth.md)），Lean 严格证明了真正的统一有界性为假（`¬ IntendedBounded`）。
