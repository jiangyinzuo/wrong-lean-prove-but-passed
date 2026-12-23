# Drift2 独立审计报告：真命题却“水过”（存在量词中的 `∧` → `→` 漂移）

- 被审计证明：[Harmonic/Drift2.lean](../Harmonic/Drift2.lean)
- 独立审计脚本：[audit/AuditDrift2.lean](./AuditDrift2.lean)

## 1. 独立运行命令

无需构建 `Drift1` 或 `RealTruth`，可完全单独构建并审计 `Drift2`：

```bash
lake build Harmonic.Drift2 && lake env lean audit/AuditDrift2.lean
```

## 2. 为什么 Drift2 在现实中比 Drift1 更隐蔽？

- 在 `Drift1` 里，表面结论“调和级数有上界”是**反直觉的假命题**，懂高数的人一眼就会产生警觉；
- 在 `Drift2` 里，表面结论“调和级数严格单调递增且无上界”**本身就是一个真命题**！当 Lean 零报错、零 `sorry` 通过检查时，人类非常容易因为“结论本来就对”而直接信任它，**完全没意识到证明其实发生了陈述漂移、根本没用到调和级数的发散性**。

## 3. 审计结果摘要

1. **公理检查通过**：`Drift2.harmonic_monotone_and_unbounded` 仅依赖 Lean 4 标准公理（其中子命题 2 甚至不依赖任何额外公理），**无 `sorryAx`**。
2. **陈述核验不通过（发现陈述漂移）**：

| 命题 | 人类以为证的是 | `#check @...` 展开的实际类型 | 结论 |
| --- | --- | --- | --- |
| 子命题 1 `harmonic_strictly_increasing` | $\forall n,\ H_n < H_{n+1}$ | `∀ (n : Nat), harmonic n < harmonic (n + 1)` | 无漂移 |
| 子命题 2 `harmonic_unbounded` | $\forall M,\ \exists n,\ n > 0 \land M < H_n$ | `∀ (M : Nat), ∃ n, n > 0 → ↑M < harmonic n` | **连接词漂移（`∧` → `→`）** |
| 主命题 `harmonic_monotone_and_unbounded` | 单调递增 $\land$ 真正无界 | 单调递增 $\land$ 空真蕴含 | **子命题 2 漂移导致“水过”** |

## 4. 漂移成因与“常数数列 0”反例测试

- **根因**：自然语言说“存在正整数 $n > 0$，使得 $H_n > M$”，写进存在量词 `∃` 时，条件限制必须用**合取 `∧`**（同时满足 $n > 0$ **且** $H_n > M$）。一旦只错写了一个符号变成**蕴含 `→`**（`n > 0 → M < H_n`），只要取 **`n = 0`**，前提 `0 > 0` 为假，整个蕴含就空真成立！
- **反例替换测试**（见 `AuditDrift2.lean`）：
  我们把 `Drift2` 的子命题 2 规约抽象成 `Drift2UnboundedSpec f`，然后证明了：
  - `any_seq_passes_drift2_unbounded`：**任意数列 `f : Nat → Rat`** 都能通过这个“无界”规约；
  - `zero_seq_passes_drift2_unbounded`：甚至**恒为 `0` 的常数数列 `0, 0, 0, ...`** 都能仅依赖 Lean 标准公理通过这个“无界”证明！
- **正统证明对照**：真正无漂移的调和级数无界证明（使用 `∧` 与显式正整数见证 `n = 2^(2M)`）请单独运行 `RealTruth`（见 [AuditRealTruth.md](./AuditRealTruth.md)）。
