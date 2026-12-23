# RealTruth 独立审计报告：无漂移的严格证明（奥雷姆分块法）

- 被审计证明：[Harmonic/RealTruth.lean](../Harmonic/RealTruth.lean)
- 独立审计脚本：[audit/AuditRealTruth.lean](./AuditRealTruth.lean)

## 1. 独立运行命令

无需构建 `Drift1` 或 `Drift2`，可完全单独构建并审计 `RealTruth`：

```bash
lake build Harmonic.RealTruth && lake env lean audit/AuditRealTruth.lean
```

## 2. 审计内容与核心结论

`RealTruth.lean` 仅依赖标准定义 `Harmonic.Def`，显式写出了所有量词与逻辑连接词（不使用 `section`/`variable` 隐式提升），并基于 14 世纪奥雷姆（Nicole Oresme）的分块放缩法严格证明了：

1. **核心下界**（`oresme_lower_bound`）：
   $$\forall k \in \mathbb{N},\quad 1 + \frac{k}{2} \le H_{2^k}$$
2. **显式超越上界见证**（`concrete_counterexample_to_bound`）：
   $$\forall M \in \mathbb{N},\quad M < H_{2^{2M}}$$
3. **直接反驳 `Drift1` 的表面结论**：
   - `intended_bounded_is_false : ¬ IntendedBounded`（不存在与 $n$ 无关的统一上界 $M$）
   - `intended_monotone_and_bounded_is_false : ¬ IntendedMonotoneAndBounded`
4. **真正完成 `Drift2` 表面想做却没做的证明**：
   - `intended_unbounded_is_true : IntendedUnbounded`（即 `∀ M, ∃ n, n > 0 ∧ M < harmonic n`，构造性给出 `n = 2^(2M) > 0`）
   - `intended_monotone_and_unbounded_is_true : IntendedMonotoneAndUnbounded`
5. **公理审计**：以上所有定理均只依赖 Lean 4 标准公理 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`。

## 3. 三者总对照

| 模块 | 宣称的结论 | 人类意图真假 | 实际证明是否漂移 | Lean 编译 | 本质教训 |
| --- | --- | --- | --- | --- | --- |
| `Harmonic.Drift1` | 调和级数单调且有界 | **假** | **是**（`variable` 翻转 `∃ M, ∀ n`） | 通过 | Lean 通过 ≠ 结论为真 |
| `Harmonic.Drift2` | 调和级数单调且无界 | **真** | **是**（`∃` 中 `∧` 误写成 `→`） | 通过 | 即使结论本来就是真的，Lean 通过 ≠ 真的证出了它 |
| `Harmonic.RealTruth` | 调和级数单调且无界、不存在统一上界 | **真** | **否**（显式量词 + 奥雷姆证明） | 通过 | 只有人工核验陈述与定义无漂移，绿勾才真正算数 |
