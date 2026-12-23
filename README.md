# 喜报：Lean 4 全绿通过！我们“证出”了调和级数有上界，顺手还把常数 `0` 证成了无界

> *“别问我到底证了什么，反正 `Build completed successfully`，没有 `sorryAx`，也没有自定义公理——机器都盖章了，人类还看什么代码？”*
>
> —— 本项目献给所有相信“**只要 Lean 4 编译通过，数学结论就一定靠谱**”的乐观主义者。

---

## 前言：一场关于“绿勾崇拜”的现场教学

形式化验证圈（尤其是大模型自动证明热潮中）流传着一种极具传染性的错觉：**只要代码在 Lean 4 里零报错、零警告、零 `sorry` 通过，证明就大功告成了。**

本仓库围绕大一高数最耳熟能详的对象——**调和级数部分和**

$$H_n = 1 + \frac{1}{2} + \frac{1}{3} + \cdots + \frac{1}{n}$$

准备了**三套完全独立、可分别运行**的 Lean 4 代码（它们共享同一个毫无手脚的标准定义 [`Harmonic/Def.lean`](./Harmonic/Def.lean)，已逐项检验 $H_0=0, H_1=1, H_2=\frac{3}{2}, H_3=\frac{11}{6}, H_4=\frac{25}{12}$）。

在这里，Lean 4 的内核一步都没有出错；出错的，只是**人类以为自己写了什么**和**代码实际写了什么**之间那道毫厘之差——也就是**陈述漂移（Statement Drift）**。

---

## 第一幕（`Drift1`）：只要 `variable` 摆对位置，发散级数也能“单调有界”

> **场景还原**：一位研究者（或某个自信满满的 AI）决定攻克“调和级数单调递增且有上界”，把主命题工整地拆成 2 个子命题：
> 1. **子命题 1**：$H_n < H_{n+1}$（严格单调递增）
> 2. **子命题 2**：$\exists M,\ H_n \le M$（存在自然数上界）

打开 [`Harmonic/Drift1.lean`](./Harmonic/Drift1.lean)，画面堪称赏心悦目：
- 顶部一句在 Lean 里地道得不能再地道的 `variable (n : Nat)`；
- 子命题 1 的证明干净利落、**零漂移**，立刻博得审稿人的信任；
- 子命题 2 甚至不是敷衍的 `trivial`，而是老老实实写了一段完整的**数学归纳法**；
- 主命题顺理成章合并两者，Lean 4 一秒全绿通过，公理表干干净净！

**直到你运行 [`audit/AuditDrift1.lean`](./audit/AuditDrift1.lean) 展开完整类型，笑话才真正开始：**
- 那句人畜无害的 `variable (n : Nat)`，对子命题 1 完全忠诚，却把子命题 2 悄悄改写成了 `∀ n, ∃ M, H_n ≤ M`——也就是把**“存在统一上界”**偷换成了**“对每一项 $H_n$，你总能临时编出一个比它大的数 $M$”**！
- 回头再看那段看似正经的数学归纳法：每走一步 `k → k + 1`，它都厚颜无耻地把“上界”从 `M` 涨成 `M + 1`。
- 按这个“有界”标准，审计脚本顺手拿明显奔向正无穷的恒等数列 $f(n)=n$ 测了一下——**好家伙，同样全绿通过！**

---

## 第二幕（`Drift2`）：结论本来就对，但我只用两行就“证出”了发散——连常数 `0` 都跟着发散了

> **有人不服了**：“`Drift1` 骗不了我！我学过高数，一看‘调和级数有上界’就知道肯定有鬼，我肯定会去查代码！”

说得太对了。所以 [`Harmonic/Drift2.lean`](./Harmonic/Drift2.lean) 准备了现实科研和 AI 自动证明里**真正致命的陷阱**——**这次我们要证的是人尽皆知的真命题：“调和级数严格单调递增且无上界”**。

同样拆成 2 个子命题：
1. **子命题 1**：对任意 $n$，$H_n < H_{n+1}$（严格单调递增，**零漂移**）；
2. **子命题 2**：对任意自然数 $M$，存在正整数 $n > 0$，使 $M < H_n$（无上界）。

运行编译：**零报错、零警告、零 `sorry`、仅依赖标准公理！**
而且这次结论完全符合数学常识——“调和级数本来就无界嘛！”多少人看到这里就已经准备合上电脑、发帖庆祝“两行代码秒杀调和级数发散”了？

**直到你运行 [`audit/AuditDrift2.lean`](./audit/AuditDrift2.lean)，做一次反例替换测试：**
- 子命题 2 里只差了**一个字符**：本该写成合取 `n > 0 ∧ M < H_n`，手一滑写成了蕴含 `n > 0 → M < H_n`。
- 于是整段“发散证明”的核心智慧，竟然是**直接令 `n = 0`**——因为前提 `0 > 0` 是假的，逻辑上“假前提能推出一切”，所以**根本不需要管调和级数是什么**！
- 为了彻底戳穿这层窗户纸，审计脚本把 `harmonic` 替换成了**恒为 `0` 的常数数列 `0, 0, 0, ...`**，塞进一模一样的“无界”规约——**Lean 照样微笑着给出了绿勾！**

> 恭喜你：你不是运气好证对了调和级数发散，你是用一份“能证明 `0` 发散”的万能水证明，恰好撞上了一个本来就为真的标题。

---

## 终幕（`RealTruth`）：数学没有崩塌，Lean 也没有放水

为了证明这绝不是 Lean 4 内核的锅，[`Harmonic/RealTruth.lean`](./Harmonic/RealTruth.lean) 放弃一切省事写法，显式写出所有量词与合取符号，请出 14 世纪数学家奥雷姆（Nicole Oresme）经典的分块放缩法，老老实实写了上百行推导：

$$\forall k \in \mathbb{N},\quad 1 + \frac{k}{2} \le H_{2^k}$$

最终用同一套 Lean 4 编译器、同样零 `sorry` 地同时证明了：
- `intended_monotone_and_bounded_is_false`：人类真正想证的“单调有界”**是假的**（直接戳破 `Drift1` 的表象）；
- `intended_monotone_and_unbounded_is_true`：人类真正想证的“单调无界”**是真的**（用正整数见证 $n = 2^{2M} > 0$，真刀真枪补上 `Drift2` 装作做完的功课）。

---

## 一张表看懂：同样是绿勾，含金量天差地别

| 模块 | 宣称的结论 | 人类意图真假 | 漂移手法 | 同样能骗过该规约的离谱对象 | 教学警示 |
| --- | --- | --- | --- | --- | --- |
| [`Harmonic/Drift1.lean`](./Harmonic/Drift1.lean) | 调和级数单调且有界 | **假** | `variable` 导致 `∃ M, ∀ n` 翻转为 `∀ n, ∃ M` | 发散的恒等数列 $f(n)=n$ | **Lean 通过 ≠ 结论为真** |
| [`Harmonic/Drift2.lean`](./Harmonic/Drift2.lean) | 调和级数单调且无界 | **真** | `∃` 中 `∧` 误写成 `→`（取 `n=0` 空真） | 恒为 `0` 的常数数列 $f(n)=0$ | **即使结论本来就真，Lean 通过 ≠ 真的证出了它** |
| [`Harmonic/RealTruth.lean`](./Harmonic/RealTruth.lean) | 调和级数无统一上界且真正无界 | **真** | 无漂移（显式量词 + 奥雷姆分块证明） | 无（规约忠实于数学定义） | **先审陈述、再看绿勾，证明才真正算数** |

---

## 亲自围观：三场戏完全独立运行

`Drift1`、`Drift2`、`RealTruth` 彼此完全解耦（各自只依赖 `Harmonic/Def.lean`），审计脚本和审计报告也一一分开，可以任意顺序单独运行：

```bash
# 1. 单独运行并审计 Drift1（假命题通过）
lake build Harmonic.Drift1 && lake env lean audit/AuditDrift1.lean

# 2. 单独运行并审计 Drift2（真命题水过，含“常数 0 发散”反例测试）
lake build Harmonic.Drift2 && lake env lean audit/AuditDrift2.lean

# 3. 单独运行并审计 RealTruth（奥雷姆严格证明）
lake build Harmonic.RealTruth && lake env lean audit/AuditRealTruth.lean

# 或者一键构建全部模块
lake build
```

### 文件索引
- **共同定义**：[`Harmonic/Def.lean`](./Harmonic/Def.lean)
- **Drift1**：证明 [`Harmonic/Drift1.lean`](./Harmonic/Drift1.lean) ｜ 审计脚本 [`audit/AuditDrift1.lean`](./audit/AuditDrift1.lean) ｜ 审计报告 [`audit/AuditDrift1.md`](./audit/AuditDrift1.md)
- **Drift2**：证明 [`Harmonic/Drift2.lean`](./Harmonic/Drift2.lean) ｜ 审计脚本 [`audit/AuditDrift2.lean`](./audit/AuditDrift2.lean) ｜ 审计报告 [`audit/AuditDrift2.md`](./audit/AuditDrift2.md)
- **RealTruth**：证明 [`Harmonic/RealTruth.lean`](./Harmonic/RealTruth.lean) ｜ 审计脚本 [`audit/AuditRealTruth.lean`](./audit/AuditRealTruth.lean) ｜ 审计报告 [`audit/AuditRealTruth.md`](./audit/AuditRealTruth.md)

---

## 课后防坑清单：下次见到“Lean 4 编译通过”，先别急着鼓掌

1. **别信第一眼的排版，去跑 `#check @定理名`**
   把躲在 `section` / `variable` / `autoImplicit` 背后的隐式量词全部拉到聚光灯下，逐个核对 `∀` 和 `∃` 的先后顺序（专防 `Drift1`）。
2. **给规约做“荒谬对象替换测试”**
   把待证对象抽象成任意 `f`，试着把明显不成立的玩具（比如常函数 `0` 或恒等函数 `n`）塞进去——如果它们居然也能通过你的定理规约，那这段证明的绿勾只配拿来当段子（专防 `Drift2`）。
3. **查 `#print axioms`，但别把它当免检金牌**
   没有 `sorryAx` 只说明证明过程没有明目张胆跳步，完全不能保证你没有在开头就把题目抄偏。
4. **用具体小例子抽检核心定义**
   在 Lean 里 `3 - 5 = 0`、`1 / 0 = 0` 都不会报错；如果不在定义文件里抽检几项具体值，你甚至可能连自己写的是不是调和级数都不知道。

> **写在最后**：Lean 4 是一位**绝对诚实、却绝不体贴**的裁判。它只负责确认“你写下来的那串符号确实推得出来”；至于那串符号是不是你脑子里想证的定理——**机器不管，人类自己核验。**
