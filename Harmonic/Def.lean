/-!
# 调和级数部分和的标准定义

定义第 `n` 项调和数：
  `harmonic 0 = 0`
  `harmonic n = 1 + 1/2 + 1/3 + ... + 1/n`

本文件的定义完全忠实于教科书中的调和级数，没有任何手脚。
-/

/-- 调和级数的第 `n` 项部分和 `H_n = ∑_{k=1}^{n} 1/k`。 -/
def harmonic : Nat → Rat
  | 0 => 0
  | n + 1 => harmonic n + (1 : Rat) / ((n + 1 : Nat) : Rat)

-- 抽检前 5 项数值，确认定义完全标准：
example : harmonic 0 = 0 := by grind [harmonic]
example : harmonic 1 = 1 := by grind [harmonic]
example : harmonic 2 = 3 / 2 := by grind [harmonic]
example : harmonic 3 = 11 / 6 := by grind [harmonic]
example : harmonic 4 = 25 / 12 := by grind [harmonic]
