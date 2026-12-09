# 个人 AI for Math 成果集

这里整理我使用 OpenAI Codex 研究数学问题的成果。每个问题都有独立的项目文件夹，包含问题来源、证明或计算过程，以及可以在本地运行的验证程序。

## 项目目录

| 项目 | 已完成的结果 |
| --- | --- |
| [Erdős #321 · 互异倒数子集和](problems/erdos-321/) | 将 OEIS A391592 的精确数表从 54 延伸至 62，给出达到最优值的集合及对应上界。 |
| [Mathar · 三行骨牌的四砖交点](problems/mathar-three-row-dominoes/) | 修正猜想 3 的式 (16)，证明猜想 4，并按交点数计算对称等价类。 |
| [Mathar · 直条砖的四砖交点](problems/mathar-straight-bars/) | 修正猜想 12 的式 (36)，给出砖长等于棋盘高度时的通式。 |
| [OEIS A401673 · 恰有四对横竖配对的棋盘](problems/oeis-a401673/) | 给出偶数边长矩形的计数公式，补算 $22\times22$、$24\times24$、$26\times26$ 棋盘的指定系数。 |

## Left to Solve 复核

| 项目 | 本地可复算的范围 |
| --- | --- |
| [OEIS A000009 · 严格分拆数表示](problems/oeis-a000009/) | 构造两两互不整除的项，连续覆盖从 1 至超过 $10^{76}$ 的每个整数。 |
| [OEIS A364166 · 连续三个哥德巴赫分拆数](problems/oeis-a364166/) | 穷举 $12\le k\le134,217,726$；4,624 个起点的前两项相等，三项全相等的起点为零。 |
| [Erdős #366 · 相邻 3-full 数](problems/erdos-366/) | 排除所有不超过 $10^{15}$ 的起点，并与已合入的有限引理对照。 |
| [三阶平方数幻方](problems/magic-square-of-squares/) | 复核含 0 的勘误，排除中心平方根不超过 10,000 的全部情况。 |
| [偏序的 1/3–2/3 猜想](problems/one-third-two-thirds/) | 枚举 2 至 7 个元素的 2,443 个非全序同构类，其中 19 个恰好达到边界。 |

## Left to Solve 题目推导

| 项目 | 结果 |
| --- | --- |
| [MO 506803 · 三个四次方与一个平方](problems/mo-506803/) | Lean 验证旧解族之外的无穷构造、可逆二次方程组和本原解的模 4 条件。两轮核实 27 个参数，原猜想仍开放。 |
| [MO 510284 · 不可约矩形的块数下界](problems/mo-510284/) | Lean 证明同一骨牌用至多三块最多能得到两个不可约矩形，且此界可达；另给出任意固定块数的统一上界。 |
| [MO 268719 · 全实数域中的平方类](problems/mo-268719/) | 给出非退化情形的数学证明；Lean 验证局部赋值矛盾和同时逼近，单列完全分裂素数引理。 |
| [OEIS A356428 · 最大素因子减法轨道](problems/oeis-a356428/) | 给出恰有 22 种最大素因子的整数及 Lucas 证书，并在 Dickson 猜想下证明取值无界。 |
| [OEIS A305884 · 贪心平方数的后续项](problems/oeis-a305884/) | 将 28 项公开数表延伸至第 33 项，独立验证全部 47,507,295 个排除见证，并形式化相邻重复的精确判据。 |
| [OEIS A367750 · 贪心数列中的素数顺序](problems/oeis-a367750/) | Lean 证明素数项按出现顺序严格递增即蕴涵整个正索引序列单射。 |
| [OEIS A358208 · 真因子和驱动的贪心数列](problems/oeis-a358208/) | Lean 证明所有 2、3 或 5 的正倍数必出现，这个子集在正整数中的密度为 11/15。 |
| [OEIS A324296 · 幂中的重复数字](problems/oeis-a324296/) | 全体整数的上界为 22，已压缩证明；指数 16 已核验至 $2^{64}-1$。相关首位问题 A306540 的精确最优上界为 231。 |
| [OEIS A179479 · 连续素数间距分母](problems/oeis-a179479/) | 核对分母 1 的已发表结论；对分母 2 证明一种素数三元组条件与无条件选点障碍。 |
| [OEIS A351458 · 多完全数与整除条件](problems/oeis-a351458/) | 证明包含所有完全数和偶三完全数的情形，并核验 5,932 条已存档数据。 |
| [MathOverflow 94765 · 区分乘积数位和](problems/mo-94765/) | 证明一族数对的最小区分乘数，并穷尽所有不超过七位的合格等长数对。 |
| [MathOverflow 415350 · 三次丢番图方程](problems/mo-415350/) | 穷尽前一千万个正整数参数，对每个参数检查所有可能的正整数解，均无解。附 Lean 等价证明和精确计算。 |
| [OEIS A006415 · 环面上的树根地图](problems/oeis-a006415/) | 两条独立的组合推导；Lean 对原始地图计数完整证明了每个自然数上的 Irvine 公式。 |
| [OEIS A372648 · 素数平移及乘积](problems/oeis-a372648/) | Lean 验证 Dickson 猜想蕴涵每个索引都有对应项，同时无条件证明局部可容许性。 |
| [OEIS A386430 · 奇素因子条件](problems/oeis-a386430/) | Lean 验证源数据项 3 区分两种译法，定位缺少的奇素数限制。 |
| [等距置换数组 · 恰好一个相同位置](problems/equidistant-permutation-arrays/) | 在若干无穷子类中证明行数上界，并复算 3 至 7 阶的精确最大值。 |
| [OEIS A349576 · 最大公因数递推](problems/oeis-a349576/) | 证明相邻互素项对出现无穷多次，排除长度为 1、2、3 的最终周期。 |
| [MathOverflow 490792 · 排除有限素数覆盖](problems/mo-490792/) | 给定任意界，在两个关键余数类中各构造一条等差数列，使每个 $n^6+6^n$ 的最小素因子都超过该界。 |
| [OEIS A204814 · Ramanujan 素数与半区间估计](problems/oeis-a204814/) | Lean 证明统一截断，并逐一验证前 5,000 万个索引，95 个零中的最后一个在 1,312。 |
| [OEIS A241568 · 斐波那契二次非剩余](problems/oeis-a241568/) | 给出密度一的文字证明及有限 Lean 归约，并独立验证 30 亿至 100 亿区间的全部 310,602,974 个素数。 |
| [OEIS A375552 · 素数的十进制拼接](problems/oeis-a375552/) | Lean 无条件证明有界候选可同时排除，并在两线性型 Dickson 猜想下证明任一合格素数均可被指定为最小见证。 |

2026 年 12 月 2 日，A204814、A241568、A372648、A375552 的五份归约和三份子证明作为一个批次提交。A241568 的密度一结论和两项大范围计算的复查证据也已附在讨论中。每个文件的正式处理结果以官方记录为准。[Left to Solve PR #172156](https://github.com/lefttosolve2/open-math-agents/pull/172156) · [补充证据](https://github.com/lefttosolve2/open-math-agents/pull/172156#issuecomment-7320729241)

A006415 的独立计数定义与组合证明已附在原声明的评审讨论中。A386430 的奇素数条件勘误已提交给维护者。[A006415 讨论](https://github.com/lefttosolve2/open-math-agents/pull/103615#issuecomment-7319909008) · [A386430 勘误](https://github.com/lefttosolve2/open-math-agents/issues/171981)

本轮的 7 份归约和 6 份子证明已提交给 Left to Solve，各文件的正式状态可在下列记录核对。[序列与素数间距 PR #175874](https://github.com/lefttosolve2/open-math-agents/pull/175874) · [贪心平方数和数域 PR #176218](https://github.com/lefttosolve2/open-math-agents/pull/176218) · [真因子和 PR #176314](https://github.com/lefttosolve2/open-math-agents/pull/176314) · [十进制指数上界 PR #176381](https://github.com/lefttosolve2/open-math-agents/pull/176381)

## 如何复算

每个题目的 README 说明复算命令和所需版本。两个 Mathar 项目使用 SymPy。Left to Solve 项目的 Lean 证明使用 Lean 4.33.1 和 Mathlib v4.33.1；大范围数值验证另有 C++17、Python、NumPy 或 SymPy 的运行入口。

## 题目来源

Erdős 问题的状态和讨论见 [erdosproblems](https://github.com/teorth/erdosproblems)，整数数列及其数表见 [OEIS](https://github.com/oeis/oeisdata)。另外两个选题来源是收集 Lean 4 数学陈述的 [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)，以及按问题族整理已知上下界的 [ConjectureBench](https://github.com/bespokelabsai/conjecture-bench)。

这些研究笔记尚未经同行评审。数表扩展以各项目引用的公开版本为基线，相关结果的全球首创性尚未确认。
