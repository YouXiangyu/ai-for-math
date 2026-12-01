# 个人 AI for Math 成果集

这里整理我使用 OpenAI Codex 研究数学问题的成果。每个问题都有独立的项目文件夹，包含问题来源、证明或计算过程，以及可以在本地运行的验证程序。

## 项目目录

| 项目 | 已完成的结果 |
| --- | --- |
| [Erdős #321 · 互异倒数子集和](problems/erdos-321/) | 将 OEIS A391592 的精确数表从 54 延伸至 62，给出达到最优值的集合及对应上界。 |
| [Mathar · 三行骨牌的四砖交点](problems/mathar-three-row-dominoes/) | 修正猜想 3 的式 (16)，证明猜想 4，并按交点数计算对称等价类。 |
| [Mathar · 直条砖的四砖交点](problems/mathar-straight-bars/) | 修正猜想 12 的式 (36)，给出砖长等于棋盘高度时的通式。 |
| [OEIS A401673 · 恰有四对横竖配对的棋盘](problems/oeis-a401673/) | 给出偶数边长矩形的计数公式，补算 $22\times22$、$24\times24$、$26\times26$ 棋盘的指定系数。 |

## 如何复算

进入项目文件夹，按该项目 README 开头的命令运行。四个项目均使用 Python 3.10 或以上版本。两个 Mathar 项目另外需要 SymPy，可用 `python -m pip install sympy==1.14.0` 安装。

## 题目来源

Erdős 问题的状态和讨论见 [erdosproblems](https://github.com/teorth/erdosproblems)，整数数列及其数表见 [OEIS](https://github.com/oeis/oeisdata)。另外两个选题来源是收集 Lean 4 数学陈述的 [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)，以及按问题族整理已知上下界的 [ConjectureBench](https://github.com/bespokelabsai/conjecture-bench)。

这些研究笔记尚未经同行评审。数表扩展以各项目引用的公开版本为基线，相关结果的全球首创性尚未确认。
