# 三阶平方数幻方 · 中心约束和有限枚举

问题要求三行、三列和两条对角线同和，九格都是互异正平方。对所有中心格 $C=c^2$、$1\le c\le10000$，完整枚举得到 0 个解。四阶及以上的存在性已有证明，三阶完整问题仍开放。[Left to Solve](https://lefttosolve.com/p/MagicSquares.exists_magic_square_squares) · [Rome 与 Yamagishi](https://link.springer.com/article/10.1007/s40993-025-00671-5)

在本目录运行 `python check_centres.py`，仅需 Python 标准库。

若公共和为 $S$，把穿过中心的四条线相加，得到 $4S=3S+3C$，所以 $S=3C$。相对两格必相加为 $2C$。若外围一格为 0，对面就是 $2c^2$，当 $c>0$ 时其质因子 2 的指数为奇数，不能是平方。若中心为 0，所有格都为 0。这也解释了 Gardner 的勘误：含 0 的旧例只满足行列同和。上游已有对应的纠错 Issue 和 PR。[原刊勘误](https://static.nsta.org/pdfs/QuantumV6N4.pdf#page=62) · [Issue #8127](https://github.com/google-deepmind/formal-conjectures/issues/8127) · [PR #8128](https://github.com/google-deepmind/formal-conjectures/pull/8128)

对给定中心收集所有 $d>0$ 使 $C-d,C+d$ 都是正平方。任选相邻两角，其偏移的绝对值记为 $p,q$。另外两对格的偏移绝对值为 $|p-q|,p+q$，由行列和唯一决定。因此只需找 $0<p<q$，使这四个偏移互异且都在表中。反向构造时，第一行为 $C+p,C-p-q,C+q$，第二行为 $C+q-p,C,C+p-q$，最后一行由中心对称得到。这样的构造同时满足八条线的和。

一万个中心中有 1,491 个能凑齐至少四对。跳过 $q=2p$ 导致的重复后，共检查 16,881 对角格偏移。第一个能凑齐四对的中心是 $65^2$，偏移为 2,016、3,000、3,696、4,056，连最小的两个相加都已超出最大值。

[返回项目目录](../../README.md)
