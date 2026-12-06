# A324296 · 幂的十进制相邻重复数字

站内问题问，每个整数 $m\ge2$ 是否都能在 $m^1,\ldots,m^{16}$ 中找到两个相邻且相等的十进制数字。本次构造了**上界 22** 的有限整数证书，覆盖所有输入长度。要达到题目的 16，仍需排除最早命中在第 17 至 22 次幂的情形。[A324296](https://oeis.org/A324296) · [基础数列 A217157](https://oeis.org/A217157)

树节点表示固定十进制前缀 $a$。若 $a^k$ 和 $(a+1)^k-1$ 在指定的高位截断处商相同，而且该商落在所检位置上的两个数字相同，则该节点的每个十进制延长都由同一 $k$ 覆盖。乘上相应的十进制幂只移动已知数字的位置。不能覆盖整个前缀区间时，证书检验恰等于该前缀的有限整数本身，再将区间拆为十个子前缀；这一步防止给整数补零后产生伪命中。证书有 **92,839** 个节点、9,283 个分支、83,556 个整段叶子，最深前缀长 103 位。

运行 `python tree_cert.py audit tree22.json` 可用标准库和整数运算重新检查整棵树。重新生成可运行 `python tree_cert.py create new-tree.json`。[检查程序](tree_cert.py) · [独立字符串审计](audit_prefix_strings.py) · [压缩证书](tree22.json) · [官方提交](https://github.com/lefttosolve2/open-math-agents/pull/176381)

原树形证书被分为 968 个块并编码在 Lean 文件中。`PrefixTree22.bounded` 对所有 $m\ge2$ 证明存在 $1\le k\le22$ 的见证。Lean 4.33.1 已完整检查 968 块和最终拼接，公理审计只列出 `propext`、`Classical.choice`、`Quot.sound`。在 Mathlib v4.33.1 的 Lake 项目中运行 `lake env lean <本目录>/A324296.lean`。[包含证书的单文件 Lean 证明](A324296.lean)

## 复核 #176381 与压缩证明

上游合并了原归约，最初的证明文件收到 `fault: checker produced no verdict (exit 124)`。历史作业先检查一次，再单独重试，记录的两段分别约为 59 秒和 57 秒。公开日志没有给出触发退出的位置。[原始逐文件回执](https://github.com/lefttosolve2/open-math-agents/pull/176381#issuecomment-7374689251) · [历史任务日志](https://github.com/lefttosolve2/open-math-agents/actions/runs/47061717558/job/144099543896)

重新提取原 PR 的文件后，两套独立整数程序核对了其 968 个证书块，Lean 也在已合入的父命题上接受了原证明。修订版使用 15,452 个半开区间、242 个检查块；单独检查 80 个需要处理的短整数例外。两版都证明同一个无条件的统一上界 22。使用相同的 Lean 4.33.1、父模块和 `-j1` 参数各运行一次，证明文件用时从 301.09 秒降至 30.83 秒，观测到的 Windows 峰值工作集从 7.18 GiB 降至 5.28 GiB。计时包括启动该 Lean 进程和读入已编译依赖；机器负载和系统缓存会影响数值。[新证书及复算](interval22/README.md) · [原 PR 的复核请求](https://github.com/lefttosolve2/open-math-agents/pull/176381#issuecomment-7457509021)

## 指数 16 的有限范围进展

在 $2\le m\le2^{64}-1$ 上，精确整数计算证实前 16 次幂必有相邻相同数字。对同一范围独立使用指数上界 15 重新穷举，唯一未命中的是 $m=2$，且 $2^{16}=65536$。原题仍需覆盖 $m\ge2^{64}$。[搜索完备性、范围和复算命令](uint64/README.md)

相关的 A306540 只要求幂的正规化首部为 99 或 100，并有自己的末尾补零约定。对此已经完整地在 Lean 中证明所有 $n\ge1$ 的上界 231，且 $n=101$ 的最小合格指数恰为 231。论证使用单位圆上的 232 个倍点，以及两个经过整数验证的严格比例界。两个问题采用不同判据。[A306540 证明与复算](prefix-bound/README.md)

[返回项目目录](../../README.md)
