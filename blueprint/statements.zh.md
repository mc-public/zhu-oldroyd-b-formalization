# Zhu (JFA 2018)：现在要证明哪些命题？

这里对照的是 [期刊版](https://doi.org/10.1016/j.jfa.2017.09.002)。本文区分
[已验证的中间命题](<../README.md#proved-intermediate-statements-from-the-paper>)
与仍在研究草案分支的待证陈述。Lean 对含占位的陈述只检查定义和类型，不验证推导。
下文的常数不是对某条给定解事后选取的。

## 1. 一个方程组，两种正则性读法

空间是全空间 $\mathbb R^3$，没有边界或周期条件。未知量是速度 $u$、标量压力 $p$ 和对称应力矩阵 $\tau$。约定 $A_{ij}=\partial_j u_i$，$(\operatorname{div}\tau)_i=\sum_j\partial_j\tau_{ij}$。写 $D=(A+A^\top)/2$、$\Omega=(A-A^\top)/2$，并设

$$Q_b(\tau,A)=\tau\Omega-\Omega\tau+b(D\tau+\tau D).$$

那么 (1.1) 是

$$\partial_t u+u\cdot\nabla u-\mu\Delta u+\nabla p=\mu_1\operatorname{div}\tau,\qquad \operatorname{div}u=0,$$
$$\partial_t\tau+u\cdot\nabla\tau+a\tau+Q_b(\tau,\nabla u)=\mu_2D.$$

[模型](../OldroydB/Model.lean)保留一般的 $a$；定理 1.1 取 $a=0$，不在应力方程里添加扩散。参数 $\mu,\mu_1,\mu_2>0$、$b\in[-1,1]$ 固定以后，**先**选 $\varepsilon>0$，**再**对任意无散初速度和对称初应力，要求

$$X(u_0)+X(\tau_0)\le\varepsilon,\qquad X(f)=\||D|^{-1}f\|_{H^3}.$$

此处 $|D|=(-\Delta)^{1/2}$，不是应变矩阵 $D(u)$。取 $r=2\pi|\xi|$，对每个分量用 Plancherel Fourier 变换，$X(f)^2$ 的谱权重为 $r^{-2}+1+r^2+r^4$（忽略零测的单点）。因此是 $\dot H^{-1}\cap H^2$ 的一种等价范数，而不是单纯的 $H^2$。代码使用扩展非负实数：不在 $L^2$ 的输入和发散的范数不会被误当成零。小性作用在**两个范数之和**，不是平方和。初值是右侧的强范数迹，不只是随意指定 $t=0$ 的函数值。

刊本结论写作“唯一的整体经典解”。[字面稿](https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Printed.lean)保留这一读法：正时间逐点满足方程；速度有连续的一阶时间导数与一、二阶空间导数，应力有连续一阶时间和空间导数，压力要求空间一阶，所用导数在时空联合连续。唯一性在能量类中比较每一非负时刻的 $(u,\tau)$（空间几乎处处相等）；压力不作为唯一对象，给它加一个只依赖时间的函数不改变方程。

**为什么不能悄悄把这当作已确定的正则性升级？** 取 $g(x)=\delta\chi(x)|x|$，$\chi$ 是原点附近为 1 的光滑紧支截断。其二阶弱导数在原点附近为 $O(|x|^{-1})$，在三维平方可积；紧支且 $L^1$ 又使低频的 $|\xi|^{-2}|\hat g|^2$ 可积。因此 $X(g)$ 有限且可以任意小，但 $g$ 在原点不可微。取 $u=0,\ \tau=gI,\ p=\mu_1g$，动量的压力梯度恰好抵消应力的散度，应力则根本不随时间改变。这是纸面上的静止分布解，不是本项目已验证的反例；它说明为何不能把所有小能量数据的应力都假定有瞬时平滑效应。

因此还单列了[建议的工作签名](https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Global.lean)。在原文的小范数假设下，它要求整体存在唯一的能量类解；**若**初值每个非负整数阶的 Sobolev 范数都有限（不要求高阶小），还要求可取正时间的逐点经典代表。具体地，$u,\tau$ 在数据空间内随时间连续，且 $u\in L^2([0,T];H^3)$ 对每个有限 $T$ 成立；[方程本身](../OldroydB/SobolevSolutions.lean)用光滑紧支时空测试函数表达，$Q_b$ 中的 $\nabla u$ 是通过分部积分刻画的弱梯度。唯一性仍与所有同类解比较，而非只与光滑解比较。此版本与刊本文字的等价性**没有**被假设；两份草案不相互引用。Remark 1.2 对去掉负阶条件的展望不作为要证明的定理。

## 2. 能量为什么选 $w=\mathbb P\operatorname{div}\tau$？

令 $\mathbb P$ 为全空间 Leray 投影，非零频率的矩阵是 $I-\xi\otimes\xi/|\xi|^2$。它消去梯度，特别是压力。先把三个正系数归一为 1，并考察线性化系统。由于无散速度满足 $\mathbb P\operatorname{div}D(u)=\tfrac12\Delta u$，在变量 $(u,w)$ 下有 $u_t-\Delta u=w$、$w_t=\tfrac12\Delta u$。对第一式求时间导数，代入第二式，便得到 $u_{tt}-\Delta u_t-\tfrac12\Delta u=0$；再对第二式求时间导数并用第一式，就得到 $w$ 的同一方程。这是[式 (1.5) 的辅助目标](https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Linearized.lean)，不是说非线性解也满足无源波方程。它提示：可利用的是 $w$ 的耗散，而不是整个 $\tau$ 的耗散。

到了非线性方程，先输运再作投影散度与先作投影散度再输运并不相同。[命题 3.1](<../OldroydB/ProjectedCommutator.lean#L20-L25>)准确描述这处差异。设 $q=\operatorname{div}\tau-w=\nabla\Delta^{-1}\operatorname{div}\operatorname{div}\tau$。则

$$\mathbb P\operatorname{div}(u\cdot\nabla\tau)=\mathbb P(u\cdot\nabla w)+\mathbb P B-\mathbb P C,$$
$$B_i=\sum_{j,k}\partial_j u_k\,\partial_k\tau_{ij},\qquad C_i=\sum_k\partial_i u_k\,q_k.$$

主项只输运可控的 $w$，其余两项都有导数落在 $u$ 上。Lean 版本写清四个外层投影的 $L^2$ 定义域，并显式选择可微的 $w$ 代表；结论是几乎处处的谱等式。无需给这个代数恒等式额外添加 $\operatorname{div}u=0$ 或 $\tau=\tau^\top$。

## 3. 两个引理怎样通向整体结论？

以下 $\|\cdot\|_k=\|\cdot\|_{H^k}$，$\|\cdot\|_0=\|\cdot\|_{L^2}$。所有上确界都取 $0\le s\le t$；括号中的场在 $s$ 时刻取值。三个[能量定义](../OldroydB/Energy.lean)是：

$$\mathcal E_0(t)=\sup_s\{X(u)^2+X(\tau)^2\}+\int_0^t(\|u\|_3^2+\||D|^{-1}w\|_2^2)\,ds,$$
$$\mathcal E_1(t)=\sup_s(1+s)(\|u\|_2^2+2\||D|^{-1}w\|_2^2)+\int_0^t(1+s)(\|\nabla u\|_2^2+\|w\|_1^2)\,ds,$$
$$\mathcal E_2(t)=\sup_s(1+s)^2(\|\nabla u\|_1^2+2\|w\|_1^2)+\int_0^t(1+s)^2(\|\nabla^2u\|_1^2+\|\nabla w\|_0^2)\,ds.$$

权重让高阶耗散在较晚的时间仍受到约束。中间能量满足 $\mathcal E_1\lesssim \sqrt{\mathcal E_0\mathcal E_2}$，所以只需分别估计两端。对已存在于 $[0,t]$ 上的足够正则、能量有限的解，[引理 3.2 与 3.3](https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Estimates.lean)的目标分别是

$$\mathcal E_0(t)\lesssim \mathcal E_0(0)+\mathcal E_0(t)^{3/2}+\mathcal E_2(t)^{3/2},$$
$$\mathcal E_2(t)\lesssim \mathcal E_0(t)+\mathcal E_0(t)^{3/2}+\mathcal E_2(t)^{3/2}.$$

第二式右边的第一项是**当前**能量；把第一式代入它才出现初始能量。于是令 $E=\mathcal E_0+\mathcal E_2$，便得到 (4.1) $E(t)\le C\mathcal E_0(0)+C E(t)^{3/2}$。常数在选取解和时间之前确定。非线性项比 $E$ 高半阶：若 $C\mathcal E_0(0)\le\delta$、$E(0)\le\delta$ 且 $C\sqrt{2\delta}\le1/4$，连续能量第一次碰到 $2\delta$ 时，(4.1) 的右边却不超过 $3\delta/2$。这排除了这样的首次碰触，而不是凭一个代数不等式就构造出了整体解。最后仍需要与该解类一致的**局部存在、唯一性与延拓准则**，以及适用于粗数据的逼近论证。它们在蓝图中登记为待做，不是项目公理。

## 4. Hookean 推论说的是原变量 $F$，不只是一种应力

[系统 (2.1)](../OldroydB/Model.lean) 的动量右端是 $\operatorname{div}(FF^\top)$，形变梯度满足 $(\partial_t+u\cdot\nabla)F=(\nabla u)F$。令 $G=FF^\top-I$，乘积求导给出 $(\partial_t+u\cdot\nabla)G=(\nabla u)G+G(\nabla u)^\top+2D(u)$。把前两项移到左边，恰是 $Q_{-1}(G,\nabla u)$。所以 (2.2) 的参数是 $(\mu,\mu_1,\mu_2,b)=(1,1,2,-1)$。[Remark 2.2 的初值估计](https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Estimates.lean)是 $X(G_0)\lesssim X(F_0-I)+X(F_0-I)^2$。

[推论 2.1](https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Global.lean)的目标：对无散的 $u_0$，若 $X(u_0)+X(F_0-I)$ 充分小，则原系统的 $(u,F)$ 整体存在且唯一，采用与定理 1.1 一致的正则性读法。不添加 $F_0$ 的 div–curl 或行列式约束。由于 $F\mapsto FF^\top$ 并不单射，不能对 $I+G$ 任取一个矩阵平方根来结束证明；要用已经得到的速度，在给定 $F_0$ 下解输运方程，再证明所得应力与 $I+G$ 一致。
