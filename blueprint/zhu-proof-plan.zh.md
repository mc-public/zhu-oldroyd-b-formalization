# Zhu 的无阻尼 Oldroyd–B：Lean 4 形式化执行计划

**目标：无条件版。** 两阶段均已批准执行，不以外部假设代替证明。数学口径见
[陈述契约](<statements.zh.md>)、[依赖图](<nodes.yaml>)和
[验证清单](<../formalization.yaml>)。开工基线有 14 个占位，其中 12 个是工作目标，
2 个只用于审阅字面读法。验证清单只记录当前分支的声明；待证签名保留在
[研究草案分支](https://github.com/mc-public/zhu-oldroyd-b-formalization/tree/draft/zhu-statement-contract)。

## 1. 范围与阶段

- **第 I 阶段：** 在已有解上，无新增外部假设地证明归一化系数下的命题 3.1、
  插值、引理 3.2/3.3、式 (4.1) 和有限区间小能量保持。线性波方程是可并行的
  辅助目标，不阻塞这条链。这个阶段不声称构造了 PDE 解。
- **第 II 阶段：** 恢复一般正系数，处理局部存在、同解类唯一性、延拓、粗数据与
  光滑性保持，再构造整体解和 Hookean 原变量。所有输入须证明或从经审计的库定理
  推出；不以引用或条件结果作为无条件目标的验收证据。
- 整体结果沿用工作解类：小数据得到能量类解；光滑数据另有正时间的经典代表。
  [字面稿](<https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Printed.lean>)不参加证明或正式导入；不假定粗应力
  瞬时变光滑，也不声称两种结论等价。不做 Tao 的证明、Remark 1.2 的去负阶条件，
  或另一个维数的推广。若需改公开陈述或接受新假设，先请用户审阅。

## 2. 原文定位与先审事项

证明按用户给出的 [arXiv:1708.06172v2](https://arxiv.org/abs/1708.06172v2)
TeX 读取，陈述及对外编号仍按 [JFA 刊本](https://doi.org/10.1016/j.jfa.2017.09.002)
与现有契约核对。下面是本地 TeX 这份字节版本的定位；不要直接拿刊本式号查 v2。

```
SHA-256 398226b4a8f263ef880bd2955b744f7dcb71764f72aba59619061957174dcdf8
```

| 对外编号 | TeX 标签或行 | 对应入口 |
| --- | --- | --- |
| (1.1)、定理 1.1 | `eq:1.1`、`thm`，93–116、157–162 | [PDE 模型](<../OldroydB/Model.lean#L120-L140>)、[整体草案](<https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Global.lean#L19-L27>) |
| (1.5) | `lin`，172–185 | [线性草案](<https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Linearized.lean#L22-L38>) |
| (2.1)/(2.2)、推论 2.1 | `Hk`、`eqG`、`cor`，199–210、225–275 | [变量变换与初值估计](<https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Estimates.lean#L19-L29>)、[推论草案](<https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Global.lean#L29-L35>) |
| (3.1)/(3.2)、命题 3.1 | `energy1`、`energy2`、`prop`，290–358 | [能量定义](<../OldroydB/Energy.lean#L97-L151>)、[已证的命题 3.1](<../OldroydB/ProjectedCommutator.lean#L20-L25>) |
| 引理 3.2 | `lem1`，365–568，`N₁–N₇` | [基本能量目标](<https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Estimates.lean#L39-L45>) |
| 引理 3.3 | `lem2`，572–828，`M₁–M₈` | [带权能量目标](<https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Estimates.lean#L47-L53>) |
| (4.1)/(4.2) | `eq:4.1`、`eqEtotal2`，831–842 | [总能量与连续性论证](<https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Estimates.lean#L55-L69>) |

优先复核的不是文字拼写，而是会让证明用到未给定范数的中间式：

- **`N₅`**（489–499）：原稿右端写成 `‖∇u‖_{H³}`，基本耗散不控制这个量。
  直接用 `‖|D|⁻¹ Δu‖_{H²} = ‖∇u‖_{H²} ≤ ‖u‖_{H³}`。
- **`M₅`、`M₈`**（694–699、763–813）：`M₅` 按 `Q` 对 `τ` 和 `∇u`
  的双线性重新展开二阶导数；不要照录两个应力因子的那一项。`M₈` 从应力方程重推
  `div Q` 的负号；按定义权重只乘一次，并保留权重求导及两端的交叉项。
- **Hookean 初值**（263–275）：v2 最后一行用了 `‖F₀−I‖_{H³}²`；这不由
  小数据假设给出。用 `H²` 乘积和负阶低频估计，达到刊本给出的数据范数平方界。
- **正则性与局部理论**（157–162、837–842）：有限能量不是高阶求导许可，也不是
  局部存在。保留应力粗糙静态解作为口径检查；它目前是纸面诊断，不是 Lean 反例。
  上述中间式若不能在原假设内补足，记录缺口，不靠改定理过关。

## 3. 可派发任务卡

「依赖」表示下游**写证明**前要拿到的已审计接口；可以提前只读检索。
一张上游卡分成小项时，只等直接需要的接口，不必等全卡结束。表中模块是建议的
独占输出，每次实际只派一个已冻结签名的引理或一小组同类结论。涉及多个编号的
卡按编号拆派，同一模块不并写。标记「主审」的工作不整包交给低级模型。

| 卡 | 依赖 | 独占输出／可验收结果 |
| --- | --- | --- |
| `G00` | — | 主审：记录源版本、当前 Git/构建/占位基线；确认目标签名及首发接口。 |
| `A01` | `G00` | `OldroydB.ScalarBootstrap`：按原签名证 `bootstrap_4_2`。在 `[0,t]` 用介值定理取到 `2δ` 即矛盾，覆盖 `T=0`。 |
| `A02` | `G00` | `OldroydB.HookeanReduction`：先证明矩阵恒等式，再证 `hookean_reduction`。核对 `b=-1, μ₂=2`、`I` 的散度为零、应力对称及 `Ioc` 右端点。 |
| `A03` | `G00` | `OldroydB.LeraySymbol`：`P(ξ)` 幂等、Hermitian 自伴、欧氏平方模收缩，且余投影落在 `ξ` 方向；单列 `ξ=0`。 |
| `A04` | `G00` | `OldroydB.TransportIdentities`：分量乘积法则、二阶混合偏导、`div(u·∇τ)` 展开；若 `q` 无旋，将 `u·∇q` 化为梯度减去第二个收缩项。 |
| `B01` | `G00` | `OldroydB.SpectralSobolev`：Plancherel、a.e. 代表换元、弱导数的频率公式、整数阶谱范数对应。先完成 `L²` 坐标与一阶导数接口，再递推，不假定场是 `L¹`。 |
| `B02` | `A03`, `B01` | `OldroydB.LerayL2`：谱投影在线性空间 `L²` 的实现、压掉 `L²` 梯度、保留无散场、纵向部分无旋、与弱导数可交换的定义域。 |
| `B03` | `G00` | `OldroydB.WeightedTime`：Hölder、Cauchy–Schwarz、可吸收的 Young 不等式及两条全时间可积权重；常数不得依赖 `T`。 |
| `B04` | `A03`, `B01` | `OldroydB.EnergyInterpolation`：不使用 PDE，按原签名证 `E₁ ≤ C√E₀√E₂`；分开处理逐时上确界和时间积分。 |
| `B05` | `B01` | `OldroydB.SobolevProducts`：分别交付所需 Sobolev 嵌入、`L³` 插值、齐次速度估计及 `H²/H³` 乘积界；只补后续实际使用的指数。 |
| `B06` | `B01`, `B05` | `OldroydB.LowFrequency`：`L² ∩ L^{6/5}` 输入的 `‖Λ⁻¹ f‖₂ ≲ ‖f‖_{6/5}`，其中 `Λ=(-Δ)^{1/2}`；另证散度抵消一个负阶导数。不能用 `H²` 取代低频项。 |
| `C01` | `A04`, `B02` | `OldroydB.ProjectedCommutator`：按原签名证 `prop_3_1`，逐项核对 `CommutatorDomain`；不要要求势函数本身在 `L²`，不要加应力对称或 `div u=0`。 |
| `C02` | `A04`, `B02`, `B05` | `OldroydB.ProjectedEvolution`（主审接口）：`projected_div_strain`、投影后的动量与应力散度方程、`pDivSpectrum` 与物理 `w` 相符。压力没有预设全空间 `L²`。 |
| `C03` | `B03`, `C02` | `OldroydB.EnergyIdentities`（主审接口）：空间和时间分部积分、时变内积、权重求导。用弱导数或光滑化极限从现有 `EnergyInterval` 证能量恒等式所需前提。 |
| `E11` | `B03`, `B04`, `B05`, `B06`, `C03` | `OldroydB.BasicLevels`：`N₁=0`，`N₂–N₄` 的时间积分上界，得 `E₀,₁`；`N₃/N₄` 的全时间常数要由权重控制。 |
| `E12` | `B02`, `B03`, `B05`, `C03` | `OldroydB.BasicDissipation`：从投影动量式得 `N₅–N₇`，保留 `N₇` 时间端点，用 Young 吸收 `E₀,₂`，输出含 `E₀,₁` 的上界。 |
| `E21` | `B03`, `B04`, `B05`, `C01`, `C03` | `OldroydB.WeightedLevels`：`M₁=0`，`M₂` 由插值控制；分派 `M₃`、`M₄` 三子项、`M₅`，合成 `E₂,₁`。 |
| `E22` | `B03`, `B04`, `B05`, `C01`, `C03` | `OldroydB.WeightedDissipation`：`M₆/M₇` 乘积界，`M₈` 时间交叉项与应力输运；输出含 `E₂,₁` 的 `E₂,₂` 上界。 |
| `E30` | `A01`, `E11`, `E12`, `E21`, `E22` | `OldroydB.APriori`（主审集成）：先合成引理 3.2/3.3 和 (4.1)，再证 `E` 连续、`E(0)` 受初始数据范数平方控制，调用 `A01` 得有限区间一致界。 |
| `J01` | `G00` | 辅助：沿用[线性草案](<https://github.com/mc-public/zhu-oldroyd-b-formalization/blob/draft/zhu-statement-contract/Draft/Linearized.lean#L29-L38>)证 `damped_wave_1_5`。对给定的线性 `(u,w)` 约化方程消元；不是 `E` 系列前置。 |
| `X01` | `B01` | `OldroydB.CoefficientScaling`：正系数双向缩放、弱/经典方程、数据范数和右迹的转移；`b` 不变。 |
| `X02` | `G00` | 主审：核对 §4 引用的局部理论；列出适用范围、寿命/重启判据、同解类唯一性的精确类型。库或文献不足则报告，不登记为事实。 |
| `X03` | `X02`, `B05`, `C03` | 主审拆分局部理论和逼近任务：满足相同范数的光滑逼近、非线性取极限、强右迹和高阶保持，或证已有局部理论已给出这些接口。 |
| `X04` | `X01`, `X03`, `E30` | `OldroydB.GlobalExistence`（主审集成）：小阈值先于任意数据，用已证明的延拓判据排除有限寿命，再拼接全时间解并证同类唯一性。 |
| `H01` | `B05`, `B06` | `OldroydB.HookeanInitial`：`U=F₀−I`，展开 `G₀=U+Uᵀ+UUᵀ`，证 `hookean_initial_stress_bound`；同时给双线性连续界以传递强时间迹。 |
| `H02` | `B05`, `B06`, `C03` | `OldroydB.HookeanTransport`（主审接口）：在给定速度下从 `F₀` 解输运，证 `F−I` 的数据范数与迹、`FFᵀ−I` 的弱方程及线性应力唯一性。 |
| `H03` | `A02`, `H01`, `H02`, `X04` | `OldroydB.HookeanGlobal`：恢复原变量 `(u,F)`，对任意同类竞争解比较应力再比较 `F`；不加 div–curl、行列式约束，不取矩阵平方根。 |

### 给执行模型的证明提示

- **`C01`：** 令 `q = div τ − w`。先由 `q` 的谱在 `ξ` 方向推出分布无旋，
  再用 `q` 的 `C¹` 代表得到逐点的 `∂ᵢqₖ = ∂ₖqᵢ`。此时 `∇(u·q)` 的 `L²`
  性质可由命题已有的四个输入和逐点恒等式推出；不先假定 `u·q` 是 `L²` 势。
  投影消梯度时，可先在紧支测试上证明弱旋度为零，再用 Mathlib 的
  `SchwartzMap.dense_hasCompactSupport` 把等式推到全部 Schwartz 测试。
- **`B04`：** 取 `r=2π‖ξ‖`、`x=r²`。例如
  `(1+x+x²)² ≤ 2(1+x+x²+x³)(1+x)`；应力上确界用 `|ŵ| ≤ r|τ̂|`，
  再作频域 Cauchy–Schwarz。耗散项在时域再作 Cauchy–Schwarz；还需核对
  measurability 和 `ENNReal` 的有限性，不把 `∞.toReal` 当成真实范数。
- **`B03/B05`：** 分别证明 `∫₀ᵀ (1+s)^{-2} ds` 和 `∫₀ᵀ (1+s)^{-3/2} ds`
  有统一上界。用它们处理 `∫‖∇²u‖_{H¹}` 和
  `∫‖∇u‖₂^{1/2}‖∇²u‖₂^{1/2}`（第二式用时间 Hölder 指数 `2,4,4`）。
  结合 `‖∇u‖∞ ≲ ‖∇²u‖_{H¹}` 推出 `∫₀ᵀ ‖∇u‖∞ ≲ E₂(T)^{1/2}`，
  不制造全应力耗散。`B06` 优先尝试齐次 Sobolev 对偶，或审计现有势算子。
- **`C02`：** 先尝试用无散测试得到投影方程，验证测试函数的逼近和弱时间导数；
  不对仅局部可积的压力或未知属于 `L²` 的压力梯度直接套 `L²` 投影。
- **`C03/E30`：** 现有 [EnergyInterval](<../OldroydB/Cauchy.lean#L62-L71>)
  只给方程所用的经典导数和定性的能量有限性。高阶能量式若先在平滑层上证，
  必须再交付回到原假设的极限桥接。用连续的能量密度、运行上确界和积分推出
  `E` 的连续性，核对时间区间缩短及端点。引理 3.3 右边先用 `E₀(t)`，
  合成 (4.1) 时才用引理 3.2 换回 `E₀(0)`。
- **`X01`：** 令 `γ=√(μ₁μ₂)`、`s=γ²t/μ`、`y=(γ/μ)x`，由归一化解
  `(v,S,π)` 取 `(u,τ,p)=(γv, μ₂S, γ²π)(s,y)`。验证反变换，及变换前后
  `Ḣ⁻¹∩H²` 范数的有界性、无散与对称、强右迹、压力规范和解类保持。
- **`X02/X03`：** 核对引用是否确实覆盖 `ℝ³`、`a=0`、给定的 `b` 范围及
  当前数据空间；不能把更光滑数据或有阻尼的解直接当成所需结论。按需拆成局部
  存在、重启/延拓、能量类差分唯一性、逼近、光滑性保持。高阶范数有限不等于小。
- **`H02/H03`：** 直接输运 `U=F−I`，源项是 `(∇u)U+∇u`。验证其强右迹，
  再证明 `FFᵀ−I−τ` 解同一速度下零初值的齐次张量输运方程；由唯一性消去它。
  对分布解还需证明乘积法则，不能只调用 `A02` 的经典变换。

## 4. 并排运行与交付方式

1. **先核对基线再试跑。** `G00` 记录分支、暂存快照、源版本和已有占位，先用
   第 5 节的草案及项目规则检查复现基线；检索公开 Lean 语料，避免重做同一论文。
   通过后首发 `A01`（实分析）、`A02`（矩阵及乘积求导）、`A03`（频率矩阵），
   各写一处，默认 2–3 个并发写入任务。之后可交错派 `A04/B01/B03`。
2. **接口就绪即放行下游。** 优先补 `B/C` 链。两块耗散估计可保留对应的
   `E₀,₁` 或 `E₂,₁` 在右端，不等相应块的上界，最后才做吸收与合成。
   `J01` 不抢主链资源。`X02` 可与第 I 阶段同时做只读审核；
   `X01/H01/H02` 各自等接口，不必等到主定理完成。
3. **单写者集成。** 工作者动手前先读[工程规则](<../AGENTS.md>)，
   再通读 `.agents-rule/*.md`（含模板）；不动共同入口、蓝图、清单、检查器、
   依赖锁或别人的文件。
   这些入口及现有草案中的兼容包装由主审统一改，保持精确的公开签名和注释。
   现有工作树含未提交的工程配置，先保留；并行用独占叶文件，或在获准的干净
   基线上建工作树。不自动 `stash`、提交或推送。不共享可写的 `.lake/build`，
   同一工作树的 Lake 构建由一处串行调度；大缓存继续放在项目外的 F 盘。
4. **每张卡带回执。** 主审发卡时附定理完整类型、源标签/行、已通过的依赖、
   唯一可写文件和验收命令。回执报告 `proved` / `blocked`、实际改动、命令结果
   和公理审计；卡住时给出首个未过的 Lean 目标、已查引理、失败原因和建议补件。
   一个有界回合内试一两条实质路径；停在缺失的接口上，不靠反复随机试 tactic。
5. **先查库，再补接口。** 从 Mathlib 的 Plancherel 和 `MemSobolev` 入手；
   PaperLib 已有 `lerayProjL2` 等候选，但须匹配谱约定、域、实/复代表，并核查
   传递公理后才使用。不为一个引理构建整个 PaperLib，不引入未审批的 megatheorem。

**首发卡示例 `A01`：** 取 [标量引理的完整类型](<../OldroydB/ScalarBootstrap.lean#L16-L22>)，
只在新模块 `OldroydB.ScalarBootstrap` 证明 `OldroydB.bootstrap_4_2`。
若某时 `E(t) ≥ 2δ`，介值定理给出 `E(s)=2δ`，由小性条件得到
`δ+C(2δ)^{3/2} ≤ 3δ/2 < 2δ`。验收用 `lake build +OldroydB.ScalarBootstrap`
及 `#print axioms OldroydB.bootstrap_4_2`。不要改现有草案；通过后由主审接线。
`A02` 首派矩阵恒等式，`A03` 首派频率符号幂等式；二者不等 `A01`。

## 5. 验收、暂停与汇报

- **单卡验收：** Lean 文件诊断通过；在仓库根对新模块运行
  `lake build +OldroydB.<Module>`（替换模块名），再审计导出的定理。只有
  `propext`、`Classical.choice`、`Quot.sound` 可以出现在已证依赖里；
  `sorryAx` 或非白名单公理传递过来都不能算完成。
- **批次验收：** 主审审阅差异，运行 `lake build OldroydB Draft`、
  `python script/check.py`、`python scripts/check_draft.py`，把正式结果接入
  [内核审计入口](<../scripts/Audit.lean>)并执行核查。草案检查登记的
  占位不是通过合并门槛；正式入口不导入草案。以零解核对解类非空，以 `F=I`
  核对 Hookean 运输与迹；仍逐条检查量词、常数、符号和物理解的唯一性。
- **第 I 阶段完成：** 审计通过的命题 3.1、两条能量估计、插值和 (4.1)；
  从原有限区间假设启动小能量保持，并导出速度梯度时间可积性。不将 `J01`
  或 Hookean 试跑成功代替这条链，也不把链条完成写成整体存在。
- **第 II 阶段完成：** 主定理与 Hookean 推论逐项核对；两者须在已有工作声明下
  通过，无额外假设或非标准公理。拟入 `main` 的快照另跑 `python scripts/check.py`
  的严格合并门槛；编辑审阅用占位不随正式快照合入。保留
  [开发指南](<../docs/development.md>)中的项目与数学检查分工。
- **必须暂停请示：** 原文与契约实质冲突，或必须改公开假设/结论。库定理不匹配
  则补齐缺失数学，不自动切换到有条件版；逼近暂不能给出承诺的解类时，记录具体
  缺口。只阻断依赖它的卡，其余已批准的独立卡可继续。
