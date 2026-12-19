# PF 两箔透射读数的经典程序对照

2026-12-19 · 开封后的开发诊断 · [事先列出的计算设置与两次程序接口修复](classic_plan.md) · [同一任务的原子计算](pf.md) · [数值摘要](../results/classic_pf.json) · [独立单位检查](../results/classic_units.json)

**本次最重要的观察是近边误差集中，但不能全部用能量位置解释。** FEFF10 原生零动量能量高于铌的固定分窗线 17.58 eV。两者之间只有 50 行，却贡献了全窗 39.77% 平均绝对相对误差中的 21.14 个百分点。除去这段作诊断，其余 378 行的误差仍有 21.09%。没有移动任何曲线。FDMNES 的光子能量使用内置元素边位表，必须与 FEFF 原生能标分栏解读。

## 一次实验，两个吸收体

[NIMS 3639](https://doi.org/10.48505/nims.3639) 为 PF BL-9C 的 18 µm 铌箔，[NIMS 3640](https://doi.org/10.48505/nims.3640) 为同源的 10 µm 锆箔。沿用 [PF-Main/1 的读档与条件](../experiments/pf_inputs.py)，按观测角换算光子能量。只使用 $[18935.6,19085.6)$ eV 的 428 行，不重采样实验。给定两次入射臂和锆的透射臂，预测铌主样透射臂

$$
\widehat I_{1,\mathrm{Nb}}(E) =
 I_{0,\mathrm{Nb}}(E)\,
 \mathcal I_E\left[\frac{I_{1,\mathrm{Zr}}}{I_{0,\mathrm{Zr}}}\right]
 \exp[\tau_{\mathrm{Zr}}(E)-\tau_{\mathrm{Nb}}(E)],
\qquad
\tau_j=\frac{N_A\rho_j t_j}{M_j}\sigma_j .
$$

厚度换为 cm，摩尔质量用 g/mol，截面用 cm²/原子。锆的重复能量行先分别求和再求比，随后线性插值。原始通道的单位、偏置、仪器响应是否稳定及样品真实面密度均未独立确认。两箔的结构采用[室温 bcc Nb](https://doi.org/10.1107/S002188987000554X) 和 [hcp α-Zr 表 V-1](https://oecd-nea.org/upload/docs/application/pdf/2020-09/chemical_thermodynamics_of_zirconium_volume_8.pdf#page=111) 的模型。两片实物未做独立相鉴定。本任务只检验跨箔传递，不能据此分别辨识两种材料的绝对吸收误差或证明探测器标定正确。

相对误差为 $\widehat I_1/I_1-1$，MARE 为逐行绝对值平均。$\Delta\log$ 是对数预测比在固定边后 20 至 40 eV 与边前 45 至 25 eV 两窗间的均值差，正值表示预测的透射下降不足。下列三段分别以已登记的原子计算阈值 18974.9383 eV 和固定分窗线 18985.6 eV 为界，行数为 113、30、285。零动量诊断另算，不改变评分窗。

| 程序与物理组成 | 全窗 MARE | 下段 | 两界之间 | 上段 | $\Delta\log$ |
|---|---:|---:|---:|---:|---:|
| FEFF10 K + RLDA 非 K，原生能标 | 39.77% | 11.07% | 74.53% | 47.49% | +0.461 |
| 同一模型，步长减半 | 39.77% | 11.07% | 74.56% | 47.49% | +0.461 |
| 同一模型，扩大散射半径 | 40.08% | 11.02% | 74.40% | 47.98% | +0.462 |
| FEFF10 原子背景 $\mu_0$ + RLDA 非 K | 37.29% | 11.30% | 73.31% | 43.80% | +0.417 |
| FEFF10 只算 K，故意缺壳 | 51.29% | 5.30% | 95.33% | 64.88% | +0.460 |
| FDMNES K + RLDA 非 K，表列能标 | 17.07% | 14.37% | 45.20% | 15.18% | +0.340 |
| 原有 RLDA 全壳原子，ΔSCF 能标 | 7.00% | 8.62% | 41.95% | 2.68% | +0.132 |

无吸收差的对照为 97.38%。保持经典 K 通道固定，用预先指定的 Kissel 非 K 代替 RLDA 后，FEFF10 和 FDMNES 分别为 38.95% 与 16.40%。这是独立的背景敏感度检查，未据分数选择主模型。各软件运行只给出 K 部分。表中带有非 K 的行都是明确的组合模型。经典程序计算开始前已经知道本组原子模型结果，缺少独立盲测。不能据这对箔断言原子方法在一般 XAS 上优于固体方法。

## 绝对截面和能量是如何核实的

### FEFF10 顺序程序

[官方手册第 2.8.4 节](https://times-software.github.io/feff10/assets/doc/feff10_users_guide.pdf#page=28)给出了所选边的截面单位。依本机授权版本 `XSPH/xsect.f90` 的长度因子和 `FF2X/ff2xmu.f90` 第 349–419 行，`xmu.dat` 第一列为光子能量，第四列为含散射的 $\mu$，第五列 $\mu_0$ 是同一 K 边的原子项，第六列是差值。第四和第五列只能择一。`ABSOLUTE` 使输出归一化因子等于 1，$1\,\mathrm{Å}^2=10^{-16}\,\mathrm{cm}^2=100\,\mathrm{Mb}$，其中 Mb 表示 megabarn。每次读档都查吸收原子、K 边、无外加位移、归一化因子、$\mu=\mu_0+\chi$、能区、实际网格和 SCF 完成状态。

另做一轮只去掉 `ABSOLUTE` 的实跑。两份归一化输出的表头因子为 $1.1195\times10^{-4}$ 和 $1.1894\times10^{-4}$ Å²。乘回后两列全网格最大相对差为 Nb $1.71\times10^{-10}$、Zr $2.52\times10^{-5}$，在表头五位有效数字允许的误差内。手册示例写 +100，本机源代码和实际表头为 +50，本次使用各自文件中的打印值。

`XSPH/xsphsub.f90` 第 250–259 行的 Elam 边位强制选项未启用，未加 `CORRECTIONS`。在输出第一列直接定位 $k=0$，得到 Nb 19003.1791、Zr 18014.7523 eV。第二列在这两行分别约为 −9.21 和 −10.23 eV，不能据其零点给光子轴重新定标。$k=0$、表列边位、导数峰以及实物电离阈值是不同定义。

Nb 采用 5.2 Å 的全多重散射团簇，另试 6.2 Å，能量步长由 1 降到 0.5 eV。Zr 处于远边，采用 6.5 Å 半路径长截断，保留 25/29 条路径，另试 7.5 Å，动量步长由 0.075 降到 0.0375 Å⁻¹。主网格最大步长 0.0750021 Å⁻¹ 以内，网格检查留出 $10^{-5}$ 的输出舍入余量。步长减半与半径扩大时，单点最大预测相对变化分别约为 0.71% 和 2.17%，两次敏感度试验不能确认半径极限收敛。

**失败记录。** 首次 Zr 没有显式 `EGRID`，`phmesh2.f90` 的 `ExafsGrid84` 令远边步长变为 1 Å⁻¹，目标窗内部只剩一个点。改用原定间隔的显式网格后，首批又发现未指定 FMS 半径仍调用 MKGTR 读取 `gg.bin`，出现错误却返回零。两批均不计入主结果。在 Zr 输入显式关闭 FMS 和 MKGTR 后，全部 FEFF 设置在新目录重算。两次主计算和另一次分程记录的六列浮点数逐一相同。分程复跑中两个元素均在 `ff2x` 报告 `IEEE_INVALID_FLAG`，`atomic`、`pot` 及 Nb 的 `fms` 或 Zr 的 `genfmt` 有下溢标志。暂无法排除内部无效运算造成偏差，保留诊断结果，暂停科学和性能排名。

### FDMNES 2021-01-21

采用本机已有顺序 MUMPS 构建，参照[历史源码](https://github.com/gudasergey/fdmnes/tree/b40045ec2ead43d0e5b1576382b42d89c3198fd8)和[官方说明](https://fdmnes.neel.cnrs.fr/theory/)。该构建记录与当前发行版的等价性未验证。Nb 使用半径 4 Å、四阶有限差分、网格 0.20 Å，Zr 使用半径 5 Å 的 Green 多重散射。日志确认非相对论偶极、非磁、Hedin–Lundqvist、激发吸收原子、一个费米能搜索周期。未做多周期 SCF 或热无序采样。

[能量表](https://github.com/gudasergey/fdmnes/blob/b40045ec2ead43d0e5b1576382b42d89c3198fd8/source/tab_data.f90)结合 [coabs.f90](https://github.com/gudasergey/fdmnes/blob/b40045ec2ead43d0e5b1576382b42d89c3198fd8/source/coabs.f90#L214-L232) 显示 `Energpho` 将相对能量加上内置阈值。实际文件头为 18986 与 17998 eV。原生卷积中位移为零，芯空穴宽度 4.14 与 3.84 eV，`Gamma_max` 均为 15 eV。两个能量轴未做后处理校正。

`<xanes>` 按晶胞内等价吸收位点求和，单位 Mb。分别读取 `natomsym_f=2`，再由原生 `Allsite` 单独输出两个位点，各在原计算中取相同的 11 个能量点，逐行验证总谱与原计算一致。两位点输出相同，位点和相对总谱的最大差为 Nb $4.87\times10^{-8}$、Zr $2.13\times10^{-8}$。原生卷积对晶胞总截面作用，换算每原子时除以 2。[convolution.f90](https://github.com/gudasergey/fdmnes/blob/b40045ec2ead43d0e5b1576382b42d89c3198fd8/source/convolution.f90#L1873-L1880) 的低能吸收常数选项默认关闭，文件头的 `Abs_before_edge` 未被添加。该版本只做单次完整双箔计算和位点核查，网格、半径、卷积窗口及构建版本仍可能影响结果。

## 独立量级检查

同一光子能量，每原子截面用 Mb 表示。Kissel 原子表采用自身的壳层阈值，未平移到实验或固体计算。表中 K 与非 K 分开。完整最小值、中位数和最大值见[单位复核摘要](../results/classic_units.json)。

| 光子能量 | 原子 | FEFF K | FDMNES K | Kissel K | RLDA 非 K | Kissel 非 K |
|---|---|---:|---:|---:|---:|---:|
| 18.940 keV | Nb | 0.000125 | 0.000145 | 0 | 0.001849 | 0.002011 |
| 19.000 keV | Nb | 0.001505 | 0.010657 | 0.011393 | 0.001832 | 0.001993 |
| 19.080 keV | Nb | 0.011220 | 0.010706 | 0.011312 | 0.001809 | 0.001970 |
| 18.940 keV | Zr | 0.010457 | 0.009581 | 0.010679 | 0.001665 | 0.001811 |
| 19.000 keV | Zr | 0.010274 | 0.009547 | 0.010599 | 0.001650 | 0.001795 |
| 19.080 keV | Zr | 0.010395 | 0.009825 | 0.010488 | 0.001630 | 0.001774 |

xraylib 固定版本的 [Nb](https://github.com/tschoonj/xraylib/blob/17c3e7287a750bdda3e78ba088ad54e56000e69e/data/kissel/041_pe0sl) 和 [Zr](https://github.com/tschoonj/xraylib/blob/17c3e7287a750bdda3e78ba088ad54e56000e69e/data/kissel/040_pe0sl) 分壳数据以 barn/电子给出，按文件占据数加权后转成 Mb/原子。对非 K 的 14 个壳层分别双对数插值，部分外壳在 19 keV 附近带有原表的高能延拓星号。K 层仅用于独立量级检查。20 keV 正好是各表节点，分壳和与总光电表的相对差分别为 $1.59\times10^{-6}$ 和 $1.17\times10^{-8}$。同能量的光电质量系数为 76.28 和 71.48 cm²/g，[NIST Nb](https://physics.nist.gov/PhysRefData/XrayMassCoef/ElemTab/z41.html) 及 [NIST Zr](https://physics.nist.gov/PhysRefData/XrayMassCoef/ElemTab/z40.html) 给出的总衰减为 77.12 与 72.37 cm²/g。总衰减还含散射。FEFF 和 FDMNES 的输出窗口未覆盖 20 keV，未外推。

共享非 K 模型使用与 PF 相同的中性原子 RLDA、自洽精度和偶极角权。首先用独立 NumPy 传播器在 8 个节点构造七次多项式、11 个点直算检查，再用原 C++ 传播器计算 428 行所有非 K 通道。两种插值实现的最大相对差小于 $5.7\times10^{-9}$。换成直接逐点的 C++ 截面后，两种主预测相对变化均低于 $5\times10^{-10}$。Kissel 与 RLDA 的非 K 幅度差约 8%，对全窗误差有影响，但不足以解释主要偏差。

## 计时边界和复算

顺序、单线程环境、新目录、无前轮中间文件。计时从第一个外部进程启动至最后一个退出，包含程序内的读写，排除编译、生成输入、共同背景、实验读档及评分。操作系统的页缓存未强制清空。各轮主机负载未配对，运行总时间只作成本观察。

| 计算 | Nb | Zr | 合计 |
|---|---:|---:|---:|
| FEFF10 主设置 | 14.663 s | 10.978 s | 25.641 s |
| FEFF10 原样复跑 | 15.154 s | 10.986 s | 26.141 s |
| FEFF10 步长减半 | 21.725 s | 12.056 s | 33.781 s |
| FEFF10 半径扩大 | 55.223 s | 13.445 s | 68.668 s |
| FDMNES 含程序卷积 | 79.842 s | 48.586 s | 128.428 s |

单独计入的 RLDA 非 K 重建包括两次中性原子解与 8+11 点传播。独立 NumPy 复核用 31.58 s，C++ 核单次重建用 1.33 s，后者不含编译和额外 428 点直算。两者是同一背景的不同实现，不能把两项重复相加，也不能把外部进程时间直接与端到端时间比较。

只读公开摘要与合成反例，可在 `XAS` 目录运行

```sh
python3 -B -m unittest discover -s tests -p 'test_classic*.py'
```

本机重放需要有权使用的 [FEFF10 顺序程序](https://times-software.github.io/feff10/)、[FDMNES](https://fdmnes.neel.cnrs.fr/download/) 上述历史版本、按 PF 约定放置的两份 NIMS 原档和固定版本的两个 Kissel 文件。程序不会联网或分发它们。以下环境变量 `ATLAS_ROOT` 为含原档的根目录，`FEFF_SEQ` 为顺序程序目录，`FDMNES_BIN` 为可执行路径，`PRIVATE_ROOT` 为仓库外已有私有目录，`KISSEL_DIR` 为两个表格所在目录。应使用新建空目录，避免覆盖已存证据。

```sh
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
work="$(mktemp -d "$PRIVATE_ROOT/paired.XXXXXXXX")"
export TMPDIR="$work"
cp "$KISSEL_DIR/040_pe0sl" "$KISSEL_DIR/041_pe0sl" "$work/"
python3 -B -m experiments.classic_run --seq "$FEFF_SEQ" --out "$work/native"
python3 -B -m experiments.classic_run --fdmnes "$FDMNES_BIN" --out "$work/fdm"
python3 -B -m experiments.classic_check --atlas-root "$ATLAS_ROOT" --work "$work" \
  --points "$work/points.json" > "$work/report.json"
python3 -B -m experiments.classic_units --atlas-root "$ATLAS_ROOT" --work "$work" \
  --audit-dir "$work/unit" --seq "$FEFF_SEQ" --fdmnes "$FDMNES_BIN" > "$work/units.json"
```

[生成与运行](../experiments/classic_run.py)保存输入、程序、日志和输出指纹。[评分](../experiments/classic_check.py)先验证程序输出并建立所有模型，再读取已开封的目标列。[独立单位核查](../experiments/classic_units.py)读取同一次运行的报告和私有曲线，另跑全位点与归一化检查。复算比较数值列和计分，时间戳、运行时长及含日期的日志摘要允许随重算变化。公开检查只验证汇总一致性，不能替代原程序重跑。

下一项可证伪的问题是，在另一组预先锁定的样品和同源空白上，不用该样品峰位校准的绝对跃迁能模型，能否同时降低窄边区域和其外区域的误差。应在同一非 K 背景和读出模型下分开测试能标、能量依赖的线宽与固体散射，再与已标定的透射响应核对。此次结果不足以唯一归因于任何一个物理模块。
