# 只替换吸收位点的弹性散射

[求解器](../src/central_site.py)固定两个近邻壳层的金属宿主，只允许中心原子的散射矩阵与偶极源发生变化。它实现了检验局域芯空穴所需的传播步骤。具体末态势、空穴占据、屏蔽、阈值和跃迁波函数由调用者提供。仅改变中心位点无法描述邻居电子密度对空穴的自洽重排。

## 从完整方程消去邻居

沿用[投影求解器](projected_shell.md)的复球谐与自旋扇区。在同一外部波数 $k$ 上，$T_c$ 和 $T_h$ 分别表示中心原子与邻居的单点部分波散射，$H$ 将出射波平移为另一位点的正则入射波。以 $S$ 表示局域源，仅中心行非零。对角自平移为零。每个扇区独立满足

$$
 X_c=S+T_c H_{ch}X_h,\qquad
 X_h=T_h H_{hc} X_c+T_h H_{hh} X_h.
$$

一次多右端 LU 求解得到宿主响应 $B$，继而得到从中心出发、经过邻居再返回中心的算符 $R$。

$$
 (I-T_hH_{hh})B=T_hH_{hc},\qquad R=H_{ch}B.
$$

对每套中心末态及源，只重解局域方程

$$
 (I-T_cR)X_c=S,\qquad X_h=BX_c.
$$

数值程序不显式求逆。所有中心共用同一次宿主分解，但保留中心中由返回波激发的全部允许角通道。只保留初始 $p$ 通道将遗漏中心再次散射。$T_c=0$ 或 $T_h=0$ 都不要求对单站散射矩阵求逆。$T_h=0$ 时没有返回，强度退化到同一偶极源的单原子结果。宿主奇异或完整方程残差超限时拒绝该点，不通过增加虚部改变模型。

## 何时能复用

所有候选必须共享晶格、非重叠球的半径和边界、宿主势、间隙零点、外部波数网格与截断。保持 $\kappa$ 分辨的复数散射振幅和两条偶极通道的复相位。以单一吸收位点为原点时，这个替换保留原点群约束。若空穴引起非球形势、周围位点弛豫或对称性降低，需要新的角通道耦合和宿主算符。

即使共用同一入射光子能量，如果不同阈值对应不同的外部光电子动能，也不能直接共用 $B(k)$。可以先在相同的动能网格上构造末态响应，另行用各自的物理阈值和测量算符计算光子能量下的可测量信号。数组形状一致无法证明零点、半径和波数一致，调用者必须显式检查这些条件。

## 可复算的接口

以下代码是数值控制。局域测试势关闭邻居势叠加，保留宿主间隙动能网格，不将它命名为物理芯空穴模型。

```python
import numpy as np
from src import angular_shell as ang, central_site as cs, metal, rel_atom, spinor
from src.atomic_photo import HARTREE_EV

with spinor.build_kernel() as lib:
    for z in (40, 41):
        a = rel_atom.solve(z, intervals=2400, tol=1.e-10)
        env = metal.cell(a)
        trial = metal.cell(a, overlap=False)
        assert trial.radius == env.radius
        e = env.mu*HARTREE_EV + np.arange(.125, 160., .25)
        k, th, dh = ang.match(lib, a, e, 12, env)
        kc, tc, dc = ang.match(lib, a, e, 12, trial)
        np.testing.assert_array_equal(kc, k)
        levels = np.maximum(3, np.ceil(k*env.radius).astype(int)+1)
        centers = {'host': (th, dh), 'local': (tc, dc), 'same_source': (tc, dh)}
        op = cs.Solver(z, int(max(levels)))
        result = op.solve(k, th, centers, levels)
        print(z, max(abs(result['local']['values']/result['host']['values']-1)))
        del op
```

返回的每组 values 是未展宽强度，flux 是全域与局域通量的相对失配，residual 为完整方程的相对残差。几何只构造一次。每个能点和每个扇区只分解一次宿主，解出所有候选后立即释放该点的返回矩阵。连续调用多次 solve 会重新消去宿主，因此要共享 LU 时应一次传入所有候选。该算法需要一次多右端求解和恢复完整波场，单个中心不保证快于直接求解。

## 验收边界

完成局域求解后，恢复含全部邻居的 $X$，独立计算 $Y=HX$ 并检查 $\|X-S-TY\|/\|X\|$。还需检查

$$
\mathrm{Re}\langle S,S+Y+2TY\rangle
=\mathrm{Re}\langle X,X+Y\rangle.
$$

方程残差与通量失配均要求小于 $10^{-8}$。每一条无损部分波满足 $|\,|1+2t_\kappa|-1|<10^{-10}$。光学守恒式不适用于有吸收损失的复自能。对两个扇区求和时包含等权的六个偏振和自旋源，因此单独旋转正交偶极投影内的源相位不改变非偏振迹。改变散射相移、改变源幅值或改成偏振分辨测量是不同的物理操作。

[测试](../tests/test_central_site.py)在 Nb 和 Zr 的三、四阶上直接用实球谐和全位点矩阵求六个右端，并通过远场角积分检验中心与邻居不等价的解。另测同质退化、全体误替换、源缩放、暗通道、无宿主散射、非弹性输入拒绝与每一扇区的宿主 LU 次数。

```sh
python3 -B -m unittest discover -s tests -p 'test_central_site.py' -v
```

执行上述两晶格共 1,280 点的三候选数值对照，将等价宿主与 [elastic.json](../fixtures/elastic.json) 中相同的逐点截断相比较，最大相对差为 Nb $4.64\times10^{-14}$、Zr $5.90\times10^{-14}$。所有候选的最大通量差为 $2.64\times10^{-15}$，最大完整方程残差为 $2.29\times10^{-15}$。人为关闭中心邻居势叠加后，未展宽强度相对变化最高达到 Nb 23.35%、Zr 32.35%。它说明中心替换确实改变物理输出，不能据此判断哪种屏蔽更符合实验。
