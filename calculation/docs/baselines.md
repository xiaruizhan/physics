# 工具基线 · 第一版

[浏览所有基线](https://xiaruizhan.github.io/physics/calculation/#baselines) · [查看前沿](https://xiaruizhan.github.io/physics/calculation/#front) · [机器可读注册表](../catalog/baselines.json)

每项工具须登记一份参照方案，指定版本、算法设置、目标材料和物理量、验收条件与证据状态。首版共 16 项。版本 1 表示本站的协议版本。实现版本、输入和运行产物未冻结的方案均不能进入实测排名。下表中的未测设置是拟采用的实验设计，需经适用性确认。

|工具|本轮选定的对照|系统|现有证据|
|---|---|---|---|
|FEFF10|原版 LU，单程势，无芯空穴|FeO 与 Pd 的 K 边|同一硬件与实验数据，误差和秒数|
|OCEAN|含电子与空穴相互作用|Ti–O–10|文献中的两组程序对|
|exciting|含电子与空穴相互作用|Ti–O–10|文献中的两组程序对|
|XSpectra|芯空穴|Ti–O–10|文献中的两组程序对|
|FDMNES|全势有限差分|FeO 与 Pd 的 K 边|待复算|
|VASP|超胞终态芯空穴|FeO 与 Pd 的 K 边|待复算|
|GPAW|半芯空穴|FeO 与 Pd 的 K 边|待复算|
|CP2K|XAS_TDP 线性响应|水分子 O K 边|待复算|
|PyMBXAS|基态与芯激发态行列式重叠|水分子 O K 边|待复算|
|Quanty|八面体二价镍多重态|NiO 的 Ni L₂,₃ 边|待复算|
|Crispy|与 Quanty 同一输入|NiO 的 Ni L₂,₃ 边|待复算，单记工作流复现|
|OmniXAS|冻结权重，无微调|FeO 与 Pd 的 K 边|待确认覆盖与训练重合|
|XANESNET|冻结结构到谱权重|水分子 O K 边|待确认覆盖与训练重合|
|Larch|非负端元组合|铁氧化物两相混合|待独立配制样品|
|PyFitIt|一维键长扫描|FeO 第一壳|待独立测量|
|参考箔校准|同步一阶导数峰|铜箔 K 边|待同期原始数据|

## 如何读图

在参考点的左下方，当前方法耗时和误差都更小。前沿的琥珀色菱形与虚线跟随基线移动。误差变化和时间变化均按“当前值除以基线再减一”显示。误差使用与排行相同的六位舍入。按比例表示时负值更好，基线为零且候选不为零时不报百分比。更换参照不会修改原始实测、改变支配关系或给新方法授予实验准入。超出预算的基线仍可作参照。分享地址和导出 CSV 保留这次选择。

默认值继承开发榜原有的原版 LU 无芯空穴参照。另有原版 LU 终态芯空穴和加速 LU 终态芯空穴可供切换。若只检验求解器速度，应匹配物理条件。跨物理条件的变化只能解释为整方案差异。实验验证页另按 [XAS-K 协议](protocol.md) 选择科学对照。无结构恒定谱用于揭示指标缺陷，不参与排名。

[Ti–O–10 表 V](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=935456#page=15)允许按计算设置和位点查看程序间相关性，13 个位点汇总时取中位数。三种程序共享三组对照，不可加总为六个独立实验。方法文档见[工具目录](../catalog/methods.json)，如 [GPAW](https://gpaw.readthedocs.io/tutorialsexercises/opticalresponse/xas/xas.html)、[Quanty](https://www.quanty.org/documentation/tutorials/small_programs_a_quick_start/xas) 与 [Larch](https://xraypy.github.io/xraylarch/xafs_xanes.html)。独立实空间原型的测量不能用来填充 FDMNES。

## 新增和更新

添加工具时同时在方法目录与基线注册表登记相同键。CI 验证集合完全一致、物理量受支持、文献程序对齐全、实测方案与已冻结提交的摘要相同，拒绝在待复算方案里添加成绩字段。基线升级须保留旧协议、版本和对应提交，新增同条件的独立复算。不同硬件、不同测量、不同任务只显示各自参照。
