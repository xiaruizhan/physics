# XAS-K development data

The six processed reference curves are adapted from the Canadian Light Source [XAS Database (XASDB)](https://xasdb.lightsource.ca/). [CLS licensing and citation guidelines](https://www.lightsource.ca/science/xas-database.php) and the source XDI headers specify [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The reference arrays remain available under CC BY 4.0. Neither the authors nor the facilities endorse these rankings.

| Sample ID | Creator as credited | Nominal material | Facility | Reference |
|---|---|---|---|---|
| 6cn8xf | Bruce Ravel | FeO | NSLS-II | [NIST](https://doi.org/10.18434/mds2-4032) |
| g74ufm | Puri A. | FeO | ESRF | [XASDB](https://xasdb.lightsource.ca/) |
| q2cv7k | Puri A. | FeO | ESRF | [XASDB](https://xasdb.lightsource.ca/) |
| wdf05o | Matthew Newville | FeO | APS | [XASLIB](https://doi.org/10.71622/XASLIB_535X-8J62) |
| i6gr8e | Puri A. | Pd | ESRF | [XASDB](https://xasdb.lightsource.ca/) |
| kle4ny | Morgane Desmau, Roman Chernikov | Pd | CLS | [Federated Research Data Repository](https://doi.org/10.20383/103.01329) |

Database citation: D. Spasyuk, [XASDB – Design and Implementation of an Open-Access Spectral Database](https://doi.org/10.48550/arXiv.2509.13566) (2025).

## Changes and boundaries

We removed a linear pre-edge baseline fitted from −75 to −25 eV, sampled the +10 to +40 eV interval every 0.25 eV, and divided by the trapezoidal mean over that interval. Nominal edge energies were 7112 and 24350 eV. An intermediate scalar post-edge normalization cancels in this ratio. See [the processed reference](../reference/xas-k.json) and [protocol](protocol.md). The six scans are development data from room-temperature transmission measurements. Different preparations or batches may share a nominal formula. The proposed structures have tentative sample assignments.

The model inputs implement cubic rocksalt FeO and fcc Pd with lattice parameters 4.26242823 and 3.91730157 Å. The interactive local region and conventional cell use these ideal lattices. Illustrated paths show geometry only. The public input decks omit internal structure identifiers from the title. [Calculation records](../submissions) contain normalized predictions and wall times from the originating run. The runner manifest records the original binaries and source hashes. The origin field is the digest of the local frozen snapshot. Private notebooks, other competition data, original raw files, validation logs and the local review database are outside this distribution.

[FeO sensitivity calculations](../reference/sensitivity.json) are unranked one-off results with M05 settings. The temperature pair uses the correlated Debye approximation with assumed Θᴅ = 400 K and T = 100 or 300 K. The vacancy example removes one nearest oxygen without relaxation or charge compensation. The spin pair compares parallel and alternating (111) layers with spinph magnitude 4 in the spin-up channel only. There is no matched experimental validation for these three comparisons. See the [FEFF10 manual](https://times-software.github.io/feff10/assets/doc/feff10_users_guide.pdf).

Based on or developed using Distribution: FEFF10.0 Copyright (c) 2020 FEFF Project, University of Washington and SLAC National Accelerator Laboratory. All rights reserved.

[FEFF notices and license](../engine/FEFF-LICENSE)

## Atlas 检索、配对与实测的边界

[目录清单](../catalog/index/manifest.json)记录分片摘要和来源口径。主目录 684,238 行和 MP 515,096 行共 1,199,334 条索引行。来源、原件、重处理和不同计算版本可能重复。按类型可见 9,339 行实验记录和 1,186,422 行模拟或计算记录，其余行保留类别。476,307 行从组成字段、结构位点或分子推导出名义式，包含在前述总数内。200,515 行未能确定名义式，保留为未知。47,992 种有名义式的组成不等同于独立样品数。211,270 个通道计数组合含未知项。详细格式与查询见[读入程序](../tools/atlas_index.py)。

固定配对矩阵含 1,111 条关联。用于[分段误差分析](../research/records/atlas-map-177eb9f8c1.json)的 752 条训练配对归为 323 个材料标识、吸收元素、吸收边组合。同名异相、不同结构标识和不同吸收边不能合并。此分析基于相对能量坐标。正式绝对边位评测还需要统一校准与独立样品信息。公开索引只含名义式、通道和计数。研究记录公开派生统计，原始私有数据与受限求解器留在原持有者环境。上文六条有独立许可的参考曲线只服务于指定的固定开发基准。
