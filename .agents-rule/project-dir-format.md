## 文件头

| 字段 | 内容 |
| --- | --- |
| 编写模型 | OpenAI / gpt-6.2-sol |
| 用途 | 按数学依赖组织 Zhu 论文的形式化工程，并保持跨平台可检出。 |

## 规则流程

1. 确定文件归属。
   - 【硬性 DIR01】Lean 文件仅放在 `OldroydB/`、`Draft/`、`scripts/`，
     或作为根入口 `OldroydB.lean`、`Draft.lean`。这些路径下的 Lean
     文件名和模块目录名用 ASCII 大写字母开头、其余用 ASCII 字母或数字。
     - `OldroydB/` 放定义、可复用引理和经审计的正式结果。
     - `Draft/` 放待证陈述和草案；文字审阅稿不作为已证明结果的依据。
     - `scripts/` 放 Lean 审计入口和现有的数学验证驱动。
   - `blueprint/` 放原文对应、依赖关系和说明；Agent 规则不放在这里。
   - `.agents/` 放 Agent 导航，`.agents-rule/` 放软规则文档。
   - `script/` 放集中规则检查库、命令行入口和单元测试。
   - 【硬性 DIR02】下列工程入口必须是普通文件，不能用链接替换。
     - `AGENTS.md`、`CLAUDE.md`、`README.md`、`.agents/README.md`。
     - `.agents-rule/` 中的模板及目录、风格两份规则文档。
     - `OldroydB.lean`、`Draft.lean`、`lean-toolchain`、`lakefile.toml`、
       `lake-manifest.json`、`formalization.yaml`、`blueprint/nodes.yaml`。
     - `script/check.py`、`script/project_checks/__init__.py`、
       `script/tests/test_style.py`、`.githooks/pre-commit`。
2. 落实依赖方向。
   - 【硬性 DIR03】正式入口及 `OldroydB/` 的 Lean 文件不得直接导入
     `Draft` 或 `Draft.*`。草案可以依赖正式库，反之不行。
   - 新模块按数学职责拆分：基础对象、分析工具、能量估计、整体结果。
     - 通用 Lemma 归入最低适用层，Hookean 应用不反向进入 Oldroyd–B 主链。
     - 优先就地扩充；同一文件出现相互独立的职责时再拆分。
3. 检查提交范围。
   - 【硬性 DIR04】提交路径的任一级不得仅在字母大小写上区分。
   - 【硬性 DIR05】不要纳入论文 PDF、渲染 PNG、Lean 缓存或本机环境。
     - 禁止 `.pdf`、`.png`、`.olean`、`.ilean`、`.pyc` 后缀。
     - 禁止 `.lake`、`.venv`、`__pycache__`、`.env`、`.env.*` 路径项。
   - 本机可再生缓存继续留在仓库外，不由项目代码引用机器绝对路径。
