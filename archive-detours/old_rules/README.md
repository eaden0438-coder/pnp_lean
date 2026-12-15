# old_rules — 历史归档（不进主线、不参与构建）

  的决定：主线上只留一套规则（`Audit/RulesM.lean` 里逐数据的 `FitRuleM` / `ClayStepsRuleM` /
`ClayDerivesRuleM`）。旧的那套（`FitRule`、`ClayStepsRule`、`ClayDerivesRule`、`readCount`、`roundLen`、
`fitCount`、`FitOpen`、`RoundOpen`、`lossCells = readCount`、`SecondCompressionTaskR`、`TaskHanded` 等）以及所有依赖它们的
声明，都从源文件里删掉，原文存放在这里。

- `Defs.lean.txt`、`SecondCompression.lean.txt`、`Clone.lean.txt`、`PolNAE.lean.txt`、`DatumTaskCount.lean.txt`、`FoldsBackFromTarget.lean.txt`：
  从对应模块删掉的声明原文（依赖闭包分析得出的全部受旧规则污染的声明）。
- `Challenge.lean.entries.txt` / `Solution.lean.entries.txt`：从 comparator 清单里移除的 71 条旧计数条目。
- `Challenge.CompositeChainStatements_section.txt` / `Solution.CompositeChainStatements_section.txt`、`CompositeChain_at_4cab4c6.lean.txt`：版本
  （候选整体判断、`spaceKept` / `lossRound`），已由 版本替换。
- `DepsSecondCompressionClosures/1880/1900/1911/1926/1953.lean.txt`：引用旧名字的依赖检查脚本。

这些文本在提交 4cab4c6 时都能编译，并且通过了 comparator；它们**不是**主线，也不参与任何构建。
