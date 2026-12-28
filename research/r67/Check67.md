# R67　有限图证书检查器

`Check67.lean` 定义数据和可执行布尔函数，`Sound67.lean` 证明检查通过的证书足以排除指定机器。两者使用命名空间 `Goldbach18.Check67`，依赖 `Logic67` 及其上游模块。

## 证书格式

证书 `Cert` 依次存储五个字段 `cube, p, q, edges, nodes`。所有下标从 0 开始。

- `cube` 限定指令，检查器只允许使用部分表中已确定的动作。起始输入是 C(p,q)，须满足 p≥1、q≥2 和 `Terminates p q`。
- `edges[i]` 列出图顶点 i 的全部出边 `(b,t)`，表示读出 b 后转到 t。越界读取的边集为空。在一段有限位串末尾，只有具有 0 自环的顶点才能代表无限空白。
- `nodes` 的每行是 `(s,i,j,W)`，表示机器状态、左半带顶点、右半带顶点以及后继编号。右半带从当前格开始，左半带从左邻格开始。首行必须以 O 状态接受输入。
- `W` 的每项按 `edges[j]` 排列。若动作右移，该项为仅含一个后继行号的列表。若动作左移，该项按 `edges[i]` 中全部出边的顺序列出后继行号。检查器逐项核对长度，拒绝越界的后继编号。

## 可靠性

`closed` 从每行检查成功推出 `Logic67.Closed`。右移时需验证写入位可压入左半带，右半带恰为读出后的余串。左移时需对每种左邻格验证，新右半带图上存在连续两条边，先读原左邻格，再读刚写入的位，并到达原右半带的余串。后继行号只提供查找位置，检查器会再次核对状态和所有边。

`reject` 用 `Logic67.reject` 将有限闭合性提升为对任意运行长度的结论，并允许保持已用指令的任意状态映射。`sound` 将上述结论应用于匹配底表和 `cube` 的所有补全，对任意停机状态 z 给出 `¬Valid (machine w) 14 z`。该推理不依赖搜索器的压缩规则，也没有把有限模拟当作永不停止的证明。

## 编译

以下命令在 `new` 目录运行。将该目录和已编译的 `Logic67` 及其依赖加入 `LEAN_PATH` 后，按 `order.txt` 编译。

```bash
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
while read -r f; do
  lean -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$f.lean" -o "$f.olean"
done < order.txt
```
