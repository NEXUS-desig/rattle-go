# rattle-go

用 Go 对 [`github.com/anthropics/rattle`](https://github.com/anthropics/rattle) 中 **AnTT**（Rust 实现的依赖类型证明助手）的**小内核与检查器前端**做的重写。

## 为什么是"内核片段"而不是整仓

原仓库是一个研究预览，由三部分组成：

| 目录 | 内容 | 体量 |
|---|---|---|
| `antt/` | AnTT：笛卡尔立方类型论证明助手，约 20 个 Rust crate（词法/语法、精化器、值/NbE、内核、策略、LSP…） | 约 52 MB 的 `.rs` 源码（非测试约 33 MB） |
| `rattle/` | Rattle 语言与编译器：**用 Rattle 自举**，Rust 侧只有约 650 KB 构建/引导胶水 | 另有 3.7 万个 `.antt`、约 460 MB 证明库（Mathlib 翻译等） |
| `x86-model/` | x86/Linux 的形式化模型（Lean + AnTT） | Lean 为主 |

整仓重写在单次工程里不可行，且真正的 "Rust 部分" 就是 AnTT。本工程重写的是它最本质、最可独立验证的一块——**小内核（small trusted kernel）及其前端**：项语言、归一化求值（NbE）、双向类型检查、隐式参数与元变量、数据声明与模式匹配、路径类型与边界检查。Rattle 自举编译器、Mathlib 翻译、x86 模型不在范围内。

## 已实现（语义对齐 AnTT）

- **核心项**（de Bruijn）：`Var / Const / Opened / Univ / Pi / Lam / App / Sigma / Pair / Proj / PathT / Let / Lit / Hole / Placeholder / Meta / Interval`。
- **求值**：NbE（闭包 + 中性项）；`quote` 回读；转换检查支持函数/Σ/路径 η 展开，并求解元变量（含 occurs 与作用域检查）。
- **双向 elaboration**：`infer` / `check`；隐式 Π 参数自动插入元变量；`{x = e}` 显式命名隐式参数；`_` 生成元变量，未定则在声明结束时报 `unsolved`；`?` 记录为 hole 并打印上下文与目标。
- **不透明定义语义**（照搬 AnTT）：
  - 普通定义默认**不展开**——即使函数作用于具体参数也不归约；
  - `abbrev` 总是展开；
  - `unfolding f g` 行在**当前声明**内把名字打开（递归/嵌套调用在触发期间对自身透明）。
- **数据声明**：`data List (A : Type 0) where nil : List A; cons : A → List A → List A`；构造器隐式携带数据参数；`[a, b, c]` 列表字面量按期望类型的 0 元/二元构造器展开。
- **函数子句**：构造器嵌套模式、变量、`_`；按子句顺序匹配；**结构递归检查**（递归调用必须落在模式中构造器字段的严格子项上），否则 `NotStructural`。
- **路径**：`x ≡ y`（`≡` 右侧类型自动从左侧推断）；`refl` 检查两端可转换；`λ i. e` 对路径类型做边界检查（0 ↦ 左端、1 ↦ 右端）；`p i` 路径应用；路径变量在端点处归约（`p 0 ↦ 左端`、`p 1 ↦ 右端`）。
- **Universe**：`Type 0`、`Type (ℓ + 1)`、`Type (ℓ ⊔ κ)`（仅数值/max/add 表达，无 level 变量）。
- **错误种类**：`Parse`、`Scope`、`TypeMismatch`、`CannotInfer`、`ExpectedFunctionType`、`ExpectedRecord`、`BoundaryMismatch`、`NotStructural`、`MissingCases`、`unsolved`、`Unsupported`；输出形如 `FILE:LINE:COL: Kind: message (in decl)`。
- **CLI**：`check [--allow-holes] FILE`、`type FILE NAME`、`nf FILE NAME`；退出码 0 接受 / 1 拒绝（有错或未加 `--allow-holes` 的 hole）/ 2 调用错误。

## 未实现 / 与 AnTT 的差异

- **立方 Kan 操作与高阶结构**：`hcom`、`coe`、face lattice、高归纳类型（README 的 `Bag` / `swap`）、univalence、`V` 类型均未实现；路径只支持 `refl`/`λ i. e`/`p i` 构成的片段。
- **Universe level 多态** `{ℓ κ}`：解析但忽略；`Type ℓ` 中的变量报 `Level` 错误。
- **索引数据族**（`Vec`、`Fin` 的 `: ℕ → Type 0` 索引）声明为 `Parse` 错误；仅支持参数化数据类型。
- **`elim` 表达式**：报 `Unsupported`（请改用子句）；`where` 辅助定义、`mutual`、`mod`/`use`/`from` 模块系统（`use` 行被忽略）、record、三元以上元组、tactic（`rw`/`simp`/`omega`/`grind`…）未实现。
- 终止性检查是保守的子集（会拒绝 AnTT 允许的某些重写式结构递归）。
- 求值器无缓存/并行/步数限制。

## 用法

```sh
go build ./...
go test ./...

go run ./cmd/rattle-go check examples/nat.antt          # 4 accepted, exit 0
go run ./cmd/rattle-go check --allow-holes testdata/holes.antt
go run ./cmd/rattle-go type examples/nat.antt sum       # List ℕ → ℕ
go run ./cmd/rattle-go nf examples/features.antt two    # suc (suc zero)
```

`examples/nat.antt` 是与原 README 的 `total : sum (7 ∷ 8 ∷ 9 ∷ []) ≡ 24` 同构的例子：

```antt
data List (A : Type 0) where
  nil : List A
  cons : A → List A → List A

plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

sum : List ℕ → ℕ
sum nil = zero
sum (cons x xs) = plus x (sum xs)

-- sum computes on a closed list: 7 + 8 + 9 = 24.
total : sum [7, 8, 9] ≡ 24
unfolding sum plus
total = refl
```

含 hole 的文件会打印目标（与原 AnTT 的格式一致）：

```
goal ? in `test`
    n : ℕ
  ⊢ n ≡ n
```

## 代码结构（与原仓库的对应）

| 本工程 | 对应原仓库 |
|---|---|
| `internal/tt/lexer.go`, `parser.go` | `antt/crates/antt-text`、`antt/docs/surface-syntax.md` 的子集 |
| `internal/tt/term.go`, `value.go` | `antt/crates/antt-terms`、`antt-values`（项、值、NbE） |
| `internal/tt/convert.go` | `antt-values` 的 `conv` / `quote` / `show` |
| `internal/tt/elab.go` | `antt-refiner` / `antt-elab` 的双向检查、隐式参数、universe |
| `internal/tt/declare.go`, `prelude.go`, `check.go` | `antt-core` 与 `antt` 的声明处理、检查驱动 |
| `cmd/rattle-go/` | `antt-cli` 的 `check` / `type` / `nf` 子集 |

## 测试

`go test ./...` 覆盖：

- 恒等/常量/隐式参数（自动插入与 `{A = …}` 两种写法）
- 递归与计算：`double 2 = 4`；无 `unfolding` 时不计算；`sum [7,8,9] = 24` 用 `refl` 证明
- 不透明性：`opaque` 不展开导致 `BoundaryMismatch`；`abbrev` 展开；`unfolding` 按声明作用域生效
- 数据与模式匹配：`List` 参数化构造器、嵌套模式、结构递归接受/`NotStructural` 拒绝
- 路径：`refl` 成功/失败、路径 `λ i. e` 的边界检查、路径应用 `p i`、路径变量端点归约
- Σ 类型与投影、`let`、universe 层级、hole 目标、未定元变量、列表字面量
- CLI：`check` 退出码、`--allow-holes`、`type` / `nf`、缺失文件
- `examples/*.antt` 全量回归

## 许可

Apache License 2.0（见 `LICENSE`）。独立重写的 Go 实现，未包含上游代码；致谢与上游 NOTICE 见 `NOTICE`。
