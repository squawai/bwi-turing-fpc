# BWI・BMI における Turing 型不動点コンビネータの非存在: Lean 4 による形式化

コンビネータ B・W・I だけからなる閉項 Θ で、変数 x について Θx →\* x(Θx) を満たすものは存在しません。B・M・I についても同じです。さらに、BWI の閉項を λ 項に翻訳し、λ の下の簡約を含む βη 簡約を許しても、対応する項は存在しません。

このリポジトリは、これらの定理の Lean 4 による形式化を公開するものです。証明を自然言語（日本語）で書いた PDF を [`note/bwi-turing-fpc.pdf`](note/bwi-turing-fpc.pdf) に置いています。

**In English.** This repository provides a Lean 4 formalization of the following results. There is no closed term Θ over the combinators B, W, I such that Θx →\* x(Θx) for a variable x, and the same holds for B, M, I. For BWI, the result remains true after translating Θ into the λ-calculus and allowing βη-reduction, including reduction under λ. A natural-language version of the proofs (in Japanese) is in [`note/bwi-turing-fpc.pdf`](note/bwi-turing-fpc.pdf).

BWI についての問いは、今村氏の論文 T. Imamura, *Fixed-point combinators in algebras of bluebirds and mockingbirds*（[arXiv:2610.37108](https://arxiv.org/abs/2610.37108)）の Problem 6.2 です。BMI についての結果は、同氏の先の論文（[arXiv:2609.21765](https://arxiv.org/abs/2609.21765)）の定理からも従う、既知の結果の別証明です。

## 主定理

| 主張 | 宣言 |
|---|---|
| BWI の閉項 F で Fx →\* x(Fx) となるものはない | `HeadProof.not_exists_turing_fpc` |
| BWI の閉項 F で ⟦F⟧x →βη\* x(⟦F⟧x) となるものはない | `BWI.Beta.not_exists_turing_fpc_betaEta` |
| BWI の閉項 F で ⟦F⟧x →β\* x(⟦F⟧x) となるものはない | `BWI.Beta.not_exists_turing_fpc_beta` |
| BMI の閉項 F で Fx →\* x(Fx) となるものはない | `BMI.no_turing_fpc` |

簡約はどれも、任意の位置の1ステップの簡約の反射推移閉包です。⟦F⟧ は F の λ 項への翻訳です。4つの主張の文面は [`Check.lean`](Check.lean) にまとめてあります。

## 確かめ方

[elan](https://github.com/leanprover/elan) が要ります。Lean の版は `lean-toolchain` で 4.36.0 に固定してあります。Mathlib などの外部ライブラリは使いません。

```sh
lake build
lake env leanchecker Check
```

`lake build` の出力で、4つの定理が依存する公理が `propext`・`Classical.choice`・`Quot.sound` だけであることを確かめられます。`sorry` はありません。

## ファイル

| ファイル | 内容 |
|---|---|
| `BWI.lean` | BWI の項と簡約、合流性、別証明 |
| `MultiVar.lean` | 変数が2種類以上ある BWI 項と、その簡約 |
| `Layered.lean` | 葉の列、変数が末尾に並ぶ性質、分離補題による別証明 |
| `HeadProof.lean` | 頭部簡約による証明（PDF の §3） |
| `BetaVersion.lean` | λ 項への翻訳、β 簡約の合流性と標準化、β 版の別証明 |
| `BetaEtaVersion.lean` | βη 版の証明（PDF の §4） |
| `BMI.lean` | BMI の項と簡約、BWI への翻訳 |
| `Check.lean` | 主定理の文面と、依存する公理の表示 |
| `note/` | 自然言語版の PDF と、その TeX の原稿 |

## PDF と Lean の対応

名前空間は、`HeadProof.lean` が `HeadProof`、`BetaVersion.lean` と `BetaEtaVersion.lean` が `BWI.Beta` です。§4 の行では `BWI.Beta` を省いています。λ 項は de Bruijn 添字で表しています。

| PDF | Lean の宣言 | 対応の範囲 |
|---|---|---|
| 補題 2.2（出現数の単調性） | `BWI.Red.mono` | BWI |
| 補題 2.3（合流性） | `BWI.confluence` | BWI |
| 補題 3.2（頭部簡約への分解） | `HeadProof.factorization` | BWI |
| 補題 3.3（変数が末尾に並ぶ性質） | `Layered.tail_invariant` | BWI。任意の位置の1ステップの簡約で成り立つ形 |
| 補題 3.4（頭部簡約の持ち上げ） | `HeadProof.lift_hstep` | BWI |
| 命題 3.5（主命題） | `HeadProof.main_head` | BWI。x を複製する縮約は `HeadProof.dup_step`、終点は `HeadProof.endpoint` |
| 系 3.7（出現数の不変性） | `HeadProof.tail_stable` | BWI |
| **定理 3.8（BWI における非存在）** | `HeadProof.no_turing_fpc`、`HeadProof.not_exists_turing_fpc` | |
| **定理 3.9（BMI における非存在）** | `BMI.no_turing_fpc` | §3.5 の注にある、M を WI に置き換える証明 |
| **定理 4.2（βη 版）** | `no_turing_fpc_betaEta`、`not_exists_turing_fpc_betaEta` | |
| **系 4.3（β 版）** | `no_turing_fpc_beta`、`not_exists_turing_fpc_beta` | βη 版を使わない独立の証明 |
| 例 4.4 | `eta_example` | |
| 補題 4.6（η 展開の性質） | `EtaExp.refl`、`EtaExp.trans`、`EtaExp.substitute`、`Eta.exp`、`EtaExp.mass_eq` | |
| 補題 4.7 | `EtaExp.simulate` | |
| 系 4.8（βη 簡約の分解） | `eta_postponement` | |
| 補題 4.9（引数の補充） | `EtaExp.unfold` | |
| 補題 4.10（弱頭部簡約への分解） | `Standard.apps_inv` | |
| 補題 4.11（頭部簡約の対応） | `headv_correspondence` | |
| 補題 4.12（出現数の単調性） | `BRed.nonErasing`、`BRed.mass_mono` | |

## AI の利用

この形式化は、AI の Codex（OpenAI）と Claude Code（Anthropic）が作りました。証明、文献調査、PDF の原稿の作成にも両者を使いました。分担は PDF の「謝辞と AI の利用」に書いてあります。内容の責任は著者にあります。

## PDF の組版

LuaLaTeX（TeX Live か MacTeX）が要ります。

```sh
cd note
lualatex main.tex
lualatex main.tex
```

## ライセンス

PDF と原稿を含め、リポジトリ全体を [Apache License 2.0](LICENSE) で公開します。著作権表示は [`NOTICE`](NOTICE) にあります。

引用するときの書誌は [`CITATION.cff`](CITATION.cff) にあります。

## 著者

川井 新（<https://quawai.kyoto/>）
