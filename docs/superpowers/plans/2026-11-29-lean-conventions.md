# 書き方規約の制定 Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** 規約を `CLAUDE.md` に書き、雛形・空ファイル・文科1を規約に一致させる。

**Architecture:** 文書1枚 + `add-year.sh` 雛形更新 + 空 `Solution.lean` 21個の形式変換 + 見本ファイル（2026文科1）の修正。検証は `lake build` と grep。

**Tech Stack:** Lean 4.36.0, Mathlib v4.36.0, lake, bash。

**Spec:** `docs/superpowers/specs/2026-11-29-lean-conventions-design.md`

## Global Constraints

- コメント・docstring は日本語。
- ファイル形式：`module` / `public import Mathlib` / `public section`。
- 名前空間：`TodaiMath.Y{年}.{Science|Humanities|Common}.{ProblemNN|名前}`（ディレクトリパスと一致）。
- 主定理名：`part1`, `part2`, …（小問なしなら `main`）。
- 補助補題は `private` にしない。docstring 付き。
- 中身（`def`/`theorem` 等）のある既存ファイルの内容は壊さない。
- 作業は `main` ではなく新ブランチ `conventions` で行う。

## Review Focus

- `Common/*` の独自タイトル（例：`# 格子点から選ぶ三角形（2026年度入試 理科・文科 第2問）`）が変換で失われないこと → Task 3 Step 3 で grep 確認。
- 変換スクリプトが中身のあるファイル（文科1）を上書きしないこと → Task 3 Step 3 で diff 確認。
- `add-year.sh` を既存年度で再実行しても既存ファイルを上書きしないこと → Task 2 Step 3。
- 非 module のルート `TodaiMath.lean` から module ファイルを import してビルドが通ること → Task 3 Step 4。
- 改名後 `area_range` を参照する箇所が残らないこと → Task 4 Step 3。

---

### Task 1: ブランチ作成と文科1の現状コミット

**Files:**
- Modify: なし（未コミットの `TodaiMath/Y2026/Humanities/Problem01/Solution.lean` を記録）

- [ ] **Step 1:** `git switch -c conventions`
- [ ] **Step 2:** `lake build TodaiMath.Y2026.Humanities.Problem01.Solution` — Expected: エラーなし（警告は可）。失敗したら止めて報告。
- [ ] **Step 3: Commit**
```bash
git add TodaiMath/Y2026/Humanities/Problem01/Solution.lean
git commit -m "Solve 2026 humanities problem 1"
git add docs/superpowers
git commit -m "Add conventions design and plan"
```

### Task 2: `CLAUDE.md` と `add-year.sh` 雛形

**Files:**
- Create: `CLAUDE.md`
- Modify: `scripts/add-year.sh`（heredoc 部分）

**Interfaces:**
- Produces: 雛形の正確な形（Task 3 がこれに合わせる）:
```lean
module

public import Mathlib

/-!
# ${year}年度入試 ${course_label} 第${i}問

問題文：[README.md](README.md)
-/

public section

namespace ${namespace}

end ${namespace}
```

- [ ] **Step 1:** `CLAUDE.md` を書く（日本語、15行程度）。内容：想定読者（Lean/Mathlib を読める人）、コメント日本語、雛形・見本からは読み取れない規約（主定理名 `part1`/`main`、答え直書き・範囲型の iff 形、補題は非 private + docstring、30行目安で分割、新年度は `scripts/add-year.sh`）、見本 `TodaiMath/Y2026/Humanities/Problem01/Solution.lean`。雛形から明らかなこと（module 形式など）は書かない。
- [ ] **Step 2:** `add-year.sh` の heredoc を上の雛形に置き換える。`if [[ ! -e ... ]]` ガードは残す。
- [ ] **Step 3:** 検証：`bash scripts/add-year.sh 2026 && git status --short TodaiMath` — Expected: `TodaiMath/` 配下に差分なし（既存ファイル非上書き。`TodaiMath.lean` も同一内容）。
- [ ] **Step 4:** 検証：`bash scripts/add-year.sh 2099 && lake build TodaiMath.Y2099.Science.Problem01.Solution` — Expected: 成功。その後 `rm -rf TodaiMath/Y2099 && git checkout TodaiMath.lean`。
- [ ] **Step 5: Commit**
```bash
git add CLAUDE.md scripts/add-year.sh
git commit -m "Add writing conventions and module-style template"
```

### Task 3: 空 `Solution.lean` 21個の形式変換

**Files:**
- Modify: 文科1以外の全 `TodaiMath/Y20*/**/Solution.lean`（21個）

**Interfaces:**
- Consumes: Task 2 の雛形の形。

- [ ] **Step 1:** 対象確認：中身が `import Mathlib` / モジュール docstring / `namespace` / `end` だけのファイルを列挙 — Expected: 21個、文科1を含まない。
- [ ] **Step 2:** 各対象を雛形の形に書き換える。既存の `# …` タイトル行はそのまま使い、その下に `問題文：[README.md](README.md)` を追加。名前空間も既存のまま。手段（一時スクリプト等、スクラッチパッドに置く）は任意。
- [ ] **Step 3:** 検証：
  - `grep -L '^module$' $(find TodaiMath -name Solution.lean)` — Expected: 出力なし。
  - `git diff --stat` に `Y2026/Humanities/Problem01` が出ない。
  - `grep -h '^# ' TodaiMath/Y2026/Common/*/Solution.lean` — Expected: 変換前と同じタイトル。
- [ ] **Step 4:** `lake build` — Expected: 全体成功。ルート `TodaiMath.lean` が非 module で失敗する場合のみ、`add-year.sh` 末尾の生成を `module` + `public import` 形式にして再生成し、Task 2 の変更に含める。
- [ ] **Step 5: Commit**
```bash
git add TodaiMath scripts/add-year.sh TodaiMath.lean
git commit -m "Convert empty problem files to module style"
```

### Task 4: 見本ファイル（2026文科1）を規約に合わせる

**Files:**
- Modify: `TodaiMath/Y2026/Humanities/Problem01/Solution.lean`

- [ ] **Step 1:** 冒頭 docstring に `問題文：[README.md](README.md)` を追加。
- [ ] **Step 2:** `private` を外す（`area_eq`, `centered`, `centered_area`）。各補題に1行の日本語 docstring（`centered` には既存のものを維持）。`area_range` → `main` に改名（小問なし）。
- [ ] **Step 3:** 検証：
  - `grep -rn 'area_range\|private' TodaiMath/Y2026/Humanities/Problem01/` — Expected: 出力なし。
  - `lake build` — Expected: 成功。
- [ ] **Step 4: Commit**
```bash
git add TodaiMath/Y2026/Humanities/Problem01/Solution.lean
git commit -m "Align 2026 humanities problem 1 with conventions"
```
