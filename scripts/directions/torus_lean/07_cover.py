import sys
names = open('data_names.txt').read().split()
n = len(names)
imps = ''.join(f'public import GromovFillingArea.{x}\n' for x in names)
# allData as a left-nested chain of appends, wrapped at 90 columns
parts = [f'data{k}' for k in range(n)]
lines, cur = [], '  '
for k, p in enumerate(parts):
    tok = p + (' ++ ' if k < n - 1 else '')
    if len(cur) + len(tok) > 90:
        lines.append(cur.rstrip()); cur = '    '
    cur += tok
lines.append(cur.rstrip())
alldef = '\n'.join(lines)
rules = [f'data{k}_ok' for k in range(n)]
rl, cur = [], '  simp only [allData, List.all_append, '
for k, r in enumerate(rules):
    tok = r + ', '
    if len(cur) + len(tok) > 96:
        rl.append(cur.rstrip()); cur = '    '
    cur += tok
rl.append(cur + 'Bool.and_self]')
simp = '\n'.join(rl)
txt = open('hdr.txt').read() + imps + f"""
/-!
# The torus calibration inequality for all admissible boxes

`GromovFillingArea.TorusWalk` reduces the inequality `Bound l` for an admissible box `l` to the
canonical boxes below the nodes of a search tree of depth `3` from each top `h ∈ {{6, …, 11}}`.
The nodes and their certificates are in the modules `TorusData0`, …, `TorusData{n-1}`. This file
checks that the nodes cover the trees (`front_ok`, by the kernel) and that each node passes its
walk (`allData_ok`), and concludes `bound_of_adm`: every admissible box satisfies `Bound`.
-/

@[expose] public section

namespace TorusCalibration

/-- All nodes with their certificates. -/
def allData : List (List ℕ × List ℕ) :=
{alldef}

theorem allData_ok : allData.all checkNode = true := by
{simp}

/-- The search trees from the tops `6, …, 11` are covered by the nodes. -/
theorem front_ok :
    front 6 (allData.map Prod.fst) 3 11 6 [] = true ∧
    front 7 (allData.map Prod.fst) 3 11 7 [] = true ∧
    front 8 (allData.map Prod.fst) 3 11 8 [] = true ∧
    front 9 (allData.map Prod.fst) 3 11 9 [] = true ∧
    front 10 (allData.map Prod.fst) 3 11 10 [] = true ∧
    front 11 (allData.map Prod.fst) 3 11 11 [] = true := by
  decide +kernel

/-- Every node satisfies its walk. -/
theorem cover_nodes : ∀ l ∈ allData.map Prod.fst, Cov (12 - l.length) l := by
  intro l hl
  obtain ⟨d, hd, hdl⟩ := List.mem_map.1 hl
  have hc := List.all_eq_true.1 allData_ok d hd
  obtain ⟨l', cs⟩ := d
  simp only at hdl
  subst hdl
  refine checkNode_sound ?_ hc
  rintro rfl
  simp [checkNode] at hc

/-- **Every admissible box satisfies the torus inequality.** -/
theorem bound_of_adm {{l : List ℕ}} (hA : Adm l) : Bound l := by
  obtain ⟨f6, f7, f8, f9, f10, f11⟩ := front_ok
  refine bound_of_front cover_nodes 3 (fun h hh1 hh2 => ?_) hA
  interval_cases h <;> assumption

end TorusCalibration
"""
open('lean/TorusCover.lean', 'w').write(txt)
print(max(len(x) for x in txt.split('\n')))
