import pickle, sys
from tree import code, cert
chunks, _ = pickle.load(open('chunks.pkl', 'rb'))
HDR = open('hdr.txt').read()
def pack(D): return sum(int(d) << (20 * i) for i, d in enumerate(D))
# group nodes into modules of about 950 certificates
groups, cur, cnt = [], [], 0
for (l, m, out) in chunks:
    cur.append((l, out)); cnt += len(out)
    if cnt >= 300:
        groups.append(cur); cur, cnt = [], 0
if cur: groups.append(cur)
out_names = []
for k, g in enumerate(groups):
    lines = []
    for (l, out) in g:
        certs = ',\n      '.join('0x%x' % pack(cert[b]) for b in out)
        if out:
            lines.append(f"  ([{', '.join(map(str, l))}], [\n      {certs}])")
        else:
            lines.append(f"  ([{', '.join(map(str, l))}], [])")
    body = ',\n'.join(lines)
    txt = HDR + f"""public import GromovFillingArea.TorusWalk

/-!
# Certificates of the torus calibration, part {k}

Each entry is a node `x :: l` of the search tree of `GromovFillingArea.TorusWalk`, the cells
listed from the first one to the last one, which is the top `h` of the tree. It comes with the
packed kernel certificates `D` of the canonical boxes below it, in depth-first order. The
packing puts `D_i` at bits `20 i`. -/

@[expose] public section

namespace TorusCalibration

/-- Nodes of part {k} with their certificates. -/
def data{k} : List (List ℕ × List ℕ) := [
{body}]

/-- Every node of part {k} passes its walk. -/
theorem data{k}_ok : data{k}.all checkNode = true := by decide +kernel

end TorusCalibration
"""
    name = f'TorusData{k}'
    open(f'lean/{name}.lean', 'w').write(txt)
    out_names.append(name)
    
open('data_names.txt', 'w').write(' '.join(out_names))
print(len(out_names), 'modules')
