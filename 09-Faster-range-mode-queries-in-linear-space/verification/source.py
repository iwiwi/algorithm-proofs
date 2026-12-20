"""Check the local import graph, source sizes and explicit trust markers."""
from pathlib import Path
import re
seen = set()


def visit(path):
    if path in seen:
        return
    seen.add(path)
    for name in re.findall(r'^import (RangeMode\.\w+)$', path.read_text(), re.M):
        visit(Path(name.replace('.', '/')+'.lean'))


visit(Path('RangeMode.lean'))
if seen != set(Path('RangeMode').glob('*.lean')) | {Path('RangeMode.lean')}:
    raise ValueError('unexpected import closure')
for path in set(Path("../verification").glob("*.lean")) | seen | {Path(k+'.lean') for k in ('Challenge','Solution','Audit','Dependencies')}:
    data = path.read_text()
    if path.is_symlink() or len(data.splitlines()) > 10000:
        raise ValueError(path)
    if path.name == "Dependencies.lean":
        data = data.replace("`sorryAx", "").replace("`Lean.ofReduceBool", "").replace("`Lean.ofReduceNat", "")
    if re.search(
        r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern)\b',data):
        raise ValueError(path)
challenge = Path('Challenge.lean').read_text()
if re.findall(r'^import (.*)$',challenge,re.M) != ['Std'] or len(challenge.splitlines()) > 1000 or len(challenge.encode()) > 102400:
    raise ValueError('statement')
print(f'Checked {len(seen)-1} imported project modules and the independent statement.')
