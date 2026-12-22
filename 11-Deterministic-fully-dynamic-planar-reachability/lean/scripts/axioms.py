"""Generate #print axioms for all project theorems and check Lean's output.

One named theorem per declaration, no private theorems or anonymous examples.
Names are validated by Lean itself on every run.
"""
import re
from pathlib import Path
import subprocess


def names():
    modules = set(Path('Reach.lean').read_text().splitlines())
    for source in sorted(Path('Reach').glob('*.lean')):
        assert 'public import Reach.'+source.stem in modules, source
        stack = []
        for num,line in enumerate(source.read_text().splitlines(),1):
            if re.search(r'\b(?:sorry|admit|unsafe|axiom|native_decide|sorryAx|implemented_by)\b',line):
                raise RuntimeError(f'check {source} line {num}: {line}')
            found = re.match(r'^(namespace|end|theorem|lemma)\s+(\S+)',line)
            if found:
                what,name = found.groups()
                if what == 'namespace':
                    stack.append(name)
                elif what == 'end':
                    assert stack.pop() == name, (source,num)
                else:
                    yield '.'.join([*stack,name])
            elif re.match(r'^\s*(?:(?:private|protected|noncomputable) )?(?:theorem|lemma|example)\b',line):
                raise RuntimeError(f'unrecognized proof on {source} line {num}')
        assert not stack


def main():
    requested = list(names())
    assert len(requested) == len(set(requested)) and requested
    file = Path('results/AllAxioms.lean')
    out = ['import Reach']
    out.extend('#print axioms '+n for n in requested)
    text = '\n'.join(out)+'\n'
    if not file.exists() or file.read_text() != text:
        file.write_text(text)
    batch = subprocess.run(['lake','env','lean',str(file)],text=True,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    Path('results/axioms.txt').write_text(batch.stdout)
    if batch.returncode:
        print("\n".join(q for q in batch.stdout.splitlines() if not q.startswith("'Reach."))[:4096])
    batch.check_returncode()
    allowed = {'Classical.choice','propext','Quot.sound'}
    seen = set()
    got = []
    for line in batch.stdout.splitlines():
        m = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
        assert m, line
        got.append(m.group(1))
        if m.group(2):
            seen.update(x.strip() for x in m.group(2).split(','))
    assert got == requested, (len(got),len(requested))
    assert seen <= allowed, seen
    print('Checked',len(requested),'named theorems. Axioms in union:',sorted(seen))


if __name__ == '__main__':
    main()
