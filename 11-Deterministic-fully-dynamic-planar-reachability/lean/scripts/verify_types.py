"""Ask Lean for the type of each theorem listed by scripts/axioms.py."""
from pathlib import Path
import subprocess

from axioms import names


def main():
    declarations = list(names())
    assert declarations and len(set(declarations)) == len(declarations)
    target = Path('results')
    target.mkdir(exist_ok=True)
    script = target / 'Types.lean'
    script.write_text('import Reach\n' + ''.join('#check ' + n + '\n' for n in declarations))
    result = subprocess.run(['lake','env','lean',str(script)],text=True,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (target / 'types.txt').write_text(result.stdout)
    result.check_returncode()
    # Every #check resolves by its fully qualified name.
    lines = iter(result.stdout.splitlines())
    for n in declarations:
        if not any(line.startswith((n+' ', n+'.{')) or line == n for line in lines):
            raise RuntimeError(f'Missing type for {n}')
    print('Checked types of', len(declarations), 'named theorems.')


if __name__ == '__main__':
    main()
