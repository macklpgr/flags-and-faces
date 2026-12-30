#!/bin/sh
# Compile the Audit import closure in order, then replay every project module.
# Fetch the pinned dependencies with 'lake exe cache get' before the first run.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
python3 - <<'PY'
from pathlib import Path
import re, subprocess
modules = {}
def visit(name):
    if name.startswith('Mathlib') or name in modules:
        return
    source = Path(name.replace('.', '/') + '.lean')
    for dep in re.findall(r'^import ([\w.]+)', source.read_text(), re.M):
        visit(dep)
    modules[name] = source
visit('Audit')
sources = set(Path('.').glob('*.lean'))
for root in {m.split('.')[0] for m in modules if '.' in m}:
    sources.update(Path(root).rglob('*.lean'))
if sources != set(modules.values()):
    raise SystemExit(f'Unexpected source files: {sources ^ set(modules.values())}')
out = Path('.lake/build/lib/lean')
out.mkdir(parents=True, exist_ok=True)
def run(cmd, log, quiet=False):
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as p:
        for line in p.stdout:
            if 'designed for use with the module system' in line:
                continue
            log.write(line)
            if not quiet or 'error:' in line:
                print(line, end='', flush=True)
        if p.wait():
            raise SystemExit(f'{cmd[0]} failed with exit code {p.returncode}')
with open('build-log.txt', 'w') as log:
    run(['lean','--version'], log)
    for m, src in modules.items():
        dest = out / src.with_suffix('.olean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        print('Building', m, flush=True)
        print('Building', m, file=log, flush=True)
        cmd = ['lean','-j1','-o',str(dest),str(src)]
        if m == 'Audit':
            with open('audit-output.txt', 'w') as audit:
                run(cmd, audit, quiet=True)
        else:
            run(cmd, log)
        if not dest.is_file() or not dest.stat().st_size:
            raise SystemExit(f'No object file produced for {m}')
    print(f'Compiled {len(modules)} modules', file=log)
with open('replay.log', 'w') as log:
    roots = sorted({m.split('.')[0] for m in modules})
    run(['leanchecker','-v',*roots], log)
    log.flush()
    checked = set(re.findall(r'^replaying (\S+)', Path('replay.log').read_text(), re.M))
    if checked != set(modules):
        raise SystemExit(f'Unexpected replay set: {checked ^ set(modules)}')
    print(f'Replayed {len(checked)} modules, exit 0', file=log)
PY
