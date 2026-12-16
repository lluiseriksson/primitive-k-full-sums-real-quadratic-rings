#!/usr/bin/env bash
# Run only in a clean temporary copy. No external sources are read.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
sha256sum --strict --check SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/verify" "$work/paper" "$work/RealKFull"
cp lean-toolchain lakefile.toml lake-manifest.json Audit.lean RealKFull.lean "$work/"
cp RealKFull/*.lean "$work/RealKFull/"
cp verify/*.py verify/join.cpp "$work/verify/"
cp paper/main.tex "$work/paper/"
cd "$work"
lean --version | grep -F 'version 4.36.0,'
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b' *.lean RealKFull/*.lean; then exit 1; fi
if grep -h '^import ' *.lean RealKFull/*.lean | grep -Ev '^import (Init|RealKFull(\.[A-Za-z]+)?)$'; then exit 1; fi
SECONDS=0
lake build --wfail
duration=$SECONDS
echo "Clean Lean build took $duration seconds"
test "$duration" -lt 60
lake env lean Audit.lean > audit.txt
cmp "$root/verify/axioms.txt" audit.txt
python - <<'PY'
from pathlib import Path
import re
sources = list(Path('RealKFull').glob('*.lean'))+[Path('RealKFull.lean')]
names = sorted('RealKFull.'+n for p in sources for n in
               re.findall(r'^theorem (\w+)',p.read_text(),re.M))
reports = []
for line in Path('audit.txt').read_text().splitlines():
    match = re.fullmatch(r"'([.\w]+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
    if not match:
        raise ValueError(line)
    reports.append(match[1])
    if match[2] and set(match[2].split(', '))-{'propext','Quot.sound','Classical.choice'}:
        raise ValueError(line)
if sorted(reports)!=names or len(set(names))!=61:
    raise ValueError('incomplete theorem audit')
print(len(reports),'theorems audited')
PY
pytest -q -p no:cacheprovider -W error verify
python -W error -u verify/verify_zero_float.py > results.txt
diff -u "$root/verify/results.txt" results.txt
cat results.txt
if python -c 'import sympy, mpmath' 2>/dev/null; then
    mkdir checks && cp "$root/checks/check_independent_sympy.py" checks/
    cp results.txt verify/results.txt
    python -W error checks/check_independent_sympy.py | tail -1 | grep -Fx 'ALL INDEPENDENT CHECKS PASSED'
else
    echo "SymPy or mpmath unavailable: independent cross-check skipped"
fi
cd paper
for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode main.tex >"pass$pass.txt" || {
        tail -40 "pass$pass.txt"
        exit 1
    }
done
if grep -iE 'warning|overfull|underfull' main.log; then exit 1; fi
pdftotext -layout main.pdf main.txt
if grep -nE '[~—–]|--' main.tex main.txt; then exit 1; fi
grep -Fx '\author{Lluis Eriksson}' main.tex
pdfinfo main.pdf | grep -E '^Author: +Lluis Eriksson$'
pdfinfo main.pdf | grep -E '^Pages: +23$'
cmp main.pdf "$root/paper/main.pdf"
cd "$root"
sha256sum --strict --check --quiet SHA256SUMS
echo "Replay complete"
