"""Resolve direct source imports against supplied sources and pinned Lake packages.

Fetch dependencies first with Lake. --packages-dir permits a read-only cache
location for local audit; this script creates or updates no package files.
"""
from pathlib import Path
import argparse
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages-dir', type=Path, default=ROOT / '.lake/packages')
    args = parser.parse_args()
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8'))
    roots = [ROOT, ROOT / 'deps']
    packages = []
    for package in manifest['packages']:
        if package['type'] != 'git':
            continue
        folder = args.packages_dir / package['name']
        assert folder.is_dir(), 'Fetch pinned package: ' + package['name']
        head = subprocess.check_output(['git', '-C', str(folder), 'rev-parse', 'HEAD'], text=True).strip()
        dirty = subprocess.check_output(['git', '-C', str(folder), 'status', '--porcelain',
                                         '--untracked-files=no'], text=True).strip()
        assert head == package['rev'] and not dirty, 'Pinned source changed: ' + package['name']
        roots.append(folder)
        packages.append(package['name'])
    imports = set()
    local_files = [p for p in ROOT.rglob('*.lean')
                   if not {'.lake', '.git'}.intersection(p.relative_to(ROOT).parts)]
    for source in local_files:
        text = source.read_text(encoding='utf-8')
        for module in re.findall(r'^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)', text, re.M):
            imports.add(module)
            if module.split('.')[0] in {'Init', 'Lean', 'Std', 'Lake'}:
                continue
            relative = module.replace('.', '/') + '.lean'
            assert any((root / relative).is_file() for root in roots), (source.name, module)
    challenge = (ROOT / 'Challenge.lean').read_text(encoding='utf-8')
    assert re.findall(r'^public import (.+)$', challenge, re.M) == ['Mathlib']
    for source in local_files:
        if source.name == 'Challenge.lean':
            continue
        assert not re.search(r'^.*\bimport\s+(?:all\s+)?Challenge\b', source.read_text(encoding='utf-8'), re.M), source
    print(f'PASS: {len(local_files)} supplied Lean sources; {len(imports)} distinct imports resolved; '
          f'{len(packages)} clean pinned packages; independent Mathlib-only Challenge.')

if __name__ == '__main__':
    main()
