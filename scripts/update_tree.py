"""Refresh the public inventory after reviewed prose edits, preserving proof-source checks."""
from pathlib import Path
import argparse
import hashlib
import json
import runpy

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'provenance/public-file-hashes.json'
IGNORED = {'.git', '.lake', '__pycache__'}

def tree(files):
    text = ''.join(f'{value}  {name}\n' for name, value in sorted(files.items()))
    return hashlib.sha256(text.encode()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inventory', type=Path, help='Optional complete inventory outside the public project')
    args = parser.parse_args()
    if args.inventory:
        assert not args.inventory.resolve().is_relative_to(ROOT), 'Complete inventory must be outside the public tree'
    assert runpy.run_path(str(ROOT / 'scripts/check_sources.py'))['main']() == 0
    runpy.run_path(str(ROOT / 'scripts/check_fidelity.py'))['main']()
    files = {}
    for path in sorted(ROOT.rglob('*')):
        relative = path.relative_to(ROOT)
        if IGNORED.intersection(relative.parts) or relative.as_posix() == MANIFEST:
            continue
        assert not path.is_symlink(), relative
        if path.is_file():
            data = path.read_bytes()
            data.decode('utf-8')
            files[relative.as_posix()] = hashlib.sha256(data).hexdigest()
    manifest = {'format': 'SHA256 of exact UTF-8 bytes; tree hashes sorted sha256 + two spaces + relative POSIX path + LF',
                'self_excluded': MANIFEST, 'tree_sha256': tree(files), 'files': files}
    target = ROOT / MANIFEST
    target.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + '\n', encoding='utf-8', newline='\n')
    files[MANIFEST] = hashlib.sha256(target.read_bytes()).hexdigest()
    complete = {'format': manifest['format'], 'public_tree_sha256': tree(files), 'files': files}
    if args.inventory:
        args.inventory.parent.mkdir(parents=True, exist_ok=True)
        args.inventory.write_text(json.dumps(complete, indent=2, ensure_ascii=False) + '\n', encoding='utf-8', newline='\n')
    print(f'Updated {len(files)} public files; complete tree SHA-256 {complete["public_tree_sha256"]}')

if __name__ == '__main__':
    main()
