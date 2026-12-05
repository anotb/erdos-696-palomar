"""Verify the exact public text-file inventory, excluding this manifest and build state."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'provenance/public-file-hashes.json'
IGNORED = {'.git', '.lake', '__pycache__'}

def main():
    record = json.loads((ROOT / MANIFEST).read_text(encoding='utf-8'))
    observed = {}
    for path in sorted(ROOT.rglob('*')):
        relative = path.relative_to(ROOT)
        if IGNORED.intersection(relative.parts) or relative.as_posix() == MANIFEST:
            continue
        assert not path.is_symlink(), 'Unexpected symlink: ' + relative.as_posix()
        if not path.is_file():
            continue
        data = path.read_bytes()
        data.decode('utf-8')
        observed[relative.as_posix()] = hashlib.sha256(data).hexdigest()
    assert observed == record['files'], 'Public file inventory or content differs from the prepared snapshot'
    canonical = ''.join(f'{digest}  {name}\n' for name, digest in sorted(observed.items()))
    assert hashlib.sha256(canonical.encode()).hexdigest() == record['tree_sha256']
    print(f'PASS: {len(observed)} exact public files; manifest self-excluded; tree {record["tree_sha256"]}')

if __name__ == '__main__':
    main()
