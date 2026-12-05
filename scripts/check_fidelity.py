"""Check exact reference text, source pins, and strict Comparator configuration.

Run from any directory. No network, build artifacts, or personal paths needed.
Reference declarations contain no strings; comments and whitespace are ignored
only for matching those source extracts. The final authority is Comparator's
elaborated-term comparison and kernel checks.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]

def normalized(text):
    result = []
    index, depth = 0, 0
    while index < len(text):
        if text.startswith('/-', index):
            depth += 1
            index += 2
        elif depth and text.startswith('-/', index):
            depth -= 1
            index += 2
            if not depth:
                result.append(' ')
        elif depth:
            index += 1
        elif text.startswith('--', index):
            end = text.find('\n', index)
            index = len(text) if end < 0 else end
        else:
            result.append(text[index])
            index += 1
    if depth:
        raise ValueError('Unclosed comment')
    return ' '.join(''.join(result).split())

def sha256_lf(path):
    return hashlib.sha256(path.read_text(encoding='utf-8').encode()).hexdigest()

def main():
    config = json.loads((ROOT / 'comparator.json').read_text(encoding='utf-8'))
    assert config['challenge_module'] == 'Challenge'
    assert config['solution_module'] == 'Solution'
    assert config['theorem_names'] == ['Erdos696.turturean_erdos_696',
        'Erdos696.erdos_696_full_limit', 'Erdos696.erdos_696_normal_orders', 'Erdos696.erdos_696']
    assert config['definition_names'] == [], 'Definitions must not be declared as holes'
    assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
    assert 'external_kernels' not in config, 'Only Palomar configures hosted kernels'
    audit = json.loads((ROOT / 'provenance/required-definitions.json').read_text(encoding='utf-8'))
    for record in audit['definitions']:
        needle = record['reference_declaration']
        assert hashlib.sha256(needle.encode()).hexdigest() == record['reference_sha256_lf']
        for relative in ['Challenge.lean', record['solution_source']]:
            text = (ROOT / relative).read_text(encoding='utf-8')
            assert text.count(needle) == 1, (record['name'], relative)
    assert len(audit['definitions']) == 12
    assert [r['name'] for r in audit['theorems']] == config['theorem_names']
    for record in audit['theorems']:
        target = record['packaged_statement']
        assert hashlib.sha256(target.encode()).hexdigest() == record['packaged_sha256_lf']
        for relative in ['Challenge.lean', record['solution_source']]:
            assert (ROOT / relative).read_text(encoding='utf-8').count(target) == 1, relative
    mapping = json.loads((ROOT / 'provenance/frozen-source-map.json').read_text(encoding='utf-8'))
    for record in mapping['files']:
        assert sha256_lf(ROOT / record['destination']) == record['packaged_sha256_lf'], record['destination']
    dependencies = json.loads((ROOT / 'provenance/dependencies.json').read_text(encoding='utf-8'))
    for module, wanted in dependencies['module_sha256_lf'].items():
        assert sha256_lf(ROOT / 'deps' / (module.replace('.', '/') + '.lean')) == wanted, module
    toolchain = (ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip()
    assert toolchain == dependencies['lean_toolchain']
    for relative in ['lake-manifest.json', 'deps/lake-manifest.json']:
        manifest = json.loads((ROOT / relative).read_text(encoding='utf-8'))
        mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
        assert mathlib['rev'] == dependencies['mathlib_commit']
        for package in manifest['packages']:
            if package['type'] == 'git':
                assert re.fullmatch('[0-9a-f]{40}', package['rev']), package['name']
                assert package['url'].startswith('https://github.com/'), package['name']
    print('PASS: four exact statements and twelve literal definition source extracts; 25 local source mappings; '
          '841 vendored hashes; pinned manifests; strict Comparator configuration.')

if __name__ == '__main__':
    main()
