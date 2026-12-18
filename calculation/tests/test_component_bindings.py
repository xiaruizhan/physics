"""Typed dependency selection for new, inherited and independent implementations."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import contributions as c


class ComponentBindingTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.source = self.tmp/'passive.py'
        self.source.write_text('raise RuntimeError("must never execute")\n', encoding='utf8')
        self.store = self.tmp/'register'
        shutil.copytree(c.STORE, self.store)

    def read(self, name):
        return c.parse((self.store/name/'manifest.json').read_bytes())

    def register(self, entry):
        folder = self.store/entry['id']
        folder.mkdir(exist_ok=True)
        (folder/'manifest.json').write_bytes(c.encode(entry))

    def initialize(self, key, template, bind=None):
        c.initialize(key, self.source, 'Python', 'test-author', 'Source transport',
                     'Synthetic fixture only', 'Test', template=template,
                     build='Read only. No execution.', store=self.store, output=self.tmp, bind=bind)
        return c.parse((self.tmp/key/'manifest.json').read_bytes())

    def test_node_component_pin_default_and_parent(self):
        first = self.initialize('simple', 'schur-fsr')
        self.assertEqual(first['details']['bindings'], {})
        self.assertEqual(first['parents'], [c.ref(self.read('schur-fsr'))])
        for name, template in [('bound-root', 'feff-fsr'), ('bound-derived', 'blas-fsr')]:
            item = self.initialize(name, template, ['response=schur-projector'])
            self.assertEqual(item['details']['bindings'], {'response': c.ref(self.read('schur-projector'))})
            self.assertEqual(item['details']['architecture'], c.ref(self.read('feff-fsr')))
            self.assertEqual(item['version'], 1 if name == 'bound-root' else 2)

    def test_failures_are_atomic(self):
        cases = [['unknown=schur-projector'], ['phase=schur-projector'],
                 ['response=missing'], ['response=schur-fsr'], ['response=../../unknown'],
                 ['response=schur-projector']*2, ['response'], ['response=schur-projector=other']]
        for i, selection in enumerate(cases):
            key = f'reject-{i}'
            with self.subTest(selection=selection), self.assertRaises(ValueError):
                self.initialize(key, 'feff-fsr', selection)
            self.assertFalse((self.tmp/key).exists())
        with self.assertRaises(ValueError):
            self.initialize('not-an-implementation', 'schur-projector', ['response=schur-projector'])

    def test_unrelated_architecture_multiple_nodes_and_changed_ports(self):
        arch = self.read('feff-fsr')
        arch.update(id='synthetic-engine', title='Synthetic contract', version=1, parents=[])
        arch['details']['method'] = None
        # No numerical values are produced. Change stage names, physical
        # conventions and internal outputs to guard against a solver allowlist.
        arch['contract']['conditions']['sampling'] = 'fixture conditions'
        nodes = arch['details']['graph']
        replacements = {port['quantity']: f'Δ{i}_{j}'
                        for i, node in enumerate(nodes[:-1]) for j, port in enumerate(node['outputs'])}
        for node in nodes:
            for port in node['inputs']+node['outputs']:
                if port['quantity'] in replacements:
                    port.update(quantity=replacements[port['quantity']], unit='meV', shape='3 × 4')
        for index, node in enumerate(nodes):
            node['id'] = f'kernel-{index}'
            part = self.read('schur-projector')
            part.update(id=f'unit-{index}', title='Fixture')
            part['details']['stage'] = node['id']
            part['contract'] = dict(inputs=list(reversed(node['inputs'])), outputs=node['outputs'],
                                    conditions=arch['contract']['conditions'])
            self.register(part)
        self.register(arch)
        selected = [f'kernel-{i}=unit-{i}' for i in range(len(nodes))]
        item = self.initialize('composed', arch['id'], selected)
        self.assertEqual(item['details']['bindings'],
                         {f'kernel-{i}': c.ref(self.read(f'unit-{i}')) for i in range(len(nodes))})
        for attr in ('unit', 'shape', 'quantity', 'conditions', 'systems'):
            part = self.read('unit-0')
            part['id'] = 'changed-'+attr
            if attr == 'systems':
                part['tags']['systems'] = part['tags']['systems'][:1]
            elif attr == 'conditions':
                part['contract']['conditions']['sampling'] = 'different'
            else:
                part['contract']['outputs'][0][attr] = 'different'
            self.register(part)
            with self.subTest(attribute=attr), self.assertRaisesRegex(ValueError, '组件端口'):
                self.initialize('wrong-'+attr, arch['id'], ['kernel-0='+part['id']])

    def test_cli_pin(self):
        proc = subprocess.run(
            [sys.executable, '-B', str(ROOT/'tools/contributions.py'), 'init', 'cli-bound',
             '--source', str(self.source), '--language', 'Python', '--author', 'test-author',
             '--title', 'Test', '--summary', 'Test only', '--template', 'feff-fsr',
             '--out', str(self.tmp), '--build', 'Test only', '--bind', 'response=schur-projector'],
            capture_output=True, check=True, text=True)
        self.assertEqual(json.loads(proc.stdout)['status'], 'source-only')
        new = c.parse((self.tmp/'cli-bound/manifest.json').read_bytes())
        self.assertEqual(new['details']['bindings']['response'], c.ref(self.read('schur-projector')))
