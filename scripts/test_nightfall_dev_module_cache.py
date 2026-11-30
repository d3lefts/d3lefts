import tempfile
import unittest
from pathlib import Path

from nightfall_source_replay import checkpoint_module, dependency_order, module_key, restore_module


class DevelopmentCacheTest(unittest.TestCase):
    def test_key_commits_to_source_pins_and_dependency_closure(self):
        def graph(seed, leaf=b'leaf', unrelated=b'other'):
            a = module_key('A', leaf, {}, seed)
            b = module_key('B', b'b', {'A': a}, seed)
            c = module_key('C', b'c', {'B': b}, seed)
            return a, b, c, module_key('Other', unrelated, {}, seed)
        base = graph('pinned')
        self.assertEqual(base[:3], graph('pinned', unrelated=b'new')[:3])
        self.assertTrue(all(x != y for x, y in zip(base[:3], graph('pinned', b'changed')[:3])))
        self.assertTrue(all(x != y for x, y in zip(base, graph('changed-pin'))))

    def test_partial_cache_and_corruption_are_fail_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            old = root / 'old'
            old.mkdir()
            obj = old / 'A.olean'
            obj.write_bytes(b'checked object')
            (old / 'A.olean.private').write_bytes(b'companion')
            cache = root / 'cache'
            checkpoint_module(cache, 'a', obj)
            output = root / 'out'
            output.mkdir()
            target = output / 'A.olean'
            self.assertTrue(restore_module(cache, 'a', target))
            self.assertEqual(target.read_bytes(), b'checked object')
            self.assertEqual((output / 'A.olean.private').read_bytes(), b'companion')
            self.assertFalse(restore_module(cache, 'a-changed', target))
            (cache / 'a' / 'A.olean.private').write_bytes(b'corrupt companion')
            target.unlink()
            self.assertFalse(restore_module(cache, 'a', target))
            self.assertFalse(target.exists())

    def test_dependency_order_with_dotted_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp)
            (project / 'Sub').mkdir()
            (project / 'Sub' / 'A.lean').write_text('import Mathlib\n')
            (project / 'B.lean').write_text('import Sub.A\n')
            self.assertEqual(dependency_order(project, ['B']), ['Sub.A', 'B'])


if __name__ == '__main__':
    unittest.main()
