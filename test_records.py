"""Exercise the CLI in an isolated copy, including explicit regeneration."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class RecordTests(unittest.TestCase):
    def test_read_only_and_regeneration(self):
        root = Path(__file__).resolve().parent
        with tempfile.TemporaryDirectory() as tmp:
            script = shutil.copy(root / "verify_250digits.py", tmp)
            records = Path(tmp, "records_data.json")
            original = (root / records.name).read_bytes()
            data = json.loads(original)
            data["weights"] = [0] * 4
            records.write_text(json.dumps(data), encoding="utf-8")
            altered = records.read_bytes()
            for flags in ([], ["-O"]):
                result = subprocess.run([sys.executable, *flags, script], cwd=tmp,
                                        capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("mismatch in weights", result.stderr)
                self.assertEqual(records.read_bytes(), altered)
            subprocess.run([sys.executable, script, "--write"], cwd=tmp,
                           check=True, stdout=subprocess.DEVNULL)
            self.assertEqual(records.read_bytes(), original)


if __name__ == "__main__":
    unittest.main()
