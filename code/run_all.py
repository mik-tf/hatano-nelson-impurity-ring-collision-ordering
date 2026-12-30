#!/usr/bin/env python3
"""Master verification entry point for Hatano-Nelson collision-ordering paper."""
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main():
    env = dict(os.environ)
    env.setdefault("PYTHON_BIN", sys.executable)
    proc = subprocess.run(["bash", str(ROOT / "code" / "replay.sh")], env=env)
    if proc.returncode != 0:
        sys.exit(proc.returncode)
    print("ALL PASS")


if __name__ == "__main__":
    main()
