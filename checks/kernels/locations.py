"""Shared input directories and the current run's temporary output."""
import os
from pathlib import Path

CHECKS = Path(__file__).resolve().parents[1]
DATA = CHECKS / "data"
IMPLEMENTATION = CHECKS.parent / "implementation"
LEAN = CHECKS.parent / "lean"
OUTPUT = Path(os.environ["FALCON_CHECK_OUTPUT"])
