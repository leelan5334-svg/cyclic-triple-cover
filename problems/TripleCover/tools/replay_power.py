"""Replay the full set including the power case. Run from a standalone checkout."""
import subprocess,sys
from pathlib import Path
if __name__=="__main__":
    root=Path(__file__).resolve().parents[3]
    subprocess.run([sys.executable,"-B","-X","utf8",str(root/"tools/check_lean.py"),"--replay","all"],cwd=root,check=True)
