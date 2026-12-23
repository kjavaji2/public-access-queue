"""Assemble the release bundle. Run after compiling the final PDF."""
from hashlib import sha256
from pathlib import Path
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

SOURCE = Path(__file__).resolve().parent
NAME = "public-access-queue-v1.0.0"
FILES = ("access-queue.tex README.md prior-work.md CITATION.cff LICENSE LICENSE-PAPER lean-toolchain "
         "lakefile.lean checks.py replay.sh Equilibrium.lean Existence.lean "
         "Queue.lean Dynamic.lean Cliff.lean Design.lean verification.txt package.py").split()

if __name__ == "__main__":
    pdf = Path(sys.argv[1]) if len(sys.argv) > 1 else SOURCE/"access-queue.pdf"
    members = {f: (SOURCE/f).read_bytes() for f in FILES}
    members["access-queue.pdf"] = pdf.read_bytes()
    members["SHA256SUMS"] = "".join(
        f"{sha256(members[f]).hexdigest()}  {f}\n" for f in sorted(members)
    ).encode()
    archive = pdf.parent / (NAME+".zip")
    with ZipFile(archive, "w") as out:
        for f in sorted(members):
            entry = ZipInfo(f"{NAME}/{f}", (2026,12,23,0,0,0))
            entry.create_system = 3
            entry.external_attr = (0o100755 if f == "replay.sh" else 0o100644) << 16
            out.writestr(entry, members[f], ZIP_DEFLATED)
    for item in (pdf,archive):
        print(sha256(item.read_bytes()).hexdigest(), item.name)
