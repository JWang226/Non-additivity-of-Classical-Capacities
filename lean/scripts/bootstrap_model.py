"""Materialize the pinned Kraus-channel model and its two Lean 4.30 proof ports."""
import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path

UPSTREAM = "https://github.com/JWang226/Holevo-Additivity-Gap.git"
REVISION = "635aa93eb3a2310b79fd5371e2ce311914ec5887"
ROOT = Path(__file__).resolve().parents[1]
MATHLIB = "c5ea00351c28e24afc9f0f84379aa41082b1188f"
PORTS = {
    "Nonadditivity/Net.lean": ("(fun _ => zero_le _) ?_", "(fun _ => zero_le) ?_"),
    "Nonadditivity/RegularizedHolevo.lean": (
        "| zero => simp [PositiveTensorIndex]",
        "| zero =>\n    change Fintype.card ι = Fintype.card ι ^ 1\n    rw [pow_one]",
    ),
}


def install(repository):
    def read(path):
        return subprocess.check_output(["git", "-C", str(repository), "show", f"{REVISION}:{path}"])

    files = {}
    pending = ["Nonadditivity.HolevoRateLimit", "Nonadditivity.HaarMomentTail"]
    while pending:
        module = pending.pop()
        path = module.replace(".", "/") + ".lean"
        if path in files:
            continue
        content = read(path).decode()
        if path in PORTS:
            old, new = PORTS[path]
            if content.count(old) != 1:
                raise ValueError(f"Compatibility patch does not match {path}")
            content = content.replace(old, new)
        files[path] = content.encode()
        pending.extend(re.findall(r"^import (Nonadditivity\.[\w.]+)\s*$", content, re.M))

    files["COPYRIGHT.md"] = read("COPYRIGHT.md")
    files["THIRD_PARTY_NOTICES.md"] = read("THIRD_PARTY_NOTICES.md")
    for path in subprocess.check_output(["git", "-C", str(repository), "ls-tree", "-r",
                                         "--name-only", REVISION, "LICENSES"], text=True).splitlines():
        files[path] = read(path)
    modules = sorted(path[:-5].replace("/", ".") for path in files if path.endswith(".lean"))
    files["lakefile.toml"] = (
        'name = "holevo_model"\n\n[[require]]\nname = "mathlib"\n'
        'git = "https://github.com/leanprover-community/mathlib4.git"\n'
        f'rev = "{MATHLIB}"\n\n[[lean_lib]]\nname = "HolevoModel"\n'
        f'roots = {json.dumps(modules)}\n'
    ).encode()
    for path, data in files.items():
        target = ROOT / "vendor" / "holevo" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.is_file() or target.read_bytes() != data:
            target.write_bytes(data)
    print(f"Prepared {sum(x.endswith('.lean') for x in files)} pinned Lean modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, help="Existing clone of the pinned public repository")
    args = parser.parse_args()
    if args.checkout:
        install(args.checkout)
    else:
        with tempfile.TemporaryDirectory() as scratch:
            subprocess.run(["git", "init", "-q", scratch], check=True)
            subprocess.run(["git", "-C", scratch, "fetch", "-q", "--depth=1", UPSTREAM, REVISION],
                           check=True)
            install(scratch)
