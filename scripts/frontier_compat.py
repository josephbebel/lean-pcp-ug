"""Prepare the pinned dependencies that need compatibility patches for Lean 4.37.0."""

import hashlib
import json
import subprocess
import tempfile
from pathlib import Path


def git(directory: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()


def prepare_package(
    root: Path, manifest: dict, overrides: dict, name: str, prefix: str,
) -> None:
    entry = next(p for p in manifest["packages"] if p["name"].strip("«»") == name)
    patch = root / "patches" / f"{name}-lean-4.37.patch"
    patch_id = hashlib.sha256(patch.read_bytes()).hexdigest()[:12]
    lake = root / ".lake"
    checkout = lake / f"{prefix}-{entry['rev'][:12]}-{patch_id}"
    existing = next((p for p in overrides["packages"] if p["name"] == entry["name"]), None)
    package = {
        "name": entry["name"],
        "scope": entry["scope"],
        "type": "path",
        "dir": str(checkout.relative_to(root)),
        "manifestFile": entry["manifestFile"],
        "configFile": entry["configFile"],
        "inherited": entry["inherited"],
    }
    if existing is not None and existing != package:
        raise SystemExit(f"A different {name} override already exists in {lake / 'package-overrides.json'}")

    if not checkout.exists():
        with tempfile.TemporaryDirectory(dir=lake, prefix=f"{prefix}-") as staging:
            clone = Path(staging) / "checkout"
            clone.mkdir()
            git(clone, "init", "--quiet")
            cached_checkout = root / manifest["packagesDir"] / name
            origin = str(cached_checkout) if (cached_checkout / ".git").exists() else entry["url"]
            git(clone, "fetch", "--quiet", "--depth", "1", origin, entry["rev"])
            git(clone, "checkout", "--quiet", "--detach", entry["rev"])
            git(clone, "apply", str(patch))
            clone.rename(checkout)

    if git(checkout, "rev-parse", "HEAD") != entry["rev"]:
        raise SystemExit(f"The {name} compatibility checkout has the wrong revision: {checkout}")
    git(checkout, "apply", "--reverse", "--check", str(patch))
    if existing is None:
        overrides["packages"].append(package)
    print(checkout.relative_to(root))


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    manifest = json.loads((root / "lake-manifest.json").read_text())
    lake = root / ".lake"
    lake.mkdir(exist_ok=True)
    override = lake / "package-overrides.json"
    overrides = (
        json.loads(override.read_text())
        if override.exists()
        else {"schemaVersion": manifest["version"], "packages": []}
    )
    count = len(overrides["packages"])
    prepare_package(root, manifest, overrides, "cslib-frontier", "frontier-compat")
    prepare_package(root, manifest, overrides, "RepresentationTheoryFormalization",
                    "representation-compat")
    if len(overrides["packages"]) != count:
        with tempfile.NamedTemporaryFile(mode="w", dir=lake, delete=False) as out:
            out.write(json.dumps(overrides, indent=2) + "\n")
        Path(out.name).replace(override)


if __name__ == "__main__":
    main()
