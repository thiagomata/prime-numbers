"""Populate fresh package directories from the committed Lake manifest."""

import json
from pathlib import Path
import re
import subprocess


def git_output(directory: Path, *arguments: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(directory), *arguments], text=True
    ).strip()


def main() -> None:
    clone_help = subprocess.run(
        ["git", "clone", "-h"], capture_output=True, text=True, check=False
    )
    if not re.search(r"--(?:\[no-\])?revision\b", clone_help.stdout + clone_help.stderr):
        raise RuntimeError("Dependency bootstrap requires Git with clone --revision support")

    manifest = json.loads(Path("lake-manifest.json").read_text())
    packages_directory = Path(manifest["packagesDir"])
    if packages_directory.is_absolute() or ".." in packages_directory.parts:
        raise ValueError("Package directory must stay inside the container workspace")

    packages = manifest["packages"]
    for package in packages:
        if package["type"] != "git":
            raise ValueError("Only pinned Git dependencies are supported")
        if not re.fullmatch(r"[A-Za-z0-9_-]+", package["name"]):
            raise ValueError("Invalid dependency directory name")
        if not re.fullmatch(r"[0-9a-f]{40}", package["rev"]):
            raise ValueError("Every dependency needs an exact commit revision")
        if not package["url"].startswith("https://github.com/"):
            raise ValueError("Dependencies must use public GitHub HTTPS URLs")
        if (packages_directory / package["name"]).exists():
            raise FileExistsError("Dependency bootstrap only populates fresh directories")

    packages_directory.mkdir(parents=True, exist_ok=True)
    for package in packages:
        destination = packages_directory / package["name"]
        subprocess.run(
            ["git", "-c", "advice.detachedHead=false", "clone", "--quiet",
             "--depth", "1", "--revision", package["rev"],
             "--", package["url"], str(destination)],
            check=True,
        )
        if package["name"] == "proofwidgets":
            release_tag = package["inputRev"]
            if not re.fullmatch(r"v[0-9.]+", release_tag):
                raise ValueError("ProofWidgets needs its pinned release tag")
            subprocess.run(
                ["git", "-C", str(destination), "fetch", "--quiet", "--depth", "1",
                 "origin", "tag", release_tag], check=True,
            )
            if git_output(destination, "rev-parse", release_tag + "^{commit}") != package["rev"]:
                raise RuntimeError("ProofWidgets release tag does not match its pinned commit")
        if git_output(destination, "rev-parse", "HEAD") != package["rev"]:
            raise RuntimeError("Dependency HEAD does not match the manifest")
        if git_output(destination, "remote", "get-url", "origin") != package["url"]:
            raise RuntimeError("Dependency origin does not match the manifest")
        if git_output(destination, "status", "--porcelain"):
            raise RuntimeError("Dependency source has unexpected changes")
        print(f"Verified {package['name']} at {package['rev']}", flush=True)

    mathlib_toolchain = (packages_directory / "mathlib" / "lean-toolchain").read_text().strip()
    if mathlib_toolchain != Path("lean-toolchain").read_text().strip():
        raise RuntimeError("Mathlib and project toolchains must match")


if __name__ == "__main__":
    main()
