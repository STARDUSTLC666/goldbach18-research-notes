#!/usr/bin/env python3
"""Verify the R18–R55 machine history. Defaults to an offline integrity audit."""
import argparse
import hashlib
import io
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ARCHIVE = "tm18-history.tar.xz"
PIN = "aa812ff598d8d76957f7791cfea158c2eb116c9a2d27e3a706122b38aa360bbd"
MODULE = r"[A-Za-z][A-Za-z0-9_]*"
METADATA = {"LICENSE", "NOTICE", "SHA256SUMS", "modules.tsv", "R.txt", "9250.txt",
            "core.txt", "order.txt", "env/lean-toolchain", "env/lakefile.toml",
            "env/lake-manifest.json"}


def require(test, reason):
    if not test:
        raise SystemExit(reason)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def read_bundle():
    path = HERE / ARCHIVE
    require(path.is_file() and path.stat().st_size < 8_000_000, "Archive missing or too large")
    raw = path.read_bytes()
    require(sha(raw) == PIN, "Wrong archive hash")
    data = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:xz") as tf:
        for item in tf:
            name = item.name
            require(item.isfile() and not item.linkname and name not in data, "Invalid member")
            require(name in METADATA or re.fullmatch("src/" + MODULE + r"\.lean", name),
                    "Disallowed member name")
            require(0 <= item.size <= 2_000_000, "Invalid member size")
            data[name] = tf.extractfile(item).read()
    require(METADATA <= data.keys(), "Missing metadata")
    lines = "".join(sha(b) + "  " + name + "\n" for name, b in sorted(data.items())
                    if name != "SHA256SUMS")
    require(lines.encode() == data["SHA256SUMS"], "Internal file hash mismatch")
    return data


def index(data):
    names = {name[4:-5] for name in data if name.startswith("src/")}
    deps = {}
    labels = {}
    for row in data["modules.tsv"].decode().splitlines()[1:]:
        release, group, name, imports, checksum = row.split("\t")
        require(name in names and name not in deps, "Duplicate or missing module")
        src = data["src/" + name + ".lean"]
        require(sha(src) == checksum, "Wrong module hash " + name)
        read = re.findall(r"^(?:public )?import\s+([\w.]+)", src.decode(), flags=re.M)
        external = [s for s in read if s not in names]
        require(all(s.split(".")[0] in {"Lean", "Std", "Init", "Mathlib"} for s in external),
                "Missing import " + name)
        local = [s for s in read if s in names]
        require(",".join(local) == imports, "Import mismatch " + name)
        deps[name] = set(local)
        labels[name] = group
    require(names == deps.keys(), "Incomplete index")
    orders = {}
    for label in ("order", "core", "9250", "R"):
        order = data[label + ".txt"].decode().splitlines()
        seen = set()
        for name in order:
            require(name in names and name not in seen and deps[name] <= seen, "Bad order " + name)
            seen.add(name)
        if label == "order":
            require(seen == names, "Incomplete order")
        if label in ("R", "9250"):
            targets = {n for n in names if labels[n] == label}
            require(closure(targets, deps) == seen, "Branch mismatch " + label)
        orders[label] = order
    require(set(orders["R"]) | set(orders["9250"]) == names, "Unrelated file in bundle")
    return deps, orders


def closure(targets, deps):
    result = set()
    todo = list(targets)
    while todo:
        name = todo.pop()
        require(name in deps, "Unknown target " + name)
        if name not in result:
            result.add(name)
            todo.extend(deps[name])
    return result


def export(data, dest, env_only):
    path = Path(dest)
    require(not path.exists() and not path.is_symlink(), "Choose a new directory")
    path.mkdir(mode=0o700)
    for name, blob in data.items():
        if env_only and not name.startswith("env/"):
            continue
        out = path / (name[4:] if env_only else name)
        out.parent.mkdir(mode=0o700, exist_ok=True)
        with out.open("xb") as f:
            f.write(blob)


def build(data, order, replay):
    import resource
    require(os.getenv("LEAN_PATH"), "Run under lake env in the pinned project")
    version = subprocess.check_output(["lean", "--version"], text=True)
    require(re.search(r"version 4\.36\.0\b", version), "Lean 4.36.0 required")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 67108864:
        new = 67108864 if hard == resource.RLIM_INFINITY else min(67108864, hard)
        resource.setrlimit(resource.RLIMIT_STACK, (new, hard))
    with tempfile.TemporaryDirectory(prefix="tm18-history-") as tmp:
        work = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + os.environ["LEAN_PATH"],
                   LEAN_NUM_THREADS="1")
        for n in order:
            (work / (n + ".lean")).write_bytes(data["src/" + n + ".lean"])
        for n in order:
            print("Checking", n, flush=True)
            args = ["lean", "-j1", "--root=" + str(work), "-o", str(work / (n + ".olean")),
                    str(work / (n + ".lean"))]
            result = subprocess.run(args, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            print(result.stdout, end="", flush=True)
            require(result.returncode == 0 and not re.search(
                r"sorryAx|native_decide|ofReduceBool|error:|warning: declaration uses", result.stdout),
                "Lean check failed " + n)
        if replay:
            for n in order:
                result = subprocess.run(["leanchecker", "--verbose", n], env=env,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                print(result.stdout, end="", flush=True)
                require(result.returncode == 0 and "replaying " + n in result.stdout.splitlines(),
                        "Kernel replay failed " + n)
    print("Checked", len(order), "modules")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--project", help="create a new pinned Lake project")
    action.add_argument("--extract", help="write inspected contents into a new directory")
    action.add_argument("--build", action="store_true", help="compile selected modules in a fresh directory")
    action.add_argument("--list", action="store_true", help="list selected modules in dependency order")
    select = parser.add_mutually_exclusive_group()
    select.add_argument("--target", nargs="+", help="module names, including their dependencies")
    select.add_argument("--group", choices=["9250", "R", "core", "all"], default="all")
    parser.add_argument("--replay", action="store_true", help="also run leanchecker after --build")
    args = parser.parse_args()
    require(not args.replay or args.build, "Use --replay with --build")
    data = read_bundle()
    deps, orders = index(data)
    order = orders["order" if args.group == "all" else args.group]
    if args.target:
        wanted = closure(args.target, deps)
        order = [n for n in order if n in wanted]
    if args.list:
        print("\n".join(order))
        return
    print("Integrity and dependencies OK.", len(deps), "modules.", len(order), "selected.")
    if args.project or args.extract:
        export(data, args.project or args.extract, bool(args.project))
    if args.build:
        build(data, order, args.replay)


if __name__ == "__main__":
    main()
