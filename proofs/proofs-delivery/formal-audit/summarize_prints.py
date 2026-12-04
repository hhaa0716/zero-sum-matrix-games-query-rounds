"""Collect the archive's own #print axioms statements from a new, strict build."""
import argparse
import json
from pathlib import Path
import re


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rebuilt = json.loads((args.build / "rebuild.json").read_bytes())["modules"]
    allow = {"propext", "Classical.choice", "Quot.sound"}
    result = {}
    pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    for module in sorted(rebuilt):
        log = (args.build / "logs" / (module + ".log")).read_text(encoding="utf8")
        for match in pattern.finditer(log):
            name, axioms = match.groups()
            deps = sorted(s.strip() for s in (axioms or "").split(",") if s.strip())
            if not set(deps) <= allow:
                raise ValueError(f"nonstandard axiom for {name}: {deps}")
            item = result.setdefault(name, {"axioms": deps, "printed_in": []})
            if item["axioms"] != deps:
                raise ValueError(f"inconsistent axiom sets for {name}")
            if module not in item["printed_in"]:
                item["printed_in"].append(module)
    if not result:
        raise ValueError("no #print axioms output found")
    args.output.write_text(json.dumps({"scope": "all declarations printed by the historical sources",
                                      "count": len(result), "declarations": result},
                                     ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    print(f"{len(result)} distinct declarations appearing in compiler axiom prints.")


if __name__ == "__main__":
    main()
