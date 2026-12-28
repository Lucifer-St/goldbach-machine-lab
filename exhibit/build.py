"""Build a file:// compatible, dependency-free interactive exhibit."""

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def build():
    s = (HERE / "shell.html").read_text(encoding="utf8")
    data = {
        key: json.loads((ROOT / "data" / (key + ".json")).read_bytes())
        for key in ["machines", "warm"]
    }
    payload = json.dumps(data, separators=(",", ":")).replace("<", r"\u003c")
    s = s.replace("/* DATA */", payload)
    for key, src in (
        ("STYLE", "style.css"),
        ("ENGINE", "engine.js"),
        ("APP", "app.js"),
    ):
        s = s.replace(
            "/* " + key + " */", (HERE / src).read_text(encoding="utf8").strip()
        )
    return s


if __name__ == "__main__":
    (ROOT / "index.html").write_text(build(), encoding="utf8", newline="\n")
