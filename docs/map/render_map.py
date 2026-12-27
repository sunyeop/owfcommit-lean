"""Build the offline Korean cross-reference from a checked Markdown map.

Run PaperReferences.lean and PaperRanges.lean from lean/ first.
Rendering requires Python 3.11+, markdown-it-py 4 and beautifulsoup4.
KaTeX 0.16.25 is used at build time via node, without external scripts
or web fonts in the result. The default package directory is
lean/.lake/map-html/node_modules/katex.
"""
from __future__ import annotations

import argparse
import hashlib
import html
import json
import re
import subprocess
from pathlib import Path

from bs4 import BeautifulSoup
from markdown_it import MarkdownIt

from map_routes import attach

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parent
PROJECT = VERIFY.parent
MARKDOWN = VERIFY / "ProofMap.ko.md"
KATEX = PROJECT / "lean/.lake/map-html/node_modules/katex"
ASSETS = HERE / "assets"
FORMULA = re.compile(r"\$\$[^$]+\$\$|\$[^$\n]+\$")
NUMBER = re.compile(r"L(\d+)(?:-L(\d+))?")
KATEX_JS = """
const katex = require(process.argv[1]);
if (katex.version !== "0.16.25") throw Error("Expected KaTeX 0.16.25");
const list = JSON.parse(require("fs").readFileSync(0, "utf8"));
const result = list.map(([tex, displayMode]) => katex.renderToString(tex, {
  output: "mathml", strict: "error", throwOnError: true, trust: false, displayMode
}));
process.stdout.write(JSON.stringify(result));
"""


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8-sig")


def convert_math(items: list, katex: Path) -> list[str]:
    run = subprocess.run(
        ["node", "-e", KATEX_JS, str(katex.resolve())],
        input=json.dumps(items), capture_output=True, encoding="utf-8",
    )
    if run.returncode:
        raise ValueError(run.stderr)
    return json.loads(run.stdout)


def prepare(text: str) -> tuple[BeautifulSoup, list]:
    math = []

    def store(match: re.Match) -> str:
        raw = match.group(0)
        block = raw.startswith("$$")
        math.append((raw.strip("$").strip(), block))
        return f"ZZFORMULA{len(math)}ZZ"

    stripped = FORMULA.sub(store, text)
    if "$" in stripped:
        raise ValueError("unpaired math delimiter")
    md = MarkdownIt("commonmark", {"html": True}).enable("table")
    body = BeautifulSoup(md.render(stripped), "html.parser")
    for anchor in body.select("a[id]"):
        wrapper = anchor.parent
        title = anchor.find_next(["h2", "h3"])
        title["id"] = anchor["id"]
        anchor.decompose()
        if wrapper.name == "p" and not wrapper.get_text(strip=True):
            wrapper.decompose()
    body.h1["id"] = "overview"
    body.h2["id"] = "main-theorems"
    for i, title in enumerate(body.select("h2,h3"), 1):
        if not title.get("id"):
            title["id"] = f"section-{i}"
    if body.table is not None:
        body.table["class"] = "overview-table"
    for table in body.select("table"):
        box = body.new_tag("div", attrs={"class": "table-box", "tabindex": "0"})
        table.wrap(box)
    for pre in body.select("pre"):
        pre["tabindex"] = "0"
    return body, math


def menu(body: BeautifulSoup) -> str:
    labels = {
        "overview": "대응표 읽는 법", "main-theorems": "주정리에서 출발",
        "map-1": "일방향성과 충돌 저항성", "map-2": "두 단계 트리와 구성",
        "map-3": "트리의 통계 분석", "map-4": "추출과 결합성", "map-5": "기록과 복구",
        "map-6": "XOR 공유와 비트 정리", "map-7": "NP 논증과 영지식",
        "map-8": "문자열과 공개 길이", "map-9": "균일 양자 회로",
        "map-ports": "유한 제어와 회로의 모사", "map-fixed": "대화 전 게이트 목록",
        "map-open": "측정 결과 판독", "map-trace": "실제 증명 경로",
    }
    entries = []
    for key, label in labels.items():
        if body.find(id=key) is None:
            raise ValueError(f"missing section {key}")
        n = key[4:] if re.fullmatch("map-[0-9]", key) else ""
        number = f"{int(n):02}" if n else ""
        entries.append(f'<a href="#{key}"><span>{number}</span>{label}</a>')
    return "\n".join(entries)


def collect(body: BeautifulSoup, loader) -> tuple[dict, list]:
    files = {}
    refs = []
    groups = {}
    for anchor in body.select("a[href]"):
        target = anchor["href"]
        name, _, fragment = target.partition("#")
        if not name:
            if body.find(id=fragment) is None:
                raise ValueError(f"broken link {target}")
            continue
        if name.startswith("https://"):
            anchor["target"] = "_blank"
            anchor["rel"] = "noopener noreferrer"
            continue
        file = (VERIFY / name).resolve()
        if file.suffix == ".md":
            if not file.is_file() or not file.is_relative_to(PROJECT):
                raise ValueError(f"missing guide {name}")
            continue
        if file.suffix not in {".tex", ".lean", ".py"} or not file.is_relative_to(PROJECT):
            raise ValueError(f"unexpected file {file}")
        if name not in files:
            content = loader(file)
            files[name] = {
                "path": file.relative_to(PROJECT).as_posix(),
                "text": content,
                "type": {".tex": "paper", ".lean": "lean", ".py": "python"}[file.suffix],
            }
        entry = files[name]
        size = len(entry["text"].splitlines())
        start, end = 1, size
        if fragment:
            match = NUMBER.fullmatch(fragment)
            if match is None:
                raise ValueError(f"invalid reference {target}")
            start, end = map(int, [match[1], match[2] or match[1]])
        if not 1 <= start <= end <= size:
            raise ValueError(f"out-of-range reference {target}")
        block = anchor.find_parent(["tr", "li", "p"]) or anchor
        group = groups.setdefault(id(block), len(groups))
        anchor["class"] = "source " + entry["type"]
        anchor["data-ref"] = str(len(refs))
        anchor["title"] = entry["path"] + (f" · {start}–{end}" if fragment else "")
        anchor["aria-haspopup"] = "dialog"
        refs.append({"file": name, "from": start, "to": end, "group": group, "all": not fragment})
    return files, refs


def encode(obj) -> str:
    data = json.dumps(obj, ensure_ascii=False, separators=(",", ":"))
    return data.replace("<", r"\u003c").replace(">", r"\u003e").replace("&", r"\u0026")


def render(text: str, katex: Path, loader=read, lean=PROJECT / "lean") -> str:
    body, math = prepare(text)
    files, refs = collect(body, loader)
    downloads = {MARKDOWN.name: text}
    for link in body.select('a[href$=".md"]'):
        name = link["href"]
        if not name.startswith("https://"):
            downloads[name] = loader((VERIFY / name).resolve())
    trail = attach(files, refs, lean)
    formulas = convert_math(math, katex)

    def math_tag(match: re.Match) -> str:
        i = int(match[1]) - 1
        kind = "block-equation" if math[i][1] else "equation"
        return f'<span class="{kind}">{formulas[i]}</span>'

    article = re.sub(r"ZZFORMULA(\d+)ZZ", math_tag, str(body))
    if article.count("<math ") != len(math):
        raise ValueError("missing MathML output")
    fields = {
        "STYLE": read(ASSETS / "style.css"), "SCRIPT": read(ASSETS / "reader.js"),
        "TITLE": html.escape(body.h1.get_text()), "NAV": menu(body), "BODY": article,
        "DATA": encode({"files": files, "refs": refs, "trail": trail, "downloads": downloads}),
        "FILES": str(len(files)), "LINKS": str(len(refs)),
        "SOURCE": MARKDOWN.name, "DIGEST": hashlib.sha256(text.encode()).hexdigest(),
    }
    return re.sub(r"@@([A-Z]+)@@", lambda m: fields[m[1]], read(ASSETS / "reader.html"))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--katex", type=Path, default=KATEX)
    parser.add_argument("--output", type=Path, default=MARKDOWN.with_suffix(".html"))
    args = parser.parse_args()
    if args.output.suffix != ".html":
        raise ValueError("expected .html for the output")
    page = render(read(MARKDOWN), args.katex)
    args.output.write_text(page, encoding="utf-8", newline="\n")
    print(f"Saved {args.output} ({len(page.encode())} bytes, {page.count('<math ')} formulas)")


if __name__ == "__main__":
    main()
