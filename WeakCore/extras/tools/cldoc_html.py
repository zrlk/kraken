"""cldoc_html: the web page of a cldoc document (tools/cldoc.py --html).

Two halves.

1. `frag_html`: one generated fragment (the LaTeX that Lean writes for a
   snippet: the printer's mathematics, `\\cltip` tooltips, the result lines)
   as HTML.  The vocabulary is closed: anything this module has no HTML form
   for raises `Gap`, which cldoc reports as an error (also under --check), so
   a new printer construct can never be dropped silently.  Every tooltip
   becomes `<span class="tip" data-tip="...">`; tools/cldoc.css shows it on
   hover.  Nothing is judged here: the types, kinds and verdicts are Lean's.

2. `page`: the whole document.  Each snippet is replaced by a marker, pandoc
   converts the author's LaTeX (prose, sections, lists, tables, mathematics
   as MathML), and each marker is replaced by its snippet's HTML.  pandoc is
   an external program (`find_pandoc`); only --html needs it.  The page uses
   our own template, tools/cldoc-template.html.

Standard library only.
"""

import html
import os
import re
import shutil
import subprocess
import urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
TEMPLATE = os.path.join(HERE, "cldoc-template.html")
CSS = os.path.join(HERE, "cldoc.css")
MIN_PANDOC = (2, 19, 2)


class Gap(Exception):
    """A fragment uses a command or environment with no HTML form here."""

    def __init__(self, name):
        super().__init__(name)
        self.name = name


# -- fragments -----------------------------------------------------------------

# Ordinary symbols (math or text).
SYM = {
    "alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "epsilon": "ε", "zeta": "ζ",
    "eta": "η", "theta": "θ", "iota": "ι", "kappa": "κ", "lambda": "λ", "mu": "μ",
    "nu": "ν", "pi": "π", "rho": "ρ", "sigma": "σ", "tau": "τ", "phi": "φ", "psi": "ψ",
    "omega": "ω", "ell": "ℓ", "exists": "∃", "forall": "∀", "top": "⊤", "bot": "⊥",
    "langle": "⟨", "rangle": "⟩", "ldots": "…", "dots": "…", "bullet": "•", "star": "⋆",
    "checkmark": "✓", "infty": "∞", "emptyset": "∅", "neg": "¬", "lbrace": "{", "rbrace": "}",
    "textbackslash": "\\", "textasciicircum": "^", "textasciitilde": "~",
}
# Binary operators and relations: spaced in mathematics.
BIN = {"times": "×", "cdot": "·", "wedge": "∧", "vee": "∨", "land": "∧", "lor": "∨",
       "circ": "∘", "cup": "∪", "cap": "∩"}
REL = {"to": "→", "rightarrow": "→", "leftarrow": "←", "Rightarrow": "⇒", "Downarrow": "⇓",
       "mapsto": "↦", "le": "≤", "leq": "≤", "ge": "≥", "geq": "≥", "ne": "≠", "neq": "≠",
       "mid": "∣", "in": "∈", "subseteq": "⊆"}
BIN_CH = {"+": "+", "-": "−", "*": "∗"}
REL_CH = {"=": "=", "<": "<", ">": ">", ":": ":"}
# Spacing and layout commands (no arguments).
SPACE = {",": "\u2009", ";": "\u2005", ":": "\u2005", "!": "", " ": " ", "quad": "\u2003",
         "qquad": "\u2003\u2003"}
LAYOUT = {"par", "noindent", "small", "footnotesize", "normalsize", "smallskip", "medskip",
          "relax", "allowbreak", "hline", "toprule", "midrule", "bottomrule", "displaystyle",
          "left", "right"}
ESC = {"{": "{", "}": "}", "_": "_", "%": "%", "&": "&", "#": "#", "$": "$"}
# One-argument wrappers: (open, close, mode of the argument, letters italic?).
WRAP = {
    "kw": ("<b>", "</b>", "math", False), "mathbf": ("<b>", "</b>", "math", False),
    "op": ('<code class="op">', "</code>", "math", False),
    "mathtt": ('<code class="op">', "</code>", "math", False),
    "ty": ('<span class="ty">', "</span>", "math", False),
    "fn": ('<span class="ty">', "</span>", "math", False),
    "mathsf": ('<span class="ty">', "</span>", "math", False),
    "md": ("<i>", "</i>", "math", False), "var": ("<i>", "</i>", "math", False),
    "mathit": ("<i>", "</i>", "math", False), "mathrm": ("", "", "math", False),
    "ensuremath": ("", "", "math", True), "text": ("", "", "text", False),
    "mbox": ("", "", "text", False), "textrm": ("", "", "text", False),
    "textit": ("<i>", "</i>", "text", False), "emph": ("<em>", "</em>", "text", False),
    "textbf": ("<b>", "</b>", "text", False), "texttt": ("<code>", "</code>", "text", False),
    "textsf": ('<span class="ty">', "</span>", "text", False),
    "clnotip": ("", "", None, None),
}
LINES = {"clsigline": "signature", "clkindline": "kind", "cltypeline": "type", "clrunline": "run"}


def _group(s, i):
    """s[i] == '{': (content, index after the matching '}')."""
    depth, j = 0, i
    while j < len(s):
        c = s[j]
        if c == "\\":
            j += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1
    raise Gap("{ (unbalanced)")


def _arg(s, i):
    """The next macro argument at or after i (spaces skipped): a group or one token."""
    while i < len(s) and s[i] in " \n":
        i += 1
    if i >= len(s):
        raise Gap("argument (missing)")
    if s[i] == "{":
        return _group(s, i)
    if s[i] == "\\":
        m = re.match(r"\\([A-Za-z]+|.)", s[i:])
        return m.group(0), i + m.end()
    return s[i], i + 1


def _env_end(s, i, env):
    """i is just after \\begin{env}: (body, index after the matching \\end{env})."""
    b, e = "\\begin{" + env + "}", "\\end{" + env + "}"
    depth, j = 1, i
    while True:
        nb, ne = s.find(b, j), s.find(e, j)
        if ne < 0:
            raise Gap("begin{" + env + "} (no end)")
        if 0 <= nb < ne:
            depth, j = depth + 1, nb + len(b)
            continue
        depth -= 1
        if depth == 0:
            return s[i:ne], ne + len(e)
        j = ne + len(e)


def _split_top(s, sep):
    """Split on sep ("\\\\" or "&") outside braces and nested environments."""
    out, cur, depth, env, i = [], [], 0, 0, 0
    while i < len(s):
        if s.startswith("\\begin{", i):
            env += 1
        elif s.startswith("\\end{", i):
            env -= 1
        if depth == 0 and env == 0 and s.startswith(sep, i) and not (
                sep == "&" and i > 0 and s[i - 1] == "\\"):
            out.append("".join(cur))
            cur = []
            i += len(sep)
            if sep == "\\\\" and i < len(s) and s[i] == "[":  # \\[2pt]
                i = s.index("]", i) + 1
            continue
        c = s[i]
        if c == "\\" and i + 1 < len(s):
            cur.append(s[i:i + 2])
            i += 2
            continue
        depth += (c == "{") - (c == "}")
        cur.append(c)
        i += 1
    out.append("".join(cur))
    return out


def tip_text(enc):
    """The text of a tooltip, as CoreUtils.tipEnc encoded it."""
    return urllib.parse.unquote(enc.replace("\\%", "%"))


class _Conv:
    def __init__(self):
        self.out = []

    def emit(self, s):
        self.out.append(s)

    def last_char(self):
        for piece in reversed(self.out):
            t = re.sub(r"<[^>]*>", "", piece)
            if t:
                return t[-1]
        return ""

    def op(self, sym, rel):
        """A binary operator or relation in mathematics; unary after an opening."""
        prev = self.last_char()
        if prev in ("", "(", "[", "{", ",", "⟨", "\u2009", "\u2005", " ") or prev in "×·∧∨→≤≥=<>:∣↦⇒−+":
            self.emit(html.escape(sym))
        else:
            sp = "\u2005" if rel else "\u2009"
            self.emit(sp + html.escape(sym) + sp)

    def table(self, body, mode):
        if body.startswith("{"):  # column specification
            _, k = _group(body, 0)
            body = body[k:]
        rows = [r for r in _split_top(body, "\\\\") if r.strip() and
                re.sub(r"\\(hline|toprule|midrule|bottomrule)", "", r).strip()]
        self.emit('<table class="cltab">')
        for r in rows:
            r = re.sub(r"\\(hline|toprule|midrule|bottomrule)", "", r)
            self.emit("<tr>")
            for c in _split_top(r, "&"):
                self.emit("<td>")
                self.run(c.strip(), mode, True)
                self.emit("</td>")
            self.emit("</tr>")
        self.emit("</table>")

    def env(self, name, body, mode):
        if name == "clsrc" or name == "alltt":
            self.emit('<pre class="cl">')
            self.run(body.strip("\n"), "pre", False)
            self.emit("</pre>")
        elif name == "clcode":
            self.emit('<div class="clcode">')
            self.run(body, "text", False)
            self.emit("</div>")
        elif name == "clthreads":
            a, k = _arg(body, 0)
            b, k = _arg(body, k)
            self.emit('<div class="clline">machine, after setup ')
            self.run(a, "math", True)
            self.emit(" (")
            self.run(b, "text", False)
            self.emit('):</div><table class="clthreads">')
            self.run(body[k:], "text", False)
            self.emit("</table>")
        elif name in ("array", "tabular"):
            self.table(body, "math" if name == "array" else mode)
        else:
            raise Gap("begin{" + name + "}")

    def run(self, s, mode, ital):
        """Convert s in mode text | pre | math; ital: bare letters italic (math)."""
        i, n = 0, len(s)
        while i < n:
            c = s[i]
            if c == "\\":
                m = re.match(r"\\([A-Za-z]+\*?|.|$)", s[i:])
                name = m.group(1)
                i += m.end()
                if name.isalpha() or name.endswith("*"):
                    if mode != "pre":
                        while i < n and s[i] in " \n":
                            i += 1
                i = self.command(name, s, i, mode, ital)
            elif c == "{":
                body, i = _group(s, i)
                if mode == "math" and len(body.strip()) == 1 and body.strip() in "+-*=<>:":
                    self.emit(html.escape(body.strip()))  # {:} is an ordinary symbol
                else:
                    self.run(body, mode, ital)
            elif c == "}":
                raise Gap("} (unbalanced)")
            elif c == "$":
                j = i + 1
                while j < n and not (s[j] == "$" and s[j - 1] != "\\"):
                    j += 1
                self.run(s[i + 1:j], "math", True)
                i = j + 1
            elif c == "~" and mode != "pre":
                self.emit("\u00a0")
                i += 1
            elif c == "%" and mode != "pre":
                j = s.find("\n", i)
                i = n if j < 0 else j + 1
            elif mode == "math":
                i = self.math_char(s, i, ital)
            else:
                self.emit(html.escape(c))
                i += 1

    def math_char(self, s, i, ital):
        c = s[i]
        if c in " \n\t":
            return i + 1
        if c in "^_":
            tag = "sup" if c == "^" else "sub"
            body, j = _arg(s, i + 1)
            self.emit(f"<{tag}>")
            self.run(body, "math", ital)
            self.emit(f"</{tag}>")
            return j
        if c in BIN_CH:
            self.op(BIN_CH[c], False)
            return i + 1
        if c in REL_CH:
            self.op(REL_CH[c], True)
            return i + 1
        if c == "'":
            self.emit("′")
            return i + 1
        if c in ",;":  # punctuation: a thin space after, as in TeX
            self.emit(c + "\u2009")
            return i + 1
        if c.isalpha():
            j = i
            while j < len(s) and s[j].isalpha():
                j += 1
            w = html.escape(s[i:j])
            self.emit(f"<i>{w}</i>" if ital else w)
            return j
        self.emit(html.escape(c))
        return i + 1

    def command(self, name, s, i, mode, ital):
        if name in ESC:
            self.emit(html.escape(ESC[name]))
        elif name in ("[", "("):  # display / inline mathematics
            close = "\\]" if name == "[" else "\\)"
            j = s.find(close, i)
            if j < 0:
                raise Gap(name + " (no " + close + ")")
            tag = "div" if name == "[" else "span"
            self.emit(f'<{tag} class="clmath">')
            self.run(s[i:j], "math", True)
            self.emit(f"</{tag}>")
            i = j + 2
        elif name == "\\":
            if i < len(s) and s[i] == "[":
                i = s.index("]", i) + 1
            self.emit("\n" if mode == "pre" else "<br>")
        elif name == "cltip":
            body, i = _arg(s, i)
            tip, i = _arg(s, i)
            self.emit('<span class="tip" data-tip="' + html.escape(tip_text(tip), quote=True) + '">')
            self.run(body, mode, ital)
            self.emit("</span>")
        elif name in WRAP:
            a, b, m, it = WRAP[name]
            body, i = _arg(s, i)
            m2 = mode if m is None or (m == "math" and mode == "pre") else m
            self.emit(a)
            self.run(body, m2, ital if it is None else it)
            self.emit(b)
        elif name in LINES:
            body, i = _arg(s, i)
            self.emit(f'<div class="clline">{LINES[name]}: ')
            self.run(body, "text", False)
            self.emit("</div>")
        elif name == "claccepted":
            self.emit('<div class="clline ok">✓ accepted by the checker</div>')
        elif name == "clrefused":
            body, i = _arg(s, i)
            self.emit('<div class="clline bad">× refused by the checker: <i>')
            self.run(body, "text", False)
            self.emit("</i></div>")
        elif name == "clrobustline":
            body, i = _arg(s, i)
            self.emit('<div class="clline"><i>')
            self.run(body, "text", False)
            self.emit("</i></div>")
        elif name == "clthread":
            a, i = _arg(s, i)
            b, i = _arg(s, i)
            self.emit("<tr><td>")
            self.run(a, "text", False)
            self.emit("</td><td>")
            self.run(b, "text", False)
            self.emit("</td></tr>")
        elif name == "mathbin":
            body, i = _arg(s, i)
            inner = _Conv()
            inner.run(body, "math", False)
            self.op(re.sub(r"<[^>]*>", "", "".join(inner.out)), False)
        elif name == "dot":
            body, i = _arg(s, i)
            self.run(body, mode, ital)
            self.emit("\u0307")
        elif name == "textcolor":
            _, i = _arg(s, i)
            body, i = _arg(s, i)
            self.run(body, mode, ital)
        elif name in ("hspace", "hspace*", "vspace", "vspace*"):
            _, i = _arg(s, i)
        elif name == "begin":
            env, i = _group(s, i)
            body, i = _env_end(s, i, env)
            self.env(env, body, mode)
        elif name in BIN:
            if mode == "math":
                self.op(BIN[name], False)
            else:
                self.emit(BIN[name])
        elif name in REL:
            if mode == "math":
                self.op(REL[name], True)
            else:
                self.emit(REL[name])
        elif name in SYM:
            self.emit(html.escape(SYM[name]))
        elif name in SPACE:
            self.emit(SPACE[name])
        elif name in LAYOUT:
            pass
        elif name == "":
            raise Gap("(end of fragment)")
        else:
            raise Gap(name)
        return i


def frag_html(tex):
    """The HTML of one generated fragment; raises Gap."""
    c = _Conv()
    c.run(tex, "text", False)
    return "".join(c.out).strip()


def tips_tex(tex):
    return tex.count("\\cltip{")


def tips_html(h):
    return h.count('data-tip="')


# -- pandoc --------------------------------------------------------------------

def pandoc_version(path):
    """(version tuple, version text) of the pandoc at path, or None."""
    try:
        p = subprocess.run([path, "--version"], capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        return None
    m = re.match(r"pandoc(?:\.exe)? (\d+(?:\.\d+)*)", p.stdout)
    if p.returncode != 0 or not m:
        return None
    return tuple(int(x) for x in m.group(1).split(".")), m.group(1)


def find_pandoc(explicit=None):
    """(path, version text, ok): the first pandoc of --pandoc / $WM_PANDOC, then PATH.  path is
    None if there is none; ok is False if the one found is older than MIN_PANDOC."""
    cands = []
    given = explicit or os.environ.get("WM_PANDOC")
    if given:
        cands.append(given)
    else:
        w = shutil.which("pandoc")
        if w:
            cands.append(w)
    for c in cands:
        v = pandoc_version(c)
        if v:
            return c, v[1], v[0] >= MIN_PANDOC
    return None, None, False


# Our macros for pandoc's macro expansion: cldoc's prose macros (as in
# CoreUtils.latexMacros, but safe in text mode) and the snippet marker.
PANDOC_MACROS = "".join(r"\newcommand{\%s}[1]{\ensuremath{\%s{#1}}}" % kv for kv in (
    ("kw", "mathbf"), ("op", "mathtt"), ("ty", "mathsf"), ("md", "mathit"),
    ("fn", "mathsf"), ("var", "mathit"))) + r"\newcommand{\clmark}[1]{\ensuremath{\text{#1}}}" + "\n"

MARK = "CLFRAG%05dX"
MARK_RE = r"CLFRAG\d{5}X"


def _display_blocks(body, blocks):
    """Display mathematics that holds nothing but snippet markers (\\[ \\clty{..} \\],
    an align* of them; final punctuation allowed) becomes block markers."""
    def repl(m):
        keys = re.findall(MARK_RE, m.group(0))
        rest = re.sub(r"\\clmark\{" + MARK_RE + r"\}|\\\\|&|\s|\\begin\{\w+\*?\}|\\end\{\w+\*?\}"
                      r"|\\\[|\\\]|\$\$", "", m.group(0))
        if not keys or rest not in ("", ".", ",", ";"):
            return m.group(0)
        for k in keys:
            blocks[k] = rest if k == keys[-1] else ""
        return "".join(f"\n\n{k}\n\n" for k in keys)
    return re.sub(r"\\begin\{(align\*?|equation\*?|gather\*?)\}.*?\\end\{\1\}|\\\[.*?\\\]|\$\$.*?\$\$",
                  repl, body, flags=re.S)


def page(pieces, frag_htmls, pandoc, toc=False, title_hint=None):
    """The web page.  pieces: the document as cldoc splits it (literal LaTeX
    strings and ("item", id)); frag_htmls: id -> (HTML, is_block).
    Returns (page, pandoc warnings, ids of snippets missing from the page)."""
    keys, out, blocks = {}, [], {}
    for p in pieces:
        if isinstance(p, tuple):
            iid = p[1]
            k = MARK % len(keys)
            keys[k] = iid
            if frag_htmls[iid][1]:
                blocks[k] = ""
                out.append(f"\n\n{k}\n\n")
            else:
                out.append(r"\clmark{" + k + "}")
        else:
            out.append(re.sub(r"^%!cl.*\n?", "", p, flags=re.M))
    body = _display_blocks("".join(out), blocks)
    k = body.find("\\begin{document}")
    body = body[:k] + PANDOC_MACROS + body[k:] if k >= 0 else PANDOC_MACROS + body
    if "\\tableofcontents" in body:  # the document asks for one, as in the PDF
        toc = True
    args = [pandoc, "-f", "latex", "-t", "html5", "--standalone", "--mathml",
            "--template=" + TEMPLATE, "--shift-heading-level-by=1"]
    if toc:
        args.append("--toc")
    if not re.search(r"\\title\s*\{", body):
        args += ["--metadata", "pagetitle=" + (title_hint or "cldoc")]
    p = subprocess.run(args, input=body, capture_output=True, text=True)
    warnings = [l[len("[WARNING] "):] for l in p.stderr.splitlines() if l.startswith("[WARNING] ")]
    if p.returncode != 0 and not warnings:
        warnings = [l for l in p.stderr.splitlines() if l.strip()][:1] or [f"exit {p.returncode}"]
    out_html = p.stdout

    placed = set()

    def snippet(k, tag):
        placed.add(k)
        h = frag_htmls[keys[k]][0] + html.escape(blocks.get(k, ""))
        cls = "clblock" if tag == "div" else "clinline"
        return f'<{tag} class="{cls}">{h}</{tag}>'

    def math(m):
        t = re.sub(r"<annotation\b.*?</annotation>", "", m.group(0), flags=re.S)
        ks = re.findall(MARK_RE, t)
        if not ks:
            return m.group(0)
        tag = "div" if 'display="block"' in m.group(1) else "span"
        inner = re.sub(r"</?(semantics|mrow|math)\b[^>]*>", "", t)
        if len(ks) == 1 and re.fullmatch(r"\s*<mtext\b[^>]*>" + ks[0] + r"</mtext>\s*", inner):
            return snippet(ks[0], tag)
        # inside a larger formula: HTML in <mtext> (an HTML integration point)
        return re.sub(r"<mtext\b[^>]*>(" + MARK_RE + r")</mtext>",
                      lambda mm: "<mtext>" + snippet(mm.group(1), "span") + "</mtext>", t)
    out_html = re.sub(r"<math\b([^>]*)>.*?</math>", math, out_html, flags=re.S)
    out_html = re.sub(r"<p>\s*(" + MARK_RE + r")\s*</p>", lambda m: snippet(m.group(1), "div"), out_html)
    # A snippet is missing if its marker was dropped by pandoc or left unreplaced.
    missing = [keys[k] for k in keys if k not in placed or k in out_html]
    return out_html, warnings, missing
