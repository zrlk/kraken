#!/usr/bin/env python3
"""cldoc: checked CoreLang documents.

Reads a LaTeX file with CoreLang snippets, has Lean typeset, check and run
every snippet, and writes the LaTeX with the results spliced in (and,
optionally, a PDF).  A snippet that fails to check, is refused for the wrong
reason, or runs to an unexpected result fails the build with `file.tex:LINE:`.

Snippets are either CoreLang source text (`syntax=cl`, read by the parser in
`Syntax.lean`) or Lean expressions that build CoreLang ASTs (`Decl`, `Prog`,
`Ty`, `Op`, `Expr`, `Proto`, `Kind`; the default, and the way to refer to
library definitions by name).  All the judging is done by the checker and
machine in the Lean development, through the helpers in `Doc.lean`; this
script only moves text around.

Markup
------
Header lines (anywhere, usually at the top):

    %!cl import SubWord Freeze        Lean modules to import besides Doc (library modules:
                                      --module-prefix applies to them too)
    %!cl open HashMap                 namespaces to open besides the defaults
    %!cl abbrevs [(pay, "\\ty{Pay}")] types printed by name (a Lean term : Abbrevs)
    %!cl syntax cl                    blocks and \\clty/\\clop/\\clexpr/\\clkind/\\cl are
                                      CoreLang source unless they say syntax=lean
    %!cl syntax u                     the same, in UnElab: blocks
                                      and inline snippets are UnElab source unless they say
                                      syntax=cl|lean
    %!cl type Pay = Int * Int         a type name for CoreLang source
    %!cl proto P = <2k!, 2k+1 ; 0->1, 1->0+1>   a protocol name
    %!cl family SeqLock seqLock       a one-argument type family (a Lean Ty → Ty)

Hidden Lean definitions (not typeset):

    \\begin{clsetup}
    def myRead : Decl := readD' (readBody true false true true)
    \\end{clsetup}

Blocks (the body is one Lean expression):

    \\begin{cl}[check=seqLib, sig]
    readD
    \\end{cl}

Options (comma separated; values in {braces} may contain commas):

    check / check=L        check against library L (a Lean Prog; default [])
    expect=reject:"msg"    must be refused, with a message containing msg
    reject="msg"           the same, leaving expect= free for run/threads
    lib=L                  the library for run/threads/type without checking
    sig                    a code block's signature
    kind                   a type's width, affinity, zeroability, sensitivity
    type                   the type the checker gives an Op; with
      ctx={[("x", τ), ...]}  the variables in scope, and
      idx={["r", ...]}       the index variables in scope (outermost first)
    run={f}{argTy}{args}   run f on the Nat list args, alone (program: the
                           snippet if it is a Decl/Prog, then L)
    threads={f}{argTy}{args}{thr}
                           run f as setup, then threads thr (a Lean list of
                           ("g", argTy, extraArgs)) exhaustively
    expect={...}           results of run (List Nat) or threads (per thread,
                           the set of results: List (List (List Nat)))
    promises=N, depth=N, targs={[τ, ...]}
    watch={[("name", label, offset), ...]}
                           (threads) also tabulate the distinct final states:
                           each thread's result and the last value at each
                           watched address (name is LaTeX math)
    final={[[n, ...], ...]} (threads, watch) the exact set of final states,
                           each as the threads' result words then the
                           watched values
    crash=i                (threads) thread i may stop at any point; a final
                           state where it did shows `-` for its result and
                           contributes no result words to final=
    live=N                 (threads) also analyse the configuration graph for
                           fair livelocks (TermLive): classes closed under
                           thread steps; exactly N expected (0: no fair
                           livelock found); the verdict is typeset
    board={dev}{argTy}{args}
                           a device start (TermStartD.startD): run the start
                           checks (BoardOK's decidable fields; BoardArgOK is
                           not checked), then a bounded, promise-free search
                           (promises= is refused); show the distinct device
                           traces of the final states
    io=[n, ...]            (board) the device value set (default [0, 1])
    traces=N               (board) show at most N traces (default 8)
    ntraces=N              (board) exactly N distinct traces expected
    cert[=N]               (threads, promises=0, live=0) also produce a
                           liveness certificate (at most N configurations,
                           default 20000) and check it (TermLiveCert.check,
                           compiled evaluation); the accepted guarantees are
                           typeset below the verdict
    as=T                   ascribe the snippet a Lean type (for `.foo` terms)
    show=results           typeset the verdict and results, not the snippet
    show=no                check and run, but typeset nothing
    show=lowered           (syntax=u) typeset the core-language elaboration instead of
                           the UnElab source, in style=math (default) or text
    show=both              (syntax=u) the UnElab source, then the elaboration
    syntax=cl|u|lean       the snippet's language (default: lean, or %!cl syntax); u is
                           UnElab, read by USyntax and elaborated to the core language:
                           every option applies to the elaboration (same=L compares the
                           elaborated program; type= and as=Op need an operation whose
                           operands are atoms -- write a let; in reject="..." a
                           temporary «%k» matches any temporary).  A u block is
                           typeset as the author's text, with tooltips placed through
                           the parser's position table; a nested operand's tooltip
                           also says what it becomes (let «%k» = ...).  style= then
                           only chooses how show=lowered|both typeset the elaboration
    style=math|text|source typeset as mathematics (default), in the concrete
                           syntax as the printer writes it, or (syntax=cl) the
                           author's own text
    name=x                 (syntax=cl) also define the Lean constant x, for
                           later snippets (e.g. check={[x]})
    same=L                 the snippet must equal the Lean value L (no drift
                           between a written-out program and the library's)

Tooltips
--------
Every variable occurrence in a typeset code block carries its type, as the
checker has it at that point (`Scope`), and every type written in code its
kind.  This holds for style=math and style=source; for style=source the
author's identifiers are matched, in order, with the printer's occurrences, and
a snippet whose text and parsed program do not line up fails.  An UnElab
(syntax=u) block's text gets its tooltips through the parser's position table
(the elaboration reorders operands and adds temporaries, so in-order matching
cannot work): an identifier has the type the checker gives it at the core node
whose source span it is in; types written in a u block carry no kind tooltip;
an Op/Expr u snippet is typeset without tooltips.  An accepted
snippet with a variable the checker's context lacks fails too; a refused one
(reject=) may have such variables, and their tooltips say so.  Chrome's PDF
viewer shows a token's text in its status bar; the web page (--html) shows it as
a real tooltip.

A CoreLang snippet is a type, unless it starts with `def` (one code block, or
a program of several) or says as=Op / as=Expr.

Inline (math mode is added):

    \\clty{τ}  \\clop{op}  \\clexpr{e}  \\clsig{decl}  \\clname{decl}  \\clkind{τ}
    \\clrobust{P}  (a protocol's crash-robustness and ABA report, as a line)
    \\cl{x}    (any typesettable snippet)

Usage
-----
    cldoc.py [--check] [--pdf] [--html [--toc] [--pandoc PATH]] [--out DIR] [--build DIR]
             [--lean PATH] [--module-prefix NAME] FILE.tex
"""

import argparse
import os
import re
import shutil
import subprocess

import cldoc_html


def dynlib_args(args):
    """`--load-dynlib=...` for the build's native library, if there is one.

    `lean` interprets imported modules unless their compiled code is loaded; the
    machine runs in a document are 10-50x slower interpreted, so
    check-promises.sh compiles every module into <build>/libwm.so."""
    lib = args.dynlib
    if lib is None:
        lib = os.path.join(args.build, "libwm.so")
        if not os.path.exists(lib):
            return []
    elif lib == "none":
        return []
    return ["--load-dynlib=" + lib]
import sys

DEFAULT_OPENS = ["CoreLang", "CoreTerm", "TermRun", "TermSmoke", "CoreUtils"]

PREAMBLE = r"""
%% ---- cldoc ----
\usepackage{amsmath,amssymb}
\usepackage[dvipsnames]{xcolor}
% The formatter's macros, usable in text too (CoreUtils.latexMacros only provides them).
\providecommand{\kw}[1]{\ensuremath{\mathbf{#1}}}
\providecommand{\op}[1]{\ensuremath{\mathtt{#1}}}
\providecommand{\ty}[1]{\ensuremath{\mathsf{#1}}}
\providecommand{\md}[1]{\ensuremath{\mathit{#1}}}
\providecommand{\fn}[1]{\ensuremath{\mathsf{#1}}}
\providecommand{\var}[1]{\ensuremath{\mathit{#1}}}
\providecommand{\claccepted}{\par\noindent\hspace*{1.5em}{\small\textcolor{OliveGreen}{$\checkmark$~accepted by the checker}}\par}
\providecommand{\clrefused}[1]{\par\noindent\hspace*{1.5em}{\small\textcolor{BrickRed}{$\times$~refused by the checker:} \textit{#1}}\par}
\providecommand{\clsigline}[1]{\par\noindent\hspace*{1.5em}{\small signature:\ #1}\par}
\providecommand{\clkindline}[1]{\par\noindent\hspace*{1.5em}{\small kind:\ #1}\par}
\providecommand{\clrobustline}[1]{{\small\textit{#1}}}
\providecommand{\cltypeline}[1]{\par\noindent\hspace*{1.5em}{\small type:\ #1}\par}
\providecommand{\clrunline}[1]{\par\noindent\hspace*{1.5em}{\small run:\ #1}\par}
\providecommand{\clthread}[2]{\quad #1 & #2\\}
\ifdefined\clcode\else\newenvironment{clcode}{\par\smallskip\noindent\hspace*{1.5em}\small}{\par\smallskip}\fi
\usepackage{alltt}
\ifdefined\clsrc\else
\newenvironment{clsrc}{\begin{list}{}{\setlength{\leftmargin}{1.5em}\setlength{\topsep}{2pt}}\item[]\small\begin{alltt}}{\end{alltt}\end{list}}
\fi
\ifdefined\clthreads\else
\newenvironment{clthreads}[2]{\par\noindent{\small machine, after setup $#1$ (#2):}\par\noindent\begin{tabular}{ll}}{\end{tabular}\par\smallskip}
\fi
% Hover tooltips (CoreUtils.cltip): every variable in a code block carries its
% type, every type written in code its kind.  A token is a link whose target
% ends in `#text`: Chrome's PDF viewer shows it in the status bar.  The web
% page (cldoc.py --html, tools/cldoc_html.py) shows it as a tooltip.
\makeatletter\@ifpackageloaded{hyperref}{}{\usepackage[hidelinks]{hyperref}}\makeatother
\providecommand{\cltip}[2]{\href{https://cl.invalid/\##2}{#1}}
\providecommand{\clnotip}[1]{#1}
%% ---- end cldoc ----
"""

INLINE = {
    "clty": "(Doc.inline cldocStyle ({} : Ty))",
    "clop": "(Doc.inline cldocStyle ({} : Op))",
    "clexpr": "(Doc.inline cldocStyle ({} : Expr))",
    "clsig": "(Doc.inline cldocStyle ({} : Decl))",
    "clname": "(Doc.name ({}))",
    "clkind": "({{ tex := Doc.kindLine ({}) }} : Doc.Out)",
    "clrobust": "(Doc.robust ({}))",
    "cl": "(Doc.inline cldocStyle ({}))",
}
INLINE_CL = {
    "clty": "(Doc.parsed (Syntax.parseTy {} cldocEnv) (Doc.inline cldocStyle))",
    "clop": "(Doc.parsed (Syntax.parseOp {} cldocEnv) (Doc.inline cldocStyle))",
    "clexpr": "(Doc.parsed (Syntax.parseExpr {} cldocEnv) (Doc.inline cldocStyle))",
    "clkind": "(Doc.parsed (Syntax.parseTy {} cldocEnv) fun t => ({{ tex := Doc.kindLine t }} : Doc.Out))",
    "clrobust": "(Doc.parsed (Syntax.parseProto {} cldocEnv) Doc.robust)",
    "cl": "(Doc.parsed (Syntax.parseTy {} cldocEnv) (Doc.inline cldocStyle))",
}
# UnElab (syntax=u): types, kinds and protocols are the core language's; operations and terms are read by
# USyntax and elaborated (an operation with a nested operand is refused as an Op: write a let).
INLINE_U = {
    "clty": "(Doc.parsed (Syntax.parseTy {} cldocEnv) (Doc.inline cldocStyle))",
    "clop": "(Doc.parsed (USyntax.parseOpE {} cldocEnv) (Doc.inline cldocStyle))",
    "clexpr": "(Doc.parsed (USyntax.parseExprE {} cldocEnv) (Doc.inline cldocStyle))",
    "clkind": "(Doc.parsed (Syntax.parseTy {} cldocEnv) fun t => ({{ tex := Doc.kindLine t }} : Doc.Out))",
    "clrobust": "(Doc.parsed (Syntax.parseProto {} cldocEnv) Doc.robust)",
    "cl": "(Doc.parsed (Syntax.parseTy {} cldocEnv) (Doc.inline cldocStyle))",
}
INLINE_RE = re.compile(r"\\(" + "|".join(sorted(INLINE, key=len, reverse=True)) + r")\{")


class DocError(Exception):
    pass


def match_group(s, i, open_="{", close="}"):
    """s[i] == open_; return the index just past the matching close."""
    assert s[i] == open_
    depth = 0
    j = i
    in_str = False
    while j < len(s):
        c = s[j]
        if in_str:
            if c == "\\":
                j += 1
            elif c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c in "{[(":
            depth += 1
        elif c in "}])":
            depth -= 1
            if depth == 0:
                if c != close:
                    raise DocError(f"unbalanced '{c}'")
                return j + 1
        j += 1
    raise DocError(f"no closing '{close}'")


def split_top(s):
    """Split on commas outside brackets and strings."""
    parts, depth, cur, in_str, i = [], 0, [], False, 0
    while i < len(s):
        c = s[i]
        if in_str:
            cur.append(c)
            if c == "\\" and i + 1 < len(s):
                cur.append(s[i + 1])
                i += 1
            elif c == '"':
                in_str = False
        elif c == '"':
            in_str = True
            cur.append(c)
        elif c in "{[(":
            depth += 1
            cur.append(c)
        elif c in "}])":
            depth -= 1
            cur.append(c)
        elif c == "," and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(c)
        i += 1
    if "".join(cur).strip():
        parts.append("".join(cur))
    return [p.strip() for p in parts if p.strip()]


def groups(v):
    """'{a}{b}{c}' -> ['a', 'b', 'c']; anything else -> [v]."""
    v = v.strip()
    if not v.startswith("{"):
        return [v]
    out, i = [], 0
    while i < len(v):
        if v[i].isspace():
            i += 1
            continue
        if v[i] != "{":
            raise DocError(f"expected '{{' in option value {v!r}")
        j = match_group(v, i)
        out.append(v[i + 1 : j - 1].strip())
        i = j
    return out


def parse_opts(s):
    opts = {}
    for part in split_top(s):
        if "=" in part:
            k, v = part.split("=", 1)
            opts[k.strip()] = v.strip()
        else:
            opts[part] = None
    return opts


KNOWN = {"syntax", "style", "name", "same", "check", "expect", "reject", "sig", "kind", "type", "ctx", "idx", "run", "threads", "crash",
         "promises", "depth", "targs", "as", "show", "lib", "watch", "final", "live", "cert",
         "board", "io", "traces", "ntraces"}


def lean_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


class Doc:
    def __init__(self, path):
        self.path = path
        self.name = os.path.splitext(os.path.basename(path))[0]
        with open(path) as f:
            self.src = f.read()
        self.imports, self.opens, self.abbrevs = [], [], None
        self.syntax = "lean"
        self.envlines = []   # (tex line, CoreLang text) from %!cl type / proto
        self.families = []   # (name, Lean function)
        self.setup = []      # (tex line, lean text)
        self.items = []      # dict(id, line, kind, ...)
        self.pieces = []     # output: str or ("item", id)
        self.htmls = {}      # id -> (HTML, is a block) of each checked fragment

    # -- parsing ---------------------------------------------------------
    def lineno(self, pos):
        return self.src.count("\n", 0, pos) + 1

    def parse(self):
        s = self.src
        for m in re.finditer(r"^%!cl[ \t]+(\w+)[ \t]*(.*)$", s, re.M):
            key, val = m.group(1), m.group(2).strip()
            if key == "import":
                self.imports += val.split()
            elif key == "open":
                self.opens += val.split()
            elif key == "abbrevs":
                self.abbrevs = val
            elif key == "syntax":
                if val not in ("cl", "u", "lean"):
                    raise DocError(f"{self.path}:{self.lineno(m.start())}: %!cl syntax cl|u|lean")
                self.syntax = val
            elif key in ("type", "proto"):
                self.envlines.append((self.lineno(m.start()), key + " " + val))
            elif key == "family":
                parts = val.split(None, 1)
                if len(parts) != 2:
                    raise DocError(f"{self.path}:{self.lineno(m.start())}: %!cl family Name leanFunction")
                self.families.append((parts[0], parts[1]))
            else:
                raise DocError(f"{self.path}:{self.lineno(m.start())}: unknown header '%!cl {key}'")
        pos, out = 0, []
        env_re = re.compile(r"\\begin\{(cl|clsetup)\}")
        while True:
            m = env_re.search(s, pos)
            if not m:
                self.inline(s[pos:], pos, out)
                break
            self.inline(s[pos:m.start()], pos, out)
            env = m.group(1)
            j = m.end()
            opts = {}
            if env == "cl":
                k = j
                while k < len(s) and s[k] in " \t":
                    k += 1
                if k < len(s) and s[k] == "[":
                    try:
                        e = match_group(s, k, "[", "]")
                    except DocError as ex:
                        raise DocError(f"{self.path}:{self.lineno(m.start())}: options: {ex}")
                    opts = parse_opts(s[k + 1 : e - 1])
                    j = e
            end = s.find("\\end{" + env + "}", j)
            if end < 0:
                raise DocError(f"{self.path}:{self.lineno(m.start())}: no \\end{{{env}}}")
            body = s[j:end]
            body_line = self.lineno(j)
            if body.startswith("\n"):
                body = body[1:]
                body_line += 1
            if env == "clsetup":
                self.setup.append((body_line, body))
            else:
                bad = set(opts) - KNOWN
                if bad:
                    raise DocError(f"{self.path}:{self.lineno(m.start())}: unknown option(s) {sorted(bad)}")
                iid = f"b{len(self.items)}"
                syn = opts.get("syntax", self.syntax)
                if syn not in ("cl", "u", "lean"):
                    raise DocError(f"{self.path}:{self.lineno(m.start())}: syntax=cl|u|lean")
                self.items.append({"id": iid, "line": self.lineno(m.start()), "body_line": body_line,
                                   "kind": "block", "body": body, "opts": opts, "cl": syn in ("cl", "u"),
                                   "u": syn == "u"})
                out.append(("item", iid))
            pos = end + len("\\end{" + env + "}")
        self.pieces = out

    def inline(self, text, base, out):
        """Split text into literal pieces and inline items (skipping % comments)."""
        i = 0
        while True:
            m = INLINE_RE.search(text, i)
            if not m:
                out.append(text[i:])
                return
            # skip if inside a comment on this line
            ls = text.rfind("\n", 0, m.start()) + 1
            if re.search(r"(?<!\\)%", text[ls:m.start()]):
                out.append(text[i:m.end()])
                i = m.end()
                continue
            out.append(text[i:m.start()])
            b = m.end() - 1
            try:
                e = match_group(text, b)
            except DocError as ex:
                raise DocError(f"{self.path}:{self.lineno(base + m.start())}: \\{m.group(1)}: {ex}")
            iid = f"i{len(self.items)}"
            self.items.append({"id": iid, "line": self.lineno(base + m.start()),
                               "body_line": self.lineno(base + m.start()),
                               "kind": m.group(1), "body": text[b + 1 : e - 1], "opts": {},
                               "cl": self.syntax in ("cl", "u") and m.group(1) in INLINE_CL,
                               "u": self.syntax == "u" and m.group(1) in INLINE_U})
            out.append(("item", iid))
            i = e

    # -- the Lean driver --------------------------------------------------
    def block_expr(self, it):
        o = it["opts"]
        where = f"{self.path}:{it['line']}"
        def val(k, default=None):
            x = o.get(k)
            if x is None:
                return default
            g = groups(x)
            if len(g) != 1:
                raise DocError(f"{where}: {k}= takes one value")
            return g[0]
        lib = val("check") or val("lib") or "[]"
        sty = f"{{ cldocStyle with lib := ({lib}) }}"
        reject = None
        exp = o.get("expect")
        if o.get("reject") is not None:
            r = o["reject"].strip()
            if not (r.startswith('"') and r.endswith('"')):
                raise DocError(f"{where}: reject=\"...\" needs a quoted message")
            reject = r
        if exp is not None and exp.startswith("reject:"):
            r = exp[len("reject:"):].strip()
            if not (r.startswith('"') and r.endswith('"')):
                raise DocError(f"{where}: expect=reject:\"...\" needs a quoted message")
            reject, exp = r, None
        elif exp is not None:
            exp = groups(exp)[0]
        if reject is not None:
            # A refused snippet may use a variable the checker has not got.
            sty = f"{{ cldocStyle with lib := ({lib}), strict := false }}"
        parts = []
        showv = o.get("show", "yes")
        if showv not in ("yes", "no", "results", "lowered", "both"):
            raise DocError(f"{where}: show=yes|results|no|lowered|both")
        if showv in ("lowered", "both") and not it.get("u"):
            raise DocError(f"{where}: show=lowered|both need syntax=u")
        show = showv != "no"
        style = o.get("style", "math")
        if style not in ("math", "text", "source"):
            raise DocError(f"{where}: style=math|text|source")
        if it.get("u") and "type" not in o:
            # UnElab: the source is the author's text; style= chooses how the elaboration is typeset.
            if style == "source" and showv == "lowered":
                raise DocError(f"{where}: show=lowered typesets the elaboration: style=math|text")
            T = self.cl_target(it)[0]
            if showv in ("yes", "both"):
                if T in ("Decl", "Prog"):
                    envx = f"{{ cldocEnv with lib := ({lib}) }}" if (val("check") or val("lib")) else "cldocEnv"
                    parts.append(f"DocU.dispSourceU {sty} {envx} {lean_str(it['body'])}")
                elif T == "Ty":
                    parts.append(f"Doc.disp {sty} it" if style != "text" else "Doc.dispText cldocEnv it")
                else:
                    parts.append(f"Doc.dispSource {lean_str(it['body'])}")
            if showv in ("lowered", "both"):
                parts.append("Doc.dispText cldocEnv it" if style == "text" else f"Doc.disp {sty} it")
        elif showv == "yes" and "type" not in o:
            if style == "math":
                parts.append(f"Doc.disp {sty} it")
            elif style == "text":
                parts.append("Doc.dispText cldocEnv it")
            else:
                if not it.get("cl"):
                    raise DocError(f"{where}: style=source needs syntax=cl")
                parts.append(f"Doc.dispSourceT {sty} {lean_str(it['body'])} it")
        if "same" in o:
            sv = val("same")
            parts.append(f"Doc.same it ({sv}) {lean_str(sv)}")
        if ("check" in o or reject is not None) and "type" not in o:
            rj = f"(some {reject})" if reject else "none"
            chk = f"{'DocU' if it.get('u') else 'Doc'}.check ({lib}) it {rj}"
            parts.append(chk)
        if "sig" in o:
            parts.append("Doc.sig cldocStyle it")
        if "kind" in o:
            parts.append("Doc.kind it")
        if "type" in o:
            ctx = groups(o.get("ctx") or "{[]}")[0]
            idx = groups(o.get("idx") or "{[]}")[0]
            rj = f"(some {reject})" if reject else "none"
            parts.append(f"Doc.opType cldocStyle ({lib}) ({idx}) ({ctx}) it {rj}")
        targs = groups(o.get("targs") or "{[]}")[0]
        depth = val("depth")
        if "run" in o:
            g = groups(o["run"] or "")
            if len(g) != 3:
                raise DocError(f"{where}: run={{f}}{{argTy}}{{args}}")
            f, ty, args = g
            e = f"(some ({exp}))" if exp else "none"
            d = f" (depth := {depth})" if depth else ""
            parts.append(f"Doc.run (Doc.Checkable.prog it ++ ({lib})) {lean_str(f)} ({ty}) ({args}) "
                         f"(ts := {targs}) (expect := {e}){d}")
        if "threads" in o:
            g = groups(o["threads"] or "")
            if len(g) != 4:
                raise DocError(f"{where}: threads={{f}}{{argTy}}{{args}}{{thr}}")
            f, ty, args, thr = g
            e = f"(some ({exp}))" if exp else "none"
            mp = val("promises") or "0"
            d = f" (depth := {depth})" if depth else ""
            wt = val("watch")
            fe = val("final")
            w = f" (watch := {wt})" if wt else ""
            fx = f" (expectFinal := some ({fe}))" if fe else ""
            cr = val("crash")
            cx = f" (crash := some ({cr}))" if cr else ""
            lv = val("live")
            lx = f" (live := some ({lv}))" if lv is not None else ""
            parts.append(f"Doc.threads (Doc.Checkable.prog it ++ ({lib})) {lean_str(f)} ({ty}) ({args}) "
                         f"({thr}) (maxP := {mp}) (expect := {e}){d}{w}{fx}{cx}{lx}")
            if "cert" in o:
                # The certificate of the block's start, checked by compiled evaluation
                if mp != "0":
                    raise DocError(f"{where}: cert needs promises=0")
                if lv is not None and lv != "0":
                    raise DocError(f"{where}: cert needs live=0")
                n = val("cert") or "20000"
                parts.append(f"SceCert.docCert (Doc.Checkable.prog it ++ ({lib})) {lean_str(f)} ({ty}) ({args}) "
                             f"({thr}) ({n}){d}{cx}")
        if "board" in o:
            g = groups(o["board"] or "")
            if len(g) != 3:
                raise DocError(f"{where}: board={{dev}}{{argTy}}{{args}}")
            dv, ty, args = g
            io = val("io") or "[0, 1]"
            extra = "".join(f" ({k} := {v})" for k, v in
                            (("maxP", val("promises")), ("depth", depth), ("traces", val("traces")),
                             ("expectTraces", f"some {val('ntraces')}" if val("ntraces") else None)) if v)
            parts.append(f"Doc.board (Doc.Checkable.prog it ++ ({lib})) {lean_str(dv)} ({ty}) ({args}) (io := {io}){extra}")
            if val("promises") not in (None, "0"):
                raise DocError(f"{where}: board= runs are promise-free (promises= is not allowed)")
        if ("io" in o or "traces" in o or "ntraces" in o) and "board" not in o:
            raise DocError(f"{where}: io=/traces=/ntraces= need board=")
        if "cert" in o and "threads" not in o:
            raise DocError(f"{where}: cert= needs threads=")
        if ("watch" in o or "final" in o or "crash" in o or "live" in o) and "threads" not in o:
            raise DocError(f"{where}: watch=/final=/crash=/live= need threads=")
        if exp and "run" not in o and "threads" not in o:
            raise DocError(f"{where}: expect= needs run or threads (or use expect=reject:\"...\")")
        if not show:
            parts = [f"{{ ({p}) with tex := \"\" }}" for p in parts]
        return parts

    def cl_target(self, it):
        """The Lean type, parse function and fallback value of a CoreLang snippet."""
        asc = it["opts"].get("as")
        body = re.sub(r"--[^\n]*", "", it["body"])
        if asc is None:
            ndefs = len(re.findall(r"(?m)^\s*(live\b[^\n]*?)?def\b", body))
            if re.match(r"\s*(def|type|proto)\b", body) or (it.get("u") and re.match(r"\s*live\b", body)):
                asc = "Decl" if ndefs == 1 and not re.search(r"(?m)^\s*(type|proto)\b", body) else "Prog"
            else:
                asc = "Ty"
        table = {"Decl": ("Syntax.parseDecl", "Doc.dummyDecl"), "Prog": ("Syntax.parseProg", "[]"),
                 "Ty": ("Syntax.parseTy", ".unit"), "Op": ("Syntax.parseOp", ".atom .unit"),
                 "Expr": ("Syntax.parseExpr", ".ret .unit")}
        if it.get("u"):
            # UnElab: parsed by USyntax and elaborated; the snippet's `it` is the core AST.
            table = {"Decl": ("USyntax.parseDeclE", "Doc.dummyDecl"), "Prog": ("USyntax.parseProgE", "[]"),
                     "Ty": ("Syntax.parseTy", ".unit"), "Op": ("USyntax.parseOpE", ".atom .unit"),
                     "Expr": ("USyntax.parseExprE", ".ret .unit")}
        if asc not in table:
            raise DocError(f"{self.path}:{it['line']}: as= must be Decl, Prog, Ty, Op or Expr for syntax=cl|u")
        return (asc,) + table[asc]

    def driver(self, outdir, pfx=""):
        lines, lmap = [], []   # lmap[k] = tex line of generated line k+1

        def add(text, texline, body_start=None):
            for n, l in enumerate(text.split("\n")):
                lines.append(l)
                lmap.append(texline if body_start is None else body_start + n)

        add(f"import {pfx}Doc", 0)
        if any(it.get("u") for it in self.items):
            add(f"import {pfx}DocU", 0)
        if any("cert" in it["opts"] for it in self.items):
            add(f"import {pfx}SceCert", 0)
        for m in self.imports:
            add(f"import {pfx}{m}", 0)
        add("open " + " ".join(DEFAULT_OPENS + self.opens), 0)
        add("open WeakMem (Val)", 0)
        add("set_option maxRecDepth 4096", 0)
        add(f"def cldocAbbrevs : Abbrevs := {self.abbrevs or '[]'}", 0)
        env0 = "Syntax.Env.default" + "".join(
            f" |>.addFamily {lean_str(n)} ({f})" for (n, f) in self.families)
        add(f"def cldocEnv0 : Syntax.Env := {env0}", 0)
        envtext = "\n".join(t for (_, t) in self.envlines)
        add(f"def cldocEnvR : Except Syntax.Err Syntax.Env := Doc.envFrom {lean_str(envtext)} cldocEnv0", 0)
        add("def cldocEnv : Syntax.Env := Doc.getD cldocEnvR cldocEnv0", 0)
        add("def cldocStyle : Doc.Style := { abbrevs := cldocAbbrevs, protos := Doc.protosOf cldocEnv, "
            "tips := some cldocEnv }", 0)
        add(f'#eval Doc.emit {lean_str(outdir)} "env" (Doc.parsed cldocEnvR fun _ => {{}})', 0)
        add(f'#eval Doc.emit {lean_str(outdir)} "preamble" {{ tex := CoreUtils.latexMacros }}', 0)
        for (ln, body) in self.setup:
            add(body.rstrip("\n"), None, ln)
        for it in self.items:
            head = f"#eval Doc.emit {lean_str(outdir)} {lean_str(it['id'])} <|"
            if it["kind"] == "block" and it.get("cl"):
                parts = self.block_expr(it)
                T, fn, dflt = self.cl_target(it)
                src = lean_str(it["body"])
                idx = groups(it["opts"].get("idx") or "{[]}")[0]
                extra = f" ({idx})" if T in ("Ty", "Op", "Expr") else ""
                def gv(k):
                    x = it["opts"].get(k)
                    g = groups(x) if x else []
                    return g[0] if len(g) == 1 and g[0].strip() else None
                # The library, so the parser names load-bound indices as the checker does.
                lib = gv("check") or gv("lib")
                envx = f"{{ cldocEnv with lib := ({lib}) }}" if lib else "cldocEnv"
                call = f"({fn} {src} {envx}{extra})"
                if it["opts"].get("name"):
                    add(f"def {it['opts']['name']} : {T} := Doc.getD {call} ({dflt})", it["line"])
                add(head, it["line"])
                add(f"  Doc.parsed {call} fun (it : {T}) =>", it["line"])
                add("  Doc.cat [" + ",\n    ".join(parts) + "]", it["line"])
            elif it["kind"] == "block":
                if it["opts"].get("name"):
                    raise DocError(f"{self.path}:{it['line']}: name= needs syntax=cl (use clsetup for Lean)")
                parts = self.block_expr(it)
                asc = it["opts"].get("as")
                add(head, it["line"])
                add("  let it := (", it["line"])
                add(it["body"].rstrip("\n"), None, it["body_line"])
                add(f"    {': ' + asc if asc else ''})", it["line"])
                add("  Doc.cat [" + ",\n    ".join(parts) + "]", it["line"])
            elif it.get("u"):
                add(head + " " + INLINE_U[it["kind"]].format(lean_str(it["body"])), it["line"])
            elif it.get("cl"):
                add(head + " " + INLINE_CL[it["kind"]].format(lean_str(it["body"])), it["line"])
            else:
                add(head + " " + INLINE[it["kind"]].format(it["body"]), it["line"])
        return "\n".join(lines) + "\n", lmap

    # -- running ----------------------------------------------------------
    # -- the web page (--html; tools/cldoc_html.py) ------------------------
    def frag_html(self, it, tex, work):
        """Convert a checked fragment to HTML.  Done under --check too, so a
        gap in the converter fails the gate, which needs no pandoc."""
        try:
            h = cldoc_html.frag_html(tex)
        except cldoc_html.Gap as g:
            print(f"{self.path}:{it['line']}: HTML: no HTML form for \\{g.name} in a generated "
                  "fragment (a tools/cldoc_html.py gap, not an error in the document)", file=sys.stderr)
            return False
        n, m = cldoc_html.tips_tex(tex), cldoc_html.tips_html(h)
        if n != m:
            print(f"{self.path}:{it['line']}: HTML: {n} tooltips in the fragment, {m} in its HTML "
                  "(a tools/cldoc_html.py bug, not an error in the document)", file=sys.stderr)
            return False
        self.htmls[it["id"]] = (h, it["kind"] == "block")
        with open(os.path.join(work, it["id"] + ".html"), "w") as f:
            f.write(h)
        return True

    def html_page(self, args):
        page, warnings, missing = cldoc_html.page(self.pieces, self.htmls, args.pandoc,
                                                  args.toc, self.name)
        line = {it["id"]: it["line"] for it in self.items}
        for w in warnings:
            print(f"{self.path}: pandoc: {w}", file=sys.stderr)
        for iid in missing:
            print(f"{self.path}:{line[iid]}: HTML: the snippet is missing from the page "
                  "(a tools/cldoc_html.py bug, not an error in the document)", file=sys.stderr)
        if warnings or missing:
            raise DocError("")  # reported above; the page is not written
        out = os.path.join(args.out, self.name + ".html")
        with open(out, "w") as f:
            f.write(page)
        shutil.copyfile(cldoc_html.CSS, os.path.join(args.out, "cldoc.css"))
        print(f"wrote {out}", file=sys.stderr)

    def run(self, args):
        self.parse()
        work = os.path.abspath(os.path.join(args.out, self.name + ".cl"))
        shutil.rmtree(work, ignore_errors=True)
        os.makedirs(work)
        pfx = args.module_prefix.rstrip(".")
        text, lmap = self.driver(work, pfx + "." if pfx else "")
        lean_file = os.path.join(work, self.name + ".lean")
        with open(lean_file, "w") as f:
            f.write(text)
        env = dict(os.environ, LEAN_PATH=args.build)
        try:
            p = subprocess.run([args.lean] + dynlib_args(args) + [lean_file], env=env,
                               capture_output=True, text=True,
                               timeout=args.timeout)
        except subprocess.TimeoutExpired:
            raise DocError(f"{self.path}: lean timed out after {args.timeout}s")
        errors = []
        # Lean messages: "<file>:L:C: error: ..." followed by continuation lines.
        msg_re = re.compile(re.escape(lean_file) + r":(\d+):(\d+): (error|warning)(\([^)]*\))?: ?(.*)")
        cur = None
        for l in (p.stdout + p.stderr).splitlines():
            m = msg_re.match(l)
            if m:
                if cur:
                    errors.append(cur)
                cur = None
                if m.group(3) == "error":
                    k = int(m.group(1))
                    tl = lmap[k - 1] if 0 < k <= len(lmap) else 0
                    cur = [f"{self.path}:{tl}: Lean: {m.group(5)}"]
            elif cur is not None and len(cur) < 8:
                cur.append("    " + l)
        if cur:
            errors.append(cur)
        for e in errors:
            print("\n".join(e), file=sys.stderr)
        fails = 0
        frags = {}
        for it in self.items:
            st = os.path.join(work, it["id"] + ".status")
            if not os.path.exists(st):
                fails += 1
                if not errors:
                    print(f"{self.path}:{it['line']}: no result produced", file=sys.stderr)
                continue
            status = open(st).read().strip()
            if status != "OK":
                fails += 1
                msg = status[5:] if status.startswith("FAIL ") else status
                line = it["line"]
                m = re.match(r"@(\d+):(\d+) (.*)", msg)
                if m:
                    # a CoreLang parse error, at a line of the snippet
                    k = int(m.group(1))
                    line = it["body_line"] + k - 1 if it["kind"] == "block" else it["line"]
                    lang = "UnElab" if it.get("u") else "CoreLang"
                    msg = f"{lang} syntax (column {m.group(2)}): {m.group(3)}"
                print(f"{self.path}:{line}: {msg}", file=sys.stderr)
            frags[it["id"]] = open(os.path.join(work, it["id"] + ".tex")).read()
            if status == "OK" and not self.frag_html(it, frags[it["id"]], work):
                fails += 1
        if errors and p.returncode == 0:
            pass
        est = os.path.join(work, "env.status")
        if os.path.exists(est):
            status = open(est).read().strip()
            if status != "OK":
                fails += 1
                m = re.match(r"FAIL @(\d+):(\d+) (.*)", status)
                if m and 0 < int(m.group(1)) <= len(self.envlines):
                    print(f"{self.path}:{self.envlines[int(m.group(1)) - 1][0]}: CoreLang syntax: {m.group(3)}",
                          file=sys.stderr)
                else:
                    print(f"{self.path}: %!cl type/proto: {status}", file=sys.stderr)
        n = len(self.items)
        if errors or fails or p.returncode != 0:
            raise DocError(f"{self.path}: {fails} of {n} items failed"
                           + (f", {len(errors)} Lean error(s)" if errors else ""))
        print(f"{self.path}: {n} items checked", file=sys.stderr)
        if not args.keep and args.check:
            shutil.rmtree(work, ignore_errors=True)
        if args.check:
            return
        # splice
        pre = PREAMBLE + open(os.path.join(work, "preamble.tex")).read()
        out = []
        for piece in self.pieces:
            if isinstance(piece, tuple):
                out.append(frags[piece[1]])
            else:
                out.append(re.sub(r"^%!cl.*\n?", "", piece, flags=re.M))
        body = "".join(out)
        k = body.find("\\begin{document}")
        if k < 0:
            raise DocError(f"{self.path}: no \\begin{{document}}")
        body = body[:k] + pre + body[k:]
        texout = os.path.join(args.out, self.name + ".tex")
        with open(texout, "w") as f:
            f.write(body)
        print(f"wrote {texout}", file=sys.stderr)
        if not args.keep:
            shutil.rmtree(work, ignore_errors=True)
        if args.pdf:
            pdf(texout, args.out)
        if args.html:
            self.html_page(args)


def pdf(texout, outdir):
    base = os.path.basename(texout)
    for _ in range(2):
        p = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", base],
                           cwd=outdir, capture_output=True, text=True)
        if p.returncode != 0:
            tail = "\n".join(p.stdout.splitlines()[-25:])
            raise DocError(f"pdflatex failed on {texout}:\n{tail}")
    print(f"wrote {os.path.splitext(texout)[0]}.pdf", file=sys.stderr)


def main():
    ap = argparse.ArgumentParser(description="Checked CoreLang documents.")
    ap.add_argument("files", nargs="+")
    ap.add_argument("--check", action="store_true", help="check only; write no LaTeX")
    ap.add_argument("--pdf", action="store_true", help="also run pdflatex (twice)")
    ap.add_argument("--html", action="store_true",
                    help="also write <doc>.html: the web page (needs pandoc 2.19.2 or later; "
                         "the PDF and --check do not)")
    ap.add_argument("--toc", action="store_true", help="with --html: add a table of contents (automatic when the document has "
                         "\\tableofcontents)")
    ap.add_argument("--pandoc", metavar="PATH", default=None,
                    help="pandoc for --html (default: $WM_PANDOC, then pandoc on PATH)")
    ap.add_argument("--module-prefix", default="", metavar="NAME",
                    help="prefix of the imported modules: NAME gives `import NAME.Doc`; a trailing dot is "
                         "accepted (`WeakCore` or `WeakCore.`) (default: none)")
    ap.add_argument("--out", default=None, help="output directory (default: <build>/cldoc-out, outside the source tree)")
    ap.add_argument("--build", default="build", help="LEAN_PATH with the oleans")
    ap.add_argument("--lean", default=shutil.which("lean") or os.path.expanduser("~/.elan/bin/lean"))
    ap.add_argument("--keep", action="store_true", help="keep the generated Lean driver")
    ap.add_argument("--dynlib", default=None,
                    help="native code for the imported modules, passed to lean as --load-dynlib "
                         "(default: <build>/libwm.so if it exists; 'none' to interpret instead)")
    ap.add_argument("--timeout", type=int, default=1800)
    args = ap.parse_args()
    if args.html and not args.check:
        path, version, ok = cldoc_html.find_pandoc(args.pandoc)
        if path is None:
            print("cldoc: --html needs pandoc 2.19.2 or later; none found. Set WM_PANDOC or pass "
                  "--pandoc PATH. The PDF and --check do not need it.", file=sys.stderr)
            sys.exit(1)
        if not ok:
            print(f"cldoc: {path} is pandoc {version}; --html needs 2.19.2 or later.", file=sys.stderr)
            sys.exit(1)
        args.pandoc = path
    bad = 0
    for f in args.files:
        a = argparse.Namespace(**vars(args))
        a.out = args.out or os.path.join(args.build, "cldoc-out")
        os.makedirs(a.out, exist_ok=True)
        try:
            Doc(f).run(a)
        except DocError as e:
            if str(e):  # empty: already reported
                print(f"cldoc: {e}", file=sys.stderr)
            bad += 1
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
